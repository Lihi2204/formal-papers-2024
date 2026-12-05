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
# Coding Theorem for Block RaS Code Ensemble (Theorem 1 and Corollaries 1–4)

Formalization of the two-step typicality/ML decoder, the BIOS zero-codeword error reduction, the
low-weight and high-weight profile bounds of Section IV.C (lines 465–590, Eqs. 22–34), Theorem 1
(`theorem_for_block_code` and `theorem_for_block_code_ratio`), and Corollaries 1–4 (source coding,
channel coding, joint source-channel coding, and associated parity-check codes) from
`arXiv:2402.13603v1`, proved under standard Lean axioms.

## Main declarations

- `twoStepListDecoder`: two-step conditional-typicality and maximum-likelihood list decoder.
- `theorem_for_block_code`, `theorem_for_block_code_ratio`, `theorem_for_block_code_ber`:
  block RaS coding theorem establishing vanishing FER and BER when
  `k * H(U | V) < (n - k) * C(W_2)`.
- `corollary_source_coding`, `corollary_channel_coding`, `corollary_JSCC`: source coding,
  channel coding, and JSCC specializations.
- `corollary_parity_check_code`, `corollary_parity_check_code_achievable`: capacity-achieving
  associated parity-check codes (`rasParityCheckCode G`).

## Source correspondence

From `arXiv:2402.13603v1`:
- Section III.A: `theorem_for_block_code`, Corollaries 1–4.
- Section IV.C, lines 467–590 (Eqs. 22–34): `twoStepListDecoder`,
  zero-codeword symmetry reduction, low-weight (`1 ≤ W_H(w) ≤ T`) and high-weight (`W_H(w) > T`)
  bounds.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2402_13603

private abbrev RaSMat (k r m : ℕ) :=
  {G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * r)) (ZMod 2) // IsRaSBlockMatrix k r m G}

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have hx := ZMod.val_lt x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
  · have h' : x = 0 := ZMod.val_injective 2 (h.trans ZMod.val_zero.symm); subst h'; decide
  · have h' : x = 1 := ZMod.val_injective 2 (h.trans (by decide)); subst h'; decide

private lemma pi_add_cancel {ι : Type*} (x y : ι → ZMod 2) : (x + y) + y = x := by
  ext i; simp [add_assoc, zmod2_add_self]

private lemma sum_zmod2_real (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma sum_zmod2_ennreal (f : ZMod 2 → ℝ≥0∞) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma pmfEntropyBase_uniform_zmod2 :
    pmfEntropyBase 2 (PMF.uniformFintype (ZMod 2)) = 1 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [pmfEntropyBase_def, Nat.cast_ofNat, sum_zmod2_real, PMF.uniformFintype_apply,
    PMF.uniformFintype_apply, ZMod.card 2, Nat.cast_ofNat,
    show (2⁻¹ : ℝ≥0∞).toReal = (2 : ℝ)⁻¹ by norm_num, Real.negMulLog_def]
  simp only [Real.log_inv]
  field_simp [hlog2.ne']; ring

/-! ### 1. Two-step list decoder and BIOS zero-codeword reduction -/

section TwoStepDecoder

/-- Two-step decoder from Section IV.C: among all `u'` in the
conditional `δ`-typical slice `condTypicalSlice K (channelJointPMF pU W₁) δ v`, selects one
maximizing `dmcExtend M W₂ (u' ᵥ* G) y` (defaulting to `0` if the slice is empty). -/
def twoStepListDecoder {V Y : Type*} [Fintype V] (K M : ℕ)
    (W₁ : DiscreteChannel (ZMod 2) V) (W₂ : DiscreteChannel (ZMod 2) Y)
    (pU : PMF (ZMod 2)) (δ : ℝ) (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (v : Fin K → V) (y : Fin M → Y) : Fin K → ZMod 2 := by
  classical
  let L : Finset (Fin K → ZMod 2) :=
    Finset.univ.filter fun u' ↦ u' ∈ condTypicalSlice K (channelJointPMF pU W₁) δ v
  exact if hL : L.Nonempty then
    (Finset.exists_max_image L (fun u' ↦ dmcExtend M W₂ (u' ᵥ* G) y) hL).choose
  else 0

lemma twoStepListDecoder_def {V Y : Type*} [Fintype V] (K M : ℕ)
    (W₁ : DiscreteChannel (ZMod 2) V) (W₂ : DiscreteChannel (ZMod 2) Y)
    (pU : PMF (ZMod 2)) (δ : ℝ) (G : Matrix (Fin K) (Fin M) (ZMod 2))
    (v : Fin K → V) (y : Fin M → Y) :
    twoStepListDecoder K M W₁ W₂ pU δ G v y = by
      classical
      let L : Finset (Fin K → ZMod 2) :=
        Finset.univ.filter fun u' ↦ u' ∈ condTypicalSlice K (channelJointPMF pU W₁) δ v
      exact if hL : L.Nonempty then
        (Finset.exists_max_image L (fun u' ↦ dmcExtend M W₂ (u' ᵥ* G) y) hL).choose
      else 0 := by rfl

/-- When `(u, v)` is jointly `δ`-typical, `twoStepListDecoder` returns an element of the
conditional typical slice with likelihood at least that of `u`. -/
theorem twoStepListDecoder_mem_of_mem {V Y : Type*} [Fintype V] {K M : ℕ}
    {W₁ : DiscreteChannel (ZMod 2) V} {W₂ : DiscreteChannel (ZMod 2) Y}
    {pU : PMF (ZMod 2)} {δ : ℝ} {G : Matrix (Fin K) (Fin M) (ZMod 2)}
    {u : Fin K → ZMod 2} {v : Fin K → V} (y : Fin M → Y)
    (huv : (u, v) ∈ jointTypicalSet K (channelJointPMF pU W₁) δ) :
    twoStepListDecoder K M W₁ W₂ pU δ G v y ∈
        condTypicalSlice K (channelJointPMF pU W₁) δ v ∧
      dmcExtend M W₂ (u ᵥ* G) y ≤
        dmcExtend M W₂ (twoStepListDecoder K M W₁ W₂ pU δ G v y ᵥ* G) y := by
  classical
  rw [twoStepListDecoder_def]
  dsimp only
  let L : Finset (Fin K → ZMod 2) :=
    Finset.univ.filter fun u' ↦ u' ∈ condTypicalSlice K (channelJointPMF pU W₁) δ v
  have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_condTypicalSlice_iff.mpr huv⟩
  have hL : L.Nonempty := ⟨u, huL⟩
  split_ifs with hL'
  · have hspec :=
      (Finset.exists_max_image L (fun u' ↦ dmcExtend M W₂ (u' ᵥ* G) y) hL').choose_spec
    exact ⟨(Finset.mem_filter.mp hspec.1).2, hspec.2 u huL⟩
  · exact absurd hL hL'

/-- Decoding error on a jointly `δ`-typical pair `(u, v)` produces a competing typical message
`u' ≠ u` of at least the same likelihood. -/
theorem exists_ne_le_of_twoStepListDecoder_ne {V Y : Type*} [Fintype V] {K M : ℕ}
    {W₁ : DiscreteChannel (ZMod 2) V} {W₂ : DiscreteChannel (ZMod 2) Y}
    {pU : PMF (ZMod 2)} {δ : ℝ} {G : Matrix (Fin K) (Fin M) (ZMod 2)}
    {u : Fin K → ZMod 2} {v : Fin K → V} {y : Fin M → Y}
    (huv : (u, v) ∈ jointTypicalSet K (channelJointPMF pU W₁) δ)
    (hne : twoStepListDecoder K M W₁ W₂ pU δ G v y ≠ u) :
    ∃ u' ∈ condTypicalSlice K (channelJointPMF pU W₁) δ v,
      u' ≠ u ∧ dmcExtend M W₂ (u ᵥ* G) y ≤ dmcExtend M W₂ (u' ᵥ* G) y := by
  obtain ⟨hmem, hle⟩ := twoStepListDecoder_mem_of_mem (G := G) y huv
  exact ⟨twoStepListDecoder K M W₁ W₂ pU δ G v y, hmem, hne, hle⟩

/-- Shifted competing typical message list
`\{u' + u \mid u' \in A_\delta^{(K)}(U \mid v), u' \neq u\}` used in the BIOS zero-codeword
reduction. -/
def shiftedTypicalList {V : Type*} [Fintype V] (K : ℕ)
    (W₁ : DiscreteChannel (ZMod 2) V) (pU : PMF (ZMod 2)) (δ : ℝ)
    (u : Fin K → ZMod 2) (v : Fin K → V) : Finset (Fin K → ZMod 2) := by
  classical
  exact (Finset.univ.filter fun u' : Fin K → ZMod 2 ↦
    u' ∈ condTypicalSlice K (channelJointPMF pU W₁) δ v ∧ u' ≠ u).image (· + u)

lemma shiftedTypicalList_def {V : Type*} [Fintype V] (K : ℕ)
    (W₁ : DiscreteChannel (ZMod 2) V) (pU : PMF (ZMod 2)) (δ : ℝ)
    (u : Fin K → ZMod 2) (v : Fin K → V) :
    shiftedTypicalList K W₁ pU δ u v = by
      classical
      exact (Finset.univ.filter fun u' : Fin K → ZMod 2 ↦
        u' ∈ condTypicalSlice K (channelJointPMF pU W₁) δ v ∧ u' ≠ u).image (· + u) := by rfl

theorem zero_notMem_shiftedTypicalList {V : Type*} [Fintype V] (K : ℕ)
    (W₁ : DiscreteChannel (ZMod 2) V) (pU : PMF (ZMod 2)) (δ : ℝ)
    (u : Fin K → ZMod 2) (v : Fin K → V) :
    (0 : Fin K → ZMod 2) ∉ shiftedTypicalList K W₁ pU δ u v := by
  classical
  rw [shiftedTypicalList_def, Finset.mem_image]
  rintro ⟨u', hu', h0⟩
  have hne : u' ≠ u := (Finset.mem_filter.mp hu').2.2
  have huu : u' = u := by
    calc u' = (u' + u) + u := (pi_add_cancel u' u).symm
      _ = 0 + u := by rw [h0]
      _ = u := zero_add u
  exact hne huu

theorem card_shiftedTypicalList_le {V : Type*} [Fintype V] (K : ℕ)
    (W₁ : DiscreteChannel (ZMod 2) V) (pU : PMF (ZMod 2)) (δ : ℝ)
    (u : Fin K → ZMod 2) (v : Fin K → V) :
    ((shiftedTypicalList K W₁ pU δ u v).card : ℝ) ≤
      (2 : ℝ) ^ ((K : ℝ) * (pmfCondEntropyBase 2 (channelJointPMF pU W₁) + 2 * δ)) := by
  classical
  let F := Finset.univ.filter fun u' : Fin K → ZMod 2 ↦
    u' ∈ condTypicalSlice K (channelJointPMF pU W₁) δ v ∧ u' ≠ u
  have hle1 : (shiftedTypicalList K W₁ pU δ u v).card ≤ F.card := by
    rw [shiftedTypicalList_def]; exact Finset.card_image_le
  have hF_sub : (F : Set (Fin K → ZMod 2)) ⊆ condTypicalSlice K (channelJointPMF pU W₁) δ v :=
    fun _ hx ↦ (Finset.mem_filter.mp hx).2.1
  have hle2 : F.card ≤ Nat.card (condTypicalSlice K (channelJointPMF pU W₁) δ v) := by
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, hF_sub x.2⟩)
      fun a b h ↦ Subtype.ext (congrArg (fun z : condTypicalSlice K (channelJointPMF pU W₁) δ v ↦
        (z : Fin K → ZMod 2)) h)
  exact (Nat.cast_le.mpr (hle1.trans hle2)).trans (condTypicalSlice_card_le K pU W₁ δ v)

/-- BIOS zero-codeword reduction (Eqs. 23–24) for a fixed jointly typical pair `(u, v)`:
replaces `(u ᵥ* G, y)` by `(0, outputSymBlockAct π₂ (u ᵥ* G) y)` and shifts competing
typical candidates `u'` to `u_diff = u' + u ∈ shiftedTypicalList`. -/
theorem sum_dmcExtend_twoStepListDecoder_le {V Y : Type*} [Fintype V] [Fintype Y] {K M : ℕ}
    {W₁ : DiscreteChannel (ZMod 2) V} {W₂ : DiscreteChannel (ZMod 2) Y} {π₂ : Y → Y}
    (hW₂ : IsOutputSymmetric W₂ π₂) (pU : PMF (ZMod 2)) (δ : ℝ)
    (G : Matrix (Fin K) (Fin M) (ZMod 2)) {u : Fin K → ZMod 2} {v : Fin K → V}
    (huv : (u, v) ∈ jointTypicalSet K (channelJointPMF pU W₁) δ) :
    (∑ y : Fin M → Y,
        if twoStepListDecoder K M W₁ W₂ pU δ G v y = u then (0 : ℝ)
        else (dmcExtend M W₂ (u ᵥ* G) y).toReal) ≤
      ∑ y' : Fin M → Y, (dmcExtend M W₂ 0 y').toReal *
        (if ∃ u_diff ∈ shiftedTypicalList K W₁ pU δ u v,
            dmcExtend M W₂ 0 y' ≤ dmcExtend M W₂ (u_diff ᵥ* G) y'
          then (1 : ℝ) else 0) := by
  classical
  let e := outputSymBlockEquiv hW₂.involutive (u ᵥ* G)
  have hpt : ∀ y : Fin M → Y,
      (if twoStepListDecoder K M W₁ W₂ pU δ G v y = u then (0 : ℝ)
        else (dmcExtend M W₂ (u ᵥ* G) y).toReal) ≤
      (dmcExtend M W₂ 0 (e y)).toReal *
        (if ∃ u_diff ∈ shiftedTypicalList K W₁ pU δ u v,
            dmcExtend M W₂ 0 (e y) ≤ dmcExtend M W₂ (u_diff ᵥ* G) (e y)
          then (1 : ℝ) else 0) := fun y ↦ by
    have he0 : dmcExtend M W₂ (u ᵥ* G) y = dmcExtend M W₂ 0 (e y) := by
      simpa [e] using hW₂.dmcExtend_apply_eq_zero_act M (u ᵥ* G) y
    by_cases hdec : twoStepListDecoder K M W₁ W₂ pU δ G v y = u
    · simp only [hdec, ite_true]
      exact mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
    · simp only [hdec, ite_false]
      obtain ⟨u', hu'_mem, hu'_ne, hle⟩ := exists_ne_le_of_twoStepListDecoder_ne huv hdec
      have hu_shift : u' + u ∈ shiftedTypicalList K W₁ pU δ u v := by
        rw [shiftedTypicalList_def]
        exact Finset.mem_image.mpr ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'_mem, hu'_ne⟩,
          rfl⟩
      have he_u' : dmcExtend M W₂ (u' ᵥ* G) y = dmcExtend M W₂ ((u' + u) ᵥ* G) (e y) := by
        calc dmcExtend M W₂ (u' ᵥ* G) y
            = dmcExtend M W₂ (((u' + u) + u) ᵥ* G) y := by rw [pi_add_cancel]
          _ = dmcExtend M W₂ ((u' + u) ᵥ* G + u ᵥ* G) y := by rw [Matrix.add_vecMul]
          _ = dmcExtend M W₂ ((u' + u) ᵥ* G) (e y) := by
              simpa [e] using hW₂.dmcExtend_apply_add M ((u' + u) ᵥ* G) (u ᵥ* G) y
      rw [he0, he_u'] at hle
      have hex : ∃ u_diff ∈ shiftedTypicalList K W₁ pU δ u v,
          dmcExtend M W₂ 0 (e y) ≤ dmcExtend M W₂ (u_diff ᵥ* G) (e y) := ⟨u' + u, hu_shift, hle⟩
      simp only [he0, hex, ite_true, mul_one, le_rfl]
  refine (Finset.sum_le_sum fun y _ ↦ hpt y).trans_eq (e.sum_comp fun y' ↦
    (dmcExtend M W₂ 0 y').toReal * (if ∃ u_diff ∈ shiftedTypicalList K W₁ pU δ u v,
      dmcExtend M W₂ 0 y' ≤ dmcExtend M W₂ (u_diff ᵥ* G) y' then (1 : ℝ) else 0))

/-- Joint-typicality translation symmetry under `PMF.uniformFintype (ZMod 2)` and a BIOS
channel `W₁`: shifting `(u', v)` by `(u₀, outputSymBlockAct π₁ u₀ ·)` preserves joint
`δ`-typicality. -/
theorem mem_jointTypicalSet_add_outputSymBlockAct_iff {V : Type*} [Fintype V]
    {W₁ : DiscreteChannel (ZMod 2) V} {π₁ : V → V} (hW₁ : IsOutputSymmetric W₁ π₁)
    (K : ℕ) (δ : ℝ) (u₀ u' : Fin K → ZMod 2) (v : Fin K → V) :
    (u' + u₀, outputSymBlockAct π₁ u₀ v) ∈
        jointTypicalSet K (channelJointPMF (PMF.uniformFintype (ZMod 2)) W₁) δ ↔
      (u', v) ∈ jointTypicalSet K (channelJointPMF (PMF.uniformFintype (ZMod 2)) W₁) δ := by
  let pU := PMF.uniformFintype (ZMod 2)
  let q := channelJointPMF pU W₁
  have hpU_const : ∀ a b : ZMod 2, pU a = pU b := fun a b ↦ by
    simp [pU, PMF.uniformFintype_apply]
  have hout_sym : ∀ y : V, channelOutputPMF pU W₁ (π₁ y) = channelOutputPMF pU W₁ y := fun y ↦ by
    rw [channelOutputPMF_apply_fintype, channelOutputPMF_apply_fintype, sum_zmod2_ennreal,
      sum_zmod2_ennreal, hW₁.apply_zero y, hW₁.apply_one y, hpU_const 0 1, ← mul_add, ← mul_add,
      add_comm (W₁ 0 (π₁ y))]
  have hpi_joint :
      PMF.pi (fun _ : Fin K ↦ q) (fun i ↦ ((u' + u₀) i, outputSymBlockAct π₁ u₀ v i)) =
        PMF.pi (fun _ : Fin K ↦ q) (fun i ↦ (u' i, v i)) := by
    rw [PMF.pi_apply, PMF.pi_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [q, channelJointPMF_apply, Pi.add_apply, outputSymBlockAct_apply]
    rw [hpU_const (u' i + u₀ i) (u' i), hW₁.apply_add (u' i) (u₀ i),
      outputSymAct_involutive hW₁.involutive]
  have hpi_fst :
      PMF.pi (fun _ : Fin K ↦ q.map Prod.fst) (u' + u₀) =
        PMF.pi (fun _ : Fin K ↦ q.map Prod.fst) u' := by
    dsimp only [q]
    simp_rw [PMF.pi_apply, map_fst_channelJointPMF]
    exact Finset.prod_congr rfl fun i _ ↦ hpU_const ((u' + u₀) i) (u' i)
  have hpi_snd :
      PMF.pi (fun _ : Fin K ↦ q.map Prod.snd) (outputSymBlockAct π₁ u₀ v) =
        PMF.pi (fun _ : Fin K ↦ q.map Prod.snd) v := by
    dsimp only [q]
    simp_rw [PMF.pi_apply, map_snd_channelJointPMF, outputSymBlockAct_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [outputSymAct_def]; split_ifs
    · rfl
    · exact hout_sym (v i)
  simp only [mem_jointTypicalSet_iff, mem_weakTypicalSet_iff]
  rw [hpi_joint, hpi_fst, hpi_snd]

/-- Zero-codeword equivalence of joint `δ`-typicality under uniform input over a BIOS channel
`W₁`: `(u, v) ∈ jointTypicalSet` iff `(0, outputSymBlockAct π₁ u v) ∈ jointTypicalSet`. -/
theorem mem_jointTypicalSet_zero_outputSymBlockAct_iff {V : Type*} [Fintype V]
    {W₁ : DiscreteChannel (ZMod 2) V} {π₁ : V → V} (hW₁ : IsOutputSymmetric W₁ π₁)
    (K : ℕ) (δ : ℝ) (u : Fin K → ZMod 2) (v : Fin K → V) :
    (u, v) ∈ jointTypicalSet K (channelJointPMF (PMF.uniformFintype (ZMod 2)) W₁) δ ↔
      (0, outputSymBlockAct π₁ u v) ∈
        jointTypicalSet K (channelJointPMF (PMF.uniformFintype (ZMod 2)) W₁) δ := by
  have h := mem_jointTypicalSet_add_outputSymBlockAct_iff hW₁ K δ u u v
  simpa [pi_add_cancel, zmod2_add_self, show u + u = 0 from funext fun i ↦ zmod2_add_self (u i)]
    using h.symm

end TwoStepDecoder

/-! ### 2. Combinatorial bounds and Section IV.C list-error estimates -/

section SectionIVCBounds

private lemma choose_mono_half {n t T : ℕ} (ht : t ≤ T) (hT : 2 * T ≤ n) :
    n.choose t ≤ n.choose T := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : n.choose (t + d) * (t + d + 1) ≤ n.choose (t + d + 1) * (t + d + 1) := by
      rw [Nat.choose_succ_right_eq n (t + d)]; exact Nat.mul_le_mul_left _ (by omega)
    exact (ih (by omega) (by omega)).trans (Nat.le_of_mul_le_mul_right hle (Nat.succ_pos _))

private lemma lowWeightProfileSet_card_le {k m T : ℕ} (hT1 : 1 ≤ T) (hT2 : 2 * T ≤ m + 1) :
    ((Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (k + 1)).filter
        fun w ↦ 1 ≤ weightProfileHammingWeight w ∧
          weightProfileHammingWeight w ≤ T).card ≤
      (m + 1) * (m + 1).choose T * (k + 1) ^ T := by
  classical
  let W_low := (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (k + 1)).filter
    fun w ↦ 1 ≤ weightProfileHammingWeight w ∧ weightProfileHammingWeight w ≤ T
  have hpart : W_low = (Finset.Icc 1 T).biUnion fun t ↦
      W_low.filter fun w ↦ weightProfileHammingWeight w = t := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, W_low]
    exact ⟨fun hw ↦ ⟨weightProfileHammingWeight w, hw.2, hw, rfl⟩, fun ⟨_, _, hw, rfl⟩ ↦ hw⟩
  have hfiber_le : ∀ t ∈ Finset.Icc 1 T,
      (W_low.filter fun w ↦ weightProfileHammingWeight w = t).card ≤
        (m + 1).choose T * (k + 1) ^ T := fun t ht ↦ by
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    let Wt := W_low.filter fun w ↦ weightProfileHammingWeight w = t
    let supp : (Fin (m + 1) → ℕ) → Finset (Fin (m + 1)) :=
      fun w ↦ Finset.univ.filter fun i ↦ w i ≠ 0
    have hWt_part : Wt ⊆ ((Finset.univ : Finset (Fin (m + 1))).powersetCard t).biUnion fun S ↦
        Wt.filter fun w ↦ supp w = S := fun w hw ↦ by
      refine Finset.mem_biUnion.mpr ⟨supp w, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨hw, rfl⟩⟩
      simpa [weightProfileHammingWeight_def] using (Finset.mem_filter.mp hw).2
    have hS_le : ∀ S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard t,
        (Wt.filter fun w ↦ supp w = S).card ≤ (k + 1) ^ T := fun S hS ↦ by
      have hScard : S.card = t := (Finset.mem_powersetCard.mp hS).2
      let f : (Wt.filter fun w ↦ supp w = S) → (S → Fin (k + 1)) := fun ⟨w, hw⟩ i ↦ ⟨w i.1,
        Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp
          (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1) i.1)⟩
      have hf_inj : Function.Injective f := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq ↦
        Subtype.ext <| funext fun i ↦ by
          by_cases hi : i ∈ S
          · exact congrArg Fin.val (congrFun heq ⟨i, hi⟩)
          · have h1 : w₁ i = 0 := by
              by_contra hne
              exact hi ((Finset.mem_filter.mp hw₁).2 ▸
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            have h2 : w₂ i = 0 := by
              by_contra hne
              exact hi ((Finset.mem_filter.mp hw₂).2 ▸
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            exact h1.trans h2.symm
      calc (Wt.filter fun w ↦ supp w = S).card
          = Fintype.card (Wt.filter fun w ↦ supp w = S) := (Fintype.card_coe _).symm
        _ ≤ Fintype.card (S → Fin (k + 1)) := Fintype.card_le_of_injective f hf_inj
        _ = (k + 1) ^ S.card := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
        _ ≤ (k + 1) ^ T := by rw [hScard]; exact Nat.pow_le_pow_right (Nat.succ_pos k) htT
    calc Wt.card
        ≤ ∑ S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard t,
            (Wt.filter fun w ↦ supp w = S).card := (Finset.card_le_card hWt_part).trans
            Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin (m + 1))).powersetCard t, (k + 1) ^ T :=
            Finset.sum_le_sum hS_le
      _ = (m + 1).choose t * (k + 1) ^ T := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
      _ ≤ (m + 1).choose T * (k + 1) ^ T := Nat.mul_le_mul_right _ (choose_mono_half htT hT2)
  calc W_low.card
      ≤ ∑ t ∈ Finset.Icc 1 T, (W_low.filter fun w ↦ weightProfileHammingWeight w = t).card := by
        nth_rw 1 [hpart]; exact Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.Icc 1 T, (m + 1).choose T * (k + 1) ^ T := Finset.sum_le_sum hfiber_le
    _ = T * ((m + 1).choose T * (k + 1) ^ T) := by rw [Finset.sum_const, Nat.card_Icc]; simp
    _ ≤ (m + 1) * (m + 1).choose T * (k + 1) ^ T := by
        rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

private lemma card_weightProfile_fiber_le {k m : ℕ} (w : Fin (m + 1) → ℕ) :
    (Finset.univ.filter fun u : Fin ((m + 1) * k) → ZMod 2 ↦ weightProfile u = w).card ≤
      ∏ i : Fin (m + 1), k.choose (w i) := by
  classical
  let F := Finset.univ.filter fun u : Fin ((m + 1) * k) → ZMod 2 ↦ weightProfile u = w
  let P := Fintype.piFinset fun i : Fin (m + 1) ↦
    TauCeti.hammingSphere (0 : Fin k → ZMod 2) (w i)
  have hF_mem : ∀ u : F,
      (fun i ↦ subblockSplit u.1 i) ∈ P := fun ⟨u, hu⟩ ↦ Fintype.mem_piFinset.mpr fun i ↦ by
    have hwi : hammingNorm (subblockSplit u i) = w i := by
      simpa [weightProfile_apply] using congrFun (Finset.mem_filter.mp hu).2 i
    exact TauCeti.mem_hammingSphere.mpr (by rw [hammingDist_zero_left]; exact hwi)
  let g : F → P := fun u ↦ ⟨fun i ↦ subblockSplit u.1 i, hF_mem u⟩
  have hg_inj : Function.Injective g := fun u₁ u₂ h ↦ Subtype.ext <| by
    have hs : subblockSplit u₁.1 = subblockSplit u₂.1 := congrArg Subtype.val h
    rw [← subblockJoin_subblockSplit u₁.1, ← subblockJoin_subblockSplit u₂.1, hs]
  calc F.card = Fintype.card F := (Fintype.card_coe F).symm
    _ ≤ Fintype.card P := Fintype.card_le_of_injective g hg_inj
    _ = P.card := Fintype.card_coe P
    _ = ∏ i : Fin (m + 1), (TauCeti.hammingSphere (0 : Fin k → ZMod 2) (w i)).card :=
        Fintype.card_piFinset _
    _ = ∏ i : Fin (m + 1), k.choose (w i) := Finset.prod_congr rfl fun i _ ↦ by
        rw [TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def, ZMod.card 2,
          Fintype.card_fin]; simp

private lemma prod_choose_le_two_pow_mul {k m T : ℕ} {w : Fin (m + 1) → ℕ}
    (hT : weightProfileHammingWeight w ≤ T) :
    (∏ i : Fin (m + 1), k.choose (w i)) ≤ 2 ^ (k * T) := by
  let S := Finset.univ.filter fun i : Fin (m + 1) ↦ w i ≠ 0
  have hS_card : S.card ≤ T := by rwa [weightProfileHammingWeight_def] at hT
  have hsplit : (∏ i : Fin (m + 1), k.choose (w i)) = ∏ i ∈ S, k.choose (w i) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (m + 1) ↦ w i ≠ 0)]
    have hones : ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ w i ≠ 0),
        k.choose (w i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
    rw [hones, mul_one]
  calc (∏ i : Fin (m + 1), k.choose (w i)) = ∏ i ∈ S, k.choose (w i) := hsplit
    _ ≤ ∏ _i ∈ S, 2 ^ k := Finset.prod_le_prod fun i _ ↦ Nat.choose_le_two_pow k (w i)
    _ = 2 ^ (k * S.card) := by rw [Finset.prod_const, ← pow_mul]
    _ ≤ 2 ^ (k * T) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left k hS_card)

private lemma sqrt_floor_bounds {m : ℕ} (hm : 3 ≤ m) :
    let T := ⌊Real.sqrt ((m : ℝ) + 1)⌋₊
    1 ≤ T ∧ 2 * T ≤ m + 1 := by
  intro T
  have hm4 : (4 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ m + 1)
  have hs2 : 2 ≤ Real.sqrt ((m : ℝ) + 1) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hT_ge2 : 2 ≤ T := Nat.le_floor hs2
  have hT_le_s : (T : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) := Nat.floor_le (Real.sqrt_nonneg _)
  have h2T_real : (2 * T : ℝ) ≤ (m : ℝ) + 1 := by
    calc (2 * T : ℝ) ≤ Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) := by nlinarith
      _ = (m : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
  exact ⟨by omega, by exact_mod_cast h2T_real⟩

private lemma lowWeight_list_error_le {Y : Type*} [Fintype Y]
    (W₂ : DiscreteChannel (ZMod 2) Y) {k r m : ℕ} (hk : 0 < k) (hr : 0 < r) (hm : 3 ≤ m) :
    let T := ⌊Real.sqrt ((m : ℝ) + 1)⌋₊
    let ρ₁ : ℝ := 1 / ((k : ℝ) + 1)
    let R₁ : ℝ := ((k * T : ℕ) : ℝ) / (((m + 1) * r : ℕ) : ℝ)
    (∑ y' : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W₂ 0 y').toReal *
        ∑ G : RaSMat k r m, (rasEnsemblePMF k r m G).toReal *
          (if ∃ u : Fin ((m + 1) * k) → ZMod 2,
              u ≠ 0 ∧ weightProfileHammingWeight (weightProfile u) ≤ T ∧
              dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
            then (1 : ℝ) else 0)) ≤
      (2 : ℝ) ^ (-((m : ℝ) + 1) *
        ((r : ℝ) * partialErrorExponent W₂ ρ₁ R₁ -
          Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) -
          Real.qaryEntropyBase 2 ((T : ℝ) / ((m : ℝ) + 1)) -
          (T : ℝ) * Real.logb 2 ((k : ℝ) + 1) / ((m : ℝ) + 1))) := by
  classical
  intro T ρ₁ R₁
  obtain ⟨hT1, hT2⟩ := sqrt_floor_bounds hm
  let W_low := (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.range (k + 1)).filter
    fun w ↦ 1 ≤ weightProfileHammingWeight w ∧ weightProfileHammingWeight w ≤ T
  let L_w : (Fin (m + 1) → ℕ) → Finset (Fin ((m + 1) * k) → ZMod 2) := fun w ↦
    Finset.univ.filter fun u : Fin ((m + 1) * k) → ZMod 2 ↦ weightProfile u = w
  have hpt : ∀ (y' : Fin ((m + 1) * r) → Y) (G : RaSMat k r m),
      (if ∃ u : Fin ((m + 1) * k) → ZMod 2,
          u ≠ 0 ∧ weightProfileHammingWeight (weightProfile u) ≤ T ∧
          dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
        then (1 : ℝ) else 0) ≤
      ∑ w ∈ W_low, if ∃ u ∈ L_w w,
          dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
        then (1 : ℝ) else 0 := fun y' G ↦ by
    split_ifs with h
    · obtain ⟨u, hu0, huT, hle⟩ := h
      have hw_mem : weightProfile u ∈ W_low := by
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (weightProfile_le u i)), ?_, huT⟩
        have hwpos : weightProfileHammingWeight (weightProfile u) ≠ 0 :=
          mt weightProfileHammingWeight_eq_zero_iff.mp (mt weightProfile_eq_zero_iff.mp hu0)
        omega
      have hex : ∃ u' ∈ L_w (weightProfile u),
          dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u' ᵥ* G.1) y' :=
        ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, hle⟩
      calc (1 : ℝ) = if ∃ u' ∈ L_w (weightProfile u),
            dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u' ᵥ* G.1) y'
            then 1 else 0 := (ite_eq_left_iff.mpr fun hno ↦ absurd hex hno).symm
        _ ≤ _ := Finset.single_le_sum (f := fun w ↦ if ∃ u' ∈ L_w w,
              dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u' ᵥ* G.1) y'
            then (1 : ℝ) else 0) (fun _ _ ↦ by split_ifs <;> norm_num) hw_mem
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hw_bound : ∀ w ∈ W_low,
      (∑ y' : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W₂ 0 y').toReal *
        ∑ G : RaSMat k r m, (rasEnsemblePMF k r m G).toReal *
          (if ∃ u ∈ L_w w,
              dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
            then (1 : ℝ) else 0)) ≤
      (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) * partialErrorExponent W₂ ρ₁ R₁) := fun w hw ↦ by
    have hw_mem := Finset.mem_filter.mp hw
    have hw_le : ∀ i, w i ≤ k := fun i ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hw_mem.1 i))
    have hw_ne0 : w ≠ 0 := fun h0 ↦ by
      have hW0 := weightProfileHammingWeight_eq_zero_iff.mpr h0; linarith [hw_mem.2.1]
    have hL_card : ((L_w w).card : ℝ) ≤ (2 : ℝ) ^ ((((m + 1) * r : ℕ) : ℝ) * R₁) := by
      have hcard_nat : (L_w w).card ≤ 2 ^ (k * T) :=
        (card_weightProfile_fiber_le w).trans (prod_choose_le_two_pow_mul hw_mem.2.2)
      rw [show (((m + 1) * r : ℕ) : ℝ) * R₁ = ((k * T : ℕ) : ℝ) from by
        dsimp [R₁]; exact mul_div_cancel₀ _ (by positivity), Real.rpow_natCast]
      exact_mod_cast hcard_nat
    let e := (L_w w).equivFin
    let X : Fin (L_w w).card → RaSMat k r m → (Fin ((m + 1) * r) → ZMod 2) :=
      fun i G ↦ (e.symm i).1 ᵥ* G.1
    have hρ_ge : ρ₁ ≤ parityBitProb k w := parityBitProb_ge_of_weight_ne_zero hk hw_le hw_ne0
    have hρ_lt1 : parityBitProb k w < 1 := parityBitProb_lt_one hk w hw_le
    have hX : ∀ i x,
        (PMF.map (X i) (rasEnsemblePMF k r m) x).toReal ≤
          (PMF.pi (fun _ : Fin ((m + 1) * r) ↦
            bernoulliPMF (parityBitProb k w) (parityBitProb_nonneg w hw_le) hρ_lt1.le) x).toReal :=
      fun i x ↦ by
        have hwu : weightProfile (e.symm i).1 = w := (Finset.mem_filter.mp (e.symm i).2).2
        dsimp [X]; rw [vecMul_rasEnsemblePMF_map hk (r := r) (m := m) (e.symm i).1]
        have heq_p :
            (fun _ : Fin ((m + 1) * r) ↦ bernoulliPMF (parityBitProb k (weightProfile (e.symm i).1))
              (parityBitProb_nonneg _ (weightProfile_le _))
              (parityBitProb_lt_one hk _ (weightProfile_le _)).le) =
            (fun _ : Fin ((m + 1) * r) ↦
              bernoulliPMF (parityBitProb k w) (parityBitProb_nonneg w hw_le) hρ_lt1.le) := by
          simp_rw [hwu]
        rw [heq_p, PMF.pi_apply]
    have hgal := gallager_list_error_bernoulli_le W₂ (rasEnsemblePMF k r m) X
      (parityBitProb k w) R₁ (parityBitProb_nonneg w hw_le) hρ_lt1.le hL_card hX
    have hex_equiv : ∀ (y' : Fin ((m + 1) * r) → Y) (G : RaSMat k r m),
        (∃ u ∈ L_w w, dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y') ↔
        (∃ i : Fin (L_w w).card,
          dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (X i G) y') := fun y' G ↦
      ⟨fun ⟨u, hu, hle⟩ ↦ ⟨e ⟨u, hu⟩, by dsimp [X]; simpa using hle⟩,
       fun ⟨i, hle⟩ ↦ ⟨(e.symm i).1, (e.symm i).2, hle⟩⟩
    simp_rw [hex_equiv]
    exact hgal.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonpos_left
      (partialErrorExponent_mono_p W₂ (by positivity) hρ_ge hρ_lt1 R₁)
      (neg_nonpos.mpr (Nat.cast_nonneg _))))
  have hW_card : (W_low.card : ℝ) ≤ ((m : ℝ) + 1) *
      (2 : ℝ) ^ (((m : ℝ) + 1) * Real.qaryEntropyBase 2 ((T : ℝ) / ((m : ℝ) + 1))) *
      ((k : ℝ) + 1) ^ T := by
    have hc1 : (W_low.card : ℝ) ≤ ((m : ℝ) + 1) * ((m + 1).choose T : ℝ) * ((k : ℝ) + 1) ^ T :=
      by exact_mod_cast (@lowWeightProfileSet_card_le k m T hT1 hT2)
    have hc2 : ((m + 1).choose T : ℝ) ≤
        (2 : ℝ) ^ (((m : ℝ) + 1) * Real.qaryEntropyBase 2 ((T : ℝ) / ((m : ℝ) + 1))) := by
      have hsph := TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase (q := 2) (n := m + 1)
        (m := T) (by decide) (by omega) (by omega)
      rw [TauCeti.hammingSphereVolume_def] at hsph; simpa using hsph
    exact hc1.trans (by gcongr)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hm1_eq : (m : ℝ) + 1 = (2 : ℝ) ^ Real.logb 2 ((m : ℝ) + 1) :=
    (Real.rpow_logb zero_lt_two (by norm_num) hm1_pos).symm
  have hk1_eq : ((k : ℝ) + 1) ^ T = (2 : ℝ) ^ ((T : ℝ) * Real.logb 2 ((k : ℝ) + 1)) := by
    conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_logb zero_lt_two (by norm_num)
      (by positivity : (0 : ℝ) < (k : ℝ) + 1), ← Real.rpow_mul zero_le_two, mul_comm]
  have hpow_combine :
      (((m : ℝ) + 1) *
          (2 : ℝ) ^ (((m : ℝ) + 1) * Real.qaryEntropyBase 2 ((T : ℝ) / ((m : ℝ) + 1))) *
          ((k : ℝ) + 1) ^ T) *
          (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) * partialErrorExponent W₂ ρ₁ R₁) =
        (2 : ℝ) ^ (-((m : ℝ) + 1) *
          ((r : ℝ) * partialErrorExponent W₂ ρ₁ R₁ -
            Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) -
            Real.qaryEntropyBase 2 ((T : ℝ) / ((m : ℝ) + 1)) -
            (T : ℝ) * Real.logb 2 ((k : ℝ) + 1) / ((m : ℝ) + 1))) := by
    nth_rw 1 [hm1_eq]
    rw [hk1_eq, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
      ← Real.rpow_add zero_lt_two]
    congr 1; push_cast; field_simp [hm1_pos.ne']; ring
  calc _ ≤ ∑ y', (dmcExtend ((m + 1) * r) W₂ 0 y').toReal * ∑ G, (rasEnsemblePMF k r m G).toReal *
          ∑ w ∈ W_low, (if ∃ u ∈ L_w w,
              dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
            then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left (hpt y' G)
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    _ = ∑ w ∈ W_low, ∑ y', (dmcExtend ((m + 1) * r) W₂ 0 y').toReal *
          ∑ G, (rasEnsemblePMF k r m G).toReal * (if ∃ u ∈ L_w w,
              dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
            then (1 : ℝ) else 0) := by
        simp_rw [Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := W_low)]
    _ ≤ ∑ _w ∈ W_low, (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) * partialErrorExponent W₂ ρ₁ R₁) :=
        Finset.sum_le_sum hw_bound
    _ = (W_low.card : ℝ) *
          (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) * partialErrorExponent W₂ ρ₁ R₁) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hW_card (Real.rpow_nonneg zero_le_two _)).trans_eq
        hpow_combine

private lemma highWeight_list_error_le {Y : Type*} [Fintype Y]
    (W₂ : DiscreteChannel (ZMod 2) Y) {k r m : ℕ} (hk : 0 < k) (hr : 0 < r)
    (L : Finset (Fin ((m + 1) * k) → ZMod 2)) (R_list : ℝ)
    (hL : (L.card : ℝ) ≤ (2 : ℝ) ^ ((((m + 1) * k : ℕ) : ℝ) * R_list)) :
    let T := ⌊Real.sqrt ((m : ℝ) + 1)⌋₊
    let η : ℝ := (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T
    let R_T : ℝ := Real.logb 2 (1 + η) + ((k : ℝ) / (r : ℝ)) * R_list
    (∑ y' : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W₂ 0 y').toReal *
        ∑ G : RaSMat k r m, (rasEnsemblePMF k r m G).toReal *
          (if ∃ u ∈ L, T < weightProfileHammingWeight (weightProfile u) ∧
              dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
            then (1 : ℝ) else 0)) ≤
      (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) * partialErrorExponent W₂ (1 / 2) R_T) := by
  classical
  intro T η R_T
  let L_high := L.filter fun u ↦ T < weightProfileHammingWeight (weightProfile u)
  have hη_nn : 0 ≤ η := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact pow_nonneg (div_nonneg (by linarith) (by positivity)) T
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hL_high : (L_high.card : ℝ) * (1 + η) ^ ((m + 1) * r) ≤
      (2 : ℝ) ^ ((((m + 1) * r : ℕ) : ℝ) * R_T) := by
    have hcard : (L_high.card : ℝ) ≤ (2 : ℝ) ^ ((((m + 1) * k : ℕ) : ℝ) * R_list) :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hL
    have h1η : (1 + η) ^ ((m + 1) * r) =
        (2 : ℝ) ^ ((((m + 1) * r : ℕ) : ℝ) * Real.logb 2 (1 + η)) := by
      conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_logb zero_lt_two (by norm_num)
        (by linarith : (0 : ℝ) < 1 + η), ← Real.rpow_mul zero_le_two, mul_comm]
    have hexp : ((((m + 1) * k : ℕ) : ℝ) * R_list) +
        ((((m + 1) * r : ℕ) : ℝ) * Real.logb 2 (1 + η)) =
        (((m + 1) * r : ℕ) : ℝ) * R_T := by
      dsimp [R_T]; push_cast; field_simp [hr_pos.ne']; ring
    calc (L_high.card : ℝ) * (1 + η) ^ ((m + 1) * r)
        ≤ (2 : ℝ) ^ ((((m + 1) * k : ℕ) : ℝ) * R_list) *
            (2 : ℝ) ^ ((((m + 1) * r : ℕ) : ℝ) * Real.logb 2 (1 + η)) := by
          rw [← h1η]; exact mul_le_mul_of_nonneg_right hcard (pow_nonneg (by linarith) _)
      _ = (2 : ℝ) ^ ((((m + 1) * r : ℕ) : ℝ) * R_T) := by
          rw [← Real.rpow_add zero_lt_two, hexp]
  let e := L_high.equivFin
  let X : Fin L_high.card → RaSMat k r m → (Fin ((m + 1) * r) → ZMod 2) :=
    fun i G ↦ (e.symm i).1 ᵥ* G.1
  have hX : ∀ i x,
      (PMF.map (X i) (rasEnsemblePMF k r m) x).toReal ≤
        ((1 / 2 : ℝ) * (1 + η)) ^ ((m + 1) * r) := fun i x ↦ by
    have hT_le : T ≤ weightProfileHammingWeight (weightProfile (e.symm i).1) :=
      (Finset.mem_filter.mp (e.symm i).2).2.le
    dsimp [X]; refine (rasEnsemble_parityProb_le hk (r := r) (m := m) hT_le x).trans_eq ?_
    congr 1; dsimp [η]; ring
  have hgal := gallager_list_error_uniform_upper_le W₂ (rasEnsemblePMF k r m) X hη_nn hL_high hX
  have hex_equiv : ∀ (y' : Fin ((m + 1) * r) → Y) (G : RaSMat k r m),
      (∃ u ∈ L, T < weightProfileHammingWeight (weightProfile u) ∧
        dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y') ↔
      (∃ i : Fin L_high.card,
        dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (X i G) y') := fun y' G ↦
    ⟨fun ⟨u, huL, huT, hle⟩ ↦
      ⟨e ⟨u, Finset.mem_filter.mpr ⟨huL, huT⟩⟩, by dsimp [X]; simpa using hle⟩,
     fun ⟨i, hle⟩ ↦
      have hi := Finset.mem_filter.mp (e.symm i).2; ⟨(e.symm i).1, hi.1, hi.2, hle⟩⟩
  simp_rw [hex_equiv]
  exact hgal

end SectionIVCBounds

/-! ### 3. Asymptotic vanishing of the ensemble zero-codeword list error bound -/

section AsymptoticEnsembleBound

private lemma tendsto_sqrt_succ_atTop :
    Filter.Tendsto (fun m : ℕ ↦ Real.sqrt ((m : ℝ) + 1)) Filter.atTop Filter.atTop :=
  Real.tendsto_sqrt_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))

private lemma tendsto_floor_sqrt_succ_atTop :
    Filter.Tendsto (fun m : ℕ ↦ ⌊Real.sqrt ((m : ℝ) + 1)⌋₊) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr fun N ↦ by
    filter_upwards [Filter.tendsto_atTop.mp tendsto_sqrt_succ_atTop (N : ℝ)] with m hm
    exact Nat.le_floor hm

private lemma tendsto_floor_sqrt_div_succ_zero :
    Filter.Tendsto (fun m : ℕ ↦ (⌊Real.sqrt ((m : ℝ) + 1)⌋₊ : ℝ) / ((m : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_)
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_succ_atTop)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hs : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm1
  have hfl := Nat.floor_le (Real.sqrt_nonneg ((m : ℝ) + 1))
  have hsq := Real.mul_self_sqrt hm1.le
  rw [div_le_div_iff₀ hm1 hs]; nlinarith

private lemma tendsto_logb_succ_div_succ_zero :
    Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1))
      Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  refine squeeze_zero (fun m ↦ div_nonneg (Real.logb_nonneg one_lt_two (by linarith))
      (by positivity)) (fun m ↦ ?_)
    ((tendsto_const_nhds (x := (2 / Real.log 2 : ℝ))).div_atTop tendsto_sqrt_succ_atTop)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hs : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm1
  have hlog_le : Real.log ((m : ℝ) + 1) ≤ 2 * Real.sqrt ((m : ℝ) + 1) := by
    conv_lhs => rw [← Real.sq_sqrt hm1.le, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hs]
  rw [Real.logb, div_div, div_le_div_iff₀ (mul_pos hlog2 hm1) hs]
  have hsq := Real.mul_self_sqrt hm1.le
  calc Real.log ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)
      ≤ (2 * Real.sqrt ((m : ℝ) + 1)) * Real.sqrt ((m : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hlog_le hs.le
    _ = 2 / Real.log 2 * (Real.log 2 * ((m : ℝ) + 1)) := by field_simp [hlog2.ne']; nlinarith

private lemma tendsto_two_rpow_neg_mul_succ_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-((m : ℝ) + 1) * c)) Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [show (fun m : ℕ ↦ (2 : ℝ) ^ (-((m : ℝ) + 1) * c)) =
      fun m : ℕ ↦ Real.exp (-(Real.log 2 * c) * ((m : ℝ) + 1)) from
    funext fun m ↦ by rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring]
  have hm1 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  exact Real.tendsto_exp_atBot.comp ((Filter.tendsto_neg_atTop_atBot.comp
    (Filter.Tendsto.const_mul_atTop (mul_pos hlog2 hc) hm1)).congr fun m ↦ by
      dsimp [Function.comp_def]; ring)

private lemma exists_m0_zero_list_error_le {V Y : Type*} [Fintype V] [Fintype Y]
    {W₁ : DiscreteChannel (ZMod 2) V} {W₂ : DiscreteChannel (ZMod 2) Y} {π₂ : Y → Y}
    (hW₂ : IsOutputSymmetric W₂ π₂) (pU : PMF (ZMod 2)) {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hcap : (k : ℝ) * pmfCondEntropyBase 2 (channelJointPMF pU W₁) < (r : ℝ) * infoCapacity W₂)
    {ε : ℝ} (hε : 0 < ε) :
    let H_uv := pmfCondEntropyBase 2 (channelJointPMF pU W₁)
    let δ := (infoCapacity W₂ - ((k : ℝ) / (r : ℝ)) * H_uv) / (4 * ((k : ℝ) / (r : ℝ)))
    0 < δ ∧ ∃ m₀ : ℕ, 3 ≤ m₀ ∧ ∀ m ≥ m₀,
      ∀ (L : Finset (Fin ((m + 1) * k) → ZMod 2)),
        (0 : Fin ((m + 1) * k) → ZMod 2) ∉ L →
        (L.card : ℝ) ≤ (2 : ℝ) ^ ((((m + 1) * k : ℕ) : ℝ) * (H_uv + 2 * δ)) →
        (∑ y' : Fin ((m + 1) * r) → Y, (dmcExtend ((m + 1) * r) W₂ 0 y').toReal *
          ∑ G : RaSMat k r m, (rasEnsemblePMF k r m G).toReal *
            (if ∃ u ∈ L,
                dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
              then (1 : ℝ) else 0)) ≤ ε := by
  intro H_uv δ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hC₂_pos : 0 < infoCapacity W₂ := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg hk_pos.le (pmfCondEntropyBase_nonneg 2 _)) hcap) hr_pos.le
  have hW₂_ne : W₂ 0 ≠ W₂ 1 := hW₂.infoCapacity_pos_iff.mp hC₂_pos
  have hgap_pos : 0 < infoCapacity W₂ - ((k : ℝ) / (r : ℝ)) * H_uv := sub_pos.mpr <| by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hr_pos]; linarith
  have hδ_pos : 0 < δ := by
    dsimp [δ]; exact div_pos hgap_pos (mul_pos (by norm_num) (div_pos hk_pos hr_pos))
  refine ⟨hδ_pos, ?_⟩
  let ρ₁ : ℝ := 1 / ((k : ℝ) + 1)
  have hρ₁_mem : ρ₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp [ρ₁]; positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hI₁_pos : 0 < partialMutualInfo₀ W₂ ρ₁ := partialMutualInfo₀_pos_of_mem_Ioo W₂ hW₂_ne hρ₁_mem
  let R_star1 : ℝ := partialMutualInfo₀ W₂ ρ₁ / 2
  have hc₁_pos : 0 < partialErrorExponent W₂ ρ₁ R_star1 :=
    partialErrorExponent_pos_of_lt W₂ hρ₁_mem.1.le hρ₁_mem.2 (by dsimp [R_star1]; linarith)
  let R_list : ℝ := H_uv + 2 * δ
  let R_star2 : ℝ := ((k : ℝ) / (r : ℝ)) * R_list +
    (infoCapacity W₂ - ((k : ℝ) / (r : ℝ)) * H_uv) / 4
  have hR_star2_lt : R_star2 < partialMutualInfo₀ W₂ (1 / 2) := by
    rw [← IsOutputSymmetric.infoCapacity_eq_partialMutualInfo₀_half hW₂]
    have h2δ : ((k : ℝ) / (r : ℝ)) * (2 * δ) = (infoCapacity W₂ - ((k : ℝ) / (r : ℝ)) * H_uv) / 2 :=
      by dsimp [δ]; field_simp [hk_pos.ne', hr_pos.ne']; ring
    dsimp [R_star2, R_list]; rw [mul_add, h2δ]; linarith
  have hc₂_pos : 0 < partialErrorExponent W₂ (1 / 2) R_star2 :=
    partialErrorExponent_pos_of_lt W₂ (by norm_num) (by norm_num) hR_star2_lt
  let T : ℕ → ℕ := fun m ↦ ⌊Real.sqrt ((m : ℝ) + 1)⌋₊
  let R₁ : ℕ → ℝ := fun m ↦ ((k * T m : ℕ) : ℝ) / (((m + 1) * r : ℕ) : ℝ)
  have hR₁_zero : Filter.Tendsto R₁ Filter.atTop (nhds 0) := by
    rw [show R₁ = fun m : ℕ ↦ ((k : ℝ) / (r : ℝ)) * ((T m : ℝ) / ((m : ℝ) + 1)) from
      funext fun m ↦ by
        dsimp [R₁]; push_cast; field_simp [hr_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]]
    simpa using (tendsto_const_nhds (x := (k : ℝ) / (r : ℝ))).mul tendsto_floor_sqrt_div_succ_zero
  let E_low : ℕ → ℝ := fun m ↦
    (r : ℝ) * partialErrorExponent W₂ ρ₁ (R₁ m) -
      Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) -
      Real.qaryEntropyBase 2 ((T m : ℝ) / ((m : ℝ) + 1)) -
      (T m : ℝ) * Real.logb 2 ((k : ℝ) + 1) / ((m : ℝ) + 1)
  have hE_low_ev : ∀ᶠ (m : ℕ) in Filter.atTop,
      (r : ℝ) * partialErrorExponent W₂ ρ₁ R_star1 / 2 ≤ E_low m := by
    have h1 : ∀ᶠ (m : ℕ) in Filter.atTop, R₁ m ≤ R_star1 :=
      hR₁_zero.eventually (Iic_mem_nhds (by dsimp [R_star1]; positivity))
    have hqary : Filter.Tendsto (fun m : ℕ ↦ Real.qaryEntropyBase 2 ((T m : ℝ) / ((m : ℝ) + 1)))
        Filter.atTop (nhds 0) := by
      have hcomp := (Real.qaryEntropyBase_continuous 2).continuousAt.tendsto.comp
        tendsto_floor_sqrt_div_succ_zero
      rwa [Real.qaryEntropyBase_zero] at hcomp
    have htlog : Filter.Tendsto
        (fun m : ℕ ↦ (T m : ℝ) * Real.logb 2 ((k : ℝ) + 1) / ((m : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      rw [show (fun m : ℕ ↦ (T m : ℝ) * Real.logb 2 ((k : ℝ) + 1) / ((m : ℝ) + 1)) =
        fun m ↦ ((T m : ℝ) / ((m : ℝ) + 1)) * Real.logb 2 ((k : ℝ) + 1) from funext fun _ ↦ by ring]
      simpa using tendsto_floor_sqrt_div_succ_zero.mul
        (tendsto_const_nhds (x := Real.logb 2 ((k : ℝ) + 1)))
    have hnoise : Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) +
        Real.qaryEntropyBase 2 ((T m : ℝ) / ((m : ℝ) + 1)) +
        (T m : ℝ) * Real.logb 2 ((k : ℝ) + 1) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_logb_succ_div_succ_zero.add hqary).add htlog
    have h2 : ∀ᶠ (m : ℕ) in Filter.atTop,
        Real.logb 2 ((m : ℝ) + 1) / ((m : ℝ) + 1) +
        Real.qaryEntropyBase 2 ((T m : ℝ) / ((m : ℝ) + 1)) +
        (T m : ℝ) * Real.logb 2 ((k : ℝ) + 1) / ((m : ℝ) + 1) ≤
        (r : ℝ) * partialErrorExponent W₂ ρ₁ R_star1 / 2 :=
      hnoise.eventually (Iic_mem_nhds (div_pos (mul_pos hr_pos hc₁_pos) (by norm_num)))
    filter_upwards [h1, h2] with m hm1 hm2
    have hmul : (r : ℝ) * partialErrorExponent W₂ ρ₁ R_star1 ≤
        (r : ℝ) * partialErrorExponent W₂ ρ₁ (R₁ m) := mul_le_mul_of_nonneg_left
      (partialErrorExponent_anti_R W₂ hρ₁_mem.1.le hρ₁_mem.2.le hm1) hr_pos.le
    dsimp [E_low]; linarith
  let η : ℕ → ℝ := fun m ↦ (((k : ℝ) - 1) / ((k : ℝ) + 1)) ^ T m
  let R_T : ℕ → ℝ := fun m ↦ Real.logb 2 (1 + η m) + ((k : ℝ) / (r : ℝ)) * R_list
  have hη_zero : Filter.Tendsto η Filter.atTop (nhds 0) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by linarith) (by positivity))
      ((div_lt_one (by positivity)).mpr (by linarith))).comp tendsto_floor_sqrt_succ_atTop
  have hlog_η_zero : Filter.Tendsto (fun m ↦ Real.logb 2 (1 + η m)) Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) 1 := by
      simpa [Real.logb] using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).div_const _
    simpa [Function.comp_def, Real.logb_one] using
      hcont.tendsto.comp (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hη_zero)
  have hR_T_ev : ∀ᶠ (m : ℕ) in Filter.atTop, R_T m ≤ R_star2 := by
    filter_upwards [hlog_η_zero.eventually
      (Iic_mem_nhds (by positivity : (0 : ℝ) < (infoCapacity W₂ - ((k : ℝ) / (r : ℝ)) * H_uv) / 4))]
      with m hm
    dsimp [R_T, R_star2]; linarith
  have hlow_ev : ∀ᶠ (m : ℕ) in Filter.atTop, (2 : ℝ) ^ (-((m : ℝ) + 1) * E_low m) ≤ ε / 2 := by
    have ht := (tendsto_two_rpow_neg_mul_succ_zero
      (c := (r : ℝ) * partialErrorExponent W₂ ρ₁ R_star1 / 2)
      (div_pos (mul_pos hr_pos hc₁_pos) (by norm_num))).eventually (Iic_mem_nhds (half_pos hε))
    filter_upwards [hE_low_ev, ht] with m hmE hmt
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)).trans hmt
  have hhigh_ev : ∀ᶠ (m : ℕ) in Filter.atTop,
      (2 : ℝ) ^ (-(((m + 1) * r : ℕ) : ℝ) * partialErrorExponent W₂ (1 / 2) (R_T m)) ≤ ε / 2 := by
    have ht := (tendsto_two_rpow_neg_mul_succ_zero
      (c := (r : ℝ) * partialErrorExponent W₂ (1 / 2) R_star2)
      (mul_pos hr_pos hc₂_pos)).eventually (Iic_mem_nhds (half_pos hε))
    filter_upwards [hR_T_ev, ht] with m hmR hmt
    have hmul : (r : ℝ) * partialErrorExponent W₂ (1 / 2) R_star2 ≤
        (r : ℝ) * partialErrorExponent W₂ (1 / 2) (R_T m) := mul_le_mul_of_nonneg_left
      (partialErrorExponent_anti_R W₂ (p := 1 / 2) (by norm_num) (by norm_num) hmR) hr_pos.le
    have hmul2 : ((m : ℝ) + 1) * ((r : ℝ) * partialErrorExponent W₂ (1 / 2) R_star2) ≤
        ((m : ℝ) + 1) * ((r : ℝ) * partialErrorExponent W₂ (1 / 2) (R_T m)) :=
      mul_le_mul_of_nonneg_left hmul (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)).trans hmt
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 3).and (hlow_ev.and hhigh_ev))
  refine ⟨m₀, (hm₀ m₀ le_rfl).1, fun m hm L h0L hLcard ↦ ?_⟩
  obtain ⟨hm3, hmlow, hmhigh⟩ := hm₀ m hm
  have hsplit : ∀ (y' : Fin ((m + 1) * r) → Y) (G : RaSMat k r m),
      (if ∃ u ∈ L, dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
        then (1 : ℝ) else 0) ≤
      (if ∃ u : Fin ((m + 1) * k) → ZMod 2,
          u ≠ 0 ∧ weightProfileHammingWeight (weightProfile u) ≤ T m ∧
          dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
        then (1 : ℝ) else 0) +
      (if ∃ u ∈ L, T m < weightProfileHammingWeight (weightProfile u) ∧
          dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
        then (1 : ℝ) else 0) := fun y' G ↦ by
    by_cases h1 : ∃ u : Fin ((m + 1) * k) → ZMod 2, u ≠ 0 ∧
        weightProfileHammingWeight (weightProfile u) ≤ T m ∧
        dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
    · simp only [h1, ite_true]; split_ifs <;> norm_num
    · by_cases h2 : ∃ u ∈ L, T m < weightProfileHammingWeight (weightProfile u) ∧
          dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
      · simp only [h1, h2, ite_true, ite_false]; split_ifs <;> norm_num
      · have h0 : ¬ ∃ u ∈ L,
            dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y' := by
          rintro ⟨u, huL, hle⟩
          by_cases huT : weightProfileHammingWeight (weightProfile u) ≤ T m
          · exact h1 ⟨u, fun h0' ↦ h0L (h0' ▸ huL), huT, hle⟩
          · exact h2 ⟨u, huL, lt_of_not_ge huT, hle⟩
        simp only [h1, h2, h0, ite_false, add_zero, le_rfl]
  refine le_trans ?_ ((add_le_add (lowWeight_list_error_le W₂ hk hr hm3)
    (highWeight_list_error_le W₂ hk hr L R_list hLcard)).trans (by linarith))
  calc _ ≤ ∑ y', (dmcExtend ((m + 1) * r) W₂ 0 y').toReal * ∑ G, (rasEnsemblePMF k r m G).toReal *
          ((if ∃ u : Fin ((m + 1) * k) → ZMod 2,
              u ≠ 0 ∧ weightProfileHammingWeight (weightProfile u) ≤ T m ∧
              dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
            then (1 : ℝ) else 0) +
           (if ∃ u ∈ L, T m < weightProfileHammingWeight (weightProfile u) ∧
              dmcExtend ((m + 1) * r) W₂ 0 y' ≤ dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.1) y'
            then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun y' _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left (hsplit y' G)
            ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    _ = _ := by
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]; dsimp [T]

end AsymptoticEnsembleBound

/-! ### 4. Main Block RaS Coding Theorem (Theorem 1) and Corollaries 1–4 -/

section MainBlockTheorems

/-- For any BIOS channel `W`, conditional entropy under a uniform binary input satisfies
`H(U | V) = 1 - C(W)`. -/
theorem pmfCondEntropyBase_uniform_bios_eq {V : Type*} [Fintype V]
    {W : DiscreteChannel (ZMod 2) V} {π : V → V} (hW : IsOutputSymmetric W π) :
    pmfCondEntropyBase 2 (channelJointPMF (PMF.uniformFintype (ZMod 2)) W) =
      1 - infoCapacity W := by
  have hmi := channelMutualInfo_eq_sub_pmfCondEntropyBase (PMF.uniformFintype (ZMod 2)) W
  rw [pmfEntropyBase_uniform_zmod2, ← hW.infoCapacity_eq_channelMutualInfo_uniformFintype] at hmi
  linarith

private lemma exists_le_of_sum_pmf_mul_le {α : Type*} [Fintype α]
    (μ : PMF α) (f : α → ℝ) {c : ℝ} (hsum : ∑ a : α, (μ a).toReal * f a ≤ c) :
    ∃ a : α, f a ≤ c := by
  by_contra hno; push Not at hno
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : α, 0 < (μ a₀).toReal := by
    by_contra h0; push Not at h0
    have hz : ∀ a : α, (μ a).toReal = 0 := fun a ↦ le_antisymm (h0 a) ENNReal.toReal_nonneg
    have h1 := μ.sum_toReal_eq_one; simp [hz] at h1
  have hlt : ∑ a : α, (μ a).toReal * c < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hno a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hno a₀) ha₀⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hlt; linarith

private lemma pmf_pi_channelJointPMF_toReal {V : Type*}
    (K : ℕ) (pU : PMF (ZMod 2)) (W₁ : DiscreteChannel (ZMod 2) V)
    (u : Fin K → ZMod 2) (v : Fin K → V) :
    (PMF.pi (fun _ : Fin K ↦ channelJointPMF pU W₁) (fun i ↦ (u i, v i))).toReal =
      (PMF.pi (fun _ : Fin K ↦ pU) u).toReal * (dmcExtend K W₁ u v).toReal := by
  rw [← ENNReal.toReal_mul]; congr 1
  rw [PMF.pi_apply, PMF.pi_apply, dmcExtend_apply, PMF.pi_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ channelJointPMF_apply pU W₁ (u i) (v i)

private lemma sum_ras_fubini {Y : Type*} [Fintype Y] {k r m : ℕ}
    (w : (Fin ((m + 1) * r) → Y) → ℝ)
    (P : (Fin ((m + 1) * r) → Y) → RaSMat k r m → ℝ) :
    (∑ G, (rasEnsemblePMF k r m G).toReal * ∑ y', w y' * P y' G) =
      ∑ y', w y' * ∑ G, (rasEnsemblePMF k r m G).toReal * P y' G := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun G _ ↦ by ring

private lemma condFer_twoStep_bound {V Y : Type*} [Fintype V] [Fintype Y]
    {W₁ : DiscreteChannel (ZMod 2) V} {W₂ : DiscreteChannel (ZMod 2) Y}
    {π₂ : Y → Y} (hW₂ : IsOutputSymmetric W₂ π₂) (pU : PMF (ZMod 2)) (δ : ℝ)
    {K M : ℕ} (G : Matrix (Fin K) (Fin M) (ZMod 2)) (u : Fin K → ZMod 2) :
    (PMF.pi (fun _ : Fin K ↦ pU) u).toReal *
        condFer W₁ W₂ G (twoStepListDecoder K M W₁ W₂ pU δ G) u ≤
      (∑ v : Fin K → V,
        (jointTypicalSet K (channelJointPMF pU W₁) δ).indicator (fun z ↦
          (PMF.pi (fun _ : Fin K ↦ channelJointPMF pU W₁) (fun i ↦ (z.1 i, z.2 i))).toReal *
            ∑ y' : Fin M → Y, (dmcExtend M W₂ 0 y').toReal *
              (if ∃ u_diff ∈ shiftedTypicalList K W₁ pU δ z.1 z.2,
                  dmcExtend M W₂ 0 y' ≤ dmcExtend M W₂ (u_diff ᵥ* G) y'
                then (1 : ℝ) else 0)) (u, v)) +
      ∑ v : Fin K → V,
        (jointTypicalSet K (channelJointPMF pU W₁) δ)ᶜ.indicator (fun z ↦
          (PMF.pi (fun _ : Fin K ↦ channelJointPMF pU W₁)
            (fun i ↦ (z.1 i, z.2 i))).toReal) (u, v) := by
  classical
  let q := channelJointPMF pU W₁
  rw [condFer_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  by_cases huv : (u, v) ∈ jointTypicalSet K q δ
  · have hsum_y : (∑ y : Fin M → Y, if twoStepListDecoder K M W₁ W₂ pU δ G v y = u then (0 : ℝ)
          else (dmcExtend K W₁ u v).toReal * (dmcExtend M W₂ (u ᵥ* G) y).toReal) =
        (dmcExtend K W₁ u v).toReal * ∑ y : Fin M → Y,
          if twoStepListDecoder K M W₁ W₂ pU δ G v y = u then (0 : ℝ)
          else (dmcExtend M W₂ (u ᵥ* G) y).toReal := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
    rw [hsum_y, ← mul_assoc, ← pmf_pi_channelJointPMF_toReal, Set.indicator_of_mem huv,
      Set.indicator_of_notMem (not_not.mpr huv), add_zero]
    exact mul_le_mul_of_nonneg_left
      (sum_dmcExtend_twoStepListDecoder_le hW₂ pU δ G huv) ENNReal.toReal_nonneg
  · have hsum_y : (∑ y : Fin M → Y, if twoStepListDecoder K M W₁ W₂ pU δ G v y = u then (0 : ℝ)
          else (dmcExtend K W₁ u v).toReal * (dmcExtend M W₂ (u ᵥ* G) y).toReal) ≤
        (dmcExtend K W₁ u v).toReal := by
      refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq
        (by rw [← Finset.mul_sum, (dmcExtend M W₂ (u ᵥ* G)).sum_toReal_eq_one, mul_one])
      split_ifs <;> [exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg; exact le_rfl]
    rw [Set.indicator_of_notMem huv, Set.indicator_of_mem huv, zero_add,
      pmf_pi_channelJointPMF_toReal]
    exact mul_le_mul_of_nonneg_left hsum_y ENNReal.toReal_nonneg

private lemma ensemble_sum_listTerm_le {V : Type*} [Fintype V]
    (W₁ : DiscreteChannel (ZMod 2) V) (pU : PMF (ZMod 2)) (ε : ℝ) {k r m : ℕ}
    (f : RaSMat k r m → (Fin ((m + 1) * k) → ZMod 2) → (Fin ((m + 1) * k) → V) → ℝ)
    (hpt : ∀ (u : Fin ((m + 1) * k) → ZMod 2) (v : Fin ((m + 1) * k) → V),
      (∑ G : RaSMat k r m, (rasEnsemblePMF k r m G).toReal * f G u v) ≤
        (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ channelJointPMF pU W₁)
          (fun i ↦ (u i, v i))).toReal * (ε / 2)) :
    (∑ G : RaSMat k r m, (rasEnsemblePMF k r m G).toReal *
      ∑ u : Fin ((m + 1) * k) → ZMod 2, ∑ v : Fin ((m + 1) * k) → V, f G u v) ≤ ε / 2 := by
  have hsum_q : (∑ u : Fin ((m + 1) * k) → ZMod 2, ∑ v : Fin ((m + 1) * k) → V,
      (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ channelJointPMF pU W₁)
        (fun i ↦ (u i, v i))).toReal) = 1 := by
    calc _ = ∑ u : Fin ((m + 1) * k) → ZMod 2,
            (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal *
              ∑ v : Fin ((m + 1) * k) → V, (dmcExtend ((m + 1) * k) W₁ u v).toReal :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ ↦
              pmf_pi_channelJointPMF_toReal ((m + 1) * k) pU W₁ u v
      _ = ∑ u : Fin ((m + 1) * k) → ZMod 2, (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU) u).toReal :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [(dmcExtend ((m + 1) * k) W₁ u).sum_toReal_eq_one, mul_one]
      _ = 1 := (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ pU)).sum_toReal_eq_one
  calc _ = ∑ u : Fin ((m + 1) * k) → ZMod 2, ∑ v : Fin ((m + 1) * k) → V,
          ∑ G : RaSMat k r m, (rasEnsemblePMF k r m G).toReal * f G u v := by
        calc _ = ∑ G : RaSMat k r m, ∑ u : Fin ((m + 1) * k) → ZMod 2,
                ∑ v : Fin ((m + 1) * k) → V, (rasEnsemblePMF k r m G).toReal * f G u v :=
              Finset.sum_congr rfl fun G _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ Finset.mul_sum _ _ _
          _ = ∑ u : Fin ((m + 1) * k) → ZMod 2, ∑ G : RaSMat k r m,
                ∑ v : Fin ((m + 1) * k) → V, (rasEnsemblePMF k r m G).toReal * f G u v :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ ≤ ∑ u : Fin ((m + 1) * k) → ZMod 2, ∑ v : Fin ((m + 1) * k) → V,
          (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ channelJointPMF pU W₁)
            (fun i ↦ (u i, v i))).toReal * (ε / 2) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpt u v
    _ = (∑ u : Fin ((m + 1) * k) → ZMod 2, ∑ v : Fin ((m + 1) * k) → V,
          (PMF.pi (fun _ : Fin ((m + 1) * k) ↦ channelJointPMF pU W₁)
            (fun i ↦ (u i, v i))).toReal) * (ε / 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ε / 2 := by rw [hsum_q, one_mul]

private lemma ensemble_fer_twoStepListDecoder_le {V Y : Type*} [Fintype V] [Fintype Y]
    {W₁ : DiscreteChannel (ZMod 2) V} {W₂ : DiscreteChannel (ZMod 2) Y}
    {π₂ : Y → Y} (hW₂ : IsOutputSymmetric W₂ π₂) (pU : PMF (ZMod 2))
    {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hcap : (k : ℝ) * pmfCondEntropyBase 2 (channelJointPMF pU W₁) < (r : ℝ) * infoCapacity W₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ m ≥ m₀,
      ∑ G : RaSMat k r m,
        (rasEnsemblePMF k r m G).toReal * fer W₁ W₂ pU G.1
          (twoStepListDecoder ((m + 1) * k) ((m + 1) * r) W₁ W₂ pU δ G.1) ≤ ε := by
  classical
  obtain ⟨hδ_pos, m₀_list, _, hm₀_list⟩ :=
    exists_m0_zero_list_error_le hW₂ pU hk hr hcap (half_pos hε)
  set δ := (infoCapacity W₂ -
      ((k : ℝ) / (r : ℝ)) * pmfCondEntropyBase 2 (channelJointPMF pU W₁)) /
    (4 * ((k : ℝ) / (r : ℝ)))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((jointTypical_compl_tendsto_zero pU W₁ hδ_pos).eventually (Iic_mem_nhds (half_pos hε)))
  refine ⟨max m₀_list K₀, δ, hδ_pos, fun m hm ↦ ?_⟩
  have hm_list : m₀_list ≤ m := (le_max_left _ _).trans hm
  have hK_ge : K₀ ≤ (m + 1) * k :=
    (le_max_right m₀_list K₀).trans (hm.trans (le_trans (Nat.le_succ m)
      (Nat.le_mul_of_pos_right _ hk)))
  let K := (m + 1) * k; let M := (m + 1) * r; let q := channelJointPMF pU W₁
  let listTerm : RaSMat k r m → (Fin K → ZMod 2) → (Fin K → V) → ℝ := fun G u v ↦
    (jointTypicalSet K q δ).indicator (fun z ↦
      (PMF.pi (fun _ : Fin K ↦ q) (fun i ↦ (z.1 i, z.2 i))).toReal *
        ∑ y' : Fin M → Y, (dmcExtend M W₂ 0 y').toReal *
          (if ∃ u_diff ∈ shiftedTypicalList K W₁ pU δ z.1 z.2,
              dmcExtend M W₂ 0 y' ≤ dmcExtend M W₂ (u_diff ᵥ* G.1) y'
            then (1 : ℝ) else 0)) (u, v)
  let tailSum : ℝ := ∑ z : (Fin K → ZMod 2) × (Fin K → V),
    (jointTypicalSet K q δ)ᶜ.indicator
      (fun z ↦ (PMF.pi (fun _ : Fin K ↦ q) (fun i ↦ (z.1 i, z.2 i))).toReal) z
  have hfer_le : ∀ G : RaSMat k r m,
      fer W₁ W₂ pU G.1 (twoStepListDecoder K M W₁ W₂ pU δ G.1) ≤
        (∑ u, ∑ v, listTerm G u v) + tailSum := fun G ↦ by
    rw [fer_def, show tailSum = ∑ u : Fin K → ZMod 2, ∑ v : Fin K → V,
        (jointTypicalSet K q δ)ᶜ.indicator (fun z ↦
          (PMF.pi (fun _ : Fin K ↦ q) (fun i ↦ (z.1 i, z.2 i))).toReal) (u, v) from
        Fintype.sum_prod_type _, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u _ ↦ condFer_twoStep_bound hW₂ pU δ G.1 u
  have hpt_avg : ∀ u v, (∑ G, (rasEnsemblePMF k r m G).toReal * listTerm G u v) ≤
      (PMF.pi (fun _ : Fin K ↦ q) (fun i ↦ (u i, v i))).toReal * (ε / 2) := fun u v ↦ by
    by_cases huv : (u, v) ∈ jointTypicalSet K q δ
    · simp only [listTerm, Set.indicator_of_mem huv]
      rw [Finset.sum_congr rfl fun G _ ↦ mul_left_comm ((rasEnsemblePMF k r m G).toReal) _ _,
        ← Finset.mul_sum, sum_ras_fubini]
      exact mul_le_mul_of_nonneg_left
        (hm₀_list m hm_list (shiftedTypicalList K W₁ pU δ u v)
          (zero_notMem_shiftedTypicalList K W₁ pU δ u v)
          (card_shiftedTypicalList_le K W₁ pU δ u v))
        ENNReal.toReal_nonneg
    · simp only [listTerm, Set.indicator_of_notMem huv, mul_zero, Finset.sum_const_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (half_pos hε).le
  have hlist_le := ensemble_sum_listTerm_le W₁ pU ε listTerm hpt_avg
  calc ∑ G, (rasEnsemblePMF k r m G).toReal *
          fer W₁ W₂ pU G.1 (twoStepListDecoder K M W₁ W₂ pU δ G.1)
      ≤ ∑ G, (rasEnsemblePMF k r m G).toReal * ((∑ u, ∑ v, listTerm G u v) + tailSum) :=
        Finset.sum_le_sum fun G _ ↦ mul_le_mul_of_nonneg_left (hfer_le G) ENNReal.toReal_nonneg
    _ = (∑ G, (rasEnsemblePMF k r m G).toReal * ∑ u, ∑ v, listTerm G u v) +
          (∑ G, (rasEnsemblePMF k r m G).toReal) * tailSum := by
        rw [Finset.sum_congr rfl fun G _ ↦ mul_add _ _ _, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ ε / 2 + 1 * (ε / 2) := by
        rw [(rasEnsemblePMF k r m).sum_toReal_eq_one]
        exact add_le_add hlist_le (mul_le_mul_of_nonneg_left (hK₀ K hK_ge) zero_le_one)
    _ = ε := by ring

/-- **Theorem 1**: for positive integers `k < n` satisfying
`k * H(U | V) < (n - k) * C(W₂)`, and any `ε > 0`, for all sufficiently large `m` there exists a
block RaS generator matrix `G` of size `(m + 1)k × (m + 1)(n - k)` and a decoder achieving
`fer W₁ W₂ pU G dec ≤ ε`. -/
theorem theorem_for_block_code {V Y : Type*} [Fintype V] [Fintype Y]
    {W₁ : DiscreteChannel (ZMod 2) V} {W₂ : DiscreteChannel (ZMod 2) Y}
    {π₂ : Y → Y} (hW₂ : IsOutputSymmetric W₂ π₂) (pU : PMF (ZMod 2))
    {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hcap : (k : ℝ) * pmfCondEntropyBase 2 (channelJointPMF pU W₁) <
      ((n - k : ℕ) : ℝ) * infoCapacity W₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * (n - k))) (ZMod 2),
        IsRaSBlockMatrix k (n - k) m G ∧
        ∃ dec : (Fin ((m + 1) * k) → V) → (Fin ((m + 1) * (n - k)) → Y) →
          (Fin ((m + 1) * k) → ZMod 2),
          fer W₁ W₂ pU G dec ≤ ε := by
  have hr : 0 < n - k := Nat.sub_pos_of_lt hkn
  obtain ⟨m₀, δ, _, hm₀⟩ := ensemble_fer_twoStepListDecoder_le hW₂ pU hk hr hcap hε
  refine ⟨m₀, fun m hm ↦ ?_⟩
  obtain ⟨G, hG⟩ := exists_le_of_sum_pmf_mul_le (rasEnsemblePMF k (n - k) m)
    (fun G ↦ fer W₁ W₂ pU G.1
      (twoStepListDecoder ((m + 1) * k) ((m + 1) * (n - k)) W₁ W₂ pU δ G.1))
    (hm₀ m hm)
  exact ⟨G.1, G.2, twoStepListDecoder ((m + 1) * k) ((m + 1) * (n - k)) W₁ W₂ pU δ G.1, hG⟩

/-- **Theorem 1 (BER & FER form)**: under the hypotheses of `theorem_for_block_code`, the same
matrix and decoder simultaneously satisfy `fer ≤ ε` and `ber ≤ ε`. -/
theorem theorem_for_block_code_ber {V Y : Type*} [Fintype V] [Fintype Y]
    {W₁ : DiscreteChannel (ZMod 2) V} {W₂ : DiscreteChannel (ZMod 2) Y}
    {π₂ : Y → Y} (hW₂ : IsOutputSymmetric W₂ π₂) (pU : PMF (ZMod 2))
    {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hcap : (k : ℝ) * pmfCondEntropyBase 2 (channelJointPMF pU W₁) <
      ((n - k : ℕ) : ℝ) * infoCapacity W₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * (n - k))) (ZMod 2),
        IsRaSBlockMatrix k (n - k) m G ∧
        ∃ dec : (Fin ((m + 1) * k) → V) → (Fin ((m + 1) * (n - k)) → Y) →
          (Fin ((m + 1) * k) → ZMod 2),
          fer W₁ W₂ pU G dec ≤ ε ∧ ber W₁ W₂ pU G dec ≤ ε := by
  obtain ⟨m₀, hm₀⟩ := theorem_for_block_code hW₂ pU hk hkn hcap hε
  refine ⟨m₀, fun m hm ↦ ?_⟩
  obtain ⟨G, hG, dec, hfer⟩ := hm₀ m hm
  exact ⟨G, hG, dec, hfer, (ber_le_fer (Nat.mul_pos (Nat.succ_pos m) hk) W₁ W₂ pU G dec).trans hfer⟩

/-- **Theorem 1 (ratio form)**: exact statement matching `k / (n - k) < C(W₂) / H(U | V)` when
`0 < H(U | V)`. -/
theorem theorem_for_block_code_ratio {V Y : Type*} [Fintype V] [Fintype Y]
    {W₁ : DiscreteChannel (ZMod 2) V} {W₂ : DiscreteChannel (ZMod 2) Y}
    {π₂ : Y → Y} (hW₂ : IsOutputSymmetric W₂ π₂) (pU : PMF (ZMod 2))
    {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hH : 0 < pmfCondEntropyBase 2 (channelJointPMF pU W₁))
    (hcap : (k : ℝ) / ((n - k : ℕ) : ℝ) <
      infoCapacity W₂ / pmfCondEntropyBase 2 (channelJointPMF pU W₁))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * (n - k))) (ZMod 2),
        IsRaSBlockMatrix k (n - k) m G ∧
        ∃ dec : (Fin ((m + 1) * k) → V) → (Fin ((m + 1) * (n - k)) → Y) →
          (Fin ((m + 1) * k) → ZMod 2),
          fer W₁ W₂ pU G dec ≤ ε ∧ ber W₁ W₂ pU G dec ≤ ε := by
  have hr : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkn)
  rw [div_lt_div_iff₀ hr hH] at hcap
  exact theorem_for_block_code_ber hW₂ pU hk hkn (by linarith) hε

/-- **Corollary 1 (Source coding)**: taking `W₁ = BEC(1)` and `W₂` noiseless, the block RaS
ensemble achieves the source entropy `H(U)` whenever `H(U) < (n - k) / k`. -/
theorem corollary_source_coding (pU : PMF (ZMod 2)) {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hrate : pmfEntropyBase 2 pU < ((n - k : ℕ) : ℝ) / (k : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * (n - k))) (ZMod 2),
        IsRaSBlockMatrix k (n - k) m G ∧
        ∃ dec : (Fin ((m + 1) * k) → Option (ZMod 2)) → (Fin ((m + 1) * (n - k)) → ZMod 2) →
          (Fin ((m + 1) * k) → ZMod 2),
          fer (becZMod2 1 zero_le_one le_rfl) noiselessZMod2Channel pU G dec ≤ ε ∧
          ber (becZMod2 1 zero_le_one le_rfl) noiselessZMod2Channel pU G dec ≤ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcap : (k : ℝ) *
      pmfCondEntropyBase 2 (channelJointPMF pU (becZMod2 1 zero_le_one le_rfl)) <
      ((n - k : ℕ) : ℝ) * infoCapacity noiselessZMod2Channel := by
    rw [pmfCondEntropyBase_becZMod2_one, infoCapacity_noiselessZMod2Channel, mul_one]
    exact (lt_div_iff₀' hk_pos).mp hrate
  exact theorem_for_block_code_ber isOutputSymmetric_noiselessZMod2Channel pU hk hkn hcap hε

/-- **Corollary 2 (Channel coding)**: taking `W₁ = W₂ = W` and uniform binary source `U`, the
block RaS ensemble achieves channel capacity `C(W)` whenever `k / n < C(W)`. -/
theorem corollary_channel_coding {V : Type*} [Fintype V]
    {W : DiscreteChannel (ZMod 2) V} {π : V → V} (hW : IsOutputSymmetric W π)
    {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hrate : (k : ℝ) / (n : ℝ) < infoCapacity W) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * (n - k))) (ZMod 2),
        IsRaSBlockMatrix k (n - k) m G ∧
        ∃ dec : (Fin ((m + 1) * k) → V) → (Fin ((m + 1) * (n - k)) → V) →
          (Fin ((m + 1) * k) → ZMod 2),
          fer W W (PMF.uniformFintype (ZMod 2)) G dec ≤ ε ∧
          ber W W (PMF.uniformFintype (ZMod 2)) G dec ≤ ε := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans hk hkn)
  have hlt := (div_lt_iff₀ hn_pos).mp hrate
  have hcap : (k : ℝ) *
      pmfCondEntropyBase 2 (channelJointPMF (PMF.uniformFintype (ZMod 2)) W) <
      ((n - k : ℕ) : ℝ) * infoCapacity W := by
    rw [pmfCondEntropyBase_uniform_bios_eq hW, Nat.cast_sub hkn.le]
    linarith
  exact theorem_for_block_code_ber hW (PMF.uniformFintype (ZMod 2)) hk hkn hcap hε

/-- **Corollary 3 (Joint source-channel coding, )**: taking `W₁ = BEC(1)`
and `W₂ = W` with `0 < C(W)`, the block RaS ensemble achieves the LMTR `H(U) / C(W)` whenever
`H(U) / C(W) < (n - k) / k`. -/
theorem corollary_JSCC {Y : Type*} [Fintype Y]
    {W : DiscreteChannel (ZMod 2) Y} {π : Y → Y} (hW : IsOutputSymmetric W π)
    (pU : PMF (ZMod 2)) {k n : ℕ} (hk : 0 < k) (hkn : k < n) (hC : 0 < infoCapacity W)
    (hratio : pmfEntropyBase 2 pU / infoCapacity W < ((n - k : ℕ) : ℝ) / (k : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * (n - k))) (ZMod 2),
        IsRaSBlockMatrix k (n - k) m G ∧
        ∃ dec : (Fin ((m + 1) * k) → Option (ZMod 2)) → (Fin ((m + 1) * (n - k)) → Y) →
          (Fin ((m + 1) * k) → ZMod 2),
          fer (becZMod2 1 zero_le_one le_rfl) W pU G dec ≤ ε ∧
          ber (becZMod2 1 zero_le_one le_rfl) W pU G dec ≤ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcap : (k : ℝ) *
      pmfCondEntropyBase 2 (channelJointPMF pU (becZMod2 1 zero_le_one le_rfl)) <
      ((n - k : ℕ) : ℝ) * infoCapacity W := by
    rw [pmfCondEntropyBase_becZMod2_one]
    rw [div_lt_div_iff₀ hC hk_pos] at hratio
    linarith
  exact theorem_for_block_code_ber hW pU hk hkn hcap hε

private lemma dmcExtend_noiselessZMod2Channel_zero_apply {M : ℕ} (y' : Fin M → ZMod 2) :
    dmcExtend M noiselessZMod2Channel 0 y' = if y' = 0 then 1 else 0 := by
  rw [dmcExtend_apply, PMF.pi_apply]
  by_cases hy : y' = 0
  · subst hy; simp [noiselessZMod2Channel_apply, PMF.pure_apply]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    simp only [hy, ite_false]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Pi.zero_apply, noiselessZMod2Channel_apply, PMF.pure_apply]
    split_ifs with h
    · exact absurd h hi
    · rfl

private lemma zeroTypTail_eq_jointTypical_compl {V : Type*} [Fintype V]
    {W : DiscreteChannel (ZMod 2) V} {π : V → V} (hW : IsOutputSymmetric W π)
    (K : ℕ) (δ : ℝ) :
    (∑ v' : Fin K → V,
        (jointTypicalSet K (channelJointPMF (PMF.uniformFintype (ZMod 2)) W) δ)ᶜ.indicator
          (fun z : (Fin K → ZMod 2) × (Fin K → V) ↦ (dmcExtend K W 0 z.2).toReal) (0, v')) =
      ∑ z : (Fin K → ZMod 2) × (Fin K → V),
        (jointTypicalSet K (channelJointPMF (PMF.uniformFintype (ZMod 2)) W) δ)ᶜ.indicator
          (fun z ↦ (PMF.pi (fun _ : Fin K ↦
            channelJointPMF (PMF.uniformFintype (ZMod 2)) W) (fun i ↦ (z.1 i, z.2 i))).toReal)
          z := by
  let pU := PMF.uniformFintype (ZMod 2)
  let q := channelJointPMF pU W
  have hsingle : ∀ u : Fin K → ZMod 2,
      (∑ v : Fin K → V, (jointTypicalSet K q δ)ᶜ.indicator
        (fun z : (Fin K → ZMod 2) × (Fin K → V) ↦ (dmcExtend K W u z.2).toReal) (u, v)) =
      ∑ v' : Fin K → V, (jointTypicalSet K q δ)ᶜ.indicator
        (fun z : (Fin K → ZMod 2) × (Fin K → V) ↦ (dmcExtend K W 0 z.2).toReal) (0, v') :=
    fun u ↦ by
      let e := outputSymBlockEquiv hW.involutive u
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hinv : outputSymBlockAct π u (e v) = v := by
        simpa [e] using outputSymBlockAct_involutive hW.involutive u v
      have hm : (u, e v) ∈ jointTypicalSet K q δ ↔ (0, v) ∈ jointTypicalSet K q δ := by
        have h' := mem_jointTypicalSet_zero_outputSymBlockAct_iff hW K δ u (e v)
        rwa [hinv] at h'
      have hd : dmcExtend K W u (e v) = dmcExtend K W 0 v := by
        simpa [hinv] using hW.dmcExtend_apply_eq_zero_act K u (e v)
      by_cases h : (0, v) ∈ jointTypicalSet K q δ
      · rw [Set.indicator_of_notMem (show (u, e v) ∉ (jointTypicalSet K q δ)ᶜ from
            not_not.mpr (hm.mpr h)),
          Set.indicator_of_notMem (show (0, v) ∉ (jointTypicalSet K q δ)ᶜ from not_not.mpr h)]
      · rw [Set.indicator_of_mem (show (u, e v) ∈ (jointTypicalSet K q δ)ᶜ from
            fun hm' ↦ h (hm.mp hm')),
          Set.indicator_of_mem (show (0, v) ∈ (jointTypicalSet K q δ)ᶜ from h), hd]
  rw [Fintype.sum_prod_type]
  calc _ = (∑ u : Fin K → ZMod 2, (PMF.pi (fun _ : Fin K ↦ pU) u).toReal) *
          ∑ v' : Fin K → V, (jointTypicalSet K q δ)ᶜ.indicator
            (fun z : (Fin K → ZMod 2) × (Fin K → V) ↦ (dmcExtend K W 0 z.2).toReal) (0, v') := by
          rw [(PMF.pi (fun _ : Fin K ↦ pU)).sum_toReal_eq_one, one_mul]
    _ = ∑ u : Fin K → ZMod 2, (PMF.pi (fun _ : Fin K ↦ pU) u).toReal *
          ∑ v : Fin K → V, (jointTypicalSet K q δ)ᶜ.indicator
            (fun z : (Fin K → ZMod 2) × (Fin K → V) ↦ (dmcExtend K W u z.2).toReal) (u, v) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ by rw [hsingle u]
    _ = ∑ u : Fin K → ZMod 2, ∑ v : Fin K → V, (jointTypicalSet K q δ)ᶜ.indicator
          (fun z ↦ (PMF.pi (fun _ : Fin K ↦ q) (fun i ↦ (z.1 i, z.2 i))).toReal) (u, v) := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases huv : (u, v) ∈ jointTypicalSet K q δ
          · have hn : (u, v) ∉ (jointTypicalSet K q δ)ᶜ := not_not.mpr huv
            rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn, mul_zero]
          · have hm : (u, v) ∈ (jointTypicalSet K q δ)ᶜ := huv
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
            exact (pmf_pi_channelJointPMF_toReal K pU W u v).symm

/-- **Corollary 4 (Associated parity-check code)**: for any BIOS channel `W` and positive
integers `k < n` satisfying `1 - C(W) < (n - k) / k`, and any `ε > 0`, for all sufficiently large
`m` there exists a block RaS matrix `G` of rate `parityCheckRate G ≥ (2k - n) / k` and a decoder
achieving worst-case codeword error rate `≤ ε` across all codewords `c ∈ rasParityCheckCode G`. -/
theorem corollary_parity_check_code {V : Type*} [Fintype V]
    {W : DiscreteChannel (ZMod 2) V} {π : V → V} (hW : IsOutputSymmetric W π)
    {k n : ℕ} (hk : 0 < k) (hkn : k < n)
    (hcap : 1 - infoCapacity W < ((n - k : ℕ) : ℝ) / (k : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * (n - k))) (ZMod 2),
        IsRaSBlockMatrix k (n - k) m G ∧
        ((2 * (k : ℤ) - (n : ℤ)) : ℝ) / (k : ℝ) ≤ parityCheckRate G ∧
        ∃ decC : (Fin ((m + 1) * k) → V) → Fin ((m + 1) * k) → ZMod 2,
          ∀ c ∈ rasParityCheckCode G,
            (∑ v : Fin ((m + 1) * k) → V,
              (dmcExtend ((m + 1) * k) W c v).toReal * (if decC v = c then 0 else 1)) ≤ ε := by
  classical
  have hr : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let pU := PMF.uniformFintype (ZMod 2)
  have hcap_prod : (k : ℝ) * pmfCondEntropyBase 2 (channelJointPMF pU W) <
      ((n - k : ℕ) : ℝ) * infoCapacity noiselessZMod2Channel := by
    rw [pmfCondEntropyBase_uniform_bios_eq hW, infoCapacity_noiselessZMod2Channel, mul_one]
    exact (lt_div_iff₀' hk_pos).mp hcap
  obtain ⟨hδ_pos, m₀_list, _, hm₀_list⟩ :=
    exists_m0_zero_list_error_le isOutputSymmetric_noiselessZMod2Channel pU hk hr hcap_prod
      (half_pos hε)
  set δ := (infoCapacity noiselessZMod2Channel -
      ((k : ℝ) / ((n - k : ℕ) : ℝ)) * pmfCondEntropyBase 2 (channelJointPMF pU W)) /
    (4 * ((k : ℝ) / ((n - k : ℕ) : ℝ)))
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((jointTypical_compl_tendsto_zero pU W hδ_pos).eventually (Iic_mem_nhds (half_pos hε)))
  refine ⟨max m₀_list K₀, fun m hm ↦ ?_⟩
  have hm_list : m₀_list ≤ m := (le_max_left _ _).trans hm
  have hK_ge : K₀ ≤ (m + 1) * k :=
    (le_max_right m₀_list K₀).trans (hm.trans (le_trans (Nat.le_succ m)
      (Nat.le_mul_of_pos_right _ hk)))
  let K := (m + 1) * k; let M := (m + 1) * (n - k); let q := channelJointPMF pU W
  let tailFn : (Fin K → V) → ℝ := fun v' ↦ (jointTypicalSet K q δ)ᶜ.indicator
    (fun z : (Fin K → ZMod 2) × (Fin K → V) ↦ (dmcExtend K W 0 z.2).toReal) (0, v')
  let listFn : RaSMat k (n - k) m → (Fin K → V) → ℝ := fun G v' ↦
    (jointTypicalSet K q δ).indicator (fun z : (Fin K → ZMod 2) × (Fin K → V) ↦
      (dmcExtend K W 0 z.2).toReal *
        (if ∃ u_diff ∈ shiftedTypicalList K W pU δ 0 z.2,
            dmcExtend M noiselessZMod2Channel 0 0 ≤
              dmcExtend M noiselessZMod2Channel (u_diff ᵥ* G.1) 0
          then (1 : ℝ) else 0)) (0, v')
  let zeroErr : RaSMat k (n - k) m → ℝ := fun G ↦ (∑ v', tailFn v') + ∑ v', listFn G v'
  have hzero_avg : ∑ G, (rasEnsemblePMF k (n - k) m G).toReal * zeroErr G ≤ ε := by
    have htail_le : ∑ v', tailFn v' ≤ ε / 2 := by
      change (∑ v' : Fin K → V, (jointTypicalSet K (channelJointPMF pU W) δ)ᶜ.indicator
        (fun z : (Fin K → ZMod 2) × (Fin K → V) ↦ (dmcExtend K W 0 z.2).toReal) (0, v')) ≤
        ε / 2
      rw [zeroTypTail_eq_jointTypical_compl hW K δ]; exact hK₀ K hK_ge
    have hlist_pt : ∀ v', (∑ G, (rasEnsemblePMF k (n - k) m G).toReal * listFn G v') ≤
        (dmcExtend K W 0 v').toReal * (ε / 2) := fun v' ↦ by
      by_cases hv' : (0, v') ∈ jointTypicalSet K q δ
      · simp only [listFn, Set.indicator_of_mem hv']
        have hsum_y : ∀ G : RaSMat k (n - k) m,
            (if ∃ u_diff ∈ shiftedTypicalList K W pU δ 0 v',
                dmcExtend M noiselessZMod2Channel 0 0 ≤
                  dmcExtend M noiselessZMod2Channel (u_diff ᵥ* G.1) 0 then (1 : ℝ) else 0) =
            ∑ y' : Fin M → ZMod 2, (dmcExtend M noiselessZMod2Channel 0 y').toReal *
              (if ∃ u_diff ∈ shiftedTypicalList K W pU δ 0 v',
                  dmcExtend M noiselessZMod2Channel 0 y' ≤
                    dmcExtend M noiselessZMod2Channel (u_diff ᵥ* G.1) y'
                then (1 : ℝ) else 0) := fun G ↦ by
          rw [Finset.sum_eq_single (0 : Fin M → ZMod 2)]
          · rw [show (dmcExtend M noiselessZMod2Channel 0 0).toReal = 1 from by
              rw [dmcExtend_noiselessZMod2Channel_zero_apply]; simp, one_mul]
          · intro y' _ hy'
            rw [show (dmcExtend M noiselessZMod2Channel 0 y').toReal = 0 from by
              rw [dmcExtend_noiselessZMod2Channel_zero_apply]; simp [hy'], zero_mul]
          · exact fun h0 ↦ absurd (Finset.mem_univ _) h0
        rw [Finset.sum_congr rfl fun G _ ↦ by
            rw [hsum_y G, mul_left_comm ((rasEnsemblePMF k (n - k) m G).toReal)],
          ← Finset.mul_sum, sum_ras_fubini]
        exact mul_le_mul_of_nonneg_left (hm₀_list m hm_list (shiftedTypicalList K W pU δ 0 v')
          (zero_notMem_shiftedTypicalList K W pU δ 0 v')
          (card_shiftedTypicalList_le K W pU δ 0 v')) ENNReal.toReal_nonneg
      · simp only [listFn, Set.indicator_of_notMem hv', mul_zero, Finset.sum_const_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (half_pos hε).le
    have hswap_v' : (∑ G, (rasEnsemblePMF k (n - k) m G).toReal * zeroErr G) =
        (∑ v', tailFn v') + ∑ v', ∑ G, (rasEnsemblePMF k (n - k) m G).toReal * listFn G v' := by
      simp_rw [zeroErr, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        (rasEnsemblePMF k (n - k) m).sum_toReal_eq_one, one_mul, Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    rw [hswap_v']
    calc _ ≤ ε / 2 + ∑ v', (dmcExtend K W 0 v').toReal * (ε / 2) :=
          add_le_add htail_le (Finset.sum_le_sum fun v' _ ↦ hlist_pt v')
      _ = ε / 2 + (∑ v', (dmcExtend K W 0 v').toReal) * (ε / 2) := by rw [← Finset.sum_mul]
      _ = ε := by rw [(dmcExtend K W 0).sum_toReal_eq_one, one_mul, add_halves]
  obtain ⟨G, hG_le⟩ := exists_le_of_sum_pmf_mul_le (rasEnsemblePMF k (n - k) m) zeroErr hzero_avg
  have hrate_ge : ((2 * (k : ℤ) - (n : ℤ)) : ℝ) / (k : ℝ) ≤ parityCheckRate G.1 := by
    refine le_trans ?_ (parityCheckRate_ge G.1)
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hsub_le : ((2 * (k : ℤ) - (n : ℤ)) : ℝ) ≤ ((k - (n - k) : ℕ) : ℝ) := by
      by_cases hle : n - k ≤ k
      · rw [Nat.cast_sub hle, Nat.cast_sub hkn.le]; push_cast; exact le_of_eq (by ring)
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
        have hlt : 2 * (k : ℤ) < (n : ℤ) := by omega
        linarith [show ((2 * (k : ℤ) - (n : ℤ)) : ℝ) < 0 from by exact_mod_cast sub_neg.mpr hlt]
    rw [← Nat.mul_sub, show (((m + 1) * (k - (n - k)) : ℕ) : ℝ) / (((m + 1) * k : ℕ) : ℝ) =
      ((k - (n - k) : ℕ) : ℝ) / (k : ℝ) from by push_cast; field_simp [hm1.ne', hk_pos.ne']]
    exact div_le_div_of_nonneg_right hsub_le hk_pos.le
  refine ⟨G.1, G.2, hrate_ge,
    fun v ↦ twoStepListDecoder K M W noiselessZMod2Channel pU δ G.1 v 0, fun c hc ↦ ?_⟩
  have hcG : c ᵥ* G.1 = 0 := mem_rasParityCheckCode_iff.mp hc
  let e := outputSymBlockEquiv hW.involutive c
  have hpt : ∀ v : Fin K → V,
      (dmcExtend K W c v).toReal *
        (if twoStepListDecoder K M W noiselessZMod2Channel pU δ G.1 v 0 = c then (0 : ℝ) else 1) ≤
      tailFn (e v) + listFn G (e v) := fun v ↦ by
    rw [show dmcExtend K W c v = dmcExtend K W 0 (e v) by
      simpa [e] using hW.dmcExtend_apply_eq_zero_act K c v]
    by_cases hcv : (c, v) ∈ jointTypicalSet K q δ
    · have h0v : (0, e v) ∈ jointTypicalSet K q δ := by
        simpa [e, q, pU] using (mem_jointTypicalSet_zero_outputSymBlockAct_iff hW K δ c v).mp hcv
      have h0v_not : (0, e v) ∉ (jointTypicalSet K q δ)ᶜ := not_not.mpr h0v
      simp only [tailFn, listFn, Set.indicator_of_notMem h0v_not, Set.indicator_of_mem h0v,
        zero_add]
      by_cases hdec : twoStepListDecoder K M W noiselessZMod2Channel pU δ G.1 v 0 = c
      · simp only [hdec, ite_true, mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
      · obtain ⟨u', hu'_mem, hu'_ne, hle⟩ := exists_ne_le_of_twoStepListDecoder_ne hcv hdec
        have hu_mem : u' + c ∈ condTypicalSlice K q δ (e v) := by
          rw [mem_condTypicalSlice_iff] at hu'_mem ⊢
          simpa [e, q, pU] using
            (mem_jointTypicalSet_add_outputSymBlockAct_iff hW K δ c u' v).mpr hu'_mem
        have hu_shift : u' + c ∈ shiftedTypicalList K W pU δ 0 (e v) := by
          rw [shiftedTypicalList_def]
          exact Finset.mem_image.mpr ⟨u' + c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_mem,
            fun h0 ↦ hu'_ne (by simpa [pi_add_cancel] using congrArg (· + c) h0)⟩, add_zero _⟩
        rw [hcG, show u' ᵥ* G.1 = (u' + c) ᵥ* G.1 from by rw [Matrix.add_vecMul, hcG, add_zero]]
          at hle
        have hex : ∃ u_diff ∈ shiftedTypicalList K W pU δ 0 (e v),
            dmcExtend M noiselessZMod2Channel 0 0 ≤
              dmcExtend M noiselessZMod2Channel (u_diff ᵥ* G.1) 0 := ⟨u' + c, hu_shift, hle⟩
        simp only [hdec, ite_false, hex, ite_true, mul_one]; exact le_rfl
    · have h0v : (0, e v) ∈ (jointTypicalSet K q δ)ᶜ := fun h ↦ hcv
        ((mem_jointTypicalSet_zero_outputSymBlockAct_iff hW K δ c v).mpr
          (by simpa [e, q, pU] using h))
      have h0v_not : (0, e v) ∉ jointTypicalSet K q δ := h0v
      simp only [tailFn, listFn, Set.indicator_of_mem h0v, Set.indicator_of_notMem h0v_not,
        add_zero]
      by_cases hdec : twoStepListDecoder K M W noiselessZMod2Channel pU δ G.1 v 0 = c
      · simp only [hdec, ite_true, mul_zero]; exact ENNReal.toReal_nonneg
      · simp only [hdec, ite_false, mul_one]; exact le_rfl
  calc (∑ v, (dmcExtend K W c v).toReal *
          (if twoStepListDecoder K M W noiselessZMod2Channel pU δ G.1 v 0 = c then (0 : ℝ) else 1))
      ≤ ∑ v, (tailFn (e v) + listFn G (e v)) := Finset.sum_le_sum fun v _ ↦ hpt v
    _ = zeroErr G := by rw [Finset.sum_add_distrib, e.sum_comp, e.sum_comp]
    _ ≤ ε := hG_le

/-- **Corollary 4 (Capacity-achieving parity-check code form)**: for any rate `R < C(W)` and any
`ε > 0`, there exist `k < n` and `m₀` such that for all `m ≥ m₀`, there is a block RaS matrix `G`
with `parityCheckRate G > R` and a decoder achieving worst-case error `≤ ε` across all codewords
`c ∈ rasParityCheckCode G`. -/
theorem corollary_parity_check_code_achievable {V : Type*} [Fintype V]
    {W : DiscreteChannel (ZMod 2) V} {π : V → V} (hW : IsOutputSymmetric W π)
    {R ε : ℝ} (hR : R < infoCapacity W) (hε : 0 < ε) :
    ∃ (k n : ℕ), 0 < k ∧ k < n ∧
      R < ((2 * (k : ℤ) - (n : ℤ)) : ℝ) / (k : ℝ) ∧
      ∃ m₀ : ℕ, ∀ m ≥ m₀,
        ∃ G : Matrix (Fin ((m + 1) * k)) (Fin ((m + 1) * (n - k))) (ZMod 2),
          IsRaSBlockMatrix k (n - k) m G ∧
          R < parityCheckRate G ∧
          ∃ decC : (Fin ((m + 1) * k) → V) → Fin ((m + 1) * k) → ZMod 2,
            ∀ c ∈ rasParityCheckCode G,
              (∑ v : Fin ((m + 1) * k) → V,
                (dmcExtend ((m + 1) * k) W c v).toReal * (if decC v = c then 0 else 1)) ≤ ε := by
  have hC_le : infoCapacity W ≤ 1 := by
    have h := infoCapacity_le_logb_card_left W
    rwa [ZMod.card 2, Nat.cast_ofNat, Real.logb,
      div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at h
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show 1 - infoCapacity W < 1 - R by linarith)
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast (by linarith : (0 : ℝ) < (q : ℝ)))
  let r : ℕ := q.num.toNat; let k : ℕ := q.den
  have hr_int : (r : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have hkn : k < k + r := Nat.lt_add_of_pos_right (by omega)
  have hq_eq : (q : ℝ) = ((k + r - k : ℕ) : ℝ) / (k : ℝ) := by
    rw [Rat.cast_def, Nat.add_sub_cancel_left]; congr 1; exact_mod_cast hr_int.symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hR_lt : R < ((2 * (k : ℤ) - ((k + r : ℕ) : ℤ)) : ℝ) / (k : ℝ) := by
    rw [show ((2 * (k : ℤ) - ((k + r : ℕ) : ℤ)) : ℝ) / (k : ℝ) =
        1 - ((k + r - k : ℕ) : ℝ) / (k : ℝ) from by
      rw [Nat.cast_sub hkn.le]; push_cast; field_simp [hk_pos.ne']; ring, ← hq_eq]
    linarith
  obtain ⟨m₀, hm₀⟩ := corollary_parity_check_code hW q.den_pos hkn (by rwa [← hq_eq]) hε
  refine ⟨k, k + r, q.den_pos, hkn, hR_lt, m₀, fun m hm ↦ ?_⟩
  obtain ⟨G, hG, hrate_ge, decC, hdec⟩ := hm₀ m hm
  exact ⟨G, hG, lt_of_lt_of_le hR_lt hrate_ge, decC, hdec⟩

end MainBlockTheorems

end Papers.arxiv_2402_13603

end

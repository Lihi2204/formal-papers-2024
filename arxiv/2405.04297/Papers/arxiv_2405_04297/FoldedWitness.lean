module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Froleyks, Emily Yu, Armin Biere, Keijo
   Heljanko, "Certifying Phase Abstraction", arXiv:2405.04297, https://arxiv.org/abs/2405.04297.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04297.FoldedWitnessDefs
import Mathlib.Data.Finset.Image

/-!
# Inductiveness of $n$-Folded Witness Circuits and End-to-End Certification

This module completes the proof of Theorem `thm:nfolded` (`main.tex`,
lines 900–908, 1470–1594) by establishing inductiveness of `foldedProp` in `foldedWitnessCircuit`,
and combines forwarding, unfolding, factoring, rewriting, COI reduction, composite witnesses, and
witness folding into the end-to-end phase abstraction certification soundness theorem of Froleyks,
Yu, Biere, and Heljanko, *Certifying Phase Abstraction* (`arXiv:2405.04297`).

## Main results

- `foldedWitnessCircuit_inductive`: initiation and consecution of `foldedProp`
- `foldedWitnessCircuit_isWitness`: Theorem `thm:nfolded` (`n ≥ 2`)
- `phaseAbstraction_certification_sound`: end-to-end soundness of certified phase abstraction
-/

public section

namespace Papers.arxiv_2405_04297

open Cslib.Logic.PL

section FoldInductive

/-- Monotonicity of `b` bits: `b^k = true` implies `b^r = true` for all `r ≤ k`. -/
private theorem initB_mono {ι κ α β : Type*} {n : ℕ}
    {σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool}
    (hq2 : ∀ k : Fin (2 * n - 1),
      σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = true →
        σ (.inr (.initB ⟨k.1, by omega⟩)) = true)
    {r k : ℕ} (hrk : r ≤ k) (hk : k < 2 * n)
    (hbk : σ (.inr (.initB ⟨k, hk⟩)) = true) :
    σ (.inr (.initB ⟨r, by omega⟩)) = true := by
  induction k with
  | zero =>
    have hr : r = 0 := by omega
    subst hr; exact hbk
  | succ k ih =>
    by_cases heq : r = k + 1
    · subst heq; exact hbk
    · exact ih (by omega) (by omega) (hq2 ⟨k, by omega⟩ hbk)

variable {ι κ α β : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] [DecidableEq β] in
/-- From `q^1, q^2, q^3, q^4` when `b^m = false`, there is an unrolling of `C` ending at
`fStateAt n 0 σ`, so `C.IsSafe` immediately implies `q^0`. -/
private theorem q0_of_not_initB_last {C : Circuit ι κ} {n : ℕ} (hn2 : 2 ≤ n)
    (hSafeC : C.IsSafe)
    {σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool}
    (hq1 : σ (.inr (.initB ⟨0, by omega⟩)) = true)
    (hq2 : ∀ k : Fin (2 * n - 1),
      σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = true →
        σ (.inr (.initB ⟨k.1, by omega⟩)) = true)
    (hq3 : ∀ k : Fin (2 * n - 1),
      σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = true →
        C.IsStep (fStateAt n ⟨k.1 + 1, by omega⟩ σ) (fStateAt n ⟨k.1, by omega⟩ σ))
    (hq4 : ∀ k : Fin (2 * n - 1),
      σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = false →
        σ (.inr (.initB ⟨k.1, by omega⟩)) = true →
          C.IsResetState (fStateAt n ⟨k.1, by omega⟩ σ))
    (hbm : σ (.inr (.initB ⟨2 * n - 1, by omega⟩)) = false) :
    eval (fStateAt n ⟨0, by omega⟩ σ) C.prop = true := by
  have hex : ∃ r : ℕ, ∃ hr : r < 2 * n - 1,
      σ (.inr (.initB ⟨r + 1, by omega⟩)) = false ∧
      σ (.inr (.initB ⟨r, by omega⟩)) = true := by
    suffices ∀ m (hm : m < 2 * n), σ (.inr (.initB ⟨m, hm⟩)) = false →
        ∃ r : ℕ, ∃ hr : r < 2 * n - 1,
          σ (.inr (.initB ⟨r + 1, by omega⟩)) = false ∧
          σ (.inr (.initB ⟨r, by omega⟩)) = true from
      this (2 * n - 1) (by omega) hbm
    intro m
    induction m with
    | zero =>
      intro _ h0
      rw [hq1] at h0
      cases h0
    | succ m ih =>
      intro hm hsm
      cases hpm : σ (.inr (.initB ⟨m, by omega⟩)) with
      | true => exact ⟨m, by omega, hsm, hpm⟩
      | false => exact ih (by omega) hpm
  rcases hex with ⟨r, hr, hbf, hbt⟩
  let s : Fin (r + 1) → (ι ⊕ κ → Bool) := fun t => fStateAt n ⟨r - t.1, by omega⟩ σ
  have hR : C.IsResetState (s 0) := by
    simpa [s] using hq4 ⟨r, hr⟩ hbf hbt
  have hU : C.Unrolling r s := by
    rw [Circuit.unrolling_iff]
    intro t
    have hbt' : σ (.inr (.initB ⟨r - t.1, by omega⟩)) = true :=
      initB_mono hq2 (Nat.sub_le r t.1) (by omega) hbt
    have hidx : r - (t.1 + 1) + 1 = r - t.1 := by omega
    have hstep := hq3 ⟨r - (t.1 + 1), by omega⟩ (by simpa [hidx] using hbt')
    simpa [s, Fin.val_castSucc, Fin.val_succ, hidx] using hstep
  have hP := hSafeC.apply hR hU
  simpa [s, Fin.val_last] using hP

/-- Shift lemma for `fStateAt`: if `W.IsStep σ σ'`, then `fStateAt n (k + 1) σ'` agrees with
`fStateAt n k σ` on `C.inputs ∪ C.latches`. -/
private theorem fStateAt_succ_step {C : Circuit ι κ} {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    {W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)} {hStratW' : W'.Stratified}
    {σ σ' : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool}
    (hStep : (foldedWitnessCircuit C n hn hn2 W' hStratW').IsStep σ σ')
    (k : Fin (2 * n - 1)) :
    (∀ i ∈ C.inputs, fStateAt n ⟨k.1 + 1, by omega⟩ σ' (.inl i) =
      fStateAt n ⟨k.1, by omega⟩ σ (.inl i)) ∧
    (∀ l ∈ C.latches, fStateAt n ⟨k.1 + 1, by omega⟩ σ' (.inr l) =
      fStateAt n ⟨k.1, by omega⟩ σ (.inr l)) := by
  constructor
  · intro i hi
    have hmem : FoldLatch.shiftIn k i ∈ (foldedWitnessCircuit C n hn hn2 W' hStratW').latches := by
      rw [foldedWitnessCircuit_latches]
      exact mem_foldedLatches_shiftIn C n hn W' k hi
    have h := hStep.apply hmem
    simpa [fStateAt_inl, eval_fInAt_succ] using h
  · intro l hl
    have hmem : FoldLatch.shiftL k l ∈ (foldedWitnessCircuit C n hn hn2 W' hStratW').latches := by
      rw [foldedWitnessCircuit_latches]
      exact mem_foldedLatches_shiftL C n hn W' k hl
    have h := hStep.apply hmem
    simpa [fStateAt_inr, eval_fLAt_succ] using h

/-- Shift lemma for `winMapVal`: if `W.IsStep σ σ'`, then for `w < n` and every `l ∈ C'.latches`,
`winMapVal C'.latches (w + 1) σ' l = winMapVal C'.latches w σ l`. -/
private theorem winMapVal_shift_C' {C : Circuit ι κ} {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    {W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)} {hStratW' : W'.Stratified}
    {σ σ' : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool}
    (hStep : (foldedWitnessCircuit C n hn hn2 W' hStratW').IsStep σ σ')
    {w : ℕ} (hw : w < n) {l : UnfoldLatch ι κ β n}
    (hl : l ∈ (unfoldedCircuit (α := α) (β := β) C n hn).latches) :
    winMapVal (unfoldedCircuit (α := α) (β := β) C n hn).latches (w + 1) (by omega) σ' l =
      winMapVal (unfoldedCircuit (α := α) (β := β) C n hn).latches w (by omega) σ l := by
  rw [winMapVal_of_mem _ _ _ _ hl, winMapVal_of_mem _ _ _ _ hl]
  cases l with
  | phase p k =>
    have hk : k ∈ C.latches := by
      simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and] at hl
      rcases hl with ⟨⟨_, k'⟩, hk', heq⟩ | ⟨_, _, hc⟩
      · injection heq with _ h; exact h ▸ hk'
      · cases hc
    have hidx : w + 1 + (n - 1 - p.1) = w + (n - 1 - p.1) + 1 := by omega
    have hsh := (fStateAt_succ_step hn hn2 hStep ⟨w + (n - 1 - p.1), by omega⟩).2 k hk
    simpa [eval_winLatchForm_phase, fStateAt_inr, hidx] using hsh
  | histIn p i =>
    have hi : i ∈ C.inputs := by
      simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image, Finset.mem_product,
        Finset.mem_univ, true_and] at hl
      rcases hl with ⟨_, _, hc⟩ | ⟨⟨_, i'⟩, hi', heq⟩
      · cases hc
      · injection heq with _ h; exact h ▸ hi'
    have hidx : w + 1 + (n - 1 - p.1) = w + (n - 1 - p.1) + 1 := by omega
    have hsh := (fStateAt_succ_step hn hn2 hStep ⟨w + (n - 1 - p.1), by omega⟩).1 i hi
    simpa [eval_winLatchForm_histIn, fStateAt_inl, hidx] using hsh
  | extra b =>
    simp only [unfoldedCircuit_latches, Finset.mem_union, Finset.mem_image] at hl
    rcases hl with ⟨_, _, hc⟩ | ⟨_, _, hc⟩ <;> cases hc

/-- `unfoldPhaseState` of a windowed state agrees with `fStateAt` on `C.inputs ∪ C.latches`
for `p < n - 1`, and on `C.latches` for all `p : Fin n`. -/
private theorem unfoldPhaseState_winMap {C : Circuit ι κ} {n : ℕ} (hn : 0 < n)
    (w : ℕ) (hw : w ≤ n)
    (αIn : UnfoldIn ι α n → Bool)
    (σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool) (p : Fin n) :
    (∀ l ∈ C.latches,
      unfoldPhaseState n hn p
        (Sum.elim αIn (winMapVal (unfoldedCircuit (α := α) (β := β) C n hn).latches w hw σ))
        (.inr l) =
      fStateAt n ⟨w + (n - 1 - p.1), by omega⟩ σ (.inr l)) ∧
    (p.1 < n - 1 → ∀ i ∈ C.inputs,
      unfoldPhaseState n hn p
        (Sum.elim αIn (winMapVal (unfoldedCircuit (α := α) (β := β) C n hn).latches w hw σ))
        (.inl i) =
      fStateAt n ⟨w + (n - 1 - p.1), by omega⟩ σ (.inl i)) := by
  constructor
  · intro l hl
    have hmem : UnfoldLatch.phase p l ∈ (unfoldedCircuit (α := α) (β := β) C n hn).latches := by
      rw [unfoldedCircuit_latches]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(p, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩)
    simp only [unfoldPhaseState_inr, Sum.elim_inr, winMapVal_of_mem _ _ _ _ hmem,
      eval_winLatchForm_phase, fStateAt_inr]
  · intro hp i hi
    have hmem : UnfoldLatch.histIn ⟨p.1, hp⟩ i ∈
        (unfoldedCircuit (α := α) (β := β) C n hn).latches := by
      rw [unfoldedCircuit_latches]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(⟨p.1, hp⟩, i), Finset.mem_product.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    simp only [unfoldPhaseState_inl, uPhaseIn_of_lt n hn p hp, eval_uLatchedIn, Sum.elim_inr,
      winMapVal_of_mem _ _ _ _ hmem, eval_winLatchForm_histIn, fStateAt_inl]

/-- Common induction helper for `q0_of_q5`: if `C'.IsStep σ₀ σ₁`, `eval σ₁ C'.prop = true`,
phase `n - 1` of `σ₀` matches `fStateAt (r + 1) σ`, and the phase inputs of `σ₁` match
`fStateAt (r - p) σ` for `p ≤ r < n`, then `eval (fStateAt 0 σ) C.prop = true`. -/
private theorem q0_of_unfolded_step_prefix {C : Circuit ι κ} {n : ℕ} (hn : 0 < n)
    {σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool}
    (hallStep : ∀ k : Fin (2 * n - 1),
      C.IsStep (fStateAt n ⟨k.1 + 1, by omega⟩ σ) (fStateAt n ⟨k.1, by omega⟩ σ))
    {r : ℕ} (hr : r < n)
    {σ₀ σ₁ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool}
    (hC'Step : (unfoldedCircuit (α := α) (β := β) C n hn).IsStep σ₀ σ₁)
    (hP₁ : eval σ₁ (unfoldedCircuit (α := α) (β := β) C n hn).prop = true)
    (hPrevIn : ∀ x ∈ C.inputs,
      unfoldPhaseState n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ σ₀ (.inl x) =
        fStateAt n ⟨r + 1, by omega⟩ σ (.inl x))
    (hPrevL : ∀ l ∈ C.latches,
      unfoldPhaseState n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ σ₀ (.inr l) =
        fStateAt n ⟨r + 1, by omega⟩ σ (.inr l))
    (hNextIn : ∀ (p : ℕ) (hp : p ≤ r), ∀ x ∈ C.inputs,
      unfoldPhaseState n hn ⟨p, by omega⟩ σ₁ (.inl x) =
        fStateAt n ⟨r - p, by omega⟩ σ (.inl x)) :
    eval (fStateAt n ⟨0, by omega⟩ σ) C.prop = true := by
  have hSt := (unfoldedCircuit_isStep_iff C n hn σ₀ σ₁).mp hC'Step
  have hLatchAgree : ∀ (p : ℕ) (hp : p ≤ r), ∀ l ∈ C.latches,
      unfoldPhaseState n hn ⟨p, by omega⟩ σ₁ (.inr l) =
        fStateAt n ⟨r - p, by omega⟩ σ (.inr l) := by
    intro p
    induction p with
    | zero =>
      intro _ l hl
      rw [hSt.2.1.apply hl]
      have hCongr : eval (unfoldPhaseState n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ σ₀) (C.trans l) =
          eval (fStateAt n ⟨r + 1, by omega⟩ σ) (C.trans l) := by
        apply eval_congr
        intro v hv
        have hvC := C.trans_vars l hl v hv
        cases v with
        | inl x => exact hPrevIn x hvC
        | inr k => exact hPrevL k hvC
      rw [hCongr]
      exact ((hallStep ⟨r, by omega⟩).apply hl).symm
    | succ p ih =>
      intro hp l hl
      have hpm : p < n - 1 := by omega
      rw [(hSt.2.2 ⟨p, hpm⟩).apply hl]
      have hCongr : eval (unfoldPhaseState n hn ⟨p, by omega⟩ σ₁) (C.trans l) =
          eval (fStateAt n ⟨r - p, by omega⟩ σ) (C.trans l) := by
        apply eval_congr
        intro v hv
        have hvC := C.trans_vars l hl v hv
        cases v with
        | inl x => exact hNextIn p (by omega) x hvC
        | inr k => exact ih (by omega) k hvC
      rw [hCongr]
      have hidx : r - (p + 1) + 1 = r - p := by omega
      have hst := (hallStep ⟨r - (p + 1), by omega⟩).apply hl
      simpa [hidx] using hst.symm
  have hPropR := (eval_unfoldedCircuit_prop_iff C n hn σ₁).mp hP₁ ⟨r, hr⟩
  rw [← hPropR]
  apply eval_congr
  intro v hv
  have hvC := C.prop_vars v hv
  cases v with
  | inl x => simpa using (hNextIn r (le_refl r) x hvC).symm
  | inr l => simpa using (hLatchAgree r (le_refl r) l hvC).symm

/-- When `b^m = true`, `q^5` (together with `q^2`, `q^3`) implies `q^0` (`P(I^0, L^0)`). -/
private theorem q0_of_q5 {C : Circuit ι κ} {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    {W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)}
    (hW' : IsWitnessCircuit W' (unfoldedCircuit (α := α) (β := β) C n hn))
    {σ : FoldIn ι α n ⊕ FoldLatch ι κ α β n → Bool}
    (hq3 : ∀ k : Fin (2 * n - 1),
      σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = true →
        C.IsStep (fStateAt n ⟨k.1 + 1, by omega⟩ σ) (fStateAt n ⟨k.1, by omega⟩ σ))
    (hq2 : ∀ k : Fin (2 * n - 1),
      σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = true →
        σ (.inr (.initB ⟨k.1, by omega⟩)) = true)
    (hbm : σ (.inr (.initB ⟨2 * n - 1, by omega⟩)) = true)
    (hq5 : ∃ i : Fin n,
      (if i.1 < n - 1 then
        ∀ αIn : UnfoldIn ι α n → Bool,
          eval (Sum.elim αIn
            (winMapVal (unfoldedCircuit (α := α) (β := β) C n hn).latches (i.1 + 1) (by omega) σ))
            W'.prop = true
      else
        (∀ j ∈ (unfoldedCircuit (α := α) (β := β) C n hn).inputs ∩ W'.inputs,
          σ (.inr (.holdJ j)) = eval σ (holdInTargetForm n hn2 j)) ∧
        eval (Sum.elim (fun j => σ (.inr (.holdJ j)))
          (winMapVal (unfoldedCircuit (α := α) (β := β) C n hn).latches n (le_refl n) σ))
          W'.prop = true)) :
    eval (fStateAt n ⟨0, by omega⟩ σ) C.prop = true := by
  let C' := unfoldedCircuit (α := α) (β := β) C n hn
  have hallB : ∀ k (hk : k < 2 * n), σ (.inr (.initB ⟨k, hk⟩)) = true :=
    fun k hk => initB_mono hq2 (by omega) (by omega) hbm
  have hallStep : ∀ k : Fin (2 * n - 1),
      C.IsStep (fStateAt n ⟨k.1 + 1, by omega⟩ σ) (fStateAt n ⟨k.1, by omega⟩ σ) :=
    fun k => hq3 k (hallB (k.1 + 1) (by omega))
  rcases hq5 with ⟨i, hBody⟩
  by_cases hi : i.1 < n - 1
  · simp only [hi, ↓reduceIte] at hBody
    let αIn : UnfoldIn ι α n → Bool := fun
      | .phase p x =>
        if hp : p.1 < n - 1 then
          if hle : p.1 ≤ i.1 then fStateAt n ⟨i.1 - p.1, by omega⟩ σ (.inl x) else false
        else
          fStateAt n ⟨i.1 + 1, by omega⟩ σ (.inl x)
      | .extra _ => false
    let σ₀ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool :=
      Sum.elim αIn (winMapVal C'.latches (i.1 + 1) (by omega) σ)
    have hQ₀ : eval σ₀ W'.prop = true := hBody αIn
    let σ₁ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool := fun
      | .inl _ => false
      | .inr l => if l ∈ C'.latches then eval σ₀ (C'.trans l) else eval σ₀ (W'.trans l)
    have hC'Step : C'.IsStep σ₀ σ₁ := by
      rw [Circuit.isStep_iff]
      intro l hl
      simp [σ₁, hl]
    have hW'Step : W'.IsStep σ₀ σ₁ := by
      rw [Circuit.isStep_iff]
      intro l hl
      by_cases hlC' : l ∈ C'.latches
      · simp only [σ₁, hlC', ↓reduceIte]
        exact (hW'.sim.trans_equiv l (Finset.mem_inter.mpr ⟨hlC', hl⟩)).eval_eq σ₀
      · simp [σ₁, hlC']
    have hP₁ : eval σ₁ C'.prop = true :=
      hW'.sim.prop_imp.eval_eq_true σ₁ (hW'.inductiveInv.step hQ₀ hW'Step)
    have hSt := (unfoldedCircuit_isStep_iff C n hn σ₀ σ₁).mp hC'Step
    apply q0_of_unfolded_step_prefix hn hallStep i.2 hC'Step hP₁
    · intro x _
      simp only [unfoldPhaseState_inl,
        uPhaseIn_of_not_lt n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (lt_irrefl _), eval_uIn, σ₀,
        Sum.elim_inl, αIn, lt_irrefl, ↓reduceDIte]
    · intro l hl
      have h := (unfoldPhaseState_winMap hn (i.1 + 1) (by omega) αIn σ
        ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).1 l hl
      have hidx : i.1 + 1 + (n - 1 - (n - 1)) = i.1 + 1 := by omega
      simpa only [σ₀, hidx] using h
    · intro p hp x hx
      have hpm : p < n - 1 := by omega
      simp only [unfoldPhaseState_inl, uPhaseIn_of_lt n hn ⟨p, by omega⟩ hpm, eval_uLatchedIn]
      rw [hSt.1 ⟨p, hpm⟩ x hx]
      have hle : (⟨p, by omega⟩ : Fin n) ≤ i := hp
      simp [σ₀, αIn, hpm, hle]
  · simp only [hi, ↓reduceIte] at hBody
    rcases hBody with ⟨hMatch, hQHold⟩
    let α₀ : UnfoldIn ι α n → Bool := fun j =>
      if j ∈ W'.inputs then σ (.inr (.holdJ j)) else eval σ (holdInTargetForm n hn2 j)
    let σ₀ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool :=
      Sum.elim α₀ (winMapVal C'.latches n (le_refl n) σ)
    have hα₀_C' : ∀ j ∈ C'.inputs, α₀ j = eval σ (holdInTargetForm n hn2 j) := by
      intro j hjC'
      dsimp only [α₀]
      split_ifs with hjW'
      · exact hMatch j (Finset.mem_inter.mpr ⟨hjC', hjW'⟩)
      · rfl
    have hQ₀ : eval σ₀ W'.prop = true := by
      rw [← hQHold]
      apply eval_congr
      intro v hv
      cases v with
      | inl j => simp [σ₀, α₀, W'.prop_vars (.inl j) hv]
      | inr l => rfl
    let σ₁ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool := fun
      | .inl (.phase _ x) => fStateAt n ⟨0, by omega⟩ σ (.inl x)
      | .inl (.extra _) => false
      | .inr l => if l ∈ C'.latches then eval σ₀ (C'.trans l) else eval σ₀ (W'.trans l)
    have hC'Step : C'.IsStep σ₀ σ₁ := by
      rw [Circuit.isStep_iff]
      intro l hl
      simp [σ₁, hl]
    have hW'Step : W'.IsStep σ₀ σ₁ := by
      rw [Circuit.isStep_iff]
      intro l hl
      by_cases hlC' : l ∈ C'.latches
      · simp only [σ₁, hlC', ↓reduceIte]
        exact (hW'.sim.trans_equiv l (Finset.mem_inter.mpr ⟨hlC', hl⟩)).eval_eq σ₀
      · simp [σ₁, hlC']
    have hP₁ : eval σ₁ C'.prop = true :=
      hW'.sim.prop_imp.eval_eq_true σ₁ (hW'.inductiveInv.step hQ₀ hW'Step)
    have hSt := (unfoldedCircuit_isStep_iff C n hn σ₀ σ₁).mp hC'Step
    apply q0_of_unfolded_step_prefix hn hallStep (Nat.sub_lt hn zero_lt_one) hC'Step hP₁
    · intro x hx
      have hjC' : UnfoldIn.phase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ x ∈ C'.inputs := by
        rw [unfoldedCircuit_inputs]
        exact Finset.mem_image.mpr
          ⟨(⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, x),
            Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      simp only [unfoldPhaseState_inl,
        uPhaseIn_of_not_lt n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (lt_irrefl _), eval_uIn, σ₀,
        Sum.elim_inl]
      rw [hα₀_C' _ hjC', eval_holdInTargetForm_phase_last n hn2 _ (lt_irrefl _)]
      have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
      simp [fStateAt_inl, hidx]
    · intro l hl
      have h := (unfoldPhaseState_winMap hn n (le_refl n) α₀ σ
        ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).1 l hl
      have hidx : n + (n - 1 - (n - 1)) = n - 1 + 1 := by omega
      simpa only [σ₀, hidx] using h
    · intro p hp x hx
      by_cases hpm : p < n - 1
      · simp only [unfoldPhaseState_inl, uPhaseIn_of_lt n hn ⟨p, by omega⟩ hpm, eval_uLatchedIn]
        rw [hSt.1 ⟨p, hpm⟩ x hx]
        have hjC' : UnfoldIn.phase ⟨p, by omega⟩ x ∈ C'.inputs := by
          rw [unfoldedCircuit_inputs]
          exact Finset.mem_image.mpr
            ⟨(⟨p, by omega⟩, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
        simp only [σ₀, Sum.elim_inl]
        rw [hα₀_C' _ hjC', eval_holdInTargetForm_phase_lt n hn2 _ hpm]
        exact (fStateAt_inl n ⟨n - 1 - p, by omega⟩ σ x).symm
      · have hpeq : p = n - 1 := by omega
        subst hpeq
        simp only [unfoldPhaseState_inl,
          uPhaseIn_of_not_lt n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (lt_irrefl _), eval_uIn, σ₁,
          Nat.sub_self]

/-- Inductiveness of `foldedProp` in `foldedWitnessCircuit` (core of Theorem `thm:nfolded`,
`main.tex:900-908`, `1470-1594`). -/
theorem foldedWitnessCircuit_inductive {C : Circuit ι κ} {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    {W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)}
    (hW' : IsWitnessCircuit W' (unfoldedCircuit (α := α) (β := β) C n hn)) :
    (foldedWitnessCircuit C n hn hn2 W' hW'.stratified).InductiveInvariant
      (foldedWitnessCircuit C n hn hn2 W' hW'.stratified).prop := by
  let C' := unfoldedCircuit (α := α) (β := β) C n hn
  let W := foldedWitnessCircuit C n hn hn2 W' hW'.stratified
  have hSafeC : C.IsSafe :=
    (isSafe_iff_unfoldedCircuit_isSafe (α := α) (β := β) C n hn).mpr (safe_of_isWitnessCircuit hW')
  have hMemInitB : ∀ k : Fin (2 * n), FoldLatch.initB k ∈ W.latches := by
    intro k; rw [foldedWitnessCircuit_latches]; exact mem_foldedLatches_initB C n hn W' k
  have hMemPhaseE : ∀ j : Fin (n - 1), FoldLatch.phaseE j ∈ W.latches := by
    intro j; rw [foldedWitnessCircuit_latches]; exact mem_foldedLatches_phaseE C n hn W' j
  have hMemOrigL : ∀ l ∈ C.latches, FoldLatch.origL l ∈ W.latches := by
    intro _ hl; rw [foldedWitnessCircuit_latches]; exact mem_foldedLatches_origL C n hn W' hl
  have hMemAuxN : ∀ l ∈ W'.latches, l ∉ C'.latches → FoldLatch.auxN l ∈ W.latches := by
    intro _ hl hnl; rw [foldedWitnessCircuit_latches]; exact mem_foldedLatches_auxN C n hn W' hl hnl
  have hMemHoldJ : ∀ j ∈ W'.inputs, FoldLatch.holdJ j ∈ W.latches := by
    intro _ hj; rw [foldedWitnessCircuit_latches]; exact mem_foldedLatches_holdJ C n hn W' hj
  rw [Circuit.inductiveInvariant_iff]
  refine ⟨?_, ?_⟩
  · -- Initiation: `S(M) ⇒ Q(J, M)`
    intro σ hR
    rw [foldedWitnessCircuit_prop, eval_foldedProp_iff]
    have hb0 : σ (.inr (.initB ⟨0, by omega⟩)) = true := by
      have h := hR.apply (hMemInitB ⟨0, by omega⟩)
      simpa [W] using h
    have hbSucc : ∀ k : Fin (2 * n - 1), σ (.inr (.initB ⟨k.1 + 1, by omega⟩)) = false := by
      intro k
      have h := hR.apply (hMemInitB ⟨k.1 + 1, by omega⟩)
      simpa [W] using h
    have heAll : ∀ j : Fin (n - 1), σ (.inr (.phaseE j)) = false := by
      intro j
      have h := hR.apply (hMemPhaseE j)
      simpa [W] using h
    have hReset0 : C.IsResetState (fStateAt n ⟨0, by omega⟩ σ) := by
      rw [Circuit.isResetState_iff]
      intro l hl
      have h := hR.apply (hMemOrigL l hl)
      simp only [foldedWitnessCircuit_reset_origL, eval_relabel] at h
      have hEq : σ ∘ Sum.map (FoldIn.orig (α := α) (n := n))
          (FoldLatch.origL (ι := ι) (α := α) (β := β) (n := n)) = fStateAt n ⟨0, by omega⟩ σ := by
        funext v; cases v <;> simp [fStateAt_inl, fStateAt_inr]
      rw [hEq] at h
      simpa [fStateAt_inr] using h
    refine ⟨?_, hb0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 : C.Unrolling 0 (fun _ => fStateAt n ⟨0, by omega⟩ σ) := by
        rw [Circuit.unrolling_iff]; intro i; exact Fin.elim0 i
      exact hSafeC.apply hReset0 h0
    · intro k hbk
      rw [hbSucc k] at hbk; cases hbk
    · intro k hbk
      rw [hbSucc k] at hbk; cases hbk
    · rintro ⟨kv, hkv⟩ hbf hbt
      cases kv with
      | zero => exact hReset0
      | succ r =>
        have hfb := hbSucc ⟨r, by omega⟩
        rw [hfb] at hbt; cases hbt
    · intro hbm
      have hfb := hbSucc ⟨2 * n - 2, by omega⟩
      have hidx : 2 * n - 2 + 1 = 2 * n - 1 := by omega
      simp only [hidx] at hfb
      rw [hfb] at hbm; cases hbm
    · intro j hj
      rw [heAll ⟨j.1 + 1, by omega⟩] at hj; cases hj
    · intro j hj
      rw [heAll j] at hj; cases hj
    · intro j _ hbn
      have hfb := hbSucc ⟨n + j.1, by omega⟩
      have hidx : n + j.1 + 1 = n + 1 + j.1 := by omega
      simp only [hidx] at hfb
      rw [hfb] at hbn; cases hbn
  · -- Consecution: `Q(σ) ∧ W.IsStep σ σ' ⇒ Q(σ')`
    intro σ σ' hQ hStep
    rw [foldedWitnessCircuit_prop, eval_foldedProp_iff] at hQ ⊢
    have hb0' : σ' (.inr (.initB ⟨0, by omega⟩)) = true := by
      have h := hStep.apply (hMemInitB ⟨0, by omega⟩)
      simpa [W] using h
    have hbSucc' : ∀ k : Fin (2 * n - 1),
        σ' (.inr (.initB ⟨k.1 + 1, by omega⟩)) = σ (.inr (.initB ⟨k.1, by omega⟩)) := by
      intro k
      have h := hStep.apply (hMemInitB ⟨k.1 + 1, by omega⟩)
      simpa [W] using h
    have he0' : σ' (.inr (.phaseE ⟨0, by omega⟩)) =
        (σ (.inr (.initB ⟨n, by omega⟩)) && !σ (.inr (.phaseE ⟨n - 2, by omega⟩))) := by
      have h := hStep.apply (hMemPhaseE ⟨0, by omega⟩)
      simpa [W] using h
    have heSucc' : ∀ j : Fin (n - 2),
        σ' (.inr (.phaseE ⟨j.1 + 1, by omega⟩)) =
          (σ (.inr (.phaseE ⟨j.1, by omega⟩)) && !σ (.inr (.phaseE ⟨n - 2, by omega⟩))) := by
      intro j
      have h := hStep.apply (hMemPhaseE ⟨j.1 + 1, by omega⟩)
      simpa [W] using h
    have hq2' : ∀ k : Fin (2 * n - 1),
        σ' (.inr (.initB ⟨k.1 + 1, by omega⟩)) = true →
          σ' (.inr (.initB ⟨k.1, by omega⟩)) = true := by
      rintro ⟨kv, hkv⟩ hbk
      rw [hbSucc' ⟨kv, hkv⟩] at hbk
      cases kv with
      | zero => exact hb0'
      | succ r =>
        rw [hbSucc' ⟨r, by omega⟩]
        exact hQ.q2 ⟨r, by omega⟩ hbk
    have hq3' : ∀ k : Fin (2 * n - 1),
        σ' (.inr (.initB ⟨k.1 + 1, by omega⟩)) = true →
          C.IsStep (fStateAt n ⟨k.1 + 1, by omega⟩ σ') (fStateAt n ⟨k.1, by omega⟩ σ') := by
      rintro ⟨kv, hkv⟩ hbk
      rw [hbSucc' ⟨kv, hkv⟩] at hbk
      cases kv with
      | zero =>
        rw [Circuit.isStep_iff]
        intro l hl
        have h0 := hStep.apply (hMemOrigL l hl)
        simp only [foldedWitnessCircuit_trans_origL, eval_relabel] at h0
        have hSh := fStateAt_succ_step hn hn2 hStep ⟨0, by omega⟩
        have hCongr : eval (σ ∘ Sum.map (FoldIn.orig (α := α) (n := n))
            (FoldLatch.origL (ι := ι) (α := α) (β := β) (n := n))) (C.trans l) =
            eval (fStateAt n ⟨1, by omega⟩ σ') (C.trans l) := by
          apply eval_congr
          intro v hv
          have hvC := C.trans_vars l hl v hv
          cases v with
          | inl i => simpa [fStateAt_inl] using (hSh.1 i hvC).symm
          | inr m => simpa [fStateAt_inr] using (hSh.2 m hvC).symm
        rw [hCongr] at h0
        simpa [fStateAt_inr] using h0
      | succ r =>
        have hPrev := hQ.q3 ⟨r, by omega⟩ hbk
        rw [Circuit.isStep_iff]
        intro l hl
        have hSh1 := fStateAt_succ_step hn hn2 hStep ⟨r, by omega⟩
        have hSh2 := fStateAt_succ_step hn hn2 hStep ⟨r + 1, by omega⟩
        rw [hSh1.2 l hl, hPrev.apply hl]
        apply eval_congr
        intro v hv
        have hvC := C.trans_vars l hl v hv
        cases v with
        | inl i => exact (hSh2.1 i hvC).symm
        | inr m => exact (hSh2.2 m hvC).symm
    have hq4' : ∀ k : Fin (2 * n - 1),
        σ' (.inr (.initB ⟨k.1 + 1, by omega⟩)) = false →
          σ' (.inr (.initB ⟨k.1, by omega⟩)) = true →
            C.IsResetState (fStateAt n ⟨k.1, by omega⟩ σ') := by
      rintro ⟨kv, hkv⟩ hbf hbt
      rw [hbSucc' ⟨kv, hkv⟩] at hbf
      cases kv with
      | zero => rw [hQ.q1] at hbf; cases hbf
      | succ r =>
        rw [hbSucc' ⟨r, by omega⟩] at hbt
        have hPrev := hQ.q4 ⟨r, by omega⟩ hbf hbt
        have hSh := fStateAt_succ_step hn hn2 hStep ⟨r, by omega⟩
        rw [Circuit.isResetState_iff]
        intro l hl
        rw [hSh.2 l hl, hPrev.apply hl]
        apply eval_congr
        intro v hv
        have hvC := C.reset_vars l hl v hv
        cases v with
        | inl i => exact (hSh.1 i hvC).symm
        | inr m => exact (hSh.2 m hvC).symm
    have hq6' : ∀ j : Fin (n - 2),
        σ' (.inr (.phaseE ⟨j.1 + 1, by omega⟩)) = true →
          σ' (.inr (.phaseE ⟨j.1, by omega⟩)) = true := by
      rintro ⟨jv, hjv⟩ hj
      rw [heSucc' ⟨jv, hjv⟩, Bool.and_eq_true, Bool.not_eq_true'] at hj
      cases jv with
      | zero =>
        rw [he0', Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨?_, hj.2⟩
        have hbn1 := hQ.q7 ⟨0, by omega⟩ hj.1
        exact hQ.q2 ⟨n, by omega⟩ (by simpa using hbn1)
      | succ r =>
        rw [heSucc' ⟨r, by omega⟩, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨hQ.q6 ⟨r, by omega⟩ hj.1, hj.2⟩
    have hq7' : ∀ j : Fin (n - 1),
        σ' (.inr (.phaseE j)) = true →
          σ' (.inr (.initB ⟨n + 1 + j.1, by omega⟩)) = true := by
      rintro ⟨jv, hjv⟩ hj
      cases jv with
      | zero =>
        rw [he0', Bool.and_eq_true] at hj
        have hidx : n + 1 + 0 = n + 1 := by omega
        simp only [hidx]
        rw [hbSucc' ⟨n, by omega⟩]
        exact hj.1
      | succ r =>
        rw [heSucc' ⟨r, by omega⟩, Bool.and_eq_true] at hj
        have hidx : n + 1 + (r + 1) = (n + 1 + r) + 1 := by omega
        simp only [hidx]
        rw [hbSucc' ⟨n + 1 + r, by omega⟩]
        exact hQ.q7 ⟨r, by omega⟩ hj.1
    have hq8' : ∀ j : Fin (n - 1),
        σ' (.inr (.initB ⟨2 * n - 1, by omega⟩)) = false →
          σ' (.inr (.initB ⟨n + 1 + j.1, by omega⟩)) = true →
            σ' (.inr (.phaseE j)) = true := by
      rintro ⟨jv, hjv⟩ hbm' hbn'
      have hbmPrev : σ (.inr (.initB ⟨2 * n - 2, by omega⟩)) = false := by
        have h1 := hbSucc' ⟨2 * n - 2, by omega⟩
        have hidx : 2 * n - 2 + 1 = 2 * n - 1 := by omega
        simp only [hidx] at h1
        rw [← h1]; exact hbm'
      have hbm0 : σ (.inr (.initB ⟨2 * n - 1, by omega⟩)) = false := by
        cases h0 : σ (.inr (.initB ⟨2 * n - 1, by omega⟩)) with
        | false => rfl
        | true =>
          have h2 := hQ.q2 ⟨2 * n - 2, by omega⟩
            (by simpa [show 2 * n - 2 + 1 = 2 * n - 1 by omega] using h0)
          rw [hbmPrev] at h2; cases h2
      have heLast0 : σ (.inr (.phaseE ⟨n - 2, by omega⟩)) = false := by
        cases h0 : σ (.inr (.phaseE ⟨n - 2, by omega⟩)) with
        | false => rfl
        | true =>
          have h7 := hQ.q7 ⟨n - 2, by omega⟩ h0
          have hidx : n + 1 + (n - 2) = 2 * n - 1 := by omega
          simp only [hidx] at h7
          rw [hbm0] at h7; cases h7
      cases jv with
      | zero =>
        rw [he0', heLast0]
        have hidx : n + 1 + 0 = n + 1 := by omega
        simp only [hidx] at hbn'
        rw [hbSucc' ⟨n, by omega⟩] at hbn'
        simp [hbn']
      | succ r =>
        rw [heSucc' ⟨r, by omega⟩, heLast0]
        have hidx : n + 1 + (r + 1) = (n + 1 + r) + 1 := by omega
        simp only [hidx] at hbn'
        rw [hbSucc' ⟨n + 1 + r, by omega⟩] at hbn'
        have h8 := hQ.q8 ⟨r, by omega⟩ hbm0 hbn'
        simp [h8]
    have hHoldMatch' : ∀ j ∈ C'.inputs ∩ W'.inputs,
        σ' (.inr (.holdJ j)) = eval σ' (holdInTargetForm n hn2 j) := by
      intro j hj
      rcases Finset.mem_inter.mp hj with ⟨hjC', hjW'⟩
      have hStepJ := hStep.apply (hMemHoldJ j hjW')
      rw [foldedWitnessCircuit_trans_holdJ, loadInMapForm_of_mem C n hn hn2 hjC'] at hStepJ
      cases j with
      | phase p x =>
        have hx : x ∈ C.inputs := by
          simp only [C', unfoldedCircuit_inputs, Finset.mem_image, Finset.mem_product,
            Finset.mem_univ, true_and] at hjC'
          rcases hjC' with ⟨⟨_, x'⟩, hx', heq⟩
          injection heq with _ h; exact h ▸ hx'
        rw [hStepJ]
        by_cases hp : p.1 < n - 1
        · rw [eval_loadInForm_phase_lt n hn2 p hp, eval_holdInTargetForm_phase_lt n hn2 p hp]
          have hidx : n - 2 - p.1 + 1 = n - 1 - p.1 := by omega
          have hsh := (fStateAt_succ_step hn hn2 hStep ⟨n - 2 - p.1, by omega⟩).1 x hx
          simpa [fStateAt_inl, hidx] using hsh.symm
        · rw [eval_loadInForm_phase_last n hn2 p hp, eval_holdInTargetForm_phase_last n hn2 p hp]
          have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
          have hsh := (fStateAt_succ_step hn hn2 hStep ⟨n - 1, by omega⟩).1 x hx
          simpa [fStateAt_inl, hidx] using hsh.symm
      | extra a =>
        simp only [C', unfoldedCircuit_inputs, Finset.mem_image] at hjC'
        rcases hjC' with ⟨_, _, hc⟩
        cases hc
    have hq5' : σ' (.inr (.initB ⟨2 * n - 1, by omega⟩)) = true →
        ∃ i : Fin n,
          (∀ j : Fin (n - 1), i.1 ≤ j.1 → σ' (.inr (.phaseE j)) = false) ∧
          (∀ j : Fin (n - 1), j.1 < i.1 → σ' (.inr (.phaseE j)) = true) ∧
          (if i.1 < n - 1 then
            ∀ αIn : UnfoldIn ι α n → Bool,
              eval (Sum.elim αIn (winMapVal C'.latches (i.1 + 1) (by omega) σ')) W'.prop = true
          else
            (∀ j ∈ C'.inputs ∩ W'.inputs,
              σ' (.inr (.holdJ j)) = eval σ' (holdInTargetForm n hn2 j)) ∧
            eval (Sum.elim (fun j => σ' (.inr (.holdJ j)))
              (winMapVal C'.latches n (le_refl n) σ')) W'.prop = true) := by
      intro hbm'
      have hbmPrev : σ (.inr (.initB ⟨2 * n - 2, by omega⟩)) = true := by
        have h1 := hbSucc' ⟨2 * n - 2, by omega⟩
        have hidx : 2 * n - 2 + 1 = 2 * n - 1 := by omega
        simp only [hidx] at h1
        rw [← h1]; exact hbm'
      cases hbm0 : σ (.inr (.initB ⟨2 * n - 1, by omega⟩)) with
      | false =>
        have heLast0 : σ (.inr (.phaseE ⟨n - 2, by omega⟩)) = false := by
          cases h0 : σ (.inr (.phaseE ⟨n - 2, by omega⟩)) with
          | false => rfl
          | true =>
            have h7 := hQ.q7 ⟨n - 2, by omega⟩ h0
            have hidx : n + 1 + (n - 2) = 2 * n - 1 := by omega
            simp only [hidx] at h7
            rw [hbm0] at h7; cases h7
        have heAll' : ∀ j : Fin (n - 1), σ' (.inr (.phaseE j)) = true := by
          rintro ⟨jv, hjv⟩
          cases jv with
          | zero =>
            rw [he0', heLast0]
            have hbn0 := initB_mono hQ.q2 (r := n) (k := 2 * n - 2) (by omega) (by omega) hbmPrev
            simp [hbn0]
          | succ r =>
            rw [heSucc' ⟨r, by omega⟩, heLast0]
            have hbnr := initB_mono hQ.q2 (r := n + 1 + r) (k := 2 * n - 2)
              (by omega) (by omega) hbmPrev
            have h8 := hQ.q8 ⟨r, by omega⟩ hbm0 hbnr
            simp [h8]
        refine ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, ?_, fun j _ => heAll' j, ?_⟩
        · intro j hj; dsimp only at hj; have := j.2; omega
        · simp only [lt_irrefl, ↓reduceIte]
          refine ⟨hHoldMatch', ?_⟩
          let α₀ : UnfoldIn ι α n → Bool := fun j => eval σ (loadInMapForm C n hn hn2 j)
          let σ₀ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool :=
            Sum.elim α₀ (winMapVal C'.latches (n - 1) (by omega) σ)
          let σW' : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool :=
            Sum.elim (fun j => σ' (.inr (.holdJ j))) (winMapVal C'.latches n (le_refl n) σ')
          let σW'₂ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool :=
            Sum.elim α₀ (winMapVal C'.latches n (le_refl n) σ')
          have hC'R : C'.IsResetState σ₀ := by
            rw [unfoldedCircuit_isResetState_iff]
            refine ⟨?_, ?_⟩
            · have hR0 := hQ.q4 ⟨2 * n - 2, by omega⟩
                (by simpa [show 2 * n - 2 + 1 = 2 * n - 1 by omega] using hbm0) hbmPrev
              rw [Circuit.isResetState_iff]
              intro l hl
              have hP0 := unfoldPhaseState_winMap (C := C) hn (n - 1) (by omega) α₀ σ ⟨0, hn⟩
              have hidx : n - 1 + (n - 1 - 0) = 2 * n - 2 := by omega
              have hAgree : ∀ v ∈ vars (C.reset l),
                  unfoldPhaseState n hn ⟨0, hn⟩ σ₀ v = fStateAt n ⟨2 * n - 2, by omega⟩ σ v := by
                intro v hv
                have hvC := C.reset_vars l hl v hv
                cases v with
                | inl x => simpa only [σ₀, hidx] using hP0.2 (by dsimp only; omega) x hvC
                | inr k => simpa only [σ₀, hidx] using hP0.1 k hvC
              rw [eval_congr hAgree]
              have h1 := hP0.1 l hl
              simp only [hidx] at h1
              exact h1.trans (hR0.apply hl)
            · intro p
              rw [Circuit.isStep_iff]
              intro l hl
              have hPp := unfoldPhaseState_winMap (C := C) hn (n - 1) (by omega) α₀ σ
                ⟨p.1, by omega⟩
              have hPp1 := unfoldPhaseState_winMap (C := C) hn (n - 1) (by omega) α₀ σ
                ⟨p.1 + 1, by omega⟩
              have hidx1 : n - 1 + (n - 1 - (p.1 + 1)) + 1 = n - 1 + (n - 1 - p.1) := by omega
              have hbp := initB_mono hQ.q2 (r := n - 1 + (n - 1 - p.1)) (k := 2 * n - 2)
                (by omega) (by omega) hbmPrev
              have hStp := hQ.q3 ⟨n - 1 + (n - 1 - (p.1 + 1)), by omega⟩
                (by simpa [hidx1] using hbp)
              have hAgree : ∀ v ∈ vars (C.trans l),
                  unfoldPhaseState n hn ⟨p.1, by omega⟩ σ₀ v =
                    fStateAt n ⟨n - 1 + (n - 1 - p.1), by omega⟩ σ v := by
                intro v hv
                have hvC := C.trans_vars l hl v hv
                cases v with
                | inl x => simpa only [σ₀] using hPp.2 p.2 x hvC
                | inr k => simpa only [σ₀] using hPp.1 k hvC
              rw [eval_congr hAgree]
              simpa only [σ₀, hidx1] using ((hPp1.1 l hl).trans (hStp.apply hl))
          have hW'InAgree : ∀ j ∈ W'.inputs, σW' (.inl j) = σW'₂ (.inl j) := by
            intro j hj
            have h := hStep.apply (hMemHoldJ j hj)
            simpa [σW', σW'₂, α₀, W] using h
          have hW'C'Agree : ∀ l ∈ C'.latches, σW'₂ (.inr l) = σ₀ (.inr l) := by
            intro l hl
            have hsh := winMapVal_shift_C' hn hn2 hStep (w := n - 1) (by omega) hl
            have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
            simpa only [σW'₂, σ₀, Sum.elim_inr, hidx] using hsh
          have hW'R : W'.IsResetState σW'₂ := by
            rw [Circuit.isResetState_iff]
            intro l hlW'
            by_cases hlC' : l ∈ C'.latches
            · rw [hW'C'Agree l hlC', hC'R.apply hlC']
              have hEq := (hW'.sim.reset_equiv l (Finset.mem_inter.mpr ⟨hlC', hlW'⟩)).eval_eq σW'₂
              rw [← hEq]
              apply eval_congr
              intro v hv
              have hvC' := C'.reset_vars l hlC' v hv
              cases v with
              | inl j => rfl
              | inr k => exact (hW'C'Agree k hvC').symm
            · let rankW' := (Circuit.stratified_iff.mp hW'.stratified).choose
              have hRankW' := (Circuit.stratified_iff.mp hW'.stratified).choose_spec
              let σSub : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool := fun
                | .inl j => σ₀ (.inl j)
                | .inr k => eval σ₀ (W'.resetSubst rankW' C'.latches k)
              have hSubEq : ∀ k ∈ W'.latches, σW'₂ (.inr k) = σSub (.inr k) := by
                intro k hkW'
                by_cases hkC' : k ∈ C'.latches
                · rw [hW'C'Agree k hkC']
                  simp [σSub, W'.resetSubst_of_mem_fixed rankW' C'.latches hkC']
                · have hStK := hStep.apply (hMemAuxN k hkW' hkC')
                  rw [show W.trans (.auxN k) = _ from
                    foldedWitnessCircuit_trans_auxN C n hn hn2 W' hW'.stratified k] at hStK
                  simp only [eval_iteForm, eval_atom, hbm0, Bool.false_eq_true, ↓reduceIte,
                    eval_subst] at hStK
                  have hSubK : (fun v => eval σ (Sum.elim (loadInMapForm C n hn hn2)
                      (winMapForm C'.latches (n - 1) (by omega)) v)) = σ₀ := by
                    funext v
                    cases v with
                    | inl j => rfl
                    | inr m => exact (winMapVal_eq C'.latches (n - 1) (by omega) σ m).symm
                  rw [hSubK] at hStK
                  simpa only [σW'₂, σSub, Sum.elim_inr, winMapVal_of_notMem _ _ _ _ hkC'] using hStK
              have hOut : σSub (.inr l) = eval σSub (W'.reset l) := by
                have h :=
                  W'.eval_resetSubst_isReset_outside rankW' C'.latches hRankW' σ₀ l hlW' hlC'
                dsimp only at h
                exact h.trans (eval_congr fun v _ => by cases v <;> rfl)
              rw [hSubEq l hlW', hOut]
              apply eval_congr
              intro v hv
              have hvW' := W'.reset_vars l hlW' v hv
              cases v with
              | inl j => rfl
              | inr k => exact (hSubEq k hvW').symm
          have hQ₂ := hW'.inductiveInv.init hW'R
          rw [← hQ₂]
          apply eval_congr
          intro v hv
          cases v with
          | inl j => exact hW'InAgree j (W'.prop_vars (.inl j) hv)
          | inr k => rfl
      | true =>
        rcases hQ.q5 hbm0 with ⟨i, hM1, hM2, hBody⟩
        by_cases hi : i.1 < n - 1
        · have heLast0 : σ (.inr (.phaseE ⟨n - 2, by omega⟩)) = false :=
            hM1 ⟨n - 2, by omega⟩ (by dsimp only; omega)
          have hbn0 : σ (.inr (.initB ⟨n, by omega⟩)) = true :=
            initB_mono hQ.q2 (r := n) (k := 2 * n - 1) (by omega) (by omega) hbm0
          have hMask1' : ∀ j : Fin (n - 1), i.1 + 1 ≤ j.1 → σ' (.inr (.phaseE j)) = false := by
            rintro ⟨jv, hjv⟩ hj
            dsimp only at hj
            cases jv with
            | zero => omega
            | succ r =>
              rw [heSucc' ⟨r, by omega⟩, heLast0, hM1 ⟨r, by omega⟩ (by dsimp only; omega)]
              rfl
          have hMask2' : ∀ j : Fin (n - 1), j.1 < i.1 + 1 → σ' (.inr (.phaseE j)) = true := by
            rintro ⟨jv, hjv⟩ hj
            dsimp only at hj
            cases jv with
            | zero => rw [he0', hbn0, heLast0]; rfl
            | succ r =>
              rw [heSucc' ⟨r, by omega⟩, heLast0, hM2 ⟨r, by omega⟩ (by dsimp only; omega)]
              rfl
          have hWinShift : ∀ l ∈ W'.latches,
              winMapVal C'.latches (i.1 + 2) (by omega) σ' l =
                winMapVal C'.latches (i.1 + 1) (by omega) σ l := by
            intro l hlW'
            by_cases hlC' : l ∈ C'.latches
            · exact winMapVal_shift_C' hn hn2 hStep (w := i.1 + 1) (by omega) hlC'
            · have hStL := hStep.apply (hMemAuxN l hlW' hlC')
              rw [show W.trans (.auxN l) = _ from
                foldedWitnessCircuit_trans_auxN C n hn hn2 W' hW'.stratified l] at hStL
              simp only [eval_iteForm, eval_atom, hbm0, heLast0, ↓reduceIte,
                Bool.false_eq_true] at hStL
              simpa only [winMapVal_of_notMem _ _ _ _ hlC'] using hStL
          simp only [hi, ↓reduceIte] at hBody
          refine ⟨⟨i.1 + 1, by omega⟩, hMask1', hMask2', ?_⟩
          by_cases hi1 : i.1 + 1 < n - 1
          · simp only [hi1, ↓reduceIte]
            intro αIn
            have h0 := hBody αIn
            rw [← h0]
            apply eval_congr
            intro v hv
            cases v with
            | inl j => rfl
            | inr l =>
              have hlW' : l ∈ W'.latches := W'.prop_vars (.inr l) hv
              have hidx : i.1 + 1 + 1 = i.1 + 2 := by omega
              simpa only [Sum.elim_inr, hidx] using hWinShift l hlW'
          · simp only [hi1, ↓reduceIte]
            refine ⟨hHoldMatch', ?_⟩
            have h0 := hBody (fun j => σ' (.inr (.holdJ j)))
            rw [← h0]
            apply eval_congr
            intro v hv
            cases v with
            | inl j => rfl
            | inr l =>
              have hlW' : l ∈ W'.latches := W'.prop_vars (.inr l) hv
              have hidx : i.1 + 2 = n := by omega
              simpa only [Sum.elim_inr, hidx] using hWinShift l hlW'
        · have heLast0 : σ (.inr (.phaseE ⟨n - 2, by omega⟩)) = true :=
            hM2 ⟨n - 2, by omega⟩ (by dsimp only; omega)
          have heAllFalse' : ∀ j : Fin (n - 1), σ' (.inr (.phaseE j)) = false := by
            rintro ⟨jv, hjv⟩
            cases jv with
            | zero => rw [he0', heLast0]; simp
            | succ r => rw [heSucc' ⟨r, by omega⟩, heLast0]; simp
          simp only [hi, ↓reduceIte] at hBody
          rcases hBody with ⟨hMatch0, hQHold0⟩
          refine ⟨⟨0, hn⟩, fun j _ => heAllFalse' j, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
          have h0lt : 0 < n - 1 := by omega
          simp only [h0lt, ↓reduceIte]
          intro αIn
          let α₀ : UnfoldIn ι α n → Bool := fun j =>
            if j ∈ W'.inputs then σ (.inr (.holdJ j)) else eval σ (holdInTargetForm n hn2 j)
          let σ₀ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool :=
            Sum.elim α₀ (winMapVal C'.latches n (le_refl n) σ)
          let σ₁ : UnfoldIn ι α n ⊕ UnfoldLatch ι κ β n → Bool :=
            Sum.elim αIn (winMapVal C'.latches 1 (by omega) σ')
          have hα₀_C' : ∀ j ∈ C'.inputs, α₀ j = eval σ (holdInTargetForm n hn2 j) := by
            intro j hjC'
            dsimp only [α₀]
            split_ifs with hjW'
            · exact hMatch0 j (Finset.mem_inter.mpr ⟨hjC', hjW'⟩)
            · rfl
          have hQ₀ : eval σ₀ W'.prop = true := by
            rw [← hQHold0]
            apply eval_congr
            intro v hv
            cases v with
            | inl j => simp [σ₀, α₀, W'.prop_vars (.inl j) hv]
            | inr l => rfl
          have hallStep0 : ∀ k : Fin (2 * n - 1),
              C.IsStep (fStateAt n ⟨k.1 + 1, by omega⟩ σ) (fStateAt n ⟨k.1, by omega⟩ σ) :=
            fun k => hQ.q3 k (initB_mono hQ.q2 (r := k.1 + 1) (k := 2 * n - 1)
              (by omega) (by omega) hbm0)
          have hWin01 : ∀ l ∈ C'.latches,
              winMapVal C'.latches 1 (by omega) σ' l =
                winMapVal C'.latches 0 (Nat.zero_le n) σ l :=
            fun l hl => winMapVal_shift_C' hn hn2 hStep (w := 0) hn hl
          have hC'Step : C'.IsStep σ₀ σ₁ := by
            rw [unfoldedCircuit_isStep_iff]
            refine ⟨?_, ?_, ?_⟩
            · intro p x hx
              have hlMem : UnfoldLatch.histIn p x ∈ C'.latches := by
                rw [unfoldedCircuit_latches]
                exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨(p, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
              have hjMem : UnfoldIn.phase ⟨p.1, by omega⟩ x ∈ C'.inputs := by
                rw [unfoldedCircuit_inputs]
                exact Finset.mem_image.mpr
                  ⟨(⟨p.1, by omega⟩, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
              simp only [σ₁, σ₀, Sum.elim_inr, Sum.elim_inl]
              rw [hWin01 _ hlMem, hα₀_C' _ hjMem, winMapVal_of_mem _ _ _ _ hlMem,
                eval_winLatchForm_histIn, eval_holdInTargetForm_phase_lt n hn2 _ p.2]
              simp
            · rw [Circuit.isStep_iff]
              intro l hl
              have hPrev := unfoldPhaseState_winMap (C := C) hn n (le_refl n) α₀ σ
                ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
              have hNext := unfoldPhaseState_winMap (C := C) hn 0 (Nat.zero_le n) αIn σ ⟨0, hn⟩
              have hlMem : UnfoldLatch.phase ⟨0, hn⟩ l ∈ C'.latches := by
                rw [unfoldedCircuit_latches]
                exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨(⟨0, hn⟩, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩)
              have hAgree : ∀ v ∈ vars (C.trans l),
                  unfoldPhaseState n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ σ₀ v =
                    fStateAt n ⟨n, by omega⟩ σ v := by
                intro v hv
                have hvC := C.trans_vars l hl v hv
                cases v with
                | inl x =>
                  have hxMem : UnfoldIn.phase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ x ∈ C'.inputs := by
                    rw [unfoldedCircuit_inputs]
                    exact Finset.mem_image.mpr
                      ⟨(⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, x),
                        Finset.mem_product.mpr ⟨Finset.mem_univ _, hvC⟩, rfl⟩
                  simp only [unfoldPhaseState_inl,
                    uPhaseIn_of_not_lt n hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (lt_irrefl _),
                    eval_uIn, σ₀, Sum.elim_inl]
                  rw [hα₀_C' _ hxMem, eval_holdInTargetForm_phase_last n hn2 _ (lt_irrefl _)]
                  exact (fStateAt_inl n ⟨n, by omega⟩ σ x).symm
                | inr k =>
                  have h1 := hPrev.1 k hvC
                  have hidx : n + (n - 1 - (n - 1)) = n := by omega
                  simpa only [σ₀, hidx] using h1
              rw [eval_congr hAgree]
              have hL1 : unfoldPhaseState n hn ⟨0, hn⟩ σ₁ (.inr l) =
                  fStateAt n ⟨n - 1, by omega⟩ σ (.inr l) := by
                simp only [unfoldPhaseState_inr, σ₁, Sum.elim_inr]
                rw [hWin01 _ hlMem]
                have h2 := hNext.1 l hl
                simp only [unfoldPhaseState_inr, Sum.elim_inr, Nat.zero_add, Nat.sub_zero] at h2
                exact h2
              rw [hL1]
              have hst := (hallStep0 ⟨n - 1, by omega⟩).apply hl
              have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
              simpa [hidx] using hst
            · intro p
              rw [Circuit.isStep_iff]
              intro l hl
              have hPp := unfoldPhaseState_winMap (C := C) hn 0 (Nat.zero_le n) αIn σ
                ⟨p.1, by omega⟩
              have hPp1 := unfoldPhaseState_winMap (C := C) hn 0 (Nat.zero_le n) αIn σ
                ⟨p.1 + 1, by omega⟩
              have hAgree : ∀ v ∈ vars (C.trans l),
                  unfoldPhaseState n hn ⟨p.1, by omega⟩ σ₁ v =
                    fStateAt n ⟨n - 1 - p.1, by omega⟩ σ v := by
                intro v hv
                have hvC := C.trans_vars l hl v hv
                cases v with
                | inl x =>
                  have hxMem : UnfoldLatch.histIn p x ∈ C'.latches := by
                    rw [unfoldedCircuit_latches]
                    exact Finset.mem_union_right _ (Finset.mem_image.mpr
                      ⟨(p, x), Finset.mem_product.mpr ⟨Finset.mem_univ _, hvC⟩, rfl⟩)
                  simp only [unfoldPhaseState_inl, uPhaseIn_of_lt n hn ⟨p.1, by omega⟩ p.2,
                    eval_uLatchedIn, σ₁, Sum.elim_inr]
                  rw [hWin01 _ hxMem]
                  have h2 := hPp.2 p.2 x hvC
                  simp only [unfoldPhaseState_inl, uPhaseIn_of_lt n hn ⟨p.1, by omega⟩ p.2,
                    eval_uLatchedIn, Sum.elim_inr, Nat.zero_add] at h2
                  exact h2
                | inr k =>
                  have hkMem : UnfoldLatch.phase ⟨p.1, by omega⟩ k ∈ C'.latches := by
                    rw [unfoldedCircuit_latches]
                    exact Finset.mem_union_left _ (Finset.mem_image.mpr
                      ⟨(⟨p.1, by omega⟩, k), Finset.mem_product.mpr ⟨Finset.mem_univ _, hvC⟩, rfl⟩)
                  simp only [unfoldPhaseState_inr, σ₁, Sum.elim_inr]
                  rw [hWin01 _ hkMem]
                  simpa only [unfoldPhaseState_inr, Sum.elim_inr, Nat.zero_add] using hPp.1 k hvC
              rw [eval_congr hAgree]
              have hlMem : UnfoldLatch.phase ⟨p.1 + 1, by omega⟩ l ∈ C'.latches := by
                rw [unfoldedCircuit_latches]
                exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨(⟨p.1 + 1, by omega⟩, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩)
              simp only [unfoldPhaseState_inr, σ₁, Sum.elim_inr]
              rw [hWin01 _ hlMem]
              have hL1 := hPp1.1 l hl
              simp only [unfoldPhaseState_inr, Sum.elim_inr, Nat.zero_add] at hL1
              have hidx : n - 1 - (p.1 + 1) + 1 = n - 1 - p.1 := by omega
              have hst := (hallStep0 ⟨n - 1 - (p.1 + 1), by omega⟩).apply hl
              exact hL1.trans (by simpa only [hidx] using hst)
          have hW'Step : W'.IsStep σ₀ σ₁ := by
            rw [Circuit.isStep_iff]
            intro l hlW'
            by_cases hlC' : l ∈ C'.latches
            · rw [hC'Step.apply hlC']
              exact (hW'.sim.trans_equiv l (Finset.mem_inter.mpr ⟨hlC', hlW'⟩)).eval_eq σ₀
            · have hStL := hStep.apply (hMemAuxN l hlW' hlC')
              rw [show W.trans (.auxN l) = _ from
                foldedWitnessCircuit_trans_auxN C n hn hn2 W' hW'.stratified l] at hStL
              simp only [eval_iteForm, eval_atom, hbm0, heLast0, ↓reduceIte, eval_subst] at hStL
              have hAgreeT : eval σ₀ (W'.trans l) =
                  eval (fun v => eval σ (Sum.elim (fun j => .atom (.inr (.holdJ j)))
                    (winMapForm C'.latches n (le_refl n)) v)) (W'.trans l) := by
                apply eval_congr
                intro v hv
                have hvW' := W'.trans_vars l hlW' v hv
                cases v with
                | inl j => simp [σ₀, α₀, hvW']
                | inr k => exact winMapVal_eq C'.latches n (le_refl n) σ k
              rw [hAgreeT]
              simpa only [σ₁, Sum.elim_inr, winMapVal_of_notMem _ _ _ _ hlC'] using hStL
          simpa [σ₁] using hW'.inductiveInv.step hQ₀ hW'Step
    have hq0' : eval (fStateAt n ⟨0, by omega⟩ σ') C.prop = true := by
      cases hbm' : σ' (.inr (.initB ⟨2 * n - 1, by omega⟩)) with
      | false => exact q0_of_not_initB_last hn2 hSafeC hb0' hq2' hq3' hq4' hbm'
      | true =>
        rcases hq5' hbm' with ⟨i, _, _, hBody⟩
        exact q0_of_q5 hn hn2 hW' hq3' hq2' hbm' ⟨i, hBody⟩
    exact ⟨hq0', hb0', hq2', hq3', hq4', hq5', hq6', hq7', hq8'⟩

/-- Theorem `thm:nfolded` (`main.tex:900-908`, `1470-1594`) for `n ≥ 2`: if `C` is stratified and
`W'` is a witness circuit of `unfoldedCircuit C n hn`, then `foldedWitnessCircuit C n hn hn2 W'`
is a witness circuit of `C.map FoldIn.orig FoldLatch.origL`. -/
theorem foldedWitnessCircuit_isWitness {C : Circuit ι κ} (hStratC : C.Stratified)
    (n : ℕ) (hn : 0 < n) (hn2 : 2 ≤ n)
    {W' : Circuit (UnfoldIn ι α n) (UnfoldLatch ι κ β n)}
    (hW' : IsWitnessCircuit W' (unfoldedCircuit (α := α) (β := β) C n hn)) :
    IsWitnessCircuit (foldedWitnessCircuit C n hn hn2 W' hW'.stratified)
      (C.map (FoldIn.orig (α := α) (n := n))
        (FoldLatch.origL (ι := ι) (α := α) (β := β) (n := n))) :=
  ⟨foldedWitnessCircuit_stratified hStratC n hn hn2 hW'.stratified,
   foldedWitnessCircuit_restrictedSim C n hn hn2 W' hW'.stratified,
   foldedWitnessCircuit_inductive hn hn2 hW'⟩

end FoldInductive

/-! ### End-to-end Phase Abstraction Certification Soundness -/

section EndToEnd

variable {ι κ α β : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

/-- End-to-end soundness of the phase abstraction certification pipeline (`fig:pa`, `fig:pacert`,
`main.tex:391-412`, `910-911`): given a stratified circuit `C`, a cube lasso with periodic signals
`(d, n)`, bounded model checking up to `d - 1`, and a backend witness circuit `W_red` for the
COI-reduced rewritten factored unfolded forwarded circuit (satisfying latch freshness), backward
certification yields a valid witness circuit for `forwardedCircuit C d` and proves `C.IsSafe`. -/
theorem phaseAbstraction_certification_sound {C : Circuit ι κ} (hStratC : C.Stratified)
    {δ ω d n δ' ω' : ℕ} (hn : 0 < n) (hd : d ≤ δ)
    (lasso : CubeLasso C δ ω) (hδ : δ' * n + d = δ) (hω : (ω' + 1) * n = ω + 1)
    (sig : ∀ l ∈ C.latches, PeriodicSignal lasso l d n)
    (hBmc : ∀ k < d, ∀ s : Fin (k + 1) → (ι ⊕ κ → Bool),
      C.IsResetState (s 0) → C.Unrolling k s → eval (s (Fin.last k)) C.prop = true)
    {C_rew W_red : Circuit (UnfoldIn (ForwardIn ι d) α n)
      (UnfoldLatch (ForwardIn ι d) (ForwardLatch κ d) β n)}
    (hRew : IsRewriteCircuit C_rew
      ((unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn).factorCircuit
        (unfoldedSignalMap (β := β) sig)
        (unfoldedSignalMap_mem_latches (α := α) (β := β) hn sig)))
    (hWred : IsWitnessCircuit W_red C_rew.reducedCircuit)
    (hFresh : Disjoint (C_rew.latches \ C_rew.reducedCircuit.latches) W_red.latches) :
    C.IsSafe := by
  have hStratFwd : (forwardedCircuit C d).Stratified := forwardedCircuit_stratified hStratC d
  have hWrew : IsWitnessCircuit W_red C_rew := isWitnessCircuit_of_reduced hWred hFresh
  have hWfac : IsWitnessCircuit W_red
      ((unfoldedCircuit (α := α) (β := β) (forwardedCircuit C d) n hn).factorCircuit
        (unfoldedSignalMap (β := β) sig)
        (unfoldedSignalMap_mem_latches (α := α) (β := β) hn sig)) :=
    isWitnessCircuit_of_rewrite hRew hWrew
  have hWunf := compositeWitnessCircuit_unfolded_isWitness (α := α) (β := β) hStratC hn hd lasso
    hδ hω sig hWfac
  have hSafeFwd : (forwardedCircuit C d).IsSafe := by
    by_cases hn1 : n = 1
    · subst hn1
      have hW1 := foldedWitnessOne_isWitness hWunf
      exact (Circuit.isSafe_map_iff unfoldOneIn_injective unfoldOneLatch_injective _).mp
        (safe_of_isWitnessCircuit hW1)
    · have hn2 : 2 ≤ n := by omega
      have hWn := foldedWitnessCircuit_isWitness hStratFwd n hn hn2 hWunf
      exact (Circuit.isSafe_map_iff FoldIn.orig_injective FoldLatch.origL_injective _).mp
        (safe_of_isWitnessCircuit hWn)
  exact (isSafe_iff_bmc_and_forwardedCircuit_isSafe C d).mpr ⟨hBmc, hSafeFwd⟩

end EndToEnd

end Papers.arxiv_2405_04297

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.OperatorJets
public import Papers.arxiv_2401_14689.EntanglementCoeffs

import Papers.arxiv_2401_14689.EntanglementEvaluation

/-!
# Projector Chains and Riesz Projector Taylor Jets (`P₀`, `P_{i,n}`, `P_{i,n}^{[\kappa]}`)

Sections 3–4 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex` L1825–1920):
action of the unperturbed Riesz projections `P₀` and `1 - P₀` on multilinear resolvent chains
`\mathcal{P}` at `p = 2` (`remarkinoid`: `insideloop`, `outsideloop`), multilinear slot
linearity and contour representation of `calP`, bivariate Taylor jet operators `PJetXY` /
`PDegXY` / `PJetY` / `PDegY` (`Psani`), and Fourier harmonic parts `PJetModeXY`.

## Formalization notes

None in this module (see `OperatorJets` and `EntanglementEvaluation` for Erratum 2 on
`paritymatters` and `entexp2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate Interval

/-! ### 1. Action of `P₀` and `1 - P₀` on `\mathcal{P}` chains at `p = 2` (`remarkinoid`) -/

/-- Cumulative mode shift `j_m = j + \sum_{s=1}^m \kappa_s` along the reversed `\mathcal{P}`
chain `ls`. -/
def modeJetPrefix (j : ℤ) (ls : List ((ℕ × ℕ) × ℤ)) (m : ℕ) : ℤ :=
  j + ((ls.reverse.take m).map Prod.snd).sum

theorem modeJetPrefix_def (j : ℤ) (ls : List ((ℕ × ℕ) × ℤ)) (m : ℕ) :
    modeJetPrefix j ls m = j + ((ls.reverse.take m).map Prod.snd).sum := by rfl

private theorem modePrefix_map_BJetModeOp (p : ℕ) (j : ℤ) (ls : List ((ℕ × ℕ) × ℤ)) (m : ℕ) :
    modePrefix j ((ls.map fun x ↦ (x.2, BJetModeOp p x.1.1 x.1.2 x.2)).reverse) m =
      modeJetPrefix j ls m := by
  simp [modePrefix_def, modeJetPrefix_def, List.map_reverse, List.map_take, List.map_map,
    Function.comp_def]

/-- Unsigned scalar summand `\sigma_1 \cdots \sigma_{q-1} (\prod_m B_{\ell_m}^{[\kappa_m]})
\mathcal{R}` in Remark 4.5 (`remarkinoid`, `outsideloop`, `insideloop`). -/
def calPJetTerm (r : ℝ) (ls : List ((ℕ × ℕ) × ℤ)) (hne : ls ≠ [])
    (j : ℤ) (σ : Sign) (τs : Fin (ls.length - 1) → Sign) (σLast : Sign) : ℂ :=
  let q := ls.length - 1
  let σs : Fin ls.length → Sign :=
    Equiv.piCongrLeft' (fun _ ↦ Sign)
      (finCongr (Nat.succ_pred_eq_of_pos (List.length_pos_of_ne_nil hne)))
      (Fin.snoc τs σLast)
  (∏ m : Fin q, (τs m).toComplex) *
    (∏ m : Fin ls.length,
      entCoeff 2
        (BJetModeOp 2 (ls.reverse[m.1]'(by simp)).1.1 (ls.reverse[m.1]'(by simp)).1.2
          (ls.reverse[m.1]'(by simp)).2)
        (modeJetPrefix j ls (m.1 + 1)) (modeJetPrefix j ls m.1) (σs m) (sigAt σ σs m.1)) *
    generalResidue 2 r
      ((j, σ) :: List.ofFn fun m : Fin ls.length ↦ (modeJetPrefix j ls (m.1 + 1), σs m))

theorem calPJetTerm_def (r : ℝ) (ls : List ((ℕ × ℕ) × ℤ)) (hne : ls ≠ [])
    (j : ℤ) (σ : Sign) (τs : Fin (ls.length - 1) → Sign) (σLast : Sign) :
    calPJetTerm r ls hne j σ τs σLast =
      let q := ls.length - 1
      let σs : Fin ls.length → Sign :=
        Equiv.piCongrLeft' (fun _ ↦ Sign)
          (finCongr (Nat.succ_pred_eq_of_pos (List.length_pos_of_ne_nil hne)))
          (Fin.snoc τs σLast)
      (∏ m : Fin q, (τs m).toComplex) *
        (∏ m : Fin ls.length,
          entCoeff 2
            (BJetModeOp 2 (ls.reverse[m.1]'(by simp)).1.1 (ls.reverse[m.1]'(by simp)).1.2
              (ls.reverse[m.1]'(by simp)).2)
            (modeJetPrefix j ls (m.1 + 1)) (modeJetPrefix j ls m.1) (σs m) (sigAt σ σs m.1)) *
        generalResidue 2 r
          ((j, σ) :: List.ofFn fun m : Fin ls.length ↦ (modeJetPrefix j ls (m.1 + 1), σs m)) := by
  rfl

/-- Expansion of `\mathcal{P}[\mathcal{B}_{\ell_q}^{[\kappa_q]}, \dots,
\mathcal{B}_{\ell_1}^{[\kappa_1]}] f_j^\sigma` at `p = 2` (`hppar` specialized to `p = 2`). -/
theorem calP_BJetModeOp_fEig_two {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (ls : List ((ℕ × ℕ) × ℤ)) (hne : ls ≠ []) (j : ℤ) (σ : Sign) :
    calP 2 r (ls.map fun x ↦ BJetModeOp 2 x.1.1 x.1.2 x.2) (inclYX (fEig j σ (1 / 4))) =
      ∑ τs : Fin (ls.length - 1) → Sign,
        ∑ σLast : Sign,
          (σLast.toComplex * calPJetTerm r ls hne j σ τs σLast) •
            fEig (j + (ls.map Prod.snd).sum) σLast (1 / 4) := by
  have hmu : muBar 2 = 1 / 4 := by simp [muBar_def]
  let ops : List (ℤ × (YSpace →L[ℂ] XSpace)) :=
    ls.map fun x ↦ (x.2, BJetModeOp 2 x.1.1 x.1.2 x.2)
  have hops_shift : ∀ x ∈ ops, IsModeShift x.1 x.2 := by
    intro x hx
    rcases List.mem_map.1 hx with ⟨y, _, rfl⟩
    exact isModeShift_BJetModeOp 2 y.1.1 y.1.2 y.2
  have hj_ne : ∀ m ≤ ops.length, (modePrefix j ops.reverse m : ℝ) + muBar 2 ≠ 0 := by
    intro m _; rw [hmu]; exact add_quarter_ne_zero _
  have hcalP := calP_modeShift_fEig hr ops hops_shift j hj_ne σ
  have hmap_ops : ops.map Prod.snd = ls.map fun x ↦ BJetModeOp 2 x.1.1 x.1.2 x.2 := by
    simp [ops, List.map_map, Function.comp_def]
  rw [← hmu, ← hmap_ops, hcalP]
  have hlen_ops : ops.length = ls.length := List.length_map _
  have hpos : 0 < ls.length := List.length_pos_of_ne_nil hne
  have hsucc : (ls.length - 1) + 1 = ops.length := by rw [hlen_ops]; omega
  let e1 : (Fin ((ls.length - 1) + 1) → Sign) ≃ (Fin ops.length → Sign) :=
    Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr hsucc)
  let e2 : Sign × (Fin (ls.length - 1) → Sign) ≃ (Fin ((ls.length - 1) + 1) → Sign) :=
    Fin.snocEquiv fun _ ↦ Sign
  rw [← Equiv.sum_comp (e2.trans e1), Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun τs _ ↦ Finset.sum_congr rfl fun σLast _ ↦ ?_
  have hmode_top : modePrefix j ops.reverse ops.length = j + (ls.map Prod.snd).sum := by
    have hrev_len : ops.reverse.length = ops.length := List.length_reverse
    rw [← hrev_len, modePrefix_length, List.map_reverse, List.sum_reverse]
    simp [ops, List.map_map, Function.comp_def]
  let σsOps : Fin ops.length → Sign := (e2.trans e1) (σLast, τs)
  let σsLs : Fin ls.length → Sign :=
    Equiv.piCongrLeft' (fun _ ↦ Sign) (finCongr (Nat.succ_pred_eq_of_pos hpos))
      (Fin.snoc τs σLast)
  have hσ_eq (k : ℕ) (hk1 : k < ops.length) (hk2 : k < ls.length) :
      σsOps ⟨k, hk1⟩ = σsLs ⟨k, hk2⟩ := by
    dsimp [σsOps, σsLs, e1, e2, Equiv.piCongrLeft', Fin.snocEquiv, finCongr]
  have hsig_eq (k : ℕ) : sigAt σ σsOps k = sigAt σ σsLs k := by
    rcases k with _ | k
    · rw [sigAt_zero, sigAt_zero]
    · by_cases hk : k < ls.length
      · have hk' : k < ops.length := by rw [hlen_ops]; exact hk
        simp only [sigAt_succ_lt σ σsLs hk, sigAt_succ_lt σ σsOps hk']
        exact hσ_eq k hk' hk
      · have hk' : ¬k < ops.length := by rw [hlen_ops]; exact hk
        simp only [sigAt_succ_not_lt σ σsLs hk, sigAt_succ_not_lt σ σsOps hk']
  have hsig_top : sigAt σ σsOps ops.length = σLast := by
    obtain ⟨q, hq_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hop_q : ops.length = q + 1 := by rw [hlen_ops, hq_eq]
    have hlt : q < ops.length := by omega
    have hlen_eq : sigAt σ σsOps ops.length = sigAt σ σsOps (q + 1) :=
      congrArg (sigAt σ σsOps) hop_q
    have h1 : sigAt σ σsOps ops.length = σsOps ⟨q, hlt⟩ := by
      rw [hlen_eq, sigAt_succ_lt σ σsOps hlt]
    rw [h1, hσ_eq q hlt (by omega)]
    dsimp [σsLs, Equiv.piCongrLeft', finCongr]
    have hfin : (⟨q, by omega⟩ : Fin ((ls.length - 1) + 1)) = Fin.last (ls.length - 1) := by
      ext; simp; omega
    rw [hfin, Fin.snoc_last]
  have hprod_split :
      (∏ m : Fin ops.length,
        (σsOps m).toComplex *
          entCoeff 2 (ops.reverse[m.1]'(by simp [m.2])).2
            (modePrefix j ops.reverse (m.1 + 1)) (modePrefix j ops.reverse m.1)
            (σsOps m) (sigAt σ σsOps m.1)) =
      σLast.toComplex * (∏ m : Fin (ls.length - 1), (τs m).toComplex) *
        ∏ m : Fin ls.length,
          entCoeff 2
            (BJetModeOp 2 (ls.reverse[m.1]'(by simp)).1.1 (ls.reverse[m.1]'(by simp)).1.2
              (ls.reverse[m.1]'(by simp)).2)
            (modeJetPrefix j ls (m.1 + 1)) (modeJetPrefix j ls m.1)
            (σsLs m) (sigAt σ σsLs m.1) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    · rw [← (finCongr hsucc).prod_comp, Fin.prod_univ_castSucc]
      have hcast : (∏ i : Fin (ls.length - 1),
            (σsOps (finCongr hsucc i.castSucc)).toComplex) =
          ∏ i : Fin (ls.length - 1), (τs i).toComplex := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hfin : (finCongr hsucc i.castSucc : Fin ops.length) =
            ⟨i.1, by simp [hlen_ops]; omega⟩ := rfl
        rw [hfin, hσ_eq i.1 _ (by omega)]
        dsimp [σsLs, Equiv.piCongrLeft', finCongr]
        have hf : (⟨i.1, by omega⟩ : Fin ((ls.length - 1) + 1)) = i.castSucc := by ext; rfl
        rw [hf, Fin.snoc_castSucc]
      have hlast : (σsOps (finCongr hsucc (Fin.last (ls.length - 1)))).toComplex =
          σLast.toComplex := by
        have hfin : (finCongr hsucc (Fin.last (ls.length - 1)) : Fin ops.length) =
            ⟨ls.length - 1, by simp [hlen_ops]; omega⟩ := rfl
        rw [hfin, hσ_eq (ls.length - 1) _ (by omega)]
        dsimp [σsLs, Equiv.piCongrLeft', finCongr]
        have hf : (⟨ls.length - 1, by omega⟩ : Fin ((ls.length - 1) + 1)) =
            Fin.last (ls.length - 1) := by ext; rfl
        rw [hf, Fin.snoc_last]
      rw [hcast, hlast, mul_comm]
    · rw [← (finCongr hlen_ops.symm).prod_comp]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      have hop_rev : (ops.reverse[m.1]'(by simp [hlen_ops, m.2])).2 =
          BJetModeOp 2 (ls.reverse[m.1]'(by simp)).1.1 (ls.reverse[m.1]'(by simp)).1.2
            (ls.reverse[m.1]'(by simp)).2 := by
        simp [ops, List.getElem_reverse]
      change entCoeff 2 (ops.reverse[m.1]'(by simp [hlen_ops, m.2])).2
        (modePrefix j ops.reverse (m.1 + 1)) (modePrefix j ops.reverse m.1)
        (σsOps ⟨m.1, by rw [hlen_ops]; exact m.2⟩) (sigAt σ σsOps m.1) = _
      rw [hop_rev, modePrefix_map_BJetModeOp, modePrefix_map_BJetModeOp,
        hσ_eq m.1 _ m.2, hsig_eq m.1]
  have hres_eq :
      generalResidue 2 r
        ((j, σ) :: List.ofFn fun m : Fin ops.length ↦
          (modePrefix j ops.reverse (m.1 + 1), σsOps m)) =
      generalResidue 2 r
        ((j, σ) :: List.ofFn fun m : Fin ls.length ↦
          (modeJetPrefix j ls (m.1 + 1), σsLs m)) := by
    congr 2
    refine List.ext_getElem (by simp [hlen_ops]) fun i hi1 hi2 ↦ ?_
    simp only [List.length_ofFn] at hi1 hi2
    simp only [List.getElem_ofFn]
    refine Prod.ext ?_ (hσ_eq i hi1 hi2)
    dsimp only [ops]
    exact modePrefix_map_BJetModeOp 2 j ls (i + 1)
  change ((∏ m : Fin ops.length,
        (σsOps m).toComplex *
          entCoeff 2 (ops.reverse[m.1]).2
            (modePrefix j ops.reverse (m.1 + 1)) (modePrefix j ops.reverse m.1)
            (σsOps m) (sigAt σ σsOps m.1)) *
      generalResidue 2 r
        ((j, σ) :: List.ofFn fun m : Fin ops.length ↦
          (modePrefix j ops.reverse (m.1 + 1), σsOps m))) •
      fEig (modePrefix j ops.reverse ops.length) (sigAt σ σsOps ops.length) (muBar 2) = _
  rw [hprod_split, hres_eq, hmode_top, hsig_top, hmu, calPJetTerm_def]
  congr 1
  dsimp only
  ring

/-- Remark 4.5 (`remarkinoid`, `insideloop`): action of `P₀` on
`\mathcal{P}[\mathcal{B}_{\ell_q}^{[\kappa_q]}, \dots, \mathcal{B}_{\ell_1}^{[\kappa_1]}]`
applied to `f_j^\sigma` at `p = 2`. -/
theorem P0_Y_calP_BJetModeOp_fEig {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (ls : List ((ℕ × ℕ) × ℤ)) (hne : ls ≠ []) (j : ℤ) (σ : Sign) :
    P0_Y 2 r (calP 2 r (ls.map fun x ↦ BJetModeOp 2 x.1.1 x.1.2 x.2)
        (inclYX (fEig j σ (1 / 4)))) =
      if j + (ls.map Prod.snd).sum = 0 then
        -(∑ τs : Fin (ls.length - 1) → Sign,
            calPJetTerm r ls hne j σ τs .neg • fEig 0 .neg (1 / 4))
      else if j + (ls.map Prod.snd).sum = 2 then
        ∑ τs : Fin (ls.length - 1) → Sign,
          calPJetTerm r ls hne j σ τs .pos • fEig 2 .pos (1 / 4)
      else 0 := by
  rw [calP_BJetModeOp_fEig_two hr ls hne j σ, map_sum]
  set J : ℤ := j + (ls.map Prod.snd).sum
  have hstep (τs : Fin (ls.length - 1) → Sign) :
      P0_Y 2 r (∑ σLast : Sign,
          (σLast.toComplex * calPJetTerm r ls hne j σ τs σLast) • fEig J σLast (1 / 4)) =
        if J = 0 then
          -(calPJetTerm r ls hne j σ τs .neg • fEig 0 .neg (1 / 4))
        else if J = 2 then
          calPJetTerm r ls hne j σ τs .pos • fEig 2 .pos (1 / 4)
        else 0 := by
    rw [map_sum, sum_sign, map_smul, map_smul, P0_Y_fEig_two hr J .pos,
      P0_Y_fEig_two hr J .neg, Sign.toComplex_pos, Sign.toComplex_neg, one_mul, neg_one_mul]
    by_cases hJ0 : J = 0
    · simp [hJ0, neg_smul]
    · by_cases hJ2 : J = 2
      · simp [hJ2]
      · simp [hJ0, hJ2]
  simp only [hstep]
  by_cases hJ0 : J = 0
  · simp [hJ0, Finset.sum_neg_distrib]
  · by_cases hJ2 : J = 2
    · simp [hJ2]
    · simp [hJ0, hJ2]

/-- Remark 4.5 (`remarkinoid`, `outsideloop`): action of `1 - P₀` on
`\mathcal{P}[\mathcal{B}_{\ell_q}^{[\kappa_q]}, \dots, \mathcal{B}_{\ell_1}^{[\kappa_1]}]`
applied to `f_j^\sigma` at `p = 2`. -/
theorem one_sub_P0_Y_calP_BJetModeOp_fEig {r : ℝ} (hr : IsSeparatingRadius 2 r)
    (ls : List ((ℕ × ℕ) × ℤ)) (hne : ls ≠ []) (j : ℤ) (σ : Sign) :
    (1 - P0_Y 2 r) (calP 2 r (ls.map fun x ↦ BJetModeOp 2 x.1.1 x.1.2 x.2)
        (inclYX (fEig j σ (1 / 4)))) =
      if j + (ls.map Prod.snd).sum = 0 then
        ∑ τs : Fin (ls.length - 1) → Sign,
          calPJetTerm r ls hne j σ τs .pos • fEig 0 .pos (1 / 4)
      else if j + (ls.map Prod.snd).sum = 2 then
        -(∑ τs : Fin (ls.length - 1) → Sign,
            calPJetTerm r ls hne j σ τs .neg • fEig 2 .neg (1 / 4))
      else
        calP 2 r (ls.map fun x ↦ BJetModeOp 2 x.1.1 x.1.2 x.2)
          (inclYX (fEig j σ (1 / 4))) := by
  simp only [sub_apply, one_apply_eq_self, P0_Y_calP_BJetModeOp_fEig hr ls hne j σ]
  set J : ℤ := j + (ls.map Prod.snd).sum
  by_cases hJ0 : J = 0
  · simp only [hJ0, ↓reduceIte, sub_neg_eq_add, calP_BJetModeOp_fEig_two hr ls hne j σ]
    rw [show j + (ls.map Prod.snd).sum = 0 from hJ0]
    simp only [sum_sign, Sign.toComplex_pos, Sign.toComplex_neg, one_mul, neg_one_mul,
      neg_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    exact neg_add_cancel_right _ _
  · by_cases hJ2 : J = 2
    · simp only [hJ2, ↓reduceIte, calP_BJetModeOp_fEig_two hr ls hne j σ]
      rw [show j + (ls.map Prod.snd).sum = 2 from hJ2]
      simp only [sum_sign, Sign.toComplex_pos, Sign.toComplex_neg, one_mul, neg_one_mul,
        neg_smul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      exact add_sub_cancel_left _ _
    · simp only [hJ0, hJ2, ↓reduceIte, sub_zero]

/-! ### 2. Slot linearity, Taylor jet projectors (`Psani`), and Fourier harmonics -/

private theorem resChain_slot_zero (μ : ℝ) (lam : ℂ) (As₁ As₂ : List (YSpace →L[ℂ] XSpace)) :
    resChain μ lam (As₁ ++ (0 : YSpace →L[ℂ] XSpace) :: As₂) = 0 := by
  induction As₁ with
  | nil => simp
  | cons A As₁ ih => simp [ih]

private theorem resChain_slot_smul (μ : ℝ) (lam : ℂ) (As₁ As₂ : List (YSpace →L[ℂ] XSpace))
    (c : ℂ) (B : YSpace →L[ℂ] XSpace) :
    resChain μ lam (As₁ ++ (c • B) :: As₂) = c • resChain μ lam (As₁ ++ B :: As₂) := by
  induction As₁ with
  | nil => ext x : 1; simp
  | cons A As₁ ih => ext x : 1; simp [ih]

private theorem resChain_slot_add (μ : ℝ) (lam : ℂ) (As₁ As₂ : List (YSpace →L[ℂ] XSpace))
    (B₁ B₂ : YSpace →L[ℂ] XSpace) :
    resChain μ lam (As₁ ++ (B₁ + B₂) :: As₂) =
      resChain μ lam (As₁ ++ B₁ :: As₂) + resChain μ lam (As₁ ++ B₂ :: As₂) := by
  induction As₁ with
  | nil => ext x : 1; simp
  | cons A As₁ ih => ext x : 1; simp [ih]

private theorem continuousAt_resChain' {μ : ℝ} (As : List (YSpace →L[ℂ] XSpace)) {lam : ℂ}
    (hlam : ∀ k : ℤ, ∀ τ : Sign, lam ≠ I * (omegaVal k τ μ : ℂ)) :
    ContinuousAt (fun z ↦ resChain μ z As) lam := by
  induction As with
  | nil =>
    simpa only [resChain_nil] using (analyticAt_R0_XY hlam).continuousAt
  | cons A As ih =>
    have h1 : ContinuousAt (fun z ↦ A.comp (resChain μ z As)) lam :=
      ((ContinuousLinearMap.compL ℂ XSpace YSpace XSpace A).continuous.continuousAt).comp ih
    have h2 : ContinuousAt (fun z ↦ cJX.comp (A.comp (resChain μ z As))) lam :=
      ((ContinuousLinearMap.compL ℂ XSpace XSpace XSpace cJX).continuous.continuousAt).comp h1
    simpa only [resChain_cons] using (analyticAt_R0_XY hlam).continuousAt.clm_comp h2

theorem continuousOn_resChain {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (As : List (YSpace →L[ℂ] XSpace)) :
    ContinuousOn (fun lam ↦ resChain (muBar p) lam As)
      (TauCeti.Contour.Cycle.trace (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r)) :=
  fun _ htr ↦
    (continuousAt_resChain' As fun j σ h ↦ hr.not_mem_trace j σ (h ▸ htr)).continuousWithinAt

theorem calP_slot_zero (p : ℕ) (r : ℝ) (As₁ As₂ : List (YSpace →L[ℂ] XSpace)) :
    calP p r (As₁ ++ (0 : YSpace →L[ℂ] XSpace) :: As₂) = 0 := by
  rw [calP_def, calPAt_def]
  have hcongr : TauCeti.Contour.Cycle.integral
      (fun lam ↦ resChain (muBar p) lam (As₁ ++ 0 :: As₂))
      (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r) =
      TauCeti.Contour.Cycle.integral (fun _ ↦ (0 : XSpace →L[ℂ] YSpace))
        (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r) :=
    TauCeti.Contour.Cycle.integral_congr fun lam _ ↦ resChain_slot_zero _ lam As₁ As₂
  have h0 : TauCeti.Contour.Cycle.integral (fun _ ↦ (0 : XSpace →L[ℂ] YSpace))
      (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r) = 0 := by
    simpa using TauCeti.Contour.Cycle.integral_smul (0 : ℂ)
      (fun _ ↦ (0 : XSpace →L[ℂ] YSpace))
      (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r)
  rw [hcongr, h0, smul_zero]

theorem calP_slot_smul (p : ℕ) (r : ℝ) (As₁ As₂ : List (YSpace →L[ℂ] XSpace))
    (c : ℂ) (B : YSpace →L[ℂ] XSpace) :
    calP p r (As₁ ++ (c • B) :: As₂) = c • calP p r (As₁ ++ B :: As₂) := by
  rw [calP_def, calPAt_def, calP_def, calPAt_def]
  have hcongr : TauCeti.Contour.Cycle.integral
      (fun lam ↦ resChain (muBar p) lam (As₁ ++ (c • B) :: As₂))
      (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r) =
      TauCeti.Contour.Cycle.integral
        (fun lam ↦ c • resChain (muBar p) lam (As₁ ++ B :: As₂))
        (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r) :=
    TauCeti.Contour.Cycle.integral_congr fun lam _ ↦ resChain_slot_smul _ lam As₁ As₂ c B
  rw [hcongr, TauCeti.Contour.Cycle.integral_smul, smul_comm]

theorem calP_slot_add {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (As₁ As₂ : List (YSpace →L[ℂ] XSpace)) (B₁ B₂ : YSpace →L[ℂ] XSpace) :
    calP p r (As₁ ++ (B₁ + B₂) :: As₂) =
      calP p r (As₁ ++ B₁ :: As₂) + calP p r (As₁ ++ B₂ :: As₂) := by
  rw [calP_def, calPAt_def, calP_def, calPAt_def, calP_def, calPAt_def]
  have hcongr : TauCeti.Contour.Cycle.integral
      (fun lam ↦ resChain (muBar p) lam (As₁ ++ (B₁ + B₂) :: As₂))
      (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r) =
      TauCeti.Contour.Cycle.integral
        (fun lam ↦ resChain (muBar p) lam (As₁ ++ B₁ :: As₂) +
          resChain (muBar p) lam (As₁ ++ B₂ :: As₂))
        (TauCeti.Contour.circleCycle (I * (omegaStar p : ℂ)) r) :=
    TauCeti.Contour.Cycle.integral_congr fun lam _ ↦ resChain_slot_add _ lam As₁ As₂ B₁ B₂
  rw [hcongr, TauCeti.Contour.Cycle.integral_add (continuousOn_resChain hr _)
    (continuousOn_resChain hr _), smul_add]

theorem calP_slot_sum {ι : Type*} {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (As₁ As₂ : List (YSpace →L[ℂ] XSpace)) (S : Finset ι) (F : ι → YSpace →L[ℂ] XSpace) :
    calP p r (As₁ ++ (∑ x ∈ S, F x) :: As₂) =
      ∑ x ∈ S, calP p r (As₁ ++ F x :: As₂) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [calP_slot_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, calP_slot_add hr, ih, Finset.sum_insert ha]

/-- Pure bivariate Taylor jet `P_{i,n} : X →L[ℂ] Y` (`Psani`) for `i + n ≤ 3`, without the
scalar factor `\delta^i \varepsilon^n` (`0` for `i + n > 3`). -/
def PJetXY (p : ℕ) (r : ℝ) (i n : ℕ) : XSpace →L[ℂ] YSpace :=
  match i, n with
  | 0, 0 => calP p r []
  | 0, 1 => calP p r [BJetOp p 0 1]
  | 1, 0 => calP p r [BJetOp p 1 0]
  | 0, 2 => calP p r [BJetOp p 0 2] + calP p r [BJetOp p 0 1, BJetOp p 0 1]
  | 1, 1 =>
    calP p r [BJetOp p 1 1] + calP p r [BJetOp p 1 0, BJetOp p 0 1] +
      calP p r [BJetOp p 0 1, BJetOp p 1 0]
  | 2, 0 => calP p r [BJetOp p 1 0, BJetOp p 1 0]
  | 0, 3 =>
    calP p r [BJetOp p 0 3] + calP p r [BJetOp p 0 2, BJetOp p 0 1] +
      calP p r [BJetOp p 0 1, BJetOp p 0 2] +
      calP p r [BJetOp p 0 1, BJetOp p 0 1, BJetOp p 0 1]
  | 1, 2 =>
    calP p r [BJetOp p 1 2] + calP p r [BJetOp p 1 1, BJetOp p 0 1] +
      calP p r [BJetOp p 0 2, BJetOp p 1 0] + calP p r [BJetOp p 0 1, BJetOp p 1 1] +
      calP p r [BJetOp p 1 0, BJetOp p 0 2] +
      calP p r [BJetOp p 1 0, BJetOp p 0 1, BJetOp p 0 1] +
      calP p r [BJetOp p 0 1, BJetOp p 1 0, BJetOp p 0 1] +
      calP p r [BJetOp p 0 1, BJetOp p 0 1, BJetOp p 1 0]
  | 2, 1 =>
    calP p r [BJetOp p 1 1, BJetOp p 1 0] + calP p r [BJetOp p 1 0, BJetOp p 1 1] +
      calP p r [BJetOp p 1 0, BJetOp p 1 0, BJetOp p 0 1] +
      calP p r [BJetOp p 1 0, BJetOp p 0 1, BJetOp p 1 0] +
      calP p r [BJetOp p 0 1, BJetOp p 1 0, BJetOp p 1 0]
  | 3, 0 => calP p r [BJetOp p 1 0, BJetOp p 1 0, BJetOp p 1 0]
  | _, _ => 0

theorem PJetXY_zero_zero (p : ℕ) (r : ℝ) : PJetXY p r 0 0 = calP p r [] := by rfl
theorem PJetXY_zero_one (p : ℕ) (r : ℝ) : PJetXY p r 0 1 = calP p r [BJetOp p 0 1] := by rfl
theorem PJetXY_one_zero (p : ℕ) (r : ℝ) : PJetXY p r 1 0 = calP p r [BJetOp p 1 0] := by rfl

theorem PJetXY_zero_two (p : ℕ) (r : ℝ) :
    PJetXY p r 0 2 = calP p r [BJetOp p 0 2] + calP p r [BJetOp p 0 1, BJetOp p 0 1] := by rfl

theorem PJetXY_one_one (p : ℕ) (r : ℝ) :
    PJetXY p r 1 1 = calP p r [BJetOp p 1 1] + calP p r [BJetOp p 1 0, BJetOp p 0 1] +
      calP p r [BJetOp p 0 1, BJetOp p 1 0] := by rfl

theorem PJetXY_two_zero (p : ℕ) (r : ℝ) :
    PJetXY p r 2 0 = calP p r [BJetOp p 1 0, BJetOp p 1 0] := by rfl

theorem PJetXY_zero_three (p : ℕ) (r : ℝ) :
    PJetXY p r 0 3 = calP p r [BJetOp p 0 3] + calP p r [BJetOp p 0 2, BJetOp p 0 1] +
      calP p r [BJetOp p 0 1, BJetOp p 0 2] +
      calP p r [BJetOp p 0 1, BJetOp p 0 1, BJetOp p 0 1] := by rfl

theorem PJetXY_one_two (p : ℕ) (r : ℝ) :
    PJetXY p r 1 2 = calP p r [BJetOp p 1 2] + calP p r [BJetOp p 1 1, BJetOp p 0 1] +
      calP p r [BJetOp p 0 2, BJetOp p 1 0] + calP p r [BJetOp p 0 1, BJetOp p 1 1] +
      calP p r [BJetOp p 1 0, BJetOp p 0 2] +
      calP p r [BJetOp p 1 0, BJetOp p 0 1, BJetOp p 0 1] +
      calP p r [BJetOp p 0 1, BJetOp p 1 0, BJetOp p 0 1] +
      calP p r [BJetOp p 0 1, BJetOp p 0 1, BJetOp p 1 0] := by rfl

theorem PJetXY_two_one (p : ℕ) (r : ℝ) :
    PJetXY p r 2 1 = calP p r [BJetOp p 1 1, BJetOp p 1 0] + calP p r [BJetOp p 1 0, BJetOp p 1 1] +
      calP p r [BJetOp p 1 0, BJetOp p 1 0, BJetOp p 0 1] +
      calP p r [BJetOp p 1 0, BJetOp p 0 1, BJetOp p 1 0] +
      calP p r [BJetOp p 0 1, BJetOp p 1 0, BJetOp p 1 0] := by rfl

theorem PJetXY_three_zero (p : ℕ) (r : ℝ) :
    PJetXY p r 3 0 = calP p r [BJetOp p 1 0, BJetOp p 1 0, BJetOp p 1 0] := by rfl

theorem PJetXY_eq_zero_of_gt_three (p : ℕ) (r : ℝ) {i n : ℕ} (h : 3 < i + n) :
    PJetXY p r i n = 0 := by
  rcases i with _ | _ | _ | _ | i <;> rcases n with _ | _ | _ | _ | n <;> first | omega | rfl

/-- Homogeneous degree-`k` Riesz projector jet `P_k(\delta, \varepsilon) : X →L[ℂ] Y` (`Psani`). -/
def PDegXY (p : ℕ) (r : ℝ) (k : ℕ) (δ ε : ℝ) : XSpace →L[ℂ] YSpace :=
  ∑ ij ∈ Finset.antidiagonal k, ((δ ^ ij.1 * ε ^ ij.2 : ℝ) : ℂ) • PJetXY p r ij.1 ij.2

theorem PDegXY_def (p : ℕ) (r : ℝ) (k : ℕ) (δ ε : ℝ) :
    PDegXY p r k δ ε =
      ∑ ij ∈ Finset.antidiagonal k, ((δ ^ ij.1 * ε ^ ij.2 : ℝ) : ℂ) • PJetXY p r ij.1 ij.2 := by
  rfl

theorem PDegXY_zero (p : ℕ) (r : ℝ) (δ ε : ℝ) : PDegXY p r 0 δ ε = calP p r [] := by
  have hS : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [PDegXY_def, hS, Finset.sum_singleton, PJetXY_zero_zero]
  simp

theorem PDegXY_one {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (δ ε : ℝ) :
    PDegXY p r 1 δ ε = calP p r [BDegOp p 1 δ ε] := by
  have hS : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have hadd := calP_slot_add hr [] [] (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have hs01 := calP_slot_smul p r [] [] ((δ ^ 0 * ε ^ 1 : ℝ) : ℂ) (BJetOp p 0 1)
  have hs10 := calP_slot_smul p r [] [] ((δ ^ 1 * ε ^ 0 : ℝ) : ℂ) (BJetOp p 1 0)
  simp only [List.nil_append] at hadd hs01 hs10
  rw [PDegXY_def, hS, Finset.sum_pair (by decide), BDegOp_one, hadd, BJet_def, BJet_def,
    hs01, hs10, PJetXY_zero_one, PJetXY_one_zero]

private theorem calP_BJet_one (p : ℕ) (r : ℝ) (i n : ℕ) (δ ε : ℝ) :
    calP p r [BJet p i n δ ε] = ((δ ^ i * ε ^ n : ℝ) : ℂ) • calP p r [BJetOp p i n] := by
  have t := calP_slot_smul p r [] [] ((δ ^ i * ε ^ n : ℝ) : ℂ) (BJetOp p i n)
  simp only [List.nil_append] at t
  rw [BJet_def, t]

private theorem calP_BJet_two (p : ℕ) (r : ℝ) (i₁ n₁ i₂ n₂ : ℕ) (δ ε : ℝ) :
    calP p r [BJet p i₁ n₁ δ ε, BJet p i₂ n₂ δ ε] =
      (((δ ^ i₁ * ε ^ n₁ : ℝ) : ℂ) * ((δ ^ i₂ * ε ^ n₂ : ℝ) : ℂ)) •
        calP p r [BJetOp p i₁ n₁, BJetOp p i₂ n₂] := by
  have t1 := calP_slot_smul p r [] [BJet p i₂ n₂ δ ε]
    ((δ ^ i₁ * ε ^ n₁ : ℝ) : ℂ) (BJetOp p i₁ n₁)
  have t2 := calP_slot_smul p r [BJetOp p i₁ n₁] []
    ((δ ^ i₂ * ε ^ n₂ : ℝ) : ℂ) (BJetOp p i₂ n₂)
  simp only [List.nil_append, List.cons_append] at t1 t2
  rw [BJet_def (i := i₁) (n := n₁), t1, BJet_def, t2, smul_smul]

private theorem calP_BJet_three (p : ℕ) (r : ℝ) (i₁ n₁ i₂ n₂ i₃ n₃ : ℕ) (δ ε : ℝ) :
    calP p r [BJet p i₁ n₁ δ ε, BJet p i₂ n₂ δ ε, BJet p i₃ n₃ δ ε] =
      (((δ ^ i₁ * ε ^ n₁ : ℝ) : ℂ) * ((δ ^ i₂ * ε ^ n₂ : ℝ) : ℂ) *
        ((δ ^ i₃ * ε ^ n₃ : ℝ) : ℂ)) •
        calP p r [BJetOp p i₁ n₁, BJetOp p i₂ n₂, BJetOp p i₃ n₃] := by
  have t1 := calP_slot_smul p r [] [BJet p i₂ n₂ δ ε, BJet p i₃ n₃ δ ε]
    ((δ ^ i₁ * ε ^ n₁ : ℝ) : ℂ) (BJetOp p i₁ n₁)
  have t2 := calP_slot_smul p r [BJetOp p i₁ n₁] [BJet p i₃ n₃ δ ε]
    ((δ ^ i₂ * ε ^ n₂ : ℝ) : ℂ) (BJetOp p i₂ n₂)
  have t3 := calP_slot_smul p r [BJetOp p i₁ n₁, BJetOp p i₂ n₂] []
    ((δ ^ i₃ * ε ^ n₃ : ℝ) : ℂ) (BJetOp p i₃ n₃)
  simp only [List.nil_append, List.cons_append] at t1 t2 t3
  rw [BJet_def (i := i₁) (n := n₁), t1, BJet_def (i := i₂) (n := n₂), t2, BJet_def, t3,
    smul_smul, smul_smul, mul_assoc]

theorem PDegXY_two {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (δ ε : ℝ) :
    PDegXY p r 2 δ ε =
      calP p r [BDegOp p 2 δ ε] + calP p r [BDegOp p 1 δ ε, BDegOp p 1 δ ε] := by
  have hS : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have h2a := calP_slot_add hr [] [] (BJet p 0 2 δ ε) (BJet p 1 1 δ ε)
  have h11a := calP_slot_add hr [] [BJet p 0 1 δ ε + BJet p 1 0 δ ε]
    (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have h11b := calP_slot_add hr [BJet p 0 1 δ ε] [] (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have h11c := calP_slot_add hr [BJet p 1 0 δ ε] [] (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  simp only [List.nil_append, List.cons_append] at h2a h11a h11b h11c
  rw [PDegXY_def, hS, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    BDegOp_two, BDegOp_one, h2a, h11a, h11b, h11c]
  simp only [calP_BJet_one, calP_BJet_two, PJetXY_zero_two, PJetXY_one_one, PJetXY_two_zero,
    smul_add]
  ext x : 1
  simp only [add_apply, smul_apply]
  push_cast
  module

theorem PDegXY_three {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (δ ε : ℝ) :
    PDegXY p r 3 δ ε =
      calP p r [BDegOp p 3 δ ε] +
        calP p r [BDegOp p 2 δ ε, BDegOp p 1 δ ε] +
        calP p r [BDegOp p 1 δ ε, BDegOp p 2 δ ε] +
        calP p r [BDegOp p 1 δ ε, BDegOp p 1 δ ε, BDegOp p 1 δ ε] := by
  have hS : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [PDegXY_def, hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide), BDegOp_three, BDegOp_two, BDegOp_one]
  have h30 := calP_slot_add hr [] [] (BJet p 0 3 δ ε) (BJet p 1 2 δ ε)
  have h21a := calP_slot_add hr [] [BJet p 0 1 δ ε + BJet p 1 0 δ ε]
    (BJet p 0 2 δ ε) (BJet p 1 1 δ ε)
  have h21b := calP_slot_add hr [BJet p 0 2 δ ε] [] (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have h21c := calP_slot_add hr [BJet p 1 1 δ ε] [] (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have h12a := calP_slot_add hr [] [BJet p 0 2 δ ε + BJet p 1 1 δ ε]
    (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have h12b := calP_slot_add hr [BJet p 0 1 δ ε] [] (BJet p 0 2 δ ε) (BJet p 1 1 δ ε)
  have h12c := calP_slot_add hr [BJet p 1 0 δ ε] [] (BJet p 0 2 δ ε) (BJet p 1 1 δ ε)
  let B₁ := BJet p 0 1 δ ε + BJet p 1 0 δ ε
  have h111a := calP_slot_add hr [] [B₁, B₁] (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have h111b0 := calP_slot_add hr [BJet p 0 1 δ ε] [B₁] (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have h111b1 := calP_slot_add hr [BJet p 1 0 δ ε] [B₁] (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have h111c00 := calP_slot_add hr [BJet p 0 1 δ ε, BJet p 0 1 δ ε] []
    (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have h111c01 := calP_slot_add hr [BJet p 0 1 δ ε, BJet p 1 0 δ ε] []
    (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have h111c10 := calP_slot_add hr [BJet p 1 0 δ ε, BJet p 0 1 δ ε] []
    (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  have h111c11 := calP_slot_add hr [BJet p 1 0 δ ε, BJet p 1 0 δ ε] []
    (BJet p 0 1 δ ε) (BJet p 1 0 δ ε)
  simp only [List.nil_append, List.cons_append] at h30 h21a h21b h21c h12a h12b h12c h111a
  simp only [List.nil_append, List.cons_append] at h111b0 h111b1 h111c00 h111c01 h111c10 h111c11
  rw [h30, h21a, h21b, h21c, h12a, h12b, h12c, h111a, h111b0, h111b1,
    h111c00, h111c01, h111c10, h111c11]
  simp only [calP_BJet_one, calP_BJet_two, calP_BJet_three, PJetXY_zero_three, PJetXY_one_two,
    PJetXY_two_one, PJetXY_three_zero, smul_add]
  ext x : 1
  simp only [add_apply, smul_apply]
  push_cast
  module

/-- Restriction `P_{i,n}|_Y : Y →L[ℂ] Y` of `PJetXY p r i n` to `Y`. -/
def PJetY (p : ℕ) (r : ℝ) (i n : ℕ) : YSpace →L[ℂ] YSpace :=
  (PJetXY p r i n).comp inclYX

theorem PJetY_def (p : ℕ) (r : ℝ) (i n : ℕ) :
    PJetY p r i n = (PJetXY p r i n).comp inclYX := by rfl

theorem PJetY_zero_zero (p : ℕ) (r : ℝ) : PJetY p r 0 0 = P0_Y p r := by
  rw [PJetY_def, PJetXY_zero_zero, P0_Y_def]

/-- Homogeneous degree-`k` jet `P_k(\delta, \varepsilon)|_Y : Y →L[ℂ] Y`. -/
def PDegY (p : ℕ) (r : ℝ) (k : ℕ) (δ ε : ℝ) : YSpace →L[ℂ] YSpace :=
  (PDegXY p r k δ ε).comp inclYX

theorem PDegY_def (p : ℕ) (r : ℝ) (k : ℕ) (δ ε : ℝ) :
    PDegY p r k δ ε = (PDegXY p r k δ ε).comp inclYX := by rfl

theorem PDegY_eq_sum (p : ℕ) (r : ℝ) (k : ℕ) (δ ε : ℝ) :
    PDegY p r k δ ε =
      ∑ ij ∈ Finset.antidiagonal k, ((δ ^ ij.1 * ε ^ ij.2 : ℝ) : ℂ) • PJetY p r ij.1 ij.2 := by
  rw [PDegY_def, PDegXY_def, clm_sum_comp]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [ContinuousLinearMap.smul_comp, PJetY_def]

/-- The `\kappa`-th Fourier harmonic part `P_{i,n}^{[\kappa]} : X →L[ℂ] Y` (`notazione`). -/
def PJetModeXY (p : ℕ) (r : ℝ) (i n : ℕ) (κ : ℤ) : XSpace →L[ℂ] YSpace :=
  fourierHarmonicPartXY κ (PJetXY p r i n)

theorem PJetModeXY_def (p : ℕ) (r : ℝ) (i n : ℕ) (κ : ℤ) :
    PJetModeXY p r i n κ = fourierHarmonicPartXY κ (PJetXY p r i n) := by rfl

theorem calP_apply_eq_intervalIntegral {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (As : List (YSpace →L[ℂ] XSpace)) (x : XSpace) :
    calP p r As x = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) •
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap (I * (omegaStar p : ℂ)) r) θ •
          resChain (muBar p) (circleMap (I * (omegaStar p : ℂ)) r θ) As x := by
  let c : ℂ := I * (omegaStar p : ℂ)
  have hcont_θ : Continuous fun θ : ℝ ↦
      deriv (circleMap c r) θ • resChain (muBar p) (circleMap c r θ) As := by
    have hderiv : Continuous (deriv (circleMap c r)) := by
      rw [funext (deriv_circleMap c r)]
      exact (continuous_circleMap 0 r).mul continuous_const
    have hres : Continuous fun θ : ℝ ↦ resChain (muBar p) (circleMap c r θ) As := by
      refine (continuousOn_resChain hr As).comp_continuous (continuous_circleMap c r) fun θ ↦ ?_
      rw [TauCeti.Contour.Cycle.trace_circleCycle]
      exact circleMap_mem_sphere' c r θ
    exact hderiv.smul hres
  rw [calP_def, calPAt_def, smul_apply,
    TauCeti.Contour.Cycle.integral_circleCycle, circleIntegral]
  congr 1
  dsimp only [c] at hcont_θ
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont_θ.intervalIntegrable _ _)]
  simp only [smul_apply]

theorem coeff_R0_XY_eq_zero_of_zero {μ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ))
    {f : XSpace} {m : ℤ} (hf : f.coeff m = 0) : (R0_XY μ lam f).coeff m = 0 := by
  ext a; fin_cases a <;> simp [coeff_R0_XY_zero hlam, coeff_R0_XY_one hlam, hf]

private theorem resChain_modeShift_single {μ : ℝ} {lam : ℂ}
    (hlam : ∀ k : ℤ, ∀ τ : Sign, lam ≠ I * (omegaVal k τ μ : ℂ))
    (ops : List (ℤ × (YSpace →L[ℂ] XSpace))) (hops : ∀ x ∈ ops, IsModeShift x.1 x.2)
    (j m : ℤ) (v : E2) (hm : m ≠ j + (ops.map Prod.fst).sum) :
    (resChain μ lam (ops.map Prod.snd) (CircleSobolev.single j v)).coeff m = 0 := by
  induction ops generalizing m with
  | nil =>
    simp only [List.map_nil, List.sum_nil, add_zero] at hm ⊢
    rw [resChain_nil]
    exact coeff_R0_XY_eq_zero_of_zero hlam (by simp [hm])
  | cons q ops ih =>
    let k' : ℤ := j + (ops.map Prod.fst).sum
    let w : YSpace := resChain μ lam (ops.map Prod.snd) (CircleSobolev.single j v)
    have hw_single : w = CircleSobolev.single k' (w.coeff k') := by
      refine CircleSobolev.ext <| funext fun l ↦ ?_
      by_cases hl : l = k'
      · subst hl; simp
      · simp only [hl, CircleSobolev.coeff_single, Pi.single_apply, ↓reduceIte]
        exact ih (fun x hx ↦ hops x (List.mem_cons_of_mem _ hx)) l hl
    have hm' : m ≠ k' + q.1 := by
      simp only [List.map_cons, List.sum_cons] at hm; dsimp [k']; omega
    have hAw : (q.2 w).coeff m = 0 := by
      rw [hw_single]
      exact (hops q List.mem_cons_self).coeff_eq_zero (w.coeff k') hm'
    have hJw : (cJX (q.2 w)).coeff m = 0 := by simp [hAw]
    simp only [List.map_cons, resChain_cons, ContinuousLinearMap.comp_apply]
    exact coeff_R0_XY_eq_zero_of_zero hlam hJw

theorem fourierHarmonicPartXY_calP_modeShift {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (ops : List (ℤ × (YSpace →L[ℂ] XSpace))) (hops : ∀ x ∈ ops, IsModeShift x.1 x.2) (κ : ℤ) :
    fourierHarmonicPartXY κ (calP p r (ops.map Prod.snd)) =
      if (ops.map Prod.fst).sum = κ then calP p r (ops.map Prod.snd) else 0 := by
  have hvanish (j m : ℤ) (v : E2) (hm : m ≠ j + (ops.map Prod.fst).sum) :
      (calP p r (ops.map Prod.snd) (CircleSobolev.single j v)).coeff m = 0 := by
    let c : ℂ := I * (omegaStar p : ℂ)
    let φ : ℝ → YSpace := fun θ ↦
      deriv (circleMap c r) θ •
        resChain (muBar p) (circleMap c r θ) (ops.map Prod.snd) (CircleSobolev.single j v)
    have hcont : Continuous φ := by
      have hderiv : Continuous (deriv (circleMap c r)) := by
        rw [funext (deriv_circleMap c r)]
        exact (continuous_circleMap 0 r).mul continuous_const
      have hres : Continuous fun θ : ℝ ↦
          resChain (muBar p) (circleMap c r θ) (ops.map Prod.snd) (CircleSobolev.single j v) := by
        have h1 : Continuous fun θ : ℝ ↦
            resChain (muBar p) (circleMap c r θ) (ops.map Prod.snd) :=
          (continuousOn_resChain hr _).comp_continuous (continuous_circleMap c r) fun θ ↦ by
            rw [TauCeti.Contour.Cycle.trace_circleCycle]
            exact circleMap_mem_sphere' c r θ
        exact ((ContinuousLinearMap.apply ℂ YSpace (CircleSobolev.single j v)).continuous).comp h1
      exact hderiv.smul hres
    rw [calP_apply_eq_intervalIntegral hr, CircleSobolev.coeff_smul, Pi.smul_apply,
      ← CircleSobolev.coeffCLM_apply]
    rw [← (CircleSobolev.coeffCLM m).intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)]
    have hlam (θ : ℝ) : ∀ k : ℤ, ∀ τ : Sign,
        circleMap c r θ ≠ I * (omegaVal k τ (muBar p) : ℂ) := fun k τ h ↦
      hr.not_mem_trace k τ (by
        rw [← h, TauCeti.Contour.Cycle.trace_circleCycle]
        exact circleMap_mem_sphere' c r θ)
    have h0 : (∫ θ in (0 : ℝ)..2 * Real.pi, CircleSobolev.coeffCLM m (φ θ)) = 0 := by
      refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans intervalIntegral.integral_zero
      rw [CircleSobolev.coeffCLM_apply]
      simp only [φ, CircleSobolev.coeff_smul, Pi.smul_apply,
        resChain_modeShift_single (hlam θ) ops hops j m v hm, smul_zero]
    rw [h0, smul_zero]
  refine CircleSobolev.continuousLinearMap_ext_single fun j v ↦ ?_
  rw [fourierHarmonicPartXY_single]
  by_cases hsum : (ops.map Prod.fst).sum = κ
  · simp only [hsum, ↓reduceIte]
    refine CircleSobolev.ext <| funext fun m ↦ ?_
    by_cases hm : m = j + κ
    · subst hm; simp
    · simp [hm, hvanish j m v (by omega)]
  · simp only [hsum, ↓reduceIte, zero_apply]
    rw [hvanish j (j + κ) v (by omega), map_zero]

private theorem PJetModeXY_of_single {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (i n : ℕ) (κ : ℤ) (h : PJetXY p r i n = calP p r [BJetOp p i n]) :
    PJetModeXY p r i n κ = calP p r [BJetModeOp p i n κ] := by
  have hsum_calP :
      calP p r [∑ m ∈ Finset.Icc (-4 : ℤ) 4, BJetModeOp p i n m] =
        ∑ m ∈ Finset.Icc (-4 : ℤ) 4, calP p r [BJetModeOp p i n m] :=
    calP_slot_sum hr [] [] _ _
  rw [PJetModeXY_def, h, ← sum_BJetModeOp_eq_BJetOp p i n, hsum_calP, fourierHarmonicPartXY_sum]
  have hterm (m : ℤ) : fourierHarmonicPartXY κ (calP p r [BJetModeOp p i n m]) =
      if m = κ then calP p r [BJetModeOp p i n m] else 0 := by
    simpa using fourierHarmonicPartXY_calP_modeShift hr [(m, BJetModeOp p i n m)]
      (by simp [isModeShift_BJetModeOp]) κ
  simp only [hterm]
  by_cases hκ : κ ∈ Finset.Icc (-4 : ℤ) 4
  · rw [Finset.sum_ite_eq' _ _ _]; simp [hκ]
  · rw [Finset.sum_eq_zero (fun m hm ↦ by simp [show m ≠ κ from fun h ↦ hκ (h ▸ hm)])]
    have habs : 4 < |κ| := by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hκ
      rcases hκ with h1 | h2
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    rw [BJetModeOp_eq_zero_of_abs_gt_four p i n habs]
    exact (calP_slot_zero p r [] []).symm

theorem PJetModeXY_zero_one {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (κ : ℤ) :
    PJetModeXY p r 0 1 κ = calP p r [BJetModeOp p 0 1 κ] :=
  PJetModeXY_of_single hr 0 1 κ (PJetXY_zero_one p r)

theorem PJetModeXY_one_zero {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (κ : ℤ) :
    PJetModeXY p r 1 0 κ = calP p r [BJetModeOp p 1 0 κ] :=
  PJetModeXY_of_single hr 1 0 κ (PJetXY_one_zero p r)

end Papers.arxiv_2401_14689

end

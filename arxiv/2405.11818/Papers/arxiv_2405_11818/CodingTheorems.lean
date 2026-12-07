module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiakun Liu, H. Vincent Poor, Iickho Song,
   Wenyi Zhang, "A Rate-Distortion Analysis for Composite Sources Under Subsource-Dependent
   Fidelity Criteria", arXiv:2405.11818 (v2), https://arxiv.org/abs/2405.11818. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11818.GeneralCoding

import PaperLib.InformationTheory.RateDistortion.BitChainRule
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# CTC, Label-Based, and Combined Per-Class Coding Theorems (`arXiv:2405.11818v2`)

Operational direct and converse coding theorems for classify-then-compress (CTC) codes
(Theorem 2), label-based codes (Theorem 3), and the per-class code-combination construction
(Section III-C) from Sections III-A, III-C, IV-B, and Appendix E of Jiakun Liu, H. Vincent Poor,
Iickho Song, and Wenyi Zhang, *"A Rate-Distortion Analysis for Composite Sources Under
Subsource-Dependent Fidelity Criteria"* (`arXiv:2405.11818v2`).

## Main declarations

- **Theorem 2**:
  `ctc_converse_coding` (exact label-decoder converse), `ctc_converse_coding_of_isCTCCode`,
  `ctc_direct_coding`.
- **Theorem 3**:
  `labelBased_converse_coding`, `labelBased_direct_coding` (with classwise separation
  `\eqref{e:results.theorems.sicoding}`).
- **Per-class code combination** (`\label{u:results.combination}`,
  `\eqref{e:results.combination.rate}`, `\eqref{e:results.combination.distortion}`):
  `labelBased_of_perClass_codes`, `ctc_of_perClass_codes`, `ctcRD_eq_sInf_combination`.

## Source correspondence

- `\label{thm:results.theorems.ctc}` (Theorem 2, Section IV-B and Appendix E-A):
  `ctc_converse_coding`, `ctc_converse_coding_of_isCTCCode`, `ctc_direct_coding`.
- `\label{thm:results.theorems.condition}` (Theorem 3, Section IV-B and Appendix E-B):
  `labelBased_converse_coding`, `labelBased_direct_coding`.
- `\label{u:results.combination}`, `\eqref{e:results.combination.rate}`,
  `\eqref{e:results.combination.distortion}`:
  `labelBased_of_perClass_codes`, `ctc_of_perClass_codes`, `ctcRD_eq_sInf_combination`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2405_11818

section Theorems2And3

variable {S X Xhat U Λ : Type*}

/-- Converse coding theorem for classify-then-compress codes: if an $(X,
\hat{X})$-variable-length code $c$ achieves
$(R, D)$ and there exists $\psi : \{0, 1\}^* \to U^*$ recovering the class labels almost surely
($\psi(c.\mathrm{encode}(X^n)) = c(X^n)$ with probability $1$ for all $n \ge 0$), then
$R^{\mathrm{C}}(D) \le R$. Note this does not require $c$ to compress classes separately. -/
theorem ctc_converse_coding [Fintype S] [Fintype X] [Finite Xhat] [Nonempty Xhat]
    [Finite U] [Nonempty U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) (D : Λ → ℝ)
    (R : ℝ) (c : VariableLengthCode X Xhat)
    (hach : AchievesVLC pSX d S_sub R D c)
    (ψ : List Bool → List U)
    (hψ : ∀ n : ℕ, piProb pSX n
      (fun z ↦ ψ (c.encode (List.ofFn fun i ↦ (z i).2)) = List.ofFn fun i ↦ cls (z i).2) = 1) :
    ctcRD pSX.toMeasure d S_sub cls D ≤ ENNReal.ofReal R := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let u₀ : U := Classical.arbitrary U
  let dec_aug : List Bool → List (Xhat × U) := fun bs ↦
    let xs := c.decode bs
    let us := ψ bs
    if hlen : us.length = xs.length then xs.zip us
    else xs.map fun xhat ↦ (xhat, u₀)
  let c_aug : VariableLengthCode X (Xhat × U) :=
    { encode := c.encode
      decode := dec_aug
      length_eq := fun xs ↦ by
        dsimp only [dec_aug]
        split_ifs with hlen
        · simp [hlen, c.length_eq xs]
        · simp [c.length_eq xs] }
  have hach_aug :
      AchievesVLC pSX (augDistortion d cls) (augSubsource S_sub) R (augLevel D) c_aug := by
    refine ⟨hach.1, fun ε hε ↦ ?_⟩
    have hψ_lim : Tendsto (fun n : ℕ ↦
        piProb pSX n fun z ↦
          ψ (c.encode (List.ofFn fun i ↦ (z i).2)) = List.ofFn fun i ↦ cls (z i).2)
        atTop (nhds 1) := by
      simp_rw [hψ]; exact tendsto_const_nhds
    have hboth := tendsto_piProb_and pSX _ _ (hach.2 ε hε) hψ_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hboth tendsto_const_nhds
      (Eventually.of_forall fun n ↦ piProb_mono pSX n fun z ⟨⟨hlen, hmeet⟩, hψz⟩ ↦ ?_)
      (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
    refine ⟨hlen, fun l_opt ↦ ?_⟩
    have hdec_eq : c_aug.decode (c_aug.encode (List.ofFn fun i ↦ (z i).2)) =
        (c.decode (c.encode (List.ofFn fun i ↦ (z i).2))).zip (List.ofFn fun i ↦ cls (z i).2) := by
      change dec_aug (c.encode (List.ofFn fun i ↦ (z i).2)) = _
      dsimp only [dec_aug]
      have hlen_dec : (c.decode (c.encode (List.ofFn fun i ↦ (z i).2))).length = n := by
        simpa using c.length_eq (List.ofFn fun i ↦ (z i).2)
      have hlen_u : (ψ (c.encode (List.ofFn fun i ↦ (z i).2))).length = n := by
        rw [hψz, List.length_ofFn]
      have hlen_eq : (ψ (c.encode (List.ofFn fun i ↦ (z i).2))).length =
          (c.decode (c.encode (List.ofFn fun i ↦ (z i).2))).length := hlen_u.trans hlen_dec.symm
      rw [dite_eq_left hlen_eq, hψz]
    have hlen_dec : (c.decode (c.encode (List.ofFn fun i ↦ (z i).2))).length = n := by
      simpa using c.length_eq (List.ofFn fun i ↦ (z i).2)
    let xhat_fn : Fin n → Xhat :=
      fun i ↦ (c.decode (c.encode (List.ofFn fun j ↦ (z j).2)))[i.1]'(hlen_dec.symm ▸ i.2)
    have hxhat_ofFn : List.ofFn xhat_fn = c.decode (c.encode (List.ofFn fun i ↦ (z i).2)) := by
      apply List.ext_getElem <;> simp [xhat_fn, hlen_dec]
    have hzip_ofFn : List.ofFn (fun i : Fin n ↦ (xhat_fn i, cls (z i).2)) =
        c_aug.decode (c_aug.encode (List.ofFn fun i ↦ (z i).2)) := by
      rw [hdec_eq, ← hxhat_ofFn]
      apply List.ext_getElem <;> simp
    rw [← hzip_ofFn, meetsFidelityCriterion_ofFn, meetsFidelityCriterionFn_def]
    cases l_opt with
    | none =>
      have hterm : ∀ i : Fin n,
          (augSubsource S_sub none).indicator
            (fun _ ↦ augDistortion d cls none (z i).2 (xhat_fn i, cls (z i).2) -
              (augLevel D none + ε))
            (z i).1 = -ε := fun i ↦ by
        have hs : (z i).1 ∈ augSubsource S_sub none := Set.mem_univ _
        have hd0 : augDistortion d cls none (z i).2 (xhat_fn i, cls (z i).2) = 0 := by
          change (if cls (z i).2 = cls (z i).2 then (0 : ℝ) else 1) = 0; simp
        have hlv : augLevel D none = 0 := rfl
        rw [Set.indicator_of_mem hs, hd0, hlv, zero_add, zero_sub]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith
    | some l =>
      have hml := hmeet l
      rw [← hxhat_ofFn, meetsFidelityCriterion_ofFn, meetsFidelityCriterionFn_def] at hml
      exact hml
  have hcls : Measurable cls := fun A _ ↦ (A.preimage cls).toFinite.measurableSet
  rw [ctcRD_eq_aug_optRD pSX.toMeasure d S_sub hcls D]
  exact general_converse_coding pSX (augDistortion d cls) (augSubsource S_sub) (augLevel D)
    R c_aug hach_aug

/-- Corollary of `ctc_converse_coding` specialized to CTC codes (`IsCTCCode cls c`). -/
theorem ctc_converse_coding_of_isCTCCode [Fintype S] [Fintype X] [Finite Xhat] [Nonempty Xhat]
    [Finite U] [Nonempty U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) (D : Λ → ℝ)
    (R : ℝ) (c : VariableLengthCode X Xhat)
    (hctc : IsCTCCode cls c) (hach : AchievesVLC pSX d S_sub R D c) :
    ctcRD pSX.toMeasure d S_sub cls D ≤ ENNReal.ofReal R := by
  obtain ⟨ψ, _, hψ, _⟩ := hctc
  refine ctc_converse_coding pSX d S_sub cls D R c hach ψ fun n ↦
    piProb_of_forall pSX n fun z ↦ ?_
  have h := hψ (List.ofFn fun i ↦ (z i).2)
  rwa [List.map_ofFn] at h

/-- Converse coding theorem for label-based codes:
if an $(X, \hat{X}, U)$-label-based code $c$ achieves $(R, D)$ given $c(X)$, then
$R^{\mathrm{G}}(D) \le R$. -/
theorem labelBased_converse_coding [Fintype S] [Fintype X] [Finite Xhat] [Nonempty Xhat]
    [Fintype U] [Nonempty U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) (D : Λ → ℝ)
    (R : ℝ) (c : LabelBasedCode X Xhat U)
    (hach : AchievesLabelCode pSX d S_sub cls R D c) :
    labelRD pSX.toMeasure d S_sub cls D ≤ ENNReal.ofReal R := by
  classical
  have hrate₁ : Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦
        ((c.encodePair (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) ≤ (n : ℝ) * R)
      atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hach.2 1 one_pos) tendsto_const_nhds
      (Eventually.of_forall fun n ↦ piProb_mono pSX n fun z h ↦ h.1)
      (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
  obtain ⟨c₂, ψ, hrate₂, hspec⟩ :=
    exists_assembled_vlc_of_labelBasedCode pSX cls c hrate₁
  set H : ℝ := (bitEntropyRV (cls ∘ Prod.snd) pSX.toMeasure).toReal
  have hH_nn : 0 ≤ H := ENNReal.toReal_nonneg
  have hH_ne_top : bitEntropyRV (cls ∘ Prod.snd) pSX.toMeasure ≠ ⊤ := bitEntropyRV_ne_top _ _
  have hH_eq : bitEntropyRV (cls ∘ Prod.snd) pSX.toMeasure = ENNReal.ofReal H :=
    (ENNReal.ofReal_toReal hH_ne_top).symm
  have hctc_le :
      ∀ η : ℝ, 0 < η → ctcRD pSX.toMeasure d S_sub cls D ≤ ENNReal.ofReal (R + H + η) := by
    intro η hη
    have hR₂_gt : R + H < R + H + η := by linarith
    have hach₂ : AchievesVLC pSX d S_sub (R + H + η) D c₂ := by
      refine ⟨by linarith [hach.1, hH_nn], fun ε hε ↦ ?_⟩
      have hdist_lim : Tendsto (fun n : ℕ ↦
          piProb pSX n fun z ↦ ∀ l : Λ, MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
            (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
            (c₂.decode (c₂.encode (List.ofFn fun i ↦ (z i).2))))
          atTop (nhds 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hach.2 ε hε) tendsto_const_nhds
          (Eventually.of_forall fun n ↦ piProb_mono pSX n fun z hz ↦ ?_)
          (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
        have hrep := (hspec (List.ofFn fun i ↦ (z i).2)).2
        have hmap : (List.ofFn fun i ↦ (z i).2).map cls = List.ofFn fun i ↦ cls (z i).2 := by
          rw [List.map_ofFn]; rfl
        rw [hrep, hmap]
        exact hz.2
      exact tendsto_piProb_and pSX _ _ (hrate₂ (R + H + η) hR₂_gt) hdist_lim
    refine ctc_converse_coding pSX d S_sub cls D (R + H + η) c₂ hach₂ ψ fun n ↦
      piProb_of_forall pSX n fun z ↦ ?_
    have hmap : (List.ofFn fun i ↦ (z i).2).map cls = List.ofFn fun i ↦ cls (z i).2 := by
      rw [List.map_ofFn]; rfl
    rw [(hspec (List.ofFn fun i ↦ (z i).2)).1, hmap]
  have hctc_le_RH : ctcRD pSX.toMeasure d S_sub cls D ≤ ENNReal.ofReal (R + H) := by
    have hfin : ctcRD pSX.toMeasure d S_sub cls D ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hctc_le 1 one_pos)
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun η hη ↦ ?_)
    have h := hctc_le η hη
    rw [← ENNReal.ofReal_toReal hfin] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith [hach.1, hH_nn])).mp h
  have hcls : Measurable cls := fun A _ ↦ (A.preimage cls).toFinite.measurableSet
  rw [ctcRD_eq_labelRD_add_entropy pSX.toMeasure d S_sub hcls D, hH_eq,
    ENNReal.ofReal_add hach.1 hH_nn] at hctc_le_RH
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hctc_le_RH

/-- Per-class label-based code combination: given per-class variable-length codes `c_in u`
achieving `(R_u u, δ(·, u))` for each active class `u ∈ activeLabels pSX.toMeasure cls`, if `δ`
satisfies the subsource-label distortion allocation inequality and
`∑ u ∈ activeLabels pSX.toMeasure cls, Pr[c(X) = u] * R_u u < R`, then combining `{c_in u}` yields
a label-based code achieving `(R, D)` given `c(X)` with classwise separation. -/
theorem labelBased_of_perClass_codes [Fintype S] [Fintype X] [Nonempty Xhat]
    [Fintype U] [Finite Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) (D : Λ → ℝ)
    (δ : Λ → U → ℝ) (R_u : U → ℝ) (c_in : U → VariableLengthCode X Xhat)
    (halloc : ∀ l : Λ, ∑ u ∈ activeLabels pSX.toMeasure cls,
      jointSubsourceLabelProb pSX.toMeasure S_sub cls l u * δ l u ≤
        subsourceProb pSX.toMeasure (S_sub l) * D l)
    (hc_ach : ∀ u ∈ activeLabels pSX.toMeasure cls,
      AchievesVLC (condLabelPMF pSX cls u) d S_sub (R_u u) (fun l ↦ δ l u) (c_in u))
    (R : ℝ)
    (hR : ∑ u ∈ activeLabels pSX.toMeasure cls, labelProb pSX.toMeasure cls u * R_u u < R) :
    ∃ (c : LabelBasedCode X Xhat U) (g : List X → U → List Xhat),
      AchievesLabelCode pSX d S_sub cls R D c ∧
      ∀ (xs : List X) (us : List U), xs.length = us.length → ∀ u : U,
        subseqByLabel (c.decode (c.encodePair xs us) us) us u = g (subseqByLabel xs us u) u := by
  classical
  let _ : Fintype Λ := Fintype.ofFinite Λ
  set Ubar := activeLabels pSX.toMeasure cls
  have hsum_nn : 0 ≤ ∑ u ∈ Ubar, labelProb pSX.toMeasure cls u * R_u u :=
    Finset.sum_nonneg fun u hu ↦ mul_nonneg (labelProb_nonneg pSX.toMeasure cls u) (hc_ach u hu).1
  have hR_pos : 0 < R := lt_of_le_of_lt hsum_nn hR
  have hgap_pos : 0 < R - ∑ u ∈ Ubar, labelProb pSX.toMeasure cls u * R_u u := sub_pos.mpr hR
  let M_r : ℝ := 1 + ∑ u ∈ Ubar, R_u u
  have hM_r_pos : 0 < M_r := by
    have hnn : 0 ≤ ∑ u ∈ Ubar, R_u u := Finset.sum_nonneg fun u hu ↦ (hc_ach u hu).1
    dsimp [M_r]; linarith
  let η : ℝ := (R - ∑ u ∈ Ubar, labelProb pSX.toMeasure cls u * R_u u) / (2 * M_r)
  have hη_pos : 0 < η := div_pos hgap_pos (by positivity)
  let q_u : U → ℝ := fun u ↦ labelProb pSX.toMeasure cls u + η
  have hq_gt : ∀ u : U, labelProb pSX.toMeasure cls u < q_u u :=
    fun u ↦ by dsimp [q_u]; linarith
  have hqR_sum_lt : ∑ u ∈ Ubar, q_u u * R_u u < R := by
    have hexp : ∑ u ∈ Ubar, q_u u * R_u u =
        (∑ u ∈ Ubar, labelProb pSX.toMeasure cls u * R_u u) + η * (∑ u ∈ Ubar, R_u u) := by
      have hpt : ∀ u : U, q_u u * R_u u =
          labelProb pSX.toMeasure cls u * R_u u + η * R_u u := fun u ↦ by dsimp [q_u]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]
    have hsum_r_le : ∑ u ∈ Ubar, R_u u ≤ M_r := by dsimp [M_r]; linarith
    have hmul_le : η * (∑ u ∈ Ubar, R_u u) ≤ η * M_r :=
      mul_le_mul_of_nonneg_left hsum_r_le hη_pos.le
    have hη_mul : η * M_r = (R - ∑ u ∈ Ubar, labelProb pSX.toMeasure cls u * R_u u) / 2 := by
      dsimp only [η]; field_simp [hM_r_pos.ne']
    linarith
  let xhat₀ : Xhat := Classical.arbitrary Xhat
  let dummyVLC : VariableLengthCode X Xhat :=
    { encode := fun xs ↦ eliasGamma xs.length.succPNat
      decode := fun bs ↦
        match eliasGammaDecode bs with
        | none => []
        | some (k, _) => List.replicate (k.1 - 1) xhat₀
      length_eq := fun xs ↦ by
        rw [show eliasGamma xs.length.succPNat = eliasGamma xs.length.succPNat ++ [] from
          (List.append_nil _).symm, eliasGammaDecode_eliasGamma_append]
        simp [Nat.succPNat] }
  let c_u : U → VariableLengthCode X Xhat := fun u ↦ if u ∈ Ubar then c_in u else dummyVLC
  have hc_u_ach : ∀ u ∈ Ubar,
      AchievesVLC (condLabelPMF pSX cls u) d S_sub (R_u u) (fun l ↦ δ l u) (c_u u) := fun u hu ↦ by
    dsimp only [c_u]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hu)]; exact hc_ach u hu
  have hc_u_dummy : ∀ u : U, u ∉ Ubar → c_u u = dummyVLC := fun u hu ↦ by
    dsimp only [c_u]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]
  let kU : ℕ := Fintype.card U
  let eU : Fin kU ≃ U := (Fintype.equivFin U).symm
  let enc_label : List (X × U) → List Bool := fun xus ↦
    let xs := xus.map Prod.fst
    let us := xus.map Prod.snd
    encodeBitSeq (α := fun _ : Fin kU ↦ List Bool) (fun _ ↦ eliasTag)
      (fun i : Fin kU ↦ (c_u (eU i)).encode (subseqByLabel xs us (eU i)))
  let dec_label : List Bool → List U → List Xhat := fun bs us ↦
    match decodeBitSeq (k := kU) (α := fun _ ↦ List Bool) (fun _ ↦ eliasUntag) bs with
    | none => List.replicate us.length xhat₀
    | some (cw, _) =>
      interleaveByLabel xhat₀ us fun u ↦ (c_u u).decode (cw (eU.symm u))
  have hdec_enc_label : ∀ (xs : List X) (us : List U), xs.length = us.length →
      dec_label (enc_label (xs.zip us)) us =
        interleaveByLabel xhat₀ us
          fun u ↦ (c_u u).decode ((c_u u).encode (subseqByLabel xs us u)) := by
    intro xs us hlen
    have hfst : (xs.zip us).map Prod.fst = xs := List.map_fst_zip (le_of_eq hlen)
    have hsnd : (xs.zip us).map Prod.snd = us := List.map_snd_zip (le_of_eq hlen.symm)
    dsimp only [enc_label, dec_label]
    let seq : List Bool := encodeBitSeq (α := fun _ : Fin kU ↦ List Bool) (fun _ ↦ eliasTag)
      (fun i ↦ (c_u (eU i)).encode (subseqByLabel xs us (eU i)))
    have hseq : seq = seq ++ [] := (List.append_nil _).symm
    rw [hfst, hsnd]
    change (match decodeBitSeq (k := kU) (α := fun _ ↦ List Bool) (fun _ ↦ eliasUntag) seq with
      | none => List.replicate us.length xhat₀
      | some (cw, _) => interleaveByLabel xhat₀ us fun u ↦ (c_u u).decode (cw (eU.symm u))) = _
    rw [hseq]
    dsimp only [seq]
    rw [decodeBitSeq_encodeBitSeq_append (fun _ b rest ↦ eliasUntag_eliasTag_append b rest)]
    simp
  let c : LabelBasedCode X Xhat U :=
    { encode := enc_label
      decode := dec_label
      length_eq := fun xus ↦ by
        dsimp only [dec_label]
        cases decodeBitSeq (k := kU) (α := fun _ ↦ List Bool) (fun _ ↦ eliasUntag)
            (enc_label xus) with
        | none => simp
        | some p => simp }
  let g : List X → U → List Xhat := fun xs u ↦ (c_u u).decode ((c_u u).encode xs)
  have hclass_sep : ∀ (xs : List X) (us : List U), xs.length = us.length → ∀ u : U,
      subseqByLabel (c.decode (c.encodePair xs us) us) us u = g (subseqByLabel xs us u) u := by
    intro xs us hlen u
    rw [LabelBasedCode.encodePair_def]
    change subseqByLabel (dec_label (enc_label (xs.zip us)) us) us u = _
    rw [hdec_enc_label xs us hlen]
    refine subseqByLabel_interleaveByLabel xhat₀ us _ (fun v ↦ ?_) u
    rw [(c_u v).length_eq]
    clear u
    induction xs generalizing us with
    | nil => cases us <;> simp at hlen ⊢
    | cons x xs ih =>
      cases us with
      | nil => simp at hlen
      | cons w us =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        by_cases hw : w = v
        · rw [subseqByLabel_cons_of_eq _ _ _ hw, List.length_cons, List.filter_cons]
          simp only [decide_eq_true hw, ↓reduceIte, List.length_cons, ih us hlen]
        · rw [subseqByLabel_cons_of_ne _ _ _ hw, List.filter_cons]
          simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte, ih us hlen]
  refine ⟨c, g, ⟨hR_pos.le, fun ε hε ↦ ?_⟩, hclass_sep⟩
  have hclass_rate : ∀ u ∈ Ubar, Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦
        (((c_u u).encode (subseqByLabel (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2) u)).length : ℝ) ≤ (n : ℝ) * (q_u u * R_u u))
      atTop (nhds 1) := by
    intro u hu
    have hu_pos : 0 < labelProb pSX.toMeasure cls u := (mem_activeLabels_iff _ _ _).mp hu
    have hach_u := hc_u_ach u hu
    have hF_u : Tendsto (fun k : ℕ ↦ piProb (condLabelPMF pSX cls u) k fun w ↦
        (((c_u u).encode (List.ofFn fun i ↦ (w i).2)).length : ℝ) ≤ (k : ℝ) * R_u u)
        atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hach_u.2 1 one_pos) tendsto_const_nhds
        (Eventually.of_forall fun k ↦ piProb_mono _ k fun w h ↦ h.1)
        (Eventually.of_forall fun k ↦ piProb_le_one _ k _)
    have hsub_u := tendsto_piProb_subseqByLabel pSX cls hu_pos
      (fun L : List (S × X) ↦
        (((c_u u).encode (L.map Prod.snd)).length : ℝ) ≤ (L.length : ℝ) * R_u u)
      (hF_u.congr fun k ↦ piProb_congr _ k fun w ↦ by
        simp [List.map_ofFn, Function.comp_def])
    have hlen_u := wlln_le_add pSX (fun p : S × X ↦ if cls p.2 = u then (1 : ℝ) else 0) hη_pos
    have hmean_u : (∑ a : S × X, (pSX a).toReal * (if cls a.2 = u then (1 : ℝ) else 0)) =
        labelProb pSX.toMeasure cls u := by
      rw [labelProb_toMeasure]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    rw [hmean_u] at hlen_u
    have hboth_u := tendsto_piProb_and pSX _ _ hsub_u hlen_u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hboth_u tendsto_const_nhds
      (Eventually.of_forall fun n ↦ piProb_mono pSX n fun z ⟨hsubz, hlenz⟩ ↦ ?_)
      (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
    have hmap_sub : (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u).map Prod.snd =
        subseqByLabel (List.ofFn fun i ↦ (z i).2) (List.ofFn fun i ↦ cls (z i).2) u := by
      rw [← subseqFinset_eq_subseqByLabel, ← subseqFinset_eq_subseqByLabel, subseqFinset_def,
        subseqFinset_def, List.map_map]; rfl
    have hlen_eq : ((subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u).length : ℝ) =
        ∑ i : Fin n, if cls (z i).2 = u then (1 : ℝ) else 0 := by
      rw [← subseqFinset_eq_subseqByLabel, subseqFinset_length, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
    rw [hmap_sub, hlen_eq] at hsubz
    have hR_u_nn : 0 ≤ R_u u := hach_u.1
    have hq_def : labelProb pSX.toMeasure cls u + η = q_u u := rfl
    rw [hq_def] at hlenz
    nlinarith
  have hinactive_empty : ∀ u : U, u ∉ Ubar → Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦
        subseqByLabel (List.ofFn fun i ↦ (z i).2) (List.ofFn fun i ↦ cls (z i).2) u = [])
      atTop (nhds 1) := by
    intro u hu
    have hq0 : labelProb pSX.toMeasure cls u = 0 :=
      le_antisymm (not_lt.mp (by simpa [Ubar, mem_activeLabels_iff] using hu))
        (labelProb_nonneg pSX.toMeasure cls u)
    have hall0 : ∀ p : S × X, cls p.2 = u → pSX p = 0 := fun ⟨s, x⟩ hx ↦
      (labelProb_toMeasure_eq_zero_iff pSX cls u).mp hq0 s x hx
    have heq1 : ∀ n : ℕ, piProb pSX n (fun z ↦
        subseqByLabel (List.ofFn fun i ↦ (z i).2) (List.ofFn fun i ↦ cls (z i).2) u = []) = 1 := by
      intro n
      rw [piProb_eq_sum, ← (PMF.pi (fun _ : Fin n ↦ pSX)).sum_toReal_eq_one]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hhit : ∃ i : Fin n, cls (z i).2 = u
      · obtain ⟨i₀, hi₀⟩ := hhit
        have hpi0 : PMF.pi (fun _ : Fin n ↦ pSX) z = 0 := by
          rw [PMF.pi_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hall0 (z i₀) hi₀)
        simp [hpi0]
      · push Not at hhit
        have hnil : subseqByLabel (List.ofFn fun i ↦ (z i).2)
            (List.ofFn fun i ↦ cls (z i).2) u = [] := by
          rw [← subseqFinset_eq_subseqByLabel, subseqFinset_def]
          have hemp : (Finset.univ.filter fun i : Fin n ↦ cls (z i).2 = u) = ∅ := by
            ext i; simp [hhit i]
          rw [hemp, Finset.sort_empty]; rfl
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hnil)]
    simp_rw [heq1]; exact tendsto_const_nhds
  have hrate_total : Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦
        ((c.encodePair (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) ≤ (n : ℝ) * R)
      atTop (nhds 1) := by
    have hall_u : Tendsto (fun n : ℕ ↦ piProb pSX n fun z ↦
        ∀ u : U,
          (u ∈ Ubar → (((c_u u).encode (subseqByLabel (List.ofFn fun i ↦ (z i).2)
            (List.ofFn fun i ↦ cls (z i).2) u)).length : ℝ) ≤ (n : ℝ) * (q_u u * R_u u)) ∧
          (u ∉ Ubar → subseqByLabel (List.ofFn fun i ↦ (z i).2)
            (List.ofFn fun i ↦ cls (z i).2) u = []))
        atTop (nhds 1) := by
      refine tendsto_piProb_forall pSX _ fun u ↦ ?_
      by_cases hu : u ∈ Ubar
      · refine (hclass_rate u hu).congr fun n ↦ piProb_congr pSX n fun z ↦ by simp [hu]
      · refine (hinactive_empty u hu).congr fun n ↦ piProb_congr pSX n fun z ↦ by simp [hu]
    let gap_R : ℝ := R - ∑ u ∈ Ubar, q_u u * R_u u
    have hgap_R : 0 < gap_R := sub_pos.mpr hqR_sum_lt
    let C_ov : ℝ := 1 + ∑ u ∈ Ubar, q_u u * R_u u
    have hC_ov : 0 < C_ov := by
      have hnn : 0 ≤ ∑ u ∈ Ubar, q_u u * R_u u := Finset.sum_nonneg fun u hu ↦
        mul_nonneg (lt_of_le_of_lt (labelProb_nonneg pSX.toMeasure cls u) (hq_gt u)).le
          (hc_u_ach u hu).1
      dsimp [C_ov]; linarith
    have hov : Tendsto (fun n : ℕ ↦
        (kU : ℝ) * ((4 + 2 * Real.logb 2 ((n : ℝ) * C_ov + 1)) / (n : ℝ))) atTop (nhds 0) := by
      have h1 := tendsto_logb_div_nat hC_ov
      have h3 : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (3 : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
      have hsum := (h1.add h3).const_mul (kU : ℝ)
      rw [add_zero, mul_zero] at hsum
      exact hsum.congr fun n ↦ by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hall_u tendsto_const_nhds ?_
      (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
    filter_upwards [eventually_ge_atTop 1, hov.eventually (Iic_mem_nhds hgap_R)] with n hn hov_n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    refine piProb_mono pSX n fun z hz ↦ ?_
    have hlen_sum : ((c.encodePair (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) =
        ∑ u : U, ((eliasTag ((c_u u).encode (subseqByLabel (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2) u))).length : ℝ) := by
      rw [LabelBasedCode.encodePair_def]
      change ((enc_label ((List.ofFn fun i ↦ (z i).2).zip
        (List.ofFn fun i ↦ cls (z i).2))).length : ℝ) = _
      dsimp only [enc_label]
      have hfst : ((List.ofFn fun i ↦ (z i).2).zip (List.ofFn fun i ↦ cls (z i).2)).map Prod.fst =
          List.ofFn fun i ↦ (z i).2 := List.map_fst_zip (by simp)
      have hsnd : ((List.ofFn fun i ↦ (z i).2).zip (List.ofFn fun i ↦ cls (z i).2)).map Prod.snd =
          List.ofFn fun i ↦ cls (z i).2 := List.map_snd_zip (by simp)
      rw [hfst, hsnd, encodeBitSeq_length, Nat.cast_sum, ← eU.sum_comp]
    rw [hlen_sum]
    have hterm_le : ∀ u : U,
        ((eliasTag ((c_u u).encode (subseqByLabel (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2) u))).length : ℝ) ≤
        (if u ∈ Ubar then (n : ℝ) * (q_u u * R_u u) else 0) +
          (4 + 2 * Real.logb 2 ((n : ℝ) * C_ov + 1)) := by
      intro u
      have htag := eliasTag_length_le_logb ((c_u u).encode
        (subseqByLabel (List.ofFn fun i ↦ (z i).2) (List.ofFn fun i ↦ cls (z i).2) u))
      by_cases hu : u ∈ Ubar
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hu)]
        have hlen_u := (hz u).1 hu
        have hqR_le_C : q_u u * R_u u ≤ C_ov := by
          have h1 : q_u u * R_u u ≤ ∑ v ∈ Ubar, q_u v * R_u v :=
            Finset.single_le_sum (fun v hv ↦
              mul_nonneg (lt_of_le_of_lt (labelProb_nonneg pSX.toMeasure cls v) (hq_gt v)).le
                (hc_u_ach v hv).1) hu
          dsimp [C_ov]; linarith
        have hlog_le : Real.logb 2 ((((c_u u).encode (subseqByLabel (List.ofFn fun i ↦ (z i).2)
              (List.ofFn fun i ↦ cls (z i).2) u)).length : ℝ) + 1) ≤
            Real.logb 2 ((n : ℝ) * C_ov + 1) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
        linarith
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hu h), zero_add]
        have hnil := (hz u).2 hu
        have hdum := hc_u_dummy u hu
        rw [hnil, hdum]
        have h1 : (dummyVLC.encode []).length = 1 := by
          change (eliasGamma (1 : ℕ+)).length = 1
          rw [eliasGamma_length]; decide
        have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) * C_ov + 1) :=
          Real.logb_nonneg (by norm_num) (by nlinarith)
        have htag_len : (eliasTag (dummyVLC.encode [])).length = 4 := by
          rw [eliasTag_length, h1]; decide
        rw [htag_len]
        norm_num
        linarith
    have hsum_le := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hterm_le u
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
    have hov_mul : (kU : ℝ) * (4 + 2 * Real.logb 2 ((n : ℝ) * C_ov + 1)) ≤ (n : ℝ) * gap_R := by
      have h := mul_le_mul_of_nonneg_left hov_n hn_pos.le
      have heq : (n : ℝ) * ((kU : ℝ) * ((4 + 2 * Real.logb 2 ((n : ℝ) * C_ov + 1)) / (n : ℝ))) =
          (kU : ℝ) * (4 + 2 * Real.logb 2 ((n : ℝ) * C_ov + 1)) := by
        field_simp [hn_pos.ne']
      linarith
    change (∑ u : U, ((eliasTag ((c_u u).encode (subseqByLabel (List.ofFn fun i ↦ (z i).2)
        (List.ofFn fun i ↦ cls (z i).2) u))).length : ℝ)) ≤ (n : ℝ) * R
    have hkU_eq : (Fintype.card U : ℝ) = (kU : ℝ) := rfl
    rw [hkU_eq] at hsum_le
    dsimp [gap_R] at hov_mul
    linarith
  have hdist_l : ∀ l : Λ, Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦ MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
        (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
        (c.decode (c.encodePair (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2))
          (List.ofFn fun i ↦ cls (z i).2)))
      atTop (nhds 1) := by
    intro l
    by_cases hl : 0 < subsourceProb pSX.toMeasure (S_sub l)
    · have hclass_meet : ∀ u : U, Tendsto (fun n : ℕ ↦
          piProb pSX n fun z ↦
            MeetsFidelityCriterion (d l) (S_sub l) (δ l u + ε / 2)
              (subseqFinset (fun i ↦ (z i).1) (Finset.univ.filter fun i ↦ cls (z i).2 = u))
              (subseqFinset (fun i ↦ (z i).2) (Finset.univ.filter fun i ↦ cls (z i).2 = u))
              (subseqFinset
                (fun i ↦ (c.decode (c.encodePair (List.ofFn fun j ↦ (z j).2)
                  (List.ofFn fun j ↦ cls (z j).2)) (List.ofFn fun j ↦ cls (z j).2))[i.1]'(by
                    rw [c.decode_encodePair_length (by simp)]; simp))
                (Finset.univ.filter fun i ↦ cls (z i).2 = u)))
          atTop (nhds 1) := by
        intro u
        by_cases hu : u ∈ Ubar
        · have hu_pos : 0 < labelProb pSX.toMeasure cls u := (mem_activeLabels_iff _ _ _).mp hu
          have hach_u := hc_u_ach u hu
          have hFu : Tendsto (fun k : ℕ ↦ piProb (condLabelPMF pSX cls u) k fun w ↦
              MeetsFidelityCriterion (d l) (S_sub l) (δ l u + ε / 2)
                (List.ofFn fun i ↦ (w i).1) (List.ofFn fun i ↦ (w i).2)
                ((c_u u).decode ((c_u u).encode (List.ofFn fun i ↦ (w i).2))))
              atTop (nhds 1) := by
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hach_u.2 (ε / 2) (half_pos hε))
              tendsto_const_nhds
              (Eventually.of_forall fun k ↦ piProb_mono _ k fun w hw ↦ hw.2 l)
              (Eventually.of_forall fun k ↦ piProb_le_one _ k _)
          have hsub_u := tendsto_piProb_subseqByLabel pSX cls hu_pos
            (fun L : List (S × X) ↦ MeetsFidelityCriterion (d l) (S_sub l) (δ l u + ε / 2)
              (L.map Prod.fst) (L.map Prod.snd) ((c_u u).decode ((c_u u).encode (L.map Prod.snd))))
            (hFu.congr fun k ↦ piProb_congr _ k fun w ↦ by
              simp [List.map_ofFn, Function.comp_def])
          refine hsub_u.congr fun n ↦ piProb_congr pSX n fun z ↦ ?_
          have hs_eq :
              (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u).map Prod.fst =
              subseqFinset (fun i ↦ (z i).1) (Finset.univ.filter fun i ↦ cls (z i).2 = u) := by
            rw [← subseqFinset_eq_subseqByLabel, subseqFinset_def, subseqFinset_def, List.map_map]
            rfl
          have hx_eq :
              (subseqByLabel (List.ofFn z) (List.ofFn fun i ↦ cls (z i).2) u).map Prod.snd =
              subseqFinset (fun i ↦ (z i).2) (Finset.univ.filter fun i ↦ cls (z i).2 = u) := by
            rw [← subseqFinset_eq_subseqByLabel, subseqFinset_def, subseqFinset_def, List.map_map]
            rfl
          have hdec_len : (c.decode (c.encodePair (List.ofFn fun j ↦ (z j).2)
              (List.ofFn fun j ↦ cls (z j).2)) (List.ofFn fun j ↦ cls (z j).2)).length = n := by
            simpa using c.decode_encodePair_length (xs := List.ofFn fun j ↦ (z j).2)
              (us := List.ofFn fun j ↦ cls (z j).2) (by simp)
          have hofFn_dec : List.ofFn (fun i : Fin n ↦
              (c.decode (c.encodePair (List.ofFn fun j ↦ (z j).2)
                (List.ofFn fun j ↦ cls (z j).2)) (List.ofFn fun j ↦ cls (z j).2))[i.1]'(by
                  rw [hdec_len]; exact i.2)) =
              c.decode (c.encodePair (List.ofFn fun j ↦ (z j).2)
                (List.ofFn fun j ↦ cls (z j).2)) (List.ofFn fun j ↦ cls (z j).2) := by
            apply List.ext_getElem <;> simp [hdec_len]
          have hxhat_eq : subseqFinset
              (fun i : Fin n ↦ (c.decode (c.encodePair (List.ofFn fun j ↦ (z j).2)
                (List.ofFn fun j ↦ cls (z j).2)) (List.ofFn fun j ↦ cls (z j).2))[i.1]'(by
                  rw [c.decode_encodePair_length (by simp)]; simp))
              (Finset.univ.filter fun i ↦ cls (z i).2 = u) =
              (c_u u).decode ((c_u u).encode
                (subseqFinset (fun i ↦ (z i).2) (Finset.univ.filter fun i ↦ cls (z i).2 = u))) := by
            rw [subseqFinset_eq_subseqByLabel, hofFn_dec,
              hclass_sep _ _ (by simp) u, ← subseqFinset_eq_subseqByLabel]
          rw [hs_eq, hx_eq, hxhat_eq]
        · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hinactive_empty u hu)
            tendsto_const_nhds
            (Eventually.of_forall fun n ↦ piProb_mono pSX n fun z hnil ↦ ?_)
            (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
          have hfilt_emp : (Finset.univ.filter fun i : Fin n ↦ cls (z i).2 = u) = ∅ := by
            rw [← Finset.card_eq_zero]
            have h1 : (subseqFinset (fun i ↦ (z i).2)
                (Finset.univ.filter fun i ↦ cls (z i).2 = u)).length = 0 := by
              rw [subseqFinset_eq_subseqByLabel, hnil]; rfl
            rwa [subseqFinset_length] at h1
          rw [hfilt_emp, subseqFinset_def, subseqFinset_def, subseqFinset_def, Finset.sort_empty,
            List.map_nil, List.map_nil, List.map_nil,
            ← List.ofFn_zero (f := (Fin.elim0 : Fin 0 → S)),
            ← List.ofFn_zero (f := (Fin.elim0 : Fin 0 → X)),
            ← List.ofFn_zero (f := (Fin.elim0 : Fin 0 → Xhat)),
            meetsFidelityCriterion_ofFn]
          exact meetsFidelityCriterionFn_of_forall_notMem _ _ _ (fun i ↦ Fin.elim0 i) _ _
      let f_comb : S × X → ℝ := fun p ↦
        (S_sub l).indicator (fun _ ↦ (δ l (cls p.2) + ε / 2) - (D l + ε)) p.1
      have hf_mean_le : ∑ p : S × X, (pSX p).toReal * f_comb p ≤
          -(ε / 2) * subsourceProb pSX.toMeasure (S_sub l) := by
        have halloc_l : ∑ u ∈ Ubar, jointSubsourceLabelProb pSX.toMeasure S_sub cls l u * δ l u ≤
            subsourceProb pSX.toMeasure (S_sub l) * D l := halloc l
        have hdecomp : ∑ p : S × X, (pSX p).toReal * f_comb p =
            (∑ u ∈ Ubar, jointSubsourceLabelProb pSX.toMeasure S_sub cls l u * δ l u) -
              subsourceProb pSX.toMeasure (S_sub l) * (D l + ε / 2) := by
          have h1 : (∑ p : S × X, (pSX p).toReal * f_comb p) =
              (∑ p : S × X, (S_sub l).indicator (fun _ ↦ (pSX p).toReal * δ l (cls p.2)) p.1) -
                (∑ p : S × X, (S_sub l).indicator (fun _ ↦ (pSX p).toReal) p.1) *
                  (D l + ε / 2) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hs : p.1 ∈ S_sub l
            · simp [f_comb, hs]; ring
            · simp [f_comb, hs]
          rw [h1, ← subsourceProb_toMeasure]
          congr 1
          have hpart :
              (∑ p : S × X, (S_sub l).indicator (fun _ ↦ (pSX p).toReal * δ l (cls p.2)) p.1) =
              ∑ u : U, ∑ p : S × X,
                if cls p.2 = u
                then (S_sub l).indicator (fun _ ↦ (pSX p).toReal * δ l u) p.1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.sum_eq_single (cls p.2)]
            · simp
            · intro u _ hu; simp [Ne.symm hu]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
          rw [hpart, ← Finset.sum_subset (Finset.subset_univ Ubar)]
          · refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [jointSubsourceLabelProb_toMeasure, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            split_ifs with hc <;> by_cases hs : p.1 ∈ S_sub l <;> simp_all
          · intro u _ hu
            have hq0 : labelProb pSX.toMeasure cls u = 0 :=
              le_antisymm (not_lt.mp (by simpa [Ubar, mem_activeLabels_iff] using hu))
                (labelProb_nonneg pSX.toMeasure cls u)
            have hall0 : ∀ p : S × X, cls p.2 = u → pSX p = 0 := fun ⟨s, x⟩ hx ↦
              (labelProb_toMeasure_eq_zero_iff pSX cls u).mp hq0 s x hx
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            by_cases hc : cls p.2 = u
            · simp [hc, hall0 p hc]
            · simp [hc]
        rw [hdecomp]
        linarith
      have hcomb_lim : Tendsto (fun n : ℕ ↦
          piProb pSX n fun z ↦
            ∑ u : U,
              (((Finset.univ.filter fun i : Fin n ↦ cls (z i).2 = u) ∩
                  subsourceFinset (S_sub l) (fun i ↦ (z i).1)).card : ℝ) * (δ l u + ε / 2) ≤
              ((subsourceFinset (S_sub l) (fun i ↦ (z i).1)).card : ℝ) * (D l + ε))
          atTop (nhds 1) := by
        have hwlln := wlln_le_add pSX f_comb
          (show 0 < (ε / 2) * subsourceProb pSX.toMeasure (S_sub l) by positivity)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hwlln tendsto_const_nhds
          (Eventually.of_forall fun n ↦ piProb_mono pSX n fun z hz ↦ ?_)
          (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
        have hsum_le0 : ∑ i : Fin n, f_comb (z i) ≤ 0 := by
          have hmean0 : (∑ p : S × X, (pSX p).toReal * f_comb p) +
              (ε / 2) * subsourceProb pSX.toMeasure (S_sub l) ≤ 0 := by linarith
          have hmul_nonpos : (n : ℝ) * ((∑ p : S × X, (pSX p).toReal * f_comb p) +
              (ε / 2) * subsourceProb pSX.toMeasure (S_sub l)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hmean0
          linarith
        have hrewrite : ∑ i : Fin n, f_comb (z i) =
            (∑ u : U,
              (((Finset.univ.filter fun i : Fin n ↦ cls (z i).2 = u) ∩
                  subsourceFinset (S_sub l) (fun i ↦ (z i).1)).card : ℝ) * (δ l u + ε / 2)) -
              ((subsourceFinset (S_sub l) (fun i ↦ (z i).1)).card : ℝ) * (D l + ε) := by
          let J_u : U → Finset (Fin n) := fun u ↦ Finset.univ.filter fun i ↦ cls (z i).2 = u
          let J_s : Finset (Fin n) := subsourceFinset (S_sub l) (fun i ↦ (z i).1)
          have hbi : Finset.univ.biUnion (fun u : U ↦ J_u u ∩ J_s) = J_s := by
            ext i; simp [J_u, J_s]
          have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset U) (fun u ↦ J_u u ∩ J_s) := by
            intro u₁ _ u₂ _ hne
            refine Finset.disjoint_left.mpr fun i h1 h2 ↦ hne ?_
            exact ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2).symm.trans
              (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2
          have h1 : ∑ i : Fin n, f_comb (z i) =
              ∑ i ∈ J_s, ((δ l (cls (z i).2) + ε / 2) - (D l + ε)) := by
            change _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (z i).1 ∈ S_sub l), _
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hs : (z i).1 ∈ S_sub l <;> simp [f_comb, hs]
          rw [h1, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          conv_lhs => rw [← hbi]
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hconst : ∑ i ∈ J_u u ∩ J_s, (δ l (cls (z i).2) + ε / 2) =
              ∑ _i ∈ J_u u ∩ J_s, (δ l u + ε / 2) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [(Finset.mem_filter.mp (Finset.mem_inter.mp hi).1).2]
          rw [hconst, Finset.sum_const, nsmul_eq_mul]
        linarith
      have hboth := tendsto_piProb_and pSX _ _ (tendsto_piProb_forall pSX _ hclass_meet) hcomb_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hboth tendsto_const_nhds
        (Eventually.of_forall fun n ↦ piProb_mono pSX n fun z ⟨hmeet_all, hcomb_z⟩ ↦ ?_)
        (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
      have hdec_len : (c.decode (c.encodePair (List.ofFn fun j ↦ (z j).2)
          (List.ofFn fun j ↦ cls (z j).2)) (List.ofFn fun j ↦ cls (z j).2)).length = n := by
        simpa using c.decode_encodePair_length (xs := List.ofFn fun j ↦ (z j).2)
          (us := List.ofFn fun j ↦ cls (z j).2) (by simp)
      let xhat_fn : Fin n → Xhat := fun i ↦
        (c.decode (c.encodePair (List.ofFn fun j ↦ (z j).2)
          (List.ofFn fun j ↦ cls (z j).2)) (List.ofFn fun j ↦ cls (z j).2))[i.1]'(by
            rw [c.decode_encodePair_length (by simp)]; simp)
      have hxhat_ofFn : List.ofFn xhat_fn =
          c.decode (c.encodePair (List.ofFn fun j ↦ (z j).2)
            (List.ofFn fun j ↦ cls (z j).2)) (List.ofFn fun j ↦ cls (z j).2) := by
        apply List.ext_getElem <;> simp [xhat_fn, hdec_len]
      rw [← hxhat_ofFn]
      refine meetsFidelityCriterion_of_partition (d l) (S_sub l) (D l + ε) (fun u ↦ δ l u + ε / 2)
        (fun i ↦ (z i).1) (fun i ↦ (z i).2) xhat_fn
        (fun u ↦ Finset.univ.filter fun i ↦ cls (z i).2 = u) ?_ ?_ hmeet_all hcomb_z
      · intro u₁ u₂ hne
        refine Finset.disjoint_left.mpr fun i h1 h2 ↦ hne ?_
        exact ((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2
      · ext i; simp
    · have hzero : subsourceProb pSX.toMeasure (S_sub l) = 0 :=
        le_antisymm (not_lt.mp hl) (subsourceProb_nonneg pSX.toMeasure (S_sub l))
      have hall_zero := (subsourceProb_toMeasure_eq_zero_iff pSX (S_sub l)).mp hzero
      have heq1 : ∀ n : ℕ, piProb pSX n (fun z ↦ MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
          (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
          (c.decode (c.encodePair (List.ofFn fun i ↦ (z i).2)
            (List.ofFn fun i ↦ cls (z i).2)) (List.ofFn fun i ↦ cls (z i).2))) = 1 := by
        intro n
        rw [piProb_eq_sum, ← (PMF.pi (fun _ : Fin n ↦ pSX)).sum_toReal_eq_one]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hhit : ∃ i : Fin n, (z i).1 ∈ S_sub l
        · obtain ⟨i₀, hi₀⟩ := hhit
          have hpi0 : PMF.pi (fun _ : Fin n ↦ pSX) z = 0 := by
            rw [PMF.pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hall_zero (z i₀).1 hi₀ (z i₀).2)
          simp [hpi0]
        · push Not at hhit
          have hdec_len : (c.decode (c.encodePair (List.ofFn fun j ↦ (z j).2)
              (List.ofFn fun j ↦ cls (z j).2)) (List.ofFn fun j ↦ cls (z j).2)).length = n := by
            simpa using c.decode_encodePair_length (xs := List.ofFn fun j ↦ (z j).2)
              (us := List.ofFn fun j ↦ cls (z j).2) (by simp)
          have hmeet : MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
              (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
              (c.decode (c.encodePair (List.ofFn fun i ↦ (z i).2)
                (List.ofFn fun i ↦ cls (z i).2)) (List.ofFn fun i ↦ cls (z i).2)) := by
            rw [meetsFidelityCriterion_iff_getElem _ _ _ (by simp) (by simp) hdec_len]
            exact meetsFidelityCriterionFn_of_forall_notMem _ _ _
              (fun i ↦ by simpa using hhit i) _ _
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hmeet)]
      simp_rw [heq1]; exact tendsto_const_nhds
  exact tendsto_piProb_and pSX _ _ hrate_total (tendsto_piProb_forall pSX _ hdist_l)

/-- Direct coding theorem for label-based codes:
for every $R > R^{\mathrm{G}}(D)$ (with non-negative distortion measures $d_\lambda \ge 0$), there
exist an $(X, \hat{X}, U)$-label-based code $(f, \varphi)$ achieving $(R, D)$ given $c(X)$ and a
classwise codec $g : X^* \times U \to \hat{X}^*$ such that for all equal-length $x, u$ and all
$u_0 \in U$, $\varphi(f(x, u), u)_{J(u_0)} = g(x_{J(u_0)}, u_0)$
(`\eqref{e:results.theorems.sicoding}`). -/
theorem labelBased_direct_coding [Fintype S] [Fintype X] [Finite Xhat] [Nonempty Xhat]
    [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) (D : Λ → ℝ)
    (hd : ∀ l x xhat, 0 ≤ d l x xhat)
    (R : ℝ) (hR : labelRD pSX.toMeasure d S_sub cls D < ENNReal.ofReal R) :
    ∃ (c : LabelBasedCode X Xhat U) (g : List X → U → List Xhat),
      AchievesLabelCode pSX d S_sub cls R D c ∧
      ∀ (xs : List X) (us : List U), xs.length = us.length → ∀ u : U,
        subseqByLabel (c.decode (c.encodePair xs us) us) us u = g (subseqByLabel xs us u) u := by
  classical
  let _ : Fintype Xhat := Fintype.ofFinite Xhat
  have hcls : Measurable cls := fun A _ ↦ (A.preimage cls).toFinite.measurableSet
  have hR_pos : 0 < R := by
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hR
    exact not_lt_bot hR
  rw [labelRD_eq_sInf_allocation pSX.toMeasure d S_sub hcls D hd] at hR
  obtain ⟨r₀, ⟨δ, hδ_alloc, rfl⟩, hr₀_lt⟩ := sInf_lt_iff.mp hR
  set Ubar := activeLabels pSX.toMeasure cls
  have hcond_eq : ∀ u ∈ Ubar, (condLabelPMF pSX cls u).toMeasure =
      condLabelMeasure pSX.toMeasure cls u := fun u hu ↦
    condLabelPMF_toMeasure_eq_condLabelMeasure pSX cls ((mem_activeLabels_iff _ _ _).mp hu)
  have hopt_ne_top : ∀ u ∈ Ubar,
      optRD (condLabelMeasure pSX.toMeasure cls u) d S_sub (fun l ↦ δ l u) ≠ ⊤ := by
    intro u hu htop
    have hu_pos : 0 < labelProb pSX.toMeasure cls u := (mem_activeLabels_iff _ _ _).mp hu
    have hterm_top : ENNReal.ofReal (labelProb pSX.toMeasure cls u) *
        optRD (condLabelMeasure pSX.toMeasure cls u) d S_sub (fun l ↦ δ l u) = ⊤ := by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hu_pos).ne']
    have hle : ⊤ ≤ ∑ v ∈ Ubar, ENNReal.ofReal (labelProb pSX.toMeasure cls v) *
        optRD (condLabelMeasure pSX.toMeasure cls v) d S_sub (fun l ↦ δ l v) :=
      hterm_top ▸ Finset.single_le_sum
        (f := fun v ↦ ENNReal.ofReal (labelProb pSX.toMeasure cls v) *
          optRD (condLabelMeasure pSX.toMeasure cls v) d S_sub (fun l ↦ δ l v))
        (fun _ _ ↦ zero_le) hu
    exact not_lt_of_ge hle (hr₀_lt.trans_le le_top)
  let r_opt : U → ℝ := fun u ↦
    (optRD (condLabelMeasure pSX.toMeasure cls u) d S_sub (fun l ↦ δ l u)).toReal
  have hsum_real_lt : ∑ u ∈ Ubar, labelProb pSX.toMeasure cls u * r_opt u < R := by
    have hsum_eq : (∑ u ∈ Ubar, ENNReal.ofReal (labelProb pSX.toMeasure cls u) *
          optRD (condLabelMeasure pSX.toMeasure cls u) d S_sub (fun l ↦ δ l u)) =
        ENNReal.ofReal (∑ u ∈ Ubar, labelProb pSX.toMeasure cls u * r_opt u) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun u _ ↦
        mul_nonneg (labelProb_nonneg pSX.toMeasure cls u) ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [ENNReal.ofReal_mul (labelProb_nonneg pSX.toMeasure cls u),
        ENNReal.ofReal_toReal (hopt_ne_top u hu)]
    rw [hsum_eq] at hr₀_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hr₀_lt
  let η : ℝ := (R - ∑ u ∈ Ubar, labelProb pSX.toMeasure cls u * r_opt u) / 2
  have hη_pos : 0 < η := half_pos (sub_pos.mpr hsum_real_lt)
  let R_u : U → ℝ := fun u ↦ r_opt u + η
  have hR_u_gt : ∀ u ∈ Ubar, optRD (condLabelPMF pSX cls u).toMeasure d S_sub (fun l ↦ δ l u) <
      ENNReal.ofReal (R_u u) := by
    intro u hu
    rw [hcond_eq u hu, ← ENNReal.ofReal_toReal (hopt_ne_top u hu)]
    have hpos_Ru : 0 < R_u u := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hη_pos
    exact (ENNReal.ofReal_lt_ofReal_iff hpos_Ru).mpr (by dsimp [R_u, r_opt]; linarith)
  let xhat₀ : Xhat := Classical.arbitrary Xhat
  let dummyVLC : VariableLengthCode X Xhat :=
    { encode := fun xs ↦ eliasGamma xs.length.succPNat
      decode := fun bs ↦
        match eliasGammaDecode bs with
        | none => []
        | some (k, _) => List.replicate (k.1 - 1) xhat₀
      length_eq := fun xs ↦ by
        rw [show eliasGamma xs.length.succPNat = eliasGamma xs.length.succPNat ++ [] from
          (List.append_nil _).symm, eliasGammaDecode_eliasGamma_append]
        simp [Nat.succPNat] }
  have hex_code : ∀ u : U, ∃ cu : VariableLengthCode X Xhat,
      u ∈ Ubar → AchievesVLC (condLabelPMF pSX cls u) d S_sub (R_u u) (fun l ↦ δ l u) cu := by
    intro u
    by_cases hu : u ∈ Ubar
    · obtain ⟨cu, hach_u, _⟩ := general_direct_coding (condLabelPMF pSX cls u) d S_sub
        (fun l ↦ δ l u) (R_u u) (hR_u_gt u hu)
      exact ⟨cu, fun _ ↦ hach_u⟩
    · exact ⟨dummyVLC, fun h ↦ False.elim (hu h)⟩
  choose c_in hc_ach using hex_code
  have hsum_Ru_lt : ∑ u ∈ Ubar, labelProb pSX.toMeasure cls u * R_u u < R := by
    have hexp : ∑ u ∈ Ubar, labelProb pSX.toMeasure cls u * R_u u =
        (∑ u ∈ Ubar, labelProb pSX.toMeasure cls u * r_opt u) +
          η * (∑ u ∈ Ubar, labelProb pSX.toMeasure cls u) := by
      have hpt : ∀ u : U, labelProb pSX.toMeasure cls u * R_u u =
          labelProb pSX.toMeasure cls u * r_opt u + η * labelProb pSX.toMeasure cls u :=
        fun u ↦ by dsimp [R_u]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp, sum_labelProb_activeLabels pSX.toMeasure hcls]
    dsimp only [η]
    linarith
  exact labelBased_of_perClass_codes pSX d S_sub cls D δ R_u c_in hδ_alloc.2 hc_ach R hsum_Ru_lt

/-- Direct coding theorem for classify-then-compress codes:
for every $R > R^{\mathrm{C}}(D)$ (with non-negative distortion measures $d_\lambda \ge 0$), there
exists an $(X, \hat{X}, U, c)$-CTC code achieving $(R, D)$ for $(S, X) \sim p_{SX}$ and
$\{(d_\lambda, \mathcal{S}_\lambda)\}_{\lambda \in \Lambda}$. -/
theorem ctc_direct_coding [Fintype S] [Fintype X] [Finite Xhat] [Nonempty Xhat]
    [Finite U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat] [MeasurableSingletonClass Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) (D : Λ → ℝ)
    (hd : ∀ l x xhat, 0 ≤ d l x xhat)
    (R : ℝ) (hR : ctcRD pSX.toMeasure d S_sub cls D < ENNReal.ofReal R) :
    ∃ c : VariableLengthCode X Xhat,
      IsCTCCode cls c ∧ AchievesVLC pSX d S_sub R D c := by
  classical
  let _ : Fintype Xhat := Fintype.ofFinite Xhat
  let _ : Fintype U := Fintype.ofFinite U
  have hcls : Measurable cls := fun A _ ↦ (A.preimage cls).toFinite.measurableSet
  have hR_pos : 0 < R := by
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hR
    exact not_lt_bot hR
  set H : ℝ := (bitEntropyRV (cls ∘ Prod.snd) pSX.toMeasure).toReal
  have hH_ne_top : bitEntropyRV (cls ∘ Prod.snd) pSX.toMeasure ≠ ⊤ := bitEntropyRV_ne_top _ _
  have hH_eq : bitEntropyRV (cls ∘ Prod.snd) pSX.toMeasure = ENNReal.ofReal H :=
    (ENNReal.ofReal_toReal hH_ne_top).symm
  rw [ctcRD_eq_labelRD_add_entropy pSX.toMeasure d S_sub hcls D, hH_eq] at hR
  have hlab_ne_top : labelRD pSX.toMeasure d S_sub cls D ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hR
    exact not_lt_of_ge le_top hR
  set R_G : ℝ := (labelRD pSX.toMeasure d S_sub cls D).toReal
  have hRG_nn : 0 ≤ R_G := ENNReal.toReal_nonneg
  have hRG_eq : labelRD pSX.toMeasure d S_sub cls D = ENNReal.ofReal R_G :=
    (ENNReal.ofReal_toReal hlab_ne_top).symm
  have hRG_H_lt : R_G + H < R := by
    rw [hRG_eq, ← ENNReal.ofReal_add hRG_nn ENNReal.toReal_nonneg] at hR
    exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mp hR
  let R₁ : ℝ := (R_G + (R - H)) / 2
  have hR₁_gt : labelRD pSX.toMeasure d S_sub cls D < ENNReal.ofReal R₁ := by
    rw [hRG_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [R₁]; linarith)).mpr (by dsimp [R₁]; linarith)
  have hR_gt : R₁ + H < R := by dsimp [R₁]; linarith
  obtain ⟨c₁, g, hach₁, hsep₁⟩ := labelBased_direct_coding pSX d S_sub cls D hd R₁ hR₁_gt
  have hrate₁ : Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦
        ((c₁.encodePair (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) ≤ (n : ℝ) * R₁)
      atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hach₁.2 1 one_pos) tendsto_const_nhds
      (Eventually.of_forall fun n ↦ piProb_mono pSX n fun z h ↦ h.1)
      (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
  obtain ⟨c₂, ψ, hrate₂, hspec₂⟩ :=
    exists_assembled_vlc_of_labelBasedCode pSX cls c₁ hrate₁
  refine ⟨c₂, ⟨ψ, g, fun xs ↦ (hspec₂ xs).1, fun xs u ↦ ?_⟩, ⟨hR_pos.le, fun ε hε ↦ ?_⟩⟩
  · rw [(hspec₂ xs).2]
    exact hsep₁ xs (xs.map cls) (by simp) u
  · have hdist_lim : Tendsto (fun n : ℕ ↦
        piProb pSX n fun z ↦ ∀ l : Λ, MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
          (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
          (c₂.decode (c₂.encode (List.ofFn fun i ↦ (z i).2))))
        atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hach₁.2 ε hε) tendsto_const_nhds
        (Eventually.of_forall fun n ↦ piProb_mono pSX n fun z hz ↦ ?_)
        (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
      have hmap : (List.ofFn fun i ↦ (z i).2).map cls = List.ofFn fun i ↦ cls (z i).2 := by
        rw [List.map_ofFn]; rfl
      rw [(hspec₂ (List.ofFn fun i ↦ (z i).2)).2, hmap]
      exact hz.2
    exact tendsto_piProb_and pSX _ _ (hrate₂ R hR_gt) hdist_lim

/-- Combining per-class variable-length codes and lossless label compression
(`\label{u:results.combination}`, `\eqref{e:results.combination.rate}`,
`\eqref{e:results.combination.distortion}`): if each active class code `c_in u` achieves
`(R_u u, δ(·, u))` for `(S, X) ~ condLabelPMF pSX cls u`, then any rate
`R > H(c(X)) + ∑_{u ∈ Ubar} Pr[c(X) = u] * R_u u` and distortion levels
`D l ≥ ∑_{u ∈ Ubar} Pr[c(X) = u | S ∈ S_l] * δ(l, u)` (for `l ∈ activeCriteria pSX.toMeasure S_sub`)
are achieved by a CTC code built from `{c_in u}` and a lossless label code. -/
theorem ctc_of_perClass_codes [Fintype S] [Fintype X] [Nonempty Xhat]
    [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) (D : Λ → ℝ)
    (δ : Λ → U → ℝ) (R_u : U → ℝ) (c_in : U → VariableLengthCode X Xhat)
    (hdist : ∀ l ∈ activeCriteria pSX.toMeasure S_sub,
      (∑ u ∈ activeLabels pSX.toMeasure cls,
        (jointSubsourceLabelProb pSX.toMeasure S_sub cls l u /
          subsourceProb pSX.toMeasure (S_sub l)) * δ l u) ≤ D l)
    (hc_ach : ∀ u ∈ activeLabels pSX.toMeasure cls,
      AchievesVLC (condLabelPMF pSX cls u) d S_sub (R_u u) (fun l ↦ δ l u) (c_in u))
    (R : ℝ)
    (hR : (bitEntropyRV (cls ∘ Prod.snd) pSX.toMeasure).toReal +
      ∑ u ∈ activeLabels pSX.toMeasure cls, labelProb pSX.toMeasure cls u * R_u u < R) :
    ∃ c : VariableLengthCode X Xhat,
      IsCTCCode cls c ∧ AchievesVLC pSX d S_sub R D c := by
  classical
  set H : ℝ := (bitEntropyRV (cls ∘ Prod.snd) pSX.toMeasure).toReal
  have halloc : ∀ l : Λ, ∑ u ∈ activeLabels pSX.toMeasure cls,
      jointSubsourceLabelProb pSX.toMeasure S_sub cls l u * δ l u ≤
        subsourceProb pSX.toMeasure (S_sub l) * D l := by
    intro l
    by_cases hl : l ∈ activeCriteria pSX.toMeasure S_sub
    · have hp_pos : 0 < subsourceProb pSX.toMeasure (S_sub l) :=
        (mem_activeCriteria_iff _ _ _).mp hl
      have hmul := mul_le_mul_of_nonneg_left (hdist l hl) hp_pos.le
      rw [Finset.mul_sum] at hmul
      refine le_trans ?_ hmul
      refine le_of_eq (Finset.sum_congr rfl fun u _ ↦ ?_)
      field_simp [hp_pos.ne']
    · have hp0 : subsourceProb pSX.toMeasure (S_sub l) = 0 :=
        le_antisymm (not_lt.mp (by simpa [mem_activeCriteria_iff] using hl))
          (subsourceProb_nonneg pSX.toMeasure (S_sub l))
      have hall0 := (subsourceProb_toMeasure_eq_zero_iff pSX (S_sub l)).mp hp0
      rw [hp0, zero_mul]
      refine le_of_eq (Finset.sum_eq_zero fun u _ ↦ ?_)
      have hj0 : jointSubsourceLabelProb pSX.toMeasure S_sub cls l u = 0 := by
        rw [jointSubsourceLabelProb_toMeasure]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        by_cases hc : cls p.2 = u
        · by_cases hs : p.1 ∈ S_sub l
          · simp [hc, hs, hall0 p.1 hs p.2]
          · simp [hc, hs]
        · simp [hc]
      rw [hj0, zero_mul]
  let R_sum : ℝ := ∑ u ∈ activeLabels pSX.toMeasure cls, labelProb pSX.toMeasure cls u * R_u u
  let R₁ : ℝ := (R_sum + (R - H)) / 2
  have hR₁_gt : R_sum < R₁ := by dsimp [R₁]; linarith
  have hR_gt : R₁ + H < R := by dsimp [R₁]; linarith
  have hsum_nn : 0 ≤ R_sum :=
    Finset.sum_nonneg fun u hu ↦ mul_nonneg (labelProb_nonneg pSX.toMeasure cls u) (hc_ach u hu).1
  have hR_nn : 0 ≤ R := by
    have hH_nn : 0 ≤ H := ENNReal.toReal_nonneg
    linarith
  obtain ⟨c₁, g, hach₁, hsep₁⟩ :=
    labelBased_of_perClass_codes pSX d S_sub cls D δ R_u c_in halloc hc_ach R₁ hR₁_gt
  have hrate₁ : Tendsto (fun n : ℕ ↦
      piProb pSX n fun z ↦
        ((c₁.encodePair (List.ofFn fun i ↦ (z i).2)
          (List.ofFn fun i ↦ cls (z i).2)).length : ℝ) ≤ (n : ℝ) * R₁)
      atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hach₁.2 1 one_pos) tendsto_const_nhds
      (Eventually.of_forall fun n ↦ piProb_mono pSX n fun z h ↦ h.1)
      (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
  obtain ⟨c₂, ψ, hrate₂, hspec₂⟩ :=
    exists_assembled_vlc_of_labelBasedCode pSX cls c₁ hrate₁
  refine ⟨c₂, ⟨ψ, g, fun xs ↦ (hspec₂ xs).1, fun xs u ↦ ?_⟩, ⟨hR_nn, fun ε hε ↦ ?_⟩⟩
  · rw [(hspec₂ xs).2]
    exact hsep₁ xs (xs.map cls) (by simp) u
  · have hdist_lim : Tendsto (fun n : ℕ ↦
        piProb pSX n fun z ↦ ∀ l : Λ, MeetsFidelityCriterion (d l) (S_sub l) (D l + ε)
          (List.ofFn fun i ↦ (z i).1) (List.ofFn fun i ↦ (z i).2)
          (c₂.decode (c₂.encode (List.ofFn fun i ↦ (z i).2))))
        atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hach₁.2 ε hε) tendsto_const_nhds
        (Eventually.of_forall fun n ↦ piProb_mono pSX n fun z hz ↦ ?_)
        (Eventually.of_forall fun n ↦ piProb_le_one pSX n _)
      have hmap : (List.ofFn fun i ↦ (z i).2).map cls = List.ofFn fun i ↦ cls (z i).2 := by
        rw [List.map_ofFn]; rfl
      rw [(hspec₂ (List.ofFn fun i ↦ (z i).2)).2, hmap]
      exact hz.2
    exact tendsto_piProb_and pSX _ _ (hrate₂ R hR_gt) hdist_lim

/-- Optimality of the variable-length label-compression CTC architecture
(`\label{u:results.combination}`, `\eqref{e:results.combination.rate}`,
`\eqref{e:results.combination.distortion}`): minimizing
$H(c(X)) + \sum_{u \in \bar{\mathcal{U}}} \Pr[c(X) = u] R_u^*(\delta(\cdot, u))$
over all non-negative distortion allocations $\delta$ satisfying
$\sum_{u \in \bar{\mathcal{U}}} \Pr[c(X) = u \mid S \in \mathcal{S}_\lambda] \delta(\lambda, u)
\le D(\lambda)$ for every $\lambda \in \bar{\Lambda}$ yields $R^{\mathrm{C}}(D)$. -/
theorem ctcRD_eq_sInf_combination [Fintype S] [Fintype X] [Fintype U] [Fintype Λ]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Xhat]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    (pSX : PMF (S × X)) (d : Λ → X → Xhat → ℝ) (S_sub : Λ → Set S) (cls : X → U) (D : Λ → ℝ)
    (hd : ∀ l x xhat, 0 ≤ d l x xhat) :
    ctcRD pSX.toMeasure d S_sub cls D =
      sInf {r : ℝ≥0∞ | ∃ δ : Λ → U → ℝ,
        (∀ l u, 0 ≤ δ l u) ∧
        (∀ l ∈ activeCriteria pSX.toMeasure S_sub,
          (∑ u ∈ activeLabels pSX.toMeasure cls,
            (jointSubsourceLabelProb pSX.toMeasure S_sub cls l u /
              subsourceProb pSX.toMeasure (S_sub l)) * δ l u) ≤ D l) ∧
        r = bitEntropyRV (cls ∘ Prod.snd) pSX.toMeasure +
          ∑ u ∈ activeLabels pSX.toMeasure cls,
            ENNReal.ofReal (labelProb pSX.toMeasure cls u) *
              optRD (condLabelPMF pSX cls u).toMeasure d S_sub (fun l ↦ δ l u)} := by
  classical
  have hcls : Measurable cls := fun A _ ↦ (A.preimage cls).toFinite.measurableSet
  have hcond_eq : ∀ u ∈ activeLabels pSX.toMeasure cls, (condLabelPMF pSX cls u).toMeasure =
      condLabelMeasure pSX.toMeasure cls u := fun u hu ↦
    condLabelPMF_toMeasure_eq_condLabelMeasure pSX cls ((mem_activeLabels_iff _ _ _).mp hu)
  have halloc_iff : ∀ δ : Λ → U → ℝ,
      IsDistortionAllocation pSX.toMeasure S_sub cls D δ ↔
        (∀ l u, 0 ≤ δ l u) ∧
        ∀ l ∈ activeCriteria pSX.toMeasure S_sub,
          (∑ u ∈ activeLabels pSX.toMeasure cls,
            (jointSubsourceLabelProb pSX.toMeasure S_sub cls l u /
              subsourceProb pSX.toMeasure (S_sub l)) * δ l u) ≤ D l := by
    intro δ
    rw [isDistortionAllocation_iff]
    refine and_congr_right fun _ ↦ ⟨fun h l hl ↦ ?_, fun h l ↦ ?_⟩
    · have hp_pos : 0 < subsourceProb pSX.toMeasure (S_sub l) :=
        (mem_activeCriteria_iff _ _ _).mp hl
      have hdiv := div_le_div_of_nonneg_right (h l) hp_pos.le
      rw [mul_div_cancel_left₀ _ hp_pos.ne', Finset.sum_div] at hdiv
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ ↦ ?_)) hdiv
      ring
    · by_cases hl : l ∈ activeCriteria pSX.toMeasure S_sub
      · have hp_pos : 0 < subsourceProb pSX.toMeasure (S_sub l) :=
          (mem_activeCriteria_iff _ _ _).mp hl
        have hmul := mul_le_mul_of_nonneg_left (h l hl) hp_pos.le
        rw [Finset.mul_sum] at hmul
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ ↦ ?_)) hmul
        field_simp [hp_pos.ne']
      · have hp0 : subsourceProb pSX.toMeasure (S_sub l) = 0 :=
          le_antisymm (not_lt.mp (by simpa [mem_activeCriteria_iff] using hl))
            (subsourceProb_nonneg pSX.toMeasure (S_sub l))
        have hall0 := (subsourceProb_toMeasure_eq_zero_iff pSX (S_sub l)).mp hp0
        rw [hp0, zero_mul]
        refine le_of_eq (Finset.sum_eq_zero fun u _ ↦ ?_)
        have hj0 : jointSubsourceLabelProb pSX.toMeasure S_sub cls l u = 0 := by
          rw [jointSubsourceLabelProb_toMeasure]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          by_cases hc : cls p.2 = u
          · by_cases hs : p.1 ∈ S_sub l
            · simp [hc, hs, hall0 p.1 hs p.2]
            · simp [hc, hs]
          · simp [hc]
        rw [hj0, zero_mul]
  rw [ctcRD_eq_labelRD_add_entropy pSX.toMeasure d S_sub hcls D,
    labelRD_eq_sInf_allocation pSX.toMeasure d S_sub hcls D hd, add_comm]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨δ, hnn, hdist, rfl⟩
    have hsum_eq :
        (∑ u ∈ activeLabels pSX.toMeasure cls,
          ENNReal.ofReal (labelProb pSX.toMeasure cls u) *
            optRD (condLabelPMF pSX cls u).toMeasure d S_sub (fun l ↦ δ l u)) =
        ∑ u ∈ activeLabels pSX.toMeasure cls,
          ENNReal.ofReal (labelProb pSX.toMeasure cls u) *
            optRD (condLabelMeasure pSX.toMeasure cls u) d S_sub (fun l ↦ δ l u) :=
      Finset.sum_congr rfl fun u hu ↦ by rw [hcond_eq u hu]
    rw [hsum_eq]
    exact add_le_add le_rfl (sInf_le ⟨δ, (halloc_iff δ).mpr ⟨hnn, hdist⟩, rfl⟩)
  · rw [← tsub_le_iff_left]
    refine le_sInf ?_
    rintro _ ⟨δ, halloc, rfl⟩
    rw [tsub_le_iff_left]
    obtain ⟨hnn, hdist⟩ := (halloc_iff δ).mp halloc
    have hsum_eq :
        (∑ u ∈ activeLabels pSX.toMeasure cls,
          ENNReal.ofReal (labelProb pSX.toMeasure cls u) *
            optRD (condLabelMeasure pSX.toMeasure cls u) d S_sub (fun l ↦ δ l u)) =
        ∑ u ∈ activeLabels pSX.toMeasure cls,
          ENNReal.ofReal (labelProb pSX.toMeasure cls u) *
            optRD (condLabelPMF pSX cls u).toMeasure d S_sub (fun l ↦ δ l u) :=
      Finset.sum_congr rfl fun u hu ↦ by rw [hcond_eq u hu]
    rw [hsum_eq]
    exact sInf_le ⟨δ, hnn, hdist, rfl⟩

/-- Joint non-vacuity witness for Theorems 1, 2, and 3 on a 4-symbol, 2-subsource Hamming
composite source (`\label{exp:results.case.hamming}` at $D = (1/2, 1/2)$ and $R = 3$):
verifies that the direct-coding hypotheses of `general_direct_coding`, `ctc_direct_coding`,
and `labelBased_direct_coding` are jointly satisfied and yield achievable general, CTC, and
label-based codes whose rates satisfy the matching converse bounds. -/
theorem nonvacuity_theorems_1_2_3 :
    let p : PMF (Fin 4 × Fin 4) := PMF.ofFintype (fun q ↦ if q.1 = q.2 then (1 / 4 : ℝ≥0∞) else 0)
      (by
        rw [Fintype.sum_prod_type]
        have h : ∀ s : Fin 4,
            (∑ x : Fin 4, if s = x then (1 / 4 : ℝ≥0∞) else 0) = (1 / 4 : ℝ≥0∞) := fun s ↦ by
          simp
        simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simpa [one_div] using ENNReal.mul_inv_cancel (a := (4 : ℝ≥0∞)) (by norm_num) (by norm_num))
    let d : Fin 2 → Fin 4 → Fin 4 → ℝ := fun _ x y ↦ if x = y then 0 else 1
    let S_sub : Fin 2 → Set (Fin 4) := fun l ↦ if l = 0 then {0, 1} else {2, 3}
    let cls : Fin 4 → Fin 2 := fun x ↦ if x.1 < 2 then 0 else 1
    let D : Fin 2 → ℝ := fun _ ↦ 1 / 2
    (∃ c : VariableLengthCode (Fin 4) (Fin 4),
      AchievesVLC p d S_sub 3 D c ∧ optRD p.toMeasure d S_sub D ≤ ENNReal.ofReal 3) ∧
    (∃ c : VariableLengthCode (Fin 4) (Fin 4),
      IsCTCCode cls c ∧ AchievesVLC p d S_sub 3 D c ∧
      ctcRD p.toMeasure d S_sub cls D ≤ ENNReal.ofReal 3) ∧
    (∃ c : LabelBasedCode (Fin 4) (Fin 4) (Fin 2),
      AchievesLabelCode p d S_sub cls 3 D c ∧
      labelRD p.toMeasure d S_sub cls D ≤ ENNReal.ofReal 3) := by
  intro p d S_sub cls D
  have hd : ∀ l x y, 0 ≤ d l x y := fun _ x y ↦ by dsimp [d]; split_ifs <;> norm_num
  have hW_feas : IsFeasibleChannel p d S_sub D (fun x : Fin 4 ↦ PMF.pure x) := by
    rw [isFeasibleChannel_iff_active]
    intro l _
    have hzero : (∑ s : Fin 4, ∑ x : Fin 4, ∑ y : Fin 4,
        (S_sub l).indicator (fun _ ↦
          (p (s, x)).toReal * (PMF.pure x y).toReal * d l x y) s) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun x _ ↦
        Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hs : s ∈ S_sub l
      · by_cases hxy : x = y
        · simp [hs, hxy, d]
        · simp [hs, PMF.pure_apply_of_ne x y (Ne.symm hxy)]
      · simp [hs]
    rw [hzero]
    exact mul_nonneg (subsourceProb_nonneg p.toMeasure (S_sub l)) (by dsimp [D]; norm_num)
  have hctc_le : ctcRD p.toMeasure d S_sub cls D ≤ ENNReal.ofReal 2 := by
    rw [ctcRD_toMeasure_eq_sInf_channel]
    have hmem : bitMutualInfoRV (fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.2.1)
        (fun t : Fin 4 × Fin 4 × Fin 4 ↦ (t.2.2, cls t.2.1))
        (sideInfoJointPMF p (fun x ↦ PMF.pure x)).toMeasure ∈
        {r : ℝ≥0∞ | ∃ W : DiscreteChannel (Fin 4) (Fin 4),
          IsFeasibleChannel p d S_sub D W ∧
          r = bitMutualInfoRV (fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.2.1)
            (fun t : Fin 4 × Fin 4 × Fin 4 ↦ (t.2.2, cls t.2.1))
            (sideInfoJointPMF p W).toMeasure} :=
      ⟨fun x ↦ PMF.pure x, hW_feas, rfl⟩
    refine (sInf_le hmem).trans ?_
    have hleH := le_self_add.trans_eq (bitMutualInfoRV_add_bitCondEntropyRV_eq
      (Z_rv := fun t : Fin 4 × Fin 4 × Fin 4 ↦ t.2.1)
      (Y_rv := fun t : Fin 4 × Fin 4 × Fin 4 ↦ (t.2.2, cls t.2.1))
      (P := (sideInfoJointPMF p (fun x ↦ PMF.pure x)).toMeasure)
      (measurable_fst.comp measurable_snd)
      ((measurable_snd.comp measurable_snd).prodMk
        ((measurable_of_countable cls).comp (measurable_fst.comp measurable_snd))))
    refine hleH.trans ((bitEntropyRV_le_logb_card _ _).trans ?_)
    have hlog : Real.logb 2 (Fintype.card (Fin 4) : ℝ) = 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [Fintype.card_fin, Nat.cast_ofNat, h4, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    rw [hlog]
  have hcls : Measurable cls := fun A _ ↦ (A.preimage cls).toFinite.measurableSet
  have hctc_lt : ctcRD p.toMeasure d S_sub cls D < ENNReal.ofReal 3 :=
    hctc_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  have hopt_lt : optRD p.toMeasure d S_sub D < ENNReal.ofReal 3 :=
    (optRD_le_ctcRD p.toMeasure d S_sub hcls D).trans_lt hctc_lt
  have hlab_lt : labelRD p.toMeasure d S_sub cls D < ENNReal.ofReal 3 :=
    (labelRD_le_optRD p.toMeasure d S_sub hcls D).trans_lt hopt_lt
  obtain ⟨c₁, hach₁, _⟩ := general_direct_coding p d S_sub D 3 hopt_lt
  obtain ⟨c₂, hctc₂, hach₂⟩ := ctc_direct_coding p d S_sub cls D hd 3 hctc_lt
  obtain ⟨c₃, _, hach₃, _⟩ := labelBased_direct_coding p d S_sub cls D hd 3 hlab_lt
  exact ⟨⟨c₁, hach₁, general_converse_coding p d S_sub D 3 c₁ hach₁⟩,
    ⟨c₂, hctc₂, hach₂, ctc_converse_coding_of_isCTCCode p d S_sub cls D 3 c₂ hctc₂ hach₂⟩,
    ⟨c₃, hach₃, labelBased_converse_coding p d S_sub cls D 3 c₃ hach₃⟩⟩

end Theorems2And3

end Papers.arxiv_2405_11818

end

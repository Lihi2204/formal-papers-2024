module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janani Sundaresan, "Optimal Communication
   Complexity of Chained Index", arXiv:2404.07026, https://arxiv.org/abs/2404.07026. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2404_07026.BiasedIndexAlt
public import Papers.arxiv_2404_07026.Model
public import Papers.arxiv_2404_07026.Prelims
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Biased Index and Biased Augmented Index Entropy Lower Bounds (Section 3.2 & Section 3.3)

This module completes the information-theoretic core for `biased-index(θ)` and
`biased-aug-index(θ)`, proving **Claim 3.13** (`clm:bias-aug-ind`, `augchain.tex:49-53`) and
**Lemma 3.6** (`lem:bias-ind`, `lb.tex:154-159`) for every even `n ≥ 2` and every real
`θ ∈ [-1/2, 1/2]` via a two-integer convex mixture of `D'_{b₀}` and `D'_{b₁}` coupled with an
elementary zero-calculus binary-entropy Jensen gap bound.

## Main results

* `Papers.arxiv_2404_07026.biasedIndexAltDist_aug_lower_bound`: integer-`b` augmented-index
  entropy lower bound on `D'_b`.
* `Papers.arxiv_2404_07026.biasedAugIndex_entropy_lower_bound`: **Claim 3.13**
  (`clm:bias-aug-ind`).
* `Papers.arxiv_2404_07026.biasedIndex_entropy_lower_bound`: **Lemma 3.6** (`lem:bias-ind`).
-/

public section

namespace Papers.arxiv_2404_07026

open Cslib.Probability.PMF
open scoped ENNReal unitInterval

/-- Conditional entropy is invariant under applying a map to the conditioning variable that is
injective on the support of the conditioning marginal. -/
private theorem condEntropy_map_fst_of_injOn {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) {f : α → γ} (hf : Set.InjOn f (joint.map Prod.fst).support) :
    conditionalEntropy (joint.map fun x => (f x.1, x.2)) = conditionalEntropy joint := by
  have hpair : Set.InjOn (fun x : α × β => (f x.1, x.2)) joint.support := by
    intro a ha b hb heq
    have ha1 : a.1 ∈ (joint.map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨a, ha, rfl⟩
    have hb1 : b.1 ∈ (joint.map Prod.fst).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨b, hb, rfl⟩
    exact Prod.ext (hf ha1 hb1 (Prod.mk.inj heq).1) (Prod.mk.inj heq).2
  simp only [conditionalEntropy]
  have hfst : (joint.map fun x => (f x.1, x.2)).map Prod.fst = (joint.map Prod.fst).map f := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [entropy_map_of_injOn _ hpair, hfst, entropy_map_of_injOn _ hf]

/-- Conditional entropy is invariant under applying a map to the target variable that is injective
on the support of the target marginal. -/
private theorem condEntropy_map_snd_of_injOn {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β)) {g : β → γ} (hg : Set.InjOn g (joint.map Prod.snd).support) :
    conditionalEntropy (joint.map fun x => (x.1, g x.2)) = conditionalEntropy joint := by
  have hpair : Set.InjOn (fun x : α × β => (x.1, g x.2)) joint.support := by
    intro a ha b hb heq
    have ha2 : a.2 ∈ (joint.map Prod.snd).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨a, ha, rfl⟩
    have hb2 : b.2 ∈ (joint.map Prod.snd).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨b, hb, rfl⟩
    exact Prod.ext (Prod.mk.inj heq).1 (hg ha2 hb2 (Prod.mk.inj heq).2)
  simp only [conditionalEntropy]
  have hfst : (joint.map fun x => (x.1, g x.2)).map Prod.fst = joint.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [entropy_map_of_injOn _ hpair, hfst]

/-- Core augmented-index chain-rule identity for a fixed `b`-subset `T` (`augchain.tex:66-73`):
`∑ ρ ∈ T, H(Y(ρ) | msg Y, Y(< ρ), T = T) = H(Y | msg Y, T = T)`. -/
private theorem sum_condEntropy_aug_fixed_T {n b : ℕ} {β : Type*} [Finite β]
    (T : Finset (Fin n)) (hT : T.card = b) (hn : 2 ≤ n) (hb_lo : n / 2 ≤ b)
    (msg : (Fin n → Bool) → β) :
    let qY : PMF (Fin n → Bool) :=
      (biasedIndexAltCond n T (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega))).map Prod.fst
    ∑ ρ ∈ T, conditionalEntropy (qY.map fun Y => ((msg Y, stringPrefix Y ρ), Y ρ)) =
      conditionalEntropy (qY.map fun Y => (msg Y, Y)) := by
  intro qY
  let e : Fin b ≃o T := T.orderIsoOfFin hT
  have hsupp : ∀ Y ∈ qY.support, bitSupport Y ⊆ T := by
    intro Y hY
    obtain ⟨⟨Y', ρ⟩, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hY
    rw [PMF.mem_support_iff, biasedIndexAltCond_apply] at hp
    by_contra hsub
    simp [hsub] at hp
  -- Reindex `∑ ρ ∈ T` via `e : Fin b ≃o T`.
  have hreindex :
      ∑ ρ ∈ T, conditionalEntropy (qY.map fun Y => ((msg Y, stringPrefix Y ρ), Y ρ)) =
      ∑ i : Fin b,
        conditionalEntropy (qY.map fun Y => ((msg Y, stringPrefix Y (e i).1), Y (e i).1)) := by
    rw [← Finset.sum_coe_sort T]
    exact (Equiv.sum_comp e.toEquiv
      (fun ρ : T => conditionalEntropy (qY.map fun Y => ((msg Y, stringPrefix Y ρ.1), Y ρ.1)))).symm
  rw [hreindex]
  -- `stringPrefix Y (e i).1` and `tuplePrefix (Y ∘ e) i` determine each other on `qY.support`.
  let restrictT (Y : Fin n → Bool) : Fin b → Bool := fun j => Y (e j).1
  have hterm (i : Fin b) :
      conditionalEntropy (qY.map fun Y => ((msg Y, stringPrefix Y (e i).1), Y (e i).1)) =
      conditionalEntropy
        (qY.map fun Y => ((msg Y, tuplePrefix (restrictT Y) i), restrictT Y i)) := by
    let dropOutside (mpre : β × (Fin (e i).1.1 → Bool)) : β × (Fin i.1 → Bool) :=
      (mpre.1, fun j => mpre.2 ⟨(e ⟨j.1, j.2.trans i.2⟩).1.1, by
        have hlt : (⟨j.1, j.2.trans i.2⟩ : Fin b) < i := j.2
        exact e.strictMono hlt⟩)
    have hcomp :
        (qY.map fun Y => ((msg Y, stringPrefix Y (e i).1), Y (e i).1)).map
          (fun t => (dropOutside t.1, t.2)) =
        qY.map fun Y => ((msg Y, tuplePrefix (restrictT Y) i), restrictT Y i) := by
      rw [PMF.map_comp]
      congr 1; funext Y
      refine Prod.ext (Prod.ext rfl (funext fun j => ?_)) rfl
      simp only [dropOutside, Function.comp_def, stringPrefix_apply, tuplePrefix_apply, restrictT]
    have hinj : Set.InjOn dropOutside
        ((qY.map fun Y => ((msg Y, stringPrefix Y (e i).1), Y (e i).1)).map Prod.fst).support := by
      intro a ha b' hb' heq
      obtain ⟨t₁, ht₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
      obtain ⟨t₂, ht₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hb'
      obtain ⟨Y₁, hY₁, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht₁
      obtain ⟨Y₂, hY₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht₂
      have hm_eq : msg Y₁ = msg Y₂ := (Prod.mk.inj heq).1
      have hpre_eq := (Prod.mk.inj heq).2
      refine Prod.ext hm_eq (funext fun u => ?_)
      let idx : Fin n := ⟨u.1, u.2.trans (e i).1.2⟩
      by_cases hmem : idx ∈ T
      · let r : Fin b := e.symm ⟨idx, hmem⟩
        have hr_lt : r < i := by
          have : e r < e i := by
            change (e (e.symm ⟨idx, hmem⟩)).1 < (e i).1
            rw [e.apply_symm_apply]
            exact u.2
          exact e.strictMono.lt_iff_lt.mp this
        have hval := congrFun hpre_eq ⟨r.1, hr_lt⟩
        have her : (e ⟨r.1, Nat.lt_trans hr_lt i.2⟩).1 = idx := by
          have : (⟨r.1, Nat.lt_trans hr_lt i.2⟩ : Fin b) = r := by ext; rfl
          rw [this]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨idx, hmem⟩)
        simpa [dropOutside, stringPrefix_apply, her, idx] using hval
      · have h1 : Y₁ idx = false := by
          by_contra hne
          have ht : Y₁ idx = true := Bool.eq_true_of_not_eq_false hne
          exact hmem (hsupp Y₁ hY₁ (mem_bitSupport_iff.mpr ht))
        have h2 : Y₂ idx = false := by
          by_contra hne
          have ht : Y₂ idx = true := Bool.eq_true_of_not_eq_false hne
          exact hmem (hsupp Y₂ hY₂ (mem_bitSupport_iff.mpr ht))
        simpa [stringPrefix_apply, idx] using h1.trans h2.symm
    rw [← hcomp, condEntropy_map_fst_of_injOn _ hinj]
  simp_rw [hterm]
  have hchain := condEntropy_chain_rule (qY.map fun Y => (msg Y, restrictT Y))
  have hsum_eq :
      ∑ i : Fin b, conditionalEntropy
        (qY.map fun Y => ((msg Y, tuplePrefix (restrictT Y) i), restrictT Y i)) =
      conditionalEntropy (qY.map fun Y => (msg Y, restrictT Y)) := by
    rw [hchain]
    refine Finset.sum_congr rfl fun i _ => ?_
    symm; rw [PMF.map_comp]; rfl
  rw [hsum_eq]
  have hres_inj : Set.InjOn restrictT ((qY.map fun Y => (msg Y, Y)).map Prod.snd).support := by
    intro Y₁ hY₁ Y₂ hY₂ heq
    have hY₁' : Y₁ ∈ qY.support := by
      simpa [PMF.map_comp, Function.comp_def, show (fun x : Fin n → Bool => x) = id from rfl,
        PMF.map_id] using hY₁
    have hY₂' : Y₂ ∈ qY.support := by
      simpa [PMF.map_comp, Function.comp_def, show (fun x : Fin n → Bool => x) = id from rfl,
        PMF.map_id] using hY₂
    funext idx
    by_cases hmem : idx ∈ T
    · have hval := congrFun heq (e.symm ⟨idx, hmem⟩)
      have her : (e (e.symm ⟨idx, hmem⟩)).1 = idx :=
        congrArg Subtype.val (e.apply_symm_apply ⟨idx, hmem⟩)
      simpa [restrictT, her] using hval
    · have h1 : Y₁ idx = false := by
        by_contra hne
        exact hmem (hsupp Y₁ hY₁' (mem_bitSupport_iff.mpr (Bool.eq_true_of_not_eq_false hne)))
      have h2 : Y₂ idx = false := by
        by_contra hne
        exact hmem (hsupp Y₂ hY₂' (mem_bitSupport_iff.mpr (Bool.eq_true_of_not_eq_false hne)))
      exact h1.trans h2.symm
  have hmap_res : (qY.map fun Y => (msg Y, Y)).map (fun t => (t.1, restrictT t.2)) =
      qY.map fun Y => (msg Y, restrictT Y) := by
    rw [PMF.map_comp]; rfl
  rw [← hmap_res, condEntropy_map_snd_of_injOn _ hres_inj]

/-- Conditional entropy of a product-indexed mixture expands as the expected conditional entropy
across outer values. -/
private theorem condEntropy_bind_pair_eq {α γ δ : Type*} [Fintype α] [Finite γ] [Finite δ]
    (p : PMF α) (ker : α → PMF (γ × δ)) :
    conditionalEntropy (p.bind fun a => (ker a).map fun pair => ((a, pair.1), pair.2)) =
      ∑ a : α, (p a).toReal * conditionalEntropy (ker a) := by
  let toSig : α × γ → Σ _ : α, γ := fun x => ⟨x.1, x.2⟩
  have hinj : Function.Injective toSig := fun a b' h => by
    cases a; cases b'
    simp only [toSig, Sigma.mk.inj_iff, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  rw [← condEntropy_map_fst_of_injective _ hinj]
  simpa only [PMF.map_bind, PMF.map_comp, Function.comp_def, toSig] using
    conditionalEntropy_bind_sigma p ker

/-- Integer-`b` augmented-index entropy lower bound (`augchain.tex:57-79` + `lb.tex:355-365`):
for any integer `b` with `n / 2 ≤ b ≤ n` and any deterministic message `msg : (Fin n → Bool) → β`,
`H_{D'_b}(W | M, ρ, Y(< ρ), T) ≥ (log₂ C(b, n / 2) - H_{D'_b}(M)) / b`. -/
theorem biasedIndexAltDist_aug_lower_bound {n b : ℕ} {β : Type*} [Finite β]
    (hn : 2 ≤ n) (heven : Even n) (hb_lo : n / 2 ≤ b) (hb_hi : b ≤ n)
    (msg : (Fin n → Bool) → β) :
    (Real.logb 2 (b.choose (n / 2)) -
        entropy ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => msg x.2.1)) / (b : ℝ) ≤
      conditionalEntropy ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x =>
        ((x.1, (msg x.2.1, augReveal x.2.1 x.2.2)), x.2.1 x.2.2)) := by
  classical
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  let pT : PMF (Finset (Fin n)) :=
    uniformOfFinset ((Finset.univ : Finset (Fin n)).powersetCard b)
      (powersetCard_univ_nonempty hb_hi)
  -- Express `H(W | T, M, ρ, Y(< ρ))` as an average over `T ~ pT` of `H(Y | M, T = T) / b`.
  have hchain_avg :
      conditionalEntropy ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x =>
          ((x.1, (msg x.2.1, augReveal x.2.1 x.2.2)), x.2.1 x.2.2)) =
        (1 / (b : ℝ)) * conditionalEntropy ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x =>
          ((x.1, msg x.2.1), x.2.1)) := by
    let kerW (T : Finset (Fin n)) : PMF ((β × AugRev n) × Bool) :=
      (if hT : T.card = b then
        biasedIndexAltCond n T (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega))
      else PMF.pure (fun _ => false, ⟨0, by omega⟩)).map fun p =>
        ((msg p.1, augReveal p.1 p.2), p.1 p.2)
    let kerY (T : Finset (Fin n)) : PMF (β × (Fin n → Bool)) :=
      (if hT : T.card = b then
        biasedIndexAltCond n T (hT.symm ▸ hb_lo) (hT.symm ▸ (by omega))
      else PMF.pure (fun _ => false, ⟨0, by omega⟩)).map fun p => (msg p.1, p.1)
    have hW_eq :
        (biasedIndexAltDist n b hn hb_lo hb_hi).map
          (fun x => ((x.1, (msg x.2.1, augReveal x.2.1 x.2.2)), x.2.1 x.2.2)) =
        pT.bind fun T => (kerW T).map fun pair => ((T, pair.1), pair.2) := by
      rw [biasedIndexAltDist_map]
      congr 1; funext T
      simp only [kerW, PMF.map_comp, Function.comp_def]
    have hY_eq :
        (biasedIndexAltDist n b hn hb_lo hb_hi).map (fun x => ((x.1, msg x.2.1), x.2.1)) =
        pT.bind fun T => (kerY T).map fun pair => ((T, pair.1), pair.2) := by
      rw [biasedIndexAltDist_map]
      congr 1; funext T
      simp only [kerY, PMF.map_comp, Function.comp_def]
    rw [hW_eq, hY_eq, condEntropy_bind_pair_eq pT kerW, condEntropy_bind_pair_eq pT kerY,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : T ∈ (Finset.univ : Finset (Fin n)).powersetCard b
    · have hTc : T.card = b := (Finset.mem_powersetCard.mp hT).2
      rw [← mul_assoc, mul_comm (1 / (b : ℝ)), mul_assoc]
      congr 1
      -- Show `conditionalEntropy (kerW T) = (1 / b) * conditionalEntropy (kerY T)`.
      let qY : PMF (Fin n → Bool) :=
        (biasedIndexAltCond n T (hTc.symm ▸ hb_lo) (hTc.symm ▸ (by omega))).map Prod.fst
      let pRho : PMF (Fin n) := uniformOfFinset T (Finset.card_pos.mp (hTc.symm ▸ (by omega)))
      have hkerW :
          kerW T = (pRho.bind fun ρ =>
            (qY.map fun Y => ((msg Y, stringPrefix Y ρ), Y ρ)).map fun pair =>
              ((⟨ρ, pair.1.2⟩ : AugRev n), pair.1.1, pair.2)).map
            fun t => ((t.2.1, t.1), t.2.2) := by
        -- Use independence of `Y` and `ρ` in `biasedIndexAltCond`.
        have hcond_eq :
            biasedIndexAltCond n T (hTc.symm ▸ hb_lo) (hTc.symm ▸ (by omega)) =
            pRho.bind fun ρ => qY.map fun Y => (Y, ρ) := by
          ext ⟨Y, ρ⟩
          rw [areIndep_iff.mp (biasedIndexAltDist_indep_cond_T T hTc hn hb_lo) Y ρ]
          have hsnd : (biasedIndexAltCond n T (hTc.symm ▸ hb_lo) (hTc.symm ▸ (by omega))).map
              Prod.snd = pRho :=
            biasedIndexAltCond_map_snd T _ _
          rw [hsnd, mul_comm]
          have h1 := bind_map_prodMk_apply pRho (fun _ => qY) (ρ, Y)
          rw [← h1]
          simp only [PMF.bind_apply, PMF.map_apply]
          refine tsum_congr fun ρ' => congrArg _ (tsum_congr fun Y' => ?_)
          by_cases h : (Y, ρ) = (Y', ρ')
          · have h' : (ρ, Y) = (ρ', Y') := Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
            simp [h, h']
          · have h' : ¬((ρ, Y) = (ρ', Y')) := fun h2 =>
              h (Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1)
            simp [h, h']
        simp only [kerW, hTc, ↓reduceDIte, hcond_eq, PMF.map_bind, PMF.map_comp, Function.comp_def,
          augReveal_eq]
      -- Reorder `(msg Y, ⟨ρ, stringPrefix Y ρ⟩)` to `⟨ρ, (msg Y, stringPrefix Y ρ)⟩`.
      let reorder : β × AugRev n → Σ ρ : Fin n, β × (Fin ρ.1 → Bool) :=
        fun t => ⟨t.2.1, (t.1, t.2.2)⟩
      have hreord_inj : Function.Injective reorder := by
        rintro ⟨m₁, ⟨ρ₁, p₁⟩⟩ ⟨m₂, ⟨ρ₂, p₂⟩⟩ h
        simp only [reorder, Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, h2⟩
        have h2' := eq_of_heq h2
        exact Prod.ext (Prod.mk.inj h2').1 (by simp [(Prod.mk.inj h2').2])
      rw [← condEntropy_map_fst_of_injective (kerW T) hreord_inj, hkerW]
      have hsig_eq :
          ((pRho.bind fun ρ =>
              (qY.map fun Y => ((msg Y, stringPrefix Y ρ), Y ρ)).map fun pair =>
                ((⟨ρ, pair.1.2⟩ : AugRev n), pair.1.1, pair.2)).map
              fun t => ((t.2.1, t.1), t.2.2)).map (fun x => (reorder x.1, x.2)) =
          pRho.bind fun ρ =>
            (qY.map fun Y => ((msg Y, stringPrefix Y ρ), Y ρ)).map fun pair =>
              (⟨ρ, pair.1⟩, pair.2) := by
        simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, reorder]
      rw [hsig_eq, conditionalEntropy_bind_sigma pRho
        (fun ρ => qY.map fun Y => ((msg Y, stringPrefix Y ρ), Y ρ))]
      have hsum_T :
          ∑ ρ : Fin n, (pRho ρ).toReal *
              conditionalEntropy (qY.map fun Y => ((msg Y, stringPrefix Y ρ), Y ρ)) =
            (1 / (b : ℝ)) *
              ∑ ρ ∈ T, conditionalEntropy (qY.map fun Y => ((msg Y, stringPrefix Y ρ), Y ρ)) := by
        simp only [pRho, uniformOfFinset_apply, hTc]
        have hite (ρ : Fin n) :
            (if ρ ∈ T then (b : ℝ≥0∞)⁻¹ else 0).toReal *
              conditionalEntropy (qY.map fun Y => ((msg Y, stringPrefix Y ρ), Y ρ)) =
            if ρ ∈ T then
              (1 / (b : ℝ)) *
                conditionalEntropy (qY.map fun Y => ((msg Y, stringPrefix Y ρ), Y ρ))
            else 0 := by
          split_ifs <;> simp [one_div]
        simp_rw [hite, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter, ← Finset.mul_sum]
      rw [hsum_T, sum_condEntropy_aug_fixed_T T hTc hn hb_lo msg]
      have hkerY_eq : kerY T = qY.map fun Y => (msg Y, Y) := by
        simp only [kerY, hTc, ↓reduceDIte, qY, PMF.map_comp, Function.comp_def]
      rw [hkerY_eq]
    · simp [pT, uniformOfFinset_apply, hT]
  -- Chain rule on `(M, Y) | T`: `H(Y | T) = H(M | T) + H(Y | M, T) ≤ H(M) + H(Y | M, T)`.
  have hY_chain :
      conditionalEntropy ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => (x.1, x.2.1)) ≤
        entropy ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => msg x.2.1) +
        conditionalEntropy ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x =>
          ((x.1, msg x.2.1), x.2.1)) := by
    let pTMY := (biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => (x.1, (msg x.2.1, x.2.1))
    have hinj : Function.Injective (fun Y : Fin n → Bool => (msg Y, Y)) :=
      fun _ _ h => (Prod.mk.inj h).2
    have h1 : conditionalEntropy
        ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => (x.1, x.2.1)) =
        conditionalEntropy pTMY := by
      have hm : ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => (x.1, x.2.1)).map
          (fun t => (t.1, (msg t.2, t.2))) = pTMY := by
        simp only [pTMY, PMF.map_comp, Function.comp_def]
      rw [← hm, condEntropy_map_snd_of_injective _ hinj]
    rw [h1, condEntropy_pair_snd pTMY]
    have hMT : conditionalEntropy (pTMY.map fun t => (t.1, t.2.1)) ≤
        entropy ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => msg x.2.1) := by
      refine (condEntropy_le_entropy _).trans_eq ?_
      simp only [pTMY, PMF.map_comp, Function.comp_def]
    have hYMT : pTMY.map (fun t => ((t.1, t.2.1), t.2.2)) =
        (biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => ((x.1, msg x.2.1), x.2.1) := by
      simp only [pTMY, PMF.map_comp, Function.comp_def]
    rw [hYMT]
    linarith
  have hHT := (biasedIndexAltDist_condEntropy_Y_given_T hn heven hb_lo hb_hi).1
  rw [hchain_avg, div_le_iff₀ hb_pos]
  have hmul : (1 / (b : ℝ)) * conditionalEntropy
      ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => ((x.1, msg x.2.1), x.2.1)) * (b : ℝ) =
      conditionalEntropy
      ((biasedIndexAltDist n b hn hb_lo hb_hi).map fun x => ((x.1, msg x.2.1), x.2.1)) := by
    field_simp
  rw [hmul]
  linarith

/-! ### Elementary Jensen gap bound for binary entropy (zero-calculus proof) -/

/-- Pure-algebra Jensen gap for `Real.negMulLog`: for all `a ≥ 0`, `Δ ≥ 0`, `β ∈ [0, 1]`,
`negMulLog (a + β Δ) - ((1 - β) negMulLog a + β negMulLog (a + Δ)) ≤ Δ * negMulLog β`. -/
private theorem negMulLog_jensen_gap {a Δ β : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    Real.negMulLog (a + β * Δ) - ((1 - β) * Real.negMulLog a + β * Real.negMulLog (a + Δ)) ≤
      Δ * Real.negMulLog β := by
  by_cases hΔ0 : Δ = 0
  · subst hΔ0; simp; linarith
  have hΔpos : 0 < Δ := lt_of_le_of_ne hΔ (Ne.symm hΔ0)
  by_cases hβ0' : β = 0
  · subst hβ0'; simp
  have hβpos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ0')
  by_cases hβ1' : β = 1
  · subst hβ1'; simp
  have h1mβ : 0 < 1 - β := sub_pos.mpr (lt_of_le_of_ne hβ1 hβ1')
  by_cases ha0 : a = 0
  · subst ha0
    simp only [zero_add, Real.negMulLog, Real.log_mul hβpos.ne' hΔpos.ne']
    ring_nf
    exact le_rfl
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have haΔ : 0 < a + Δ := by linarith
  have haβΔ : 0 < a + β * Δ := by positivity
  -- Split `LHS - RHS` into two log-ratio terms, each `≤ 0` via `log x ≤ x - 1`.
  have hsplit :
      Real.negMulLog (a + β * Δ) - ((1 - β) * Real.negMulLog a + β * Real.negMulLog (a + Δ)) -
        Δ * Real.negMulLog β =
      (1 - β) * a * Real.log (a / (a + β * Δ)) +
        β * (a * Real.log ((a + Δ) / (a + β * Δ)) +
          Δ * Real.log (β * (a + Δ) / (a + β * Δ))) := by
    simp only [Real.negMulLog]
    rw [Real.log_div hapos.ne' haβΔ.ne',
      Real.log_div haΔ.ne' haβΔ.ne',
      Real.log_div (mul_pos hβpos haΔ).ne' haβΔ.ne',
      Real.log_mul hβpos.ne' haΔ.ne']
    ring
  have hterm1 : (1 - β) * a * Real.log (a / (a + β * Δ)) ≤ 0 := by
    have hle1 : a / (a + β * Δ) ≤ 1 := (div_le_one haβΔ).mpr (by nlinarith)
    have hlog0 : Real.log (a / (a + β * Δ)) ≤ 0 := Real.log_nonpos (by positivity) hle1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog0
  have hterm2 :
      a * Real.log ((a + Δ) / (a + β * Δ)) + Δ * Real.log (β * (a + Δ) / (a + β * Δ)) ≤ 0 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos haΔ haβΔ)
    have h2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hβpos haΔ) haβΔ)
    have hm1 := mul_le_mul_of_nonneg_left h1 hapos.le
    have hm2 := mul_le_mul_of_nonneg_left h2 hΔpos.le
    have hzero : a * ((a + Δ) / (a + β * Δ) - 1) + Δ * (β * (a + Δ) / (a + β * Δ) - 1) = 0 := by
      field_simp; ring
    linarith
  have hterm2' : β * (a * Real.log ((a + Δ) / (a + β * Δ)) +
      Δ * Real.log (β * (a + Δ) / (a + β * Δ))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hβpos.le hterm2
  linarith

/-- Binary entropy Jensen gap: for all `0 ≤ u₀`, `0 ≤ Δ`, `u₀ + Δ ≤ 1`, and `β ∈ [0, 1]`,
`H₂(u₀ + β Δ) - ((1 - β) H₂(u₀) + β H₂(u₀ + Δ)) ≤ Δ`. -/
private theorem binEntropyBits_jensen_gap {u₀ Δ β : ℝ} (hu0 : 0 ≤ u₀) (hΔ : 0 ≤ Δ)
    (hu1 : u₀ + Δ ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    binEntropyBits (u₀ + β * Δ) -
      ((1 - β) * binEntropyBits u₀ + β * binEntropyBits (u₀ + Δ)) ≤ Δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := negMulLog_jensen_gap hu0 hΔ hβ0 hβ1
  have h2 := negMulLog_jensen_gap (a := 1 - u₀ - Δ) (Δ := Δ) (β := 1 - β)
    (by linarith) hΔ (by linarith) (by linarith)
  have h2a : 1 - u₀ - Δ + (1 - β) * Δ = 1 - (u₀ + β * Δ) := by ring
  have h2b : 1 - (1 - β) = β := by ring
  have h2c : 1 - u₀ - Δ + Δ = 1 - u₀ := by ring
  have h2d : 1 - u₀ - Δ = 1 - (u₀ + Δ) := by ring
  rw [h2a, h2b, h2c, h2d] at h2
  have hbin :
      Real.binEntropy (u₀ + β * Δ) -
        ((1 - β) * Real.binEntropy u₀ + β * Real.binEntropy (u₀ + Δ)) ≤
      Δ * Real.binEntropy β := by
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    linarith
  have hbin2 : Δ * Real.binEntropy β ≤ Δ * Real.log 2 :=
    mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two hΔ
  have hcomb :
      Real.binEntropy (u₀ + β * Δ) -
        ((1 - β) * Real.binEntropy u₀ + β * Real.binEntropy (u₀ + Δ)) ≤ Δ * Real.log 2 :=
    hbin.trans hbin2
  have hdiv (x : ℝ) : binEntropyBits x = Real.binEntropy x / Real.log 2 :=
    (eq_div_iff hlog2.ne').mpr (binEntropyBits_mul_log_two x)
  rw [hdiv, hdiv, hdiv]
  have hrew :
      Real.binEntropy (u₀ + β * Δ) / Real.log 2 -
        ((1 - β) * (Real.binEntropy u₀ / Real.log 2) +
          β * (Real.binEntropy (u₀ + Δ) / Real.log 2)) =
      (Real.binEntropy (u₀ + β * Δ) -
        ((1 - β) * Real.binEntropy u₀ + β * Real.binEntropy (u₀ + Δ))) / Real.log 2 := by
    ring
  rw [hrew, div_le_iff₀ hlog2]
  exact hcomb

/-- Key numerical lemma for the two-integer mixture: for ALL even `n = 2m ≥ 2`, adjacent integers
`m ≤ b₀ ≤ b₁ ≤ 2m` with `b₁ ≤ b₀ + 1`, and `α ∈ [0, 1]`, with `p = α (m / b₀) + (1 - α) (m / b₁)`:
`H₂(p) - (α * log₂ C(b₀, m) / b₀ + (1 - α) * log₂ C(b₁, m) / b₁) ≤ (2 / n) * log₂ n`. -/
private theorem mixed_stirling_jensen_bound {m b₀ b₁ : ℕ} (hm : 1 ≤ m)
    (hb0_lo : m ≤ b₀) (hb01 : b₀ ≤ b₁) (hb1_adj : b₁ ≤ b₀ + 1) (hb1_hi : b₁ ≤ m + m)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    let p : ℝ := α * ((m : ℝ) / (b₀ : ℝ)) + (1 - α) * ((m : ℝ) / (b₁ : ℝ))
    binEntropyBits p -
        (α * (Real.logb 2 (b₀.choose m) / (b₀ : ℝ)) +
          (1 - α) * (Real.logb 2 (b₁.choose m) / (b₁ : ℝ))) ≤
      (2 / ((m + m : ℕ) : ℝ)) * Real.logb 2 (m + m : ℕ) := by
  intro p
  have hlog_nonneg (b : ℕ) (hb : m ≤ b) : 0 ≤ Real.logb 2 (b.choose m) / (b : ℝ) := by
    have h1 : (1 : ℝ) ≤ (b.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hb
    exact div_nonneg (Real.logb_nonneg one_lt_two h1) (Nat.cast_nonneg b)
  -- Case 1: `m = 1` (`n = 2`) or `m = 2` (`n = 4`): `(2 / n) * log₂ n = 1 ≥ H₂(p)`.
  by_cases hm2 : m ≤ 2
  · have htriv : 1 ≤ (2 / ((m + m : ℕ) : ℝ)) * Real.logb 2 (m + m : ℕ) := by
      interval_cases m
      · norm_num [Real.logb_self_eq_one one_lt_two]
      · norm_num
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
          Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        norm_num
    have hH1 : binEntropyBits p ≤ 1 := binEntropyBits_le_one p
    have hnonneg : 0 ≤ α * (Real.logb 2 (b₀.choose m) / (b₀ : ℝ)) +
        (1 - α) * (Real.logb 2 (b₁.choose m) / (b₁ : ℝ)) :=
      add_nonneg (mul_nonneg hα0 (hlog_nonneg b₀ hb0_lo))
        (mul_nonneg (by linarith) (hlog_nonneg b₁ (hb0_lo.trans hb01)))
    linarith
  -- Case 2: `m = 3` (`n = 6`), check `b₀ ∈ {3, 4, 5, 6}` directly.
  by_cases hm3 : m = 3
  · subst hm3
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog6_lb : (18 / 7 : ℝ) < Real.logb 2 (6 : ℕ) := by
      rw [Real.logb, lt_div_iff₀ hlog2]
      have hpow : (2 : ℝ) ^ (18 : ℕ) < (6 : ℝ) ^ (7 : ℕ) := by norm_num
      have h := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at h
      push_cast at h ⊢
      linarith
    have hrhs : (6 / 7 : ℝ) < (2 / ((3 + 3 : ℕ) : ℝ)) * Real.logb 2 (3 + 3 : ℕ) := by
      norm_num at hlog6_lb ⊢
      linarith
    have hlog_ge_half (b : ℕ) (hb4 : 4 ≤ b) (hb6 : b ≤ 6) :
        (1 / 2 : ℝ) ≤ Real.logb 2 (b.choose 3) / (b : ℝ) := by
      interval_cases b
      · norm_num [Nat.choose]
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
          Real.logb_self_eq_one one_lt_two]
        norm_num
      · norm_num [Nat.choose]
        have h10 : (5 / 2 : ℝ) < Real.logb 2 10 := by
          rw [Real.logb, lt_div_iff₀ hlog2]
          have h := Real.log_lt_log (by positivity)
            (show (2 : ℝ) ^ (5 : ℕ) < (10 : ℝ) ^ (2 : ℕ) by norm_num)
          rw [Real.log_pow, Real.log_pow] at h
          push_cast at h; linarith
        linarith
      · norm_num [Nat.choose]
        have h20 : (3 : ℝ) < Real.logb 2 20 := by
          rw [Real.logb, lt_div_iff₀ hlog2]
          have h := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ (3 : ℕ) < (20 : ℝ) by norm_num)
          rw [Real.log_pow] at h
          push_cast at h; linarith
        linarith
    by_cases hb0_3 : b₀ = 3
    · subst hb0_3
      by_cases hb1_3 : b₁ = 3
      · subst hb1_3
        have hp1 : p = 1 := by dsimp only [p]; ring
        rw [hp1, binEntropyBits_one]
        have hnonneg : 0 ≤ α * (Real.logb 2 ((3).choose 3) / (3 : ℝ)) +
            (1 - α) * (Real.logb 2 ((3).choose 3) / (3 : ℝ)) :=
          add_nonneg (mul_nonneg hα0 (hlog_nonneg 3 le_rfl))
            (mul_nonneg (by linarith) (hlog_nonneg 3 le_rfl))
        linarith
      · have hb1_4 : b₁ = 4 := by omega
        subst hb1_4
        have hp_eq : p = 3 / 4 + α / 4 := by dsimp only [p]; ring
        have h4 : Real.logb 2 ((4).choose 3) / ((4 : ℕ) : ℝ) = 1 / 2 := by
          norm_num [Nat.choose]
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
            Real.logb_self_eq_one one_lt_two]
          norm_num
        have h3 : Real.logb 2 ((3).choose 3) / ((3 : ℕ) : ℝ) = 0 := by simp
        rw [h3, h4, mul_zero, zero_add]
        by_cases hα_half : α ≤ 1 / 2
        · have hp_ge : (3 / 4 : ℝ) ≤ p := by linarith
          have hp_le : p ≤ 1 := by linarith
          have hH_le : binEntropyBits p ≤ binEntropyBits (3 / 4) :=
            binEntropyBits_antiOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, hp_le⟩ hp_ge
          have hH34 : binEntropyBits (3 / 4) < 7 / 8 := by
            rw [← mul_lt_mul_iff_left₀ hlog2, binEntropyBits_mul_log_two,
              Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
            have hsub : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
            rw [hsub, Real.log_div (by norm_num) (by norm_num),
              Real.log_div (by norm_num) (by norm_num), Real.log_one,
              show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
            have hlog3 : (3 / 2 : ℝ) * Real.log 2 < Real.log 3 := by
              have h := Real.log_lt_log (by positivity)
                (show (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) by norm_num)
              rw [Real.log_pow, Real.log_pow] at h
              push_cast at h; linarith
            push_cast; linarith
          linarith
        · push Not at hα_half
          have hp_ge : (7 / 8 : ℝ) ≤ p := by linarith
          have hp_le : p ≤ 1 := by linarith
          have hH_le : binEntropyBits p ≤ binEntropyBits (7 / 8) :=
            binEntropyBits_antiOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, hp_le⟩ hp_ge
          have hH78 : binEntropyBits (7 / 8) < 2 / 3 := by
            rw [← mul_lt_mul_iff_left₀ hlog2, binEntropyBits_mul_log_two,
              Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
            have hsub : (1 : ℝ) - 7 / 8 = 1 / 8 := by norm_num
            rw [hsub, Real.log_div (by norm_num) (by norm_num),
              Real.log_div (by norm_num) (by norm_num), Real.log_one,
              show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
            have hlog7 : (8 / 3 : ℝ) * Real.log 2 < Real.log 7 := by
              have h := Real.log_lt_log (by positivity)
                (show (2 : ℝ) ^ (8 : ℕ) < (7 : ℝ) ^ (3 : ℕ) by norm_num)
              rw [Real.log_pow, Real.log_pow] at h
              push_cast at h; linarith
            push_cast; linarith
          linarith
    · have hb0_ge4 : 4 ≤ b₀ := by omega
      have hb1_ge4 : 4 ≤ b₁ := by omega
      have hc0 := hlog_ge_half b₀ hb0_ge4 (by omega)
      have hc1 := hlog_ge_half b₁ hb1_ge4 (by omega)
      have hcombo : (1 / 2 : ℝ) ≤
          α * (Real.logb 2 (b₀.choose 3) / (b₀ : ℝ)) +
            (1 - α) * (Real.logb 2 (b₁.choose 3) / (b₁ : ℝ)) := by nlinarith
      have hH1 : binEntropyBits p ≤ 1 := binEntropyBits_le_one p
      linarith
  -- Case 3: `m ≥ 4` (`n ≥ 8`). Combine Stirling bound on `b₀, b₁` with `binEntropyBits_jensen_gap`.
  have hm4 : 4 ≤ m := by omega
  have hst_pt (b : ℕ) (hb_lo : m ≤ b) (hb_hi : b ≤ m + m) :
      binEntropyBits ((m : ℝ) / (b : ℝ)) - Real.logb 2 (b.choose m) / (b : ℝ) ≤
        (1 + Real.logb 2 (m + m : ℕ)) / ((m + m : ℕ) : ℝ) := by
    have hclm := (biasedIndexAltDist_condEntropy_Y_given_T (n := m + m) (b := b) (by omega)
      ⟨m, rfl⟩ (by omega) hb_hi).2
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv] at hclm
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hdiv_le : binEntropyBits ((m : ℝ) / (b : ℝ)) - Real.logb 2 (b.choose m) / (b : ℝ) ≤
        ((1 / 2) * Real.logb 2 (2 * ((m + m : ℕ) : ℝ))) / (b : ℝ) := by
      rw [le_div_iff₀ hb_pos, sub_mul, div_mul_cancel₀ _ hb_pos.ne']
      linarith
    have hlog_mul : Real.logb 2 (2 * ((m + m : ℕ) : ℝ)) = 1 + Real.logb 2 (m + m : ℕ) := by
      rw [Real.logb_mul two_pos.ne' (by positivity), Real.logb_self_eq_one one_lt_two]
    rw [hlog_mul] at hdiv_le
    refine hdiv_le.trans ?_
    have hlog_nonneg' : 0 ≤ 1 + Real.logb 2 (m + m : ℕ) := by
      have : (0 : ℝ) ≤ Real.logb 2 (m + m : ℕ) :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ m + m))
      linarith
    have h2b : ((m + m : ℕ) : ℝ) ≤ 2 * (b : ℝ) := by
      have : (m : ℝ) ≤ b := by exact_mod_cast hb_lo
      push_cast; linarith
    have hrew : ((1 / 2) * (1 + Real.logb 2 (m + m : ℕ))) / (b : ℝ) =
        (1 + Real.logb 2 (m + m : ℕ)) / (2 * (b : ℝ)) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_left hlog_nonneg' (by positivity) h2b
  have hst0 := hst_pt b₀ hb0_lo (hb01.trans hb1_hi)
  have hst1 := hst_pt b₁ (hb0_lo.trans hb01) hb1_hi
  have hst_mix :
      (α * binEntropyBits ((m : ℝ) / (b₀ : ℝ)) + (1 - α) * binEntropyBits ((m : ℝ) / (b₁ : ℝ))) -
        (α * (Real.logb 2 (b₀.choose m) / (b₀ : ℝ)) +
          (1 - α) * (Real.logb 2 (b₁.choose m) / (b₁ : ℝ))) ≤
      (1 + Real.logb 2 (m + m : ℕ)) / ((m + m : ℕ) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hst0 hα0
    have h2 := mul_le_mul_of_nonneg_left hst1 (by linarith : 0 ≤ 1 - α)
    linarith
  have hjensen :
      binEntropyBits p -
        (α * binEntropyBits ((m : ℝ) / (b₀ : ℝ)) + (1 - α) * binEntropyBits ((m : ℝ) / (b₁ : ℝ))) ≤
      2 / ((m + m : ℕ) : ℝ) := by
    have hb0_pos : (0 : ℝ) < b₀ := by exact_mod_cast (by omega : 0 < b₀)
    have hb1_pos : (0 : ℝ) < b₁ := by exact_mod_cast (by omega : 0 < b₁)
    let u₀ : ℝ := 1 - (m : ℝ) / (b₀ : ℝ)
    let Δ : ℝ := (m : ℝ) / (b₀ : ℝ) - (m : ℝ) / (b₁ : ℝ)
    have hu0 : 0 ≤ u₀ := by
      dsimp only [u₀]
      have : (m : ℝ) / (b₀ : ℝ) ≤ 1 := (div_le_one hb0_pos).mpr (by exact_mod_cast hb0_lo)
      linarith
    have hΔ : 0 ≤ Δ := by
      dsimp only [Δ]
      have : (m : ℝ) / (b₁ : ℝ) ≤ (m : ℝ) / (b₀ : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) hb0_pos (by exact_mod_cast hb01)
      linarith
    have hu1 : u₀ + Δ ≤ 1 := by
      dsimp only [u₀, Δ]
      have : (0 : ℝ) ≤ (m : ℝ) / (b₁ : ℝ) := by positivity
      linarith
    have hgap := binEntropyBits_jensen_gap hu0 hΔ hu1
      (by linarith : 0 ≤ 1 - α) (by linarith : 1 - α ≤ 1)
    have hp_sym : binEntropyBits p = binEntropyBits (u₀ + (1 - α) * Δ) := by
      rw [← binEntropyBits_one_sub p]
      congr 1; dsimp only [p, u₀, Δ]; ring
    have h0_sym : binEntropyBits ((m : ℝ) / (b₀ : ℝ)) = binEntropyBits u₀ := by
      rw [← binEntropyBits_one_sub]
    have h1_sym : binEntropyBits ((m : ℝ) / (b₁ : ℝ)) = binEntropyBits (u₀ + Δ) := by
      rw [← binEntropyBits_one_sub]
      congr 1; dsimp only [u₀, Δ]; ring
    rw [hp_sym, h0_sym, h1_sym]
    have hrew : 1 - (1 - α) = α := by ring
    rw [hrew] at hgap
    refine hgap.trans ?_
    -- `Δ = m * (b₁ - b₀) / (b₀ * b₁) ≤ m / (m * m) = 1 / m = 2 / (2m)`.
    have hdiff : (b₁ : ℝ) - (b₀ : ℝ) ≤ 1 := by
      have : (b₁ : ℝ) ≤ (b₀ : ℝ) + 1 := by exact_mod_cast hb1_adj
      linarith
    have hΔ_eq : Δ = (m : ℝ) * ((b₁ : ℝ) - (b₀ : ℝ)) / ((b₀ : ℝ) * (b₁ : ℝ)) := by
      dsimp only [Δ]; field_simp
    rw [hΔ_eq]
    have hnum : (m : ℝ) * ((b₁ : ℝ) - (b₀ : ℝ)) ≤ (m : ℝ) := by nlinarith
    have hden : (m : ℝ) * (m : ℝ) ≤ (b₀ : ℝ) * (b₁ : ℝ) :=
      mul_le_mul (by exact_mod_cast hb0_lo) (by exact_mod_cast (hb0_lo.trans hb01))
        (Nat.cast_nonneg m) hb0_pos.le
    calc
      (m : ℝ) * ((b₁ : ℝ) - (b₀ : ℝ)) / ((b₀ : ℝ) * (b₁ : ℝ))
        ≤ (m : ℝ) / ((m : ℝ) * (m : ℝ)) :=
          div_le_div₀ (Nat.cast_nonneg m) hnum (by positivity) hden
      _ = 2 / ((m + m : ℕ) : ℝ) := by push_cast; field_simp; ring
  -- Since `m ≥ 4`, `n = 2m ≥ 8`, so `3 ≤ log₂ n`, giving `(3 + log₂ n) / n ≤ (2 / n) * log₂ n`.
  have hlog3 : (3 : ℝ) ≤ Real.logb 2 (m + m : ℕ) := by
    have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ ((m + m : ℕ) : ℝ) := by
      norm_num; exact_mod_cast (by omega : 8 ≤ m + m)
    have h := Real.logb_le_logb_of_le one_lt_two (by positivity) h8
    rwa [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one] at h
  have hfinal : (1 + Real.logb 2 (m + m : ℕ)) / ((m + m : ℕ) : ℝ) + 2 / ((m + m : ℕ) : ℝ) ≤
      (2 / ((m + m : ℕ) : ℝ)) * Real.logb 2 (m + m : ℕ) := by
    have hn_pos : (0 : ℝ) < ((m + m : ℕ) : ℝ) := by positivity
    rw [← add_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn_pos]
    linarith
  linarith

/-! ### Claim 3.13 (`clm:bias-aug-ind`) and Lemma 3.6 (`lem:bias-ind`) -/

/-- Nonnegative-bias case (`0 ≤ θ ≤ 1 / 2`) of **Claim 3.13** (`clm:bias-aug-ind`), proved via
the exact two-integer convex mixture of `D'_{b₀}` and `D'_{b₁}`. -/
private theorem biasedAugIndex_entropy_lower_bound_nonneg {n : ℕ} {β : Type*} [Finite β]
    (hn : 2 ≤ n) (heven : Even n) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (msg : (Fin n → Bool) → β) :
    let D := biasedIndexDist n hn heven θ (by linarith) hθ1
    binEntropyBits (1 / 2 + θ) -
        (2 / (n : ℝ)) * (entropy (D.map fun x => msg x.2.1) + Real.logb 2 n) ≤
      conditionalEntropy (D.map fun x => ((msg x.2.1, augReveal x.2.1 x.2.2), x.1)) := by
  intro D
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  by_cases hθ_half : θ = 1 / 2
  · subst hθ_half
    have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [h1, binEntropyBits_one]
    have hH_nonneg : 0 ≤ entropy (D.map fun x => msg x.2.1) := entropy_nonneg _
    have hlog_nonneg : 0 ≤ Real.logb 2 n :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
    have hce_nonneg : 0 ≤ conditionalEntropy
        (D.map fun x => ((msg x.2.1, augReveal x.2.1 x.2.2), x.1)) := conditionalEntropy_nonneg _
    have hrhs : (0 : ℝ) ≤ (2 / (n : ℝ)) * (entropy (D.map fun x => msg x.2.1) + Real.logb 2 n) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hθ_lt : θ < 1 / 2 := lt_of_le_of_ne hθ1 hθ_half
  have h_ex : ∃ m, n = m + m := heven
  obtain ⟨m, hm_eq⟩ := h_ex
  subst hm_eq
  have hm : 1 ≤ m := by omega
  have hdiv : (m + m) / 2 = m := by omega
  set p : ℝ := 1 / 2 + θ
  have hp_lo : 1 / 2 ≤ p := by dsimp only [p]; linarith
  have hp_lt : p < 1 := by dsimp only [p]; linarith
  have hp_pos : 0 < p := by linarith
  -- Choose adjacent integers `b₀, b₁ ∈ [m, 2m]` bracketing `m / p`.
  set b₀ : ℕ := Nat.floor ((m : ℝ) / p)
  have hm_div_lo : (m : ℝ) < (m : ℝ) / p := by
    rw [lt_div_iff₀ hp_pos]; nlinarith [show (0 : ℝ) < m by positivity]
  have hm_div_hi : (m : ℝ) / p ≤ ((m + m : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp_pos]; push_cast; nlinarith [show (0 : ℝ) < m by positivity]
  have hb0_lo : m ≤ b₀ := Nat.le_floor hm_div_lo.le
  have hb0_hi : b₀ ≤ m + m := by
    exact_mod_cast (Nat.floor_le (by positivity)).trans hm_div_hi
  have hb0_le_div : (b₀ : ℝ) ≤ (m : ℝ) / p := Nat.floor_le (by positivity)
  have hdiv_lt_succ : (m : ℝ) / p < (b₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  let b₁ : ℕ := if b₀ < m + m then b₀ + 1 else b₀
  have hb01 : b₀ ≤ b₁ := by dsimp only [b₁]; split_ifs <;> omega
  have hb1_adj : b₁ ≤ b₀ + 1 := by dsimp only [b₁]; split_ifs <;> omega
  have hb1_hi : b₁ ≤ m + m := by dsimp only [b₁]; split_ifs <;> omega
  have hb0_pos : (0 : ℝ) < b₀ := by exact_mod_cast (by omega : 0 < b₀)
  have hb1_pos : (0 : ℝ) < b₁ := by exact_mod_cast (by omega : 0 < b₁)
  -- Define mixture weight `α ∈ [0, 1]` with `α * (m / b₀) + (1 - α) * (m / b₁) = p`.
  let α : ℝ :=
    if b₀ < m + m then (p - (m : ℝ) / (b₁ : ℝ)) / ((m : ℝ) / (b₀ : ℝ) - (m : ℝ) / (b₁ : ℝ))
    else 1
  have hα_bounds :
      0 ≤ α ∧ α ≤ 1 ∧ α * ((m : ℝ) / (b₀ : ℝ)) + (1 - α) * ((m : ℝ) / (b₁ : ℝ)) = p := by
    dsimp only [α, b₁]
    split_ifs with hlt
    · have hp_le_0 : p ≤ (m : ℝ) / (b₀ : ℝ) := by
        rw [le_div_iff₀ hb0_pos]
        have := (le_div_iff₀ hp_pos).mp hb0_le_div
        linarith
      have h1_lt_p : (m : ℝ) / ((b₀ + 1 : ℕ) : ℝ) < p := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hp_pos).mp hdiv_lt_succ
        push_cast; linarith
      have hden_pos : 0 < (m : ℝ) / (b₀ : ℝ) - (m : ℝ) / ((b₀ + 1 : ℕ) : ℝ) := by linarith
      refine ⟨div_nonneg (by linarith) hden_pos.le,
        (div_le_one hden_pos).mpr (by linarith), ?_⟩
      field_simp
      ring
    · have hb0_eq : b₀ = m + m := by omega
      have hp_eq : p = 1 / 2 := by
        have h1 : ((m + m : ℕ) : ℝ) ≤ (m : ℝ) / p := hb0_eq ▸ hb0_le_div
        rw [le_div_iff₀ hp_pos] at h1
        push_cast at h1; nlinarith [show (0 : ℝ) < m by positivity]
      refine ⟨by norm_num, le_rfl, ?_⟩
      rw [hb0_eq, hp_eq]; push_cast; field_simp; ring
  rcases hα_bounds with ⟨hα0, hα1, hp_mix⟩
  -- Build the two-integer mixture distribution `mix`.
  let pB : PMF Bool := coin ⟨α, hα0, hα1⟩
  let alt (bit : Bool) : PMF (Finset (Fin (m + m)) × (Fin (m + m) → Bool) × Fin (m + m)) :=
    if bit then biasedIndexAltDist (m + m) b₀ hn (by omega) hb0_hi
    else biasedIndexAltDist (m + m) b₁ hn (by omega) hb1_hi
  let mix : PMF (Bool × Finset (Fin (m + m)) × (Fin (m + m) → Bool) × Fin (m + m)) :=
    pB.bind fun bit => (alt bit).map fun x => (bit, x)
  -- Marginal of `(Y ρ, Y, ρ)` under `mix` is identically `D = biasedIndexDist ... θ`.
  have hmix_eq : mix.map (fun t => (t.2.2.1 t.2.2.2, t.2.2)) = D := by
    have hmap_alt (bit : Bool) :
        (alt bit).map (fun x => (x.2.1 x.2.2, x.2)) =
        biasedIndexDist (m + m) hn heven
          (((m + m : ℕ) : ℝ) / (2 * ((if bit then b₀ else b₁ : ℕ) : ℝ)) - 1 / 2)
          (by
            have : (0 : ℝ) ≤ ((m + m : ℕ) : ℝ) / (2 * ((if bit then b₀ else b₁ : ℕ) : ℝ)) := by
              positivity
            linarith)
          (by
            have hb_ge : m ≤ (if bit then b₀ else b₁) := by split_ifs <;> omega
            have hb_p : (0 : ℝ) < (if bit then b₀ else b₁ : ℕ) := by
              exact_mod_cast (by omega : 0 < if bit then b₀ else b₁)
            have hle : ((m + m : ℕ) : ℝ) ≤ 2 * ((if bit then b₀ else b₁ : ℕ) : ℝ) := by
              have : (m : ℝ) ≤ (if bit then b₀ else b₁ : ℕ) := by exact_mod_cast hb_ge
              push_cast at this ⊢; linarith
            have := (div_le_one (by positivity : (0 : ℝ) < 2 * _)).mpr hle
            linarith) := by
      cases bit
      · exact biasedIndexAltDist_map_eq hn heven (by omega) hb1_hi
      · exact biasedIndexAltDist_map_eq hn heven (by omega) hb0_hi
    ext ⟨w, Y, ρ⟩
    apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    have hrew : mix.map (fun t => (t.2.2.1 t.2.2.2, t.2.2)) =
        pB.bind fun bit => (alt bit).map (fun x => (x.2.1 x.2.2, x.2)) := by
      simp only [mix, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [hrew, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, hmap_alt true, hmap_alt false]
    simp only [pB, coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]
    rw [biasedIndexDist_apply, biasedIndexDist_apply]
    have hD_apply : (D (w, Y, ρ)).toReal =
        (if Y ∈ balancedStrings (m + m) ∧ Y ρ = w then
          coin (biasToUnitInterval θ (by linarith) hθ1) w *
            ((((m + m) / 2) * (m + m).choose ((m + m) / 2) : ℕ) : ℝ≥0∞)⁻¹
        else 0).toReal := by
      rw [biasedIndexDist_apply]
    rw [hD_apply]
    by_cases hcond : Y ∈ balancedStrings (m + m) ∧ Y ρ = w
    · simp only [hcond, and_self, ↓reduceIte, ENNReal.toReal_mul, coin_apply_toReal,
        biasToUnitInterval_coe, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have h0 : 1 / 2 + (((m + m : ℕ) : ℝ) / (2 * (b₀ : ℝ)) - 1 / 2) = (m : ℝ) / (b₀ : ℝ) := by
        push_cast; field_simp; ring
      have h1 : 1 / 2 + (((m + m : ℕ) : ℝ) / (2 * (b₁ : ℝ)) - 1 / 2) = (m : ℝ) / (b₁ : ℝ) := by
        push_cast; field_simp; ring
      cases w <;> simp only [↓reduceIte, Bool.false_eq_true]
      · rw [h0, h1]
        have : 1 - p = α * (1 - (m : ℝ) / (b₀ : ℝ)) + (1 - α) * (1 - (m : ℝ) / (b₁ : ℝ)) := by
          linarith
        dsimp only [p] at this
        rw [this]; ring
      · rw [h0, h1]
        dsimp only [p] at hp_mix
        rw [← hp_mix]; ring
    · simp only [hcond, ↓reduceIte, ENNReal.toReal_zero, mul_zero, add_zero]
  -- By conditioning reduces entropy, condition further on `(bit, T)`.
  have hcond_le :
      conditionalEntropy (mix.map fun t =>
          (((t.1, t.2.1), (msg t.2.2.1, augReveal t.2.2.1 t.2.2.2)), t.2.2.1 t.2.2.2)) ≤
        conditionalEntropy (D.map fun x => ((msg x.2.1, augReveal x.2.1 x.2.2), x.1)) := by
    rw [← hmix_eq]
    have h := conditionalEntropy_map_fst_ge
      (mix.map fun t =>
        (((t.1, t.2.1), (msg t.2.2.1, augReveal t.2.2.1 t.2.2.2)), t.2.2.1 t.2.2.2))
      Prod.snd
    simpa only [PMF.map_comp, Function.comp_def] using h
  -- Expand the LHS by `bit ∈ {true, false}` using `conditionalEntropy_bind_sigma`.
  have hmix_expand :
      conditionalEntropy (mix.map fun t =>
          (((t.1, t.2.1), (msg t.2.2.1, augReveal t.2.2.1 t.2.2.2)), t.2.2.1 t.2.2.2)) =
        α * conditionalEntropy ((alt true).map fun x =>
            ((x.1, (msg x.2.1, augReveal x.2.1 x.2.2)), x.2.1 x.2.2)) +
        (1 - α) * conditionalEntropy ((alt false).map fun x =>
            ((x.1, (msg x.2.1, augReveal x.2.1 x.2.2)), x.2.1 x.2.2)) := by
    let toSig : (Bool × Finset (Fin (m + m))) × (β × AugRev (m + m)) →
        Σ _ : Bool, Finset (Fin (m + m)) × (β × AugRev (m + m)) :=
      fun u => ⟨u.1.1, (u.1.2, u.2)⟩
    have hinj : Function.Injective toSig := by
      rintro ⟨⟨b1, T1⟩, r1⟩ ⟨⟨b2, T2⟩, r2⟩ h
      simp only [toSig, Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, h2⟩
      have h2' := eq_of_heq h2
      exact Prod.ext (Prod.ext rfl (Prod.mk.inj h2').1) (Prod.mk.inj h2').2
    rw [← condEntropy_map_fst_of_injective _ hinj]
    have hsig_eq :
        (mix.map fun t =>
          (((t.1, t.2.1), (msg t.2.2.1, augReveal t.2.2.1 t.2.2.2)), t.2.2.1 t.2.2.2)).map
          (fun x => (toSig x.1, x.2)) =
        pB.bind fun bit =>
          ((alt bit).map fun x =>
            ((x.1, (msg x.2.1, augReveal x.2.1 x.2.2)), x.2.1 x.2.2)).map fun pair =>
            (⟨bit, pair.1⟩, pair.2) := by
      simp only [mix, PMF.map_bind, PMF.map_comp, Function.comp_def, toSig]
    rw [hsig_eq, conditionalEntropy_bind_sigma pB, Fintype.sum_bool]
    simp only [pB, coin_apply_toReal, ↓reduceIte, Bool.false_eq_true]
  -- Marginal of `msg Y` is identical under `alt true`, `alt false`, and `D`.
  have hM_eq (bit : Bool) :
      (alt bit).map (fun x => msg x.2.1) = D.map (fun x => msg x.2.1) := by
    have hY_D : D.map (fun x => x.2.1) =
        uniformOfFinset (balancedStrings (m + m)) (balancedStrings_nonempty (m + m)) :=
      biasedIndexDist_map_Y hn heven (by linarith) hθ1
    have hY_alt : (alt bit).map (fun x => x.2.1) =
        uniformOfFinset (balancedStrings (m + m)) (balancedStrings_nonempty (m + m)) := by
      have h1 : (alt bit).map (fun x => x.2.1) =
          ((alt bit).map (fun x => (x.2.1 x.2.2, x.2))).map (fun z => z.2.1) := by
        rw [PMF.map_comp]; rfl
      rw [h1]
      cases bit
      · simp only [alt, Bool.false_eq_true, ↓reduceIte]
        rw [biasedIndexAltDist_map_eq hn heven (by omega) hb1_hi]
        exact biasedIndexDist_map_Y hn heven _ _
      · simp only [alt, ↓reduceIte]
        rw [biasedIndexAltDist_map_eq hn heven (by omega) hb0_hi]
        exact biasedIndexDist_map_Y hn heven _ _
    have hcomp1 :
        (alt bit).map (fun x => msg x.2.1) = ((alt bit).map (fun x => x.2.1)).map msg := by
      rw [PMF.map_comp]; rfl
    have hcomp2 : D.map (fun x => msg x.2.1) = (D.map (fun x => x.2.1)).map msg := by
      rw [PMF.map_comp]; rfl
    rw [hcomp1, hcomp2, hY_alt, hY_D]
  -- Apply `biasedIndexAltDist_aug_lower_bound` to both `b₀` and `b₁`.
  have hlb0 := biasedIndexAltDist_aug_lower_bound (n := m + m) (b := b₀) hn heven
    (by omega) hb0_hi msg
  have hlb1 := biasedIndexAltDist_aug_lower_bound (n := m + m) (b := b₁) hn heven
    (by omega) hb1_hi msg
  have hM0 : (biasedIndexAltDist (m + m) b₀ hn (by omega) hb0_hi).map (fun x => msg x.2.1) =
      D.map (fun x => msg x.2.1) := hM_eq true
  have hM1 : (biasedIndexAltDist (m + m) b₁ hn (by omega) hb1_hi).map (fun x => msg x.2.1) =
      D.map (fun x => msg x.2.1) := hM_eq false
  have hch0 : b₀.choose ((m + m) / 2) = b₀.choose m := by rw [hdiv]
  have hch1 : b₁.choose ((m + m) / 2) = b₁.choose m := by rw [hdiv]
  rw [hM0, hch0] at hlb0
  rw [hM1, hch1] at hlb1
  have hmix_lb :
      α * ((Real.logb 2 (b₀.choose m) - entropy (D.map fun x => msg x.2.1)) / (b₀ : ℝ)) +
      (1 - α) * ((Real.logb 2 (b₁.choose m) - entropy (D.map fun x => msg x.2.1)) / (b₁ : ℝ)) ≤
      conditionalEntropy (D.map fun x => ((msg x.2.1, augReveal x.2.1 x.2.2), x.1)) := by
    refine le_trans ?_ hcond_le
    rw [hmix_expand]
    exact add_le_add (mul_le_mul_of_nonneg_left hlb0 hα0)
      (mul_le_mul_of_nonneg_left hlb1 (by linarith))
  -- Coefficient of `H(M)` is `α / b₀ + (1 - α) / b₁ = p / m = (1 + 2θ) / n ≤ 2 / n`.
  have hcoeff : α / (b₀ : ℝ) + (1 - α) / (b₁ : ℝ) ≤ 2 / ((m + m : ℕ) : ℝ) := by
    have hm_pos : (0 : ℝ) < m := by positivity
    have heq : α / (b₀ : ℝ) + (1 - α) / (b₁ : ℝ) = p / (m : ℝ) := by
      have : (m : ℝ) * (α / (b₀ : ℝ) + (1 - α) / (b₁ : ℝ)) = p := by
        linarith [show (m : ℝ) * (α / (b₀ : ℝ) + (1 - α) / (b₁ : ℝ)) =
          α * ((m : ℝ) / (b₀ : ℝ)) + (1 - α) * ((m : ℝ) / (b₁ : ℝ)) by ring]
      exact (eq_div_iff hm_pos.ne').mpr (by linarith)
    rw [heq]
    have h2 : 2 / ((m + m : ℕ) : ℝ) = 1 / (m : ℝ) := by push_cast; field_simp; ring
    rw [h2]
    exact div_le_div_of_nonneg_right hp_lt.le hm_pos.le
  have hHM_nonneg : 0 ≤ entropy (D.map fun x => msg x.2.1) := entropy_nonneg _
  have hHM_le :
      (α / (b₀ : ℝ) + (1 - α) / (b₁ : ℝ)) * entropy (D.map fun x => msg x.2.1) ≤
        (2 / ((m + m : ℕ) : ℝ)) * entropy (D.map fun x => msg x.2.1) :=
    mul_le_mul_of_nonneg_right hcoeff hHM_nonneg
  have hst_jen := mixed_stirling_jensen_bound hm hb0_lo hb01 hb1_adj hb1_hi hα0 hα1
  dsimp only at hst_jen
  rw [hp_mix] at hst_jen
  have hrearr :
      α * ((Real.logb 2 (b₀.choose m) - entropy (D.map fun x => msg x.2.1)) / (b₀ : ℝ)) +
      (1 - α) * ((Real.logb 2 (b₁.choose m) - entropy (D.map fun x => msg x.2.1)) / (b₁ : ℝ)) =
      (α * (Real.logb 2 (b₀.choose m) / (b₀ : ℝ)) +
        (1 - α) * (Real.logb 2 (b₁.choose m) / (b₁ : ℝ))) -
      (α / (b₀ : ℝ) + (1 - α) / (b₁ : ℝ)) * entropy (D.map fun x => msg x.2.1) := by
    ring
  rw [hrearr] at hmix_lb
  linarith

/-- **Claim 3.13** (`clm:bias-aug-ind`, `augchain.tex:49-53`): for ALL even `n ≥ 2`, ALL
`θ ∈ [-1/2, 1/2]`, and ANY deterministic message function `msg : (Fin n → Bool) → β`,
`H(W | M, ρ, Y(< ρ)) ≥ H₂(1/2 + θ) - (2 / n) * (H(M) + log₂ n)`. -/
theorem biasedAugIndex_entropy_lower_bound {n : ℕ} {β : Type*} [Finite β]
    (hn : 2 ≤ n) (heven : Even n) {θ : ℝ} (hθ0 : -1 / 2 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (msg : (Fin n → Bool) → β) :
    let D := biasedIndexDist n hn heven θ hθ0 hθ1
    binEntropyBits (1 / 2 + θ) -
        (2 / (n : ℝ)) * (entropy (D.map fun x => msg x.2.1) + Real.logb 2 n) ≤
      conditionalEntropy (D.map fun x => ((msg x.2.1, augReveal x.2.1 x.2.2), x.1)) := by
  by_cases hθ_nonneg : 0 ≤ θ
  · exact biasedAugIndex_entropy_lower_bound_nonneg hn heven hθ_nonneg hθ1 msg
  · -- Negative bias `θ < 0`: reduce to `-θ > 0` via the bit-flip involution `Y ↦ (!Y)`.
    push Not at hθ_nonneg
    let flipStr (Y : Fin n → Bool) : Fin n → Bool := fun i => !(Y i)
    let flipAll (x : Bool × (Fin n → Bool) × Fin n) : Bool × (Fin n → Bool) × Fin n :=
      (!x.1, flipStr x.2.1, x.2.2)
    have hflip_inv : Function.Involutive flipAll := by
      rintro ⟨w, Y, ρ⟩; simp [flipAll, flipStr]
    have hflip_bal : ∀ Y : Fin n → Bool, flipStr Y ∈ balancedStrings n ↔ Y ∈ balancedStrings n := by
      intro Y
      obtain ⟨m, rfl⟩ := heven
      simp only [mem_balancedStrings_iff, show (m + m) / 2 = m by omega]
      have hcomp : bitSupport (flipStr Y) = (bitSupport Y)ᶜ := by
        ext i; simp [mem_bitSupport_iff, flipStr]
      rw [hcomp, Finset.card_compl, Fintype.card_fin]
      have hle : (bitSupport Y).card ≤ m + m := card_bitSupport_le Y
      omega
    have hdist_eq :
        (biasedIndexDist n hn heven θ hθ0 hθ1).map flipAll =
        biasedIndexDist n hn heven (-θ) (by linarith) (by linarith) := by
      ext ⟨w, Y, ρ⟩
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (flipAll (w, Y, ρ))]
      · simp only [hflip_inv (w, Y, ρ), ↓reduceIte, flipAll, biasedIndexDist_apply, hflip_bal]
        have heq_bit : (flipStr Y ρ = !w) ↔ (Y ρ = w) := by
          simp only [flipStr]; cases Y ρ <;> cases w <;> simp
        simp only [heq_bit]
        split_ifs with hc
        · congr 1
          apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
          cases w <;> simp [coin_apply_toReal, biasToUnitInterval_coe] <;> ring
        · rfl
      · intro x _ hx
        simp [show ¬((w, Y, ρ) = flipAll x) from fun h =>
          hx (by rw [h, hflip_inv])]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let msg' (Y : Fin n → Bool) : β := msg (flipStr Y)
    have hpos := biasedAugIndex_entropy_lower_bound_nonneg hn heven (by linarith : 0 ≤ -θ)
      (by linarith : -θ ≤ 1 / 2) msg'
    dsimp only at hpos ⊢
    rw [← hdist_eq] at hpos
    have hH_sym : binEntropyBits (1 / 2 + -θ) = binEntropyBits (1 / 2 + θ) := by
      rw [← sub_eq_add_neg, ← binEntropyBits_half_add θ]
    have hM_eq : ((biasedIndexDist n hn heven θ hθ0 hθ1).map flipAll).map (fun x => msg' x.2.1) =
        (biasedIndexDist n hn heven θ hθ0 hθ1).map (fun x => msg x.2.1) := by
      rw [PMF.map_comp]
      congr 1; funext ⟨w, Y, ρ⟩
      simp [msg', flipAll, flipStr]
    -- Relate the two conditional entropies via bijections on both coordinates.
    let flipFst : β × AugRev n → β × AugRev n :=
      fun t => (t.1, ⟨t.2.1, fun j => !(t.2.2 j)⟩)
    have hflipFst_inj : Function.Injective flipFst := by
      rintro ⟨m₁, ⟨σ₁, p₁⟩⟩ ⟨m₂, ⟨σ₂, p₂⟩⟩ h
      simp only [flipFst, Prod.mk.injEq, Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, rfl, hp⟩
      have hp' := eq_of_heq hp
      refine Prod.ext rfl (Sigma.ext rfl (heq_of_eq (funext fun j => ?_)))
      have hj := congrFun hp' j
      cases p₁ j <;> cases p₂ j <;> simp_all
    have hce_eq :
        conditionalEntropy (((biasedIndexDist n hn heven θ hθ0 hθ1).map flipAll).map
          fun x => ((msg' x.2.1, augReveal x.2.1 x.2.2), x.1)) =
        conditionalEntropy ((biasedIndexDist n hn heven θ hθ0 hθ1).map
          fun x => ((msg x.2.1, augReveal x.2.1 x.2.2), x.1)) := by
      have hmap :
          ((biasedIndexDist n hn heven θ hθ0 hθ1).map flipAll).map
            (fun x => ((msg' x.2.1, augReveal x.2.1 x.2.2), x.1)) =
          (((biasedIndexDist n hn heven θ hθ0 hθ1).map
            fun x => ((msg x.2.1, augReveal x.2.1 x.2.2), x.1)).map
            fun t => (flipFst t.1, t.2)).map fun t => (t.1, !t.2) := by
        simp only [PMF.map_comp, Function.comp_def]
        congr 1; funext ⟨w, Y, ρ⟩
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · simp [flipAll, msg', flipStr, flipFst]
        · simp only [flipAll, flipFst]
          rw [augReveal_eq (flipStr Y) ρ, augReveal_eq Y ρ]
          refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
          simp [stringPrefix_apply, flipStr]
      have hnot_inj : Function.Injective not := fun a b h => by cases a <;> cases b <;> simp_all
      rw [hmap, condEntropy_map_snd_of_injective _ hnot_inj,
        condEntropy_map_fst_of_injective _ hflipFst_inj]
    rw [hH_sym, hM_eq, hce_eq] at hpos
    exact hpos

/-- **Lemma 3.6** (`lem:bias-ind`, `lb.tex:154-159`): for ALL even `n ≥ 2`, ALL `θ ∈ [-1/2, 1/2]`,
and ANY deterministic message function `msg : (Fin n → Bool) → β`,
`H(W | M, ρ) ≥ H₂(1/2 + θ) - (2 / n) * (H(M) + log₂ n)`. -/
theorem biasedIndex_entropy_lower_bound {n : ℕ} {β : Type*} [Finite β]
    (hn : 2 ≤ n) (heven : Even n) {θ : ℝ} (hθ0 : -1 / 2 ≤ θ) (hθ1 : θ ≤ 1 / 2)
    (msg : (Fin n → Bool) → β) :
    let D := biasedIndexDist n hn heven θ hθ0 hθ1
    binEntropyBits (1 / 2 + θ) -
        (2 / (n : ℝ)) * (entropy (D.map fun x => msg x.2.1) + Real.logb 2 n) ≤
      conditionalEntropy (D.map fun x => ((msg x.2.1, x.2.2), x.1)) := by
  refine (biasedAugIndex_entropy_lower_bound hn heven hθ0 hθ1 msg).trans ?_
  have h := conditionalEntropy_map_fst_ge
    ((biasedIndexDist n hn heven θ hθ0 hθ1).map
      fun x => ((msg x.2.1, augReveal x.2.1 x.2.2), x.1))
    (fun t => (t.1, t.2.1))
  simpa only [PMF.map_comp, Function.comp_def, augReveal_fst] using h

end Papers.arxiv_2404_07026

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14316.SabanSethuramanChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Saban–Sethuraman (2015) Exact RSD Reduction: Counting Bijection & Master Recovery

This module finishes the unconditional combinatorial reduction from `ZeroOnePermanent` to
`rsdLotteryEntry` (Saban and Sethuraman, 2015, cited in Section 3 of Caragiannis and Homrighausen,
arXiv:2405.14316, `main.tex:222-227`):

1. **Exact counting at `s_min = k * (2 * d + 1)` (`card_validPrefixFor_mul`,
   `ssPrefixCoeff_min_mul`)**:
   `ssPrefixCoeff m E d k s_min * ((2 * d + 1) * 2 ^ d) ^ k = s_min! * cardIndepSets m E k`.
2. **Master recovery (`sabanSethuraman_recover_indepSets`,
   `sabanSethuraman_recover_zeroOnePermanent`)**: exact pure-natural-number recovery of
   `ZeroOnePermanent A` from `D + 1` strict RSD queries via forward differences.
-/

public section

namespace Papers.arxiv_2405_14316

open Cslib.Complexity Cslib.GameTheory.RandomAssignment Finset

/-- For a fixed independent set `U` of size `k`, the number of valid prefixes `τ` for `U` satisfies
`#{τ | IsValidPrefixFor hG U τ} * ((2 * d + 1) * 2 ^ d) ^ k = (ssMinPrefix d k)!`. -/
private lemma card_validPrefixFor_mul {m : ℕ} {E : List (ℕ × ℕ)} {d k : ℕ}
    (hG : ValidGraph m E d) {U : Finset (Fin m)} (hU_card : U.card = k)
    (hU_ind : IsIndepSet m E U) [DecidablePred (IsValidPrefixFor (k := k) hG U)] :
    (Finset.univ.filter (IsValidPrefixFor (k := k) hG U)).card * ((2 * d + 1) * 2 ^ d) ^ k =
      Nat.factorial (ssMinPrefix d k) := by
  classical
  let s := ssMinPrefix d k
  let B := U.biUnion (vertexBlock m E d)
  have hB_card : B.card = s := by
    rw [Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne ↦
      vertexBlock_disjoint_of_isIndepSet hG hU_ind hv₁ hv₂ hne)]
    simp [vertexBlock_card hG, hU_card, s, ssMinPrefix_eq]
  have howner : ∀ b : B, ∃! v : U, b.1 ∈ vertexBlock m E d v.1 := by
    intro b
    obtain ⟨v, hvU, hbv⟩ := Finset.mem_biUnion.mp b.2
    refine ⟨⟨v, hvU⟩, hbv, fun w hw ↦ Subtype.ext ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp
      (vertexBlock_disjoint_of_isIndepSet hG hU_ind w.2 hvU hne) hw hbv
  let owner : B → U := fun b ↦ (howner b).choose
  have howner_mem : ∀ b : B, b.1 ∈ vertexBlock m E d (owner b).1 := fun b ↦ (howner b).choose_spec.1
  have howner_eq : ∀ (b : B) (v : U), b.1 ∈ vertexBlock m E d v.1 → owner b = v := fun b v hv ↦
    ((howner b).choose_spec.2 v hv).symm
  let BalAssign :=
    {assign : Fin s → U // ∀ v : U, (Finset.univ.filter (assign · = v)).card = 2 * d + 1}
  let fiberEquiv : ∀ (assign : BalAssign) (v : U),
      Fin (2 * d + 1) ≃o {t : Fin s // assign.1 t = v} := fun assign v ↦
    (Finset.orderIsoOfFin (Finset.univ.filter fun t : Fin s ↦ assign.1 t = v) (assign.2 v)).trans
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  let assignOf : (Fin s ≃ B) → BalAssign := fun e ↦
    ⟨fun t ↦ owner (e t), fun v ↦ by
      have hbij : (Finset.univ.filter fun t : Fin s ↦ owner (e t) = v).card =
          (vertexBlock m E d v.1).card := by
        refine Finset.card_bij (fun t _ ↦ (e t).1) ?_ ?_ ?_
        · intro t ht
          have := (Finset.mem_filter.mp ht).2
          rw [← this]; exact howner_mem (e t)
        · intro t₁ _ t₂ _ hEq; exact e.injective (Subtype.ext hEq)
        · intro a ha
          have haB : a ∈ B := Finset.mem_biUnion.mpr ⟨v.1, v.2, ha⟩
          refine ⟨e.symm ⟨a, haB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [Equiv.apply_symm_apply]; exact howner_eq ⟨a, haB⟩ v ha
          · simp
      rw [hbij, vertexBlock_card hG v.1]⟩
  let permOf : (Fin s ≃ B) → (U → Equiv.Perm (Fin (2 * d + 1))) := fun e v ↦
    let f : Fin (2 * d + 1) → Fin (2 * d + 1) := fun slot ↦
      let t := (fiberEquiv (assignOf e) v slot).1
      (blockElem hG v.1).symm ⟨(e t).1, by
        have := (fiberEquiv (assignOf e) v slot).2
        rw [← this]; exact howner_mem (e t)⟩
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun i₁ i₂ hEq ↦ by
        have h1 := (blockElem hG v.1).symm.injective hEq
        have h1' : (e (fiberEquiv (assignOf e) v i₁).1).1 =
            (e (fiberEquiv (assignOf e) v i₂).1).1 :=
          congrArg (fun x : vertexBlock m E d v.1 ↦ x.1) h1
        have h2 := e.injective (Subtype.ext h1')
        exact (fiberEquiv (assignOf e) v).injective (Subtype.ext h2), rfl⟩)
  let invOf : BalAssign × (U → Equiv.Perm (Fin (2 * d + 1))) → (Fin s ≃ B) := fun p ↦
    let assign := p.1
    let ρ := p.2
    let f : Fin s → B := fun t ↦
      let v := assign.1 t
      let slot := (fiberEquiv assign v).symm ⟨t, rfl⟩
      let a := blockElem hG v.1 (ρ v slot)
      ⟨a.1, Finset.mem_biUnion.mpr ⟨v.1, v.2, a.2⟩⟩
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun t₁ t₂ hEq ↦ by
        have hv : assign.1 t₁ = assign.1 t₂ := by
          have h1 : owner (f t₁) = assign.1 t₁ :=
            howner_eq (f t₁) (assign.1 t₁) (blockElem hG (assign.1 t₁).1 _).2
          have h2 : owner (f t₂) = assign.1 t₂ :=
            howner_eq (f t₂) (assign.1 t₂) (blockElem hG (assign.1 t₂).1 _).2
          rw [← h1, ← h2, hEq]
        have ha_eq : blockElem hG (assign.1 t₁).1 (ρ (assign.1 t₁)
            ((fiberEquiv assign (assign.1 t₁)).symm ⟨t₁, rfl⟩)) =
            blockElem hG (assign.1 t₁).1 (ρ (assign.1 t₁)
            ((fiberEquiv assign (assign.1 t₁)).symm ⟨t₂, hv.symm⟩)) := by
          apply Subtype.ext
          have hval := congrArg Subtype.val hEq
          dsimp only [f] at hval
          have htrans : ∀ (w : U) (hw : assign.1 t₂ = w),
              (blockElem hG (assign.1 t₂).1 (ρ (assign.1 t₂)
                ((fiberEquiv assign (assign.1 t₂)).symm ⟨t₂, rfl⟩))).1 =
              (blockElem hG w.1 (ρ w ((fiberEquiv assign w).symm ⟨t₂, hw⟩))).1 := by
            intro w hw; subst hw; rfl
          exact hval.trans (htrans (assign.1 t₁) hv.symm)
        have hslot := (ρ (assign.1 t₁)).injective
          ((blockElem hG (assign.1 t₁).1).injective ha_eq)
        exact congrArg Subtype.val ((fiberEquiv assign (assign.1 t₁)).symm.injective hslot),
       by simp [hB_card]⟩)
  let factor : (Fin s ≃ B) ≃ BalAssign × (U → Equiv.Perm (Fin (2 * d + 1))) :=
    { toFun := fun e ↦ (assignOf e, permOf e)
      invFun := invOf
      left_inv := by
        intro e
        ext t
        change ((blockElem hG (owner (e t)).1 ((blockElem hG (owner (e t)).1).symm
          ⟨(e (fiberEquiv (assignOf e) (owner (e t))
            ((fiberEquiv (assignOf e) (owner (e t))).symm ⟨t, rfl⟩)).1).1, _⟩)).1).val = (e t).1.val
        simp
      right_inv := by
        rintro ⟨assign, ρ⟩
        have hassign_eq : assignOf (invOf (assign, ρ)) = assign :=
          Subtype.ext (funext fun t ↦
            howner_eq _ (assign.1 t) (blockElem hG (assign.1 t).1 _).2)
        apply Prod.ext
        · exact hassign_eq
        · funext v
          ext slot
          have hfeq : ∀ (a₁ a₂ : BalAssign) (ha : a₁ = a₂) (s₀ : Fin (2 * d + 1)),
              (fiberEquiv a₁ v s₀).1 = (fiberEquiv a₂ v s₀).1 := fun a₁ a₂ ha s₀ ↦ by
            subst ha; rfl
          have ht_eq := hfeq (assignOf (invOf (assign, ρ))) assign hassign_eq slot
          have hval : (invOf (assign, ρ)
              (fiberEquiv (assignOf (invOf (assign, ρ))) v slot).1).1 =
              (blockElem hG v.1 (ρ v slot)).1 := by
            rw [ht_eq]
            change (blockElem hG (assign.1 (fiberEquiv assign v slot).1).1
              (ρ (assign.1 (fiberEquiv assign v slot).1)
                ((fiberEquiv assign (assign.1 (fiberEquiv assign v slot).1)).symm
                  ⟨(fiberEquiv assign v slot).1, rfl⟩))).1 = _
            have hv_eq : assign.1 (fiberEquiv assign v slot).1 = v := (fiberEquiv assign v slot).2
            have hsimp : ∀ (w : U) (hw : w = v) (x : {t : Fin s // assign.1 t = w})
                (hx : x.1 = (fiberEquiv assign v slot).1),
                (blockElem hG w.1 (ρ w ((fiberEquiv assign w).symm x))).1 =
                  (blockElem hG v.1 (ρ v slot)).1 := by
              intro w hw x hx
              subst hw
              have hx' : x = fiberEquiv assign w slot := Subtype.ext hx
              rw [hx', OrderIso.symm_apply_apply]
            exact hsimp _ hv_eq _ rfl
          have hmem : (invOf (assign, ρ)
              (fiberEquiv (assignOf (invOf (assign, ρ))) v slot).1).1 ∈
              vertexBlock m E d v.1 := hval ▸ (blockElem hG v.1 (ρ v slot)).2
          change ((blockElem hG v.1).symm
            ⟨(invOf (assign, ρ) (fiberEquiv (assignOf (invOf (assign, ρ))) v slot).1).1,
              hmem⟩).val = (ρ v slot).val
          have hsub : (⟨(invOf (assign, ρ)
              (fiberEquiv (assignOf (invOf (assign, ρ))) v slot).1).1, hmem⟩ :
              vertexBlock m E d v.1) = blockElem hG v.1 (ρ v slot) := Subtype.ext hval
          rw [hsub, Equiv.symm_apply_apply] }
  let ValidPerms := {ρ : Equiv.Perm (Fin (2 * d + 1)) // IsValidBlockOrder d ρ}
  have hcard_valid : (Finset.univ.filter (IsValidPrefixFor (k := k) hG U)).card =
      Fintype.card (BalAssign × (U → ValidPerms)) := by
    let mkEquiv : {τ : ActivePrefix (ssActiveCount m E d) s // IsValidPrefixFor hG U τ} →
        (Fin s ≃ B) := fun τ ↦
      Equiv.ofBijective
        (fun t ↦ ⟨τ.1.1 t, by
          change τ.1.1 t ∈ U.biUnion (vertexBlock m E d)
          rw [← τ.2.1]; exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨fun t₁ t₂ h ↦ τ.1.2.1 (congrArg Subtype.val h), by simp [hB_card]⟩)
    let eValid : {τ : ActivePrefix (ssActiveCount m E d) s // IsValidPrefixFor hG U τ} ≃
        BalAssign × (U → ValidPerms) :=
      { toFun := fun τ ↦
          let eτ : Fin s ≃ B := mkEquiv τ
          let p := factor eτ
          (p.1, fun v ↦ ⟨p.2 v, by
            have hsymm_eq : ∀ (x : Fin (2 * d + 1)),
                (τ.1.1 (fiberEquiv p.1 v ((p.2 v).symm x)).1) = (blockElem hG v.1 x).1 := by
              intro x
              have h1 := (p.2 v).apply_symm_apply x
              have hmem_v : τ.1.1 (fiberEquiv p.1 v ((p.2 v).symm x)).1 ∈
                  vertexBlock m E d v.1 := by
                have hown : owner (eτ (fiberEquiv p.1 v ((p.2 v).symm x)).1) = v :=
                  (fiberEquiv p.1 v ((p.2 v).symm x)).2
                have hm := howner_mem (eτ (fiberEquiv p.1 v ((p.2 v).symm x)).1)
                rw [hown] at hm
                exact hm
              have h2 : (blockElem hG v.1).symm
                  ⟨τ.1.1 (fiberEquiv p.1 v ((p.2 v).symm x)).1, hmem_v⟩ = x := h1
              exact congrArg Subtype.val ((blockElem hG v.1).symm_apply_eq.mp h2)
            refine ⟨fun r ↦ ?_, fun j ↦ ?_⟩
            · have hlt := (τ.2.2 v.1 v.2).1
                (fiberEquiv p.1 v ((p.2 v).symm ⟨2 * r.val, by have := r.isLt; omega⟩)).1
                (fiberEquiv p.1 v ((p.2 v).symm ⟨2 * r.val + 1, by have := r.isLt; omega⟩)).1 r
                (hsymm_eq ⟨2 * r.val, by have := r.isLt; omega⟩)
                (hsymm_eq ⟨2 * r.val + 1, by have := r.isLt; omega⟩)
              exact (fiberEquiv p.1 v).lt_iff_lt.mp hlt
            · have hlt := (τ.2.2 v.1 v.2).2
                (fiberEquiv p.1 v ((p.2 v).symm ⟨j.val, by have := j.isLt; omega⟩)).1
                (fiberEquiv p.1 v ((p.2 v).symm ⟨2 * d, by omega⟩)).1 j
                (hsymm_eq ⟨j.val, by have := j.isLt; omega⟩) (hsymm_eq ⟨2 * d, by omega⟩)
              exact (fiberEquiv p.1 v).lt_iff_lt.mp hlt⟩)
        invFun := fun q ↦
          let eτ : Fin s ≃ B := factor.symm (q.1, fun v ↦ (q.2 v).1)
          have hnz : ∀ t : Fin s, ((eτ t).1).val ≠ 0 := by
            intro t
            obtain ⟨v, _, hbv⟩ := Finset.mem_biUnion.mp (eτ t).2
            have hmem := mem_vertexBlock_iff.mp hbv
            have hpos := (vertexBlockList_bounds v.isLt _ hmem).1
            omega
          let τ : ActivePrefix (ssActiveCount m E d) s :=
            ⟨fun t ↦ (eτ t).1, fun t₁ t₂ h ↦ eτ.injective (Subtype.ext h), hnz⟩
          ⟨τ, by
            have hfac : factor eτ = (q.1, fun v ↦ (q.2 v).1) := factor.apply_symm_apply _
            have hassign : (factor eτ).1 = q.1 := congrArg Prod.fst hfac
            have hρ : ∀ v : U, (factor eτ).2 v = (q.2 v).1 := fun v ↦ by
              have := congrArg Prod.snd hfac
              exact congrFun this v
            refine ⟨?_, fun v hvU ↦ ?_⟩
            · ext a
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨t, rfl⟩; exact (eτ t).2
              · intro ha; exact ⟨eτ.symm ⟨a, ha⟩, by simp [τ]⟩
            · let v' : U := ⟨v, hvU⟩
              have hval_slot : ∀ (t : Fin s) (x : Fin (2 * d + 1)),
                  τ.1 t = (blockElem hG v x).1 →
                  ∃ ht : q.1.1 t = v',
                    (fiberEquiv q.1 v').symm ⟨t, ht⟩ = (q.2 v').1.symm x := by
                intro t x ht_eq
                have hmem_v : (eτ t).1 ∈ vertexBlock m E d v := by
                  change τ.1 t ∈ vertexBlock m E d v
                  rw [ht_eq]; exact (blockElem hG v x).2
                have hown : owner (eτ t) = v' := howner_eq (eτ t) v' hmem_v
                have ht_q : q.1.1 t = v' := by
                  have := congrArg (fun a : BalAssign ↦ a.1 t) hassign
                  exact this.symm.trans hown
                refine ⟨ht_q, ?_⟩
                rw [Equiv.eq_symm_apply]
                have h1 := hρ v'
                have hfeq : ∀ (a₁ a₂ : BalAssign) (ha : a₁ = a₂) (s₀ : Fin (2 * d + 1)),
                    (fiberEquiv a₁ v' s₀).1 = (fiberEquiv a₂ v' s₀).1 := fun a₁ a₂ ha s₀ ↦ by
                  subst ha; rfl
                have hslot_t : (fiberEquiv (factor eτ).1 v'
                    ((fiberEquiv q.1 v').symm ⟨t, ht_q⟩)).1 = t := by
                  rw [hfeq _ q.1 hassign]
                  exact congrArg Subtype.val ((fiberEquiv q.1 v').apply_symm_apply ⟨t, ht_q⟩)
                have hmem_slot : (eτ (fiberEquiv (factor eτ).1 v'
                    ((fiberEquiv q.1 v').symm ⟨t, ht_q⟩)).1).1 ∈ vertexBlock m E d v := by
                  rw [hslot_t]; exact hmem_v
                have h2 : (factor eτ).2 v' ((fiberEquiv q.1 v').symm ⟨t, ht_q⟩) = x := by
                  change (blockElem hG v).symm ⟨(eτ (fiberEquiv (factor eτ).1 v'
                    ((fiberEquiv q.1 v').symm ⟨t, ht_q⟩)).1).1, hmem_slot⟩ = x
                  have hsub : (⟨(eτ (fiberEquiv (factor eτ).1 v'
                      ((fiberEquiv q.1 v').symm ⟨t, ht_q⟩)).1).1, hmem_slot⟩ :
                      vertexBlock m E d v) = blockElem hG v x :=
                    Subtype.ext (by dsimp only; rw [hslot_t]; exact ht_eq)
                  rw [hsub, Equiv.symm_apply_apply]
                exact (congrFun (congrArg DFunLike.coe h1) _).symm.trans h2
              refine ⟨fun t₁ t₂ r h1 h2 ↦ ?_, fun t₁ t₂ j h1 h2 ↦ ?_⟩
              · obtain ⟨ht₁, hs₁⟩ := hval_slot t₁ ⟨2 * r.val, by have := r.isLt; omega⟩ h1
                obtain ⟨ht₂, hs₂⟩ := hval_slot t₂ ⟨2 * r.val + 1, by have := r.isLt; omega⟩ h2
                have hlt_slot : (fiberEquiv q.1 v').symm ⟨t₁, ht₁⟩ <
                    (fiberEquiv q.1 v').symm ⟨t₂, ht₂⟩ := by
                  rw [hs₁, hs₂]; exact (q.2 v').2.1 r
                exact (fiberEquiv q.1 v').symm.lt_iff_lt.mp hlt_slot
              · obtain ⟨ht₁, hs₁⟩ := hval_slot t₁ ⟨j.val, by have := j.isLt; omega⟩ h1
                obtain ⟨ht₂, hs₂⟩ := hval_slot t₂ ⟨2 * d, by omega⟩ h2
                have hlt_slot : (fiberEquiv q.1 v').symm ⟨t₁, ht₁⟩ <
                    (fiberEquiv q.1 v').symm ⟨t₂, ht₂⟩ := by
                  rw [hs₁, hs₂]; exact (q.2 v').2.2 j
                exact (fiberEquiv q.1 v').symm.lt_iff_lt.mp hlt_slot⟩
        left_inv := by
          rintro ⟨τ, hτ⟩
          apply Subtype.ext
          apply Subtype.ext
          funext t
          dsimp only
          have h := factor.symm_apply_apply (mkEquiv ⟨τ, hτ⟩)
          exact congrArg (fun e ↦ (e t).1) h
        right_inv := by
          rintro ⟨assign, ρ⟩
          have hfac := factor.apply_symm_apply (assign, fun v ↦ (ρ v).1)
          have hmk : ∀ (τ : {τ : ActivePrefix (ssActiveCount m E d) s // IsValidPrefixFor hG U τ}),
              (∀ t, τ.1.1 t = (factor.symm (assign, fun v ↦ (ρ v).1) t).1) →
              mkEquiv τ = factor.symm (assign, fun v ↦ (ρ v).1) := fun τ h ↦
            Equiv.ext fun t ↦ Subtype.ext (h t)
          apply Prod.ext
          · dsimp only
            rw [hmk _ fun _ ↦ rfl]
            exact congrArg Prod.fst hfac
          · funext v
            apply Subtype.ext
            dsimp only
            rw [hmk _ fun _ ↦ rfl]
            exact congrFun (congrArg Prod.snd hfac) v }
    have hc := Fintype.card_congr eValid
    simpa [Fintype.card_subtype] using hc
  have hfac_card : Fintype.card (Fin s ≃ B) =
      Fintype.card BalAssign * (Nat.factorial (2 * d + 1)) ^ k := by
    have hc := Fintype.card_congr factor
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_coe, hU_card] at hc
    exact hc
  have hB_equiv : (Fin s ≃ B) ≃ Equiv.Perm (Fin s) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp [hB_card]))
  have hs_fact : Fintype.card (Fin s ≃ B) = Nat.factorial s := by
    rw [Fintype.card_congr hB_equiv, Fintype.card_perm, Fintype.card_fin]
  have hvp_card : Fintype.card ValidPerms = (Finset.univ.filter (IsValidBlockOrder d)).card :=
    Fintype.card_subtype _
  rw [hcard_valid, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, hU_card, hvp_card]
  calc Fintype.card BalAssign * (Finset.univ.filter (IsValidBlockOrder d)).card ^ k *
        ((2 * d + 1) * 2 ^ d) ^ k
      = Fintype.card BalAssign *
          ((Finset.univ.filter (IsValidBlockOrder d)).card * ((2 * d + 1) * 2 ^ d)) ^ k := by
        rw [mul_assoc, ← mul_pow]
    _ = Fintype.card BalAssign * (Nat.factorial (2 * d + 1)) ^ k := by
        rw [card_isValidBlockOrder_mul d]
    _ = Nat.factorial s := hfac_card.symm.trans hs_fact

/-- Exact minimum-prefix coefficient identity (`s_min = k * (2 * d + 1) < ssActiveCount m E d`):
`ssPrefixCoeff m E d k s_min * ((2 * d + 1) * 2 ^ d) ^ k = s_min! * cardIndepSets m E k`. -/
theorem ssPrefixCoeff_min_mul {m : ℕ} {E : List (ℕ × ℕ)} {d k : ℕ}
    (hG : ValidGraph m E d) (hs_lt : ssMinPrefix d k < ssActiveCount m E d) :
    ssPrefixCoeff m E d k (ssMinPrefix d k) * ((2 * d + 1) * 2 ^ d) ^ k =
      Nat.factorial (ssMinPrefix d k) * cardIndepSets m E k := by
  classical
  let s := ssMinPrefix d k
  let IS := Finset.univ.filter fun U : Finset (Fin m) ↦ U.card = k ∧ IsIndepSet m E U
  have hpart : ssPrefixCoeff m E d k s =
      ∑ U ∈ IS, (Finset.univ.filter (IsValidPrefixFor (k := k) hG U)).card := by
    rw [ssPrefixCoeff_eq_card_filter, ← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun x _ ↦ x.2) ?_ ?_ ?_
    · rintro ⟨U, τ⟩ hx
      simp only [Finset.mem_sigma, IS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ss_sufficient hG hs_lt hx.1.1 hx.1.2 hx.2⟩
    · rintro ⟨U₁, τ₁⟩ hx₁ ⟨U₂, τ₂⟩ hx₂ hEq
      dsimp only at hEq
      subst hEq
      simp only [Finset.mem_sigma, IS, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hU_eq : U₁ = U₂ := by
        ext v
        have hmem_iff : ∀ (U : Finset (Fin m)),
            Finset.univ.image τ₁.1 = U.biUnion (vertexBlock m E d) →
            (v ∈ U ↔ (⟨1 + v.val, by have := v.isLt; simp only [ssActiveCount_eq]; omega⟩ :
              Fin (ssActiveCount m E d)) ∈ Finset.univ.image τ₁.1) := by
          intro U hImg
          rw [hImg, Finset.mem_biUnion]
          constructor
          · intro hv
            refine ⟨v, hv, mem_vertexBlock_iff.mpr ?_⟩
            rw [vertexBlockList_eq]
            exact List.mem_append_right _ (List.mem_singleton_self _)
          · rintro ⟨w, hwU, hwv⟩
            have hmem := mem_vertexBlock_iff.mp hwv
            simp only [vertexBlockList_eq, vertexPairs_eq, List.mem_append, List.mem_flatMap,
              List.mem_map, List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil,
              or_false] at hmem
            rcases hmem with ⟨_, (⟨e, _, rfl⟩ | ⟨q, _, rfl⟩), hp⟩ | hEq
            · split_ifs at hp <;> rcases hp with h | h <;> have := v.isLt <;> omega
            · rcases hp with h | h <;> have := v.isLt <;> omega
            · have hvw : v = w := Fin.ext (by omega)
              exact hvw ▸ hwU
        rw [hmem_iff U₁ hx₁.2.1, ← hmem_iff U₂ hx₂.2.1]
      subst hU_eq; rfl
    · intro τ hτ
      have hgood := (Finset.mem_filter.mp hτ).2
      obtain ⟨U, hU_card, hU_ind, hsub, hord⟩ := ss_necessary hG hgood
      have hbi_card : (U.biUnion (vertexBlock m E d)).card = s := by
        rw [Finset.card_biUnion (fun v₁ hv₁ v₂ hv₂ hne ↦
          vertexBlock_disjoint_of_isIndepSet hG hU_ind hv₁ hv₂ hne)]
        simp [vertexBlock_card hG, hU_card, s, ssMinPrefix_eq]
      have himg_card : (Finset.univ.image τ.1).card = s := by
        rw [Finset.card_image_of_injective _ τ.2.1]; simp
      have hImg : Finset.univ.image τ.1 = U.biUnion (vertexBlock m E d) :=
        (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      refine ⟨⟨U, τ⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, IS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hU_card, hU_ind⟩, hImg, hord⟩
  rw [hpart, Finset.sum_mul]
  calc ∑ U ∈ IS, (Finset.univ.filter (IsValidPrefixFor (k := k) hG U)).card *
          ((2 * d + 1) * 2 ^ d) ^ k
      = ∑ _U ∈ IS, Nat.factorial s := by
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        have h := (Finset.mem_filter.mp hU).2
        exact card_validPrefixFor_mul hG h.1 h.2
    _ = Nat.factorial s * cardIndepSets m E k := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm, cardIndepSets_eq_card_filter]

/-- Master exact natural-number recovery of `cardIndepSets m E k` from the `D + 1` Saban–Sethuraman
RSD queries `M = 0, …, D`, where `D = ssActiveCount m E d - 1 - ssMinPrefix d k`. -/
theorem sabanSethuraman_recover_indepSets {m : ℕ} {E : List (ℕ × ℕ)} {d k : ℕ}
    (hG : ValidGraph m E d) (hs_lt : ssMinPrefix d k < ssActiveCount m E d) :
    let D := ssActiveCount m E d - 1 - ssMinPrefix d k
    let M₀ := ssBaseDummy E k
    let L : ℕ → ℕ := fun j ↦ rsdLotteryEntry (isRsdProfileTable m E d k j, 0, 0)
    let pos := ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 0),
      D.choose j * (L j / Nat.factorial (M₀ + j))
    let neg := ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 1),
      D.choose j * (L j / Nat.factorial (M₀ + j))
    ((pos - neg) * ((2 * d + 1) * 2 ^ d) ^ k) /
      (Nat.factorial D * Nat.factorial (ssMinPrefix d k)) =
      cardIndepSets m E k := by
  intro D M₀ L pos neg
  let A_cnt := ssActiveCount m E d
  let s_min := ssMinPrefix d k
  let a : ℕ → ℕ := fun r ↦ ssPrefixCoeff m E d k (A_cnt - 1 - r)
  have hL : ∀ j ≤ D, L j = ∑ r ∈ Finset.range (D + 1), a r * Nat.factorial (r + M₀ + j) := by
    intro j _
    dsimp only [L]
    rw [rsdLotteryEntry_isRsdProfileTable_eq]
    have hzero : ∀ s ∈ Finset.range A_cnt, s < s_min →
        ssPrefixCoeff m E d k s * Nat.factorial (A_cnt - 1 - s + M₀ + j) = 0 := by
      intro s _ hs; rw [ssPrefixCoeff_eq_zero_of_lt hG hs, zero_mul]
    have hfilt : ∑ s ∈ Finset.range A_cnt,
          ssPrefixCoeff m E d k s * Nat.factorial (A_cnt - 1 - s + M₀ + j) =
        ∑ s ∈ (Finset.range A_cnt).filter (fun s ↦ s_min ≤ s),
          ssPrefixCoeff m E d k s * Nat.factorial (A_cnt - 1 - s + M₀ + j) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range A_cnt) (fun s ↦ s_min ≤ s)]
      have h0 : ∑ s ∈ (Finset.range A_cnt).filter (fun s ↦ ¬s_min ≤ s),
          ssPrefixCoeff m E d k s * Nat.factorial (A_cnt - 1 - s + M₀ + j) = 0 :=
        Finset.sum_eq_zero fun s hs ↦
          hzero s (Finset.mem_filter.mp hs).1 (by have := (Finset.mem_filter.mp hs).2; omega)
      omega
    rw [hfilt]
    refine Finset.sum_bij (fun s _ ↦ A_cnt - 1 - s) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hsA, hsmin⟩ := Finset.mem_filter.mp hs
      have := Finset.mem_range.mp hsA
      exact Finset.mem_range.mpr (by dsimp only [D, A_cnt, s_min]; omega)
    · intro s₁ hs₁ s₂ hs₂ hEq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hs₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hs₂).1
      omega
    · intro r hr
      have hr_lt := Finset.mem_range.mp hr
      refine ⟨A_cnt - 1 - r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        dsimp only [D, A_cnt, s_min] at hr_lt ⊢; omega⟩, by omega⟩
    · intro s hs
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
      dsimp only [a]
      rw [show A_cnt - 1 - (A_cnt - 1 - s) = s by omega]
  have hdiff : pos - neg = Nat.factorial D * a D :=
    finDiff_factorial_poly_recovery D M₀ a L hL
  have haD : a D = ssPrefixCoeff m E d k s_min := by
    dsimp only [a, D, A_cnt, s_min]
    congr 1; omega
  rw [hdiff, haD, mul_assoc, ssPrefixCoeff_min_mul hG hs_lt]
  have hrearr : Nat.factorial D * (Nat.factorial s_min * cardIndepSets m E k) =
      cardIndepSets m E k * (Nat.factorial D * Nat.factorial s_min) := by ring
  rw [hrearr, Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos D) (Nat.factorial_pos s_min))]

/-- Master combinatorial recovery of `ZeroOnePermanent A` from Saban–Sethuraman RSD queries on the
line graph `(lineGraphVerts A, lineGraphEdges (lineGraphVerts A))`. -/
theorem sabanSethuraman_recover_zeroOnePermanent (A : List (List Bool)) :
    let n := A.length
    let V := lineGraphVerts A
    let E := lineGraphEdges V
    let d := 2 * (n - 1)
    let A_cnt := ssActiveCount V.length E d
    let s_min := ssMinPrefix d n
    let D := A_cnt - 1 - s_min
    let M₀ := ssBaseDummy E n
    let L : ℕ → ℕ := fun j ↦ rsdLotteryEntry (isRsdProfileTable V.length E d n j, 0, 0)
    let pos := ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 0),
      D.choose j * (L j / Nat.factorial (M₀ + j))
    let neg := ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 1),
      D.choose j * (L j / Nat.factorial (M₀ + j))
    (if s_min < A_cnt then
      ((pos - neg) * ((2 * d + 1) * 2 ^ d) ^ n) / (Nat.factorial D * Nat.factorial s_min)
     else 0) = ZeroOnePermanent A := by
  intro n V E d A_cnt s_min D M₀ L pos neg
  rw [← cardIndepSets_lineGraph_eq_zeroOnePermanent A]
  have hG : ValidGraph V.length E d := lineGraph_valid A
  split_ifs with hlt
  · exact sabanSethuraman_recover_indepSets hG hlt
  · exact (cardIndepSets_eq_zero_of_activeCount_le hG
      (by dsimp only [s_min, A_cnt, n] at hlt; omega)).symm

end Papers.arxiv_2405_14316

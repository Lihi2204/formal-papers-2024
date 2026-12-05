module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case1Lambda

/-!
# Case `1Λ'` ($\Lambda'$, $\Lambda'_2$)

Formalization of Case `1Λ'` of Alice's winning $4$-coloring strategy on $P_4 \square P_n$
(`arXiv:2412.17668v1`, Section 3, Figure 3): Bob colors a vertex of column `sp.col - 2`
(not a single-column block), `sp.col - 1`, `sp.col`, or `sp.col + 1` of an active $\Lambda'$ or
$\Lambda'_2$ configuration `sp`.

## Main declarations

- `case1_lambdaPrime`

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3, Case `1Λ'` (Figure 3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-- Downgrading `.LP` → `.L` or `.LP2` → `.L2` when Bob colors a doctor `(r0, sp.col + 1)` or
`(r2, sp.col + 1)` of `(r1, sp.col + 1)` and Alice colors `(r1, sp.col + 1)` with a color distinct
from `b`. -/
private lemma case1_lambdaPrime_downgrade {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoD : ∀ sp ∈ specials, sp.kind = .D → ¬ sp.HitsCase1 c vB)
    (hnoDP : ∀ sp ∈ specials, (sp.kind = .DP ∨ sp.kind = .DP2) → ¬ sp.HitsCase1 c vB)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .LP ∨ sp.kind = .LP2)
    (hvB_col : (vB.2 : ℤ) = (sp.col : ℤ) + 1)
    (hvB_row : vB.1 = flipRow sp.hflip 0 ∨ vB.1 = flipRow sp.hflip 2) :
    AliceRestores (Function.update c vB (some aB)) := by
  classical
  have hkl : sp.kind.IsLambda := hk.elim (fun h1 ↦ by simp [h1]) (fun h2 ↦ by simp [h2])
  obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2, _, _, _⟩ :=
    lambda_common_valid hkl (h.validSpecials hm)
  obtain ⟨hbLP, _, _, hp0, hp1, hp2, hp3, hnd_p1⟩ := lambdaPrime_valid_p1 h hm hk
  let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
  let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
  let j1 : Fin n := ⟨sp.col + 1, by omega⟩
  have hj1_v : (j1 : ℤ) = (sp.col : ℤ) + 1 := by simp [j1, Nat.cast_add]
  have hvB_j : vB.2 = j1 := Fin.ext (by dsimp [j1]; omega)
  let c₁ := Function.update c vB (some aB)
  have hfr_inj : ∀ {i k : Fin 4}, flipRow sp.hflip i = flipRow sp.hflip k → i = k :=
    fun h' ↦ (flipRow_inj sp.hflip).mp h'
  have hvB_ne_A : vB ≠ (r1, j1) := fun h' ↦ by
    have hr := (Prod.mk.inj h').1
    rcases hvB_row with h0' | h2'
    · have := hfr_inj (h0'.symm.trans hr); simp at this
    · have := hfr_inj (h2'.symm.trans hr); simp at this
  obtain ⟨aA, haA_ne_B, haA_ne_b, haA_ne_p2⟩ :=
    exists_color_ne_three aB b ((colAt c r1 ((sp.col : ℤ) + 2)).getD b)
  have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ (r1, j1) aA := by
    rw [isLegalColorMove_grid_flip_iff sp.hflip true]
    refine ⟨?_, fun r' hr' ↦ ?_, ?_, ?_⟩
    · rw [colAt_fin]; dsimp [c₁]
      rw [Function.update_of_ne hvB_ne_A.symm, ← colAt_fin c, hj1_v]; exact hp1
    · rw [colAt_fin]; dsimp [c₁]
      by_cases heq : (flipRow sp.hflip r', j1) = vB
      · rw [heq, Function.update_self]; exact fun h' ↦ haA_ne_B (Option.some.inj h').symm
      · rw [Function.update_of_ne heq, ← colAt_fin c, hj1_v]
        rcases fin4_eq_cases r' with rfl | rfl | rfl | rfl
        · rw [hp0]; simp
        · simp at hr'
        · rw [hp2]; simp
        · simp [pathGraph_adj] at hr'
    · rw [colAt_update]; split_ifs with h'
      · have := h'.2; simp [hj1_v] at this; omega
      · rw [show (j1 : ℤ) - stepDir true = (sp.col : ℤ) by simp [hj1_v], h1]; simp
    · rw [colAt_update]; split_ifs with h'
      · have := h'.2; simp [hj1_v] at this; omega
      · rw [show (j1 : ℤ) + stepDir true = (sp.col : ℤ) + 2 by simp [hj1_v]; omega]
        intro h'; exact haA_ne_p2 (by dsimp [r1]; rw [h']; rfl)
  let c₂ := Function.update c₁ (r1, j1) (some aA)
  have hc₂_prop := (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hext := case1_ext_of_two_moves hB hA
  have hdocs_p1 : docs (r1, j1) = some ((r0, j1), (r2, j1)) ∨
      docs (r1, j1) = some ((r2, j1), (r0, j1)) := by
    rcases hk with hlp | hlp2
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hds⟩ :=
        (SpecialConfig.valid_LP_iff hlp).mp (h.validSpecials hm)
      exact hds
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hds⟩ :=
        (SpecialConfig.valid_LP2_iff hlp2).mp (h.validSpecials hm)
      exact hds
  have hvd₁ : ValidDoctorMap c₂ (cleanDocs c₂ docs) := by
    refine validDoctorMap_cleanDocs_of_extend hc₂_prop hext h.validDocs fun q x₁ x₂ hq hns ↦ ?_
    obtain ⟨_, _, _, _, hx₁, hx₂, _, _⟩ := h.validDocs.1 q x₁ x₂ hq
    have hq_ne : q ≠ (r1, j1) := fun h' ↦ hns (isSafeVertex_of_isSome (by
      rw [h']; dsimp [c₂]; rw [Function.update_self]; rfl))
    have hnotA : ∀ x, (x = x₁ ∨ x = x₂) → x ≠ (r1, j1) := fun x hx h' ↦
      hnd_p1 ⟨q, x₁, x₂, hq, h' ▸ hx⟩
    have hnotB : ∀ x, (x = x₁ ∨ x = x₂) → x ≠ vB := fun x hx h' ↦ by
      have hvB_eq : vB = (r0, j1) ∨ vB = (r2, j1) :=
        hvB_row.imp (fun h0' ↦ Prod.ext h0' hvB_j) (fun h2' ↦ Prod.ext h2' hvB_j)
      rcases hdocs_p1 with hd | hd
      · refine hq_ne (h.validDocs.2 q (r1, j1) x₁ x₂ (r0, j1) (r2, j1) hq hd ?_)
        rcases hvB_eq with hv0 | hv2 <;> rcases hx with rfl | rfl <;> simp_all
      · refine hq_ne (h.validDocs.2 q (r1, j1) x₁ x₂ (r2, j1) (r0, j1) hq hd ?_)
        rcases hvB_eq with hv0 | hv2 <;> rcases hx with rfl | rfl <;> simp_all
    exact ⟨by dsimp [c₂, c₁]
              rw [Function.update_of_ne (hnotA x₁ (Or.inl rfl)),
                Function.update_of_ne (hnotB x₁ (Or.inl rfl))]; exact hx₁,
      by dsimp [c₂, c₁]
         rw [Function.update_of_ne (hnotA x₂ (Or.inr rfl)),
           Function.update_of_ne (hnotB x₂ (Or.inr rfl))]; exact hx₂⟩
  let sp_new : SpecialConfig := { sp with kind := if sp.kind = .LP then .L else .L2 }
  have hsp_col : sp_new.col = sp.col := rfl
  have hsp_new_kl : sp_new.kind.IsLambda := by
    rcases hk with h1' | h1' <;> simp [sp_new, h1']
  have hsp_new_sc : sp_new.sickCoord = sp.sickCoord := by
    rw [sp_new.sickCoord_of_isLambda hsp_new_kl, sp.sickCoord_of_isLambda hkl]
  have hcol_unch : ∀ (r : Fin 4) (k : ℤ), k ≠ (sp.col : ℤ) + 1 → colAt c₂ r k = colAt c r k :=
    fun r k hk' ↦ colAt_eq_of_ne_col (by omega) (by dsimp [j1]; omega)
  have hsp_new_valid : sp_new.Valid c₂ (cleanDocs c₂ docs) := by
    have hcp1 : colAt c₂ r1 ((sp.col : ℤ) + 1) = some aA := by
      rw [← hj1_v, colAt_fin]; dsimp [c₂]; rw [Function.update_self]
    rcases hk with hlp | hlp2
    · obtain ⟨hb', a', b', hab', h0', h2', h3', h1', hemp', hm1', hm3', hd1', hd0', hd2',
        hm0', hm2', _, _, _, _, _, _⟩ := (SpecialConfig.valid_LP_iff hlp).mp (h.validSpecials hm)
      have hb_eq : b' = b := Option.some.inj (h3'.symm.trans h3)
      rw [SpecialConfig.valid_L_iff (by simp [sp_new, hlp])]
      refine ⟨⟨by omega, by omega⟩, a', b', hab',
        (hcol_unch _ _ (by omega)).trans h0', (hcol_unch _ _ (by omega)).trans h2',
        (hcol_unch _ _ (by omega)).trans h3', (hcol_unch _ _ (by omega)).trans h1',
        fun r ↦ (hcol_unch _ _ (by omega)).trans (hemp' r),
        (hcol_unch _ _ (by omega)).trans hm1', (hcol_unch _ _ (by omega)).trans hm3',
        fun hd ↦ hd1' (isDoctor_cleanDocs_imp hd), fun hd ↦ hd0' (isDoctor_cleanDocs_imp hd),
        fun hd ↦ hd2' (isDoctor_cleanDocs_imp hd),
        (hcol_unch _ _ (by omega)).trans hm0', (hcol_unch _ _ (by omega)).trans hm2',
        aA, hb_eq ▸ haA_ne_b, hcp1⟩
    · obtain ⟨hb', a', b', hab', h0', h2', h3', h1', hemp', hm1', hm3', hd1', hd0', hd2',
        hne3', hcol2', _, _, _, _, _, _⟩ :=
        (SpecialConfig.valid_LP2_iff hlp2).mp (h.validSpecials hm)
      have hb_eq : b' = b := Option.some.inj (h3'.symm.trans h3)
      rw [SpecialConfig.valid_L2_iff (by simp [sp_new, hlp2])]
      refine ⟨⟨by omega, by omega⟩, a', b', hab',
        (hcol_unch _ _ (by omega)).trans h0', (hcol_unch _ _ (by omega)).trans h2',
        (hcol_unch _ _ (by omega)).trans h3', (hcol_unch _ _ (by omega)).trans h1',
        fun r ↦ (hcol_unch _ _ (by omega)).trans (hemp' r),
        (hcol_unch _ _ (by omega)).trans hm1', (hcol_unch _ _ (by omega)).trans hm3',
        fun hd ↦ hd1' (isDoctor_cleanDocs_imp hd), fun hd ↦ hd0' (isDoctor_cleanDocs_imp hd),
        fun hd ↦ hd2' (isDoctor_cleanDocs_imp hd),
        fun he3 ↦ hne3' (fun r ↦ (hcol_unch _ _ (by omega)).symm.trans (he3 r)),
        hcol2'.imp
          (fun ⟨h0m, e', hea, h2m⟩ ↦ ⟨(hcol_unch _ _ (by omega)).trans h0m, e', hea,
            (hcol_unch _ _ (by omega)).trans h2m⟩)
          (fun ⟨h2m, e', hea, h0m⟩ ↦ ⟨(hcol_unch _ _ (by omega)).trans h2m, e', hea,
            (hcol_unch _ _ (by omega)).trans h0m⟩),
        aA, hb_eq ▸ haA_ne_b, hcp1⟩
  have hother_surv : ∀ q ∈ specials, ¬ (q.kind.IsLambda ∧ q.col = sp.col) →
      q.Valid c₂ (cleanDocs c₂ docs) ∨ DeltaDissolvable c₂ (cleanDocs c₂ docs) q := by
    intro q hqm hqne
    have hres := specialConfig_survives_of_disjoint h hc₂_prop hext
      (fun v x hdv hns ↦ (cleanDocs_eq_some_iff c₂ docs v x.1 x.2).mpr ⟨hns, hdv⟩)
      (fun _ _ hd ↦ isDoctor_cleanDocs_imp hd) hqm
      (fun r k hc0 hc2 ↦ by
        have hmem : (r, k) = vB ∨ (r, k) = (r1, j1) := by
          by_contra hnot; push Not at hnot
          have h' : Function.update (Function.update c vB (some aB)) (r1, j1) (some aA) (r, k) =
              c (r, k) := by
            rw [Function.update_of_ne hnot.2, Function.update_of_ne hnot.1]
          rw [h', hc0] at hc2; simp at hc2
        exact lambda_other_miss h hm hkl hqm hqne (hnoD q hqm) (hnoDP q hqm)
          (Or.inr (Or.inr (Or.inr ⟨hk, hvB_col⟩)))
          (Or.inr (Or.inr ⟨hk, hvB_col, rfl, hj1_v⟩)) hmem)
      (fun hqk _ hne3 _ _ ↦ by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he3', _, _⟩ :=
          (SpecialConfig.valid_D_iff hqk).mp (h.validSpecials hqm)
        exfalso; refine hne3 fun r ↦ ?_
        have hne_col : (q.col : ℤ) + 3 ≠ (sp.col : ℤ) + 1 := fun h' ↦
          not_colEmpty_of_colAt_eq_some hp3 (h' ▸ he3')
        rw [hcol_unch r _ hne_col]; exact he3' r)
    rcases hres with h1' | h2' | ⟨hqk, hne3, _⟩
    · exact Or.inl h1'
    · exact Or.inr h2'
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he3', _, _⟩ :=
        (SpecialConfig.valid_D_iff hqk).mp (h.validSpecials hqm)
      exfalso; refine hne3 fun r ↦ ?_
      have hne_col : (q.col : ℤ) + 3 ≠ (sp.col : ℤ) + 1 := fun h' ↦
        not_colEmpty_of_colAt_eq_some hp3 (h' ▸ he3')
      rw [hcol_unch r _ hne_col]; exact he3' r
  let S₁ : List SpecialConfig :=
    sp_new :: specials.filter (fun q ↦ decide (¬ (q.kind.IsLambda ∧ q.col = sp.col)))
  have hnot_border_j1 : ∀ isR : Bool, ¬ IsBorderInDir c₂ j1 isR := fun isR hbr ↦ by
    cases isR
    · exact not_colEmpty_of_colAt_eq_some (colAt_mono hext h0)
        (by rw [show (sp.col : ℤ) = (j1 : ℤ) - 1 by omega]; exact hbr.2.2)
    · refine lambdaPrime_not_rightBorder_jp1 h (hb := ⟨hb.1, hbLP⟩) hp0 hp1 hp2 ?_
      exact ⟨Or.inl (not_colEmpty_of_colAt_eq_some (hj1_v ▸ hp3)),
        hbr.2.1, colEmpty_of_ext_rev hext hbr.2.2.1,
        fun ⟨_, he⟩ ↦ not_colEmpty_of_colAt_eq_some h0 (by simpa [hj1_v] using he)⟩
  refine aliceRestores_of_step h hB hA (cleanDocs c₂ docs) S₁ hvd₁
    (fun v hv ↦ by
      obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hv
      exact InBlock.mono hext (h.sound_inBlock
        (by simp [((cleanDocs_eq_some_iff c₂ docs v x₁ x₂).mp hx).2])))
    (fun q hqm ↦ by
      simp only [S₁, List.mem_cons, List.mem_filter, decide_eq_true_eq] at hqm
      rcases hqm with rfl | ⟨hqm', hqne⟩
      · exact Or.inl hsp_new_valid
      · exact hother_surv q hqm' hqne)
    (fun r k hbk ↦ by
      rcases h.block_status r hbk with hs | hsd | ⟨q, hqm, hsc⟩
      · exact Or.inl (hs.mono hc₂_prop hext)
      · by_cases hs₂ : IsSafeVertex c₂ (r, k)
        · exact Or.inl hs₂
        · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsd
          exact Or.inr (Or.inl (by
            rw [isSoundVertex_iff, (cleanDocs_eq_some_iff c₂ docs (r, k) x.1 x.2).mpr ⟨hs₂, hx⟩]
            rfl))
      · by_cases hqeq : q.kind.IsLambda ∧ q.col = sp.col
        · obtain ⟨_, hqsc⟩ := lambda_same_col_hflip hkl (h.validSpecials hm)
            hqeq.1 (h.validSpecials hqm) hqeq.2
          exact Or.inr (Or.inr ⟨sp_new, List.mem_cons_self,
            hsp_new_sc.trans (hqsc.symm.trans hsc)⟩)
        · exact Or.inr (Or.inr ⟨q, by
            simp only [S₁, List.mem_cons, List.mem_filter, decide_eq_true_eq]
            exact Or.inr ⟨hqm, hqeq⟩, hsc⟩))
    (fun r k hmod hnb ↦ False.elim (hnb (Or.inl (by
      have hkj : k = j1 := hmod.elim (fun h1' ↦ h1'.trans hvB_j) id
      rw [hkj]; exact not_colEmpty_of_colAt_eq_some (hj1_v ▸ hp3)))))
    (fun r k x _ _ _ hd hns ↦ (cleanDocs_eq_some_iff c₂ docs (r, k) x.1 x.2).mpr ⟨hns, hd⟩)
    (fun _ _ _ _ _ hd ↦ isDoctor_cleanDocs_imp hd)
    (fun k hmod hrb ↦ False.elim (hnot_border_j1 true
      ((hmod.elim (fun h1' ↦ h1'.trans hvB_j) id) ▸ hrb)))
    (fun k hmod hlb ↦ False.elim (hnot_border_j1 false
      ((hmod.elim (fun h1' ↦ h1'.trans hvB_j) id) ▸ hlb)))
    (fun k hmod hlb ↦ False.elim (hnot_border_j1 false
      ((hmod.elim (fun h1' ↦ h1'.trans hvB_j) id) ▸ hlb)))
    (fun k _ _ _ q hqm hkl' hcol' ↦ by
      by_cases hqeq : q.kind.IsLambda ∧ q.col = sp.col
      · exact ⟨sp_new, List.mem_cons_self, hsp_new_kl, hqeq.2.symm.trans hcol'⟩
      · exact ⟨q, by
          simp only [S₁, List.mem_cons, List.mem_filter, decide_eq_true_eq]
          exact Or.inr ⟨hqm, hqeq⟩, hkl', hcol'⟩)

/-- **Case `1Λ'`** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex of column `sp.col - 2`
(not a single-column block), `sp.col - 1`, `sp.col`, or `sp.col + 1` of an active $\Lambda'$ or
$\Lambda'_2$ configuration `sp`. -/
theorem case1_lambdaPrime {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoD : ∀ sp ∈ specials, sp.kind = .D → ¬ sp.HitsCase1 c vB)
    (hnoDP : ∀ sp ∈ specials, (sp.kind = .DP ∨ sp.kind = .DP2) → ¬ sp.HitsCase1 c vB)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .LP ∨ sp.kind = .LP2)
    (hhit : sp.HitsCase1 c vB) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hkl : sp.kind.IsLambda := hk.elim (fun h1 ↦ by simp [h1]) (fun h2 ↦ by simp [h2])
  have hhit' : (vB.2 : ℤ) = (sp.col : ℤ) + 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ) ∨
      (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨
      ((vB.2 : ℤ) = (sp.col : ℤ) - 2 ∧ ¬ IsSingleColBlock c vB.2) :=
    hk.elim (fun h1 ↦ (SpecialConfig.hitsCase1_LP_iff h1).mp hhit)
      (fun h2 ↦ (SpecialConfig.hitsCase1_LP2_iff h2).mp hhit)
  rcases hhit' with hBp1 | hBj0 | hBm1 | hBm2
  · obtain ⟨hb, _, _, _, h0, h2, _, h1, hemp, _, _, _, _, _, _, _, _⟩ :=
      lambda_common_valid hkl (h.validSpecials hm)
    obtain ⟨hbLP, _, _, _, _, _, hp3, hnd_p1⟩ := lambdaPrime_valid_p1 h hm hk
    let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
    let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
    let j1 : Fin n := ⟨sp.col + 1, by omega⟩
    have hj1_v : (j1 : ℤ) = (sp.col : ℤ) + 1 := by simp [j1, Nat.cast_add]
    have hvB_j : vB.2 = j1 := Fin.ext (by dsimp [j1]; omega)
    have hvn := hB.1; rw [← Prod.eta vB, hvB_j] at hvn
    have hrow : vB.1 = r0 ∨ vB.1 = r1 ∨ vB.1 = r2 := by
      rw [← flipRow_flipRow sp.hflip vB.1] at hvn ⊢
      rcases fin4_eq_cases (flipRow sp.hflip vB.1) with hr | hr | hr | hr <;> rw [hr] at hvn ⊢
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rw [← colAt_fin c, hj1_v, hp3] at hvn; cases hvn
    rcases hrow with hvr0 | hvr1 | hvr2
    · exact case1_lambdaPrime_downgrade h hB hnoD hnoDP hm hk hBp1 (Or.inl hvr0)
    · -- Bob colors `(r1, j + 1)`; Alice colors sick vertex `(r2, j - 1)` and merges.
      let jm1 : Fin n := ⟨sp.col - 1, by omega⟩
      let j0 : Fin n := ⟨sp.col, by omega⟩
      have hjm1_v : (jm1 : ℤ) = (sp.col : ℤ) - 1 := by dsimp [jm1]; omega
      have hj0_v : (j0 : ℤ) = (sp.col : ℤ) := rfl
      have hc_jm1 : ∀ r : Fin 4, c (r, jm1) = none := fun r ↦ by
        rw [← colAt_fin c, hjm1_v]; exact hemp r
      have hne_m1 : ∀ r : Fin 4, (r, jm1) ≠ vB := fun _ h' ↦ by
        have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [jm1] at this; omega
      let c₁ := Function.update c vB (some aB)
      obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none (c := c₁)
        (by dsimp [c₁]; rw [Function.update_of_ne (hne_m1 r2)]; exact hc_jm1 r2)
        ⟨(r3, jm1), boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip),
          by dsimp [c₁]; rw [Function.update_of_ne (hne_m1 r3)]; exact hc_jm1 r3⟩
      let c₂ := Function.update c₁ (r2, jm1) (some aA)
      have hext := case1_ext_of_two_moves hB hA
      have hvB_nd : ¬ IsDoctor docs vB := by
        rw [show vB = (r1, j1) from Prod.ext hvr1 hvB_j]; exact hnd_p1
      exact lambda_merge_one_patient h hm hkl (hb := hb) hB hA hnoD hnoDP
        (Or.inr (Or.inr (Or.inr ⟨hk, hBp1, hvr1⟩))) (Or.inl hjm1_v)
        hvB_nd (not_isDoctor_of_lambda_cols h hm hkl (Or.inr (Or.inl hjm1_v)))
        (not_colEmpty_of_colAt_eq_some (by rw [← hjm1_v, colAt_fin, Function.update_self])) false
        (isSafeVertex_of_isSome (by dsimp; rw [Function.update_self]; rfl))
        (fun h' ↦ by have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [jm1, j0] at this; omega)
        (boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip))
        (boxProd_adj_horiz_step r1 (Or.inl (by dsimp [jm1, j0]; omega)))
        (Or.inl hjm1_v) (Or.inr hj0_v)
        (by rw [Function.update_of_ne (fun h' ↦ by
              have := (flipRow_inj sp.hflip).mp (Prod.mk.inj h').1; simp at this),
            Function.update_of_ne (hne_m1 r0)]; exact hc_jm1 r0)
        (by rw [Function.update_of_ne (fun h' ↦ by
              have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [j0, jm1] at this; omega),
            Function.update_of_ne (fun h' ↦ by
              have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [j0] at this; omega),
            ← colAt_fin c]; exact h1)
        (isSafeVertex_of_flip_row c₂ sp.hflip jm1 (Or.inl rfl))
        (isSafeVertex_of_flip_vert (colAt_mono hext h0) (colAt_mono hext h2))
    · exact case1_lambdaPrime_downgrade h hB hnoD hnoDP hm hk hBp1 (Or.inr hvr2)
  · exact case1_lambda_core h hB hnoD hnoDP hm hkl (Or.inr (Or.inr hBj0))
  · exact case1_lambda_core h hB hnoD hnoDP hm hkl (Or.inr (Or.inl hBm1))
  · exact case1_lambda_core h hB hnoD hnoDP hm hkl (Or.inl hBm2)

end Papers.arxiv_2412_17668

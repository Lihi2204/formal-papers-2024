module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case1Delta

import Papers.arxiv_2412_17668.Case1DeltaPrimeHelpers

/-!
# Cases `1Δ'` and `1Δ'_2`

Formalization of Cases `1Δ'` (configuration $\Delta'$) and `1Δ'_2` (configuration $\Delta'_2$) of
Alice's winning $4$-coloring strategy on $P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3,
Figure 3), including interior non-border geometry, doctor-absence and unsafety helpers, and
disjointness from all other active special configurations. All proofs use standard Lean axioms.

## Main declarations

- `case1_deltaPrime`
- `case1_deltaPrime2`

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3, Cases `1Δ'` and `1Δ'_2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

section Case1DeltaPrime

section PrivateHelpers

variable {n : ℕ} {c c₂ : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
  {specials : List SpecialConfig}

/-! ### 3. Case `1Δ'` ($\Delta'$) and Case `1Δ'_2` ($\Delta'_2$) Helpers -/

private lemma dp_dissolve_make_r2_j2_sound (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .DP)
    {vB : Fin 4 × Fin n} {rA : Fin 4} {j1 : Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) (rA, j1) aA)
    (hnoD : ∀ q ∈ specials, q.kind = .D → ¬ q.HitsCase1 c vB) (hvB_hit : sp.HitsCase1 c vB)
    (hvB_ne2 : (vB.2 : ℤ) ≠ (sp.col : ℤ) + 2 * stepDir sp.isRight)
    (hj1 : (j1 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight)
    (hsafe11 : IsSafeVertex (upd2 c vB (rA, j1) aB aA) (flipRow sp.hflip 1, j1))
    (hvd0 : ValidDoctorMap (upd2 c vB (rA, j1) aB aA) (cleanDocs (upd2 c vB (rA, j1) aB aA) docs)) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := upd2 c vB (rA, j1) aB aA
  have hc₂ := (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hext := case1_ext_of_two_moves hB hA
  obtain ⟨_, _, j1', j2, _, _, _, _, hj1'_v, hj2_v, _, _, _, _, _, _, _, _, _, _, h21, _, h02,
    h12, h22, h32, h13, _, hd1⟩ := dp_full hk (h.validSpecials hm)
  have : j1' = j1 := fin_eq_of_int_eq (by omega); subst j1'
  have hd := stepDir_eq_cases sp.isRight
  have hvA_hit : sp.HitsCase1 c (rA, j1) :=
    (SpecialConfig.hitsCase1_DP_iff hk).mpr (Or.inr (Or.inr (Or.inl hj1)))
  by_cases hsd : IsSoundVertex docs (flipRow sp.hflip 2, j2)
  · exact dp_finish_clean h hm (Or.inl hk) hB hA hnoD (by simp [hk]) hvB_hit hvA_hit hvd0
      fun _ _ hsc ↦ sickCoord_eq_DP hk hj2_v hsc ▸ isSafeVertex_or_sound_cleanDocs hc₂ hext
        (Or.inr hsd)
  · let docs₁ := Function.update (cleanDocs c₂ docs) (flipRow sp.hflip 2, j2)
      (some ((flipRow sp.hflip 1, j2), (flipRow sp.hflip 3, j2)))
    have hcol2 : ∀ r, colAt c₂ r ((sp.col : ℤ) + 2 * stepDir sp.isRight) =
        colAt c r ((sp.col : ℤ) + 2 * stepDir sp.isRight) :=
      fun _ ↦ colAt_eq_of_ne_col hvB_ne2.symm (by dsimp only; rcases hd with d1 | d1 <;> omega)
    have h12' := (hcol2 _).trans h12; have h32' := (hcol2 _).trans h32
    have hvd₁ : ValidDoctorMap c₂ docs₁ := validDoctorMap_update_some hvd0
      (not_isSafeVertex_dp_r2_j2 hc₂ hext hk (h.validSpecials hm) hj2_v h12'
        ((hcol2 _).trans h22) h32')
      (flipRow_pair_ne (by decide)) (boxProd_adj_left.mpr (adj_flipRow_21 sp.hflip))
      (boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip))
      (by rw [← colAt_fin c₂, hj2_v]; exact h12') (by rw [← colAt_fin c₂, hj2_v]; exact h32')
      (isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 0) (s := stepDir sp.isRight)
        (by rw [pathGraph_adj]; decide) hd (hj2_v.symm ▸ colAt_mono hext h02)
        (by rw [show (j2 : ℤ) + stepDir sp.isRight = (sp.col : ℤ) + 3 * stepDir sp.isRight by
          rcases hd with h' | h' <;> omega]; exact colAt_mono hext h13))
      (isSafeVertex_of_flip_row c₂ sp.hflip j2 (Or.inr rfl))
      (fun hd' ↦ hd1.elim
        (fun h' ↦ (h.validDocs.not_isDoctor_cleanDocs_of_safe_patient h' hsafe11).2
          (isDoctor_update_none_imp hd'))
        (fun h' ↦ (h.validDocs.not_isDoctor_cleanDocs_of_safe_patient h' hsafe11).1
          (isDoctor_update_none_imp hd')))
      (not_isDoctor_update_none_r3 hvd0 sp.hflip j2)
    refine dp_finish_step h hm (Or.inl hk) (flipRow sp.hflip 2, j2) hB hA hnoD (by simp [hk])
      hvB_hit hvA_hit (by rw [← colAt_fin c, hj2_v]; exact h22)
      ((SpecialConfig.hitsCase1_DP_iff hk).mpr (Or.inr (Or.inr (Or.inr hj2_v)))) [] hvd₁ (by simp)
      (fun v hv ↦ Function.update_of_ne hv _ _) (fun v hemp ⟨q, x₁, x₂, hq, hvq⟩ ↦ by
        by_cases hqp : q = (flipRow sp.hflip 2, j2)
        · subst hqp; simp only [docs₁, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
          rcases hq with ⟨rfl, rfl⟩
          rw [show v.2 = j2 from hvq.elim (congrArg Prod.snd) (congrArg Prod.snd)] at hemp
          exact False.elim (not_colEmpty_adj_of_dir (dir := sp.isRight)
            (by rw [show (j2 : ℤ) - stepDir sp.isRight = (sp.col : ℤ) + stepDir sp.isRight by
                  rcases hd with h' | h' <;> omega]; exact colAt_mono hext h21)
            (by rw [show (j2 : ℤ) + stepDir sp.isRight = (sp.col : ℤ) + 3 * stepDir sp.isRight by
                  rcases hd with h' | h' <;> omega]; exact colAt_mono hext h13) hemp)
        · exact isDoctor_cleanDocs_imp ⟨q, x₁, x₂, by simpa [docs₁, hqp] using hq, hvq⟩)
      (Or.inr (Or.inl (by simp [docs₁]))) fun _ _ hsc ↦
        sickCoord_eq_DP hk hj2_v hsc ▸ Or.inr (by simp [docs₁])

private lemma dp_transition_to_dp2 (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .DP)
    {vB : Fin 4 × Fin n} {aB : Fin 4} {j2 : Fin n}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoD : ∀ q ∈ specials, q.kind = .D → ¬ q.HitsCase1 c vB)
    (hj2 : (j2 : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight)
    (hvB_eq : vB = (flipRow sp.hflip 1, j2)) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨jPrev, j0, j1, j2', _, a, hjPrev_v, hj0_v, hj1_v, hj2'_v, _, hm2, hm1, hsafe, h0, h3,
    h1, h2, h01, h11, h21, h31, h02, h12, h22, h32, _, hd0, hd1⟩ := dp_full hk (h.validSpecials hm)
  have : j2' = j2 := fin_eq_of_int_eq (by omega); subst j2'
  have hd := stepDir_eq_cases sp.isRight
  have haB_ne : a ≠ aB := fun h' ↦ hB.2 (flipRow sp.hflip 0, j2)
    (hvB_eq ▸ boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip))
    (by rw [← colAt_fin c, hj2, ← h']; exact h02)
  obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none
    (upd_eq_none_of_colAt (vB := vB) (aB := aB) h22 hj2 (hvB_eq ▸ flipRow_pair_ne (by decide)))
    ⟨(flipRow sp.hflip 3, j2), boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip),
      upd_eq_none_of_colAt (vB := vB) (aB := aB) h32 hj2 (hvB_eq ▸ flipRow_pair_ne (by decide))⟩
  let vA : Fin 4 × Fin n := (flipRow sp.hflip 2, j2); let c₂ := upd2 c vB vA aB aA
  have hc₂ := (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hext := case1_ext_of_two_moves hB hA
  let docs' := Function.update docs (flipRow sp.hflip 1, j1) none; let docs₁ := cleanDocs c₂ docs'
  have hvd₁ : ValidDoctorMap c₂ docs₁ :=
    validDoctorMap_cleanDocs_two_moves h.proper (validDoctorMap_update_none h.validDocs _) hB hA
      (fun _ _ _ hq _ ↦ not_in_pair_of_not_doc (hvB_eq.symm ▸ hd1.elim
        (fun h' ↦ (h.validDocs.not_isDoctor_update_none_of_patient h').2)
        (fun h' ↦ (h.validDocs.not_isDoctor_update_none_of_patient h').1)) hq)
      (fun _ _ _ hq _ ↦ not_in_pair_of_not_doc (fun hd' ↦ h.validDocs.not_isDoctor_of_not_safe
        (not_isSafeVertex_dp_r2_j2 h.proper (fun _ _ hx ↦ hx) hk (h.validSpecials hm) hj2
          h12 h22 h32) (isDoctor_update_none_imp hd')) hq)
  have hcol' : ∀ {r : Fin 4} {k : ℤ}, k ≠ (sp.col : ℤ) + 2 * stepDir sp.isRight →
      colAt c r k = none → colAt c₂ r k = none := fun hk2 hc ↦
    (colAt_eq_of_ne_col (by rw [hvB_eq]; dsimp; omega) (by dsimp [vA]; omega)).trans hc
  have hne_p : (sp.col : ℤ) - stepDir sp.isRight ≠ (sp.col : ℤ) + 2 * stepDir sp.isRight := by
    rcases hd with h' | h' <;> omega
  have hne_0 : (sp.col : ℤ) ≠ (sp.col : ℤ) + 2 * stepDir sp.isRight := by
    rcases hd with h' | h' <;> omega
  have hne_1 : (sp.col : ℤ) + stepDir sp.isRight ≠ (sp.col : ℤ) + 2 * stepDir sp.isRight := by
    rcases hd with h' | h' <;> omega
  have hns10 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j0) :=
    not_isSafeVertex_of_three_uncol (flipRow_eq_one_or_two sp.hflip (Or.inl rfl))
      (by rcases hd with h' | h' <;> omega) (by rcases hd with h' | h' <;> omega)
      (by rw [← colAt_fin c₂, hj0_v]; exact hcol' hne_0 h1)
      (w₁ := (flipRow sp.hflip 2, j0)) (w₂ := (flipRow sp.hflip 1, jPrev))
      (w₃ := (flipRow sp.hflip 1, j1)) (flipRow_pair_ne (by decide)) (flipRow_pair_ne (by decide))
      (col_pair_ne (by rcases hd with d' | d' <;> omega))
      (boxProd_adj_left.mpr (case1_adj_flipRow_12 sp.hflip))
      (boxProd_adj_horiz_dir _ sp.isRight (Or.inr (by omega)))
      (boxProd_adj_horiz_dir _ sp.isRight (Or.inl (by omega)))
      (by rw [← colAt_fin c₂, hj0_v]; exact hcol' hne_0 h2)
      (by rw [← colAt_fin c₂, hjPrev_v]; exact hcol' hne_p hm1)
      (by rw [← colAt_fin c₂, hj1_v]; exact hcol' hne_1 h11)
  have hdp2_val : ({ sp with kind := .DP2 } : SpecialConfig).Valid c₂ docs₁ := by
    rw [SpecialConfig.valid_DP2_iff rfl]; dsimp only
    have hjP_eq : (⟨((sp.col : ℤ) - stepDir sp.isRight).toNat, by omega⟩ : Fin n) = jPrev :=
      fin_eq_of_int_eq (by rw [Int.toNat_of_nonneg (by omega)]; omega)
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, a, aB, haB_ne, colAt_mono hext hm2,
      hcol' hne_p hm1, hjP_eq ▸ hsafe.mono hc₂ hext, colAt_mono hext h0, colAt_mono hext h3,
      hcol' hne_0 h1, hcol' hne_0 h2, hcol' hne_1 h01, hcol' hne_1 h11, colAt_mono hext h21,
      hcol' hne_1 h31, colAt_mono hext h02,
      colAt_upd2_vB hj2 hvB_eq (hvB_eq ▸ flipRow_pair_ne (by decide)), ?_⟩
    rw [hjP_eq, show (⟨sp.col, by rcases hd with h' | h' <;> omega⟩ : Fin n) = j0 from
      fin_eq_of_int_eq hj0_v.symm]
    let hf : ∀ {p₁ p₂}, docs (flipRow sp.hflip 1, j0) = some (p₁, p₂) →
        docs₁ (flipRow sp.hflip 1, j0) = some (p₁, p₂) := fun hx ↦
      (cleanDocs_eq_some_iff c₂ docs' _ _ _).mpr ⟨hns10, by
        dsimp [docs']
        rwa [Function.update_of_ne (col_pair_ne (by rcases hd with d' | d' <;> omega))]⟩
    exact hd0.imp hf hf
  exact dp_finish_step h hm (Or.inl hk) (flipRow sp.hflip 1, j1) hB hA hnoD (by simp [hk])
    ((SpecialConfig.hitsCase1_DP_iff hk).mpr (Or.inr (Or.inr (Or.inr (by rw [hvB_eq]; exact hj2)))))
    ((SpecialConfig.hitsCase1_DP_iff hk).mpr (Or.inr (Or.inr (Or.inr hj2))))
    (by rw [← colAt_fin c, hj1_v]; exact h11)
    ((SpecialConfig.hitsCase1_DP_iff hk).mpr (Or.inr (Or.inr (Or.inl hj1_v))))
    [{ sp with kind := .DP2 }] hvd₁ (fun q hqm ↦ List.mem_singleton.mp hqm ▸ hdp2_val)
    (fun v hv ↦ cleanDocs_update_none_of_ne c₂ docs hv)
    (fun _ _ hd' ↦ isDoctor_update_none_imp (isDoctor_cleanDocs_imp hd'))
    (Or.inr (Or.inr ⟨{ sp with kind := .DP2 }, List.mem_singleton_self _, by
      rw [SpecialConfig.sickCoord_of_DP2 rfl]; exact Prod.ext rfl hj1_v.symm⟩)) fun _ _ hsc ↦
    sickCoord_eq_DP hk hj2 hsc ▸ Or.inl (isSafeVertex_upd2_vA)

private lemma dp2_not_legal_r1_j0 {sp : SpecialConfig} {vB : Fin 4 × Fin n} {aB a b : Fin 4}
    {jPrev j0 j1 j2 : Fin n} (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hjPrev : (jPrev : ℤ) = (sp.col : ℤ) - stepDir sp.isRight) (hj0 : (j0 : ℤ) = sp.col)
    (hj1 : (j1 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight)
    (hj2 : (j2 : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight) (hab : a ≠ b)
    (hm1 : colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) - stepDir sp.isRight) = none)
    (h0 : colAt c (flipRow sp.hflip 0) sp.col = some a)
    (h1 : colAt c (flipRow sp.hflip 1) sp.col = none)
    (h2 : colAt c (flipRow sp.hflip 2) sp.col = none)
    (h11 : colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) + stepDir sp.isRight) = none)
    (h12 : colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) + 2 * stepDir sp.isRight) = some b)
    (hnot : ¬ (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB))
      (flipRow sp.hflip 1, j0) b) :
    vB = (flipRow sp.hflip 1, j0) ∨
      ((vB = (flipRow sp.hflip 1, jPrev) ∨ vB = (flipRow sp.hflip 2, j0)) ∧ aB = b) := by
  by_cases hvB10 : vB = (flipRow sp.hflip 1, j0); · exact Or.inl hvB10
  refine Or.inr ?_
  obtain ⟨u, hadj, hcu⟩ : ∃ u, (pathGraph 4 □ pathGraph n).Adj (flipRow sp.hflip 1, j0) u ∧
      Function.update c vB (some aB) u = some b := by
    by_contra hall; push Not at hall; exact hnot ⟨upd_eq_none_of_colAt h1 hj0 (Ne.symm hvB10), hall⟩
  rcases adj_r1_cases (dir := sp.isRight) (k := (sp.col : ℤ)) hjPrev hj0 hj1 hadj with
      rfl | rfl | rfl | rfl
  · rw [← colAt_fin (Function.update c vB (some aB)), hj0, colAt_mono (ext_of_move hB) h0] at hcu
    exact False.elim (hab (Option.some.inj hcu))
  · by_cases hveq : (flipRow sp.hflip 2, j0) = vB
    · rw [hveq, Function.update_self] at hcu; exact ⟨Or.inr hveq.symm, Option.some.inj hcu⟩
    · rw [upd_eq_none_of_colAt h2 hj0 hveq] at hcu; cases hcu
  · by_cases hveq : (flipRow sp.hflip 1, jPrev) = vB
    · rw [hveq, Function.update_self] at hcu; exact ⟨Or.inl hveq.symm, Option.some.inj hcu⟩
    · rw [upd_eq_none_of_colAt hm1 hjPrev hveq] at hcu; cases hcu
  · by_cases hveq : (flipRow sp.hflip 1, j1) = vB
    · rw [hveq, Function.update_self] at hcu
      exact False.elim (hB.2 (flipRow sp.hflip 1, j2)
        (by rw [← hveq]; exact boxProd_adj_horiz_dir _ sp.isRight (Or.inl (by omega)))
        (by rw [← colAt_fin c, hj2, Option.some.inj hcu]; exact h12))
    · rw [upd_eq_none_of_colAt h11 hj1 hveq] at hcu; cases hcu

end PrivateHelpers

/-! ### 4. Main Theorems: `case1_deltaPrime` and `case1_deltaPrime2` -/

/-- **Case `1Δ'`** (`arXiv:2412.17668v1`, Section 3, Figure 3): Bob colors a vertex of an active
$\Delta'$ configuration `sp` (`sp.kind = .DP`). Alice responds in columns `j + d` or `j + 2d`,
either dissolving $\Delta'$ (making the sick vertex `(r2, j + 2d)` safe or sound) or transitioning
it to $\Delta'_2$ when Bob colors `(r1, j + 2d)`. -/
theorem case1_deltaPrime {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoD : ∀ sp ∈ specials, sp.kind = .D → ¬ sp.HitsCase1 c vB)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .DP)
    (hhit : sp.HitsCase1 c vB) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨jPrev, j0, j1, j2, _, a, hjPrev_v, hj0_v, hj1_v, hj2_v, _, hm2, _, _, h0, h3, h1, _,
    h01, h11, h21, _, h02, h12, h22, h32, _, hd0, hd1⟩ := dp_full hk (h.validSpecials hm)
  have hd := stepDir_eq_cases sp.isRight
  have hjP0 : (jPrev : ℤ) ≠ (j0 : ℤ) := by rcases hd with d1 | d1 <;> omega
  have hjP1 : (jPrev : ℤ) ≠ (j1 : ℤ) := by rcases hd with d1 | d1 <;> omega
  have hjP2 : (jPrev : ℤ) ≠ (j2 : ℤ) := by rcases hd with d1 | d1 <;> omega
  have hj01 : (j0 : ℤ) ≠ (j1 : ℤ) := by rcases hd with d1 | d1 <;> omega
  have hj02 : (j0 : ℤ) ≠ (j2 : ℤ) := by rcases hd with d1 | d1 <;> omega
  have hj12 : (j1 : ℤ) ≠ (j2 : ℤ) := by rcases hd with d1 | d1 <;> omega
  have hvB_cases : (vB = (flipRow sp.hflip 1, jPrev) ∨ vB = (flipRow sp.hflip 2, j0)) ∨
      vB = (flipRow sp.hflip 1, j0) ∨ vB = (flipRow sp.hflip 1, j1) ∨
      vB = (flipRow sp.hflip 0, j1) ∨ vB = (flipRow sp.hflip 2, j2) ∨
      (vB = (flipRow sp.hflip 3, j2) ∨ vB = (flipRow sp.hflip 3, j1)) ∨
      vB = (flipRow sp.hflip 1, j2) := by
    have hvn := hB.1
    rcases (SpecialConfig.hitsCase1_DP_iff hk).mp hhit with ⟨hr1, hc⟩ | hc | hc | hc
    · exact Or.inl (Or.inl (pair_eq_of_int hr1 (by omega)))
    · rcases pair_flipRow_cases sp.hflip vB (j := j0) (by omega) with rfl | rfl | rfl | rfl
      exacts [(by rw [← colAt_fin c, hj0_v, h0] at hvn; cases hvn), Or.inr (Or.inl rfl),
        Or.inl (Or.inr rfl), (by rw [← colAt_fin c, hj0_v, h3] at hvn; cases hvn)]
    · rcases pair_flipRow_cases sp.hflip vB (j := j1) (by omega) with rfl | rfl | rfl | rfl
      exacts [Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inl rfl)),
        (by rw [← colAt_fin c, hj1_v, h21] at hvn; cases hvn),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr rfl))))))]
    · rcases pair_flipRow_cases sp.hflip vB (j := j2) (by omega) with rfl | rfl | rfl | rfl
      exacts [(by rw [← colAt_fin c, hj2_v, h02] at hvn; cases hvn),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl rfl))))))]
  let c₁ := Function.update c vB (some aB)
  have hnd10 := h.validDocs.not_isDoctor_of_not_safe (not_safe_of_docs_or h.validDocs hd0)
  have hnd11 := h.validDocs.not_isDoctor_of_not_safe (dp_r1_j1_unsafe h hm (Or.inl hk) hj1_v)
  have hnd22 := h.validDocs.not_isDoctor_of_not_safe
    (not_isSafeVertex_dp_r2_j2 h.proper (fun _ _ hx ↦ hx) hk (h.validSpecials hm) hj2_v h12 h22 h32)
  have hnd31 := not_isDoctor_dp_r3_j1 h hm (Or.inl hk) hj1_v
  rcases hvB_cases with hvB | hvB | hvB | hvB | hvB | hvB | hvB
  · -- Subcase 1: Bob plays `(r1, jPrev)` or `(r2, j0)`. Alice plays `(r1, j1)` with `aB`.
    have haB_ne : aB ≠ a := fun h' ↦ hvB.elim
      (fun e ↦ hB.2 (flipRow sp.hflip 2, jPrev)
        (e ▸ boxProd_adj_left.mpr (case1_adj_flipRow_12 sp.hflip))
        (by rw [← colAt_fin c, hjPrev_v, h']; exact hm2))
      (fun e ↦ hB.2 (flipRow sp.hflip 3, j0)
        (e ▸ boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip))
        (by rw [← colAt_fin c, hj0_v, h']; exact h3))
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ (flipRow sp.hflip 1, j1) aB := by
      have hvB_ne : ∀ r, (r, j1) ≠ vB := fun _ ↦
        hvB.elim (·.symm ▸ col_pair_ne hjP1.symm) (·.symm ▸ col_pair_ne hj01.symm)
      refine ⟨upd_eq_none_of_colAt h11 hj1_v (hvB_ne _), fun u hadj hcu ↦ ?_⟩
      dsimp [c₁] at hcu
      rcases adj_r1_cases (dir := sp.isRight) (k := (sp.col : ℤ) + stepDir sp.isRight)
          (jPrev := j0) (j1 := j2) (by omega) hj1_v (by omega) hadj with rfl | rfl | rfl | rfl
      · rw [upd_eq_none_of_colAt h01 hj1_v (hvB_ne _)] at hcu; cases hcu
      · rw [← colAt_fin (Function.update c vB (some aB)), hj1_v,
          colAt_mono (ext_of_move hB) h21] at hcu
        exact haB_ne (Option.some.inj hcu).symm
      · rw [upd_eq_none_of_colAt h1 hj0_v (hvB.elim (·.symm ▸ col_pair_ne hjP0.symm)
          (·.symm ▸ flipRow_pair_ne (by decide)))] at hcu; cases hcu
      · rw [upd_eq_none_of_colAt h12 hj2_v (hvB.elim (·.symm ▸ col_pair_ne hjP2.symm)
          (·.symm ▸ col_pair_ne hj02.symm))] at hcu; cases hcu
    let c₂ := upd2 c vB (flipRow sp.hflip 1, j1) aB aB
    have hsafe10 : IsSafeVertex c₂ (flipRow sp.hflip 1, j0) := by
      have hc11_2 : colAt c₂ (flipRow sp.hflip 1) ((j0 : ℤ) + stepDir sp.isRight) = some aB := by
        rw [show (j0 : ℤ) + stepDir sp.isRight = (j1 : ℤ) by omega, colAt_fin]; exact upd2_self_vA
      rcases hvB with hvB' | hvB'
      · exact isSafeVertex_of_flip_horiz (isRight := sp.isRight) (a := aB)
          (colAt_upd2_vB (by omega) hvB' (hvB'.symm ▸ col_pair_ne hjP1)) hc11_2
      · exact isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 2) (s := stepDir sp.isRight) (a := aB)
          (by rw [pathGraph_adj]; decide) hd
          (colAt_upd2_vB rfl hvB' (hvB'.symm ▸ col_pair_ne hj01)) hc11_2
    exact dp_dissolve_make_r2_j2_sound h hm hk hB hA hnoD hhit
      (by rcases hvB with rfl | rfl <;> dsimp only <;> omega) hj1_v
      (isSafeVertex_upd2_vA)
      (validDoctorMap_cleanDocs_two_moves h.proper h.validDocs hB hA
        (fun q x₁ x₂ hq hns ↦ hvB.elim
          (·.symm ▸ (not_in_pair_of_safe_doc_pair h.validDocs hd0 hsafe10 hq hns).1)
          (·.symm ▸ (not_in_pair_of_safe_doc_pair h.validDocs hd0 hsafe10 hq hns).2))
        (fun _ _ _ hq _ ↦ not_in_pair_of_not_doc hnd11 hq))
  · -- Subcase 2: Bob plays `(r1, j0)`. Alice plays `(r0, j1)` with `aB`.
    have haB_ne : aB ≠ a := fun h' ↦ hB.2 (flipRow sp.hflip 0, j0)
      (hvB ▸ boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip))
      (by rw [← colAt_fin c, hj0_v, h']; exact h0)
    have hA := isLegalColorMove_r0_j1 hB hj0_v hj1_v hj2_v h0 h01 h11 h02 haB_ne
      (hvB.symm ▸ col_pair_ne hj01) (hvB.symm ▸ col_pair_ne hj01)
    have hsafe11 : IsSafeVertex (upd2 c vB (flipRow sp.hflip 0, j1) aB aB)
        (flipRow sp.hflip 1, j1) :=
      isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 0) (s := -stepDir sp.isRight) (a := aB)
        (by rw [pathGraph_adj]; decide) (by rcases hd with d1 | d1 <;> omega)
        (by rw [colAt_fin, upd2_self_vA])
        (colAt_upd2_vB (by omega) hvB (hvB.symm ▸ col_pair_ne hj01))
    exact dp_dissolve_make_r2_j2_sound h hm hk hB hA hnoD hhit (by rw [hvB]; dsimp only; omega)
      hj1_v hsafe11 (validDoctorMap_cleanDocs_two_moves h.proper h.validDocs hB hA
        (fun _ _ _ hq _ ↦ hvB.symm ▸ not_in_pair_of_not_doc hnd10 hq)
        (fun _ _ _ hq hns ↦ (not_in_pair_of_safe_doc_pair h.validDocs hd1 hsafe11 hq hns).1))
  · -- Subcase 3: Bob plays `(r1, j1)`. Alice plays `(r0, j1)` with any available color.
    obtain ⟨aA, hA⟩ :=
      (isSafeVertex_of_flip_row c₁ sp.hflip j1 (Or.inl rfl)).exists_isLegalColorMove
        (upd_eq_none_of_colAt h01 hj1_v (hvB.symm ▸ flipRow_pair_ne (by decide)))
    have hsafe11 : IsSafeVertex (upd2 c vB (flipRow sp.hflip 0, j1) aB aA)
        (flipRow sp.hflip 1, j1) := hvB ▸ isSafeVertex_update_vB hA
    exact dp_dissolve_make_r2_j2_sound h hm hk hB hA hnoD hhit (by rw [hvB]; dsimp only; omega)
      hj1_v hsafe11 (validDoctorMap_cleanDocs_two_moves h.proper h.validDocs hB hA
        (fun _ _ _ hq _ ↦ hvB.symm ▸ not_in_pair_of_not_doc hnd11 hq)
        (fun _ _ _ hq hns ↦ (not_in_pair_of_safe_doc_pair h.validDocs hd1 hsafe11 hq hns).1))
  · -- Subcase 4: Bob plays `(r0, j1)`. Alice plays `(r1, j1)` with any available color.
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none
      (upd_eq_none_of_colAt (vB := vB) (aB := aB) h11 hj1_v
        (hvB.symm ▸ flipRow_pair_ne (by decide)))
      ⟨(flipRow sp.hflip 1, j0), boxProd_adj_horiz_dir _ sp.isRight (Or.inr (by omega)),
        upd_eq_none_of_colAt h1 hj0_v (hvB.symm ▸ col_pair_ne hj01)⟩
    have hsafe11 : IsSafeVertex (upd2 c vB (flipRow sp.hflip 1, j1) aB aA)
        (flipRow sp.hflip 1, j1) := isSafeVertex_upd2_vA
    exact dp_dissolve_make_r2_j2_sound h hm hk hB hA hnoD hhit (by rw [hvB]; dsimp only; omega)
      hj1_v hsafe11 (validDoctorMap_cleanDocs_two_moves h.proper h.validDocs hB hA
        (fun _ _ _ hq hns ↦
          hvB.symm ▸ (not_in_pair_of_safe_doc_pair h.validDocs hd1 hsafe11 hq hns).1)
        (fun _ _ _ hq _ ↦ not_in_pair_of_not_doc hnd11 hq))
  · -- Subcase 5: Bob plays `(r2, j2)` (the sick vertex). Alice plays `(r1, j1)`.
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none
      (upd_eq_none_of_colAt (aB := aB) h11 hj1_v (hvB.symm ▸ col_pair_ne hj12))
      ⟨(flipRow sp.hflip 0, j1), boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip),
        upd_eq_none_of_colAt h01 hj1_v (hvB.symm ▸ col_pair_ne hj12)⟩
    exact dp_finish_clean h hm (Or.inl hk) hB hA hnoD (by simp [hk]) hhit
      ((SpecialConfig.hitsCase1_DP_iff hk).mpr (Or.inr (Or.inr (Or.inl hj1_v))))
      (validDoctorMap_cleanDocs_two_moves h.proper h.validDocs hB hA
        (fun _ _ _ hq _ ↦ hvB.symm ▸ not_in_pair_of_not_doc hnd22 hq)
        (fun _ _ _ hq _ ↦ not_in_pair_of_not_doc hnd11 hq)) fun _ _ hsc ↦
      sickCoord_eq_DP hk hj2_v hsc ▸ hvB ▸ Or.inl (isSafeVertex_update_vB hA)
  · -- Subcase 6: Bob plays `(r3, j2)` or `(r3, j1)`. Alice plays `(r2, j2)`.
    have hvB_ne2 : ∀ {i : Fin 4}, i ≠ 3 → (flipRow sp.hflip i, j2) ≠ vB := fun hi ↦
      hvB.elim (·.symm ▸ flipRow_pair_ne hi) (·.symm ▸ col_pair_ne hj12.symm)
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none
      (upd_eq_none_of_colAt (vB := vB) (aB := aB) h22 hj2_v (hvB_ne2 (by decide)))
      ⟨(flipRow sp.hflip 1, j2), boxProd_adj_left.mpr (adj_flipRow_21 sp.hflip),
        upd_eq_none_of_colAt h12 hj2_v (hvB_ne2 (by decide))⟩
    have hsafe22 : IsSafeVertex (upd2 c vB (flipRow sp.hflip 2, j2) aB aA)
        (flipRow sp.hflip 2, j2) := isSafeVertex_upd2_vA
    exact dp_finish_clean h hm (Or.inl hk) hB hA hnoD (by simp [hk]) hhit
      ((SpecialConfig.hitsCase1_DP_iff hk).mpr (Or.inr (Or.inr (Or.inr hj2_v))))
      (validDoctorMap_cleanDocs_two_moves h.proper h.validDocs hB hA
        (fun q x₁ x₂ hq hns ↦ hvB.elim
          (fun h' ↦ by
            rw [h']; have hq_ne : q ≠ (flipRow sp.hflip 2, j2) := fun hq' ↦ hns (hq' ▸ hsafe22)
            exact not_in_pair_of_not_doc (not_isDoctor_update_none_r3 h.validDocs sp.hflip j2)
              (by rw [Function.update_of_ne hq_ne]; exact hq))
          (·.symm ▸ not_in_pair_of_not_doc hnd31 hq))
        (fun _ _ _ hq _ ↦ not_in_pair_of_not_doc hnd22 hq)) fun r k hsc ↦ by
      rw [sickCoord_eq_DP hk hj2_v hsc]; exact Or.inl hsafe22
  · exact dp_transition_to_dp2 h hm hk hB hnoD hj2_v hvB

/-- **Case `1Δ'_2`** (`arXiv:2412.17668v1`, Section 3, Figure 3): Bob colors a vertex of an active
$\Delta'_2$ configuration `sp` (`sp.kind = .DP2`). If `(r1, j)` can legally receive color `b`,
Alice colors it `b`; otherwise she colors `(r0, j + d)` with `b`, making `(r1, j + d)` safe and
(if Bob colored a doctor of `(r1, j)` with `b`) reassigning `(r1, j)`'s doctors to `(r1, j + d)`
and the remaining doctor in `{(r1, j - d), (r2, j)}`. -/
theorem case1_deltaPrime2 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoD : ∀ sp ∈ specials, sp.kind = .D → ¬ sp.HitsCase1 c vB)
    (hnoDP : ∀ sp ∈ specials, sp.kind = .DP → ¬ sp.HitsCase1 c vB)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .DP2)
    (hhit : sp.HitsCase1 c vB) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨jPrev, j0, j1, j2, a, b, hab, hjPrev_v, hj0_v, hj1_v, hj2_v, _, hm1, hsafe, h0, h3, h1,
    h2, h01, h11, h21, _, h02, h12, hd0⟩ := dp2_full hk (h.validSpecials hm)
  have hd := stepDir_eq_cases sp.isRight
  have hjP0 : (jPrev : ℤ) ≠ (j0 : ℤ) := by rcases hd with d1 | d1 <;> omega
  have hjP1 : (jPrev : ℤ) ≠ (j1 : ℤ) := by rcases hd with d1 | d1 <;> omega
  have hj01 : (j0 : ℤ) ≠ (j1 : ℤ) := by rcases hd with d1 | d1 <;> omega
  let c₁ := Function.update c vB (some aB)
  obtain ⟨hns11, hnd01⟩ := dp2_r1_j1_unsafe_and_r0_not_doc h hm hk hj1_v
  have hnd10 := h.validDocs.not_isDoctor_of_not_safe (not_safe_of_docs_or h.validDocs hd0)
  have hnd11 := h.validDocs.not_isDoctor_of_not_safe hns11
  have hnd31 := not_isDoctor_dp_r3_j1 h hm (Or.inr hk) hj1_v
  by_cases hleg : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ (flipRow sp.hflip 1, j0) b
  · -- Branch A: Alice legally colors `(r1, j0)` with `b`.
    have hsafe10 : IsSafeVertex (upd2 c vB (flipRow sp.hflip 1, j0) aB b)
        (flipRow sp.hflip 1, j0) := isSafeVertex_upd2_vA
    have hsafe11 : IsSafeVertex (upd2 c vB (flipRow sp.hflip 1, j0) aB b)
        (flipRow sp.hflip 1, j1) :=
      isSafeVertex_of_flip_horiz (isRight := sp.isRight) (a := b)
        (by rw [show (j1 : ℤ) - stepDir sp.isRight = (j0 : ℤ) by omega, colAt_fin, upd2_self_vA])
        (by rw [show (j1 : ℤ) + stepDir sp.isRight = (sp.col : ℤ) + 2 * stepDir sp.isRight by
              rcases hd with d1 | d1 <;> omega]
            exact colAt_mono (case1_ext_of_two_moves hB hleg) h12)
    exact dp_finish_clean h hm (Or.inr hk) hB hleg hnoD (fun _ ↦ hnoDP) hhit
      ((SpecialConfig.hitsCase1_DP2_iff hk).mpr (Or.inr (Or.inl hj0_v)))
      (validDoctorMap_cleanDocs_two_moves h.proper h.validDocs hB hleg
        (fun q x₁ x₂ hq hns ↦ by
          have hvn := hB.1
          rcases (SpecialConfig.hitsCase1_DP2_iff hk).mp hhit with ⟨hr1, hc⟩ | hc | hc
          · exact (pair_eq_of_int (j := jPrev) hr1 (by omega)).symm ▸
              (not_in_pair_of_safe_doc_pair h.validDocs hd0 hsafe10 hq hns).1
          · rcases pair_flipRow_cases sp.hflip vB (j := j0) (by omega) with rfl | rfl | rfl | rfl
            exacts [(by rw [← colAt_fin c, hj0_v, h0] at hvn; cases hvn),
              not_in_pair_of_not_doc hnd10 hq,
              (not_in_pair_of_safe_doc_pair h.validDocs hd0 hsafe10 hq hns).2,
              (by rw [← colAt_fin c, hj0_v, h3] at hvn; cases hvn)]
          · rcases pair_flipRow_cases sp.hflip vB (j := j1) (by omega) with rfl | rfl | rfl | rfl
            exacts [not_in_pair_of_not_doc hnd01 hq, not_in_pair_of_not_doc hnd11 hq,
              (by rw [← colAt_fin c, hj1_v, h21] at hvn; cases hvn),
              not_in_pair_of_not_doc hnd31 hq])
        (fun _ _ _ hq _ ↦ not_in_pair_of_not_doc hnd10 hq)) fun _ _ hsc ↦
      sickCoord_eq_DP2 hk hj1_v hsc ▸ Or.inl hsafe11
  · -- Branch B: `(r1, j0)` cannot be colored `b`; Alice colors `(r0, j1)` with `b`.
    rcases dp2_not_legal_r1_j0 hB hjPrev_v hj0_v hj1_v hj2_v hab hm1 h0 h1 h2 h11 h12 hleg with
        hvB | ⟨hvB_doc, rfl⟩
    · -- Subcase B1: Bob colored `(r1, j0)`.
      have hA := isLegalColorMove_r0_j1 hB hj0_v hj1_v hj2_v h0 h01 h11 h02 hab.symm
        (hvB.symm ▸ col_pair_ne hj01) (hvB.symm ▸ col_pair_ne hj01)
      have hsafe11 : IsSafeVertex (upd2 c vB (flipRow sp.hflip 0, j1) aB b)
          (flipRow sp.hflip 1, j1) :=
        isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 0) (s := stepDir sp.isRight) (a := b)
          (by rw [pathGraph_adj]; decide) hd (by rw [colAt_fin, upd2_self_vA])
          (by rw [show (j1 : ℤ) + stepDir sp.isRight = (sp.col : ℤ) + 2 * stepDir sp.isRight by
                rcases hd with d1 | d1 <;> omega]
              exact colAt_mono (case1_ext_of_two_moves hB hA) h12)
      exact dp_finish_clean h hm (Or.inr hk) hB hA hnoD (fun _ ↦ hnoDP) hhit
        ((SpecialConfig.hitsCase1_DP2_iff hk).mpr (Or.inr (Or.inr hj1_v)))
        (validDoctorMap_cleanDocs_two_moves h.proper h.validDocs hB hA
          (fun _ _ _ hq _ ↦ hvB.symm ▸ not_in_pair_of_not_doc hnd10 hq)
          (fun _ _ _ hq _ ↦ not_in_pair_of_not_doc hnd01 hq)) fun _ _ hsc ↦
        sickCoord_eq_DP2 hk hj1_v hsc ▸ Or.inl hsafe11
    · -- Subcase B2: Bob colored `vB ∈ {(r1, jPrev), (r2, j0)}` with `b`.
      have hvB_ne1 : ∀ r, (r, j1) ≠ vB := fun _ ↦
        hvB_doc.elim (·.symm ▸ col_pair_ne hjP1.symm) (·.symm ▸ col_pair_ne hj01.symm)
      have hA := isLegalColorMove_r0_j1 hB hj0_v hj1_v hj2_v h0 h01 h11 h02 hab.symm
        (hvB_ne1 _).symm (hvB_ne1 _).symm
      let c₂ := upd2 c vB (flipRow sp.hflip 0, j1) aB aB
      have hc₂ := (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
      have hext := case1_ext_of_two_moves hB hA
      have hsafe11 : IsSafeVertex c₂ (flipRow sp.hflip 1, j1) :=
        isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 0) (s := stepDir sp.isRight) (a := aB)
          (by rw [pathGraph_adj]; decide) hd (by rw [colAt_fin]; exact upd2_self_vA)
          (by rw [show (j1 : ℤ) + stepDir sp.isRight = (sp.col : ℤ) + 2 * stepDir sp.isRight by
                rcases hd with d1 | d1 <;> omega]; exact colAt_mono hext h12)
      let docs' := Function.update docs (flipRow sp.hflip 1, j0) none
      have hnd_pair : ¬ IsDoctor docs' (flipRow sp.hflip 1, jPrev) ∧
          ¬ IsDoctor docs' (flipRow sp.hflip 2, j0) := hd0.elim
        (fun hx ↦ h.validDocs.not_isDoctor_update_none_of_patient hx)
        (fun hx ↦ (h.validDocs.not_isDoctor_update_none_of_patient hx).symm)
      obtain ⟨z', hz'_ne_11, hz'_adj, hz'_none, hz'_safe, hz'_ndoc', hz'_orig, hvB_ndoc',
          hz'_other⟩ :
          ∃ z' : Fin 4 × Fin n, z' ≠ (flipRow sp.hflip 1, j1) ∧
            (pathGraph 4 □ pathGraph n).Adj (flipRow sp.hflip 1, j0) z' ∧
            c₂ z' = none ∧ IsSafeVertex c₂ z' ∧ ¬ IsDoctor docs' z' ∧ IsDoctor docs z' ∧
            ¬ IsDoctor docs' vB ∧
            (∀ u, (u = (flipRow sp.hflip 2, j0) ∨ u = (flipRow sp.hflip 1, jPrev)) →
              u = vB ∨ u = z') := by
        rcases hvB_doc with hv1 | hv2
        · refine ⟨(flipRow sp.hflip 2, j0), col_pair_ne hj01,
            boxProd_adj_left.mpr (case1_adj_flipRow_12 sp.hflip),
            by dsimp only [c₂]; rw [upd2_of_ne_vA (col_pair_ne hj01)]
               exact upd_eq_none_of_colAt (aB := aB) h2 hj0_v
                 (hv1.symm ▸ flipRow_pair_ne (by decide)),
            isSafeVertex_of_flip_corner (r₁ := 2) (r₂ := 3) (s := stepDir sp.isRight)
              (by rw [pathGraph_adj]; decide) hd (hj0_v.symm ▸ colAt_mono hext h3)
              (by rw [show (j0 : ℤ) + stepDir sp.isRight = (sp.col : ℤ) + stepDir sp.isRight by
                    omega]; exact colAt_mono hext h21),
            hnd_pair.2, (isDoctor_of_docs_or hd0).2, hv1.symm ▸ hnd_pair.1,
            fun _ hu ↦ hu.elim Or.inr (fun h' ↦ Or.inl (h'.trans hv1.symm))⟩
        · refine ⟨(flipRow sp.hflip 1, jPrev), col_pair_ne hjP1,
            boxProd_adj_horiz_dir _ sp.isRight (Or.inr (by omega)),
            by dsimp only [c₂]; rw [upd2_of_ne_vA (col_pair_ne hjP1)]
               exact upd_eq_none_of_colAt (aB := aB) hm1 hjPrev_v
                 (hv2.symm ▸ flipRow_pair_ne (by decide)),
            hsafe.mono hc₂ hext, hnd_pair.1, (isDoctor_of_docs_or hd0).1, hv2.symm ▸ hnd_pair.2,
            fun _ hu ↦ hu.elim (fun h' ↦ Or.inl (h'.trans hv2.symm)) Or.inr⟩
      have hc11_none : c₂ (flipRow sp.hflip 1, j1) = none := by
        dsimp only [c₂]; rw [upd2_of_ne_vA (flipRow_pair_ne (by decide))]
        exact upd_eq_none_of_colAt h11 hj1_v (hvB_ne1 _)
      have hc10_none : c₂ (flipRow sp.hflip 1, j0) = none := by
        dsimp only [c₂]; rw [upd2_of_ne_vA (col_pair_ne hj01)]
        exact upd_eq_none_of_colAt h1 hj0_v (hvB_doc.elim (·.symm ▸ col_pair_ne hjP0.symm)
          (·.symm ▸ flipRow_pair_ne (by decide)))
      have hns10 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j0) := by
        refine not_isSafeVertex_of_two_uncol_distinct (flipRow_eq_one_or_two sp.hflip (Or.inl rfl))
          (by rcases hd with h' | h' <;> omega) (by rcases hd with h' | h' <;> omega) hc10_none
          ⟨z', (flipRow sp.hflip 1, j1), hz'_ne_11, hz'_adj,
            boxProd_adj_horiz_dir _ sp.isRight (Or.inl (by omega)), hz'_none, hc11_none⟩
          fun u₁ u₂ x hne hu₁ hu₂ hcu₁ hcu₂ ↦ ?_
        have hcol_u : ∀ u, (pathGraph 4 □ pathGraph n).Adj (flipRow sp.hflip 1, j0) u →
            c₂ u = some x → u = (flipRow sp.hflip 0, j0) ∨ u = vB := fun u hadj hcx ↦ by
          rcases adj_r1_cases (dir := sp.isRight) (k := (sp.col : ℤ)) hjPrev_v hj0_v hj1_v hadj
            with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (hz'_other _ (Or.inl rfl)).elim Or.inr (fun h' ↦ by simp [h', hz'_none] at hcx)
          · exact (hz'_other _ (Or.inr rfl)).elim Or.inr (fun h' ↦ by simp [h', hz'_none] at hcx)
          · simp [hc11_none] at hcx
        have hc00 : c₂ (flipRow sp.hflip 0, j0) = some a := by
          rw [← colAt_fin c₂, hj0_v]; exact colAt_mono hext h0
        have hcvB : c₂ vB = some aB := upd2_eq_aB (vA_ne_vB_of_moves hA).symm
        rcases hcol_u u₁ hu₁ hcu₁ with rfl | rfl <;> rcases hcol_u u₂ hu₂ hcu₂ with rfl | rfl <;>
          simp_all
      let docs₁ := Function.update (cleanDocs c₂ docs') (flipRow sp.hflip 1, j0)
        (some (z', (flipRow sp.hflip 1, j1)))
      have hvd₁ : ValidDoctorMap c₂ docs₁ := validDoctorMap_update_some
        (validDoctorMap_cleanDocs_two_moves h.proper (validDoctorMap_update_none h.validDocs _)
          hB hA (fun _ _ _ hq _ ↦ not_in_pair_of_not_doc hvB_ndoc' hq) (fun _ _ _ hq _ ↦
            not_in_pair_of_not_doc (fun hd' ↦ hnd01 (isDoctor_update_none_imp hd')) hq))
        hns10 hz'_ne_11 hz'_adj (boxProd_adj_horiz_dir _ sp.isRight (Or.inl (by omega)))
        hz'_none hc11_none hz'_safe hsafe11
        (fun hd' ↦ hz'_ndoc' (isDoctor_cleanDocs_imp (isDoctor_update_none_imp hd')))
        (fun hd' ↦ hnd11 (isDoctor_update_none_imp
          (isDoctor_cleanDocs_imp (isDoctor_update_none_imp hd'))))
      exact dp_finish_step h hm (Or.inr hk) (flipRow sp.hflip 1, j0) hB hA hnoD (fun _ ↦ hnoDP)
        hhit ((SpecialConfig.hitsCase1_DP2_iff hk).mpr (Or.inr (Or.inr hj1_v)))
        (by rw [← colAt_fin c, hj0_v]; exact h1)
        ((SpecialConfig.hitsCase1_DP2_iff hk).mpr (Or.inr (Or.inl hj0_v))) [] hvd₁ (by simp)
        (fun v hv ↦ by
          dsimp [docs₁, docs']
          rw [Function.update_of_ne hv, cleanDocs_update_none_of_ne c₂ docs hv])
        (fun v hemp ⟨q, x₁, x₂, hq, hvq⟩ ↦ by
          by_cases hqp : q = (flipRow sp.hflip 1, j0)
          · subst hqp
            simp only [docs₁, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
            rcases hq with ⟨rfl, rfl⟩; rcases hvq with rfl | rfl
            · exact hz'_orig
            · exact False.elim (not_colEmpty_adj_of_dir (dir := sp.isRight)
                (by rw [show (j1 : ℤ) - stepDir sp.isRight = (sp.col : ℤ) by omega]
                    exact colAt_mono hext h0)
                (by rw [show (j1 : ℤ) + stepDir sp.isRight =
                      (sp.col : ℤ) + 2 * stepDir sp.isRight by rcases hd with d1 | d1 <;> omega]
                    exact colAt_mono hext h02) hemp)
          · dsimp only [docs₁] at hq; rw [Function.update_of_ne hqp] at hq
            exact isDoctor_update_none_imp (isDoctor_cleanDocs_imp ⟨q, x₁, x₂, hq, hvq⟩))
        (Or.inr (Or.inl (by simp [docs₁]))) fun _ _ hsc ↦
        sickCoord_eq_DP2 hk hj1_v hsc ▸ Or.inl hsafe11

end Case1DeltaPrime

end Papers.arxiv_2412_17668

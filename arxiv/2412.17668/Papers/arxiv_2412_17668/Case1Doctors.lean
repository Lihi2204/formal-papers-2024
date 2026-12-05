module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case1Frame

/-!
# Case 1 Doctor Triggers (`1-doc` and `1γ-doc`)

Formalization of Cases `1-doc` and `1γ-doc` of Alice's winning $4$-coloring strategy on
$P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3, Figure 5), together with disjointness helpers
between doctors, patients, and special configurations.

## Main declarations

- `not_lambda_col_m2_of_isDoctor`
- `patient_hits_special_imp_sick`
- `case1_doc`
- `case1_gamma_doc`
- `case1_doctorTrigger`

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3, Cases `1-doc` and `1γ-doc` (Figure 5).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Disjointness Between Doctors/Patients and Special Configurations -/

section DoctorDisjointness

/-- An uncolored doctor vertex cannot lie in column `sp.col - 2` of any `Λ`-family special
configuration. -/
lemma not_lambda_col_m2_of_isDoctor {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hkl : sp.kind.IsLambda)
    {v : Fin 4 × Fin n} (hdoc : IsDoctor docs v) : (v.2 : ℤ) ≠ (sp.col : ℤ) - 2 := by
  intro hcol
  have hv := h.validSpecials hm
  have hcol_pat : ∃ (a : Fin 4) (hb : 2 ≤ sp.col ∧ sp.col < n),
      colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) - 2) = some a ∧
      colAt c (flipRow sp.hflip 3) ((sp.col : ℤ) - 2) = some a ∧
      ¬ IsDoctor docs (flipRow sp.hflip 0, ⟨sp.col - 2, by omega⟩) ∧
      ¬ IsDoctor docs (flipRow sp.hflip 2, ⟨sp.col - 2, by omega⟩) := by
    cases hk : sp.kind <;> rw [hk] at hkl
    · exact False.elim (SpecialKind.isLambda_D hkl)
    · exact False.elim (SpecialKind.isLambda_DP hkl)
    · exact False.elim (SpecialKind.isLambda_DP2 hkl)
    · rw [SpecialConfig.valid_L_iff hk] at hv
      obtain ⟨hb, a, _, _, _, _, _, _, _, hm1, hm3, _, hd0, hd2, _⟩ := hv
      exact ⟨a, ⟨hb.1, by omega⟩, hm1, hm3, hd0, hd2⟩
    · rw [SpecialConfig.valid_L2_iff hk] at hv
      obtain ⟨hb, a, _, _, _, _, _, _, _, hm1, hm3, _, hd0, hd2, _⟩ := hv
      exact ⟨a, ⟨by omega, by omega⟩, hm1, hm3, hd0, hd2⟩
    · rw [SpecialConfig.valid_LP_iff hk] at hv
      obtain ⟨hb, a, _, _, _, _, _, _, _, hm1, hm3, _, hd0, hd2, _⟩ := hv
      exact ⟨a, ⟨hb.1, by omega⟩, hm1, hm3, hd0, hd2⟩
    · rw [SpecialConfig.valid_LP2_iff hk] at hv
      obtain ⟨hb, a, _, _, _, _, _, _, _, hm1, hm3, _, hd0, hd2, _⟩ := hv
      exact ⟨a, ⟨by omega, by omega⟩, hm1, hm3, hd0, hd2⟩
  obtain ⟨a, hb, hm1, hm3, hd0, hd2⟩ := hcol_pat
  rcases v with ⟨rv, jv⟩
  have hjv : jv = ⟨sp.col - 2, by omega⟩ := Fin.ext (by dsimp at hcol ⊢; omega)
  rw [hjv] at hdoc
  rw [← flipRow_flipRow sp.hflip rv] at hdoc
  rcases fin4_eq_cases (flipRow sp.hflip rv) with hk | hk | hk | hk <;> rw [hk] at hdoc
  · exact hd0 hdoc
  · exact h.validDocs.not_isDoctor_of_isSome (by
      rw [← colAt_fin c, show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) = (sp.col : ℤ) - 2 by
        dsimp; omega, hm1]; rfl) hdoc
  · exact hd2 hdoc
  · exact h.validDocs.not_isDoctor_of_isSome (by
      rw [← colAt_fin c, show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) = (sp.col : ℤ) - 2 by
        dsimp; omega, hm3]; rfl) hdoc

/-- A sound patient `p` whose doctor `vB` does not hit `sp.HitsCase1` can only hit `sp.HitsCase1`
(or `sp.col - 2` for `Λ`-family `sp`) if `p` is itself the sick vertex of a `.D`/`.DP`/`.DP2`. -/
lemma patient_hits_special_imp_sick {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) {p d₁ d₂ vB : Fin 4 × Fin n}
    (hp : docs p = some (d₁, d₂)) (hvB : vB = d₁ ∨ vB = d₂) (hnoB : ¬ sp.HitsCase1 c vB) :
    (sp.HitsCase1 c p ∨ (sp.kind.IsLambda ∧ (p.2 : ℤ) = (sp.col : ℤ) - 2)) →
      sp.sickCoord = (p.1, (p.2 : ℤ)) ∧
        (sp.kind = .D ∨ sp.kind = .DP ∨ sp.kind = .DP2) := by
  intro hhit
  have hns : ¬ IsSafeVertex c p := (h.validDocs.1 p d₁ d₂ hp).1
  have hv := h.validSpecials hm
  rcases p with ⟨rp, jp⟩
  cases hk : sp.kind
  · rw [SpecialConfig.valid_D_iff hk] at hv
    obtain ⟨hb, a, b, _, _, _, h01, h11, h21, h31, h02, h12, h22, h32, _, _, _⟩ := hv
    have hhit' : (jp : ℤ) = (sp.col : ℤ) + 1 ∨ (jp : ℤ) = (sp.col : ℤ) + 2 :=
      hhit.elim (SpecialConfig.hitsCase1_D_iff hk).mp
        (fun h' ↦ False.elim (SpecialKind.isLambda_D (hk ▸ h'.1)))
    rcases hhit' with hj1 | hj2
    · rw [← flipRow_flipRow sp.hflip rp] at hns ⊢
      rcases fin4_eq_cases (flipRow sp.hflip rp) with hr | hr | hr | hr <;> rw [hr] at hns ⊢
      · exact False.elim (hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inl rfl)))
      · exact False.elim (hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hj1, h11]; rfl)))
      · exact ⟨by rw [SpecialConfig.sickCoord_of_D hk]; exact Prod.ext rfl hj1.symm, Or.inl rfl⟩
      · exact False.elim (hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inr rfl)))
    · exfalso
      rw [← flipRow_flipRow sp.hflip rp] at hns
      rcases fin4_eq_cases (flipRow sp.hflip rp) with hr | hr | hr | hr <;> rw [hr] at hns
      · exact hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inl rfl))
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hj2, h12]; rfl))
      · exact hns (isSafeVertex_of_flip_vert_two (hj2.symm ▸ h12) (hj2.symm ▸ h32))
      · exact hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inr rfl))
  · rw [SpecialConfig.valid_DP_iff hk] at hv
    obtain ⟨hb, a, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31,
      h02, h12, h22, h32, h13, hd0, hd1⟩ := hv
    have hhit' := (SpecialConfig.hitsCase1_DP_iff hk).mp
      (hhit.resolve_right fun h' ↦ SpecialKind.isLambda_DP (hk ▸ h'.1))
    have hd_cases := stepDir_eq_cases sp.isRight
    rcases hhit' with ⟨hrp, hjp⟩ | hjp | hjp | hjp
    · exfalso; dsimp only at hrp hjp; subst hrp
      have hjeq : jp = ⟨((sp.col : ℤ) - stepDir sp.isRight).toNat, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact hns (hjeq ▸ hsafe)
    · exfalso
      rw [← flipRow_flipRow sp.hflip rp] at hns hp
      rcases fin4_eq_cases (flipRow sp.hflip rp) with hr | hr | hr | hr <;> rw [hr] at hns hp
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, h0]; rfl))
      · have hjeq : jp = ⟨sp.col, by rcases hd_cases with h' | h' <;> omega⟩ :=
          Fin.ext (by dsimp at hjp ⊢; omega)
        rw [hjeq] at hp
        have hdoc_hit : (vB.1 = flipRow sp.hflip 1 ∧ (vB.2 : ℤ) = (sp.col : ℤ) - stepDir sp.isRight)
            ∨ (vB.2 : ℤ) = (sp.col : ℤ) := by
          rcases hd0 with h' | h' <;> rw [h'] at hp <;>
            simp only [Option.some.injEq, Prod.mk.injEq] at hp <;>
            rcases hp with ⟨rfl, rfl⟩ <;> rcases hvB with rfl | rfl
          · exact Or.inl ⟨rfl, Int.toNat_of_nonneg hb.1⟩
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inl ⟨rfl, Int.toNat_of_nonneg hb.1⟩
        exact hnoB ((SpecialConfig.hitsCase1_DP_iff hk).mpr (hdoc_hit.imp id Or.inl))
      · exact hns (isSafeVertex_of_flip_corner (r₁ := 2) (r₂ := 3) (s := stepDir sp.isRight)
          (by rw [pathGraph_adj]; decide) hd_cases (hjp.symm ▸ h3) (by simpa [hjp] using h21))
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, h3]; rfl))
    · exfalso
      rw [← flipRow_flipRow sp.hflip rp] at hns hp
      rcases fin4_eq_cases (flipRow sp.hflip rp) with hr | hr | hr | hr <;> rw [hr] at hns hp
      · exact hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inl rfl))
      · have hjeq : jp = ⟨((sp.col : ℤ) + stepDir sp.isRight).toNat, by
            rcases hd_cases with h' | h' <;> omega⟩ :=
          Fin.ext (by dsimp at hjp ⊢; rcases hd_cases with h' | h' <;> omega)
        rw [hjeq] at hp
        have hdoc_hit : (vB.2 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight ∨
            (vB.2 : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight := by
          rcases hd1 with h' | h' <;> rw [h'] at hp <;>
            simp only [Option.some.injEq, Prod.mk.injEq] at hp <;>
            rcases hp with ⟨rfl, rfl⟩ <;> rcases hvB with rfl | rfl
          · exact Or.inl (Int.toNat_of_nonneg (by rcases hd_cases with h' | h' <;> omega))
          · exact Or.inr (Int.toNat_of_nonneg (by rcases hd_cases with h' | h' <;> omega))
          · exact Or.inr (Int.toNat_of_nonneg (by rcases hd_cases with h' | h' <;> omega))
          · exact Or.inl (Int.toNat_of_nonneg (by rcases hd_cases with h' | h' <;> omega))
        exact hnoB ((SpecialConfig.hitsCase1_DP_iff hk).mpr (Or.inr (Or.inr hdoc_hit)))
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, h21]; rfl))
      · exact hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inr rfl))
    · rw [← flipRow_flipRow sp.hflip rp] at hns ⊢
      rcases fin4_eq_cases (flipRow sp.hflip rp) with hr | hr | hr | hr <;> rw [hr] at hns ⊢
      · exact False.elim (hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, h02]; rfl)))
      · exact False.elim (hns (isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 0)
          (s := stepDir sp.isRight) (by rw [pathGraph_adj]; decide) hd_cases (hjp.symm ▸ h02)
          (by rw [show (jp : ℤ) + stepDir sp.isRight = (sp.col : ℤ) + 3 * stepDir sp.isRight
                by dsimp only at hjp; rcases hd_cases with hd' | hd' <;> omega]; exact h13)))
      · exact ⟨by rw [SpecialConfig.sickCoord_of_DP hk]; exact Prod.ext rfl hjp.symm,
          Or.inr (Or.inl rfl)⟩
      · exact False.elim (hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inr rfl)))
  · rw [SpecialConfig.valid_DP2_iff hk] at hv
    obtain ⟨hb, a, b, _, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12, hd0⟩ := hv
    have hhit' := (SpecialConfig.hitsCase1_DP2_iff hk).mp
      (hhit.resolve_right fun h' ↦ SpecialKind.isLambda_DP2 (hk ▸ h'.1))
    have hd_cases := stepDir_eq_cases sp.isRight
    rcases hhit' with ⟨hrp, hjp⟩ | hjp | hjp
    · exfalso; dsimp only at hrp hjp; subst hrp
      have hjeq : jp = ⟨((sp.col : ℤ) - stepDir sp.isRight).toNat, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact hns (hjeq ▸ hsafe)
    · exfalso
      rw [← flipRow_flipRow sp.hflip rp] at hns hp
      rcases fin4_eq_cases (flipRow sp.hflip rp) with hr | hr | hr | hr <;> rw [hr] at hns hp
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, h0]; rfl))
      · have hjeq : jp = ⟨sp.col, by rcases hd_cases with h' | h' <;> omega⟩ :=
          Fin.ext (by dsimp at hjp ⊢; omega)
        rw [hjeq] at hp
        have hdoc_hit : (vB.1 = flipRow sp.hflip 1 ∧ (vB.2 : ℤ) = (sp.col : ℤ) - stepDir sp.isRight)
            ∨ (vB.2 : ℤ) = (sp.col : ℤ) := by
          rcases hd0 with h' | h' <;> rw [h'] at hp <;>
            simp only [Option.some.injEq, Prod.mk.injEq] at hp <;>
            rcases hp with ⟨rfl, rfl⟩ <;> rcases hvB with rfl | rfl
          · exact Or.inl ⟨rfl, Int.toNat_of_nonneg hb.1⟩
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inl ⟨rfl, Int.toNat_of_nonneg hb.1⟩
        exact hnoB ((SpecialConfig.hitsCase1_DP2_iff hk).mpr (hdoc_hit.imp id Or.inl))
      · exact hns (isSafeVertex_of_flip_corner (r₁ := 2) (r₂ := 3) (s := stepDir sp.isRight)
          (by rw [pathGraph_adj]; decide) hd_cases (hjp.symm ▸ h3) (by simpa [hjp] using h21))
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, h3]; rfl))
    · rw [← flipRow_flipRow sp.hflip rp] at hns ⊢
      rcases fin4_eq_cases (flipRow sp.hflip rp) with hr | hr | hr | hr <;> rw [hr] at hns ⊢
      · exact False.elim (hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inl rfl)))
      · exact ⟨by rw [SpecialConfig.sickCoord_of_DP2 hk]; exact Prod.ext rfl hjp.symm,
          Or.inr (Or.inr rfl)⟩
      · exact False.elim (hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, h21]; rfl)))
      · exact False.elim (hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inr rfl)))
  all_goals
    exfalso
    have hcases : (jp : ℤ) = (sp.col : ℤ) ∨ (jp : ℤ) = (sp.col : ℤ) - 1 ∨
        (jp : ℤ) = (sp.col : ℤ) - 2 ∨
        ((sp.kind = .LP ∨ sp.kind = .LP2) ∧ (jp : ℤ) = (sp.col : ℤ) + 1) := by
      rcases hhit with hh | ⟨_, h2⟩
      · first
        | (rw [SpecialConfig.hitsCase1_L_iff hk] at hh;
           rcases hh with h1 | h2 | ⟨h3, _⟩; exact Or.inl h1; exact Or.inr (Or.inl h2);
           exact Or.inr (Or.inr (Or.inl h3)))
        | (rw [SpecialConfig.hitsCase1_L2_iff hk] at hh;
           rcases hh with h1 | h2 | ⟨h3, _⟩; exact Or.inl h1; exact Or.inr (Or.inl h2);
           exact Or.inr (Or.inr (Or.inl h3)))
        | (rw [SpecialConfig.hitsCase1_LP_iff hk] at hh;
           rcases hh with h0 | h1 | h2 | ⟨h3, _⟩;
           exact Or.inr (Or.inr (Or.inr ⟨Or.inl hk, h0⟩));
           exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3)))
        | (rw [SpecialConfig.hitsCase1_LP2_iff hk] at hh;
           rcases hh with h0 | h1 | h2 | ⟨h3, _⟩;
           exact Or.inr (Or.inr (Or.inr ⟨Or.inr hk, h0⟩));
           exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inl h2))
    have hcore : 2 ≤ sp.col ∧ sp.col + 1 < n ∧ ∃ a b : Fin 4,
        colAt c (flipRow sp.hflip 0) sp.col = some a ∧
        colAt c (flipRow sp.hflip 2) sp.col = some a ∧
        colAt c (flipRow sp.hflip 3) sp.col = some b ∧
        ColEmpty c ((sp.col : ℤ) - 1) ∧
        colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) - 2) = some a ∧
        colAt c (flipRow sp.hflip 3) ((sp.col : ℤ) - 2) = some a := by
      first
      | (rw [SpecialConfig.valid_L_iff hk] at hv
         obtain ⟨hb, a, b, _, h0, h2, h3, _, hemp, hm1, hm3, _⟩ := hv
         exact ⟨hb.1, hb.2, a, b, h0, h2, h3, hemp, hm1, hm3⟩)
      | (rw [SpecialConfig.valid_L2_iff hk] at hv
         obtain ⟨hb, a, b, _, h0, h2, h3, _, hemp, hm1, hm3, _⟩ := hv
         exact ⟨by omega, hb.2, a, b, h0, h2, h3, hemp, hm1, hm3⟩)
      | (rw [SpecialConfig.valid_LP_iff hk] at hv
         obtain ⟨hb, a, b, _, h0, h2, h3, _, hemp, hm1, hm3, _⟩ := hv
         exact ⟨hb.1, by omega, a, b, h0, h2, h3, hemp, hm1, hm3⟩)
      | (rw [SpecialConfig.valid_LP2_iff hk] at hv
         obtain ⟨hb, a, b, _, h0, h2, h3, _, hemp, hm1, hm3, _⟩ := hv
         exact ⟨by omega, by omega, a, b, h0, h2, h3, hemp, hm1, hm3⟩)
    obtain ⟨h2le, hlt, a, b, h0, h2, h3, hemp, hm1, hm3⟩ := hcore
    rcases hcases with hjp | hjp | hjp | ⟨hkind', hjp⟩
    · rw [← flipRow_flipRow sp.hflip rp] at hns
      rcases fin4_eq_cases (flipRow sp.hflip rp) with hr | hr | hr | hr <;> rw [hr] at hns
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, h0]; rfl))
      · exact hns (isSafeVertex_of_flip_vert (hjp.symm ▸ h0) (hjp.symm ▸ h2))
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, h2]; rfl))
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, h3]; rfl))
    · have hin : InBlock c jp := h.sound_inBlock (v := (rp, jp)) (by simp [hp])
      rcases hin with hne | ⟨hlast, _, _⟩
      · exact hne (hjp.symm ▸ hemp)
      · omega
    · rw [← flipRow_flipRow sp.hflip rp] at hns
      rcases fin4_eq_cases (flipRow sp.hflip rp) with hr | hr | hr | hr <;> rw [hr] at hns
      · exact hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inl rfl))
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, hm1]; rfl))
      · exact hns (isSafeVertex_of_flip_vert_two (hjp.symm ▸ hm1) (hjp.symm ▸ hm3))
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, hm3]; rfl))
    · have hlp_data : ∃ hb : sp.col + 2 < n, ∃ a' : Fin 4,
          colAt c (flipRow sp.hflip 2) sp.col = some a' ∧
          colAt c (flipRow sp.hflip 3) ((sp.col : ℤ) + 1) = some a' ∧
          (docs (flipRow sp.hflip 1, ⟨sp.col + 1, by omega⟩) =
            some ((flipRow sp.hflip 0, ⟨sp.col + 1, by omega⟩),
              (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩)) ∨
          docs (flipRow sp.hflip 1, ⟨sp.col + 1, by omega⟩) =
            some ((flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩),
              (flipRow sp.hflip 0, ⟨sp.col + 1, by omega⟩))) := by
        rcases hkind' with hlp | hlp2
        · rw [SpecialConfig.valid_LP_iff hlp] at hv
          obtain ⟨hb, a', _, _, _, h2', _, _, _, _, _, _, _, _, _, _, _, _, _, hp3', _, hd'⟩ := hv
          exact ⟨hb.2, a', h2', hp3', hd'⟩
        · rw [SpecialConfig.valid_LP2_iff hlp2] at hv
          obtain ⟨hb, a', _, _, _, h2', _, _, _, _, _, _, _, _, _, _, _, _, _, hp3', _, hd'⟩ := hv
          exact ⟨hb.2, a', h2', hp3', hd'⟩
      obtain ⟨hb', a', h2', hp3', hd'⟩ := hlp_data
      rw [← flipRow_flipRow sp.hflip rp] at hns hp
      rcases fin4_eq_cases (flipRow sp.hflip rp) with hr | hr | hr | hr <;> rw [hr] at hns hp
      · exact hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inl rfl))
      · have hjeq : jp = ⟨sp.col + 1, by omega⟩ := Fin.ext (by dsimp at hjp ⊢; omega)
        rw [hjeq] at hp
        have hvB_col : (vB.2 : ℤ) = (sp.col : ℤ) + 1 := by
          rcases hd' with h' | h' <;> rw [h'] at hp <;>
            simp only [Option.some.injEq, Prod.mk.injEq] at hp <;>
            rcases hp with ⟨rfl, rfl⟩ <;> rcases hvB with rfl | rfl <;>
            simp [Nat.cast_add]
        rcases hkind' with hlp | hlp2
        · exact hnoB ((SpecialConfig.hitsCase1_LP_iff hlp).mpr (Or.inl hvB_col))
        · exact hnoB ((SpecialConfig.hitsCase1_LP2_iff hlp2).mpr (Or.inl hvB_col))
      · exact hns (isSafeVertex_of_flip_corner (r₁ := 2) (r₂ := 3) (s := -1)
          (by rw [pathGraph_adj]; decide) (Or.inr rfl) (hjp.symm ▸ hp3')
          (by rw [show (jp : ℤ) + -1 = (sp.col : ℤ) by omega]; exact h2'))
      · exact hns (isSafeVertex_of_isSome (by rw [← colAt_fin c, hjp, hp3']; rfl))

end DoctorDisjointness

/-! ### 2. Cases `1-doc`, `1γ-doc`, and Combined Doctor Trigger -/

section CasesDoc

/-- **Case `1-doc`** (`arXiv:2412.17668v1`, Section 3): Bob colors a doctor `vB` of a sound vertex
`p` not lying on any border, and no special configuration hits `vB`. Alice colors `p` with any
available color. -/
theorem case1_doc {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {p d₁ d₂ : Fin 4 × Fin n} (hp : docs p = some (d₁, d₂)) (hvB : vB = d₁ ∨ vB = d₂)
    (hp_int : ¬ IsLeftBorder c p.2 ∧ ¬ IsRightBorder c p.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hp_nsafe, hd_ne, hadj₁, hadj₂, hc₁, hc₂_d, _, _⟩ := h.validDocs.1 p d₁ d₂ hp
  have hp_none : c p = none := by
    cases hcp : c p with
    | none => rfl
    | some a => exact False.elim (hp_nsafe (isSafeVertex_of_isSome (by simp [hcp])))
  have hp_ne_vB : p ≠ vB := hvB.elim (fun h' ↦ h' ▸ hadj₁.ne) (fun h' ↦ h' ▸ hadj₂.ne)
  let c₁ := Function.update c vB (some aB)
  have hother : ∃ d' : Fin 4 × Fin n, (pathGraph 4 □ pathGraph n).Adj p d' ∧ c₁ d' = none := by
    rcases hvB with rfl | rfl
    · exact ⟨d₂, hadj₂, by dsimp [c₁]; rw [Function.update_of_ne hd_ne.symm]; exact hc₂_d⟩
    · exact ⟨d₁, hadj₁, by dsimp [c₁]; rw [Function.update_of_ne hd_ne]; exact hc₁⟩
  obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none
    (by dsimp [c₁]; rw [Function.update_of_ne hp_ne_vB]; exact hp_none) hother
  let c₂ := Function.update c₁ p (some aA)
  have hc₂_prop : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hext : ∀ u x, c u = some x → c₂ u = some x := case1_ext_of_two_moves hB hA
  have hp_safe₂ : IsSafeVertex c₂ p := isSafeVertex_of_isSome (by simp [c₂])
  let docs₁ : DoctorMap n := cleanDocs c₂ docs
  have hvd₁ : ValidDoctorMap c₂ docs₁ := by
    refine validDoctorMap_cleanDocs_of_extend hc₂_prop hext h.validDocs fun q x₁ x₂ hq hnsq ↦ ?_
    obtain ⟨_, _, _, _, hx₁, hx₂, _, _⟩ := h.validDocs.1 q x₁ x₂ hq
    have hqp : q ≠ p := fun h' ↦ hnsq (h' ▸ hp_safe₂)
    have hx_ne_B : x₁ ≠ vB ∧ x₂ ≠ vB := by
      constructor <;> intro heq
      · exact hqp (h.validDocs.2 q p x₁ x₂ d₁ d₂ hq hp
          (hvB.elim (fun h' ↦ Or.inl (heq.trans h')) (fun h' ↦ Or.inr (Or.inl (heq.trans h')))))
      · exact hqp (h.validDocs.2 q p x₁ x₂ d₁ d₂ hq hp
          (hvB.elim (fun h' ↦ Or.inr (Or.inr (Or.inl (heq.trans h'))))
            (fun h' ↦ Or.inr (Or.inr (Or.inr (heq.trans h'))))))
    have hx_ne_p : x₁ ≠ p ∧ x₂ ≠ p := by
      have hnp : ¬ IsDoctor docs p := h.validDocs.not_isDoctor_of_not_safe hp_nsafe
      exact ⟨fun h' ↦ hnp ⟨q, x₁, x₂, hq, Or.inl h'.symm⟩,
        fun h' ↦ hnp ⟨q, x₁, x₂, hq, Or.inr h'.symm⟩⟩
    exact ⟨by
        dsimp [c₂, c₁]; rw [Function.update_of_ne hx_ne_p.1, Function.update_of_ne hx_ne_B.1]
        exact hx₁,
      by
        dsimp [c₂, c₁]; rw [Function.update_of_ne hx_ne_p.2, Function.update_of_ne hx_ne_B.2]
        exact hx₂⟩
  have hvB_int : ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2 :=
    h.not_border_of_doctor_of_interior hp hvB hp_int
  have hvB_in : InBlock c vB.2 := by
    by_contra hnb; exact h.not_isDoctor_of_not_inBlock hnb ⟨p, d₁, d₂, hp, hvB⟩
  have hp_in : InBlock c p.2 := h.sound_inBlock (by simp [hp])
  have hnb_mod : ∀ j : Fin n, (j = vB.2 ∨ j = p.2) →
      ¬ IsLeftBorder c₂ j ∧ ¬ IsRightBorder c₂ j := by
    intro j hj
    have hj_in : InBlock c j := hj.elim (· ▸ hvB_in) (· ▸ hp_in)
    have hj_int : ¬ IsLeftBorder c j ∧ ¬ IsRightBorder c j := hj.elim (· ▸ hvB_int) (· ▸ hp_int)
    refine ⟨fun hlb₂ ↦ hj_int.1 ⟨hj_in, hlb₂.2.1, colEmpty_of_ext_rev hext hlb₂.2.2⟩,
      fun hrb₂ ↦ ?_⟩
    by_cases hleft0 : 0 < j.val ∧ ColEmpty c ((j : ℤ) - 1)
    · exact hj_int.1 ⟨hj_in, hleft0.1, hleft0.2⟩
    · exact hj_int.2 ⟨hj_in, hrb₂.2.1, colEmpty_of_ext_rev hext hrb₂.2.2.1, hleft0⟩
  have hsp_class : ∀ sp ∈ specials, sp.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp ∨
      (¬ sp.kind.IsLambda ∧ ∃ v : Fin 4 × Fin n, sp.sickCoord = (v.1, (v.2 : ℤ)) ∧
        (IsSafeVertex c₂ v ∨ IsSoundVertex docs₁ v)) := fun sp hm ↦ by
    by_cases hp_hit : sp.HitsCase1 c p ∨ (sp.kind.IsLambda ∧ (p.2 : ℤ) = (sp.col : ℤ) - 2)
    · obtain ⟨hsick, hk3⟩ := patient_hits_special_imp_sick h hm hp hvB (hnoSpec sp hm) hp_hit
      have hnl : ¬ sp.kind.IsLambda := by
        rcases hk3 with hk | hk | hk <;> rw [hk]
        · exact SpecialKind.isLambda_D
        · exact SpecialKind.isLambda_DP
        · exact SpecialKind.isLambda_DP2
      exact Or.inr (Or.inr ⟨hnl, p, hsick, Or.inl hp_safe₂⟩)
    · have hres := specialConfig_survives_of_disjoint h hc₂_prop hext
        (fun v x hv hns ↦ (cleanDocs_eq_some_iff c₂ docs v x.1 x.2).mpr ⟨hns, hv⟩)
        (fun v _ hd ↦ isDoctor_cleanDocs_imp hd) hm
        (fun r j hc0 hc2 ↦ by
          have hmem : (r, j) = p ∨ (r, j) = vB := by
            by_contra hnot; push Not at hnot
            have : c₂ (r, j) = c (r, j) := by
              dsimp [c₂, c₁]; rw [Function.update_of_ne hnot.1, Function.update_of_ne hnot.2]
            rw [this, hc0] at hc2; simp at hc2
          rcases hmem with rfl | rfl
          · exact not_or.mp hp_hit
          · exact ⟨hnoSpec sp hm, fun ⟨hkl, hcol⟩ ↦
              not_lambda_col_m2_of_isDoctor h hm hkl ⟨p, d₁, d₂, hp, hvB⟩ hcol⟩)
        (fun hk hb _ hns hnsd ↦ by
          have hnsd0 : ¬ IsSoundVertex docs (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩) :=
            fun hs0 ↦ by
              obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hs0
              exact hnsd (by
                change (cleanDocs c₂ docs _).isSome = true
                rw [(cleanDocs_eq_some_iff c₂ docs _ x₁ x₂).mpr ⟨hns, hx⟩]; rfl)
          have hnd3 := h.not_isDoctor_delta_r3 hm hk (hb := hb) hnsd0
          have hvsp := (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hm)
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnd2⟩ := hvsp
          exact ⟨fun hd ↦ hnd3 (isDoctor_cleanDocs_imp hd),
            fun hd ↦ hnd2 (isDoctor_cleanDocs_imp hd)⟩)
      rcases hres with h1 | h2 | ⟨hk, _, hb, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨by rw [hk]; exact SpecialKind.isLambda_D,
          (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩),
          by simp [SpecialConfig.sickCoord_of_D hk], h3⟩)
  classical
  let S₁ : List SpecialConfig :=
    specials.filter fun sp ↦ decide (sp.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp)
  refine aliceRestores_of_step h hB hA docs₁ S₁ hvd₁
    (fun v hv ↦ InBlock.mono hext (h.sound_inBlock (by
      obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hv
      simp [((cleanDocs_eq_some_iff c₂ docs v x₁ x₂).mp hx).2])))
    (fun sp hm ↦ by
      simp only [S₁, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2)
    (fun r j hbj ↦ by
      rcases h.block_status r hbj with hs | hsd | ⟨sp, hm, hsc⟩
      · exact Or.inl (hs.mono hc₂_prop hext)
      · exact (isSafeVertex_or_sound_cleanDocs hc₂_prop hext (Or.inr hsd)).imp id Or.inl
      · rcases hsp_class sp hm with h1 | h2 | ⟨_, v, hsc', hv_ok⟩
        · exact Or.inr (Or.inr ⟨sp, by simp [S₁, hm, h1], hsc⟩)
        · exact Or.inr (Or.inr ⟨sp, by simp [S₁, hm, h2], hsc⟩)
        · have heq : (r, j) = v := by
            rw [hsc'] at hsc; rcases Prod.mk.inj hsc with ⟨h1, h2⟩
            exact Prod.ext h1.symm (Fin.ext (by omega))
          exact (heq ▸ hv_ok).imp id Or.inl)
    (fun r j hmod hnb ↦ False.elim (hnb (hmod.elim (· ▸ hvB_in) (· ▸ hp_in))))
    (fun r j x _ _ _ hd hns ↦ (cleanDocs_eq_some_iff c₂ docs (r, j) x.1 x.2).mpr ⟨hns, hd⟩)
    (fun r j _ _ _ hd ↦ isDoctor_cleanDocs_imp hd)
    (fun j hmod hrb ↦ False.elim ((hnb_mod j hmod).2 hrb))
    (fun j hmod hlb ↦ False.elim ((hnb_mod j hmod).1 hlb))
    (fun j hmod hlb ↦ False.elim ((hnb_mod j hmod).1 hlb))
    (fun j _ _ _ sp hm hkl hcol ↦ by
      refine ⟨sp, ?_, hkl, hcol⟩
      simp only [S₁, List.mem_filter, decide_eq_true_eq]
      refine ⟨hm, ?_⟩
      rcases hsp_class sp hm with h1 | h2 | ⟨hnl, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · exact False.elim (hnl hkl))

/-- **Case `1γ-doc`** (`arXiv:2412.17668v1`, Section 3, Figure 5): Bob colors the interior doctor
`(r1, j - d)` of a `γ`-border at column `j` facing `isRight`. Alice colors the border doctor
`(r2, j)` with Bob's color `aB`, making `(r1, j)` safe and converting border `j` into `β`. -/
theorem case1_gamma_doc {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hj : IsBorderInDir c j isRight)
    (hgamma : IsGammaBorder c docs j isRight)
    {p d₁ d₂ : Fin 4 × Fin n} (hp : docs p = some (d₁, d₂)) (hp_col : p.2 = j)
    (hvB : vB = d₁ ∨ vB = d₂) (hvB_ne_col : vB.2 ≠ j) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hsafe, hdoc⟩ := hgamma
  obtain ⟨_, _, hemp_next, _, _⟩ := h.border_step_bounds hj
  let jPrev : Fin n := ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩
  have hjPrev_v : (jPrev : ℤ) = (j : ℤ) - stepDir isRight := Int.toNat_of_nonneg hb.1
  have hp_eq : p = (flipRow hf 1, j) := by
    rcases p with ⟨rp, jp⟩; dsimp only at hp_col; subst hp_col
    by_contra hne
    have hns : ¬ IsSafeVertex c (rp, jp) := (h.validDocs.1 (rp, jp) d₁ d₂ hp).1
    exact hns (isSafeVertex_of_gamma_ne h0 h3 hm2 (fun hr ↦ hne (Prod.ext hr rfl)))
  subst hp_eq
  have hvB_eq : vB = (flipRow hf 1, jPrev) := by
    rcases hdoc with hd | hd <;> rw [hd] at hp <;>
      simp only [Option.some.injEq, Prod.mk.injEq] at hp <;>
      rcases hp with ⟨rfl, rfl⟩ <;> rcases hvB with rfl | rfl
    · rfl
    · exact False.elim (hvB_ne_col rfl)
    · exact False.elim (hvB_ne_col rfl)
    · rfl
  have haB_ne_a : aB ≠ a := fun heq ↦ by
    have hadj : (pathGraph 4 □ pathGraph n).Adj vB (flipRow hf 2, jPrev) :=
      hvB_eq ▸ boxProd_adj_left.mpr (case1_adj_flipRow_12 hf)
    exact hB.adj_ne hadj (by rw [← colAt_fin c, hjPrev_v, heq]; exact hm2)
  let c₁ := Function.update c vB (some aB)
  let vA : Fin 4 × Fin n := (flipRow hf 2, j)
  have hvA_ne_vB : vA ≠ vB := fun h' ↦ hvB_ne_col (congrArg Prod.snd h').symm
  have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA aB := by
    rw [isLegalColorMove_grid_flip_iff hf isRight]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [colAt_update]; split_ifs with heq
      · exact False.elim (hvB_ne_col (Fin.ext (by omega)))
      · exact h2
    · intro r' hr'
      rw [colAt_update]; split_ifs with heq
      · exact False.elim (hvB_ne_col (Fin.ext (by omega)))
      · have hr'_cases : r' = 1 ∨ r' = 3 := by
          rcases fin4_eq_cases r' with h' | h' | h' | h' <;> subst h' <;>
            simp [pathGraph_adj] at hr' ⊢
        rcases hr'_cases with rfl | rfl
        · rw [h1]; simp
        · rw [h3]; exact fun hx ↦ haB_ne_a (Option.some.inj hx).symm
    · rw [colAt_update]; split_ifs with heq
      · exfalso
        have := (flipRow_inj hf).mp (heq.1.trans (congrArg Prod.fst hvB_eq))
        simp at this
      · rw [hm2]; exact fun hx ↦ haB_ne_a (Option.some.inj hx).symm
    · rw [colAt_update]; split_ifs with heq
      · exfalso
        have := (flipRow_inj hf).mp (heq.1.trans (congrArg Prod.fst hvB_eq))
        simp at this
      · rw [hemp_next]; simp
  let c₂ := Function.update c₁ vA (some aB)
  have hc₂_prop : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hext : ∀ u x, c u = some x → c₂ u = some x := case1_ext_of_two_moves hB hA
  have hsafe_p : IsSafeVertex c₂ (flipRow hf 1, j) := by
    refine isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 2) (s := -stepDir isRight) (a := aB)
      (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp) ?_ ?_
    · rw [colAt_fin]; dsimp [c₂, vA]; exact Function.update_self _ _ _
    · rw [← sub_eq_add_neg, ← hjPrev_v, colAt_fin]
      dsimp [c₂, c₁]; rw [← hvB_eq, Function.update_of_ne hvA_ne_vB.symm, Function.update_self]
  let docs₁ : DoctorMap n := cleanDocs c₂ docs
  have hvd₁ : ValidDoctorMap c₂ docs₁ := by
    refine validDoctorMap_cleanDocs_of_extend hc₂_prop hext h.validDocs fun q x₁ x₂ hq hnsq ↦ ?_
    obtain ⟨_, _, _, _, hx₁, hx₂, _, _⟩ := h.validDocs.1 q x₁ x₂ hq
    have hqp : q ≠ (flipRow hf 1, j) := fun h' ↦ hnsq (h' ▸ hsafe_p)
    have hne_both : ∀ x, (x = x₁ ∨ x = x₂) → x ≠ vB ∧ x ≠ vA := fun x hx ↦ by
      have hsame_pat : ∀ u, (u = (flipRow hf 1, jPrev) ∨ u = (flipRow hf 2, j)) → x ≠ u :=
        fun u hu heq ↦ by
          subst heq
          rcases hdoc with hd | hd
          · exact hqp (h.validDocs.2 q _ x₁ x₂ _ _ hq hd (by
              rcases hx with rfl | rfl <;> rcases hu with rfl | rfl <;> simp [jPrev, eq_comm]))
          · exact hqp (h.validDocs.2 q _ x₁ x₂ _ _ hq hd (by
              rcases hx with rfl | rfl <;> rcases hu with rfl | rfl <;> simp [jPrev, eq_comm]))
      exact ⟨hvB_eq ▸ hsame_pat _ (Or.inl rfl), hsame_pat _ (Or.inr rfl)⟩
    have h1n := hne_both x₁ (Or.inl rfl); have h2n := hne_both x₂ (Or.inr rfl)
    exact ⟨by
        dsimp [c₂, c₁]; rw [Function.update_of_ne h1n.2, Function.update_of_ne h1n.1]; exact hx₁,
      by
        dsimp [c₂, c₁]; rw [Function.update_of_ne h2n.2, Function.update_of_ne h2n.1]; exact hx₂⟩
  have hjPrev_in : InBlock c jPrev :=
    Or.inl (not_colEmpty_of_colAt_eq_some (hjPrev_v.symm ▸ hm2))
  have hj_in : InBlock c j := Or.inl hj.not_colEmpty
  have hbeta_j : IsBetaBorder c₂ j isRight := by
    refine ⟨hf, aB, ?_, ?_, Or.inl ?_⟩
    · rw [colAt_fin]; dsimp [c₂, vA]; exact Function.update_self _ _ _
    · rw [colAt_fin]; dsimp [c₂, c₁]
      rw [Function.update_of_ne (fun h' ↦ by
            have := (flipRow_inj hf).mp (Prod.mk.inj h').1; simp at this),
        Function.update_of_ne (fun h' ↦ hvB_ne_col (congrArg Prod.snd h').symm), ← colAt_fin c]
      exact h1
    · rw [← hjPrev_v, colAt_fin]; dsimp [c₂, c₁]
      rw [← hvB_eq, Function.update_of_ne hvA_ne_vB.symm, Function.update_self]
  have hj_not_other : ¬ IsBorderInDir c₂ j (!isRight) := fun hbo ↦ by
    have hemp_o : ColEmpty c₂ ((j : ℤ) - stepDir isRight) := by
      cases isRight
      · simp only [Bool.not_false, isBorderInDir_true] at hbo
        simpa [stepDir_false] using hbo.2.2.1
      · simp only [Bool.not_true, isBorderInDir_false] at hbo
        simpa [stepDir_true] using hbo.2.2
    exact not_colEmpty_of_colAt_eq_some (colAt_mono hext hm2) hemp_o
  have hjPrev_not_border : ∀ isR : Bool, ¬ IsBorderInDir c₂ jPrev isR := fun isR hbr ↦ by
    have hbr0 : IsBorderInDir c jPrev isR := by
      cases isR
      · exact ⟨hjPrev_in, hbr.2.1, colEmpty_of_ext_rev hext hbr.2.2⟩
      · by_cases hleft0 : 0 < jPrev.val ∧ ColEmpty c ((jPrev : ℤ) - 1)
        · exfalso
          cases isRight
          · exact hj.not_colEmpty (by
              have := hleft0.2; rwa [show (jPrev : ℤ) - 1 = (j : ℤ) by
                simp only [stepDir_false] at hjPrev_v; omega] at this)
          · exact not_colEmpty_of_ext hext hj.not_colEmpty (by
              have := hbr.2.2.1; rwa [show (jPrev : ℤ) + 1 = (j : ℤ) by
                simp only [stepDir_true] at hjPrev_v; omega] at this)
        · exact ⟨hjPrev_in, hbr.2.1, colEmpty_of_ext_rev hext hbr.2.2.1, hleft0⟩
    have hdoc_vB : IsDoctor docs (flipRow hf 1, jPrev) :=
      ⟨(flipRow hf 1, j), _, _, hp, hvB_eq ▸ hvB⟩
    rcases h.border_valid hbr0 with ⟨hf', a', h0', h2', hd1', hd3', _⟩ | hbeta' |
      ⟨_, hf', a', h0', h3', h1', h2', _, _, _, hgd'⟩ | hdelta' | hpi'
    · rw [← flipRow_flipRow hf' (flipRow hf 1)] at hdoc_vB
      rcases fin4_eq_cases (flipRow hf' (flipRow hf 1)) with hk | hk | hk | hk <;>
        rw [hk] at hdoc_vB
      · exact h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h0'; simp [h0']) hdoc_vB
      · exact hd1' hdoc_vB
      · exact h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h2'; simp [h2']) hdoc_vB
      · exact hd3' hdoc_vB
    · exact h.not_isDoctor_of_beta hbr0 hbeta' _ hdoc_vB
    · have hreq : flipRow hf 1 = flipRow hf' 2 := by
        by_contra hne'
        rw [← flipRow_flipRow hf' (flipRow hf 1)] at hdoc_vB hne'
        rcases fin4_eq_cases (flipRow hf' (flipRow hf 1)) with hk | hk | hk | hk <;>
          rw [hk] at hdoc_vB hne'
        · exact h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h0'; simp [h0']) hdoc_vB
        · exact h.validDocs.not_isDoctor_of_not_safe
            (hgd'.elim (fun hx ↦ (h.validDocs.1 _ _ _ hx).1)
              (fun hx ↦ (h.validDocs.1 _ _ _ hx).1)) hdoc_vB
        · exact hne' rfl
        · exact h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h3'; simp [h3']) hdoc_vB
      have hpeq : (flipRow hf 1, j) = (flipRow hf' 1, jPrev) := by
        have hvB_eq' : vB = (flipRow hf' 2, jPrev) := hvB_eq.trans (Prod.ext hreq rfl)
        rcases hgd' with hg | hg
        · exact h.validDocs.2 _ _ d₁ d₂ _ _ hp hg (hvB.elim
            (fun h1 ↦ Or.inr (Or.inl (h1.symm.trans hvB_eq')))
            (fun h2 ↦ Or.inr (Or.inr (Or.inr (h2.symm.trans hvB_eq')))))
        · exact h.validDocs.2 _ _ d₁ d₂ _ _ hp hg (hvB.elim
            (fun h1 ↦ Or.inl (h1.symm.trans hvB_eq'))
            (fun h2 ↦ Or.inr (Or.inr (Or.inl (h2.symm.trans hvB_eq')))))
      exact hvB_ne_col (hvB_eq ▸ (congrArg Prod.snd hpeq).symm)
    · exact h.not_isDoctor_of_delta hbr0 hdelta' _ hdoc_vB
    · exact h.not_isDoctor_of_pi hpi' _ hdoc_vB
  have hsp_ok : ∀ sp ∈ specials, sp.Valid c₂ docs₁ := fun sp hm ↦ by
    have hvA_nohit : ¬ sp.HitsCase1 c vA ∧
        ¬ (sp.kind.IsLambda ∧ (vA.2 : ℤ) = (sp.col : ℤ) - 2) := by
      have hdoc_vA : IsDoctor docs vA := ⟨(flipRow hf 1, j), _, _, hp, by
        rcases hdoc with hd | hd <;> rw [hd] at hp <;>
          simp only [Option.some.injEq, Prod.mk.injEq] at hp <;>
          rcases hp with ⟨rfl, rfl⟩
        · exact Or.inr rfl
        · exact Or.inl rfl⟩
      refine ⟨?_, fun ⟨hkl, hcol⟩ ↦ not_lambda_col_m2_of_isDoctor h hm hkl hdoc_vA hcol⟩
      intro hhit
      have hspv := h.validSpecials hm
      have hrow_some : ∀ r : Fin 4, (r = 1 ∨ r = 2) → colAt c r j = none := fun r hr ↦ by
        cases hf <;> rcases hr with rfl | rfl <;> simp_all
      have hrow03 : ∀ r : Fin 4, (r = 0 ∨ r = 3) → colAt c r j = some a := fun r hr ↦ by
        cases hf <;> rcases hr with rfl | rfl <;> simp_all
      cases hk : sp.kind
      · rw [SpecialConfig.hitsCase1_D_iff hk] at hhit; rw [SpecialConfig.valid_D_iff hk] at hspv
        obtain ⟨_, _, _, _, _, _, _, h11', _, _, _, h12', _, _, _, _, _⟩ := hspv
        rcases hhit with h1c | h2c
        · dsimp [vA] at h1c
          rw [← h1c, hrow_some _ (flipRow_eq_one_or_two sp.hflip (Or.inl rfl))] at h11'
          cases h11'
        · dsimp [vA] at h2c
          rw [← h2c, hrow_some _ (flipRow_eq_one_or_two sp.hflip (Or.inl rfl))] at h12'
          cases h12'
      · rw [SpecialConfig.hitsCase1_DP_iff hk] at hhit; rw [SpecialConfig.valid_DP_iff hk] at hspv
        obtain ⟨_, _, hm2', _, _, _, _, _, _, _, _, h21', _, _, _, _, h32', _, _, _⟩ := hspv
        rcases hhit with ⟨_, hcol⟩ | hcol | hcol | hcol
        · dsimp [vA] at hcol
          rw [← hcol, hrow_some _ (flipRow_eq_one_or_two sp.hflip (Or.inr rfl))] at hm2'
          cases hm2'
        · dsimp [vA] at hcol
          have hne_prev : ¬ ColEmpty c ((sp.col : ℤ) - stepDir sp.isRight) :=
            not_colEmpty_of_colAt_eq_some hm2'
          have hne_next : ¬ ColEmpty c ((sp.col : ℤ) + stepDir sp.isRight) :=
            not_colEmpty_of_colAt_eq_some h21'
          rcases stepDir_eq_cases isRight with hd | hd <;>
            rcases stepDir_eq_cases sp.isRight with hd' | hd'
          · exact hne_next (by rwa [show (sp.col : ℤ) + stepDir sp.isRight =
              (j : ℤ) + stepDir isRight by omega])
          · exact hne_prev (by rwa [show (sp.col : ℤ) - stepDir sp.isRight =
              (j : ℤ) + stepDir isRight by omega])
          · exact hne_prev (by rwa [show (sp.col : ℤ) - stepDir sp.isRight =
              (j : ℤ) + stepDir isRight by omega])
          · exact hne_next (by rwa [show (sp.col : ℤ) + stepDir sp.isRight =
              (j : ℤ) + stepDir isRight by omega])
        · dsimp [vA] at hcol
          rw [← hcol, hrow_some _ (flipRow_eq_one_or_two sp.hflip (Or.inr rfl))] at h21'
          cases h21'
        · dsimp [vA] at hcol
          rw [← hcol, hrow03 _ ((flipRow_border_iff sp.hflip 3).mpr (Or.inr rfl))] at h32'
          cases h32'
      · rw [SpecialConfig.hitsCase1_DP2_iff hk] at hhit; rw [SpecialConfig.valid_DP2_iff hk] at hspv
        obtain ⟨_, _, _, _, hm2', _, _, _, _, _, _, _, _, h21', _, _, _, _⟩ := hspv
        rcases hhit with ⟨_, hcol⟩ | hcol | hcol
        · dsimp [vA] at hcol
          rw [← hcol, hrow_some _ (flipRow_eq_one_or_two sp.hflip (Or.inr rfl))] at hm2'
          cases hm2'
        · dsimp [vA] at hcol
          have hne_prev : ¬ ColEmpty c ((sp.col : ℤ) - stepDir sp.isRight) :=
            not_colEmpty_of_colAt_eq_some hm2'
          have hne_next : ¬ ColEmpty c ((sp.col : ℤ) + stepDir sp.isRight) :=
            not_colEmpty_of_colAt_eq_some h21'
          rcases stepDir_eq_cases isRight with hd | hd <;>
            rcases stepDir_eq_cases sp.isRight with hd' | hd'
          · exact hne_next (by rwa [show (sp.col : ℤ) + stepDir sp.isRight =
              (j : ℤ) + stepDir isRight by omega])
          · exact hne_prev (by rwa [show (sp.col : ℤ) - stepDir sp.isRight =
              (j : ℤ) + stepDir isRight by omega])
          · exact hne_prev (by rwa [show (sp.col : ℤ) - stepDir sp.isRight =
              (j : ℤ) + stepDir isRight by omega])
          · exact hne_next (by rwa [show (sp.col : ℤ) + stepDir sp.isRight =
              (j : ℤ) + stepDir isRight by omega])
        · dsimp [vA] at hcol
          rw [← hcol, hrow_some _ (flipRow_eq_one_or_two sp.hflip (Or.inr rfl))] at h21'
          cases h21'
      all_goals
        have hkl : sp.kind.IsLambda := by simp [hk]
        have hcases : (j : ℤ) = (sp.col : ℤ) ∨ (j : ℤ) = (sp.col : ℤ) - 1 ∨
            (j : ℤ) = (sp.col : ℤ) - 2 ∨
            ((sp.kind = .LP ∨ sp.kind = .LP2) ∧ (j : ℤ) = (sp.col : ℤ) + 1) := by
          first
          | (rw [SpecialConfig.hitsCase1_L_iff hk] at hhit;
             rcases hhit with h1c | h2c | ⟨h3c, _⟩; exact Or.inl h1c; exact Or.inr (Or.inl h2c);
             exact Or.inr (Or.inr (Or.inl h3c)))
          | (rw [SpecialConfig.hitsCase1_L2_iff hk] at hhit;
             rcases hhit with h1c | h2c | ⟨h3c, _⟩; exact Or.inl h1c; exact Or.inr (Or.inl h2c);
             exact Or.inr (Or.inr (Or.inl h3c)))
          | (rw [SpecialConfig.hitsCase1_LP_iff hk] at hhit;
             rcases hhit with h0c | h1c | h2c | ⟨h3c, _⟩;
             exact Or.inr (Or.inr (Or.inr ⟨Or.inl hk, h0c⟩));
             exact Or.inl h1c; exact Or.inr (Or.inl h2c); exact Or.inr (Or.inr (Or.inl h3c)))
          | (rw [SpecialConfig.hitsCase1_LP2_iff hk] at hhit;
             rcases hhit with h0c | h1c | h2c | ⟨h3c, _⟩;
             exact Or.inr (Or.inr (Or.inr ⟨Or.inr hk, h0c⟩));
             exact Or.inl h1c; exact Or.inr (Or.inl h2c); exact Or.inr (Or.inr (Or.inl h3c)))
        rcases hcases with hcol | hcol | hcol | ⟨hkind', hcol⟩
        · have h2s : ∃ a', colAt c (flipRow sp.hflip 2) sp.col = some a' := by
            first
            | (rw [SpecialConfig.valid_L_iff hk] at hspv
               obtain ⟨_, a', _, _, _, h2', _⟩ := hspv; exact ⟨a', h2'⟩)
            | (rw [SpecialConfig.valid_L2_iff hk] at hspv
               obtain ⟨_, a', _, _, _, h2', _⟩ := hspv; exact ⟨a', h2'⟩)
            | (rw [SpecialConfig.valid_LP_iff hk] at hspv
               obtain ⟨_, a', _, _, _, h2', _⟩ := hspv; exact ⟨a', h2'⟩)
            | (rw [SpecialConfig.valid_LP2_iff hk] at hspv
               obtain ⟨_, a', _, _, _, h2', _⟩ := hspv; exact ⟨a', h2'⟩)
          obtain ⟨a', h2'⟩ := h2s
          rw [← hcol, hrow_some _ (flipRow_eq_one_or_two sp.hflip (Or.inr rfl))] at h2'; cases h2'
        · have hemp' : ColEmpty c ((sp.col : ℤ) - 1) := by
            first
            | (rw [SpecialConfig.valid_L_iff hk] at hspv
               obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := hspv; exact he)
            | (rw [SpecialConfig.valid_L2_iff hk] at hspv
               obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := hspv; exact he)
            | (rw [SpecialConfig.valid_LP_iff hk] at hspv
               obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := hspv; exact he)
            | (rw [SpecialConfig.valid_LP2_iff hk] at hspv
               obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := hspv; exact he)
          exact hj.not_colEmpty (hcol.symm ▸ hemp')
        · exact not_lambda_col_m2_of_isDoctor h hm hkl hdoc_vA hcol
        · have hp0_none : colAt c (flipRow sp.hflip 0) ((sp.col : ℤ) + 1) = none := by
            rcases hkind' with hlp | hlp2
            · rw [SpecialConfig.valid_LP_iff hlp] at hspv
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp0', _⟩ := hspv; exact hp0'
            · rw [SpecialConfig.valid_LP2_iff hlp2] at hspv
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp0', _⟩ := hspv; exact hp0'
          rw [← hcol, hrow03 _ ((flipRow_border_iff sp.hflip 0).mpr (Or.inl rfl))] at hp0_none
          cases hp0_none
    have hD_emp : sp.kind = .D → ColEmpty c₂ ((sp.col : ℤ) + 3) := fun hk ↦ by
      have hvsp := (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hm)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he3, _, _⟩ := hvsp
      have hne_j : (sp.col : ℤ) + 3 ≠ (j : ℤ) := fun h' ↦ hj.not_colEmpty (h' ▸ he3)
      have hne_p : (sp.col : ℤ) + 3 ≠ (jPrev : ℤ) := fun h' ↦
        not_colEmpty_of_colAt_eq_some (hjPrev_v.symm ▸ hm2) (h' ▸ he3)
      exact fun r ↦ by rw [colAt_eq_of_ne_col (by rw [hvB_eq]; exact hne_p) hne_j]; exact he3 r
    have hres := specialConfig_survives_of_disjoint h hc₂_prop hext
      (fun v x hv hns ↦ (cleanDocs_eq_some_iff c₂ docs v x.1 x.2).mpr ⟨hns, hv⟩)
      (fun v _ hd ↦ isDoctor_cleanDocs_imp hd) hm
      (fun r k hc0 hc2 ↦ by
        have hmem : (r, k) = vA ∨ (r, k) = vB := by
          by_contra hnot; push Not at hnot
          have : c₂ (r, k) = c (r, k) := by
            dsimp [c₂, c₁]; rw [Function.update_of_ne hnot.1, Function.update_of_ne hnot.2]
          rw [this, hc0] at hc2; simp at hc2
        rcases hmem with h1 | h2
        · have hk : k = j := congrArg Prod.snd h1
          rw [h1, hk]; exact hvA_nohit
        · have hk : k = vB.2 := congrArg Prod.snd h2
          rw [h2, hk]
          exact ⟨hnoSpec sp hm, fun ⟨hkl, hcol⟩ ↦
            not_lambda_col_m2_of_isDoctor h hm hkl ⟨(flipRow hf 1, j), d₁, d₂, hp, hvB⟩ hcol⟩)
      (fun hk _ hne3 _ _ ↦ False.elim (hne3 (hD_emp hk)))
    rcases hres with h1 | h2 | ⟨hk, hne3, _⟩
    · exact h1
    · exact False.elim
        (h2.2.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.1 (hD_emp h2.1))
    · exact False.elim (hne3 (hD_emp hk))
  refine aliceRestores_of_step h hB hA docs₁ specials hvd₁
    (fun v hv ↦ InBlock.mono hext (h.sound_inBlock (by
      obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hv
      simp [((cleanDocs_eq_some_iff c₂ docs v x₁ x₂).mp hx).2])))
    (fun sp hm ↦ Or.inl (hsp_ok sp hm))
    (fun r k hbk ↦ by
      rcases h.block_status r hbk with hs | hsd | ⟨sp, hm, hsc⟩
      · exact Or.inl (hs.mono hc₂_prop hext)
      · exact (isSafeVertex_or_sound_cleanDocs hc₂_prop hext (Or.inr hsd)).imp id Or.inl
      · exact Or.inr (Or.inr ⟨sp, hm, hsc⟩))
    (fun r k hmod hnb ↦ False.elim (hnb (hmod.elim (fun hk ↦ by rw [hk, hvB_eq]; exact hjPrev_in)
      (fun hk ↦ by rw [hk]; exact hj_in))))
    (fun r k x _ _ _ hd hns ↦ (cleanDocs_eq_some_iff c₂ docs (r, k) x.1 x.2).mpr ⟨hns, hd⟩)
    (fun r k _ _ _ hd ↦ isDoctor_cleanDocs_imp hd)
    (fun k hmod hrb ↦ by
      rcases hmod with rfl | rfl
      · exact False.elim (hjPrev_not_border true (by simpa [c₂, c₁, hvB_eq] using hrb))
      · cases isRight
        · exact False.elim (hj_not_other hrb)
        · exact Or.inr (Or.inl hbeta_j))
    (fun k hmod hlb ↦ by
      rcases hmod with rfl | rfl
      · exact False.elim (hjPrev_not_border false (by simpa [c₂, c₁, hvB_eq] using hlb))
      · cases isRight
        · exact Or.inr (Or.inl hbeta_j)
        · exact False.elim (hj_not_other hlb))
    (fun k hmod hlb ↦ by
      rcases hmod with rfl | rfl
      · exact False.elim (hjPrev_not_border false (by simpa [c₂, c₁, hvB_eq] using hlb))
      · cases isRight
        · exact Or.inl hbeta_j
        · exact False.elim (hj_not_other hlb))
    (fun _ _ _ _ sp hm hkl hcol ↦ ⟨sp, hm, hkl, hcol⟩)

/-- Combined handler for `IsCase1DoctorTrigger` (Cases `1-doc` and `1γ-doc`) when no special
configuration hits `vB`. -/
theorem case1_doctorTrigger {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (htrig : IsCase1DoctorTrigger c docs vB) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨p, d₁, d₂, hp, hvB, hcond⟩ := (isCase1DoctorTrigger_iff c docs vB).mp htrig
  by_cases hp_int : ¬ IsLeftBorder c p.2 ∧ ¬ IsRightBorder c p.2
  · exact case1_doc h hB hnoSpec hp hvB hp_int
  · have hvB_ne : vB.2 ≠ p.2 := hcond.resolve_right hp_int
    have hps : IsSoundVertex docs (p.1, p.2) := by rw [isSoundVertex_iff, Prod.mk.eta, hp]; rfl
    by_cases hlb : IsLeftBorder c p.2
    · exact case1_gamma_doc h hB hnoSpec (isRight := false) hlb
        (h.gamma_of_sound_on_border (isRight := false) hlb hps) hp rfl hvB hvB_ne
    · have hrb : IsRightBorder c p.2 := by tauto
      exact case1_gamma_doc h hB hnoSpec (isRight := true) hrb
        (h.gamma_of_sound_on_border (isRight := true) hrb hps) hp rfl hvB hvB_ne

end CasesDoc

end Papers.arxiv_2412_17668

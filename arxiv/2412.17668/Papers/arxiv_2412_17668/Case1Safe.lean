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
public import Papers.arxiv_2412_17668.Case1SafeBorders

/-!
# Case 1-Safe (`case1_safe`)

Formalization of Case 1-safe of Alice's winning $4$-coloring strategy on $P_4 \square P_n$
(`arXiv:2412.17668v1`, Section 3): Bob colors a non-border interior vertex that does not trigger
any active special configuration or doctor move. Alice responds in priority order:
1. Color a sick vertex of an active special configuration ($\Delta, \Delta', \Delta'_2, \Lambda,
   \Lambda_2, \Lambda', \Lambda'_2$).
2. Color a surviving sound vertex (including Case $1\gamma$, which turns a $\gamma$-border into a
   $\delta$-border).
3. Color an uncolored safe interior vertex.
4. Apply the border subcases ($1\delta, 1\pi, 1\alpha\beta F, 1\beta, 1\alpha 1\text{--}3$) via
   `case1_safe_borders`.

## Main declarations

- `case1_safe`

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3, Case 1-safe (Figures 6–8).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Interior Non-Trigger Properties and Non-$\Lambda$ Sick-Vertex Analysis -/

section SafePrelims

/-- An interior non-trigger vertex `vB` is neither a doctor nor in column `sp.col - 2` of any
$\Lambda$-family special configuration. -/
private lemma vB_not_doctor_and_miss_lambda {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} {vB : Fin 4 × Fin n}
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2) :
    ¬ IsDoctor docs vB ∧
    (∀ sp ∈ specials, ¬ (sp.kind.IsLambda ∧ (vB.2 : ℤ) = (sp.col : ℤ) - 2)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, d₁, d₂, hp, hvB⟩
    refine hnoDoc ⟨p, d₁, d₂, hp, hvB, ?_⟩
    by_cases hcol : vB.2 = p.2
    · exact Or.inr ⟨hcol ▸ hin.2.1, hcol ▸ hin.2.2⟩
    · exact Or.inl hcol
  · intro sp hm ⟨hkl, hcol⟩
    have hns : ¬ IsSingleColBlock c vB.2 := fun hsc ↦ hin.2.1 hsc.1
    refine hnoSpec sp hm ?_
    cases hk : sp.kind <;> rw [hk] at hkl
    · exact False.elim (SpecialKind.isLambda_D hkl)
    · exact False.elim (SpecialKind.isLambda_DP hkl)
    · exact False.elim (SpecialKind.isLambda_DP2 hkl)
    · exact (SpecialConfig.hitsCase1_L_iff hk).mpr (Or.inr (Or.inr ⟨hcol, hns⟩))
    · exact (SpecialConfig.hitsCase1_L2_iff hk).mpr (Or.inr (Or.inr ⟨hcol, hns⟩))
    · exact (SpecialConfig.hitsCase1_LP_iff hk).mpr (Or.inr (Or.inr (Or.inr ⟨hcol, hns⟩)))
    · exact (SpecialConfig.hitsCase1_LP2_iff hk).mpr (Or.inr (Or.inr (Or.inr ⟨hcol, hns⟩)))

/-- An interior block column `vB.2` cannot become a border column in any proper extension. -/
private lemma safe_not_border_vB {n : ℕ} {c c₂ : Fin 4 × Fin n → Option (Fin 4)}
    (hext : ∀ u x, c u = some x → c₂ u = some x) {j : Fin n}
    (hin : InBlock c j ∧ ¬ IsLeftBorder c j ∧ ¬ IsRightBorder c j) :
    ¬ IsLeftBorder c₂ j ∧ ¬ IsRightBorder c₂ j := by
  refine ⟨fun hlb ↦ hin.2.1 ⟨hin.1, hlb.2.1, colEmpty_of_ext_rev hext hlb.2.2⟩, fun hrb ↦ ?_⟩
  have hemp_r : ColEmpty c ((j : ℤ) + 1) := colEmpty_of_ext_rev hext hrb.2.2.1
  by_cases hl : 0 < j.val ∧ ColEmpty c ((j : ℤ) - 1)
  · exact hin.2.1 ⟨hin.1, hl.1, hl.2⟩
  · exact hin.2.2 ⟨hin.1, hrb.2.1, hemp_r, hl⟩

/-- Any vertex `v` that is not a doctor in `docs`, not in any special's `HitsCase1` or `col - 2`
except when `v` is the sick vertex, satisfies `specialConfig_survives_of_disjoint` cleanly.
Specifically, here we prove the exact geometric properties of `vA = sp.sickCoord` when `sp` is
`.D`, `.DP`, or `.DP2`. -/
private lemma sick_nonLambda_basic {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hnlam : ¬ sp.kind.IsLambda) :
    ∃ vA : Fin 4 × Fin n,
      sp.sickCoord = (vA.1, (vA.2 : ℤ)) ∧
      ¬ IsDoctor docs vA ∧
      InBlock c vA.2 ∧
      ¬ ColEmpty c ((vA.2 : ℤ) - 1) ∧ ¬ ColEmpty c ((vA.2 : ℤ) + 1) := by
  have hsp := h.validSpecials hm
  cases hk : sp.kind
  · rw [SpecialConfig.valid_D_iff hk] at hsp
    obtain ⟨hb, a, b, _, h0, _, _, h11, _, _, _, h12, _, _, _, _, _⟩ := hsp
    let j1 : Fin n := ⟨sp.col + 1, by omega⟩
    have hj1 : (j1 : ℤ) = (sp.col : ℤ) + 1 := by simp [j1, Nat.cast_add]
    exact ⟨(flipRow sp.hflip 2, j1),
      (by rw [SpecialConfig.sickCoord_of_D hk]; exact Prod.ext rfl hj1.symm),
      not_isDoctor_of_delta_cols h hm hk (Or.inl hj1),
      Or.inl (not_colEmpty_of_colAt_eq_some (hj1.symm ▸ h11)),
      (by rw [show (j1 : ℤ) - 1 = (sp.col : ℤ) by omega]; exact not_colEmpty_of_colAt_eq_some h0),
      (by rw [show (j1 : ℤ) + 1 = (sp.col : ℤ) + 2 by omega]
          exact not_colEmpty_of_colAt_eq_some h12)⟩
  · rw [SpecialConfig.valid_DP_iff hk] at hsp
    obtain ⟨hb, a, _, _, _, _, _, _, _, _, _, h21, _, h02, h12, h22, h32, h13, _, _⟩ := hsp
    have hdc := stepDir_eq_cases sp.isRight
    have hb2 : 0 ≤ (sp.col : ℤ) + 2 * stepDir sp.isRight ∧
        (sp.col : ℤ) + 2 * stepDir sp.isRight < n := by rcases hdc with hd | hd <;> omega
    let j2 : Fin n := ⟨((sp.col : ℤ) + 2 * stepDir sp.isRight).toNat, by omega⟩
    have hj2 : (j2 : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight := Int.toNat_of_nonneg hb2.1
    have hne_nb : ¬ ColEmpty c ((j2 : ℤ) - 1) ∧ ¬ ColEmpty c ((j2 : ℤ) + 1) := by
      rcases hdc with hd | hd
      · exact ⟨by rw [show (j2 : ℤ) - 1 = (sp.col : ℤ) + stepDir sp.isRight by omega]
                  exact not_colEmpty_of_colAt_eq_some h21,
          by rw [show (j2 : ℤ) + 1 = (sp.col : ℤ) + 3 * stepDir sp.isRight by omega]
             exact not_colEmpty_of_colAt_eq_some h13⟩
      · exact ⟨by rw [show (j2 : ℤ) - 1 = (sp.col : ℤ) + 3 * stepDir sp.isRight by omega]
                  exact not_colEmpty_of_colAt_eq_some h13,
          by rw [show (j2 : ℤ) + 1 = (sp.col : ℤ) + stepDir sp.isRight by omega]
             exact not_colEmpty_of_colAt_eq_some h21⟩
    have hnd : ¬ IsDoctor docs (flipRow sp.hflip 2, j2) := by
      rintro ⟨p, d₁, d₂, hp, hveq⟩
      obtain ⟨hns_p, _, hadj1, hadj2, _, _, hs1, hs2⟩ := h.validDocs.1 p d₁ d₂ hp
      have hadj : (pathGraph 4 □ pathGraph n).Adj (flipRow sp.hflip 2, j2) p :=
        (hveq.elim (· ▸ hadj1) (· ▸ hadj2)).symm
      have hs_vA : IsSafeVertex c (flipRow sp.hflip 2, j2) :=
        hveq.elim (· ▸ hs1) (· ▸ hs2)
      rcases p with ⟨ru, ju⟩
      rcases boxProd_adj.mp hadj with ⟨hr, hc⟩ | ⟨hj_a, hr⟩
      · dsimp only at hr hc; subst hc
        rw [← flipRow_flipRow sp.hflip ru] at hr hns_p
        have hr' := (flipRow_adj_iff sp.hflip 2 (flipRow sp.hflip ru)).mp hr
        rcases fin4_eq_cases (flipRow sp.hflip ru) with hm' | hm' | hm' | hm' <;>
          rw [hm'] at hr' hns_p
        · simp [pathGraph_adj] at hr'
        · exact hns_p (isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 0) (s := stepDir sp.isRight)
            (by rw [pathGraph_adj]; decide) hdc (hj2.symm ▸ h02)
            (by rw [show (j2 : ℤ) + stepDir sp.isRight =
                  (sp.col : ℤ) + 3 * stepDir sp.isRight by omega]; exact h13))
        · simp at hr'
        · exact hns_p (isSafeVertex_of_flip_row c sp.hflip j2 (Or.inr rfl))
      · dsimp only at hj_a hr; subst hr
        by_cases hju : (ju : ℤ) = (sp.col : ℤ) + stepDir sp.isRight
        · exact hns_p (isSafeVertex_of_isSome (by rw [← colAt_fin c, hju, h21]; rfl))
        · have hc_u : c (flipRow sp.hflip 2, ju) = none := by
            cases hcu : c (flipRow sp.hflip 2, ju) with
            | none => rfl
            | some _ => exact False.elim (hns_p (isSafeVertex_of_isSome (by simp [hcu])))
          refine not_isSafeVertex_of_three_uncol (flipRow_eq_one_or_two sp.hflip (Or.inr rfl))
            (by rcases hdc with hd | hd <;> omega) (by rcases hdc with hd | hd <;> omega)
            (by rw [← colAt_fin c, hj2]; exact h22)
            (fun heq ↦ by have := (flipRow_inj sp.hflip).mp (Prod.mk.inj heq).1; simp at this)
            (fun heq ↦ by
              have := congrArg Fin.val (Prod.mk.inj heq).2
              rcases pathGraph_adj.mp hj_a with h1 | h2 <;> omega)
            (fun heq ↦ by
              have := congrArg Fin.val (Prod.mk.inj heq).2
              rcases pathGraph_adj.mp hj_a with h1 | h2 <;> omega)
            (boxProd_adj_left.mpr (adj_flipRow_21 sp.hflip))
            (boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip))
            (boxProd_adj_right.mpr hj_a)
            (by rw [← colAt_fin c, hj2]; exact h12) (by rw [← colAt_fin c, hj2]; exact h32)
            hc_u hs_vA
    exact ⟨(flipRow sp.hflip 2, j2),
      (by rw [SpecialConfig.sickCoord_of_DP hk]; exact Prod.ext rfl hj2.symm),
      hnd, Or.inl (not_colEmpty_of_colAt_eq_some (hj2.symm ▸ h02)),
      hne_nb.1, hne_nb.2⟩
  · rw [SpecialConfig.valid_DP2_iff hk] at hsp
    obtain ⟨hb, a, b, hab, _, _, _, h0, _, h1, _, h01, h11, h21, _, _, h12, _⟩ := hsp
    have hdc := stepDir_eq_cases sp.isRight
    have hb1 : 0 ≤ (sp.col : ℤ) + stepDir sp.isRight ∧
        (sp.col : ℤ) + stepDir sp.isRight < n := by rcases hdc with hd | hd <;> omega
    let j1 : Fin n := ⟨((sp.col : ℤ) + stepDir sp.isRight).toNat, by omega⟩
    have hj1 : (j1 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight := Int.toNat_of_nonneg hb1.1
    have hne_nb : ¬ ColEmpty c ((j1 : ℤ) - 1) ∧ ¬ ColEmpty c ((j1 : ℤ) + 1) := by
      rcases hdc with hd | hd
      · exact ⟨by rw [show (j1 : ℤ) - 1 = (sp.col : ℤ) by omega]
                  exact not_colEmpty_of_colAt_eq_some h0,
          by rw [show (j1 : ℤ) + 1 = (sp.col : ℤ) + 2 * stepDir sp.isRight by omega]
             exact not_colEmpty_of_colAt_eq_some h12⟩
      · exact ⟨by rw [show (j1 : ℤ) - 1 = (sp.col : ℤ) + 2 * stepDir sp.isRight by omega]
                  exact not_colEmpty_of_colAt_eq_some h12,
          by rw [show (j1 : ℤ) + 1 = (sp.col : ℤ) by omega]
             exact not_colEmpty_of_colAt_eq_some h0⟩
    let j0 : Fin n := ⟨sp.col, by rcases hdc with hd | hd <;> omega⟩
    let j2 : Fin n := ⟨((sp.col : ℤ) + 2 * stepDir sp.isRight).toNat, by omega⟩
    have hj2 : (j2 : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight := Int.toNat_of_nonneg hb.2.2.1
    have hns_vA : ¬ IsSafeVertex c (flipRow sp.hflip 1, j1) := by
      refine not_isSafeVertex_of_two_uncol_distinct (flipRow_eq_one_or_two sp.hflip (Or.inl rfl))
        (by rcases hdc with hd | hd <;> omega) (by rcases hdc with hd | hd <;> omega)
        (by rw [← colAt_fin c, hj1]; exact h11)
        ⟨(flipRow sp.hflip 0, j1), (flipRow sp.hflip 1, j0),
          fun heq ↦ by have := (flipRow_inj sp.hflip).mp (Prod.mk.inj heq).1; simp at this,
          boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip),
          boxProd_adj_horiz_dir _ sp.isRight (Or.inr (by dsimp [j0]; omega)),
          by rw [← colAt_fin c, hj1]; exact h01, by rw [← colAt_fin c]; exact h1⟩
        fun u₁ u₂ x hne hu₁ hu₂ hcu₁ hcu₂ ↦ ?_
      have hmem : ∀ u, (pathGraph 4 □ pathGraph n).Adj (flipRow sp.hflip 1, j1) u →
          c u = some x → u = (flipRow sp.hflip 2, j1) ∨ u = (flipRow sp.hflip 1, j2) := by
        rintro ⟨ru, ju⟩ hadj hcx
        rcases boxProd_adj.mp hadj with ⟨hr, hc⟩ | ⟨hj_a, hr⟩
        · dsimp only at hr hc; subst hc
          rw [← flipRow_flipRow sp.hflip ru] at hr hcx ⊢
          have hr' := (flipRow_adj_iff sp.hflip 1 (flipRow sp.hflip ru)).mp hr
          rcases fin4_eq_cases (flipRow sp.hflip ru) with hm' | hm' | hm' | hm' <;>
            rw [hm'] at hr' hcx ⊢
          · rw [← colAt_fin c, hj1, h01] at hcx; cases hcx
          · simp at hr'
          · exact Or.inl rfl
          · simp [pathGraph_adj] at hr'
        · dsimp only at hj_a hr; subst hr
          rcases pathGraph_adj.mp hj_a with hlt | hgt <;> rcases hdc with hd | hd
          · exact Or.inr (Prod.ext rfl (Fin.ext (by
              have : (ju : ℤ) = (j2 : ℤ) := by omega
              exact (Nat.cast_inj (R := ℤ)).mp this)))
          · have hje : (ju : ℤ) = (sp.col : ℤ) := by omega
            rw [← colAt_fin c, hje, h1] at hcx; cases hcx
          · have hje : (ju : ℤ) = (sp.col : ℤ) := by omega
            rw [← colAt_fin c, hje, h1] at hcx; cases hcx
          · exact Or.inr (Prod.ext rfl (Fin.ext (by
              have : (ju : ℤ) = (j2 : ℤ) := by omega
              exact (Nat.cast_inj (R := ℤ)).mp this)))
      have hc_21 : c (flipRow sp.hflip 2, j1) = some a := by rw [← colAt_fin c, hj1]; exact h21
      have hc_12 : c (flipRow sp.hflip 1, j2) = some b := by rw [← colAt_fin c, hj2]; exact h12
      rcases hmem u₁ hu₁ hcu₁ with rfl | rfl <;> rcases hmem u₂ hu₂ hcu₂ with rfl | rfl
      · exact hne rfl
      · rw [hc_21] at hcu₁; rw [hc_12] at hcu₂
        exact hab (Option.some.inj (hcu₁.trans hcu₂.symm))
      · rw [hc_12] at hcu₁; rw [hc_21] at hcu₂
        exact hab (Option.some.inj (hcu₂.trans hcu₁.symm))
      · exact hne rfl
    exact ⟨(flipRow sp.hflip 1, j1),
      (by rw [SpecialConfig.sickCoord_of_DP2 hk]; exact Prod.ext rfl hj1.symm),
      h.validDocs.not_isDoctor_of_not_safe hns_vA,
      Or.inl (not_colEmpty_of_colAt_eq_some (hj1.symm ▸ h21)),
      hne_nb.1, hne_nb.2⟩
  all_goals exact False.elim (hnlam (by simp [hk]))

/-- If `vA` is the sick vertex of a non-$\Lambda$ special configuration `sp` and is not a doctor in
`docs`, then `vA` cannot hit any other special configuration `sp'` (nor `sp'.col - 2` if `sp'` is
$\Lambda$-family) unless `sp'.sickCoord = sp.sickCoord`. -/
private lemma sick_nonLambda_miss_other {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp sp' : SpecialConfig} (hm : sp ∈ specials) (hnlam : ¬ sp.kind.IsLambda)
    (hm' : sp' ∈ specials) {vA : Fin 4 × Fin n}
    (hvA_sc : sp.sickCoord = (vA.1, (vA.2 : ℤ))) (hvA_nd : ¬ IsDoctor docs vA)
    (hne_sc : sp'.sickCoord ≠ sp.sickCoord) :
    ¬ sp'.HitsCase1 c vA ∧ ¬ (sp'.kind.IsLambda ∧ (vA.2 : ℤ) = (sp'.col : ℤ) - 2) := by
  -- Characterize the column `vA.2` and uncoloredness of `vA` from `sp.Valid`.
  have hsp := h.validSpecials hm
  have hsp' := h.validSpecials hm'
  have hvA_none : c vA = none := by
    cases hk : sp.kind
    · rw [SpecialConfig.valid_D_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_D hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, _, _, h21, _⟩ := hsp
      rw [← colAt_fin c, ← (Prod.mk.inj hvA_sc).2, ← (Prod.mk.inj hvA_sc).1]; exact h21
    · rw [SpecialConfig.valid_DP_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h22, _⟩ := hsp
      rw [← colAt_fin c, ← (Prod.mk.inj hvA_sc).2, ← (Prod.mk.inj hvA_sc).1]; exact h22
    · rw [SpecialConfig.valid_DP2_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP2 hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h11, _⟩ := hsp
      rw [← colAt_fin c, ← (Prod.mk.inj hvA_sc).2, ← (Prod.mk.inj hvA_sc).1]; exact h11
    all_goals exact False.elim (hnlam (by simp [hk]))
  have hvA_not_row_border : vA.1 = 1 ∨ vA.1 = 2 := by
    cases hk : sp.kind
    · rw [SpecialConfig.sickCoord_of_D hk] at hvA_sc
      rw [← (Prod.mk.inj hvA_sc).1]; exact flipRow_eq_one_or_two sp.hflip (Or.inr rfl)
    · rw [SpecialConfig.sickCoord_of_DP hk] at hvA_sc
      rw [← (Prod.mk.inj hvA_sc).1]; exact flipRow_eq_one_or_two sp.hflip (Or.inr rfl)
    · rw [SpecialConfig.sickCoord_of_DP2 hk] at hvA_sc
      rw [← (Prod.mk.inj hvA_sc).1]; exact flipRow_eq_one_or_two sp.hflip (Or.inl rfl)
    all_goals exact False.elim (hnlam (by simp [hk]))
  -- Column `vA.2` has at most ONE colored vertex!
  have hvA_col_atmost1 : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ →
      colAt c r₁ (vA.2 : ℤ) = none ∨ colAt c r₂ (vA.2 : ℤ) = none := by
    have hmk : ∀ r₀ : Fin 4, (∀ r : Fin 4, r ≠ r₀ → colAt c r (vA.2 : ℤ) = none) →
        ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ → colAt c r₁ (vA.2 : ℤ) = none ∨ colAt c r₂ (vA.2 : ℤ) = none :=
      fun r₀ hall r₁ r₂ hne ↦
        if h1 : r₁ = r₀ then Or.inr (hall r₂ (fun h2 ↦ hne (h1.trans h2.symm)))
        else Or.inl (hall r₁ h1)
    cases hk : sp.kind
    · rw [SpecialConfig.valid_D_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_D hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, h01, _, h21, h31, _⟩ := hsp
      rw [(Prod.mk.inj hvA_sc).2] at h01 h21 h31
      refine hmk (flipRow sp.hflip 1) fun r hr ↦ ?_
      rw [← flipRow_flipRow sp.hflip r] at hr ⊢
      rcases fin4_eq_cases (flipRow sp.hflip r) with h' | h' | h' | h' <;> rw [h'] at hr ⊢
      · exact h01
      · exact False.elim (hr rfl)
      · exact h21
      · exact h31
    · rw [SpecialConfig.valid_DP_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, h22, h32, _⟩ := hsp
      rw [(Prod.mk.inj hvA_sc).2] at h12 h22 h32
      refine hmk (flipRow sp.hflip 0) fun r hr ↦ ?_
      rw [← flipRow_flipRow sp.hflip r] at hr ⊢
      rcases fin4_eq_cases (flipRow sp.hflip r) with h' | h' | h' | h' <;> rw [h'] at hr ⊢
      · exact False.elim (hr rfl)
      · exact h12
      · exact h22
      · exact h32
    · rw [SpecialConfig.valid_DP2_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP2 hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h01, h11, _, h31, _⟩ := hsp
      rw [(Prod.mk.inj hvA_sc).2] at h01 h11 h31
      refine hmk (flipRow sp.hflip 2) fun r hr ↦ ?_
      rw [← flipRow_flipRow sp.hflip r] at hr ⊢
      rcases fin4_eq_cases (flipRow sp.hflip r) with h' | h' | h' | h' <;> rw [h'] at hr ⊢
      · exact h01
      · exact h11
      · exact False.elim (hr rfl)
      · exact h31
    all_goals exact False.elim (hnlam (by simp [hk]))
  have hvA_col_ne_empty : ¬ ColEmpty c (vA.2 : ℤ) := by
    cases hk : sp.kind
    · rw [SpecialConfig.valid_D_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_D hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, _, h11, _⟩ := hsp
      exact not_colEmpty_of_colAt_eq_some ((Prod.mk.inj hvA_sc).2 ▸ h11)
    · rw [SpecialConfig.valid_DP_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h02, _⟩ := hsp
      exact not_colEmpty_of_colAt_eq_some ((Prod.mk.inj hvA_sc).2 ▸ h02)
    · rw [SpecialConfig.valid_DP2_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP2 hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h21, _⟩ := hsp
      exact not_colEmpty_of_colAt_eq_some ((Prod.mk.inj hvA_sc).2 ▸ h21)
    all_goals exact False.elim (hnlam (by simp [hk]))
  have hnot_two_col : ∀ {r₁ r₂ : Fin 4} {x₁ x₂ : Fin 4}, r₁ ≠ r₂ →
      colAt c r₁ (vA.2 : ℤ) = some x₁ → colAt c r₂ (vA.2 : ℤ) = some x₂ → False := by
    intro r₁ r₂ x₁ x₂ hne h1 h2
    rcases hvA_col_atmost1 r₁ r₂ hne with hn | hn
    · rw [hn] at h1; cases h1
    · rw [hn] at h2; cases h2
  -- Also `vA` cannot be a sound vertex of `docs` with a neighbor in column `vA.2` that already
  -- serves another patient — we check each `sp'.kind` cleanly!
  cases hk' : sp'.kind
  · refine ⟨?_, fun h' ↦ SpecialKind.isLambda_D (hk' ▸ h'.1)⟩
    rw [SpecialConfig.hitsCase1_D_iff hk']; rw [SpecialConfig.valid_D_iff hk'] at hsp'
    obtain ⟨_, _, _, _, _, _, _, h11', _, _, _, h12', _, h32', _⟩ := hsp'
    rintro (hc1 | hc2)
    · rw [← hc1] at h11'
      have hne_row : vA.1 ≠ flipRow sp'.hflip 2 := fun hr ↦ hne_sc (by
        rw [SpecialConfig.sickCoord_of_D hk', hvA_sc]; exact Prod.ext hr.symm hc1.symm)
      have hne_1 : vA.1 ≠ flipRow sp'.hflip 1 := fun hr ↦ by
        rw [← colAt_fin c, hr, h11'] at hvA_none; cases hvA_none
      rcases hvA_not_row_border with h1 | h2 <;> cases h' : sp'.hflip <;> simp_all
    · exact hnot_two_col
        (fun heq ↦ by have := (flipRow_inj sp'.hflip).mp heq; simp at this)
        (hc2 ▸ h12') (hc2 ▸ h32')
  · refine ⟨?_, fun h' ↦ SpecialKind.isLambda_DP (hk' ▸ h'.1)⟩
    rw [SpecialConfig.hitsCase1_DP_iff hk']; rw [SpecialConfig.valid_DP_iff hk'] at hsp'
    obtain ⟨hb', a', _, _, _, h0', h3', _, _, _, _, h21', _,
      h02', h12', _, _, _, hd0', hd1'⟩ := hsp'
    have hdc' := stepDir_eq_cases sp'.isRight
    rintro (⟨hr, hc⟩ | hc | hc | hc)
    · refine hvA_nd ?_
      have hjeq : vA.2 = ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩ :=
        Fin.ext (by dsimp; have := Int.toNat_of_nonneg hb'.1; omega)
      rw [show vA = (flipRow sp'.hflip 1,
        ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩) from Prod.ext hr hjeq]
      exact hd0'.elim (fun hx ↦ ⟨_, _, _, hx, Or.inl rfl⟩) (fun hx ↦ ⟨_, _, _, hx, Or.inr rfl⟩)
    · exact hnot_two_col
        (fun heq ↦ by have := (flipRow_inj sp'.hflip).mp heq; simp at this)
        (hc ▸ h0') (hc ▸ h3')
    · have hvA_r1 : vA.1 = flipRow sp'.hflip 1 := by
        have hne2 : vA.1 ≠ flipRow sp'.hflip 2 := fun hr ↦ by
          rw [← colAt_fin c, hr, hc, h21'] at hvA_none; cases hvA_none
        rcases hvA_not_row_border with h1 | h2 <;> cases h' : sp'.hflip <;> simp_all
      cases hk : sp.kind
      · rw [SpecialConfig.valid_D_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_D hk] at hvA_sc
        obtain ⟨_, _, _, _, _, h2, _, _, _, _, _, h12, _, _, _⟩ := hsp
        obtain ⟨_, _, _, _, _, _, _, h1', h2', _⟩ :=
          (SpecialConfig.valid_DP_iff hk').mp (h.validSpecials hm')
        have hcol_adj : (sp'.col : ℤ) = (sp.col : ℤ) ∨ (sp'.col : ℤ) = (sp.col : ℤ) + 2 := by
          have := (Prod.mk.inj hvA_sc).2; rcases hdc' with hd | hd <;> omega
        rcases hcol_adj with heq | heq
        · rw [heq] at h1' h2'
          cases hf1 : sp.hflip <;> cases hf2 : sp'.hflip <;>
            simp only [hf1, hf2, flipRow_false, flipRow_true] at h2 h1' h2'
          · rw [h2'] at h2; cases h2
          · change colAt c 2 _ = none at h1'; rw [h1'] at h2; cases h2
          · change colAt c 1 _ = some _ at h2; rw [h1'] at h2; cases h2
          · change colAt c 1 _ = some _ at h2; change colAt c 1 _ = none at h2'
            rw [h2'] at h2; cases h2
        · rw [heq] at h1' h2'
          cases hf1 : sp.hflip <;> cases hf2 : sp'.hflip <;>
            simp only [hf1, hf2, flipRow_false, flipRow_true] at h12 h1' h2'
          · rw [h1'] at h12; cases h12
          · change colAt c 1 _ = none at h2'; rw [h2'] at h12; cases h12
          · change colAt c 2 _ = some _ at h12; rw [h2'] at h12; cases h12
          · change colAt c 2 _ = some _ at h12; change colAt c 2 _ = none at h1'
            rw [h1'] at h12; cases h12
      · rw [SpecialConfig.valid_DP_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP hk] at hvA_sc
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h12, h22, _⟩ := hsp
        rw [(Prod.mk.inj hvA_sc).2] at h12 h22; rw [← hc] at h21'
        cases hf1 : sp.hflip <;> cases hf2 : sp'.hflip <;>
          simp only [hf1, hf2, flipRow_false, flipRow_true] at h12 h22 h21'
        · rw [h22] at h21'; cases h21'
        · change colAt c 1 _ = some _ at h21'; rw [h12] at h21'; cases h21'
        · change colAt c 2 _ = none at h12; rw [h12] at h21'; cases h21'
        · change colAt c 1 _ = none at h22; change colAt c 1 _ = some _ at h21'
          rw [h22] at h21'; cases h21'
      · rw [SpecialConfig.valid_DP2_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP2 hk] at hvA_sc
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h21, _, _, h12, _⟩ := hsp
        have hfeq : sp.hflip = sp'.hflip := by
          have := (Prod.mk.inj hvA_sc).1.trans hvA_r1
          cases hf1 : sp.hflip <;> cases hf2 : sp'.hflip <;>
            simp only [hf1, hf2, flipRow_false, flipRow_true] at this ⊢ <;> simp at this
        rw [hfeq] at h12
        have hcol_cmp : (sp'.col : ℤ) + 2 * stepDir sp'.isRight =
            (sp.col : ℤ) + 2 * stepDir sp.isRight ∨
            (sp'.col : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight := by
          have := (Prod.mk.inj hvA_sc).2
          rcases stepDir_eq_cases sp.isRight with hd1 | hd1 <;>
            rcases hdc' with hd2 | hd2 <;> omega
        rcases hcol_cmp with heq | heq
        · rw [heq, h12] at h12'; cases h12'
        · obtain ⟨_, _, _, _, _, _, _, h1', _⟩ :=
            (SpecialConfig.valid_DP_iff hk').mp (h.validSpecials hm')
          rw [heq, h12] at h1'; cases h1'
      all_goals exact False.elim (hnlam (by simp [hk]))
    · have hvA_r1 : vA.1 = flipRow sp'.hflip 1 := by
        have hne2 : vA.1 ≠ flipRow sp'.hflip 2 := fun hr ↦ hne_sc (by
          rw [SpecialConfig.sickCoord_of_DP hk', hvA_sc]; exact Prod.ext hr.symm hc.symm)
        rcases hvA_not_row_border with h1 | h2 <;> cases h' : sp'.hflip <;> simp_all
      refine hvA_nd ?_
      have hjeq : vA.2 = ⟨((sp'.col : ℤ) + 2 * stepDir sp'.isRight).toNat, by
        rcases hdc' with hd | hd <;> omega⟩ :=
        Fin.ext (by dsimp; have := Int.toNat_of_nonneg (show 0 ≤ (sp'.col : ℤ) +
          2 * stepDir sp'.isRight by rcases hdc' with hd | hd <;> omega); omega)
      rw [show vA = (flipRow sp'.hflip 1,
        ⟨((sp'.col : ℤ) + 2 * stepDir sp'.isRight).toNat, by rcases hdc' with hd | hd <;> omega⟩)
        from Prod.ext hvA_r1 hjeq]
      exact hd1'.elim (fun hx ↦ ⟨_, _, _, hx, Or.inr rfl⟩) (fun hx ↦ ⟨_, _, _, hx, Or.inl rfl⟩)
  · refine ⟨?_, fun h' ↦ SpecialKind.isLambda_DP2 (hk' ▸ h'.1)⟩
    rw [SpecialConfig.hitsCase1_DP2_iff hk']; rw [SpecialConfig.valid_DP2_iff hk'] at hsp'
    obtain ⟨hb', _, _, _, _, _, _, h0', h3', _, _, _, _, h21', _, _, _, hd0'⟩ := hsp'
    rintro (⟨hr, hc⟩ | hc | hc)
    · refine hvA_nd ?_
      have hjeq : vA.2 = ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩ :=
        Fin.ext (by dsimp; have := Int.toNat_of_nonneg hb'.1; omega)
      rw [show vA = (flipRow sp'.hflip 1,
        ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩) from Prod.ext hr hjeq]
      exact hd0'.elim (fun hx ↦ ⟨_, _, _, hx, Or.inl rfl⟩) (fun hx ↦ ⟨_, _, _, hx, Or.inr rfl⟩)
    · exact hnot_two_col
        (fun heq ↦ by have := (flipRow_inj sp'.hflip).mp heq; simp at this)
        (hc ▸ h0') (hc ▸ h3')
    · rw [← hc] at h21'
      have hne1 : vA.1 ≠ flipRow sp'.hflip 1 := fun hr ↦ hne_sc (by
        rw [SpecialConfig.sickCoord_of_DP2 hk', hvA_sc]; exact Prod.ext hr.symm hc.symm)
      have hne2 : vA.1 ≠ flipRow sp'.hflip 2 := fun hr ↦ by
        rw [← colAt_fin c, hr, h21'] at hvA_none; cases hvA_none
      rcases hvA_not_row_border with h1 | h2 <;> cases h' : sp'.hflip <;> simp_all
  all_goals
    have hkl' : sp'.kind.IsLambda := by simp [hk']
    obtain ⟨_, _, _, _, h0', h2', _, _, hemp', hm1', hm3', _⟩ := lambda_common_valid hkl' hsp'
    have hnot_m2 : (vA.2 : ℤ) ≠ (sp'.col : ℤ) - 2 := fun hc ↦
      hnot_two_col (fun heq ↦ by have := (flipRow_inj sp'.hflip).mp heq; simp at this)
        (hc ▸ hm1') (hc ▸ hm3')
    refine ⟨?_, fun h' ↦ hnot_m2 h'.2⟩
    intro hhit
    have hcol_cases : (vA.2 : ℤ) = (sp'.col : ℤ) ∨ (vA.2 : ℤ) = (sp'.col : ℤ) - 1 ∨
        ((sp'.kind = .LP ∨ sp'.kind = .LP2) ∧ (vA.2 : ℤ) = (sp'.col : ℤ) + 1) := by
      first
      | (rw [SpecialConfig.hitsCase1_L_iff hk'] at hhit; rcases hhit with h1 | h2 | ⟨h3, _⟩;
         exact Or.inl h1; exact Or.inr (Or.inl h2); exact False.elim (hnot_m2 h3))
      | (rw [SpecialConfig.hitsCase1_L2_iff hk'] at hhit; rcases hhit with h1 | h2 | ⟨h3, _⟩;
         exact Or.inl h1; exact Or.inr (Or.inl h2); exact False.elim (hnot_m2 h3))
      | (rw [SpecialConfig.hitsCase1_LP_iff hk'] at hhit; rcases hhit with h0 | h1 | h2 | ⟨h3, _⟩;
         exact Or.inr (Or.inr ⟨Or.inl hk', h0⟩); exact Or.inl h1; exact Or.inr (Or.inl h2);
         exact False.elim (hnot_m2 h3))
      | (rw [SpecialConfig.hitsCase1_LP2_iff hk'] at hhit; rcases hhit with h0 | h1 | h2 | ⟨h3, _⟩;
         exact Or.inr (Or.inr ⟨Or.inr hk', h0⟩); exact Or.inl h1; exact Or.inr (Or.inl h2);
         exact False.elim (hnot_m2 h3))
    rcases hcol_cases with hc0 | hcm1 | ⟨hLP', hcp1⟩
    · exact hnot_two_col
        (fun heq ↦ by have := (flipRow_inj sp'.hflip).mp heq; simp at this)
        (hc0 ▸ h0') (hc0 ▸ h2')
    · exact hvA_col_ne_empty (hcm1.symm ▸ hemp')
    · obtain ⟨hbLP', _, _, _, hp1', hp2', _, _⟩ := lambdaPrime_valid_p1 h hm' hLP'
      rw [← hcp1] at hp1' hp2'
      have hdocs_lp : docs (flipRow sp'.hflip 1, ⟨sp'.col + 1, by omega⟩) =
            some ((flipRow sp'.hflip 0, ⟨sp'.col + 1, by omega⟩),
              (flipRow sp'.hflip 2, ⟨sp'.col + 1, by omega⟩)) ∨
          docs (flipRow sp'.hflip 1, ⟨sp'.col + 1, by omega⟩) =
            some ((flipRow sp'.hflip 2, ⟨sp'.col + 1, by omega⟩),
              (flipRow sp'.hflip 0, ⟨sp'.col + 1, by omega⟩)) := by
        rcases hLP' with h1 | h2
        · rw [SpecialConfig.valid_LP_iff h1] at hsp'
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdl⟩ := hsp'
          exact hdl
        · rw [SpecialConfig.valid_LP2_iff h2] at hsp'
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdl⟩ := hsp'
          exact hdl
      have hjeq1 : vA.2 = ⟨sp'.col + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hvA_r1 : vA.1 = flipRow sp'.hflip 1 := by
        have hne2 : vA.1 ≠ flipRow sp'.hflip 2 := fun hr ↦ hvA_nd (by
          rw [show vA = (flipRow sp'.hflip 2, ⟨sp'.col + 1, by omega⟩) from Prod.ext hr hjeq1]
          exact hdocs_lp.elim (fun hx ↦ ⟨_, _, _, hx, Or.inr rfl⟩)
            (fun hx ↦ ⟨_, _, _, hx, Or.inl rfl⟩))
        rcases hvA_not_row_border with h1 | h2 <;> cases h' : sp'.hflip <;> simp_all
      cases hk : sp.kind
      · rw [SpecialConfig.valid_D_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_D hk] at hvA_sc
        obtain ⟨_, _, _, _, _, _, _, h11, _⟩ := hsp
        rw [(Prod.mk.inj hvA_sc).2] at h11
        cases hf1 : sp.hflip <;> cases hf2 : sp'.hflip <;>
          simp only [hf1, hf2, flipRow_false, flipRow_true] at h11 hp1' hp2'
        · rw [hp1'] at h11; cases h11
        · change colAt c 1 _ = none at hp2'; rw [hp2'] at h11; cases h11
        · change colAt c 2 _ = some _ at h11; rw [hp2'] at h11; cases h11
        · change colAt c 2 _ = some _ at h11; change colAt c 2 _ = none at hp1'
          rw [hp1'] at h11; cases h11
      · rw [SpecialConfig.valid_DP_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP hk] at hvA_sc
        obtain ⟨hb, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd1⟩ := hsp
        have hdc := stepDir_eq_cases sp.isRight
        have hfeq : sp.hflip = !sp'.hflip := by
          have hrow := (Prod.mk.inj hvA_sc).1.trans hvA_r1
          cases hf1 : sp.hflip <;> cases hf2 : sp'.hflip
          · simp [hf1, hf2] at hrow
          · rfl
          · rfl
          · simp [hf1, hf2] at hrow
        have hdoc_eq : ((flipRow sp.hflip 1,
            (⟨((sp.col : ℤ) + 2 * stepDir sp.isRight).toNat,
              by rcases hdc with hd | hd <;> omega⟩ : Fin n)) : Fin 4 × Fin n) =
            (flipRow sp'.hflip 2, (⟨sp'.col + 1, by omega⟩ : Fin n)) := by
          refine Prod.ext (by rw [hfeq, flipRow_not_eq]; rfl) (Fin.ext ?_)
          have := (Prod.mk.inj hvA_sc).2
          have hnn : 0 ≤ (sp.col : ℤ) + 2 * stepDir sp.isRight := by
            rcases hdc with hd | hd <;> omega
          have htn := Int.toNat_of_nonneg hnn
          dsimp; omega
        rw [hdoc_eq] at hd1
        have hp_eq : ((flipRow sp.hflip 1,
            (⟨((sp.col : ℤ) + stepDir sp.isRight).toNat,
              by rcases hdc with hd | hd <;> omega⟩ : Fin n)) : Fin 4 × Fin n) =
            (flipRow sp'.hflip 1, (⟨sp'.col + 1, by omega⟩ : Fin n)) := by
          rcases hd1 with h1 | h1 <;> rcases hdocs_lp with h2 | h2
          · exact h.validDocs.2 _ _ _ _ _ _ h1 h2 (Or.inr (Or.inr (Or.inr rfl)))
          · exact h.validDocs.2 _ _ _ _ _ _ h1 h2 (Or.inr (Or.inr (Or.inl rfl)))
          · exact h.validDocs.2 _ _ _ _ _ _ h1 h2 (Or.inr (Or.inl rfl))
          · exact h.validDocs.2 _ _ _ _ _ _ h1 h2 (Or.inl rfl)
        have hcol_contra := congrArg Fin.val (Prod.mk.inj hp_eq).2
        have hnn1 : 0 ≤ (sp.col : ℤ) + stepDir sp.isRight := by rcases hdc with hd | hd <;> omega
        have htn1 := Int.toNat_of_nonneg hnn1
        have := (Prod.mk.inj hvA_sc).2
        dsimp at hcol_contra; rcases hdc with hd | hd <;> omega
      · rw [SpecialConfig.valid_DP2_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP2 hk] at hvA_sc
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h21, _⟩ := hsp
        rw [(Prod.mk.inj hvA_sc).2] at h21
        cases hf1 : sp.hflip <;> cases hf2 : sp'.hflip <;>
          simp only [hf1, hf2, flipRow_false, flipRow_true] at h21 hp1' hp2'
        · rw [hp2'] at h21; cases h21
        · change colAt c 2 _ = none at hp1'; rw [hp1'] at h21; cases h21
        · change colAt c 1 _ = some _ at h21; rw [hp1'] at h21; cases h21
        · change colAt c 1 _ = some _ at h21; change colAt c 1 _ = none at hp2'
          rw [hp2'] at h21; cases h21
      all_goals exact False.elim (hnlam (by simp [hk]))

end SafePrelims

/-! ### 2. Priority 1–3 Handlers (Sick, Sound / Case $1\gamma$, and Interior Safe Vertices) -/

section SafePriorities

/-- **Priority 1a**: active non-$\Lambda$ special configuration `sp` (`.D`, `.DP`, or `.DP2`);
Alice colors `sp.sickCoord`, making it safe and removing `sp` (and any co-located sick config). -/
private lemma case1_safe_sick_nonLambda {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hnlam : ¬ sp.kind.IsLambda) :
    AliceRestores (Function.update c vB (some aB)) := by
  classical
  let c₁ := Function.update c vB (some aB)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁ :=
    h.proper.update_of_isLegalColorMove hB
  obtain ⟨hvB_nd, hvB_nlam⟩ := vB_not_doctor_and_miss_lambda hnoSpec hnoDoc hin
  obtain ⟨vA, hvA_sc, hvA_nd, hvA_blk, hvA_neL, hvA_neR⟩ := sick_nonLambda_basic h hm hnlam
  -- `sp` is untouched by `vB`, hence `sp.Valid c₁ (cleanDocs c₁ docs)` or `.D` dissolved; in all
  -- cases `vA` still has a legal color move in `c₁`!
  have hA_ex : ∃ aA : Fin 4, (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA aA := by
    have hsp := h.validSpecials hm
    have hvB_ne_col : (vB.2 : ℤ) ≠ (vA.2 : ℤ) := fun hcol ↦ by
      refine hnoSpec sp hm ?_
      cases hk : sp.kind
      · rw [SpecialConfig.hitsCase1_D_iff hk]; rw [SpecialConfig.sickCoord_of_D hk] at hvA_sc
        exact Or.inl (hcol.trans (Prod.mk.inj hvA_sc).2.symm)
      · rw [SpecialConfig.hitsCase1_DP_iff hk]; rw [SpecialConfig.sickCoord_of_DP hk] at hvA_sc
        exact Or.inr (Or.inr (Or.inr (hcol.trans (Prod.mk.inj hvA_sc).2.symm)))
      · rw [SpecialConfig.hitsCase1_DP2_iff hk]; rw [SpecialConfig.sickCoord_of_DP2 hk] at hvA_sc
        exact Or.inr (Or.inr (hcol.trans (Prod.mk.inj hvA_sc).2.symm))
      all_goals exact False.elim (hnlam (by simp [hk]))
    have hcol_eq : ∀ r : Fin 4, c₁ (r, vA.2) = c (r, vA.2) := fun r ↦
      Function.update_of_ne (fun h' ↦ hvB_ne_col (by rw [congrArg Prod.snd h'])) _ _
    cases hk : sp.kind
    · rw [SpecialConfig.valid_D_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_D hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, _, _, h21, h31, _⟩ := hsp
      have hc2 : c₁ vA = none := by
        rw [hcol_eq vA.1, ← colAt_fin c, ← (Prod.mk.inj hvA_sc).2, ← (Prod.mk.inj hvA_sc).1]
        exact h21
      have hc3 : c₁ (flipRow sp.hflip 3, vA.2) = none := by
        rw [hcol_eq, ← colAt_fin c, ← (Prod.mk.inj hvA_sc).2]; exact h31
      exact exists_isLegalColorMove_of_exists_adj_none hc2 ⟨(flipRow sp.hflip 3, vA.2),
        by rw [show vA = (flipRow sp.hflip 2, vA.2) from Prod.ext (Prod.mk.inj hvA_sc).1.symm rfl]
           exact boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip), hc3⟩
    · rw [SpecialConfig.valid_DP_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h22, h32, _⟩ := hsp
      have hc2 : c₁ vA = none := by
        rw [hcol_eq vA.1, ← colAt_fin c, ← (Prod.mk.inj hvA_sc).2, ← (Prod.mk.inj hvA_sc).1]
        exact h22
      have hc3 : c₁ (flipRow sp.hflip 3, vA.2) = none := by
        rw [hcol_eq, ← colAt_fin c, ← (Prod.mk.inj hvA_sc).2]; exact h32
      exact exists_isLegalColorMove_of_exists_adj_none hc2 ⟨(flipRow sp.hflip 3, vA.2),
        by rw [show vA = (flipRow sp.hflip 2, vA.2) from Prod.ext (Prod.mk.inj hvA_sc).1.symm rfl]
           exact boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip), hc3⟩
    · rw [SpecialConfig.valid_DP2_iff hk] at hsp; rw [SpecialConfig.sickCoord_of_DP2 hk] at hvA_sc
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h01, h11, _⟩ := hsp
      have hc1 : c₁ vA = none := by
        rw [hcol_eq vA.1, ← colAt_fin c, ← (Prod.mk.inj hvA_sc).2, ← (Prod.mk.inj hvA_sc).1]
        exact h11
      have hc0 : c₁ (flipRow sp.hflip 0, vA.2) = none := by
        rw [hcol_eq, ← colAt_fin c, ← (Prod.mk.inj hvA_sc).2]; exact h01
      exact exists_isLegalColorMove_of_exists_adj_none hc1 ⟨(flipRow sp.hflip 0, vA.2),
        by rw [show vA = (flipRow sp.hflip 1, vA.2) from Prod.ext (Prod.mk.inj hvA_sc).1.symm rfl]
           exact boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip), hc0⟩
    all_goals exact False.elim (hnlam (by simp [hk]))
  obtain ⟨aA, hA⟩ := hA_ex
  let c₂ := Function.update c₁ vA (some aA)
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    hc₁.update_of_isLegalColorMove hA
  have hext : ∀ u x, c u = some x → c₂ u = some x := case1_ext_of_two_moves hB hA
  let docs₁ := cleanDocs c₂ docs
  have hvd₁ : ValidDoctorMap c₂ docs₁ :=
    validDoctorMap_cleanDocs_of_extend hc₂ hext h.validDocs fun p d₁ d₂ hp _ ↦ by
      obtain ⟨_, _, _, _, hc1, hc2, _, _⟩ := h.validDocs.1 p d₁ d₂ hp
      have h1B : d₁ ≠ vB := fun heq ↦ hvB_nd ⟨p, d₁, d₂, hp, Or.inl heq.symm⟩
      have h2B : d₂ ≠ vB := fun heq ↦ hvB_nd ⟨p, d₁, d₂, hp, Or.inr heq.symm⟩
      have h1A : d₁ ≠ vA := fun heq ↦ hvA_nd ⟨p, d₁, d₂, hp, Or.inl heq.symm⟩
      have h2A : d₂ ≠ vA := fun heq ↦ hvA_nd ⟨p, d₁, d₂, hp, Or.inr heq.symm⟩
      exact ⟨by
          dsimp only [c₂, c₁]; rw [Function.update_of_ne h1A, Function.update_of_ne h1B]; exact hc1,
        by
          dsimp only [c₂, c₁]; rw [Function.update_of_ne h2A, Function.update_of_ne h2B]; exact hc2⟩
  have hother_res : ∀ sp' ∈ specials, sp'.sickCoord ≠ sp.sickCoord →
      sp'.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp' ∨
        (sp'.kind = .D ∧ ¬ ColEmpty c₂ ((sp'.col : ℤ) + 3) ∧ ∃ hb' : sp'.col + 3 < n,
          IsSafeVertex c₂ (flipRow sp'.hflip 2, ⟨sp'.col + 1, by omega⟩) ∨
          IsSoundVertex docs₁ (flipRow sp'.hflip 2, ⟨sp'.col + 1, by omega⟩)) := by
    intro sp' hm' hne_sc
    refine specialConfig_survives_of_disjoint h hc₂ hext
      (fun v x hd hns ↦ (cleanDocs_eq_some_iff c₂ docs v x.1 x.2).mpr ⟨hns, hd⟩)
      (fun v _ hd ↦ isDoctor_cleanDocs_imp hd) hm' (fun r k hc0 hc2' ↦ ?_)
      (fun hk' _ _ _ _ ↦ ⟨fun hd ↦ not_isDoctor_of_delta_cols h hm' hk'
          (Or.inl (by simp [Nat.cast_add])) (isDoctor_cleanDocs_imp hd),
        fun hd ↦ not_isDoctor_of_delta_cols h hm' hk'
          (Or.inr (by simp [Nat.cast_add])) (isDoctor_cleanDocs_imp hd)⟩)
    have hmem : (r, k) = vB ∨ (r, k) = vA := by
      by_contra hnot; push Not at hnot
      have h' : c₂ (r, k) = c (r, k) := by
        dsimp only [c₂, c₁]; rw [Function.update_of_ne hnot.2, Function.update_of_ne hnot.1]
      rw [h', hc0] at hc2'; simp at hc2'
    rcases hmem with h1 | h2
    · have hk_eq : k = vB.2 := congrArg Prod.snd h1
      rw [h1, hk_eq]; exact ⟨hnoSpec sp' hm', hvB_nlam sp' hm'⟩
    · have hk_eq : k = vA.2 := congrArg Prod.snd h2
      rw [h2, hk_eq]; exact sick_nonLambda_miss_other h hm hnlam hm' hvA_sc hvA_nd hne_sc
  let S₁ : List SpecialConfig := specials.filter fun q ↦
    decide (q.sickCoord ≠ sp.sickCoord ∧ (q.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ q))
  have hnb_vB := safe_not_border_vB hext hin
  have hnb_vA : ¬ IsLeftBorder c₂ vA.2 ∧ ¬ IsRightBorder c₂ vA.2 :=
    ⟨fun hlb ↦ not_colEmpty_of_ext hext hvA_neL hlb.2.2,
     fun hrb ↦ not_colEmpty_of_ext hext hvA_neR hrb.2.2.1⟩
  refine aliceRestores_of_step h hB hA docs₁ S₁ hvd₁
    (fun v hv ↦ by
      obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.isSome_iff_exists.mp hv
      exact InBlock.mono hext (h.sound_inBlock
        (by rw [isSoundVertex_iff, ((cleanDocs_eq_some_iff c₂ docs v d₁ d₂).mp hd).2]; rfl)))
    (fun q hqm ↦ by simp only [S₁, List.mem_filter, decide_eq_true_eq] at hqm; exact hqm.2.2)
    (fun r k hbk ↦ by
      rcases h.block_status r hbk with hs | hsd | ⟨q, hqm, hsc⟩
      · exact Or.inl (hs.mono hc₂ hext)
      · by_cases hs₂ : IsSafeVertex c₂ (r, k)
        · exact Or.inl hs₂
        · obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.isSome_iff_exists.mp hsd
          exact Or.inr (Or.inl (by
            rw [isSoundVertex_iff]; dsimp only [docs₁]
            rw [(cleanDocs_eq_some_iff c₂ docs (r, k) d₁ d₂).mpr ⟨hs₂, hd⟩]; rfl))
      · by_cases hqeq : q.sickCoord = sp.sickCoord
        · have hsc_eq := hvA_sc.symm.trans (hqeq.symm.trans hsc)
          have hveq : (r, k) = vA :=
            Prod.ext (Prod.mk.inj hsc_eq).1.symm
              (Fin.ext (by have := (Prod.mk.inj hsc_eq).2; omega))
          exact Or.inl (isSafeVertex_of_isSome (by rw [hveq]; simp))
        · rcases hother_res q hqm hqeq with hq1 | hq2 | ⟨hqk, _, hb', hdone⟩
          · exact Or.inr (Or.inr ⟨q, by
              simp only [S₁, List.mem_filter, decide_eq_true_eq]; exact ⟨hqm, hqeq, Or.inl hq1⟩,
              hsc⟩)
          · exact Or.inr (Or.inr ⟨q, by
              simp only [S₁, List.mem_filter, decide_eq_true_eq]; exact ⟨hqm, hqeq, Or.inr hq2⟩,
              hsc⟩)
          · rw [SpecialConfig.sickCoord_of_D hqk] at hsc
            have hveq : (r, k) = (flipRow q.hflip 2, ⟨q.col + 1, by omega⟩) :=
              Prod.ext (Prod.mk.inj hsc).1.symm
                (Fin.ext (by have := (Prod.mk.inj hsc).2; dsimp at this ⊢; omega))
            rw [hveq]; exact hdone.imp id Or.inl)
    (fun r k hmod hnb ↦ by
      rcases hmod with rfl | rfl
      · exact False.elim (hnb hin.1)
      · exact False.elim (hnb hvA_blk))
    (fun r k x _ _ _ hd hns ↦ (cleanDocs_eq_some_iff c₂ docs (r, k) x.1 x.2).mpr ⟨hns, hd⟩)
    (fun r k _ _ _ hd ↦ isDoctor_cleanDocs_imp hd)
    (fun k hmod hrb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.2 (h1 ▸ hrb)))
      (fun h2 ↦ False.elim (hnb_vA.2 (h2 ▸ hrb))))
    (fun k hmod hlb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.1 (h1 ▸ hlb)))
      (fun h2 ↦ False.elim (hnb_vA.1 (h2 ▸ hlb))))
    (fun k hmod hlb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.1 (h1 ▸ hlb)))
      (fun h2 ↦ False.elim (hnb_vA.1 (h2 ▸ hlb))))
    (fun k _ _ _ q hqm hkl hcol ↦ by
      have hqne : q.sickCoord ≠ sp.sickCoord := by
        intro heq
        obtain ⟨_, _, _, _, _, _, _, _, hemp', _⟩ := lambda_common_valid hkl (h.validSpecials hqm)
        rw [q.sickCoord_of_isLambda hkl, hvA_sc] at heq
        have hcol_e : (vA.2 : ℤ) = (q.col : ℤ) - 1 := (Prod.mk.inj heq).2.symm
        rcases hvA_blk with hne | ⟨hlast, _, _⟩
        · exact hne (hcol_e.symm ▸ hemp')
        · obtain ⟨hb', _⟩ := lambda_common_valid hkl (h.validSpecials hqm); omega
      rcases hother_res q hqm hqne with hq1 | hq2 | ⟨hqk, _⟩
      · exact ⟨q, by simp only [S₁, List.mem_filter, decide_eq_true_eq]
                     exact ⟨hqm, hqne, Or.inl hq1⟩, hkl, hcol⟩
      · exact False.elim (SpecialKind.isLambda_D (hq2.1 ▸ hkl))
      · exact False.elim (SpecialKind.isLambda_D (hqk ▸ hkl)))

/-- **Priority 1b**: active $\Lambda$-family special configuration `sp` (`.L`, `.L2`, `.LP`, or
`.LP2`); Alice colors its sick vertex `(flipRow sp.hflip 2, sp.col - 1)` with a color distinct from
`a`, merging the two blocks and making `(flipRow sp.hflip 1, sp.col - 1)` conditionally sound. -/
private lemma case1_safe_sick_lambda {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hkl : sp.kind.IsLambda) :
    AliceRestores (Function.update c vB (some aB)) := by
  classical
  let c₁ := Function.update c vB (some aB)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁ :=
    h.proper.update_of_isLegalColorMove hB
  obtain ⟨hvB_nd, hvB_nlam⟩ := vB_not_doctor_and_miss_lambda hnoSpec hnoDoc hin
  obtain ⟨hb, a, b, _, h0, h2, h3, h1, hemp, hm1, hm3, hd1, _, _, hne_p1, _, _⟩ :=
    lambda_common_valid hkl (h.validSpecials hm)
  let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
  let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
  let jm1 : Fin n := ⟨sp.col - 1, by omega⟩
  let j0 : Fin n := ⟨sp.col, by omega⟩
  have hjm1 : (jm1 : ℤ) = (sp.col : ℤ) - 1 := by dsimp [jm1]; omega
  have hvB_ne_m1 : (vB.2 : ℤ) ≠ (sp.col : ℤ) - 1 := fun hcol ↦ by
    rcases hin.1 with hne | ⟨hlast, _, _⟩
    · exact hne (hcol.symm ▸ hemp)
    · omega
  have hvB_ne_j0 : (vB.2 : ℤ) ≠ (sp.col : ℤ) := fun hcol ↦ by
    refine hnoSpec sp hm ?_
    cases hk : sp.kind <;> rw [hk] at hkl
    · exact False.elim (SpecialKind.isLambda_D hkl)
    · exact False.elim (SpecialKind.isLambda_DP hkl)
    · exact False.elim (SpecialKind.isLambda_DP2 hkl)
    · exact (SpecialConfig.hitsCase1_L_iff hk).mpr (Or.inl hcol)
    · exact (SpecialConfig.hitsCase1_L2_iff hk).mpr (Or.inl hcol)
    · exact (SpecialConfig.hitsCase1_LP_iff hk).mpr (Or.inr (Or.inl hcol))
    · exact (SpecialConfig.hitsCase1_LP2_iff hk).mpr (Or.inr (Or.inl hcol))
  have hemp1 : ColEmpty c₁ ((sp.col : ℤ) - 1) := colEmpty_update_of_ne hvB_ne_m1.symm hemp
  obtain ⟨aA, haA_a, haA_m2⟩ := exists_color_ne_two a ((colAt c₁ r2 ((sp.col : ℤ) - 2)).getD a)
  have hm2_ne : colAt c₁ r2 ((sp.col : ℤ) - 2) ≠ some aA := by
    cases hopt : colAt c₁ r2 ((sp.col : ℤ) - 2) with
    | none => simp
    | some x => rw [hopt] at haA_m2; exact fun heq ↦ haA_m2 (Option.some.inj heq).symm
  let vA : Fin 4 × Fin n := (r2, jm1)
  have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA aA := by
    rw [isLegalColorMove_grid_flip_iff sp.hflip true]
    simp only [stepDir_true, show (jm1 : ℤ) - 1 = (sp.col : ℤ) - 2 by omega,
      show (jm1 : ℤ) + 1 = (sp.col : ℤ) by omega]
    exact ⟨hjm1 ▸ hemp1 _, fun r' _ ↦ by rw [hjm1, hemp1 _]; simp, hm2_ne,
      by rw [colAt_mono (ext_of_move hB) h2]; exact fun heq ↦ haA_a (Option.some.inj heq).symm⟩
  let c₂ := Function.update c₁ vA (some aA)
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    hc₁.update_of_isLegalColorMove hA
  have hext : ∀ u x, c u = some x → c₂ u = some x := case1_ext_of_two_moves hB hA
  have hnd_vA : ¬ IsDoctor docs vA := not_isDoctor_of_lambda_cols h hm hkl (Or.inr (Or.inl hjm1))
  have hvd_clean : ValidDoctorMap c₂ (cleanDocs c₂ docs) :=
    validDoctorMap_cleanDocs_of_extend hc₂ hext h.validDocs fun p d₁ d₂ hp _ ↦ by
      obtain ⟨_, _, _, _, hc1, hc2, _, _⟩ := h.validDocs.1 p d₁ d₂ hp
      have h1B : d₁ ≠ vB := fun heq ↦ hvB_nd ⟨p, d₁, d₂, hp, Or.inl heq.symm⟩
      have h2B : d₂ ≠ vB := fun heq ↦ hvB_nd ⟨p, d₁, d₂, hp, Or.inr heq.symm⟩
      have h1A : d₁ ≠ vA := fun heq ↦ hnd_vA ⟨p, d₁, d₂, hp, Or.inl heq.symm⟩
      have h2A : d₂ ≠ vA := fun heq ↦ hnd_vA ⟨p, d₁, d₂, hp, Or.inr heq.symm⟩
      exact ⟨by
          dsimp only [c₂, c₁]; rw [Function.update_of_ne h1A, Function.update_of_ne h1B]; exact hc1,
        by
          dsimp only [c₂, c₁]; rw [Function.update_of_ne h2A, Function.update_of_ne h2B]; exact hc2⟩
  -- Conditionally make `(r1, jm1)` sound with doctors `(r0, jm1)` and `(r1, j0)`.
  let p : Fin 4 × Fin n := (r1, jm1)
  let d₁ : Fin 4 × Fin n := (r0, jm1)
  let d₂ : Fin 4 × Fin n := (r1, j0)
  let docs₁ : DoctorMap n :=
    if IsSafeVertex c₂ p then cleanDocs c₂ docs
    else Function.update (cleanDocs c₂ docs) p (some (d₁, d₂))
  have hvd₁ : ValidDoctorMap c₂ docs₁ := by
    dsimp only [docs₁]; split_ifs with hsp
    · exact hvd_clean
    · refine validDoctorMap_update_some hvd_clean hsp
        (fun heq ↦ by have := congrArg Fin.val (Prod.mk.inj heq).2; dsimp [jm1, j0] at this; omega)
        (boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip))
        (boxProd_adj_horiz_step r1 (Or.inl (by dsimp [jm1, j0]; omega)))
        (by rw [← colAt_fin c₂, colAt_update]; split_ifs with h'
            · have := (flipRow_inj sp.hflip).mp h'.1; simp at this
            · exact hjm1 ▸ hemp1 _)
        (by rw [← colAt_fin c₂, colAt_eq_of_ne_col (by dsimp [j0]; exact hvB_ne_j0.symm)
              (by dsimp [vA, jm1, j0]; omega)]; exact h1)
        (isSafeVertex_of_flip_row c₂ sp.hflip jm1 (Or.inl rfl))
        (isSafeVertex_of_flip_vert (colAt_mono hext h0) (colAt_mono hext h2))
        (fun hd ↦ not_isDoctor_of_lambda_cols h hm hkl (Or.inr (Or.inl hjm1))
          (isDoctor_cleanDocs_imp (isDoctor_update_none_imp hd)))
        (fun hd ↦ hd1 (isDoctor_cleanDocs_imp (isDoctor_update_none_imp hd)))
  have hdocs₁_agree : ∀ v : Fin 4 × Fin n, (v.2 : ℤ) ≠ (sp.col : ℤ) - 1 →
      docs₁ v = cleanDocs c₂ docs v := fun v hv ↦ by
    dsimp only [docs₁]; split_ifs with hsp
    · rfl
    · exact Function.update_of_ne (fun h' ↦ hv (by rw [h']; exact hjm1)) _ _
  have hdocs₁_doc : ∀ v : Fin 4 × Fin n, IsDoctor docs₁ v →
      IsDoctor docs v ∨ (v.2 : ℤ) = (sp.col : ℤ) - 1 ∨ (v.2 : ℤ) = (sp.col : ℤ) := by
    intro v hd
    dsimp only [docs₁] at hd; split_ifs at hd with hsp
    · exact Or.inl (isDoctor_cleanDocs_imp hd)
    · rcases hd with ⟨q, x, y, hq, hxy⟩
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩
        rcases hxy with rfl | rfl
        · exact Or.inr (Or.inl hjm1)
        · exact Or.inr (Or.inr rfl)
      · rw [Function.update_of_ne hqp] at hq
        exact Or.inl (isDoctor_cleanDocs_imp ⟨q, x, y, hq, hxy⟩)
  have hm1_ne : ¬ ColEmpty c₂ ((sp.col : ℤ) - 1) :=
    not_colEmpty_of_colAt_eq_some (show colAt c₂ r2 ((sp.col : ℤ) - 1) = some aA by
      rw [← hjm1, colAt_fin]; simp [c₂, vA])
  have hne_jm2 : ¬ ColEmpty c₂ ((sp.col : ℤ) - 2) :=
    not_colEmpty_of_colAt_eq_some (colAt_mono hext hm1)
  have hne_j0 : ¬ ColEmpty c₂ (sp.col : ℤ) :=
    not_colEmpty_of_colAt_eq_some (colAt_mono hext h0)
  have hne_jp1 : ¬ ColEmpty c₂ ((sp.col : ℤ) + 1) := not_colEmpty_of_ext hext hne_p1
  have hdoc_emp : ∀ v : Fin 4 × Fin n,
      (ColEmpty c₂ ((v.2 : ℤ) - 1) ∨ ColEmpty c₂ ((v.2 : ℤ) + 1)) →
      IsDoctor docs₁ v → IsDoctor docs v := fun v hce hd ↦ by
    rcases hdocs₁_doc v hd with h0' | h1' | h2'
    · exact h0'
    · exfalso; rcases hce with hl | hr
      · exact hne_jm2 (by rwa [show (sp.col : ℤ) - 2 = (v.2 : ℤ) - 1 by omega])
      · exact hne_j0 (by rwa [show (sp.col : ℤ) = (v.2 : ℤ) + 1 by omega])
    · exfalso; rcases hce with hl | hr
      · exact hm1_ne (by rwa [show (sp.col : ℤ) - 1 = (v.2 : ℤ) - 1 by omega])
      · exact hne_jp1 (by rwa [show (sp.col : ℤ) + 1 = (v.2 : ℤ) + 1 by omega])
  have hkeep : ∀ v x, docs v = some x → ¬ IsSafeVertex c₂ v → docs₁ v = some x :=
    fun v x hdv hns ↦ by
      have hv_ne : (v.2 : ℤ) ≠ (sp.col : ℤ) - 1 := fun hcol ↦ by
        rcases h.sound_inBlock (by rw [isSoundVertex_iff, hdv]; rfl) with hne | ⟨hlast, _, _⟩
        · exact hne (hcol.symm ▸ hemp)
        · omega
      rw [hdocs₁_agree v hv_ne]
      exact (cleanDocs_eq_some_iff c₂ docs v x.1 x.2).mpr ⟨hns, hdv⟩
  have hother_res : ∀ sp' ∈ specials, ¬ (sp'.kind.IsLambda ∧ sp'.col = sp.col) →
      sp'.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp' ∨
        (sp'.kind = .D ∧ ¬ ColEmpty c₂ ((sp'.col : ℤ) + 3) ∧ ∃ hb' : sp'.col + 3 < n,
          IsSafeVertex c₂ (flipRow sp'.hflip 2, ⟨sp'.col + 1, by omega⟩) ∨
          IsSoundVertex docs₁ (flipRow sp'.hflip 2, ⟨sp'.col + 1, by omega⟩)) := by
    intro sp' hm' hne_sp
    refine specialConfig_survives_of_disjoint h hc₂ hext hkeep hdoc_emp hm'
      (fun r k hc0 hc2' ↦ ?_) (fun hk' hb' _ _ _ ↦ ?_)
    · have hmem : (r, k) = vB ∨ (r, k) = vA := by
        by_contra hnot; push Not at hnot
        have h' : c₂ (r, k) = c (r, k) := by
          dsimp only [c₂, c₁]; rw [Function.update_of_ne hnot.2, Function.update_of_ne hnot.1]
        rw [h', hc0] at hc2'; simp at hc2'
      rcases hmem with h1 | h2
      · have hk_eq : k = vB.2 := congrArg Prod.snd h1
        rw [h1, hk_eq]; exact ⟨hnoSpec sp' hm', hvB_nlam sp' hm'⟩
      · have hk_eq : k = jm1 := congrArg Prod.snd h2
        rw [h2, hk_eq]
        exact lambda_other_miss h hm hkl hm' hne_sp (vB := vA) (vA := vA)
          (fun hk' ↦ by
            rw [SpecialConfig.hitsCase1_D_iff hk']
            obtain ⟨_, _, _, _, _, _, _, h11', _, _, _, h12', _⟩ :=
              (SpecialConfig.valid_D_iff hk').mp (h.validSpecials hm')
            rintro (h' | h')
            · exact not_colEmpty_of_colAt_eq_some h11' (by rw [← h', hjm1]; exact hemp)
            · exact not_colEmpty_of_colAt_eq_some h12' (by rw [← h', hjm1]; exact hemp))
          (fun hk' ↦ by
            rcases hk' with hk' | hk'
            · rw [SpecialConfig.hitsCase1_DP_iff hk']
              obtain ⟨_, _, hm2', _, _, h0', _, _, _, _, _, h21', _, h02', _⟩ :=
                (SpecialConfig.valid_DP_iff hk').mp (h.validSpecials hm')
              rintro (⟨_, h'⟩ | h' | h' | h')
              · exact not_colEmpty_of_colAt_eq_some hm2' (by rw [← h', hjm1]; exact hemp)
              · exact not_colEmpty_of_colAt_eq_some h0' (by rw [← h', hjm1]; exact hemp)
              · exact not_colEmpty_of_colAt_eq_some h21' (by rw [← h', hjm1]; exact hemp)
              · exact not_colEmpty_of_colAt_eq_some h02' (by rw [← h', hjm1]; exact hemp)
            · rw [SpecialConfig.hitsCase1_DP2_iff hk']
              obtain ⟨_, _, _, _, hm2', _, _, h0', _, _, _, _, _, h21', _⟩ :=
                (SpecialConfig.valid_DP2_iff hk').mp (h.validSpecials hm')
              rintro (⟨_, h'⟩ | h' | h')
              · exact not_colEmpty_of_colAt_eq_some hm2' (by rw [← h', hjm1]; exact hemp)
              · exact not_colEmpty_of_colAt_eq_some h0' (by rw [← h', hjm1]; exact hemp)
              · exact not_colEmpty_of_colAt_eq_some h21' (by rw [← h', hjm1]; exact hemp))
          (Or.inr (Or.inl hjm1)) (Or.inl hjm1) (Or.inr rfl)
    · obtain ⟨_, _, _, _, _, _, h01', h11', _, h31', h02', h12', h22', _, _, _, _⟩ :=
        (SpecialConfig.valid_D_iff hk').mp (h.validSpecials hm')
      refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
      · rcases hdocs₁_doc _ hd with hd0' | hc1 | hc2'
        · exact not_isDoctor_of_delta_cols h hm' hk' (Or.inl (by simp [Nat.cast_add])) hd0'
        · exact not_colEmpty_of_colAt_eq_some h11'
            (by rw [show (sp'.col : ℤ) + 1 = (sp.col : ℤ) - 1 by dsimp at hc1; omega]; exact hemp)
        · dsimp at hc2'; rw [show (sp'.col : ℤ) + 1 = (sp.col : ℤ) by omega] at h01' h31'
          cases h1' : sp'.hflip <;> cases h2' : sp.hflip <;> simp_all
      · rcases hdocs₁_doc _ hd with hd0' | hc1 | hc2'
        · exact not_isDoctor_of_delta_cols h hm' hk' (Or.inr (by simp [Nat.cast_add])) hd0'
        · exact not_colEmpty_of_colAt_eq_some h12'
            (by rw [show (sp'.col : ℤ) + 2 = (sp.col : ℤ) - 1 by dsimp at hc1; omega]; exact hemp)
        · dsimp at hc2'; rw [show (sp'.col : ℤ) + 2 = (sp.col : ℤ) by omega] at h02' h22'
          cases h1' : sp'.hflip <;> cases h2' : sp.hflip <;> simp_all
  have hjm1_ok : ∀ r : Fin 4, IsSafeVertex c₂ (r, jm1) ∨ IsSoundVertex docs₁ (r, jm1) := fun r ↦ by
    rw [← flipRow_flipRow sp.hflip r]
    rcases fin4_eq_cases (flipRow sp.hflip r) with h' | h' | h' | h' <;> rw [h']
    · exact Or.inl (isSafeVertex_of_flip_row c₂ sp.hflip jm1 (Or.inl rfl))
    · by_cases hsp : IsSafeVertex c₂ p
      · exact Or.inl hsp
      · refine Or.inr ?_
        rw [isSoundVertex_iff]; dsimp only [docs₁]
        rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (hsp hc)]; simp [p, r1]
    · exact Or.inl (isSafeVertex_of_isSome (by simp [c₂, vA, r2]))
    · exact Or.inl (isSafeVertex_of_flip_row c₂ sp.hflip jm1 (Or.inr rfl))
  let S₁ : List SpecialConfig := specials.filter fun q ↦
    decide (¬ (q.kind.IsLambda ∧ q.col = sp.col) ∧
      (q.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ q))
  have hnb_vB := safe_not_border_vB hext hin
  have hnb_jm1 : ¬ IsLeftBorder c₂ jm1 ∧ ¬ IsRightBorder c₂ jm1 :=
    ⟨fun hlb ↦ hne_jm2 (by rw [show (sp.col : ℤ) - 2 = (jm1 : ℤ) - 1 by omega]; exact hlb.2.2),
     fun hrb ↦ hne_j0 (by rw [show (sp.col : ℤ) = (jm1 : ℤ) + 1 by omega]; exact hrb.2.2.1)⟩
  refine aliceRestores_of_step h hB hA docs₁ S₁ hvd₁
    (fun v hv ↦ by
      by_cases hvm1 : (v.2 : ℤ) = (sp.col : ℤ) - 1
      · exact Or.inl (hvm1.symm ▸ hm1_ne)
      · rw [isSoundVertex_iff, hdocs₁_agree v hvm1] at hv
        obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hv
        exact InBlock.mono hext (h.sound_inBlock
          (by rw [isSoundVertex_iff, ((cleanDocs_eq_some_iff c₂ docs v x₁ x₂).mp hx).2]; rfl)))
    (fun q hqm ↦ by simp only [S₁, List.mem_filter, decide_eq_true_eq] at hqm; exact hqm.2.2)
    (fun r k hbk ↦ by
      rcases h.block_status r hbk with hs | hsd | ⟨q, hqm, hsc⟩
      · exact Or.inl (hs.mono hc₂ hext)
      · by_cases hs₂ : IsSafeVertex c₂ (r, k)
        · exact Or.inl hs₂
        · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsd
          exact Or.inr (Or.inl (by rw [isSoundVertex_iff, hkeep (r, k) x hx hs₂]; rfl))
      · by_cases hqeq : q.kind.IsLambda ∧ q.col = sp.col
        · obtain ⟨_, hqsc⟩ := lambda_same_col_hflip hkl (h.validSpecials hm)
            hqeq.1 (h.validSpecials hqm) hqeq.2
          rw [hqsc, sp.sickCoord_of_isLambda hkl] at hsc
          have hkeq : k = jm1 := Fin.ext (by
            have := (Prod.mk.inj hsc).2; dsimp [jm1] at this ⊢; omega)
          exact (hjm1_ok r).imp (fun h' ↦ hkeq.symm ▸ h') (fun h' ↦ Or.inl (hkeq.symm ▸ h'))
        · rcases hother_res q hqm hqeq with hq1 | hq2 | ⟨hqk, _, hb', hdone⟩
          · exact Or.inr (Or.inr ⟨q, by
              simp only [S₁, List.mem_filter, decide_eq_true_eq]; exact ⟨hqm, hqeq, Or.inl hq1⟩,
              hsc⟩)
          · exact Or.inr (Or.inr ⟨q, by
              simp only [S₁, List.mem_filter, decide_eq_true_eq]; exact ⟨hqm, hqeq, Or.inr hq2⟩,
              hsc⟩)
          · rw [SpecialConfig.sickCoord_of_D hqk] at hsc
            have hveq : (r, k) = (flipRow q.hflip 2, ⟨q.col + 1, by omega⟩) :=
              Prod.ext (Prod.mk.inj hsc).1.symm
                (Fin.ext (by have := (Prod.mk.inj hsc).2; dsimp at this ⊢; omega))
            rw [hveq]; exact hdone.imp id Or.inl)
    (fun r k hmod hnb ↦ by
      rcases hmod with rfl | rfl
      · exact False.elim (hnb hin.1)
      · exact (hjm1_ok r).imp id Or.inl)
    (fun r k x _ _ _ hd hns ↦ hkeep (r, k) x hd hns)
    (fun r k _ _ hbd hd ↦ hdoc_emp (r, k) (hbd.elim (fun h1 ↦ Or.inl h1.2.2)
      (fun h2 ↦ Or.inr h2.2.2.1)) hd)
    (fun k hmod hrb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.2 (h1 ▸ hrb)))
      (fun h2 ↦ False.elim (hnb_jm1.2 (by change IsRightBorder c₂ vA.2; rwa [← h2]))))
    (fun k hmod hlb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.1 (h1 ▸ hlb)))
      (fun h2 ↦ False.elim (hnb_jm1.1 (by change IsLeftBorder c₂ vA.2; rwa [← h2]))))
    (fun k hmod hlb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.1 (h1 ▸ hlb)))
      (fun h2 ↦ False.elim (hnb_jm1.1 (by change IsLeftBorder c₂ vA.2; rwa [← h2]))))
    (fun k _ _ hlb q hqm hkl' hcol ↦ by
      have hqne : ¬ (q.kind.IsLambda ∧ q.col = sp.col) := fun ⟨_, heq⟩ ↦
        hm1_ne (by rw [show (sp.col : ℤ) - 1 = (k : ℤ) - 1 by omega]; exact hlb.2.2)
      rcases hother_res q hqm hqne with hq1 | hq2 | ⟨hqk, _⟩
      · exact ⟨q, by simp only [S₁, List.mem_filter, decide_eq_true_eq]
                     exact ⟨hqm, hqne, Or.inl hq1⟩, hkl', hcol⟩
      · exact False.elim (SpecialKind.isLambda_D (hq2.1 ▸ hkl'))
      · exact False.elim (SpecialKind.isLambda_D (hqk ▸ hkl')))

/-- **Priority 2**: `specials = []` and there is a surviving sound vertex `vA` in `cleanDocs c₁
docs`; Alice colors `vA` making it safe (if `vA.2` is a border, it must be a $\gamma$-border and
coloring `vA` converts it into a $\delta$-border, matching Case $1\gamma$). -/
private lemma case1_safe_sound {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {vA : Fin 4 × Fin n}
    (hsound : IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) vA) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₁ := Function.update c vB (some aB)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁ :=
    h.proper.update_of_isLegalColorMove hB
  obtain ⟨hvB_nd, _⟩ := vB_not_doctor_and_miss_lambda (specials := []) (by simp) hnoDoc hin
  obtain ⟨⟨d₁, d₂⟩, hd_clean⟩ := Option.isSome_iff_exists.mp hsound
  obtain ⟨hns1, hd_orig⟩ := (cleanDocs_eq_some_iff c₁ docs vA d₁ d₂).mp hd_clean
  obtain ⟨hns0, _, hadj1, _, hc_d1, _, _, _⟩ := h.validDocs.1 vA d₁ d₂ hd_orig
  have hvA_nd : ¬ IsDoctor docs vA := h.validDocs.not_isDoctor_of_not_safe hns0
  have hvA_none1 : c₁ vA = none := by
    cases hv : c₁ vA with
    | none => rfl
    | some _ => exact False.elim (hns1 (isSafeVertex_of_isSome (by simp [hv])))
  have hd1_none1 : c₁ d₁ = none := by
    have hne : d₁ ≠ vB := fun heq ↦ hvB_nd ⟨vA, d₁, d₂, hd_orig, Or.inl heq.symm⟩
    dsimp only [c₁]; rw [Function.update_of_ne hne]; exact hc_d1
  obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none hvA_none1 ⟨d₁, hadj1, hd1_none1⟩
  let c₂ := Function.update c₁ vA (some aA)
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    hc₁.update_of_isLegalColorMove hA
  have hext : ∀ u x, c u = some x → c₂ u = some x := case1_ext_of_two_moves hB hA
  let docs₁ := cleanDocs c₂ docs
  have hvd₁ : ValidDoctorMap c₂ docs₁ :=
    validDoctorMap_cleanDocs_of_extend hc₂ hext h.validDocs fun p x y hp _ ↦ by
      obtain ⟨_, _, _, _, hcx, hcy, _, _⟩ := h.validDocs.1 p x y hp
      have hxB : x ≠ vB := fun heq ↦ hvB_nd ⟨p, x, y, hp, Or.inl heq.symm⟩
      have hyB : y ≠ vB := fun heq ↦ hvB_nd ⟨p, x, y, hp, Or.inr heq.symm⟩
      have hxA : x ≠ vA := fun heq ↦ hvA_nd ⟨p, x, y, hp, Or.inl heq.symm⟩
      have hyA : y ≠ vA := fun heq ↦ hvA_nd ⟨p, x, y, hp, Or.inr heq.symm⟩
      exact ⟨by
          dsimp only [c₂, c₁]; rw [Function.update_of_ne hxA, Function.update_of_ne hxB]; exact hcx,
        by
          dsimp only [c₂, c₁]; rw [Function.update_of_ne hyA, Function.update_of_ne hyB]; exact hcy⟩
  have hnb_vB := safe_not_border_vB hext hin
  have hvA_blk : InBlock c vA.2 := h.sound_inBlock (by rw [isSoundVertex_iff, hd_orig]; rfl)
  -- If `vA.2` is a border in `c₂` facing `isR`, then it was a γ-border in `c`, hence becomes δ!
  have hborder_delta : ∀ isR : Bool, IsBorderInDir c₂ vA.2 isR → IsDeltaBorder c₂ vA.2 isR := by
    intro isR hbr2
    have hvA_ne_vB : vA.2 ≠ vB.2 := fun heq ↦ by
      rw [heq] at hbr2; cases isR
      · exact hnb_vB.1 hbr2
      · exact hnb_vB.2 hbr2
    have hbr0 : IsBorderInDir c vA.2 isR := by
      cases isR
      · exact ⟨hvA_blk, hbr2.2.1, colEmpty_of_ext_rev hext hbr2.2.2⟩
      · refine ⟨hvA_blk, hbr2.2.1, colEmpty_of_ext_rev hext hbr2.2.2.1, fun ⟨hpos, hemp_l⟩ ↦ ?_⟩
        have hneB : ((vA.2 : ℤ) - 1) ≠ (vB.2 : ℤ) := fun heq ↦
          hin.1.elim (fun hne ↦ hne (heq ▸ hemp_l)) fun ⟨hlast, _, _⟩ ↦ by
            have := hbr2.2.1; omega
        have hneA : ((vA.2 : ℤ) - 1) ≠ (vA.2 : ℤ) := by omega
        exact hbr2.2.2.2 ⟨hpos, colEmpty_update_of_ne hneA (colEmpty_update_of_ne hneB hemp_l)⟩
    have hgamma := h.gamma_of_sound_on_border hbr0 (by rw [isSoundVertex_iff, hd_orig]; rfl)
    obtain ⟨_, hf, a, h0, h3, _, h2, hm2, _, _, hgd⟩ := hgamma
    have hr1 : vA.1 = flipRow hf 1 := by
      by_contra hne
      exact hns0 (isSafeVertex_of_gamma_ne h0 h3 hm2 hne)
    have hne_a : a ≠ aA := fun heq ↦ by
      have h0_c2 : c₂ (flipRow hf 0, vA.2) = some a := by
        rw [← colAt_fin c₂]; exact colAt_mono hext h0
      have h1_c2 : c₂ (flipRow hf 1, vA.2) = some a := by
        rw [heq, show (flipRow hf 1, vA.2) = vA from Prod.ext hr1.symm rfl]; simp [c₂]
      exact hc₂ (boxProd_adj_left.mpr (case1_adj_flipRow_01 hf)) a h0_c2 h1_c2
    have h2_c2 : colAt c₂ (flipRow hf 2) vA.2 = none := by
      rw [colAt_eq_of_two_moves (Or.inr (by intro h'; exact hvA_ne_vB (Fin.ext (by omega))))
        (Or.inl (by rw [hr1]; intro h'; have := (flipRow_inj hf).mp h'; simp at this))]
      exact h2
    exact ⟨hf, a, aA, hne_a, colAt_mono hext h3, h2_c2,
      by rw [colAt_fin, show (flipRow hf 1, vA.2) = vA from Prod.ext hr1.symm rfl]; simp [c₂],
      colAt_mono hext hm2⟩
  refine aliceRestores_of_step h hB hA docs₁ [] hvd₁
    (fun v hv ↦ by
      obtain ⟨⟨x, y⟩, hxy⟩ := Option.isSome_iff_exists.mp hv
      exact InBlock.mono hext (h.sound_inBlock
        (by rw [isSoundVertex_iff, ((cleanDocs_eq_some_iff c₂ docs v x y).mp hxy).2]; rfl)))
    (by simp)
    (fun r k hbk ↦ by
      rcases h.block_status r hbk with hs | hsd | ⟨_, hm, _⟩
      · exact Or.inl (hs.mono hc₂ hext)
      · by_cases hs₂ : IsSafeVertex c₂ (r, k)
        · exact Or.inl hs₂
        · obtain ⟨⟨x, y⟩, hxy⟩ := Option.isSome_iff_exists.mp hsd
          exact Or.inr (Or.inl (by
            rw [isSoundVertex_iff]; dsimp only [docs₁]
            rw [(cleanDocs_eq_some_iff c₂ docs (r, k) x y).mpr ⟨hs₂, hxy⟩]; rfl))
      · simp at hm)
    (fun _ _ hmod hnb ↦ hmod.elim (fun h1 ↦ False.elim (hnb (h1 ▸ hin.1)))
      (fun h2 ↦ False.elim (hnb (h2 ▸ hvA_blk))))
    (fun r k x _ _ _ hd hns ↦ (cleanDocs_eq_some_iff c₂ docs (r, k) x.1 x.2).mpr ⟨hns, hd⟩)
    (fun _ _ _ _ _ hd ↦ isDoctor_cleanDocs_imp hd)
    (fun k hmod hrb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.2 (h1 ▸ hrb)))
      (fun h2 ↦ Or.inr (Or.inr (Or.inr (Or.inl (h2 ▸ hborder_delta true (h2 ▸ hrb)))))))
    (fun k hmod hlb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.1 (h1 ▸ hlb)))
      (fun h2 ↦ Or.inr (Or.inr (Or.inr (Or.inl (h2 ▸ hborder_delta false (h2 ▸ hlb)))))))
    (fun k hmod hlb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.1 (h1 ▸ hlb)))
      (fun h2 ↦ Or.inr (Or.inr (Or.inl (h2 ▸ hborder_delta false (h2 ▸ hlb))))))
    (fun _ _ _ _ _ hm ↦ by simp at hm)

/-- **Priority 3**: `specials = []`, no surviving sound vertices in `cleanDocs c₁ docs`, and there
is an uncolored interior block vertex `vA` in `c₁`; Alice colors `vA` legally. -/
private lemma case1_safe_interior {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (h : ValidGridState c docs []) {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSound : ∀ v : Fin 4 × Fin n,
      ¬ IsSoundVertex (cleanDocs (Function.update c vB (some aB)) docs) v)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    {vA : Fin 4 × Fin n} (hvA_none : Function.update c vB (some aB) vA = none)
    (hvA_in : InBlock (Function.update c vB (some aB)) vA.2 ∧
      ¬ IsLeftBorder (Function.update c vB (some aB)) vA.2 ∧
      ¬ IsRightBorder (Function.update c vB (some aB)) vA.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₁ := Function.update c vB (some aB)
  have hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁ :=
    h.proper.update_of_isLegalColorMove hB
  have hsafe_all : ∀ (r : Fin 4) (k : Fin n), InBlock c₁ k → IsSafeVertex c₁ (r, k) := by
    intro r k hk1
    by_cases hk0 : InBlock c k
    · rcases h.block_status r hk0 with hs | hsd | ⟨_, hm, _⟩
      · exact hs.mono hc₁ (ext_of_move hB)
      · by_contra hns1
        obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.isSome_iff_exists.mp hsd
        exact hnoSound (r, k) (by
          rw [isSoundVertex_iff, (cleanDocs_eq_some_iff c₁ docs (r, k) d₁ d₂).mpr ⟨hns1, hd⟩]; rfl)
      · simp at hm
    · rcases hk1 with hne | ⟨hlast, _, _⟩
      · exfalso
        have hkeq : k = vB.2 := by
          by_contra hne_col
          exact hk0 (Or.inl fun hemp ↦ hne fun r' ↦ by
            rw [colAt_fin c₁]; dsimp only [c₁]
            rw [Function.update_of_ne (fun h' ↦ hne_col (congrArg Prod.snd h')), ← colAt_fin c]
            exact hemp r')
        exact hk0 (hkeq ▸ hin.1)
      · exact isSafeVertex_of_col_border c₁ (Or.inr hlast)
  obtain ⟨aA, hA⟩ := (hsafe_all vA.1 vA.2 hvA_in.1).exists_isLegalColorMove hvA_none
  let c₂ := Function.update c₁ vA (some aA)
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    hc₁.update_of_isLegalColorMove hA
  have hext : ∀ u x, c u = some x → c₂ u = some x := case1_ext_of_two_moves hB hA
  have hnb_vB := safe_not_border_vB hext hin
  have hnb_vA := safe_not_border_vB (ext_of_move hA) hvA_in
  refine aliceRestores_of_step h hB hA (fun _ ↦ none) [] (validDoctorMap_empty c₂)
    (fun _ hs ↦ by simp at hs) (by simp)
    (fun r k hk ↦ Or.inl ((hsafe_all r k (InBlock.mono (ext_of_move hB) hk)).mono hc₂
      (ext_of_move hA)))
    (fun r k hmod hnb ↦ hmod.elim (fun h1 ↦ False.elim (hnb (h1 ▸ hin.1)))
      (fun h2 ↦ Or.inl ((hsafe_all r k (h2 ▸ hvA_in.1)).mono hc₂ (ext_of_move hA))))
    (fun r k ⟨d₁, d₂⟩ _ _ _ hd hns₂ ↦ False.elim (hnoSound (r, k) (by
      have hns₁ : ¬ IsSafeVertex c₁ (r, k) := fun hs₁ ↦ hns₂ (hs₁.mono hc₂ (ext_of_move hA))
      rw [isSoundVertex_iff, (cleanDocs_eq_some_iff c₁ docs (r, k) d₁ d₂).mpr ⟨hns₁, hd⟩]; rfl)))
    (fun _ _ _ _ _ ⟨_, _, _, hq, _⟩ ↦ by cases hq)
    (fun k hmod hrb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.2 (h1 ▸ hrb)))
      (fun h2 ↦ False.elim (hnb_vA.2 (h2 ▸ hrb))))
    (fun k hmod hlb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.1 (h1 ▸ hlb)))
      (fun h2 ↦ False.elim (hnb_vA.1 (h2 ▸ hlb))))
    (fun k hmod hlb ↦ hmod.elim (fun h1 ↦ False.elim (hnb_vB.1 (h1 ▸ hlb)))
      (fun h2 ↦ False.elim (hnb_vA.1 (h2 ▸ hlb))))
    (fun _ _ _ _ _ hm ↦ by simp at hm)

end SafePriorities

/-! ### 3. Main Theorem: Case 1-Safe -/

section MainCase1Safe

/-- **Case 1-safe** (`arXiv:2412.17668v1`, Section 3): whenever Bob plays an interior non-trigger
vertex `vB` and at least one uncolored vertex remains after his move, Alice has a legal response
restoring `ValidGridState`. -/
theorem case1_safe {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hin : InBlock c vB.2 ∧ ¬ IsLeftBorder c vB.2 ∧ ¬ IsRightBorder c vB.2)
    (huncol : ∃ u : Fin 4 × Fin n, Function.update c vB (some aB) u = none) :
    AliceRestores (Function.update c vB (some aB)) := by
  classical
  cases specials with
  | cons sp rest =>
    by_cases hkl : sp.kind.IsLambda
    · exact case1_safe_sick_lambda h hB hnoSpec hnoDoc hin (List.mem_cons_self) hkl
    · exact case1_safe_sick_nonLambda h hB hnoSpec hnoDoc hin (List.mem_cons_self) hkl
  | nil =>
    let c₁ := Function.update c vB (some aB)
    by_cases hsd : ∃ v : Fin 4 × Fin n, IsSoundVertex (cleanDocs c₁ docs) v
    · obtain ⟨vA, hvA⟩ := hsd
      exact case1_safe_sound h hB hnoDoc hin hvA
    · push Not at hsd
      by_cases hint : ∃ v : Fin 4 × Fin n, c₁ v = none ∧
          InBlock c₁ v.2 ∧ ¬ IsLeftBorder c₁ v.2 ∧ ¬ IsRightBorder c₁ v.2
      · obtain ⟨vA, hnone, hblk, hnl, hnr⟩ := hint
        exact case1_safe_interior h hB hsd hin hnone ⟨hblk, hnl, hnr⟩
      · have hallInt : ∀ v : Fin 4 × Fin n, InBlock c₁ v.2 →
            ¬ IsLeftBorder c₁ v.2 → ¬ IsRightBorder c₁ v.2 → (c₁ v).isSome := by
          intro v hblk hnl hnr
          cases hv : c₁ v with
          | none => exact False.elim (hint ⟨v, hv, hblk, hnl, hnr⟩)
          | some _ => rfl
        exact case1_safe_borders h hB hsd hin hallInt huncol

end MainCase1Safe
end Papers.arxiv_2412_17668

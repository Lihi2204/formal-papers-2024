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

/-!
# Case `1Λ` and Shared $\Lambda$-Family Transition Infrastructure

Formalization of Case `1Λ` ($\Lambda, \Lambda_2$) of Alice's winning $4$-coloring strategy on
$P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3, Figure 3), together with the shared
$\Lambda$-family disjointness and block-merge infrastructure reused by Case `1Λ'`.

## Main declarations

- `lambda_common_valid`, `not_isDoctor_of_lambda_cols`, `lambdaPrime_not_rightBorder_jp1`,
  `lambda_same_col_hflip`, `lambdaPrime_valid_p1`, `lambda_other_miss`, `lambda_merge_assemble`,
  `lambda_merge_one_patient`, `case1_lambda_core`
- `case1_lambda`

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3, Case `1Λ` (Figure 3).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Common Structure and Doctor Absence for $\Lambda$-Family Configurations -/

section LambdaHelpers

/-- Common validity facts shared by all four $\Lambda$-family configurations. -/
lemma lambda_common_valid {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {sp : SpecialConfig}
    (hkl : sp.kind.IsLambda) (hv : sp.Valid c docs) :
    ∃ (hb : 2 ≤ sp.col ∧ sp.col + 1 < n) (a b : Fin 4),
      let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
      let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
      let j : ℤ := sp.col
      a ≠ b ∧ colAt c r0 j = some a ∧ colAt c r2 j = some a ∧ colAt c r3 j = some b ∧
      colAt c r1 j = none ∧ ColEmpty c (j - 1) ∧
      colAt c r1 (j - 2) = some a ∧ colAt c r3 (j - 2) = some a ∧
      ¬ IsDoctor docs (r1, ⟨sp.col, by omega⟩) ∧
      ¬ IsDoctor docs (r0, ⟨sp.col - 2, by omega⟩) ∧
      ¬ IsDoctor docs (r2, ⟨sp.col - 2, by omega⟩) ∧
      ¬ ColEmpty c (j + 1) ∧
      ((colAt c r0 (j - 2) = none ∧ colAt c r2 (j - 2) = none) ∨
        (colAt c r0 (j - 2) = none ∧ ∃ e' : Fin 4, e' ≠ a ∧ colAt c r2 (j - 2) = some e') ∨
        (colAt c r2 (j - 2) = none ∧ ∃ e' : Fin 4, e' ≠ a ∧ colAt c r0 (j - 2) = some e')) ∧
      ((∃ e : Fin 4, e ≠ b ∧ colAt c r1 (j + 1) = some e) ∨
        (colAt c r0 (j + 1) = none ∧ colAt c r1 (j + 1) = none ∧
         colAt c r2 (j + 1) = none ∧ colAt c r3 (j + 1) = some a)) := by
  cases hk : sp.kind <;> rw [hk] at hkl
  · exact False.elim (SpecialKind.isLambda_D hkl)
  · exact False.elim (SpecialKind.isLambda_DP hkl)
  · exact False.elim (SpecialKind.isLambda_DP2 hkl)
  · obtain ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hd1, hd0, hd2, hm0, hm2, e, heb, hp1⟩ :=
      (SpecialConfig.valid_L_iff hk).mp hv
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hd1, hd0, hd2,
      not_colEmpty_of_colAt_eq_some hp1, Or.inl ⟨hm0, hm2⟩, Or.inl ⟨e, heb, hp1⟩⟩
  · obtain ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hd1, hd0, hd2, _, hcol2, e, heb, hp1⟩ :=
      (SpecialConfig.valid_L2_iff hk).mp hv
    exact ⟨⟨by omega, hb.2⟩, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hd1, hd0, hd2,
      not_colEmpty_of_colAt_eq_some hp1, Or.inr hcol2, Or.inl ⟨e, heb, hp1⟩⟩
  · obtain ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hd1, hd0, hd2, hm0, hm2,
      hp0, hp1, hp2, hp3, _, _⟩ := (SpecialConfig.valid_LP_iff hk).mp hv
    exact ⟨⟨hb.1, by omega⟩, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hd1, hd0, hd2,
      not_colEmpty_of_colAt_eq_some hp3, Or.inl ⟨hm0, hm2⟩, Or.inr ⟨hp0, hp1, hp2, hp3⟩⟩
  · obtain ⟨hb, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hd1, hd0, hd2, _, hcol2,
      hp0, hp1, hp2, hp3, _, _⟩ := (SpecialConfig.valid_LP2_iff hk).mp hv
    exact ⟨⟨by omega, by omega⟩, a, b, hab, h0, h2, h3, h1, he, hm1, hm3, hd1, hd0, hd2,
      not_colEmpty_of_colAt_eq_some hp3, Or.inr hcol2, Or.inr ⟨hp0, hp1, hp2, hp3⟩⟩

/-- In a `ValidGridState`, no vertex in columns `sp.col - 2`, `sp.col - 1`, or `sp.col` of an
active $\Lambda$-family configuration `sp` is a doctor. -/
lemma not_isDoctor_of_lambda_cols {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hkl : sp.kind.IsLambda)
    {v : Fin 4 × Fin n}
    (hcol : (v.2 : ℤ) = (sp.col : ℤ) - 2 ∨ (v.2 : ℤ) = (sp.col : ℤ) - 1 ∨
      (v.2 : ℤ) = (sp.col : ℤ)) : ¬ IsDoctor docs v := by
  obtain ⟨hb, a, b, _, h0, h2, h3, _, hemp, _, _, hd1, _, _, _, _, _⟩ :=
    lambda_common_valid hkl (h.validSpecials hm)
  rcases v with ⟨rv, jv⟩
  dsimp only at hcol
  rcases hcol with hm2 | hm1_c | hj0
  · exact fun hd ↦ not_lambda_col_m2_of_isDoctor h hm hkl hd hm2
  · refine h.not_isDoctor_of_not_inBlock ?_
    rintro (hne | ⟨hlast, _, _⟩)
    · exact hne (by simpa [hm1_c] using hemp)
    · dsimp at hlast; omega
  · have hjeq : jv = ⟨sp.col, by omega⟩ := Fin.ext (Int.ofNat.inj hj0)
    rw [hjeq, ← flipRow_flipRow sp.hflip rv]
    rcases fin4_eq_cases (flipRow sp.hflip rv) with hr | hr | hr | hr <;> rw [hr]
    · exact h.validDocs.not_isDoctor_of_isSome (by rw [← colAt_fin c]; simp [h0])
    · exact hd1
    · exact h.validDocs.not_isDoctor_of_isSome (by rw [← colAt_fin c]; simp [h2])
    · exact h.validDocs.not_isDoctor_of_isSome (by rw [← colAt_fin c]; simp [h3])

/-- For a $\Lambda$-family configuration `sp`, if column `sp.col - 2` is not a single-column block,
then it is not a left border of `c`. -/
private lemma lambda_not_leftBorder_jm2 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {sp : SpecialConfig} {hb : 2 ≤ sp.col ∧ sp.col + 1 < n}
    (hemp : ColEmpty c ((sp.col : ℤ) - 1))
    (hns : ¬ IsSingleColBlock c ⟨sp.col - 2, by omega⟩) :
    ¬ IsLeftBorder c ⟨sp.col - 2, by omega⟩ := fun hlb ↦ hns ⟨hlb, fun hlt hnb ↦ by
  have hcol : ((⟨sp.col - 2 + 1, hlt⟩ : Fin n) : ℤ) = (sp.col : ℤ) - 1 := by dsimp; omega
  rcases hnb with hne | ⟨hlast, _, _⟩
  · exact hne (hcol.symm ▸ hemp)
  · dsimp at hlast; omega⟩

/-- For `.LP` or `.LP2`, column `sp.col + 1` has only row `r3` colored in `c`, so it cannot be a
right border of `c` in a `ValidGridState`. -/
lemma lambdaPrime_not_rightBorder_jp1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} {hb : 2 ≤ sp.col ∧ sp.col + 2 < n}
    (hp0 : colAt c (flipRow sp.hflip 0) ((sp.col : ℤ) + 1) = none)
    (hp1 : colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) + 1) = none)
    (hp2 : colAt c (flipRow sp.hflip 2) ((sp.col : ℤ) + 1) = none) :
    ¬ IsRightBorder c ⟨sp.col + 1, by omega⟩ := fun hrb ↦ by
  let j1 : Fin n := ⟨sp.col + 1, by omega⟩
  have hj1_v : (j1 : ℤ) = (sp.col : ℤ) + 1 := by simp [j1, Nat.cast_add]
  have hmid : ∀ r : Fin 4, (r = 1 ∨ r = 2) → colAt c r j1 = none := fun r hr ↦ by
    rw [hj1_v]
    cases hf : sp.hflip <;> rw [hf] at hp1 hp2 <;> rcases hr with rfl | rfl
    · exact hp1
    · exact hp2
    · exact hp2
    · exact hp1
  have hzero_or_three : colAt c (flipRow sp.hflip 0) j1 = none := hj1_v.symm ▸ hp0
  rcases h.rightBorder_valid hrb with ⟨hf', a', _, h2', _, _, _⟩ | ⟨hf', a', h2', _, _⟩ |
    ⟨_, hf', a', h0', h3', _, _, _, _, _, _⟩ | ⟨hf', a', b', _, _, _, h1', _⟩ |
    ⟨hf', a', b', e', _, _, _, _, _, h2', _, _, _⟩
  · rw [hmid _ (flipRow_eq_one_or_two hf' (Or.inr rfl))] at h2'; cases h2'
  · rw [hmid _ (flipRow_eq_one_or_two hf' (Or.inr rfl))] at h2'; cases h2'
  · cases h1 : hf' <;> cases h2 : sp.hflip <;> simp_all
  · rw [hmid _ (flipRow_eq_one_or_two hf' (Or.inl rfl))] at h1'; cases h1'
  · rw [hmid _ (flipRow_eq_one_or_two hf' (Or.inr rfl))] at h2'; cases h2'

/-- Every $\Lambda$-family configuration `sp` has `sickCoord = (flipRow sp.hflip 2, sp.col - 1)`. -/
lemma SpecialConfig.sickCoord_of_isLambda {sp : SpecialConfig} (hkl : sp.kind.IsLambda) :
    sp.sickCoord = (flipRow sp.hflip 2, (sp.col : ℤ) - 1) := by
  cases hk : sp.kind <;> rw [hk] at hkl
  · exact False.elim (SpecialKind.isLambda_D hkl)
  · exact False.elim (SpecialKind.isLambda_DP hkl)
  · exact False.elim (SpecialKind.isLambda_DP2 hkl)
  · exact SpecialConfig.sickCoord_of_L hk
  · exact SpecialConfig.sickCoord_of_L2 hk
  · exact SpecialConfig.sickCoord_of_LP hk
  · exact SpecialConfig.sickCoord_of_LP2 hk

/-- Any two active $\Lambda$-family configurations with the same anchor column `col` have the same
`hflip` and hence the same `sickCoord`. -/
lemma lambda_same_col_hflip {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {sp q : SpecialConfig}
    (hkl : sp.kind.IsLambda) (hv : sp.Valid c docs)
    (hkl' : q.kind.IsLambda) (hv' : q.Valid c docs) (hcol : q.col = sp.col) :
    q.hflip = sp.hflip ∧ q.sickCoord = sp.sickCoord := by
  obtain ⟨_, _, _, _, _, h2, _, _, _⟩ := lambda_common_valid hkl hv
  obtain ⟨_, _, _, _, _, _, _, h1', _⟩ := lambda_common_valid hkl' hv'
  have hfe : q.hflip = sp.hflip := by
    by_contra hne
    have hr : flipRow q.hflip 1 = flipRow sp.hflip 2 := by
      cases h1'' : q.hflip <;> cases h2'' : sp.hflip <;> simp_all
    rw [hr, hcol, h2] at h1'; cases h1'
  exact ⟨hfe, by rw [q.sickCoord_of_isLambda hkl', sp.sickCoord_of_isLambda hkl, hfe, hcol]⟩

/-- Column `sp.col + 1` validity facts for `.LP` and `.LP2` configurations. -/
lemma lambdaPrime_valid_p1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hLP : sp.kind = .LP ∨ sp.kind = .LP2) :
    ∃ (hb' : sp.col + 2 < n) (a : Fin 4),
      colAt c (flipRow sp.hflip 0) (sp.col : ℤ) = some a ∧
      colAt c (flipRow sp.hflip 0) ((sp.col : ℤ) + 1) = none ∧
      colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) + 1) = none ∧
      colAt c (flipRow sp.hflip 2) ((sp.col : ℤ) + 1) = none ∧
      colAt c (flipRow sp.hflip 3) ((sp.col : ℤ) + 1) = some a ∧
      ¬ IsDoctor docs (flipRow sp.hflip 1, ⟨sp.col + 1, by omega⟩) := by
  rcases hLP with hlp | hlp2
  · obtain ⟨hb', a, _, _, h0, _, _, _, _, _, _, _, _, _, _, _, hp0, hp1, hp2, hp3, _, hds⟩ :=
      (SpecialConfig.valid_LP_iff hlp).mp (h.validSpecials hm)
    exact ⟨hb'.2, a, h0, hp0, hp1, hp2, hp3, h.validDocs.not_isDoctor_of_not_safe
      (hds.elim (fun hx ↦ (h.validDocs.1 _ _ _ hx).1) (fun hx ↦ (h.validDocs.1 _ _ _ hx).1))⟩
  · obtain ⟨hb', a, _, _, h0, _, _, _, _, _, _, _, _, _, _, _, hp0, hp1, hp2, hp3, _, hds⟩ :=
      (SpecialConfig.valid_LP2_iff hlp2).mp (h.validSpecials hm)
    exact ⟨hb'.2, a, h0, hp0, hp1, hp2, hp3, h.validDocs.not_isDoctor_of_not_safe
      (hds.elim (fun hx ↦ (h.validDocs.1 _ _ _ hx).1) (fun hx ↦ (h.validDocs.1 _ _ _ hx).1))⟩

/-! ### 2. Disjointness of Other Special Configurations -/

/-- Disjointness between a $\Lambda$-family configuration `sp` and another $\Lambda$-family
configuration `sp'` at a different anchor column `sp'.col ≠ sp.col`. -/
private lemma lambda_other_miss_lambda {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp sp' : SpecialConfig} (hm : sp ∈ specials) (hkl : sp.kind.IsLambda)
    (hm' : sp' ∈ specials) (hkl' : sp'.kind.IsLambda) (hcol_ne : sp'.col ≠ sp.col)
    {r : Fin 4} {k : Fin n}
    (hcol_k : (k : ℤ) = (sp.col : ℤ) - 2 ∨ (k : ℤ) = (sp.col : ℤ) - 1 ∨
      (k : ℤ) = (sp.col : ℤ) ∨
      ((sp.kind = .LP ∨ sp.kind = .LP2) ∧ (k : ℤ) = (sp.col : ℤ) + 1)) :
    ¬ sp'.HitsCase1 c (r, k) ∧ (k : ℤ) ≠ (sp'.col : ℤ) - 2 := by
  obtain ⟨_, _, _, _, h0, h2, h3, _, hemp, hm1, hm3, _, _, _, hne_p1, _, _⟩ :=
    lambda_common_valid hkl (h.validSpecials hm)
  obtain ⟨_, _, _, _, h0', _, _, _, hemp', hm1', _, _, _, _, hne_p1', _, _⟩ :=
    lambda_common_valid hkl' (h.validSpecials hm')
  have hne_m2 : (k : ℤ) ≠ (sp'.col : ℤ) - 2 := fun hkeq ↦ by
    rcases hcol_k with hkm2 | hkm1 | hkj | ⟨hLP, hkp1⟩
    · exact hcol_ne (by omega)
    · exact not_colEmpty_of_colAt_eq_some hm1' (by rw [← hkeq, hkm1]; exact hemp)
    · exact hne_p1 (by rw [show (sp.col : ℤ) + 1 = (sp'.col : ℤ) - 1 by omega]; exact hemp')
    · obtain ⟨_, _, _, hp0, hp1, hp2, _, _⟩ := lambdaPrime_valid_p1 h hm hLP
      rw [show (sp'.col : ℤ) - 2 = (sp.col : ℤ) + 1 by omega] at hm1'
      cases h1'' : sp'.hflip <;> cases h2'' : sp.hflip <;> simp_all
  refine ⟨fun hhit' ↦ ?_, hne_m2⟩
  have hcases : (k : ℤ) = (sp'.col : ℤ) ∨ (k : ℤ) = (sp'.col : ℤ) - 1 ∨
      ((sp'.kind = .LP ∨ sp'.kind = .LP2) ∧ (k : ℤ) = (sp'.col : ℤ) + 1) := by
    cases hk' : sp'.kind <;> rw [hk'] at hkl'
    · exact False.elim (SpecialKind.isLambda_D hkl')
    · exact False.elim (SpecialKind.isLambda_DP hkl')
    · exact False.elim (SpecialKind.isLambda_DP2 hkl')
    · rcases (SpecialConfig.hitsCase1_L_iff hk').mp hhit' with c1 | c2 | ⟨c3, _⟩
      · exact Or.inl c1
      · exact Or.inr (Or.inl c2)
      · exact False.elim (hne_m2 c3)
    · rcases (SpecialConfig.hitsCase1_L2_iff hk').mp hhit' with c1 | c2 | ⟨c3, _⟩
      · exact Or.inl c1
      · exact Or.inr (Or.inl c2)
      · exact False.elim (hne_m2 c3)
    · rcases (SpecialConfig.hitsCase1_LP_iff hk').mp hhit' with c0 | c1 | c2 | ⟨c3, _⟩
      · exact Or.inr (Or.inr ⟨Or.inl rfl, c0⟩)
      · exact Or.inl c1
      · exact Or.inr (Or.inl c2)
      · exact False.elim (hne_m2 c3)
    · rcases (SpecialConfig.hitsCase1_LP2_iff hk').mp hhit' with c0 | c1 | c2 | ⟨c3, _⟩
      · exact Or.inr (Or.inr ⟨Or.inr rfl, c0⟩)
      · exact Or.inl c1
      · exact Or.inr (Or.inl c2)
      · exact False.elim (hne_m2 c3)
  rcases hcases with hcj | hcm1 | ⟨hLP', hcp1⟩
  · rcases hcol_k with hkm2 | hkm1 | hkj | ⟨_, hkp1⟩
    · exact hne_p1' (by rw [show (sp'.col : ℤ) + 1 = (sp.col : ℤ) - 1 by omega]; exact hemp)
    · exact not_colEmpty_of_colAt_eq_some h0' (by rw [← hcj, hkm1]; exact hemp)
    · exact hcol_ne (by omega)
    · exact not_colEmpty_of_colAt_eq_some h0
        (by rw [show (sp.col : ℤ) = (sp'.col : ℤ) - 1 by omega]; exact hemp')
  · rcases hcol_k with hkm2 | hkm1 | hkj | ⟨_, hkp1⟩
    · exact not_colEmpty_of_colAt_eq_some hm1 (by rw [← hkm2, hcm1]; exact hemp')
    · exact hcol_ne (by omega)
    · exact not_colEmpty_of_colAt_eq_some h0 (by rw [← hkj, hcm1]; exact hemp')
    · exact hne_p1 (by rw [← hkp1, hcm1]; exact hemp')
  · obtain ⟨_, _, _, hp0', hp1', hp2', _, _⟩ := lambdaPrime_valid_p1 h hm' hLP'
    rcases hcol_k with hkm2 | hkm1 | hkj | ⟨_, hkp1⟩
    · rw [show (sp'.col : ℤ) + 1 = (sp.col : ℤ) - 2 by omega] at hp0' hp1' hp2'
      cases h1'' : sp'.hflip <;> cases h2'' : sp.hflip <;> simp_all
    · exact hne_p1' (by rw [← hcp1, hkm1]; exact hemp)
    · rw [show (sp'.col : ℤ) + 1 = (sp.col : ℤ) by omega] at hp0' hp1' hp2'
      cases h1'' : sp'.hflip <;> cases h2'' : sp.hflip <;> simp_all
    · exact hcol_ne (by omega)

/-- Any vertex `(r, k)` colored in Case `1Λ` or `1Λ'` avoids hitting any other special
configuration `sp' ∈ specials` (and avoids `sp'.col - 2` for $\Lambda$-family `sp'`). -/
lemma lambda_other_miss {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp sp' : SpecialConfig} (hm : sp ∈ specials) (hkl : sp.kind.IsLambda)
    (hm' : sp' ∈ specials) (hne_sp : ¬ (sp'.kind.IsLambda ∧ sp'.col = sp.col))
    {vB vA : Fin 4 × Fin n}
    (hnoD : sp'.kind = .D → ¬ sp'.HitsCase1 c vB)
    (hnoDP : (sp'.kind = .DP ∨ sp'.kind = .DP2) → ¬ sp'.HitsCase1 c vB)
    (hvB_col : (vB.2 : ℤ) = (sp.col : ℤ) - 2 ∨ (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨
      (vB.2 : ℤ) = (sp.col : ℤ) ∨
      ((sp.kind = .LP ∨ sp.kind = .LP2) ∧ (vB.2 : ℤ) = (sp.col : ℤ) + 1))
    (hvA_pos : (vA.2 : ℤ) = (sp.col : ℤ) - 1 ∨
      (vA.1 = flipRow sp.hflip 1 ∧ (vA.2 : ℤ) = (sp.col : ℤ)) ∨
      ((sp.kind = .LP ∨ sp.kind = .LP2) ∧ (vB.2 : ℤ) = (sp.col : ℤ) + 1 ∧
        vA.1 = flipRow sp.hflip 1 ∧ (vA.2 : ℤ) = (sp.col : ℤ) + 1))
    {r : Fin 4} {k : Fin n} (hmem : (r, k) = vB ∨ (r, k) = vA) :
    ¬ sp'.HitsCase1 c (r, k) ∧ ¬ (sp'.kind.IsLambda ∧ (k : ℤ) = (sp'.col : ℤ) - 2) := by
  obtain ⟨hb, a, b, _, h0, h2, h3, _, hemp, _, _, _, _, _, _, _, _⟩ :=
    lambda_common_valid hkl (h.validSpecials hm)
  have hv_valid' := h.validSpecials hm'
  cases hk' : sp'.kind
  · refine ⟨?_, fun h' ↦ SpecialKind.isLambda_D (hk' ▸ h'.1)⟩
    rcases hmem with hB' | hA'
    · rw [hB']; exact hnoD hk'
    · rw [hA', SpecialConfig.hitsCase1_D_iff hk']; rw [SpecialConfig.valid_D_iff hk'] at hv_valid'
      obtain ⟨_, _, _, _, _, _, h01', h11', _, h31', h02', h12', h22', _, _, _, _⟩ := hv_valid'
      rintro (hc1 | hc2)
      · rcases hvA_pos with hAm1 | ⟨_, hAj⟩ | ⟨hLP, _, _, hAp1⟩
        · exact not_colEmpty_of_colAt_eq_some h11' (by rw [← hc1, hAm1]; exact hemp)
        · rw [show (sp'.col : ℤ) + 1 = (sp.col : ℤ) by omega] at h01' h31'
          cases h1' : sp'.hflip <;> cases h2' : sp.hflip <;> simp_all
        · obtain ⟨_, _, _, hp0, hp1, hp2, _, _⟩ := lambdaPrime_valid_p1 h hm hLP
          rw [show (sp'.col : ℤ) + 1 = (sp.col : ℤ) + 1 by omega] at h11'
          cases h1' : sp'.hflip <;> cases h2' : sp.hflip <;> simp_all
      · rcases hvA_pos with hAm1 | ⟨_, hAj⟩ | ⟨hLP, _, _, hAp1⟩
        · exact not_colEmpty_of_colAt_eq_some h12' (by rw [← hc2, hAm1]; exact hemp)
        · rw [show (sp'.col : ℤ) + 2 = (sp.col : ℤ) by omega] at h02' h22'
          cases h1' : sp'.hflip <;> cases h2' : sp.hflip <;> simp_all
        · obtain ⟨_, _, _, hp0, hp1, hp2, _, _⟩ := lambdaPrime_valid_p1 h hm hLP
          rw [show (sp'.col : ℤ) + 2 = (sp.col : ℤ) + 1 by omega] at h12'
          cases h1' : sp'.hflip <;> cases h2' : sp.hflip <;> simp_all
  · refine ⟨?_, fun h' ↦ SpecialKind.isLambda_DP (hk' ▸ h'.1)⟩
    rcases hmem with hB' | hA'
    · rw [hB']; exact hnoDP (Or.inl hk')
    · rw [hA', SpecialConfig.hitsCase1_DP_iff hk']; rw [SpecialConfig.valid_DP_iff hk'] at hv_valid'
      obtain ⟨hb', _, hm2', _, _, h0', _, h1', h2', h01', _, h21', h31',
        h02', h12', h22', _, _, hd0', _⟩ := hv_valid'
      have hdoc_p : IsDoctor docs (flipRow sp'.hflip 1,
          ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩) :=
        hd0'.elim (fun hx ↦ ⟨_, _, _, hx, Or.inl rfl⟩) (fun hx ↦ ⟨_, _, _, hx, Or.inr rfl⟩)
      rintro (⟨hAr, hAc⟩ | hAc | hAc | hAc)
      · rcases hvA_pos with hAm1 | ⟨_, hAj⟩ | ⟨hLP, _, hAr1, hAp1⟩
        · exact not_colEmpty_of_colAt_eq_some hm2' (by rw [← hAc, hAm1]; exact hemp)
        · refine not_isDoctor_of_lambda_cols h hm hkl (Or.inr (Or.inr hAj)) ?_
          have hjeq : vA.2 = ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩ :=
            Fin.ext (by dsimp; have := Int.toNat_of_nonneg hb'.1; omega)
          rw [show vA = (flipRow sp'.hflip 1,
            ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩) from Prod.ext hAr hjeq]
          exact hdoc_p
        · obtain ⟨hbLP, _, _, _, _, _, _, hnd_p1⟩ := lambdaPrime_valid_p1 h hm hLP
          have hfeq : sp'.hflip = sp.hflip := by
            have := hAr.symm.trans hAr1
            cases h1'' : sp'.hflip <;> cases h2'' : sp.hflip <;> simp_all
          have hjeq : (⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩ : Fin n) =
              ⟨sp.col + 1, by omega⟩ := Fin.ext (by dsimp; have := Int.toNat_of_nonneg hb'.1; omega)
          rw [hfeq, hjeq] at hdoc_p; exact hnd_p1 hdoc_p
      · rcases hvA_pos with hAm1 | ⟨_, hAj⟩ | ⟨_, hBp1, _, hAp1⟩
        · exact not_colEmpty_of_colAt_eq_some h0' (by rw [← hAc, hAm1]; exact hemp)
        · rw [show (sp'.col : ℤ) = (sp.col : ℤ) by omega] at h1' h2'
          cases h1'' : sp'.hflip <;> cases h2'' : sp.hflip <;> simp_all
        · exact hnoDP (Or.inl hk')
            ((SpecialConfig.hitsCase1_DP_iff hk').mpr (Or.inr (Or.inl (by omega))))
      · rcases hvA_pos with hAm1 | ⟨_, hAj⟩ | ⟨_, hBp1, _, hAp1⟩
        · exact not_colEmpty_of_colAt_eq_some h21' (by rw [← hAc, hAm1]; exact hemp)
        · rw [show (sp'.col : ℤ) + stepDir sp'.isRight = (sp.col : ℤ) by omega] at h01' h31'
          cases h1'' : sp'.hflip <;> cases h2'' : sp.hflip <;> simp_all
        · exact hnoDP (Or.inl hk')
            ((SpecialConfig.hitsCase1_DP_iff hk').mpr (Or.inr (Or.inr (Or.inl (by omega)))))
      · rcases hvA_pos with hAm1 | ⟨_, hAj⟩ | ⟨_, hBp1, _, hAp1⟩
        · exact not_colEmpty_of_colAt_eq_some h02' (by rw [← hAc, hAm1]; exact hemp)
        · rw [show (sp'.col : ℤ) + 2 * stepDir sp'.isRight = (sp.col : ℤ) by omega] at h12' h22'
          cases h1'' : sp'.hflip <;> cases h2'' : sp.hflip <;> simp_all
        · exact hnoDP (Or.inl hk')
            ((SpecialConfig.hitsCase1_DP_iff hk').mpr (Or.inr (Or.inr (Or.inr (by omega)))))
  · refine ⟨?_, fun h' ↦ SpecialKind.isLambda_DP2 (hk' ▸ h'.1)⟩
    rcases hmem with hB' | hA'
    · rw [hB']; exact hnoDP (Or.inr hk')
    · rw [hA', SpecialConfig.hitsCase1_DP2_iff hk']
      rw [SpecialConfig.valid_DP2_iff hk'] at hv_valid'
      obtain ⟨hb', _, _, _, hm2', _, _, h0', _, h1', h2', h01', _, h21', h31', _, _, hd0'⟩ :=
        hv_valid'
      have hdoc_p : IsDoctor docs (flipRow sp'.hflip 1,
          ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩) :=
        hd0'.elim (fun hx ↦ ⟨_, _, _, hx, Or.inl rfl⟩) (fun hx ↦ ⟨_, _, _, hx, Or.inr rfl⟩)
      rintro (⟨hAr, hAc⟩ | hAc | hAc)
      · rcases hvA_pos with hAm1 | ⟨_, hAj⟩ | ⟨hLP, _, hAr1, hAp1⟩
        · exact not_colEmpty_of_colAt_eq_some hm2' (by rw [← hAc, hAm1]; exact hemp)
        · refine not_isDoctor_of_lambda_cols h hm hkl (Or.inr (Or.inr hAj)) ?_
          have hjeq : vA.2 = ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩ :=
            Fin.ext (by dsimp; have := Int.toNat_of_nonneg hb'.1; omega)
          rw [show vA = (flipRow sp'.hflip 1,
            ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩) from Prod.ext hAr hjeq]
          exact hdoc_p
        · obtain ⟨hbLP, _, _, _, _, _, _, hnd_p1⟩ := lambdaPrime_valid_p1 h hm hLP
          have hfeq : sp'.hflip = sp.hflip := by
            have := hAr.symm.trans hAr1
            cases h1'' : sp'.hflip <;> cases h2'' : sp.hflip <;> simp_all
          have hjeq : (⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩ : Fin n) =
              ⟨sp.col + 1, by omega⟩ := Fin.ext (by dsimp; have := Int.toNat_of_nonneg hb'.1; omega)
          rw [hfeq, hjeq] at hdoc_p; exact hnd_p1 hdoc_p
      · rcases hvA_pos with hAm1 | ⟨_, hAj⟩ | ⟨_, hBp1, _, hAp1⟩
        · exact not_colEmpty_of_colAt_eq_some h0' (by rw [← hAc, hAm1]; exact hemp)
        · rw [show (sp'.col : ℤ) = (sp.col : ℤ) by omega] at h1' h2'
          cases h1'' : sp'.hflip <;> cases h2'' : sp.hflip <;> simp_all
        · exact hnoDP (Or.inr hk')
            ((SpecialConfig.hitsCase1_DP2_iff hk').mpr (Or.inr (Or.inl (by omega))))
      · rcases hvA_pos with hAm1 | ⟨_, hAj⟩ | ⟨_, hBp1, _, hAp1⟩
        · exact not_colEmpty_of_colAt_eq_some h21' (by rw [← hAc, hAm1]; exact hemp)
        · rw [show (sp'.col : ℤ) + stepDir sp'.isRight = (sp.col : ℤ) by omega] at h01' h31'
          cases h1'' : sp'.hflip <;> cases h2'' : sp.hflip <;> simp_all
        · exact hnoDP (Or.inr hk')
            ((SpecialConfig.hitsCase1_DP2_iff hk').mpr (Or.inr (Or.inr (by omega))))
  all_goals
    have hkl' : sp'.kind.IsLambda := by simp [hk']
    have hcol_ne : sp'.col ≠ sp.col := fun hce ↦ hne_sp ⟨hkl', hce⟩
    have hcol_k : (k : ℤ) = (sp.col : ℤ) - 2 ∨ (k : ℤ) = (sp.col : ℤ) - 1 ∨
        (k : ℤ) = (sp.col : ℤ) ∨
        ((sp.kind = .LP ∨ sp.kind = .LP2) ∧ (k : ℤ) = (sp.col : ℤ) + 1) := by
      rcases hmem with h1' | h2'
      · rw [show k = vB.2 from congrArg Prod.snd h1']; exact hvB_col
      · rw [show k = vA.2 from congrArg Prod.snd h2']
        rcases hvA_pos with hA1 | ⟨_, hA2⟩ | ⟨hLP, _, _, hA3⟩
        · exact Or.inr (Or.inl hA1)
        · exact Or.inr (Or.inr (Or.inl hA2))
        · exact Or.inr (Or.inr (Or.inr ⟨hLP, hA3⟩))
    have hm_l := lambda_other_miss_lambda h hm hkl hm' hkl' hcol_ne (r := r) hcol_k
    exact ⟨hm_l.1, fun h' ↦ hm_l.2 h'.2⟩

/-! ### 3. Generic Assembly for Merging Across Column `sp.col - 1` -/

/-- Master assembly for every subcase of Cases `1Λ` and `1Λ'` in which column `sp.col - 1` becomes
nonempty (merging the two blocks and removing `sp`), optionally assigning one new sound vertex in
column `sp.col - 1` with doctors in `{sp.col - 1, sp.col}`. -/
lemma lambda_merge_assemble {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hkl : sp.kind.IsLambda)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoD : ∀ sp' ∈ specials, sp'.kind = .D → ¬ sp'.HitsCase1 c vB)
    (hnoDP : ∀ sp' ∈ specials, (sp'.kind = .DP ∨ sp'.kind = .DP2) → ¬ sp'.HitsCase1 c vB)
    (hvB_col : ((vB.2 : ℤ) = (sp.col : ℤ) - 2 ∧ ¬ IsSingleColBlock c vB.2) ∨
      (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ) ∨
      ((sp.kind = .LP ∨ sp.kind = .LP2) ∧ (vB.2 : ℤ) = (sp.col : ℤ) + 1 ∧
        vB.1 = flipRow sp.hflip 1))
    (hvA_pos : (vA.2 : ℤ) = (sp.col : ℤ) - 1 ∨
      (vA.1 = flipRow sp.hflip 1 ∧ (vA.2 : ℤ) = (sp.col : ℤ)))
    (hm1_ne : ¬ ColEmpty (Function.update (Function.update c vB (some aB)) vA (some aA))
      ((sp.col : ℤ) - 1))
    (docs₁ : DoctorMap n)
    (hvd₁ : ValidDoctorMap (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁)
    (hdocs₁_agree : ∀ v : Fin 4 × Fin n, (v.2 : ℤ) ≠ (sp.col : ℤ) - 1 →
      docs₁ v = cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs v)
    (hdocs₁_doc : ∀ v : Fin 4 × Fin n, IsDoctor docs₁ v →
      IsDoctor docs v ∨ (v.2 : ℤ) = (sp.col : ℤ) - 1 ∨ (v.2 : ℤ) = (sp.col : ℤ))
    (hjm1_ok : ∀ r : Fin 4,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA))
        (r, ⟨sp.col - 1, by
          obtain ⟨hb, _⟩ := lambda_common_valid hkl (h.validSpecials hm); omega⟩) ∨
      IsSoundVertex docs₁
        (r, ⟨sp.col - 1, by
          obtain ⟨hb, _⟩ := lambda_common_valid hkl (h.validSpecials hm); omega⟩)) :
    AliceRestores (Function.update c vB (some aB)) := by
  classical
  obtain ⟨hb, a, b, _, h0, _, _, _, hemp, hm1, _, _, _, _, hne_p1, _, _⟩ :=
    lambda_common_valid hkl (h.validSpecials hm)
  let c₁ := Function.update c vB (some aB)
  let c₂ := Function.update c₁ vA (some aA)
  have hc₂_prop := (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hext := case1_ext_of_two_moves hB hA
  let jm2 : Fin n := ⟨sp.col - 2, by omega⟩
  let jm1 : Fin n := ⟨sp.col - 1, by omega⟩
  let j0 : Fin n := ⟨sp.col, by omega⟩
  have hjm2_v : (jm2 : ℤ) = (sp.col : ℤ) - 2 := by dsimp [jm2]; omega
  have hjm1_v : (jm1 : ℤ) = (sp.col : ℤ) - 1 := by dsimp [jm1]; omega
  have hne_jm2 : ¬ ColEmpty c₂ ((sp.col : ℤ) - 2) :=
    not_colEmpty_of_colAt_eq_some (colAt_mono hext hm1)
  have hne_j0 : ¬ ColEmpty c₂ (sp.col : ℤ) :=
    not_colEmpty_of_colAt_eq_some (colAt_mono hext h0)
  have hne_jp1 : ¬ ColEmpty c₂ ((sp.col : ℤ) + 1) := not_colEmpty_of_ext hext hne_p1
  have hnot_border_jm1 : ∀ isR : Bool, ¬ IsBorderInDir c₂ jm1 isR := fun isR hbr ↦ by
    cases isR
    · exact hne_jm2 (by rw [show (sp.col : ℤ) - 2 = (jm1 : ℤ) - 1 by omega]; exact hbr.2.2)
    · exact hne_j0 (by rw [show (sp.col : ℤ) = (jm1 : ℤ) + 1 by omega]; exact hbr.2.2.1)
  have hnot_border_j0 : ∀ isR : Bool, ¬ IsBorderInDir c₂ j0 isR := fun isR hbr ↦ by
    cases isR
    · exact hm1_ne hbr.2.2
    · exact hne_jp1 hbr.2.2.1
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
    have hvB_col' : (vB.2 : ℤ) = (sp.col : ℤ) - 2 ∨ (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨
        (vB.2 : ℤ) = (sp.col : ℤ) ∨
        ((sp.kind = .LP ∨ sp.kind = .LP2) ∧ (vB.2 : ℤ) = (sp.col : ℤ) + 1) := by
      rcases hvB_col with ⟨h1', _⟩ | h2' | h3' | ⟨hLP, h4', _⟩
      · exact Or.inl h1'
      · exact Or.inr (Or.inl h2')
      · exact Or.inr (Or.inr (Or.inl h3'))
      · exact Or.inr (Or.inr (Or.inr ⟨hLP, h4'⟩))
    refine specialConfig_survives_of_disjoint h hc₂_prop hext hkeep hdoc_emp hm'
      (fun r k hc0 hc2 ↦ ?_) (fun hk' hb' hne3 _ _ ↦ ?_)
    · have hmem : (r, k) = vB ∨ (r, k) = vA := by
        by_contra hnot; push Not at hnot
        have h' : Function.update (Function.update c vB (some aB)) vA (some aA) (r, k) =
            c (r, k) := by
          rw [Function.update_of_ne hnot.2, Function.update_of_ne hnot.1]
        rw [h', hc0] at hc2; simp at hc2
      exact lambda_other_miss h hm hkl hm' hne_sp (hnoD sp' hm') (hnoDP sp' hm')
        hvB_col' (hvA_pos.imp id Or.inl) hmem
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he3', _, _⟩ :=
        (SpecialConfig.valid_D_iff hk').mp (h.validSpecials hm')
      have hcol3 : (sp'.col : ℤ) + 3 = (sp.col : ℤ) - 1 := by
        by_contra hne
        refine hne3 fun r ↦ ?_
        have hvB_ne : (sp'.col : ℤ) + 3 ≠ (vB.2 : ℤ) := fun h' ↦ by
          rcases hvB_col' with h1' | h2' | h3' | ⟨_, h4'⟩
          · exact not_colEmpty_of_colAt_eq_some hm1 (by rw [← h1', ← h']; exact he3')
          · exact hne (h'.trans h2')
          · exact not_colEmpty_of_colAt_eq_some h0 (by rw [← h3', ← h']; exact he3')
          · exact hne_p1 (by rw [← h4', ← h']; exact he3')
        have hvA_ne : (sp'.col : ℤ) + 3 ≠ (vA.2 : ℤ) := fun h' ↦ by
          rcases hvA_pos with h1' | ⟨_, h2'⟩
          · exact hne (h'.trans h1')
          · exact not_colEmpty_of_colAt_eq_some h0 (by rw [← h2', ← h']; exact he3')
        rw [colAt_eq_of_ne_col hvB_ne hvA_ne]; exact he3' r
      refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
      · rcases hdocs₁_doc _ hd with hd0' | hc1 | hc2
        · exact not_isDoctor_of_delta_cols h hm' hk' (Or.inl (by simp [Nat.cast_add])) hd0'
        · dsimp at hc1; omega
        · dsimp at hc2; omega
      · rcases hdocs₁_doc _ hd with hd0' | hc1 | hc2
        · exact not_isDoctor_of_delta_cols h hm' hk' (Or.inr (by simp [Nat.cast_add])) hd0'
        · dsimp at hc1; omega
        · dsimp at hc2; omega
  let S₁ : List SpecialConfig := specials.filter fun q ↦
    decide (¬ (q.kind.IsLambda ∧ q.col = sp.col) ∧
      (q.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ q))
  have hnot_border_vB : ∀ isR : Bool, ¬ IsBorderInDir c₂ vB.2 isR := fun isR hbr ↦ by
    rcases hvB_col with ⟨h1', hns⟩ | h2' | h3' | ⟨hLP, h4', _⟩
    · have hveq : vB.2 = jm2 := Fin.ext (by dsimp [jm2]; omega)
      rw [hveq] at hbr hns
      cases isR
      · refine lambda_not_leftBorder_jm2 (hb := hb) hemp hns ?_
        exact ⟨Or.inl (not_colEmpty_of_colAt_eq_some (hjm2_v.symm ▸ hm1)),
          hbr.2.1, colEmpty_of_ext_rev hext hbr.2.2⟩
      · exact hm1_ne (by rw [show (sp.col : ℤ) - 1 = (jm2 : ℤ) + 1 by omega]; exact hbr.2.2.1)
    · have hveq : vB.2 = jm1 := Fin.ext (by dsimp [jm1]; omega)
      exact hnot_border_jm1 isR (hveq ▸ hbr)
    · have hveq : vB.2 = j0 := Fin.ext (by dsimp [j0]; omega)
      exact hnot_border_j0 isR (hveq ▸ hbr)
    · obtain ⟨hbLP, _, _, hp0, hp1, hp2, hp3, _⟩ := lambdaPrime_valid_p1 h hm hLP
      have hveq : vB.2 = ⟨sp.col + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hveq] at hbr
      cases isR
      · exact hne_j0 (by
          rw [show (sp.col : ℤ) = ((⟨sp.col + 1, by omega⟩ : Fin n) : ℤ) - 1 by dsimp; omega]
          exact hbr.2.2)
      · refine lambdaPrime_not_rightBorder_jp1 h (hb := ⟨hb.1, hbLP⟩) hp0 hp1 hp2 ?_
        exact ⟨Or.inl (not_colEmpty_of_colAt_eq_some (by simpa [Nat.cast_add] using hp3)),
          hbr.2.1, colEmpty_of_ext_rev hext hbr.2.2.1,
          fun ⟨_, he⟩ ↦ not_colEmpty_of_colAt_eq_some h0 (by simpa [Nat.cast_add] using he)⟩
  have hnot_border_vA : ∀ isR : Bool, ¬ IsBorderInDir c₂ vA.2 isR := fun isR hbr ↦ by
    rcases hvA_pos with h1' | ⟨_, h2'⟩
    · have hveq : vA.2 = jm1 := Fin.ext (by dsimp [jm1]; omega)
      exact hnot_border_jm1 isR (hveq ▸ hbr)
    · have hveq : vA.2 = j0 := Fin.ext (by dsimp [j0]; omega)
      exact hnot_border_j0 isR (hveq ▸ hbr)
  refine aliceRestores_of_step h hB hA docs₁ S₁ hvd₁
    (fun v hv ↦ by
      by_cases hvm1 : (v.2 : ℤ) = (sp.col : ℤ) - 1
      · exact Or.inl (hvm1.symm ▸ hm1_ne)
      · rw [isSoundVertex_iff, hdocs₁_agree v hvm1] at hv
        obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hv
        exact InBlock.mono hext (h.sound_inBlock
          (by simp [((cleanDocs_eq_some_iff c₂ docs v x₁ x₂).mp hx).2])))
    (fun q hqm ↦ by simp only [S₁, List.mem_filter, decide_eq_true_eq] at hqm; exact hqm.2.2)
    (fun r k hbk ↦ by
      rcases h.block_status r hbk with hs | hsd | ⟨q, hqm, hsc⟩
      · exact Or.inl (hs.mono hc₂_prop hext)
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
              simp only [S₁, List.mem_filter, decide_eq_true_eq]
              exact ⟨hqm, hqeq, Or.inl hq1⟩, hsc⟩)
          · exact Or.inr (Or.inr ⟨q, by
              simp only [S₁, List.mem_filter, decide_eq_true_eq]
              exact ⟨hqm, hqeq, Or.inr hq2⟩, hsc⟩)
          · rw [SpecialConfig.sickCoord_of_D hqk] at hsc
            have hveq : (r, k) = (flipRow q.hflip 2, ⟨q.col + 1, by omega⟩) :=
              Prod.ext (Prod.mk.inj hsc).1.symm
                (Fin.ext (by have := (Prod.mk.inj hsc).2; dsimp at this ⊢; omega))
            rw [hveq]; exact hdone.imp id Or.inl)
    (fun r k hmod hnb ↦ by
      have hkm1 : k = jm1 := by
        rcases hmod with rfl | rfl
        · rcases hvB_col with ⟨h1', _⟩ | h2' | h3' | ⟨_, h4', _⟩
          · exact False.elim (hnb (Or.inl (not_colEmpty_of_colAt_eq_some (h1'.symm ▸ hm1))))
          · exact Fin.ext (by dsimp [jm1]; omega)
          · exact False.elim (hnb (Or.inl (not_colEmpty_of_colAt_eq_some (h3'.symm ▸ h0))))
          · exact False.elim (hnb (Or.inl (h4'.symm ▸ hne_p1)))
        · rcases hvA_pos with h1' | ⟨_, h2'⟩
          · exact Fin.ext (by dsimp [jm1]; omega)
          · exact False.elim (hnb (Or.inl (not_colEmpty_of_colAt_eq_some (h2'.symm ▸ h0))))
      rw [hkm1]; exact (hjm1_ok r).imp id Or.inl)
    (fun r k x _ _ _ hd hns ↦ hkeep (r, k) x hd hns)
    (fun r k _ _ hbr hd ↦ hdoc_emp (r, k) (hbr.imp (fun hlb ↦ hlb.2.2) (fun hrb ↦ hrb.2.2.1)) hd)
    (fun k hmod hrb ↦ hmod.elim (fun hk' ↦ False.elim (hnot_border_vB true (hk' ▸ hrb)))
      (fun hk' ↦ False.elim (hnot_border_vA true (hk' ▸ hrb))))
    (fun k hmod hlb ↦ hmod.elim (fun hk' ↦ False.elim (hnot_border_vB false (hk' ▸ hlb)))
      (fun hk' ↦ False.elim (hnot_border_vA false (hk' ▸ hlb))))
    (fun k hmod hlb ↦ hmod.elim (fun hk' ↦ False.elim (hnot_border_vB false (hk' ▸ hlb)))
      (fun hk' ↦ False.elim (hnot_border_vA false (hk' ▸ hlb))))
    (fun k _ _ hlb q hqm hkl' hcol' ↦ by
      have hqne : ¬ (q.kind.IsLambda ∧ q.col = sp.col) := fun ⟨_, hce⟩ ↦
        hm1_ne (by rw [show (sp.col : ℤ) - 1 = (k : ℤ) - 1 by omega]; exact hlb.2.2)
      rcases hother_res q hqm hqne with hq1 | hq2 | ⟨hqk, _⟩
      · exact ⟨q, by
          simp only [S₁, List.mem_filter, decide_eq_true_eq]; exact ⟨hqm, hqne, Or.inl hq1⟩,
          hkl', hcol'⟩
      · exact False.elim (SpecialKind.isLambda_D (hq2.1 ▸ hkl'))
      · exact False.elim (SpecialKind.isLambda_D (hqk ▸ hkl')))

/-- Clean doctor-map validity when neither `vB` nor `vA` is a doctor in `docs`. -/
private lemma lambda_cleanDocs_valid {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hvB_nd : ¬ IsDoctor docs vB) (hvA_nd : ¬ IsDoctor docs vA) :
    ValidDoctorMap (Function.update (Function.update c vB (some aB)) vA (some aA))
      (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) := by
  refine validDoctorMap_cleanDocs_of_extend
    ((h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA)
    (case1_ext_of_two_moves hB hA) h.validDocs fun q x₁ x₂ hq _ ↦ ?_
  obtain ⟨_, _, _, _, hx₁, hx₂, _, _⟩ := h.validDocs.1 q x₁ x₂ hq
  have h1B : x₁ ≠ vB := fun h' ↦ hvB_nd ⟨q, x₁, x₂, hq, Or.inl h'.symm⟩
  have h1A : x₁ ≠ vA := fun h' ↦ hvA_nd ⟨q, x₁, x₂, hq, Or.inl h'.symm⟩
  have h2B : x₂ ≠ vB := fun h' ↦ hvB_nd ⟨q, x₁, x₂, hq, Or.inr h'.symm⟩
  have h2A : x₂ ≠ vA := fun h' ↦ hvA_nd ⟨q, x₁, x₂, hq, Or.inr h'.symm⟩
  exact ⟨by rw [Function.update_of_ne h1A, Function.update_of_ne h1B]; exact hx₁,
    by rw [Function.update_of_ne h2A, Function.update_of_ne h2B]; exact hx₂⟩

/-- Shorthand for Case `1Λ` merge branches where all four vertices of `sp.col - 1` become safe
without introducing any new doctors. -/
private lemma lambda_merge_safe {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hkl : sp.kind.IsLambda)
    {hb : 2 ≤ sp.col ∧ sp.col + 1 < n} {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoD : ∀ sp' ∈ specials, sp'.kind = .D → ¬ sp'.HitsCase1 c vB)
    (hnoDP : ∀ sp' ∈ specials, (sp'.kind = .DP ∨ sp'.kind = .DP2) → ¬ sp'.HitsCase1 c vB)
    (hvB_col : ((vB.2 : ℤ) = (sp.col : ℤ) - 2 ∧ ¬ IsSingleColBlock c vB.2) ∨
      (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ))
    (hvA_m1 : (vA.2 : ℤ) = (sp.col : ℤ) - 1)
    (hs1 : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA))
      (flipRow sp.hflip 1, ⟨sp.col - 1, by omega⟩))
    (hs2 : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA))
      (flipRow sp.hflip 2, ⟨sp.col - 1, by omega⟩)) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  have hvB_nd := not_isDoctor_of_lambda_cols h hm hkl (hvB_col.imp And.left id)
  have hvA_nd := not_isDoctor_of_lambda_cols h hm hkl (Or.inr (Or.inl hvA_m1))
  have hm1_ne : ¬ ColEmpty c₂ ((sp.col : ℤ) - 1) :=
    not_colEmpty_of_colAt_eq_some (r := vA.1) (a := aA)
      (by rw [← hvA_m1, colAt_fin]; dsimp [c₂]; rw [Function.update_self])
  refine lambda_merge_assemble h hm hkl hB hA hnoD hnoDP
    (hvB_col.imp id (fun h' ↦ h'.imp id Or.inl))
    (Or.inl hvA_m1) hm1_ne (cleanDocs c₂ docs) (lambda_cleanDocs_valid h hB hA hvB_nd hvA_nd)
    (fun _ _ ↦ rfl) (fun _ hd ↦ Or.inl (isDoctor_cleanDocs_imp hd)) fun r ↦ Or.inl ?_
  rw [← flipRow_flipRow sp.hflip r]
  rcases fin4_eq_cases (flipRow sp.hflip r) with hr | hr | hr | hr <;> rw [hr]
  · exact isSafeVertex_of_flip_row c₂ sp.hflip _ (Or.inl rfl)
  · exact hs1
  · exact hs2
  · exact isSafeVertex_of_flip_row c₂ sp.hflip _ (Or.inr rfl)

/-- Merges across column `sp.col - 1` when one middle row (`r1` if `isRow2 = false`, `r2` if
`isRow2 = true`) is conditionally made sound with doctors `d₁, d₂` in `{sp.col - 1, sp.col}` while
the other middle row is safe. -/
lemma lambda_merge_one_patient {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hkl : sp.kind.IsLambda)
    {hb : 2 ≤ sp.col ∧ sp.col + 1 < n} {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoD : ∀ sp' ∈ specials, sp'.kind = .D → ¬ sp'.HitsCase1 c vB)
    (hnoDP : ∀ sp' ∈ specials, (sp'.kind = .DP ∨ sp'.kind = .DP2) → ¬ sp'.HitsCase1 c vB)
    (hvB_col : ((vB.2 : ℤ) = (sp.col : ℤ) - 2 ∧ ¬ IsSingleColBlock c vB.2) ∨
      (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ) ∨
      ((sp.kind = .LP ∨ sp.kind = .LP2) ∧ (vB.2 : ℤ) = (sp.col : ℤ) + 1 ∧
        vB.1 = flipRow sp.hflip 1))
    (hvA_pos : (vA.2 : ℤ) = (sp.col : ℤ) - 1 ∨
      (vA.1 = flipRow sp.hflip 1 ∧ (vA.2 : ℤ) = (sp.col : ℤ)))
    (hvB_nd : ¬ IsDoctor docs vB) (hvA_nd : ¬ IsDoctor docs vA)
    (hm1_ne : ¬ ColEmpty (Function.update (Function.update c vB (some aB)) vA (some aA))
      ((sp.col : ℤ) - 1))
    (isRow2 : Bool) {d₁ d₂ : Fin 4 × Fin n}
    (hother : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA))
      (flipRow sp.hflip (if isRow2 then 1 else 2), ⟨sp.col - 1, by omega⟩))
    (hne : d₁ ≠ d₂)
    (hadj₁ : (pathGraph 4 □ pathGraph n).Adj
      (flipRow sp.hflip (if isRow2 then 2 else 1), ⟨sp.col - 1, by omega⟩) d₁)
    (hadj₂ : (pathGraph 4 □ pathGraph n).Adj
      (flipRow sp.hflip (if isRow2 then 2 else 1), ⟨sp.col - 1, by omega⟩) d₂)
    (hd1_col : (d₁.2 : ℤ) = (sp.col : ℤ) - 1 ∨ (d₁.2 : ℤ) = (sp.col : ℤ))
    (hd2_col : (d₂.2 : ℤ) = (sp.col : ℤ) - 1 ∨ (d₂.2 : ℤ) = (sp.col : ℤ))
    (hc1 : Function.update (Function.update c vB (some aB)) vA (some aA) d₁ = none)
    (hc2 : Function.update (Function.update c vB (some aB)) vA (some aA) d₂ = none)
    (hs1 : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) d₁)
    (hs2 : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) d₂) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  let p : Fin 4 × Fin n := (flipRow sp.hflip (if isRow2 then 2 else 1), ⟨sp.col - 1, by omega⟩)
  have hvd0 := lambda_cleanDocs_valid h hB hA hvB_nd hvA_nd
  have hdoc : ∃ docs₁ : DoctorMap n, ValidDoctorMap c₂ docs₁ ∧
      (∀ v : Fin 4 × Fin n, (v.2 : ℤ) ≠ (sp.col : ℤ) - 1 → docs₁ v = cleanDocs c₂ docs v) ∧
      (∀ v : Fin 4 × Fin n, IsDoctor docs₁ v →
        IsDoctor docs v ∨ (v.2 : ℤ) = (sp.col : ℤ) - 1 ∨ (v.2 : ℤ) = (sp.col : ℤ)) ∧
      (IsSafeVertex c₂ p ∨ IsSoundVertex docs₁ p) := by
    by_cases hsp : IsSafeVertex c₂ p
    · exact ⟨cleanDocs c₂ docs, hvd0, fun _ _ ↦ rfl,
        fun _ hd ↦ Or.inl (isDoctor_cleanDocs_imp hd), Or.inl hsp⟩
    · let docs₁ := Function.update (cleanDocs c₂ docs) p (some (d₁, d₂))
      have hfresh : ∀ d : Fin 4 × Fin n,
          ((d.2 : ℤ) = (sp.col : ℤ) - 1 ∨ (d.2 : ℤ) = (sp.col : ℤ)) →
          ¬ IsDoctor (Function.update (cleanDocs c₂ docs) p none) d := fun d hdc hd ↦
        not_isDoctor_of_lambda_cols h hm hkl (Or.inr hdc)
          (isDoctor_cleanDocs_imp (isDoctor_update_none_imp hd))
      refine ⟨docs₁,
        validDoctorMap_update_some hvd0 hsp hne hadj₁ hadj₂ hc1 hc2 hs1 hs2
          (hfresh d₁ hd1_col) (hfresh d₂ hd2_col),
        fun v hv ↦ Function.update_of_ne (fun h' ↦ hv (by rw [h']; dsimp [p]; omega)) _ _,
        fun v hd ↦ ?_,
        Or.inr (by rw [isSoundVertex_iff]; dsimp [docs₁, p]; rw [Function.update_self]; rfl)⟩
      obtain ⟨q, x₁, x₂, hq, hvx⟩ := hd
      by_cases hqp : q = p
      · subst hqp; simp only [docs₁, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩
        exact hvx.elim (fun h1' ↦ Or.inr (h1' ▸ hd1_col)) (fun h2' ↦ Or.inr (h2' ▸ hd2_col))
      · dsimp only [docs₁] at hq; rw [Function.update_of_ne hqp] at hq
        exact Or.inl (isDoctor_cleanDocs_imp ⟨q, x₁, x₂, hq, hvx⟩)
  obtain ⟨docs₁, hvd₁, hagr, hdoc₁, hp_ok⟩ := hdoc
  refine lambda_merge_assemble h hm hkl hB hA hnoD hnoDP hvB_col hvA_pos hm1_ne
    docs₁ hvd₁ hagr hdoc₁ fun r ↦ ?_
  rw [← flipRow_flipRow sp.hflip r]
  rcases fin4_eq_cases (flipRow sp.hflip r) with hr | hr | hr | hr <;> rw [hr]
  · exact Or.inl (isSafeVertex_of_flip_row c₂ sp.hflip _ (Or.inl rfl))
  · cases isRow2
    · exact hp_ok
    · exact Or.inl hother
  · cases isRow2
    · exact Or.inl hother
    · exact hp_ok
  · exact Or.inl (isSafeVertex_of_flip_row c₂ sp.hflip _ (Or.inr rfl))

/-- Legal-move shorthand for coloring `(flipRow hf rIdx, j - 1)` with color `aB` inside an empty
column `j - 1` after Bob plays `vB` with `aB`. -/
private lemma lambda_legal_jm1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf : Bool} {j : ℕ} (hb : 2 ≤ j ∧ j + 1 < n) (hemp : ColEmpty c ((j : ℤ) - 1))
    {vB : Fin 4 × Fin n} {aB : Fin 4} {rIdx : Fin 4}
    (hneB : vB ≠ (flipRow hf rIdx, ⟨j - 1, by omega⟩))
    (hvert : ∀ r' : Fin 4, (pathGraph 4).Adj rIdx r' → vB ≠ (flipRow hf r', ⟨j - 1, by omega⟩))
    (hl : (vB.2 : ℤ) ≠ (j : ℤ) - 2 ∧ colAt c (flipRow hf rIdx) ((j : ℤ) - 2) ≠ some aB)
    (hr : (vB.1 ≠ flipRow hf rIdx ∨ (vB.2 : ℤ) ≠ (j : ℤ)) ∧
      colAt c (flipRow hf rIdx) (j : ℤ) ≠ some aB) :
    (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB))
      (flipRow hf rIdx, ⟨j - 1, by omega⟩) aB := by
  let jm1 : Fin n := ⟨j - 1, by omega⟩
  have hjm1 : (jm1 : ℤ) = (j : ℤ) - 1 := by dsimp [jm1]; omega
  rw [isLegalColorMove_grid_flip_iff hf true]
  refine ⟨?_, fun r' hr' ↦ ?_, ?_, ?_⟩
  · rw [colAt_fin, Function.update_of_ne hneB.symm, ← colAt_fin c, hjm1]; exact hemp _
  · rw [colAt_fin, Function.update_of_ne (hvert r' hr').symm, ← colAt_fin c, hjm1, hemp]; simp
  · rw [colAt_update]; split_ifs with h'
    · exact False.elim (hl.1 (by have := h'.2; simp at this; omega))
    · rw [show (↑(j - 1) : ℤ) - stepDir true = (j : ℤ) - 2 by simp; omega]; exact hl.2
  · rw [colAt_update]; split_ifs with h'
    · exact False.elim (hr.1.elim (fun h1 ↦ h1 h'.1.symm)
        (fun h2 ↦ h2 (by have := h'.2; simp at this; omega)))
    · rw [show (↑(j - 1) : ℤ) + stepDir true = (j : ℤ) by simp; omega]; exact hr.2

/-! ### 4. Core Handler for Columns `sp.col - 2`, `sp.col - 1`, `sp.col` and `case1_lambda` -/

/-- Unified handler for Bob playing in columns `sp.col - 2` (non-single-column), `sp.col - 1`, or
`sp.col` of any $\Lambda$-family configuration (`L`, `L2`, `LP`, `LP2`). -/
lemma case1_lambda_core {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoD : ∀ sp ∈ specials, sp.kind = .D → ¬ sp.HitsCase1 c vB)
    (hnoDP : ∀ sp ∈ specials, (sp.kind = .DP ∨ sp.kind = .DP2) → ¬ sp.HitsCase1 c vB)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hkl : sp.kind.IsLambda)
    (hvB_col : ((vB.2 : ℤ) = (sp.col : ℤ) - 2 ∧ ¬ IsSingleColBlock c vB.2) ∨
      (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ)) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hb, a, b, _, h0, h2, h3, h1, hemp, hm1, hm3, _, _, _, _, hcol2, hnext⟩ :=
    lambda_common_valid hkl (h.validSpecials hm)
  let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
  let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
  let jm2 : Fin n := ⟨sp.col - 2, by omega⟩
  let jm1 : Fin n := ⟨sp.col - 1, by omega⟩
  let j0 : Fin n := ⟨sp.col, by omega⟩
  have hjm2_v : (jm2 : ℤ) = (sp.col : ℤ) - 2 := by dsimp [jm2]; omega
  have hjm1_v : (jm1 : ℤ) = (sp.col : ℤ) - 1 := by dsimp [jm1]; omega
  have hj0_v : (j0 : ℤ) = (sp.col : ℤ) := rfl
  let c₁ := Function.update c vB (some aB)
  have hvB_nd : ¬ IsDoctor docs vB := not_isDoctor_of_lambda_cols h hm hkl (hvB_col.imp And.left id)
  have hvB_col' : ((vB.2 : ℤ) = (sp.col : ℤ) - 2 ∧ ¬ IsSingleColBlock c vB.2) ∨
      (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ) ∨
      ((sp.kind = .LP ∨ sp.kind = .LP2) ∧ (vB.2 : ℤ) = (sp.col : ℤ) + 1 ∧
        vB.1 = flipRow sp.hflip 1) := hvB_col.imp id (fun h' ↦ h'.imp id Or.inl)
  have hc_jm1 : ∀ r : Fin 4, c (r, jm1) = none := fun r ↦ by
    rw [← colAt_fin c, hjm1_v]; exact hemp r
  have hfr_inj : ∀ {i k : Fin 4}, flipRow sp.hflip i = flipRow sp.hflip k → i = k :=
    fun h' ↦ (flipRow_inj sp.hflip).mp h'
  have hjm1_ne_j0 : (r1, jm1) ≠ (r1, j0) ∧ (r0, jm1) ≠ (r1, j0) ∧ (r2, jm1) ≠ (r1, j0) := by
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;>
      (have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [jm1, j0] at this; omega)
  rcases hvB_col with ⟨hBm2, hns⟩ | hBm1 | hBj0
  · -- Subcase 6: Bob colors in `jm2`; Alice colors sick vertex `(r2, jm1)`.
    have hne_m1 : ∀ r : Fin 4, (r, jm1) ≠ vB := fun _ h' ↦ by
      have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [jm1] at this; omega
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none (c := c₁)
      (by dsimp [c₁]; rw [Function.update_of_ne (hne_m1 r2)]; exact hc_jm1 r2)
      ⟨(r3, jm1), boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip),
        by dsimp [c₁]; rw [Function.update_of_ne (hne_m1 r3)]; exact hc_jm1 r3⟩
    let c₂ := Function.update c₁ (r2, jm1) (some aA)
    have hext := case1_ext_of_two_moves hB hA
    exact lambda_merge_one_patient h hm hkl (hb := hb) hB hA hnoD hnoDP hvB_col' (Or.inl hjm1_v)
      hvB_nd (not_isDoctor_of_lambda_cols h hm hkl (Or.inr (Or.inl hjm1_v)))
      (not_colEmpty_of_colAt_eq_some (by rw [← hjm1_v, colAt_fin, Function.update_self])) false
      (isSafeVertex_of_isSome (by dsimp; rw [Function.update_self]; rfl)) hjm1_ne_j0.2.1
      (boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip))
      (boxProd_adj_horiz_step r1 (Or.inl (by dsimp [jm1, j0]; omega)))
      (Or.inl hjm1_v) (Or.inr hj0_v)
      (by rw [Function.update_of_ne (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this),
        Function.update_of_ne (hne_m1 r0)]; exact hc_jm1 r0)
      (by rw [Function.update_of_ne hjm1_ne_j0.2.2.symm,
        Function.update_of_ne (fun h' ↦ by
          have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [j0] at this; omega),
        ← colAt_fin c]; exact h1)
      (isSafeVertex_of_flip_row c₂ sp.hflip jm1 (Or.inl rfl))
      (isSafeVertex_of_flip_vert (colAt_mono hext h0) (colAt_mono hext h2))
  · -- Bob plays in column `jm1`. Split on Bob's row.
    have hvB_eq : vB = (vB.1, jm1) := Prod.ext rfl (Fin.ext (by dsimp [jm1]; omega))
    rw [← flipRow_flipRow sp.hflip vB.1] at hvB_eq
    rcases fin4_eq_cases (flipRow sp.hflip vB.1) with hr | hr | hr | hr <;> rw [hr] at hvB_eq
    · -- Subcase 5: Bob colors `(r0, jm1)` with `aB`.
      have haB_ne_a : aB ≠ a := fun h' ↦ hB.2 (r0, j0)
        (by rw [hvB_eq]; exact boxProd_adj_horiz_step r0 (Or.inl (by dsimp [jm1, j0]; omega)))
        (by rw [← colAt_fin c, hj0_v, h']; exact h0)
      by_cases h2m2 : colAt c r2 ((sp.col : ℤ) - 2) ≠ some aB
      · -- Subcase 5a: Alice colors `(r2, jm1)` with `aB`.
        have hA := lambda_legal_jm1 (hf := sp.hflip) hb hemp (vB := vB) (aB := aB) (rIdx := 2)
          (by rw [hvB_eq]; intro h'; have := hfr_inj (Prod.mk.inj h').1; simp at this)
          (fun r' hr' ↦ by
            rw [hvB_eq]; intro h'; have h0' := hfr_inj (Prod.mk.inj h').1
            rw [← h0'] at hr'; simp [pathGraph_adj] at hr')
          ⟨by omega, h2m2⟩
          ⟨Or.inr (by omega), by rw [h2]; exact fun h' ↦ haB_ne_a (Option.some.inj h').symm⟩
        exact lambda_merge_safe h hm hkl (hb := hb) hB hA hnoD hnoDP (Or.inr (Or.inl hBm1)) hjm1_v
          (isSafeVertex_of_flip_vert (a := aB)
            (by rw [colAt_fin, Function.update_of_ne
                (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this),
              ← hvB_eq, Function.update_self])
            (by rw [colAt_fin, Function.update_self]))
          (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
      · push Not at h2m2
        by_cases h1p1 : colAt c r1 ((sp.col : ℤ) + 1) ≠ some aB
        · -- Subcase 5b: Alice colors `(r1, j0)` with `aB`.
          have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ (r1, j0) aB := by
            rw [isLegalColorMove_grid_flip_iff sp.hflip true]
            refine ⟨?_, fun r' hr' ↦ ?_, ?_, ?_⟩
            · rw [colAt_fin]; dsimp [c₁]
              rw [Function.update_of_ne (hvB_eq ▸ hjm1_ne_j0.2.1.symm), ← colAt_fin c]; exact h1
            · rw [colAt_fin]; dsimp [c₁]
              rw [Function.update_of_ne (by
                rw [hvB_eq]; intro h'; have := congrArg Fin.val (Prod.mk.inj h').2
                dsimp [j0, jm1] at this; omega), ← colAt_fin c, hj0_v]
              rcases fin4_eq_cases r' with rfl | rfl | rfl | rfl
              · rw [h0]; exact fun h' ↦ haB_ne_a (Option.some.inj h').symm
              · simp at hr'
              · rw [h2]; exact fun h' ↦ haB_ne_a (Option.some.inj h').symm
              · simp [pathGraph_adj] at hr'
            · rw [colAt_update]; split_ifs with h'
              · have h1' := h'.1; rw [hvB_eq] at h1'; have := hfr_inj h1'; simp at this
              · rw [show (j0 : ℤ) - stepDir true = (sp.col : ℤ) - 1 by simp [hj0_v], hemp]; simp
            · rw [colAt_update]; split_ifs with h'
              · have := h'.2; rw [hvB_eq] at this; dsimp [j0, jm1] at this; omega
              · simpa [hj0_v] using h1p1
          let c₂ := Function.update c₁ (r1, j0) (some aB)
          have hc₂_0m1 : colAt c₂ r0 (jm1 : ℤ) = some aB := by
            rw [colAt_fin]; dsimp [c₂, c₁]
            rw [Function.update_of_ne hjm1_ne_j0.2.1, ← hvB_eq, Function.update_self]
          have hs_1m1 : IsSafeVertex c₂ (r1, jm1) :=
            isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 0) (s := 1)
              (by rw [pathGraph_adj]; decide) (Or.inl rfl) hc₂_0m1
              (by rw [show (jm1 : ℤ) + 1 = (j0 : ℤ) by omega, colAt_fin]; dsimp [c₂]
                  rw [Function.update_self])
          exact lambda_merge_one_patient h hm hkl (hb := hb) hB hA hnoD hnoDP hvB_col'
            (Or.inr ⟨rfl, hj0_v⟩) hvB_nd
            (not_isDoctor_of_lambda_cols h hm hkl (Or.inr (Or.inr hj0_v)))
            (not_colEmpty_of_colAt_eq_some (hjm1_v ▸ hc₂_0m1)) true hs_1m1
            (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this)
            (boxProd_adj_left.mpr (adj_flipRow_21 sp.hflip))
            (boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip))
            (Or.inl hjm1_v) (Or.inl hjm1_v)
            (by rw [Function.update_of_ne hjm1_ne_j0.1,
                  Function.update_of_ne (fun h' ↦ by
                    rw [hvB_eq] at h'; have := hfr_inj (Prod.mk.inj h').1; simp at this)]
                exact hc_jm1 r1)
            (by rw [Function.update_of_ne
                  (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this),
                  Function.update_of_ne (fun h' ↦ by
                    rw [hvB_eq] at h'; have := hfr_inj (Prod.mk.inj h').1; simp at this)]
                exact hc_jm1 r3)
            hs_1m1 (isSafeVertex_of_flip_row c₂ sp.hflip jm1 (Or.inr rfl))
        · -- Subcase 5c: `colAt c r1 (j + 1) = some aB`; Alice colors `(r3, jm1)` with `aB`.
          push Not at h1p1
          have haB_ne_b : aB ≠ b := by
            rcases hnext with ⟨e, heb, hp1⟩ | ⟨_, hp1, _, _⟩
            · rw [h1p1] at hp1; exact (Option.some.inj hp1) ▸ heb
            · rw [h1p1] at hp1; cases hp1
          have hA := lambda_legal_jm1 (hf := sp.hflip) hb hemp (vB := vB) (aB := aB) (rIdx := 3)
            (by rw [hvB_eq]; intro h'; have := hfr_inj (Prod.mk.inj h').1; simp at this)
            (fun r' hr' ↦ by
              rw [hvB_eq]; intro h'; have h0' := hfr_inj (Prod.mk.inj h').1
              rw [← h0'] at hr'; simp [pathGraph_adj] at hr')
            ⟨by omega, by rw [hm3]; exact fun h' ↦ haB_ne_a (Option.some.inj h').symm⟩
            ⟨Or.inr (by omega), by rw [h3]; exact fun h' ↦ haB_ne_b (Option.some.inj h').symm⟩
          let c₂ := Function.update c₁ (r3, jm1) (some aB)
          have hext := case1_ext_of_two_moves hB hA
          have hc₂_3m1 : colAt c₂ r3 (jm1 : ℤ) = some aB := by rw [colAt_fin]; dsimp [c₂]; simp
          have hs_2m1 : IsSafeVertex c₂ (r2, jm1) :=
            isSafeVertex_of_flip_corner (r₁ := 2) (r₂ := 3) (s := -1)
              (by rw [pathGraph_adj]; decide) (Or.inr rfl) hc₂_3m1
              (by rw [show (jm1 : ℤ) + (-1) = (sp.col : ℤ) - 2 by omega]
                  exact colAt_mono hext h2m2)
          exact lambda_merge_one_patient h hm hkl (hb := hb) hB hA hnoD hnoDP hvB_col'
            (Or.inl hjm1_v) hvB_nd (not_isDoctor_of_lambda_cols h hm hkl (Or.inr (Or.inl hjm1_v)))
            (not_colEmpty_of_colAt_eq_some (hjm1_v ▸ hc₂_3m1)) false hs_2m1 hjm1_ne_j0.2.2
            (boxProd_adj_left.mpr (case1_adj_flipRow_12 sp.hflip))
            (boxProd_adj_horiz_step r1 (Or.inl (by dsimp [jm1, j0]; omega)))
            (Or.inl hjm1_v) (Or.inr hj0_v)
            (by rw [Function.update_of_ne
                  (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this),
                  Function.update_of_ne (fun h' ↦ by
                    rw [hvB_eq] at h'; have := hfr_inj (Prod.mk.inj h').1; simp at this)]
                exact hc_jm1 r2)
            (by rw [Function.update_of_ne
                  (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this),
                  Function.update_of_ne (hvB_eq ▸ hjm1_ne_j0.2.1.symm), ← colAt_fin c]; exact h1)
            hs_2m1 (isSafeVertex_of_flip_vert (colAt_mono hext h0) (colAt_mono hext h2))
    · -- Subcase 2: Bob colors `(r1, jm1)`; Alice colors `(r2, jm1)`.
      obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none (c := c₁)
        (by dsimp [c₁]; rw [Function.update_of_ne (by
            rw [hvB_eq]; intro h'; have := hfr_inj (Prod.mk.inj h').1; simp at this)]
            exact hc_jm1 r2)
        ⟨(r3, jm1), boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip),
          by dsimp [c₁]; rw [Function.update_of_ne (by
            rw [hvB_eq]; intro h'; have := hfr_inj (Prod.mk.inj h').1; simp at this)]
             exact hc_jm1 r3⟩
      exact lambda_merge_safe h hm hkl (hb := hb) hB hA hnoD hnoDP (Or.inr (Or.inl hBm1)) hjm1_v
        (isSafeVertex_of_isSome (by
          rw [Function.update_of_ne
              (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this),
            ← hvB_eq, Function.update_self]; rfl))
        (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
    · -- Subcase 3: Bob colors `(r2, jm1)`; Alice colors `(r1, jm1)`.
      obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none (c := c₁)
        (by dsimp [c₁]; rw [Function.update_of_ne (by
            rw [hvB_eq]; intro h'; have := hfr_inj (Prod.mk.inj h').1; simp at this)]
            exact hc_jm1 r1)
        ⟨(r0, jm1), boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip),
          by dsimp [c₁]; rw [Function.update_of_ne (by
            rw [hvB_eq]; intro h'; have := hfr_inj (Prod.mk.inj h').1; simp at this)]
             exact hc_jm1 r0⟩
      exact lambda_merge_safe h hm hkl (hb := hb) hB hA hnoD hnoDP (Or.inr (Or.inl hBm1)) hjm1_v
        (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
        (isSafeVertex_of_isSome (by
          rw [Function.update_of_ne
              (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this),
            ← hvB_eq, Function.update_self]; rfl))
    · -- Subcase 1: Bob colors `(r3, jm1)` with `aB`; Alice colors `(r1, jm1)` with `aB`.
      have haB_ne_a : aB ≠ a := fun h' ↦ hB.2 (r3, jm2)
        (by rw [hvB_eq]; exact boxProd_adj_horiz_step r3 (Or.inr (by dsimp [jm1, jm2]; omega)))
        (by rw [← colAt_fin c, hjm2_v, h']; exact hm3)
      have hA := lambda_legal_jm1 (hf := sp.hflip) hb hemp (vB := vB) (aB := aB) (rIdx := 1)
        (by rw [hvB_eq]; intro h'; have := hfr_inj (Prod.mk.inj h').1; simp at this)
        (fun r' hr' ↦ by
          rw [hvB_eq]; intro h'; have h3' := hfr_inj (Prod.mk.inj h').1
          rw [← h3'] at hr'; simp [pathGraph_adj] at hr')
        ⟨by omega, by rw [hm1]; exact fun h' ↦ haB_ne_a (Option.some.inj h').symm⟩
        ⟨Or.inr (by omega), by rw [h1]; simp⟩
      exact lambda_merge_safe h hm hkl (hb := hb) hB hA hnoD hnoDP (Or.inr (Or.inl hBm1)) hjm1_v
        (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
        (isSafeVertex_of_flip_vert_two (a := aB) (by rw [colAt_fin, Function.update_self])
          (by rw [colAt_fin, Function.update_of_ne
                (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this),
              ← hvB_eq, Function.update_self]))
  · -- Subcase 4: Bob plays `(r1, j0)` with `aB`.
    have hvB_eq : vB = (r1, j0) := by
      have hjeq : vB.2 = j0 := Fin.ext (Int.ofNat.inj hBj0)
      have hvn := hB.1; rw [← Prod.eta vB, hjeq] at hvn
      refine Prod.ext ?_ hjeq
      rw [← flipRow_flipRow sp.hflip vB.1] at hvn ⊢
      rcases fin4_eq_cases (flipRow sp.hflip vB.1) with hr | hr | hr | hr <;> rw [hr] at hvn ⊢
      · rw [← colAt_fin c, hj0_v, h0] at hvn; cases hvn
      · rw [← colAt_fin c, hj0_v, h2] at hvn; cases hvn
      · rw [← colAt_fin c, hj0_v, h3] at hvn; cases hvn
    have haB_ne_a : aB ≠ a := fun h' ↦ hB.2 (r0, j0)
      (by rw [hvB_eq]; exact boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip))
      (by rw [← colAt_fin c, hj0_v, h']; exact h0)
    have hne_jm1 : ∀ r : Fin 4, vB ≠ (r, jm1) := fun _ h' ↦ by
      have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [jm1] at this; omega
    by_cases h2m2 : colAt c r2 ((sp.col : ℤ) - 2) ≠ some aB
    · -- Subcase 4a: Alice colors `(r2, jm1)` with `aB`.
      have hA := lambda_legal_jm1 (hf := sp.hflip) hb hemp (vB := vB) (aB := aB) (rIdx := 2)
        (hne_jm1 _) (fun _ _ ↦ hne_jm1 _) ⟨by omega, h2m2⟩
        ⟨Or.inl (by rw [hvB_eq]; intro h'; have := hfr_inj h'; simp at this),
          by rw [h2]; exact fun h' ↦ haB_ne_a (Option.some.inj h').symm⟩
      exact lambda_merge_safe h hm hkl (hb := hb) hB hA hnoD hnoDP (Or.inr (Or.inr hBj0)) hjm1_v
        (isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 2) (s := 1)
          (by rw [pathGraph_adj]; decide) (Or.inl rfl) (by rw [colAt_fin, Function.update_self])
          (by rw [show (jm1 : ℤ) + 1 = (j0 : ℤ) by omega, colAt_fin,
              Function.update_of_ne hjm1_ne_j0.2.2.symm, ← hvB_eq, Function.update_self]))
        (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
    · -- Subcase 4b: `colAt c r2 (j - 2) = some aB`; Alice colors `(r0, jm1)` with `aB`.
      push Not at h2m2
      have h0m2 : colAt c r0 ((sp.col : ℤ) - 2) = none := by
        rcases hcol2 with ⟨h0', _⟩ | ⟨h0', _⟩ | ⟨h2', _⟩
        · exact h0'
        · exact h0'
        · rw [h2'] at h2m2; cases h2m2
      have hA := lambda_legal_jm1 (hf := sp.hflip) hb hemp (vB := vB) (aB := aB) (rIdx := 0)
        (hne_jm1 _) (fun _ _ ↦ hne_jm1 _) ⟨by omega, by rw [h0m2]; simp⟩
        ⟨Or.inl (by rw [hvB_eq]; intro h'; have := hfr_inj h'; simp at this),
          by rw [h0]; exact fun h' ↦ haB_ne_a (Option.some.inj h').symm⟩
      let c₂ := Function.update c₁ (r0, jm1) (some aB)
      have hc₂_0m1 : colAt c₂ r0 (jm1 : ℤ) = some aB := by rw [colAt_fin]; dsimp [c₂]; simp
      have hs_1m1 : IsSafeVertex c₂ (r1, jm1) :=
        isSafeVertex_of_flip_corner (r₁ := 1) (r₂ := 0) (s := 1)
          (by rw [pathGraph_adj]; decide) (Or.inl rfl) hc₂_0m1
          (by rw [show (jm1 : ℤ) + 1 = (j0 : ℤ) by omega, colAt_fin]; dsimp [c₂, c₁]
              rw [Function.update_of_ne hjm1_ne_j0.2.1.symm, ← hvB_eq, Function.update_self])
      exact lambda_merge_one_patient h hm hkl (hb := hb) hB hA hnoD hnoDP hvB_col' (Or.inl hjm1_v)
        hvB_nd (not_isDoctor_of_lambda_cols h hm hkl (Or.inr (Or.inl hjm1_v)))
        (not_colEmpty_of_colAt_eq_some (hjm1_v ▸ hc₂_0m1)) true hs_1m1
        (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this)
        (boxProd_adj_left.mpr (adj_flipRow_21 sp.hflip))
        (boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip))
        (Or.inl hjm1_v) (Or.inl hjm1_v)
        (by rw [Function.update_of_ne
              (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this),
            Function.update_of_ne (hne_jm1 r1).symm]; exact hc_jm1 r1)
        (by rw [Function.update_of_ne
              (fun h' ↦ by have := hfr_inj (Prod.mk.inj h').1; simp at this),
            Function.update_of_ne (hne_jm1 r3).symm]; exact hc_jm1 r3)
        hs_1m1 (isSafeVertex_of_flip_row c₂ sp.hflip jm1 (Or.inr rfl))

/-- **Case `1Λ`** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex of column `sp.col - 2`
(not a single-column block), `sp.col - 1`, or `sp.col` of an active $\Lambda$ or $\Lambda_2$
configuration `sp`. -/
theorem case1_lambda {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnoD : ∀ sp ∈ specials, sp.kind = .D → ¬ sp.HitsCase1 c vB)
    (hnoDP : ∀ sp ∈ specials, (sp.kind = .DP ∨ sp.kind = .DP2) → ¬ sp.HitsCase1 c vB)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .L ∨ sp.kind = .L2)
    (hhit : sp.HitsCase1 c vB) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hkl : sp.kind.IsLambda := hk.elim (fun h1 ↦ by simp [h1]) (fun h2 ↦ by simp [h2])
  have hhit' : (vB.2 : ℤ) = (sp.col : ℤ) ∨ (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨
      ((vB.2 : ℤ) = (sp.col : ℤ) - 2 ∧ ¬ IsSingleColBlock c vB.2) :=
    hk.elim (fun h1 ↦ (SpecialConfig.hitsCase1_L_iff h1).mp hhit)
      (fun h2 ↦ (SpecialConfig.hitsCase1_L2_iff h2).mp hhit)
  refine case1_lambda_core h hB hnoD hnoDP hm hkl ?_
  rcases hhit' with h1 | h2 | h3
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)
  · exact Or.inl h3

end LambdaHelpers

end Papers.arxiv_2412_17668

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case1Doctors

/-!
# Case `1Δ` and Special-Configuration Disjointness

Formalization of Case `1Δ` of Alice's winning $4$-coloring strategy on $P_4 \square P_n$
(`arXiv:2412.17668v1`, Section 3, Figure 3), including the upgrade of an adjacent $\Lambda$ or
$\Lambda'$ configuration at column `sp.col + 4` to $\Lambda_2$ or $\Lambda'_2$ when Bob plays in
column `sp.col + 2`.

## Main declarations

- `not_isDoctor_of_delta_cols`
- `case1_delta`

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3, Case `1Δ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Doctor Absence in Columns of Configuration $\Delta$ -/

section Case1Delta

/-- In a `ValidGridState`, no vertex in columns `sp.col + 1` or `sp.col + 2` of an active `.D`
configuration `sp` is a doctor. -/
lemma not_isDoctor_of_delta_cols {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .D)
    {v : Fin 4 × Fin n}
    (hcol : (v.2 : ℤ) = (sp.col : ℤ) + 1 ∨ (v.2 : ℤ) = (sp.col : ℤ) + 2) :
    ¬ IsDoctor docs v := by
  have hsp := (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hm)
  obtain ⟨hb, a, b, _, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, _, hd0, hd2⟩ := hsp
  rcases v with ⟨rv, jv⟩
  dsimp only at hcol
  have hj1_v : ((⟨sp.col + 1, by omega⟩ : Fin n) : ℤ) = (sp.col : ℤ) + 1 := by
    simp [Nat.cast_add]
  have hj2_v : ((⟨sp.col + 2, by omega⟩ : Fin n) : ℤ) = (sp.col : ℤ) + 2 := by
    simp [Nat.cast_add]
  have hsick_ns : ¬ IsSoundVertex docs (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩) := by
    intro hsd
    obtain ⟨⟨d₁, d₂⟩, hp⟩ := Option.isSome_iff_exists.mp hsd
    obtain ⟨_, hne, ha1, ha2, hc1, hc2, _, _⟩ := h.validDocs.1 _ d₁ d₂ hp
    have hnb : ∀ u, (pathGraph 4 □ pathGraph n).Adj
        (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩) u → c u = none →
        u = (flipRow sp.hflip 3, ⟨sp.col + 1, by omega⟩) ∨
          u = (flipRow sp.hflip 2, ⟨sp.col + 2, by omega⟩) := fun ⟨ru, ju⟩ hadj hcu ↦ by
      rcases boxProd_adj.mp hadj with ⟨hr, hc⟩ | ⟨hj_a, hr⟩
      · dsimp only at hr hc; subst hc
        rw [← flipRow_flipRow sp.hflip ru] at hr hcu ⊢
        have hr' := (flipRow_adj_iff sp.hflip 2 (flipRow sp.hflip ru)).mp hr
        rcases fin4_eq_cases (flipRow sp.hflip ru) with hrk | hrk | hrk | hrk <;>
          rw [hrk] at hr' hcu ⊢
        · simp [pathGraph_adj] at hr'
        · rw [← colAt_fin c, hj1_v, h11] at hcu; cases hcu
        · simp at hr'
        · exact Or.inl rfl
      · dsimp only at hj_a hr; subst hr
        rcases pathGraph_adj.mp hj_a with hj1 | hj2
        · exact Or.inr (Prod.ext rfl (Fin.ext (by dsimp at hj1 ⊢; omega)))
        · rw [← colAt_fin c, show (ju : ℤ) = (sp.col : ℤ) by dsimp at hj2; omega, h2] at hcu
          cases hcu
    rcases hnb d₁ ha1 hc1 with rfl | rfl <;> rcases hnb d₂ ha2 hc2 with rfl | rfl
    · exact hne rfl
    · exact hd2 ⟨_, _, _, hp, Or.inr rfl⟩
    · exact hd2 ⟨_, _, _, hp, Or.inl rfl⟩
    · exact hne rfl
  rcases hcol with h1c | h2c
  · have hjeq : jv = ⟨sp.col + 1, by omega⟩ := Fin.ext (by omega)
    rw [hjeq, ← flipRow_flipRow sp.hflip rv]
    rcases fin4_eq_cases (flipRow sp.hflip rv) with hrk | hrk | hrk | hrk <;> rw [hrk]
    · refine h.not_isDoctor_of_neighbors fun ⟨ru, ju⟩ hadj ↦ Or.inl ?_
      rcases boxProd_adj.mp hadj with ⟨hr, hc⟩ | ⟨_, hr⟩
      · dsimp only at hr hc; subst hc
        have hru : ru = flipRow sp.hflip 1 := by
          rw [← flipRow_flipRow sp.hflip ru] at hr ⊢
          have hr' := (flipRow_adj_iff sp.hflip 0 (flipRow sp.hflip ru)).mp hr
          rcases fin4_eq_cases (flipRow sp.hflip ru) with hm' | hm' | hm' | hm' <;>
            rw [hm'] at hr' ⊢ <;> simp [pathGraph_adj] at hr' ⊢
        subst hru
        exact isSafeVertex_of_isSome (by rw [← colAt_fin c, hj1_v, h11]; rfl)
      · dsimp only at hr; rw [← hr]
        exact isSafeVertex_of_flip_row c sp.hflip ju (Or.inl rfl)
    · exact h.validDocs.not_isDoctor_of_isSome (by rw [← colAt_fin c, hj1_v, h11]; rfl)
    · refine h.not_isDoctor_of_neighbors fun ⟨ru, ju⟩ hadj ↦ Or.inl ?_
      rcases boxProd_adj.mp hadj with ⟨hr, hc⟩ | ⟨hj_a, hr⟩
      · dsimp only at hr hc; subst hc
        rw [← flipRow_flipRow sp.hflip ru] at hr ⊢
        have hr' := (flipRow_adj_iff sp.hflip 2 (flipRow sp.hflip ru)).mp hr
        rcases fin4_eq_cases (flipRow sp.hflip ru) with hm' | hm' | hm' | hm' <;>
          rw [hm'] at hr' ⊢
        · simp [pathGraph_adj] at hr'
        · exact isSafeVertex_of_isSome (by rw [← colAt_fin c, hj1_v, h11]; rfl)
        · simp at hr'
        · exact isSafeVertex_of_flip_row c sp.hflip _ (Or.inr rfl)
      · dsimp only at hj_a hr; subst hr
        rcases pathGraph_adj.mp hj_a with hj1 | hj2
        · have hj2' : (ju : ℤ) = (sp.col : ℤ) + 2 := by dsimp at hj1; omega
          exact isSafeVertex_of_flip_vert_two (hj2'.symm ▸ h12) (hj2'.symm ▸ h32)
        · have hj0' : (ju : ℤ) = (sp.col : ℤ) := by dsimp at hj2; omega
          exact isSafeVertex_of_isSome (by rw [← colAt_fin c, hj0', h2]; rfl)
    · exact h.not_isDoctor_delta_r3 hm hk (hb := hb) hsick_ns
  · have hjeq : jv = ⟨sp.col + 2, by omega⟩ := Fin.ext (by omega)
    rw [hjeq, ← flipRow_flipRow sp.hflip rv]
    rcases fin4_eq_cases (flipRow sp.hflip rv) with hrk | hrk | hrk | hrk <;> rw [hrk]
    · exact hd0
    · exact h.validDocs.not_isDoctor_of_isSome (by rw [← colAt_fin c, hj2_v, h12]; rfl)
    · exact hd2
    · exact h.validDocs.not_isDoctor_of_isSome (by rw [← colAt_fin c, hj2_v, h32]; rfl)

/-! ### 2. Upgrading Adjacent $\Lambda$/$\Lambda'$ and Disjointness Helpers -/

/-- Upgrading a `.L` or `.LP` configuration at column `col + 4` to `.L2` or `.LP2` when column
`col + 2` receives a move in row `r0` or `r2`. -/
private def upgradeLambdaAt (col : ℕ) (sp : SpecialConfig) : SpecialConfig :=
  if sp.col = col + 4 then
    match sp.kind with
    | .L => { sp with kind := .L2 }
    | .LP => { sp with kind := .LP2 }
    | _ => sp
  else sp

/-- When Bob plays in column `sp.col + 2` of `.D` and Alice plays in column `sp.col + 1`, column
`sp'.col - 2 = sp.col + 2` acquires the `L2`/`LP2` parity pattern. -/
private lemma delta_col2_upgrade {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB vA : Fin 4 × Fin n} {aB aA a a' : Fin 4} {sp sp' : SpecialConfig}
    (hb : sp.col + 3 < n) (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (h02 : colAt c (flipRow sp.hflip 0) ((sp.col : ℤ) + 2) = none)
    (h12 : colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) + 2) = some a)
    (h22 : colAt c (flipRow sp.hflip 2) ((sp.col : ℤ) + 2) = none)
    (h32 : colAt c (flipRow sp.hflip 3) ((sp.col : ℤ) + 2) = some a)
    (hcol4 : sp'.col = sp.col + 4)
    (hm1' : colAt c (flipRow sp'.hflip 1) ((sp'.col : ℤ) - 2) = some a')
    (hm3' : colAt c (flipRow sp'.hflip 3) ((sp'.col : ℤ) - 2) = some a')
    (hvB2 : vB.2 = ⟨sp.col + 2, by omega⟩) (hvA1 : vA.2 = ⟨sp.col + 1, by omega⟩) :
    let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
    (colAt c₂ (flipRow sp'.hflip 0) ((sp'.col : ℤ) - 2) = none ∧
      ∃ e : Fin 4, e ≠ a' ∧ colAt c₂ (flipRow sp'.hflip 2) ((sp'.col : ℤ) - 2) = some e) ∨
    (colAt c₂ (flipRow sp'.hflip 2) ((sp'.col : ℤ) - 2) = none ∧
      ∃ e : Fin 4, e ≠ a' ∧ colAt c₂ (flipRow sp'.hflip 0) ((sp'.col : ℤ) - 2) = some e) := by
  let j2 : Fin n := ⟨sp.col + 2, by omega⟩
  have hj2_v : (j2 : ℤ) = (sp.col : ℤ) + 2 := by simp [j2, Nat.cast_add]
  have hfeq : sp'.hflip = sp.hflip := by
    by_contra hnf
    have hr3 : flipRow sp'.hflip 3 = flipRow sp.hflip 0 := by
      cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
    rw [hr3, show (sp'.col : ℤ) - 2 = (sp.col : ℤ) + 2 by omega, h02] at hm3'; cases hm3'
  have haeq : a' = a := by
    rw [hfeq, show (sp'.col : ℤ) - 2 = (sp.col : ℤ) + 2 by omega, h12] at hm1'
    exact Option.some.inj hm1'.symm
  have hvA_ne : vA.2 ≠ j2 := by
    rw [hvA1]; intro h'; have := congrArg Fin.val h'; dsimp [j2] at this; omega
  have hvB_r : vB.1 = flipRow sp.hflip 0 ∨ vB.1 = flipRow sp.hflip 2 := by
    have hvn : c vB = none := hB.1
    rw [← Prod.eta vB, hvB2] at hvn
    rw [← flipRow_flipRow sp.hflip vB.1] at hvn ⊢
    rcases fin4_eq_cases (flipRow sp.hflip vB.1) with hrk | hrk | hrk | hrk
    · exact Or.inl (by rw [hrk])
    · exfalso; rw [← colAt_fin c, hj2_v, hrk, h12] at hvn; cases hvn
    · exact Or.inr (by rw [hrk])
    · exfalso; rw [← colAt_fin c, hj2_v, hrk, h32] at hvn; cases hvn
  have haB_ne : aB ≠ a := fun h' ↦ hB.2 (flipRow sp.hflip 1, j2)
    (hvB_r.elim
      (fun hr0 ↦ by
        rw [show vB = (flipRow sp.hflip 0, j2) from Prod.ext hr0 hvB2]
        exact boxProd_adj_left.mpr (case1_adj_flipRow_01 sp.hflip))
      (fun hr2 ↦ by
        rw [show vB = (flipRow sp.hflip 2, j2) from Prod.ext hr2 hvB2]
        exact boxProd_adj_left.mpr (adj_flipRow_21 sp.hflip)))
    (by rw [← colAt_fin c, hj2_v, h']; exact h12)
  dsimp only
  rw [hfeq, haeq, show (sp'.col : ℤ) - 2 = (j2 : ℤ) by omega]
  rcases hvB_r with hr0 | hr2
  · refine Or.inr ⟨?_, aB, haB_ne, ?_⟩
    · rw [colAt_fin]
      rw [Function.update_of_ne (fun h' ↦ hvA_ne (congrArg Prod.snd h').symm),
        Function.update_of_ne (fun h' ↦ by
          have := (flipRow_inj sp.hflip).mp ((congrArg Prod.fst h').trans hr0); simp at this),
        ← colAt_fin c, hj2_v]
      exact h22
    · rw [colAt_fin]
      rw [Function.update_of_ne (fun h' ↦ hvA_ne (congrArg Prod.snd h').symm),
        show (flipRow sp.hflip 0, j2) = vB from (Prod.ext hr0 hvB2).symm,
        Function.update_self]
  · refine Or.inl ⟨?_, aB, haB_ne, ?_⟩
    · rw [colAt_fin]
      rw [Function.update_of_ne (fun h' ↦ hvA_ne (congrArg Prod.snd h').symm),
        Function.update_of_ne (fun h' ↦ by
          have := (flipRow_inj sp.hflip).mp ((congrArg Prod.fst h').trans hr2); simp at this),
        ← colAt_fin c, hj2_v]
      exact h02
    · rw [colAt_fin]
      rw [Function.update_of_ne (fun h' ↦ hvA_ne (congrArg Prod.snd h').symm),
        show (flipRow sp.hflip 2, j2) = vB from (Prod.ext hr2 hvB2).symm,
        Function.update_self]

/-- Upgrading a `.L` or `.LP` configuration at `sp.col + 4` to `.L2` or `.LP2` when Bob plays in
column `sp.col + 2` and Alice plays in column `sp.col + 1`. -/
private lemma delta_upgrade_lambda {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {vB vA : Fin 4 × Fin n} {aB aA a b : Fin 4}
    {sp sp' : SpecialConfig} (hb : sp.col + 3 < n)
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hc₂_prop : (pathGraph 4 □ pathGraph n).IsProperPartialColoring
      (Function.update (Function.update c vB (some aB)) vA (some aA)))
    (hext : ∀ u x, c u = some x →
      Function.update (Function.update c vB (some aB)) vA (some aA) u = some x)
    (h11 : colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) + 1) = some b)
    (h02 : colAt c (flipRow sp.hflip 0) ((sp.col : ℤ) + 2) = none)
    (h12 : colAt c (flipRow sp.hflip 1) ((sp.col : ℤ) + 2) = some a)
    (h22 : colAt c (flipRow sp.hflip 2) ((sp.col : ℤ) + 2) = none)
    (h32 : colAt c (flipRow sp.hflip 3) ((sp.col : ℤ) + 2) = some a)
    (hvB2 : vB.2 = ⟨sp.col + 2, by omega⟩) (hvA1 : vA.2 = ⟨sp.col + 1, by omega⟩)
    (hsp' : sp'.Valid c docs) (hcol4 : sp'.col = sp.col + 4)
    (hk' : sp'.kind = .L ∨ sp'.kind = .LP) :
    let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
    (upgradeLambdaAt sp.col sp').Valid c₂ (cleanDocs c₂ docs) ∧
    (upgradeLambdaAt sp.col sp').sickCoord = sp'.sickCoord ∧
    (upgradeLambdaAt sp.col sp').kind.IsLambda ∧
    (upgradeLambdaAt sp.col sp').col = sp'.col := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  let docs₁ := cleanDocs c₂ docs
  have hvB_v : (vB.2 : ℤ) = (sp.col : ℤ) + 2 := by rw [hvB2]; simp [Nat.cast_add]
  have hvA_v : (vA.2 : ℤ) = (sp.col : ℤ) + 1 := by rw [hvA1]; simp [Nat.cast_add]
  rcases hk' with hkL | hkLP
  · have hup_eq : upgradeLambdaAt sp.col sp' = { sp' with kind := .L2 } := by
      simp [upgradeLambdaAt, hcol4, hkL]
    rw [hup_eq]
    obtain ⟨hb', a', b', hab', h0', h2', h3', h1', hemp', hm1', hm3', hd1', hd0', hd2',
      _, _, e', heb', hp1'⟩ := (SpecialConfig.valid_L_iff hkL).mp hsp'
    have hcol2 := delta_col2_upgrade (aA := aA) hb hB h02 h12 h22 h32 hcol4 hm1' hm3' hvB2 hvA1
    have hvalid : ({ sp' with kind := .L2 } : SpecialConfig).Valid c₂ docs₁ := by
      rw [SpecialConfig.valid_L2_iff rfl]; dsimp only
      refine ⟨⟨by omega, hb'.2⟩, a', b', hab', colAt_mono hext h0', colAt_mono hext h2',
        colAt_mono hext h3', ?_, ?_, colAt_mono hext hm1', colAt_mono hext hm3',
        fun hd' ↦ hd1' (isDoctor_cleanDocs_imp hd'),
        fun hd' ↦ hd0' (isDoctor_cleanDocs_imp hd'),
        fun hd' ↦ hd2' (isDoctor_cleanDocs_imp hd'), ?_, hcol2,
        e', heb', colAt_mono hext hp1'⟩
      · rw [colAt_eq_of_ne_col (by omega) (by omega)]; exact h1'
      · exact fun r ↦ by rw [colAt_eq_of_ne_col (by omega) (by omega)]; exact hemp' r
      · exact not_colEmpty_of_colAt_eq_some
          (by rw [show (sp'.col : ℤ) - 3 = (sp.col : ℤ) + 1 by omega]; exact colAt_mono hext h11)
    exact ⟨hvalid, by simp [SpecialConfig.sickCoord_of_L2, SpecialConfig.sickCoord_of_L hkL],
      by simp, rfl⟩
  · have hup_eq : upgradeLambdaAt sp.col sp' = { sp' with kind := .LP2 } := by
      simp [upgradeLambdaAt, hcol4, hkLP]
    rw [hup_eq]
    obtain ⟨hb', a', b', hab', h0', h2', h3', h1', hemp', hm1', hm3', hd1', hd0', hd2',
      _, _, hp0', hp1', hp2', hp3', hsafe', hdocs1'⟩ := (SpecialConfig.valid_LP_iff hkLP).mp hsp'
    have hcol2 := delta_col2_upgrade (aA := aA) hb hB h02 h12 h22 h32 hcol4 hm1' hm3' hvB2 hvA1
    let j1' : Fin n := ⟨sp'.col + 1, by omega⟩
    let j0' : Fin n := ⟨sp'.col, by omega⟩
    have hp0'' : colAt c₂ (flipRow sp'.hflip 0) ((sp'.col : ℤ) + 1) = none := by
      rw [colAt_eq_of_ne_col (by omega) (by omega)]; exact hp0'
    have hp1'' : colAt c₂ (flipRow sp'.hflip 1) ((sp'.col : ℤ) + 1) = none := by
      rw [colAt_eq_of_ne_col (by omega) (by omega)]; exact hp1'
    have hp2'' : colAt c₂ (flipRow sp'.hflip 2) ((sp'.col : ℤ) + 1) = none := by
      rw [colAt_eq_of_ne_col (by omega) (by omega)]; exact hp2'
    have h1'' : colAt c₂ (flipRow sp'.hflip 1) sp'.col = none := by
      rw [colAt_eq_of_ne_col (by omega) (by omega)]; exact h1'
    have hns_j1' : ¬ IsSafeVertex c₂ (flipRow sp'.hflip 1, j1') :=
      not_isSafeVertex_of_three_uncol (flipRow_eq_one_or_two sp'.hflip (Or.inl rfl))
        (by dsimp [j1']; omega) (by dsimp [j1']; omega)
        (by rw [← colAt_fin c₂]; simpa [j1', Nat.cast_add] using hp1'')
        (w₁ := (flipRow sp'.hflip 0, j1')) (w₂ := (flipRow sp'.hflip 2, j1'))
        (w₃ := (flipRow sp'.hflip 1, j0'))
        (fun h' ↦ by have := (flipRow_inj sp'.hflip).mp (Prod.mk.inj h').1; simp at this)
        (fun h' ↦ by have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [j0', j1'] at this; omega)
        (fun h' ↦ by have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [j0', j1'] at this; omega)
        (boxProd_adj_left.mpr (adj_flipRow_10 sp'.hflip))
        (boxProd_adj_left.mpr (case1_adj_flipRow_12 sp'.hflip))
        (boxProd_adj_horiz_step _ (Or.inr (by dsimp [j0', j1']; omega)))
        (by rw [← colAt_fin c₂]; simpa [j1', Nat.cast_add] using hp0'')
        (by rw [← colAt_fin c₂]; simpa [j1', Nat.cast_add] using hp2'')
        (by rw [← colAt_fin c₂]; exact h1'')
    have hvalid : ({ sp' with kind := .LP2 } : SpecialConfig).Valid c₂ docs₁ := by
      rw [SpecialConfig.valid_LP2_iff rfl]; dsimp only
      refine ⟨⟨by omega, hb'.2⟩, a', b', hab', colAt_mono hext h0', colAt_mono hext h2',
        colAt_mono hext h3', h1'', ?_, colAt_mono hext hm1', colAt_mono hext hm3',
        fun hd' ↦ hd1' (isDoctor_cleanDocs_imp hd'),
        fun hd' ↦ hd0' (isDoctor_cleanDocs_imp hd'),
        fun hd' ↦ hd2' (isDoctor_cleanDocs_imp hd'), ?_, hcol2,
        hp0'', hp1'', hp2'', colAt_mono hext hp3', hsafe'.mono hc₂_prop hext,
        hdocs1'.imp (fun hd ↦ (cleanDocs_eq_some_iff c₂ docs _ _ _).mpr ⟨hns_j1', hd⟩)
          (fun hd ↦ (cleanDocs_eq_some_iff c₂ docs _ _ _).mpr ⟨hns_j1', hd⟩)⟩
      · exact fun r ↦ by rw [colAt_eq_of_ne_col (by omega) (by omega)]; exact hemp' r
      · exact not_colEmpty_of_colAt_eq_some
          (by rw [show (sp'.col : ℤ) - 3 = (sp.col : ℤ) + 1 by omega]; exact colAt_mono hext h11)
    exact ⟨hvalid, by simp [SpecialConfig.sickCoord_of_LP2, SpecialConfig.sickCoord_of_LP hkLP],
      by simp, rfl⟩

/-- Any vertex `(r, k)` in columns `sp.col + 1` or `sp.col + 2` of `.D` avoids hitting any other
non-upgraded special configuration `sp' ∈ specials`. -/
private lemma delta_other_miss_D_DP {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp sp' : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .D)
    (hm' : sp' ∈ specials) (hne_sp : ¬ (sp'.kind = .D ∧ sp'.col = sp.col ∧ sp'.hflip = sp.hflip))
    (hk_nonlam : sp'.kind = .D ∨ sp'.kind = .DP ∨ sp'.kind = .DP2)
    {r : Fin 4} {k : Fin n}
    (hk12 : (k : ℤ) = (sp.col : ℤ) + 1 ∨ (k : ℤ) = (sp.col : ℤ) + 2) :
    ¬ sp'.HitsCase1 c (r, k) := by
  have hsp := (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hm)
  obtain ⟨hb, a, b, _, _, _, h01, h11, h21, h31, h02, h12, h22, h32, he3, _, _⟩ := hsp
  have hsp' := h.validSpecials hm'
  have hrow_j1_none : ∀ r' : Fin 4, r' ≠ flipRow sp.hflip 1 →
      colAt c r' ((sp.col : ℤ) + 1) = none := fun r' hr' ↦ by
    rw [← flipRow_flipRow sp.hflip r'] at hr' ⊢
    rcases fin4_eq_cases (flipRow sp.hflip r') with hm1 | hm1 | hm1 | hm1 <;> rw [hm1] at hr' ⊢
    · exact h01
    · exact False.elim (hr' rfl)
    · exact h21
    · exact h31
  rcases hk_nonlam with hk' | hk' | hk'
  · rw [SpecialConfig.hitsCase1_D_iff hk']; rw [SpecialConfig.valid_D_iff hk'] at hsp'
    obtain ⟨_, a', b', _, h0', _, _, h11', _, _, _, _, _, _, he3', _, _⟩ := hsp'
    rintro (hc1 | hc2)
    · dsimp only at hc1
      rcases hk12 with h1c | h2c
      · have hce : sp'.col = sp.col := by omega
        have hfe : sp'.hflip = sp.hflip := by
          by_contra hnf
          have hr1 : flipRow sp'.hflip 1 = flipRow sp.hflip 2 := by
            cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
          rw [hr1, hce, h21] at h11'; cases h11'
        exact hne_sp ⟨hk', hce, hfe⟩
      · have hce : (sp'.col : ℤ) = (sp.col : ℤ) + 1 := by omega
        rw [hce] at h0'
        have h1ne : flipRow sp'.hflip 0 ≠ flipRow sp.hflip 1 := fun h' ↦ by
          cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
        rw [hrow_j1_none _ h1ne] at h0'; cases h0'
    · dsimp only at hc2
      rcases hk12 with h1c | h2c
      · exact not_colEmpty_of_colAt_eq_some h12
          (by rw [show (sp.col : ℤ) + 2 = (sp'.col : ℤ) + 3 by omega]; exact he3')
      · have hce : sp'.col = sp.col := by omega
        have hfe : sp'.hflip = sp.hflip := by
          by_contra hnf
          have hr1 : flipRow sp'.hflip 1 = flipRow sp.hflip 2 := by
            cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
          rw [hr1, hce, h21] at h11'; cases h11'
        exact hne_sp ⟨hk', hce, hfe⟩
  · rw [SpecialConfig.hitsCase1_DP_iff hk']; rw [SpecialConfig.valid_DP_iff hk'] at hsp'
    obtain ⟨hb', a', hm2', _, _, h0', h3', _, _, _, _, _, _, h02', _, _, _, h13', hd0', hd1'⟩ :=
      hsp'
    have hd' := stepDir_eq_cases sp'.isRight
    have hdoc_p : IsDoctor docs (flipRow sp'.hflip 1,
        ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩) :=
      hd0'.elim (fun hx ↦ ⟨_, _, _, hx, Or.inl rfl⟩) (fun hx ↦ ⟨_, _, _, hx, Or.inr rfl⟩)
    rintro (⟨_, hcol⟩ | hcol | hcol | hcol) <;> dsimp only at hcol
    · refine not_isDoctor_of_delta_cols h hm hk ?_ hdoc_p
      dsimp only; rw [Int.toNat_of_nonneg hb'.1, ← hcol]; exact hk12
    · rcases hk12 with h1c | h2c
      · have hne1 : flipRow sp'.hflip 0 ≠ flipRow sp.hflip 1 := by
          cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
        rw [show (sp'.col : ℤ) = (sp.col : ℤ) + 1 by omega, hrow_j1_none _ hne1] at h0'
        cases h0'
      · have h03 : flipRow sp'.hflip 0 = flipRow sp.hflip 0 ∨
            flipRow sp'.hflip 3 = flipRow sp.hflip 0 := by
          cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
        rcases h03 with h' | h'
        · rw [h', show (sp'.col : ℤ) = (sp.col : ℤ) + 2 by omega, h02] at h0'; cases h0'
        · rw [h', show (sp'.col : ℤ) = (sp.col : ℤ) + 2 by omega, h02] at h3'; cases h3'
    · rcases hk12 with h1c | h2c
      · rcases hd' with d1 | d1
        · exact not_colEmpty_of_colAt_eq_some h13'
            (by rw [show (sp'.col : ℤ) + 3 * stepDir sp'.isRight = (sp.col : ℤ) + 3 by omega]
                exact he3)
        · exact not_colEmpty_of_colAt_eq_some hm2'
            (by rw [show (sp'.col : ℤ) - stepDir sp'.isRight = (sp.col : ℤ) + 3 by omega]
                exact he3)
      · rcases hd' with d1 | d1
        · exact not_colEmpty_of_colAt_eq_some h02'
            (by rw [show (sp'.col : ℤ) + 2 * stepDir sp'.isRight = (sp.col : ℤ) + 3 by omega]
                exact he3)
        · exact not_colEmpty_of_colAt_eq_some h0'
            (by rw [show (sp'.col : ℤ) = (sp.col : ℤ) + 3 by omega]; exact he3)
    · rcases hk12 with h1c | h2c
      · have hne1 : flipRow sp'.hflip 0 ≠ flipRow sp.hflip 1 := by
          cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
        rw [show (sp'.col : ℤ) + 2 * stepDir sp'.isRight = (sp.col : ℤ) + 1 by omega,
          hrow_j1_none _ hne1] at h02'; cases h02'
      · rcases hd' with d1 | d1
        · exact not_colEmpty_of_colAt_eq_some h13'
            (by rw [show (sp'.col : ℤ) + 3 * stepDir sp'.isRight = (sp.col : ℤ) + 3 by omega]
                exact he3)
        · have hdoc_2 : IsDoctor docs (flipRow sp'.hflip 1,
              ⟨((sp'.col : ℤ) + 2 * stepDir sp'.isRight).toNat, by omega⟩) :=
            hd1'.elim (fun hx ↦ ⟨_, _, _, hx, Or.inr rfl⟩) (fun hx ↦ ⟨_, _, _, hx, Or.inl rfl⟩)
          refine not_isDoctor_of_delta_cols h hm hk (Or.inr ?_) hdoc_2
          dsimp only; rw [Int.toNat_of_nonneg (by omega)]; omega
  · rw [SpecialConfig.hitsCase1_DP2_iff hk']; rw [SpecialConfig.valid_DP2_iff hk'] at hsp'
    obtain ⟨hb', a', b', _, hm2', _, _, h0', h3', _, _, _, _, _, _, h02', h12', hd0'⟩ := hsp'
    have hd' := stepDir_eq_cases sp'.isRight
    have hdoc_p : IsDoctor docs (flipRow sp'.hflip 1,
        ⟨((sp'.col : ℤ) - stepDir sp'.isRight).toNat, by omega⟩) :=
      hd0'.elim (fun hx ↦ ⟨_, _, _, hx, Or.inl rfl⟩) (fun hx ↦ ⟨_, _, _, hx, Or.inr rfl⟩)
    rintro (⟨_, hcol⟩ | hcol | hcol) <;> dsimp only at hcol
    · refine not_isDoctor_of_delta_cols h hm hk ?_ hdoc_p
      dsimp only; rw [Int.toNat_of_nonneg hb'.1, ← hcol]; exact hk12
    · rcases hk12 with h1c | h2c
      · have hne1 : flipRow sp'.hflip 0 ≠ flipRow sp.hflip 1 := by
          cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
        rw [show (sp'.col : ℤ) = (sp.col : ℤ) + 1 by omega, hrow_j1_none _ hne1] at h0'
        cases h0'
      · have h03 : flipRow sp'.hflip 0 = flipRow sp.hflip 0 ∨
            flipRow sp'.hflip 3 = flipRow sp.hflip 0 := by
          cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
        rcases h03 with h' | h'
        · rw [h', show (sp'.col : ℤ) = (sp.col : ℤ) + 2 by omega, h02] at h0'; cases h0'
        · rw [h', show (sp'.col : ℤ) = (sp.col : ℤ) + 2 by omega, h02] at h3'; cases h3'
    · rcases hk12 with h1c | h2c
      · rcases hd' with d1 | d1
        · have hce : (sp'.col : ℤ) + 2 * stepDir sp'.isRight = (sp.col : ℤ) + 2 := by omega
          rw [hce] at h02' h12'
          cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
        · exact not_colEmpty_of_colAt_eq_some hm2'
            (by rw [show (sp'.col : ℤ) - stepDir sp'.isRight = (sp.col : ℤ) + 3 by omega]
                exact he3)
      · rcases hd' with d1 | d1
        · exact not_colEmpty_of_colAt_eq_some h02'
            (by rw [show (sp'.col : ℤ) + 2 * stepDir sp'.isRight = (sp.col : ℤ) + 3 by omega]
                exact he3)
        · exact not_colEmpty_of_colAt_eq_some h0'
            (by rw [show (sp'.col : ℤ) = (sp.col : ℤ) + 3 by omega]; exact he3)

/-- Any vertex `(r, k)` in columns `sp.col + 1` or `sp.col + 2` of `.D` avoids hitting any
non-upgraded $\Lambda$-family special configuration `sp'`. -/
private lemma delta_other_miss_lambda {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp sp' : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .D)
    (hm' : sp' ∈ specials) (hkl' : sp'.kind.IsLambda)
    {vB vA : Fin 4 × Fin n}
    (hvB_col : (vB.2 : ℤ) = (sp.col : ℤ) + 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ) + 2)
    (hvA_col : (vA.2 : ℤ) = (sp.col : ℤ) + 1)
    (hupg : ¬ ((vB.2 : ℤ) = (sp.col : ℤ) + 2 ∧ sp'.col = sp.col + 4 ∧
      (sp'.kind = .L ∨ sp'.kind = .LP)))
    {r : Fin 4} {k : Fin n} (hmem : (r, k) = vB ∨ (r, k) = vA) :
    ¬ sp'.HitsCase1 c (r, k) ∧ (k : ℤ) ≠ (sp'.col : ℤ) - 2 := by
  have hsp := (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hm)
  obtain ⟨hb, a, b, _, _, _, h01, h11, h21, h31, h02, h12, h22, h32, he3, _, _⟩ := hsp
  have hsp' := h.validSpecials hm'
  have hrow_j1_none : ∀ r' : Fin 4, r' ≠ flipRow sp.hflip 1 →
      colAt c r' ((sp.col : ℤ) + 1) = none := fun r' hr' ↦ by
    rw [← flipRow_flipRow sp.hflip r'] at hr' ⊢
    rcases fin4_eq_cases (flipRow sp.hflip r') with hm1 | hm1 | hm1 | hm1 <;> rw [hm1] at hr' ⊢
    · exact h01
    · exact False.elim (hr' rfl)
    · exact h21
    · exact h31
  have hk12 : (k : ℤ) = (sp.col : ℤ) + 1 ∨ (k : ℤ) = (sp.col : ℤ) + 2 :=
    hmem.elim (fun h1 ↦ by rw [show k = vB.2 from congrArg Prod.snd h1]; exact hvB_col)
      (fun h2 ↦ Or.inl (by rw [show k = vA.2 from congrArg Prod.snd h2]; exact hvA_col))
  have hinfo : ∃ (a' : Fin 4), colAt c (flipRow sp'.hflip 0) sp'.col = some a' ∧
      ColEmpty c ((sp'.col : ℤ) - 1) ∧ ¬ ColEmpty c ((sp'.col : ℤ) + 1) ∧
      colAt c (flipRow sp'.hflip 3) ((sp'.col : ℤ) - 2) = some a' ∧
      ((sp'.kind = .L2 ∨ sp'.kind = .LP2) →
        (colAt c (flipRow sp'.hflip 0) ((sp'.col : ℤ) - 2)).isSome ∨
        (colAt c (flipRow sp'.hflip 2) ((sp'.col : ℤ) - 2)).isSome) ∧
      ((sp'.kind = .LP ∨ sp'.kind = .LP2) →
        colAt c (flipRow sp'.hflip 3) ((sp'.col : ℤ) + 1) = some a') := by
    cases hk' : sp'.kind
    · exact False.elim (SpecialKind.isLambda_D (hk' ▸ hkl'))
    · exact False.elim (SpecialKind.isLambda_DP (hk' ▸ hkl'))
    · exact False.elim (SpecialKind.isLambda_DP2 (hk' ▸ hkl'))
    · rw [SpecialConfig.valid_L_iff hk'] at hsp'
      obtain ⟨_, a', _, _, h0', _, _, _, he', _, hm3', _, _, _, _, _, _, _, hp1'⟩ := hsp'
      exact ⟨a', h0', he', not_colEmpty_of_colAt_eq_some hp1', hm3', by simp, by simp⟩
    · rw [SpecialConfig.valid_L2_iff hk'] at hsp'
      obtain ⟨_, a', _, _, h0', _, _, _, he', _, hm3', _, _, _, _, hc2', _, _, hp1'⟩ := hsp'
      exact ⟨a', h0', he', not_colEmpty_of_colAt_eq_some hp1', hm3',
        fun _ ↦ hc2'.elim (fun ⟨_, _, _, h2s⟩ ↦ Or.inr (by simp [h2s]))
          (fun ⟨_, _, _, h0s⟩ ↦ Or.inl (by simp [h0s])), by simp⟩
    · rw [SpecialConfig.valid_LP_iff hk'] at hsp'
      obtain ⟨_, a', _, _, h0', _, _, _, he', _, hm3', _, _, _, _, _, _, _, _, hp3', _⟩ := hsp'
      exact ⟨a', h0', he', not_colEmpty_of_colAt_eq_some hp3', hm3', by simp, fun _ ↦ hp3'⟩
    · rw [SpecialConfig.valid_LP2_iff hk'] at hsp'
      obtain ⟨_, a', _, _, h0', _, _, _, he', _, hm3', _, _, _, _, hc2', _, _, _, hp3', _⟩ := hsp'
      exact ⟨a', h0', he', not_colEmpty_of_colAt_eq_some hp3', hm3',
        fun _ ↦ hc2'.elim (fun ⟨_, _, _, h2s⟩ ↦ Or.inr (by simp [h2s]))
          (fun ⟨_, _, _, h0s⟩ ↦ Or.inl (by simp [h0s])), fun _ ↦ hp3'⟩
  obtain ⟨a', h0', hemp', hne_p1', hm3', hL2_some, hLP_p3⟩ := hinfo
  have hnot_m2 : (k : ℤ) ≠ (sp'.col : ℤ) - 2 := fun hcol ↦ by
    rcases hk12 with h1c | h2c
    · exact not_colEmpty_of_colAt_eq_some h12
        (by rw [show (sp.col : ℤ) + 2 = (sp'.col : ℤ) - 1 by omega]; exact hemp')
    · have hcol4 : sp'.col = sp.col + 4 := by omega
      have hvB2 : (vB.2 : ℤ) = (sp.col : ℤ) + 2 := by
        rcases hmem with h1 | h2
        · rw [show vB.2 = k from (congrArg Prod.snd h1).symm]; exact h2c
        · exfalso; have := congrArg Prod.snd h2; dsimp only at this; rw [this] at h2c; omega
      have hkind2 : sp'.kind = .L2 ∨ sp'.kind = .LP2 := by
        cases hk' : sp'.kind <;> rw [hk'] at hkl' hupg
        · exact False.elim (SpecialKind.isLambda_D hkl')
        · exact False.elim (SpecialKind.isLambda_DP hkl')
        · exact False.elim (SpecialKind.isLambda_DP2 hkl')
        · exact False.elim (hupg ⟨hvB2, hcol4, Or.inl rfl⟩)
        · exact Or.inl rfl
        · exact False.elim (hupg ⟨hvB2, hcol4, Or.inr rfl⟩)
        · exact Or.inr rfl
      have hfeq : sp'.hflip = sp.hflip := by
        by_contra hnf
        have hr3 : flipRow sp'.hflip 3 = flipRow sp.hflip 0 := by
          cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
        rw [hr3, show (sp'.col : ℤ) - 2 = (sp.col : ℤ) + 2 by omega, h02] at hm3'
        cases hm3'
      rcases hL2_some hkind2 with hs0 | hs2
      · rw [hfeq, show (sp'.col : ℤ) - 2 = (sp.col : ℤ) + 2 by omega, h02] at hs0; simp at hs0
      · rw [hfeq, show (sp'.col : ℤ) - 2 = (sp.col : ℤ) + 2 by omega, h22] at hs2; simp at hs2
  refine ⟨fun hhit' ↦ ?_, hnot_m2⟩
  have hcol_cases : (k : ℤ) = (sp'.col : ℤ) ∨ (k : ℤ) = (sp'.col : ℤ) - 1 ∨
      ((sp'.kind = .LP ∨ sp'.kind = .LP2) ∧ (k : ℤ) = (sp'.col : ℤ) + 1) := by
    cases hk' : sp'.kind
    · exact False.elim (SpecialKind.isLambda_D (hk' ▸ hkl'))
    · exact False.elim (SpecialKind.isLambda_DP (hk' ▸ hkl'))
    · exact False.elim (SpecialKind.isLambda_DP2 (hk' ▸ hkl'))
    · rw [SpecialConfig.hitsCase1_L_iff hk'] at hhit'
      rcases hhit' with c1 | c2 | ⟨c3, _⟩
      · exact Or.inl c1
      · exact Or.inr (Or.inl c2)
      · exact False.elim (hnot_m2 c3)
    · rw [SpecialConfig.hitsCase1_L2_iff hk'] at hhit'
      rcases hhit' with c1 | c2 | ⟨c3, _⟩
      · exact Or.inl c1
      · exact Or.inr (Or.inl c2)
      · exact False.elim (hnot_m2 c3)
    · rw [SpecialConfig.hitsCase1_LP_iff hk'] at hhit'
      rcases hhit' with c0 | c1 | c2 | ⟨c3, _⟩
      · exact Or.inr (Or.inr ⟨Or.inl rfl, c0⟩)
      · exact Or.inl c1
      · exact Or.inr (Or.inl c2)
      · exact False.elim (hnot_m2 c3)
    · rw [SpecialConfig.hitsCase1_LP2_iff hk'] at hhit'
      rcases hhit' with c0 | c1 | c2 | ⟨c3, _⟩
      · exact Or.inr (Or.inr ⟨Or.inr rfl, c0⟩)
      · exact Or.inl c1
      · exact Or.inr (Or.inl c2)
      · exact False.elim (hnot_m2 c3)
  rcases hcol_cases with hcj | hcm1 | ⟨hkp, hcp1⟩
  · rcases hk12 with h1c | h2c
    · have hne1 : flipRow sp'.hflip 0 ≠ flipRow sp.hflip 1 := by
        cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
      rw [show (sp'.col : ℤ) = (sp.col : ℤ) + 1 by omega, hrow_j1_none _ hne1] at h0'; cases h0'
    · exact hne_p1' (by rw [show (sp'.col : ℤ) + 1 = (sp.col : ℤ) + 3 by omega]; exact he3)
  · rcases hk12 with h1c | h2c
    · exact not_colEmpty_of_colAt_eq_some h11
        (by rw [show (sp.col : ℤ) + 1 = (sp'.col : ℤ) - 1 by omega]; exact hemp')
    · exact not_colEmpty_of_colAt_eq_some h12
        (by rw [show (sp.col : ℤ) + 2 = (sp'.col : ℤ) - 1 by omega]; exact hemp')
  · rcases hk12 with h1c | h2c
    · have hne1 : flipRow sp'.hflip 3 ≠ flipRow sp.hflip 1 := by
        cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
      have hp3' := hLP_p3 hkp
      rw [show (sp'.col : ℤ) + 1 = (sp.col : ℤ) + 1 by omega, hrow_j1_none _ hne1] at hp3'
      cases hp3'
    · have hne1 : flipRow sp'.hflip 0 ≠ flipRow sp.hflip 1 := by
        cases h1 : sp'.hflip <;> cases h2 : sp.hflip <;> simp_all
      rw [show (sp'.col : ℤ) = (sp.col : ℤ) + 1 by omega, hrow_j1_none _ hne1] at h0'; cases h0'

/-- Every other active special configuration `sp' ∈ specials` either upgrades cleanly (`.L`/`.LP`
at `sp.col + 4` when `vB.2 = j2`) or survives untouched across the Case `1Δ` two-move step. -/
private lemma delta_other_survives {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp sp' : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .D)
    (hm' : sp' ∈ specials) (hne_sp : ¬ (sp'.kind = .D ∧ sp'.col = sp.col ∧ sp'.hflip = sp.hflip))
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hvB_col : (vB.2 : ℤ) = (sp.col : ℤ) + 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ) + 2)
    (hb : sp.col + 3 < n) (hvA1 : vA.2 = ⟨sp.col + 1, by omega⟩) :
    let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
    let j2 : Fin n := ⟨sp.col + 2, by omega⟩
    let sp₂ := if vB.2 = j2 then upgradeLambdaAt sp.col sp' else sp'
    sp₂.Valid c₂ (cleanDocs c₂ docs) ∧ sp₂.sickCoord = sp'.sickCoord ∧
      (sp'.kind.IsLambda → sp₂.kind.IsLambda ∧ sp₂.col = sp'.col) := by
  let c₁ := Function.update c vB (some aB)
  let c₂ := Function.update c₁ vA (some aA)
  let j2 : Fin n := ⟨sp.col + 2, by omega⟩
  have hc₂_prop := (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hext := case1_ext_of_two_moves hB hA
  have hvA_v : (vA.2 : ℤ) = (sp.col : ℤ) + 1 := by rw [hvA1]; simp [Nat.cast_add]
  have hsp := (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hm)
  obtain ⟨_, a, b, _, _, _, _, h11, _, _, h02, h12, h22, h32, _, _, _⟩ := hsp
  by_cases hupg : vB.2 = j2 ∧ sp'.col = sp.col + 4 ∧ (sp'.kind = .L ∨ sp'.kind = .LP)
  · obtain ⟨hvB2, hcol4, hkL⟩ := hupg
    dsimp only; rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' hvB2))]
    obtain ⟨hv, hsc, hkl, hcol⟩ := delta_upgrade_lambda hb hB hc₂_prop hext h11 h02 h12 h22 h32
      hvB2 hvA1 (h.validSpecials hm') hcol4 hkL
    exact ⟨hv, hsc, fun _ ↦ ⟨hkl, hcol⟩⟩
  · have hno_upg : (if vB.2 = j2 then upgradeLambdaAt sp.col sp' else sp') = sp' := by
      split_ifs with hvB2
      · dsimp only [upgradeLambdaAt]
        split_ifs with hcol4
        · cases hk' : sp'.kind
          · rfl
          · rfl
          · rfl
          · exact False.elim (hupg ⟨hvB2, hcol4, Or.inl hk'⟩)
          · rfl
          · exact False.elim (hupg ⟨hvB2, hcol4, Or.inr hk'⟩)
          · rfl
        · rfl
      · rfl
    dsimp only; rw [hno_upg]
    have hD_emp : sp'.kind = .D → ColEmpty c₂ ((sp'.col : ℤ) + 3) := fun hk' ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he3s, _, _⟩ :=
        (SpecialConfig.valid_D_iff hk').mp (h.validSpecials hm')
      have hneB : (sp'.col : ℤ) + 3 ≠ (vB.2 : ℤ) := fun h' ↦ by
        rcases hvB_col with h1c | h2c
        · exact not_colEmpty_of_colAt_eq_some h11 (by rw [← h1c, ← h']; exact he3s)
        · exact not_colEmpty_of_colAt_eq_some h12 (by rw [← h2c, ← h']; exact he3s)
      have hneA : (sp'.col : ℤ) + 3 ≠ (vA.2 : ℤ) := fun h' ↦
        not_colEmpty_of_colAt_eq_some h11 (by rw [← hvA_v, ← h']; exact he3s)
      exact fun r ↦ by rw [colAt_eq_of_ne_col hneB hneA]; exact he3s r
    have hupg' : ¬ ((vB.2 : ℤ) = (sp.col : ℤ) + 2 ∧ sp'.col = sp.col + 4 ∧
        (sp'.kind = .L ∨ sp'.kind = .LP)) := fun ⟨hvB_z, hcol4, hkL⟩ ↦
      hupg ⟨Fin.ext (by dsimp [j2]; omega), hcol4, hkL⟩
    have hmiss : ∀ (r : Fin 4) (k : Fin n), c (r, k) = none → (c₂ (r, k)).isSome →
        ¬ sp'.HitsCase1 c (r, k) ∧ ¬ (sp'.kind.IsLambda ∧ (k : ℤ) = (sp'.col : ℤ) - 2) := by
      intro r k hc0 hc2
      have hmem : (r, k) = vB ∨ (r, k) = vA := by
        by_contra hnot; push Not at hnot
        have : c₂ (r, k) = c (r, k) := by
          dsimp [c₂, c₁]; rw [Function.update_of_ne hnot.2, Function.update_of_ne hnot.1]
        rw [this, hc0] at hc2; simp at hc2
      have hk12 : (k : ℤ) = (sp.col : ℤ) + 1 ∨ (k : ℤ) = (sp.col : ℤ) + 2 :=
        hmem.elim (fun h1 ↦ by rw [show k = vB.2 from congrArg Prod.snd h1]; exact hvB_col)
          (fun h2 ↦ Or.inl (by rw [show k = vA.2 from congrArg Prod.snd h2]; exact hvA_v))
      cases hk' : sp'.kind
      · exact ⟨delta_other_miss_D_DP h hm hk hm' hne_sp (Or.inl hk') hk12,
          fun h' ↦ SpecialKind.isLambda_D (hk' ▸ h'.1)⟩
      · exact ⟨delta_other_miss_D_DP h hm hk hm' hne_sp (Or.inr (Or.inl hk')) hk12,
          fun h' ↦ SpecialKind.isLambda_DP (hk' ▸ h'.1)⟩
      · exact ⟨delta_other_miss_D_DP h hm hk hm' hne_sp (Or.inr (Or.inr hk')) hk12,
          fun h' ↦ SpecialKind.isLambda_DP2 (hk' ▸ h'.1)⟩
      all_goals
        have hkl' : sp'.kind.IsLambda := by simp [hk']
        have hm_l := delta_other_miss_lambda h hm hk hm' hkl' hvB_col hvA_v hupg' hmem
        exact ⟨hm_l.1, fun h' ↦ hm_l.2 h'.2⟩
    have hres := specialConfig_survives_of_disjoint h hc₂_prop hext
      (fun v x hv hns ↦ (cleanDocs_eq_some_iff c₂ docs v x.1 x.2).mpr ⟨hns, hv⟩)
      (fun v _ hd ↦ isDoctor_cleanDocs_imp hd) hm' hmiss
      (fun hk' _ hne3 _ _ ↦ False.elim (hne3 (hD_emp hk')))
    rcases hres with h1 | h2 | ⟨hk', hne3, _⟩
    · exact ⟨h1, rfl, fun hkl' ↦ ⟨hkl', rfl⟩⟩
    · exact False.elim
        (h2.2.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2.2.2.2.1 (hD_emp h2.1))
    · exact False.elim (hne3 (hD_emp hk'))

/-! ### 3. Main Theorem for Case `1Δ` -/

/-- **Case `1Δ`** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex in column `sp.col + 1` or
`sp.col + 2` of an active `.D` configuration `sp`. If Bob colors the sick vertex `(r2, sp.col + 1)`,
Alice colors `(r3, sp.col + 1)`; otherwise she colors the sick vertex `(r2, sp.col + 1)`. Any
adjacent `.L`/`.LP` at `sp.col + 4` upgrades to `.L2`/`.LP2` when Bob plays in `sp.col + 2`. -/
theorem case1_delta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    {sp : SpecialConfig} (hm : sp ∈ specials) (hk : sp.kind = .D)
    (hhit : sp.HitsCase1 c vB) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hsp := (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hm)
  obtain ⟨hb, a, b, _, h0, _, _, h11, h21, h31, h02, h12, h22, h32, _, hd0, hd2⟩ := hsp
  have hvB_col : (vB.2 : ℤ) = (sp.col : ℤ) + 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ) + 2 :=
    (SpecialConfig.hitsCase1_D_iff hk).mp hhit
  let j1 : Fin n := ⟨sp.col + 1, by omega⟩
  let j2 : Fin n := ⟨sp.col + 2, by omega⟩
  have hj1_v : (j1 : ℤ) = (sp.col : ℤ) + 1 := by simp [j1, Nat.cast_add]
  have hj2_v : (j2 : ℤ) = (sp.col : ℤ) + 2 := by simp [j2, Nat.cast_add]
  let c₁ := Function.update c vB (some aB)
  have hc₁_prop := h.proper.update_of_isLegalColorMove hB
  -- Choose Alice's move `vA` in column `j1` and color `aA`.
  have hA_ex : ∃ (vA : Fin 4 × Fin n) (aA : Fin 4),
      vA.2 = j1 ∧ (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA aA ∧
      (Function.update c₁ vA (some aA) (flipRow sp.hflip 2, j1)).isSome := by
    by_cases hvs : vB = (flipRow sp.hflip 2, j1)
    · have h31_none : c₁ (flipRow sp.hflip 3, j1) = none := by
        dsimp [c₁]
        rw [Function.update_of_ne (by
          rw [hvs]; intro h'
          have := (flipRow_inj sp.hflip).mp (Prod.mk.inj h').1; simp at this)]
        rw [← colAt_fin c, hj1_v]; exact h31
      obtain ⟨aA, hA⟩ :=
        (isSafeVertex_of_flip_row c₁ sp.hflip j1 (Or.inr rfl)).exists_isLegalColorMove h31_none
      refine ⟨(flipRow sp.hflip 3, j1), aA, rfl, hA, ?_⟩
      rw [Function.update_of_ne (by
        intro h'; have := (flipRow_inj sp.hflip).mp (Prod.mk.inj h').1; simp at this)]
      dsimp [c₁]; rw [← hvs, Function.update_self]; rfl
    · have h21_none : c₁ (flipRow sp.hflip 2, j1) = none := by
        dsimp [c₁]; rw [Function.update_of_ne (Ne.symm hvs), ← colAt_fin c, hj1_v]; exact h21
      have hadj_none : ∃ u, (pathGraph 4 □ pathGraph n).Adj (flipRow sp.hflip 2, j1) u ∧
          c₁ u = none := by
        by_cases hv3 : vB = (flipRow sp.hflip 3, j1)
        · refine ⟨(flipRow sp.hflip 2, j2),
            boxProd_adj_horiz_step _ (Or.inl (by dsimp [j1, j2]; omega)), ?_⟩
          dsimp [c₁]; rw [Function.update_of_ne (by
            rw [hv3]; intro h'; have := congrArg Fin.val (Prod.mk.inj h').2
            dsimp [j1, j2] at this; omega), ← colAt_fin c, hj2_v]; exact h22
        · refine ⟨(flipRow sp.hflip 3, j1),
            boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip), ?_⟩
          dsimp [c₁]; rw [Function.update_of_ne (Ne.symm hv3), ← colAt_fin c, hj1_v]; exact h31
      obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h21_none hadj_none
      exact ⟨(flipRow sp.hflip 2, j1), aA, rfl, hA, by rw [Function.update_self]; rfl⟩
  obtain ⟨vA, aA, hvA_col, hA, h21_some⟩ := hA_ex
  let c₂ := Function.update c₁ vA (some aA)
  have hc₂_prop := hc₁_prop.update_of_isLegalColorMove hA
  have hext := case1_ext_of_two_moves hB hA
  have hvB_ndoc : ¬ IsDoctor docs vB := not_isDoctor_of_delta_cols h hm hk hvB_col
  have hvA_ndoc : ¬ IsDoctor docs vA :=
    not_isDoctor_of_delta_cols h hm hk (Or.inl (hvA_col ▸ hj1_v))
  let docs₁ := cleanDocs c₂ docs
  have hvd₁ : ValidDoctorMap c₂ docs₁ := by
    refine validDoctorMap_cleanDocs_of_extend hc₂_prop hext h.validDocs fun q x₁ x₂ hq _ ↦ ?_
    obtain ⟨_, _, _, _, hx₁, hx₂, _, _⟩ := h.validDocs.1 q x₁ x₂ hq
    have h1B : x₁ ≠ vB := fun h' ↦ hvB_ndoc ⟨q, x₁, x₂, hq, Or.inl h'.symm⟩
    have h1A : x₁ ≠ vA := fun h' ↦ hvA_ndoc ⟨q, x₁, x₂, hq, Or.inl h'.symm⟩
    have h2B : x₂ ≠ vB := fun h' ↦ hvB_ndoc ⟨q, x₁, x₂, hq, Or.inr h'.symm⟩
    have h2A : x₂ ≠ vA := fun h' ↦ hvA_ndoc ⟨q, x₁, x₂, hq, Or.inr h'.symm⟩
    exact ⟨by dsimp [c₂, c₁]; rw [Function.update_of_ne h1A, Function.update_of_ne h1B]; exact hx₁,
      by dsimp [c₂, c₁]; rw [Function.update_of_ne h2A, Function.update_of_ne h2B]; exact hx₂⟩
  have hsafe_j1 : ∀ r : Fin 4, IsSafeVertex c₂ (r, j1) := fun r ↦ by
    rw [← flipRow_flipRow sp.hflip r]
    rcases fin4_eq_cases (flipRow sp.hflip r) with hrk | hrk | hrk | hrk <;> rw [hrk]
    · exact isSafeVertex_of_flip_row c₂ sp.hflip j1 (Or.inl rfl)
    · exact isSafeVertex_of_isSome (by rw [← colAt_fin c₂, hj1_v, colAt_mono hext h11]; rfl)
    · exact isSafeVertex_of_isSome h21_some
    · exact isSafeVertex_of_flip_row c₂ sp.hflip j1 (Or.inr rfl)
  have hj1_in : InBlock c j1 := Or.inl (not_colEmpty_of_colAt_eq_some (hj1_v.symm ▸ h11))
  have hj2_in : InBlock c j2 := Or.inl (not_colEmpty_of_colAt_eq_some (hj2_v.symm ▸ h12))
  have halpha_j2 : IsAlphaBorder c₂ docs₁ j2 := by
    refine ⟨!sp.hflip, a, ?_, ?_, ?_, ?_, ?_⟩
    · have hrf : flipRow (!sp.hflip) 0 = flipRow sp.hflip 3 := by cases sp.hflip <;> decide
      rw [hrf, hj2_v]; exact colAt_mono hext h32
    · have hrf : flipRow (!sp.hflip) 2 = flipRow sp.hflip 1 := by cases sp.hflip <;> decide
      rw [hrf, hj2_v]; exact colAt_mono hext h12
    · have hrf : flipRow (!sp.hflip) 1 = flipRow sp.hflip 2 := by cases sp.hflip <;> decide
      rw [hrf]; exact fun hd' ↦ hd2 (isDoctor_cleanDocs_imp hd')
    · have hrf : flipRow (!sp.hflip) 3 = flipRow sp.hflip 0 := by cases sp.hflip <;> decide
      rw [hrf]; exact fun hd' ↦ hd0 (isDoctor_cleanDocs_imp hd')
    · intro x h1x h3x
      have hrf1 : flipRow (!sp.hflip) 1 = flipRow sp.hflip 2 := by cases sp.hflip <;> decide
      have hrf3 : flipRow (!sp.hflip) 3 = flipRow sp.hflip 0 := by cases sp.hflip <;> decide
      rw [hrf1, colAt_fin] at h1x; rw [hrf3, colAt_fin] at h3x
      have hvA_ne : vA.2 ≠ j2 := by
        rw [hvA_col]; intro h'; have := congrArg Fin.val h'; dsimp [j1, j2] at this; omega
      have hne1 : (flipRow sp.hflip 2, j2) ≠ vA := fun h' ↦ hvA_ne (congrArg Prod.snd h').symm
      have hne3 : (flipRow sp.hflip 0, j2) ≠ vA := fun h' ↦ hvA_ne (congrArg Prod.snd h').symm
      dsimp [c₂, c₁] at h1x h3x
      rw [Function.update_of_ne hne1] at h1x; rw [Function.update_of_ne hne3] at h3x
      by_cases hv1 : (flipRow sp.hflip 2, j2) = vB
      · rw [Function.update_of_ne (by
            rw [← hv1]; intro h'
            have := (flipRow_inj sp.hflip).mp (Prod.mk.inj h').1; simp at this),
          ← colAt_fin c, hj2_v, h02] at h3x; cases h3x
      · rw [Function.update_of_ne hv1, ← colAt_fin c, hj2_v, h22] at h1x; cases h1x
  have hj1_not_border : ∀ isR : Bool, ¬ IsBorderInDir c₂ j1 isR := fun isR hbr ↦ by
    cases isR
    · exact not_colEmpty_of_colAt_eq_some (colAt_mono hext h0)
        (by rw [show (sp.col : ℤ) = (j1 : ℤ) - 1 by omega]; exact hbr.2.2)
    · exact not_colEmpty_of_colAt_eq_some (colAt_mono hext h12)
        (by rw [show (sp.col : ℤ) + 2 = (j1 : ℤ) + 1 by omega]; exact hbr.2.2.1)
  have hj2_not_left : ¬ IsLeftBorder c₂ j2 := fun hlb ↦
    not_colEmpty_of_colAt_eq_some (colAt_mono hext h11)
      (by rw [show (sp.col : ℤ) + 1 = (j2 : ℤ) - 1 by omega]; exact hlb.2.2)
  have hother : ∀ (sp' : SpecialConfig), sp' ∈ specials →
      ¬ (sp'.kind = .D ∧ sp'.col = sp.col ∧ sp'.hflip = sp.hflip) →
      let sp₂ := if vB.2 = j2 then upgradeLambdaAt sp.col sp' else sp'
      sp₂.Valid c₂ docs₁ ∧ sp₂.sickCoord = sp'.sickCoord ∧
        (sp'.kind.IsLambda → sp₂.kind.IsLambda ∧ sp₂.col = sp'.col) :=
    fun sp' hm' hne_sp ↦
      delta_other_survives h hm hk hm' hne_sp hB hA hvB_col hb hvA_col
  let f : SpecialConfig → SpecialConfig :=
    fun sp' ↦ if vB.2 = j2 then upgradeLambdaAt sp.col sp' else sp'
  let S₁ : List SpecialConfig :=
    (specials.filter fun q ↦
      decide (¬ (q.kind = .D ∧ q.col = sp.col ∧ q.hflip = sp.hflip))).map f
  refine aliceRestores_of_step h hB hA docs₁ S₁ hvd₁
    (fun v hv ↦ InBlock.mono hext (h.sound_inBlock (by
      obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hv
      simp [((cleanDocs_eq_some_iff c₂ docs v x₁ x₂).mp hx).2])))
    (fun sp' hm' ↦ by
      simp only [S₁, List.mem_map, List.mem_filter, decide_eq_true_eq] at hm'
      obtain ⟨q, ⟨hqm, hqne⟩, rfl⟩ := hm'
      exact Or.inl (hother q hqm hqne).1)
    (fun r k hbk ↦ by
      rcases h.block_status r hbk with hs | hsd | ⟨q, hqm, hsc⟩
      · exact Or.inl (hs.mono hc₂_prop hext)
      · exact (isSafeVertex_or_sound_cleanDocs hc₂_prop hext (Or.inr hsd)).imp id Or.inl
      · by_cases hqeq : q.kind = .D ∧ q.col = sp.col ∧ q.hflip = sp.hflip
        · obtain ⟨hqk, hqc, _⟩ := hqeq
          rw [SpecialConfig.sickCoord_of_D hqk] at hsc
          have hkeq : k = j1 := Fin.ext (by
            have h' := (Prod.mk.inj hsc).2; dsimp [j1] at h' ⊢; omega)
          exact Or.inl (hkeq ▸ hsafe_j1 r)
        · refine Or.inr (Or.inr ⟨f q, ?_, (hother q hqm hqeq).2.1.trans hsc⟩)
          simp only [S₁, List.mem_map, List.mem_filter, decide_eq_true_eq]
          exact ⟨q, ⟨hqm, hqeq⟩, rfl⟩)
    (fun r k hmod hnb ↦ False.elim (hnb (hmod.elim
      (fun h' ↦ by
        rcases hvB_col with h1c | h2c
        · rw [show k = j1 from Fin.ext (by rw [h']; dsimp [j1]; omega)]; exact hj1_in
        · rw [show k = j2 from Fin.ext (by rw [h']; dsimp [j2]; omega)]; exact hj2_in)
      (fun h' ↦ by rw [h', hvA_col]; exact hj1_in))))
    (fun r k x _ _ _ hd hns ↦ (cleanDocs_eq_some_iff c₂ docs (r, k) x.1 x.2).mpr ⟨hns, hd⟩)
    (fun r k _ _ _ hd ↦ isDoctor_cleanDocs_imp hd)
    (fun k hmod hrb ↦ by
      rcases hmod with rfl | rfl
      · rcases hvB_col with h1c | h2c
        · have hkeq : vB.2 = j1 := Fin.ext (by dsimp [j1]; omega)
          exact False.elim (hj1_not_border true (hkeq ▸ hrb))
        · have hkeq : vB.2 = j2 := Fin.ext (by dsimp [j2]; omega)
          exact Or.inl (hkeq ▸ halpha_j2)
      · exact False.elim (hj1_not_border true (hvA_col ▸ hrb)))
    (fun k hmod hlb ↦ by
      rcases hmod with rfl | rfl
      · rcases hvB_col with h1c | h2c
        · have hkeq : vB.2 = j1 := Fin.ext (by dsimp [j1]; omega)
          exact False.elim (hj1_not_border false (hkeq ▸ hlb))
        · have hkeq : vB.2 = j2 := Fin.ext (by dsimp [j2]; omega)
          exact False.elim (hj2_not_left (hkeq ▸ hlb))
      · exact False.elim (hj1_not_border false (hvA_col ▸ hlb)))
    (fun k hmod hlb ↦ by
      rcases hmod with rfl | rfl
      · rcases hvB_col with h1c | h2c
        · have hkeq : vB.2 = j1 := Fin.ext (by dsimp [j1]; omega)
          exact False.elim (hj1_not_border false (hkeq ▸ hlb))
        · have hkeq : vB.2 = j2 := Fin.ext (by dsimp [j2]; omega)
          exact False.elim (hj2_not_left (hkeq ▸ hlb))
      · exact False.elim (hj1_not_border false (hvA_col ▸ hlb)))
    (fun k _ _ _ q hqm hkl hcol ↦ by
      have hqne : ¬ (q.kind = .D ∧ q.col = sp.col ∧ q.hflip = sp.hflip) :=
        fun h' ↦ SpecialKind.isLambda_D (h'.1 ▸ hkl)
      obtain ⟨_, _, hlam⟩ := hother q hqm hqne
      obtain ⟨hkl', hcol'⟩ := hlam hkl
      refine ⟨f q, ?_, hkl', hcol'.trans hcol⟩
      simp only [S₁, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨q, ⟨hqm, hqne⟩, rfl⟩)

end Case1Delta

end Papers.arxiv_2412_17668

module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case3Common

/-!
# Unified Case 3 `AliceRestores` Transition Builders

Master transition theorems for Case 3 of Alice's winning $4$-coloring strategy on
$P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3): automatic $\Delta$-dissolution via
`exists_dissolve_deltas`, preservation of untouched blocks and borders (including Property (5) on
left borders), and specialized builders for zero, one, and two new patient-doctor assignments.

## Main declarations

- `aliceRestores_case3_raw`: master Case 3 transition builder taking `(vA, aA, docs₁, specials₁)`
- `exists_filtered_specials_of_case3`: lifts `specialConfig_valid_or_delta_of_case3` into the
  filtered list `specials₁`
- `aliceRestores_case3_clean`: Case 3 transition builder with zero new doctors
- `aliceRestores_case3_add1`: Case 3 transition builder adding one conditional patient-doctor pair
- `aliceRestores_case3_add2_merge`: Case 3 merge builder adding two disjoint conditional
  patient-doctor pairs

## Source correspondence

Implements the induction-invariant preservation layer shared across all Case 3 subcases
(`3-new`, `3\pi`, `3\delta`, `3\alpha F`, `3\beta F`, `3\gamma F`, `3\gamma`, `3\beta`, `3\alpha`)
in `arXiv:2412.17668v1`, Section 3 (`Graph coloring game in P_4 \times P_n`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Master Case 3 Transition Theorem -/

section MasterEngine

private lemma not_isSafe_of_gamma_border {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf isR : Bool} {k : Fin n} (hk0 : 0 < k.val) (hkn : k.val + 1 < n)
    (h1 : colAt c (flipRow hf 1) k = none) (h2 : colAt c (flipRow hf 2) k = none)
    (hm1 : colAt c (flipRow hf 1) ((k : ℤ) - stepDir isR) = none)
    (hemp : ColEmpty c ((k : ℤ) + stepDir isR)) :
    ¬ IsSafeVertex c (flipRow hf 1, k) := by
  refine not_isSafeVertex_flip1_of_three_none hk0 hkn h1 (Or.inl ⟨h2, ?_, ?_⟩)
  · cases isR
    · simpa [stepDir_false, ← sub_eq_add_neg] using hemp (flipRow hf 1)
    · simpa [stepDir_true] using hm1
  · cases isR
    · simpa [stepDir_false, sub_neg_eq_add] using hm1
    · simpa [stepDir_true] using hemp (flipRow hf 1)

private lemma preserve_gamma_ne {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs docs₁ : DoctorMap n} {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring
      (Function.update (Function.update c vB (some aB)) vA (some aA)))
    (hB_emp : ColEmpty c vB.2)
    (hext : ∀ u a, c u = some a →
      Function.update (Function.update c vB (some aB)) vA (some aA) u = some a)
    (hdocs₁_clean : ∀ v x,
      cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs v = some x →
      docs₁ v = some x)
    {k : Fin n} {isR : Bool} (hkB : k ≠ vB.2) (hkA : k ≠ vA.2)
    (hemp_next : ColEmpty (Function.update (Function.update c vB (some aB)) vA (some aA))
      ((k : ℤ) + stepDir isR))
    (hr_lt : isR = true → k.val + 2 < n) (hl_pos : isR = false → 0 < k.val)
    (hprevA : (k : ℤ) - stepDir isR ≠ (vA.2 : ℤ))
    (hgam : IsGammaBorder c docs k isR) :
    IsGammaBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁ k isR := by
  let c₁ := Function.update c vB (some aB)
  let c₂ := Function.update c₁ vA (some aA)
  have hcolk : ∀ r : Fin 4, colAt c₂ r k = colAt c r k := fun r ↦ by
    have h1 : (k : ℤ) ≠ (vA.2 : ℤ) := fun e ↦ hkA (Fin.ext (by omega))
    have h2 : (k : ℤ) ≠ (vB.2 : ℤ) := fun e ↦ hkB (Fin.ext (by omega))
    simp only [c₂, c₁, colAt_update, h1, h2, and_false, ↓reduceIte]
  have hsome : ∀ {r : Fin 4} {m : ℤ} {a : Fin 4}, colAt c r m = some a → colAt c₂ r m = some a := by
    intro r m a hcm
    have hb := colAt_eq_some_imp_bounds hcm
    rw [colAt_of_bounds c r hb.1 hb.2] at hcm
    rw [colAt_of_bounds c₂ r hb.1 hb.2]; exact hext _ _ hcm
  obtain ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hsafe, hdoc⟩ := hgam
  have hprevB : (k : ℤ) - stepDir isR ≠ (vB.2 : ℤ) := fun e ↦
    not_colEmpty_of_colAt_eq_some hm2 (e.symm ▸ hB_emp)
  have hm1' : colAt c₂ (flipRow hf 1) ((k : ℤ) - stepDir isR) = none := by
    simp only [c₂, c₁, colAt_update, hprevA, hprevB, and_false, ↓reduceIte, hm1]
  have h1' : colAt c₂ (flipRow hf 1) k = none := (hcolk _).trans h1
  have h2' : colAt c₂ (flipRow hf 2) k = none := (hcolk _).trans h2
  have hk0 : 0 < k.val := by
    cases isR
    · exact hl_pos rfl
    · simp only [stepDir_true] at hb; omega
  have hkn : k.val + 1 < n := by
    cases isR
    · simp only [stepDir_false, sub_neg_eq_add] at hb; omega
    · have := hr_lt rfl; omega
  have hns : ¬ IsSafeVertex c₂ (flipRow hf 1, k) :=
    not_isSafe_of_gamma_border hk0 hkn h1' h2' hm1' hemp_next
  exact ⟨hb, hf, a, (hcolk _).trans h0, (hcolk _).trans h3, h1', h2', hsome hm2, hm1',
    hsafe.mono hc₂ hext,
    hdoc.imp (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns, hd⟩))
      (fun hd ↦ hdocs₁_clean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns, hd⟩))⟩

/-- Master Case 3 transition theorem: given Alice's legal move `(vA, aA)`, an updated valid doctor
map `docs₁` extending `cleanDocs c₂ docs`, and a pre-dissolution special list `specials₁`,
automatically dissolves all `DeltaDissolvable` configurations, preserves all untouched blocks and
borders, and produces `AliceRestores (Function.update c vB (some aB))`. -/
theorem aliceRestores_case3_raw {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs docs₁ : DoctorMap n} {specials specials₁ : List SpecialConfig}
    (h : ValidGridState c docs specials) {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB) (hnb : ¬ InBlock c vB.2)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hvd₁ : ValidDoctorMap (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁)
    (hsound_in : ∀ v, IsSoundVertex docs₁ v →
      InBlock (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2)
    (hdocs₁_clean : ∀ v x,
      cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs v = some x →
      docs₁ v = some x)
    (hdocs₁_new : ∀ v, IsDoctor docs₁ v →
      IsDoctor docs v ∨
      IsNonBorderCol (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2 ∨
      v.2 = vB.2)
    (hspecs₁ : ∀ sp ∈ specials₁,
      sp.Valid (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁ ∨
      DeltaDissolvable (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁ sp)
    (hsick_cov : ∀ v, IsSickVertex specials v →
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) v ∨
      IsSoundVertex docs₁ v ∨ IsSickVertex specials₁ v)
    (hlam_cov : ∀ sp ∈ specials, sp.kind.IsLambda →
      ColEmpty (Function.update (Function.update c vB (some aB)) vA (some aA))
        ((sp.col : ℤ) - 1) →
      ∃ sp' ∈ specials₁, sp'.kind.IsLambda ∧ sp'.col = sp.col)
    (hgam_prev : ∀ (k : Fin n) (isR : Bool), k ≠ vB.2 → k ≠ vA.2 →
      IsGammaBorder c docs k isR → (k : ℤ) - stepDir isR ≠ (vA.2 : ℤ))
    (hnew_vB : ∀ r : Fin 4,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vB.2) ∨
      IsSoundVertex docs₁ (r, vB.2) ∨ IsSickVertex specials₁ (r, vB.2))
    (hnew_vA : ∀ r : Fin 4,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2) ∨
      IsSoundVertex docs₁ (r, vA.2) ∨ IsSickVertex specials₁ (r, vA.2))
    (hright_vB :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vB.2 true)
    (hleft_vB :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vB.2 false ∧
      LeftBorderProp5 (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ specials₁ vB.2)
    (hright_vA :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vA.2 true)
    (hleft_vA :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vA.2 false ∧
      LeftBorderProp5 (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ specials₁ vA.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₁ := Function.update c vB (some aB)
  let c₂ := Function.update c₁ vA (some aA)
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hext : ∀ u a, c u = some a → c₂ u = some a := fun _ _ hu ↦ ext_of_two_moves hB hA hu
  have hagree : ∀ (r : Fin 4) (j : Fin n), j ≠ vB.2 → j ≠ vA.2 → c₂ (r, j) = c (r, j) :=
    fun r j hjB hjA ↦ by
      have h1 : (r, j) ≠ vA := fun e ↦ hjA (Prod.mk.inj e).2
      have h2 : (r, j) ≠ vB := fun e ↦ hjB (Prod.mk.inj e).2
      simp only [c₂, c₁, Function.update_of_ne h1, Function.update_of_ne h2]
  let sOther := specials₁.filter fun sp ↦ decide (sp.kind ≠ .D)
  let sDelta := specials₁.filter fun sp ↦ decide (sp.kind = .D)
  have hsOther_val : ∀ sp ∈ sOther, sp.Valid c₂ docs₁ := fun sp hm ↦ by
    obtain ⟨hm₁, hnd⟩ := List.mem_filter.mp hm
    have hne : sp.kind ≠ .D := of_decide_eq_true hnd
    exact (hspecs₁ sp hm₁).resolve_right fun hdis ↦ hne hdis.1
  have hsDelta_ok : ∀ sp ∈ sDelta, sp.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp :=
    fun sp hm ↦ hspecs₁ sp (List.mem_filter.mp hm).1
  obtain ⟨docs₂, sDelta', hvd₂, hsD'_val, hsD'_sub, hmono₂, hsD_sick, hsD_snd, hsD_int⟩ :=
    exists_dissolve_deltas hvd₁ sDelta hsDelta_ok
  let specials₂ := sOther ++ sDelta'
  have hsound_mono : ∀ v, IsSoundVertex docs₁ v → IsSoundVertex docs₂ v := fun v hv ↦ by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hv
    simp [hmono₂ v x hx]
  have hsick_lift : ∀ v, IsSickVertex specials₁ v →
      IsSafeVertex c₂ v ∨ IsSoundVertex docs₂ v ∨ IsSickVertex specials₂ v := by
    rintro v ⟨sp, hm, hsc⟩
    by_cases hk : sp.kind = .D
    · have hmD : sp ∈ sDelta := List.mem_filter.mpr ⟨hm, decide_eq_true hk⟩
      exact (hsD_sick v ⟨sp, hmD, hsc⟩).imp id fun h' ↦
        h'.imp id fun ⟨q, hq, hqs⟩ ↦ ⟨q, List.mem_append_right sOther hq, hqs⟩
    · exact Or.inr (Or.inr ⟨sp, List.mem_append_left sDelta'
        (List.mem_filter.mpr ⟨hm, decide_eq_true hk⟩), hsc⟩)
  have hsome : ∀ {r : Fin 4} {m : ℤ} {a : Fin 4}, colAt c r m = some a → colAt c₂ r m = some a := by
    intro r m a hcm
    have hb := colAt_eq_some_imp_bounds hcm
    rw [colAt_of_bounds c r hb.1 hb.2] at hcm
    rw [colAt_of_bounds c₂ r hb.1 hb.2]; exact hext _ _ hcm
  have hborder_ne_preserve : ∀ {k : Fin n} {isR : Bool}, k ≠ vB.2 → k ≠ vA.2 →
      ColEmpty c₂ ((k : ℤ) + stepDir isR) → ¬ IsNonBorderCol c₂ k →
      (isR = true → k.val + 2 < n) → (isR = false → 0 < k.val) →
      HasValidBorderConfig c docs k isR → HasValidBorderConfig c₂ docs₁ k isR := by
    intro k isR hkB hkA hemp_next hnot_nb hr_lt hl_pos hbc
    have hcolk : ∀ r : Fin 4, colAt c₂ r k = colAt c r k := fun r ↦ by
      rw [colAt_fin, hagree r k hkB hkA, colAt_fin]
    have hnd : ∀ r : Fin 4, ¬ IsDoctor docs (r, k) → ¬ IsDoctor docs₁ (r, k) := fun r h0 h1 ↦ by
      rcases hdocs₁_new (r, k) h1 with h' | hnbk | hkb
      · exact h0 h'
      · exact hnot_nb hnbk
      · exact hkB hkb
    rcases hbc with ⟨hf, a, h0, h2, hd1, hd3, hne⟩ | ⟨hf, a, h2, h1, hprev⟩ | hgam |
      ⟨hf, a, b, hab, h3, h2, h1, hm2⟩ | ⟨hf, a, b, e, hab, hae, hbe, h0, h3, h2, h1, hp2, hne⟩
    · exact Or.inl ⟨hf, a, (hcolk _).trans h0, (hcolk _).trans h2, hnd _ hd1, hnd _ hd3,
        fun b hb1 hb3 ↦ hne b ((hcolk _).symm.trans hb1) ((hcolk _).symm.trans hb3)⟩
    · exact Or.inr (Or.inl ⟨hf, a, (hcolk _).trans h2, (hcolk _).trans h1, hprev.imp hsome id⟩)
    · exact Or.inr (Or.inr (Or.inl (preserve_gamma_ne hc₂ hB_emp hext hdocs₁_clean hkB hkA
        hemp_next hr_lt hl_pos (hgam_prev k isR hkB hkA hgam) hgam)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, a, b, hab, (hcolk _).trans h3, (hcolk _).trans h2,
        (hcolk _).trans h1, hsome hm2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, a, b, e, hab, hae, hbe, (hcolk _).trans h0,
        (hcolk _).trans h3, (hcolk _).trans h2, (hcolk _).trans h1, hsome hp2,
        fun hemp ↦ hne fun r ↦ by
          cases h0' : colAt c r ((k : ℤ) - stepDir isR) with
          | none => rfl
          | some x => have h2' := hsome h0'; rw [hemp r] at h2'; cases h2'⟩)))
  have hprop5_lift : ∀ {k : Fin n}, IsLeftBorder c₂ k →
      LeftBorderProp5 c₂ docs₁ specials₁ k → LeftBorderProp5 c₂ docs₂ specials₂ k := by
    intro k hlk hp5
    rcases hp5 with hbeta | hgam | hdel | hpi | ⟨sp, hm, hlam, hcol⟩ |
      ⟨hf, a, h0, h2, h1, h3, hd1, hd3⟩
    · exact Or.inl hbeta
    · obtain ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hsafe, hdoc⟩ := hgam
      exact Or.inr (Or.inl ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hsafe,
        hdoc.imp (hmono₂ _ _) (hmono₂ _ _)⟩)
    · exact Or.inr (Or.inr (Or.inl hdel))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hpi)))
    · have hneD : sp.kind ≠ .D := fun hk ↦ by rw [hk] at hlam; exact SpecialKind.isLambda_D hlam
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨sp, List.mem_append_left sDelta' (List.mem_filter.mpr ⟨hm, decide_eq_true hneD⟩),
          hlam, hcol⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, a, h0, h2, h1, h3, ?_, ?_⟩))))
      · intro hd; exact (hsD_int _ hd).elim hd1 fun ⟨hl, _⟩ ↦ hl hlk.2.2
      · intro hd; exact (hsD_int _ hd).elim hd3 fun ⟨hl, _⟩ ↦ hl hlk.2.2
  refine ⟨vA, aA, docs₂, specials₂, hA, hc₂, hvd₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases hsD_snd v hv with h1 | ⟨sp, _, hdis, hsc⟩
    · exact hsound_in v h1
    · obtain ⟨hk, _, _, _, _, _, _, _, h11, _, _, _, _, _, _, _, _, _⟩ := hdis
      rw [SpecialConfig.sickCoord_of_D hk] at hsc
      have hcol : (v.2 : ℤ) = (sp.col : ℤ) + 1 := (Prod.mk.inj hsc).2.symm
      exact Or.inl (not_colEmpty_of_colAt_eq_some (hcol.symm ▸ h11))
  · intro sp hm
    rcases List.mem_append.mp hm with hmO | hmD
    · exact (hsOther_val sp hmO).of_docs_interior hmono₂ hsD_int
    · exact hsD'_val sp hmD
  · intro r j hbj
    by_cases hjB : j = vB.2
    · subst hjB
      rcases hnew_vB r with hs | hsd | hsk
      · exact Or.inl hs
      · exact Or.inr (Or.inl (hsound_mono _ hsd))
      · exact hsick_lift _ hsk
    · by_cases hjA : j = vA.2
      · subst hjA
        rcases hnew_vA r with hs | hsd | hsk
        · exact Or.inl hs
        · exact Or.inr (Or.inl (hsound_mono _ hsd))
        · exact hsick_lift _ hsk
      · by_cases hbj0 : InBlock c j
        · rcases h.block_status r hbj0 with hs | hsd | hsk
          · exact Or.inl (hs.mono hc₂ hext)
          · rcases isSafeVertex_or_sound_cleanDocs hc₂ hext (Or.inr hsd) with hs' | hsd'
            · exact Or.inl hs'
            · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsd'
              exact Or.inr (Or.inl (hsound_mono _ (by simp [hdocs₁_clean _ _ hx])))
          · rcases hsick_cov (r, j) hsk with hs' | hsd' | hsk'
            · exact Or.inl hs'
            · exact Or.inr (Or.inl (hsound_mono _ hsd'))
            · exact hsick_lift _ hsk'
        · rcases hbj with hne | ⟨hlast, _, _⟩
          · exact False.elim (hbj0 (Or.inl fun hemp ↦ hne fun r' ↦ by
              rw [colAt_fin]; change c₂ (r', j) = none
              rw [hagree r' j hjB hjA, ← colAt_fin c]; exact hemp r'))
          · exact Or.inl (isSafeVertex_of_col_border c₂ (Or.inr hlast))
  · intro k hrk
    refine HasValidBorderConfig.of_docs_interior (by rw [stepDir_true]; exact hrk.2.2.1)
      hmono₂ hsD_int ?_
    by_cases hkB : k = vB.2
    · subst hkB; exact hright_vB hrk
    · by_cases hkA : k = vA.2
      · subst hkA; exact hright_vA hrk
      · rcases isRightBorder_of_ext_ne hext hagree hkB hkA hrk with hr0 | hsc0
        · exact hborder_ne_preserve hkB hkA (by rw [stepDir_true]; exact hrk.2.2.1)
            (fun hnbk ↦ hnbk.not_isRightBorder hrk) (fun _ ↦ hrk.2.1) (fun hc ↦ by cases hc)
            (h.rightBorder_valid hr0)
        · exact hborder_ne_preserve hkB hkA (by rw [stepDir_true]; exact hrk.2.2.1)
            (fun hnbk ↦ hnbk.not_isRightBorder hrk) (fun _ ↦ hrk.2.1) (fun hc ↦ by cases hc)
            (Or.inl (h.isSingleColBlock_isAlphaBorder hsc0))
  · intro k hlk
    refine HasValidBorderConfig.of_docs_interior
      (by rw [stepDir_false, ← sub_eq_add_neg]; exact hlk.2.2) hmono₂ hsD_int ?_
    by_cases hkB : k = vB.2
    · subst hkB; exact (hleft_vB hlk).1
    · by_cases hkA : k = vA.2
      · subst hkA; exact (hleft_vA hlk).1
      · exact hborder_ne_preserve hkB hkA
          (by rw [stepDir_false, ← sub_eq_add_neg]; exact hlk.2.2)
          (fun hnbk ↦ hnbk.not_isLeftBorder hlk) (fun hc ↦ by cases hc) (fun _ ↦ hlk.2.1)
          (h.leftBorder_valid (isLeftBorder_of_ext_ne hext hagree hkB hkA hlk))
  · intro k hlk
    refine hprop5_lift hlk ?_
    by_cases hkB : k = vB.2
    · subst hkB; exact (hleft_vB hlk).2
    · by_cases hkA : k = vA.2
      · subst hkA; exact (hleft_vA hlk).2
      · have hlk0 := isLeftBorder_of_ext_ne hext hagree hkB hkA hlk
        have hcolk : ∀ r : Fin 4, colAt c₂ r k = colAt c r k := fun r ↦ by
          rw [colAt_fin, hagree r k hkB hkA, colAt_fin]
        rcases h.leftBorder_prop5 hlk0 with hbeta | hgam | hdel | hpi | ⟨sp, hm, hlam, hcol⟩ |
          ⟨hf, a, h0, h2, h1, h3, hd1, hd3⟩
        · obtain ⟨hf, a, h2, h1, hprev⟩ := hbeta
          exact Or.inl ⟨hf, a, (hcolk _).trans h2, (hcolk _).trans h1, hprev.imp hsome id⟩
        · exact Or.inr (Or.inl (preserve_gamma_ne hc₂ hB_emp hext hdocs₁_clean hkB hkA
            (by rw [stepDir_false, ← sub_eq_add_neg]; exact hlk.2.2) (fun hc ↦ by cases hc)
            (fun _ ↦ hlk.2.1) (hgam_prev k false hkB hkA hgam) hgam))
        · obtain ⟨hf, a, b, hab, h3, h2, h1, hm2⟩ := hdel
          exact Or.inr (Or.inr (Or.inl ⟨hf, a, b, hab, (hcolk _).trans h3, (hcolk _).trans h2,
            (hcolk _).trans h1, hsome hm2⟩))
        · obtain ⟨hf, a, b, e, hab, hae, hbe, h0, h3, h2, h1, hp2, hne⟩ := hpi
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, a, b, e, hab, hae, hbe, (hcolk _).trans h0,
            (hcolk _).trans h3, (hcolk _).trans h2, (hcolk _).trans h1, hsome hp2,
            fun hemp ↦ hne fun r ↦ by
              cases h0' : colAt c r ((k : ℤ) - stepDir false) with
              | none => rfl
              | some x => have h2' := hsome h0'; rw [hemp r] at h2'; cases h2'⟩)))
        · obtain ⟨sp', hm', hlam', hcol'⟩ := hlam_cov sp hm hlam (hcol ▸ hlk.2.2)
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sp', hm', hlam', hcol'.trans hcol⟩))))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            ⟨hf, a, (hcolk _).trans h0, (hcolk _).trans h2, (hcolk _).trans h1, (hcolk _).trans h3,
              ?_, ?_⟩))))
          · intro hd; rcases hdocs₁_new _ hd with h0' | hnbk | hkb
            · exact hd1 h0'
            · exact hnbk.not_isLeftBorder hlk
            · exact hkB hkb
          · intro hd; rcases hdocs₁_new _ hd with h0' | hnbk | hkb
            · exact hd3 h0'
            · exact hnbk.not_isLeftBorder hlk
            · exact hkB hkb
  · intro hn; exact hext _ _ (h.anchor hn)

end MasterEngine

/-! ### 2. Specialized Clean, 1-Doctor, and 2-Doctor Builders -/

section SpecializedBuilders

/-- Lifts `specialConfig_valid_or_delta_of_case3` into the filtered list `specials₁` required by
`aliceRestores_case3_raw`, dropping `.D` configs whose sick vertex is already safe or sound. -/
lemma exists_filtered_specials_of_case3 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs docs₁ : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (ht : Case3SafeTarget c docs vB vA)
    (hdocs₁_clean : ∀ v x,
      cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs v = some x →
      docs₁ v = some x)
    (hdocs₁_new : ∀ v, IsDoctor docs₁ v →
      IsDoctor docs v ∨
      ((IsNonBorderCol (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2 ∨
          v.2 = vB.2) ∧ NoNewDeltaDoc c docs vB v)) :
    let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
    ∃ specials₁ : List SpecialConfig,
      (∀ sp ∈ specials₁, sp.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp) ∧
      (∀ v, IsSickVertex specials v →
        IsSafeVertex c₂ v ∨ IsSoundVertex docs₁ v ∨ IsSickVertex specials₁ v) ∧
      (∀ sp ∈ specials, sp.kind.IsLambda → ColEmpty c₂ ((sp.col : ℤ) - 1) →
        ∃ sp' ∈ specials₁, sp'.kind.IsLambda ∧ sp'.col = sp.col) := by
  classical
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  let specials₁ :=
    specials.filter fun sp ↦ decide (sp.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp)
  refine ⟨specials₁, fun sp hm ↦ of_decide_eq_true (List.mem_filter.mp hm).2, ?_, ?_⟩
  · rintro v ⟨sp, hm, hsc⟩
    rcases specialConfig_valid_or_delta_of_case3 h hB hnb hnoSpec hA ht hdocs₁_clean hdocs₁_new hm
      with hval | ⟨_, hdis | ⟨w, hw, hdone⟩⟩
    · exact Or.inr (Or.inr ⟨sp, List.mem_filter.mpr ⟨hm, decide_eq_true (Or.inl hval)⟩, hsc⟩)
    · exact Or.inr (Or.inr ⟨sp, List.mem_filter.mpr ⟨hm, decide_eq_true (Or.inr hdis)⟩, hsc⟩)
    · have hvw : v = w := by
        rw [hsc] at hw; rcases Prod.mk.inj hw with ⟨h1, h2⟩
        exact Prod.ext h1 (Fin.ext (by omega))
      exact hdone.imp (fun hs ↦ hvw ▸ hs) (fun hsd ↦ Or.inl (hvw ▸ hsd))
  · intro sp hm hlam _
    rcases specialConfig_valid_or_delta_of_case3 h hB hnb hnoSpec hA ht hdocs₁_clean hdocs₁_new hm
      with hval | ⟨hk, _⟩
    · exact ⟨sp, List.mem_filter.mpr ⟨hm, decide_eq_true (Or.inl hval)⟩, hlam, rfl⟩
    · rw [hk] at hlam; exact absurd hlam SpecialKind.isLambda_D

/-- Clean Case 3 transition builder (no new doctor assignments, `docs₁ = cleanDocs c₂ docs`). -/
theorem aliceRestores_case3_clean {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (ht : Case3SafeTarget c docs vB vA)
    (hvA_doc : ¬ IsDoctor docs vA ∨
      ∃ p₀ d₁ d₂, docs p₀ = some (d₁, d₂) ∧ (vA = d₁ ∨ vA = d₂) ∧
        IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) p₀)
    (hnew_vB : ∀ r : Fin 4,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vB.2))
    (hnew_vA : ∀ r : Fin 4,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2))
    (hright_vB :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) vB.2 true)
    (hleft_vB :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) vB.2
          false ∧
      LeftBorderProp5 (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) [] vB.2)
    (hright_vA :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) vA.2 true)
    (hleft_vA :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) vA.2
          false ∧
      LeftBorderProp5 (Function.update (Function.update c vB (some aB)) vA (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) []
          vA.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  let docs₁ := cleanDocs c₂ docs
  have hvd₁ := validDoctorMap_cleanDocs_case3 h hB hnb hA hvA_doc
  obtain ⟨specials₁, hspecs₁, hsick_cov, hlam_cov⟩ := exists_filtered_specials_of_case3 h hB hnb
    hnoSpec hA ht (fun _ _ hx ↦ hx) (fun _ hd ↦ Or.inl (isDoctor_cleanDocs_imp hd))
  have hlift5 : ∀ {k : Fin n}, LeftBorderProp5 c₂ docs₁ [] k →
      LeftBorderProp5 c₂ docs₁ specials₁ k := fun hp ↦ by
    rcases hp with h1 | h2 | h3 | h4 | ⟨_, hm, _⟩ | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · simp at hm
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  refine aliceRestores_case3_raw h hB hnb hA hvd₁ ?_ (fun _ _ hx ↦ hx)
    (fun _ hd ↦ Or.inl (isDoctor_cleanDocs_imp hd)) hspecs₁ hsick_cov hlam_cov
    (fun k isR _ hkA hgam ↦ case3SafeTarget_ne_gamma_prev h hnb ht hkA hgam)
    (fun r ↦ Or.inl (hnew_vB r)) (fun r ↦ Or.inl (hnew_vA r))
    hright_vB (fun hlk ↦ ⟨(hleft_vB hlk).1, hlift5 (hleft_vB hlk).2⟩)
    hright_vA (fun hlk ↦ ⟨(hleft_vA hlk).1, hlift5 (hleft_vA hlk).2⟩)
  intro v hv
  obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.isSome_iff_exists.mp hv
  exact (h.sound_inBlock (by simp [((cleanDocs_eq_some_iff ..).mp hd).2])).mono
    (fun _ _ hu ↦ ext_of_two_moves hB hA hu)

/-- Case 3 transition builder adding one conditional patient-doctor pair `(p, d₁, d₂)` on top of
`cleanDocs c₂ docs`. -/
theorem aliceRestores_case3_add1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (ht : Case3SafeTarget c docs vB vA)
    (hvA_doc : ¬ IsDoctor docs vA ∨
      ∃ p₀ d₁ d₂, docs p₀ = some (d₁, d₂) ∧ (vA = d₁ ∨ vA = d₂) ∧
        IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) p₀)
    {p d₁ d₂ : Fin 4 × Fin n}
    (hp_none : cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs p =
      none)
    (hp_in : InBlock (Function.update (Function.update c vB (some aB)) vA (some aA)) p.2)
    (hne : d₁ ≠ d₂) (hadj₁ : (pathGraph 4 □ pathGraph n).Adj p d₁)
    (hadj₂ : (pathGraph 4 □ pathGraph n).Adj p d₂)
    (hc₁ : Function.update (Function.update c vB (some aB)) vA (some aA) d₁ = none)
    (hc₂ : Function.update (Function.update c vB (some aB)) vA (some aA) d₂ = none)
    (hs₁ : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) d₁)
    (hs₂ : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) d₂)
    (hnd₁ : ¬ IsDoctor (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA))
      docs) d₁)
    (hnd₂ : ¬ IsDoctor (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA))
      docs) d₂)
    (hloc₁ : (IsNonBorderCol (Function.update (Function.update c vB (some aB)) vA (some aA)) d₁.2 ∨
        d₁.2 = vB.2) ∧ NoNewDeltaDoc c docs vB d₁)
    (hloc₂ : (IsNonBorderCol (Function.update (Function.update c vB (some aB)) vA (some aA)) d₂.2 ∨
        d₂.2 = vB.2) ∧ NoNewDeltaDoc c docs vB d₂)
    (hnew_vB : ∀ r : Fin 4,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vB.2) ∨
      (r, vB.2) = p)
    (hnew_vA : ∀ r : Fin 4,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2) ∨
      (r, vA.2) = p)
    (hright_vB :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (assignDoctorIfUnsafe (Function.update (Function.update c vB (some aB)) vA (some aA))
          (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
          p d₁ d₂) vB.2 true)
    (hleft_vB :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (assignDoctorIfUnsafe (Function.update (Function.update c vB (some aB)) vA (some aA))
          (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
          p d₁ d₂) vB.2 false ∧
      LeftBorderProp5 (Function.update (Function.update c vB (some aB)) vA (some aA))
        (assignDoctorIfUnsafe (Function.update (Function.update c vB (some aB)) vA (some aA))
          (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
          p d₁ d₂) [] vB.2)
    (hright_vA :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (assignDoctorIfUnsafe (Function.update (Function.update c vB (some aB)) vA (some aA))
          (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
          p d₁ d₂) vA.2 true)
    (hleft_vA :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        (assignDoctorIfUnsafe (Function.update (Function.update c vB (some aB)) vA (some aA))
          (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
          p d₁ d₂) vA.2 false ∧
      LeftBorderProp5 (Function.update (Function.update c vB (some aB)) vA (some aA))
        (assignDoctorIfUnsafe (Function.update (Function.update c vB (some aB)) vA (some aA))
          (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs)
          p d₁ d₂) [] vA.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  let docs₀ := cleanDocs c₂ docs
  let docs₁ := assignDoctorIfUnsafe c₂ docs₀ p d₁ d₂
  have hvd₀ := validDoctorMap_cleanDocs_case3 h hB hnb hA hvA_doc
  have hvd₁ := assignDoctorIfUnsafe_valid hvd₀ hne hadj₁ hadj₂ hc₁ hc₂ hs₁ hs₂ hnd₁ hnd₂
  have hclean : ∀ v x, docs₀ v = some x → docs₁ v = some x :=
    fun v x hx ↦ assignDoctorIfUnsafe_mono hp_none hx
  have hnew : ∀ v, IsDoctor docs₁ v →
      IsDoctor docs v ∨ ((IsNonBorderCol c₂ v.2 ∨ v.2 = vB.2) ∧ NoNewDeltaDoc c docs vB v) :=
    fun v hv ↦ by
      rcases assignDoctorIfUnsafe_isDoctor_imp hv with h0 | rfl | rfl
      · exact Or.inl (isDoctor_cleanDocs_imp h0)
      · exact Or.inr hloc₁
      · exact Or.inr hloc₂
  obtain ⟨specials₁, hspecs₁, hsick_cov, hlam_cov⟩ :=
    exists_filtered_specials_of_case3 h hB hnb hnoSpec hA ht hclean hnew
  have hlift5 : ∀ {k : Fin n}, LeftBorderProp5 c₂ docs₁ [] k →
      LeftBorderProp5 c₂ docs₁ specials₁ k := fun hp ↦ by
    rcases hp with h1 | h2 | h3 | h4 | ⟨_, hm, _⟩ | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · simp at hm
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  have hp_ok : IsSafeVertex c₂ p ∨ IsSoundVertex docs₁ p :=
    assignDoctorIfUnsafe_safe_or_sound c₂ docs₀ p d₁ d₂
  refine aliceRestores_case3_raw h hB hnb hA hvd₁ ?_ hclean
    (fun v hv ↦ (hnew v hv).imp id fun h' ↦ h'.1) hspecs₁ hsick_cov hlam_cov
    (fun k isR _ hkA hgam ↦ case3SafeTarget_ne_gamma_prev h hnb ht hkA hgam)
    (fun r ↦ (hnew_vB r).elim Or.inl fun hpeq ↦ (hpeq ▸ hp_ok).imp id Or.inl)
    (fun r ↦ (hnew_vA r).elim Or.inl fun hpeq ↦ (hpeq ▸ hp_ok).imp id Or.inl)
    hright_vB (fun hlk ↦ ⟨(hleft_vB hlk).1, hlift5 (hleft_vB hlk).2⟩)
    hright_vA (fun hlk ↦ ⟨(hleft_vA hlk).1, hlift5 (hleft_vA hlk).2⟩)
  intro v hv
  rcases assignDoctorIfUnsafe_isSound_imp hv with h0 | rfl
  · obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp h0
    exact (h.sound_inBlock (by simp [((cleanDocs_eq_some_iff ..).mp hx).2])).mono
      (fun _ _ hu ↦ ext_of_two_moves hB hA hu)
  · exact hp_in

/-- Case 3 merge builder adding two disjoint conditional patient-doctor pairs `(p₁, d₁, d₂)` and
`(p₂, e₁, e₂)` on top of `cleanDocs c₂ docs` when neither `vB.2` nor `vA.2` is a border. -/
theorem aliceRestores_case3_add2_merge {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (ht : Case3SafeTarget c docs vB vA)
    (hvA_doc : ¬ IsDoctor docs vA ∨
      ∃ p₀ d₁ d₂, docs p₀ = some (d₁, d₂) ∧ (vA = d₁ ∨ vA = d₂) ∧
        IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) p₀)
    {p₁ d₁ d₂ p₂ e₁ e₂ : Fin 4 × Fin n}
    (hp₁_none : cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs p₁ =
      none)
    (hp₂_none : cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs p₂ =
      none)
    (hp_ne : p₁ ≠ p₂)
    (hp₁_in : InBlock (Function.update (Function.update c vB (some aB)) vA (some aA)) p₁.2)
    (hp₂_in : InBlock (Function.update (Function.update c vB (some aB)) vA (some aA)) p₂.2)
    (hd_ne : d₁ ≠ d₂) (he_ne : e₁ ≠ e₂)
    (hdisj : e₁ ≠ d₁ ∧ e₁ ≠ d₂ ∧ e₂ ≠ d₁ ∧ e₂ ≠ d₂)
    (hadj₁ : (pathGraph 4 □ pathGraph n).Adj p₁ d₁)
    (hadj₂ : (pathGraph 4 □ pathGraph n).Adj p₁ d₂)
    (hadj₃ : (pathGraph 4 □ pathGraph n).Adj p₂ e₁)
    (hadj₄ : (pathGraph 4 □ pathGraph n).Adj p₂ e₂)
    (hc₁ : Function.update (Function.update c vB (some aB)) vA (some aA) d₁ = none)
    (hc₂ : Function.update (Function.update c vB (some aB)) vA (some aA) d₂ = none)
    (hc₃ : Function.update (Function.update c vB (some aB)) vA (some aA) e₁ = none)
    (hc₄ : Function.update (Function.update c vB (some aB)) vA (some aA) e₂ = none)
    (hs₁ : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) d₁)
    (hs₂ : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) d₂)
    (hs₃ : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) e₁)
    (hs₄ : IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) e₂)
    (hnd₁ : ¬ IsDoctor (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA))
      docs) d₁)
    (hnd₂ : ¬ IsDoctor (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA))
      docs) d₂)
    (hnd₃ : ¬ IsDoctor (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA))
      docs) e₁)
    (hnd₄ : ¬ IsDoctor (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA))
      docs) e₂)
    (hloc₁ : IsNonBorderCol (Function.update (Function.update c vB (some aB)) vA (some aA)) d₁.2 ∧
      NoNewDeltaDoc c docs vB d₁)
    (hloc₂ : IsNonBorderCol (Function.update (Function.update c vB (some aB)) vA (some aA)) d₂.2 ∧
      NoNewDeltaDoc c docs vB d₂)
    (hloc₃ : IsNonBorderCol (Function.update (Function.update c vB (some aB)) vA (some aA)) e₁.2 ∧
      NoNewDeltaDoc c docs vB e₁)
    (hloc₄ : IsNonBorderCol (Function.update (Function.update c vB (some aB)) vA (some aA)) e₂.2 ∧
      NoNewDeltaDoc c docs vB e₂)
    (hnbB : IsNonBorderCol (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2)
    (hnbA : IsNonBorderCol (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2)
    (hnew_vB : ∀ r : Fin 4,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vB.2) ∨
      (r, vB.2) = p₁ ∨ (r, vB.2) = p₂)
    (hnew_vA : ∀ r : Fin 4,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2) ∨
      (r, vA.2) = p₁ ∨ (r, vA.2) = p₂) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  let docs₀ := cleanDocs c₂ docs
  let docs₁ := assignDoctorIfUnsafe c₂ docs₀ p₁ d₁ d₂
  let docs₂ := assignDoctorIfUnsafe c₂ docs₁ p₂ e₁ e₂
  have hvd₀ := validDoctorMap_cleanDocs_case3 h hB hnb hA hvA_doc
  have hvd₁ := assignDoctorIfUnsafe_valid hvd₀ hd_ne hadj₁ hadj₂ hc₁ hc₂ hs₁ hs₂ hnd₁ hnd₂
  have hnd₃' : ¬ IsDoctor docs₁ e₁ := fun hd ↦
    (assignDoctorIfUnsafe_isDoctor_imp hd).elim hnd₃ fun h' ↦ h'.elim hdisj.1 hdisj.2.1
  have hnd₄' : ¬ IsDoctor docs₁ e₂ := fun hd ↦
    (assignDoctorIfUnsafe_isDoctor_imp hd).elim hnd₄ fun h' ↦ h'.elim hdisj.2.2.1 hdisj.2.2.2
  have hvd₂ := assignDoctorIfUnsafe_valid hvd₁ he_ne hadj₃ hadj₄ hc₃ hc₄ hs₃ hs₄ hnd₃' hnd₄'
  have hp₂_none₁ : docs₁ p₂ = none := by
    by_contra hne
    rcases assignDoctorIfUnsafe_isSound_imp (Option.ne_none_iff_isSome.mp hne) with h0 | heq
    · rw [isSoundVertex_iff] at h0; dsimp only [docs₀, c₂] at h0; rw [hp₂_none] at h0; cases h0
    · exact hp_ne heq.symm
  have hmono₁₂ : ∀ v x, docs₁ v = some x → docs₂ v = some x :=
    fun v x hx ↦ assignDoctorIfUnsafe_mono hp₂_none₁ hx
  have hclean : ∀ v x, docs₀ v = some x → docs₂ v = some x :=
    fun v x hx ↦ hmono₁₂ v x (assignDoctorIfUnsafe_mono hp₁_none hx)
  have hnew : ∀ v, IsDoctor docs₂ v →
      IsDoctor docs v ∨ ((IsNonBorderCol c₂ v.2 ∨ v.2 = vB.2) ∧ NoNewDeltaDoc c docs vB v) :=
    fun v hv ↦ by
      rcases assignDoctorIfUnsafe_isDoctor_imp hv with h1 | rfl | rfl
      · rcases assignDoctorIfUnsafe_isDoctor_imp h1 with h0 | rfl | rfl
        · exact Or.inl (isDoctor_cleanDocs_imp h0)
        · exact Or.inr ⟨Or.inl hloc₁.1, hloc₁.2⟩
        · exact Or.inr ⟨Or.inl hloc₂.1, hloc₂.2⟩
      · exact Or.inr ⟨Or.inl hloc₃.1, hloc₃.2⟩
      · exact Or.inr ⟨Or.inl hloc₄.1, hloc₄.2⟩
  obtain ⟨specials₁, hspecs₁, hsick_cov, hlam_cov⟩ :=
    exists_filtered_specials_of_case3 h hB hnb hnoSpec hA ht hclean hnew
  have hp₁_ok : IsSafeVertex c₂ p₁ ∨ IsSoundVertex docs₂ p₁ :=
    (assignDoctorIfUnsafe_safe_or_sound c₂ docs₀ p₁ d₁ d₂).imp id fun hsd ↦ by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsd; simp [hmono₁₂ p₁ x hx]
  have hp₂_ok : IsSafeVertex c₂ p₂ ∨ IsSoundVertex docs₂ p₂ :=
    assignDoctorIfUnsafe_safe_or_sound c₂ docs₁ p₂ e₁ e₂
  refine aliceRestores_case3_raw h hB hnb hA hvd₂ ?_ hclean
    (fun v hv ↦ (hnew v hv).imp id fun h' ↦ h'.1) hspecs₁ hsick_cov hlam_cov
    (fun k isR _ hkA hgam ↦ case3SafeTarget_ne_gamma_prev h hnb ht hkA hgam)
    (fun r ↦ (hnew_vB r).elim Or.inl fun hp ↦
      (hp.elim (fun h1 ↦ h1 ▸ hp₁_ok) (fun h2 ↦ h2 ▸ hp₂_ok)).imp id Or.inl)
    (fun r ↦ (hnew_vA r).elim Or.inl fun hp ↦
      (hp.elim (fun h1 ↦ h1 ▸ hp₁_ok) (fun h2 ↦ h2 ▸ hp₂_ok)).imp id Or.inl)
    (fun hr ↦ False.elim (hnbB.not_isRightBorder hr))
    (fun hl ↦ False.elim (hnbB.not_isLeftBorder hl))
    (fun hr ↦ False.elim (hnbA.not_isRightBorder hr))
    (fun hl ↦ False.elim (hnbA.not_isLeftBorder hl))
  intro v hv
  rcases assignDoctorIfUnsafe_isSound_imp hv with h1 | rfl
  · rcases assignDoctorIfUnsafe_isSound_imp h1 with h0 | rfl
    · obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp h0
      exact (h.sound_inBlock (by simp [((cleanDocs_eq_some_iff ..).mp hx).2])).mono
        (fun _ _ hu ↦ ext_of_two_moves hB hA hu)
    · exact hp₁_in
  · exact hp₂_in

end SpecializedBuilders

end Papers.arxiv_2412_17668

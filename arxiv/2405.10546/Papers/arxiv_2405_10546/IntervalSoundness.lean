module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MIT Hardness Group, Erik D. Demaine, Lilly
   Hall, Hayashi Layers, Ricardo Ruiz, Naveen Venkat, "You Can't Solve These Super Mario Bros.
   Levels: Undecidable Mario Games", arXiv:2405.10546, https://arxiv.org/abs/2405.10546, DOI:
   https://doi.org/10.1016/j.tcs.2025.115549. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10546.IntervalDisjointness
import Papers.arxiv_2405_10546.IntervalInvariant
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Soundness of `Inc[a,b]-DecNZ[c,d]-PZ` Compilation (Theorem 2.5)

This module proves `compileDecNZPZToInterval_sound`, showing that any accepting run in the
compiled `Inc[a,b]-DecNZ[c,d]-PZ` system simulates a valid `Inc-DecNZ-PZ` reachability trace.
-/

public section

namespace Papers.arxiv_2405_10546

section IntervalSoundness

/-- Soundness for `compileDecNZPZToInterval`: any accepting `Inc[a,b]-DecNZ[c,d]-PZ` run
simulates a valid `Inc-DecNZ-PZ` reachability trace. -/
theorem compileDecNZPZToInterval_sound (a b c d : ℕ)
    (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d)
    (prob : ReachProblem ℕ IncDecNZPZLoc) :
    GadgetReach (incDecNZPZInterval a b c d) (compileDecNZPZToInterval a b c d prob) →
      GadgetReach incDecNZPZ prob := by
  rintro ⟨sfin, hreach⟩
  let sys := (compileDecNZPZToInterval a b c d prob).system
  let M0I := a * c * d
  let M1I := b * c * d
  let mI := M0I + M1I
  let M0D := a * b * d
  let M1D := a * b * c
  let M := mI + (M0D + M1D)
  let st := 20 + 12 * M
  let blk := 4 + 3 * M
  let sc := a * b * c * d
  have hM0I : 0 < M0I := Nat.mul_pos (Nat.mul_pos ha hc) (by omega)
  have hM1I : 0 < M1I := Nat.mul_pos (Nat.mul_pos (by omega) hc) (by omega)
  have hM0D : 0 < M0D := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  have hM1D : 0 < M1D := Nat.mul_pos (Nat.mul_pos ha (by omega)) hc
  have hstep : ∀ c₁ c₂ : SysConfig ℕ, IvSimInv a b c d prob c₁ →
      SystemStep (incDecNZPZInterval a b c d) sys c₁ c₂ → IvSimInv a b c d prob c₂ := by
    intro c₁ c₂ hinv hst
    rcases hinv with
      ⟨s0, s, v, hr, hvec⟩ |
      ⟨s0, s, k, g, hk, hgk, hzero, hr, hvec⟩ |
      ⟨s0, s, k, pos, g, isInc, stg, loc, hk, hgk, hpos, hr, hvec, hloc⟩
    · -- Case 1: `idle`
      have hst' := hst
      generalize hloc0 : 2 * v = loc0 at hst'
      cases hst' with
      | wireFwd hm =>
        rw [← hloc0] at hm
        rcases (compileIv_mem_edges a b c d prob).1 hm with
          ⟨u0, v0, hm0, hu, hv⟩ | ⟨_, _, _, _, hm2⟩
        · have huv : u0 = v := by omega
          subst huv; rw [hv]
          exact IvSimInv.idle s0 s v0 (hr.tail (SystemStep.wireFwd hm0)) hvec
        · exact absurd rfl (ivStepEdge_ne_two_mul hm2).1
      | wireBwd hm =>
        rw [← hloc0] at hm
        rcases (compileIv_mem_edges a b c d prob).1 hm with
          ⟨u0, v0, hm0, hu, hv⟩ | ⟨_, _, _, _, hm2⟩
        · have huv : v0 = v := by omega
          subst huv; rw [hu]
          exact IvSimInv.idle s0 s u0 (hr.tail (SystemStep.wireBwd hm0)) hvec
        · exact absurd rfl (ivStepEdge_ne_two_mul hm2).2
      | gadget hidx hsq htr =>
        have hport := hloc0.symm
        rcases (compileIv_gadget_at a b c d prob).1 hidx with ⟨k, hk, g, hgk, hcase⟩
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨pos, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · cases htr with
          | inc _ _ _ _ => exact absurd hport (ivOddId_ne_two_mul st k 0 v)
          | decNZ _ _ _ _ _ => exact absurd hport (ivOddId_ne_two_mul st k 2 v)
          | pz => exact absurd hport (ivOddId_ne_two_mul st k 4 v)
        · cases htr with
          | inc _ _ _ _ => exact absurd hport (ivOddId_ne_two_mul st k 6 v)
          | decNZ _ _ _ _ _ => exact absurd hport (ivOddId_ne_two_mul st k 8 v)
          | pz =>
            have hloc_v : g.port .pzIn = v := by
              simp only [ivG1_eq] at hport; omega
            subst hloc_v
            rcases hvec with ⟨hs0, hs, hblk⟩
            rcases hblk k hk with ⟨_, _, _, g0, g1, hg0, hg1, hB⟩
            simp only [reduceCtorEq, ↓reduceIte] at hB
            have hq1 : g1 = 0 := by rw [hsq] at hg1; cases hg1; rfl
            have hsc_zero : sc * s0.getD k 0 = 0 := Nat.eq_zero_of_le_zero (hB.2.trans hq1.le)
            have hsc_pos : 0 < sc :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha (by omega)) hc) (by omega)
            have hq0_zero : s0.getD k 0 = 0 := (Nat.mul_eq_zero.1 hsc_zero).resolve_left hsc_pos.ne'
            have hs0k : s0[k]? = some 0 := by
              have hgd : s0.getD k 0 = s0[k]?.getD 0 := List.getD_eq_getElem?_getD
              rw [List.getElem?_eq_getElem (by rw [hs0]; exact hk)] at hgd ⊢
              simp only [Option.getD_some] at hgd
              exact congrArg some (hgd.symm.trans hq0_zero)
            simp only [ivG1_eq]
            have hset0 : s.set (blk * k + 1) 0 = s := by
              have hs1 : s[blk * k + 1]? = some 0 := by rw [← hq1]; exact hg1
              exact list_set_getD_eq (List.getElem?_eq_some_iff.1 hs1).1
                (by rw [List.getD_eq_getElem?_getD, hs1]; rfl)
            rw [hset0]
            exact IvSimInv.pzMid s0 s k g hk hgk hs0k hr ⟨hs0, hs, hblk⟩
        · cases htr with
          | inc _ _ _ _ => exact absurd hport (ivOddId_ne_two_mul st k 12 v)
          | decNZ _ _ _ _ _ => exact absurd hport (ivOddId_ne_two_mul st k 14 v)
          | pz =>
            have hloc_v : g.port .incIn = v := by
              simp only [ivZInc_eq] at hport; omega
            subst hloc_v
            have hset0 : s.set (blk * k + 2) 0 = s :=
              list_set_getD_eq (List.getElem?_eq_some_iff.1 hsq).1
                (by rw [List.getD_eq_getElem?_getD, hsq]; rfl)
            rw [hset0]
            simp only [ivZInc_eq]
            have hst0 : ivOddId st k 10 = ivStepIn a b c d st k 0 := rfl
            rw [hst0]
            refine IvSimInv.inStep s0 s k 0 g true .preG (ivStepIn a b c d st k 0)
              hk hgk (by simp only [↓reduceIte]; exact Nat.add_pos_left hM0I _) hr ?_ (Or.inl rfl)
            rcases hvec with ⟨hs0, hs, hblk⟩
            refine ⟨hs0, hs, ?_⟩
            intro j hj
            rcases hblk j hj with ⟨h2', h3', hDXY, g0, g1, hg0, hg1, hB⟩
            refine ⟨h2', h3', ?_, g0, g1, hg0, hg1, ?_⟩
            · intro p hp'
              rcases hDXY p hp' with ⟨hD, hX, hY⟩
              refine ⟨?_, hX, hY⟩
              by_cases hjp : k = j ∧ p = 0
              · simp [hjp]
              · simp only [Option.some.injEq, hjp, ↓reduceIte] at hD ⊢; exact hD
            · simp only [Option.some.injEq]
              split_ifs with hjk
              · subst hjk
                simp only [reduceCtorEq, ↓reduceIte] at hB
                simp only [ivBoundsOk_eq, IvStage.isPost_eq]; dsimp
                simp only [Nat.zero_mul, Nat.add_zero]
                exact hB
              · exact hB
        · cases htr with
          | inc _ _ _ _ => exact absurd hport (ivOddId_ne_two_mul st k 16 v)
          | decNZ _ _ _ _ _ => exact absurd hport (ivOddId_ne_two_mul st k 18 v)
          | pz =>
            have hloc_v : g.port .decNZIn = v := by
              simp only [ivZDec_eq] at hport; omega
            subst hloc_v
            have hset0 : s.set (blk * k + 3) 0 = s :=
              list_set_getD_eq (List.getElem?_eq_some_iff.1 hsq).1
                (by rw [List.getD_eq_getElem?_getD, hsq]; rfl)
            rw [hset0]
            simp only [ivZDec_eq]
            have hst_mI : ivOddId st k 11 = ivStepIn a b c d st k mI := by
              simp only [ivStepIn_eq, mI, M0I, M1I]
              simp only [show a * c * d + b * c * d ≠ 0 by omega, ↓reduceIte]
            rw [hst_mI]
            refine IvSimInv.inStep s0 s k mI g false .preG (ivStepIn a b c d st k mI)
              hk hgk (by simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨le_rfl, by omega⟩)
              hr ?_ (Or.inl rfl)
            rcases hvec with ⟨hs0, hs, hblk⟩
            refine ⟨hs0, hs, ?_⟩
            intro j hj
            rcases hblk j hj with ⟨h2', h3', hDXY, g0, g1, hg0, hg1, hB⟩
            refine ⟨h2', h3', ?_, g0, g1, hg0, hg1, ?_⟩
            · intro p hp'
              rcases hDXY p hp' with ⟨hD, hX, hY⟩
              refine ⟨?_, hX, hY⟩
              by_cases hjp : k = j ∧ p = mI
              · simp [hjp]
              · simp only [Option.some.injEq, hjp, ↓reduceIte] at hD ⊢; exact hD
            · simp only [Option.some.injEq]
              split_ifs with hjk
              · subst hjk
                simp only [reduceCtorEq, ↓reduceIte] at hB
                simp only [ivBoundsOk_eq, IvStage.isPost_eq]; dsimp
                simp only [show mI - (a * c * d + b * c * d) = 0 by dsimp [mI, M0I, M1I]; omega,
                  ↓reduceIte]
                exact hB
              · exact hB
        · cases htr with
          | inc _ _ _ _ => exact absurd hport ivStepIn_ne_two_mul
          | decNZ _ _ _ _ _ =>
            exact absurd hport (ivOddId_ne_two_mul st k (20 + 12 * pos + 1) v)
          | pz => exact absurd hport (ivOddId_ne_two_mul st k (20 + 12 * pos + 3) v)
        · cases htr with
          | inc _ _ _ _ =>
            exact absurd hport (ivOddId_ne_two_mul st k (20 + 12 * pos + 6) v)
          | decNZ _ _ _ _ _ =>
            exact absurd hport (ivOddId_ne_two_mul st k (20 + 12 * pos + 7) v)
          | pz => exact absurd hport (ivOddId_ne_two_mul st k (20 + 12 * pos + 5) v)
        · cases htr with
          | inc _ _ _ _ =>
            exact absurd hport (ivOddId_ne_two_mul st k (20 + 12 * pos + 9) v)
          | decNZ _ _ _ _ _ =>
            exact absurd hport (ivOddId_ne_two_mul st k (20 + 12 * pos + 10) v)
          | pz => exact absurd hport (ivOddId_ne_two_mul st k (20 + 12 * pos + 8) v)
    · -- Case 2: `pzMid`
      have hst' := hst
      generalize hloc0 : ivOddId st k 4 = loc0 at hst'
      cases hst' with
      | wireFwd hm =>
        rw [← hloc0] at hm
        rcases (compileIv_mem_edges a b c d prob).1 hm with
          ⟨u0, _, _, hu, _⟩ | ⟨_, _, _, hp2, hm2⟩
        · exact absurd hu (ivOddId_ne_two_mul st k 4 u0)
        · exact absurd rfl (iv_not_in_stepEdges_of_k4 hp2 hm2).1
      | wireBwd hm =>
        rw [← hloc0] at hm
        rcases (compileIv_mem_edges a b c d prob).1 hm with
          ⟨_, v0, _, _, hv⟩ | ⟨_, _, _, hp2, hm2⟩
        · exact absurd hv (ivOddId_ne_two_mul st k 4 v0)
        · exact absurd rfl (iv_not_in_stepEdges_of_k4 hp2 hm2).2
      | gadget hidx hsq htr =>
        have hport := hloc0.symm
        rcases (compileIv_gadget_at a b c d prob).1 hidx with ⟨k', hk', g', hgk', hcase⟩
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨pos', hp', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · cases htr with
          | inc _ _ _ _ =>
            simp only [ivG0_eq] at hport; have :=
              (ivOddId_inj (by omega) (by omega) hport).2; omega
          | decNZ _ _ _ _ _ =>
            simp only [ivG0_eq] at hport; have :=
              (ivOddId_inj (by omega) (by omega) hport).2; omega
          | pz =>
            simp only [ivG0_eq] at hport ⊢
            have hkk : k' = k := (ivOddId_inj (by omega) (by omega) hport).1
            subst hkk
            rw [hgk'] at hgk; cases hgk
            have hset0 : s.set (blk * k') 0 = s :=
              list_set_getD_eq (List.getElem?_eq_some_iff.1 hsq).1
                (by rw [List.getD_eq_getElem?_getD, hsq]; rfl)
            rw [hset0]
            have hst_p := SystemStep.gadget hgk' hzero incDecNZPZ.pz
            have hset_s0 : s0.set k' 0 = s0 :=
              list_set_getD_eq (List.getElem?_eq_some_iff.1 hzero).1
                (by rw [List.getD_eq_getElem?_getD, hzero]; rfl)
            rw [hset_s0] at hst_p
            exact IvSimInv.idle s0 s (g.port .pzOut) (hr.tail hst_p) hvec
        · cases htr <;>
          first
          | (simp only [ivG1_eq] at hport; have :=
            (ivOddId_inj (by omega) (by omega) hport).2; omega)
          | exact absurd hport (Ne.symm (ivOddId_ne_two_mul st k 4 _))
        · cases htr <;>
          first
          | (simp only [ivZInc_eq] at hport; have :=
            (ivOddId_inj (by omega) (by omega) hport).2; omega)
          | exact absurd hport (Ne.symm (ivOddId_ne_two_mul st k 4 _))
        · cases htr <;>
          first
          | (simp only [ivZDec_eq] at hport; have :=
            (ivOddId_inj (by omega) (by omega) hport).2; omega)
          | exact absurd hport (Ne.symm (ivOddId_ne_two_mul st k 4 _))
        · cases htr <;>
          first
          | (simp only [ivDGad_eq] at hport; exact absurd hport
              (ivStepIn_ne_core hp' (by omega) (by omega) (by omega) rfl))
          | (simp only [ivDGad_eq] at hport; have :=
            (ivOddId_inj (by omega) (by omega) hport).2; omega)
        · cases htr <;>
          · simp only [ivXGad_eq] at hport; have :=
            (ivOddId_inj (by omega) (by omega) hport).2; omega
        · cases htr <;>
          · simp only [ivYGad_eq] at hport; have :=
            (ivOddId_inj (by omega) (by omega) hport).2; omega
    · -- Case 3: `inStep`
      have hposM : pos < M := by
        cases isInc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hpos; exact hpos.2
        · simp only [↓reduceIte] at hpos; exact lt_trans hpos (by omega)
      cases stg with
      | preG =>
        cases hst with
        | @wireFwd _ u' v' hm =>
          rcases (compileIv_mem_edges a b c d prob).1 hm with
            ⟨u0, _, _, hu, _⟩ | ⟨k2, _, pos2, hp2, hm2⟩
          · exact absurd hu (ivStageLoc_preG_ne_two_mul hloc)
          · simp only [mkIvStepEdges_eq] at hm2
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm2
            rcases hloc with h | h | h
            · rw [h] at hm2
              rcases hm2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 (ivStepIn_ne_stepOff hposM hp2 (off := 0) (by omega) (by omega) rfl)
              · exact absurd h1 (ivStepIn_ne_stepOff hposM hp2 (off := 0) (by omega) (by omega) rfl)
              · exact absurd h1.symm (ivStepShared_two_ne_ivStepIn hposM rfl)
              · exact absurd h1 (ivStepIn_ne_stepOff hposM hp2 (off := 2) (by omega) (by omega) rfl)
              · exact absurd h1 (ivStepIn_ne_stepOff hposM hp2 (off := 2) (by omega) (by omega) rfl)
            · rw [h] at hm2
              rcases hm2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · obtain ⟨rfl, hp_eq⟩ := ivOddId_inj (by omega) (by omega) h1
                have : pos = pos2 := by omega
                subst this
                exact IvSimInv.inStep s0 s k pos g isInc .preG _ hk hgk hpos hr hvec (Or.inl rfl)
              · obtain ⟨rfl, hp_eq⟩ := ivOddId_inj (by omega) (by omega) h1
                have : pos = pos2 := by omega
                subst this
                exact IvSimInv.inStep s0 s k pos g isInc .preG _ hk hgk hpos hr hvec
                  (Or.inr (Or.inr rfl))
              · exact absurd h1.symm (ivStepShared_ne_stepOff (off := 0) hposM (by omega) rfl).2
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
            · rw [h] at hm2
              rcases hm2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
              first
              | exact absurd h1.symm (ivStepShared_ne_stepOff (off := 5) hposM (by omega) rfl).2
              | (have := (ivOddId_inj (by omega) (by omega) h1).2; omega)
        | @wireBwd _ u' v' hm =>
          rcases (compileIv_mem_edges a b c d prob).1 hm with
            ⟨_, v0, _, _, hv⟩ | ⟨k2, _, pos2, hp2, hm2⟩
          · exact absurd hv (ivStageLoc_preG_ne_two_mul hloc)
          · simp only [mkIvStepEdges_eq] at hm2
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm2
            rcases hloc with h | h | h
            · rw [h] at hm2
              rcases hm2 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
              · obtain ⟨rfl, rfl⟩ := ivOddId_ivStepIn_inj hposM hp2 h1
                exact IvSimInv.inStep s0 s k pos g isInc .preG _ hk hgk hpos hr hvec
                  (Or.inr (Or.inl rfl))
              · exact absurd h1 (ivStepIn_ne_stepOff hposM hp2 (off := 5) (by omega) (by omega) rfl)
              · exact absurd h1 (ivStepIn_ne_stepOff hposM hp2 (off := 1) (by omega) (by omega) rfl)
              · exact absurd h1 (ivStepIn_ne_stepOff hposM hp2 (off := 8) (by omega) (by omega) rfl)
              · exact absurd h1 (ivStepIn_ne_stepOff hposM hp2 (off := 3) (by omega) (by omega) rfl)
            · rw [h] at hm2
              rcases hm2 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
              first
              | exact absurd h1.symm
                  (ivStepIn_ne_stepOff hp2 hposM (off := 0) (by omega) (by omega) rfl)
              | (have := (ivOddId_inj (by omega) (by omega) h1).2; omega)
            · rw [h] at hm2
              rcases hm2 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
              · exact absurd h1.symm
                  (ivStepIn_ne_stepOff hp2 hposM (off := 5) (by omega) (by omega) rfl)
              · obtain ⟨rfl, _⟩ := ivOddId_inj (by omega) (by omega) h1
                have : pos = pos2 := by omega
                subst this
                exact IvSimInv.inStep s0 s k pos g isInc .preG _ hk hgk hpos hr hvec
                  (Or.inr (Or.inl rfl))
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
        | @gadget _ idx gd aLoc bLoc q r hidx hsq htr =>
          rcases (compileIv_gadget_at a b c d prob).1 hidx with ⟨k', hk', g', hgk', hcase⟩
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨pos', hp', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · cases htr <;> exact False.elim (by
              simp only [ivG0_eq] at hloc
              exact ivStageLoc_preG_ne_core hposM (by omega) (by omega) (by omega) hloc rfl)
          · cases htr <;> (simp only [ivG1_eq] at hloc)
            · exact False.elim
                (ivStageLoc_preG_ne_core hposM (by omega) (by omega) (by omega) hloc rfl)
            · exact False.elim
                (ivStageLoc_preG_ne_core hposM (by omega) (by omega) (by omega) hloc rfl)
            · exact False.elim (ivStageLoc_preG_ne_two_mul hloc rfl)
          · cases htr <;> (simp only [ivZInc_eq] at hloc)
            · exact False.elim
                (ivStageLoc_preG_ne_core hposM (by omega) (by omega) (by omega) hloc rfl)
            · exact False.elim
                (ivStageLoc_preG_ne_core hposM (by omega) (by omega) (by omega) hloc rfl)
            · exact False.elim (ivStageLoc_preG_ne_two_mul hloc rfl)
          · cases htr <;> (simp only [ivZDec_eq] at hloc)
            · exact False.elim
                (ivStageLoc_preG_ne_core hposM (by omega) (by omega) (by omega) hloc rfl)
            · exact False.elim
                (ivStageLoc_preG_ne_core hposM (by omega) (by omega) (by omega) hloc rfl)
            · exact False.elim (ivStageLoc_preG_ne_two_mul hloc rfl)
          · cases htr with
            | inc q i hia hib =>
              simp only [ivDGad_eq] at hloc ⊢
              rcases hloc with h | h | h
              · obtain ⟨rfl, rfl⟩ := ivOddId_ivStepIn_inj hp' hposM h
                exact IvSimInv.inStep s0 _ k' pos' g isInc .preG _ hk hgk hpos hr
                  (ivVecOk_set_D_zero prob hp' hvec (q + i)) (Or.inr (Or.inl rfl))
              · exact absurd h (ivStepIn_ne_stepOff hp' hposM (off := 0) (by omega) (by omega) rfl)
              · exact absurd h (ivStepIn_ne_stepOff hp' hposM (off := 5) (by omega) (by omega) rfl)
            | decNZ =>
              simp only [ivDGad_eq] at hloc
              exact False.elim (ivStageLoc_preG_ne_stepOff hposM hp'
                (off := 1) (by omega) (by omega) (by omega) (by omega) hloc rfl)
            | pz =>
              simp only [ivDGad_eq] at hloc
              exact False.elim (ivStageLoc_preG_ne_stepOff hposM hp'
                (off := 3) (by omega) (by omega) (by omega) (by omega) hloc rfl)
          · cases htr with
            | inc =>
              simp only [ivXGad_eq] at hloc
              exact False.elim (ivStageLoc_preG_ne_stepOff hposM hp'
                (off := 6) (by omega) (by omega) (by omega) (by omega) hloc rfl)
            | decNZ =>
              simp only [ivXGad_eq] at hloc
              exact False.elim (ivStageLoc_preG_ne_stepOff hposM hp'
                (off := 7) (by omega) (by omega) (by omega) (by omega) hloc rfl)
            | pz =>
              simp only [ivXGad_eq] at hloc ⊢
              rcases hloc with h | h | h
              · exact absurd h.symm
                  (ivStepIn_ne_stepOff hposM hp' (off := 5) (by omega) (by omega) rfl)
              · have := (ivOddId_inj (by omega) (by omega) h).2; omega
              · obtain ⟨rfl, _⟩ := ivOddId_inj (by omega) (by omega) h
                have : pos' = pos := by omega
                subst this
                have hset0 : s.set (blk * k' + (4 + 3 * pos' + 1)) 0 = s :=
                  list_set_getD_eq (List.getElem?_eq_some_iff.1 hsq).1
                    (by rw [List.getD_eq_getElem?_getD, hsq]; rfl)
                rw [hset0]
                exact IvSimInv.inStep s0 s k' pos' g isInc .atG _ hk hgk hpos hr hvec rfl
          · cases htr with
            | inc =>
              simp only [ivYGad_eq] at hloc
              exact False.elim (ivStageLoc_preG_ne_stepOff hposM hp'
                (off := 9) (by omega) (by omega) (by omega) (by omega) hloc rfl)
            | decNZ =>
              simp only [ivYGad_eq] at hloc
              exact False.elim (ivStageLoc_preG_ne_stepOff hposM hp'
                (off := 10) (by omega) (by omega) (by omega) (by omega) hloc rfl)
            | pz =>
              simp only [ivYGad_eq] at hloc
              exact False.elim (ivStageLoc_preG_ne_stepOff hposM hp'
                (off := 8) (by omega) (by omega) (by omega) (by omega) hloc rfl)
      | atG =>
        simp only [IvStageLoc_eq] at hloc
        cases hst with
        | @wireFwd _ u' v' hm =>
          exfalso
          rw [hloc] at hm
          rcases (compileIv_mem_edges a b c d prob).1 hm with
            ⟨u0, _, _, hu, _⟩ | ⟨_, _, _, hp2, hm2⟩
          · rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
                (st := st) (k := k) (pos := pos) with h1 | h1 | h1 | h1 <;>
            · rw [h1] at hu; exact absurd hu (ivOddId_ne_two_mul st k _ u0)
          · exact absurd rfl (ivStepShared_one_not_in_edges hp2 hm2).1
        | @wireBwd _ u' v' hm =>
          exfalso
          rw [hloc] at hm
          rcases (compileIv_mem_edges a b c d prob).1 hm with
            ⟨_, v0, _, _, hv⟩ | ⟨_, _, _, hp2, hm2⟩
          · rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
                (st := st) (k := k) (pos := pos) with h1 | h1 | h1 | h1 <;>
            · rw [h1] at hv; exact absurd hv (ivOddId_ne_two_mul st k _ v0)
          · exact absurd rfl (ivStepShared_one_not_in_edges hp2 hm2).2
        | @gadget _ idx gd aLoc bLoc q r hidx hsq htr =>
          have hport := hloc
          rcases (compileIv_gadget_at a b c d prob).1 hidx with ⟨k', hk', g', hgk', hcase⟩
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨pos', hp', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · cases htr with
            | inc q i hia hib =>
              simp only [ivG0_eq] at hport ⊢
              rcases hvec with ⟨hs0, hs, hblk⟩
              have hk_eq : k' = k := by
                rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
                    (st := st) (k := k) (pos := pos) with h1 | h1 | h1 | h1 <;>
                · rw [h1] at hport; exact (ivOddId_inj (by omega) (by omega) hport).1
              subst hk_eq
              rw [hgk'] at hgk; cases hgk
              have hlt : pos < M0I := by
                simp only [ivStepShared_eq] at hport
                split_ifs at hport with hlt1 hlt2 hlt3
                · exact hlt1
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
              have hinc : isInc = true := by
                cases isInc
                · simp only [Bool.false_eq_true, ↓reduceIte] at hpos; omega
                · rfl
              subst hinc
              rcases hblk k' hk with ⟨_, _, _, g0, g1, hg0, hg1, hB⟩
              simp only [↓reduceIte] at hB
              have hq_eq : q = g0 := by rw [hsq] at hg0; cases hg0; rfl
              subst hq_eq
              have hg1_d : (s[blk * k' + 1]?).getD 0 = g1 := by rw [hg1]; rfl
              simp only [ivBoundsOk_eq, IvStage.isPost_eq] at hB; dsimp at hB
              simp only [↓reduceIte, show pos ≤ a * c * d by
                dsimp [M0I] at hlt; omega] at hB
              have hB' : ivBoundsOk a b c d (s0.getD k' 0) (q + i)
                  ((s[blk * k' + 1]?).getD 0) pos true true := by
                simp only [ivBoundsOk_eq]; dsimp
                simp only [↓reduceIte,
                  show pos + 1 ≤ a * c * d by dsimp [M0I] at hlt; omega, hg1_d]
                rw [Nat.add_mul, Nat.one_mul]; exact ⟨by omega, hB.2⟩
              have hvec' := ivVecOk_step_G0 prob hk ⟨hs0, hs, hblk⟩ (q + i) hB'
              have hsh : ivOddId st k' 1 = (ivStepShared a b c d st k' pos).2 := by
                have hlt' : pos < a * c * d := hlt
                simp only [ivStepShared_eq]; simp only [hlt', ↓reduceIte]
              rw [hsh]
              exact IvSimInv.inStep s0 _ k' pos g true .postG _ hk hgk' hpos hr hvec' (Or.inl rfl)
            | decNZ q i hic hid hiq =>
              simp only [ivG0_eq] at hport ⊢
              rcases hvec with ⟨hs0, hs, hblk⟩
              have hk_eq : k' = k := by
                rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
                    (st := st) (k := k) (pos := pos) with h1 | h1 | h1 | h1 <;>
                · rw [h1] at hport; exact (ivOddId_inj (by omega) (by omega) hport).1
              subst hk_eq
              rw [hgk'] at hgk; cases hgk
              have hrng : mI ≤ pos ∧ pos < mI + M0D := by
                simp only [ivStepShared_eq] at hport
                split_ifs at hport with hlt1 hlt2 hlt3
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
                · exact ⟨by omega, hlt3⟩
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
              have hinc : isInc = false := by
                cases isInc
                · rfl
                · simp only [↓reduceIte] at hpos; omega
              subst hinc
              rcases hblk k' hk with ⟨_, _, _, g0, g1, hg0, hg1, hB⟩
              simp only [↓reduceIte] at hB
              have hq_eq : q = g0 := by rw [hsq] at hg0; cases hg0; rfl
              subst hq_eq
              have hg1_d : (s[blk * k' + 1]?).getD 0 = g1 := by rw [hg1]; rfl
              simp only [ivBoundsOk_eq, IvStage.isPost_eq] at hB; dsimp at hB
              have hq_pos : 1 ≤ s0.getD k' 0 := by
                by_cases hzero : pos - mI = 0
                · simp only [mI, M0I, M1I] at hzero
                  simp only [hzero, ↓reduceIte] at hB
                  have hsc_q : 0 < sc * s0.getD k' 0 :=
                    Nat.lt_of_lt_of_le (by omega : 0 < q) hB.1
                  exact Nat.pos_of_ne_zero fun hz => by
                    rw [hz, Nat.mul_zero] at hsc_q
                    exact Nat.lt_irrefl 0 hsc_q
                · simp only [mI, M0I, M1I] at hzero
                  simp only [hzero, ↓reduceIte,
                    show pos - (a * c * d + b * c * d) ≤ a * b * d by omega] at hB
                  exact hB.1
              have hB' : ivBoundsOk a b c d (s0.getD k' 0) (q - i)
                  ((s[blk * k' + 1]?).getD 0) pos false true := by
                simp only [ivBoundsOk_eq]; dsimp
                simp only [↓reduceIte, hg1_d,
                  show ¬ (pos + 1 - (a * c * d + b * c * d) = 0) by
                    dsimp [mI, M0I, M1I] at hrng; omega,
                  show pos + 1 - (a * c * d + b * c * d) ≤ a * b * d by
                    dsimp [mI, M0I, M1I, M0D] at hrng; omega]
                by_cases hzero : pos - mI = 0
                · simp only [mI, M0I, M1I] at hzero
                  simp only [hzero, ↓reduceIte] at hB
                  refine ⟨hq_pos, ?_, hB.2⟩
                  rw [show pos + 1 - (a * c * d + b * c * d) = 1 by omega, Nat.one_mul]; omega
                · simp only [mI, M0I, M1I] at hzero
                  simp only [hzero, ↓reduceIte,
                    show pos - (a * c * d + b * c * d) ≤ a * b * d by omega] at hB
                  refine ⟨hq_pos, ?_, hB.2.2⟩
                  rw [show pos + 1 - (a * c * d + b * c * d) =
                    (pos - (a * c * d + b * c * d)) + 1 by omega, Nat.add_mul, Nat.one_mul]; omega
              have hvec' := ivVecOk_step_G0 prob hk ⟨hs0, hs, hblk⟩ (q - i) hB'
              have hsh : ivOddId st k' 3 = (ivStepShared a b c d st k' pos).2 := by
                simp only [ivStepShared_eq]; split_ifs <;> [omega; omega; rfl; omega]
              rw [hsh]
              exact IvSimInv.inStep s0 _ k' pos g false .postG _ hk hgk' hpos hr hvec' (Or.inl rfl)
            | pz =>
              exfalso; simp only [ivG0_eq] at hport
              rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
                  (st := st) (k := k) (pos := pos) with h1 | h1 | h1 | h1 <;>
              · rw [h1] at hport; have := (ivOddId_inj (by omega) (by omega) hport).2; omega
          · cases htr with
            | inc q i hia hib =>
              simp only [ivG1_eq] at hport ⊢
              rcases hvec with ⟨hs0, hs, hblk⟩
              have hk_eq : k' = k := by
                rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
                    (st := st) (k := k) (pos := pos) with h1 | h1 | h1 | h1 <;>
                · rw [h1] at hport; exact (ivOddId_inj (by omega) (by omega) hport).1
              subst hk_eq
              rw [hgk'] at hgk; cases hgk
              have hrng : M0I ≤ pos ∧ pos < mI := by
                simp only [ivStepShared_eq] at hport
                split_ifs at hport with hlt1 hlt2 hlt3
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
                · exact ⟨by omega, hlt2⟩
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
              have hinc : isInc = true := by
                cases isInc
                · simp only [Bool.false_eq_true, ↓reduceIte] at hpos; omega
                · rfl
              subst hinc
              rcases hblk k' hk with ⟨_, _, _, g0, g1, hg0, hg1, hB⟩
              simp only [↓reduceIte] at hB
              have hq_eq : q = g1 := by rw [hsq] at hg1; cases hg1; rfl
              subst hq_eq
              have hg0_d : (s[blk * k']?).getD 0 = g0 := by rw [hg0]; rfl
              simp only [ivBoundsOk_eq, IvStage.isPost_eq] at hB; dsimp at hB
              have hB' : ivBoundsOk a b c d (s0.getD k' 0)
                  ((s[blk * k']?).getD 0) (q + i) pos true true := by
                simp only [ivBoundsOk_eq]; dsimp
                simp only [↓reduceIte,
                  show ¬ (pos + 1 ≤ a * c * d) by dsimp [M0I] at hrng; omega, hg0_d]
                by_cases hM0 : pos ≤ a * c * d
                · simp only [hM0, ↓reduceIte] at hB
                  have hp_eq : pos = a * c * d := by dsimp [M0I] at hrng; omega
                  rw [hp_eq] at hB ⊢
                  have hsc_id : sc * s0.getD k' 0 + a * c * d * b = sc * (s0.getD k' 0 + 1) := by
                    simp [sc]; ring
                  rw [← hsc_id, show a * c * d + 1 - a * c * d = 1 by omega, Nat.one_mul]
                  exact ⟨hB.1, by omega⟩
                · simp only [hM0, ↓reduceIte] at hB
                  rw [show pos + 1 - a * c * d = (pos - a * c * d) + 1 by
                    dsimp [M0I] at hrng; omega, Nat.add_mul, Nat.one_mul]
                  exact ⟨hB.1, by omega⟩
              have hvec' := ivVecOk_step_G1 prob hk ⟨hs0, hs, hblk⟩ (q + i) hB'
              have hsh : ivOddId st k' 7 = (ivStepShared a b c d st k' pos).2 := by
                simp only [ivStepShared_eq]; split_ifs <;> [omega; rfl; omega; omega]
              rw [hsh]
              exact IvSimInv.inStep s0 _ k' pos g true .postG _ hk hgk' hpos hr hvec' (Or.inl rfl)
            | decNZ q i hic hid hiq =>
              simp only [ivG1_eq] at hport ⊢
              rcases hvec with ⟨hs0, hs, hblk⟩
              have hk_eq : k' = k := by
                rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
                    (st := st) (k := k) (pos := pos) with h1 | h1 | h1 | h1 <;>
                · rw [h1] at hport; exact (ivOddId_inj (by omega) (by omega) hport).1
              subst hk_eq
              rw [hgk'] at hgk; cases hgk
              have hrng : mI + M0D ≤ pos ∧ pos < M := by
                simp only [ivStepShared_eq] at hport
                split_ifs at hport with hlt1 hlt2 hlt3
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
                · have := (ivOddId_inj (by omega) (by omega) hport).2; omega
                · exact ⟨by omega, hposM⟩
              have hinc : isInc = false := by
                cases isInc
                · rfl
                · simp only [↓reduceIte] at hpos; omega
              subst hinc
              rcases hblk k' hk with ⟨_, _, _, g0, g1, hg0, hg1, hB⟩
              simp only [↓reduceIte] at hB
              have hq_eq : q = g1 := by rw [hsq] at hg1; cases hg1; rfl
              subst hq_eq
              have hg0_d : (s[blk * k']?).getD 0 = g0 := by rw [hg0]; rfl
              simp only [ivBoundsOk_eq, IvStage.isPost_eq] at hB; dsimp at hB
              simp only [↓reduceIte,
                show ¬ (pos - (a * c * d + b * c * d) = 0) by
                  dsimp [mI, M0I, M1I, M0D] at hrng; omega] at hB
              have hB' : ivBoundsOk a b c d (s0.getD k' 0)
                  ((s[blk * k']?).getD 0) (q - i) pos false true := by
                simp only [ivBoundsOk_eq]; dsimp
                simp only [↓reduceIte, hg0_d,
                  show ¬ (pos + 1 - (a * c * d + b * c * d) = 0) by
                    dsimp [mI, M0I, M1I, M0D] at hrng; omega,
                  show ¬ (pos + 1 - (a * c * d + b * c * d) ≤ a * b * d) by
                    dsimp [mI, M0I, M1I, M0D] at hrng; omega]
                by_cases hM0 : pos - (a * c * d + b * c * d) ≤ a * b * d
                · simp only [hM0, ↓reduceIte] at hB
                  have hp_eq : pos - (a * c * d + b * c * d) = a * b * d := by
                    dsimp [mI, M0I, M1I, M0D] at hrng; omega
                  rw [hp_eq] at hB
                  have hsc_id : sc * (s0.getD k' 0 - 1) = sc * s0.getD k' 0 - M0D * c := by
                    have hq1 := hB.1
                    have hmc : sc = M0D * c := by simp [sc, M0D]; ring
                    have hqeq : s0.getD k' 0 = (s0.getD k' 0 - 1) + 1 := by omega
                    rw [hmc]
                    calc M0D * c * (s0.getD k' 0 - 1)
                        = M0D * c * (s0.getD k' 0 - 1) + M0D * c - M0D * c :=
                          (Nat.add_sub_cancel _ _).symm
                      _ = M0D * c * ((s0.getD k' 0 - 1) + 1) - M0D * c := by
                          rw [Nat.mul_add, Nat.mul_one]
                      _ = M0D * c * s0.getD k' 0 - M0D * c := by rw [← hqeq]
                  refine ⟨hB.1, ?_, ?_⟩
                  · rw [hsc_id]; dsimp [M0D]; exact hB.2.1
                  · rw [show pos + 1 - (a * c * d + b * c * d) - a * b * d = 1 by omega,
                      Nat.one_mul]
                    omega
                · simp only [hM0, ↓reduceIte] at hB
                  refine ⟨hB.1, hB.2.1, ?_⟩
                  rw [show pos + 1 - (a * c * d + b * c * d) - a * b * d =
                    (pos - (a * c * d + b * c * d) - a * b * d) + 1 by omega,
                    Nat.add_mul, Nat.one_mul]; omega
              have hvec' := ivVecOk_step_G1 prob hk ⟨hs0, hs, hblk⟩ (q - i) hB'
              have hsh : ivOddId st k' 9 = (ivStepShared a b c d st k' pos).2 := by
                simp only [ivStepShared_eq]; split_ifs <;> [omega; omega; omega; rfl]
              rw [hsh]
              exact IvSimInv.inStep s0 _ k' pos g false .postG _ hk hgk' hpos hr hvec' (Or.inl rfl)
            | pz =>
              exfalso; simp only [ivG1_eq] at hport
              rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
                  (st := st) (k := k) (pos := pos) with h1 | h1 | h1 | h1 <;>
              · rw [h1] at hport; exact absurd hport.symm (ivOddId_ne_two_mul st k _ _)
          · exfalso; simp only [ivZInc_eq] at hport; cases htr with
            | inc => exact absurd hport.symm (ivStepShared_ne_core (by omega) rfl).1
            | decNZ => exact absurd hport.symm (ivStepShared_ne_core (by omega) rfl).1
            | pz =>
              rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
                  (st := st) (k := k) (pos := pos) with h1 | h1 | h1 | h1 <;>
              · rw [h1] at hport; exact absurd hport.symm (ivOddId_ne_two_mul st k _ _)
          · exfalso; simp only [ivZDec_eq] at hport; cases htr with
            | inc => exact absurd hport.symm (ivStepShared_ne_core (by omega) rfl).1
            | decNZ => exact absurd hport.symm (ivStepShared_ne_core (by omega) rfl).1
            | pz =>
              rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
                  (st := st) (k := k) (pos := pos) with h1 | h1 | h1 | h1 <;>
              · rw [h1] at hport; exact absurd hport.symm (ivOddId_ne_two_mul st k _ _)
          · exfalso; simp only [ivDGad_eq] at hport; cases htr with
            | inc => exact absurd hport.symm (ivStepShared_one_ne_ivStepIn hp' rfl)
            | decNZ =>
              exact absurd hport.symm (ivStepShared_ne_stepOff (off := 1) hp' (by omega) rfl).1
            | pz =>
              exact absurd hport.symm (ivStepShared_ne_stepOff (off := 3) hp' (by omega) rfl).1
          · exfalso; simp only [ivXGad_eq] at hport; cases htr with
            | inc =>
              exact absurd hport.symm (ivStepShared_ne_stepOff (off := 6) hp' (by omega) rfl).1
            | decNZ =>
              exact absurd hport.symm (ivStepShared_ne_stepOff (off := 7) hp' (by omega) rfl).1
            | pz =>
              exact absurd hport.symm (ivStepShared_ne_stepOff (off := 5) hp' (by omega) rfl).1
          · exfalso; simp only [ivYGad_eq] at hport; cases htr with
            | inc =>
              exact absurd hport.symm (ivStepShared_ne_stepOff (off := 9) hp' (by omega) rfl).1
            | decNZ =>
              exact absurd hport.symm (ivStepShared_ne_stepOff (off := 10) hp' (by omega) rfl).1
            | pz =>
              exact absurd hport.symm (ivStepShared_ne_stepOff (off := 8) hp' (by omega) rfl).1
      | postG =>
        cases hst with
        | @wireFwd _ u' v' hm =>
          rcases (compileIv_mem_edges a b c d prob).1 hm with
            ⟨u0, _, _, hu, _⟩ | ⟨k2, _, pos2, hp2, hm2⟩
          · exact absurd hu (ivStageLoc_postG_ne_two_mul hloc)
          · simp only [mkIvStepEdges_eq] at hm2
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm2
            rcases hloc with h | h | h | h | ⟨pos', hp', hsh, h⟩
            · rw [h] at hm2
              rcases hm2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 (ivStepShared_ne_stepOff (off := 0) hp2 (by omega) rfl).2
              · exact absurd h1 (ivStepShared_ne_stepOff (off := 0) hp2 (by omega) rfl).2
              · have hk_eq : k2 = k := by
                  rcases ivStepShared_two_lt (a := a) (b := b) (c := c) (d := d)
                      (st := st) (k := k) (pos := pos) with h2 | h2 | h2 | h2 <;>
                  rcases ivStepShared_two_lt (a := a) (b := b) (c := c) (d := d)
                      (st := st) (k := k2) (pos := pos2) with h3 | h3 | h3 | h3 <;>
                  · rw [h2, h3] at h1; exact (ivOddId_inj (by omega) (by omega) h1).1.symm
                subst hk_eq
                exact IvSimInv.inStep s0 s k2 pos g isInc .postG _ hk hgk hpos hr hvec
                  (Or.inr (Or.inr (Or.inr (Or.inr ⟨pos2, hp2, h1.symm, rfl⟩))))
              · exact absurd h1 (ivStepShared_ne_stepOff (off := 2) hp2 (by omega) rfl).2
              · exact absurd h1 (ivStepShared_ne_stepOff (off := 2) hp2 (by omega) rfl).2
            · rw [h] at hm2
              rcases hm2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · exact absurd h1.symm (ivStepShared_ne_stepOff (off := 2) hposM (by omega) rfl).2
              · obtain ⟨rfl, _⟩ := ivOddId_inj (by omega) (by omega) h1
                have : pos = pos2 := by omega
                subst this
                exact IvSimInv.inStep s0 s k pos g isInc .postG _ hk hgk hpos hr hvec
                  (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · obtain ⟨rfl, _⟩ := ivOddId_inj (by omega) (by omega) h1
                have : pos = pos2 := by omega
                subst this
                exact IvSimInv.inStep s0 s k pos g isInc .postG _ hk hgk hpos hr hvec
                  (Or.inr (Or.inr (Or.inl rfl)))
            · rw [h] at hm2
              rcases hm2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> first
              | exact absurd h1.symm (ivStepShared_ne_stepOff (off := 3) hposM (by omega) rfl).2
              | (have := (ivOddId_inj (by omega) (by omega) h1).2; omega)
            · rw [h] at hm2
              rcases hm2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> first
              | exact absurd h1.symm (ivStepShared_ne_stepOff (off := 8) hposM (by omega) rfl).2
              | (have := (ivOddId_inj (by omega) (by omega) h1).2; omega)
            · rw [h] at hm2
              rcases hm2 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> first
              | exact absurd h1.symm (ivStepShared_ne_stepOff (off := 1) hp' (by omega) rfl).2
              | (have := (ivOddId_inj (by omega) (by omega) h1).2; omega)
        | @wireBwd _ u' v' hm =>
          rcases (compileIv_mem_edges a b c d prob).1 hm with
            ⟨_, v0, _, _, hv⟩ | ⟨k2, _, pos2, hp2, hm2⟩
          · exact absurd hv (ivStageLoc_postG_ne_two_mul hloc)
          · simp only [mkIvStepEdges_eq] at hm2
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm2
            rcases hloc with h | h | h | h | ⟨pos', hp', hsh, h⟩
            · rw [h] at hm2
              rcases hm2 with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
              · exact absurd h1 (ivStepShared_two_ne_ivStepIn hp2 rfl)
              · exact absurd h1 (ivStepShared_ne_stepOff (off := 5) hp2 (by omega) rfl).2
              · exact absurd h1 (ivStepShared_ne_stepOff (off := 1) hp2 (by omega) rfl).2
              · exact absurd h1 (ivStepShared_ne_stepOff (off := 8) hp2 (by omega) rfl).2
              · exact absurd h1 (ivStepShared_ne_stepOff (off := 3) hp2 (by omega) rfl).2
            · rw [h] at hm2
              rcases hm2 with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ <;> first
              | exact absurd h1.symm
                  (ivStepIn_ne_stepOff hp2 hposM (off := 2) (by omega) (by omega) rfl)
              | (have := (ivOddId_inj (by omega) (by omega) h1).2; omega)
            · rw [h] at hm2
              rcases hm2 with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨rfl, h1⟩
              · exact absurd h1.symm
                  (ivStepIn_ne_stepOff hp2 hposM (off := 3) (by omega) (by omega) rfl)
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · obtain ⟨rfl, _⟩ := ivOddId_inj (by omega) (by omega) h1
                have : pos = pos2 := by omega
                subst this
                exact IvSimInv.inStep s0 s k pos g isInc .postG _ hk hgk hpos hr hvec
                  (Or.inr (Or.inl rfl))
            · rw [h] at hm2
              rcases hm2 with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨rfl, h1⟩ | ⟨_, h1⟩
              · exact absurd h1.symm
                  (ivStepIn_ne_stepOff hp2 hposM (off := 8) (by omega) (by omega) rfl)
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · obtain ⟨rfl, _⟩ := ivOddId_inj (by omega) (by omega) h1
                have : pos = pos2 := by omega
                subst this
                exact IvSimInv.inStep s0 s k pos g isInc .postG _ hk hgk hpos hr hvec
                  (Or.inr (Or.inl rfl))
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
            · rw [h] at hm2
              rcases hm2 with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨rfl, h1⟩ | ⟨_, h1⟩ | ⟨_, h1⟩
              · exact absurd h1.symm
                  (ivStepIn_ne_stepOff hp2 hp' (off := 1) (by omega) (by omega) rfl)
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · obtain ⟨rfl, _⟩ := ivOddId_inj (by omega) (by omega) h1
                have : pos' = pos2 := by omega
                subst this
                rw [hsh]
                exact IvSimInv.inStep s0 s k pos g isInc .postG _ hk hgk hpos hr hvec (Or.inl rfl)
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h1).2; omega
        | @gadget _ idx gd aLoc bLoc q r hidx hsq htr =>
          rcases (compileIv_gadget_at a b c d prob).1 hidx with ⟨k', hk', g', hgk', hcase⟩
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨pos', hp', ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · cases htr <;> simp only [ivG0_eq] at hloc <;>
              exact False.elim (ivStageLoc_postG_ne_core hposM
                (by omega) (by omega) (by omega) (by omega) (by omega) hloc rfl)
          · cases htr <;> (simp only [ivG1_eq] at hloc)
            · exact False.elim (ivStageLoc_postG_ne_core hposM (by omega) (by omega) (by omega)
                (by omega) (by omega) hloc rfl)
            · exact False.elim (ivStageLoc_postG_ne_core hposM (by omega) (by omega) (by omega)
                (by omega) (by omega) hloc rfl)
            · exact False.elim (ivStageLoc_postG_ne_two_mul hloc rfl)
          · cases htr <;> (simp only [ivZInc_eq] at hloc)
            · exact False.elim (ivStageLoc_postG_ne_core hposM (by omega) (by omega) (by omega)
                (by omega) (by omega) hloc rfl)
            · exact False.elim (ivStageLoc_postG_ne_core hposM (by omega) (by omega) (by omega)
                (by omega) (by omega) hloc rfl)
            · exact False.elim (ivStageLoc_postG_ne_two_mul hloc rfl)
          · cases htr <;> (simp only [ivZDec_eq] at hloc)
            · exact False.elim (ivStageLoc_postG_ne_core hposM (by omega) (by omega) (by omega)
                (by omega) (by omega) hloc rfl)
            · exact False.elim (ivStageLoc_postG_ne_core hposM (by omega) (by omega) (by omega)
                (by omega) (by omega) hloc rfl)
            · exact False.elim (ivStageLoc_postG_ne_two_mul hloc rfl)
          · cases htr with
            | inc =>
              simp only [ivDGad_eq] at hloc
              exact False.elim (ivStageLoc_postG_ne_stepIn hposM hp' hloc rfl)
            | decNZ q i hic hid hiq =>
              simp only [ivDGad_eq] at hloc ⊢
              rcases hloc with h | h | h | h | ⟨p', hp'', _, h⟩
              · exact absurd h.symm (ivStepShared_ne_stepOff (off := 1) hp' (by omega) rfl).2
              · have := (ivOddId_inj (by omega) (by omega) h).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h).2; omega
              · obtain ⟨rfl, hp_eq⟩ := ivOddId_inj (by omega) (by omega) h
                have : pos' = p' := by omega
                subst this
                have hp_eq2 : pos' = pos := by
                  by_contra hne
                  have hD_zero := ((hvec.2.2 k' hk).2.2.1 pos' hp').1
                  simp only [hne, and_false, ↓reduceIte] at hD_zero
                  rw [hD_zero] at hsq; cases hsq; omega
                subst hp_eq2
                exact IvSimInv.inStep s0 _ k' pos' g isInc .postG _ hk hgk hpos hr
                  (ivVecOk_set_D_zero prob hp' hvec (q - i)) (Or.inr (Or.inl rfl))
            | pz =>
              simp only [ivDGad_eq] at hloc ⊢
              rcases hloc with h | h | h | h | ⟨p', hp'', _, h⟩
              · exact absurd h.symm (ivStepShared_ne_stepOff (off := 3) hp' (by omega) rfl).2
              · have := (ivOddId_inj (by omega) (by omega) h).2; omega
              · obtain ⟨rfl, hp_eq⟩ := ivOddId_inj (by omega) (by omega) h
                have : pos' = pos := by omega
                subst this
                rcases Option.some.inj (hgk.symm.trans hgk') with rfl
                have hset0 : s.set (blk * k' + (4 + 3 * pos')) 0 = s :=
                  list_set_getD_eq (List.getElem?_eq_some_iff.1 hsq).1
                    (by rw [List.getD_eq_getElem?_getD, hsq]; rfl)
                rw [hset0]
                simp only [ivStepOut_eq]
                cases isInc
                · simp only [Bool.false_eq_true, ↓reduceIte] at hpos
                  split_ifs with h1 h2 <;> try omega
                  · have hD0 : s[blk * k' + (4 + 3 * (M - 1))]? = some 0 := by
                      rw [show M - 1 = pos' by dsimp [M, mI, M0I, M1I, M0D, M1D] at h2 ⊢; omega]
                      exact hsq
                    obtain ⟨hq_pos, hvec_exit⟩ := ivVecOk_exit_decNZ ha hab hc hcd prob hk hD0
                      (by rw [show M - 1 = pos' by dsimp [M, mI, M0I, M1I, M0D, M1D] at h2 ⊢; omega]
                          exact hvec)
                    obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s0.getD k' 0 ≠ 0)
                    have hs0k : s0[k']? = some (r0 + 1) := by
                      have hgd : s0.getD k' 0 = s0[k']?.getD 0 := List.getD_eq_getElem?_getD
                      rw [List.getElem?_eq_getElem (by rw [hvec.1]; exact hk)] at hgd ⊢
                      simp only [Option.getD_some] at hgd
                      exact congrArg some (hgd.symm.trans hr0)
                    have hst_p := SystemStep.gadget hgk hs0k (incDecNZPZ.decNZ r0)
                    rw [show r0 = s0.getD k' 0 - 1 by omega] at hst_p
                    simp only [Bool.false_eq_true, ↓reduceIte] at hr
                    exact IvSimInv.idle (s0.set k' (s0.getD k' 0 - 1)) s (g.port .decNZOut)
                      (hr.tail hst_p) hvec_exit
                  · have hpos_next : mI ≤ pos' + 1 ∧ pos' + 1 < M := by
                      dsimp [M, mI, M0I, M1I, M0D, M1D] at h1 h2 ⊢; omega
                    have hloc_next : ivOddId st k' (20 + 12 * pos' + 4) =
                        ivStepIn a b c d st k' (pos' + 1) := by
                      simp only [ivStepIn_eq, h1, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                        ↓reduceIte, Nat.add_sub_cancel]
                    rw [hloc_next]
                    exact IvSimInv.inStep s0 s k' (pos' + 1) g false .preG _ hk hgk
                      hpos_next hr (ivVecOk_advance_pos prob hsq hvec) (Or.inl rfl)
                · simp only [↓reduceIte] at hpos
                  split_ifs with hmI h2 <;> try omega
                  · have hD0 : s[blk * k' + (4 + 3 * (mI - 1))]? = some 0 := by
                      rw [show mI - 1 = pos' by dsimp [mI, M0I, M1I] at hmI ⊢; omega]; exact hsq
                    have hvec_exit := ivVecOk_exit_inc ha hab hc hcd prob hk hD0
                      (by rw [show mI - 1 = pos' by dsimp [mI, M0I, M1I] at hmI ⊢; omega]
                          exact hvec)
                    have hs0k : s0[k']? = some (s0.getD k' 0) := by
                      have hgd : s0.getD k' 0 = s0[k']?.getD 0 := List.getD_eq_getElem?_getD
                      rw [List.getElem?_eq_getElem (by rw [hvec.1]; exact hk)] at hgd ⊢
                      simp only [Option.getD_some] at hgd; exact congrArg some hgd.symm
                    have hst_p := SystemStep.gadget hgk hs0k (incDecNZPZ.inc (s0.getD k' 0))
                    simp only [↓reduceIte] at hr
                    exact IvSimInv.idle (s0.set k' (s0.getD k' 0 + 1)) s (g.port .incOut)
                      (hr.tail hst_p) hvec_exit
                  · have hpos_next : pos' + 1 < mI := by dsimp [mI, M0I, M1I] at hmI ⊢; omega
                    have hloc_next : ivOddId st k' (20 + 12 * pos' + 4) =
                        ivStepIn a b c d st k' (pos' + 1) := by
                      simp only [ivStepIn_eq, hmI, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                        ↓reduceIte, Nat.add_sub_cancel]
                    rw [hloc_next]
                    exact IvSimInv.inStep s0 s k' (pos' + 1) g true .preG _ hk hgk
                      hpos_next hr (ivVecOk_advance_pos prob hsq hvec) (Or.inl rfl)
              · have := (ivOddId_inj (by omega) (by omega) h).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h).2; omega
          · cases htr with
            | inc =>
              simp only [ivXGad_eq] at hloc
              exact False.elim (ivStageLoc_postG_ne_stepOff hposM hp'
                (off := 6) (by omega) (by omega) (by omega) (by omega) (by omega) hloc rfl)
            | decNZ =>
              simp only [ivXGad_eq] at hloc
              exact False.elim (ivStageLoc_postG_ne_stepOff hposM hp'
                (off := 7) (by omega) (by omega) (by omega) (by omega) (by omega) hloc rfl)
            | pz =>
              simp only [ivXGad_eq] at hloc
              exact False.elim (ivStageLoc_postG_ne_stepOff hposM hp'
                (off := 5) (by omega) (by omega) (by omega) (by omega) (by omega) hloc rfl)
          · cases htr with
            | inc =>
              simp only [ivYGad_eq] at hloc
              exact False.elim (ivStageLoc_postG_ne_stepOff hposM hp'
                (off := 9) (by omega) (by omega) (by omega) (by omega) (by omega) hloc rfl)
            | decNZ =>
              simp only [ivYGad_eq] at hloc
              exact False.elim (ivStageLoc_postG_ne_stepOff hposM hp'
                (off := 10) (by omega) (by omega) (by omega) (by omega) (by omega) hloc rfl)
            | pz =>
              simp only [ivYGad_eq] at hloc ⊢
              rcases hloc with h | h | h | h | ⟨_, _, _, h⟩
              · exact absurd h.symm (ivStepShared_ne_stepOff (off := 8) hp' (by omega) rfl).2
              · have := (ivOddId_inj (by omega) (by omega) h).2; omega
              · have := (ivOddId_inj (by omega) (by omega) h).2; omega
              · obtain ⟨rfl, hp_eq⟩ := ivOddId_inj (by omega) (by omega) h
                have : pos' = pos := by omega
                subst this
                have hset0 : s.set (blk * k' + (4 + 3 * pos' + 2)) 0 = s :=
                  list_set_getD_eq (List.getElem?_eq_some_iff.1 hsq).1
                    (by rw [List.getD_eq_getElem?_getD, hsq]; rfl)
                rw [hset0]
                exact IvSimInv.inStep s0 s k' pos' g isInc .postG _ hk hgk hpos hr hvec
                  (Or.inr (Or.inr (Or.inr (Or.inr ⟨pos', hp', rfl, rfl⟩))))
              · have := (ivOddId_inj (by omega) (by omega) h).2; omega
  have hrec : ∀ cfg,
      SysReaches (incDecNZPZInterval a b c d) sys (sys.initConfig (2 * prob.start)) cfg →
      IvSimInv a b c d prob cfg := by
    intro cfg hrc
    induction hrc with
    | refl => exact ivSimInv_init a b c d prob
    | tail _ hst ih => exact hstep _ _ ih hst
  have hfin := hrec ⟨sfin, 2 * prob.goal⟩ hreach
  generalize hloc_eq : 2 * prob.goal = locGoal at hfin
  rcases hfin with
    ⟨s0, s, v, hr, hvec⟩ |
    ⟨s0, s, k, g, hk, hgk, hzero, hr, hvec⟩ |
    ⟨s0, s, k, pos, g, isInc, stg, loc, hk, hgk, hpos, hr, hvec, hloc⟩
  · have hv : v = prob.goal := by omega
    subst hv
    exact ⟨s0, hr⟩
  · exact absurd hloc_eq.symm (ivOddId_ne_two_mul st k 4 prob.goal)
  · exfalso
    rw [← hloc_eq] at hloc
    cases stg with
    | preG => exact ivStageLoc_preG_ne_two_mul hloc rfl
    | atG =>
      simp only [IvStageLoc_eq] at hloc
      rcases ivStepShared_one_lt (a := a) (b := b) (c := c) (d := d)
          (st := st) (k := k) (pos := pos) with h1 | h1 | h1 | h1 <;>
      · rw [h1] at hloc; exact absurd hloc.symm (ivOddId_ne_two_mul st k _ prob.goal)
    | postG => exact ivStageLoc_postG_ne_two_mul hloc rfl

end IntervalSoundness

end Papers.arxiv_2405_10546

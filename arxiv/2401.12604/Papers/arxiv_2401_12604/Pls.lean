module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12604.SodBasic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gluability of `Sink-of-DAG` (`lem:glueable`)

This module proves Lemma `lem:glueable` (`main.tex:1545`) from Section 6.1 of
*On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604): `SoD` is
`(poly(log n), poly(log n))`-gluable.

## Main results

* `isGluable_sodRel`, `isPolyLogGluable_sodFamily`: **Lemma `lem:glueable`** (`main.tex:1545`).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.BitString

private theorem sod_adversary {N : ℕ} (hN : 0 < N) (dHard : ℕ) :
    ∀ (rowBound : ℕ) (P : SodState N),
      P.Valid hN rowBound →
      rowBound + dHard < N →
      P.touched.card + 2 * dHard + 1 < N →
      ∀ (T : DecisionTree (Fin ((N * N) * (1 + bitWidth N))) (Fin N × Fin N)),
        T.depth ≤ dHard →
        ∃ (act : Fin N × Fin N → Bool) (suc : Fin N × Fin N → Fin N),
          (∀ u b, P.active u = some b → act u = b) ∧
          (∀ u c, P.succ u = some c → suc u = c) ∧
          ¬ sodRel N hN (sodEncodeGrid act suc) (T.eval (sodEncodeGrid act suc)) := by
  classical
  -- Helper: pick an untouched column on row `r` whenever `|P.touched| < N`!
  have hfreshCol : ∀ (P : SodState N) (r : Fin N), P.touched.card < N →
      ∃ c : Fin N, (r, c) ∉ P.touched := by
    intro P r hlt
    let rowCols := Finset.univ.filter fun c : Fin N => (r, c) ∈ P.touched
    have hinj : Function.Injective (fun c : Fin N => (r, c)) := fun _ _ h => (Prod.mk.inj h).2
    have hcard : rowCols.card ≤ P.touched.card := by
      have hsub : rowCols.image (fun c => (r, c)) ⊆ P.touched := by
        intro p hp; obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp hc).2
      rw [← Finset.card_image_of_injective rowCols hinj]
      exact Finset.card_le_card hsub
    have hlt' : rowCols.card < (Finset.univ : Finset (Fin N)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt'
    exact ⟨c, fun h => hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  induction dHard with
  | zero =>
    intro rowBound P hP hrow hcard T hTd
    have hT0 : T.depth = 0 := Nat.eq_zero_of_le_zero hTd
    cases T with
    | leaf o =>
      -- Construct total `(act, suc)` extending `P` where `o` is NOT a `SoD_N` solution!
      by_cases ho0 : o = (⟨0, hN⟩, ⟨0, hN⟩)
      · subst ho0
        have h1lt : 1 < N := by omega
        cases hs0 : P.succ (⟨0, hN⟩, ⟨0, hN⟩) with
        | some c =>
          have ha0 : P.active (⟨0, hN⟩, ⟨0, hN⟩) = some true := by
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hP.2.1 _ (by rw [hs0]; rfl))
            cases b with | true => exact hb | false => exact False.elim (hP.1 hb)
          have ha1 : P.active (⟨1, h1lt⟩, c) = some true := hP.2.2.2 _ c ha0 hs0 h1lt
          let act : Fin N × Fin N → Bool := fun u => (P.active u).getD false
          let suc : Fin N × Fin N → Fin N := fun u => (P.succ u).getD ⟨0, hN⟩
          refine ⟨act, suc, fun u b hub => by simp [act, hub], fun u c' huc => by simp [suc, huc],
            fun hrel => ?_⟩
          rw [DecisionTree.eval_leaf] at hrel
          rcases hrel with ⟨_, h0f⟩ | ⟨hrow0, _⟩ | ⟨hlt, _, hnextf⟩
          · rw [decodeSodActive_encodeGrid] at h0f; simp [act, ha0] at h0f
          · dsimp at hrow0; omega
          · rw [decodeSodActive_encodeGrid, decodeSodSucc_encodeGrid] at hnextf
            simp [act, suc, hs0, ha1] at hnextf
        | none =>
          obtain ⟨c, hc⟩ := hfreshCol P ⟨1, h1lt⟩ (by omega)
          have hc_a : P.active (⟨1, h1lt⟩, c) = none := by
            cases h : P.active (⟨1, h1lt⟩, c) with
            | none => rfl
            | some b => exact False.elim (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Or.inl (by simp [h])⟩))
          let act : Fin N × Fin N → Bool := fun u =>
            if u = (⟨0, hN⟩, ⟨0, hN⟩) then true
            else if u = (⟨1, h1lt⟩, c) then true
            else (P.active u).getD false
          let suc : Fin N × Fin N → Fin N := fun u =>
            if u = (⟨0, hN⟩, ⟨0, hN⟩) then c else (P.succ u).getD ⟨0, hN⟩
          refine ⟨act, suc, fun u b hub => ?_, fun u c' huc => ?_, fun hrel => ?_⟩
          · dsimp only [act]
            by_cases hu0 : u = (⟨0, hN⟩, ⟨0, hN⟩)
            · subst hu0; simp only [↓reduceIte]
              cases b with | true => rfl | false => exact False.elim (hP.1 hub)
            · simp only [hu0, ↓reduceIte]
              by_cases hu1 : u = (⟨1, h1lt⟩, c)
              · subst hu1; rw [hc_a] at hub; cases hub
              · simp [hu1, hub]
          · dsimp only [suc]
            by_cases hu0 : u = (⟨0, hN⟩, ⟨0, hN⟩)
            · subst hu0; rw [hs0] at huc; cases huc
            · simp [hu0, huc]
          · rw [DecisionTree.eval_leaf] at hrel
            rcases hrel with ⟨_, h0f⟩ | ⟨hrow0, _⟩ | ⟨hlt, _, hnextf⟩
            · rw [decodeSodActive_encodeGrid] at h0f; simp [act] at h0f
            · dsimp at hrow0; omega
            · rw [decodeSodActive_encodeGrid, decodeSodSucc_encodeGrid] at hnextf
              have hne : ((⟨1, h1lt⟩, c) : Fin N × Fin N) ≠ (⟨0, hN⟩, ⟨0, hN⟩) := by
                intro h; have := congrArg (fun p : Fin N × Fin N => p.1.val) h; simp at this
              simp [act, suc, hne] at hnextf
      · -- `o ≠ (0, 0)`!
        by_cases hao : P.active o = some true
        · have ho_lt : o.1.val + 1 < N := by have := hP.2.2.1 o hao; omega
          cases hso : P.succ o with
          | some c =>
            have ha1 : P.active (⟨o.1.val + 1, ho_lt⟩, c) = some true :=
              hP.2.2.2 o c hao hso ho_lt
            let act : Fin N × Fin N → Bool := fun u => (P.active u).getD false
            let suc : Fin N × Fin N → Fin N := fun u => (P.succ u).getD ⟨0, hN⟩
            refine ⟨act, suc, fun u b hub => by simp [act, hub],
              fun u c' huc => by simp [suc, huc], fun hrel => ?_⟩
            rw [DecisionTree.eval_leaf] at hrel
            rcases hrel with ⟨heq, _⟩ | ⟨hlast, _⟩ | ⟨hlt, _, hnextf⟩
            · exact ho0 heq
            · omega
            · rw [decodeSodActive_encodeGrid, decodeSodSucc_encodeGrid] at hnextf
              simp [act, suc, hso, ha1] at hnextf
          | none =>
            obtain ⟨c, hc⟩ := hfreshCol P ⟨o.1.val + 1, ho_lt⟩ (by omega)
            have hc_a : P.active (⟨o.1.val + 1, ho_lt⟩, c) = none := by
              cases h : P.active (⟨o.1.val + 1, ho_lt⟩, c) with
              | none => rfl
              | some b => exact False.elim (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Or.inl (by rw [h]; rfl)⟩))
            let act : Fin N × Fin N → Bool := fun u =>
              if u = (⟨o.1.val + 1, ho_lt⟩, c) then true else (P.active u).getD false
            let suc : Fin N × Fin N → Fin N := fun u =>
              if u = o then c else (P.succ u).getD ⟨0, hN⟩
            refine ⟨act, suc, fun u b hub => ?_, fun u c' huc => ?_, fun hrel => ?_⟩
            · dsimp only [act]
              by_cases hu : u = (⟨o.1.val + 1, ho_lt⟩, c)
              · subst hu; rw [hc_a] at hub; cases hub
              · simp [hu, hub]
            · dsimp only [suc]
              by_cases hu : u = o
              · subst hu; rw [hso] at huc; cases huc
              · simp [hu, huc]
            · rw [DecisionTree.eval_leaf] at hrel
              rcases hrel with ⟨heq, _⟩ | ⟨hlast, _⟩ | ⟨hlt, _, hnextf⟩
              · exact ho0 heq
              · omega
              · rw [decodeSodActive_encodeGrid, decodeSodSucc_encodeGrid] at hnextf
                simp [act, suc] at hnextf
        · -- `P.active o` is `none` or `some false`: default `act` to `false` makes `o` inactive!
          let act : Fin N × Fin N → Bool := fun u => (P.active u).getD false
          let suc : Fin N × Fin N → Fin N := fun u => (P.succ u).getD ⟨0, hN⟩
          have hao_f : act o = false := by
            dsimp only [act]
            cases h : P.active o with
            | none => rfl
            | some b => cases b with | false => rfl | true => exact False.elim (hao h)
          refine ⟨act, suc, fun u b hub => by simp [act, hub],
            fun u c' huc => by simp [suc, huc], fun hrel => ?_⟩
          rw [DecisionTree.eval_leaf] at hrel
          rcases hrel with ⟨heq, _⟩ | ⟨_, hat⟩ | ⟨_, hat, _⟩
          · exact ho0 heq
          · rw [decodeSodActive_encodeGrid, hao_f] at hat; cases hat
          · rw [decodeSodActive_encodeGrid, hao_f] at hat; cases hat
    | node _ _ _ => simp [DecisionTree.depth] at hT0
  | succ d ih =>
    intro rowBound P hP hrow hcard T hTd
    cases T with
    | leaf o =>
      exact ih rowBound P hP (by omega) (by omega) (.leaf o) (Nat.zero_le d)
    | node idx t₀ t₁ =>
      have hd0 : t₀.depth ≤ d := by simp [DecisionTree.depth] at hTd; omega
      have hd1 : t₁.depth ≤ d := by simp [DecisionTree.depth] at hTd; omega
      let p1 := finProdFinEquiv.symm idx
      let u : Fin N × Fin N := finProdFinEquiv.symm p1.1
      let slot : Fin (1 + bitWidth N) := p1.2
      by_cases hslot0 : slot.val = 0
      · -- Querying `a_u`!
        have hidx_eq : idx = sodActiveIdx u := by
          rw [sodActiveIdx_eq]
          have hslot_eq : slot = ⟨0, by omega⟩ := Fin.ext hslot0
          calc idx = finProdFinEquiv (p1.1, slot) := (Equiv.apply_symm_apply _ idx).symm
            _ = finProdFinEquiv (finProdFinEquiv u, ⟨0, by omega⟩) := by
                rw [hslot_eq]; congr 2; exact (Equiv.apply_symm_apply _ p1.1).symm
        cases ha : P.active u with
        | some b =>
          cases b with
          | true =>
            obtain ⟨act, suc, hA, hS, hnsol⟩ := ih rowBound P hP (by omega) (by omega) t₁ hd1
            refine ⟨act, suc, hA, hS, ?_⟩
            have hbit : sodEncodeGrid act suc idx = true := by
              rw [hidx_eq]
              simpa [decodeSodActive_apply] using
                (decodeSodActive_encodeGrid act suc u).trans (hA u true ha)
            simpa [DecisionTree.eval, hbit] using hnsol
          | false =>
            obtain ⟨act, suc, hA, hS, hnsol⟩ := ih rowBound P hP (by omega) (by omega) t₀ hd0
            refine ⟨act, suc, hA, hS, ?_⟩
            have hbit : sodEncodeGrid act suc idx = false := by
              rw [hidx_eq]
              simpa [decodeSodActive_apply] using
                (decodeSodActive_encodeGrid act suc u).trans (hA u false ha)
            simpa [DecisionTree.eval, hbit] using hnsol
        | none =>
          have hsu_none : P.succ u = none := by
            cases h : P.succ u with
            | none => rfl
            | some c =>
              have := hP.2.1 u (by simp [h]); rw [ha] at this; simp at this
          by_cases hu0 : u = (⟨0, hN⟩, ⟨0, hN⟩)
          · -- Set `P'.active (0, 0) = some true` (`0 < max rowBound 1`)!
            let P' : SodState N := ⟨Function.update P.active u (some true), P.succ⟩
            have hP' : P'.Valid hN (max rowBound 1) := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · simp [P', hu0]
              · intro w hw
                by_cases hwu : w = u
                · subst hwu; simp [P']
                · simp only [P', Function.update_of_ne hwu]; exact hP.2.1 w hw
              · intro w hw
                by_cases hwu : w = u
                · subst hwu; rw [hu0]; simp
                · simp only [P', Function.update_of_ne hwu] at hw
                  exact lt_of_lt_of_le (hP.2.2.1 w hw) (le_max_left _ _)
              · intro w c hw hsc hlt
                by_cases hwu : w = u
                · subst hwu; dsimp [P'] at hsc; rw [hsu_none] at hsc; cases hsc
                · simp only [P', Function.update_of_ne hwu] at hw
                  have hne : (⟨w.1.val + 1, hlt⟩, c) ≠ u := by
                    rw [hu0]; intro h; have :=
                      congrArg (fun p : Fin N × Fin N => p.1.val) h; simp at this
                  simp only [P', Function.update_of_ne hne]
                  exact hP.2.2.2 w c hw hsc hlt
            have hcard' : P'.touched.card + 2 * d + 1 < N := by
              have hsub : P'.touched ⊆ insert u P.touched := by
                intro w hw
                by_cases hwu : w = u
                · exact Finset.mem_insert.mpr (Or.inl hwu)
                · have hmem := (Finset.mem_filter.mp hw).2
                  simp only [P', Function.update_of_ne hwu] at hmem
                  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
              have := (Finset.card_le_card hsub).trans (Finset.card_insert_le u P.touched)
              omega
            obtain ⟨act, suc, hA, hS, hnsol⟩ := ih (max rowBound 1) P' hP' (by omega) hcard' t₁ hd1
            refine ⟨act, suc, fun w b hwb => ?_, hS, ?_⟩
            · have hwu : w ≠ u := fun h => by subst h; rw [ha] at hwb; cases hwb
              exact hA w b (by simp [P', Function.update_of_ne hwu, hwb])
            · have hbit : sodEncodeGrid act suc idx = true := by
                rw [hidx_eq]
                simpa [decodeSodActive_apply] using
                  (decodeSodActive_encodeGrid act suc u).trans (hA u true (by simp [P']))
              simpa [DecisionTree.eval, hbit] using hnsol
          · -- `u ≠ (0, 0)`: set `P'.active u = some false`!
            let P' : SodState N := ⟨Function.update P.active u (some false), P.succ⟩
            have hP' : P'.Valid hN rowBound := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · simp only [P', Function.update_of_ne (Ne.symm hu0)]; exact hP.1
              · intro w hw
                by_cases hwu : w = u
                · subst hwu; simp [P']
                · simp only [P', Function.update_of_ne hwu]; exact hP.2.1 w hw
              · intro w hw
                by_cases hwu : w = u
                · subst hwu; simp [P'] at hw
                · simp only [P', Function.update_of_ne hwu] at hw; exact hP.2.2.1 w hw
              · intro w c hw hsc hlt
                by_cases hwu : w = u
                · subst hwu; simp [P'] at hw
                · simp only [P', Function.update_of_ne hwu] at hw
                  have hnext := hP.2.2.2 w c hw hsc hlt
                  have hne : (⟨w.1.val + 1, hlt⟩, c) ≠ u := fun h => by
                    rw [h, ha] at hnext; cases hnext
                  simp only [P', Function.update_of_ne hne]; exact hnext
            have hcard' : P'.touched.card + 2 * d + 1 < N := by
              have hsub : P'.touched ⊆ insert u P.touched := by
                intro w hw
                by_cases hwu : w = u
                · exact Finset.mem_insert.mpr (Or.inl hwu)
                · have hmem := (Finset.mem_filter.mp hw).2
                  simp only [P', Function.update_of_ne hwu] at hmem
                  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
              have := (Finset.card_le_card hsub).trans (Finset.card_insert_le u P.touched)
              omega
            obtain ⟨act, suc, hA, hS, hnsol⟩ := ih rowBound P' hP' (by omega) hcard' t₀ hd0
            refine ⟨act, suc, fun w b hwb => ?_, hS, ?_⟩
            · have hwu : w ≠ u := fun h => by subst h; rw [ha] at hwb; cases hwb
              exact hA w b (by simp [P', Function.update_of_ne hwu, hwb])
            · have hbit : sodEncodeGrid act suc idx = false := by
                rw [hidx_eq]
                simpa [decodeSodActive_apply] using
                  (decodeSodActive_encodeGrid act suc u).trans (hA u false (by simp [P']))
              simpa [DecisionTree.eval, hbit] using hnsol
      · -- Querying bit `b` of `s_u`!
        let b : Fin (bitWidth N) := ⟨slot.val - 1, by omega⟩
        have hidx_eq : idx = sodSuccIdx u b := by
          rw [sodSuccIdx_eq]
          have hslot_eq : slot = ⟨b.val + 1, by omega⟩ := Fin.ext (by dsimp [b]; omega)
          calc idx = finProdFinEquiv (p1.1, slot) := (Equiv.apply_symm_apply _ idx).symm
            _ = finProdFinEquiv (finProdFinEquiv u, ⟨b.val + 1, by omega⟩) := by
                rw [hslot_eq]; congr 2; exact (Equiv.apply_symm_apply _ p1.1).symm
        have hbit_eval : ∀ (act : Fin N × Fin N → Bool) (suc : Fin N × Fin N → Fin N),
            sodEncodeGrid act suc idx = encodeFin (suc u) b := by
          intro act suc
          rw [hidx_eq, sodEncodeGrid_succIdx]
        cases hsu : P.succ u with
        | some c =>
          by_cases hcb : encodeFin c b = true
          · obtain ⟨act, suc, hA, hS, hnsol⟩ := ih rowBound P hP (by omega) (by omega) t₁ hd1
            refine ⟨act, suc, hA, hS, ?_⟩
            have hbit : sodEncodeGrid act suc idx = true := by
              rw [hbit_eval, hS u c hsu, hcb]
            simpa [DecisionTree.eval, hbit] using hnsol
          · obtain ⟨act, suc, hA, hS, hnsol⟩ := ih rowBound P hP (by omega) (by omega) t₀ hd0
            refine ⟨act, suc, hA, hS, ?_⟩
            have hbit : sodEncodeGrid act suc idx = false := by
              rw [hbit_eval, hS u c hsu]
              cases h : encodeFin c b with | true => exact False.elim (hcb h) | false => rfl
            simpa [DecisionTree.eval, hbit] using hnsol
        | none =>
          -- Check if `u` is active (or is `(0, 0)` with `active = none`): then point to a fresh
          -- column `c` on row `u.1 + 1` and activate `(u.1 + 1, c)`!
          by_cases hact_u : P.active u = some true ∨ (u = (⟨0, hN⟩, ⟨0, hN⟩) ∧ P.active u = none)
          · have hu_row : u.1.val < max rowBound 1 := by
              rcases hact_u with h | ⟨hu0, _⟩
              · exact lt_of_lt_of_le (hP.2.2.1 u h) (le_max_left _ _)
              · rw [hu0]; simp
            have hlt_u : u.1.val + 1 < N := by omega
            obtain ⟨c, hc⟩ := hfreshCol P ⟨u.1.val + 1, hlt_u⟩ (by omega)
            let v : Fin N × Fin N := (⟨u.1.val + 1, hlt_u⟩, c)
            have hv_a : P.active v = none := by
              cases h : P.active v with
              | none => rfl
              | some z => exact False.elim (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Or.inl (by rw [h]; rfl)⟩))
            have hv_s : P.succ v = none := by
              cases h : P.succ v with
              | none => rfl
              | some z => exact False.elim (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Or.inr (by rw [h]; rfl)⟩))
            have hvu : v ≠ u := by
              intro h; have :=
                congrArg (fun p : Fin N × Fin N => p.1.val) h; dsimp [v] at this; omega
            let P' : SodState N :=
              ⟨Function.update (Function.update P.active u (some true)) v (some true),
               Function.update P.succ u (some c)⟩
            have hP' : P'.Valid hN (max rowBound 1 + 1) := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro h0f
                dsimp only [P'] at h0f
                by_cases hv0 : (⟨0, hN⟩, ⟨0, hN⟩) = v
                · rw [hv0, Function.update_self] at h0f; cases h0f
                · rw [Function.update_of_ne hv0] at h0f
                  by_cases hu0 : (⟨0, hN⟩, ⟨0, hN⟩) = u
                  · rw [hu0, Function.update_self] at h0f; cases h0f
                  · rw [Function.update_of_ne hu0] at h0f; exact hP.1 h0f
              · intro w hw
                dsimp only [P'] at hw ⊢
                by_cases hwv : w = v
                · subst hwv; simp
                · rw [Function.update_of_ne hwv]
                  by_cases hwu : w = u
                  · subst hwu; simp
                  · rw [Function.update_of_ne hwu] at hw ⊢; exact hP.2.1 w hw
              · intro w hw
                dsimp only [P'] at hw
                by_cases hwv : w = v
                · subst hwv; dsimp [v]; omega
                · rw [Function.update_of_ne hwv] at hw
                  by_cases hwu : w = u
                  · subst hwu; omega
                  · rw [Function.update_of_ne hwu] at hw
                    have := hP.2.2.1 w hw; omega
              · intro w c' hw hsc hlt
                dsimp only [P'] at hw hsc ⊢
                by_cases hwu : w = u
                · subst hwu
                  simp only [Function.update_self, Option.some.injEq] at hsc; subst hsc
                  have heq : (⟨u.1.val + 1, hlt⟩, c) = v := rfl
                  rw [heq, Function.update_self]
                · rw [Function.update_of_ne hwu] at hsc
                  have hwv : w ≠ v := fun h => by subst h; rw [hv_s] at hsc; cases hsc
                  rw [Function.update_of_ne hwv, Function.update_of_ne hwu] at hw
                  have hnext := hP.2.2.2 w c' hw hsc hlt
                  by_cases hn_v : (⟨w.1.val + 1, hlt⟩, c') = v
                  · rw [hn_v, Function.update_self]
                  · rw [Function.update_of_ne hn_v]
                    by_cases hn_u : (⟨w.1.val + 1, hlt⟩, c') = u
                    · rw [hn_u, Function.update_self]
                    · rw [Function.update_of_ne hn_u]; exact hnext
            have hcard' : P'.touched.card + 2 * d + 1 < N := by
              have hsub : P'.touched ⊆ insert v (insert u P.touched) := by
                intro w hw
                by_cases hwv : w = v
                · exact Finset.mem_insert.mpr (Or.inl hwv)
                · by_cases hwu : w = u
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl hwu))
                  · have hmem := (Finset.mem_filter.mp hw).2
                    simp only [P', Function.update_of_ne hwv, Function.update_of_ne hwu] at hmem
                    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))
              have := (Finset.card_le_card hsub).trans
                ((Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
              omega
            have hP_of_P' : ∀ (act : Fin N × Fin N → Bool) (suc : Fin N × Fin N → Fin N),
                (∀ w z, P'.active w = some z → act w = z) →
                (∀ w c', P'.succ w = some c' → suc w = c') →
                (∀ w z, P.active w = some z → act w = z) ∧
                (∀ w c', P.succ w = some c' → suc w = c') := by
              intro act suc hA hS
              refine ⟨fun w z hwz => ?_, fun w c' hwc => ?_⟩
              · have hwv : w ≠ v := fun h => by subst h; rw [hv_a] at hwz; cases hwz
                by_cases hwu : w = u
                · subst hwu
                  rcases hact_u with htrue | ⟨_, hnone⟩
                  · have hz : z = true := Option.some.inj (hwz.symm.trans htrue)
                    subst hz; exact hA u true (by simp [P', Function.update_of_ne hvu.symm])
                  · rw [hnone] at hwz; cases hwz
                · exact hA w z (by simp [P', Function.update_of_ne hwv, Function.update_of_ne hwu,
                  hwz])
              · have hwu : w ≠ u := fun h => by subst h; rw [hsu] at hwc; cases hwc
                exact hS w c' (by simp [P', Function.update_of_ne hwu, hwc])
            have hrow' : max rowBound 1 + 1 + d < N := by
              -- Note: if `rowBound = 0`, we needed `1 + 1 + d < N`; since `P.touched.card + 2*(d+1)
              -- + 1 < N`,
              -- `2*d + 3 < N`, so `d + 2 < N` ALWAYS holds!
              omega
            by_cases hcb : encodeFin c b = true
            · obtain ⟨act, suc, hA, hS, hnsol⟩ := ih (max rowBound 1 + 1) P' hP' hrow' hcard' t₁ hd1
              obtain ⟨hA0, hS0⟩ := hP_of_P' act suc hA hS
              refine ⟨act, suc, hA0, hS0, ?_⟩
              have hbit : sodEncodeGrid act suc idx = true := by
                rw [hbit_eval, hS u c (by simp [P']), hcb]
              simpa [DecisionTree.eval, hbit] using hnsol
            · obtain ⟨act, suc, hA, hS, hnsol⟩ := ih (max rowBound 1 + 1) P' hP' hrow' hcard' t₀ hd0
              obtain ⟨hA0, hS0⟩ := hP_of_P' act suc hA hS
              refine ⟨act, suc, hA0, hS0, ?_⟩
              have hbit : sodEncodeGrid act suc idx = false := by
                rw [hbit_eval, hS u c (by simp [P'])]
                cases h : encodeFin c b with | true => exact False.elim (hcb h) | false => rfl
              simpa [DecisionTree.eval, hbit] using hnsol
          · -- `u` is NOT active and NOT `((0, 0), none)`: set `active u = false, succ u = 0`!
            push Not at hact_u
            have hu_not0 : u ≠ (⟨0, hN⟩, ⟨0, hN⟩) := by
              intro h0
              cases ha : P.active u with
              | none => exact hact_u.2 h0 ha
              | some z =>
                cases z with
                | true => exact hact_u.1 ha
                | false => exact hP.1 (h0 ▸ ha)
            let P' : SodState N :=
              ⟨Function.update P.active u (some false), Function.update P.succ u (some ⟨0, hN⟩)⟩
            have hP' : P'.Valid hN rowBound := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · simp only [P', Function.update_of_ne (Ne.symm hu_not0)]; exact hP.1
              · intro w hw
                dsimp only [P'] at hw ⊢
                by_cases hwu : w = u
                · subst hwu; simp
                · rw [Function.update_of_ne hwu] at hw ⊢; exact hP.2.1 w hw
              · intro w hw
                dsimp only [P'] at hw
                by_cases hwu : w = u
                · subst hwu; simp at hw
                · rw [Function.update_of_ne hwu] at hw; exact hP.2.2.1 w hw
              · intro w c' hw hsc hlt
                dsimp only [P'] at hw hsc ⊢
                by_cases hwu : w = u
                · subst hwu; simp at hw
                · rw [Function.update_of_ne hwu] at hw hsc
                  have hnext := hP.2.2.2 w c' hw hsc hlt
                  have hne : (⟨w.1.val + 1, hlt⟩, c') ≠ u := fun h => hact_u.1 (h ▸ hnext)
                  rw [Function.update_of_ne hne]; exact hnext
            have hcard' : P'.touched.card + 2 * d + 1 < N := by
              have hsub : P'.touched ⊆ insert u P.touched := by
                intro w hw
                by_cases hwu : w = u
                · exact Finset.mem_insert.mpr (Or.inl hwu)
                · have hmem := (Finset.mem_filter.mp hw).2
                  simp only [P', Function.update_of_ne hwu] at hmem
                  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
              have := (Finset.card_le_card hsub).trans (Finset.card_insert_le u P.touched)
              omega
            have hP_of_P' : ∀ (act : Fin N × Fin N → Bool) (suc : Fin N × Fin N → Fin N),
                (∀ w z, P'.active w = some z → act w = z) →
                (∀ w c', P'.succ w = some c' → suc w = c') →
                (∀ w z, P.active w = some z → act w = z) ∧
                (∀ w c', P.succ w = some c' → suc w = c') := by
              intro act suc hA hS
              refine ⟨fun w z hwz => ?_, fun w c' hwc => ?_⟩
              · by_cases hwu : w = u
                · subst hwu
                  cases z with
                  | true => exact False.elim (hact_u.1 hwz)
                  | false => exact hA u false (by simp [P'])
                · exact hA w z (by simp [P', Function.update_of_ne hwu, hwz])
              · have hwu : w ≠ u := fun h => by subst h; rw [hsu] at hwc; cases hwc
                exact hS w c' (by simp [P', Function.update_of_ne hwu, hwc])
            by_cases hcb : encodeFin (⟨0, hN⟩ : Fin N) b = true
            · obtain ⟨act, suc, hA, hS, hnsol⟩ := ih rowBound P' hP' (by omega) hcard' t₁ hd1
              obtain ⟨hA0, hS0⟩ := hP_of_P' act suc hA hS
              refine ⟨act, suc, hA0, hS0, ?_⟩
              have hbit : sodEncodeGrid act suc idx = true := by
                rw [hbit_eval, hS u ⟨0, hN⟩ (by simp [P']), hcb]
              simpa [DecisionTree.eval, hbit] using hnsol
            · obtain ⟨act, suc, hA, hS, hnsol⟩ := ih rowBound P' hP' (by omega) hcard' t₀ hd0
              obtain ⟨hA0, hS0⟩ := hP_of_P' act suc hA hS
              refine ⟨act, suc, hA0, hS0, ?_⟩
              have hbit : sodEncodeGrid act suc idx = false := by
                rw [hbit_eval, hS u ⟨0, hN⟩ (by simp [P'])]
                cases h : encodeFin (⟨0, hN⟩ : Fin N) b with
                | true => exact False.elim (hcb h)
                | false => rfl
              simpa [DecisionTree.eval, hbit] using hnsol

/-- Finite gluability of `SoD_N` (**Lemma `lem:glueable`**, `main.tex:1545`):
`SoD_N` is `(d, (d + dHard + 2) * (bitWidth N + 2), dHard, t)`-gluable whenever
`3 * t * d + 2 * dHard + 3 < N`. -/
theorem isGluable_sodRel (N d dHard t : ℕ) (hN : 0 < N)
    (hbound : 3 * t * d + 2 * dHard + 3 < N) :
    Nonempty (IsGluable (sodRel N hN) d ((d + dHard + 2) * (bitWidth N + 2)) dHard t) := by
  classical
  refine ⟨⟨fun C _ => sodCompleteTree hN dHard C, ?_, ?_⟩⟩
  · intro C hC
    refine (depth_sodCompleteTree hN dHard C).trans ?_
    exact Nat.mul_le_mul_right _ (by omega)
  · intro Cs hdeg C's hcomp hnonwit hcons
    let Cmerge := Conjunction.mergeFinset (Finset.univ.image C's) hcons
    let xM : Fin ((N * N) * (1 + bitWidth N)) → Bool := fun j => decide (j ∈ Cmerge.pos)
    have hxM : Cmerge.Satisfies xM := by
      refine ⟨fun i hi => by simp [xM, hi], fun j hj => ?_⟩
      have hnp : j ∉ Cmerge.pos := Finset.disjoint_right.mp Cmerge.disj hj
      simp [xM, hnp]
    have hxM_i : ∀ i : Fin t, (C's i).Satisfies xM := fun i =>
      ⟨fun a ha => hxM.1 a (Finset.mem_biUnion.mpr
          ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ha⟩),
       fun b hb => hxM.2 b (Finset.mem_biUnion.mpr
          ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hb⟩)⟩
    -- Unpack Phase 1 for every `i : Fin t`: `found` MUST be `none` (else `sodWalkDown` witnesses!)
    have hphase_i : ∀ i : Fin t,
        let us := sodSortedNodes ((Cs i).vars.image sodNodeOfIdx)
        ((C's i).vars.image sodNodeOfIdx).card ≤ 3 * d ∧
        (∀ idx ∈ (C's i).vars, sodNodeOfIdx idx ∈ us ∨
          ∃ u ∈ us, ∃ (hlt : u.1.val + 1 < N) (c : Fin N),
            idx = sodActiveIdx (⟨u.1.val + 1, hlt⟩, c) ∧
            (∀ x, (C's i).Satisfies x → decodeSodSucc hN x u = c) ∧
            (∀ x, (C's i).Satisfies x →
              decodeSodActive x (⟨u.1.val + 1, hlt⟩, c) = true → u.1.val + 1 < N - dHard - 2)) ∧
        (∀ u ∈ us, ∃ (act : Bool) (c : Fin N),
          (∀ x, (C's i).Satisfies x → decodeSodActive x u = act ∧ decodeSodSucc hN x u = c) ∧
          (act = true → u.1.val < N - dHard - 2) ∧
          (∀ hlt : u.1.val + 1 < N, ∃ actNext : Bool,
            (∀ x, (C's i).Satisfies x → decodeSodActive x (⟨u.1.val + 1, hlt⟩, c) = actNext) ∧
            (actNext = true → u.1.val + 1 < N - dHard - 2))) := by
      intro i
      let us := sodSortedNodes ((Cs i).vars.image sodNodeOfIdx)
      have hmem := hcomp i
      rw [sodCompleteTree_eq] at hmem
      obtain ⟨found, C₁, hC₁, _, _, hrest⟩ := treeLeavesAux_dtSeq_subset' (Cs i) _ _ _ hmem
      obtain ⟨hsome, hnone⟩ := sodCompletePhase1_spec hN (N - dHard - 2) us none (Cs i) C₁ found
        (fun _ h => nomatch h) hC₁
      cases found with
      | some w =>
        exfalso; apply hnonwit i
        obtain ⟨hrow, hact⟩ := hsome w rfl
        exact sodWalkDown_witnesses hN (dHard + 2) w C₁ (C's i) (by omega) hact hrest
      | none =>
        simp only [treeLeavesAux_leaf, List.mem_singleton, Prod.mk.injEq, and_true] at hrest
        subst hrest
        obtain ⟨hcard, hvars, hnodes⟩ := hnone rfl
        have hus_len : us.length ≤ d := by
          dsimp only [us]; rw [length_sodSortedNodes]
          exact Finset.card_image_le.trans (((Cs i).card_vars).symm ▸ hdeg i)
        have hC_card : ((Cs i).vars.image sodNodeOfIdx).card ≤ d :=
          Finset.card_image_le.trans (((Cs i).card_vars).symm ▸ hdeg i)
        refine ⟨by omega, fun idx hidx => ?_, hnodes⟩
        rcases hvars idx hidx with hCi | hin | hact
        · exact Or.inl (mem_sodSortedNodes.mpr (Finset.mem_image_of_mem _ hCi))
        · exact Or.inl hin
        · exact Or.inr hact
    -- Define the partial grid `P : SodState N` capturing all bits fixed by `Cmerge`!
    let Vact : Finset (Fin N × Fin N) := Cmerge.vars.image sodNodeOfIdx
    let Vsucc : Finset (Fin N × Fin N) :=
      Finset.univ.biUnion fun i : Fin t => (Cs i).vars.image sodNodeOfIdx
    let P : SodState N :=
      { active := fun u => if u ∈ Vact then some (decodeSodActive xM u) else none
        succ := fun u => if u ∈ Vsucc then some (decodeSodSucc hN xM u) else none }
    have hVsucc_sub : Vsucc ⊆ Vact := by
      intro u hu
      obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hui
      have hsub := treeLeavesAux_subset (Cs i) _ (C's i, ()) (hcomp i)
      have hmem_m : idx ∈ Cmerge.vars := by
        rcases Finset.mem_union.mp hidx with hp | hn
        · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hsub.1 hp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hsub.2 hn⟩)
      exact Finset.mem_image_of_mem _ hmem_m
    -- Every `u ∈ Vact` has `a_u` fixed in some `C's i`, and if `a_u = true` then `u.1 < N - dHard -
    -- 2`!
    have hVact_info : ∀ u ∈ Vact, ∃ i : Fin t,
        (∀ x, (C's i).Satisfies x → decodeSodActive x u = decodeSodActive xM u) ∧
        (decodeSodActive xM u = true → u.1.val < N - dHard - 2) := by
      intro u hu
      obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hu
      have hi_ex : ∃ i : Fin t, idx ∈ (C's i).vars := by
        rcases Finset.mem_union.mp hidx with hp | hn
        · obtain ⟨C', hC', hmem⟩ := Finset.mem_biUnion.mp hp
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC'
          exact ⟨i, Finset.mem_union_left _ hmem⟩
        · obtain ⟨C', hC', hmem⟩ := Finset.mem_biUnion.mp hn
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC'
          exact ⟨i, Finset.mem_union_right _ hmem⟩
      obtain ⟨i, hi⟩ := hi_ex
      obtain ⟨_, hvars, hnodes⟩ := hphase_i i
      rcases hvars idx hi with hin | ⟨w, hw, hlt, c, rfl, _, htw⟩
      · obtain ⟨act, _, hfix, halt, _⟩ := hnodes (sodNodeOfIdx idx) hin
        refine ⟨i, fun x hx => (hfix x hx).1.trans (hfix xM (hxM_i i)).1.symm, fun ht => ?_⟩
        exact halt ((hfix xM (hxM_i i)).1.symm.trans ht)
      · have heq_node : sodNodeOfIdx (sodActiveIdx (⟨w.1.val + 1, hlt⟩, c)) =
            (⟨w.1.val + 1, hlt⟩, c) := sodNodeOfIdx_active _
        refine ⟨i, fun x hx => ?_, fun ht => ?_⟩
        · rw [heq_node]
          -- `sodActiveIdx (⟨w.1 + 1, hlt⟩, c) ∈ (C's i).vars`, so `x` and `xM` agree at it!
          rw [decodeSodActive_apply, decodeSodActive_apply]
          rcases Finset.mem_union.mp hi with hp | hn
          · rw [hx.1 _ hp, (hxM_i i).1 _ hp]
          · rw [hx.2 _ hn, (hxM_i i).2 _ hn]
        · rw [heq_node] at ht ⊢
          exact htw xM (hxM_i i) ht
    have hP_valid : P.Valid hN (N - dHard - 2) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h0f
        dsimp only [P] at h0f
        by_cases h0V : (⟨0, hN⟩, ⟨0, hN⟩) ∈ Vact
        · simp only [h0V, ↓reduceIte, Option.some.injEq] at h0f
          obtain ⟨i, hfix, _⟩ := hVact_info (⟨0, hN⟩, ⟨0, hN⟩) h0V
          apply hnonwit i
          exact ⟨(⟨0, hN⟩, ⟨0, hN⟩), fun x hx => Or.inl ⟨rfl, (hfix x hx).trans h0f⟩⟩
        · simp only [h0V, ↓reduceIte] at h0f; cases h0f
      · intro u hsu
        dsimp only [P] at hsu ⊢
        by_cases huS : u ∈ Vsucc
        · simp [hVsucc_sub huS]
        · simp [huS] at hsu
      · intro u hau
        dsimp only [P] at hau
        by_cases huV : u ∈ Vact
        · simp only [huV, ↓reduceIte, Option.some.injEq] at hau
          exact (hVact_info u huV).choose_spec.2 hau
        · simp only [huV, ↓reduceIte] at hau; cases hau
      · intro u c hau hsu hlt
        dsimp only [P] at hau hsu ⊢
        by_cases huV : u ∈ Vact
        · by_cases huS : u ∈ Vsucc
          · simp only [huV, huS, ↓reduceIte, Option.some.injEq] at hau hsu
            obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huS
            have hin : u ∈ sodSortedNodes ((Cs i).vars.image sodNodeOfIdx) :=
              mem_sodSortedNodes.mpr hui
            obtain ⟨_, _, hnodes⟩ := hphase_i i
            obtain ⟨act, c', hfix, _, hnext⟩ := hnodes u hin
            obtain ⟨actNext, hfixN, _⟩ := hnext hlt
            have hact_t : act = true := (hfix xM (hxM_i i)).1.symm.trans hau
            have hc_eq : c' = c := (hfix xM (hxM_i i)).2.symm.trans hsu
            subst hact_t; subst hc_eq
            -- `actNext` MUST be `true`, else `C's i` witnesses `u` as a Type-3 sink!
            have hactNext_t : actNext = true := by
              cases haN : actNext with
              | true => rfl
              | false =>
                exfalso; apply hnonwit i
                refine ⟨u, fun x hx => Or.inr (Or.inr ⟨hlt, (hfix x hx).1, ?_⟩)⟩
                rw [(hfix x hx).2]; exact (hfixN x hx).trans haN
            have hnext_val : decodeSodActive xM (⟨u.1.val + 1, hlt⟩, c') = true :=
              (hfixN xM (hxM_i i)).trans hactNext_t
            -- Show `(⟨u.1 + 1, hlt⟩, c') ∈ Vact`!
            have hnext_mem : (⟨u.1.val + 1, hlt⟩, c') ∈ Vact := by
              by_contra hnot
              let idxN := sodActiveIdx (⟨u.1.val + 1, hlt⟩, c')
              have hnot_vars : idxN ∉ (C's i).vars := fun h => hnot (by
                have hm : idxN ∈ Cmerge.vars := by
                  rcases Finset.mem_union.mp h with hp | hn
                  · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                      ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hp⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                      ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hn⟩)
                have : sodNodeOfIdx idxN ∈ Vact := Finset.mem_image_of_mem _ hm
                simpa [idxN, sodNodeOfIdx_active] using this)
              let xFlip : Fin ((N * N) * (1 + bitWidth N)) → Bool := Function.update xM idxN false
              have hsat_flip : (C's i).Satisfies xFlip := by
                refine ⟨fun a ha => ?_, fun b hb => ?_⟩
                · have hne : a ≠ idxN := fun h => hnot_vars (h ▸ Finset.mem_union_left _ ha)
                  dsimp only [xFlip]; rw [Function.update_of_ne hne]; exact (hxM_i i).1 a ha
                · have hne : b ≠ idxN := fun h => hnot_vars (h ▸ Finset.mem_union_right _ hb)
                  dsimp only [xFlip]; rw [Function.update_of_ne hne]; exact (hxM_i i).2 b hb
              have h1 := hfixN xFlip hsat_flip
              rw [hactNext_t] at h1
              have h2 : decodeSodActive xFlip (⟨u.1.val + 1, hlt⟩, c') = false := by
                simp [decodeSodActive_apply, xFlip, idxN]
              rw [h2] at h1; cases h1
            simp [hnext_mem, hnext_val]
          · simp only [huS, ↓reduceIte] at hsu; cases hsu
        · simp only [huV, ↓reduceIte] at hau; cases hau
    have hP_card : P.touched.card + 2 * dHard + 1 < N := by
      have hdom : P.touched = Vact := by
        ext u
        rw [SodState.mem_touched_iff]
        dsimp only [P]
        by_cases hu : u ∈ Vact
        · simp [hu]
        · have hns : u ∉ Vsucc := fun h => hu (hVsucc_sub h)
          simp [hu, hns]
      have hVact_le : Vact.card ≤ 3 * t * d := by
        have hsub : Vact ⊆
            Finset.univ.biUnion fun i : Fin t => (C's i).vars.image sodNodeOfIdx := by
          intro u hu
          obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hu
          rcases Finset.mem_union.mp hidx with hp | hn
          · obtain ⟨C', hC', hmem⟩ := Finset.mem_biUnion.mp hp
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC'
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_image_of_mem _ (Finset.mem_union_left _ hmem)⟩
          · obtain ⟨C', hC', hmem⟩ := Finset.mem_biUnion.mp hn
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC'
            exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
              Finset.mem_image_of_mem _ (Finset.mem_union_right _ hmem)⟩
        calc Vact.card
            ≤ (Finset.univ.biUnion fun i : Fin t => (C's i).vars.image sodNodeOfIdx).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ i : Fin t, ((C's i).vars.image sodNodeOfIdx).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin t, 3 * d := Finset.sum_le_sum fun i _ => (hphase_i i).1
          _ = t * (3 * d) := by simp
          _ = 3 * t * d := by ring
      rw [hdom]; omega
    -- Run `sod_adversary` on `T' := T.restrict Cmerge.toPartialAssignment`!
    intro T hTd hTsol
    let T' := T.restrict Cmerge.toPartialAssignment
    have hT'd : T'.depth ≤ dHard := (DecisionTree.depth_restrict_le _ _).trans hTd
    obtain ⟨act, suc, hA, hS, hnsol⟩ :=
      sod_adversary hN dHard (N - dHard - 2) P hP_valid (by omega) hP_card T' hT'd
    let xFinal : Fin ((N * N) * (1 + bitWidth N)) → Bool :=
      Cmerge.toPartialAssignment.fill (sodEncodeGrid act suc)
    have hsat_final : Cmerge.Satisfies xFinal :=
      (Cmerge.satisfies_iff_agrees xFinal).mpr (PartialAssignment.agrees_fill _ _)
    have hsat_final_i : ∀ i : Fin t, (C's i).Satisfies xFinal := fun i =>
      ⟨fun a ha => hsat_final.1 a (Finset.mem_biUnion.mpr
          ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ha⟩),
       fun b hb => hsat_final.2 b (Finset.mem_biUnion.mpr
          ⟨C's i, Finset.mem_image_of_mem _ (Finset.mem_univ i), hb⟩)⟩
    have hact_eq : ∀ u : Fin N × Fin N, decodeSodActive xFinal u = act u := by
      intro u
      by_cases huV : u ∈ Vact
      · obtain ⟨i, hfix, _⟩ := hVact_info u huV
        rw [hfix xFinal (hsat_final_i i), hA u (decodeSodActive xM u) (by simp [P, huV])]
      · have hnot : sodActiveIdx u ∉ Cmerge.vars := fun h => huV (by
          have : sodNodeOfIdx (sodActiveIdx u) ∈ Vact := Finset.mem_image_of_mem _ h
          simpa [sodNodeOfIdx_active] using this)
        have hnp : sodActiveIdx u ∉ Cmerge.pos := fun h => hnot (Finset.mem_union_left _ h)
        have hnn : sodActiveIdx u ∉ Cmerge.neg := fun h => hnot (Finset.mem_union_right _ h)
        rw [decodeSodActive_apply]
        dsimp only [xFinal]
        simp [PartialAssignment.fill, Conjunction.toPartialAssignment_apply, hnp, hnn,
          show sodEncodeGrid act suc (sodActiveIdx u) =
            act u from decodeSodActive_encodeGrid act suc u]
    have hsucc_eq : ∀ u : Fin N × Fin N, decodeSodSucc hN xFinal u = suc u := by
      intro u
      by_cases huS : u ∈ Vsucc
      · obtain ⟨i, _, hui⟩ := Finset.mem_biUnion.mp huS
        have hin : u ∈ sodSortedNodes ((Cs i).vars.image sodNodeOfIdx) :=
          mem_sodSortedNodes.mpr hui
        obtain ⟨_, _, hnodes⟩ := hphase_i i
        obtain ⟨_, c', hfix, _, _⟩ := hnodes u hin
        rw [(hfix xFinal (hsat_final_i i)).2, ← (hfix xM (hxM_i i)).2,
          hS u (decodeSodSucc hN xM u) (by simp [P, huS])]
      · -- No successor bit of `u` lies in `Cmerge.vars`!
        have hbits : ∀ b : Fin (bitWidth N),
            xFinal (sodSuccIdx u b) = sodEncodeGrid act suc (sodSuccIdx u b) := by
          intro b
          have hnot : sodSuccIdx u b ∉ Cmerge.vars := by
            intro hmem
            have hi_ex : ∃ i : Fin t, sodSuccIdx u b ∈ (C's i).vars := by
              rcases Finset.mem_union.mp hmem with hp | hn
              · obtain ⟨C', hC', hm⟩ := Finset.mem_biUnion.mp hp
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC'
                exact ⟨i, Finset.mem_union_left _ hm⟩
              · obtain ⟨C', hC', hm⟩ := Finset.mem_biUnion.mp hn
                obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC'
                exact ⟨i, Finset.mem_union_right _ hm⟩
            obtain ⟨i, hi⟩ := hi_ex
            rcases (hphase_i i).2.1 (sodSuccIdx u b) hi with hin | ⟨_, _, _, _, heq, _, _⟩
            · have hnode : sodNodeOfIdx (sodSuccIdx u b) = u := sodNodeOfIdx_succ u b
              rw [hnode] at hin
              exact huS (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ i, mem_sodSortedNodes.mp hin⟩)
            · exact sodSuccIdx_ne_sodActiveIdx u _ b heq
          have hnp : sodSuccIdx u b ∉ Cmerge.pos := fun h => hnot (Finset.mem_union_left _ h)
          have hnn : sodSuccIdx u b ∉ Cmerge.neg := fun h => hnot (Finset.mem_union_right _ h)
          simp [xFinal, Conjunction.toPartialAssignment_apply, hnp, hnn]
        rw [← decodeSodSucc_encodeGrid hN act suc u]
        rw [decodeSodSucc_apply, decodeSodSucc_apply]; congr 1; exact funext hbits
    have hfill_idem : Cmerge.toPartialAssignment.fill xFinal = xFinal := by
      funext idx; simp only [xFinal, PartialAssignment.fill]
      cases Cmerge.toPartialAssignment idx <;> rfl
    have hT_eq : T'.eval (sodEncodeGrid act suc) = T.eval xFinal := by
      simp only [T', DecisionTree.eval_restrict, xFinal]
    have hsol := hTsol xFinal
    rw [restrictRel_iff, hfill_idem] at hsol
    apply hnsol
    rw [hT_eq]
    rw [sodRel_iff] at hsol ⊢
    simp only [decodeSodActive_encodeGrid, decodeSodSucc_encodeGrid]
    simp only [hact_eq, hsucc_eq] at hsol
    exact hsol

/-- **Lemma `lem:glueable`** (`main.tex:1545`): `SoD` is `(poly(log n), poly(log n))`-gluable. -/
theorem isPolyLogGluable_sodFamily : IsPolyLogGluable sodFamily := by
  intro A a B b
  let K := 12 * A + 10
  have hlog_le : ∀ n : ℕ, logSize (sodFamily.inputLen n) ≤ 4 * n + 10 := by
    intro n
    rw [sodFamily_inputLen]
    have hbw : bitWidth (2 ^ n) ≤ n + 1 := by rw [bitWidth_two_pow]; omega
    have hpow : (2 ^ n * 2 ^ n) * (1 + bitWidth (2 ^ n)) ≤ 2 ^ (3 * n + 4) := by
      have h1 : 1 + bitWidth (2 ^ n) ≤ 2 ^ (n + 4) := by
        have := Nat.lt_two_pow_self (n := n + 2)
        have : 2 ^ (n + 4) = 4 * 2 ^ (n + 2) := by rw [pow_add]; ring
        omega
      calc (2 ^ n * 2 ^ n) * (1 + bitWidth (2 ^ n))
          ≤ (2 ^ n * 2 ^ n) * 2 ^ (n + 4) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ (n + n + (n + 4)) := by rw [← pow_add, ← pow_add]
        _ = 2 ^ (3 * n + 4) := by congr 1; ring
    exact (logSize_mono hpow).trans ((logSize_two_pow_le _).trans (by omega))
  let deg := a + b + 1
  let Pcoef := 3 * (2 * B + 2) * (2 * A + 2) * 14 ^ deg + 10
  obtain ⟨n₀, _, hn₀⟩ := exists_poly_lt_two_pow_for_all Pcoef deg 1
  refine ⟨K, a + 1, max n₀ 1, fun n hn => ?_⟩
  set L := logSize (sodFamily.inputLen n)
  have hL1 : 1 ≤ L := one_le_logSize _
  have hn1 : 1 ≤ n := le_trans (le_max_right n₀ 1) hn
  have hn0 : n₀ ≤ n := le_trans (le_max_left n₀ 1) hn
  have hbw_le : bitWidth (2 ^ n) + 2 ≤ L + 2 := by
    have h1 : 2 ^ n ≤ sodFamily.inputLen n := by
      rw [sodFamily_inputLen]
      have hpos1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have hpos2 : 1 ≤ 1 + bitWidth (2 ^ n) := by omega
      calc 2 ^ n = 2 ^ n * 1 * 1 := by ring
        _ ≤ (2 ^ n * 2 ^ n) * (1 + bitWidth (2 ^ n)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hpos1) hpos2
    have h2 : n ≤ L :=
      (Nat.clog_pow 2 n (by omega)).symm.le.trans (Nat.clog_mono_right 2 (by omega))
    rw [bitWidth_two_pow]; omega
  have hL_le_14n : L ≤ 14 * n := by have := hlog_le n; omega
  have hbound : 3 * (B * L ^ b + B) * (A * L ^ a + A) + 2 * (A * L ^ a + A) + 3 < 2 ^ n := by
    have hB1 : B * L ^ b + B + 1 ≤ (2 * B + 1) * L ^ b := by
      have : 1 ≤ L ^ b := one_le_pow₀ hL1; nlinarith
    have hA1 : A * L ^ a + A ≤ (2 * A) * L ^ a := by
      have : 1 ≤ L ^ a := one_le_pow₀ hL1; nlinarith
    have hprod : 3 * (B * L ^ b + B + 1) * (A * L ^ a + A) ≤
        3 * (2 * B + 2) * (2 * A + 2) * L ^ (a + b) := by
      calc 3 * (B * L ^ b + B + 1) * (A * L ^ a + A)
          ≤ 3 * ((2 * B + 1) * L ^ b) * ((2 * A) * L ^ a) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 hB1) hA1
        _ = (3 * (2 * B + 1) * (2 * A)) * (L ^ a * L ^ b) := by ring
        _ = (3 * (2 * B + 1) * (2 * A)) * L ^ (a + b) := by rw [← pow_add]
        _ ≤ (3 * (2 * B + 2) * (2 * A + 2)) * L ^ (a + b) :=
            Nat.mul_le_mul_right _ (by nlinarith)
    have hLdeg : L ^ (a + b) ≤ 14 ^ deg * n ^ deg := by
      have h1 : L ^ (a + b) ≤ L ^ deg := Nat.pow_le_pow_right hL1 (by dsimp [deg]; omega)
      calc L ^ (a + b) ≤ L ^ deg := h1
        _ ≤ (14 * n) ^ deg := Nat.pow_le_pow_left hL_le_14n deg
        _ = 14 ^ deg * n ^ deg := Nat.mul_pow 14 n deg
    have hlt := hn₀ n hn0
    have hn_pow : 1 ≤ n ^ deg := Nat.one_le_pow _ _ hn1
    have hstep : 3 * (B * L ^ b + B) * (A * L ^ a + A) + 2 * (A * L ^ a + A) + 3 ≤
        Pcoef * n ^ deg := by
      have hLHS : 3 * (B * L ^ b + B) * (A * L ^ a + A) + 2 * (A * L ^ a + A) ≤
          3 * (B * L ^ b + B + 1) * (A * L ^ a + A) := by nlinarith
      have h2 : 3 * (2 * B + 2) * (2 * A + 2) * L ^ (a + b) ≤
          3 * (2 * B + 2) * (2 * A + 2) * (14 ^ deg * n ^ deg) :=
        Nat.mul_le_mul_left _ hLdeg
      dsimp only [Pcoef]; nlinarith
    omega
  obtain ⟨G⟩ := isGluable_sodRel (2 ^ n) (A * L ^ a + A) (A * L ^ a + A) (B * L ^ b + B)
    (Nat.two_pow_pos n) hbound
  have hdComp_le : ((A * L ^ a + A) + (A * L ^ a + A) + 2) * (bitWidth (2 ^ n) + 2) ≤
      K * L ^ (a + 1) + K := by
    have hLa1 : L ^ a * L = L ^ (a + 1) := (pow_succ L a).symm
    have hLa : L ^ a ≤ L ^ (a + 1) := Nat.pow_le_pow_right hL1 (Nat.le_succ a)
    have hL1p : L ≤ L ^ (a + 1) := le_self_pow₀ hL1 (by omega)
    have h1p : 1 ≤ L ^ (a + 1) := one_le_pow₀ hL1
    have hmul : ((A * L ^ a + A) + (A * L ^ a + A) + 2) * (bitWidth (2 ^ n) + 2) ≤
        (2 * A * L ^ a + (2 * A + 2)) * (L + 2) :=
      Nat.mul_le_mul (by linarith) hbw_le
    calc ((A * L ^ a + A) + (A * L ^ a + A) + 2) * (bitWidth (2 ^ n) + 2)
        ≤ (2 * A * L ^ a + (2 * A + 2)) * (L + 2) := hmul
      _ = 2 * A * (L ^ a * L) + 4 * A * L ^ a + (2 * A + 2) * L + (4 * A + 4) := by ring
      _ = 2 * A * L ^ (a + 1) + 4 * A * L ^ a + (2 * A + 2) * L + (4 * A + 4) := by rw [hLa1]
      _ ≤ 2 * A * L ^ (a + 1) + 4 * A * L ^ (a + 1) + (2 * A + 2) * L ^ (a + 1) +
            (4 * A + 4) * L ^ (a + 1) := by nlinarith
      _ = (12 * A + 6) * L ^ (a + 1) := by ring
      _ ≤ K * L ^ (a + 1) + K := by dsimp only [K]; nlinarith
  exact ⟨{ complete := G.complete
           depth_le := fun C hC => (G.depth_le C hC).trans hdComp_le
           hard := G.hard }⟩

end Papers.arxiv_2401_12604

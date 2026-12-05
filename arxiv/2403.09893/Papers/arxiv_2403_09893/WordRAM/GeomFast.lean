module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09893.WordRAM.GeomFastBuild

import CslibFrontier.Tactic.Realize

/-!
# Word-RAM `O(n log n)`-Space, `O(log² n)`-Time Update and 5-Sided Query (`arXiv:2403.09893`, §5)

This module implements `update2Prog` (`O(log² n)` arbitrary update) and `query5Sided2Prog`
(`O(log² n)` 5-sided orthogonal range witness query) on the `Geom2Work` structure constructed in
`WordRAM.GeomFastBuild` (Section 5, *"Faster and larger"*, `main.tex:552–555`).

## Main definitions

* `update2Prog`, `Update2Safe`: `O(log² n)` point update `D[j] := newVal`.
* `query5Sided2Prog`, `Query5Sided2Safe`: `O(log² n)` 5-sided witness query.

## Main results

* `update2Prog_realizes`, `update2Prog_spec`: correctness and `O(log² n)` cost of `update2Prog`.
* `query5Sided2Prog_realizes`, `query5Sided2Prog_spec`: correctness and `O(log² n)` cost of
  `query5Sided2Prog`.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## `O(log² n)` Arbitrary Point Update (`update2Prog`) -/

private def update2AncStep (x : (Seg2Env × ℕ) × ℕ) : Memory.Prog ℕ := do
  let par := x.2 / 2
  pullNode2Prog (x.1, par)

private abbrev Update2AncSafe (w : ℕ) (x : (Seg2Env × ℕ) × ℕ) (s : Memory.State) : Prop :=
  Fits w 2 ∧ PullNode2Safe w (x.1, x.2 / 2) s

private theorem update2AncStep_realizes :
    Realizes .exact update2AncStep
      (appendWords (appendWords encSeg2Env wordWords) wordWords) wordWords
      Update2AncSafe (fun _ _ => 0) := by
  unfold update2AncStep
  realize [pullNode2Prog_realizes]
  all_goals
    first | exact Nat.succ_ne_zero 1 | exact h.1 | exact h.2

private def update2LvlStep (x : ((WMWork × Seg2Env) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let wm := x.1.1.1
  let env := x.1.1.2
  let newVal := x.1.2
  let l := x.2.1
  let pos := x.2.2
  let off := l * env.stride
  let leaf := env.powL + pos
  Memory.write (env.bMax + (off + leaf)) (newVal + 1)
  Memory.write (env.bArg + (off + leaf)) pos
  let _ ← iterate update2AncStep (env, l) wm.L leaf
  if l < wm.L then
    let nxt ← wmStepPosProg (wm, (l, pos))
    pure (l + 1, nxt)
  else
    pure (l + 1, pos)

private abbrev Update2LvlSafe (w : ℕ) (x : ((WMWork × Seg2Env) × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let wm := x.1.1.1
  let env := x.1.1.2
  let newVal := x.1.2
  let l := x.2.1
  let pos := x.2.2
  let off := l * env.stride
  let leaf := env.powL + pos
  let s1 : Memory.State := ⟨Function.update (Function.update s.mem (env.bMax + (off + leaf))
    (newVal + 1)) (env.bArg + (off + leaf)) pos, s.frontier⟩
  let s2 := (Memory.spec 0).clientState s1 (iterate update2AncStep (env, l) wm.L leaf)
  Fits w (newVal + 1) ∧ Fits w (env.bMax + (off + leaf)) ∧ Fits w (env.bArg + (off + leaf)) ∧
  Fits w (l + 1) ∧
  iterationSafe update2AncStep Update2AncSafe w (env, l) wm.L leaf s1 ∧
  (l < wm.L → WMStepPosSafe w (wm, (l, pos)) s2)

private theorem update2LvlStep_realizes :
    Realizes .exact update2LvlStep
      (appendWords (appendWords (appendWords encWMWork encSeg2Env) wordWords)
        (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) Update2LvlSafe (fun x _ => x.1.1.1.L) := by
  unfold update2LvlStep
  realize [update2AncStep_realizes, wmStepPosProg_realizes]
  all_goals
    rcases h with ⟨hnv, hM, hA, hl1, hAnc, hStep⟩
    first | exact hnv | exact hM | exact hA | exact hl1 | exact hM.of_le (by omega) |
      exact hStep ‹_› | exact (iterationWork_zero _ _ _ _ _).le |
      (apply iterationSafe_map_wm
        (f := fun d' : ((((WMWork × Seg2Env) × ℕ) × (ℕ × ℕ)) × Unit) × Unit =>
          (d'.1.1.1.1.2, d'.1.1.2.1))
        update2AncStep Update2AncSafe; exact hAnc)

/-- Update `D[j] := newVal` in the `O(n log n)`-space geometric structure in `O(log² n)` memory
operations. -/
def update2Prog (x : Geom2Work × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let g2 := x.1
  let env : Seg2Env := ⟨g2.powL, g2.stride, g2.bMax, g2.bArg⟩
  let _ ← iterate update2LvlStep ((g2.wm, env), x.2.2) (g2.wm.L + 1) (0, x.2.1)
  pure 0

/-- Domain predicate for `update2Prog`. -/
def Update2Safe (w : ℕ) (x : Geom2Work × (ℕ × ℕ)) (s₀ : Memory.State) : Prop :=
  let g2 := x.1
  let env : Seg2Env := ⟨g2.powL, g2.stride, g2.bMax, g2.bArg⟩
  Fits w 0 ∧ Fits w (g2.wm.L + 1) ∧
  iterationSafe update2LvlStep Update2LvlSafe w ((g2.wm, env), x.2.2) (g2.wm.L + 1) (0, x.2.1) s₀

private theorem iterationWork_const_g2 {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (c : ℕ) (d : δ) (m : ℕ) (a : σ) (t : Memory.State) :
    iterationWork body (fun _ _ => c) d m a t = m * (c + 1) := by
  induction m generalizing a t with
  | zero => simp [iterationWork]
  | succ m ih => simp only [iterationWork, ih]; rw [Nat.succ_mul]; omega

/-- Word-RAM realization certificate for `update2Prog` (`work = (L + 1) * (L + 1)`). -/
theorem update2Prog_realizes :
    Realizes .exact update2Prog
      (appendWords encGeom2Work (appendWords wordWords wordWords)) wordWords
      Update2Safe (fun x _ => (x.1.wm.L + 1) * (x.1.wm.L + 1)) := by
  unfold update2Prog
  realize [update2LvlStep_realizes]
  all_goals
    rcases h with ⟨_h0, hL1, hit⟩
    first
    | exact hL1
    | exact (iterationWork_const_g2 update2LvlStep d.1.wm.L _ _ _ _).le
    | (apply iterationSafe_map_wm
        (f := fun d' : Geom2Work × (ℕ × ℕ) =>
          ((d'.1.wm, (⟨d'.1.powL, d'.1.stride, d'.1.bMax, d'.1.bArg⟩ : Seg2Env)), d'.2.2))
        update2LvlStep Update2LvlSafe; exact hit)


/-- **Correctness and `O(log² n)` complexity of `update2Prog`:** updating column `j < g2.wm.n`
to `newVal ≤ g2.wm.n` preserves `Geom2Valid` on `Function.update D j newVal`, preserves memory
outside `[g2.bMax, g2.bBuf)`, and uses `≤ (L + 1) * (5 * L + 8)` memory operations. -/
theorem update2Prog_spec {w : ℕ} (g2 : Geom2Work) (S : List ℕ) (D : ℕ → ℕ) (s₀ : Memory.State)
    (hv : Geom2Valid g2 S D s₀) {j newVal : ℕ} (hj : j < g2.wm.n) (hnv : newVal ≤ g2.wm.n)
    (hfit_fr : Fits w s₀.frontier) (hfit_pow : Fits w (2 ^ g2.wm.L)) (hfit1 : Fits w 1) :
    let p := update2Prog (g2, (j, newVal))
    let s' := (Memory.spec 0).clientState s₀ p
    Update2Safe w (g2, (j, newVal)) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ (g2.wm.L + 1) * (5 * g2.wm.L + 8) ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(g2.bMax ≤ a ∧ a < g2.bBuf) → s'.mem a = s₀.mem a) ∧
      Geom2Valid g2 S (Function.update D j newVal) s' := by
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hL_pos := hv.hWM.hL_pos; have hn_eq := hv.hWM.hn_eq; have hn_le_pow := hv.hWM.hn_le
  have hpowL := hv.hpowL; have hstride := hv.hstride
  have hfit2 : Fits w 2 := hfit_pow.of_le (by
    have : 2 ^ 1 ≤ 2 ^ g2.wm.L := Nat.pow_le_pow_right (by decide) hL_pos; omega)
  have hD'_le : ∀ c < g2.wm.n, Function.update D j newVal c ≤ g2.wm.n := fun c hc => by
    by_cases hcj : c = j
    · subst hcj; simp [hnv]
    · rw [Function.update_of_ne hcj]; exact hv.hD_le c hc
  have hmax_le' : ∀ l nd, segSubtreeMax g2.wm.L
      (geomVal g2.wm.L S (Function.update D j newVal) l) nd ≤ g2.wm.n + 1 := fun l nd => by
    rw [segSubtreeMax_le_iff]; intro pos _ _
    by_cases hlt : pos < S.length
    · rw [geomVal_of_lt hlt]
      have hcol_lt : ((wmLevel g2.wm.L S l)[pos]'(by rw [length_wmLevel]; exact hlt)).1 <
          g2.wm.n := by
        have hmem := List.getElem_mem (l := wmLevel g2.wm.L S l) (n := pos)
          (by rw [length_wmLevel]; exact hlt)
        have hmem0 := (wmLevel_perm g2.wm.L S l).mem_iff.mp hmem
        have hlt0 := List.mem_range.mp (List.of_mem_zip hmem0).1
        exact hn_eq ▸ hlt0
      have := hD'_le _ hcol_lt; omega
    · rw [geomVal_of_ge (by omega)]; omega
  let D' := Function.update D j newVal
  let env0 : Seg2Env := ⟨g2.powL, g2.stride, g2.bMax, g2.bArg⟩
  let uEnv := ((g2.wm, env0), newVal)
  let InvL : ℕ → ℕ × ℕ → Memory.State → Prop := fun rem st s =>
    st.1 + rem = g2.wm.L + 1 ∧
    s.frontier = s₀.frontier ∧
    (∀ a, ¬(g2.bMax ≤ a ∧ a < g2.bBuf) → s.mem a = s₀.mem a) ∧
    (st.1 ≤ g2.wm.L → ∃ hpos : st.2 < S.length,
      ((wmLevel g2.wm.L S st.1)[st.2]'(by rw [length_wmLevel]; exact hpos)).1 = j) ∧
    (∀ l < st.1, l ≤ g2.wm.L → ∀ node, 1 ≤ node → node < g2.stride →
      s.mem (g2.bMax + (l * g2.stride + node)) =
        segSubtreeMax g2.wm.L (geomVal g2.wm.L S D' l) node ∧
      (segSubtreeRange g2.wm.L node).1 ≤ s.mem (g2.bArg + (l * g2.stride + node)) ∧
      s.mem (g2.bArg + (l * g2.stride + node)) < (segSubtreeRange g2.wm.L node).2 ∧
      geomVal g2.wm.L S D' l (s.mem (g2.bArg + (l * g2.stride + node))) =
        segSubtreeMax g2.wm.L (geomVal g2.wm.L S D' l) node) ∧
    (∀ l, st.1 ≤ l → l ≤ g2.wm.L → ∀ node, 1 ≤ node → node < g2.stride →
      s.mem (g2.bMax + (l * g2.stride + node)) =
        segSubtreeMax g2.wm.L (geomVal g2.wm.L S D l) node ∧
      (segSubtreeRange g2.wm.L node).1 ≤ s.mem (g2.bArg + (l * g2.stride + node)) ∧
      s.mem (g2.bArg + (l * g2.stride + node)) < (segSubtreeRange g2.wm.L node).2 ∧
      geomVal g2.wm.L S D l (s.mem (g2.bArg + (l * g2.stride + node))) =
        segSubtreeMax g2.wm.L (geomVal g2.wm.L S D l) node)
  have hstepL : ∀ rem st s, InvL (rem + 1) st s →
      Update2LvlSafe w (uEnv, st) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (update2LvlStep (uEnv, st))) ∧
      memoryCost (update2LvlStep (uEnv, st)) s ≤ 5 * g2.wm.L + 8 ∧
      InvL rem ((Memory.spec 0).clientResult s (update2LvlStep (uEnv, st)))
               ((Memory.spec 0).clientState s (update2LvlStep (uEnv, st))) := by
    intro rem ⟨l, pos⟩ s ⟨hsum, hsfr, hframe, hcol_ex, hdone, htodo⟩
    dsimp only at hsum hcol_ex hdone htodo
    have hl_le : l ≤ g2.wm.L := by omega
    obtain ⟨hpos_lt, hcol⟩ := hcol_ex hl_le
    have hpos_pow : pos < g2.powL := by omega
    obtain ⟨hval_at, hval_ne⟩ := geomVal_update g2.wm.L S D l j newVal pos hpos_lt hcol
    have hmul_le : ∀ nd, nd < g2.stride → l * g2.stride + nd < (g2.wm.L + 1) * g2.stride :=
      fun nd hnd => by
        have h1 : (l + 1) * g2.stride ≤ (g2.wm.L + 1) * g2.stride :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hfr_n : g2.wm.n + 1 ≤ s.frontier := by
      have := hv.hWM.hfr; have := hv.hbMax; have := hv.hbArg; have := hv.hbBuf; have := hv.hfr
      have : 1 ≤ g2.stride := by have := Nat.two_pow_pos g2.wm.L; omega
      have : g2.stride ≤ (g2.wm.L + 1) * g2.stride := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hfr_pow : g2.powL ≤ s.frontier := by
      have := hv.hbMax; have := hv.hbArg; have := hv.hbBuf; have := hv.hfr
      have : g2.stride ≤ (g2.wm.L + 1) * g2.stride := Nat.le_mul_of_pos_left _ (by omega)
      omega
    set off := l * g2.stride
    set leaf := g2.powL + pos
    have hmul_leaf : off + leaf < (g2.wm.L + 1) * g2.stride := hmul_le leaf (by omega)
    have hne_MA_leaf : g2.bMax + (off + leaf) ≠ g2.bArg + (off + leaf) := by
      have := hv.hbArg; omega
    let s1 : Memory.State := ⟨Function.update (Function.update s.mem (g2.bMax + (off + leaf))
      (newVal + 1)) (g2.bArg + (off + leaf)) pos, s.frontier⟩
    -- Inner ancestor pull-up loop invariant
    let env : Seg2Env := ⟨g2.powL, g2.stride, g2.bMax, g2.bArg⟩
    let val' := geomVal g2.wm.L S D' l
    let InvA : ℕ → ℕ → Memory.State → Prop := fun remA cur t =>
      remA ≤ g2.wm.L ∧
      cur = leaf / 2 ^ (g2.wm.L - remA) ∧
      t.frontier = s₀.frontier ∧
      (∀ a, ¬(g2.bMax + off ≤ a ∧ a < g2.bMax + (l + 1) * g2.stride) →
        ¬(g2.bArg + off ≤ a ∧ a < g2.bArg + (l + 1) * g2.stride) → t.mem a = s.mem a) ∧
      (∀ nd, 1 ≤ nd → nd < g2.stride →
        (nd = leaf ∨
         nd ∈ (List.range (g2.wm.L - remA)).map (fun k => leaf / 2 ^ (k + 1)) ∨
         ¬((segSubtreeRange g2.wm.L nd).1 ≤ pos ∧ pos < (segSubtreeRange g2.wm.L nd).2)) →
        t.mem (g2.bMax + (off + nd)) = segSubtreeMax g2.wm.L val' nd ∧
        (segSubtreeRange g2.wm.L nd).1 ≤ t.mem (g2.bArg + (off + nd)) ∧
        t.mem (g2.bArg + (off + nd)) < (segSubtreeRange g2.wm.L nd).2 ∧
        val' (t.mem (g2.bArg + (off + nd))) = segSubtreeMax g2.wm.L val' nd)
    have hstepA : ∀ remA cur t, InvA (remA + 1) cur t →
        Update2AncSafe w ((env, l), cur) t ∧
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (update2AncStep ((env, l), cur))) ∧
        InvA remA ((Memory.spec 0).clientResult t (update2AncStep ((env, l), cur)))
                  ((Memory.spec 0).clientState t (update2AncStep ((env, l), cur))) := by
      intro remA cur t ⟨hremA, hcur, htfr, htframe, htok⟩
      set par := cur / 2
      have hpar_eq : par = leaf / 2 ^ (g2.wm.L - remA) := by
        simp only [par, hcur, Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
      have hpow_ge : 2 ^ remA ≤ par ∧ par < 2 ^ (remA + 1) := by
        have hpow_sp : 2 ^ g2.wm.L = 2 ^ remA * 2 ^ (g2.wm.L - remA) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hspan_pos : 0 < 2 ^ (g2.wm.L - remA) := Nat.two_pow_pos _
        have hlo : 2 ^ remA * 2 ^ (g2.wm.L - remA) ≤ leaf := by rw [← hpow_sp]; omega
        have hhi : leaf < 2 ^ (remA + 1) * 2 ^ (g2.wm.L - remA) := by
          rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, ← hpow_sp]; omega
        rw [hpar_eq]
        exact ⟨(Nat.le_div_iff_mul_le hspan_pos).mpr hlo,
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      have hpar1 : 1 ≤ par := le_trans Nat.one_le_two_pow hpow_ge.1
      have hpar2 : par < g2.powL := by
        have : 2 ^ (remA + 1) ≤ 2 ^ g2.wm.L := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hchild_ok : ∀ c, c = 2 * par ∨ c = 2 * par + 1 →
          c = leaf ∨ c ∈ (List.range (g2.wm.L - (remA + 1))).map (fun k => leaf / 2 ^ (k + 1)) ∨
          ¬((segSubtreeRange g2.wm.L c).1 ≤ pos ∧ pos < (segSubtreeRange g2.wm.L c).2) := by
        intro c hc
        by_cases hcc : c = cur
        · subst hcc
          rcases Nat.eq_zero_or_pos (g2.wm.L - (remA + 1)) with h0 | hpos_k
          · left; rw [hcur, h0, Nat.pow_zero, Nat.div_one]
          · right; left; simp only [List.mem_map, List.mem_range]
            exact ⟨g2.wm.L - (remA + 1) - 1, by omega, by
              rw [hcur]; congr 2; omega⟩
        · right; right
          -- Sibling `c ≠ cur` has disjoint subtree from `cur`, hence does not contain `pos`
          have hlog_c : Nat.log 2 c = Nat.log 2 par + 1 := by
            rcases hc with rfl | rfl
            · rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
            · apply le_antisymm
              · apply Nat.lt_succ_iff.mp; apply Nat.log_lt_of_lt_pow (by omega)
                have := Nat.lt_pow_succ_log_self (b := 2) (by decide) par; rw [Nat.pow_succ]; omega
              · apply Nat.le_log_of_pow_le (by decide)
                have := Nat.pow_log_le_self 2 (by omega : par ≠ 0); rw [Nat.pow_succ]; omega
          have hlog_par : Nat.log 2 par = remA := by
            apply le_antisymm
            · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hpow_ge.2)
            · exact Nat.le_log_of_pow_le (by decide) hpow_ge.1
          intro hin
          have hdiv_c : leaf / 2 ^ (g2.wm.L - Nat.log 2 c) = c := by
            rw [segSubtreeRange_eq_pair] at hin
            have hd : Nat.log 2 c ≤ g2.wm.L := by omega
            have hle : 2 ^ Nat.log 2 c ≤ c := Nat.pow_log_le_self 2 (by omega)
            have hsp : 0 < 2 ^ (g2.wm.L - Nat.log 2 c) := Nat.two_pow_pos _
            have hps : 2 ^ g2.wm.L = 2 ^ Nat.log 2 c * 2 ^ (g2.wm.L - Nat.log 2 c) := by
              rw [← pow_add, Nat.add_sub_of_le hd]
            have hm1 : c * 2 ^ (g2.wm.L - Nat.log 2 c) ≤ leaf := by
              have : (c - 2 ^ Nat.log 2 c) * 2 ^ (g2.wm.L - Nat.log 2 c) +
                  2 ^ Nat.log 2 c * 2 ^ (g2.wm.L - Nat.log 2 c) =
                  c * 2 ^ (g2.wm.L - Nat.log 2 c) := by
                rw [← Nat.add_mul, Nat.sub_add_cancel hle]
              dsimp only [leaf]; rw [hpowL, hps]; omega
            have hm2 : leaf < (c + 1) * 2 ^ (g2.wm.L - Nat.log 2 c) := by
              have : (c - 2 ^ Nat.log 2 c + 1) * 2 ^ (g2.wm.L - Nat.log 2 c) +
                  2 ^ Nat.log 2 c * 2 ^ (g2.wm.L - Nat.log 2 c) =
                  (c + 1) * 2 ^ (g2.wm.L - Nat.log 2 c) := by
                rw [← Nat.add_mul]; congr 1; omega
              dsimp only [leaf]; rw [hpowL, hps]; omega
            exact le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))
              ((Nat.le_div_iff_mul_le hsp).mpr hm1)
          have hsub_eq : g2.wm.L - Nat.log 2 c = g2.wm.L - (remA + 1) := by omega
          rw [hsub_eq, ← hcur] at hdiv_c
          exact hcc hdiv_c.symm
      have hc0 := htok (2 * par) (by omega) (by omega) (hchild_ok _ (Or.inl rfl))
      have hc1 := htok (2 * par + 1) (by omega) (by omega) (hchild_ok _ (Or.inr rfl))
      have hfit_ch : ∀ c, c = 2 * par ∨ c = 2 * par + 1 →
          Fits w (t.mem (g2.bMax + (off + c))) ∧ Fits w (t.mem (g2.bArg + (off + c))) := by
        rintro c (rfl | rfl)
        · have hr := segSubtreeRange_hi_le g2.wm.L (2 * par) (by omega) (by omega)
          exact ⟨hfit_fr.of_le (by rw [hc0.1]; exact (hmax_le' l _).trans (by omega)),
            hfit_fr.of_le (by omega)⟩
        · have hr := segSubtreeRange_hi_le g2.wm.L (2 * par + 1) (by omega) (by omega)
          exact ⟨hfit_fr.of_le (by rw [hc1.1]; exact (hmax_le' l _).trans (by omega)),
            hfit_fr.of_le (by omega)⟩
      obtain ⟨hsP, hvP, _, hresP, hfrP, hframeP, hMaxP, hArg1, hArg2, hArg3⟩ :=
        pullNode2Prog_spec (w := w) env g2.wm.L val' t hl_le hpowL hstride hv.hbArg
          (by dsimp only [env]; rw [htfr]; have := hv.hbBuf; have := hv.hfr; omega)
          hpar1 hpar2 (htfr.symm ▸ hfit_fr) hfit_ch hc0 hc1
      refine ⟨⟨hfit2, hsP⟩, hvP, ?_⟩
      unfold update2AncStep; dsimp only
      rw [hresP]; dsimp only [InvA]
      have hblk_end : (l + 1) * g2.stride = off + g2.stride := by rw [Nat.add_mul, Nat.one_mul]
      refine ⟨by omega, hpar_eq, hfrP.trans htfr, fun a h1 h2 => ?_, fun nd hnd1 hnd2 hcase => ?_⟩
      · rw [hframeP a (by dsimp only [env]; omega) (by dsimp only [env]; omega)]
        exact htframe a h1 h2
      · by_cases hnp : nd = par
        · subst hnp; exact ⟨hMaxP, hArg1, hArg2, hArg3⟩
        · have hneM : g2.bMax + (off + nd) ≠ g2.bMax + (off + par) := by omega
          have hneA : g2.bArg + (off + nd) ≠ g2.bArg + (off + par) := by omega
          have hneMA1 : g2.bMax + (off + nd) ≠ g2.bArg + (off + par) := by
            have := hmul_le nd hnd2; have := hv.hbArg; omega
          have hneMA2 : g2.bArg + (off + nd) ≠ g2.bMax + (off + par) := by
            have := hmul_le par (by omega); have := hv.hbArg; omega
          rw [hframeP _ hneM hneMA1, hframeP _ hneMA2 hneA]
          apply htok nd hnd1 hnd2
          rcases hcase with rfl | hmem | hnot
          · exact Or.inl rfl
          · right; left
            simp only [List.mem_map, List.mem_range] at hmem ⊢
            obtain ⟨k, hk, rfl⟩ := hmem
            by_cases htop : k = g2.wm.L - (remA + 1)
            · subst htop
              have heq : leaf / 2 ^ (g2.wm.L - (remA + 1) + 1) = par := by
                rw [hpar_eq]; congr 2; omega
              exact absurd heq hnp
            · exact ⟨k, by omega, rfl⟩
          · exact Or.inr (Or.inr hnot)
    have hinitA : InvA g2.wm.L leaf s1 := by
      have hblk_end : (l + 1) * g2.stride = off + g2.stride := by rw [Nat.add_mul, Nat.one_mul]
      refine ⟨le_rfl, by simp, hsfr, fun a h1 h2 => ?_, fun nd hnd1 hnd2 hcase => ?_⟩
      · dsimp only [s1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      · rcases hcase with rfl | hmem | hnot
        · dsimp only [s1]
          rw [Function.update_of_ne hne_MA_leaf, Function.update_self, Function.update_self]
          have hpow_l : leaf = 2 ^ g2.wm.L + pos := by dsimp only [leaf]; rw [hpowL]
          rw [hpow_l, segSubtreeMax_leaf g2.wm.L val' (by omega),
            segSubtreeRange_leaf g2.wm.L pos (by omega)]
          exact ⟨hval_at.symm, le_rfl, Nat.lt_succ_self _, rfl⟩
        · simp at hmem
        · have hne_nd : nd ≠ leaf := by
            intro heq; subst heq; apply hnot
            have hpow_l : leaf = 2 ^ g2.wm.L + pos := by dsimp only [leaf]; rw [hpowL]
            rw [hpow_l, segSubtreeRange_leaf g2.wm.L pos (by omega)]
            exact ⟨le_rfl, Nat.lt_succ_self _⟩
          have hsameM : s1.mem (g2.bMax + (off + nd)) = s.mem (g2.bMax + (off + nd)) := by
            dsimp only [s1]
            have := hmul_le nd hnd2; have := hv.hbArg
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          have hsameA : s1.mem (g2.bArg + (off + nd)) = s.mem (g2.bArg + (off + nd)) := by
            dsimp only [s1]
            have := hmul_le leaf (by omega); have := hv.hbArg
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          rw [hsameM, hsameA]
          obtain ⟨hm, ha1, ha2, ha3⟩ := htodo l le_rfl hl_le nd hnd1 hnd2
          have hmax_eq : segSubtreeMax g2.wm.L val' nd =
              segSubtreeMax g2.wm.L (geomVal g2.wm.L S D l) nd :=
            segSubtreeMax_congr_of_not_mem g2.wm.L _ _ nd pos hnot hval_ne
          rw [hmax_eq, hm]
          exact ⟨rfl, ha1, ha2, by dsimp only [val', off]; rw [hval_ne _ (by omega), ha3]⟩
    have hsA := iterationSafe_of_stepInv update2AncStep Update2AncSafe w (env, l) InvA
      (fun remA cur t hI => let h := hstepA remA cur t hI; ⟨h.1, h.2.2⟩) hinitA
    have hvA := validHistory_iterate_wm update2AncStep w (env, l) InvA
      (fun remA cur t hI => (hstepA remA cur t hI).2) g2.wm.L leaf s1 hinitA
    have hmcA : memoryCost (iterate update2AncStep (env, l) g2.wm.L leaf) s1 ≤ 5 * g2.wm.L := by
      refine memoryCost_iterate_le_of update2AncStep 5 (env, l) (fun cur t => ?_) g2.wm.L leaf s1
      unfold update2AncStep; dsimp only
      exact memoryCost_pullNode2Prog_le _ _
    obtain ⟨_, _, hfrA, hframeA, hokA⟩ :=
      iterate_invariant_of update2AncStep (env, l) InvA
        (fun remA cur t hI => (hstepA remA cur t hI).2.2) hinitA
    set s2 := (Memory.spec 0).clientState s1 (iterate update2AncStep (env, l) g2.wm.L leaf)
    have hokA_all : ∀ nd, 1 ≤ nd → nd < g2.stride →
        s2.mem (g2.bMax + (off + nd)) = segSubtreeMax g2.wm.L val' nd ∧
        (segSubtreeRange g2.wm.L nd).1 ≤ s2.mem (g2.bArg + (off + nd)) ∧
        s2.mem (g2.bArg + (off + nd)) < (segSubtreeRange g2.wm.L nd).2 ∧
        val' (s2.mem (g2.bArg + (off + nd))) = segSubtreeMax g2.wm.L val' nd := by
      intro nd hnd1 hnd2
      apply hokA nd hnd1 hnd2
      by_cases hin : (segSubtreeRange g2.wm.L nd).1 ≤ pos ∧ pos < (segSubtreeRange g2.wm.L nd).2
      · by_cases hlf : nd = leaf
        · exact Or.inl hlf
        · right; left
          have hnd_lt : nd < g2.powL := by
            by_contra hge
            have hnp : nd = 2 ^ g2.wm.L + (nd - 2 ^ g2.wm.L) := by omega
            rw [hnp, segSubtreeRange_leaf g2.wm.L _ (by omega)] at hin
            exact hlf (by omega)
          have hdp : Nat.log 2 nd < g2.wm.L := Nat.log_lt_of_lt_pow (by omega) (by omega)
          simp only [Nat.sub_zero, List.mem_map, List.mem_range]
          refine ⟨g2.wm.L - Nat.log 2 nd - 1, by omega, ?_⟩
          rw [show g2.wm.L - Nat.log 2 nd - 1 + 1 = g2.wm.L - Nat.log 2 nd by omega]
          rw [segSubtreeRange_eq_pair] at hin
          have hle : 2 ^ Nat.log 2 nd ≤ nd := Nat.pow_log_le_self 2 (by omega)
          have hsp : 0 < 2 ^ (g2.wm.L - Nat.log 2 nd) := Nat.two_pow_pos _
          have hps : 2 ^ g2.wm.L = 2 ^ Nat.log 2 nd * 2 ^ (g2.wm.L - Nat.log 2 nd) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          have hm1 : nd * 2 ^ (g2.wm.L - Nat.log 2 nd) ≤ leaf := by
            have : (nd - 2 ^ Nat.log 2 nd) * 2 ^ (g2.wm.L - Nat.log 2 nd) +
                2 ^ Nat.log 2 nd * 2 ^ (g2.wm.L - Nat.log 2 nd) =
                nd * 2 ^ (g2.wm.L - Nat.log 2 nd) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hle]
            dsimp only [leaf]; rw [hpowL, hps]; omega
          have hm2 : leaf < (nd + 1) * 2 ^ (g2.wm.L - Nat.log 2 nd) := by
            have : (nd - 2 ^ Nat.log 2 nd + 1) * 2 ^ (g2.wm.L - Nat.log 2 nd) +
                2 ^ Nat.log 2 nd * 2 ^ (g2.wm.L - Nat.log 2 nd) =
                (nd + 1) * 2 ^ (g2.wm.L - Nat.log 2 nd) := by
              rw [← Nat.add_mul]; congr 1; omega
            dsimp only [leaf]; rw [hpowL, hps]; omega
          exact le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))
            ((Nat.le_div_iff_mul_le hsp).mpr hm1)
      · exact Or.inr (Or.inr hin)
    have hblk_end : (l + 1) * g2.stride = off + g2.stride := by rw [Nat.add_mul, Nat.one_mul]
    have hs2_frame : ∀ a, ¬(g2.bMax ≤ a ∧ a < g2.bBuf) → s2.mem a = s₀.mem a := fun a ha => by
      have h1 : (l + 1) * g2.stride ≤ (g2.wm.L + 1) * g2.stride := Nat.mul_le_mul_right _ (by omega)
      have := hv.hbArg; have := hv.hbBuf
      rw [hframeA a (by omega) (by omega)]; exact hframe a ha
    have hv_wm_s2 : WMValid g2.wm S s2 :=
      hv.hWM.of_frame (by rw [hfrA]) fun a h1 h2 =>
        hs2_frame a (by have := hv.hbMax; omega)
    have hstep_wm : ∀ hl_lt : l < g2.wm.L,
        WMStepPosSafe w (g2.wm, (l, pos)) s2 ∧
        (Memory.spec w).ValidHistory s2
          ((Memory.spec w).clientHistory s2 (wmStepPosProg (g2.wm, (l, pos)))) ∧
        memoryCost (wmStepPosProg (g2.wm, (l, pos))) s2 ≤ 6 ∧
        (Memory.spec 0).clientState s2 (wmStepPosProg (g2.wm, (l, pos))) = s2 ∧
        (Memory.spec 0).clientResult s2 (wmStepPosProg (g2.wm, (l, pos))) =
          wmStep g2.wm.L S l pos := fun hl_lt =>
      wmStepPosProg_spec g2.wm S s2 hv_wm_s2 hl_lt (by omega) (hfrA.symm ▸ hfit_fr) hfit_pow
    have hsafe : Update2LvlSafe w (uEnv, (l, pos)) s := by
      dsimp only [Update2LvlSafe, uEnv, env0]
      have := hv.hbArg; have := hv.hbBuf; have := hv.hfr
      exact ⟨hfit_fr.of_le (by omega), hfit_fr.of_le (by omega), hfit_fr.of_le (by omega),
        hfit_fr.of_le (by omega), hsA, fun hl_lt => (hstep_wm hl_lt).1⟩
    have hvh : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (update2LvlStep (uEnv, (l, pos)))) := by
      unfold update2LvlStep; dsimp only [uEnv, env0]
      have := hv.hbArg; have := hv.hbBuf; have := hv.hfr
      refine validHistory_write_bind (by omega) (hfit_fr.of_le (by omega))
        (validHistory_write_bind (by dsimp only; omega) (hfit_fr.of_le (by omega))
          (validHistory_bind_step hvA ?_))
      exact validHistory_ite
        (fun hl_lt => validHistory_bind_step (hstep_wm hl_lt).2.1 (validHistory_pure w _ _))
        (fun _ => validHistory_pure w _ _)
    have hmc : memoryCost (update2LvlStep (uEnv, (l, pos))) s ≤ 5 * g2.wm.L + 8 := by
      unfold update2LvlStep; dsimp only [uEnv, env0]
      rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind',
        memoryCost_write, clientState_write, memoryCost_bind']
      have htail : memoryCost
          (if l < g2.wm.L then do let nxt ← wmStepPosProg (g2.wm, (l, pos)); pure (l + 1, nxt)
           else pure (l + 1, pos)) s2 ≤ 6 := by
        split_ifs with hl_lt
        · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact (hstep_wm hl_lt).2.2.1
        · rw [memoryCost_pure]; decide
      exact le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add hmcA htail) 1) 1)
        (by omega)
    have hst_end : (Memory.spec 0).clientState s (update2LvlStep (uEnv, (l, pos))) =
      s2 := by
      unfold update2LvlStep; dsimp only [uEnv, env0]
      rw [clientState_bind, clientState_write, clientState_bind, clientState_write,
        clientState_bind]
      split_ifs with hl_lt
      · rw [clientState_bind, (hstep_wm hl_lt).2.2.2.1, clientState_pure]
      · rw [clientState_pure]
    have hres_end : (Memory.spec 0).clientResult s (update2LvlStep (uEnv, (l, pos))) =
        (l + 1, if l < g2.wm.L then wmStep g2.wm.L S l pos else pos) := by
      unfold update2LvlStep; dsimp only [uEnv, env0]
      rw [clientResult_bind, clientState_write, clientResult_bind, clientState_write,
        clientResult_bind]
      split_ifs with hl_lt
      · rw [clientResult_bind, (hstep_wm hl_lt).2.2.2.2, clientResult_pure]
      · rw [clientResult_pure]
    refine ⟨hsafe, hvh, hmc, ?_⟩
    rw [hst_end, hres_end]; dsimp only [InvL]
    refine ⟨by omega, hfrA, hs2_frame, ?_, ?_, ?_⟩
    · intro hl1
      rw [ite_eq_left (by omega)]
      refine ⟨wmStep_lt g2.wm.L S l hpos_lt, ?_⟩
      rw [wmLevel_getElem_wmStep g2.wm.L S l hpos_lt, hcol]
    · intro l' hl'1 hl'2 nd hnd1 hnd2
      by_cases hll : l' = l
      · subst hll; exact hokA_all nd hnd1 hnd2
      · have hl'_lt : (l' + 1) * g2.stride ≤ off := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hl'_lt
        have hl'_tot : (l' + 1) * g2.stride ≤ (g2.wm.L + 1) * g2.stride :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hl'_tot
        have hl_tot : (l + 1) * g2.stride ≤ (g2.wm.L + 1) * g2.stride :=
          Nat.mul_le_mul_right _ (by omega)
        have := hv.hbArg
        dsimp only [off] at hl'_lt
        rw [hframeA _ (by dsimp only [off]; omega) (by dsimp only [off]; omega),
          hframeA _ (by dsimp only [off]; omega) (by dsimp only [off]; omega)]
        exact hdone l' (by omega) hl'2 nd hnd1 hnd2
    · intro l' hl'1 hl'2 nd hnd1 hnd2
      have hge : (l + 1) * g2.stride ≤ l' * g2.stride := Nat.mul_le_mul_right _ hl'1
      have := hv.hbArg
      have hm' : l' * g2.stride + nd < (g2.wm.L + 1) * g2.stride := by
        have h1 : (l' + 1) * g2.stride ≤ (g2.wm.L + 1) * g2.stride :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      rw [hframeA _ (by omega) (by omega), hframeA _ (by omega) (by omega)]
      exact htodo l' (by omega) hl'2 nd hnd1 hnd2
  have hinitL : InvL (g2.wm.L + 1) (0, j) s₀ := by
    refine ⟨Nat.zero_add _, rfl, fun _ _ => rfl,
      fun _ => ⟨by omega, by rw [wmLevel_zero_getElem _ _ (by omega)]⟩,
      fun _ h => by omega, fun l _ hl nd hn1 hn2 => ⟨hv.hMax l hl nd hn1 hn2,
        hv.hArg l hl nd hn1 hn2⟩⟩
  have hsL := iterationSafe_of_stepInv update2LvlStep Update2LvlSafe w uEnv InvL
    (fun rem st s hI => let h := hstepL rem st s hI; ⟨h.1, h.2.2.2⟩) hinitL
  have hvL := validHistory_iterate_wm update2LvlStep w uEnv InvL
    (fun rem st s hI => let h := hstepL rem st s hI; ⟨h.2.1, h.2.2.2⟩)
    (g2.wm.L + 1) (0, j) s₀ hinitL
  have hmcL : ∀ rem st s, InvL rem st s →
      memoryCost (iterate update2LvlStep uEnv rem st) s ≤ rem * (5 * g2.wm.L + 8) := by
    intro rem; induction rem with
    | zero => intro _ _ _; simp [iterate]
    | succ rem ih =>
      intro st s hI; obtain ⟨_, _, hmc1, hI'⟩ := hstepL rem st s hI
      change memoryCost (update2LvlStep (uEnv, st) >>=
        iterate update2LvlStep uEnv rem) s ≤ _
      rw [memoryCost_bind']; have h2 := ih _ _ hI'; rw [Nat.succ_mul]; omega
  obtain ⟨hsumF, hfrF, hframeF, _, hdoneF, _⟩ :=
    iterate_invariant_of update2LvlStep uEnv InvL
      (fun rem st s hI => (hstepL rem st s hI).2.2.2) hinitL
  have hlvlF : ((Memory.spec 0).clientResult s₀
      (iterate update2LvlStep uEnv (g2.wm.L + 1) (0, j))).1 = g2.wm.L + 1 := by omega
  rw [hlvlF] at hdoneF
  have hst_all : (Memory.spec 0).clientState s₀ (update2Prog (g2, (j, newVal))) =
      (Memory.spec 0).clientState s₀
        (iterate update2LvlStep uEnv (g2.wm.L + 1) (0, j)) := by
    unfold update2Prog; rw [clientState_bind, clientState_pure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Update2Safe]
    have := hv.hfr; have := hv.hbBuf; have := hv.hbArg; have := hv.hbMax
    exact ⟨hfit0, hfit_fr.of_le (by omega), hsL⟩
  · unfold update2Prog; exact validHistory_bind_step hvL (validHistory_pure w _ _)
  · unfold update2Prog; rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    exact hmcL _ _ _ hinitL
  · rw [hst_all, hfrF]
  · intro a ha; rw [hst_all]; exact hframeF a ha
  · rw [hst_all]
    refine ⟨hv.hWM.of_frame (by rw [hfrF]) (fun a h1 h2 =>
      hframeF a (by have := hv.hbMax; omega)),
      hv.hpowL, hv.hstride, hv.hbMax, hv.hbArg, hv.hbBuf, by rw [hfrF]; exact hv.hfr,
      hD'_le, fun l hl nd hn1 hn2 => (hdoneF l (by omega) hl nd hn1 hn2).1,
      fun l hl nd hn1 hn2 => (hdoneF l (by omega) hl nd hn1 hn2).2⟩

/-! ## `O(log² n)` 5-Sided Orthogonal Range Witness Query (`query5Sided2Prog`) -/


private def checkNode2Prog (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × (ℕ × Hit2)) : Memory.Prog Hit2 := do
  let env := x.1.1
  let lvl := x.1.2.1
  let yPref := x.1.2.2.1
  let ell := x.1.2.2.2
  let node := x.2.1
  let hit := x.2.2
  if hit.found = 0 then
    let m ← Memory.read (env.bMax + (lvl * env.stride + node))
    if ell + 1 ≤ m then
      let pos ← Memory.read (env.bArg + (lvl * env.stride + node))
      pure ⟨1, lvl, pos, yPref⟩
    else pure hit
  else pure hit

private abbrev CheckNode2Safe (w : ℕ) (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × (ℕ × Hit2))
    (_ : Memory.State) : Prop :=
  x.2.2.found = 0 →
    Fits w 1 ∧ Fits w (x.1.2.2.2 + 1) ∧
    Fits w (x.1.1.bMax + (x.1.2.1 * x.1.1.stride + x.2.1)) ∧
    Fits w (x.1.1.bArg + (x.1.2.1 * x.1.1.stride + x.2.1))

private theorem checkNode2Prog_realizes :
    Realizes .exact checkNode2Prog
      (appendWords (appendWords encSeg2Env (appendWords wordWords
        (appendWords wordWords wordWords))) (appendWords wordWords encHit2))
      encHit2 CheckNode2Safe (fun _ _ => 0) := by
  unfold checkNode2Prog
  realize
  all_goals
    rcases h ‹_› with ⟨h1, hel, hM, hA⟩
    first | exact h1 | exact hel | exact hM | exact hA

private theorem clientState_checkNode2Prog (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × (ℕ × Hit2))
    (s : Memory.State) : (Memory.spec 0).clientState s (checkNode2Prog x) = s := by
  unfold checkNode2Prog; dsimp only
  split_ifs
  · rw [clientState_bind, clientState_read, clientResult_read]
    split_ifs <;> rfl
  · rfl

private def checkOptNode2Prog (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2)) :
    Memory.Prog Hit2 :=
  if x.2.1.1 = 1 then
    checkNode2Prog (x.1, (x.2.1.2, x.2.2))
  else pure x.2.2

private abbrev CheckOptNode2Safe (w : ℕ) (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2))
    (s : Memory.State) : Prop :=
  Fits w 1 ∧ (x.2.1.1 = 1 → CheckNode2Safe w (x.1, (x.2.1.2, x.2.2)) s)

private theorem checkOptNode2Prog_realizes :
    Realizes .exact checkOptNode2Prog
      (appendWords (appendWords encSeg2Env (appendWords wordWords
        (appendWords wordWords wordWords)))
        (appendWords (appendWords wordWords wordWords) encHit2))
      encHit2 CheckOptNode2Safe (fun _ _ => 0) := by
  unfold checkOptNode2Prog
  realize [checkNode2Prog_realizes]
  all_goals
    first | exact h.1 | exact h.2 ‹_›

private theorem clientState_checkOptNode2Prog
    (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2)) (s : Memory.State) :
    (Memory.spec 0).clientState s (checkOptNode2Prog x) = s := by
  unfold checkOptNode2Prog; dsimp only
  split_ifs
  · exact clientState_checkNode2Prog _ _
  · rfl

private def segScan2Step (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2)) :
    Memory.Prog ((ℕ × ℕ) × Hit2) := do
  let l := x.2.1.1
  let r := x.2.1.2
  let hit := x.2.2
  if l < r then
    let lOdd := l % 2
    let rOdd := r % 2
    let hit1 ← checkOptNode2Prog (x.1, ((lOdd, l), hit))
    let l1 := l + lOdd
    let r1 := r - rOdd
    let hit2 ← checkOptNode2Prog (x.1, ((rOdd, r1), hit1))
    pure ((l1 / 2, r1 / 2), hit2)
  else
    pure ((l, r), hit)

private abbrev SegScan2Safe (w : ℕ) (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2))
    (s : Memory.State) : Prop :=
  let l := x.2.1.1
  let r := x.2.1.2
  let hit := x.2.2
  l < r →
    let lOdd := l % 2
    let rOdd := r % 2
    let hit1 := (Memory.spec 0).clientResult s (checkOptNode2Prog (x.1, ((lOdd, l), hit)))
    Fits w 2 ∧ Fits w (l + lOdd) ∧ rOdd ≤ r ∧
    CheckOptNode2Safe w (x.1, ((lOdd, l), hit)) s ∧
    CheckOptNode2Safe w (x.1, ((rOdd, r - rOdd), hit1)) s

private theorem segScan2Step_realizes :
    Realizes .exact segScan2Step
      (appendWords (appendWords encSeg2Env (appendWords wordWords
        (appendWords wordWords wordWords)))
        (appendWords (appendWords wordWords wordWords) encHit2))
      (appendWords (appendWords wordWords wordWords) encHit2)
      SegScan2Safe (fun _ _ => 0) := by
  unfold segScan2Step
  realize [checkOptNode2Prog_realizes]
  all_goals
    rcases h ‹_› with ⟨h2, hl1, hr1, hC1, hC2⟩
    try rw [clientState_checkOptNode2Prog]
    first | exact Nat.succ_ne_zero 1 | exact h2 | exact hl1 | exact hr1 | exact hC1 | exact hC2

private theorem clientState_segScan2Step (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × ((ℕ × ℕ) × Hit2))
    (s : Memory.State) : (Memory.spec 0).clientState s (segScan2Step x) = s := by
  unfold segScan2Step; dsimp only
  split_ifs
  · rw [clientState_bind, clientState_checkOptNode2Prog, clientState_bind,
      clientState_checkOptNode2Prog, clientState_pure]
  · rfl

private def rangeScan2Step (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × (ℕ × Hit2)) :
    Memory.Prog (ℕ × Hit2) := do
  let env := x.1.1
  let bBuf := x.1.2.1
  let L := x.1.2.2.1
  let ell := x.1.2.2.2
  let k := x.2.1
  let hit := x.2.2
  let off := k + k
  let base := bBuf + off + off
  let lvl ← Memory.read base
  let sp ← Memory.read (base + 1)
  let ep ← Memory.read (base + 2)
  let yPref ← Memory.read (base + 3)
  let res ← iterate segScan2Step (env, (lvl, (yPref, ell))) (L + 1)
    ((env.powL + sp, env.powL + ep), hit)
  pure (k + 1, res.2)

private abbrev RangeScan2Safe (w : ℕ) (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × (ℕ × Hit2))
    (s : Memory.State) : Prop :=
  let env := x.1.1
  let bBuf := x.1.2.1
  let L := x.1.2.2.1
  let ell := x.1.2.2.2
  let k := x.2.1
  let hit := x.2.2
  let base := bBuf + 4 * k
  let lvl := s.mem base
  let sp := s.mem (base + 1)
  let ep := s.mem (base + 2)
  let yPref := s.mem (base + 3)
  Fits w (base + 3) ∧ Fits w (env.powL + sp) ∧ Fits w (env.powL + ep) ∧
  Fits w (L + 1) ∧ Fits w (k + 1) ∧
  iterationSafe segScan2Step SegScan2Safe w (env, (lvl, (yPref, ell))) (L + 1)
    ((env.powL + sp, env.powL + ep), hit) s

private theorem rangeScan2Step_realizes :
    Realizes .exact rangeScan2Step
      (appendWords (appendWords encSeg2Env (appendWords wordWords
        (appendWords wordWords wordWords))) (appendWords wordWords encHit2))
      (appendWords wordWords encHit2) RangeScan2Safe (fun x _ => x.1.2.2.1 + 1) := by
  unfold rangeScan2Step
  realize [segScan2Step_realizes]
  all_goals
    rcases h with ⟨hb, hsp, hep, hL1, hk1, hit⟩
    have h4 : d.1.2.1 + (d.2.1 + d.2.1) + (d.2.1 + d.2.1) = d.1.2.1 + 4 * d.2.1 := by omega
    rw [h4] at *
    first | exact hb | exact hsp | exact hep | exact hL1 | exact hk1 |
      exact hb.of_le (by omega) | exact (iterationWork_zero _ _ _ _ _).le |
      (apply iterationSafe_map_wm
        (f := fun d' : (((((Seg2Env × (ℕ × (ℕ × ℕ))) × (ℕ × Hit2)) × ℕ) × ℕ) × ℕ) × ℕ =>
          (d'.1.1.1.1.1.1, (d'.1.1.1.2, (d'.2, d'.1.1.1.1.1.2.2.2))))
        segScan2Step SegScan2Safe; exact hit)

private theorem clientState_rangeScan2Step (x : (Seg2Env × (ℕ × (ℕ × ℕ))) × (ℕ × Hit2))
    (s : Memory.State) : (Memory.spec 0).clientState s (rangeScan2Step x) = s := by
  have hit_st : ∀ env n a t,
      (Memory.spec 0).clientState t (iterate segScan2Step env n a) = t := by
    intro env n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro a t
      change (Memory.spec 0).clientState t (segScan2Step (env, a) >>= iterate segScan2Step env n) =
        t
      rw [clientState_bind, clientState_segScan2Step, ih]
  unfold rangeScan2Step; dsimp only
  rw [clientState_bind, clientState_read, clientState_bind, clientState_read,
    clientState_bind, clientState_read, clientState_bind, clientState_read,
    clientState_bind, hit_st, clientState_pure]

/-- Answer a 5-sided orthogonal range witness query `[q.x1, q.x2) × [q.y1, q.y2) × [q.ell, ∞)`
on `g2` in `O(log² n)` memory operations, returning `(1, S[j])` if a point exists and `(0, 0)`
otherwise. -/
def query5Sided2Prog (x : Geom2Work × GeomQuery) : Memory.Prog (ℕ × ℕ) := do
  let g2 := x.1
  let q := x.2
  let env : Seg2Env := ⟨g2.powL, g2.stride, g2.bMax, g2.bArg⟩
  let cnt ← wmDecompProg (g2.wm, ⟨g2.bBuf, q.x1, q.x2, q.y1, q.y2⟩)
  let res ← iterate rangeScan2Step (env, (g2.bBuf, (g2.wm.L, q.ell))) cnt (0, ⟨0, 0, 0, 0⟩)
  let hit := res.2
  if hit.found = 1 then
    let tr ← wmTrackDownProg (g2.wm, (hit.hitLvl, hit.hitPos))
    let sh := g2.wm.L - hit.hitLvl
    pure (1, (hit.hitPref <<< sh) + tr.2)
  else
    pure (0, 0)

/-- Domain predicate for `query5Sided2Prog`. -/
def Query5Sided2Safe (w : ℕ) (x : Geom2Work × GeomQuery) (s₀ : Memory.State) : Prop :=
  let g2 := x.1
  let q := x.2
  let env : Seg2Env := ⟨g2.powL, g2.stride, g2.bMax, g2.bArg⟩
  let dq : WMDecompQuery := ⟨g2.bBuf, q.x1, q.x2, q.y1, q.y2⟩
  let cnt := (Memory.spec 0).clientResult s₀ (wmDecompProg (g2.wm, dq))
  let s1 := (Memory.spec 0).clientState s₀ (wmDecompProg (g2.wm, dq))
  let res := (Memory.spec 0).clientResult s1
    (iterate rangeScan2Step (env, (g2.bBuf, (g2.wm.L, q.ell))) cnt (0, ⟨0, 0, 0, 0⟩))
  let hit := res.2
  Fits w 0 ∧ Fits w 1 ∧ cnt ≤ 2 * g2.wm.L ∧
  WMDecompSafe w (g2.wm, dq) s₀ ∧
  iterationSafe rangeScan2Step RangeScan2Safe w (env, (g2.bBuf, (g2.wm.L, q.ell))) cnt
    (0, ⟨0, 0, 0, 0⟩) s1 ∧
  (hit.found = 1 →
    WMTrackDownSafe w (g2.wm, (hit.hitLvl, hit.hitPos)) s1 ∧
    hit.hitLvl ≤ g2.wm.L ∧
    Fits w ((hit.hitPref <<< (g2.wm.L - hit.hitLvl)) +
      ((Memory.spec 0).clientResult s1 (wmTrackDownProg (g2.wm, (hit.hitLvl, hit.hitPos)))).2))

/-- Word-RAM realization certificate for `query5Sided2Prog`
(`work = 2 * L * (L + 2) = O(log² n)`). -/
theorem query5Sided2Prog_realizes :
    Realizes .exact query5Sided2Prog (appendWords encGeom2Work encGeomQuery)
      (appendWords wordWords wordWords) Query5Sided2Safe
      (fun x _ => 2 * x.1.wm.L * (x.1.wm.L + 2)) := by
  unfold query5Sided2Prog
  realize [wmDecompProg_realizes, rangeScan2Step_realizes, wmTrackDownProg_realizes]
  all_goals
    rcases h with ⟨_h0, h1, hcnt, hDec, hScan, hHit⟩
    have hstScan : ∀ env n a t,
        (Memory.spec 0).clientState t (iterate rangeScan2Step env n a) = t := by
      intro env n; induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro a t
        change (Memory.spec 0).clientState t
          (rangeScan2Step (env, a) >>= iterate rangeScan2Step env n) = t
        rw [clientState_bind, clientState_rangeScan2Step, ih]
    try rw [hstScan] at *
    first | exact h1 | exact hDec | exact (hHit ‹_›).1 | exact (hHit ‹_›).2.1 |
      exact (hHit ‹_›).2.2 |
      (rw [iterationWork_const_g2 (c := d.1.wm.L + 1)]; exact Nat.mul_le_mul_right _ hcnt) |
      (apply iterationSafe_map_wm
        (f := fun d' : (Geom2Work × GeomQuery) × ℕ =>
          ((⟨d'.1.1.powL, d'.1.1.stride, d'.1.1.bMax, d'.1.1.bArg⟩ : Seg2Env),
            (d'.1.1.bBuf, (d'.1.1.wm.L, d'.1.2.ell))))
        rangeScan2Step RangeScan2Safe; exact hScan)

/-- **End-to-end correctness and `O(log² n)` complexity of `query5Sided2Prog`:**
1. uses `≤ 8 * L² + 48 * L + 8` memory operations and preserves `Geom2Valid g2 S D`;
2. returns `(1, s)` iff `∃ j < n, q.x1 ≤ j < q.x2 ∧ S[j] = s ∧ q.y1 ≤ s < q.y2 ∧ q.ell ≤ D j`;
3. returns `(0, 0)` iff no such `j` exists. -/
theorem query5Sided2Prog_spec {w : ℕ} (g2 : Geom2Work) (S : List ℕ) (D : ℕ → ℕ)
    (q : GeomQuery) (s₀ : Memory.State) (hv : Geom2Valid g2 S D s₀)
    (hx1 : q.x1 ≤ q.x2) (hx2 : q.x2 ≤ g2.wm.n) (hy2 : q.y2 ≤ 2 ^ g2.wm.L)
    (hell : q.ell ≤ g2.wm.n)
    (hfit_fr : Fits w s₀.frontier) (hfit_pow : Fits w (2 ^ g2.wm.L))
    (hfit_2 : Fits w 2) :
    let p := query5Sided2Prog (g2, q)
    let res := (Memory.spec 0).clientResult s₀ p
    let s' := (Memory.spec 0).clientState s₀ p
    Query5Sided2Safe w (g2, q) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 8 * g2.wm.L * g2.wm.L + 48 * g2.wm.L + 8 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(g2.bBuf ≤ a ∧ a < g2.bBuf + 8 * g2.wm.L) → s'.mem a = s₀.mem a) ∧
      Geom2Valid g2 S D s' ∧
      (res.1 = 0 ∨ res.1 = 1) ∧
      (res.1 = 1 →
        ∃ (j : ℕ) (hj : j < S.length), q.x1 ≤ j ∧ j < q.x2 ∧ S[j] = res.2 ∧
          q.y1 ≤ res.2 ∧ res.2 < q.y2 ∧ q.ell ≤ D j) ∧
      ((∃ (j : ℕ) (hj : j < S.length), q.x1 ≤ j ∧ j < q.x2 ∧
          q.y1 ≤ S[j] ∧ S[j] < q.y2 ∧ q.ell ≤ D j) → res.1 = 1) := by
  have hfit1 : Fits w 1 := hfit_2.of_le (by decide)
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hL_pos := hv.hWM.hL_pos; have hn_eq := hv.hWM.hn_eq; have hn_le_pow := hv.hWM.hn_le
  have hpowL := hv.hpowL; have hstride := hv.hstride
  let env0 : Seg2Env := ⟨g2.powL, g2.stride, g2.bMax, g2.bArg⟩
  let rEnv := (env0, (g2.bBuf, (g2.wm.L, q.ell)))
  have hfr_n : g2.wm.n + 1 ≤ s₀.frontier := by
    have := hv.hWM.hfr; have := hv.hbMax; have := hv.hbArg; have := hv.hbBuf; have := hv.hfr
    have : 1 ≤ g2.stride := by have := Nat.two_pow_pos g2.wm.L; omega
    have : g2.stride ≤ (g2.wm.L + 1) * g2.stride := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Step 1: wmDecompProg
  let dq : WMDecompQuery := ⟨g2.bBuf, q.x1, q.x2, q.y1, q.y2⟩
  obtain ⟨hsDec, hvDec, hmcDec, hfrDec, hframeDec, hcnt_le, hdecomp_mem⟩ :=
    wmDecompProg_spec g2.wm S dq s₀ hv.hWM hv.hfr
      (Or.inl (by dsimp only [dq]; have := hv.hbMax; have := hv.hbArg; have := hv.hbBuf; omega))
      hx1 hx2 hy2 hfit_fr hfit_pow hfit1
  set cnt := (Memory.spec 0).clientResult s₀ (wmDecompProg (g2.wm, dq))
  set s1 := (Memory.spec 0).clientState s₀ (wmDecompProg (g2.wm, dq))
  have hv1 : Geom2Valid g2 S D s1 :=
    hv.of_frame (by rw [hfrDec]) fun a h1 h2 => hframeDec a (by dsimp only [dq]; omega)
  obtain ⟨hval_decomp, _, hcov_decomp⟩ :=
    wmRangeDecomp_spec g2.wm.L hL_pos S hv.hWM.hS_lt hx1 (by rw [hn_eq]; exact hx2) hy2
  -- Valid witness predicate on `Hit2`
  let HitOk (hit : Hit2) : Prop :=
    (hit.found = 0 ∨ hit.found = 1) ∧
    (hit.found = 1 →
      ∃ r ∈ wmRangeDecomp g2.wm.L S q.x1 q.x2 q.y1 q.y2,
        hit.hitLvl = r.level ∧ hit.hitPref = r.yPrefix ∧
        r.sp ≤ hit.hitPos ∧ hit.hitPos < r.ep ∧
        q.ell + 1 ≤ geomVal g2.wm.L S D r.level hit.hitPos)
  -- Helper: checkNode2Prog specification
  have hcheck_spec : ∀ (r : WMRange), r ∈ wmRangeDecomp g2.wm.L S q.x1 q.x2 q.y1 q.y2 →
      ∀ node, 1 ≤ node → node < g2.stride →
      r.sp ≤ (segSubtreeRange g2.wm.L node).1 → (segSubtreeRange g2.wm.L node).2 ≤ r.ep →
      ∀ hit, HitOk hit →
      CheckNode2Safe w ((env0, (r.level, (r.yPrefix, q.ell))), (node, hit)) s1 ∧
      (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
        (checkNode2Prog ((env0, (r.level, (r.yPrefix, q.ell))), (node, hit)))) ∧
      memoryCost (checkNode2Prog ((env0, (r.level, (r.yPrefix, q.ell))), (node, hit))) s1 ≤ 2 ∧
      let hit' := (Memory.spec 0).clientResult s1
        (checkNode2Prog ((env0, (r.level, (r.yPrefix, q.ell))), (node, hit)))
      HitOk hit' ∧
      (hit.found = 1 → hit' = hit) ∧
      ((∃ pos, (segSubtreeRange g2.wm.L node).1 ≤ pos ∧ pos < (segSubtreeRange g2.wm.L node).2 ∧
          q.ell + 1 ≤ geomVal g2.wm.L S D r.level pos) → hit'.found = 1) := by
    intro r hr_mem node hn1 hn2 hsub1 hsub2 hit ⟨hf_bin, hf_ok⟩
    have hrv := hval_decomp r hr_mem
    have hmul : r.level * g2.stride + node < (g2.wm.L + 1) * g2.stride := by
      have h1 : (r.level + 1) * g2.stride ≤ (g2.wm.L + 1) * g2.stride :=
        Nat.mul_le_mul_right _ (by have := hrv.level_le; omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have haddrM : g2.bMax + (r.level * g2.stride + node) < s1.frontier := by
      have := hv1.hbArg; have := hv1.hbBuf; have := hv1.hfr; omega
    have haddrA : g2.bArg + (r.level * g2.stride + node) < s1.frontier := by
      have := hv1.hbBuf; have := hv1.hfr; omega
    have hM_eq := hv1.hMax r.level hrv.level_le node hn1 hn2
    obtain ⟨hA1, hA2, hA3⟩ := hv1.hArg r.level hrv.level_le node hn1 hn2
    refine ⟨fun _ => by
      dsimp only [CheckNode2Safe, env0]
      exact ⟨hfit1, hfit_fr.of_le (by omega), hfit_fr.of_le (by rw [← hfrDec]; omega),
        hfit_fr.of_le (by rw [← hfrDec]; omega)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · unfold checkNode2Prog; dsimp only [env0]
      exact validHistory_ite
        (fun _ => validHistory_read_bind haddrM (validHistory_ite
          (fun _ => validHistory_read_bind haddrA (validHistory_pure w _ _))
          (fun _ => validHistory_pure w _ _)))
        (fun _ => validHistory_pure w _ _)
    · unfold checkNode2Prog; dsimp only [env0]
      exact memoryCost_ite_le
        (memoryCost_read_bind_le (k := 1) fun _ _ =>
          memoryCost_ite_le
            (memoryCost_read_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
            (by rw [memoryCost_pure]; decide))
        (by rw [memoryCost_pure]; decide)
    · unfold checkNode2Prog; dsimp only [env0]
      by_cases hf0 : hit.found = 0
      · rw [ite_eq_left hf0, clientResult_bind, clientState_read, clientResult_read]
        by_cases hge : q.ell + 1 ≤ s1.mem (g2.bMax + (r.level * g2.stride + node))
        · rw [ite_eq_left hge, clientResult_bind, clientState_read, clientResult_read,
            clientResult_pure]
          refine ⟨Or.inr rfl, fun _ => ⟨r, hr_mem, rfl, rfl,
            by dsimp only; omega, by dsimp only; omega, ?_⟩⟩
          rw [hA3, ← hM_eq]; exact hge
        · rw [ite_eq_right hge, clientResult_pure]
          exact ⟨hf_bin, hf_ok⟩
      · rw [ite_eq_right hf0, clientResult_pure]
        exact ⟨hf_bin, hf_ok⟩
    · intro hf1; unfold checkNode2Prog; dsimp only [env0]
      rw [ite_eq_right (by omega), clientResult_pure]
    · rintro ⟨pos, hp1, hp2, hge⟩
      unfold checkNode2Prog; dsimp only [env0]
      by_cases hf0 : hit.found = 0
      · rw [ite_eq_left hf0, clientResult_bind, clientState_read, clientResult_read]
        have hle_max : q.ell + 1 ≤ s1.mem (g2.bMax + (r.level * g2.stride + node)) := by
          rw [hM_eq]; exact le_trans hge (le_segSubtreeMax g2.wm.L _ node pos hp1 hp2)
        rw [ite_eq_left hle_max, clientResult_bind, clientState_read, clientResult_read,
          clientResult_pure]
      · rw [ite_eq_right hf0, clientResult_pure]; omega
  -- Helper: scanning one canonical `WMRange` across `L + 1` bottom-up segment-tree steps
  have hseg_spec : ∀ (r : WMRange), r ∈ wmRangeDecomp g2.wm.L S q.x1 q.x2 q.y1 q.y2 →
      ∀ hit0, HitOk hit0 →
      let envS := (env0, (r.level, (r.yPrefix, q.ell)))
      let pS := iterate segScan2Step envS (g2.wm.L + 1) ((g2.powL + r.sp, g2.powL + r.ep), hit0)
      iterationSafe segScan2Step SegScan2Safe w envS (g2.wm.L + 1)
        ((g2.powL + r.sp, g2.powL + r.ep), hit0) s1 ∧
      (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1 pS) ∧
      memoryCost pS s1 ≤ 4 * (g2.wm.L + 1) ∧
      (Memory.spec 0).clientState s1 pS = s1 ∧
      let hit' := ((Memory.spec 0).clientResult s1 pS).2
      HitOk hit' ∧
      (hit0.found = 1 → hit' = hit0) ∧
      ((∃ pos, r.sp ≤ pos ∧ pos < r.ep ∧ q.ell + 1 ≤ geomVal g2.wm.L S D r.level pos) →
        hit'.found = 1) := by
    intro r hr_mem hit0 hhit0
    have hrv := hval_decomp r hr_mem
    have hep_pow : r.ep ≤ g2.powL := by have := hrv.ep_le; omega
    have hsp_ep : r.sp ≤ r.ep := hrv.sp_le_ep
    let envS := (env0, (r.level, (r.yPrefix, q.ell)))
    let InvS : ℕ → ((ℕ × ℕ) × Hit2) → Memory.State → Prop := fun rem st t =>
      t = s1 ∧ rem ≤ g2.wm.L + 1 ∧
      HitOk st.2 ∧ (hit0.found = 1 → st.2 = hit0) ∧
      (rem = 0 →
        (∃ pos, r.sp ≤ pos ∧ pos < r.ep ∧ q.ell + 1 ≤ geomVal g2.wm.L S D r.level pos) →
        st.2.found = 1) ∧
      (∀ d, rem = d + 1 →
        (st.1.1 = st.1.2 ∧
          ∀ pos, r.sp ≤ pos → pos < r.ep →
            q.ell + 1 ≤ geomVal g2.wm.L S D r.level pos → st.2.found = 1) ∨
        (2 ^ d ≤ st.1.1 ∧ st.1.1 ≤ st.1.2 ∧ st.1.2 ≤ 2 ^ (d + 1) ∧
          r.sp ≤ (st.1.1 - 2 ^ d) * 2 ^ (g2.wm.L - d) ∧
          (st.1.2 - 2 ^ d) * 2 ^ (g2.wm.L - d) ≤ r.ep ∧
          (∀ pos, r.sp ≤ pos → pos < r.ep →
            ¬((st.1.1 - 2 ^ d) * 2 ^ (g2.wm.L - d) ≤ pos ∧
              pos < (st.1.2 - 2 ^ d) * 2 ^ (g2.wm.L - d)) →
            q.ell + 1 ≤ geomVal g2.wm.L S D r.level pos → st.2.found = 1)))
    have hstepS : ∀ rem st t, InvS (rem + 1) st t →
        SegScan2Safe w (envS, st) t ∧
        (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (segScan2Step (envS, st))) ∧
        memoryCost (segScan2Step (envS, st)) t ≤ 4 ∧
        InvS rem ((Memory.spec 0).clientResult t (segScan2Step (envS, st)))
                 ((Memory.spec 0).clientState t (segScan2Step (envS, st))) := by
      intro rem ⟨⟨l, rr⟩, hit⟩ t ⟨ht, hrem_le, hhit, hkeep, _, hinvD⟩
      rcases ht with rfl
      dsimp only at hhit hkeep hinvD
      rcases hinvD rem rfl with ⟨heq, hall⟩ | ⟨hl1, hlr, hr2, hsp_lo, hep_hi, hcov_out⟩
      · have hlt : ¬l < rr := by omega
        refine ⟨fun h => absurd h hlt,
          by unfold segScan2Step; dsimp only; rw [ite_eq_right hlt]; exact validHistory_pure w _ _,
          by unfold segScan2Step; dsimp only; rw [ite_eq_right hlt, memoryCost_pure]; decide, ?_⟩
        have hres_eq : (Memory.spec 0).clientResult s1 (segScan2Step (envS, ((l, rr), hit))) =
            ((l, rr), hit) := by
          unfold segScan2Step; dsimp only; rw [ite_eq_right hlt, clientResult_pure]
        rw [clientState_segScan2Step, hres_eq]; dsimp only [InvS]
        exact ⟨rfl, by omega, hhit, hkeep, fun _ ⟨pos, hp1, hp2, hge⟩ => hall pos hp1 hp2 hge,
          fun _ _ => Or.inl ⟨heq, hall⟩⟩
      have hnode_rng : ∀ x, 2 ^ rem ≤ x → x < 2 ^ (rem + 1) →
          segSubtreeRange g2.wm.L x =
            ((x - 2 ^ rem) * 2 ^ (g2.wm.L - rem), (x - 2 ^ rem + 1) * 2 ^ (g2.wm.L - rem)) ∧
          1 ≤ x ∧ x < g2.stride := by
        intro x hx1 hx2
        have hpd : 0 < 2 ^ rem := Nat.two_pow_pos rem
        have hlogx : Nat.log 2 x = rem := le_antisymm
          (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hx2))
          (Nat.le_log_of_pow_le (by decide) hx1)
        have hx_hi : x < g2.stride := by
          have : 2 ^ (rem + 1) ≤ 2 ^ (g2.wm.L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at this; omega
        exact ⟨by rw [segSubtreeRange_eq_pair, hlogx], by omega, hx_hi⟩
      by_cases hlt : l < rr
      · let lOdd := l % 2
        let rOdd := rr % 2
        let l1 := l + lOdd
        let r1 := rr - rOdd
        have hl1_2 : 2 * (l1 / 2) = l1 := by dsimp only [l1, lOdd]; omega
        have hr1_2 : 2 * (r1 / 2) = r1 := by dsimp only [r1, rOdd]; omega
        have hl1_le_r1 : l1 ≤ r1 := by dsimp only [l1, r1, lOdd, rOdd]; omega
        have hmul_l : (l - 2 ^ rem) * 2 ^ (g2.wm.L - rem) ≤
            (l1 - 2 ^ rem) * 2 ^ (g2.wm.L - rem) :=
          Nat.mul_le_mul_right _ (by dsimp only [l1, lOdd]; omega)
        have hmul_r : (r1 - 2 ^ rem) * 2 ^ (g2.wm.L - rem) ≤
            (rr - 2 ^ rem) * 2 ^ (g2.wm.L - rem) :=
          Nat.mul_le_mul_right _ (by dsimp only [r1, rOdd]; omega)
        have hmul_lr : (l1 - 2 ^ rem) * 2 ^ (g2.wm.L - rem) ≤
            (r1 - 2 ^ rem) * 2 ^ (g2.wm.L - rem) := Nat.mul_le_mul_right _ (by omega)
        have hchkL : CheckOptNode2Safe w (envS, ((lOdd, l), hit)) s1 ∧
            (Memory.spec w).ValidHistory s1
              ((Memory.spec w).clientHistory s1 (checkOptNode2Prog (envS, ((lOdd, l), hit)))) ∧
            memoryCost (checkOptNode2Prog (envS, ((lOdd, l), hit))) s1 ≤ 2 ∧
            let hit1 := (Memory.spec 0).clientResult s1 (checkOptNode2Prog (envS, ((lOdd, l), hit)))
            HitOk hit1 ∧ (hit.found = 1 → hit1 = hit) ∧
            (lOdd = 1 → (∃ pos, (l - 2 ^ rem) * 2 ^ (g2.wm.L - rem) ≤ pos ∧
              pos < (l1 - 2 ^ rem) * 2 ^ (g2.wm.L - rem) ∧
              q.ell + 1 ≤ geomVal g2.wm.L S D r.level pos) → hit1.found = 1) := by
          by_cases ho : lOdd = 1
          · obtain ⟨hrng, hx1', hx2'⟩ := hnode_rng l hl1 (by omega)
            have hsub1 : r.sp ≤ (segSubtreeRange g2.wm.L l).1 := by rw [hrng]; exact hsp_lo
            have hsub2 : (segSubtreeRange g2.wm.L l).2 ≤ r.ep := by
              rw [hrng]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hep_hi
            obtain ⟨hsC, hvC, hmcC, hokC, hkC, hwC⟩ :=
              hcheck_spec r hr_mem l hx1' hx2' hsub1 hsub2 hit hhit
            unfold checkOptNode2Prog; dsimp only; rw [ite_eq_left ho]
            exact ⟨⟨hfit1, fun _ => hsC⟩, hvC, hmcC, hokC, hkC, fun _ ⟨pos, hp1, hp2, hge⟩ =>
              hwC ⟨pos, by rw [hrng]; exact hp1, by
                rw [hrng]; dsimp only
                have h1 : l - 2 ^ rem + 1 = l1 - 2 ^ rem := by dsimp only [l1, lOdd] at *; omega
                rw [h1]; exact hp2, hge⟩⟩
          · unfold checkOptNode2Prog; dsimp only; rw [ite_eq_right ho]
            exact ⟨⟨hfit1, fun h => absurd h ho⟩, validHistory_pure w _ _,
              by rw [memoryCost_pure]; decide, hhit, fun _ => rfl, fun h => absurd h ho⟩
        set hit1 := (Memory.spec 0).clientResult s1 (checkOptNode2Prog (envS, ((lOdd, l), hit)))
        have hchkR : CheckOptNode2Safe w (envS, ((rOdd, r1), hit1)) s1 ∧
            (Memory.spec w).ValidHistory s1
              ((Memory.spec w).clientHistory s1 (checkOptNode2Prog (envS, ((rOdd, r1), hit1)))) ∧
            memoryCost (checkOptNode2Prog (envS, ((rOdd, r1), hit1))) s1 ≤ 2 ∧
            let hit2 := (Memory.spec 0).clientResult s1
              (checkOptNode2Prog (envS, ((rOdd, r1), hit1)))
            HitOk hit2 ∧ (hit1.found = 1 → hit2 = hit1) ∧
            (rOdd = 1 → (∃ pos, (r1 - 2 ^ rem) * 2 ^ (g2.wm.L - rem) ≤ pos ∧
              pos < (rr - 2 ^ rem) * 2 ^ (g2.wm.L - rem) ∧
              q.ell + 1 ≤ geomVal g2.wm.L S D r.level pos) → hit2.found = 1) := by
          by_cases ho : rOdd = 1
          · obtain ⟨hrng, hx1', hx2'⟩ :=
              hnode_rng r1 (by dsimp only [r1]; rw [ho]; omega)
                (by dsimp only [r1]; rw [ho]; omega)
            have hsub1 : r.sp ≤ (segSubtreeRange g2.wm.L r1).1 := by
              rw [hrng]; exact le_trans hsp_lo
                (Nat.mul_le_mul_right _ (by dsimp only [r1, rOdd] at *; omega))
            have hsub2 : (segSubtreeRange g2.wm.L r1).2 ≤ r.ep := by
              rw [hrng]; dsimp only
              have h1 : r1 - 2 ^ rem + 1 = rr - 2 ^ rem := by dsimp only [r1, rOdd] at *; omega
              rw [h1]; exact hep_hi
            obtain ⟨hsC, hvC, hmcC, hokC, hkC, hwC⟩ :=
              hcheck_spec r hr_mem r1 hx1' hx2' hsub1 hsub2 hit1 hchkL.2.2.2.1
            unfold checkOptNode2Prog; dsimp only; rw [ite_eq_left ho]
            exact ⟨⟨hfit1, fun _ => hsC⟩, hvC, hmcC, hokC, hkC, fun _ ⟨pos, hp1, hp2, hge⟩ =>
              hwC ⟨pos, by rw [hrng]; exact hp1, by
                rw [hrng]; dsimp only
                have h1 : r1 - 2 ^ rem + 1 = rr - 2 ^ rem := by dsimp only [r1, rOdd] at *; omega
                rw [h1]; exact hp2, hge⟩⟩
          · unfold checkOptNode2Prog; dsimp only; rw [ite_eq_right ho]
            exact ⟨⟨hfit1, fun h => absurd h ho⟩, validHistory_pure w _ _,
              by rw [memoryCost_pure]; decide, hchkL.2.2.2.1, fun _ => rfl, fun h => absurd h ho⟩
        set hit2 := (Memory.spec 0).clientResult s1 (checkOptNode2Prog (envS, ((rOdd, r1), hit1)))
        have hst_eq : (Memory.spec 0).clientState s1 (segScan2Step (envS, ((l, rr), hit))) = s1 :=
          clientState_segScan2Step _ _
        have hres_eq : (Memory.spec 0).clientResult s1 (segScan2Step (envS, ((l, rr), hit))) =
            ((l1 / 2, r1 / 2), hit2) := by
          unfold segScan2Step; dsimp only; rw [ite_eq_left hlt, clientResult_bind,
            clientState_checkOptNode2Prog, clientResult_bind, clientState_checkOptNode2Prog,
            clientResult_pure]
        have hcov_mid : ∀ pos, r.sp ≤ pos → pos < r.ep →
            ¬((l1 - 2 ^ rem) * 2 ^ (g2.wm.L - rem) ≤ pos ∧
              pos < (r1 - 2 ^ rem) * 2 ^ (g2.wm.L - rem)) →
            q.ell + 1 ≤ geomVal g2.wm.L S D r.level pos → hit2.found = 1 := by
          intro pos hp1 hp2 hnot hge
          by_cases hin0 : (l - 2 ^ rem) * 2 ^ (g2.wm.L - rem) ≤ pos ∧
              pos < (rr - 2 ^ rem) * 2 ^ (g2.wm.L - rem)
          · by_cases hleft : pos < (l1 - 2 ^ rem) * 2 ^ (g2.wm.L - rem)
            · have ho : lOdd = 1 := by
                by_contra hne
                have h1 : l1 = l := by dsimp only [l1, lOdd] at *; omega
                rw [h1] at hleft; omega
              have hf1 := hchkL.2.2.2.2.2 ho ⟨pos, hin0.1, hleft, hge⟩
              rw [hchkR.2.2.2.2.1 hf1]; exact hf1
            · have hright : (r1 - 2 ^ rem) * 2 ^ (g2.wm.L - rem) ≤ pos := by omega
              have ho : rOdd = 1 := by
                by_contra hne
                have h0 : rr % 2 = 0 := by
                  have := Nat.mod_lt rr (by decide : 0 < 2); dsimp only [rOdd] at hne; omega
                have h1 : r1 = rr := by dsimp only [r1, rOdd]; rw [h0, Nat.sub_zero]
                rw [h1] at hright; omega
              exact hchkR.2.2.2.2.2 ho ⟨pos, hright, hin0.2, hge⟩
          · have hf0 := hcov_out pos hp1 hp2 hin0 hge
            have hf1 : hit1.found = 1 := by rw [hchkL.2.2.2.2.1 hf0]; exact hf0
            rw [hchkR.2.2.2.2.1 hf1]; exact hf1
        have hfit_l1 : Fits w l1 := by
          have : 2 ^ (rem + 1) ≤ 2 ^ (g2.wm.L + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          have hst_fr : g2.stride ≤ s₀.frontier := by
            have := hv.hbArg; have := hv.hbBuf; have := hv.hfr
            have : g2.stride ≤ (g2.wm.L + 1) * g2.stride := Nat.le_mul_of_pos_left _ (by omega)
            omega
          rw [Nat.pow_succ] at this
          exact hfit_fr.of_le (by dsimp only [l1, lOdd]; omega)
        refine ⟨fun _ => ⟨hfit_2, hfit_l1, by dsimp only [rOdd]; omega, hchkL.1, hchkR.1⟩,
          ?_, ?_, ?_⟩
        · unfold segScan2Step; dsimp only; rw [ite_eq_left hlt]
          refine validHistory_bind_step hchkL.2.1 ?_; rw [clientState_checkOptNode2Prog]
          refine validHistory_bind_step hchkR.2.1 ?_; rw [clientState_checkOptNode2Prog]
          exact validHistory_pure w _ _
        · unfold segScan2Step; dsimp only; rw [ite_eq_left hlt, memoryCost_bind',
            clientState_checkOptNode2Prog, memoryCost_bind', clientState_checkOptNode2Prog,
            memoryCost_pure]
          exact le_trans (Nat.add_le_add hchkL.2.2.1 (Nat.add_le_add_right hchkR.2.2.1 0))
            (by decide)
        · rw [hst_eq, hres_eq]; dsimp only [InvS]
          refine ⟨rfl, by omega, hchkR.2.2.2.1, fun hf0 => by
            have h1 := hkeep hf0
            rw [hchkR.2.2.2.2.1 (by rw [hchkL.2.2.2.2.1 (by rw [h1]; exact hf0), h1]; exact hf0),
              hchkL.2.2.2.2.1 (by rw [h1]; exact hf0), h1], ?_, ?_⟩
          · intro hrem0 ⟨pos, hp1, hp2, hge⟩
            subst hrem0
            have hl1_eq : l1 = 2 := by dsimp only [l1, lOdd]; omega
            have hr1_eq : r1 = 2 := by dsimp only [r1, rOdd]; omega
            exact hcov_mid pos hp1 hp2 (by rw [hl1_eq, hr1_eq]; omega) hge
          · intro d hd
            right
            have hpow_d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
            have hpow_L : 2 ^ (g2.wm.L - d) = 2 * 2 ^ (g2.wm.L - (d + 1)) := by
              have : g2.wm.L - d = (g2.wm.L - (d + 1)) + 1 := by omega
              rw [this, Nat.pow_succ, Nat.mul_comm]
            have hmul_l' : (l1 / 2 - 2 ^ d) * 2 ^ (g2.wm.L - d) =
                (l1 - 2 ^ (d + 1)) * 2 ^ (g2.wm.L - (d + 1)) := by
              have h1 : (l1 / 2 - 2 ^ d) * 2 ^ (g2.wm.L - d) =
                  2 * (l1 / 2 - 2 ^ d) * 2 ^ (g2.wm.L - (d + 1)) := by rw [hpow_L]; ring
              rw [h1, Nat.mul_sub, ← hpow_d, hl1_2]
            have hmul_r' : (r1 / 2 - 2 ^ d) * 2 ^ (g2.wm.L - d) =
                (r1 - 2 ^ (d + 1)) * 2 ^ (g2.wm.L - (d + 1)) := by
              have h1 : (r1 / 2 - 2 ^ d) * 2 ^ (g2.wm.L - d) =
                  2 * (r1 / 2 - 2 ^ d) * 2 ^ (g2.wm.L - (d + 1)) := by rw [hpow_L]; ring
              rw [h1, Nat.mul_sub, ← hpow_d, hr1_2]
            have hr2' : rr ≤ 2 * 2 ^ (d + 1) := by
              have : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ]; ring
              rw [hd] at hr2; omega
            refine ⟨by rw [hd] at hl1; dsimp only [l1, lOdd]; omega,
              Nat.div_le_div_right hl1_le_r1,
              by dsimp only [r1, rOdd]; omega,
              by rw [hmul_l', ← hd]; omega, by rw [hmul_r', ← hd]; omega,
              fun pos hp1 hp2 hnot hge => hcov_mid pos hp1 hp2
                (by rw [hd, ← hmul_l', ← hmul_r']; exact hnot) hge⟩
      · have heq : l = rr := by omega
        have hall : ∀ pos, r.sp ≤ pos → pos < r.ep →
            q.ell + 1 ≤ geomVal g2.wm.L S D r.level pos → hit.found = 1 :=
          fun pos hp1 hp2 hge => hcov_out pos hp1 hp2 (by rw [heq]; omega) hge
        refine ⟨fun h => absurd h hlt,
          by unfold segScan2Step; dsimp only; rw [ite_eq_right hlt]; exact validHistory_pure w _ _,
          by unfold segScan2Step; dsimp only; rw [ite_eq_right hlt, memoryCost_pure]; decide, ?_⟩
        have hres_eq : (Memory.spec 0).clientResult s1 (segScan2Step (envS, ((l, rr), hit))) =
            ((l, rr), hit) := by
          unfold segScan2Step; dsimp only; rw [ite_eq_right hlt, clientResult_pure]
        rw [clientState_segScan2Step, hres_eq]; dsimp only [InvS]
        exact ⟨rfl, by omega, hhit, hkeep, fun _ ⟨pos, hp1, hp2, hge⟩ => hall pos hp1 hp2 hge,
          fun _ _ => Or.inl ⟨heq, hall⟩⟩
    have hinitS : InvS (g2.wm.L + 1) ((g2.powL + r.sp, g2.powL + r.ep), hit0) s1 := by
      refine ⟨rfl, le_rfl, hhit0, fun _ => rfl, fun h => by omega, fun d hd => Or.inr ?_⟩
      have hd_eq : d = g2.wm.L := by omega
      subst hd_eq
      have hsub1 : (g2.powL + r.sp - 2 ^ g2.wm.L) * 2 ^ (g2.wm.L - g2.wm.L) = r.sp := by
        rw [hpowL, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, Nat.mul_one]
      have hsub2 : (g2.powL + r.ep - 2 ^ g2.wm.L) * 2 ^ (g2.wm.L - g2.wm.L) = r.ep := by
        rw [hpowL, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, Nat.mul_one]
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; rw [Nat.pow_succ]; omega,
        by dsimp only; rw [hsub1], by dsimp only; rw [hsub2],
        fun pos hp1 hp2 hnot _ => by dsimp only at hnot; rw [hsub1, hsub2] at hnot; omega⟩
    have hsS := iterationSafe_of_stepInv segScan2Step SegScan2Safe w envS InvS
      (fun rem st t hI => let h := hstepS rem st t hI; ⟨h.1, h.2.2.2⟩) hinitS
    have hvS := validHistory_iterate_wm segScan2Step w envS InvS
      (fun rem st t hI => let h := hstepS rem st t hI; ⟨h.2.1, h.2.2.2⟩)
      (g2.wm.L + 1) ((g2.powL + r.sp, g2.powL + r.ep), hit0) s1 hinitS
    have hmcS : ∀ rem st t, InvS rem st t →
        memoryCost (iterate segScan2Step envS rem st) t ≤ 4 * rem := by
      intro rem; induction rem with
      | zero => intro _ _ _; simp [iterate]
      | succ rem ih =>
        intro st t hI; obtain ⟨_, _, hmc1, hI'⟩ := hstepS rem st t hI
        change memoryCost (segScan2Step (envS, st) >>= iterate segScan2Step envS rem) t ≤ _
        rw [memoryCost_bind']; have h2 := ih _ _ hI'; omega
    obtain ⟨hstF, _, hokF, hkeepF, hcovF, _⟩ :=
      iterate_invariant_of segScan2Step envS InvS
        (fun rem st t hI => (hstepS rem st t hI).2.2.2) hinitS
    exact ⟨hsS, hvS, hmcS _ _ _ hinitS, hstF, hokF, hkeepF, hcovF rfl⟩
  -- Step 2: outer range-scan loop over all `cnt` canonical `WMRange`s in `g2.bBuf`
  let InvR : ℕ → ℕ × Hit2 → Memory.State → Prop := fun rem st t =>
    t = s1 ∧ st.1 + rem = cnt ∧ HitOk st.2 ∧
    (∀ k < st.1,
      let r := readWMRange s1.mem g2.bBuf k
      ∀ pos, r.sp ≤ pos → pos < r.ep →
        q.ell + 1 ≤ geomVal g2.wm.L S D r.level pos → st.2.found = 1)
  have hstepR : ∀ rem st t, InvR (rem + 1) st t →
      RangeScan2Safe w (rEnv, st) t ∧
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (rangeScan2Step (rEnv, st))) ∧
      memoryCost (rangeScan2Step (rEnv, st)) t ≤ 4 * g2.wm.L + 8 ∧
      InvR rem ((Memory.spec 0).clientResult t (rangeScan2Step (rEnv, st)))
               ((Memory.spec 0).clientState t (rangeScan2Step (rEnv, st))) := by
    intro rem ⟨k, hit⟩ t ⟨ht, hsum, hhit, hprev⟩
    rcases ht with rfl
    dsimp only at hsum hhit hprev
    have hk_lt : k < cnt := by omega
    set r := readWMRange s1.mem g2.bBuf k
    have hr_mem : r ∈ wmRangeDecomp g2.wm.L S q.x1 q.x2 q.y1 q.y2 :=
      (hdecomp_mem r).mpr ⟨k, hk_lt, rfl⟩
    have hrv := hval_decomp r hr_mem
    have hep_pow : r.ep ≤ g2.powL := by have := hrv.ep_le; omega
    have hsp_pow : r.sp ≤ g2.powL := le_trans hrv.sp_le_ep hep_pow
    have hst_fr : g2.stride ≤ s₀.frontier := by
      have := hv.hbArg; have := hv.hbBuf; have := hv.hfr
      have : g2.stride ≤ (g2.wm.L + 1) * g2.stride := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hbase_fr : g2.bBuf + 4 * k + 3 < s1.frontier := by rw [hfrDec]; have := hv.hfr; omega
    have hbase_eq : g2.bBuf + (k + k) + (k + k) = g2.bBuf + 4 * k := by omega
    obtain ⟨hsSeg, hvSeg, hmcSeg, hstSeg, hokSeg, hkeepSeg, hcovSeg⟩ := hseg_spec r hr_mem hit hhit
    have hsafeR : RangeScan2Safe w (rEnv, (k, hit)) s1 := by
      dsimp only [RangeScan2Safe, rEnv, env0]
      have hsp_eq : s1.mem (g2.bBuf + 4 * k + 1) = r.sp := rfl
      have hep_eq : s1.mem (g2.bBuf + 4 * k + 2) = r.ep := rfl
      refine ⟨hfit_fr.of_le (by rw [← hfrDec]; omega),
        hfit_fr.of_le (by rw [hsp_eq]; omega),
        hfit_fr.of_le (by rw [hep_eq]; omega),
        hfit_fr.of_le (by have := hv.hfr; omega),
        hfit_fr.of_le (by have := hv.hfr; omega), ?_⟩
      exact hsSeg
    have hvhR : (Memory.spec w).ValidHistory s1
        ((Memory.spec w).clientHistory s1 (rangeScan2Step (rEnv, (k, hit)))) := by
      unfold rangeScan2Step; dsimp only [rEnv, env0]; rw [hbase_eq]
      exact validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
        (validHistory_read_bind (by omega) (validHistory_read_bind (by omega)
          (validHistory_bind_step hvSeg (validHistory_pure w _ _)))))
    have hmcR : memoryCost (rangeScan2Step (rEnv, (k, hit))) s1 ≤ 4 * g2.wm.L + 8 := by
      unfold rangeScan2Step; dsimp only [rEnv, env0]; rw [hbase_eq]
      rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
        memoryCost_bind', memoryCost_pure]
      exact le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.add_le_add_right hmcSeg 0) 1) 1) 1) 1) (by omega)
    have hresR : (Memory.spec 0).clientResult s1 (rangeScan2Step (rEnv, (k, hit))) =
        (k + 1, ((Memory.spec 0).clientResult s1
          (iterate segScan2Step (env0, (r.level, (r.yPrefix, q.ell))) (g2.wm.L + 1)
            ((g2.powL + r.sp, g2.powL + r.ep), hit))).2) := by
      unfold rangeScan2Step; dsimp only [rEnv, env0]; rw [hbase_eq]
      rw [clientResult_bind, clientState_read, clientResult_read,
        clientResult_bind, clientState_read, clientResult_read,
        clientResult_bind, clientState_read, clientResult_read,
        clientResult_bind, clientState_read, clientResult_read,
        clientResult_bind, clientResult_pure]
      rfl
    refine ⟨hsafeR, hvhR, hmcR, ?_⟩
    rw [clientState_rangeScan2Step, hresR]; dsimp only [InvR]
    refine ⟨rfl, by omega, hokSeg, fun k' hk' pos hp1 hp2 hge => ?_⟩
    by_cases hkk : k' = k
    · subst hkk; exact hcovSeg ⟨pos, hp1, hp2, hge⟩
    · have hf0 := hprev k' (by omega) pos hp1 hp2 hge
      rw [hkeepSeg hf0]; exact hf0
  have hinitR : InvR cnt (0, ⟨0, 0, 0, 0⟩) s1 :=
    ⟨rfl, Nat.zero_add _, ⟨Or.inl rfl, fun h => by cases h⟩, fun _ h => by omega⟩
  have hsR := iterationSafe_of_stepInv rangeScan2Step RangeScan2Safe w rEnv InvR
    (fun rem st t hI => let h := hstepR rem st t hI; ⟨h.1, h.2.2.2⟩) hinitR
  have hvR := validHistory_iterate_wm rangeScan2Step w rEnv InvR
    (fun rem st t hI => let h := hstepR rem st t hI; ⟨h.2.1, h.2.2.2⟩)
    cnt (0, ⟨0, 0, 0, 0⟩) s1 hinitR
  have hmcR : ∀ rem st t, InvR rem st t →
      memoryCost (iterate rangeScan2Step rEnv rem st) t ≤ rem * (4 * g2.wm.L + 8) := by
    intro rem; induction rem with
    | zero => intro _ _ _; simp [iterate]
    | succ rem ih =>
      intro st t hI; obtain ⟨_, _, hmc1, hI'⟩ := hstepR rem st t hI
      change memoryCost (rangeScan2Step (rEnv, st) >>=
        iterate rangeScan2Step rEnv rem) t ≤ _
      rw [memoryCost_bind']; have h2 := ih _ _ hI'; rw [Nat.succ_mul]; omega
  obtain ⟨hstScanF, hkScanF, hokScanF, hallScanF⟩ :=
    iterate_invariant_of rangeScan2Step rEnv InvR
      (fun rem st t hI => (hstepR rem st t hI).2.2.2) hinitR
  set resScan := (Memory.spec 0).clientResult s1
    (iterate rangeScan2Step rEnv cnt (0, ⟨0, 0, 0, 0⟩))
  set hit := resScan.2
  have hk_end : resScan.1 = cnt := by simpa only [Nat.add_zero] using hkScanF
  rw [hk_end] at hallScanF
  -- Step 3: decode witness if `hit.found = 1`
  have hhit_track : hit.found = 1 →
      WMTrackDownSafe w (g2.wm, (hit.hitLvl, hit.hitPos)) s1 ∧
      (Memory.spec w).ValidHistory s1 ((Memory.spec w).clientHistory s1
        (wmTrackDownProg (g2.wm, (hit.hitLvl, hit.hitPos)))) ∧
      memoryCost (wmTrackDownProg (g2.wm, (hit.hitLvl, hit.hitPos))) s1 ≤ 6 * g2.wm.L ∧
      hit.hitLvl ≤ g2.wm.L ∧
      let tr := (Memory.spec 0).clientResult s1 (wmTrackDownProg (g2.wm, (hit.hitLvl, hit.hitPos)))
      let yVal := (hit.hitPref <<< (g2.wm.L - hit.hitLvl)) + tr.2
      Fits w yVal ∧
      ∃ (j : ℕ) (hj : j < S.length), q.x1 ≤ j ∧ j < q.x2 ∧ S[j] = yVal ∧
        q.y1 ≤ yVal ∧ yVal < q.y2 ∧ q.ell ≤ D j := by
    intro hf1
    obtain ⟨r, hr_mem, hrl, hrp, hpos1, hpos2, hval_ge⟩ := hokScanF.2 hf1
    have hrv := hval_decomp r hr_mem
    have hpos_lt : hit.hitPos < S.length := lt_of_lt_of_le hpos2 hrv.ep_le
    obtain ⟨hsT, hvT, hmcT, _, hresT⟩ := wmTrackDownProg_spec (l := hit.hitLvl) (pos := hit.hitPos)
      g2.wm S s1 hv1.hWM (by rw [hrl]; exact hrv.level_le) (by rw [← hn_eq]; exact hpos_lt)
      (hfrDec.symm ▸ hfit_fr) hfit_pow hfit1
    obtain ⟨_, _, htr_mod⟩ := wmTrackDown_spec g2.wm.L S hrv.level_le hpos_lt
    -- Extract the `(j, S[j])` pair at `(r.level, hit.hitPos)`
    have hpos_lvl : hit.hitPos < (wmLevel g2.wm.L S r.level).length := by
      rw [length_wmLevel]; exact hpos_lt
    set pt := (wmLevel g2.wm.L S r.level)[hit.hitPos]'hpos_lvl
    have hpt_slice : pt ∈ ((wmLevel g2.wm.L S r.level).drop r.sp).take (r.ep - r.sp) := by
      rw [List.mem_iff_getElem]
      have hlen_sl : (((wmLevel g2.wm.L S r.level).drop r.sp).take (r.ep - r.sp)).length =
          r.ep - r.sp := by
        rw [List.length_take, List.length_drop, length_wmLevel]; have := hrv.ep_le; omega
      refine ⟨hit.hitPos - r.sp, by omega, ?_⟩
      rw [List.getElem_take, List.getElem_drop]
      congr 1; omega
    rw [hrv.slice_eq, List.mem_filter] at hpt_slice
    obtain ⟨hpt_lvl0, hpt_pref⟩ := hpt_slice
    rw [decide_eq_true_iff] at hpt_pref
    rw [List.mem_iff_getElem] at hpt_lvl0
    obtain ⟨idx, hidx_lt, hpt_eq0⟩ := hpt_lvl0
    have hlen0 : (((wmLevel g2.wm.L S 0).drop q.x1).take (q.x2 - q.x1)).length = q.x2 - q.x1 := by
      rw [List.length_take, List.length_drop, length_wmLevel]; omega
    have hj_lt : q.x1 + idx < S.length := by omega
    have hpt_pair : pt = (q.x1 + idx, S[q.x1 + idx]'hj_lt) := by
      rw [← hpt_eq0, List.getElem_take, List.getElem_drop]
      exact wmLevel_zero_getElem g2.wm.L S hj_lt
    have hj_eq : pt.1 = q.x1 + idx := congrArg Prod.fst hpt_pair
    have hy_eq : pt.2 = S[q.x1 + idx]'hj_lt := congrArg Prod.snd hpt_pair
    have hget_some : (wmLevel g2.wm.L S r.level)[hit.hitPos]? =
        some (q.x1 + idx, S[q.x1 + idx]'hj_lt) := by
      rw [List.getElem?_eq_getElem hpos_lvl, ← hpt_pair]
    have hbox := (hcov_decomp (q.x1 + idx) hj_lt).mpr
      ⟨r, hr_mem, hit.hitPos, hpos1, hpos2, hget_some, by rw [← hy_eq]; exact hpt_pref⟩
    have hyVal_eq : (hit.hitPref <<< (g2.wm.L - hit.hitLvl)) +
        ((Memory.spec 0).clientResult s1 (wmTrackDownProg (g2.wm, (hit.hitLvl, hit.hitPos)))).2 =
        S[q.x1 + idx]'hj_lt := by
      rw [hresT, hrl, hrp, htr_mod, Nat.shiftLeft_eq]
      change r.yPrefix * 2 ^ (g2.wm.L - r.level) + pt.2 % 2 ^ (g2.wm.L - r.level) = _
      rw [← hpt_pref, Nat.mul_comm, Nat.div_add_mod, hy_eq]
    have hD_ge : q.ell ≤ D (q.x1 + idx) := by
      rw [geomVal_of_lt hpos_lt] at hval_ge
      change q.ell + 1 ≤ D pt.1 + 1 at hval_ge
      rw [hj_eq] at hval_ge; omega
    have hSj_lt : S[q.x1 + idx]'hj_lt < 2 ^ g2.wm.L := hv.hWM.hS_lt _ (List.getElem_mem hj_lt)
    refine ⟨hsT, hvT, by omega, by rw [hrl]; exact hrv.level_le,
      by rw [hyVal_eq]; exact hfit_pow.of_le (le_of_lt hSj_lt),
      q.x1 + idx, hj_lt, hbox.1, hbox.2.1, hyVal_eq.symm,
      by rw [hyVal_eq]; exact hbox.2.2.1, by rw [hyVal_eq]; exact hbox.2.2.2, hD_ge⟩
  have hst_all : (Memory.spec 0).clientState s₀ (query5Sided2Prog (g2, q)) = s1 := by
    unfold query5Sided2Prog; dsimp only
    rw [clientState_bind, clientState_bind, hstScanF]
    split_ifs with hf1
    · rw [clientState_bind, clientState_wmTrackDownProg, clientState_pure]
    · rw [clientState_pure]
  have hres_all : (Memory.spec 0).clientResult s₀ (query5Sided2Prog (g2, q)) =
      if hit.found = 1 then
        (1, (hit.hitPref <<< (g2.wm.L - hit.hitLvl)) +
          ((Memory.spec 0).clientResult s1 (wmTrackDownProg (g2.wm, (hit.hitLvl, hit.hitPos)))).2)
      else (0, 0) := by
    unfold query5Sided2Prog; dsimp only
    rw [clientResult_bind, clientResult_bind, hstScanF]
    split_ifs with hf1
    · rw [clientResult_bind, clientResult_pure]
    · rw [clientResult_pure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hfit0, hfit1, hcnt_le, hsDec, hsR, fun hf1 => ?_⟩
    obtain ⟨hsT, _, _, hleT, hfitY, _⟩ := hhit_track hf1
    exact ⟨hsT, hleT, hfitY⟩
  · unfold query5Sided2Prog; dsimp only
    refine validHistory_bind_step hvDec (validHistory_bind_step hvR ?_)
    rw [hstScanF]
    exact validHistory_ite
      (fun hf1 => validHistory_bind_step (hhit_track hf1).2.1 (validHistory_pure w _ _))
      (fun _ => validHistory_pure w _ _)
  · unfold query5Sided2Prog; dsimp only
    rw [memoryCost_bind', memoryCost_bind', hstScanF]
    have hmc_scan := hmcR cnt (0, ⟨0, 0, 0, 0⟩) s1 hinitR
    have hmc_scan' : cnt * (4 * g2.wm.L + 8) ≤ 8 * g2.wm.L * g2.wm.L + 16 * g2.wm.L := by
      calc cnt * (4 * g2.wm.L + 8) ≤ (2 * g2.wm.L) * (4 * g2.wm.L + 8) :=
            Nat.mul_le_mul_right _ hcnt_le
        _ = 8 * g2.wm.L * g2.wm.L + 16 * g2.wm.L := by ring
    have hmc_tail : memoryCost
        (if hit.found = 1 then do
          let tr ← wmTrackDownProg (g2.wm, (hit.hitLvl, hit.hitPos))
          pure (1, (hit.hitPref <<< (g2.wm.L - hit.hitLvl)) + tr.2)
         else pure (0, 0)) s1 ≤ 6 * g2.wm.L := by
      split_ifs with hf1
      · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact (hhit_track hf1).2.2.1
      · rw [memoryCost_pure]; exact Nat.zero_le _
    exact le_trans (Nat.add_le_add hmcDec
      (Nat.add_le_add (le_trans hmc_scan hmc_scan') hmc_tail)) (by omega)
  · rw [hst_all, hfrDec]
  · intro a ha; rw [hst_all]; exact hframeDec a ha
  · rw [hst_all]; exact hv1
  · rw [hres_all]; split_ifs <;> simp
  · intro h1; rw [hres_all] at h1 ⊢
    split_ifs at h1 ⊢ with hf1
    exact (hhit_track hf1).2.2.2.2.2
  · rintro ⟨j, hj, hxj1, hxj2, hyj1, hyj2, hDj⟩
    obtain ⟨r, hr_mem, pos, hp1, hp2, hget, _⟩ :=
      (hcov_decomp j hj).mp ⟨hxj1, hxj2, hyj1, hyj2⟩
    obtain ⟨k, hk_lt, hk_eq⟩ := (hdecomp_mem r).mp hr_mem
    have hrv := hval_decomp r hr_mem
    have hpos_lt : pos < S.length := lt_of_lt_of_le hp2 hrv.ep_le
    have hpos_lvl : pos < (wmLevel g2.wm.L S r.level).length := by
      rw [length_wmLevel]; exact hpos_lt
    rw [List.getElem?_eq_getElem hpos_lvl, Option.some.injEq] at hget
    have hval_pos : q.ell + 1 ≤ geomVal g2.wm.L S D r.level pos := by
      rw [geomVal_of_lt hpos_lt, hget]; dsimp only; omega
    have hf1 : hit.found = 1 := hallScanF k hk_lt pos (hk_eq.symm ▸ hp1) (hk_eq.symm ▸ hp2)
      (hk_eq.symm ▸ hval_pos)
    rw [hres_all, ite_eq_left hf1]

end Papers.arxiv_2403_09893


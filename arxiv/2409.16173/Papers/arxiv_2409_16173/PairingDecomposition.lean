module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.Defs
public import Papers.arxiv_2409_16173.PopularBasics
public import Papers.arxiv_2409_16173.PairingCycle

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Alternating-Walk Decomposition of Sensible Pairings

Formalizes the iterative walk-peeling decomposition of Sections 3.2 and 3.3 of Gergely Csáji,
*Extending Stable and Popular Matching Algorithms from Bipartite to Arbitrary Instances*
(`arXiv:2409.16173`, `main.tex:464-522, 623-627`): every pairing `(M, N, φ)` satisfying
`IsSensiblePairingNoSens4` decomposes into a finite positively weighted list of canonical
alternating walks (`AltWalk`) preserving both `I.deltaPairing φ` and
`matchingSize N - matchingSize M`.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

universe u v

section WalkDecomposition

variable {V : Type u} {E : Type v}

/-- **Sensible-Pairing Alternating-Walk Decomposition** (`main.tex:464-522, 623-627`):
every `(M, N, φ)` satisfying `IsSensiblePairingNoSens4` (in particular, every sensible pairing)
decomposes into a finite list of positively weighted canonical alternating walks preserving both
the vote margin `Δ(M, N, φ)` and the matching size difference `matchingSize N - matchingSize M`. -/
theorem exists_sensiblePairing_walkDecomposition [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) {M N : E → ℝ} {φ : V → Option E → Option E → ℝ}
    (hφ : IsSensiblePairingNoSens4 I.graph M N φ) :
    ∃ Ls : List (ℝ × AltWalk I.graph M N φ),
      (∀ p ∈ Ls, 0 < p.1) ∧
      I.deltaPairing φ = (Ls.map fun p => p.1 * p.2.voteSum (I := I)).sum ∧
      matchingSize N - matchingSize M = (Ls.map fun p => p.1 * p.2.sizeDiff).sum := by
  classical
  -- Step 0: subtract diagonal `φ_v(e, e)` (`main.tex:465-470`).
  let diagM (e : E) : ℝ := φ (I.graph.exists_isLink e).choose (some e) (some e)
  have hdiag_eq : ∀ e w, I.graph.Inc e w → φ w (some e) (some e) = diagM e := by
    intro e w hw
    let u := (I.graph.exists_isLink e).choose
    let v := (I.graph.exists_isLink e).choose_spec.choose
    have hlink : I.graph.IsLink e u v := (I.graph.exists_isLink e).choose_spec.choose_spec
    have hmem : w ∈ I.graph.ends e := (Multigraph.inc_iff _).mp hw
    rw [hlink.ends_eq, Sym2.mem_iff] at hmem
    rcases hmem with rfl | rfl
    · rfl
    · exact (hφ.sens5 e u v hlink).symm
  let ψ0 : V → Option E → Option E → ℝ := fun w x y =>
    if x = y then 0
    else if (∀ e, x = some e → I.graph.Inc e w) ∧ (∀ f, y = some f → I.graph.Inc f w) then
      φ w x y
    else 0
  let M0 : E → ℝ := fun e => M e - diagM e
  let N0 : E → ℝ := fun e => N e - diagM e
  have hS0 : BalancedState I.graph M N φ M0 N0 ψ0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w x y; dsimp only [ψ0]; split_ifs with h1 h2
      · exact le_refl 0
      · refine hφ.nonneg w x ?_ y ?_
        · cases x with
          | none => exact none_mem_optIncEdges _ _
          | some e => exact (some_mem_optIncEdges _).mpr (h2.1 e rfl)
        · cases y with
          | none => exact none_mem_optIncEdges _ _
          | some f => exact (some_mem_optIncEdges _).mpr (h2.2 f rfl)
      · exact le_refl 0
    · intro w x; simp [ψ0]
    · intro w x y hpos; dsimp only [ψ0] at hpos
      split_ifs at hpos <;> [linarith; exact hpos; linarith]
    · intro e hpos
      have hnn : 0 ≤ diagM e := by
        let u := (I.graph.exists_isLink e).choose
        have hu : I.graph.Inc e u :=
          inc_left_of_isLink (I.graph.exists_isLink e).choose_spec.choose_spec
        exact hφ.nonneg u (some e) ((some_mem_optIncEdges _).mpr hu)
          (some e) ((some_mem_optIncEdges _).mpr hu)
      dsimp only [M0] at hpos; linarith
    · intro e hpos
      have hnn : 0 ≤ diagM e := by
        let u := (I.graph.exists_isLink e).choose
        have hu : I.graph.Inc e u :=
          inc_left_of_isLink (I.graph.exists_isLink e).choose_spec.choose_spec
        exact hφ.nonneg u (some e) ((some_mem_optIncEdges _).mpr hu)
          (some e) ((some_mem_optIncEdges _).mpr hu)
      dsimp only [N0] at hpos; linarith
    · intro w e y hpos; dsimp only [ψ0] at hpos; split_ifs at hpos with h1 h2
      · linarith
      · exact h2.1 e rfl
      · linarith
    · intro w x f hpos; dsimp only [ψ0] at hpos; split_ifs at hpos with h1 h2
      · linarith
      · exact h2.2 f rfl
      · linarith
    · intro e w hw
      have h1 := hφ.row_edge w e ((mem_incEdges I.graph).mpr hw)
      have hmem : some e ∈ optIncEdges I.graph w := (some_mem_optIncEdges I.graph).mpr hw
      rw [← Finset.add_sum_erase _ _ hmem] at h1
      rw [← Finset.add_sum_erase _ _ hmem]
      have hzero : ψ0 w (some e) (some e) = 0 := by simp [ψ0]
      have hrest : ∑ y ∈ (optIncEdges I.graph w).erase (some e), ψ0 w (some e) y =
          ∑ y ∈ (optIncEdges I.graph w).erase (some e), φ w (some e) y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        obtain ⟨hne, hymem⟩ := Finset.mem_erase.mp hy
        have hyinc : ∀ f, y = some f → I.graph.Inc f w := fun f hf => by
          subst hf; exact (some_mem_optIncEdges I.graph).mp hymem
        have hcond : (∀ e', some e = some e' → I.graph.Inc e' w) ∧
            (∀ f, y = some f → I.graph.Inc f w) :=
          ⟨fun e' he' => Option.some.inj he' ▸ hw, hyinc⟩
        simp only [ψ0, Ne.symm hne, eq_true hcond, ↓reduceIte]
      rw [hzero, zero_add, hrest]
      dsimp only [M0]
      rw [← hdiag_eq e w hw]
      linarith
    · intro f w hw
      have h1 := hφ.col_edge w f ((mem_incEdges I.graph).mpr hw)
      have hmem : some f ∈ optIncEdges I.graph w := (some_mem_optIncEdges I.graph).mpr hw
      rw [← Finset.add_sum_erase _ _ hmem] at h1
      rw [← Finset.add_sum_erase _ _ hmem]
      have hzero : ψ0 w (some f) (some f) = 0 := by simp [ψ0]
      have hrest : ∑ x ∈ (optIncEdges I.graph w).erase (some f), ψ0 w x (some f) =
          ∑ x ∈ (optIncEdges I.graph w).erase (some f), φ w x (some f) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        obtain ⟨hne, hxmem⟩ := Finset.mem_erase.mp hx
        have hxinc : ∀ e, x = some e → I.graph.Inc e w := fun e he => by
          subst he; exact (some_mem_optIncEdges I.graph).mp hxmem
        have hcond : (∀ e, x = some e → I.graph.Inc e w) ∧
            (∀ f', some f = some f' → I.graph.Inc f' w) :=
          ⟨hxinc, fun f' hf' => Option.some.inj hf' ▸ hw⟩
        simp only [ψ0, hne, eq_true hcond, ↓reduceIte]
      rw [hzero, zero_add, hrest]
      dsimp only [N0]
      rw [← hdiag_eq f w hw]
      linarith
  have hdelta0 : I.deltaPairing φ = I.deltaPairing ψ0 := by
    simp only [StrictRoommatesInstance.deltaPairing_eq, StrictRoommatesInstance.voteOfPairing_eq]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x hx =>
      Finset.sum_congr rfl fun y hy => ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · have hxinc : ∀ e, x = some e → I.graph.Inc e w := fun e he => by
        subst he; exact (some_mem_optIncEdges I.graph).mp hx
      have hyinc : ∀ f, y = some f → I.graph.Inc f w := fun f hf => by
        subst hf; exact (some_mem_optIncEdges I.graph).mp hy
      have hcond : (∀ e, x = some e → I.graph.Inc e w) ∧
          (∀ f, y = some f → I.graph.Inc f w) := ⟨hxinc, hyinc⟩
      simp only [ψ0, hxy, eq_true hcond, ↓reduceIte]
  have hsize0 : matchingSize N - matchingSize M = matchingSize N0 - matchingSize M0 := by
    simp only [matchingSize_eq, M0, N0, Finset.sum_sub_distrib]; ring
  rw [hdelta0, hsize0]
  -- Step 1: strong induction on the support size `suppCard ψ`.
  let suppSet (ψ : V → Option E → Option E → ℝ) : Finset (V × Option E × Option E) :=
    Finset.univ.filter fun t => 0 < ψ t.1 t.2.1 t.2.2
  suffices h : ∀ n (Mk Nk : E → ℝ) (ψ : V → Option E → Option E → ℝ),
      BalancedState I.graph M N φ Mk Nk ψ → (suppSet ψ).card ≤ n →
      ∃ Ls : List (ℝ × AltWalk I.graph M N φ),
        (∀ p ∈ Ls, 0 < p.1) ∧
        I.deltaPairing ψ = (Ls.map fun p => p.1 * p.2.voteSum (I := I)).sum ∧
        matchingSize Nk - matchingSize Mk = (Ls.map fun p => p.1 * p.2.sizeDiff).sum from
    h (suppSet ψ0).card M0 N0 ψ0 hS0 (le_refl _)
  intro n
  induction n with
  | zero =>
    intro Mk Nk ψ hS hcard
    have hempty : suppSet ψ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hψ0 : ∀ w x y, ψ w x y = 0 := by
      intro w x y
      by_contra hne
      have hpos : 0 < ψ w x y := lt_of_le_of_ne (hS.nonneg w x y) (Ne.symm hne)
      have hmem : (w, x, y) ∈ suppSet ψ := by simp [suppSet, hpos]
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    have hMk0 : ∀ e, Mk e = 0 := fun e => by
      obtain ⟨u, _, hl⟩ := I.graph.exists_isLink e
      rw [← hS.row_sum e u (inc_left_of_isLink hl)]
      exact Finset.sum_eq_zero fun y _ => hψ0 u (some e) y
    have hNk0 : ∀ f, Nk f = 0 := fun f => by
      obtain ⟨u, _, hl⟩ := I.graph.exists_isLink f
      rw [← hS.col_sum f u (inc_left_of_isLink hl)]
      exact Finset.sum_eq_zero fun x _ => hψ0 u x (some f)
    refine ⟨[], fun _ h => absurd h List.not_mem_nil, ?_, ?_⟩
    · simp [StrictRoommatesInstance.deltaPairing_eq, StrictRoommatesInstance.voteOfPairing_eq, hψ0]
    · simp [matchingSize_eq, hMk0, hNk0]
  | succ n ih =>
    intro Mk Nk ψ hS hcard
    by_cases hsupp_empty : suppSet ψ = ∅
    · exact ih Mk Nk ψ hS (by rw [hsupp_empty]; simp)
    · -- Build active vertex subtype `W` of `H^k` (`none` plus positive `M`/`N` half-edges).
      let active (x : Option (HalfEdge I.graph)) : Prop :=
        match x with
        | none => True
        | some ⟨(false, e, _), _⟩ => 0 < Mk e
        | some ⟨(true, f, _), _⟩ => 0 < Nk f
      let W := {x : Option (HalfEdge I.graph) // active x}
      let v₀ : W := ⟨none, trivial⟩
      let mateW : W → W := fun x => ⟨halfMate I.graph x.1, by
        rcases x with ⟨x, hx⟩
        cases x with
        | none => exact trivial
        | some h => rcases h with ⟨⟨s, e, v⟩, hv⟩; cases s <;> exact hx⟩
      have hmateW_v0 : mateW v₀ = v₀ := rfl
      have hmateW_inv : ∀ x, mateW (mateW x) = x := fun x => Subtype.ext (halfMate_inv I.graph x.1)
      let EW : W → W → Prop := fun a b => pairAdj ψ a.1 b.1
      have hEW_symm : ∀ a b, EW a b → EW b a := fun a b h => pairAdj_symm ψ h
      have hEW_ne : ∃ a b, EW a b := by
        obtain ⟨⟨w, x, y⟩, hmem⟩ := Finset.nonempty_iff_ne_empty.mpr hsupp_empty
        have hpos : 0 < ψ w x y := (Finset.mem_filter.mp hmem).2
        cases x with
        | none =>
          cases y with
          | none => linarith [hS.diag_zero w none]
          | some f =>
            have hf : I.graph.Inc f w := hS.supp_right w none f hpos
            have hNkf : 0 < Nk f := by
              rw [← hS.col_sum f w hf]
              exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun z _ => hS.nonneg w z (some f))
                (none_mem_optIncEdges _ _))
            exact ⟨v₀, ⟨some ⟨(true, f, w), hf⟩, hNkf⟩, hpos⟩
        | some e =>
          have he : I.graph.Inc e w := hS.supp_left w e y hpos
          have hMke : 0 < Mk e := by
            rw [← hS.row_sum e w he]
            have hymem : y ∈ optIncEdges I.graph w := by
              cases y with
              | none => exact none_mem_optIncEdges _ _
              | some f => exact (some_mem_optIncEdges I.graph).mpr (hS.supp_right w (some e) f hpos)
            exact lt_of_lt_of_le hpos
              (Finset.single_le_sum (fun z _ => hS.nonneg w (some e) z) hymem)
          cases y with
          | none => exact ⟨⟨some ⟨(false, e, w), he⟩, hMke⟩, v₀, hpos⟩
          | some f =>
            have hf : I.graph.Inc f w := hS.supp_right w (some e) f hpos
            have hNkf : 0 < Nk f := by
              rw [← hS.col_sum f w hf]
              exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun z _ => hS.nonneg w z (some f))
                ((some_mem_optIncEdges I.graph).mpr he))
            exact ⟨⟨some ⟨(false, e, w), he⟩, hMke⟩, ⟨some ⟨(true, f, w), hf⟩, hNkf⟩, ⟨rfl, hpos⟩⟩
      have hEW_deg : ∀ a : W, a ≠ v₀ → ∃ b : W, EW a b := by
        intro a ha
        rcases a with ⟨xa, hxa⟩
        cases xa with
        | none => exact absurd rfl ha
        | some h =>
          rcases h with ⟨⟨s, e, w⟩, hw⟩
          cases s
          · have hsum : 0 < ∑ y ∈ optIncEdges I.graph w, ψ w (some e) y := by
              rw [hS.row_sum e w hw]; exact hxa
            obtain ⟨y, hymem, hypos⟩ :=
              (Finset.sum_pos_iff_of_nonneg (fun z _ => hS.nonneg w (some e) z)).mp hsum
            cases y with
            | none => exact ⟨v₀, hypos⟩
            | some f =>
              have hf : I.graph.Inc f w := (some_mem_optIncEdges I.graph).mp hymem
              have hNkf : 0 < Nk f := by
                rw [← hS.col_sum f w hf]
                exact lt_of_lt_of_le hypos (Finset.single_le_sum (fun z _ => hS.nonneg w z (some f))
                  ((some_mem_optIncEdges I.graph).mpr hw))
              exact ⟨⟨some ⟨(true, f, w), hf⟩, hNkf⟩, ⟨rfl, hypos⟩⟩
          · have hsum : 0 < ∑ x ∈ optIncEdges I.graph w, ψ w x (some e) := by
              rw [hS.col_sum e w hw]; exact hxa
            obtain ⟨x, hxmem, hxpos⟩ :=
              (Finset.sum_pos_iff_of_nonneg (fun z _ => hS.nonneg w z (some e))).mp hsum
            cases x with
            | none => exact ⟨v₀, hxpos⟩
            | some f =>
              have hf : I.graph.Inc f w := (some_mem_optIncEdges I.graph).mp hxmem
              have hMkf : 0 < Mk f := by
                rw [← hS.row_sum f w hf]
                exact lt_of_lt_of_le hxpos (Finset.single_le_sum (fun z _ => hS.nonneg w (some f) z)
                  ((some_mem_optIncEdges I.graph).mpr hw))
              exact ⟨⟨some ⟨(false, f, w), hf⟩, hMkf⟩, ⟨rfl, hxpos⟩⟩
      obtain ⟨L, hL, wW, hwW_inj, hwW_adj⟩ :=
        claim_aux v₀ mateW hmateW_v0 hmateW_inv EW hEW_symm hEW_ne hEW_deg
      have : NeZero L := ⟨Nat.ne_of_gt hL⟩
      let w : ZMod L → Option (HalfEdge I.graph) := fun t => (wW t).1
      have hw_inj : Function.Injective w := fun s t h => hwW_inj (Subtype.ext h)
      have hw_adj : ∀ t, pairAdj ψ (halfMate I.graph (w t)) (w (t + 1)) := hwW_adj
      obtain ⟨P, hP_vote, hP_size⟩ := walk_of_step_cycle hS hL hw_inj hw_adj
      -- Compute multiplicities and maximum peel weight `wt > 0`.
      let multφ (t : V × Option E × Option E) : ℕ :=
        (Finset.univ.filter fun i : ZMod L =>
          pairTriple (halfMate I.graph (w i)) (w (i + 1)) = some t).card
      let multM (e : E) : ℕ :=
        (Finset.univ.filter fun i : ZMod L =>
          match w i with | some ⟨(false, e', _), _⟩ => e' = e | _ => False).card
      let multN (f : E) : ℕ :=
        (Finset.univ.filter fun i : ZMod L =>
          match w i with | some ⟨(true, f', _), _⟩ => f' = f | _ => False).card
      let T : Finset (V × Option E × Option E) := Finset.univ.filter fun t => 0 < multφ t
      have hTne : T.Nonempty := by
        obtain ⟨t, ht, _⟩ := pairAdj_triple_pos (hw_adj 0)
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩⟩⟩
      have hT_pos : ∀ t ∈ T, 0 < ψ t.1 t.2.1 t.2.2 := by
        intro t ht
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (Finset.mem_filter.mp ht).2
        have heq := (Finset.mem_filter.mp hi).2
        obtain ⟨t', ht', hpos⟩ := pairAdj_triple_pos (hw_adj i)
        have : t' = t := Option.some.inj (ht'.symm.trans heq)
        exact this ▸ hpos
      let ratio (t : V × Option E × Option E) : ℝ := ψ t.1 t.2.1 t.2.2 / (multφ t : ℝ)
      let wt : ℝ := T.inf' hTne ratio
      obtain ⟨tMin, htMin_mem, htMin_eq⟩ := Finset.exists_mem_eq_inf' hTne ratio
      have hwt_pos : 0 < wt := by
        rw [Finset.lt_inf'_iff]
        intro t ht
        have hmpos : (0 : ℝ) < (multφ t : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp ht).2
        exact div_pos (hT_pos t ht) hmpos
      let ψ' : V → Option E → Option E → ℝ := fun u x y => ψ u x y - wt * (multφ (u, x, y) : ℝ)
      let Mk' : E → ℝ := fun e => Mk e - wt * (multM e : ℝ)
      let Nk' : E → ℝ := fun f => Nk f - wt * (multN f : ℝ)
      -- Conservation law: `∑ y ∈ optIncEdges G u, multφ (u, some e, y) = multM e`.
      have hcons_M : ∀ e u, I.graph.Inc e u →
          ∑ y ∈ optIncEdges I.graph u, multφ (u, some e, y) = multM e := by
        intro e u hu
        have hstep_hit : ∀ i : ZMod L,
            (∃ y ∈ optIncEdges I.graph u,
              pairTriple (halfMate I.graph (w i)) (w (i + 1)) = some (u, some e, y)) ↔
            w i = some ⟨(false, e, otherEnd I.graph e u), inc_otherEnd hu⟩ ∨
            w (i + 1) = some ⟨(false, e, u), hu⟩ := by
          intro i
          have hadj := hw_adj i
          constructor
          · rintro ⟨y, _, hpt⟩
            cases h1 : w i with
            | none =>
              rw [h1] at hpt hadj
              cases h2 : w (i + 1) with
              | none => rw [h2] at hadj; exact absurd hadj id
              | some hb =>
                rcases hb with ⟨⟨sb, eb, vb⟩, hvb⟩
                cases sb
                · rw [h2] at hpt
                  have := Option.some.inj hpt
                  rcases Prod.mk.inj this with ⟨rfl, hxy⟩
                  rcases Prod.mk.inj hxy with ⟨heq, _⟩
                  rcases Option.some.inj heq with rfl
                  exact Or.inr rfl
                · rw [h2] at hpt
                  have := Option.some.inj hpt
                  rcases Prod.mk.inj this with ⟨_, hxy⟩
                  exact absurd (Prod.mk.inj hxy).1 (by simp)
            | some ha =>
              rcases ha with ⟨⟨sa, ea, va⟩, hva⟩
              rw [h1] at hpt hadj
              cases sa
              · cases h2 : w (i + 1) with
                | none =>
                  rw [h2] at hpt
                  have := Option.some.inj hpt
                  rcases Prod.mk.inj this with ⟨hu_eq, hxy⟩
                  rcases Option.some.inj (Prod.mk.inj hxy).1 with rfl
                  left; exact congrArg some (Subtype.ext (Prod.ext rfl (Prod.ext rfl
                    (by dsimp only; rw [← hu_eq, otherEnd_otherEnd hva]))))
                | some hb =>
                  rcases hb with ⟨⟨sb, eb, vb⟩, hvb⟩
                  cases sb
                  · rw [h2] at hadj; exact absurd hadj id
                  · rw [h2] at hpt
                    have := Option.some.inj hpt
                    rcases Prod.mk.inj this with ⟨hu_eq, hxy⟩
                    rcases Option.some.inj (Prod.mk.inj hxy).1 with rfl
                    left; exact congrArg some (Subtype.ext (Prod.ext rfl (Prod.ext rfl
                      (by dsimp only; rw [← hu_eq, otherEnd_otherEnd hva]))))
              · cases h2 : w (i + 1) with
                | none =>
                  rw [h2] at hpt
                  have := Option.some.inj hpt
                  exact absurd (Prod.mk.inj (Prod.mk.inj this).2).1 (by simp)
                | some hb =>
                  rcases hb with ⟨⟨sb, eb, vb⟩, hvb⟩
                  cases sb
                  · rw [h2] at hpt hadj
                    have := Option.some.inj hpt
                    rcases Prod.mk.inj this with ⟨hu_eq, hxy⟩
                    rcases Option.some.inj (Prod.mk.inj hxy).1 with rfl
                    have hvb_eq : vb = u := hadj.1.trans hu_eq
                    right; subst hvb_eq; rfl
                  · rw [h2] at hadj; exact absurd hadj id
          · rintro (h1 | h2)
            · rw [h1] at hadj ⊢
              cases h2 : w (i + 1) with
              | none =>
                refine ⟨none, none_mem_optIncEdges _ _, ?_⟩
                change some (otherEnd I.graph e (otherEnd I.graph e u), some e, none) = _
                rw [otherEnd_otherEnd hu]
              | some hb =>
                rcases hb with ⟨⟨sb, eb, vb⟩, hvb⟩
                cases sb
                · rw [h2] at hadj; exact absurd hadj id
                · rw [h2] at hadj
                  have hadj1 : otherEnd I.graph e (otherEnd I.graph e u) = vb := hadj.1
                  rw [otherEnd_otherEnd hu] at hadj1
                  refine ⟨some eb, (some_mem_optIncEdges I.graph).mpr (hadj1 ▸ hvb), ?_⟩
                  change some (otherEnd I.graph e (otherEnd I.graph e u), some e, some eb) = _
                  rw [otherEnd_otherEnd hu]
            · rw [h2] at hadj ⊢
              cases h1 : w i with
              | none => exact ⟨none, none_mem_optIncEdges _ _, rfl⟩
              | some ha =>
                rcases ha with ⟨⟨sa, ea, va⟩, hva⟩
                cases sa
                · rw [h1] at hadj; exact absurd hadj id
                · rw [h1] at hadj
                  have hadj1 : u = otherEnd I.graph ea va := hadj.1
                  refine ⟨some ea,
                    (some_mem_optIncEdges I.graph).mpr (hadj1 ▸ inc_otherEnd hva), ?_⟩
                  change some (otherEnd I.graph ea va, some e, some ea) = _
                  rw [← hadj1]
        -- Express the LHS as the cardinality of the union of two disjoint sets of `i : ZMod L`.
        have hLHS : ∑ y ∈ optIncEdges I.graph u, multφ (u, some e, y) =
            (Finset.univ.filter fun i : ZMod L =>
              w i = some ⟨(false, e, otherEnd I.graph e u), inc_otherEnd hu⟩ ∨
              w (i + 1) = some ⟨(false, e, u), hu⟩).card := by
          dsimp only [multφ]
          rw [← Finset.card_biUnion]
          · congr 1; ext i
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hstep_hit i
          · intro y₁ _ y₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_filter]
            intro i _ h1 h2
            have := Option.some.inj (h1.symm.trans h2)
            exact hne (Prod.mk.inj (Prod.mk.inj this).2).2
        rw [hLHS]
        have hdisj : Disjoint
            (Finset.univ.filter fun i : ZMod L =>
              w i = some ⟨(false, e, otherEnd I.graph e u), inc_otherEnd hu⟩)
            (Finset.univ.filter fun i : ZMod L => w (i + 1) = some ⟨(false, e, u), hu⟩) := by
          rw [Finset.disjoint_filter]
          intro i _ h1 h2
          have hadj := hw_adj i
          rw [h1, h2] at hadj
          exact hadj
        have hunion : (Finset.univ.filter fun i : ZMod L =>
              w i = some ⟨(false, e, otherEnd I.graph e u), inc_otherEnd hu⟩ ∨
              w (i + 1) = some ⟨(false, e, u), hu⟩) =
            (Finset.univ.filter fun i : ZMod L =>
              w i = some ⟨(false, e, otherEnd I.graph e u), inc_otherEnd hu⟩) ∪
            (Finset.univ.filter fun i : ZMod L => w (i + 1) = some ⟨(false, e, u), hu⟩) := by
          ext i; simp [Finset.mem_union]
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        have hshift_card : (Finset.univ.filter fun i : ZMod L => w (i + 1) =
          some ⟨(false, e, u), hu⟩).card =
            (Finset.univ.filter fun i : ZMod L => w i = some ⟨(false, e, u), hu⟩).card :=
          Finset.card_bij (fun i _ => i + 1)
            (fun i hi => by simpa using hi) (fun a _ b _ h => add_right_cancel h)
            (fun i hi => ⟨i - 1, by simpa using hi, sub_add_cancel i 1⟩)
        rw [hshift_card, ← Finset.card_union_of_disjoint]
        · congr 1; ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hwi : w i with
          | none => simp
          | some h =>
            rcases h with ⟨⟨s, e', v'⟩, hv'⟩
            cases s
            · simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and]
              constructor
              · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
              · rintro rfl
                have hmem : v' ∈ I.graph.ends e' := (Multigraph.inc_iff _).mp hv'
                rw [(isLink_otherEnd hu).ends_eq, Sym2.mem_iff] at hmem
                rcases hmem with rfl | rfl
                · exact Or.inr ⟨rfl, rfl⟩
                · exact Or.inl ⟨rfl, rfl⟩
            · simp
        · rw [Finset.disjoint_filter]
          intro i _ h1 h2
          have := Option.some.inj (h1.symm.trans h2)
          have hv : otherEnd I.graph e u = u :=
            (Prod.mk.inj (Prod.mk.inj (congrArg Subtype.val this)).2).2
          exact otherEnd_ne I.loopless hu hv
      -- Conservation law for `N`: `∑ x ∈ optIncEdges G u, multφ (u, x, some f) = multN f`.
      have hcons_N : ∀ f u, I.graph.Inc f u →
          ∑ x ∈ optIncEdges I.graph u, multφ (u, x, some f) = multN f := by
        intro f u hu
        have hstep_hit : ∀ i : ZMod L,
            (∃ x ∈ optIncEdges I.graph u,
              pairTriple (halfMate I.graph (w i)) (w (i + 1)) = some (u, x, some f)) ↔
            w i = some ⟨(true, f, otherEnd I.graph f u), inc_otherEnd hu⟩ ∨
            w (i + 1) = some ⟨(true, f, u), hu⟩ := by
          intro i
          have hadj := hw_adj i
          constructor
          · rintro ⟨x, _, hpt⟩
            cases h1 : w i with
            | none =>
              rw [h1] at hpt hadj
              cases h2 : w (i + 1) with
              | none => rw [h2] at hadj; exact absurd hadj id
              | some hb =>
                rcases hb with ⟨⟨sb, eb, vb⟩, hvb⟩
                cases sb
                · rw [h2] at hpt
                  have := Option.some.inj hpt
                  exact absurd (Prod.mk.inj (Prod.mk.inj this).2).2 (by simp)
                · rw [h2] at hpt
                  have := Option.some.inj hpt
                  rcases Prod.mk.inj this with ⟨rfl, hxy⟩
                  rcases Option.some.inj (Prod.mk.inj hxy).2 with rfl
                  exact Or.inr rfl
            | some ha =>
              rcases ha with ⟨⟨sa, ea, va⟩, hva⟩
              rw [h1] at hpt hadj
              cases sa
              · cases h2 : w (i + 1) with
                | none =>
                  rw [h2] at hpt
                  have := Option.some.inj hpt
                  exact absurd (Prod.mk.inj (Prod.mk.inj this).2).2 (by simp)
                | some hb =>
                  rcases hb with ⟨⟨sb, eb, vb⟩, hvb⟩
                  cases sb
                  · rw [h2] at hadj; exact absurd hadj id
                  · rw [h2] at hpt hadj
                    have := Option.some.inj hpt
                    rcases Prod.mk.inj this with ⟨hu_eq, hxy⟩
                    rcases Option.some.inj (Prod.mk.inj hxy).2 with rfl
                    have hvb_eq : vb = u := hadj.1.symm.trans hu_eq
                    right; subst hvb_eq; rfl
              · cases h2 : w (i + 1) with
                | none =>
                  rw [h2] at hpt
                  have := Option.some.inj hpt
                  rcases Prod.mk.inj this with ⟨hu_eq, hxy⟩
                  rcases Option.some.inj (Prod.mk.inj hxy).2 with rfl
                  left; exact congrArg some (Subtype.ext (Prod.ext rfl (Prod.ext rfl
                    (by dsimp only; rw [← hu_eq, otherEnd_otherEnd hva]))))
                | some hb =>
                  rcases hb with ⟨⟨sb, eb, vb⟩, hvb⟩
                  cases sb
                  · rw [h2] at hpt hadj
                    have := Option.some.inj hpt
                    rcases Prod.mk.inj this with ⟨hu_eq, hxy⟩
                    rcases Option.some.inj (Prod.mk.inj hxy).2 with rfl
                    left; exact congrArg some (Subtype.ext (Prod.ext rfl (Prod.ext rfl
                      (by dsimp only; rw [← hu_eq, otherEnd_otherEnd hva]))))
                  · rw [h2] at hadj; exact absurd hadj id
          · rintro (h1 | h2)
            · rw [h1] at hadj ⊢
              cases h2 : w (i + 1) with
              | none =>
                refine ⟨none, none_mem_optIncEdges _ _, ?_⟩
                change some (otherEnd I.graph f (otherEnd I.graph f u), none, some f) = _
                rw [otherEnd_otherEnd hu]
              | some hb =>
                rcases hb with ⟨⟨sb, eb, vb⟩, hvb⟩
                cases sb
                · rw [h2] at hadj
                  have hadj1 : vb = otherEnd I.graph f (otherEnd I.graph f u) := hadj.1
                  rw [otherEnd_otherEnd hu] at hadj1
                  refine ⟨some eb, (some_mem_optIncEdges I.graph).mpr (hadj1 ▸ hvb), ?_⟩
                  change some (otherEnd I.graph f (otherEnd I.graph f u), some eb, some f) = _
                  rw [otherEnd_otherEnd hu]
                · rw [h2] at hadj; exact absurd hadj id
            · rw [h2] at hadj ⊢
              cases h1 : w i with
              | none => exact ⟨none, none_mem_optIncEdges _ _, rfl⟩
              | some ha =>
                rcases ha with ⟨⟨sa, ea, va⟩, hva⟩
                cases sa
                · rw [h1] at hadj
                  have hadj1 : otherEnd I.graph ea va = u := hadj.1
                  refine ⟨some ea,
                    (some_mem_optIncEdges I.graph).mpr (hadj1 ▸ inc_otherEnd hva), ?_⟩
                  change some (otherEnd I.graph ea va, some ea, some f) = _
                  rw [hadj1]
                · rw [h1] at hadj; exact absurd hadj id
        have hLHS : ∑ x ∈ optIncEdges I.graph u, multφ (u, x, some f) =
            (Finset.univ.filter fun i : ZMod L =>
              w i = some ⟨(true, f, otherEnd I.graph f u), inc_otherEnd hu⟩ ∨
              w (i + 1) = some ⟨(true, f, u), hu⟩).card := by
          dsimp only [multφ]
          rw [← Finset.card_biUnion]
          · congr 1; ext i
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hstep_hit i
          · intro x₁ _ x₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_filter]
            intro i _ h1 h2
            have := Option.some.inj (h1.symm.trans h2)
            exact hne (Prod.mk.inj (Prod.mk.inj this).2).1
        rw [hLHS]
        have hdisj : Disjoint
            (Finset.univ.filter fun i : ZMod L =>
              w i = some ⟨(true, f, otherEnd I.graph f u), inc_otherEnd hu⟩)
            (Finset.univ.filter fun i : ZMod L => w (i + 1) = some ⟨(true, f, u), hu⟩) := by
          rw [Finset.disjoint_filter]
          intro i _ h1 h2
          have hadj := hw_adj i; rw [h1, h2] at hadj; exact hadj
        have hunion : (Finset.univ.filter fun i : ZMod L =>
              w i = some ⟨(true, f, otherEnd I.graph f u), inc_otherEnd hu⟩ ∨
              w (i + 1) = some ⟨(true, f, u), hu⟩) =
            (Finset.univ.filter fun i : ZMod L =>
              w i = some ⟨(true, f, otherEnd I.graph f u), inc_otherEnd hu⟩) ∪
            (Finset.univ.filter fun i : ZMod L => w (i + 1) = some ⟨(true, f, u), hu⟩) := by
          ext i; simp [Finset.mem_union]
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        have hshift_card : (Finset.univ.filter fun i : ZMod L => w (i + 1) =
          some ⟨(true, f, u), hu⟩).card =
            (Finset.univ.filter fun i : ZMod L => w i = some ⟨(true, f, u), hu⟩).card :=
          Finset.card_bij (fun i _ => i + 1)
            (fun i hi => by simpa using hi) (fun a _ b _ h => add_right_cancel h)
            (fun i hi => ⟨i - 1, by simpa using hi, sub_add_cancel i 1⟩)
        rw [hshift_card, ← Finset.card_union_of_disjoint]
        · congr 1; ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases hwi : w i with
          | none => simp
          | some h =>
            rcases h with ⟨⟨s, f', v'⟩, hv'⟩
            cases s
            · simp
            · simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq, true_and]
              constructor
              · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
              · rintro rfl
                have hmem : v' ∈ I.graph.ends f' := (Multigraph.inc_iff _).mp hv'
                rw [(isLink_otherEnd hu).ends_eq, Sym2.mem_iff] at hmem
                rcases hmem with rfl | rfl
                · exact Or.inr ⟨rfl, rfl⟩
                · exact Or.inl ⟨rfl, rfl⟩
        · rw [Finset.disjoint_filter]
          intro i _ h1 h2
          have := Option.some.inj (h1.symm.trans h2)
          have hv : otherEnd I.graph f u = u :=
            (Prod.mk.inj (Prod.mk.inj (congrArg Subtype.val this)).2).2
          exact otherEnd_ne I.loopless hu hv
      -- Verify `BalancedState` for `(Mk', Nk', ψ')`.
      have hψ'_nn : ∀ u x y, 0 ≤ ψ' u x y := by
        intro u x y
        dsimp only [ψ']
        by_cases hm : 0 < multφ (u, x, y)
        · have htmem : (u, x, y) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
          have hle : wt ≤ ratio (u, x, y) := Finset.inf'_le ratio htmem
          have hmpos : (0 : ℝ) < (multφ (u, x, y) : ℝ) := Nat.cast_pos.mpr hm
          have hmul : wt * (multφ (u, x, y) : ℝ) ≤ ψ u x y := (le_div_iff₀ hmpos).mp hle
          linarith
        · have hm0 : multφ (u, x, y) = 0 := by omega
          simp [hm0, hS.nonneg u x y]
      have hψ'_le : ∀ u x y, ψ' u x y ≤ ψ u x y := fun u x y => by
        dsimp only [ψ']
        have : 0 ≤ wt * (multφ (u, x, y) : ℝ) := mul_nonneg (le_of_lt hwt_pos) (Nat.cast_nonneg _)
        linarith
      have hS' : BalancedState I.graph M N φ Mk' Nk' ψ' := by
        refine ⟨hψ'_nn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro u x; exact le_antisymm (le_trans (hψ'_le u x x) (le_of_eq (hS.diag_zero u x)))
            (hψ'_nn u x x)
        · intro u x y hpos; exact hS.le_orig_phi u x y (lt_of_lt_of_le hpos (hψ'_le u x y))
        · intro e hpos
          dsimp only [Mk'] at hpos
          have : 0 ≤ wt * (multM e : ℝ) := mul_nonneg (le_of_lt hwt_pos) (Nat.cast_nonneg _)
          exact hS.le_orig_M e (by linarith)
        · intro f hpos
          dsimp only [Nk'] at hpos
          have : 0 ≤ wt * (multN f : ℝ) := mul_nonneg (le_of_lt hwt_pos) (Nat.cast_nonneg _)
          exact hS.le_orig_N f (by linarith)
        · intro u e y hpos; exact hS.supp_left u e y (lt_of_lt_of_le hpos (hψ'_le u (some e) y))
        · intro u x f hpos; exact hS.supp_right u x f (lt_of_lt_of_le hpos (hψ'_le u x (some f)))
        · intro e u hu
          dsimp only [ψ', Mk']
          rw [Finset.sum_sub_distrib, hS.row_sum e u hu, ← Finset.mul_sum, ← Nat.cast_sum,
            hcons_M e u hu]
        · intro f u hu
          dsimp only [ψ', Nk']
          rw [Finset.sum_sub_distrib, hS.col_sum f u hu, ← Finset.mul_sum, ← Nat.cast_sum,
            hcons_N f u hu]
      -- Strictly smaller support: `tMin ∈ suppSet ψ \ suppSet ψ'`.
      have hcard' : (suppSet ψ').card ≤ n := by
        have hsub : suppSet ψ' ⊆ suppSet ψ := fun t ht => by
          simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact lt_of_lt_of_le ht (hψ'_le t.1 t.2.1 t.2.2)
        have htMin_in : tMin ∈ suppSet ψ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_pos tMin htMin_mem⟩
        have htMin_out : tMin ∉ suppSet ψ' := by
          simp only [suppSet, Finset.mem_filter, Finset.mem_univ, true_and, ψ']
          have hmpos : (0 : ℝ) < (multφ tMin : ℝ) :=
            Nat.cast_pos.mpr (Finset.mem_filter.mp htMin_mem).2
          have hwt_eq : wt = ψ tMin.1 tMin.2.1 tMin.2.2 / (multφ tMin : ℝ) := htMin_eq
          rw [hwt_eq, div_mul_cancel₀ _ (ne_of_gt hmpos)]
          norm_num
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => htMin_out (h ▸ htMin_in)⟩)
        omega
      obtain ⟨Ls, hLs_pos, hLs_delta, hLs_size⟩ := ih Mk' Nk' ψ' hS' hcard'
      refine ⟨(wt, P) :: Ls, ?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hwt_pos
        · exact hLs_pos p hp'
      · simp only [List.map_cons, List.sum_cons, ← hLs_delta]
        have hdiff_delta : I.deltaPairing ψ - I.deltaPairing ψ' = wt * P.voteSum (I := I) := by
          rw [hP_vote]; simp_rw [cycleStepVote_eq]
          simp only [StrictRoommatesInstance.deltaPairing_eq,
            StrictRoommatesInstance.voteOfPairing_eq]
          rw [← Finset.sum_sub_distrib]
          have hsub_u : ∀ u : V,
              (∑ x ∈ optIncEdges I.graph u, ∑ y ∈ optIncEdges I.graph u, ψ u x y * I.vote u x y) -
              (∑ x ∈ optIncEdges I.graph u, ∑ y ∈ optIncEdges I.graph u, ψ' u x y * I.vote u x y) =
                wt * ∑ x ∈ optIncEdges I.graph u, ∑ y ∈ optIncEdges I.graph u,
                  I.vote u x y * (multφ (u, x, y) : ℝ) := by
            intro u
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp only [ψ']; ring
          rw [Finset.sum_congr rfl fun u _ => hsub_u u, ← Finset.mul_sum]
          congr 1
          -- Double-count `∑ u, ∑ x ∈ optIncEdges u, ∑ y ∈ optIncEdges u, vote u x y * multφ (u, x,
          -- y)`
          -- against `∑ i : ZMod L, match pairTriple ...`.
          have hopt_all : ∀ (u : V) (x y : Option E),
              0 < multφ (u, x, y) → x ∈ optIncEdges I.graph u ∧ y ∈ optIncEdges I.graph u := by
            intro u x y hm
            have hpos := hT_pos (u, x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
            constructor
            · cases x with
              | none => exact none_mem_optIncEdges _ _
              | some e => exact (some_mem_optIncEdges I.graph).mpr (hS.supp_left u e y hpos)
            · cases y with
              | none => exact none_mem_optIncEdges _ _
              | some f => exact (some_mem_optIncEdges I.graph).mpr (hS.supp_right u x f hpos)
          have hfull :
              ∑ u : V, ∑ x ∈ optIncEdges I.graph u, ∑ y ∈ optIncEdges I.graph u,
                I.vote u x y * (multφ (u, x, y) : ℝ) =
              ∑ t : V × Option E × Option E,
                I.vote t.1 t.2.1 t.2.2 * (multφ t : ℝ) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Fintype.sum_prod_type]
            rw [← Finset.sum_subset (Finset.subset_univ (optIncEdges I.graph u))]
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.sum_subset (Finset.subset_univ (optIncEdges I.graph u))]
              intro y _ hny
              have hm0 : multφ (u, x, y) = 0 := by
                by_contra hne; exact hny (hopt_all u x y (Nat.pos_of_ne_zero hne)).2
              simp [hm0]
            · intro x _ hnx
              refine Finset.sum_eq_zero fun y _ => ?_
              have hm0 : multφ (u, x, y) = 0 := by
                by_contra hne; exact hnx (hopt_all u x y (Nat.pos_of_ne_zero hne)).1
              simp [hm0]
          rw [hfull]
          have hmult_sum : ∀ t : V × Option E × Option E,
              I.vote t.1 t.2.1 t.2.2 * (multφ t : ℝ) =
                ∑ i : ZMod L,
                  if pairTriple (halfMate I.graph (w i)) (w (i + 1)) = some t then
                    I.vote t.1 t.2.1 t.2.2
                  else 0 := by
            intro t
            dsimp only [multφ]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          simp_rw [hmult_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          obtain ⟨t₀, ht₀, _⟩ := pairAdj_triple_pos (hw_adj i)
          rw [ht₀, Finset.sum_eq_single t₀]
          · simp
          · intro t _ hne; simp [Ne.symm hne]
          · intro hnt; exact absurd (Finset.mem_univ t₀) hnt
        linarith
      · simp only [List.map_cons, List.sum_cons, ← hLs_size]
        have hdiff_size : (matchingSize Nk - matchingSize Mk) -
            (matchingSize Nk' - matchingSize Mk') = wt * P.sizeDiff := by
          rw [hP_size, cycleSizeDiff_eq]
          simp only [matchingSize_eq, Mk', Nk', Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hsumN : ∑ f : E, (multN f : ℝ) =
              ((Finset.univ.filter fun i : ZMod L => isSide true (w i)).card : ℝ) := by
            rw [← Nat.cast_sum]
            congr 1
            dsimp only [multN]
            rw [← Finset.card_biUnion]
            · congr 1; ext i
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              cases w i with
              | none => simp [isSide_none]
              | some h =>
                rcases h with ⟨⟨s, f', _⟩, _⟩
                cases s <;> simp [isSide_some]
            · intro f₁ _ f₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_filter]
              intro i _ h1 h2
              cases hwi : w i with
              | none => rw [hwi] at h1; exact h1
              | some h =>
                rcases h with ⟨⟨s, f', _⟩, _⟩
                cases s
                · rw [hwi] at h1; exact h1
                · rw [hwi] at h1 h2; exact hne (h1.symm.trans h2)
          have hsumM : ∑ e : E, (multM e : ℝ) =
              ((Finset.univ.filter fun i : ZMod L => isSide false (w i)).card : ℝ) := by
            rw [← Nat.cast_sum]
            congr 1
            dsimp only [multM]
            rw [← Finset.card_biUnion]
            · congr 1; ext i
              simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
              cases w i with
              | none => simp [isSide_none]
              | some h =>
                rcases h with ⟨⟨s, e', _⟩, _⟩
                cases s <;> simp [isSide_some]
            · intro e₁ _ e₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_filter]
              intro i _ h1 h2
              cases hwi : w i with
              | none => rw [hwi] at h1; exact h1
              | some h =>
                rcases h with ⟨⟨s, e', _⟩, _⟩
                cases s
                · rw [hwi] at h1 h2; exact hne (h1.symm.trans h2)
                · rw [hwi] at h1; exact h1
          rw [hsumN, hsumM]; ring
        linarith

end WalkDecomposition

end Papers.arxiv_2409_16173

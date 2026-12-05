module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David C. Kutner, Iain A. Stewart,
   "Reconfigurable routing in data center networks", arXiv:2401.13359,
   https://arxiv.org/abs/2401.13359, DOI: https://doi.org/10.1016/j.tcs.2025.115154. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13359.FloydWarshall
public import PaperLib.Computability.Complexity.EdmondsMatching
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Solvability of Single-Switch `RRP(σ = 0, δ = 1)` (Theorem 7)

This module proves **Theorem 7** (`thm:seven`, `[FPS19, Theorem 3.1]`): `RRPSigmaZeroDeltaOne`
lies in `P encRRPInstance` via all-pairs shortest static paths (`FloydWarshall`) and Tutte's
simple `b`-matching reduction to Edmonds' maximum-weight matching theorem.

## Main results

* `Papers.arxiv_2401_13359.theorem_seven`: `RRPSigmaZeroDeltaOne ∈ P encRRPInstance`.
-/

public section

namespace Papers.arxiv_2401_13359

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime PaperLib.Complexity

attribute [local irreducible] encRRPInstance encHybridNetwork encDemand encStaticLink
  encSimpleBMatching encWeightedEdge encNat encUnary encRat in
private theorem computableInPolyTime_rrpToSB :
    ComputableInPolyTime rrpToSB encRRPInstance encSimpleBMatching := by
  have hG : ComputableInPolyTime (fun inst : RRPInstance => inst.network)
      encRRPInstance encHybridNetwork := encRRPInstance_network_polyTime id'
  have hn : ComputableInPolyTime (fun inst : RRPInstance => inst.network.numNodes)
      encRRPInstance encUnary := encHybridNetwork_numNodes_polyTime hG
  have hdem : ComputableInPolyTime (fun inst : RRPInstance => inst.demands)
      encRRPInstance (encList encDemand) := encRRPInstance_demands_polyTime id'
  have hmu : ComputableInPolyTime (fun inst : RRPInstance => inst.mu)
      encRRPInstance encRat := encRRPInstance_mu_polyTime id'
  have hkap : ComputableInPolyTime (fun inst : RRPInstance => inst.kappa)
      encRRPInstance encRat := encRRPInstance_kappa_polyTime id'
  have hfw : ComputableInPolyTime (fun inst : RRPInstance => fwAllPairs inst.network)
      encRRPInstance (encList (encOption encRat)) := computableInPolyTime_fwAllPairs.comp' hG
  have hwf : ComputableInPolyTime
      (fun inst : RRPInstance => !(checkWellFormed ⊤ inst && (inst.network.numSwitches == 1)))
      encRRPInstance encBool :=
    bool_not.comp' (bool_and' (computableInPolyTime_checkWellFormed ⊤)
      (unary_beq (encHybridNetwork_numSwitches_polyTime hG) (const 1)))
  have hcap : ComputableInPolyTime
      (fun inst : RRPInstance =>
        (List.range inst.network.numNodes).map fun v =>
          min (inst.network.extPortDegree v) inst.network.numNodes)
      encRRPInstance (encList encUnary) := by
    refine mapWithInput (encA := encUnary) (encB := encUnary) (range.comp' hn) ?_
    have hswl : ComputableInPolyTime
        (fun q : RRPInstance × ℕ => q.1.network.switchLinks)
        (encPair encRRPInstance encUnary) (encList (encPair encNat encNat)) :=
      encHybridNetwork_switchLinks_polyTime (hG.comp' (fst' id'))
    have hflt : ComputableInPolyTime
        (fun q : RRPInstance × ℕ => q.1.network.switchLinks.filter fun p => p.1 == q.2)
        (encPair encRRPInstance encUnary) (encList (encPair encNat encNat)) := by
      refine filterWithInput (encA := encPair encNat encNat) hswl ?_
      have hne : ComputableInPolyTime
          (fun s : (RRPInstance × ℕ) × (ℕ × ℕ) => decide (s.2.1 ≠ s.1.2))
          (encPair (encPair encRRPInstance encUnary) (encPair encNat encNat)) encBool :=
        decide_ne (fst' (snd' id')) (unary_to_binary.comp' (snd' (fst' id')))
      have hnot := bool_not.comp' hne
      have hf : (fun s : (RRPInstance × ℕ) × (ℕ × ℕ) => !decide (s.2.1 ≠ s.1.2)) =
          (fun s : (RRPInstance × ℕ) × (ℕ × ℕ) => s.2.1 == s.1.2) :=
        funext fun s => by by_cases h : s.2.1 = s.1.2 <;> simp [h]
      exact hf ▸ hnot
    have hdeg := (length_list (encPair encNat encNat)).comp' hflt
    have hmin := ite (unary_le' hdeg (hn.comp' (fst' id'))) hdeg (hn.comp' (fst' id'))
    convert hmin using 1
    funext q; simp only [HybridNetwork.extPortDegree_eq]
    by_cases h : (q.1.network.switchLinks.filter fun p => p.1 == q.2).length ≤ q.1.network.numNodes
    · simp only [decide_eq_true_eq, h, ↓reduceIte, min_eq_left h]
    · simp only [decide_eq_true_eq, h, ↓reduceIte, min_eq_right (le_of_not_ge h)]
  have heq_g : ∀ (l : List (Option ℚ)) (i : ℕ), l.getD (min l.length i) none = l.getD i none :=
    fun l i => by
      by_cases h : i < l.length
      · rw [Nat.min_eq_right (le_of_lt h)]
      · rw [Nat.min_eq_left (le_of_not_gt h), List.getD_eq_default _ _ (le_refl _),
          List.getD_eq_default _ _ (le_of_not_gt h)]
  have hdist_d : ComputableInPolyTime
      (fun q : RRPInstance × Demand =>
        (fwAllPairs q.1.network).getD (q.2.u * q.1.network.numNodes + q.2.v) none)
      (encPair encRRPInstance encDemand) (encOption encRat) := by
    have htbl : ComputableInPolyTime (fun q : RRPInstance × Demand => fwAllPairs q.1.network)
        (encPair encRRPInstance encDemand) (encList (encOption encRat)) := hfw.comp' (fst' id')
    have hlen := (length_list (encOption encRat)).comp' htbl
    have hidx := binary_add'
      (binary_mul' (encDemand_u_polyTime (snd' id'))
        (unary_to_binary.comp' (hn.comp' (fst' id'))))
      (encDemand_v_polyTime (snd' id'))
    have hget := listGetDWithInput (encA := encOption encRat) (fallback := none) htbl
      (binary_min_unary' hlen hidx)
    exact (funext fun q : RRPInstance × Demand =>
      heq_g (fwAllPairs q.1.network) (q.2.u * q.1.network.numNodes + q.2.v)) ▸ hget
  have hfltSome : ComputableInPolyTime
      (fun inst : RRPInstance =>
        inst.demands.filter fun d =>
          ((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).isSome)
      encRRPInstance (encList encDemand) :=
    filterWithInput (encA := encDemand) hdem (optionIsSome hdist_d)
  have hfltNone : ComputableInPolyTime
      (fun inst : RRPInstance =>
        inst.demands.filter fun d =>
          !((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).isSome)
      encRRPInstance (encList encDemand) :=
    filterWithInput (encA := encDemand) hdem (bool_not.comp' (optionIsSome hdist_d))
  have hsome : ComputableInPolyTime
      (fun inst : RRPInstance =>
        ((inst.demands.filter fun d =>
          ((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).isSome).map
          fun d => d.amount *
            ((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).getD 0).sum)
      encRRPInstance encRat :=
    computableInPolyTime_ratSum.comp'
      (mapWithInput (encA := encDemand) (encB := encRat) hfltSome
        (rat_mul' (encDemand_amount_polyTime (snd' id'))
          (optionGetDWithInput hdist_d (const (0 : ℚ)))))
  have hnone : ComputableInPolyTime
      (fun inst : RRPInstance =>
        ((inst.demands.filter fun d =>
          !((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).isSome).map
          fun d => d.amount * inst.mu).sum)
      encRRPInstance encRat :=
    computableInPolyTime_ratSum.comp'
      (mapWithInput (encA := encDemand) (encB := encRat) hfltNone
        (rat_mul' (encDemand_amount_polyTime (snd' id')) (hmu.comp' (fst' id'))))
  have hkNone : ComputableInPolyTime
      (fun inst : RRPInstance =>
        (inst.demands.filter fun d =>
          !((fwAllPairs inst.network).getD (d.u * inst.network.numNodes + d.v) none).isSome).length)
      encRRPInstance encUnary := (length_list encDemand).comp' hfltNone
  have hMbig : ComputableInPolyTime
      (fun inst : RRPInstance =>
        let G := inst.network; let n := G.numNodes; let dist := fwAllPairs G
        let someSum : ℚ := ((inst.demands.filter fun d =>
          (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
        someSum + inst.kappa + 1)
      encRRPInstance encRat := rat_add' (rat_add' hsome hkap) (const (1 : ℚ))
  have hBtot : ComputableInPolyTime
      (fun inst : RRPInstance =>
        let G := inst.network; let n := G.numNodes; let dist := fwAllPairs G
        let someSum : ℚ := ((inst.demands.filter fun d =>
          (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
        let noneSum : ℚ := ((inst.demands.filter fun d =>
          !(dist.getD (d.u * n + d.v) none).isSome).map fun d => d.amount * inst.mu).sum
        let kNone : ℕ := (inst.demands.filter fun d =>
          !(dist.getD (d.u * n + d.v) none).isSome).length
        let Mbig : ℚ := someSum + inst.kappa + 1
        someSum + noneSum + (kNone : ℚ) * Mbig)
      encRRPInstance encRat :=
    rat_add' (rat_add' hsome hnone)
      (rat_mul' (rat_natCast.comp' (unary_to_binary.comp' hkNone)) hMbig)
  have hedges : ComputableInPolyTime
      (fun inst : RRPInstance =>
        let G := inst.network; let n := G.numNodes; let dist := fwAllPairs G
        let someSum : ℚ := ((inst.demands.filter fun d =>
          (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
        let Mbig : ℚ := someSum + inst.kappa + 1
        (List.range n).flatMap fun u =>
          ((List.range n).filter fun v => decide (u < v)).map fun v =>
            let sav (a b : ℕ) : ℚ :=
              match inst.demands.find? (fun d => d.u == a && d.v == b) with
              | none => 0
              | some d =>
                match dist.getD (a * n + b) none with
                | none => Mbig
                | some s => if inst.mu ≤ s then d.amount * (s - inst.mu) else 0
            (⟨u, v, sav u v + sav v u⟩ : WeightedEdge))
      encRRPInstance (encList encWeightedEdge) := by
    have hsav : ComputableInPolyTime
        (fun p : RRPInstance × (ℕ × ℕ) =>
          let G := p.1.network; let n := G.numNodes; let dist := fwAllPairs G
          let someSum : ℚ := ((p.1.demands.filter fun d =>
            (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
              d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
          let Mbig : ℚ := someSum + p.1.kappa + 1
          match p.1.demands.find? (fun d => d.u == p.2.1 && d.v == p.2.2) with
          | none => (0 : ℚ)
          | some d =>
            match dist.getD (p.2.1 * n + p.2.2) none with
            | none => Mbig
            | some s => if p.1.mu ≤ s then d.amount * (s - p.1.mu) else 0)
        (encPair encRRPInstance (encPair encUnary encUnary)) encRat := by
      let encP := encPair encRRPInstance (encPair encUnary encUnary)
      have hfind : ComputableInPolyTime
          (fun p : RRPInstance × (ℕ × ℕ) =>
            p.1.demands.find? (fun d => d.u == p.2.1 && d.v == p.2.2))
          encP (encOption encDemand) := by
        refine findWithInput (encA := encDemand) (hdem.comp' (fst' id')) ?_
        have eqB {f g : ((RRPInstance × (ℕ × ℕ)) × Demand) → ℕ}
            (hf : ComputableInPolyTime f (encPair encP encDemand) encNat)
            (hg : ComputableInPolyTime g (encPair encP encDemand) encNat) :
            ComputableInPolyTime (fun s => f s == g s) (encPair encP encDemand) encBool :=
          (funext fun s => by by_cases h : f s = g s <;> simp [h] :
            (fun s => !decide (f s ≠ g s)) = fun s => f s == g s) ▸
            (bool_not.comp' (decide_ne hf hg))
        exact bool_and'
          (eqB (encDemand_u_polyTime (snd' id'))
            (unary_to_binary.comp' (fst' (snd' (fst' id')))))
          (eqB (encDemand_v_polyTime (snd' id'))
            (unary_to_binary.comp' (snd' (snd' (fst' id')))))
      have hdist_p : ComputableInPolyTime
          (fun s : (RRPInstance × (ℕ × ℕ)) × Demand =>
            (fwAllPairs s.1.1.network).getD
              (s.1.2.1 * s.1.1.network.numNodes + s.1.2.2) none)
          (encPair encP encDemand) (encOption encRat) :=
        listGetDWithInput (encA := encOption encRat) (fallback := none)
          (hfw.comp' (fst' (fst' id')))
          (unary_add' (unary_mul' (fst' (snd' (fst' id'))) (hn.comp' (fst' (fst' id'))))
            (snd' (snd' (fst' id'))))
      have hinner := optionElimWithInput (encA := encPair encP encDemand) (encB := encRat)
        (encC := encRat)
        (body := fun (s : (RRPInstance × (ℕ × ℕ)) × Demand) (x : ℚ) =>
          if decide (s.1.1.mu ≤ x) = true then s.2.amount * (x - s.1.1.mu) else 0)
        hdist_p (hMbig.comp' (fst' (fst' id')))
        (ite (rat_le' (hmu.comp' (fst' (fst' (fst' id')))) (snd' id'))
          (rat_mul' (encDemand_amount_polyTime (snd' (fst' id')))
            (rat_sub' (snd' id') (hmu.comp' (fst' (fst' (fst' id'))))))
          (const (0 : ℚ)))
      have houter := optionElimWithInput (encA := encP) (encB := encDemand) (encC := encRat)
        (body := fun (p : RRPInstance × (ℕ × ℕ)) (d : Demand) =>
          ((fwAllPairs p.1.network).getD (p.2.1 * p.1.network.numNodes + p.2.2) none).elim
            ((let G := p.1.network; let n := G.numNodes; let dist := fwAllPairs G
              let someSum : ℚ := ((p.1.demands.filter fun d =>
                (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
                  d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
              someSum + p.1.kappa + 1))
            (fun x => if decide (p.1.mu ≤ x) = true then d.amount * (x - p.1.mu) else 0))
        hfind (const (0 : ℚ)) hinner
      convert houter using 1
      funext p
      dsimp only
      cases p.1.demands.find? (fun d => d.u == p.2.1 && d.v == p.2.2) with
      | none => rfl
      | some d =>
        cases (fwAllPairs p.1.network).getD (p.2.1 * p.1.network.numNodes + p.2.2) none with
        | none => rfl
        | some s => simp only [Option.elim, decide_eq_true_eq]
    refine flatMapWithInput (encA := encUnary) (encB := encWeightedEdge) (range.comp' hn) ?_
    have hfltV : ComputableInPolyTime
        (fun q : RRPInstance × ℕ => (List.range q.1.network.numNodes).filter fun v =>
          decide (q.2 < v))
        (encPair encRRPInstance encUnary) (encList encUnary) :=
      filterWithInput (encA := encUnary) (range.comp' (hn.comp' (fst' id')))
        (unary_lt' (snd' (fst' id')) (snd' id'))
    refine mapWithInput (encA := encUnary) (encB := encWeightedEdge) hfltV ?_
    have hu_b : ComputableInPolyTime (fun s : (RRPInstance × ℕ) × ℕ => s.1.2)
        (encPair (encPair encRRPInstance encUnary) encUnary) encNat :=
      unary_to_binary.comp' (snd' (fst' id'))
    have hv_b : ComputableInPolyTime (fun s : (RRPInstance × ℕ) × ℕ => s.2)
        (encPair (encPair encRRPInstance encUnary) encUnary) encNat :=
      unary_to_binary.comp' (snd' id')
    have hs1 := hsav.comp' ((fst' (fst' id')).prod ((snd' (fst' id')).prod (snd' id')))
    have hs2 := hsav.comp' ((fst' (fst' id')).prod ((snd' id').prod (snd' (fst' id'))))
    exact encWeightedEdge_mk_polyTime hu_b hv_b (rat_add' hs1 hs2)
  rw [funext rrpToSB_eq]
  have htriv : ComputableInPolyTime
      (fun inst : RRPInstance =>
        let G := inst.network; let n := G.numNodes; let dist := fwAllPairs G
        let someSum : ℚ := ((inst.demands.filter fun d =>
          (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
            d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
        let kNone : ℕ := (inst.demands.filter fun d =>
          !(dist.getD (d.u * n + d.v) none).isSome).length
        kNone == 0 && decide (someSum ≤ inst.kappa))
      encRRPInstance encBool :=
    bool_and' (unary_beq hkNone (const 0)) (rat_le' hsome hkap)
  exact ite hwf (const (⟨0, [], [], 1⟩ : SimpleBMatchingInstance))
    (ite htriv (const (⟨0, [], [], 0⟩ : SimpleBMatchingInstance))
      (encSimpleBMatching_mk_polyTime hn hcap hedges (rat_sub' hBtot hkap)))

theorem theorem_seven : RRPSigmaZeroDeltaOne ∈ P encRRPInstance := by
  classical
  have hpt : ComputableInPolyTime rrpToSB encRRPInstance encSimpleBMatching :=
    computableInPolyTime_rrpToSB
  -- Step 2: Correctness `rrpToSB inst ∈ MaxWeightSimpleBMatching ↔ inst ∈ RRPSigmaZeroDeltaOne`
  have hiff : ∀ inst : RRPInstance,
      rrpToSB inst ∈ MaxWeightSimpleBMatching ↔ inst ∈ RRPSigmaZeroDeltaOne := by
    intro inst
    by_cases hvalid : inst.IsWellFormed ⊤ ∧ inst.network.numSwitches = 1
    · have hbool : (!(checkWellFormed ⊤ inst && (inst.network.numSwitches == 1))) = false := by
        simp [(checkWellFormed_iff ⊤ inst).mpr hvalid.1, hvalid.2]
      simp only [rrpToSB_eq, hbool, Bool.false_eq_true, ↓reduceIte]
      set G := inst.network
      set n := G.numNodes
      set dist := fwAllPairs G
      set someSum : ℚ := ((inst.demands.filter fun d =>
        (dist.getD (d.u * n + d.v) none).isSome).map fun d =>
          d.amount * (dist.getD (d.u * n + d.v) none).getD 0).sum
      set noneSum : ℚ := ((inst.demands.filter fun d =>
        !(dist.getD (d.u * n + d.v) none).isSome).map fun d => d.amount * inst.mu).sum
      set kNone : ℕ := (inst.demands.filter fun d =>
        !(dist.getD (d.u * n + d.v) none).isSome).length
      set Mbig : ℚ := someSum + inst.kappa + 1
      set Btot : ℚ := someSum + noneSum + (kNone : ℚ) * Mbig
      have hWF := hvalid.1
      have hsw1 := hvalid.2
      have hdist_eq : ∀ u v, dist.getD (u * n + v) none = fwDist G u v := fun _ _ => rfl
      have hsw_nn : ∀ a w, 0 ≤ staticWalkWeight G a w := by
        intro a w
        induction w generalizing a with
        | nil => simp
        | cons z zs ih =>
          simp only [staticWalkWeight_cons]
          have h0 : 0 ≤ (G.staticLinkWeight? a z).getD 0 := by
            cases hlw : G.staticLinkWeight? a z with
            | none => simp
            | some wt =>
              obtain ⟨e, he, _, rfl⟩ := (staticLinkWeight?_eq_some_iff hWF.1).mp hlw
              exact (hWF.1.1 e he).2.2.2
          exact add_nonneg h0 (ih z)
      -- Nonnegativity of `someSum`, `noneSum`, `Mbig`
      have hsome_nn : 0 ≤ someSum := by
        refine List.sum_nonneg fun q hq => ?_
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
        obtain ⟨hdmem, hsome⟩ := List.mem_filter.mp hd
        have hdlt := hWF.2.2.2.2.1 d hdmem
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hsome
        rw [hs, Option.getD_some]
        obtain ⟨⟨w, _, rfl⟩, _⟩ := (fwDist_spec hWF.1 hdlt.1 hdlt.2.1).1 s hs
        exact mul_nonneg (le_of_lt hdlt.2.2.2) (hsw_nn d.u w)
      have hnone_nn : 0 ≤ noneSum := by
        refine List.sum_nonneg fun q hq => ?_
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
        have hdlt := hWF.2.2.2.2.1 d (List.mem_filter.mp hd).1
        exact mul_nonneg (le_of_lt hdlt.2.2.2) hWF.2.1
      have hMbig_pos : 0 < Mbig := by have := hWF.2.2.1; dsimp [Mbig]; linarith
      -- Helper: static-only path characterization for `σ = 0, δ = 1`
      have hpath_char : ∀ (N : Finset (ℕ × ℕ)) (d : Demand), d ∈ inst.demands →
          ∀ p, FlowPath.IsValid G N d.u d.v p → FlowPath.SatisfiesBounds 0 1 ⊤ p →
            (∃ s, fwDist G d.u d.v = some s ∧ s ≤ FlowPath.weight G inst.mu d.u p) ∨
            (G.HasDynamicLink N d.u d.v ∧ inst.mu ≤ FlowPath.weight G inst.mu d.u p) := by
        intro N d hd p hp hb
        have hdlt := hWF.2.2.2.2.1 d hd
        -- `p` is nonempty since `d.u ≠ d.v`
        cases p with
        | nil => exact absurd hp hdlt.2.2.1
        | cons s0 rest =>
          cases hdyn : s0.isDynamic
          · -- First step is static → with `σ = 0`, EVERY step is static!
            have hall_stat : ∀ a b w, FlowPath.IsValid G N a b w →
                FlowPath.alternations w = 0 →
                (∀ st ∈ w, st.isDynamic = false) →
                ∃ sw : List ℕ, IsStaticWalk G a b sw ∧
                  staticWalkWeight G a sw = FlowPath.weight G inst.mu a w := by
              intro a b w
              induction w generalizing a with
              | nil => intro hw _ _; exact ⟨[], hw, rfl⟩
              | cons st rs ihw =>
                intro hw halt hst
                have hst0 : st.isDynamic = false := hst st List.mem_cons_self
                simp only [FlowPath.isValid_cons, hst0, Bool.false_eq_true,
                  ↓reduceIte] at hw
                obtain ⟨⟨wt, hhas⟩, hrest⟩ := hw
                have hrest_st : ∀ x ∈ rs, x.isDynamic = false := fun x hx =>
                  hst x (List.mem_cons_of_mem _ hx)
                have hrest_alt : FlowPath.alternations rs = 0 := by
                  cases rs with
                  | nil => rfl
                  | cons st2 rs2 =>
                    simp only [FlowPath.alternations_cons_cons] at halt
                    omega
                obtain ⟨sw, hsw, hswt⟩ := ihw st.next hrest hrest_alt hrest_st
                refine ⟨st.next :: sw, ⟨⟨wt, hhas⟩, hsw⟩, ?_⟩
                simp [ hst0, hswt]
            have h0alt : FlowPath.alternations (s0 :: rest) = 0 :=
              Nat.eq_zero_of_le_zero (by exact_mod_cast hb.1)
            have hall_false : ∀ st ∈ s0 :: rest, st.isDynamic = false := by
              have haux : ∀ (x : AugmentedStep) (xs : List AugmentedStep),
                  x.isDynamic = false → FlowPath.alternations (x :: xs) = 0 →
                  ∀ st ∈ x :: xs, st.isDynamic = false := by
                intro x xs
                induction xs generalizing x with
                | nil =>
                  intro hx _ st hst; simp only [List.mem_singleton] at hst; subst hst; exact hx
                | cons y ys ihy =>
                  intro hx halt st hst
                  simp only [FlowPath.alternations_cons_cons] at halt
                  have hy : y.isDynamic = false := by
                    cases hy' : y.isDynamic
                    · rfl
                    · simp [hx, hy'] at halt
                  simp only [List.mem_cons] at hst
                  rcases hst with rfl | hst'
                  · exact hx
                  · simp only [hx, hy, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                      zero_add] at halt
                    exact ihy y hy halt st (List.mem_cons.mpr hst')
              exact haux s0 rest hdyn h0alt
            obtain ⟨sw, hsw, hswt⟩ := hall_stat d.u d.v (s0 :: rest) hp h0alt hall_false
            obtain ⟨q, hq, hle⟩ := (fwDist_spec hWF.1 hdlt.1 hdlt.2.1).2 sw hsw
            left; exact ⟨q, hq, hswt ▸ hle⟩
          · -- First step is dynamic:
            -- with `δ = 1`, `rest` has NO dynamic links, and with `σ = 0`, `rest = []`!
            have h1dyn : FlowPath.dynamicCount (s0 :: rest) ≤ 1 := by
              have := hb.2.1; exact_mod_cast this
            have hrest_nil : rest = [] := by
              cases rest with
              | nil => rfl
              | cons s1 rest' =>
                have h0alt : FlowPath.alternations (s0 :: s1 :: rest') = 0 :=
                  Nat.eq_zero_of_le_zero (by exact_mod_cast hb.1)
                simp only [FlowPath.alternations_cons_cons, hdyn] at h0alt
                have hs1 : s1.isDynamic = true := by
                  cases hs1' : s1.isDynamic
                  · simp [hs1'] at h0alt
                  · rfl
                simp [FlowPath.dynamicCount_eq, hdyn, hs1] at h1dyn
            subst hrest_nil
            simp only [FlowPath.isValid_nil, FlowPath.isValid_cons, hdyn, ↓reduceIte] at hp
            obtain ⟨hdyn_link, hs0_eq⟩ := hp
            rw [hs0_eq] at hdyn_link
            right; exact ⟨hdyn_link, by simp [ hdyn]⟩
      -- Handle the `kNone == 0 ∧ someSum ≤ inst.kappa` branch
      by_cases htriv : kNone == 0 && decide (someSum ≤ inst.kappa)
      · simp only [htriv, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at htriv
        have hyes : (⟨0, [], [], 0⟩ : SimpleBMatchingInstance) ∈ MaxWeightSimpleBMatching :=
          ⟨⟨⟨(fun _ h => by cases h), List.nodup_nil⟩, rfl, (fun _ h => by dsimp only at h; omega)⟩,
            ∅, ⟨(fun _ h => by simp at h), (fun _ h => by dsimp only at h; omega)⟩,
            by simp [matchingWeight_eq_sum]⟩
        refine ⟨fun _ => ?_, fun _ => hyes⟩
        -- Static routing alone witnesses `inst ∈ RRPSigmaZeroDeltaOne`!
        have hall_some : ∀ d ∈ inst.demands, ∃ s, fwDist G d.u d.v = some s := by
          intro d hd
          by_contra hnone
          have hmem : d ∈ inst.demands.filter fun d =>
              !(dist.getD (d.u * n + d.v) none).isSome := by
            rw [List.mem_filter]; refine ⟨hd, ?_⟩
            cases hs : dist.getD (d.u * n + d.v) none with
            | none => rfl
            | some s => exact absurd ⟨s, hs⟩ hnone
          have hpos : 0 < kNone := List.length_pos_of_mem hmem
          omega
        have hsp_ex : ∀ d (hd : d ∈ inst.demands),
            ∃ w, IsStaticWalk G d.u d.v w ∧
              staticWalkWeight G d.u w = (hall_some d hd).choose := fun d hd =>
          ((fwDist_spec hWF.1 (hWF.2.2.2.2.1 d hd).1 (hWF.2.2.2.2.1 d hd).2.1).1
            (hall_some d hd).choose (hall_some d hd).choose_spec).1
        choose sp hsp using hsp_ex
        refine ⟨⟨hWF, ∅, ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩,
          fun u v =>
            match inst.demands.find? (fun d => d.u == u && d.v == v) with
            | none => []
            | some d => if hd : d ∈ inst.demands then (sp d hd).map fun x => ⟨x, false⟩ else [],
          ?_, ?_⟩, hsw1⟩
        · intro d hd
          have hfind : inst.demands.find? (fun d' => d'.u == d.u && d'.v == d.v) = some d := by
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
            have hnd := hWF.2.2.2.2.2
            have hex : ∃ d' ∈ inst.demands, (d'.u == inst.demands[idx].u &&
                d'.v == inst.demands[idx].v) = true := ⟨_, List.getElem_mem hidx, by simp⟩
            obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
            have hmem' := List.mem_of_find?_eq_some hd'
            have hp' := List.find?_some hd'
            simp only [Bool.and_eq_true, beq_iff_eq] at hp'
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem'
            have hji : j = idx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
              (a₁ := ⟨j, by simpa using hj⟩) (a₂ := ⟨idx, by simpa using hidx⟩)
              (by simp [hp'.1, hp'.2]))
            subst hji; exact hd'
          simp only [hfind, hd, ↓reduceDIte]
          have hst_val : ∀ a b sw, IsStaticWalk G a b sw →
              FlowPath.IsValid G ∅ a b (sw.map fun x => ⟨x, false⟩) ∧
              FlowPath.alternations (sw.map fun x => ⟨x, false⟩) = 0 ∧
              FlowPath.dynamicCount (sw.map fun x => ⟨x, false⟩) = 0 ∧
              FlowPath.weight G inst.mu a (sw.map fun x => ⟨x, false⟩) =
                staticWalkWeight G a sw := by
            intro a b sw hsw
            induction sw generalizing a with
            | nil => exact ⟨hsw, rfl, rfl, rfl⟩
            | cons x xs ih =>
              obtain ⟨⟨wt, hhas⟩, hxs⟩ := hsw
              obtain ⟨hv, ha, hd', hwt⟩ := ih x hxs
              refine ⟨⟨⟨wt, hhas⟩, hv⟩, ?_, ?_, ?_⟩
              · cases xs with
                | nil => rfl
                | cons y ys =>
                  simp only [List.map_cons, FlowPath.alternations_cons_cons,
                      bne_self_eq_false,
                    Bool.false_eq_true, ↓reduceIte, zero_add] at ha ⊢
                  exact ha
              · simp [FlowPath.dynamicCount_eq]
              · simp [ hwt]
          obtain ⟨hv, ha, hd', _⟩ := hst_val d.u d.v (sp d hd) (hsp d hd).1
          exact ⟨hv, by simp [FlowPath.satisfiesBounds_iff, ha, hd']⟩
        · refine le_trans ?_ htriv.2
          have hst_wt : ∀ a sw,
              FlowPath.weight G inst.mu a (sw.map fun x => ⟨x, false⟩) =
                staticWalkWeight G a sw := by
            intro a sw
            induction sw generalizing a with
            | nil => rfl
            | cons x xs ih => simp [ ih x]
          have hfilt_eq : inst.demands.filter (fun d => (dist.getD (d.u * n + d.v) none).isSome) =
              inst.demands := List.filter_eq_self.mpr fun d hd => by
            obtain ⟨s, hs⟩ := hall_some d hd; rw [hdist_eq, hs]; rfl
          simp only [totalWorkloadCost_eq]
          dsimp only [someSum]
          rw [hfilt_eq]
          refine le_of_eq (congrArg List.sum (List.map_congr_left fun d hd => ?_))
          have hfind : inst.demands.find? (fun d' => d'.u == d.u && d'.v == d.v) = some d := by
            obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
            have hnd := hWF.2.2.2.2.2
            have hfind_isSome : (inst.demands.find? fun d' =>
                d'.u == inst.demands[idx].u && d'.v == inst.demands[idx].v).isSome = true :=
              List.find?_isSome.mpr ⟨_, List.getElem_mem hidx, by simp⟩
            obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hfind_isSome
            have hmem' := List.mem_of_find?_eq_some hd'
            have hp' := List.find?_some hd'
            simp only [Bool.and_eq_true, beq_iff_eq] at hp'
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem'
            have hji : j = idx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
              (a₁ := ⟨j, by simpa using hj⟩) (a₂ := ⟨idx, by simpa using hidx⟩)
              (by simp [hp'.1, hp'.2]))
            subst hji; exact hd'
          simp only [hfind, hd, ↓reduceDIte]
          obtain ⟨s, hs⟩ := hall_some d hd
          have hs_eq : (dist.getD (d.u * n + d.v) none).getD 0 = s := by
            rw [hdist_eq, hs]; rfl
          have hch : (hall_some d hd).choose = s :=
            Option.some.inj ((hall_some d hd).choose_spec.symm.trans hs)
          rw [hs_eq, ← hch, ← (hsp d hd).2, ← hst_wt d.u (sp d hd)]
      · -- Non-trivial branch: `0 < Btot - inst.kappa`, build exact `SimpleBMatchingInstance`!
        simp only [htriv]
        have hT_nn : 0 ≤ Btot - inst.kappa := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at htriv
          by_cases hk0 : kNone = 0
          · have hgt : inst.kappa < someSum := lt_of_not_ge (htriv hk0)
            dsimp [Btot]; rw [hk0]; push_cast; linarith
          · have hk1 : (1 : ℚ) ≤ (kNone : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
            have h1 : Mbig ≤ (kNone : ℚ) * Mbig := by nlinarith
            dsimp [Btot, Mbig] at *; linarith
        set sav : ℕ → ℕ → ℚ := fun a b =>
          match inst.demands.find? (fun d => d.u == a && d.v == b) with
          | none => 0
          | some d =>
            match dist.getD (a * n + b) none with
            | none => Mbig
            | some s => if inst.mu ≤ s then d.amount * (s - inst.mu) else 0
        set edges : List WeightedEdge := (List.range n).flatMap fun u =>
          ((List.range n).filter fun v => decide (u < v)).map fun v =>
            ⟨u, v, sav u v + sav v u⟩
        set cap := (List.range n).map fun v => min (G.extPortDegree v) n
        have hsb_wf : (⟨n, cap, edges, Btot -
          inst.kappa⟩ : SimpleBMatchingInstance).IsWellFormed := by
          refine ⟨⟨fun e he => ?_, ?_⟩, by simp [cap], fun v hv => ?_⟩
          · simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              decide_eq_true_eq] at he
            obtain ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩ := he
            have hsav_nn : ∀ a b, 0 ≤ sav a b := fun a b => by
              dsimp only [sav]
              cases hf : inst.demands.find? (fun d => d.u == a && d.v == b) with
              | none => exact le_rfl
              | some d =>
                have hdm := List.mem_of_find?_eq_some hf
                have hdpos := (hWF.2.2.2.2.1 d hdm).2.2.2
                cases hgd : dist.getD (a * n + b) none with
                | none => exact le_of_lt hMbig_pos
                | some s =>
                  simp only
                  split_ifs with hle
                  · exact mul_nonneg (le_of_lt hdpos) (sub_nonneg.mpr hle)
                  · exact le_rfl
            exact ⟨hu, hv, Nat.ne_of_lt huv, add_nonneg (hsav_nn u v) (hsav_nn v u)⟩
          · have hnd : edges.Nodup := by
              rw [List.nodup_flatMap]
              refine ⟨fun u _ => (List.nodup_range.filter _).map fun _ _ h => by cases h; rfl,
                List.nodup_range.pairwise_of_forall_ne fun u1 _ u2 _ hne p hp1 hp2 => ?_⟩
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
              obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
              exact hne (by cases h2; rfl)
            refine hnd.map_on fun e1 he1 e2 he2 heq => ?_
            simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
              decide_eq_true_eq] at he1 he2
            obtain ⟨u1, _, v1, ⟨_, huv1⟩, rfl⟩ := he1
            obtain ⟨u2, _, v2, ⟨_, huv2⟩, rfl⟩ := he2
            have hpk := Prod.mk.inj heq
            simp only [min_eq_left (le_of_lt huv1), max_eq_right (le_of_lt huv1),
              min_eq_left (le_of_lt huv2), max_eq_right (le_of_lt huv2)] at hpk
            obtain ⟨rfl, rfl⟩ := hpk
            rfl
          · rw [List.getD_eq_getElem _ _ (by simp [cap, hv])]
            simp [cap]
        have hfind_eq : ∀ d ∈ inst.demands,
            inst.demands.find? (fun d' => d'.u == d.u && d'.v == d.v) = some d := by
          intro d hd
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hd
          have hnd := hWF.2.2.2.2.2
          have hfind_isSome : (inst.demands.find? fun d' =>
              d'.u == inst.demands[idx].u && d'.v == inst.demands[idx].v).isSome = true :=
            List.find?_isSome.mpr ⟨_, List.getElem_mem hidx, by simp⟩
          obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hfind_isSome
          have hmem' := List.mem_of_find?_eq_some hd'
          have hp' := List.find?_some hd'
          simp only [Bool.and_eq_true, beq_iff_eq] at hp'
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem'
          have hji : j = idx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨j, by simpa using hj⟩) (a₂ := ⟨idx, by simpa using hidx⟩)
            (by simp [hp'.1, hp'.2]))
          subst hji; exact hd'
        -- Helper: decompose `∑_{e ∈ M} (sav e.u e.v + sav e.v e.u)` into `∑_{d ∈ D, {d.u, d.v} ∈ M}
        -- sav d.u d.v`
        have hM_weight : ∀ M : Finset WeightedEdge, (∀ e ∈ M, e ∈ edges) →
            matchingWeight M =
              (inst.demands.map fun d =>
                if (⟨min d.u d.v, max d.u d.v, sav (min d.u d.v) (max d.u d.v) +
                    sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M
                then sav d.u d.v else 0).sum := by
          intro M hM
          -- Express `matchingWeight M` as sum over `e ∈ edges` of `if e ∈ M then e.weight else 0`
          have hsum_M : matchingWeight M =
              ∑ e ∈ M, (sav e.u e.v + sav e.v e.u) := by
            refine Finset.sum_congr rfl fun e he => ?_
            have := hM e he
            simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter,
              List.mem_range] at this
            obtain ⟨u, _, v, _, rfl⟩ := this; rfl
          rw [hsum_M, Finset.sum_add_distrib]
          have hD_nd : inst.demands.Nodup :=
            List.Nodup.of_map (fun d : Demand => (d.u, d.v)) hWF.2.2.2.2.2
          rw [← List.sum_toFinset _ hD_nd]
          have hpart : ∑ d ∈ inst.demands.toFinset,
              (if (⟨min d.u d.v, max d.u d.v, sav (min d.u d.v) (max d.u d.v) +
                  sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M
               then sav d.u d.v else 0) =
              (∑ d ∈ inst.demands.toFinset.filter (fun d => d.u < d.v),
                if (⟨d.u, d.v, sav d.u d.v +
                  sav d.v d.u⟩ : WeightedEdge) ∈ M then sav d.u d.v else 0) +
              (∑ d ∈ inst.demands.toFinset.filter (fun d => d.v < d.u),
                if (⟨d.v, d.u, sav d.v d.u +
                  sav d.u d.v⟩ : WeightedEdge) ∈ M then sav d.u d.v else 0) := by
            rw [← Finset.sum_filter_add_sum_filter_not inst.demands.toFinset (fun d => d.u < d.v)]
            congr 1
            · refine Finset.sum_congr rfl fun d hd => ?_
              have hlt : d.u < d.v := (Finset.mem_filter.mp hd).2
              simp [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
            · have hfeq : inst.demands.toFinset.filter (fun d => ¬ d.u < d.v) =
                  inst.demands.toFinset.filter (fun d => d.v < d.u) := by
                ext d; simp only [Finset.mem_filter, List.mem_toFinset]
                refine ⟨fun ⟨h1, h2⟩ => ⟨h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
                have := (hWF.2.2.2.2.1 d h1).2.2.1; omega
              rw [hfeq]
              refine Finset.sum_congr rfl fun d hd => ?_
              have hlt : d.v < d.u := (Finset.mem_filter.mp hd).2
              simp [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
          rw [hpart]
          congr 1
          · -- `∑ e ∈ M, sav e.u e.v = ∑ d ∈ D.filter (d.u < d.v),`
            -- `if edge(d) ∈ M then sav d.u d.v else 0`
            -- Biject `M.filter (fun e => ∃ d ∈ D, d.u = e.u ∧ d.v = e.v)` with `D.filter (d.u < d.v
            -- ∧ edge(d) ∈ M)`
            rw [← Finset.sum_filter_ne_zero]
            symm; rw [← Finset.sum_filter_ne_zero]
            refine Finset.sum_bij (fun d _ => ⟨d.u, d.v, sav d.u d.v + sav d.v d.u⟩)
              (fun d hd => ?_) (fun d1 hd1 d2 hd2 heq => ?_) (fun e he => ?_) (fun d hd => ?_)
            · simp only [Finset.mem_filter, List.mem_toFinset] at hd ⊢
              split_ifs at hd with hmem
              · exact ⟨hmem, hd.2⟩
              · exact absurd rfl hd.2
            · simp only [Finset.mem_filter, List.mem_toFinset] at hd1 hd2
              have hpair : (d1.u, d1.v) = (d2.u, d2.v) :=
                Prod.ext (congrArg WeightedEdge.u heq) (congrArg WeightedEdge.v heq)
              obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hd1.1.1
              obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hd2.1.1
              have hi : i1 = i2 :=
                congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hWF.2.2.2.2.2)
                (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ :=
                  ⟨i2, by simpa using hi2⟩) (by simpa using hpair))
              subst hi; rfl
            · simp only [Finset.mem_filter] at he
              have he_edge := hM e he.1
              simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq] at he_edge
              obtain ⟨u, _, v, ⟨_, huv⟩, rfl⟩ := he_edge
              have hne0 := he.2
              dsimp only [sav] at hne0
              cases hf : inst.demands.find? (fun d => d.u == u && d.v == v) with
              | none => simp [hf] at hne0
              | some d =>
                have hdm := List.mem_of_find?_eq_some hf
                have hdp := List.find?_some hf
                simp only [Bool.and_eq_true, beq_iff_eq] at hdp
                refine ⟨d, ?_, by simp [hdp.1, hdp.2]⟩
                simp only [Finset.mem_filter, List.mem_toFinset]
                refine ⟨⟨hdm, by rw [hdp.1, hdp.2]; exact huv⟩, ?_⟩
                have hm' : (⟨d.u, d.v, sav d.u d.v + sav d.v d.u⟩ : WeightedEdge) ∈ M := by
                  rw [hdp.1, hdp.2]; exact he.1
                simp only [hm', ↓reduceIte]; rw [hdp.1, hdp.2]; exact he.2
            · simp only [Finset.mem_filter] at hd
              split_ifs at hd with hm
              · simp [hm]
              · exact absurd rfl hd.2
          · -- `∑ e ∈ M, sav e.v e.u = ∑ d ∈ D.filter (d.v < d.u),`
            -- `if edge(d) ∈ M then sav d.u d.v else 0`
            rw [← Finset.sum_filter_ne_zero]
            symm; rw [← Finset.sum_filter_ne_zero]
            refine Finset.sum_bij (fun d _ => ⟨d.v, d.u, sav d.v d.u + sav d.u d.v⟩)
              (fun d hd => ?_) (fun d1 hd1 d2 hd2 heq => ?_) (fun e he => ?_) (fun d hd => ?_)
            · simp only [Finset.mem_filter, List.mem_toFinset] at hd ⊢
              split_ifs at hd with hmem
              · exact ⟨hmem, hd.2⟩
              · exact absurd rfl hd.2
            · simp only [Finset.mem_filter, List.mem_toFinset] at hd1 hd2
              have hpair : (d1.u, d1.v) = (d2.u, d2.v) :=
                Prod.ext (congrArg WeightedEdge.v heq) (congrArg WeightedEdge.u heq)
              obtain ⟨i1, hi1, rfl⟩ := List.mem_iff_getElem.mp hd1.1.1
              obtain ⟨i2, hi2, rfl⟩ := List.mem_iff_getElem.mp hd2.1.1
              have hi : i1 = i2 :=
                congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hWF.2.2.2.2.2)
                (a₁ := ⟨i1, by simpa using hi1⟩) (a₂ :=
                  ⟨i2, by simpa using hi2⟩) (by simpa using hpair))
              subst hi; rfl
            · simp only [Finset.mem_filter] at he
              have he_edge := hM e he.1
              simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq] at he_edge
              obtain ⟨u, _, v, ⟨_, huv⟩, rfl⟩ := he_edge
              have hne0 := he.2
              dsimp only [sav] at hne0
              cases hf : inst.demands.find? (fun d => d.u == v && d.v == u) with
              | none => simp [hf] at hne0
              | some d =>
                have hdm := List.mem_of_find?_eq_some hf
                have hdp := List.find?_some hf
                simp only [Bool.and_eq_true, beq_iff_eq] at hdp
                refine ⟨d, ?_, by simp [hdp.1, hdp.2]⟩
                simp only [Finset.mem_filter, List.mem_toFinset]
                refine ⟨⟨hdm, by rw [hdp.1, hdp.2]; exact huv⟩, ?_⟩
                have hm' : (⟨d.v, d.u, sav d.v d.u + sav d.u d.v⟩ : WeightedEdge) ∈ M := by
                  rw [hdp.1, hdp.2]; exact he.1
                simp only [hm', ↓reduceIte]; rw [hdp.1, hdp.2]; exact he.2
            · simp only [Finset.mem_filter] at hd
              split_ifs at hd with hm
              · simp [hm]
              · exact absurd rfl hd.2
        change (⟨n, cap, edges, Btot - inst.kappa⟩ : SimpleBMatchingInstance) ∈
            MaxWeightSimpleBMatching ↔ _
        constructor
        · -- `MaxWeightSimpleBMatching → RRPSigmaZeroDeltaOne`
          rintro ⟨_, M, ⟨hM_sub, hM_deg⟩, hM_wt⟩
          -- First: EVERY demand with `dist = none` MUST be matched in `M`!
          have hM_covers_none : ∀ d ∈ inst.demands, dist.getD (d.u * n + d.v) none = none →
              (⟨min d.u d.v, max d.u d.v, sav (min d.u d.v) (max d.u d.v) +
                  sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M := by
            intro d0 hd0 hnone0
            by_contra hnotM
            -- Upper-bound `matchingWeight M`
            rw [hM_weight M hM_sub] at hM_wt
            have hupper : (inst.demands.map fun d =>
                if (⟨min d.u d.v, max d.u d.v, sav (min d.u d.v) (max d.u d.v) +
                    sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M
                then sav d.u d.v else 0).sum ≤ someSum + ((kNone : ℚ) - 1) * Mbig := by
              -- Split into `isSome` and `!isSome`
              have hsplit_sum : ∀ (L : List Demand) (f : Demand → ℚ) (p : Demand → Bool),
                  (L.map f).sum =
                    ((L.filter p).map f).sum + ((L.filter fun x => !p x).map f).sum := by
                intro L f p
                induction L with
                | nil => simp
                | cons a as ih =>
                  simp only [List.map_cons, List.sum_cons, List.filter_cons]
                  cases p a <;> simp [ih] <;> ring
              rw [hsplit_sum inst.demands _ (fun d => (dist.getD (d.u * n + d.v) none).isSome)]
              have h1 : ((inst.demands.filter fun d => (dist.getD (d.u * n +
                d.v) none).isSome).map fun d =>
                  if (⟨min d.u d.v, max d.u d.v, sav (min d.u d.v) (max d.u d.v) +
                      sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M
                  then sav d.u d.v else 0).sum ≤ someSum := by
                dsimp only [someSum]
                have hle_map : ∀ (L : List Demand) (f g : Demand → ℚ), (∀ x ∈ L, f x ≤ g x) →
                    (L.map f).sum ≤ (L.map g).sum := by
                  intro L f g hfg
                  induction L with
                  | nil => simp
                  | cons a as ih =>
                    simp only [List.map_cons, List.sum_cons]
                    exact add_le_add (hfg a List.mem_cons_self)
                      (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))
                refine hle_map _ _ _ fun d hd => ?_
                obtain ⟨hdmem, hdsome⟩ := List.mem_filter.mp hd
                obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hdsome
                have hdpos := (hWF.2.2.2.2.1 d hdmem).2.2.2
                obtain ⟨⟨w, _, rfl⟩, _⟩ := (fwDist_spec hWF.1 (hWF.2.2.2.2.1 d hdmem).1
                  (hWF.2.2.2.2.1 d hdmem).2.1).1 s hs
                have hs_nn : 0 ≤ staticWalkWeight G d.u w := hsw_nn d.u w
                simp only [hs, Option.getD_some]
                split_ifs with hmem
                · simp only [sav, hfind_eq d hdmem, hs]
                  split_ifs with hle
                  · have := hWF.2.1; nlinarith
                  · exact mul_nonneg (le_of_lt hdpos) hs_nn
                · exact mul_nonneg (le_of_lt hdpos) hs_nn
              have h2 : ((inst.demands.filter fun d => !(dist.getD (d.u * n +
                d.v) none).isSome).map fun d =>
                  if (⟨min d.u d.v, max d.u d.v, sav (min d.u d.v) (max d.u d.v) +
                      sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M
                  then sav d.u d.v else 0).sum ≤ ((kNone : ℚ) - 1) * Mbig := by
                set Lnone := inst.demands.filter fun d => !(dist.getD (d.u * n + d.v) none).isSome
                have hd0_in : d0 ∈ Lnone := List.mem_filter.mpr ⟨hd0, by rw [hnone0]; rfl⟩
                obtain ⟨L1, L2, hL_eq⟩ := List.append_of_mem hd0_in
                have hlen_L : L1.length + L2.length + 1 = kNone := by
                  have := congrArg List.length hL_eq
                  simp only [List.length_append, List.length_cons] at this
                  dsimp [kNone, Lnone] at *; omega
                have hbound_el : ∀ d ∈ Lnone,
                    (if (⟨min d.u d.v, max d.u d.v, sav (min d.u d.v) (max d.u d.v) +
                        sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M
                     then sav d.u d.v else 0) ≤ Mbig := by
                  intro d hd
                  obtain ⟨hdmem, hdnone⟩ := List.mem_filter.mp hd
                  have hdn : dist.getD (d.u * n + d.v) none = none := by
                    cases hs : dist.getD (d.u * n + d.v) none <;> simp_all
                  split_ifs
                  · dsimp only [sav]; rw [hfind_eq d hdmem, hdn]
                  · exact le_of_lt hMbig_pos
                have hsum_le_const : ∀ (L : List Demand) (f : Demand → ℚ),
                    (∀ x ∈ L, f x ≤ Mbig) → (L.map f).sum ≤ (L.length : ℚ) * Mbig := by
                  intro L f hf
                  induction L with
                  | nil => simp
                  | cons a as ih =>
                    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                      Nat.cast_one]
                    have h1 := hf a List.mem_cons_self
                    have h2 := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
                    linarith
                rw [hL_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
                simp only [hnotM, ↓reduceIte, zero_add]
                have h1' :=
                  hsum_le_const L1 _ (fun x hx => hbound_el x (hL_eq ▸ List.mem_append_left _ hx))
                have h2' :=
                  hsum_le_const L2 _ (fun x hx =>
                    hbound_el x (hL_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)))
                have hcast : ((L1.length : ℚ) + (L2.length : ℚ)) = (kNone : ℚ) - 1 := by
                  have : (L1.length : ℚ) + (L2.length : ℚ) + 1 = (kNone : ℚ) := by
                    exact_mod_cast hlen_L
                  linarith
                have hmul : ((L1.length : ℚ) + (L2.length : ℚ)) * Mbig =
                    ((kNone : ℚ) - 1) * Mbig := by rw [hcast]
                linarith
              linarith
            dsimp [Btot, Mbig] at hM_wt hupper; linarith
          -- Build configuration `N` on switch `0` realizing `M`!
          let portList (v : ℕ) : List ℕ :=
            (List.range G.switchLinks.length).filter fun i => (G.switchLinks.getD i (0, 0)).1 == v
          have hportList_len : ∀ v, (portList v).length = G.extPortDegree v := fun v => by
            have hmap : (List.range G.switchLinks.length).map
                (fun i => G.switchLinks.getD i (0, 0)) = G.switchLinks := by
              refine List.ext_getElem (by simp) fun i hi _ => ?_
              simp only [List.getElem_map, List.getElem_range]
              rw [List.getD_eq_getElem _ _ (by simpa using hi)]
            simp only [portList, HybridNetwork.extPortDegree_eq]
            have h := congrArg (fun l : List (ℕ × ℕ) => (l.filter fun p => p.1 == v).length) hmap
            rw [List.filter_map, List.length_map] at h
            exact h
          let Mlist := M.toList
          have hMlist_nd : Mlist.Nodup := Finset.nodup_toList M
          let incList (v : ℕ) : List WeightedEdge :=
            Mlist.filter fun e => decide (e.u = v ∨ e.v = v)
          have hinc_len : ∀ v < n, (incList v).length ≤ (portList v).length := fun v hv => by
            rw [hportList_len]
            have hcard : (incList v).length = (M.filter fun e => e.u = v ∨ e.v = v).card := by
              rw [← List.toFinset_card_of_nodup (hMlist_nd.filter _)]
              congr 1; ext e; simp [Mlist]
            rw [hcard]
            have hdeg := hM_deg v hv
            have hcap : cap.getD v 0 = min (G.extPortDegree v) n := by
              rw [List.getD_eq_getElem _ _ (by simp [cap, hv])]; simp [cap]
            rw [hcap] at hdeg
            omega
          let portOfEdge (v : ℕ) (e : WeightedEdge) : ℕ :=
            (portList v).getD ((incList v).idxOf e) 0
          let N : Finset (ℕ × ℕ) := M.image fun e =>
            (min (portOfEdge e.u e) (portOfEdge e.v e), max (portOfEdge e.u e) (portOfEdge e.v e))
          have hport_spec : ∀ v < n, ∀ e ∈ M, e.u = v ∨ e.v = v →
              portOfEdge v e < G.switchLinks.length ∧
                (G.switchLinks.getD (portOfEdge v e) (0, 0)).1 = v := by
            intro v hv e he hinc
            have he_inc : e ∈ incList v :=
              List.mem_filter.mpr ⟨Finset.mem_toList.mpr he, decide_eq_true hinc⟩
            have hidx : (incList v).idxOf e < (portList v).length :=
              lt_of_lt_of_le (List.idxOf_lt_length_of_mem he_inc) (hinc_len v hv)
            have hpmem : portOfEdge v e ∈ portList v := by
              dsimp only [portOfEdge]
              rw [List.getD_eq_getElem (portList v) 0 hidx]
              exact List.getElem_mem hidx
            simp only [portList, List.mem_filter, List.mem_range, beq_iff_eq] at hpmem
            exact hpmem
          have hport_inj : ∀ v < n, ∀ e1 ∈ M, ∀ e2 ∈ M, (e1.u = v ∨ e1.v = v) →
            (e2.u = v ∨ e2.v = v) →
              portOfEdge v e1 = portOfEdge v e2 → e1 = e2 := by
            intro v hv e1 he1 e2 he2 h1 h2 hpeq
            have hi1 : (incList v).idxOf e1 < (portList v).length :=
              lt_of_lt_of_le (List.idxOf_lt_length_of_mem (List.mem_filter.mpr
                ⟨Finset.mem_toList.mpr he1, decide_eq_true h1⟩))
                (hinc_len v hv)
            have hi2 : (incList v).idxOf e2 < (portList v).length :=
              lt_of_lt_of_le (List.idxOf_lt_length_of_mem (List.mem_filter.mpr
                ⟨Finset.mem_toList.mpr he2, decide_eq_true h2⟩))
                (hinc_len v hv)
            have hndp : (portList v).Nodup := List.nodup_range.filter _
            have hgeteq : (portList v)[(incList v).idxOf e1]'hi1 =
              (portList v)[(incList v).idxOf e2]'hi2 := by
              dsimp only [portOfEdge] at hpeq
              rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at hpeq
              exact hpeq
            have hidx_eq : (incList v).idxOf e1 = (incList v).idxOf e2 :=
              congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hndp)
                (a₁ := ⟨_, hi1⟩) (a₂ := ⟨_, hi2⟩) hgeteq)
            exact (List.idxOf_inj (List.mem_filter.mpr ⟨Finset.mem_toList.mpr he1,
              decide_eq_true h1⟩)).mp hidx_eq
          have hN_cfg : G.IsConfiguration N := by
            refine ⟨fun q hq => ?_, fun q1 hq1 q2 hq2 hne => ?_⟩
            · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
              have he_e := hM_sub e he
              simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq] at he_e
              obtain ⟨u, hu, v, ⟨hv, huv⟩, rfl⟩ := he_e
              have hp1 := hport_spec u hu _ he (Or.inl rfl)
              have hp2 := hport_spec v hv _ he (Or.inr rfl)
              have hpne : portOfEdge u ⟨u, v, sav u v + sav v u⟩ ≠
                portOfEdge v ⟨u, v, sav u v + sav v u⟩ := fun h => by
                have := hp1.2; rw [h, hp2.2] at this; omega
              have hsw_eq : (G.switchLinks.getD (portOfEdge u ⟨u, v, sav u v + sav v u⟩) (0, 0)).2 =
                  (G.switchLinks.getD (portOfEdge v ⟨u, v, sav u v + sav v u⟩) (0, 0)).2 := by
                have hs1 : (G.switchLinks.getD (portOfEdge u ⟨u, v, sav u v + sav v u⟩) (0, 0)).2 <
                    G.numSwitches := by
                  rw [List.getD_eq_getElem _ _ hp1.1]
                  exact (hWF.1.2.2.1 _ (List.getElem_mem hp1.1)).2
                have hs2 : (G.switchLinks.getD (portOfEdge v ⟨u, v, sav u v + sav v u⟩) (0, 0)).2 <
                    G.numSwitches := by
                  rw [List.getD_eq_getElem _ _ hp2.1]
                  exact (hWF.1.2.2.1 _ (List.getElem_mem hp2.1)).2
                omega
              dsimp only
              refine ⟨by omega, by omega, ?_⟩
              by_cases hlt : portOfEdge u ⟨u, v, sav u v + sav v u⟩ ≤
                  portOfEdge v ⟨u, v, sav u v + sav v u⟩
              · rw [min_eq_left hlt, max_eq_right hlt]; exact hsw_eq
              · rw [min_eq_right (le_of_not_ge hlt), max_eq_left (le_of_not_ge hlt)]
                exact hsw_eq.symm
            · obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp hq1
              obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.mp hq2
              have he12 : e1 ≠ e2 := fun h => hne (by rw [h])
              have hlt1 := hsb_wf.1.1 e1 (hM_sub e1 he1)
              have hlt2 := hsb_wf.1.1 e2 (hM_sub e2 he2)
              dsimp only at hlt1 hlt2
              have hdisj_ports : ∀ a b, (a = e1.u ∨ a = e1.v) → (b = e2.u ∨ b = e2.v) →
                  portOfEdge a e1 ≠ portOfEdge b e2 := by
                intro a b ha hb hpeq
                have ha_lt : a < n := by rcases ha with rfl | rfl <;> omega
                have hb_lt : b < n := by rcases hb with rfl | rfl <;> omega
                have hs1 := hport_spec a ha_lt e1 he1 (by rcases ha with rfl | rfl <;> simp)
                have hs2 := hport_spec b hb_lt e2 he2 (by rcases hb with rfl | rfl <;> simp)
                have hab : a = b := by rw [← hs1.2, hpeq, hs2.2]
                subst hab
                exact he12 (hport_inj a ha_lt e1 he1 e2 he2 (by rcases ha with rfl | rfl <;> simp)
                  (by rcases hb with rfl | rfl <;> simp) hpeq)
              have h11 := hdisj_ports e1.u e2.u (Or.inl rfl) (Or.inl rfl)
              have h12 := hdisj_ports e1.u e2.v (Or.inl rfl) (Or.inr rfl)
              have h21 := hdisj_ports e1.v e2.u (Or.inr rfl) (Or.inl rfl)
              have h22 := hdisj_ports e1.v e2.v (Or.inr rfl) (Or.inr rfl)
              refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only
              · rcases min_choice (portOfEdge e1.u e1) (portOfEdge e1.v e1) with h1 | h1 <;>
                  rcases min_choice (portOfEdge e2.u e2) (portOfEdge e2.v e2) with h2 | h2 <;>
                  rw [h1, h2] <;> assumption
              · rcases min_choice (portOfEdge e1.u e1) (portOfEdge e1.v e1) with h1 | h1 <;>
                  rcases max_choice (portOfEdge e2.u e2) (portOfEdge e2.v e2) with h2 | h2 <;>
                  rw [h1, h2] <;> assumption
              · rcases max_choice (portOfEdge e1.u e1) (portOfEdge e1.v e1) with h1 | h1 <;>
                  rcases min_choice (portOfEdge e2.u e2) (portOfEdge e2.v e2) with h2 | h2 <;>
                  rw [h1, h2] <;> assumption
              · rcases max_choice (portOfEdge e1.u e1) (portOfEdge e1.v e1) with h1 | h1 <;>
                  rcases max_choice (portOfEdge e2.u e2) (portOfEdge e2.v e2) with h2 | h2 <;>
                  rw [h1, h2] <;> assumption
          have hN_dyn : ∀ e ∈ M, G.HasDynamicLink N e.u e.v := fun e he => by
            have hlt := hsb_wf.1.1 e (hM_sub e he)
            dsimp only at hlt
            have hp1 := hport_spec e.u hlt.1 e he (Or.inl rfl)
            have hp2 := hport_spec e.v hlt.2.1 e he (Or.inr rfl)
            refine ⟨_, Finset.mem_image_of_mem _ he, ?_⟩
            by_cases hle : portOfEdge e.u e ≤ portOfEdge e.v e
            · left; rw [min_eq_left hle, max_eq_right hle]; exact ⟨hp1.2, hp2.2⟩
            · right; rw [min_eq_right (le_of_not_ge hle), max_eq_left (le_of_not_ge hle)]
              exact ⟨hp2.2, hp1.2⟩
          -- Route each demand via dynamic link if matched & cheaper (or disconnected), else static!
          have hstat_exists : ∀ d ∈ inst.demands, ∀ s, fwDist G d.u d.v = some s →
              ∃ sw, IsStaticWalk G d.u d.v sw ∧ staticWalkWeight G d.u sw = s := fun d hd s hs =>
            ((fwDist_spec hWF.1 (hWF.2.2.2.2.1 d hd).1 (hWF.2.2.2.2.1 d hd).2.1).1 s hs).1
          -- Build flow-path assignment `φ`
          let choosePath (d : Demand) (hd : d ∈ inst.demands) : List AugmentedStep :=
            let e_d : WeightedEdge := ⟨min d.u d.v, max d.u d.v,
              sav (min d.u d.v) (max d.u d.v) + sav (max d.u d.v) (min d.u d.v)⟩
            match hs : fwDist G d.u d.v with
            | none => [⟨d.v, true⟩]
            | some s =>
              if e_d ∈ M ∧ inst.mu ≤ s then [⟨d.v, true⟩]
              else (Classical.choose (hstat_exists d hd s hs)).map fun x => ⟨x, false⟩
          refine ⟨⟨hWF, N, hN_cfg, fun u v =>
            match inst.demands.find? (fun d => d.u == u && d.v == v) with
            | none => []
            | some d => if hd : d ∈ inst.demands then choosePath d hd else [], ?_, ?_⟩, hsw1⟩
          · intro d hd
            simp only [hfind_eq d hd, hd, ↓reduceDIte, choosePath]
            have hdyn_of_mem : ∀ hmem : (⟨min d.u d.v, max d.u d.v,
                sav (min d.u d.v) (max d.u d.v) +
                  sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M,
                G.HasDynamicLink N d.u d.v := fun hmem => by
              have hdlt := hWF.2.2.2.2.1 d hd
              have hdl := hN_dyn _ hmem
              by_cases hlt : d.u < d.v
              · simpa [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] using hdl
              · have hgt : d.v < d.u := by omega
                have hdl' : G.HasDynamicLink N d.v d.u := by
                  simpa [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)] using hdl
                obtain ⟨q, hq, h1 | h2⟩ := hdl'
                · exact ⟨q, hq, Or.inr h1⟩
                · exact ⟨q, hq, Or.inl h2⟩
            split
            · rename_i hs
              have hmem := hM_covers_none d hd hs
              exact ⟨⟨hdyn_of_mem hmem, rfl⟩, by simp [FlowPath.satisfiesBounds_iff,
                FlowPath.dynamicCount_eq]⟩
            · rename_i s hs
              split_ifs with hc
              · exact ⟨⟨hdyn_of_mem hc.1, rfl⟩, by simp [FlowPath.satisfiesBounds_iff,
                FlowPath.dynamicCount_eq]⟩
              · have hst_val : ∀ a b sw, IsStaticWalk G a b sw →
                    FlowPath.IsValid G N a b (sw.map fun x => ⟨x, false⟩) ∧
                    FlowPath.alternations (sw.map fun x => ⟨x, false⟩) = 0 ∧
                    FlowPath.dynamicCount (sw.map fun x => ⟨x, false⟩) = 0 := by
                  intro a b sw hsw
                  induction sw generalizing a with
                  | nil => exact ⟨hsw, rfl, rfl⟩
                  | cons x xs ih =>
                    obtain ⟨⟨wt, hhas⟩, hxs⟩ := hsw
                    obtain ⟨hv, ha, hd'⟩ := ih x hxs
                    refine ⟨⟨⟨wt, hhas⟩, hv⟩, ?_, ?_⟩
                    · cases xs with | nil => rfl | cons y ys =>
                      simp only [List.map_cons, FlowPath.alternations_cons_cons,
                          bne_self_eq_false,
                        Bool.false_eq_true, ↓reduceIte, zero_add] at ha ⊢
                      exact ha
                    · simp [FlowPath.dynamicCount_eq]
                obtain ⟨hv, ha, hd'⟩ :=
                  hst_val d.u d.v _ (Classical.choose_spec (hstat_exists d hd s hs)).1
                exact ⟨hv, by simp [FlowPath.satisfiesBounds_iff, ha, hd']⟩
          · -- Cost bound: `totalWorkloadCost = Btot - matchingWeight M ≤ inst.kappa`!
            have hcost_eq : totalWorkloadCost inst (fun u v =>
                match inst.demands.find? (fun d => d.u == u && d.v == v) with
                | none => []
                | some d => if hd : d ∈ inst.demands then choosePath d hd else []) =
                Btot - matchingWeight M := by
              rw [hM_weight M hM_sub]
              -- Prove pointwise `d.amount * weight(choosePath d) + (if e_d ∈ M then sav d.u d.v
              -- else 0) = baseline(d)`!
              have hbase_eq : Btot = (inst.demands.map fun d =>
                  match dist.getD (d.u * n + d.v) none with
                  | none => d.amount * inst.mu + Mbig
                  | some s => d.amount * s).sum := by
                have hsplit_sum : ∀ (L : List Demand) (f : Demand → ℚ) (p : Demand → Bool),
                    (L.map f).sum =
                      ((L.filter p).map f).sum + ((L.filter fun x => !p x).map f).sum := by
                  intro L f p
                  induction L with
                  | nil => simp
                  | cons a as ih =>
                    simp only [List.map_cons, List.sum_cons, List.filter_cons]
                    cases p a <;> simp [ih] <;> ring
                rw [hsplit_sum inst.demands _ (fun d => (dist.getD (d.u * n + d.v) none).isSome)]
                have h1 : ((inst.demands.filter fun d => (dist.getD (d.u * n +
                  d.v) none).isSome).map fun d =>
                    match dist.getD (d.u * n + d.v) none with
                    | none => d.amount * inst.mu + Mbig
                    | some s => d.amount * s).sum = someSum := by
                  dsimp only [someSum]; congr 1; refine List.map_congr_left fun d hd => ?_
                  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hd).2
                  rw [hs]; rfl
                have h2 : ((inst.demands.filter fun d => !(dist.getD (d.u * n +
                  d.v) none).isSome).map fun d =>
                    match dist.getD (d.u * n + d.v) none with
                    | none => d.amount * inst.mu + Mbig
                    | some s => d.amount * s).sum = noneSum + (kNone : ℚ) * Mbig := by
                  have hsum_add : ∀ (L : List Demand) (f : Demand → ℚ) (c : ℚ),
                      (L.map fun x => f x + c).sum = (L.map f).sum + (L.length : ℚ) * c := by
                    intro L f c
                    induction L with
                    | nil => simp
                    | cons a as ih =>
                      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                        Nat.cast_one]
                      linarith
                  have heq_f : (inst.demands.filter fun d => !(dist.getD (d.u * n +
                    d.v) none).isSome).map
                      (fun d => match dist.getD (d.u * n + d.v) none with
                        | none => d.amount * inst.mu + Mbig
                        | some s => d.amount * s) =
                      (inst.demands.filter fun d => !(dist.getD (d.u * n + d.v) none).isSome).map
                        (fun d => d.amount * inst.mu + Mbig) := by
                    refine List.map_congr_left fun d hd => ?_
                    cases hs : dist.getD (d.u * n + d.v) none <;> simp_all
                  rw [heq_f, hsum_add]
                rw [h1, h2]; dsimp [Btot]; ring
              rw [hbase_eq, eq_sub_iff_add_eq]
              have hsum_add_lists : ∀ (L : List Demand) (f g : Demand → ℚ),
                  (L.map f).sum + (L.map g).sum = (L.map fun x => f x + g x).sum := by
                intro L f g
                induction L with
                | nil => simp
                | cons a as ih => simp only [List.map_cons, List.sum_cons]; linarith
              simp only [totalWorkloadCost_eq]
              rw [hsum_add_lists]
              congr 1
              refine List.map_congr_left fun d hd => ?_
              simp only [hfind_eq d hd, hd, ↓reduceDIte, choosePath]
              have hst_wt : ∀ a sw,
                  FlowPath.weight inst.network inst.mu a (sw.map fun x => ⟨x, false⟩) =
                    staticWalkWeight G a sw := by
                intro a sw
                induction sw generalizing a with
                | nil => rfl
                | cons x xs ih =>
                  dsimp only [G] at ih ⊢; simp [ ih x]
              split
              · rename_i hs
                have hmem := hM_covers_none d hd hs
                have hget : dist.getD (d.u * n + d.v) none = none := hs
                simp only [hget, hmem, ↓reduceIte, sav, hfind_eq d hd, FlowPath.weight_nil,
                  FlowPath.weight_cons, add_zero]
              · rename_i s hs
                have hget : dist.getD (d.u * n + d.v) none = some s := hs
                by_cases hmem : (⟨min d.u d.v, max d.u d.v, sav (min d.u d.v) (max d.u d.v) +
                    sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M <;>
                  by_cases hle : inst.mu ≤ s
                · simp only [hmem, hle, and_self, ↓reduceIte, hget, sav, hfind_eq d hd,
                    FlowPath.weight_nil, FlowPath.weight_cons, add_zero]
                  ring
                · have hspec := Classical.choose_spec (hstat_exists d hd s hs)
                  simp only [hmem, hle, and_false, ↓reduceIte, hget, sav, hfind_eq d hd]
                  rw [hst_wt _ _, hspec.2]; ring
                · have hspec := Classical.choose_spec (hstat_exists d hd s hs)
                  simp only [hmem, hle, false_and, ↓reduceIte, hget]
                  rw [hst_wt _ _, hspec.2]; ring
                · have hspec := Classical.choose_spec (hstat_exists d hd s hs)
                  simp only [hmem, hle, and_self, ↓reduceIte, hget]
                  rw [hst_wt _ _, hspec.2]; ring
            rw [hcost_eq]; linarith
        · -- `RRPSigmaZeroDeltaOne → MaxWeightSimpleBMatching`
          rintro ⟨⟨_, N, hN, φ, hφ, hcost⟩, _⟩
          -- Collect all unordered pairs `{a, b}` (`a < b < n`) that have a dynamic link in `N`!
          let M : Finset WeightedEdge :=
            (edges.filter fun e => decide (G.HasDynamicLink N e.u e.v)).toFinset
          have hM_sub : ∀ e ∈ M, e ∈ edges :=
            fun e he => (List.mem_filter.mp (List.mem_toFinset.mp he)).1
          have hM_deg : ∀ v < n, (M.filter fun e => e.u = v ∨ e.v = v).card ≤ cap.getD v 0 := by
            intro v hv
            have hcap : cap.getD v 0 = min (G.extPortDegree v) n := by
              rw [List.getD_eq_getElem _ _ (by simp [cap, hv])]; simp [cap]
            rw [hcap]
            have hle_n : (M.filter fun e => e.u = v ∨ e.v = v).card ≤ n := by
              -- Each edge `e ∈ M.filter ...` has an endpoint ≠ v in `range n`!
              let other (e : WeightedEdge) : ℕ := if e.u = v then e.v else e.u
              have hinj : Set.InjOn other ↑(M.filter fun e => e.u = v ∨ e.v = v) := by
                intro e1 he1 e2 he2 heq
                have hm1 := hM_sub e1 (Finset.mem_filter.mp he1).1
                have hm2 := hM_sub e2 (Finset.mem_filter.mp he2).1
                have hi1 := (Finset.mem_filter.mp he1).2
                have hi2 := (Finset.mem_filter.mp he2).2
                simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                  decide_eq_true_eq] at hm1 hm2
                obtain ⟨u1, _, v1, ⟨_, huv1⟩, rfl⟩ := hm1
                obtain ⟨u2, _, v2, ⟨_, huv2⟩, rfl⟩ := hm2
                dsimp only [other] at heq hi1 hi2
                rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2
                · simp only [h1, h2, ↓reduceIte] at heq
                  have hu : u1 = u2 := h1.trans h2.symm
                  subst hu; subst heq; rfl
                · simp only [h1, show u2 ≠ v by omega, ↓reduceIte] at heq; omega
                · simp only [show u1 ≠ v by omega, h2, ↓reduceIte] at heq; omega
                · simp only [show u1 ≠ v by omega, show u2 ≠ v by omega, ↓reduceIte] at heq
                  have hv' : v1 = v2 := h1.trans h2.symm
                  subst hv'; subst heq; rfl
              calc
                (M.filter fun e => e.u = v ∨ e.v = v).card
                    = ((M.filter fun e => e.u = v ∨ e.v = v).image other).card :=
                  (Finset.card_image_of_injOn hinj).symm
                _ ≤ (Finset.range n).card := Finset.card_le_card fun x hx => by
                  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
                  have hm := hM_sub e (Finset.mem_filter.mp he).1
                  simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter,
                    List.mem_range] at hm
                  obtain ⟨u, hu, w, ⟨hw, _⟩, rfl⟩ := hm
                  dsimp only [other]; split_ifs <;> exact Finset.mem_range.mpr (by assumption)
                _ = n := Finset.card_range n
            have hle_deg : (M.filter fun e => e.u = v ∨ e.v = v).card ≤ G.extPortDegree v := by
              -- Map each `e ∈ M.filter ...` injectively to a port pair `q ∈ N` incident to `v`!
              have hex_q : ∀ e ∈ M.filter (fun e => e.u = v ∨ e.v = v),
                  ∃ q ∈ N.filter (fun p => (G.switchLinks.getD p.1 (0, 0)).1 = v ∨
                    (G.switchLinks.getD p.2 (0, 0)).1 = v),
                  ((G.switchLinks.getD q.1 (0, 0)).1 = e.u ∧
                    (G.switchLinks.getD q.2 (0, 0)).1 = e.v) ∨
                  ((G.switchLinks.getD q.1 (0, 0)).1 = e.v ∧
                    (G.switchLinks.getD q.2 (0, 0)).1 = e.u) := by
                intro e he
                have hdyn : G.HasDynamicLink N e.u e.v :=
                  of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp
                    (Finset.mem_filter.mp he).1)).2
                obtain ⟨q, hq, hcases⟩ := hdyn
                refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, hcases⟩
                rcases (Finset.mem_filter.mp he).2 with h1 | h1 <;>
                  rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
                · exact Or.inl (ha.trans h1)
                · exact Or.inr (hb.trans h1)
                · exact Or.inr (hb.trans h1)
                · exact Or.inl (ha.trans h1)
              choose qOf hqOf using hex_q
              have hinj : ∀ e1 (he1 : e1 ∈ M.filter fun e => e.u = v ∨ e.v = v),
                  ∀ e2 (he2 : e2 ∈ M.filter fun e => e.u = v ∨ e.v = v),
                  qOf e1 he1 = qOf e2 he2 → e1 = e2 := by
                intro e1 he1 e2 he2 hqeq
                have hc1 := (hqOf e1 he1).2
                have hc2 := (hqOf e2 he2).2
                rw [hqeq] at hc1
                have hm1 := hM_sub e1 (Finset.mem_filter.mp he1).1
                have hm2 := hM_sub e2 (Finset.mem_filter.mp he2).1
                simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                  decide_eq_true_eq] at hm1 hm2
                obtain ⟨u1, _, v1, ⟨_, huv1⟩, rfl⟩ := hm1
                obtain ⟨u2, _, v2, ⟨_, huv2⟩, rfl⟩ := hm2
                rcases hc1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hc2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
                · have hu : u1 = u2 := h1a.symm.trans h2a
                  have hv' : v1 = v2 := h1b.symm.trans h2b
                  subst hu; subst hv'; rfl
                · have : u1 = v2 := h1a.symm.trans h2a
                  have : v1 = u2 := h1b.symm.trans h2b
                  omega
                · have : v1 = u2 := h1a.symm.trans h2a
                  have : u1 = v2 := h1b.symm.trans h2b
                  omega
                · have hu : u1 = u2 := h1b.symm.trans h2b
                  have hv' : v1 = v2 := h1a.symm.trans h2a
                  subst hu; subst hv'; rfl
              calc
                (M.filter fun e => e.u = v ∨ e.v = v).card
                    ≤ (N.filter fun p => (G.switchLinks.getD p.1 (0, 0)).1 = v ∨
                        (G.switchLinks.getD p.2 (0, 0)).1 = v).card :=
                  Finset.card_le_card_of_injOn (fun e => if h : e ∈ M.filter _ then qOf e h else (0,
                    0))
                    (fun e he => by
                      have he' := Finset.mem_coe.mp he
                      simp only [he', ↓reduceDIte]; exact (hqOf e he').1)
                    (fun e1 he1 e2 he2 h => by
                      have he1' := Finset.mem_coe.mp he1
                      have he2' := Finset.mem_coe.mp he2
                      simp only [he1', he2', ↓reduceDIte] at h
                      exact hinj e1 he1' e2 he2' h)
                _ ≤ G.extPortDegree v := G.card_incident_dynamic_le hN v
            exact le_min hle_deg hle_n
          refine ⟨hsb_wf, M, ⟨hM_sub, hM_deg⟩, ?_⟩
          -- Prove `Btot - inst.kappa ≤ matchingWeight M`!
          rw [hM_weight M hM_sub]
          have hbase_eq : Btot = (inst.demands.map fun d =>
              match dist.getD (d.u * n + d.v) none with
              | none => d.amount * inst.mu + Mbig
              | some s => d.amount * s).sum := by
            have hsplit_sum : ∀ (L : List Demand) (f : Demand → ℚ) (p : Demand → Bool),
                (L.map f).sum =
                  ((L.filter p).map f).sum + ((L.filter fun x => !p x).map f).sum := by
              intro L f p
              induction L with
              | nil => simp
              | cons a as ih =>
                simp only [List.map_cons, List.sum_cons, List.filter_cons]
                cases p a <;> simp [ih] <;> ring
            rw [hsplit_sum inst.demands _ (fun d => (dist.getD (d.u * n + d.v) none).isSome)]
            have h1 : ((inst.demands.filter fun d => (dist.getD (d.u * n +
              d.v) none).isSome).map fun d =>
                match dist.getD (d.u * n + d.v) none with
                | none => d.amount * inst.mu + Mbig
                | some s => d.amount * s).sum = someSum := by
              dsimp only [someSum]; congr 1; refine List.map_congr_left fun d hd => ?_
              obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hd).2
              rw [hs]; rfl
            have h2 : ((inst.demands.filter fun d => !(dist.getD (d.u * n +
              d.v) none).isSome).map fun d =>
                match dist.getD (d.u * n + d.v) none with
                | none => d.amount * inst.mu + Mbig
                | some s => d.amount * s).sum = noneSum + (kNone : ℚ) * Mbig := by
              have hsum_add : ∀ (L : List Demand) (f : Demand → ℚ) (c : ℚ),
                  (L.map fun x => f x + c).sum = (L.map f).sum + (L.length : ℚ) * c := by
                intro L f c
                induction L with
                | nil => simp
                | cons a as ih =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                    Nat.cast_one]
                  linarith
              have heq_f : (inst.demands.filter fun d => !(dist.getD (d.u * n +
                d.v) none).isSome).map
                  (fun d => match dist.getD (d.u * n + d.v) none with
                    | none => d.amount * inst.mu + Mbig
                    | some s => d.amount * s) =
                  (inst.demands.filter fun d => !(dist.getD (d.u * n + d.v) none).isSome).map
                    (fun d => d.amount * inst.mu + Mbig) := by
                refine List.map_congr_left fun d hd => ?_
                cases hs : dist.getD (d.u * n + d.v) none <;> simp_all
              rw [heq_f, hsum_add]
            rw [h1, h2]; dsimp [Btot]; ring
          suffices Btot ≤ totalWorkloadCost inst φ +
              (inst.demands.map fun d =>
                if (⟨min d.u d.v, max d.u d.v, sav (min d.u d.v) (max d.u d.v) +
                    sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M
                then sav d.u d.v else 0).sum by
            change Btot - inst.kappa ≤ _
            linarith
          rw [hbase_eq]
          simp only [totalWorkloadCost_eq]
          have hsum_add_lists : ∀ (L : List Demand) (f g : Demand → ℚ),
              (L.map f).sum + (L.map g).sum = (L.map fun x => f x + g x).sum := by
            intro L f g
            induction L with
            | nil => simp
            | cons a as ih => simp only [List.map_cons, List.sum_cons]; linarith
          rw [hsum_add_lists]
          have hle_map : ∀ (L : List Demand) (f g : Demand → ℚ), (∀ x ∈ L, f x ≤ g x) →
              (L.map f).sum ≤ (L.map g).sum := by
            intro L f g hfg
            induction L with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add (hfg a List.mem_cons_self)
                (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))
          refine hle_map _ _ _ fun d hd => ?_
          have hdlt := hWF.2.2.2.2.1 d hd
          have hmem_M_of_dyn : G.HasDynamicLink N d.u d.v →
              (⟨min d.u d.v, max d.u d.v, sav (min d.u d.v) (max d.u d.v) +
                  sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M := fun hdl => by
            rw [List.mem_toFinset, List.mem_filter]
            refine ⟨?_, ?_⟩
            · simp only [edges, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
                decide_eq_true_eq]
              by_cases hlt : d.u < d.v
              · exact ⟨d.u, hdlt.1, d.v, ⟨hdlt.2.1, hlt⟩, by simp [min_eq_left (le_of_lt hlt),
                max_eq_right (le_of_lt hlt)]⟩
              · have hgt : d.v < d.u := by omega
                exact ⟨d.v, hdlt.2.1, d.u, ⟨hdlt.1, hgt⟩, by simp [min_eq_right (le_of_lt hgt),
                  max_eq_left (le_of_lt hgt)]⟩
            · rw [decide_eq_true_eq]
              by_cases hlt : d.u < d.v
              · simpa [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] using hdl
              · have hgt : d.v < d.u := by omega
                obtain ⟨q, hq, h1 | h2⟩ := hdl
                · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
                  exact ⟨q, hq, Or.inr h1⟩
                · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]
                  exact ⟨q, hq, Or.inl h2⟩
          obtain hstat | ⟨hdyn, hdyn_wt⟩ :=
            (hpath_char N d hd) (φ d.u d.v) (hφ d hd).1 (hφ d hd).2
          · obtain ⟨s, hs, hle⟩ := hstat
            have hget : dist.getD (d.u * n + d.v) none = some s := hs
            simp only [hget]
            have h0 : 0 ≤ (if (⟨min d.u d.v, max d.u d.v, sav (min d.u d.v) (max d.u d.v) +
                sav (max d.u d.v) (min d.u d.v)⟩ : WeightedEdge) ∈ M then sav d.u d.v else 0) := by
              split_ifs
              · simp only [sav, hfind_eq d hd, hget]
                split_ifs with hms
                · exact mul_nonneg (le_of_lt hdlt.2.2.2) (sub_nonneg.mpr hms)
                · exact le_rfl
              · exact le_rfl
            have hmle : d.amount * s ≤ d.amount * FlowPath.weight G inst.mu d.u (φ d.u d.v) :=
              mul_le_mul_of_nonneg_left hle (le_of_lt hdlt.2.2.2)
            linarith
          · have hmM := hmem_M_of_dyn hdyn
            cases hget : dist.getD (d.u * n + d.v) none with
            | none =>
              simp only [hmM, ↓reduceIte, sav, hfind_eq d hd, hget]
              have hmle := mul_le_mul_of_nonneg_left hdyn_wt (le_of_lt hdlt.2.2.2)
              linarith
            | some s =>
              simp only [hmM, ↓reduceIte, sav, hfind_eq d hd, hget]
              have hmle := mul_le_mul_of_nonneg_left hdyn_wt (le_of_lt hdlt.2.2.2)
              split_ifs with hms
              · linarith
              · have hsle : d.amount * s ≤ d.amount * inst.mu :=
                  mul_le_mul_of_nonneg_left (le_of_not_ge hms) (le_of_lt hdlt.2.2.2)
                linarith
    · -- Invalid instance: mapped to `⟨0, [], [], 1⟩ ∉ MaxWeightSimpleBMatching`
      have hbool : (!(checkWellFormed ⊤ inst && (inst.network.numSwitches == 1))) = true := by
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_cases h1 : inst.IsWellFormed ⊤
        · right; intro h2; exact hvalid ⟨h1, h2⟩
        · left; by_contra hc; simp only [Bool.not_eq_false] at hc
          exact h1 ((checkWellFormed_iff ⊤ inst).mp hc)
      simp only [rrpToSB_eq, hbool, ↓reduceIte]
      refine ⟨fun hm => ?_, fun hi => absurd ⟨hi.1.1, hi.2⟩ hvalid⟩
      obtain ⟨_, M, ⟨hM_sub, _⟩, hM_wt⟩ := hm
      have hM_empty : M = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun e he => by cases hM_sub e he
      subst hM_empty; simp [matchingWeight_eq_sum] at hM_wt; linarith
  -- Conclude `RRPSigmaZeroDeltaOne ∈ P encRRPInstance` from `maxWeightSimpleBMatching_mem_P`
  obtain ⟨dec, hdec_pt, hdec_iff⟩ := mem_P.mp maxWeightSimpleBMatching_mem_P
  exact mem_P.mpr ⟨fun inst => dec (rrpToSB inst), hdec_pt.comp hpt,
    fun inst => (hiff inst).symm.trans (hdec_iff (rrpToSB inst))⟩

end Papers.arxiv_2401_13359

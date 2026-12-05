module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14272.VertexCoverFPTPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex-Cover Parameterized EF Algorithm: FPT Runtime and Variable-Count Bounds

This module establishes the correctness and FPT time complexity of the three algorithmic phases of
**Theorem 8 (`thm:ILP_VC`, `main.tex:291-356`)**:

* `findMinVertexCover_spec` and `computableInFPTTime_findMinVertexCover`: `findMinVertexCover I`
  returns a deduplicated minimum-size vertex cover of `I` in FPT time parameterized by
  `I.vertexCoverNumber`.
* `computeGoodPairs_spec` and `computableInFPTTime_computeGoodPairs`: `computeGoodPairs I S`
  enumerates all good `(type, mask)` pairs with `mask < 2 ^ S.length` in FPT time parameterized by
  `S.length`.
* `observedTypes_length_le`, `edgesInS_length_le`, `buildVCILPFrom_numVars_le`: universal upper
  bound on the number of variables of `buildVCILPFrom` in terms of
  `I.vertexCoverNumber + I.distinctUtilities.card`.
* `computableInFPTTime_findEFByVertexCover`: the end-to-end solver `findEFByVertexCover` runs in
  FPT time parameterized by `I.vertexCoverNumber + I.distinctUtilities.card`.
-/

public section

namespace Papers.arxiv_2410_14272

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Step 1: Correctness and FPT runtime of `findMinVertexCover` -/

attribute [local fun_prop] encVCState_graph_polyTime encVCState_maxM_polyTime encVCState_m_polyTime
  encVCState_i_polyTime encVCState_cover_polyTime encVCState_mk_polyTime
  encGoodPairState_k_polyTime encGoodPairState_types_polyTime encGoodPairState_mask_polyTime
  encGoodPairState_acc_polyTime encGoodPairState_mk_polyTime

section MinVertexCoverProof

private theorem mem_foldBranch_vertices (G : Graph) (bs : List Bool) :
    ∀ v ∈ VertexCover.foldBranch G bs, v ∈ G.vertices := by
  induction bs using List.reverseRecOn with
  | nil => simp [VertexCover.foldBranch]
  | append_singleton bs b ih =>
    intro v hv
    have hv' : v ∈ VertexCover.branchStep G (VertexCover.foldBranch G bs) b := by
      simpa [VertexCover.foldBranch] using hv
    unfold VertexCover.branchStep at hv'
    cases hcov : VertexCover.isCover G (VertexCover.foldBranch G bs) with
    | true =>
      simp only [hcov, ↓reduceIte] at hv'
      exact ih v hv'
    | false =>
      simp only [hcov, Bool.false_eq_true, ↓reduceIte] at hv'
      have hmem : (VertexCover.uncoveredEdges G (VertexCover.foldBranch G bs)).headD (0, 0) ∈
          VertexCover.uncoveredEdges G (VertexCover.foldBranch G bs) := by
        rw [VertexCover.isCover] at hcov
        cases hl : VertexCover.uncoveredEdges G (VertexCover.foldBranch G bs) with
        | nil => simp [hl] at hcov
        | cons e es => simp
      obtain ⟨_, he1, he2, _, _, _⟩ := VertexCover.mem_uncoveredEdges_iff.1 hmem
      rcases List.mem_cons.1 hv' with rfl | hv''
      · cases b with
        | true => exact he2
        | false => exact he1
      · exact ih v hv''

private theorem length_foldBranch_le (G : Graph) (bs : List Bool) :
    (VertexCover.foldBranch G bs).length ≤ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp [VertexCover.foldBranch]
  | append_singleton bs b ih =>
    have heq : VertexCover.foldBranch G (bs ++ [b]) =
        VertexCover.branchStep G (VertexCover.foldBranch G bs) b := by
      simp [VertexCover.foldBranch]
    rw [heq, List.length_append, List.length_singleton]
    have hstep : (VertexCover.branchStep G (VertexCover.foldBranch G bs) b).length ≤
        (VertexCover.foldBranch G bs).length + 1 := by
      unfold VertexCover.branchStep; split_ifs <;> simp
    exact hstep.trans (Nat.add_le_add_right ih 1)

private theorem length_encList_foldBranch_le (G : Graph) (bs : List Bool) :
    (encList encNat (VertexCover.foldBranch G bs)).length ≤
      bs.length * (2 * (encGraph G).length + 2) := by
  induction bs using List.reverseRecOn with
  | nil => simp [VertexCover.foldBranch]
  | append_singleton bs b ih =>
    have heq : VertexCover.foldBranch G (bs ++ [b]) =
        VertexCover.branchStep G (VertexCover.foldBranch G bs) b := by
      simp [VertexCover.foldBranch]
    rw [heq, List.length_append, List.length_singleton]
    have hstep := length_encList_branchStep_le_aux G (VertexCover.foldBranch G bs) b
    have hring : (bs.length + 1) * (2 * (encGraph G).length + 2) =
        bs.length * (2 * (encGraph G).length + 2) + (2 * (encGraph G).length + 2) := by ring
    omega

private theorem vertexCoverNumber_le_numAgents (I : EncodedGraphicalInstance) :
    I.vertexCoverNumber ≤ I.numAgents := by
  have hmem := Graph.vertexCoverNum_mem_VertexCover I.toCslibGraph
  have hle := (mem_VertexCover_iff_exists_card_le.1 hmem).1
  have hcard : I.toCslibGraph.vertices.toFinset.card = I.numAgents := by
    simp [EncodedGraphicalInstance.toCslibGraph_vertices, List.toFinset_range]
  rw [EncodedGraphicalInstance.vertexCoverNumber_eq, ← hcard]
  exact hle

private theorem exists_opt_foldBranch (I : EncodedGraphicalInstance) :
    ∃ i₀ < 2 ^ I.vertexCoverNumber,
      VertexCover.isCover I.toCslibGraph
        (VertexCover.foldBranch I.toCslibGraph
          ((List.range I.vertexCoverNumber).map i₀.testBit)) = true := by
  have hmem := Graph.vertexCoverNum_mem_VertexCover I.toCslibGraph
  obtain ⟨_, S, hSV, hS, hcard⟩ := mem_VertexCover_iff_exists_card_le.1 hmem
  exact (VertexCover.exists_lt_two_pow_isCover_foldBranch I.toCslibGraph I.vertexCoverNumber).1
    ⟨S, hSV, hS, hcard⟩

/-- Loop invariant preserved by `vcStep` from `vcInit I`. -/
private def VCInv (I : EncodedGraphicalInstance) (s : VCState) : Prop :=
  s.graph = I.toCslibGraph ∧
  s.maxM = I.numAgents ∧
  s.i < 2 ^ s.maxM ∧
  (encList encNat s.cover).length ≤ I.numAgents * (2 * (encGraph I.toCslibGraph).length + 2) ∧
  ((VertexCover.isCover s.graph s.cover = true ∧
      (∀ v ∈ s.cover, v ∈ s.graph.vertices) ∧
      s.cover.length ≤ I.vertexCoverNumber ∧
      s.m = s.maxM + 1) ∨
    (s.cover = [] ∧ s.m ≤ I.vertexCoverNumber ∧ s.i < 2 ^ s.m ∧
      (s.m = I.vertexCoverNumber →
        ∃ i₀, s.i ≤ i₀ ∧ i₀ < 2 ^ s.m ∧
          VertexCover.isCover s.graph
            (VertexCover.foldBranch s.graph ((List.range s.m).map i₀.testBit)) = true)))

private theorem vcInv_init (I : EncodedGraphicalInstance) : VCInv I (vcInit I) := by
  refine ⟨rfl, rfl, Nat.pow_pos (by omega), by simp,
    Or.inr ⟨rfl, Nat.zero_le _, by simp, ?_⟩⟩
  intro hm0
  obtain ⟨i₀, hi₀, hcov⟩ := exists_opt_foldBranch I
  exact ⟨i₀, Nat.zero_le _, by simpa [← hm0] using hi₀,
    by simpa [← hm0] using hcov⟩

private theorem vcInv_step {I : EncodedGraphicalInstance} {s s' : VCState}
    (hinv : VCInv I s) (hstep : vcStep s = some s') : VCInv I s' := by
  obtain ⟨hG, hmax, hi_max, hcov_len, hcases⟩ := hinv
  rw [vcStep_eq] at hstep
  by_cases hstop : (VertexCover.isCover s.graph s.cover || decide (s.maxM < s.m)) = true
  · simp [hstop] at hstep
  · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hstep
    have hnotcov : VertexCover.isCover s.graph s.cover ≠ true := by
      simp only [Bool.or_eq_true, not_or] at hstop; exact hstop.1
    rcases hcases with ⟨hcov, -, -, -⟩ | ⟨hce, hm_le, hi_lt, hopt⟩
    · exact absurd hcov hnotcov
    · have hk_le : I.vertexCoverNumber ≤ I.numAgents := vertexCoverNumber_le_numAgents I
      have hm_n : s.m ≤ I.numAgents := hm_le.trans hk_le
      set cand := VertexCover.foldBranch s.graph ((List.range s.m).map s.i.testBit)
      split_ifs at hstep with hcand hsz
      · injection hstep with hs'
        subst hs'
        refine ⟨hG, hmax, hi_max, ?_, Or.inl ⟨hcand, mem_foldBranch_vertices _ _, ?_, rfl⟩⟩
        · dsimp only
          have h1 := length_encList_foldBranch_le s.graph ((List.range s.m).map s.i.testBit)
          have h1' : (encList encNat cand).length ≤
              s.m * (2 * (encGraph I.toCslibGraph).length + 2) := by
            simpa [cand, hG] using h1
          exact h1'.trans (Nat.mul_le_mul_right _ hm_n)
        · exact (length_foldBranch_le _ _).trans (by simpa using hm_le)
      · injection hstep with hs'
        subst hs'
        have hi1_lt : s.i + 1 < 2 ^ s.m := Nat.size_le.1 (of_decide_eq_true hsz)
        have hi1_max : s.i + 1 < 2 ^ s.maxM :=
          hi1_lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
        refine ⟨hG, hmax, hi1_max, hcov_len, Or.inr ⟨hce, hm_le, hi1_lt, fun hmk => ?_⟩⟩
        obtain ⟨i₀, hi_le, hi0_lt, hcov0⟩ := hopt hmk
        have hne : s.i ≠ i₀ := by
          intro heq
          subst heq
          exact hcand hcov0
        exact ⟨i₀, by dsimp only; omega, hi0_lt, hcov0⟩
      · injection hstep with hs'
        subst hs'
        have hge : 2 ^ s.m ≤ s.i + 1 := by
          by_contra hlt
          exact hsz (decide_eq_true (Nat.size_le.2 (by omega)))
        have hm_lt : s.m < I.vertexCoverNumber := by
          by_contra hge_k
          have hmk : s.m = I.vertexCoverNumber := by omega
          obtain ⟨i₀, hi_le, hi0_lt, hcov0⟩ := hopt hmk
          have heq : s.i = i₀ := by omega
          subst heq
          exact hcand hcov0
        refine ⟨hG, hmax, Nat.pow_pos (by omega), hcov_len,
          Or.inr ⟨hce, by dsimp only; omega, Nat.pow_pos (by omega), fun hmk => ?_⟩⟩
        obtain ⟨i₀, hi0_lt, hcov0⟩ := exists_opt_foldBranch I
        exact ⟨i₀, Nat.zero_le _, by simpa [← hmk, hG] using hi0_lt,
          by simpa [← hmk, hG] using hcov0⟩

private theorem vcInv_iterate (I : EncodedGraphicalInstance) (n : ℕ) :
    ∀ s : VCState, ((fun o : Option VCState => o.bind vcStep)^[n] (some (vcInit I))) = some s →
      VCInv I s := by
  induction n with
  | zero =>
    intro s hs
    simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hs
    exact hs ▸ vcInv_init I
  | succ n ih =>
    intro s hs
    rw [Function.iterate_succ_apply'] at hs
    cases hprev : ((fun o : Option VCState => o.bind vcStep)^[n] (some (vcInit I))) with
    | none => simp [hprev] at hs
    | some s0 =>
      rw [hprev] at hs
      exact vcInv_step (ih s0 hprev) hs

/-- Remaining step upper bound for `vcStep` on states satisfying `VCInv I`. -/
private def vcRem (k : ℕ) (s : VCState) : ℕ :=
  if VertexCover.isCover s.graph s.cover || decide (s.maxM < s.m) then 0
  else (2 ^ (k + 1) - 2 ^ (s.m + 1)) + (2 ^ s.m - s.i) + 1

private theorem vcSteps_le_vcRem {I : EncodedGraphicalInstance} {s : VCState} (hinv : VCInv I s) :
    vcSteps s ≤ vcRem I.vertexCoverNumber s := by
  induction hmeas : vcMeasure s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    cases hst : vcStep s with
    | none =>
      rw [vcSteps_of_none hst]
      exact Nat.zero_le _
    | some s' =>
      have hinv' := vcInv_step hinv hst
      have hlt : vcMeasure s' < m := hmeas ▸ vcMeasure_lt_of_vcStep hst
      have hrec := ih (vcMeasure s') hlt hinv' rfl
      rw [vcSteps_of_some hst]
      have hrem_lt : vcRem I.vertexCoverNumber s' + 1 ≤ vcRem I.vertexCoverNumber s := by
        obtain ⟨hG, hmax, -, -, hcases⟩ := hinv
        rw [vcStep_eq] at hst
        by_cases hstop : (VertexCover.isCover s.graph s.cover || decide (s.maxM < s.m)) = true
        · simp [hstop] at hst
        · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hst
          have hnotcov : VertexCover.isCover s.graph s.cover ≠ true := by
            simp only [Bool.or_eq_true, not_or] at hstop; exact hstop.1
          rcases hcases with ⟨hcov, -, -, -⟩ | ⟨-, hm_le, hi_lt, -⟩
          · exact absurd hcov hnotcov
          · unfold vcRem
            simp only [hstop, Bool.false_eq_true, ↓reduceIte]
            split_ifs at hst with hcand hsz
            · injection hst with hs'
              subst hs'
              simp only [hcand, Bool.true_or, ↓reduceIte]
              omega
            · injection hst with hs'
              subst hs'
              have hi1_lt : s.i + 1 < 2 ^ s.m := Nat.size_le.1 (of_decide_eq_true hsz)
              by_cases hstop' :
                  (VertexCover.isCover s.graph s.cover || decide (s.maxM < s.m)) = true
              · exact absurd hstop' hstop
              · simp only [hstop', Bool.false_eq_true, ↓reduceIte]
                omega
            · injection hst with hs'
              subst hs'
              have hge : 2 ^ s.m ≤ s.i + 1 := by
                by_contra hlt'
                exact hsz (decide_eq_true (Nat.size_le.2 (by omega)))
              have hm1_le : s.m + 1 ≤ I.vertexCoverNumber := by
                rcases hinv'.2.2.2.2 with ⟨hcov', -, -, -⟩ | ⟨-, hm', -, -⟩
                · exact absurd hcov' hnotcov
                · exact hm'
              have hpow1 : 2 ^ (s.m + 2) ≤ 2 ^ (I.vertexCoverNumber + 1) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hpow_sp : 2 ^ (s.m + 2) = 2 ^ (s.m + 1) + 2 ^ (s.m + 1) := by
                rw [Nat.pow_succ]; omega
              dsimp only
              split_ifs <;> omega
      omega

/-- Correctness specification of `findMinVertexCover`: returns a deduplicated vertex cover of
`I.toCslibGraph` contained in `{0, …, I.numAgents - 1}` of size at most `I.vertexCoverNumber`. -/
theorem findMinVertexCover_spec (I : EncodedGraphicalInstance) :
    (findMinVertexCover I).Nodup ∧
    (∀ v ∈ findMinVertexCover I, v < I.numAgents) ∧
    VertexCover.isCover I.toCslibGraph (findMinVertexCover I) = true ∧
    (findMinVertexCover I).length ≤ I.vertexCoverNumber := by
  obtain ⟨hiter, hleast⟩ := vcRun_eq_iterate (vcInit I)
  have hinv := vcInv_iterate I (vcSteps (vcInit I)) (vcRun (vcInit I)) hiter
  have hnone : vcStep (vcRun (vcInit I)) = none := by
    have h1 : ((fun o : Option VCState => o.bind vcStep)^[vcSteps (vcInit I) + 1]
        (some (vcInit I))) = none := hleast.1
    rw [Function.iterate_succ_apply', hiter] at h1
    exact h1
  obtain ⟨hG, hmax, -, -, hcases⟩ := hinv
  have hraw : VertexCover.isCover I.toCslibGraph (vcRun (vcInit I)).cover = true ∧
      (∀ v ∈ (vcRun (vcInit I)).cover, v < I.numAgents) ∧
      (vcRun (vcInit I)).cover.length ≤ I.vertexCoverNumber := by
    rcases hcases with ⟨hcov, hmem, hlen, -⟩ | ⟨hce, hm_le, -, -⟩
    · refine ⟨hG ▸ hcov, fun v hv => ?_, hlen⟩
      have hmem' := hmem v hv
      rw [hG] at hmem'
      simpa [EncodedGraphicalInstance.toCslibGraph_vertices] using hmem'
    · have hk_le := vertexCoverNumber_le_numAgents I
      have hnotgt : ¬(vcRun (vcInit I)).maxM < (vcRun (vcInit I)).m := by omega
      rw [vcStep_eq] at hnone
      by_cases hcov : VertexCover.isCover (vcRun (vcInit I)).graph (vcRun (vcInit I)).cover = true
      · exact ⟨hG ▸ hcov, by simp [hce], by simp [hce]⟩
      · exfalso
        have hfalse : (VertexCover.isCover (vcRun (vcInit I)).graph (vcRun (vcInit I)).cover ||
            decide ((vcRun (vcInit I)).maxM < (vcRun (vcInit I)).m)) = false := by
          simp [hcov, hnotgt]
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hnone
        split_ifs at hnone
  refine ⟨nodup_dedupList _, fun v hv => hraw.2.1 v (mem_dedupList.1 hv), ?_,
    (length_dedupList_le _).trans hraw.2.2⟩
  rw [VertexCover.isCover_eq_true_iff] at hraw ⊢
  intro u hu v hv hadj
  exact (hraw.1 u hu v hv hadj).imp mem_dedupList.2 mem_dedupList.2

/-- `findMinVertexCover` runs in FPT time parameterized by `I.vertexCoverNumber`. -/
theorem computableInFPTTime_findMinVertexCover :
    ComputableInFPTTime findMinVertexCover encGraphicalInstance (encList encNat)
      EncodedGraphicalInstance.vertexCoverNumber := by
  let rOpt : Option VCState → ℕ := fun o => o.elim 0 vcSteps
  have hr : ∀ o : Option VCState,
      IsLeast {n | ((fun x : Option VCState => x.bind vcStep)^[n + 1] o) = none} (rOpt o) := by
    intro o
    cases o with
    | none =>
      refine ⟨?_, fun _ _ => Nat.zero_le _⟩
      simp [rOpt]
    | some s =>
      simpa [rOpt] using (vcRun_eq_iterate s).2
  have hR : ∀ I : EncodedGraphicalInstance,
      rOpt (some (vcInit I)) ≤ 2 ^ (I.vertexCoverNumber + 1) + 1 := by
    intro I
    have h1 := vcSteps_le_vcRem (vcInv_init I)
    have h2 : vcRem I.vertexCoverNumber (vcInit I) ≤ 2 ^ (I.vertexCoverNumber + 1) + 1 := by
      unfold vcRem
      simp only [vcInit_m, vcInit_i]
      have hpos : 1 ≤ 2 ^ (I.vertexCoverNumber + 1) := Nat.pow_pos (by omega)
      split_ifs <;> omega
    exact h1.trans h2
  obtain ⟨cG, dG, hG_poly⟩ :=
    EncodedGraphicalInstance.computableInPolyTime_toCslibGraph.polyBounded_length.exists_le
  have hL : ∀ I : EncodedGraphicalInstance, ∀ n ≤ rOpt (some (vcInit I)), ∀ s : VCState,
      ((fun x : Option VCState => x.bind vcStep)^[n] (some (vcInit I))) = some s →
        (encVCState s).length ≤
          (100 * (cG + 2)) * ((encGraphicalInstance I).length + 1) ^ (dG + 2) := by
    intro I n _ s hs
    have hinv := vcInv_iterate I n s hs
    obtain ⟨hG, hmax, hi_max, hcov_len, hcases⟩ := hinv
    set L := (encGraphicalInstance I).length
    have h1L : 1 ≤ L + 1 := Nat.succ_pos L
    have hn_le : I.numAgents ≤ L := by
      have : (encUnary I.numAgents).length ≤ L := by
        dsimp only [L]; rw [encGraphicalInstance_apply, length_encPair]; dsimp only; omega
      simpa using this
    have hG_I : (encGraph I.toCslibGraph).length ≤ cG * (L + 1) ^ dG := hG_poly I
    have hG_le : (encGraph s.graph).length ≤ cG * (L + 1) ^ dG := by
      rw [hG]; exact hG_I
    have hm_le : s.m ≤ I.numAgents + 1 := by
      rcases hcases with ⟨-, -, -, hm⟩ | ⟨-, hm, -, -⟩
      · omega
      · exact (hm.trans (vertexCoverNumber_le_numAgents I)).trans (Nat.le_succ _)
    have hi_le : (encNat s.i).length ≤ I.numAgents := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.2 hi_max).trans_eq hmax
    have hL1_pow : L + 1 ≤ (L + 1) ^ (dG + 2) := Nat.le_self_pow (by omega) _
    have hpow_dG : (L + 1) ^ dG ≤ (L + 1) ^ (dG + 2) :=
      Nat.pow_le_pow_right h1L (by omega)
    have hcov_le : (encList encNat s.cover).length ≤ 4 * (cG + 1) * (L + 1) ^ (dG + 2) := by
      have hmul : I.numAgents * (2 * (encGraph I.toCslibGraph).length + 2) ≤
          (L + 1) * (2 * (cG * (L + 1) ^ dG) + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h1pow : 1 ≤ (L + 1) ^ dG := Nat.one_le_pow _ _ h1L
      have h2 : 2 * (cG * (L + 1) ^ dG) + 2 ≤ 2 * (cG + 1) * (L + 1) ^ dG := by
        have hring : 2 * (cG + 1) * (L + 1) ^ dG = 2 * (cG * (L + 1) ^ dG) + 2 * (L + 1) ^ dG := by
          ring
        omega
      have h3 : (L + 1) * (2 * (cG + 1) * (L + 1) ^ dG) ≤ 4 * (cG + 1) * (L + 1) ^ (dG + 2) := by
        have hring : (L + 1) * (2 * (cG + 1) * (L + 1) ^ dG) =
            2 * (cG + 1) * (L + 1) ^ (dG + 1) := by rw [Nat.pow_succ]; ring
        rw [hring]
        have h4 : 2 * (cG + 1) * (L + 1) ^ (dG + 1) ≤ 2 * (cG + 1) * (L + 1) ^ (dG + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1L (by omega))
        have h5 : 2 * (cG + 1) * (L + 1) ^ (dG + 2) ≤ 4 * (cG + 1) * (L + 1) ^ (dG + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        exact h4.trans h5
      exact hcov_len.trans ((hmul.trans (Nat.mul_le_mul_left _ h2)).trans h3)
    have h_enc : (encVCState s).length ≤
        16 * (encGraph s.graph).length + 8 * s.maxM + 4 * s.m + 2 * (encNat s.i).length +
          (encList encNat s.cover).length + 20 := by
      rw [encVCState_apply, length_encPair, length_encPair, length_encPair, length_encPair]
      simp only [encUnary_apply, List.length_replicate]
      omega
    have hpow_pos : 1 ≤ (L + 1) ^ (dG + 2) := Nat.one_le_pow _ _ h1L
    have hG_big : (encGraph s.graph).length ≤ cG * (L + 1) ^ (dG + 2) :=
      hG_le.trans (Nat.mul_le_mul_left cG hpow_dG)
    have hring : 100 * (cG + 2) * (L + 1) ^ (dG + 2) =
        100 * (cG * (L + 1) ^ (dG + 2)) + 200 * (L + 1) ^ (dG + 2) := by ring
    have hring2 : 4 * (cG + 1) * (L + 1) ^ (dG + 2) =
        4 * (cG * (L + 1) ^ (dG + 2)) + 4 * (L + 1) ^ (dG + 2) := by ring
    omega
  have hextract : ComputableInPolyTime (fun s : VCState => dedupList s.cover)
      encVCState (encList encNat) :=
    (computableInPolyTime_dedupList encNat).comp (by fun_prop)
  have hfpt := computableInFPTTime_iterateWhile (fallback := ([] : List ℕ))
    (R_fn := fun k => 2 ^ (k + 1) + 1) (L_fn := fun _ => 100 * (cG + 2)) (cL := dG + 2)
    computableInPolyTime_vcInit computableInPolyTime_vcStep hextract hr hR hL
  have heq : (fun I : EncodedGraphicalInstance =>
      (((fun x : Option VCState => x.bind vcStep)^[rOpt (some (vcInit I))]
        (some (vcInit I))).elim ([] : List ℕ) fun s => dedupList s.cover)) =
      findMinVertexCover := by
    funext I
    have h := (vcRun_eq_iterate (vcInit I)).1
    change (((fun x : Option VCState => x.bind vcStep)^[vcSteps (vcInit I)]
      (some (vcInit I))).elim [] fun s => dedupList s.cover) = dedupList (vcRun (vcInit I)).cover
    rw [h]
    rfl
  rwa [heq] at hfpt

end MinVertexCoverProof

/-! ### Step 2: `computeGoodPairs` spec, cardinality bounds, and FPT runtime -/

section GoodPairsAndBounds

private def GPInv (I : EncodedGraphicalInstance) (S : List ℕ) (n : ℕ) (s : GoodPairState) : Prop :=
  s.k = S.length ∧
  s.types = observedTypes I S ∧
  s.mask = n ∧
  n ≤ 2 ^ S.length ∧
  s.acc.Nodup ∧
  s.acc.length ≤ n * (observedTypes I S).length ∧
  ∀ p : AgentType × ℕ, p ∈ s.acc ↔
    p.1 ∈ observedTypes I S ∧ p.2 < n ∧ isGoodMask p.1 p.2 = true

private theorem gpInv_iterate (I : EncodedGraphicalInstance) (S : List ℕ) (n : ℕ)
    (hn : n ≤ 2 ^ S.length) :
    ∃ s : GoodPairState,
      ((fun o : Option GoodPairState => o.bind gpStep)^[n] (some (gpInit (I, S)))) = some s ∧
      GPInv I S n s := by
  induction n with
  | zero =>
    refine ⟨gpInit (I, S), rfl, rfl, rfl, rfl, Nat.zero_le _, List.nodup_nil, by simp, ?_⟩
    intro p; simp
  | succ n ih =>
    obtain ⟨s, hs, hk, htypes, hmask, _, hnd, hlen, hmem⟩ := ih (Nat.le_of_succ_le hn)
    have hlt : s.mask < 2 ^ s.k := by rw [hk, hmask]; omega
    have hsz : s.mask.size ≤ s.k := Nat.size_le.2 hlt
    set added := (s.types.filter fun τ => isGoodMask τ s.mask).map fun τ => (τ, s.mask)
    set s' : GoodPairState := ⟨s.k, s.types, s.mask + 1, s.acc ++ added⟩
    have hst : gpStep s = some s' := by simp [gpStep_eq, hsz, s', added]
    refine ⟨s', ?_, hk, htypes, by simp [s', hmask], hn, ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hs]; exact hst
    · rw [List.nodup_append]
      refine ⟨hnd, ?_, ?_⟩
      · have hnd_t : s.types.Nodup := htypes ▸ nodup_dedupList _
        exact (hnd_t.filter _).map fun a b h => congrArg Prod.fst h
      · intro p hp q hq heq
        subst heq
        have hp_lt : p.2 < n := ((hmem p).1 hp).2.1
        simp only [added, List.mem_map, List.mem_filter] at hq
        obtain ⟨τ, -, hpeq⟩ := hq
        have : p.2 = n := by rw [← hpeq]; exact hmask
        omega
    · have hadd_le : added.length ≤ (observedTypes I S).length := by
        dsimp only [added]
        rw [List.length_map, htypes]
        exact List.length_filter_le _ _
      simp only [s', List.length_append]
      rw [Nat.succ_mul]
      omega
    · intro p
      simp only [s', List.mem_append, hmem, added, List.mem_map, List.mem_filter, htypes, hmask]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨τ, ⟨h1, h3⟩, rfl⟩)
        · exact ⟨h1, by omega, h3⟩
        · exact ⟨h1, by omega, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with hlt' | rfl
        · exact Or.inl ⟨h1, hlt', h3⟩
        · exact Or.inr ⟨p.1, ⟨h1, h3⟩, rfl⟩

/-- Specification of `computeGoodPairs`: exact membership, `Nodup`, and cardinality bound. -/
theorem computeGoodPairs_spec (I : EncodedGraphicalInstance) (S : List ℕ) :
    (computeGoodPairs I S).Nodup ∧
    (computeGoodPairs I S).length ≤ (observedTypes I S).length * 2 ^ S.length ∧
    ∀ p : AgentType × ℕ, p ∈ computeGoodPairs I S ↔
      p.1 ∈ observedTypes I S ∧ p.2 < 2 ^ S.length ∧ isGoodMask p.1 p.2 = true := by
  have hsteps : gpSteps (gpInit (I, S)) = 2 ^ S.length := by simp [gpSteps_eq]
  have h1 := (gpRun_eq_iterate (gpInit (I, S))).1
  rw [hsteps] at h1
  obtain ⟨s, hs, _, _, _, _, hnd, hlen, hmem⟩ := gpInv_iterate I S (2 ^ S.length) le_rfl
  rw [hs] at h1
  injection h1 with hEq
  subst hEq
  refine ⟨hnd, by simpa [computeGoodPairs_eq, Nat.mul_comm] using hlen, hmem⟩

/-- `computeGoodPairs` runs in FPT time parameterized by `S.length`. -/
theorem computableInFPTTime_computeGoodPairs :
    ComputableInFPTTime
      (fun p : EncodedGraphicalInstance × List ℕ => computeGoodPairs p.1 p.2)
      (encPair encGraphicalInstance (encList encNat))
      (encList (encPair encAgentType encNat))
      (fun p => p.2.length) := by
  let rOpt : Option GoodPairState → ℕ := fun o => o.elim 0 gpSteps
  have hr : ∀ o : Option GoodPairState,
      IsLeast {n | ((fun x : Option GoodPairState => x.bind gpStep)^[n + 1] o) = none}
        (rOpt o) := by
    intro o
    cases o with
    | none => exact ⟨by simp [rOpt], fun _ _ => Nat.zero_le _⟩
    | some s => simpa [rOpt] using (gpRun_eq_iterate s).2
  have hR : ∀ p : EncodedGraphicalInstance × List ℕ,
      rOpt (some (gpInit p)) ≤ 2 ^ p.2.length := by
    intro p; simp [rOpt, gpSteps_eq]
  obtain ⟨cT, dT, hT_poly⟩ := computableInPolyTime_observedTypes.polyBounded_length.exists_le
  have hL : ∀ p : EncodedGraphicalInstance × List ℕ, ∀ n ≤ rOpt (some (gpInit p)),
      ∀ s : GoodPairState,
        ((fun x : Option GoodPairState => x.bind gpStep)^[n] (some (gpInit p))) = some s →
          (encGoodPairState s).length ≤
            ((2 ^ p.2.length + 1) * (100 * (cT + 2) ^ 2)) *
              ((encPair encGraphicalInstance (encList encNat) p).length + 1) ^ (2 * dT + 2) := by
    intro p n hn s hs
    have hn_le : n ≤ 2 ^ p.2.length := by simpa [rOpt, gpSteps_eq] using hn
    obtain ⟨s', hs', hk, htypes, hmask, _, _, hlen, hmem⟩ := gpInv_iterate p.1 p.2 n hn_le
    rw [hs'] at hs
    injection hs with hsEq
    rcases hsEq with rfl
    set L := (encPair encGraphicalInstance (encList encNat) p).length
    have h1L : 1 ≤ L + 1 := Nat.succ_pos L
    have hk_le : p.2.length ≤ L := by
      have h1 : p.2.length ≤ (encList encNat p.2).length := length_le_length_encList encNat p.2
      have h2 : (encList encNat p.2).length ≤ L := by
        dsimp only [L]; rw [length_encPair]; omega
      exact h1.trans h2
    have hT_le : (encList encAgentType s'.types).length ≤ cT * (L + 1) ^ dT := by
      rw [htypes]; exact hT_poly p
    have hT_cnt : (observedTypes p.1 p.2).length ≤ cT * (L + 1) ^ dT :=
      (length_le_length_encList encAgentType _).trans (by simpa [htypes] using hT_le)
    have hmask_le : (encNat s'.mask).length ≤ p.2.length + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len, hmask]
      exact Nat.size_le.2 (hn_le.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
    -- Bound encoded length of `s'.acc` via `length_encList`.
    have hacc_elem : ∀ q ∈ s'.acc,
        2 * (encPair encAgentType encNat q).length + 1 ≤
          4 * cT * (L + 1) ^ dT + 2 * (L + 1) + 4 := by
      intro q hq
      obtain ⟨hq_t, hq_m, -⟩ := (hmem q).1 hq
      have hq1 : (encAgentType q.1).length ≤ (encList encAgentType s'.types).length := by
        rw [htypes]; exact length_le_encList_of_mem encAgentType hq_t
      have hq2 : (encNat q.2).length ≤ p.2.length := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.2 (hq_m.trans_le hn_le)
      have h4 : 4 * cT * (L + 1) ^ dT = 4 * (cT * (L + 1) ^ dT) := by ring
      rw [length_encPair]
      omega
    have hacc_sum : (encList (encPair encAgentType encNat) s'.acc).length ≤
        s'.acc.length * (4 * cT * (L + 1) ^ dT + 2 * (L + 1) + 4) := by
      rw [length_encList]
      have hle_sum : ∀ l : List (AgentType × ℕ), ∀ B : ℕ,
          (∀ q ∈ l, 2 * (encPair encAgentType encNat q).length + 1 ≤ B) →
          (l.map fun q => 2 * (encPair encAgentType encNat q).length + 1).sum ≤ l.length * B := by
        intro l B hB
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 := hB a List.mem_cons_self
          have h2 := ih fun q hq => hB q (List.mem_cons_of_mem _ hq)
          omega
      exact hle_sum s'.acc _ hacc_elem
    have h1pow : 1 ≤ (L + 1) ^ dT := Nat.one_le_pow _ _ h1L
    have hpow_le : (L + 1) ^ dT ≤ (L + 1) ^ (2 * dT + 2) := Nat.pow_le_pow_right h1L (by omega)
    have hpow1_le : (L + 1) ≤ (L + 1) ^ (2 * dT + 2) := Nat.le_self_pow (by omega) _
    have hacc_le : (encList (encPair encAgentType encNat) s'.acc).length ≤
        2 ^ p.2.length * (10 * (cT + 1) ^ 2) * (L + 1) ^ (2 * dT + 2) := by
      have hlen1 : s'.acc.length ≤ 2 ^ p.2.length * (cT * (L + 1) ^ dT) :=
        hlen.trans (Nat.mul_le_mul hn_le hT_cnt)
      have hB_le : 4 * cT * (L + 1) ^ dT + 2 * (L + 1) + 4 ≤
          (4 * cT + 6) * (L + 1) ^ (dT + 1) := by
        have h1 : (L + 1) ^ dT ≤ (L + 1) ^ (dT + 1) := Nat.pow_le_pow_right h1L (by omega)
        have h2 : L + 1 ≤ (L + 1) ^ (dT + 1) := Nat.le_self_pow (by omega) _
        have h3 : 1 ≤ (L + 1) ^ (dT + 1) := Nat.one_le_pow _ _ h1L
        have hring : (4 * cT + 6) * (L + 1) ^ (dT + 1) =
            4 * cT * (L + 1) ^ (dT + 1) + 2 * (L + 1) ^ (dT + 1) + 4 * (L + 1) ^ (dT + 1) := by
          ring
        have hmul4 := Nat.mul_le_mul_left (4 * cT) h1
        omega
      have hprod : (cT * (L + 1) ^ dT) * ((4 * cT + 6) * (L + 1) ^ (dT + 1)) ≤
          (10 * (cT + 1) ^ 2) * (L + 1) ^ (2 * dT + 2) := by
        have hc : cT * (4 * cT + 6) ≤ 10 * (cT + 1) ^ 2 := by nlinarith
        have hp : (L + 1) ^ dT * (L + 1) ^ (dT + 1) ≤ (L + 1) ^ (2 * dT + 2) := by
          rw [← Nat.pow_add]
          exact Nat.pow_le_pow_right h1L (by omega)
        calc (cT * (L + 1) ^ dT) * ((4 * cT + 6) * (L + 1) ^ (dT + 1))
            = (cT * (4 * cT + 6)) * ((L + 1) ^ dT * (L + 1) ^ (dT + 1)) := by ring
          _ ≤ (10 * (cT + 1) ^ 2) * (L + 1) ^ (2 * dT + 2) := Nat.mul_le_mul hc hp
      calc (encList (encPair encAgentType encNat) s'.acc).length
          ≤ s'.acc.length * (4 * cT * (L + 1) ^ dT + 2 * (L + 1) + 4) := hacc_sum
        _ ≤ (2 ^ p.2.length * (cT * (L + 1) ^ dT)) * ((4 * cT + 6) * (L + 1) ^ (dT + 1)) :=
            Nat.mul_le_mul hlen1 hB_le
        _ = 2 ^ p.2.length * ((cT * (L + 1) ^ dT) * ((4 * cT + 6) * (L + 1) ^ (dT + 1))) := by ring
        _ ≤ 2 ^ p.2.length * ((10 * (cT + 1) ^ 2) * (L + 1) ^ (2 * dT + 2)) :=
            Nat.mul_le_mul_left _ hprod
        _ = 2 ^ p.2.length * (10 * (cT + 1) ^ 2) * (L + 1) ^ (2 * dT + 2) := by ring
    have henc : (encGoodPairState s').length ≤
        8 * s'.k + 4 * (encList encAgentType s'.types).length + 2 * (encNat s'.mask).length +
          (encList (encPair encAgentType encNat) s'.acc).length + 16 := by
      rw [encGoodPairState_apply, length_encPair, length_encPair, length_encPair]
      simp only [encUnary_apply, List.length_replicate]
      omega
    have hbig :
        8 * s'.k + 4 * (encList encAgentType s'.types).length + 2 * (encNat s'.mask).length + 16 ≤
          (10 * (cT + 2) ^ 2) * (L + 1) ^ (2 * dT + 2) := by
      have hcT : 4 * cT + 30 ≤ 10 * (cT + 2) ^ 2 := by nlinarith
      have hpow_pos : 1 ≤ (L + 1) ^ (2 * dT + 2) := Nat.one_le_pow _ _ h1L
      have hT2 : (encList encAgentType s'.types).length ≤ cT * (L + 1) ^ (2 * dT + 2) :=
        hT_le.trans (Nat.mul_le_mul_left cT hpow_le)
      have hmul : (4 * cT + 30) * (L + 1) ^ (2 * dT + 2) ≤
          (10 * (cT + 2) ^ 2) * (L + 1) ^ (2 * dT + 2) := Nat.mul_le_mul_right _ hcT
      have hdist : (4 * cT + 30) * (L + 1) ^ (2 * dT + 2) =
          4 * (cT * (L + 1) ^ (2 * dT + 2)) + 30 * (L + 1) ^ (2 * dT + 2) := by ring
      omega
    have hacc2 : (encList (encPair encAgentType encNat) s'.acc).length ≤
        2 ^ p.2.length * (10 * (cT + 2) ^ 2) * (L + 1) ^ (2 * dT + 2) := by
      have hc : 10 * (cT + 1) ^ 2 ≤ 10 * (cT + 2) ^ 2 := by nlinarith
      exact hacc_le.trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc))
    have htot : ((2 ^ p.2.length + 1) * (100 * (cT + 2) ^ 2)) * (L + 1) ^ (2 * dT + 2) =
        10 * (2 ^ p.2.length * (10 * (cT + 2) ^ 2) * (L + 1) ^ (2 * dT + 2)) +
          10 * ((10 * (cT + 2) ^ 2) * (L + 1) ^ (2 * dT + 2)) := by ring
    omega
  have hextract : ComputableInPolyTime (fun s : GoodPairState => s.acc)
      encGoodPairState (encList (encPair encAgentType encNat)) := by fun_prop
  have hfpt := computableInFPTTime_iterateWhile
    (fallback := ([] : List (AgentType × ℕ)))
    (R_fn := fun k => 2 ^ k)
    (L_fn := fun k => (2 ^ k + 1) * (100 * (cT + 2) ^ 2))
    (cL := 2 * dT + 2)
    computableInPolyTime_gpInit computableInPolyTime_gpStep hextract hr hR hL
  have heq : (fun p : EncodedGraphicalInstance × List ℕ =>
      (((fun x : Option GoodPairState => x.bind gpStep)^[rOpt (some (gpInit p))]
        (some (gpInit p))).elim ([] : List (AgentType × ℕ)) fun s => s.acc)) =
      fun p => computeGoodPairs p.1 p.2 := by
    funext p
    have h := (gpRun_eq_iterate (gpInit p)).1
    change (((fun x : Option GoodPairState => x.bind gpStep)^[gpSteps (gpInit p)]
      (some (gpInit p))).elim [] fun s => s.acc) = (gpRun (gpInit p)).acc
    rw [h]
    rfl
  rwa [heq] at hfpt

/-- Every observed two-sided signature has length `S.length`, and all entries lie in
`{none} ∪ (distinctUtilities × distinctUtilities)`. -/
theorem observedTypes_length_le (I : EncodedGraphicalInstance) (S : List ℕ) :
    (observedTypes I S).length ≤ (1 + I.distinctUtilities.card ^ 2) ^ S.length := by
  let B := I.distinctUtilities
  let allowed : Finset (Option (ℕ × ℕ)) := insert none ((B ×ˢ B).image some)
  have hcard_allowed : allowed.card ≤ 1 + B.card ^ 2 := by
    calc allowed.card
        ≤ ((B ×ˢ B).image some).card + 1 := Finset.card_insert_le _ _
      _ = 1 + ((B ×ˢ B).image some).card := Nat.add_comm _ _
      _ ≤ 1 + (B ×ˢ B).card := Nat.add_le_add_left Finset.card_image_le 1
      _ = 1 + B.card ^ 2 := by rw [Finset.card_product, sq]
  have hmem_allowed : ∀ a b : ℕ, edgeValBetween I a b ∈ allowed := by
    intro a b
    rw [edgeValBetween_eq]
    cases hfind : I.edges.find? _ with
    | none => exact Finset.mem_insert_self _ _
    | some e =>
      dsimp only
      have he : e ∈ I.edges := List.mem_of_find?_eq_some hfind
      have hU : e.valU ∈ B := by
        simp only [B, EncodedGraphicalInstance.distinctUtilities_eq, Finset.mem_insert,
          List.mem_toFinset, List.mem_flatMap]
        exact Or.inr ⟨e, he, by simp⟩
      have hV : e.valV ∈ B := by
        simp only [B, EncodedGraphicalInstance.distinctUtilities_eq, Finset.mem_insert,
          List.mem_toFinset, List.mem_flatMap]
        exact Or.inr ⟨e, he, by simp⟩
      split_ifs
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨(e.valU, e.valV), Finset.mem_product.2 ⟨hU, hV⟩, rfl⟩)
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨(e.valV, e.valU), Finset.mem_product.2 ⟨hV, hU⟩, rfl⟩)
  -- Map `τ ∈ (observedTypes I S).toFinset` injectively into `Fin S.length → allowed`.
  let toVec : AgentType → (Fin S.length → {x // x ∈ allowed}) := fun τ j =>
    let o := τ.getD j.val none
    if h : o ∈ allowed then ⟨o, h⟩ else ⟨none, Finset.mem_insert_self _ _⟩
  have htau_prop : ∀ τ ∈ observedTypes I S,
      τ.length = S.length ∧ ∀ j : Fin S.length, τ.getD j.val none ∈ allowed := by
    intro τ hτ
    have hmem := mem_dedupList.1 hτ
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hmem
    refine ⟨List.length_map _, fun j => ?_⟩
    rw [agentType_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some]
    exact hmem_allowed v S[j.val]
  have hinj : Set.InjOn toVec ((observedTypes I S).toFinset : Set AgentType) := by
    intro τ₁ h₁ τ₂ h₂ hEq
    have h₁' := htau_prop τ₁ (List.mem_toFinset.1 h₁)
    have h₂' := htau_prop τ₂ (List.mem_toFinset.1 h₂)
    apply List.ext_getElem (h₁'.1.trans h₂'.1.symm)
    intro j hj₁ hj₂
    have hjS : j < S.length := h₁'.1 ▸ hj₁
    have hval := congrArg Subtype.val (congrFun hEq ⟨j, hjS⟩)
    simp only [toVec, h₁'.2 ⟨j, hjS⟩, h₂'.2 ⟨j, hjS⟩, ↓reduceDIte] at hval
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj₁,
      List.getElem?_eq_getElem hj₂] using hval
  have hcard_le : (observedTypes I S).toFinset.card ≤
      Fintype.card (Fin S.length → {x // x ∈ allowed}) := by
    calc (observedTypes I S).toFinset.card
        = ((observedTypes I S).toFinset.image toVec).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Fin S.length → {x // x ∈ allowed}) := rfl
  have hnd_obs : (observedTypes I S).Nodup := nodup_dedupList _
  rw [List.toFinset_card_of_nodup hnd_obs] at hcard_le
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] at hcard_le
  exact hcard_le.trans (Nat.pow_le_pow_left hcard_allowed _)

/-- On a well-formed instance, `edgesInS I S` has at most `S.length ^ 2` edges. -/
theorem edgesInS_length_le {I : EncodedGraphicalInstance} (hwf : I.WellFormed) (S : List ℕ) :
    (edgesInS I S).length ≤ S.length ^ 2 := by
  have hnd_e : (edgesInS I S).Nodup := by
    have hnd_I : I.edges.Nodup := List.Nodup.of_map (fun e : WeightedEdge => s(e.u, e.v)) hwf.2
    exact hnd_I.filter _
  have hinj : Set.InjOn (fun e : WeightedEdge => (e.u, e.v))
      ((edgesInS I S).toFinset : Set WeightedEdge) := by
    intro e₁ h₁ e₂ h₂ hEq
    have he₁ : e₁ ∈ I.edges := (List.mem_filter.1 (List.mem_toFinset.1 h₁)).1
    have he₂ : e₂ ∈ I.edges := (List.mem_filter.1 (List.mem_toFinset.1 h₂)).1
    have hu : e₁.u = e₂.u := congrArg Prod.fst hEq
    have hv : e₁.v = e₂.v := congrArg Prod.snd hEq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he₁
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he₂
    have hnd := List.nodup_iff_injective_getElem.1 hwf.2
    have hfin : (⟨i, by simpa using hi⟩ : Fin (I.edges.map fun e => s(e.u, e.v)).length) =
        ⟨j, by simpa using hj⟩ := hnd (by simp [hu, hv])
    have hij : i = j := congrArg Fin.val hfin
    subst hij
    rfl
  have hsub : (edgesInS I S).toFinset.image (fun e => (e.u, e.v)) ⊆ S.toFinset ×ˢ S.toFinset := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hp
    have hfilt := (List.mem_filter.1 (List.mem_toFinset.1 he)).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilt
    exact Finset.mem_product.2 ⟨List.mem_toFinset.2 hfilt.1, List.mem_toFinset.2 hfilt.2⟩
  calc (edgesInS I S).length
      = (edgesInS I S).toFinset.card := (List.toFinset_card_of_nodup hnd_e).symm
    _ = ((edgesInS I S).toFinset.image (fun e => (e.u, e.v))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S.toFinset ×ˢ S.toFinset).card := Finset.card_le_card hsub
    _ = S.toFinset.card * S.toFinset.card := Finset.card_product _ _
    _ ≤ S.length * S.length := Nat.mul_le_mul (List.toFinset_card_le S) (List.toFinset_card_le S)
    _ = S.length ^ 2 := (sq _).symm

/-- Universal upper bound on the variable count of `buildVCILPFrom` in terms of
`κ I = I.vertexCoverNumber + I.distinctUtilities.card`. -/
theorem buildVCILPFrom_numVars_le (I : EncodedGraphicalInstance) :
    let S := findMinVertexCover I
    let gps := computeGoodPairs I S
    let k := I.vertexCoverNumber + I.distinctUtilities.card
    (buildVCILPFrom I S gps).numVars ≤ (1 + k ^ 2) ^ k * 2 ^ k + k ^ 2 := by
  intro S gps k
  rw [buildVCILPFrom_eq]
  cases hwfB : I.wellFormedBool with
  | false => simp
  | true =>
    have hwf : I.WellFormed := (I.wellFormedBool_eq_true_iff).1 hwfB
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hS_le : S.length ≤ k := (findMinVertexCover_spec I).2.2.2.trans (Nat.le_add_right _ _)
    have hB_le : I.distinctUtilities.card ≤ k := Nat.le_add_left _ _
    have hgps_le : gps.length ≤ (1 + k ^ 2) ^ k * 2 ^ k := by
      calc gps.length
          ≤ (observedTypes I S).length * 2 ^ S.length := (computeGoodPairs_spec I S).2.1
        _ ≤ (1 + I.distinctUtilities.card ^ 2) ^ S.length * 2 ^ S.length :=
            Nat.mul_le_mul_right _ (observedTypes_length_le I S)
        _ ≤ (1 + k ^ 2) ^ k * 2 ^ k := by
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) hS_le)
            calc (1 + I.distinctUtilities.card ^ 2) ^ S.length
                ≤ (1 + k ^ 2) ^ S.length :=
                  Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.pow_le_pow_left hB_le 2) 1) _
              _ ≤ (1 + k ^ 2) ^ k := Nat.pow_le_pow_right (by omega) hS_le
    have heS_le : (edgesInS I S).length ≤ k ^ 2 :=
      (edgesInS_length_le hwf S).trans (Nat.pow_le_pow_left hS_le 2)
    exact Nat.add_le_add hgps_le heS_le

end GoodPairsAndBounds

/-! ### End-to-end FPT runtime of `findEFByVertexCover` -/

section EndToEndFPT

private abbrev VCStageQ : Type :=
  (EncodedGraphicalInstance × List ℕ) × List (AgentType × ℕ)

private abbrev encVCStageQ : VCStageQ ↪ List Bool :=
  encPair (encPair encGraphicalInstance (encList encNat)) (encList (encPair encAgentType encNat))

private def vcStage12 (I : EncodedGraphicalInstance) : VCStageQ :=
  ((I, findMinVertexCover I), computeGoodPairs I (findMinVertexCover I))

private def vcStage3 (q : VCStageQ) : VCStageQ × IntegerProgram :=
  (q, buildVCILPFrom q.1.1 q.1.2 q.2)

private def vcStage4 (r : VCStageQ × IntegerProgram) : VCStageQ × Option (List ℤ) :=
  (r.1, lenstraSolve r.2)

private def vcStage5 (p : VCStageQ × Option (List ℤ)) : Option (List ℕ) :=
  p.2.elim none fun sol => some (reconstructVCOwners p.1.1.1 p.1.1.2 p.1.2 sol)

private theorem fpt_vcStage12 :
    ComputableInFPTTime vcStage12 encGraphicalInstance encVCStageQ
      (fun I => I.vertexCoverNumber + I.distinctUtilities.card) := by
  let κ : EncodedGraphicalInstance → ℕ := fun I => I.vertexCoverNumber + I.distinctUtilities.card
  have hf1_vc : ComputableInFPTTime findMinVertexCover encGraphicalInstance (encList encNat) κ :=
    computableInFPTTime_findMinVertexCover.comp (ComputableInPolyTime.id'.computableInFPTTime κ)
      (h := id) (fun I => Nat.le_add_right _ _)
  have hf1 : ComputableInFPTTime (fun I => (I, findMinVertexCover I))
      encGraphicalInstance (encPair encGraphicalInstance (encList encNat)) κ :=
    computableInFPTTime_prod (ComputableInPolyTime.id'.computableInFPTTime κ) hf1_vc
  have hf2 : ComputableInFPTTime
      (fun p : EncodedGraphicalInstance × List ℕ => (p, computeGoodPairs p.1 p.2))
      (encPair encGraphicalInstance (encList encNat)) encVCStageQ (fun p => p.2.length) :=
    computableInFPTTime_prod
      (ComputableInPolyTime.id'.computableInFPTTime
        fun p : EncodedGraphicalInstance × List ℕ => p.2.length)
      computableInFPTTime_computeGoodPairs
  exact hf2.comp hf1 (h := id) fun I =>
    (findMinVertexCover_spec I).2.2.2.trans (Nat.le_add_right _ _)

private theorem poly_vcStage3 :
    ComputableInPolyTime vcStage3 encVCStageQ (encPair encVCStageQ IntegerProgram.enc) :=
  ComputableInPolyTime.id'.prod computableInPolyTime_buildVCILPFrom

private theorem fpt_vcStage4 :
    ComputableInFPTTime vcStage4 (encPair encVCStageQ IntegerProgram.enc)
      (encPair encVCStageQ (encOption (encList encIntBin))) (fun r => r.2.numVars) := by
  have hsolve : ComputableInFPTTime (fun r : VCStageQ × IntegerProgram => lenstraSolve r.2)
      (encPair encVCStageQ IntegerProgram.enc) (encOption (encList encIntBin))
      (fun r => r.2.numVars) :=
    computableInFPTTime_lenstraSolve.comp
      ((ComputableInPolyTime.snd encVCStageQ IntegerProgram.enc).computableInFPTTime
        fun r => r.2.numVars)
      (h := id) (fun _ => le_rfl)
  exact computableInFPTTime_prod
    ((ComputableInPolyTime.fst encVCStageQ IntegerProgram.enc).computableInFPTTime
      fun r => r.2.numVars)
    hsolve

private theorem poly_vcStage5 :
    ComputableInPolyTime vcStage5 (encPair encVCStageQ (encOption (encList encIntBin)))
      (encOption (encList encNat)) := by
  unfold vcStage5
  exact optionElimWithInput (snd _ _) (const none)
    ((optionSome (encList encNat)).comp
      (computableInPolyTime_reconstructVCOwners.comp (((fst _ _).comp (fst _ _)).prod (snd _ _))))

/-- `findEFByVertexCover` is computable in FPT time parameterized by
`I.vertexCoverNumber + I.distinctUtilities.card`. -/
theorem computableInFPTTime_findEFByVertexCover :
    ComputableInFPTTime findEFByVertexCover encGraphicalInstance (encOption (encList encNat))
      (fun I => I.vertexCoverNumber + I.distinctUtilities.card) := by
  let κ : EncodedGraphicalInstance → ℕ := fun I => I.vertexCoverNumber + I.distinctUtilities.card
  have hf123 : ComputableInFPTTime (vcStage3 ∘ vcStage12)
      encGraphicalInstance (encPair encVCStageQ IntegerProgram.enc) κ :=
    (poly_vcStage3.computableInFPTTime (fun _ => 0)).comp fpt_vcStage12
      (h := fun _ => 0) (fun _ => le_rfl)
  have hf1234 : ComputableInFPTTime (vcStage4 ∘ (vcStage3 ∘ vcStage12))
      encGraphicalInstance (encPair encVCStageQ (encOption (encList encIntBin))) κ :=
    fpt_vcStage4.comp hf123 (h := fun k => (1 + k ^ 2) ^ k * 2 ^ k + k ^ 2)
      buildVCILPFrom_numVars_le
  have hbody : ComputableInFPTTime (vcStage5 ∘ (vcStage4 ∘ (vcStage3 ∘ vcStage12)))
      encGraphicalInstance (encOption (encList encNat)) κ :=
    (poly_vcStage5.computableInFPTTime (fun _ => 0)).comp hf1234
      (h := fun _ => 0) (fun _ => le_rfl)
  have hguard : ComputableInFPTTime (fun I : EncodedGraphicalInstance => !I.wellFormedBool)
      encGraphicalInstance encBool κ :=
    (bool_not.comp EncodedGraphicalInstance.computableInPolyTime_wellFormedBool).computableInFPTTime
      κ
  have hfinal := hguard.ite
    ((ComputableInPolyTime.const (none : Option (List ℕ))).computableInFPTTime κ) hbody
  have heq : (fun I : EncodedGraphicalInstance =>
      if !I.wellFormedBool then none else (vcStage5 ∘ (vcStage4 ∘ (vcStage3 ∘ vcStage12))) I) =
      findEFByVertexCover := by
    funext I
    simp only [Function.comp_apply, vcStage5, vcStage4, vcStage3, vcStage12, findEFByVertexCover_eq]
    split_ifs
    · rfl
    · cases lenstraSolve _ <;> rfl
  rwa [heq] at hfinal

end EndToEndFPT

end Papers.arxiv_2410_14272

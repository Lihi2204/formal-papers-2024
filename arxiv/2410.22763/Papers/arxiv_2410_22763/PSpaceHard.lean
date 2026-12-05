module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Logical Dynamics of Knowing and Forgetting", arXiv:2410.22763,
   https://arxiv.org/abs/2410.22763, DOI: https://doi.org/10.4204/EPTCS.409.12. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22763.UEGReduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Tactic.EncLen

/-!
# Polynomial-Time UEG Reduction and `PSPACE`-Hardness of Quantified Logics

Proves polynomial-time computability of the UEG reduction `reduceUEG` (defined in
`Papers.arxiv_2410_22763.UEGReduction`) and deduces `PSPACE`-hardness of every quantified
epistemic skill logic containing at least one of `⊞`, `⊟`, or `□` (Section 3.3.1 of Xiaolong
Liang and Yì N. Wáng, *Epistemic Skills: Logical Dynamics of Knowing and Forgetting*,
`arXiv:2410.22763`, EPTCS 409, 2024).

## Main results

* `Papers.arxiv_2410_22763.polyTimeReducible_ueg_boxplus`: Corollary `lem:red-gg2cua`
  (`example.tex:902-904`).
* `Papers.arxiv_2410_22763.polyTimeReducible_ueg_box`,
  `Papers.arxiv_2410_22763.polyTimeReducible_ueg_boxminus`: Remark (`example.tex:906-908`).
* `Papers.arxiv_2410_22763.modelChecking_pspaceHard_of_quantifier`: `PSPACE`-hardness for all
  sublogics containing at least one quantifier (`⊞`, `⊟`, or `□`).
-/

public section

namespace Papers.arxiv_2410_22763

open Cslib.Complexity PaperLib.Complexity PaperLib.Complexity.UndirectedEdgeGeography
  Turing.MultiTapeTM ComputableInPolyTime FinFormula

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

private theorem computableInPolyTime_edgeSkill {a b : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => edgeSkill (a x) (b x)) encIn encNat :=
  unary_to_binary.comp (unary_pair.comp ((unary_min.comp (ha.prod hb)).prod
    (unary_max.comp (ha.prod hb))))

attribute [local fun_prop] computableInPolyTime_edgeSkill

private theorem computableInPolyTime_undirEdgePairs {G : γ → Graph}
    (hG : ComputableInPolyTime G encIn encGraph) :
    ComputableInPolyTime (fun x => undirEdgePairs (G x)) encIn
      (encList (encPair encUnary encUnary)) := by
  simp only [undirEdgePairs_eq_flatMap]
  have hV : ComputableInPolyTime (fun x => (G x).distinctVertices) encIn (encList encNat) := by
    fun_prop
  have hlen : ComputableInPolyTime (fun x => (G x).distinctVertices.length) encIn encUnary :=
    (length_list _).comp hV
  refine flatMapWithInput (range.comp hlen) ?_
  refine flatMapWithInput (range.comp (hlen.comp (fst _ _))) ?_
  have hcond : ComputableInPolyTime
      (fun q : (γ × ℕ) × ℕ =>
        decide (q.1.2 < q.2) &&
          (G q.1.1).adjBool ((G q.1.1).distinctVertices.getD q.1.2 0)
            ((G q.1.1).distinctVertices.getD q.2 0))
      (encPair (encPair encIn encUnary) encUnary) encBool :=
    bool_and.comp
      ((unary_lt' ((snd _ _).comp (fst _ _)) (snd _ _)).prod
        (Graph.computableInPolyTime_adjBool_comp (hG.comp ((fst _ _).comp (fst _ _)))
          (listGetDWithInput (hV.comp ((fst _ _).comp (fst _ _))) ((snd _ _).comp (fst _ _)) 0)
          (listGetDWithInput (hV.comp ((fst _ _).comp (fst _ _))) (snd _ _) 0)))
  exact hcond.ite'
    ((ComputableInPolyTime.cons _).comp
      ((((snd _ _).comp (fst _ _)).prod (snd _ _)).prod (const [])))
    (const [])

attribute [local fun_prop] computableInPolyTime_undirEdgePairs

private theorem computableInPolyTime_evenMoveCount {G : γ → Graph}
    (hG : ComputableInPolyTime G encIn encGraph) :
    ComputableInPolyTime (fun x => evenMoveCount (G x)) encIn encUnary := by
  have hr : ComputableInPolyTime (fun x => (undirEdgePairs (G x)).length) encIn encUnary :=
    (length_list _).comp (computableInPolyTime_undirEdgePairs hG)
  have h := (decide_eq' hr (const 0)).ite' (const 2)
    ((decide_eq' (unary_mod' hr (const 2)) (const 0)).ite' hr
      (unary_add.comp (hr.prod (const 1))))
  refine h.of_enc_eq fun x => congrArg encUnary ?_
  simp only [evenMoveCount_eq_ite]
  split_ifs <;> simp_all [undirEdgeCount_eq_length]

attribute [local fun_prop] computableInPolyTime_evenMoveCount

private theorem computableInPolyTime_inducedModel (mode : QuantMode) {G : γ → Graph}
    (hG : ComputableInPolyTime G encIn encGraph) :
    ComputableInPolyTime (fun x => inducedModel (G x) mode) encIn encFinModel := by
  simp only [inducedModel_eq_mk, allEdgeSkills_eq_map]
  cases mode <;> dsimp only <;> fun_prop

private theorem tokens_disj_eq (p₀ : ℕ) : ∀ (l : List FinFormula),
    (FinFormula.disj p₀ l).tokens =
      ((l.take (l.length - 1)).flatMap fun φ =>
        ((2 : Fin 15), 0, 0, []) :: ((1 : Fin 15), 0, 0, []) :: φ.tokens) ++
      (l.getD (l.length - 1) (FinFormula.bot p₀)).tokens
  | [] => by simp [FinFormula.disj]
  | [_] => by simp [FinFormula.disj]
  | φ :: ψ :: rest => by
    simp only [FinFormula.disj, FinFormula.or_eq, FinFormula.tokens, List.length_cons,
      Nat.add_sub_cancel, List.take_succ_cons, List.flatMap_cons, List.cons_append,
      List.append_assoc, List.getD_cons_succ]
    rw [tokens_disj_eq p₀ (ψ :: rest)]
    simp

private theorem computableInPolyTime_disj (p₀ : ℕ) {l : γ → List FinFormula}
    (hl : ComputableInPolyTime l encIn (encList encFinFormula)) :
    ComputableInPolyTime (fun x => FinFormula.disj p₀ (l x)) encIn encFinFormula := by
  refine FinFormula.computableInPolyTime_of_tokens (l := fun x =>
    (((l x).take ((l x).length - 1)).flatMap fun φ =>
      ((2 : Fin 15), 0, 0, []) :: ((1 : Fin 15), 0, 0, []) :: φ.tokens) ++
    ((l x).getD ((l x).length - 1) (FinFormula.bot p₀)).tokens) ?_ (fun x => tokens_disj_eq p₀ _)
  have hlen : ComputableInPolyTime (fun x => (l x).length - 1) encIn encUnary :=
    unary_sub.comp (((length_list _).comp hl).prod (const 1))
  have htake : ComputableInPolyTime (fun x => (l x).take ((l x).length - 1))
      encIn (encList encFinFormula) := listTakeWithInput hl hlen
  have hlast : ComputableInPolyTime (fun x => (l x).getD ((l x).length - 1) (FinFormula.bot p₀))
      encIn encFinFormula := listGetDWithInput hl hlen (FinFormula.bot p₀)
  have hflat : ComputableInPolyTime
      (fun x => ((l x).take ((l x).length - 1)).flatMap fun φ =>
        ((2 : Fin 15), 0, 0, []) :: ((1 : Fin 15), 0, 0, []) :: φ.tokens)
      encIn (encList FinFormula.encFinToken) := by
    refine flatMapWithInput htake ?_
    fun_prop
  exact (listAppend _).comp (hflat.prod (FinFormula.computableInPolyTime_tokens.comp hlast))

attribute [local fun_prop] computableInPolyTime_disj

private theorem computableInPolyTime_psiFormula {numD i : γ → ℕ}
    (hD : ComputableInPolyTime numD encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => psiFormula (numD x) (i x)) encIn encFinFormula := by
  simp only [psiFormula_eq_and]
  have hi_nat : ComputableInPolyTime i encIn encNat := unary_to_binary.comp hi
  fun_prop

private theorem computableInPolyTime_chiFormula {numD i : γ → ℕ}
    (hD : ComputableInPolyTime numD encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => chiFormula (numD x) (i x)) encIn encFinFormula := by
  simp only [chiFormula_eq_disj]
  have hi_nat : ComputableInPolyTime i encIn encNat := unary_to_binary.comp hi
  fun_prop

attribute [local fun_prop] computableInPolyTime_psiFormula computableInPolyTime_chiFormula

/-- Exact token prefix prepended by `phiStep mode numD k (some cont)` onto `cont.tokens`. -/
private def phiStepPrefix (mode : QuantMode) (numD k : ℕ) : List FinToken :=
  let ψ1 := (psiFormula numD k).tokens
  let χ1 := (chiFormula numD k).tokens
  let ψ2 := (psiFormula numD (k + 1)).tokens
  let χ2 := (chiFormula numD (k + 1)).tokens
  let qtag : Fin 15 := match mode with
    | .boxplus => 12
    | .box => 14
    | .boxminus => 13
  [(1, 0, 0, []), (qtag, k, 0, []), (1, 0, 0, []), (1, 0, 0, []), (2, 0, 0, [])] ++ ψ1 ++
  [(1, 0, 0, []), (1, 0, 0, []), (2, 0, 0, []), (1, 0, 0, [])] ++ χ1 ++
  [(1, 0, 0, []), (3, k, 0, []), (qtag, k + 1, 0, []),
   (2, 0, 0, []), (1, 0, 0, []), (1, 0, 0, [])] ++ ψ2 ++
  [(2, 0, 0, []), (1, 0, 0, [])] ++ χ2 ++
  [(1, 0, 0, []), (3, k + 1, 0, []), (1, 0, 0, [])]

private theorem tokens_phiStep_some (mode : QuantMode) (numD k : ℕ) (f : FinFormula) :
    (phiStep mode numD k (some f)).tokens = phiStepPrefix mode numD k ++ f.tokens := by
  cases mode <;>
    simp [phiStep_eq_mkDiamond, phiStepPrefix, QuantMode.mkDiamond_eq, QuantMode.mkBox_eq,
      FinFormula.diamondplus_eq, FinFormula.diamond_eq, FinFormula.diamondminus_eq,
        FinFormula.and_eq, FinFormula.or_eq, FinFormula.kHat_eq, List.append_assoc]

private theorem range_succ_eq_cons : ∀ m : ℕ,
    List.range (m + 1) = 0 :: (List.range m).map (· + 1)
  | 0 => rfl
  | k + 1 => by
    conv_lhs => rw [List.range_succ, range_succ_eq_cons k]
    rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]

/-- Direct `flatMap` formula for `(phiTail mode numD half m).tokens` (no `foldl` needed). -/
private theorem tokens_phiTail_eq (mode : QuantMode) (numD half : ℕ) :
    ∀ (m : ℕ), m < half →
      (phiTail mode numD half m).tokens =
        ((List.range m).flatMap fun idx =>
          phiStepPrefix mode numD (2 * (half - 1 - m + idx))) ++
        (phiStep mode numD (2 * (half - 1)) none).tokens
  | 0, _ => by simp [phiTail]
  | m + 1, hm => by
    rw [phiTail, tokens_phiStep_some, tokens_phiTail_eq mode numD half m (by omega),
      range_succ_eq_cons m, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    congr 1
    · congr 1; omega
    · congr 1
      refine List.flatMap_congr fun idx hidx => ?_
      have := List.mem_range.1 hidx
      congr 1; omega

private theorem polyTime_mkTok (tag : Fin 15) {a : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => ((tag, a x, 0, ([] : List ℕ)) : FinToken))
      encIn FinFormula.encFinToken :=
  (const tag).prod (ha.prod ((const 0).prod (const [])))

private theorem polyTime_tokCons {t : γ → FinToken} {f : γ → List FinToken}
    (ht : ComputableInPolyTime t encIn FinFormula.encFinToken)
    (hf : ComputableInPolyTime f encIn (encList FinFormula.encFinToken)) :
    ComputableInPolyTime (fun x => t x :: f x) encIn (encList FinFormula.encFinToken) :=
  (ComputableInPolyTime.cons _).comp (ht.prod hf)

private theorem polyTime_tokApp {f g : γ → List FinToken}
    (hf : ComputableInPolyTime f encIn (encList FinFormula.encFinToken))
    (hg : ComputableInPolyTime g encIn (encList FinFormula.encFinToken)) :
    ComputableInPolyTime (fun x => f x ++ g x) encIn (encList FinFormula.encFinToken) :=
  (listAppend _).comp (hf.prod hg)

private theorem computableInPolyTime_phiStepPrefix (mode : QuantMode) {numD k : γ → ℕ}
    (hD : ComputableInPolyTime numD encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => phiStepPrefix mode (numD x) (k x)) encIn
      (encList FinFormula.encFinToken) := by
  have hk1 : ComputableInPolyTime (fun x => k x + 1) encIn encUnary :=
    unary_add.comp (hk.prod (const 1))
  have hk_nat : ComputableInPolyTime k encIn encNat := unary_to_binary.comp hk
  have hk1_nat : ComputableInPolyTime (fun x => k x + 1) encIn encNat := unary_to_binary.comp hk1
  have hψ1 : ComputableInPolyTime (fun x => (psiFormula (numD x) (k x)).tokens)
      encIn (encList FinFormula.encFinToken) :=
    FinFormula.computableInPolyTime_tokens.comp (computableInPolyTime_psiFormula hD hk)
  have hχ1 : ComputableInPolyTime (fun x => (chiFormula (numD x) (k x)).tokens)
      encIn (encList FinFormula.encFinToken) :=
    FinFormula.computableInPolyTime_tokens.comp (computableInPolyTime_chiFormula hD hk)
  have hψ2 : ComputableInPolyTime (fun x => (psiFormula (numD x) (k x + 1)).tokens)
      encIn (encList FinFormula.encFinToken) :=
    FinFormula.computableInPolyTime_tokens.comp (computableInPolyTime_psiFormula hD hk1)
  have hχ2 : ComputableInPolyTime (fun x => (chiFormula (numD x) (k x + 1)).tokens)
      encIn (encList FinFormula.encFinToken) :=
    FinFormula.computableInPolyTime_tokens.comp (computableInPolyTime_chiFormula hD hk1)
  let qtag : Fin 15 := match mode with
    | .boxplus => 12
    | .box => 14
    | .boxminus => 13
  have hp1 : ComputableInPolyTime
      (fun x => [((1 : Fin 15), 0, 0, []), (qtag, k x, 0, []),
        (1, 0, 0, []), (1, 0, 0, []), (2, 0, 0, [])])
      encIn (encList FinFormula.encFinToken) :=
    polyTime_tokCons (const _) (polyTime_tokCons (polyTime_mkTok qtag hk_nat) (const _))
  have hp3 : ComputableInPolyTime
      (fun x => [((1 : Fin 15), 0, 0, []), (3, k x, 0, []), (qtag, k x + 1, 0, []),
        (2, 0, 0, []), (1, 0, 0, []), (1, 0, 0, [])])
      encIn (encList FinFormula.encFinToken) :=
    polyTime_tokCons (const _)
      (polyTime_tokCons (polyTime_mkTok 3 hk_nat)
        (polyTime_tokCons (polyTime_mkTok qtag hk1_nat) (const _)))
  have hp5 : ComputableInPolyTime
      (fun x => [((1 : Fin 15), 0, 0, []), (3, k x + 1, 0, []), (1, 0, 0, [])])
      encIn (encList FinFormula.encFinToken) :=
    polyTime_tokCons (const _) (polyTime_tokCons (polyTime_mkTok 3 hk1_nat) (const _))
  exact polyTime_tokApp (polyTime_tokApp (polyTime_tokApp (polyTime_tokApp
    (polyTime_tokApp (polyTime_tokApp (polyTime_tokApp (polyTime_tokApp hp1 hψ1) (const _)) hχ1)
      hp3) hψ2) (const _)) hχ2) hp5

private theorem computableInPolyTime_inducedFormula (mode : QuantMode) {G : γ → Graph}
    (hG : ComputableInPolyTime G encIn encGraph) :
    ComputableInPolyTime (fun x => inducedFormula (G x) mode) encIn encFinFormula := by
  refine FinFormula.computableInPolyTime_of_tokens (l := fun x =>
    let half := evenMoveCount (G x) / 2
    let numD := (G x).distinctVertices.length
    ((List.range (half - 1)).flatMap fun idx =>
      phiStepPrefix mode numD (2 * (half - 1 - (half - 1) + idx))) ++
    (phiStep mode numD (2 * (half - 1)) none).tokens) ?_ (fun x => by
      have h2 := two_le_evenMoveCount (G x)
      exact tokens_phiTail_eq mode _ _ _ (by omega))
  have hD : ComputableInPolyTime (fun x => (G x).distinctVertices.length) encIn encUnary :=
    (length_list _).comp (by fun_prop)
  have hhalf : ComputableInPolyTime (fun x => evenMoveCount (G x) / 2) encIn encUnary :=
    unary_div' (computableInPolyTime_evenMoveCount hG) (const 2)
  have hhm1 : ComputableInPolyTime (fun x => evenMoveCount (G x) / 2 - 1) encIn encUnary :=
    unary_sub.comp (hhalf.prod (const 1))
  have hflat : ComputableInPolyTime
      (fun x => (List.range (evenMoveCount (G x) / 2 - 1)).flatMap fun idx =>
        phiStepPrefix mode (G x).distinctVertices.length
          (2 * (evenMoveCount (G x) / 2 - 1 - (evenMoveCount (G x) / 2 - 1) + idx)))
      encIn (encList FinFormula.encFinToken) := by
    refine flatMapWithInput (range.comp hhm1) ?_
    have hD' : ComputableInPolyTime (fun q : γ × ℕ => (G q.1).distinctVertices.length)
        (encPair encIn encUnary) encUnary := hD.comp (fst _ _)
    have hhm1' : ComputableInPolyTime (fun q : γ × ℕ => evenMoveCount (G q.1) / 2 - 1)
        (encPair encIn encUnary) encUnary := hhm1.comp (fst _ _)
    have hk' : ComputableInPolyTime
        (fun q : γ × ℕ =>
          2 * (evenMoveCount (G q.1) / 2 - 1 - (evenMoveCount (G q.1) / 2 - 1) + q.2))
        (encPair encIn encUnary) encUnary :=
      unary_mul.comp ((const 2).prod
        (unary_add.comp ((unary_sub.comp (hhm1'.prod hhm1')).prod (snd _ _))))
    exact computableInPolyTime_phiStepPrefix mode hD' hk'
  have hlast : ComputableInPolyTime
      (fun x => (phiStep mode (G x).distinctVertices.length
        (2 * (evenMoveCount (G x) / 2 - 1)) none).tokens)
      encIn (encList FinFormula.encFinToken) := by
    have hstep_none : ComputableInPolyTime
        (fun x => phiStep mode (G x).distinctVertices.length
          (2 * (evenMoveCount (G x) / 2 - 1)) none)
        encIn encFinFormula := by
      simp only [phiStep_eq_mkDiamond]
      cases mode <;> simp only [QuantMode.mkDiamond_eq, QuantMode.mkBox_eq] <;> fun_prop
    exact FinFormula.computableInPolyTime_tokens.comp hstep_none
  exact polyTime_tokApp hflat hlast

private theorem computableInPolyTime_reduceUEG (mode : QuantMode) :
    ComputableInPolyTime (reduceUEG mode)
      encUndirectedEdgeGeography encModelCheckingInstance := by
  change ComputableInPolyTime (fun x => reduceUEG mode x) _ _
  simp only [reduceUEG_eq_ite]
  have hG : ComputableInPolyTime (fun x : UndirectedEdgeGeographyInstance => x.graph)
      encUndirectedEdgeGeography encGraph := encUndirectedEdgeGeography_graph_polyTime id'
  have hs : ComputableInPolyTime (fun x : UndirectedEdgeGeographyInstance => x.start)
      encUndirectedEdgeGeography encNat := encUndirectedEdgeGeography_start_polyTime id'
  have hV : ComputableInPolyTime (fun x : UndirectedEdgeGeographyInstance => x.graph.vertices)
      encUndirectedEdgeGeography (encList encNat) := by fun_prop
  have hdV : ComputableInPolyTime
      (fun x : UndirectedEdgeGeographyInstance => x.graph.distinctVertices)
      encUndirectedEdgeGeography (encList encNat) := by fun_prop
  have hmem : ComputableInPolyTime
      (fun x : UndirectedEdgeGeographyInstance => decide (x.start ∈ x.graph.vertices))
      encUndirectedEdgeGeography encBool := by
    have hany : ComputableInPolyTime
        (fun x : UndirectedEdgeGeographyInstance => x.graph.vertices.any (fun v => v == x.start))
        encUndirectedEdgeGeography encBool :=
      anyWithInput hV (ComputableInPolyTime.beq (snd _ _) (hs.comp (fst _ _)))
    refine hany.of_enc_eq fun x => congrArg encBool ?_
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_iff, exists_eq_right]
  have hidx : ComputableInPolyTime
      (fun x : UndirectedEdgeGeographyInstance => x.graph.distinctVertices.idxOf x.start)
      encUndirectedEdgeGeography encNat :=
    unary_to_binary.comp (idxOfWithInput hdV hs)
  have hyes : ComputableInPolyTime
      (fun x : UndirectedEdgeGeographyInstance =>
        (⟨inducedModel x.graph mode, x.graph.distinctVertices.idxOf x.start,
          inducedFormula x.graph mode⟩ : ModelCheckingInstance))
      encUndirectedEdgeGeography encModelCheckingInstance :=
    encModelCheckingInstance_mk_polyTime
      (computableInPolyTime_inducedModel mode hG) hidx
      (computableInPolyTime_inducedFormula mode hG)
  exact hmem.ite' hyes (const (⟨⟨0, [], [], []⟩, 0, .atom 0⟩ : ModelCheckingInstance))

/-- **Corollary `lem:red-gg2cua` (`example.tex:902-904`)**: Undirected Edge Geography is
polynomial-time reducible to model checking for `L_{⊞}`. -/
theorem polyTimeReducible_ueg_boxplus :
    PolyTimeReducible encUndirectedEdgeGeography encModelCheckingInstance
      UndirectedEdgeGeography (ModelChecking {.boxplus}) :=
  ⟨reduceUEG .boxplus, computableInPolyTime_reduceUEG .boxplus,
    fun x => (reduceUEG_mem_iff .boxplus x).symm⟩

/-- **Remark (`example.tex:906-908`)**: Undirected Edge Geography is polynomial-time reducible to
model checking for `L_{□}`. -/
theorem polyTimeReducible_ueg_box :
    PolyTimeReducible encUndirectedEdgeGeography encModelCheckingInstance
      UndirectedEdgeGeography (ModelChecking {.box}) :=
  ⟨reduceUEG .box, computableInPolyTime_reduceUEG .box,
    fun x => (reduceUEG_mem_iff .box x).symm⟩

/-- **Remark (`example.tex:906-908`)**: Undirected Edge Geography is polynomial-time reducible to
model checking for `L_{⊟}`. -/
theorem polyTimeReducible_ueg_boxminus :
    PolyTimeReducible encUndirectedEdgeGeography encModelCheckingInstance
      UndirectedEdgeGeography (ModelChecking {.boxminus}) :=
  ⟨reduceUEG .boxminus, computableInPolyTime_reduceUEG .boxminus,
    fun x => (reduceUEG_mem_iff .boxminus x).symm⟩

/-- **`PSPACE`-hardness of every quantified epistemic skill logic**: any sublanguage `ops`
containing at least one of `⊞`, `⊟`, or `□` has `PSPACE`-hard model checking. -/
theorem modelChecking_pspaceHard_of_quantifier {ops : Finset Op}
    (hq : Op.boxplus ∈ ops ∨ Op.box ∈ ops ∨ Op.boxminus ∈ ops) :
    PSPACEHard encModelCheckingInstance (ModelChecking ops) := by
  have hmono : ∀ (q : Op), q ∈ ops →
      PolyTimeReducible encModelCheckingInstance encModelCheckingInstance
        (ModelChecking {q}) (ModelChecking ops) := by
    intro q hq'
    refine ⟨fun x => if x.formula.tokens.all (fun t => tokenTagInOps {q} t.1) then x
        else ⟨⟨0, [], [], []⟩, 0, .atom 0⟩,
      ?_, fun x => ?_⟩
    · have htag : ComputableInPolyTime (fun t : FinToken => tokenTagInOps {q} t.1)
          FinFormula.encFinToken encBool := by
        have hfin : ComputableInPolyTime (fun tag : Fin 15 => tokenTagInOps {q} tag)
            (encFinEnum (Fin 15)) encBool :=
          ComputableInPolyTime.of_finite (encIn := encFinEnum (Fin 15)) (encOut := encBool) _
        exact hfin.comp (fst _ _)
      have htoks : ComputableInPolyTime
          (fun x : ModelCheckingInstance => x.formula.tokens)
          encModelCheckingInstance (encList FinFormula.encFinToken) :=
        FinFormula.computableInPolyTime_tokens.comp (encModelCheckingInstance_formula_polyTime id')
      have hcond : ComputableInPolyTime
          (fun x : ModelCheckingInstance => x.formula.tokens.all (fun t => tokenTagInOps {q} t.1))
          encModelCheckingInstance encBool :=
        allWithInput htoks (htag.comp (snd _ _))
      exact hcond.ite' id' (const (⟨⟨0, [], [], []⟩, 0, .atom 0⟩ : ModelCheckingInstance))
    · by_cases hall : x.formula.tokens.all (fun t => tokenTagInOps {q} t.1) = true
      · simp only [hall, ↓reduceIte, mem_ModelChecking_iff]
        have hs : x.formula.toFormula.InSublanguage {q} :=
          (inSublanguage_iff_tokens_all {q} x.formula).2 hall
        exact ⟨fun ⟨hw, _, hsat⟩ => ⟨hw, hs.mono (Finset.singleton_subset_iff.2 hq'), hsat⟩,
          fun ⟨hw, _, hsat⟩ => ⟨hw, hs, hsat⟩⟩
      · simp only [hall, Bool.false_eq_true, ↓reduceIte, mem_ModelChecking_iff]
        have hns : ¬ x.formula.toFormula.InSublanguage {q} :=
          fun hs => hall ((inSublanguage_iff_tokens_all {q} x.formula).1 hs)
        refine iff_of_false (fun h => hns h.2.1) ?_
        rintro ⟨_, _, hsat⟩
        simp [FinModel.toModel_val_eq, satisfies_atom] at hsat
  rcases hq with h | h | h
  · exact UndirectedEdgeGeography_pspaceHard.trans (polyTimeReducible_ueg_boxplus.trans (hmono _ h))
  · exact UndirectedEdgeGeography_pspaceHard.trans (polyTimeReducible_ueg_box.trans (hmono _ h))
  · exact UndirectedEdgeGeography_pspaceHard.trans
      (polyTimeReducible_ueg_boxminus.trans (hmono _ h))

end PolyTime

end Papers.arxiv_2410_22763

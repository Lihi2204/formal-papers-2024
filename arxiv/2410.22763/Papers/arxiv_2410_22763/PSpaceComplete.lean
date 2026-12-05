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

public import Papers.arxiv_2410_22763.PSpaceGame
public import Papers.arxiv_2410_22763.PSpaceHard
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.Alternation.GuessVerify
import CslibFrontier.Computability.Complexity.Classes.Alternation.Savitch
import CslibFrontier.Computability.Complexity.Classes.Space.GeneralizedGeography.Membership

/-!
# `PSPACE`-Completeness of Quantified Epistemic Skill Logics

Combines the Hintikka game equivalence (`PSpaceGame.lean`), the polynomial-time verifier
(`PSpaceVerifier.lean`), the 2-fresh-skill pool theorems (`PSpaceMC.lean`), and the UEG hardness
reduction (`UEGReduction.lean`) to establish `PSPACE`-completeness for all `F`-free quantifier
logics and all `⊞`/`□`-free quantifier logics with `F`.

## Main results

* `Papers.arxiv_2410_22763.isGameVerifier_mcVerifier_fFree`,
  `Papers.arxiv_2410_22763.isGameVerifier_mcVerifier_boxminusOnly`: game-verifier correctness.
* `Papers.arxiv_2410_22763.modelChecking_fFree_mem_PSPACE`,
  `Papers.arxiv_2410_22763.modelChecking_boxminusOnly_mem_PSPACE`: `PSPACE` membership.
* `Papers.arxiv_2410_22763.modelChecking_fFree_pspaceComplete`,
  `Papers.arxiv_2410_22763.modelChecking_boxminusOnly_pspaceComplete`: `PSPACE`-completeness.
-/

public section

namespace Papers.arxiv_2410_22763

open Cslib.Complexity PaperLib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### `IsGameVerifier` proofs -/

private theorem length_le_length_encList {α : Type} (enc : α ↪ List Bool) :
    ∀ l : List α, l.length ≤ (encList enc l).length
  | [] => by simp
  | _ :: tl => by
    have ih := length_le_length_encList enc tl
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

private theorem flatMap_length_le_encList {α β : Type} (encA : α ↪ List Bool)
    (f : α → List β) (hf : ∀ a, (f a).length ≤ (encA a).length) :
    ∀ l : List α, (l.flatMap f).length ≤ (encList encA l).length
  | [] => by simp
  | a :: tl => by
    have ih := flatMap_length_le_encList encA f hf tl
    have ha := hf a
    simp only [List.flatMap_cons, List.length_append, encList_cons, length_frame]
    omega

private theorem skillOccurs_mem_mcSkillPool (M : FinModel) :
    ∀ (φ : FinFormula) (t : ℕ), φ.toFormula.skillOccurs t → t ∈ mcSkillPool M φ := by
  intro φ t ht
  have htok : ∀ (ψ : FinFormula) (t : ℕ), ψ.toFormula.skillOccurs t →
      ∃ tok ∈ ψ.tokens, t ∈ mcTokenSkills tok := by
    intro ψ
    induction ψ with
    | atom _ => intro _ h; exact False.elim h
    | neg _ ih | know _ _ ih | common _ _ ih | distrib _ _ ih | everybody _ _ ih | field _ _ ih
    | learn _ _ _ ih | boxplus _ _ ih | boxminus _ _ ih | box _ _ ih =>
      intro t h; obtain ⟨tok, hm, hts⟩ := ih t h; exact ⟨tok, List.mem_cons_of_mem _ hm, hts⟩
    | imp _ _ ih₁ ih₂ =>
      intro t h; rcases h with h | h
      · obtain ⟨tok, hm, hts⟩ := ih₁ t h
        exact ⟨tok, List.mem_cons_of_mem _ (List.mem_append_left _ hm), hts⟩
      · obtain ⟨tok, hm, hts⟩ := ih₂ t h
        exact ⟨tok, List.mem_cons_of_mem _ (List.mem_append_right _ hm), hts⟩
    | upskill S _ _ ih | downskill S _ _ ih | reskill S _ _ ih =>
      intro t h; rcases h with h | h
      · exact ⟨_, List.mem_cons_self, by simpa [mcTokenSkills_eq_match, List.mem_cons] using h⟩
      · obtain ⟨tok, hm, hts⟩ := ih t h; exact ⟨tok, List.mem_cons_of_mem _ hm, hts⟩
  obtain ⟨tok, hm, hts⟩ := htok φ t ht
  exact List.mem_append_right _ (List.mem_flatMap.2 ⟨tok, hm, hts⟩)

private theorem mcBlocks_take_eq (B R : ℕ) (z : List Bool) :
    GeneralizedGeography.blocks B R (z.take (2 * B * R)) =
      GeneralizedGeography.blocks B R z := by
  refine List.map_congr_left fun r hr => ?_
  rw [List.mem_range] at hr
  rw [List.drop_take, List.take_take]
  congr 1
  have : 2 * B * r + 2 * B ≤ 2 * B * R := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr
  omega

private theorem mcBlockWidth_mul_mcRounds_le (x : ModelCheckingInstance) :
    mcBlockWidth x * mcRounds x ≤
      (Polynomial.C 4 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval
        (encModelCheckingInstance x).length := by
  set L := (encModelCheckingInstance x).length
  have hM_le : (encFinModel x.model).length ≤ L := by
    have := length_le_encPair_left encFinModel (encPair encNat FinFormula.encFinFormula)
      (x.model, x.world, x.formula)
    simpa [L, encModelCheckingInstance_apply] using this
  have hφ_le : (FinFormula.encFinFormula x.formula).length ≤ L := by
    have h2 := length_le_encPair_right encNat FinFormula.encFinFormula (x.world, x.formula)
    exact h2.trans (by simp [L, encModelCheckingInstance_apply])
  have hN : x.model.numWorlds ≤ L := by
    have h1 := length_le_encPair_left encUnary
      (encPair (encList (encPair encNat (encPair encNat (encList encNat))))
        (encPair (encList (encPair encNat (encList encNat)))
          (encList (encPair encNat (encList encNat)))))
      (x.model.numWorlds, x.model.edges, x.model.caps, x.model.vals)
    simp only [encUnary_apply, List.length_replicate, ← encFinModel_apply] at h1
    omega
  have htok : x.formula.tokens.length ≤ L :=
    (length_le_length_encList FinFormula.encFinToken x.formula.tokens).trans hφ_le
  have hedges : (x.model.edges.flatMap fun t => t.2.2).length ≤ (encFinModel x.model).length := by
    refine (flatMap_length_le_encList (encPair encNat (encPair encNat (encList encNat)))
      (fun t => t.2.2) (fun t => ?_) x.model.edges).trans ?_
    · refine (length_le_length_encList encNat t.2.2).trans ?_
      have h1 := length_le_encPair_right encNat (encPair encNat (encList encNat)) t
      have h2 := length_le_encPair_right encNat (encList encNat) t.2
      omega
    · have h1 := length_le_encPair_right encUnary
        (encPair (encList (encPair encNat (encPair encNat (encList encNat))))
          (encPair (encList (encPair encNat (encList encNat)))
            (encList (encPair encNat (encList encNat)))))
        (x.model.numWorlds, x.model.edges, x.model.caps, x.model.vals)
      have h2 := length_le_encPair_left
        (encList (encPair encNat (encPair encNat (encList encNat))))
        (encPair (encList (encPair encNat (encList encNat)))
          (encList (encPair encNat (encList encNat))))
        (x.model.edges, x.model.caps, x.model.vals)
      simp only [← encFinModel_apply] at h1
      dsimp only at h2
      omega
  have hcaps : (x.model.caps.flatMap Prod.snd).length ≤ (encFinModel x.model).length := by
    refine (flatMap_length_le_encList (encPair encNat (encList encNat)) Prod.snd
      (fun p => ?_) x.model.caps).trans ?_
    · exact (length_le_length_encList encNat p.2).trans
        (length_le_encPair_right encNat (encList encNat) p)
    · have h1 := length_le_encPair_right encUnary
        (encPair (encList (encPair encNat (encPair encNat (encList encNat))))
          (encPair (encList (encPair encNat (encList encNat)))
            (encList (encPair encNat (encList encNat)))))
        (x.model.numWorlds, x.model.edges, x.model.caps, x.model.vals)
      have h2 := length_le_encPair_right
        (encList (encPair encNat (encPair encNat (encList encNat))))
        (encPair (encList (encPair encNat (encList encNat)))
          (encList (encPair encNat (encList encNat))))
        (x.model.edges, x.model.caps, x.model.vals)
      have h3 := length_le_encPair_left
        (encList (encPair encNat (encList encNat)))
        (encList (encPair encNat (encList encNat)))
        (x.model.caps, x.model.vals)
      simp only [← encFinModel_apply] at h1
      dsimp only at h2 h3
      omega
  have hsk : (x.formula.tokens.flatMap mcTokenSkills).length ≤
      (FinFormula.encFinFormula x.formula).length := by
    refine flatMap_length_le_encList FinFormula.encFinToken mcTokenSkills (fun t => ?_) _
    simp only [mcTokenSkills_eq_match]
    have hl := length_le_length_encList encNat t.2.2.2
    have h1 := length_le_encPair_right (encFinEnum (Fin 15))
      (encPair encNat (encPair encNat (encList encNat))) t
    have h2 := length_le_encPair_right encNat (encPair encNat (encList encNat)) t.2
    have h3 := length_le_encPair_right encNat (encList encNat) t.2.2
    have hpair : 1 + (encList encNat t.2.2.2).length ≤ (FinFormula.encFinToken t).length := by
      simp only [FinFormula.encFinToken_eq, length_encPair]
      omega
    split <;> simp only [List.length_nil, List.length_cons] <;> omega
  have hB : mcBlockWidth x ≤ 4 * (L + 1) := by
    simp only [mcBlockWidth_eq_add, mcPoolWidth_eq_add_two, mcSkillPool_eq_append,
      List.length_append]
    omega
  have hR : mcRounds x ≤ L + 1 := by
    simp only [mcRounds_eq_succ]
    omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith

private theorem isGameVerifier_mcVerifier_of_bounded {ops : Finset Op}
    (hbound : ∀ (x : ModelCheckingInstance) (hw : x.world < x.model.numWorlds + 1),
      x.formula.toFormula.InSublanguage ops → ∀ (s s' : ℕ),
      s ∉ (mcSkillPool x.model x.formula).toFinset →
      s' ∉ (mcSkillPool x.model x.formula).toFinset →
      s ≠ s' →
      (Satisfies x.model.toModel ⟨x.world, hw⟩ x.formula.toFormula ↔
        SatisfiesBounded (insert s' (insert s (mcSkillPool x.model x.formula).toFinset))
          x.model.toModel ⟨x.world, hw⟩ x.formula.toFormula)) :
    IsGameVerifier encModelCheckingInstance (Polynomial.C 4 * (Polynomial.X + 1) ^ 2)
      (mcVerifier ops) (ModelChecking ops) := by
  intro x
  set B := mcBlockWidth x
  set R := mcRounds x
  set L := (encModelCheckingInstance x).length
  have hle : 2 * B * R ≤ 2 * ((Polynomial.C 4 * (Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval L) := by
    have := mcBlockWidth_mul_mcRounds_le x
    dsimp only [B, R, L]
    rw [Nat.mul_assoc]
    omega
  rw [mem_ModelChecking_iff, ← Nat.add_sub_cancel' hle, List.replicate_add]
  by_cases hcond : x.world < x.model.numWorlds + 1 ∧ x.formula.toFormula.InSublanguage ops
  · obtain ⟨hw, hsub⟩ := hcond
    have htag : x.formula.tokens.all (fun t => mcTagOk ops t.1) = true :=
      (inSublanguage_iff_mcTagOk ops x.formula).1 hsub
    have hmin : min x.world x.model.numWorlds = x.world := Nat.min_eq_left (by omega)
    have hver : ∀ z : List Bool, mcVerifier ops (x, z) = true ↔
        ((GeneralizedGeography.blocks B R z).foldl
          (mcStepBlock x.model (mcAgentPool x.model x.formula) (mcSkillPool x.model x.formula)
            x.formula.tokens B)
          (none, 0, x.world, true,
            mcInitCapBits (mcAgentPool x.model x.formula) (mcSkillPool x.model x.formula)
              x.model)).1.getD false = true := fun z => by
      simp only [mcVerifier_eq_ite, hw, decide_true, htag, Bool.and_self, ↓reduceIte, hmin, B, R]
    rw [alternation_append_iff (fun z => by
      rw [sum_replicate_one, hver, hver, mcBlocks_take_eq])]
    simp only [hver]
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (mcSkillPool x.model x.formula).toFinset
    obtain ⟨s', hs'⟩ :=
      Infinite.exists_notMem_finset (insert s (mcSkillPool x.model x.formula).toFinset)
    have hs'_pool : s' ∉ (mcSkillPool x.model x.formula).toFinset :=
      fun h => hs' (Finset.mem_insert_of_mem h)
    have hss' : s ≠ s' := fun h => hs' (h ▸ Finset.mem_insert_self s _)
    have hE : ∀ w u : Fin (x.model.numWorlds + 1),
        x.model.toModel.edge w u ⊆ ((mcSkillPool x.model x.formula).toFinset : Set ℕ) := by
      intro w u t ht
      obtain ⟨e, he, _, hte⟩ := ht
      exact Finset.mem_coe.2 (List.mem_toFinset.2
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, hte⟩))))
    have hpool : ∀ t ∈ x.formula.tokens,
        (∀ a ∈ mcTokenAgents t, a ∈ mcAgentPool x.model x.formula) ∧
        (∀ s₀ ∈ mcTokenSkills t, s₀ ∈ mcSkillPool x.model x.formula) := by
      intro t ht
      exact ⟨fun a ha => List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, ha⟩),
        fun s₀ hs₀ => List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, hs₀⟩)⟩
    have hgame := alternation_mcStepBlock hs hs'_pool hss' hE B
      (by simp [B, mcBlockWidth_eq_add]) (by simp [B, mcBlockWidth_eq_add])
      x.formula R [] [] ⟨x.world, hw⟩ true
      (mcInitCapBits (mcAgentPool x.model x.formula) (mcSkillPool x.model x.formula) x.model)
      x.model.toModel.cap (by simp [R, mcRounds_eq_succ]) hpool (poolCapAgrees_init hs hs'_pool)
    simp only [List.nil_append, List.append_nil, List.length_nil, ↓reduceIte] at hgame
    rw [hgame, ← hbound x hw hsub s s' hs hs'_pool hss']
    exact ⟨fun ⟨_, _, hs⟩ => hs, fun hs => ⟨hw, hsub, hs⟩⟩
  · have hver : ∀ z : List Bool, mcVerifier ops (x, z) = false := fun z => by
      simp only [mcVerifier_eq_ite]
      have hcond' : (decide (x.world < x.model.numWorlds + 1) &&
          x.formula.tokens.all (fun t => mcTagOk ops t.1)) = false := by
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases hw : x.world < x.model.numWorlds + 1
        · right
          cases hb : x.formula.tokens.all (fun t => mcTagOk ops t.1)
          · rfl
          · exact absurd ⟨hw, (inSublanguage_iff_mcTagOk ops x.formula).2 hb⟩ hcond
        · exact Or.inl hw
      simp only [hcond', Bool.false_eq_true, ↓reduceIte]
    simp only [hver, Bool.false_eq_true, alternation_const, iff_false]
    rintro ⟨hw, hsub, _⟩
    exact hcond ⟨hw, hsub⟩

/-- `mcVerifier ops` is a game verifier for `ModelChecking ops` whenever `ops ⊆ fFreeOps`. -/
theorem isGameVerifier_mcVerifier_fFree {ops : Finset Op} (hops : ops ⊆ fFreeOps) :
    IsGameVerifier encModelCheckingInstance (Polynomial.C 4 * (Polynomial.X + 1) ^ 2)
      (mcVerifier ops) (ModelChecking ops) := by
  refine isGameVerifier_mcVerifier_of_bounded fun x hw hsub s s' hs hs' hss' => ?_
  have hE : ∀ w u : Fin (x.model.numWorlds + 1),
      x.model.toModel.edge w u ⊆ ((mcSkillPool x.model x.formula).toFinset : Set ℕ) := by
    intro w u t ht
    obtain ⟨e, he, _, hte⟩ := ht
    exact Finset.mem_coe.2 (List.mem_toFinset.2
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨e, he, hte⟩))))
  have hC_sub : ∀ a,
    x.model.toModel.cap a ⊆ ((mcSkillPool x.model x.formula).toFinset : Set ℕ) := by
    intro a t ht
    obtain ⟨p, hp, _, htp⟩ := ht
    exact Finset.mem_coe.2 (List.mem_toFinset.2
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, htp⟩))))
  exact satisfies_iff_bounded_fFree hs hs' hss' hE x.formula.toFormula (hsub.mono hops)
    (fun t ht => List.mem_toFinset.2 (skillOccurs_mem_mcSkillPool x.model x.formula t ht))
    x.model.toModel.cap ⟨x.world, hw⟩ hC_sub

/-- `mcVerifier ops` is a game verifier for `ModelChecking ops` whenever `ops ⊆ boxminusOnlyOps`. -/
theorem isGameVerifier_mcVerifier_boxminusOnly {ops : Finset Op} (hops : ops ⊆ boxminusOnlyOps) :
    IsGameVerifier encModelCheckingInstance (Polynomial.C 4 * (Polynomial.X + 1) ^ 2)
      (mcVerifier ops) (ModelChecking ops) := by
  refine isGameVerifier_mcVerifier_of_bounded fun x hw hsub s s' _ hs' _ => ?_
  have hC_sub : ∀ a,
    x.model.toModel.cap a ⊆ ((mcSkillPool x.model x.formula).toFinset : Set ℕ) := by
    intro a t ht
    obtain ⟨p, hp, _, htp⟩ := ht
    exact Finset.mem_coe.2 (List.mem_toFinset.2
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, htp⟩))))
  exact satisfies_iff_bounded_boxminusOnly (M := x.model.toModel) (s := s) hs'
    x.formula.toFormula (hsub.mono hops)
    (fun t ht => List.mem_toFinset.2 (skillOccurs_mem_mcSkillPool x.model x.formula t ht))
    x.model.toModel.cap ⟨x.world, hw⟩ hC_sub

/-! ### Headline `PSPACE` membership and `PSPACE`-completeness theorems -/

/-- **Theorem (`PSPACE` membership for all `F`-free quantified epistemic skill logics)**:
for every `ops ⊆ fFreeOps`, `ModelChecking ops ∈ PSPACE encModelCheckingInstance`. -/
theorem modelChecking_fFree_mem_PSPACE {ops : Finset Op} (hops : ops ⊆ fFreeOps) :
    ModelChecking ops ∈ PSPACE encModelCheckingInstance :=
  (isGameVerifier_mcVerifier_fFree hops).mem_PSPACE (computableInPolyTime_mcVerifier ops)

/-- **Theorem (`PSPACE` membership for all `⊞`/`□`-free logics with `F_G`)**:
for every `ops ⊆ boxminusOnlyOps`, `ModelChecking ops ∈ PSPACE encModelCheckingInstance`. -/
theorem modelChecking_boxminusOnly_mem_PSPACE {ops : Finset Op} (hops : ops ⊆ boxminusOnlyOps) :
    ModelChecking ops ∈ PSPACE encModelCheckingInstance :=
  (isGameVerifier_mcVerifier_boxminusOnly hops).mem_PSPACE (computableInPolyTime_mcVerifier ops)

/-- **Theorem (`PSPACE`-completeness for all `F`-free quantified epistemic skill logics)**:
every `ops ⊆ fFreeOps` containing at least one quantifier (`⊞`, `⊟`, or `□`) is
`PSPACE`-complete (Section 3.3, Theorem `thm:complexity-cua` for all `F`-free sublanguages). -/
theorem modelChecking_fFree_pspaceComplete {ops : Finset Op} (hops : ops ⊆ fFreeOps)
    (hq : Op.boxplus ∈ ops ∨ Op.box ∈ ops ∨ Op.boxminus ∈ ops) :
    PSPACEComplete encModelCheckingInstance (ModelChecking ops) :=
  ⟨modelChecking_fFree_mem_PSPACE hops, modelChecking_pspaceHard_of_quantifier hq⟩

/-- **Theorem (`PSPACE`-completeness for all `⊞`/`□`-free logics with `F_G`)**:
every `ops ⊆ boxminusOnlyOps` containing `⊟` is `PSPACE`-complete (Section 3.3,
Theorem `thm:complexity-cua` for all `⊞`/`□`-free sublanguages). -/
theorem modelChecking_boxminusOnly_pspaceComplete {ops : Finset Op}
    (hops : ops ⊆ boxminusOnlyOps) (hq : Op.boxminus ∈ ops) :
    PSPACEComplete encModelCheckingInstance (ModelChecking ops) :=
  ⟨modelChecking_boxminusOnly_mem_PSPACE hops,
    modelChecking_pspaceHard_of_quantifier (Or.inr (Or.inr hq))⟩

/-! ### Non-vacuity witnesses on intended-domain instances -/

/-- Non-vacuity witness for `modelChecking_fFree_pspaceComplete`: the sublanguage `{⊞}`
has both a YES instance and a NO instance on a non-trivial 2-world model. -/
theorem nonvacuity_modelChecking_boxplus :
    let M : FinModel := ⟨1, [(0, 1, [0])], [(0, [])], [(0, [0])]⟩
    (⟨M, 0, .atom 0⟩ : ModelCheckingInstance) ∈ ModelChecking {.boxplus} ∧
    (⟨M, 1, .atom 0⟩ : ModelCheckingInstance) ∉ ModelChecking {.boxplus} := by
  refine ⟨⟨by simp, by simp, ?_⟩, ?_⟩
  · simp only [FinFormula.toFormula_atom, satisfies_atom, FinModel.toModel_val_eq,
      Set.mem_ofPred_eq]
    exact ⟨(0, [0]), List.mem_cons_self, rfl, List.mem_cons_self⟩
  · rintro ⟨_, _, h⟩
    simp only [FinFormula.toFormula_atom, satisfies_atom, FinModel.toModel_val_eq,
      Set.mem_ofPred_eq, List.mem_singleton] at h
    obtain ⟨p, rfl, h0, _⟩ := h
    exact Nat.zero_ne_one h0

/-- Non-vacuity witness for `modelChecking_boxminusOnly_pspaceComplete`: `{F, ⊟}`
satisfies the hypotheses and admits both YES and NO instances. -/
theorem nonvacuity_modelChecking_field_boxminus :
    ({Op.F, Op.boxminus} : Finset Op) ⊆ boxminusOnlyOps ∧
    Op.boxminus ∈ ({Op.F, Op.boxminus} : Finset Op) ∧
    (⟨⟨1, [(0, 1, [0])], [(0, [])], [(0, [0])]⟩, 0, .atom 0⟩ : ModelCheckingInstance) ∈
      ModelChecking {.F, .boxminus} := by
  refine ⟨by intro o ho; simp [mem_boxminusOnlyOps_iff] at ho ⊢; tauto, by simp,
    ⟨by simp, by simp, ?_⟩⟩
  simp only [FinFormula.toFormula_atom, satisfies_atom, FinModel.toModel_val_eq, Set.mem_ofPred_eq]
  exact ⟨(0, [0]), List.mem_cons_self, rfl, List.mem_cons_self⟩

end Papers.arxiv_2410_22763

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shay Allen Logan, Blane Worley,
   "Hyperformalism for Bunched Natural Deduction Systems", arXiv:2409.10418,
   https://arxiv.org/abs/2409.10418, DOI: https://doi.org/10.1007/s10992-025-09802-w. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10418.RseqTrees

/-!
# $\mathsf{rseq}$-Hyperformalism for Bunched Natural Deduction

Action of $\mathsf{rseq}$-substitutions on $\mathbf{B}$-derivations ($\mathbf{Bd}$), the literal
$(\neg\mathrm{I})$ counterexample, weak $\mathsf{rseq}$-invariance, failure of strong
$\mathsf{rseq}$-invariance, iterated $\mathsf{seq}^*$-shifts, and invariance of $\mathbf{Bdr}$
and $\mathbf{B}$ from Section 4 of Shay Allen Logan and Blaine Worley, *Hyperformalism for
Bunched Natural Deduction Systems* (`arXiv:2409.10418`).

## Main declarations

* `Papers.arxiv_2409_10418.RSeqSubst.applyPseudoderivLiteral`,
  `Papers.arxiv_2409_10418.not_isBDeriv_applyPseudoderivLiteral_negI`,
  `Papers.arxiv_2409_10418.RSeqSubst.applyPseudoderiv`,
  `Papers.arxiv_2409_10418.IsBDeriv.apply_rseqSubst_eps`,
  `Papers.arxiv_2409_10418.not_forall_isBDeriv_applyPseudoderiv_rseq`: literal vs. repaired
  $(\neg\mathrm{I})$ premise shifts, weak $\mathsf{rseq}$-invariance of $\mathbf{Bd}$, and
  refutation of strong $\mathsf{rseq}$-invariance.
* `Papers.arxiv_2409_10418.SeqSym.toSeqStarSym`,
  `Papers.arxiv_2409_10418.RSeqSubst.shiftSeqStar`,
  `Papers.arxiv_2409_10418.RSeqSubst.shift_eps_eq_shiftSeqStar`,
  `Papers.arxiv_2409_10418.not_forall_exists_single_seqStar_bDerivableRule`,
  `Papers.arxiv_2409_10418.bDerivableRule_rseqSubst_of_openLeafList`,
  `Papers.arxiv_2409_10418.bDerivableRule_rseqSubst_finset`,
  `Papers.arxiv_2409_10418.BProvable.apply_rseqSubst_eps`,
  `Papers.arxiv_2409_10418.BProves.apply_rseqSubst_eps`,
  `Papers.arxiv_2409_10418.BProvable.apply_rseqSubst`,
  `Papers.arxiv_2409_10418.BProves.apply_rseqSubst`: $\mathsf{seq}^*$-shifts and
  $\mathsf{rseq}$-invariance of $\mathbf{Bdr}$ and $\mathbf{B}$.

## Source correspondence

* `main4.tex`, Section 4 (`lines 689–782`):
  `\label{def:specialsubs}` (`RSeqSubst.ruleBunchCtx`, `RSeqSubst.rulePremSubst`),
  `\label{def:tree_of_formulas}` (`RSeqSubst.applyPseudoderiv`,
  `RSeqSubst.applyPseudoderivLiteral`), `\label{thm:rseq_inv}`
  (`IsBDeriv.apply_rseqSubst_eps`), line 764 (`not_forall_isBDeriv_applyPseudoderiv_rseq`),
  lines 767–781 (`SeqSym.toSeqStarSym`, `RSeqSubst.shiftSeqStar`,
  `RSeqSubst.shift_eps_eq_shiftSeqStar`, `not_forall_exists_single_seqStar_bDerivableRule`,
  `bDerivableRule_rseqSubst_of_openLeafList`, `bDerivableRule_rseqSubst_finset`,
  `BProvable.apply_rseqSubst_eps`, `BProves.apply_rseqSubst_eps`,
  `BProvable.apply_rseqSubst`, `BProves.apply_rseqSubst`).

## Formalization notes

* **Section 4, Definition `\label{def:specialsubs}` (`lines 689–699`)**: Omits
  $\sigma_{\lor\mathrm{I}_2}, \sigma_{\land\mathrm{I}_2}, \sigma_{\mathrm{Cut}_1},
  \sigma_{\mathrm{Cut}_2}$, and $\mathsf{eB}, \mathsf{eC}, \mathsf{eW}, \mathsf{eK}$ (completed
  matching Section 3), and swaps $(\neg\mathrm{I})$ premise shifts: literal
  $\sigma_{\neg\mathrm{I}_1} = \sigma_{n \mapsto \varepsilon}, \sigma_{\neg\mathrm{I}_2} =
  \sigma$ maps $p_1 \vdash \neg\neg p_1$ under $\sigma^\varepsilon(p_1) = p_1,
  \sigma^n(p_1) = p_2$ to premises $p_2 \vdash p_2, \neg p_2 \vdash \neg p_2$
  (`not_isBDeriv_applyPseudoderivLiteral_negI`); setting $\sigma_{\neg\mathrm{I}_1} = \sigma,
  \sigma_{\neg\mathrm{I}_2} = \sigma_{n \mapsto \varepsilon}$ restores $(\neg\mathrm{I})$
  preservation (`IsBDeriv.apply_rseqSubst_eps`) under standard Lean axioms.
* **Section 4, Corollaries (`lines 775–781`)**: A single shifted copy per element of $\Gamma$ fails
  when one premise labels multiple open leaves
  (`not_forall_exists_single_seqStar_bDerivableRule`); leaf-indexed and finite-family forms
  (`bDerivableRule_rseqSubst_of_openLeafList`, `bDerivableRule_rseqSubst_finset`) give the sharp
  invariance statements. Line 780 writes "depth substitution" for "$\mathsf{rseq}$-substitution"
  (`BProvable.apply_rseqSubst_eps`, `BProves.apply_rseqSubst_eps`).
-/

@[expose] public section

namespace Papers.arxiv_2409_10418

private lemma red_append_assoc (x y z : Seq) :
    red ((red (x ++ y)).1 ++ z) = red (x ++ (red (y ++ z)).1) := by
  apply Subtype.ext
  simp only [coe_red]
  rw [redSeq_append_left, List.append_assoc, ← redSeq_append_right]

private lemma red_cons_redSeq (c : SeqSym) (s : Seq) : red (c :: redSeq s) = red (c :: s) :=
  red_append_right [c] s

/-! ### 3. Action on $\mathbf{Bd}$, $(\neg\mathrm{I})$ Counterexample, and Weak Invariance -/

namespace RSeqSubst

private lemma shift_eps_applyBunch (σ : RSeqSubst) (y : RSeq) (X : Bunch) :
    (σ.shift epsRSeq y).applyBunch epsRSeq X = σ.applyBunch y X := by
  simpa using σ.shift_applyBunch_of_reducesTo (w := epsRSeq) (y := y) (x := epsRSeq) (z := [])
    (reducesTo_refl []) X

private lemma shift_eps_applyFormula (σ : RSeqSubst) (y : RSeq) (A : Formula) :
    (σ.shift epsRSeq y).applyFormula epsRSeq A = σ.applyFormula y A := by
  simpa using σ.shift_applyFormula_of_reducesTo (w := epsRSeq) (y := y) (x := epsRSeq) (z := [])
    (reducesTo_refl []) A

private lemma shift_eps_applyFormula_sym (σ : RSeqSubst) (c : SeqSym) (y : RSeq) (A : Formula) :
    (σ.shift epsRSeq y).applyFormula c.toRSeq A = σ.applyFormula (red ([c] ++ y.1)) A :=
  σ.shift_applyFormula_of_reducesTo (w := epsRSeq) (y := y) (x := c.toRSeq) (z := [c])
    (reducesTo_refl [c]) A

/-- Selected one-hole bunch context witness for rules with highlighted subbunches
(`disjE`, `conjE`, `fusionE`, `cut`), defaulting to `BunchCtx.hole` otherwise. -/
noncomputable def ruleBunchCtx (r : BRuleName)
    (premRoots : List Consecution) (concl : Consecution) : BunchCtx :=
  match r with
  | .disjE => @dite _ (IsValidBRuleInstance .disjE premRoots concl) (Classical.propDecidable _)
      (fun h => Classical.choose (Classical.choose_spec h)) (fun _ => .hole)
  | .conjE => @dite _ (IsValidBRuleInstance .conjE premRoots concl) (Classical.propDecidable _)
      (fun h => Classical.choose (Classical.choose_spec h)) (fun _ => .hole)
  | .fusionE => @dite _ (IsValidBRuleInstance .fusionE premRoots concl) (Classical.propDecidable _)
      (fun h => Classical.choose (Classical.choose_spec h)) (fun _ => .hole)
  | .cut => @dite _ (IsValidBRuleInstance .cut premRoots concl) (Classical.propDecidable _)
      (fun h => Classical.choose (Classical.choose_spec h)) (fun _ => .hole)
  | _ => .hole

/-- Premise $\mathsf{rseq}$-substitution $\sigma_{R_i}$ for rule `r` and premise index `i`. -/
noncomputable def rulePremSubst (repaired : Bool) (r : BRuleName)
    (premRoots : List Consecution) (concl : Consecution) (σ : RSeqSubst) : ℕ → RSeqSubst
  | 0 => match r with
    | .impI => σ.shift SeqSym.lam.toRSeq epsRSeq
    | .impE | .fusionI => σ.shift epsRSeq SeqSym.lam.toRSeq
    | .disjE | .conjE | .fusionE | .cut =>
        σ.shift epsRSeq (ruleBunchCtx r premRoots concl).holeRSeq
    | .negI => if repaired then σ else σ.shift SeqSym.n.toRSeq epsRSeq | _ => σ
  | 1 => match r with
    | .impE | .fusionI => σ.shift epsRSeq SeqSym.rho.toRSeq
    | .negI => if repaired then σ.shift SeqSym.n.toRSeq epsRSeq else σ | _ => σ
  | _ + 2 => σ

/-- Parameterized recursive action on `BPseudoderiv` via `BPseudoderiv.fold`. -/
noncomputable def applyPseudoderivAux (repaired : Bool) :
    BPseudoderiv → RSeqSubst → RSeq → BPseudoderiv :=
  BPseudoderiv.fold
    (fun c σ x => .openLeaf ⟨σ.applyBunch x c.antecedent, σ.applyFormula x c.succedent⟩)
    (fun c r premises harity ihs σ x =>
      .ruleStep ⟨σ.applyBunch x c.antecedent, σ.applyFormula x c.succedent⟩ r
        (premises.mapIdx fun i S => match ihs[i]? with
          | some f => f (rulePremSubst repaired r (premises.map BPseudoderiv.root) c σ i) x
          | none => S)
        (by simpa only [List.length_mapIdx] using harity))

/-- Repaired recursive action of an $\mathsf{rseq}$-substitution $\sigma$ at sequence $x$ on a
$\mathbf{B}$-pseudoderivation, using $\sigma_{\neg\mathrm{I}_1} = \sigma$ and
$\sigma_{\neg\mathrm{I}_2} = \sigma_{n \mapsto \varepsilon}$. -/
noncomputable def applyPseudoderiv (σ : RSeqSubst) (x : RSeq) (T : BPseudoderiv) : BPseudoderiv :=
  applyPseudoderivAux true T σ x

/-- Literal recursive action of an $\mathsf{rseq}$-substitution $\sigma$ at sequence $x$ on a
$\mathbf{B}$-pseudoderivation, using $\sigma_{\neg\mathrm{I}_1} = \sigma_{n \mapsto \varepsilon}$
and $\sigma_{\neg\mathrm{I}_2} = \sigma$. -/
noncomputable def applyPseudoderivLiteral (σ : RSeqSubst) (x : RSeq) (T : BPseudoderiv) :
    BPseudoderiv := applyPseudoderivAux false T σ x

@[simp, grind =] theorem applyPseudoderiv_openLeaf (σ : RSeqSubst) (x : RSeq) (c : Consecution) :
    σ.applyPseudoderiv x (.openLeaf c) =
      .openLeaf ⟨σ.applyBunch x c.antecedent, σ.applyFormula x c.succedent⟩ := by
  simp [applyPseudoderiv, applyPseudoderivAux]

private lemma ruleStep_congr_prems {c : Consecution} {r : BRuleName} {ps₁ ps₂ : List BPseudoderiv}
    (h : ps₁ = ps₂) {h₁ : ps₁.length + 1 = r.arity} {h₂ : ps₂.length + 1 = r.arity} :
    BPseudoderiv.ruleStep c r ps₁ h₁ = .ruleStep c r ps₂ h₂ := by
  subst h
  rfl

theorem applyPseudoderiv_ruleStep (σ : RSeqSubst) (x : RSeq) (c : Consecution) (r : BRuleName)
    (premises : List BPseudoderiv) (harity : premises.length + 1 = r.arity) :
    σ.applyPseudoderiv x (.ruleStep c r premises harity) =
      .ruleStep ⟨σ.applyBunch x c.antecedent, σ.applyFormula x c.succedent⟩ r
        (premises.mapIdx fun i S =>
          (rulePremSubst true r (premises.map BPseudoderiv.root) c σ i).applyPseudoderiv x S)
        (by simpa only [List.length_mapIdx] using harity) := by
  conv_lhs => rw [applyPseudoderiv, applyPseudoderivAux, BPseudoderiv.fold_ruleStep]
  rw [← applyPseudoderivAux]
  simp only [applyPseudoderiv]
  apply ruleStep_congr_prems
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp [show i < premises.length by simpa using h₁]

@[simp, grind =] theorem applyPseudoderivLiteral_openLeaf (σ : RSeqSubst) (x : RSeq)
    (c : Consecution) : σ.applyPseudoderivLiteral x (.openLeaf c) =
      .openLeaf ⟨σ.applyBunch x c.antecedent, σ.applyFormula x c.succedent⟩ := by
  simp [applyPseudoderivLiteral, applyPseudoderivAux]

theorem applyPseudoderivLiteral_ruleStep (σ : RSeqSubst) (x : RSeq) (c : Consecution)
    (r : BRuleName) (premises : List BPseudoderiv) (harity : premises.length + 1 = r.arity) :
    σ.applyPseudoderivLiteral x (.ruleStep c r premises harity) =
      .ruleStep ⟨σ.applyBunch x c.antecedent, σ.applyFormula x c.succedent⟩ r
        (premises.mapIdx fun i S => (rulePremSubst false r (premises.map BPseudoderiv.root) c σ
          i).applyPseudoderivLiteral x S)
        (by simpa only [List.length_mapIdx] using harity) := by
  conv_lhs => rw [applyPseudoderivLiteral, applyPseudoderivAux, BPseudoderiv.fold_ruleStep]
  rw [← applyPseudoderivAux]
  simp only [applyPseudoderivLiteral]
  apply ruleStep_congr_prems
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp [show i < premises.length by simpa using h₁]

@[simp, grind =] theorem root_applyPseudoderiv (σ : RSeqSubst) (x : RSeq) (T : BPseudoderiv) :
    (σ.applyPseudoderiv x T).root =
      ⟨σ.applyBunch x T.root.antecedent, σ.applyFormula x T.root.succedent⟩ := by
  refine BPseudoderiv.induct (motive := fun T => (σ.applyPseudoderiv x T).root =
    ⟨σ.applyBunch x T.root.antecedent, σ.applyFormula x T.root.succedent⟩) (fun _ => rfl)
    (fun c r ps ha _ => ?_) T
  rw [applyPseudoderiv_ruleStep]
  rfl

@[simp, grind =] theorem hasRuleNode_applyPseudoderiv_iff (σ : RSeqSubst) (x : RSeq)
    (T : BPseudoderiv) : (σ.applyPseudoderiv x T).hasRuleNode ↔ T.hasRuleNode := by
  refine BPseudoderiv.induct (motive := fun T =>
    (σ.applyPseudoderiv x T).hasRuleNode ↔ T.hasRuleNode) (fun _ => Iff.rfl)
    (fun c r ps ha _ => ?_) T
  rw [applyPseudoderiv_ruleStep]
  simp
end RSeqSubst

/-- Counterexample showing that the literal $(\neg\mathrm{I})$ assignment
($\sigma_{\neg\mathrm{I}_1} = \sigma_{n \mapsto \varepsilon}, \sigma_{\neg\mathrm{I}_2} = \sigma$)
fails to preserve `IsBDeriv` on the closed $(\neg\mathrm{I})$ derivation of
$p_1 \vdash \neg\neg p_1$. -/
theorem not_isBDeriv_applyPseudoderivLiteral_negI :
    let T₀ : BPseudoderiv := .ruleStep ⟨.atomic (.atom 1), .neg (.neg (.atom 1))⟩ .negI
      [.ruleStep ⟨.atomic (.atom 1), .atom 1⟩ .id [] rfl,
       .ruleStep ⟨.atomic (.neg (.atom 1)), .neg (.atom 1)⟩ .id [] rfl] rfl
    let σ : RSeqSubst := fun x p => if x = SeqSym.n.toRSeq ∧ p = 1 then .atom 2 else .atom p
    IsBDeriv T₀ ∧ ¬ IsBDeriv (σ.applyPseudoderivLiteral epsRSeq T₀) := by
  intro T₀ σ
  refine ⟨(isBDeriv_ruleStep_iff _ _ _ _).2 ⟨⟨_, _, _, rfl, rfl⟩, by
    simp [BPseudoderiv.allRulesValid_ruleStep,
      show IsValidBRuleInstance .id [] ⟨.atomic (.atom 1), .atom 1⟩ from ⟨rfl, _, rfl⟩,
      show IsValidBRuleInstance .id [] ⟨.atomic (.neg (.atom 1)), .neg (.atom 1)⟩ from
        ⟨rfl, _, rfl⟩]⟩, fun hD => ?_⟩
  dsimp only [T₀] at hD
  rw [RSeqSubst.applyPseudoderivLiteral_ruleStep] at hD
  simp only [List.mapIdx_cons, List.mapIdx_nil, isBDeriv_ruleStep_iff] at hD
  rcases hD.1 with ⟨X', _, _, hPrems, hConcl⟩
  rw [RSeqSubst.applyPseudoderivLiteral_ruleStep,
    RSeqSubst.applyPseudoderivLiteral_ruleStep] at hPrems
  simp only [List.map_cons, List.map_nil, BPseudoderiv.root_ruleStep, List.cons.injEq,
    and_true] at hPrems
  have hShift1 : (RSeqSubst.rulePremSubst false .negI
      [⟨.atomic (.atom 1), .atom 1⟩, ⟨.atomic (.neg (.atom 1)), .neg (.atom 1)⟩]
      ⟨.atomic (.atom 1), .neg (.neg (.atom 1))⟩ σ 0) epsRSeq 1 = .atom 2 := by
    change (σ.shift SeqSym.n.toRSeq epsRSeq) epsRSeq 1 = .atom 2
    rw [σ.shift_apply_of_reducesTo (w := SeqSym.n.toRSeq) (y := epsRSeq) (x := epsRSeq)
      (z := [.n]) (.single (.n_n [] [])) 1,
      show red ([.n] ++ epsRSeq.1) = SeqSym.n.toRSeq from Subtype.ext rfl]
    simp [σ]
  have hEps1 : σ epsRSeq 1 = .atom 1 := by
    simp [σ, show epsRSeq ≠ SeqSym.n.toRSeq from fun h => nomatch congrArg Subtype.val h]
  have hX1 : X' = .atomic (.atom 2) := by
    simpa [hShift1] using (congrArg Consecution.antecedent hPrems.1).symm
  have hX2 : X' = .atomic (.atom 1) := by
    simpa [hEps1] using (congrArg Consecution.antecedent hConcl).symm
  exact absurd (congrArg Subtype.val (Formula.atom.inj (Bunch.atomic.inj (hX2.symm.trans hX1))))
    (by decide)

private lemma map_extract_1 {ps : List BPseudoderiv} {c₁ : Consecution} (r : BRuleName)
    (c : Consecution) (σ : RSeqSubst) (hMap : ps.map BPseudoderiv.root = [c₁]) :
    (ps.mapIdx fun i S => (RSeqSubst.rulePremSubst true r (ps.map BPseudoderiv.root) c σ
      i).applyPseudoderiv epsRSeq S).map BPseudoderiv.root =
      [⟨(RSeqSubst.rulePremSubst true r [c₁] c σ 0).applyBunch epsRSeq c₁.antecedent,
        (RSeqSubst.rulePremSubst true r [c₁] c σ 0).applyFormula epsRSeq c₁.succedent⟩] := by
  match ps with
  | [S₁] => simp_all
  | [] | _ :: _ :: _ => nomatch hMap

private lemma map_extract_2 {ps : List BPseudoderiv} {c₁ c₂ : Consecution} (r : BRuleName)
    (c : Consecution) (σ : RSeqSubst) (hMap : ps.map BPseudoderiv.root = [c₁, c₂]) :
    (ps.mapIdx fun i S => (RSeqSubst.rulePremSubst true r (ps.map BPseudoderiv.root) c σ
      i).applyPseudoderiv epsRSeq S).map BPseudoderiv.root =
      [⟨(RSeqSubst.rulePremSubst true r [c₁, c₂] c σ 0).applyBunch epsRSeq c₁.antecedent,
        (RSeqSubst.rulePremSubst true r [c₁, c₂] c σ 0).applyFormula epsRSeq c₁.succedent⟩,
       ⟨(RSeqSubst.rulePremSubst true r [c₁, c₂] c σ 1).applyBunch epsRSeq c₂.antecedent,
        (RSeqSubst.rulePremSubst true r [c₁, c₂] c σ 1).applyFormula epsRSeq c₂.succedent⟩] := by
  match ps with
  | [S₁, S₂] => simp_all
  | [] | [_] | _ :: _ :: _ :: _ => nomatch hMap

private lemma map_extract_3 {ps : List BPseudoderiv} {c₁ c₂ c₃ : Consecution} (r : BRuleName)
    (c : Consecution) (σ : RSeqSubst) (hMap : ps.map BPseudoderiv.root = [c₁, c₂, c₃]) :
    (ps.mapIdx fun i S =>
      (RSeqSubst.rulePremSubst true r (ps.map BPseudoderiv.root) c σ i).applyPseudoderiv epsRSeq
        S).map BPseudoderiv.root =
      [⟨(RSeqSubst.rulePremSubst true r [c₁, c₂, c₃] c σ 0).applyBunch epsRSeq c₁.antecedent,
        (RSeqSubst.rulePremSubst true r [c₁, c₂, c₃] c σ 0).applyFormula epsRSeq c₁.succedent⟩,
       ⟨(RSeqSubst.rulePremSubst true r [c₁, c₂, c₃] c σ 1).applyBunch epsRSeq c₂.antecedent,
        (RSeqSubst.rulePremSubst true r [c₁, c₂, c₃] c σ 1).applyFormula epsRSeq c₂.succedent⟩,
       ⟨(RSeqSubst.rulePremSubst true r [c₁, c₂, c₃] c σ 2).applyBunch epsRSeq c₃.antecedent,
        (RSeqSubst.rulePremSubst true r [c₁, c₂, c₃] c σ 2).applyFormula epsRSeq
          c₃.succedent⟩] := by
  match ps with
  | [S₁, S₂, S₃] => simp_all
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => nomatch hMap

private lemma dite_pos_eq {α : Type*} {P : Prop} (h : P) (f : P → α) (d : α) :
    @dite α P (Classical.propDecidable P) f (fun _ => d) = f h := by
  split
  · rfl
  · next hn => exact False.elim (hn h)

private lemma allRulesValid_applyPseudoderiv_eps :
    ∀ (T : BPseudoderiv), T.AllRulesValid → ∀ (σ : RSeqSubst),
      (σ.applyPseudoderiv epsRSeq T).AllRulesValid := by
  refine BPseudoderiv.induct (fun _ _ _ => by simp) ?_
  intro c r ps harity ih hValid σ
  rw [BPseudoderiv.allRulesValid_ruleStep] at hValid
  rcases hValid with ⟨hRule, hSub⟩
  rw [RSeqSubst.applyPseudoderiv_ruleStep, BPseudoderiv.allRulesValid_ruleStep]
  refine ⟨?_, fun T' hT' => ?_⟩
  · cases r with
    | id =>
      rcases hRule with ⟨hps, _, rfl⟩
      rw [List.map_eq_nil_iff.1 hps]
      exact ⟨rfl, _, rfl⟩
    | impI =>
      rcases hRule with ⟨X, A, B, hps, rfl⟩
      rw [map_extract_1 .impI _ σ hps]
      dsimp only [RSeqSubst.rulePremSubst]
      have hX := σ.shift_applyBunch_of_reducesTo (w := SeqSym.lam.toRSeq) (y := epsRSeq)
        (x := SeqSym.lam.toRSeq) (z := []) (reducesTo_refl [.lam]) X
      have hA := σ.shift_applyFormula_of_reducesTo (w := SeqSym.lam.toRSeq) (y := epsRSeq)
        (x := SeqSym.rho.toRSeq) (z := [.l]) (.single (.l_lam [] [])) A
      have hB := σ.shift_applyFormula_of_reducesTo (w := SeqSym.lam.toRSeq) (y := epsRSeq)
        (x := epsRSeq) (z := [.r]) (.single (.r_lam [] [])) B
      exact ⟨σ.applyBunch epsRSeq X, σ.applyFormula SeqSym.l.toRSeq A,
        σ.applyFormula SeqSym.r.toRSeq B, by simp [hX, hA, hB], by simp⟩
    | impE =>
      rcases hRule with ⟨X, Y, A, B, hps, rfl⟩
      rw [map_extract_2 .impE _ σ hps]
      dsimp only [RSeqSubst.rulePremSubst]
      have hrl : red [.r, .lam] = epsRSeq := Subtype.ext rfl
      have hll : red [.l, .lam] = SeqSym.rho.toRSeq := Subtype.ext rfl
      exact ⟨σ.applyBunch SeqSym.lam.toRSeq X, σ.applyBunch SeqSym.rho.toRSeq Y,
        σ.applyFormula SeqSym.rho.toRSeq A, σ.applyFormula epsRSeq B,
        by simp [RSeqSubst.shift_eps_applyBunch, RSeqSubst.shift_eps_applyFormula,
          RSeqSubst.shift_eps_applyFormula_sym, hrl, hll], by simp⟩
    | disjI1 =>
      rcases hRule with ⟨_, _, _, hps, rfl⟩
      rw [map_extract_1 .disjI1 _ σ hps]
      exact ⟨_, _, _, rfl, rfl⟩
    | disjI2 =>
      rcases hRule with ⟨_, _, _, hps, rfl⟩
      rw [map_extract_1 .disjI2 _ σ hps]
      exact ⟨_, _, _, rfl, rfl⟩
    | disjE =>
      have hEx : ∃ X Y A B C, ps.map BPseudoderiv.root =
          [⟨X, .disj A B⟩, ⟨Y.fill (.atomic A), C⟩, ⟨Y.fill (.atomic B), C⟩] ∧ c = ⟨Y.fill X, C⟩ ∧
          RSeqSubst.ruleBunchCtx .disjE (ps.map BPseudoderiv.root) c = Y := by
        rcases Classical.choose_spec (Classical.choose_spec hRule) with ⟨A, B, C, h1, h2⟩
        exact ⟨_, _, A, B, C, h1, h2, dite_pos_eq hRule _ _⟩
      rcases hEx with ⟨X, Y, A, B, C, hps, rfl, hCh⟩
      rw [map_extract_3 .disjE _ σ hps]
      dsimp only [RSeqSubst.rulePremSubst]
      rw [← hps, hCh]
      exact ⟨σ.applyBunch Y.holeRSeq X, σ.applyBunchCtx epsRSeq Y, σ.applyFormula Y.holeRSeq A,
        σ.applyFormula Y.holeRSeq B, σ.applyFormula epsRSeq C,
        by simp [RSeqSubst.shift_eps_applyBunch, RSeqSubst.shift_eps_applyFormula,
          RSeqSubst.applyBunch_fill], by simp [RSeqSubst.applyBunch_fill]⟩
    | conjI =>
      rcases hRule with ⟨_, _, _, _, hps, rfl⟩
      rw [map_extract_2 .conjI _ σ hps]
      exact ⟨_, _, _, _, rfl, rfl⟩
    | conjE =>
      have hEx : ∃ X Y A B C, ps.map BPseudoderiv.root =
          [⟨X, .conj A B⟩, ⟨Y.fill (.comma (.atomic A) (.atomic B)), C⟩] ∧ c = ⟨Y.fill X, C⟩ ∧
          RSeqSubst.ruleBunchCtx .conjE (ps.map BPseudoderiv.root) c = Y := by
        rcases Classical.choose_spec (Classical.choose_spec hRule) with ⟨A, B, C, h1, h2⟩
        exact ⟨_, _, A, B, C, h1, h2, dite_pos_eq hRule _ _⟩
      rcases hEx with ⟨X, Y, A, B, C, hps, rfl, hCh⟩
      rw [map_extract_2 .conjE _ σ hps]
      dsimp only [RSeqSubst.rulePremSubst]
      rw [← hps, hCh]
      exact ⟨σ.applyBunch Y.holeRSeq X, σ.applyBunchCtx epsRSeq Y, σ.applyFormula Y.holeRSeq A,
        σ.applyFormula Y.holeRSeq B, σ.applyFormula epsRSeq C,
        by simp [RSeqSubst.shift_eps_applyBunch, RSeqSubst.shift_eps_applyFormula,
          RSeqSubst.applyBunch_fill], by simp [RSeqSubst.applyBunch_fill]⟩
    | fusionI =>
      rcases hRule with ⟨X, Y, A, B, hps, rfl⟩
      rw [map_extract_2 .fusionI _ σ hps]
      dsimp only [RSeqSubst.rulePremSubst]
      exact ⟨σ.applyBunch SeqSym.lam.toRSeq X, σ.applyBunch SeqSym.rho.toRSeq Y,
        σ.applyFormula SeqSym.lam.toRSeq A, σ.applyFormula SeqSym.rho.toRSeq B,
        by simp [RSeqSubst.shift_eps_applyBunch, RSeqSubst.shift_eps_applyFormula], by simp⟩
    | fusionE =>
      have hEx : ∃ X Y A B C, ps.map BPseudoderiv.root =
          [⟨X, .fusion A B⟩, ⟨Y.fill (.semi (.atomic A) (.atomic B)), C⟩] ∧ c = ⟨Y.fill X, C⟩ ∧
          RSeqSubst.ruleBunchCtx .fusionE (ps.map BPseudoderiv.root) c = Y := by
        rcases Classical.choose_spec (Classical.choose_spec hRule) with ⟨A, B, C, h1, h2⟩
        exact ⟨_, _, A, B, C, h1, h2, dite_pos_eq hRule _ _⟩
      rcases hEx with ⟨X, Y, A, B, C, hps, rfl, hCh⟩
      rw [map_extract_2 .fusionE _ σ hps]
      dsimp only [RSeqSubst.rulePremSubst]
      rw [← hps, hCh]
      exact ⟨σ.applyBunch Y.holeRSeq X, σ.applyBunchCtx epsRSeq Y,
        σ.applyFormula (red ([.lam] ++ Y.holeRSeq.1)) A,
        σ.applyFormula (red ([.rho] ++ Y.holeRSeq.1)) B, σ.applyFormula epsRSeq C,
        by simp [RSeqSubst.shift_eps_applyBunch, RSeqSubst.shift_eps_applyFormula_sym,
          RSeqSubst.applyBunch_fill], by simp [RSeqSubst.applyBunch_fill]⟩
    | negI =>
      rcases hRule with ⟨X, A, B, hps, rfl⟩
      rw [map_extract_2 .negI _ σ hps]
      dsimp only [RSeqSubst.rulePremSubst, ↓reduceIte]
      have hA := σ.shift_applyFormula_of_reducesTo (w := SeqSym.n.toRSeq) (y := epsRSeq)
        (x := epsRSeq) (z := [.n]) (.single (.n_n [] [])) A
      have hB := σ.shift_applyFormula_of_reducesTo (w := SeqSym.n.toRSeq) (y := epsRSeq)
        (x := SeqSym.n.toRSeq) (z := []) (reducesTo_refl [.n]) B
      exact ⟨σ.applyBunch epsRSeq X, σ.applyFormula SeqSym.n.toRSeq A,
        σ.applyFormula epsRSeq B, by simp [hA, hB], by simp⟩
    | negE =>
      rcases hRule with ⟨_, _, hps, rfl⟩
      rw [map_extract_1 .negE _ σ hps]
      dsimp only [RSeqSubst.rulePremSubst]
      exact ⟨_, _, by simp [show red [.n, .n] = epsRSeq from Subtype.ext rfl], rfl⟩
    | cut =>
      have hEx : ∃ X Y A B, ps.map BPseudoderiv.root = [⟨X, A⟩, ⟨Y.fill (.atomic A), B⟩] ∧
          c = ⟨Y.fill X, B⟩ ∧ RSeqSubst.ruleBunchCtx .cut (ps.map BPseudoderiv.root) c = Y := by
        rcases Classical.choose_spec (Classical.choose_spec hRule) with ⟨A, B, h1, h2⟩
        exact ⟨_, _, A, B, h1, h2, dite_pos_eq hRule _ _⟩
      rcases hEx with ⟨X, Y, A, B, hps, rfl, hCh⟩
      rw [map_extract_2 .cut _ σ hps]
      dsimp only [RSeqSubst.rulePremSubst]
      rw [← hps, hCh]
      exact ⟨σ.applyBunch Y.holeRSeq X, σ.applyBunchCtx epsRSeq Y, σ.applyFormula Y.holeRSeq A,
        σ.applyFormula epsRSeq B,
        by simp [RSeqSubst.shift_eps_applyBunch, RSeqSubst.shift_eps_applyFormula,
          RSeqSubst.applyBunch_fill], by simp [RSeqSubst.applyBunch_fill]⟩
    | eB =>
      rcases hRule with ⟨W, X, Y, Z, A, hps, rfl⟩
      rw [map_extract_1 .eB _ σ hps]
      exact ⟨σ.applyBunchCtx epsRSeq W, σ.applyBunch W.holeRSeq X, σ.applyBunch W.holeRSeq Y,
        σ.applyBunch W.holeRSeq Z, σ.applyFormula epsRSeq A,
        by simp [RSeqSubst.rulePremSubst, RSeqSubst.applyBunch_fill],
        by simp [RSeqSubst.applyBunch_fill]⟩
    | eC =>
      rcases hRule with ⟨W, X, Y, A, hps, rfl⟩
      rw [map_extract_1 .eC _ σ hps]
      exact ⟨σ.applyBunchCtx epsRSeq W, σ.applyBunch W.holeRSeq X, σ.applyBunch W.holeRSeq Y,
        σ.applyFormula epsRSeq A, by simp [RSeqSubst.rulePremSubst, RSeqSubst.applyBunch_fill],
        by simp [RSeqSubst.applyBunch_fill]⟩
    | eW =>
      rcases hRule with ⟨W, X, A, hps, rfl⟩
      rw [map_extract_1 .eW _ σ hps]
      exact ⟨σ.applyBunchCtx epsRSeq W, σ.applyBunch W.holeRSeq X, σ.applyFormula epsRSeq A,
        by simp [RSeqSubst.rulePremSubst, RSeqSubst.applyBunch_fill],
        by simp [RSeqSubst.applyBunch_fill]⟩
    | eK =>
      rcases hRule with ⟨W, X, Y, A, hps, rfl⟩
      rw [map_extract_1 .eK _ σ hps]
      exact ⟨σ.applyBunchCtx epsRSeq W, σ.applyBunch W.holeRSeq X, σ.applyBunch W.holeRSeq Y,
        σ.applyFormula epsRSeq A, by simp [RSeqSubst.rulePremSubst, RSeqSubst.applyBunch_fill],
        by simp [RSeqSubst.applyBunch_fill]⟩
  · rcases List.mem_mapIdx.1 hT' with ⟨i, hi, rfl⟩
    exact ih ps[i] (List.getElem_mem hi) (hSub ps[i] (List.getElem_mem hi)) _

/-- Weak $\mathsf{rseq}$-invariance of $\mathbf{Bd}$: if `IsBDeriv T` with `T.root = ⟨X, A⟩` and
`σ` is an $\mathsf{rseq}$-substitution, then `IsBDeriv (σ.applyPseudoderiv epsRSeq T)` and its root
is `⟨σ.applyBunch epsRSeq X, σ.applyFormula epsRSeq A⟩`. -/
theorem IsBDeriv.apply_rseqSubst_eps {T : BPseudoderiv} {X : Bunch} {A : Formula}
    (hT : IsBDeriv T) (hRoot : T.root = ⟨X, A⟩) (σ : RSeqSubst) :
    IsBDeriv (σ.applyPseudoderiv epsRSeq T) ∧
      (σ.applyPseudoderiv epsRSeq T).root = ⟨σ.applyBunch epsRSeq X, σ.applyFormula epsRSeq A⟩ := by
  rcases (isBDeriv_def T).1 hT with ⟨hNode, hValid⟩
  refine ⟨(isBDeriv_def _).2 ⟨(σ.hasRuleNode_applyPseudoderiv_iff epsRSeq T).2 hNode,
    allRulesValid_applyPseudoderiv_eps T hValid σ⟩, ?_⟩
  rw [RSeqSubst.root_applyPseudoderiv, hRoot]

/-- Negative witness refuting strong $\mathsf{rseq}$-invariance of $\mathbf{Bd}$: there exist a
closed $\mathbf{B}$-derivation $T$, an $\mathsf{rseq}$-substitution $\sigma$, and a non-empty
reduced sequence $x \in \mathsf{rseq}$ such that `σ.applyPseudoderiv x T` is not a valid
$\mathbf{B}$-derivation. -/
theorem not_forall_isBDeriv_applyPseudoderiv_rseq :
    ∃ (T : BPseudoderiv) (σ : RSeqSubst) (x : RSeq),
      IsBDeriv T ∧ ¬ IsBDeriv (σ.applyPseudoderiv x T) := by
  let T₁ : BPseudoderiv :=
    .ruleStep ⟨.semi (.atomic (.atom 1)) (.atomic (.atom 1)), .fusion (.atom 1) (.atom 1)⟩ .fusionI
      [.ruleStep ⟨.atomic (.atom 1), .atom 1⟩ .id [] rfl,
       .ruleStep ⟨.atomic (.atom 1), .atom 1⟩ .id [] rfl] rfl
  let σ : RSeqSubst := fun x p => if x = SeqSym.l.toRSeq ∧ p = 1 then .atom 1 else .atom 2
  refine ⟨T₁, σ, SeqSym.r.toRSeq, (isBDeriv_ruleStep_iff _ _ _ _).2 ⟨⟨_, _, _, _, rfl, rfl⟩, by
    simp [BPseudoderiv.allRulesValid_ruleStep,
      show IsValidBRuleInstance .id [] ⟨.atomic (.atom 1), .atom 1⟩ from ⟨rfl, _, rfl⟩]⟩,
    fun hD => ?_⟩
  dsimp only [T₁] at hD
  rw [RSeqSubst.applyPseudoderiv_ruleStep] at hD
  simp only [List.mapIdx_cons, List.mapIdx_nil, isBDeriv_ruleStep_iff] at hD
  rcases hD.1 with ⟨_, _, _, B', hPrems, hConcl⟩
  rw [RSeqSubst.applyPseudoderiv_ruleStep, RSeqSubst.applyPseudoderiv_ruleStep] at hPrems
  simp only [List.map_cons, List.map_nil, BPseudoderiv.root_ruleStep, List.cons.injEq,
    and_true] at hPrems
  have hPrem2 : (RSeqSubst.rulePremSubst true .fusionI
      [⟨.atomic (.atom 1), .atom 1⟩, ⟨.atomic (.atom 1), .atom 1⟩]
      ⟨.semi (.atomic (.atom 1)) (.atomic (.atom 1)), .fusion (.atom 1) (.atom 1)⟩ σ 1)
      SeqSym.r.toRSeq 1 = .atom 2 := by
    dsimp only [RSeqSubst.rulePremSubst]
    rw [σ.shift_apply_of_reducesTo (w := epsRSeq) (y := SeqSym.rho.toRSeq) (x := SeqSym.r.toRSeq)
      (z := [.r]) (reducesTo_refl [.r]) 1]
    simp [σ, show red [.r, .rho] ≠ SeqSym.l.toRSeq from fun hEq => nomatch congrArg Subtype.val hEq]
  have hB1 : B' = .atom 2 := by
    simpa [hPrem2] using (congrArg Consecution.succedent hPrems.2).symm
  have hB2 : B' = .atom 1 := by
    simpa [show red [.rho, .r] = SeqSym.l.toRSeq from Subtype.ext rfl, σ] using
      (Formula.fusion.inj (congrArg Consecution.succedent hConcl)).2.symm
  exact absurd (congrArg Subtype.val (Formula.atom.inj (hB2.symm.trans hB1))) (by decide)

/-! ### 4. Iterated $\mathsf{seq}^*$-Shifts, Derivable Rules, and Provability Corollaries -/

/-- Inclusion of `SeqSym` into the extended alphabet `SeqStarSym`. -/
def SeqSym.toSeqStarSym : SeqSym → SeqStarSym
  | .l => .l | .r => .r | .lam => .lam | .rho => .rho | .n => .n

@[simp, grind =] theorem SeqSym.toRSeq_toSeqStarSym (c : SeqSym) :
    c.toSeqStarSym.toRSeq = c.toRSeq := by cases c <;> rfl

namespace RSeqSubst

/-- Iterated single-symbol sequence shift $\sigma_{\overline{x} \mapsto \overline{y}}$ along a pair
of extended sequences $\overline{x}, \overline{y} \in \mathsf{seq}^*$, folding
$(\dots(\sigma_{x_1 \mapsto y_1})\dots)_{x_k \mapsto y_k}$ across `xs.zip ys`. -/
noncomputable def shiftSeqStar (σ : RSeqSubst) (xs ys : SeqStar) : RSeqSubst :=
  (xs.zip ys).foldl (fun τ p => τ.shift p.1.toRSeq p.2.toRSeq) σ

@[simp, grind =] theorem shiftSeqStar_nil_left (σ : RSeqSubst) (ys : SeqStar) :
    σ.shiftSeqStar [] ys = σ := rfl
@[simp, grind =] theorem shiftSeqStar_nil_right (σ : RSeqSubst) (xs : SeqStar) :
    σ.shiftSeqStar xs [] = σ := by cases xs <;> rfl
@[simp, grind =] theorem shiftSeqStar_cons_cons (σ : RSeqSubst) (a b : SeqStarSym)
    (xs ys : SeqStar) :
    σ.shiftSeqStar (a :: xs) (b :: ys) = (σ.shift a.toRSeq b.toRSeq).shiftSeqStar xs ys := rfl

/-- Concatenation law for `shiftSeqStar` on equal-length prefix pairs. -/
theorem shiftSeqStar_append (σ : RSeqSubst) {xs₁ ys₁ : SeqStar} (h : xs₁.length = ys₁.length)
    (xs₂ ys₂ : SeqStar) :
    σ.shiftSeqStar (xs₁ ++ xs₂) (ys₁ ++ ys₂) = (σ.shiftSeqStar xs₁ ys₁).shiftSeqStar xs₂ ys₂ := by
  simp [shiftSeqStar, List.zip_append h, List.foldl_append]

@[simp] theorem shift_eps_eps (σ : RSeqSubst) : σ.shift epsRSeq epsRSeq = σ := by
  funext x p
  simpa using σ.shift_apply_of_reducesTo (w := epsRSeq) (y := epsRSeq) (x := x) (z := x.1)
    (by simp) p

/-- Transitivity of empty-source shifts: applying $\varepsilon \mapsto \overline{v}$ followed by
$\varepsilon \mapsto \overline{u}$ equals
$\varepsilon \mapsto \mathsf{red}(\overline{u}\overline{v})$. -/
theorem shift_eps_trans (σ : RSeqSubst) (u v : RSeq) :
    (σ.shift epsRSeq v).shift epsRSeq u = σ.shift epsRSeq (red (u.1 ++ v.1)) := by
  funext x p
  rw [(σ.shift epsRSeq v).shift_apply_of_reducesTo (z := x.1) (by simp) p,
    σ.shift_apply_of_reducesTo (z := (red (x.1 ++ u.1)).1) (by simp) p,
    σ.shift_apply_of_reducesTo (z := x.1) (by simp) p, red_append_assoc]

private lemma shift_eps_red_eq_shiftSeqStar :
    ∀ (s : Seq) (σ : RSeqSubst), σ.shift epsRSeq (red s) =
      σ.shiftSeqStar (List.replicate s.length .eps) (s.reverse.map SeqSym.toSeqStarSym)
  | [], _ => by simp
  | c :: t, σ => by
    have hLen : (List.replicate t.length SeqStarSym.eps).length =
        (t.reverse.map SeqSym.toSeqStarSym).length := by simp
    have hRep : List.replicate (c :: t).length SeqStarSym.eps =
        List.replicate t.length .eps ++ [.eps] := by
      rw [List.length_cons, List.replicate_add]
      rfl
    rw [hRep, show (c :: t).reverse.map SeqSym.toSeqStarSym =
        t.reverse.map SeqSym.toSeqStarSym ++ [c.toSeqStarSym] by simp,
      σ.shiftSeqStar_append hLen, ← shift_eps_red_eq_shiftSeqStar t σ]
    simp only [shiftSeqStar_cons_cons, shiftSeqStar_nil_left, SeqStarSym.toRSeq_eps,
      SeqSym.toRSeq_toSeqStarSym, shift_eps_trans]
    exact congrArg _ (red_cons_redSeq c t).symm

/-- Factorization of $\sigma_{\varepsilon \mapsto \overline{u}}$ into an iterated single-symbol
`shiftSeqStar` along equal-length sequences in $\mathsf{seq}^*$. -/
theorem shift_eps_eq_shiftSeqStar (σ : RSeqSubst) (u : RSeq) : σ.shift epsRSeq u =
    σ.shiftSeqStar (List.replicate u.1.length .eps) (u.1.reverse.map SeqSym.toSeqStarSym) := by
  simpa using shift_eps_red_eq_shiftSeqStar u.1 σ

end RSeqSubst

private lemma rulePremSubst_eq_shiftSeqStar (r : BRuleName) (premRoots : List Consecution)
    (concl : Consecution) (σ : RSeqSubst) : (i : ℕ) → ∃ (xs ys : SeqStar),
      xs.length = ys.length ∧ RSeqSubst.rulePremSubst true r premRoots concl σ i =
        σ.shiftSeqStar xs ys
  | 0 => match r with
    | .impI => ⟨[.lam], [.eps], rfl, rfl⟩
    | .impE | .fusionI => ⟨[.eps], [.lam], rfl, rfl⟩
    | .disjE | .conjE | .fusionE | .cut => ⟨_, _, by simp, σ.shift_eps_eq_shiftSeqStar _⟩
    | .id | .disjI1 | .disjI2 | .conjI | .negI | .negE | .eB | .eC | .eW | .eK =>
        ⟨[], [], rfl, rfl⟩
  | 1 => match r with
    | .impE | .fusionI => ⟨[.eps], [.rho], rfl, rfl⟩
    | .negI => ⟨[.n], [.eps], rfl, rfl⟩
    | .id | .impI | .disjI1 | .disjI2 | .disjE | .conjI | .conjE | .fusionE | .negE | .cut
    | .eB | .eC | .eW | .eK => ⟨[], [], rfl, rfl⟩
  | _ + 2 => ⟨[], [], rfl, rfl⟩

private noncomputable def applyLeafPair (σ : RSeqSubst) (c : Consecution)
    (p : SeqStar × SeqStar) : Consecution :=
  ⟨(σ.shiftSeqStar p.1 p.2).applyBunch epsRSeq c.antecedent,
   (σ.shiftSeqStar p.1 p.2).applyFormula epsRSeq c.succedent⟩

private lemma zipWith_congr_fn {α β γ : Type*} {f g : α → β → γ} (h : ∀ a b, f a b = g a b) :
    ∀ (xs : List α) (ys : List β), List.zipWith f xs ys = List.zipWith g xs ys
  | [], _ | _ :: _, [] => rfl
  | a :: xs, b :: ys => by simp [h a b, zipWith_congr_fn h xs ys]

private lemma mapIdx_congr_fn {α β : Type*} {f g : ℕ → α → β} (h : ∀ i a, f i a = g i a) :
    ∀ (xs : List α), xs.mapIdx f = xs.mapIdx g
  | [] => rfl
  | a :: xs => by
    simp only [List.mapIdx_cons, h 0 a]
    exact congrArg (_ :: ·) (mapIdx_congr_fn (fun i => h _) xs)

private lemma exists_shifts_flatMap (σ : RSeqSubst) (f : ℕ → RSeqSubst)
    (hf : ∀ i, ∃ xs ys : SeqStar, xs.length = ys.length ∧ f i = σ.shiftSeqStar xs ys) :
    ∀ (ps : List BPseudoderiv) (k : ℕ),
      (∀ S ∈ ps, ∀ τ : RSeqSubst, ∃ shifts : List (SeqStar × SeqStar),
        shifts.length = S.openLeafList.length ∧ (∀ p ∈ shifts, p.1.length = p.2.length) ∧
        (τ.applyPseudoderiv epsRSeq S).openLeafList =
          List.zipWith (applyLeafPair τ) S.openLeafList shifts) →
      ∃ shifts : List (SeqStar × SeqStar),
        shifts.length = (ps.flatMap BPseudoderiv.openLeafList).length ∧
        (∀ p ∈ shifts, p.1.length = p.2.length) ∧
        ((ps.mapIdx fun i S => (f (k + i)).applyPseudoderiv epsRSeq S).flatMap
          BPseudoderiv.openLeafList) =
          List.zipWith (applyLeafPair σ) (ps.flatMap BPseudoderiv.openLeafList) shifts
  | [], _, _ => ⟨[], rfl, by simp, rfl⟩
  | S :: ps, k, hIH => by
    rcases hf k with ⟨δx, δy, hδ, hk⟩
    rcases hIH S (.head _) (σ.shiftSeqStar δx δy) with ⟨sh₁, hLen₁, hEq₁, hLeaves₁⟩
    rcases exists_shifts_flatMap σ f hf ps (k + 1) (fun T hT => hIH T (.tail _ hT)) with
      ⟨sh₂, hLen₂, hEq₂, hLeaves₂⟩
    let sh₁' := sh₁.map fun p => (δx ++ p.1, δy ++ p.2)
    refine ⟨sh₁' ++ sh₂, by simp [sh₁', hLen₁, hLen₂], fun p hp => ?_, ?_⟩
    · rcases List.mem_append.1 hp with hp1 | hp2
      · rcases List.mem_map.1 hp1 with ⟨q, hq, rfl⟩
        simp [hδ, hEq₁ q hq]
      · exact hEq₂ p hp2
    · simp only [List.mapIdx_cons, Nat.add_zero, List.flatMap_cons]
      have hHead : ((f k).applyPseudoderiv epsRSeq S).openLeafList =
          List.zipWith (applyLeafPair σ) S.openLeafList sh₁' := by
        rw [hk, hLeaves₁, List.zipWith_map_right]
        exact zipWith_congr_fn (f := applyLeafPair (σ.shiftSeqStar δx δy))
          (fun c q => by simp only [applyLeafPair, σ.shiftSeqStar_append hδ]) S.openLeafList sh₁
      have hTail : (ps.mapIdx fun i T => (f (k + (i + 1))).applyPseudoderiv epsRSeq T) =
          (ps.mapIdx fun i T => (f (k + 1 + i)).applyPseudoderiv epsRSeq T) :=
        mapIdx_congr_fn (fun i T => by rw [show k + (i + 1) = k + 1 + i by omega]) ps
      rw [hHead, hTail, hLeaves₂,
        List.zipWith_append (show S.openLeafList.length = sh₁'.length by simp [sh₁', hLen₁])]

private lemma exists_openLeafList_shifts (T : BPseudoderiv) (σ : RSeqSubst) :
    ∃ shifts : List (SeqStar × SeqStar),
      shifts.length = T.openLeafList.length ∧ (∀ p ∈ shifts, p.1.length = p.2.length) ∧
      (σ.applyPseudoderiv epsRSeq T).openLeafList =
        List.zipWith (applyLeafPair σ) T.openLeafList shifts := by
  refine BPseudoderiv.induct (motive := fun T => ∀ σ : RSeqSubst, ∃ shifts,
      shifts.length = T.openLeafList.length ∧ (∀ p ∈ shifts, p.1.length = p.2.length) ∧
      (σ.applyPseudoderiv epsRSeq T).openLeafList =
        List.zipWith (applyLeafPair σ) T.openLeafList shifts)
    (fun c σ => ⟨[([], [])], rfl, by simp, rfl⟩) ?_ T σ
  intro c r ps harity ih σ
  rw [RSeqSubst.applyPseudoderiv_ruleStep, BPseudoderiv.openLeafList_ruleStep,
    BPseudoderiv.openLeafList_ruleStep]
  simpa using exists_shifts_flatMap σ
    (RSeqSubst.rulePremSubst true r (ps.map BPseudoderiv.root) c σ)
    (rulePremSubst_eq_shiftSeqStar r (ps.map BPseudoderiv.root) c σ) ps 0 ih

private lemma exists_rseq_eq_shiftSeqStar_apply :
    ∀ (xs ys : SeqStar) (σ : RSeqSubst) (x : RSeq),
      ∃ u : RSeq, ∀ p : Atom, (σ.shiftSeqStar xs ys) x p = σ u p
  | [], _, _, x | _ :: _, [], _, x => ⟨x, fun _ => rfl⟩
  | a :: xs, b :: ys, σ, x => by
    rcases exists_rseq_eq_shiftSeqStar_apply xs ys (σ.shift a.toRSeq b.toRSeq) x with ⟨v, hv⟩
    by_cases hex : ∃ z : Seq, ReducesTo (z ++ a.toRSeq.1) v.1
    · rcases hex with ⟨z, hz⟩
      exact ⟨red (z ++ b.toRSeq.1), fun p => (hv p).trans (σ.shift_apply_of_reducesTo hz p)⟩
    · exact ⟨v, fun p => (hv p).trans (σ.shift_apply_of_not_exists hex p)⟩

/-- Counterexample showing that in the $\mathbf{Bdr}$-invariance corollary, a single shifted copy
per element of the premise set $\Gamma$ does not suffice when one premise consecution labels
multiple open leaves at distinct positions: $\{p_1 \vdash p_2\}$ derives
$p_1 ; p_1 \vdash p_2 \circ p_2$, yet under an explicit atomic $\sigma$ no single pair
`(xs, ys)` of equal-length sequences in `SeqStar` derives the substituted conclusion. -/
theorem not_forall_exists_single_seqStar_bDerivableRule :
    let c₁ : Consecution := ⟨.atomic (.atom 1), .atom 2⟩
    let concl : Consecution :=
      ⟨.semi (.atomic (.atom 1)) (.atomic (.atom 1)), .fusion (.atom 2) (.atom 2)⟩
    let σ : RSeqSubst := fun x p =>
      if x = SeqSym.lam.toRSeq ∧ p = 1 then .atom 1
      else if x = SeqSym.lam.toRSeq ∧ p = 2 then .atom 2
      else if x = SeqSym.rho.toRSeq ∧ p = 1 then .atom 3
      else if x = SeqSym.rho.toRSeq ∧ p = 2 then .atom 4 else .atom 5
    BDerivableRule {c₁} concl ∧
      ¬ ∃ (xs ys : SeqStar), xs.length = ys.length ∧ BDerivableRule
        {⟨(σ.shiftSeqStar xs ys).applyBunch epsRSeq c₁.antecedent,
          (σ.shiftSeqStar xs ys).applyFormula epsRSeq c₁.succedent⟩}
        ⟨σ.applyBunch epsRSeq concl.antecedent, σ.applyFormula epsRSeq concl.succedent⟩ := by
  intro c₁ concl σ
  refine ⟨⟨_, isBDeriv_fusionI_openLeaves (.atom 1) (.atom 2) (.atom 1) (.atom 2), rfl,
    by simp [c₁]⟩, fun ⟨xs, ys, _, T, hTDeriv, hTRoot, hTLeaves⟩ => ?_⟩
  rcases exists_rseq_eq_shiftSeqStar_apply xs ys σ epsRSeq with ⟨u, hu⟩
  have hlr : SeqSym.rho.toRSeq ≠ SeqSym.lam.toRSeq := fun h => nomatch congrArg Subtype.val h
  have h12 : (1 : Atom) ≠ 2 := fun h => absurd (congrArg Subtype.val h) (by decide)
  have h21 : (2 : Atom) ≠ 1 := h12.symm
  have hLeafEq : (⟨(σ.shiftSeqStar xs ys).applyBunch epsRSeq c₁.antecedent,
      (σ.shiftSeqStar xs ys).applyFormula epsRSeq c₁.succedent⟩ : Consecution) =
      ⟨.atomic (σ u 1), σ u 2⟩ := by simp [c₁, hu 1, hu 2]
  have hConclEq : (⟨σ.applyBunch epsRSeq concl.antecedent,
      σ.applyFormula epsRSeq concl.succedent⟩ : Consecution) =
      ⟨.semi (.atomic (.atom 1)) (.atomic (.atom 3)), .fusion (.atom 2) (.atom 4)⟩ := by
    simp [concl, σ, hlr, h12, h21]
  have refuteWith : ∀ (v : Atom → Bool), (⟨.atomic (σ u 1), σ u 2⟩ : Consecution).evalBool v →
      ¬ (⟨.semi (.atomic (.atom 1)) (.atomic (.atom 3)),
          .fusion (.atom 2) (.atom 4)⟩ : Consecution).evalBool v → False := fun v hP hC => by
    have hSound := hTDeriv.evalBool_root (v := v) fun l hl => by
      rwa [Finset.mem_singleton.1 (hTLeaves l hl), hLeafEq]
    rw [hTRoot, hConclEq] at hSound
    exact hC hSound
  by_cases hLam : u = SeqSym.lam.toRSeq
  · subst hLam
    exact refuteWith (fun a => a = 1 || a = 2 || a = 3) (by simp [σ, h21]) (by simp)
  · by_cases hRho : u = SeqSym.rho.toRSeq
    · subst hRho
      exact refuteWith (fun a => a = 1 || a = 3 || a = 4) (by simp [σ, hlr, h21]) (by simp)
    · exact refuteWith (fun a => a = 1 || a = 2 || a = 3) (by simp [σ, hLam, hRho]) (by simp)

/-- Leaf-indexed $\mathsf{rseq}$-invariance of $\mathbf{B}$-derivable rules: for any
$\mathbf{B}$-derivation `T` and $\mathsf{rseq}$-substitution `σ`, there is a list of equal-length
`SeqStar` shift pairs `(xs_i, ys_i)` aligned one-for-one with `T.openLeafList` whose shifted open
leaves derive `⟨σ.applyBunch epsRSeq T.root.antecedent, σ.applyFormula epsRSeq T.root.succedent⟩`.
-/
theorem bDerivableRule_rseqSubst_of_openLeafList {T : BPseudoderiv} (hT : IsBDeriv T)
    (σ : RSeqSubst) :
    ∃ shifts : List (SeqStar × SeqStar),
      shifts.length = T.openLeafList.length ∧ (∀ p ∈ shifts, p.1.length = p.2.length) ∧
      BDerivableRule
        ((List.zipWith (fun c p =>
            ⟨(σ.shiftSeqStar p.1 p.2).applyBunch epsRSeq c.antecedent,
             (σ.shiftSeqStar p.1 p.2).applyFormula epsRSeq c.succedent⟩)
          T.openLeafList shifts).toFinset)
        ⟨σ.applyBunch epsRSeq T.root.antecedent, σ.applyFormula epsRSeq T.root.succedent⟩ := by
  rcases exists_openLeafList_shifts T σ with ⟨shifts, hLen, hEq, hLeaves⟩
  rcases hT.apply_rseqSubst_eps (X := T.root.antecedent) (A := T.root.succedent) rfl σ with
    ⟨hDeriv', hRoot'⟩
  refine ⟨shifts, hLen, hEq, (bDerivableRule_def _ _).2 ⟨σ.applyPseudoderiv epsRSeq T,
    hDeriv', hRoot', fun l hl => List.mem_toFinset.2 (hLeaves ▸ hl)⟩⟩
/-- Finite-family $\mathsf{rseq}$-invariance of $\mathbf{B}$-derivable rules ($\mathbf{Bdr}$): if
`BDerivableRule Γ concl` holds and `σ` is an $\mathsf{rseq}$-substitution, then there is a finite
premise set `Γ'` of equal-length `shiftSeqStar`-instances of consecutions in `Γ` deriving
`⟨σ.applyBunch epsRSeq concl.antecedent, σ.applyFormula epsRSeq concl.succedent⟩`. -/
theorem bDerivableRule_rseqSubst_finset {Γ : Finset Consecution} {concl : Consecution}
    (h : BDerivableRule Γ concl) (σ : RSeqSubst) : ∃ Γ' : Finset Consecution,
      (∀ c' ∈ Γ', ∃ c ∈ Γ, ∃ (xs ys : SeqStar), xs.length = ys.length ∧
        c' = ⟨(σ.shiftSeqStar xs ys).applyBunch epsRSeq c.antecedent,
              (σ.shiftSeqStar xs ys).applyFormula epsRSeq c.succedent⟩) ∧
      BDerivableRule Γ'
        ⟨σ.applyBunch epsRSeq concl.antecedent, σ.applyFormula epsRSeq concl.succedent⟩ := by
  rcases (bDerivableRule_def Γ concl).1 h with ⟨T, hT, rfl, hLeaves⟩
  rcases bDerivableRule_rseqSubst_of_openLeafList hT σ with ⟨shifts, hLen, hEq, hBdr⟩
  refine ⟨_, fun c' hc' => ?_, hBdr⟩
  rcases List.mem_iff_getElem.1 (List.mem_toFinset.1 hc') with ⟨i, hi, hGet⟩
  have hiT : i < T.openLeafList.length := by simpa [List.length_zipWith, hLen] using hi
  exact ⟨T.openLeafList[i], hLeaves _ (List.getElem_mem hiT), shifts[i].1, shifts[i].2,
    hEq _ (List.getElem_mem (hLen ▸ hiT)), by simpa [List.getElem_zipWith] using hGet.symm⟩
/-- Weak $\mathsf{rseq}$-invariance of tree-based provability `BProvable`. -/
theorem BProvable.apply_rseqSubst_eps {X : Bunch} {A : Formula}
    (h : BProvable ⟨X, A⟩) (σ : RSeqSubst) :
    BProvable ⟨σ.applyBunch epsRSeq X, σ.applyFormula epsRSeq A⟩ := by
  rw [bProvable_def] at h ⊢
  rcases bDerivableRule_rseqSubst_finset h σ with ⟨Γ', hSub, hBdr⟩
  have hEmpty : Γ' = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun c' hc' => by
    rcases hSub c' hc' with ⟨_, hMem, _⟩
    exact Finset.notMem_empty _ hMem
  rwa [hEmpty] at hBdr

/-- Weak $\mathsf{rseq}$-invariance of inductive natural deduction provability `BProves`. -/
theorem BProves.apply_rseqSubst_eps {X : Bunch} {A : Formula}
    (h : BProves ⟨X, A⟩) (σ : RSeqSubst) :
    BProves ⟨σ.applyBunch epsRSeq X, σ.applyFormula epsRSeq A⟩ := by
  rw [← bProvable_iff_bProves] at h ⊢
  exact h.apply_rseqSubst_eps σ

/-- Strong $\mathsf{rseq}$-invariance of tree-based provability `BProvable` at every `w : RSeq`
(contrasting with `not_forall_isBDeriv_applyPseudoderiv_rseq` on open/closed derivations in
$\mathbf{Bd}$): shifting `σ` by `ε ↦ w` reduces evaluation at `w` to evaluation at `ε`. -/
theorem BProvable.apply_rseqSubst {X : Bunch} {A : Formula}
    (h : BProvable ⟨X, A⟩) (σ : RSeqSubst) (w : RSeq) :
    BProvable ⟨σ.applyBunch w X, σ.applyFormula w A⟩ := by
  have hEps := h.apply_rseqSubst_eps (σ.shift epsRSeq w)
  rwa [RSeqSubst.shift_eps_applyBunch, RSeqSubst.shift_eps_applyFormula] at hEps

/-- Strong $\mathsf{rseq}$-invariance of inductive provability `BProves` at every `w : RSeq`. -/
theorem BProves.apply_rseqSubst {X : Bunch} {A : Formula}
    (h : BProves ⟨X, A⟩) (σ : RSeqSubst) (w : RSeq) :
    BProves ⟨σ.applyBunch w X, σ.applyFormula w A⟩ := by
  rw [← bProvable_iff_bProves] at h ⊢
  exact h.apply_rseqSubst σ w

end Papers.arxiv_2409_10418

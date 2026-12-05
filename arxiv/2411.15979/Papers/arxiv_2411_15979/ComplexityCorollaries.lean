module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Azevedo de Amorim, Cheng Zhang,
   Marco Gaboardi, "Kleene algebra with commutativity conditions is undecidable",
   arXiv:2411.15979 (v1), https://arxiv.org/abs/2411.15979v1. Original paper copyright (c) 2024
   Arthur Azevedo de Amorim, Cheng Zhang, and Marco Gaboardi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Halting.Completeness
public import Papers.arxiv_2411_15979.CategoricalDiagrams
public import Papers.arxiv_2411_15979.EquationalEnumerability
public import Papers.arxiv_2411_15979.UndecidabilityReduction

/-!
# Complexity Completeness, Non-Star-Continuity of `FreeKA`, and `1∗` Errata Refutations

This module completes the remaining main corollaries and counterexample theorems of
`arXiv:2411.15979v1` under standard Lean axioms:

* **Theorem Complexity (`main.tex:954–984`)**: `\Sigma^0_1`-completeness
  (`REPred.IsManyOneComplete`) and creativity (`Set.IsCreative`) of the equational theories of
  `FreePreKA binaryCommSet.double` (`\mathcal{T}\ddot{\Sigma}`) and
  `FreeKA binaryCommSet.double` (`\mathcal{K}\ddot{\Sigma}`).
* **Non-`\Sigma^0_1` & non-star-continuity (`main.tex:149–156, 382–406`)**: equality in
  `RegLang binaryCommSet.double` is not computably enumerable
  (`not_rePred_regLang_binaryDouble_eq`), hence `freeKAToRegLang : FreeKA binaryCommSet.double →ₚₖ
  RegLang binaryCommSet.double` is not injective (`not_freeKAToRegLang_injective_binaryDouble`),
  `FreeKA binaryCommSet.double` is not star-continuous (`not_isStarContinuous_freeKA_binaryDouble`),
  and the dashed inclusion `starContKAToKA : StarContKACat ⥤ KACat` fails to commute with
  `regLangFunctor`/`freeKAFunctor` (`not_nonempty_regLang_comp_starContKAToKA_iso_freeKA`) and with
  `regMonoidLangFunctor`/`freeKAMonoidFunctor`.
* **`1∗` errata witnesses (`main.tex:550–554, 564–568, 598–600`)**: `langHom ((1 : FreePreKA X)∗)`
  is finite while `(1 : FreePreKA X)∗` differs from `∑ s ∈ l(1∗), ofS s` and `1∗ * allTrace X ≰
  allTrace X` for every finite `X`.

## Main declarations

* `Papers.arxiv_2411_15979.isManyOneComplete_freePreKA_binaryDouble_eq`,
  `Papers.arxiv_2411_15979.isCreative_freePreKA_binaryDouble_eq`,
  `Papers.arxiv_2411_15979.isManyOneComplete_freeKA_binaryDouble_eq`,
  `Papers.arxiv_2411_15979.isCreative_freeKA_binaryDouble_eq`: `\Sigma^0_1`-completeness and
  creativity of `\mathcal{T}\ddot{\Sigma}` and `\mathcal{K}\ddot{\Sigma}`.
* `Papers.arxiv_2411_15979.machineSoundnessRightExprNat`,
  `Papers.arxiv_2411_15979.binarySoundnessPair`,
  `Papers.arxiv_2411_15979.not_rePred_regLang_binaryDouble_eq`: non-enumerability of
  `RegLang binaryCommSet.double` equality via exact characterization of `¬ HaltsWith n false`.
* `Papers.arxiv_2411_15979.not_freeKAToRegLang_injective_binaryDouble`,
  `Papers.arxiv_2411_15979.exists_regLang_eq_not_freeKA_eq_binaryDouble`,
  `Papers.arxiv_2411_15979.not_isStarContinuous_freeKA_binaryDouble`,
  `Papers.arxiv_2411_15979.not_nonempty_regLang_comp_starContKAToKA_iso_freeKA`:
  non-star-continuity of `\mathcal{K}\ddot{\Sigma}` and failure of the dashed
  `StarContKACat ⥤ KACat` diagram in Figure 1.
* `Papers.arxiv_2411_15979.finite_langHom_kstar_one`,
  `Papers.arxiv_2411_15979.kstar_one_ne_sum_langHom`,
  `Papers.arxiv_2411_15979.kstar_one_eq_langHom_one_and_ne`,
  `Papers.arxiv_2411_15979.not_kstar_one_mul_allTrace_le`: `1∗` counterexamples to Section 2.2.

## Source correspondence

* `arXiv:2411.15979v1`, Section 1 (`main.tex:149–156`), Section 2.1 (`\label{fig:comm-set-diagram}`,
  `main.tex:382–406`), Section 2.2 (`main.tex:550–554, 564–568, 598–600`), and Section 3
  (Theorem Complexity, `main.tex:954–984`).
-/

public section

namespace Papers.arxiv_2411_15979

open CategoryTheory Encodable
open scoped Computability Papers.arxiv_2411_15979

universe u

/-! ### Section 1: `\Sigma^0_1`-Completeness of `FreePreKA` and `FreeKA` (`main.tex:954–984`) -/

section ComplexityTheorem

private theorem toFreeKA_mk_regExpr {X : CommSet.{u}} (r : RegularExpression X.carrier) :
    FreePreKA.toFreeKA (FreePreKA.mk r) = FreeKA.mk r := by
  induction r with
  | zero => exact map_zero FreePreKA.toFreeKA
  | epsilon => exact map_one FreePreKA.toFreeKA
  | char x => exact FreePreKA.toFreeKA_of x
  | plus p q ihp ihq =>
      change FreePreKA.toFreeKA (FreePreKA.mk p + FreePreKA.mk q) = FreeKA.mk p + FreeKA.mk q
      rw [map_add, ihp, ihq]
  | comp p q ihp ihq =>
      change FreePreKA.toFreeKA (FreePreKA.mk p * FreePreKA.mk q) = FreeKA.mk p * FreeKA.mk q
      rw [map_mul, ihp, ihq]
  | star p ihp =>
      change FreePreKA.toFreeKA ((FreePreKA.mk p)∗) = (FreeKA.mk p)∗
      rw [FreePreKA.toFreeKA.map_kstar, ihp]

/-- **Theorem Complexity (`main.tex:954–984`)**: equality in `FreePreKA binaryCommSet.double`
(`\mathcal{T}\ddot{\Sigma}`) is `\Sigma^0_1`-complete (`REPred.IsManyOneComplete`). -/
theorem isManyOneComplete_freePreKA_binaryDouble_eq :
    REPred.IsManyOneComplete fun
      p : RegularExpression binaryCommSet.double.carrier ×
          RegularExpression binaryCommSet.double.carrier ↦
        FreePreKA.mk p.1 = FreePreKA.mk p.2 :=
  isManyOneComplete_eq_of_factor_langHom FreePreKA.mk id langHom id
    (fun _ ↦ rfl) (fun _ ↦ rfl) Computable.id rePred_freePreKA_binaryDouble_eq

/-- Equality in `FreePreKA binaryCommSet.double` forms a creative set. -/
theorem isCreative_freePreKA_binaryDouble_eq :
    ({p : RegularExpression binaryCommSet.double.carrier ×
        RegularExpression binaryCommSet.double.carrier |
      FreePreKA.mk p.1 = FreePreKA.mk p.2}).IsCreative :=
  isManyOneComplete_freePreKA_binaryDouble_eq.isCreative

/-- **Theorem Complexity (`main.tex:954–984`)**: equality in `FreeKA binaryCommSet.double`
(`\mathcal{K}\ddot{\Sigma}`) is `\Sigma^0_1`-complete (`REPred.IsManyOneComplete`). -/
theorem isManyOneComplete_freeKA_binaryDouble_eq :
    REPred.IsManyOneComplete fun
      p : RegularExpression binaryCommSet.double.carrier ×
          RegularExpression binaryCommSet.double.carrier ↦
        FreeKA.mk p.1 = FreeKA.mk p.2 :=
  isManyOneComplete_eq_of_factor_langHom FreeKA.mk FreePreKA.toFreeKA freeKAToRegLang id
    (fun t ↦ by
      have h := DFunLike.congr_fun (freeKAToRegLang_comp_toFreeKA (X := binaryCommSet.double)) t
      rwa [PreKleeneHom.comp_apply] at h)
    (fun r ↦ (toFreeKA_mk_regExpr r).symm) Computable.id rePred_freeKA_binaryDouble_eq

/-- Equality in `FreeKA binaryCommSet.double` forms a creative set. -/
theorem isCreative_freeKA_binaryDouble_eq :
    ({p : RegularExpression binaryCommSet.double.carrier ×
        RegularExpression binaryCommSet.double.carrier |
      FreeKA.mk p.1 = FreeKA.mk p.2}).IsCreative :=
  isManyOneComplete_freeKA_binaryDouble_eq.isCreative

end ComplexityTheorem

/-! ### Section 2: Non-`\Sigma^0_1` Theory of `RegLang binaryCommSet.double` (`main.tex:149–156`) -/

section NonRERegLang

/-- Syntactic soundness upper-bound expression
`diag(Σ_M^*) (C_M + c₁)_r + diag(Σ_M^*) Σ_M^{≠} (Σ_M ⊕ Σ_M)^*` over `(machineCommSet ℕ).double`. -/
def machineSoundnessRightExprNat (M : FinTwoCounterMachine) :
    RegularExpression (machineCommSet ℕ).double.carrier :=
  let raw := M.rawTuple
  let qs := List.range (raw.1 + 1)
  diagAllTraceExpr qs * runningOrHaltTrueInrExpr qs +
    diagAllTraceExpr qs * neqExpr qs * allTraceExpr (machineDoubleSymList qs)

/-- Definitional unfolding lemma for `machineSoundnessRightExprNat`. -/
theorem machineSoundnessRightExprNat_def (M : FinTwoCounterMachine) :
    machineSoundnessRightExprNat M =
      let raw := M.rawTuple
      let qs := List.range (raw.1 + 1)
      diagAllTraceExpr qs * runningOrHaltTrueInrExpr qs +
        diagAllTraceExpr qs * neqExpr qs * allTraceExpr (machineDoubleSymList qs) := by
  rfl

/-- Computable binary soundness pair `(e_L, e_R')` over `binaryCommSet.double` for `(M, n)`. -/
def binarySoundnessPair (M : FinTwoCounterMachine) (n : ℕ) :
    RegularExpression binaryCommSet.double.carrier ×
      RegularExpression binaryCommSet.double.carrier :=
  (regSubst encodeDoubleSymNatExpr (machineLeftExprNat M n),
    regSubst encodeDoubleSymNatExpr (machineSoundnessRightExprNat M))

/-- Definitional unfolding lemma for `binarySoundnessPair`. -/
theorem binarySoundnessPair_def (M : FinTwoCounterMachine) (n : ℕ) :
    binarySoundnessPair M n =
      (regSubst encodeDoubleSymNatExpr (machineLeftExprNat M n),
        regSubst encodeDoubleSymNatExpr (machineSoundnessRightExprNat M)) := by
  rfl

/-- `binarySoundnessPair` is primitive recursive in `(M, n)`. -/
theorem primrec₂_binarySoundnessPair : Primrec₂ binarySoundnessPair := by
  refine Primrec₂.mk ?_
  have hfst : Primrec fun p : FinTwoCounterMachine × ℕ ↦ (binaryCompletenessPair p.1 p.2).1 :=
    Primrec.fst.comp (primrec₂_binaryCompletenessPair.comp Primrec.fst Primrec.snd)
  have hfst' : Primrec fun p : FinTwoCounterMachine × ℕ ↦
      regSubst encodeDoubleSymNatExpr (machineLeftExprNat p.1 p.2) :=
    hfst.of_eq fun p ↦ congrArg Prod.fst (binaryCompletenessPair_def p.1 p.2)
  have hraw : Primrec fun M : FinTwoCounterMachine ↦ M.rawTuple :=
    primrec_finTwoCounterMachine_rawTuple
  have hqs : Primrec fun M : FinTwoCounterMachine ↦ List.range (M.rawTuple.1 + 1) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp hraw))
  have hchar : Primrec₂ fun (_ : FinTwoCounterMachine)
      (x : (machineCommSet ℕ).double.carrier) ↦ RegularExpression.char x :=
    Primrec₂.mk <| primrec_regExpr_char.comp Primrec.snd
  have hall : Primrec fun M : FinTwoCounterMachine ↦
      allTraceExpr (machineDoubleSymList (List.range (M.rawTuple.1 + 1))) :=
    (primrec_regExpr_star.comp (primrec_sumRegExpr.comp
      (Primrec.list_map (primrec_machineDoubleSymListNat.comp hqs) hchar))).of_eq
      fun M ↦ (allTraceExpr_def _).symm
  have hdiag := primrec_diagAllTraceExprNat.comp hqs
  have hR : Primrec fun M : FinTwoCounterMachine ↦ machineSoundnessRightExprNat M :=
    (primrec₂_regExpr_plus.comp
      (primrec₂_regExpr_comp.comp hdiag (primrec_runningOrHaltTrueInrExprNat.comp hqs))
      (primrec₂_regExpr_comp.comp
        (primrec₂_regExpr_comp.comp hdiag (primrec_neqExprNat.comp hqs)) hall)).of_eq
      fun M ↦ (machineSoundnessRightExprNat_def M).symm
  have henc : Primrec₂ fun (_ : Unit) (x : (machineCommSet ℕ).double.carrier) ↦
      encodeDoubleSymNatExpr x := Primrec₂.mk <| primrec_encodeDoubleSymNatExpr.comp Primrec.snd
  have hsubst : Primrec fun r : RegularExpression (machineCommSet ℕ).double.carrier ↦
      regSubst encodeDoubleSymNatExpr r :=
    (primrec_regSubst henc).comp (Primrec.const ()) Primrec.id
  exact (hfst'.pair (hsubst.comp (hR.comp Primrec.fst))).of_eq
    fun p ↦ (binarySoundnessPair_def p.1 p.2).symm

private theorem mem_machineSymList_of_mem' {Q : Type*} {qs : List Q} (hqs : ∀ q : Q, q ∈ qs)
    (sym : MachineSym Q) : sym ∈ machineSymList qs := by
  cases sym with
  | state q => rw [machineSymList_def]; exact List.mem_append_left _ (List.mem_map_of_mem (hqs q))
  | symA | symB => simp [machineSymList_def]
  | haltSym x => cases x <;> simp [machineSymList_def]

/-- The first component of `binarySoundnessPair M n` represents `s_r R_M^*`. -/
theorem mk_binarySoundnessPair_fst (M : FinTwoCounterMachine) (n : ℕ) :
    FreePreKA.mk (binarySoundnessPair M n).1 =
      encodeDoubleHom
        (inrT (FreePreKA.ofS (configTrace n 0 M.machine.init)) * (M.machine.transitionRel)∗) := by
  rw [binarySoundnessPair_def]
  have h := mk_binaryCompletenessPair_fst M n
  rwa [binaryCompletenessPair_def] at h

/-- The second component of `binarySoundnessPair M n` represents the binary encoding of the
soundness upper bound in `FreePreKA binaryCommSet.double`. -/
theorem mk_binarySoundnessPair_snd (M : FinTwoCounterMachine) (n : ℕ) :
    FreePreKA.mk (binarySoundnessPair M n).2 =
      encodeDoubleHom
        (diagT (allTrace (machineCommSet (Fin (M.numStates + 1)))) *
            inrT (runningConfigs (Fin (M.numStates + 1)) +
              FreePreKA.of (MachineSym.haltSym true :
                (machineCommSet (Fin (M.numStates + 1))).carrier)) +
          diagT (allTrace (machineCommSet (Fin (M.numStates + 1)))) *
            neqTerm (machineCommSet (Fin (M.numStates + 1))) *
            allTrace (machineCommSet (Fin (M.numStates + 1))).double) := by
  let qs := List.finRange (M.numStates + 1)
  let eR' : RegularExpression (machineCommSet (Fin (M.numStates + 1))).double.carrier :=
    diagAllTraceExpr qs * runningOrHaltTrueInrExpr qs +
      diagAllTraceExpr qs * neqExpr qs * allTraceExpr (machineDoubleSymList qs)
  have hall : allTraceExpr (machineDoubleSymList (List.range (M.numStates + 1))) =
      (allTraceExpr (machineDoubleSymList qs)).map liftMachineDouble := by
    rw [allTraceExpr_def, allTraceExpr_def, regExpr_map_star, ← sumRegExpr_map,
      ← list_map_val_finRange, machineDoubleSymList_map]
    congr 2
    change List.map RegularExpression.char
        (List.map liftMachineDouble (machineDoubleSymList qs)) =
      List.map (RegularExpression.map liftMachineDouble)
        (List.map RegularExpression.char (machineDoubleSymList qs))
    rw [List.map_map, List.map_map]
    rfl
  have hmap : machineSoundnessRightExprNat M = eR'.map liftMachineDouble := by
    have hk : M.rawTuple.1 = M.numStates := by rw [FinTwoCounterMachine.rawTuple_def]
    rw [machineSoundnessRightExprNat_def]
    dsimp only
    rw [hk, regExpr_map_add, regExpr_map_mul, regExpr_map_mul,
      regExpr_map_mul, diagAllTraceExpr_range, runningOrHaltTrueInrExpr_range, neqExpr_range, hall]
  have hqs : ∀ q : Fin (M.numStates + 1), q ∈ qs := fun q ↦ List.mem_finRange q
  have hsyms : ∀ x : (machineCommSet (Fin (M.numStates + 1))).double.carrier,
      x ∈ machineDoubleSymList qs := by
    intro x
    rw [machineDoubleSymList_def]
    rcases x with sym | sym
    · exact List.mem_append_left _ (List.mem_map_of_mem (mem_machineSymList_of_mem' hqs sym))
    · exact List.mem_append_right _ (List.mem_map_of_mem (mem_machineSymList_of_mem' hqs sym))
  rw [binarySoundnessPair_def, hmap, regSubst_encodeDoubleSymNatExpr_map, mk_encodeDoubleRegExpr]
  congr 1
  rw [FreePreKA.mk_add, FreePreKA.mk_mul, FreePreKA.mk_mul, FreePreKA.mk_mul,
    mk_diagAllTraceExpr hqs, mk_runningOrHaltTrueInrExpr hqs, mk_neqExpr hqs,
    mk_allTraceExpr_of_mem hsyms]

private theorem mem_langHom_inrS_mul_transitionRel_pow_or {Q : Type u} [Fintype Q]
    [Fintype (machineCommSet Q)] [DecidableEq (machineCommSet Q)]
    [Fintype (machineCommSet Q).double]
    (M : TwoCounterMachine Q) {s₀ : TraceMonoid (machineCommSet Q)}
    (hs₀ : FreePreKA.ofS s₀ ≤ allConfigs Q) (k : ℕ)
    {t : TraceMonoid (machineCommSet Q).double}
    (ht : t ∈ langHom (inrT (FreePreKA.ofS s₀) * (M.transitionRel) ^ k)) :
    (∃ u s : TraceMonoid (machineCommSet Q),
      Relation.ReflTransGen (Relates M.transitionRel) s₀ s ∧
        FreePreKA.ofS s ≤ allConfigs Q ∧ t = diagS u * inrS s) ∨
      t ∈ langHom (diagT (allTrace (machineCommSet Q)) * neqTerm (machineCommSet Q) *
        allTrace (machineCommSet Q).double) := by
  induction k generalizing t with
  | zero =>
      rw [pow_zero, mul_one, langHom_inrT, langHom_ofS, inrL_ofS, RegLang.mem_ofS] at ht
      subst ht
      exact Or.inl ⟨1, s₀, Relation.ReflTransGen.refl, hs₀, by rw [map_one, one_mul]⟩
  | succ k ih =>
      rw [pow_succ, ← mul_assoc (inrT (FreePreKA.ofS s₀)), map_mul, RegMonoidLang.mem_mul] at ht
      obtain ⟨t₁, ht₁, p, hp, rfl⟩ := ht
      let a : TraceMonoid (machineCommSet Q) := projLeftS p
      let b : TraceMonoid (machineCommSet Q) := projRightS p
      have hp_le : FreePreKA.ofS p ≤ M.transitionRel := ofS_le_iff_mem_langHom.mpr hp
      have hrel : Relates M.transitionRel a b :=
        relates_iff.mpr (by rwa [inlS_projLeftS_mul_inrS_projRightS])
      have ha : FreePreKA.ofS a ≤ allConfigs Q := by
        simpa only [projLeftT_ofS] using (projLeftT.mono hp_le).trans M.transitionRel_projLeft_le
      have hb : FreePreKA.ofS b ≤ allConfigs Q := by
        simpa only [projRightT_ofS] using (projRightT.mono hp_le).trans M.transitionRel_projRight_le
      rcases ih ht₁ with ⟨u, s, hreach, hs_le, rfl⟩ | hmismatch
      · by_cases hsa : s = a
        · subst hsa
          refine Or.inl ⟨u * a, b, hreach.tail hrel, hb, ?_⟩
          conv_lhs => rw [← inlS_projLeftS_mul_inrS_projRightS p]
          calc
            (diagS u * inrS a) * (inlS a * inrS b)
              = diagS u * ((inrS a * inlS a) * inrS b) := by simp only [mul_assoc]
            _ = diagS u * ((inlS a * inrS a) * inrS b) := by rw [inlS_mul_inrS_comm]
            _ = diagS u * (diagS a * inrS b) := by rw [← diagS_eq_inlS_mul_inrS]
            _ = diagS (u * a) * inrS b := by rw [map_mul diagS, mul_assoc]
        · right
          have hnp₁ : ¬ IsTracePrefix s a :=
            fun hpf ↦ hsa (isPrefixFree_iff.mp allConfigs_isPrefixFree s a hs_le ha hpf)
          have hnp₂ : ¬ IsTracePrefix a s :=
            fun hpf ↦ hsa (isPrefixFree_iff.mp allConfigs_isPrefixFree a s ha hs_le hpf).symm
          have hmid_le : FreePreKA.ofS (inrS s * inlS a * inrS b) ≤
              diagT (allTrace (machineCommSet Q)) * neqTerm (machineCommSet Q) *
                allTrace (machineCommSet Q).double := by
            refine le_trans ?_ (mismatch_le hnp₁ hnp₂)
            rw [map_mul, map_mul, inrT_ofS, inlT_ofS]
            exact mul_right_mono (ofS_le_allTrace (inrS b))
          have hmid_mem := ofS_le_iff_mem_langHom.mp hmid_le
          rw [map_mul, map_mul, RegMonoidLang.mem_mul] at hmid_mem
          obtain ⟨dm, hdm, z, hz, hdmz⟩ := hmid_mem
          rw [RegMonoidLang.mem_mul] at hdm
          obtain ⟨d, hd, m, hm, rfl⟩ := hdm
          rw [← SetLike.mem_coe, langHom_diagT, coe_diagL] at hd
          obtain ⟨w, _, rfl⟩ := hd
          rw [map_mul, map_mul, RegMonoidLang.mem_mul]
          refine ⟨diagS (u * w) * m, RegMonoidLang.mem_mul.mpr ⟨diagS (u * w), ?_, m, hm, rfl⟩,
            z, hz, ?_⟩
          · rw [← SetLike.mem_coe, langHom_diagT, coe_diagL]
            refine ⟨u * w, ?_, rfl⟩
            rw [langHom_allTrace]
            exact Set.mem_univ _
          · exact (calc
              (diagS u * inrS s) * p
                = (diagS u * inrS s) * (inlS a * inrS b) := by
                    rw [← inlS_projLeftS_mul_inrS_projRightS p]
              _ = diagS u * (inrS s * inlS a * inrS b) := by simp only [mul_assoc]
              _ = diagS u * ((diagS w * m) * z) := by rw [← hdmz]
              _ = (diagS (u * w) * m) * z := by
                    rw [map_mul diagS, mul_assoc, mul_assoc, mul_assoc]).symm
      · right
        rw [map_mul, map_mul, RegMonoidLang.mem_mul] at hmismatch ⊢
        obtain ⟨dm, hdm, z, _, rfl⟩ := hmismatch
        refine ⟨dm, hdm, z * p, ?_, (mul_assoc dm z p).symm⟩
        rw [← SetLike.mem_coe, langHom_allTrace]
        exact Set.mem_univ _

/-- Exact language characterization of non-rejection:
`langHom (s_r R_M^*) ≤ langHom (soundness RHS)` holds iff `¬ M.HaltsWith n false`. -/
theorem langHom_machineLeft_le_soundnessRight_iff {Q : Type u} [Fintype Q]
    [Fintype (machineCommSet Q)] [DecidableEq (machineCommSet Q)]
    [Fintype (machineCommSet Q).double]
    (M : TwoCounterMachine Q) (n : ℕ) :
    langHom (inrT (FreePreKA.ofS (configTrace n 0 M.init)) * (M.transitionRel)∗) ≤
        langHom
          (diagT (allTrace (machineCommSet Q)) *
              inrT (runningConfigs Q +
                FreePreKA.of (MachineSym.haltSym true : (machineCommSet Q).carrier)) +
            diagT (allTrace (machineCommSet Q)) * neqTerm (machineCommSet Q) *
              allTrace (machineCommSet Q).double) ↔
      ¬ M.HaltsWith n false := by
  constructor
  · intro hle hfalse
    exact Bool.noConfusion
      (M.soundness_halt (ofS_configTrace_le_allConfigs n 0 M.init) hle
        (TwoCounterMachine.haltsWith_iff.mp hfalse))
  · intro hnotFalse
    rw [RegMonoidLang.le_iff_subset]
    intro t ht
    rw [SetLike.mem_coe, map_mul, langHom.map_kstar, RegMonoidLang.mem_mul] at ht
    obtain ⟨t₀, ht₀, t₁, ht₁, rfl⟩ := ht
    rw [RegMonoidLang.mem_kstar] at ht₁
    obtain ⟨k, hk⟩ := ht₁
    rw [← map_pow langHom] at hk
    have hmul : t₀ * t₁ ∈
        langHom (inrT (FreePreKA.ofS (configTrace n 0 M.init)) * (M.transitionRel) ^ k) := by
      rw [map_mul]
      exact RegMonoidLang.mem_mul.mpr ⟨t₀, ht₀, t₁, hk, rfl⟩
    rcases mem_langHom_inrS_mul_transitionRel_pow_or M
        (ofS_configTrace_le_allConfigs n 0 M.init) k hmul with
        ⟨u, s, hreach, hs_le, heq⟩ | hmismatch
    · rw [heq, SetLike.mem_coe, map_add, RegMonoidLang.mem_add]
      left
      have hu : diagS u ∈ langHom (diagT (allTrace (machineCommSet Q))) := by
        rw [← SetLike.mem_coe, langHom_diagT, coe_diagL]
        refine ⟨u, ?_, rfl⟩
        rw [langHom_allTrace]
        exact Set.mem_univ _
      rw [map_mul, RegMonoidLang.mem_mul]
      rcases (ofS_le_allConfigs_iff s).mp hs_le with ⟨n', m', q', rfl⟩ | ⟨x, rfl⟩
      · refine ⟨diagS u, hu, inrS (configTrace n' m' q'), ?_, rfl⟩
        refine ofS_le_iff_mem_langHom.mp ?_
        rw [← inrT_ofS]
        exact inrT.mono ((ofS_configTrace_le_runningConfigs n' m' q').trans le_sup_left)
      · cases x
        · exact False.elim (hnotFalse (TwoCounterMachine.haltsWith_iff.mpr hreach))
        · refine ⟨diagS u, hu, inrS (haltTrace true), ?_, rfl⟩
          refine ofS_le_iff_mem_langHom.mp ?_
          have hhalt : FreePreKA.ofS (haltTrace (Q := Q) true) =
              FreePreKA.of (X := machineCommSet Q) (MachineSym.haltSym true) := by
            rw [haltTrace_def]
            exact FreePreKA.ofS_of (X := machineCommSet Q) (MachineSym.haltSym true)
          rw [← inrT_ofS, hhalt]
          exact inrT.mono le_sup_right
    · rw [SetLike.mem_coe, map_add, RegMonoidLang.mem_add]
      exact Or.inr hmismatch

/-- Binary soundness equivalence: `langHom (e_L + e_R') = langHom e_R'` iff
`¬ M.machine.HaltsWith n false` (`(M, n) ∉ acceptsZeroSet`). -/
theorem langHom_binarySoundnessPair_iff (M : FinTwoCounterMachine) (n : ℕ) :
    langHom (FreePreKA.mk ((binarySoundnessPair M n).1 + (binarySoundnessPair M n).2)) =
        langHom (FreePreKA.mk (binarySoundnessPair M n).2) ↔
      (M, n) ∉ acceptsZeroSet := by
  rw [mem_acceptsZeroSet, FreePreKA.mk_add, map_add, add_eq_right_iff_le,
    mk_binarySoundnessPair_fst, mk_binarySoundnessPair_snd, langHom_encodeDoubleHom,
    langHom_encodeDoubleHom, regMonoidLang_map_encodeDoubleTraceHom_le_iff]
  exact langHom_machineLeft_le_soundnessRight_iff M.machine n

/-- **Non-`\Sigma^0_1` (`main.tex:149–156`)**: equality of regular trace languages in
`RegLang binaryCommSet.double` (`\mathcal{L}\ddot{\Sigma}`) is not computably enumerable. -/
theorem not_rePred_regLang_binaryDouble_eq :
    ¬ REPred fun p : RegularExpression binaryCommSet.double.carrier ×
        RegularExpression binaryCommSet.double.carrier ↦
      langHom (FreePreKA.mk p.1) = langHom (FreePreKA.mk p.2) := by
  intro hre
  let f : FinTwoCounterMachine × ℕ →
      RegularExpression binaryCommSet.double.carrier ×
        RegularExpression binaryCommSet.double.carrier := fun q ↦
    let p := binarySoundnessPair q.1 q.2
    (p.1 + p.2, p.2)
  have hf_comp : Computable f := by
    have hpair : Computable fun q : FinTwoCounterMachine × ℕ ↦ binarySoundnessPair q.1 q.2 :=
      primrec₂_binarySoundnessPair.to_comp
    exact ((primrec₂_regExpr_plus.to_comp.comp
        (Computable.fst.comp hpair) (Computable.snd.comp hpair)).pair
      (Computable.snd.comp hpair))
  have hred : (fun q : FinTwoCounterMachine × ℕ ↦ ¬ q ∈ acceptsZeroSet) ≤₀
      (fun p : RegularExpression binaryCommSet.double.carrier ×
          RegularExpression binaryCommSet.double.carrier ↦
        langHom (FreePreKA.mk p.1) = langHom (FreePreKA.mk p.2)) :=
    ⟨f, hf_comp, fun ⟨M, n⟩ ↦ (langHom_binarySoundnessPair_iff M n).symm⟩
  have hre_compl : REPred fun q : FinTwoCounterMachine × ℕ ↦ ¬ q ∈ acceptsZeroSet :=
    REPred.of_manyOneReducible hred hre
  have hcomp : ComputablePred (· ∈ acceptsZeroSet) :=
    ComputablePred.computable_iff_re_compl_re'.mpr ⟨rePred_acceptsZeroSet, hre_compl⟩
  exact acceptsOneSet_effectivelyInseparable_acceptsZeroSet.not_computablePred_right hcomp

end NonRERegLang

/-! ### Section 3: Non-Star-Continuity of `FreeKA binaryCommSet.double` (`main.tex:154–156`)
-/

section NonStarContinuous

/-- The language interpretation `freeKAToRegLang : FreeKA binaryCommSet.double →ₚₖ
RegLang binaryCommSet.double` is not injective. -/
theorem not_freeKAToRegLang_injective_binaryDouble :
    ¬ Function.Injective (freeKAToRegLang (X := binaryCommSet.double)) := by
  intro hinj
  have heqv : ∀ p : RegularExpression binaryCommSet.double.carrier ×
      RegularExpression binaryCommSet.double.carrier,
      FreeKA.mk p.1 = FreeKA.mk p.2 ↔
        langHom (FreePreKA.mk p.1) = langHom (FreePreKA.mk p.2) := by
    intro ⟨r₁, r₂⟩
    have h₁ : freeKAToRegLang (FreeKA.mk r₁) = langHom (FreePreKA.mk r₁) := by
      have hc := DFunLike.congr_fun
        (freeKAToRegLang_comp_toFreeKA (X := binaryCommSet.double)) (FreePreKA.mk r₁)
      rwa [PreKleeneHom.comp_apply, toFreeKA_mk_regExpr] at hc
    have h₂ : freeKAToRegLang (FreeKA.mk r₂) = langHom (FreePreKA.mk r₂) := by
      have hc := DFunLike.congr_fun
        (freeKAToRegLang_comp_toFreeKA (X := binaryCommSet.double)) (FreePreKA.mk r₂)
      rwa [PreKleeneHom.comp_apply, toFreeKA_mk_regExpr] at hc
    rw [← h₁, ← h₂]
    exact hinj.eq_iff.symm
  exact not_rePred_regLang_binaryDouble_eq (rePred_freeKA_binaryDouble_eq.of_eq heqv)

/-- **Gap witness (`main.tex:154–156`)**: there exist distinct elements of
`FreeKA binaryCommSet.double` whose regular languages coincide. -/
theorem exists_regLang_eq_not_freeKA_eq_binaryDouble :
    ∃ e₁ e₂ : FreeKA binaryCommSet.double,
      freeKAToRegLang e₁ = freeKAToRegLang e₂ ∧ e₁ ≠ e₂ := by
  by_contra h
  push Not at h
  exact not_freeKAToRegLang_injective_binaryDouble fun _ _ heq ↦ h _ _ heq

/-- **Non-star-continuity**: `FreeKA binaryCommSet.double` (`\mathcal{K}\ddot{\Sigma}`) is not a
star-continuous Kleene algebra (`main.tex:154–156`). -/
theorem not_isStarContinuous_freeKA_binaryDouble :
    ¬ IsStarContinuousKleeneAlgebra (FreeKA binaryCommSet.double) := by
  intro hsc
  obtain ⟨g, hg⟩ := exists_unique_factor_through_langHom
    (FreePreKA.toFreeKA (X := binaryCommSet.double))
  refine not_freeKAToRegLang_injective_binaryDouble fun e₁ e₂ heq ↦ ?_
  obtain ⟨t₁, rfl⟩ := FreePreKA.toFreeKA_surjective e₁
  obtain ⟨t₂, rfl⟩ := FreePreKA.toFreeKA_surjective e₂
  have hL : langHom t₁ = langHom t₂ := by
    have h1 := DFunLike.congr_fun
      (freeKAToRegLang_comp_toFreeKA (X := binaryCommSet.double)) t₁
    have h2 := DFunLike.congr_fun
      (freeKAToRegLang_comp_toFreeKA (X := binaryCommSet.double)) t₂
    rw [PreKleeneHom.comp_apply] at h1 h2
    rwa [← h1, ← h2]
  have h1' := DFunLike.congr_fun hg.1 t₁
  have h2' := DFunLike.congr_fun hg.1 t₂
  rw [PreKleeneHom.comp_apply] at h1' h2'
  rw [← h1', ← h2', hL]

/-- `KACat.of (FreeKA binaryCommSet.double)` is not isomorphic in `KACat` to the image of any
star-continuous Kleene algebra. -/
theorem not_exists_starContKACat_iso_freeKA_binaryDouble :
    ¬ ∃ A : StarContKACat.{0},
      Nonempty (starContKAToKA.obj A ≅ KACat.of (FreeKA binaryCommSet.double)) := by
  rintro ⟨A, ⟨iso⟩⟩
  let f : (A : Type) →ₚₖ FreeKA binaryCommSet.double := iso.hom
  let g : FreeKA binaryCommSet.double →ₚₖ (A : Type) := iso.inv
  have hfg_hom : f.comp g = PreKleeneHom.id (FreeKA binaryCommSet.double) := iso.inv_hom_id
  have hfg : ∀ y : FreeKA binaryCommSet.double, f (g y) = y := fun y ↦ by
    have h := DFunLike.congr_fun hfg_hom y
    rwa [PreKleeneHom.comp_apply, PreKleeneHom.id_apply] at h
  refine not_isStarContinuous_freeKA_binaryDouble ⟨fun p q r ↦ ?_⟩
  refine ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ mul_pow_mul_le_preKstar p q r n, fun b hb ↦ ?_⟩
  rw [← hfg (p * q∗ * r), ← hfg b]
  refine f.mono ?_
  have hmap : g (p * q∗ * r) = g p * (g q)∗ * g r := by simp
  rw [hmap, mul_preKstar_mul_le_iff]
  intro n
  have hn : g (p * q ^ n * r) = g p * (g q) ^ n * g r := by simp
  rw [← hn]
  exact g.mono (hb ⟨n, rfl⟩)

/-- Non-commutativity of the dashed inclusion `starContKAToKA` at `binaryCommSet.double`:
`starContKAToKA.obj (regLangFunctor.obj (CommSetCat.of binaryCommSet.double))` is not isomorphic
to `freeKAFunctor.obj (CommSetCat.of binaryCommSet.double)` in `KACat` (`fig:comm-set-diagram`). -/
theorem isEmpty_starContKAToKA_regLang_iso_freeKA_binaryDouble :
    IsEmpty (starContKAToKA.obj (regLangFunctor.obj (CommSetCat.of binaryCommSet.double)) ≅
      freeKAFunctor.obj (CommSetCat.of binaryCommSet.double)) :=
  ⟨fun iso ↦ not_exists_starContKACat_iso_freeKA_binaryDouble
    ⟨regLangFunctor.obj (CommSetCat.of binaryCommSet.double), ⟨iso⟩⟩⟩

/-- Functorial form (`main.tex:382–406`): `regLangFunctor ⋙ starContKAToKA` is not naturally
isomorphic to `freeKAFunctor`. -/
theorem not_nonempty_regLang_comp_starContKAToKA_iso_freeKA :
    ¬ Nonempty (regLangFunctor.{0} ⋙ starContKAToKA.{0} ≅ freeKAFunctor.{0}) := by
  rintro ⟨η⟩
  exact isEmpty_starContKAToKA_regLang_iso_freeKA_binaryDouble.false
    (η.app (CommSetCat.of binaryCommSet.double))

/-- `FreeKA binaryCommSet.double` and `RegLang binaryCommSet.double` are not isomorphic as
pre-Kleene algebras. -/
theorem isEmpty_freeKA_equiv_regLang_binaryDouble :
    IsEmpty (FreeKA binaryCommSet.double ≃ₚₖ RegLang binaryCommSet.double) := by
  refine ⟨fun e ↦ isEmpty_starContKAToKA_regLang_iso_freeKA_binaryDouble.false ?_⟩
  exact
    { hom := e.symm.toPreKleeneHom
      inv := e.toPreKleeneHom
      hom_inv_id := by
        change e.toPreKleeneHom.comp e.symm.toPreKleeneHom = PreKleeneHom.id _
        refine DFunLike.ext _ _ fun L ↦ ?_
        rw [PreKleeneHom.comp_apply, PreKleeneHom.id_apply]
        simp
      inv_hom_id := by
        change e.symm.toPreKleeneHom.comp e.toPreKleeneHom = PreKleeneHom.id _
        refine DFunLike.ext _ _ fun x ↦ ?_
        rw [PreKleeneHom.comp_apply, PreKleeneHom.id_apply]
        simp }

/-- Monoid-level non-commutativity of `starContKAToKA` at `TraceMonoid binaryCommSet.double`:
`starContKAToKA.obj (regMonoidLangFunctor.obj (MonCat.of (TraceMonoid binaryCommSet.double)))` is
not isomorphic to `freeKAMonoidFunctor.obj (MonCat.of (TraceMonoid binaryCommSet.double))`. -/
theorem isEmpty_starContKAToKA_regMonoidLang_iso_freeKAMonoid_binaryDouble :
    IsEmpty (starContKAToKA.obj
        (regMonoidLangFunctor.obj (MonCat.of (TraceMonoid binaryCommSet.double))) ≅
      freeKAMonoidFunctor.obj (MonCat.of (TraceMonoid binaryCommSet.double))) := by
  refine ⟨fun iso ↦ isEmpty_freeKA_equiv_regLang_binaryDouble.false ?_⟩
  let isoL : regLangFunctor.obj (CommSetCat.of binaryCommSet.double) ≅
      regMonoidLangFunctor.obj (MonCat.of (TraceMonoid binaryCommSet.double)) :=
    traceMonoidCompRegMonoidLangIso.app (CommSetCat.of binaryCommSet.double)
  let isoK : freeKAFunctor.obj (CommSetCat.of binaryCommSet.double) ≅
      freeKAMonoidFunctor.obj (MonCat.of (TraceMonoid binaryCommSet.double)) :=
    traceMonoidCompFreeKAMonoidIso.app (CommSetCat.of binaryCommSet.double)
  exact KACat.isoToEquiv (isoK ≪≫ iso.symm ≪≫ starContKAToKA.mapIso isoL.symm)

end NonStarContinuous

/-! ### Section 4: `1∗` Errata Refutations (`main.tex:550–554, 564–568, 598–600`) -/

section OneStarErrata

/-- The language `langHom ((1 : FreePreKA X)∗)` is finite (a singleton). -/
theorem finite_langHom_kstar_one {X : CommSet.{u}} :
    ((langHom ((1 : FreePreKA X)∗) : RegLang X) : Set (TraceMonoid X)).Finite := by
  rw [langHom_kstar_one, RegMonoidLang.coe_one]
  exact Set.finite_singleton 1

/-- Counterexample to `thm:finite-term` (`main.tex:550–554`): `langHom ((1 : FreePreKA X)∗)` is
finite, yet `(1 : FreePreKA X)∗ ≠ ∑ s ∈ hfin.toFinset, FreePreKA.ofS s`. -/
theorem kstar_one_ne_sum_langHom (X : CommSet.{u}) :
    ((1 : FreePreKA X)∗) ≠
      ∑ s ∈ (finite_langHom_kstar_one (X := X)).toFinset, FreePreKA.ofS s := by
  have hset : (finite_langHom_kstar_one (X := X)).toFinset = {1} := by
    ext s
    rw [Set.Finite.mem_toFinset]
    change s ∈ langHom ((1 : FreePreKA X)∗) ↔ s ∈ ({1} : Finset (TraceMonoid X))
    rw [langHom_kstar_one, RegMonoidLang.mem_one, Finset.mem_singleton]
  rw [hset, Finset.sum_singleton, map_one]
  exact kstar_one_freePreKA_ne_one X

/-- Counterexample to `thm:finiteness-injective` (`main.tex:564–568`): `(1 : FreePreKA X)∗` and
`1` have the same finite language, yet `(1 : FreePreKA X)∗ ≠ 1`. -/
theorem kstar_one_eq_langHom_one_and_ne (X : CommSet.{u}) :
    langHom ((1 : FreePreKA X)∗) = langHom (1 : FreePreKA X) ∧ ((1 : FreePreKA X)∗) ≠ 1 :=
  ⟨by rw [langHom_kstar_one, map_one], kstar_one_freePreKA_ne_one X⟩

/-- Counterexample to `main.tex:598–600` (`e * X∗ ≤ X∗`): for `e = (1 : FreePreKA X)∗` and any
finite commutable set `X`, `(1 : FreePreKA X)∗ * allTrace X ≰ allTrace X`. -/
theorem not_kstar_one_mul_allTrace_le (X : CommSet.{u}) [Fintype X] :
    ¬ ((1 : FreePreKA X)∗ * allTrace X ≤ allTrace X) := by
  let f : CommHom X (monoidToCommSet KozenPreKA) :=
    ⟨fun _ ↦ (0 : KozenPreKA), fun _ ↦ (monoidToCommSet KozenPreKA).comm_refl _⟩
  let φ : FreePreKA X →ₚₖ KozenPreKA := FreePreKA.lift f
  intro hle
  have h1 := φ.mono hle
  have hall : φ (allTrace X) = (0 : KozenPreKA)∗ := by
    rw [allTrace_def, allCharTerm_def, φ.map_kstar, preKleeneHom_map_finset_sum]
    have hzero : (∑ x : X, φ (FreePreKA.of x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      change FreePreKA.lift f (FreePreKA.of x) = 0
      exact FreePreKA.lift_of f x
    rw [hzero]
  rw [map_mul, φ.map_kstar, map_one, hall, preKstar_zero (α := KozenPreKA), mul_one] at h1
  exact KozenPreKA.kstar_one_ne_one (le_antisymm h1 (one_le_preKstar 1))

end OneStarErrata

end Papers.arxiv_2411_15979

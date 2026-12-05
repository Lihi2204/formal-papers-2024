module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Kumar, Harshdeep Singh, Indivar
   Gupta, Ashok Ji Gupta, "Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of
   Operation", arXiv:2408.04490 (v1), https://arxiv.org/abs/2408.04490. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Papers.arxiv_2408_04490.SecurityGames
public import Papers.arxiv_2408_04490.StringTransformations
public import Papers.arxiv_2408_04490.SebqScheme
public import Papers.arxiv_2408_04490.SecurityAnalysis
public import Papers.arxiv_2408_04490.LeftOrRightSecurity

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Transformed Scheme $\widetilde{\mathrm{SEBQ}}$, Erratum 2, and Authenticated Repair

Formalization of Algorithm `\ref{se_trans}` ($\widetilde{\mathrm{SEBQ}}$) and the succeeding
IND-CCA2 claim in Section `\ref{sec:security analysis of MOBQ}` of Kumar, Singh, Gupta, and Gupta,
*"Symmetric Encryption Scheme Based on Quasigroup Using Chained Mode of Operation"*
(`arXiv:2408.04490v1`), in Lean with standard Lean axioms:

1. **Transformed Scheme $\widetilde{\mathrm{SEBQ}}$ and Erratum 2 Counterexamples**:
   - `uniformIVPMF`, `tildeSebqScheme`, `tildeSebqScheme_correct` (`0 < a`).
   - `tildeSebqScheme_indCca_adv_eq_one` (for all `k ≥ 1`, `k₀ : ℕ`, `a > 1`, arbitrary `G`),
     `tildeSebqScheme_lorCca_adv_eq_one`, `tildeSebqMultiBlockCcaAdv`,
     `tildeSebqMultiBlockCca_adv_eq_one` (`1` decryption query at `l = 2, k = 1`),
     `tildeSebqMultiBlockLorCca_adv_eq_one`, and `tildeSebqZeroQueryCpaAdv` /
     `tildeSebq_zeroQuery_indCpa_adv_eq_one` (`0`-query IND-CPA attack at `k = 1, l = 1, a = 2`
     for arbitrary unkeyed `G`).
2. **Authenticated Encrypt-then-MAC Construction and Conditional Reduction**:
   - `repairedTildeSebqScheme`, `repairedTildeSebqScheme_correct`.
   - `translateCcaToTildeCpa`, `repairedToTildeCpaAdvWithKey`,
     `repairedToTildeCpaAdvWithKey_encQueryBound`, `bestMacKey`, `repairedToTildeCpaAdv`,
     `repairedToTildeCpaAdv_encQueryBound` (guarded by `[Finite Tag]`).
   - `repairedForgeOracle`, `repairedMacForgeExp`, `repairedMacForgeProb`,
     `repairedTildeSebqScheme_indCca_bound`, and `repairedTildeSebqScheme_lorCca_bound`.

## Formalization Notes

- **Erratum 2 (Algorithm `se_trans` and IND-CCA2 security claim for $\widetilde{\mathrm{SEBQ}}$)**:
  In `arXiv:2408.04490v1` (`interactnlmsample.tex`, lines 964–991), $\widetilde{\mathrm{SEBQ}}$
  expands `R` via $G_a(R)$ ($a > 1$) and claims IND-CCA2 security without authenticating `C`.
  Because decryption applies $G_{G_a(R)}^l$ directly to unauthenticated `C`, `sebqIndCcaAdv`
  achieves IND-CCA advantage `1` for all `k ≥ 1`, `k₀ : ℕ`, `a > 1`, and all `G`
  (`tildeSebqScheme_indCca_adv_eq_one`), and for `l = 2, k = 1` flipping block 2 gives a 1-query
  adversary `tildeSebqMultiBlockCcaAdv` with advantage `1` (`tildeSebqMultiBlockCca_adv_eq_one`).
  Encrypt-then-MAC (`repairedTildeSebqScheme`) reduces IND-CCA (and LOR-CCA) security to MAC
  unforgeability plus IND-CPA security of the inner scheme (`repairedTildeSebqScheme_indCca_bound`,
  `repairedTildeSebqScheme_lorCca_bound`); achieving full IND-CCA security additionally requires an
  IND-CPA-secure inner scheme, whereas unkeyed `tildeSebqScheme` itself fails `0`-query IND-CPA
  at `k = 1, a = 2` (`tildeSebq_zeroQuery_indCpa_adv_eq_one`) as well as under repeated queries or
  multi-block plaintexts.
-/

namespace Papers.arxiv_2408_04490

@[expose] public section

open scoped Papers.arxiv_2408_04490

/-! ### Transformed Scheme $\widetilde{\mathrm{SEBQ}}$ (Algorithm `se_trans`) -/

section TildeSebq

/-- Uniform distribution on `k₀`-block initial vectors `Fin k₀ → (Fin k → ZMod 2)`. -/
noncomputable def uniformIVPMF (k k₀ : ℕ) : PMF (Fin k₀ → (Fin k → ZMod 2)) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (Fin k₀ → (Fin k → ZMod 2)) : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

@[simp] lemma uniformIVPMF_apply (k k₀ : ℕ) (R : Fin k₀ → (Fin k → ZMod 2)) :
    uniformIVPMF k k₀ R = (Fintype.card (Fin k₀ → (Fin k → ZMod 2)) : ENNReal)⁻¹ := rfl

/-- Transformed scheme $\widetilde{\mathrm{SEBQ}}$ (Algorithm `se_trans`) expanding a
`k₀`-block initial vector `R` to an `a`-block initial vector `G R` before applying SEBQ. -/
noncomputable def tildeSebqScheme (k k₀ l a : ℕ)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))) :
    SymmEncScheme (SebqKey k) (SebqPlaintext k l) (SebqCiphertext k l k₀) where
  keygen := sebqKeygen k
  enc L M := (uniformIVPMF k k₀).map fun R ↦ (R, sebqEncryptWithIV L (G R) M)
  dec L rc := some (sebqDecryptWithIV L (G rc.1) rc.2)

lemma tildeSebqScheme_def (k k₀ l a : ℕ)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))) : tildeSebqScheme k k₀ l a G =
    ⟨sebqKeygen k, fun L M ↦ (uniformIVPMF k k₀).map fun R ↦ (R, sebqEncryptWithIV L (G R) M),
     fun L rc ↦ some (sebqDecryptWithIV L (G rc.1) rc.2)⟩ := rfl

@[simp] theorem tildeSebqScheme_keygen (k k₀ l a : ℕ)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))) :
    (tildeSebqScheme k k₀ l a G).keygen = sebqKeygen k := rfl

@[simp] theorem tildeSebqScheme_enc (k k₀ l a : ℕ)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))) (L : SebqKey k)
    (M : SebqPlaintext k l) : (tildeSebqScheme k k₀ l a G).enc L M =
      (uniformIVPMF k k₀).map fun R ↦ (R, sebqEncryptWithIV L (G R) M) := rfl

@[simp] theorem tildeSebqScheme_dec (k k₀ l a : ℕ)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))) (L : SebqKey k)
    (rc : SebqCiphertext k l k₀) :
    (tildeSebqScheme k k₀ l a G).dec L rc = some (sebqDecryptWithIV L (G rc.1) rc.2) := rfl

theorem mem_support_tildeSebqScheme_enc_iff (k k₀ l a : ℕ)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))) (L : SebqKey k)
    (M : SebqPlaintext k l) (rc : SebqCiphertext k l k₀) :
    rc ∈ ((tildeSebqScheme k k₀ l a G).enc L M).support ↔
      rc.2 = sebqEncryptWithIV L (G rc.1) M := by
  rw [tildeSebqScheme_enc, PMF.mem_support_map_iff]
  simp only [uniformIVPMF, PMF.mem_support_ofFintype_iff, ne_eq, ENNReal.inv_eq_zero,
    ENNReal.natCast_ne_top, not_false_eq_true, true_and]
  exact ⟨fun ⟨R, hR⟩ ↦ hR ▸ rfl, fun h ↦ ⟨rc.1, Prod.ext rfl h.symm⟩⟩

/-- Decryption correctness of `tildeSebqScheme k k₀ l a G` for every `0 < a`. -/
theorem tildeSebqScheme_correct (k k₀ l a : ℕ) (ha : 0 < a)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))) :
    (tildeSebqScheme k k₀ l a G).Correct := by
  rw [SymmEncScheme.correct_iff]; intro L _ M rc hrc
  rw [mem_support_tildeSebqScheme_enc_iff] at hrc
  rw [tildeSebqScheme_dec, hrc, sebqDecryptWithIV_sebqEncryptWithIV L ha (G rc.1) M]

private lemma tildeSebq_stage2_runWithState (k k₀ a : ℕ)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (L : SebqKey k) (R : Fin k₀ → (Fin k → ZMod 2)) (M₀ : SebqPlaintext k 1) :
    ∀ (cs : List (Fin 1 → (Fin k → ZMod 2)))
      (encOutputs : Finset (SebqCiphertext k 1 k₀)) (found : Bool),
      (∀ C ∈ cs, (R, C) ∉ encOutputs) →
      ((sebqIndCcaStage2 k k₀ R M₀ cs found).runWithState
        (ccaOracle (tildeSebqScheme k k₀ 1 a G) L) encOutputs).map Prod.fst =
        PMF.pure (found || decide (∃ C ∈ cs, sebqDecryptWithIV L (G R) C = M₀))
  | [], _, found, _ => by simp [PMF.pure_map]
  | C :: rest, encOutputs, found, hfresh => by
    classical
    rw [sebqIndCcaStage2_cons, OracleProg.runWithState_query, ccaOracle_inr,
      ite_eq_right (hfresh C List.mem_cons_self), PMF.pure_bind, tildeSebqScheme_dec]
    dsimp only
    rw [tildeSebq_stage2_runWithState k k₀ a G L R M₀ rest encOutputs _
      (fun C' hC' ↦ hfresh C' (List.mem_cons_of_mem C hC'))]
    congr 1; simp [Bool.or_assoc]

private lemma tildeSebqScheme_finOne_indCca_exp_eq (k k₀ a : ℕ) (hk : 0 < k) (ha : 0 < a)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))) (b : Bool) :
    indCcaExp (tildeSebqScheme k k₀ 1 a G) (fun _ ↦ 1) b (sebqIndCcaAdv k k₀ hk) = PMF.pure b := by
  rw [indCcaExp_def]; dsimp only
  rw [← PMF.bind_const (tildeSebqScheme k k₀ 1 a G).keygen (PMF.pure b)]; congr 1; funext L
  let M₀ : SebqPlaintext k 1 := fun _ ↦ 0
  let M₁ : SebqPlaintext k 1 := fun _ ↦ basis0 k (Nat.succ_le_of_lt hk)
  simp only [sebqIndCcaAdv_def, OracleProg.runWithState_pure, PMF.pure_bind,
    tildeSebqScheme_enc, PMF.bind_map]
  rw [← PMF.bind_const _ (PMF.pure b)]; congr 1; funext R; dsimp only [Function.comp_apply]
  set CStar : Fin 1 → (Fin k → ZMod 2) := sebqEncryptWithIV L (G R) (if b then M₁ else M₀)
  have hst2 := tildeSebq_stage2_runWithState k k₀ a G L R (fun _ ↦ 0)
    (Finset.univ.erase CStar).toList (insert (R, CStar) ∅) false fun C hC hmem ↦ by
      rw [Finset.mem_toList, Finset.mem_erase] at hC
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
      exact hC.1 (Prod.ext_iff.mp hmem).2
  rw [finset_insert_decEq_congr _ (Classical.typeDecidableEq _)] at hst2; rw [hst2]; congr 1
  cases b
  · simp only [Bool.false_or, decide_eq_false_iff_not, not_exists, not_and]
    intro C hC hdec; rw [Finset.mem_toList, Finset.mem_erase] at hC; apply hC.1
    calc C = sebqEncryptWithIV L (G R) (sebqDecryptWithIV L (G R) C) :=
            (sebqEncryptWithIV_sebqDecryptWithIV L ha (G R) C).symm
      _ = CStar := congrArg (sebqEncryptWithIV L (G R)) hdec
  · simp only [Bool.false_or, decide_eq_true_eq]
    refine ⟨sebqEncryptWithIV L (G R) M₀, ?_, sebqDecryptWithIV_sebqEncryptWithIV L ha (G R) M₀⟩
    rw [Finset.mem_toList, Finset.mem_erase]
    exact ⟨(sebqEncryptWithIV_bijective L ha (G R)).injective.ne
      (sebq_two_plaintexts_ne hk Nat.zero_lt_one), Finset.mem_univ _⟩

/-- Erratum 2 (Single-block counterexample to Algorithm `se_trans`): for ALL `k ≥ 1`, `k₀ : ℕ`,
`a > 1`, and ANY `G`, `sebqIndCcaAdv k k₀ hk` achieves IND-CCA advantage `1`. -/
theorem tildeSebqScheme_indCca_adv_eq_one (k k₀ a : ℕ) (hk : 0 < k) (ha : 1 < a)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))) :
    indCcaAdv (tildeSebqScheme k k₀ 1 a G) (fun _ ↦ 1) (sebqIndCcaAdv k k₀ hk) = 1 := by
  rw [indCcaAdv_def, tildeSebqScheme_finOne_indCca_exp_eq k k₀ a hk (Nat.zero_lt_of_lt ha) G true,
    tildeSebqScheme_finOne_indCca_exp_eq k k₀ a hk (Nat.zero_lt_of_lt ha) G false]
  simp [PMF.pure_apply]

/-- LOR-CCA insecurity corollary of `tildeSebqScheme_indCca_adv_eq_one` via `indCcaToLorCca`. -/
theorem tildeSebqScheme_lorCca_adv_eq_one (k k₀ a : ℕ) (hk : 0 < k) (ha : 1 < a)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))) :
    lorCcaAdv (tildeSebqScheme k k₀ 1 a G) (fun _ ↦ 1)
      (indCcaToLorCca (sebqIndCcaAdv k k₀ hk)) = 1 := by
  rw [lorCcaAdv_indCcaToLorCca]
  exact tildeSebqScheme_indCca_adv_eq_one k k₀ a hk ha G

/-- Explicit 1-decryption-query multi-block (`l = 2, k = 1`) IND-CCA adversary against
`tildeSebqScheme 1 k₀ 2 a G`, flipping the second ciphertext block `C' = (R, ![C 0, C 1 + 1])`. -/
def tildeSebqMultiBlockCcaAdv (k₀ : ℕ) :
    IndCcaAdversary (SebqPlaintext 1 2) (SebqCiphertext 1 2 k₀) (fun _ ↦ 2) where
  stage1 :=
    OracleProg.pure (⟨(![0, 0], ![0, 1]), rfl⟩, fun cStar ↦
      OracleProg.query (Sum.inr (cStar.1, ![cStar.2 0, cStar.2 1 + 1])) fun resp ↦
        OracleProg.pure <| match resp with
          | .inl _ => false | .inr none => false | .inr (some M') => decide (M' 1 = 0))

lemma tildeSebqMultiBlockCcaAdv_def (k₀ : ℕ) : tildeSebqMultiBlockCcaAdv k₀ =
    ⟨OracleProg.pure (⟨(![0, 0], ![0, 1]), rfl⟩, fun cStar ↦
      OracleProg.query (Sum.inr (cStar.1, ![cStar.2 0, cStar.2 1 + 1])) fun resp ↦
        OracleProg.pure <| match resp with
          | .inl _ => false | .inr none => false | .inr (some M') => decide (M' 1 = 0))⟩ := rfl

theorem tildeSebqMultiBlockCcaAdv_encQueryBound (k₀ : ℕ) :
    (tildeSebqMultiBlockCcaAdv k₀).encQueryBound = 0 := by
  rw [IndCcaAdversary.encQueryBound_def]; simp only [tildeSebqMultiBlockCcaAdv_def,
    OracleProg.encQueriesWith_pure, OracleProg.encQueries_inr, OracleProg.encQueries_pure,
    ciSup_const]

theorem tildeSebqMultiBlockCcaAdv_decQueryBound (k₀ : ℕ) :
    (tildeSebqMultiBlockCcaAdv k₀).decQueryBound = 1 := by
  rw [IndCcaAdversary.decQueryBound_def]; simp only [tildeSebqMultiBlockCcaAdv_def,
    OracleProg.decQueriesWith_pure, OracleProg.decQueries_inr, OracleProg.decQueries_pure,
    ciSup_const, add_zero]

private lemma sebqDecryptWithIV_two_flip_second {Q : Type*} [AddCommGroup Q]
    (L : LatinSquare Q) {a : ℕ} (ha : 0 < a) (β : Fin a → Q) (M : Fin 2 → Q) (δ : Q) :
    let C := sebqEncryptWithIV L β M
    sebqDecryptWithIV L β ![C 0, C 1 + δ] 1 = dFold L (eVec L (M 0) β) (C 1 + δ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'; intro C
  have hC0 : C 0 = eFold L β (M 0) := by
    dsimp only [C]; rw [sebqEncryptWithIV_def, eTransformText_def, eTransform_succ]; rfl
  have htail : Fin.tail ![eFold L β (M 0), C 1 + δ] = ![C 1 + δ] := by
    ext i; obtain rfl : i = 0 := Fin.eq_zero i; rfl
  rw [sebqDecryptWithIV_def, dTransformText_def, dTransform_succ]; dsimp only
  rw [Matrix.cons_val_zero, hC0, dVec_eFold, htail, dTransform_succ]; rfl

private lemma sebqEncryptWithIV_two_second {Q : Type*} [AddCommGroup Q]
    (L : LatinSquare Q) {a : ℕ} (ha : 0 < a) (β : Fin a → Q) (M : Fin 2 → Q) :
    sebqEncryptWithIV L β M 1 = eFold L (eVec L (M 0) β) (M 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [sebqEncryptWithIV_def, eTransformText_def, eTransform_succ]; rfl

private lemma tildeSebqMultiBlockCca_exp_eq (k₀ a : ℕ)
    (G : (Fin k₀ → (Fin 1 → ZMod 2)) → (Fin a → (Fin 1 → ZMod 2))) (b : Bool) :
    indCcaExp (tildeSebqScheme 1 k₀ 2 a G) (fun _ ↦ 2) b (tildeSebqMultiBlockCcaAdv k₀) =
      PMF.pure b := by
  rw [indCcaExp_def]; dsimp only
  rw [← PMF.bind_const (tildeSebqScheme 1 k₀ 2 a G).keygen (PMF.pure b)]; congr 1; funext L
  simp only [tildeSebqMultiBlockCcaAdv_def, OracleProg.runWithState_pure, PMF.pure_bind,
    tildeSebqScheme_enc, PMF.bind_map]
  rw [← PMF.bind_const _ (PMF.pure b)]; congr 1; funext R; dsimp only [Function.comp_apply]
  set Mb : Fin 2 → (Fin 1 → ZMod 2) := if b then ![0, 1] else ![0, 0]
  set C : Fin 2 → (Fin 1 → ZMod 2) := sebqEncryptWithIV L (G R) Mb
  have hnot : (R, ![C 0, C 1 + 1]) ∉
      (insert (R, C) ∅ : Finset (SebqCiphertext 1 2 k₀)) := by
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]; intro heq
    exact fin_one_zmod2_add_one_ne_self (C 1) (congrFun (Prod.ext_iff.mp heq).2 1)
  rw [OracleProg.runWithState_query, ccaOracle_inr]
  have hnot' : ¬((R, ![C 0, C 1 + 1]) ∈
      @insert (SebqCiphertext 1 2 k₀) (Finset (SebqCiphertext 1 2 k₀))
        (@Finset.instInsert _ (Classical.typeDecidableEq _)) (R, C) ∅) := by
    rwa [← finset_insert_decEq_congr _ (Classical.typeDecidableEq _)]
  rw [ite_eq_right hnot', PMF.pure_bind, OracleProg.runWithState_pure, PMF.pure_map,
    tildeSebqScheme_dec]; dsimp only; congr 1
  set M' : Fin 2 → (Fin 1 → ZMod 2) := sebqDecryptWithIV L (G R) ![C 0, C 1 + 1]
  have hne : M' 1 ≠ Mb 1 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have hC : C = Mb := sebqEncryptWithIV_finZero L 2 (G R) Mb
      have hM' : M' = ![C 0, C 1 + 1] := sebqDecryptWithIV_finZero L 2 (G R) ![C 0, C 1 + 1]
      rw [show M' 1 = Mb 1 + 1 from by rw [hM']; change C 1 + 1 = Mb 1 + 1; rw [hC]]
      exact fin_one_zmod2_add_one_ne_self (Mb 1)
    · have hdec1 := sebqDecryptWithIV_two_flip_second L ha (G R) Mb 1
      have henc1 := sebqEncryptWithIV_two_second L ha (G R) Mb
      intro heq; have hfold := congrArg (eFold L (eVec L (Mb 0) (G R))) (hdec1.symm.trans heq)
      rw [eFold_dFold, ← henc1] at hfold; exact fin_one_zmod2_add_one_ne_self (C 1) hfold
  cases b
  · rw [show Mb 1 = 0 from rfl] at hne; exact decide_eq_false hne
  · rw [show Mb 1 = 1 from rfl] at hne
    exact (fin_one_zmod2_eq_zero_or_one (M' 1)).elim decide_eq_true (fun h1 ↦ absurd h1 hne)

/-- Erratum 2 (1-query multi-block counterexample to Algorithm `se_trans`): for `l = 2, k = 1`,
`tildeSebqMultiBlockCcaAdv k₀` achieves IND-CCA advantage `1` with `1` decryption query. -/
theorem tildeSebqMultiBlockCca_adv_eq_one (k₀ a : ℕ)
    (G : (Fin k₀ → (Fin 1 → ZMod 2)) → (Fin a → (Fin 1 → ZMod 2))) :
    indCcaAdv (tildeSebqScheme 1 k₀ 2 a G) (fun _ ↦ 2) (tildeSebqMultiBlockCcaAdv k₀) = 1 := by
  rw [indCcaAdv_def, tildeSebqMultiBlockCca_exp_eq k₀ a G true,
    tildeSebqMultiBlockCca_exp_eq k₀ a G false]; simp [PMF.pure_apply]

/-- LOR-CCA corollary of `tildeSebqMultiBlockCca_adv_eq_one` via `indCcaToLorCca`. -/
theorem tildeSebqMultiBlockLorCca_adv_eq_one (k₀ a : ℕ)
    (G : (Fin k₀ → (Fin 1 → ZMod 2)) → (Fin a → (Fin 1 → ZMod 2))) :
    lorCcaAdv (tildeSebqScheme 1 k₀ 2 a G) (fun _ ↦ 2)
      (indCcaToLorCca (tildeSebqMultiBlockCcaAdv k₀)) = 1 := by
  rw [lorCcaAdv_indCcaToLorCca]
  exact tildeSebqMultiBlockCca_adv_eq_one k₀ a G

/-- Zero-query IND-CPA distinguisher against unkeyed `tildeSebqScheme 1 k₀ 1 2 G`, exploiting
the order-2 key cancellation `sebqEncryptWithIV L (G R) ![m] 0 = G R 0 + G R 1 + m`. -/
def tildeSebqZeroQueryCpaAdv (k₀ : ℕ)
    (G : (Fin k₀ → (Fin 1 → ZMod 2)) → (Fin 2 → (Fin 1 → ZMod 2))) :
    IndCpaAdversary (SebqPlaintext 1 1) (SebqCiphertext 1 1 k₀) (fun _ ↦ 1) where
  stage1 :=
    OracleProg.pure (⟨(![0], ![1]), rfl⟩,
      fun cStar ↦ OracleProg.pure (decide (cStar.2 0 = G cStar.1 0 + G cStar.1 1 + 1)))

lemma tildeSebqZeroQueryCpaAdv_def (k₀ : ℕ)
    (G : (Fin k₀ → (Fin 1 → ZMod 2)) → (Fin 2 → (Fin 1 → ZMod 2))) :
    tildeSebqZeroQueryCpaAdv k₀ G =
      ⟨OracleProg.pure (⟨(![0], ![1]), rfl⟩,
        fun cStar ↦ OracleProg.pure (decide (cStar.2 0 = G cStar.1 0 + G cStar.1 1 + 1)))⟩ := rfl

theorem tildeSebqZeroQueryCpaAdv_encQueryBound (k₀ : ℕ)
    (G : (Fin k₀ → (Fin 1 → ZMod 2)) → (Fin 2 → (Fin 1 → ZMod 2))) :
    (tildeSebqZeroQueryCpaAdv k₀ G).encQueryBound = 0 := by
  rw [IndCpaAdversary.encQueryBound_def, tildeSebqZeroQueryCpaAdv_def]
  simp [OracleProg.queryCountWith_pure]

/-- Zero-query IND-CPA attack on unkeyed `tildeSebqScheme 1 k₀ 1 2 G`: for every `k₀ : ℕ` and
every `G`, `tildeSebqZeroQueryCpaAdv k₀ G` achieves IND-CPA advantage `1` in `0` queries. -/
theorem tildeSebq_zeroQuery_indCpa_adv_eq_one (k₀ : ℕ)
    (G : (Fin k₀ → (Fin 1 → ZMod 2)) → (Fin 2 → (Fin 1 → ZMod 2))) :
    indCpaAdv (tildeSebqScheme 1 k₀ 1 2 G) (fun _ ↦ 1) (tildeSebqZeroQueryCpaAdv k₀ G) = 1 := by
  have hexp : ∀ b : Bool,
      indCpaExp (tildeSebqScheme 1 k₀ 1 2 G) (fun _ ↦ 1) b (tildeSebqZeroQueryCpaAdv k₀ G) =
        PMF.pure b := by
    intro b; rw [indCpaExp_def, ← PMF.bind_const (tildeSebqScheme 1 k₀ 1 2 G).keygen (PMF.pure b)]
    congr 1; funext L; simp only [tildeSebqZeroQueryCpaAdv_def, OracleProg.run_pure,
      PMF.pure_bind, tildeSebqScheme_enc, PMF.bind_map]
    rw [← PMF.bind_const _ (PMF.pure b)]; congr 1; funext R
    dsimp only [Function.comp_apply]; congr 1
    simp only [sebqEncryptWithIV_finOne_finTwo_keyOne L (G R)]
    cases b
    · simp only [↓reduceIte, Bool.false_eq_true, Matrix.cons_val_zero, add_zero,
        decide_eq_false_iff_not]
      exact (fin_one_zmod2_add_one_ne_self (G R 0 + G R 1)).symm
    · simp only [↓reduceIte, Matrix.cons_val_zero, decide_eq_true_eq]
  rw [indCpaAdv_def, hexp true, hexp false]; simp [PMF.pure_apply]

end TildeSebq

/-! ### Authenticated Encrypt-then-MAC Repair of $\widetilde{\mathrm{SEBQ}}$ -/

section RepairedTildeSebq

/-- Uniform distribution on a nonempty finite MAC key space `MacKey`. -/
noncomputable def uniformMacKeyPMF (MacKey : Type*) [Fintype MacKey] [Nonempty MacKey] :
    PMF MacKey :=
  PMF.ofFintype (fun _ : MacKey ↦ (Fintype.card MacKey : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))

@[simp] lemma uniformMacKeyPMF_apply (MacKey : Type*) [Fintype MacKey] [Nonempty MacKey]
    (km : MacKey) : uniformMacKeyPMF MacKey km = (Fintype.card MacKey : ENNReal)⁻¹ := rfl

/-- Authenticated Encrypt-then-MAC repair of $\widetilde{\mathrm{SEBQ}}$ incorporating a message
authentication code `mac : MacKey → SebqCiphertext k l k₀ → Tag`. -/
noncomputable def repairedTildeSebqScheme (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) :
    SymmEncScheme (SebqKey k × MacKey) (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) where
  keygen := (sebqKeygen k).bind fun L ↦ (uniformMacKeyPMF MacKey).map fun km ↦ (L, km)
  enc kpair M :=
    ((tildeSebqScheme k k₀ l a G).enc kpair.1 M).map fun rc ↦ (rc, mac kpair.2 rc)
  dec kpair c :=
    if c.2 = mac kpair.2 c.1 then some (sebqDecryptWithIV kpair.1 (G c.1.1) c.1.2) else none

lemma repairedTildeSebqScheme_def (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) : repairedTildeSebqScheme k k₀ l a G mac =
    ⟨(sebqKeygen k).bind fun L ↦ (uniformMacKeyPMF MacKey).map fun km ↦ (L, km),
     fun kpair M ↦ ((tildeSebqScheme k k₀ l a G).enc kpair.1 M).map fun rc ↦ (rc, mac kpair.2 rc),
     fun kpair c ↦ if c.2 = mac kpair.2 c.1 then
       some (sebqDecryptWithIV kpair.1 (G c.1.1) c.1.2) else none⟩ := rfl

@[simp] theorem repairedTildeSebqScheme_keygen (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) : (repairedTildeSebqScheme k k₀ l a G mac).keygen =
      (sebqKeygen k).bind fun L ↦ (uniformMacKeyPMF MacKey).map fun km ↦ (L, km) := rfl

@[simp] theorem repairedTildeSebqScheme_enc (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) (kpair : SebqKey k × MacKey)
    (M : SebqPlaintext k l) : (repairedTildeSebqScheme k k₀ l a G mac).enc kpair M =
      ((tildeSebqScheme k k₀ l a G).enc kpair.1 M).map fun rc ↦ (rc, mac kpair.2 rc) := rfl

@[simp] theorem repairedTildeSebqScheme_dec (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) (kpair : SebqKey k × MacKey)
    (c : SebqCiphertext k l k₀ × Tag) : (repairedTildeSebqScheme k k₀ l a G mac).dec kpair c =
      if c.2 = mac kpair.2 c.1 then
        some (sebqDecryptWithIV kpair.1 (G c.1.1) c.1.2) else none := rfl

/-- Decryption correctness of `repairedTildeSebqScheme` for every `0 < a`. -/
theorem repairedTildeSebqScheme_correct (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag] (ha : 0 < a)
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) :
    (repairedTildeSebqScheme k k₀ l a G mac).Correct := by
  rw [SymmEncScheme.correct_iff]; intro kpair _ M c hc
  rw [repairedTildeSebqScheme_enc, PMF.mem_support_map_iff] at hc; rcases hc with ⟨rc, hrc, rfl⟩
  rw [mem_support_tildeSebqScheme_enc_iff] at hrc; rw [repairedTildeSebqScheme_dec,
    ite_eq_left rfl, hrc, sebqDecryptWithIV_sebqEncryptWithIV kpair.1 ha (G rc.1) M]

/-- Translate an IND-CCA oracle program against `repairedTildeSebqScheme` into an IND-CPA oracle
program against `tildeSebqScheme` under fixed MAC key `km`. -/
def translateCcaToTildeCpa {P C₀ Tag Output : Type*} (mac : C₀ → Tag) :
    OracleProg (P ⊕ (C₀ × Tag)) ((C₀ × Tag) ⊕ Option P) Output → OracleProg P C₀ Output
  | .pure out => OracleProg.pure out
  | .query (.inl m) k =>
    OracleProg.query m fun c₀ ↦ translateCcaToTildeCpa mac (k (Sum.inl (c₀, mac c₀)))
  | .query (.inr _) k => translateCcaToTildeCpa mac (k (Sum.inr none))

@[simp] lemma translateCcaToTildeCpa_pure {P C₀ Tag Output : Type*} (mac : C₀ → Tag)
    (out : Output) :
    (translateCcaToTildeCpa mac (.pure out) : OracleProg P C₀ Output) = OracleProg.pure out := rfl

@[simp] lemma translateCcaToTildeCpa_inl {P C₀ Tag Output : Type*} (mac : C₀ → Tag) (m : P)
    (k : ((C₀ × Tag) ⊕ Option P) → OracleProg (P ⊕ (C₀ × Tag)) ((C₀ × Tag) ⊕ Option P) Output) :
    translateCcaToTildeCpa mac (.query (.inl m) k) =
      OracleProg.query m fun c₀ ↦ translateCcaToTildeCpa mac (k (Sum.inl (c₀, mac c₀))) := rfl

@[simp] lemma translateCcaToTildeCpa_inr {P C₀ Tag Output : Type*} (mac : C₀ → Tag) (c : C₀ × Tag)
    (k : ((C₀ × Tag) ⊕ Option P) → OracleProg (P ⊕ (C₀ × Tag)) ((C₀ × Tag) ⊕ Option P) Output) :
    translateCcaToTildeCpa mac (.query (.inr c) k) =
      translateCcaToTildeCpa mac (k (Sum.inr none)) := rfl

private lemma translateCcaToTildeCpa_queryCountWith_le {P C₀ Tag Out : Type*}
    [Nonempty C₀] [Finite P] [Finite C₀] [Finite Tag] (tagFn : C₀ → Tag)
    (c₁ c₂ : Out → ℕ) (hc : ∀ x, c₁ x ≤ c₂ x) :
    ∀ p : OracleProg (P ⊕ (C₀ × Tag)) ((C₀ × Tag) ⊕ Option P) Out,
      (translateCcaToTildeCpa tagFn p).queryCountWith c₁ ≤ p.encQueriesWith c₂
  | .pure out => hc out
  | .query (.inl m) f => by
    simp only [translateCcaToTildeCpa_inl, OracleProg.queryCountWith_query,
      OracleProg.encQueriesWith_inl]
    refine Nat.add_le_add_left (ciSup_le fun c₀ ↦ ?_) 1
    exact (translateCcaToTildeCpa_queryCountWith_le tagFn c₁ c₂ hc _).trans
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun r ↦ (f r).encQueriesWith c₂))
        (Sum.inl (c₀, tagFn c₀)))
  | .query (.inr _) f => by
    simp only [translateCcaToTildeCpa_inr, OracleProg.encQueriesWith_inr]
    exact (translateCcaToTildeCpa_queryCountWith_le tagFn c₁ c₂ hc _).trans
      (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun r ↦ (f r).encQueriesWith c₂))
        (Sum.inr none))

/-- IND-CPA adversary against `tildeSebqScheme` induced by `A` under fixed MAC key `km`. -/
def repairedToTildeCpaAdvWithKey (k k₀ l : ℕ) {MacKey Tag : Type*}
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) (km : MacKey)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    IndCpaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀) (fun _ ↦ l) where
  stage1 := (translateCcaToTildeCpa (mac km) A.stage1).map fun x ↦
    (x.1, fun rcStar ↦ translateCcaToTildeCpa (mac km) (x.2 (rcStar, mac km rcStar)))

lemma repairedToTildeCpaAdvWithKey_def (k k₀ l : ℕ) {MacKey Tag : Type*}
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) (km : MacKey)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    repairedToTildeCpaAdvWithKey k k₀ l mac km A =
      ⟨(translateCcaToTildeCpa (mac km) A.stage1).map fun x ↦
        (x.1, fun rcStar ↦ translateCcaToTildeCpa (mac km) (x.2 (rcStar, mac km rcStar)))⟩ := rfl

/-- `repairedToTildeCpaAdvWithKey` preserves the encryption query bound when `Tag` is finite. -/
theorem repairedToTildeCpaAdvWithKey_encQueryBound (k k₀ l : ℕ) {MacKey Tag : Type*}
    [Finite Tag] (mac : MacKey → SebqCiphertext k l k₀ → Tag) (km : MacKey)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    (repairedToTildeCpaAdvWithKey k k₀ l mac km A).encQueryBound ≤ A.encQueryBound := by
  rw [IndCcaAdversary.encQueryBound_def, IndCpaAdversary.encQueryBound_def,
    repairedToTildeCpaAdvWithKey_def, oracleProg_queryCountWith_map]
  refine translateCcaToTildeCpa_queryCountWith_le (mac km) _ _ (fun x ↦ ?_) A.stage1
  dsimp only [Function.comp_apply]
  refine ciSup_le fun rcStar ↦ ?_
  rw [OracleProg.queryCount_def]
  exact (translateCcaToTildeCpa_queryCountWith_le (mac km) _ _ (fun _ ↦ le_rfl) _).trans
    (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun c ↦ (x.2 c).encQueries))
      (rcStar, mac km rcStar))

/-- MAC key `km ∈ MacKey` maximizing the induced IND-CPA advantage against `tildeSebqScheme`. -/
noncomputable def bestMacKey (k k₀ l a : ℕ) {MacKey Tag : Type*} [Fintype MacKey] [Nonempty MacKey]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) : MacKey :=
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset MacKey)
    (fun km ↦ indCpaAdv (tildeSebqScheme k k₀ l a G) (fun _ ↦ l)
      (repairedToTildeCpaAdvWithKey k k₀ l mac km A)) Finset.univ_nonempty)

private lemma bestMacKey_spec (k k₀ l a : ℕ) {MacKey Tag : Type*} [Fintype MacKey] [Nonempty MacKey]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l))
    (km : MacKey) : indCpaAdv (tildeSebqScheme k k₀ l a G) (fun _ ↦ l)
      (repairedToTildeCpaAdvWithKey k k₀ l mac km A) ≤
    indCpaAdv (tildeSebqScheme k k₀ l a G) (fun _ ↦ l)
      (repairedToTildeCpaAdvWithKey k k₀ l mac (bestMacKey k k₀ l a G mac A) A) :=
  (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset MacKey) (fun km' ↦
    indCpaAdv (tildeSebqScheme k k₀ l a G) (fun _ ↦ l)
      (repairedToTildeCpaAdvWithKey k k₀ l mac km' A)) Finset.univ_nonempty)).2
    km (Finset.mem_univ km)

/-- Concrete IND-CPA reduction adversary against `tildeSebqScheme k k₀ l a G` associated with
an IND-CCA adversary `A` against `repairedTildeSebqScheme k k₀ l a G mac`. -/
noncomputable def repairedToTildeCpaAdv (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    IndCpaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀) (fun _ ↦ l) :=
  repairedToTildeCpaAdvWithKey k k₀ l mac (bestMacKey k k₀ l a G mac A) A

lemma repairedToTildeCpaAdv_def (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    repairedToTildeCpaAdv k k₀ l a G mac A =
      repairedToTildeCpaAdvWithKey k k₀ l mac (bestMacKey k k₀ l a G mac A) A := rfl

/-- The IND-CPA reduction `repairedToTildeCpaAdv` makes no more encryption queries than `A`
when `Tag` is finite. -/
theorem repairedToTildeCpaAdv_encQueryBound (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [Finite Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    (repairedToTildeCpaAdv k k₀ l a G mac A).encQueryBound ≤ A.encQueryBound :=
  repairedToTildeCpaAdvWithKey_encQueryBound k k₀ l mac (bestMacKey k k₀ l a G mac A) A

/-- Instrumented real CCA oracle for `repairedTildeSebqScheme` tracking `encOutputs` and whether
any valid fresh MAC forgery `c ∉ encOutputs` with `c.2 = mac km c.1` was queried. -/
noncomputable def repairedForgeOracle (k k₀ l a : ℕ) {MacKey Tag : Type*} [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) (L : SebqKey k) (km : MacKey)
    (st : Finset (SebqCiphertext k l k₀ × Tag) × Bool) :
    (SebqPlaintext k l ⊕ (SebqCiphertext k l k₀ × Tag)) →
      PMF (((SebqCiphertext k l k₀ × Tag) ⊕ Option (SebqPlaintext k l)) ×
        (Finset (SebqCiphertext k l k₀ × Tag) × Bool))
  | .inl M => ((tildeSebqScheme k k₀ l a G).enc L M).map fun rc ↦
      let c := (rc, mac km rc); (Sum.inl c, (insert c st.1, st.2))
  | .inr c => if c ∈ st.1 then PMF.pure (Sum.inr none, st) else if c.2 = mac km c.1 then
      PMF.pure (Sum.inr (some (sebqDecryptWithIV L (G c.1.1) c.1.2)), (st.1, true))
    else PMF.pure (Sum.inr none, st)

/-- Distribution of the forgery indicator bit after `Exp^{ind-cca-b}` on
`repairedTildeSebqScheme`. -/
noncomputable def repairedMacForgeExp (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) (b : Bool)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    PMF Bool :=
  let S := repairedTildeSebqScheme k k₀ l a G mac
  S.keygen.bind fun kpair ↦
    (A.stage1.runWithState (repairedForgeOracle k k₀ l a G mac kpair.1 kpair.2) (∅, false)).bind
      fun y ↦ (S.enc kpair (if b then y.1.1.1.2 else y.1.1.1.1)).bind fun cStar ↦
        ((y.1.2 cStar).runWithState (repairedForgeOracle k k₀ l a G mac kpair.1 kpair.2)
          (insert cStar y.2.1, y.2.2)).map fun x ↦ x.2.2

/-- Concrete probability that `A` submits any valid fresh `(rc, tag)` forgery (`(rc, tag) ∉
encOutputs` and `tag = mac km rc`) during the uniform-challenge-bit IND-CCA experiment. -/
noncomputable def repairedMacForgeProb (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) : ℝ :=
  ((repairedMacForgeExp k k₀ l a G mac true A true).toReal +
    (repairedMacForgeExp k k₀ l a G mac false A true).toReal) / 2

lemma repairedMacForgeProb_def (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    repairedMacForgeProb k k₀ l a G mac A =
      ((repairedMacForgeExp k k₀ l a G mac true A true).toReal +
        (repairedMacForgeExp k k₀ l a G mac false A true).toReal) / 2 := rfl

theorem repairedMacForgeProb_nonneg (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    0 ≤ repairedMacForgeProb k k₀ l a G mac A := by rw [repairedMacForgeProb_def]; positivity

theorem repairedMacForgeProb_le_one (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    repairedMacForgeProb k k₀ l a G mac A ≤ 1 := by
  rw [repairedMacForgeProb_def]
  have hle : ∀ b, (repairedMacForgeExp k k₀ l a G mac b A true).toReal ≤ 1 :=
    fun b ↦ ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp [PMF.coe_le_one])
  linarith [hle true, hle false]

private noncomputable def repairedSimOracle (k k₀ l a : ℕ) {MacKey Tag : Type*} [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) (L : SebqKey k) (km : MacKey)
    (st : Finset (SebqCiphertext k l k₀ × Tag) × Bool) :
    (SebqPlaintext k l ⊕ (SebqCiphertext k l k₀ × Tag)) →
      PMF (((SebqCiphertext k l k₀ × Tag) ⊕ Option (SebqPlaintext k l)) ×
        (Finset (SebqCiphertext k l k₀ × Tag) × Bool))
  | .inl M => ((tildeSebqScheme k k₀ l a G).enc L M).map fun rc ↦
      let c := (rc, mac km rc); (Sum.inl c, (insert c st.1, st.2))
  | .inr c => PMF.pure (Sum.inr none, (st.1, st.2 || decide (c ∉ st.1 ∧ c.2 = mac km c.1)))

private lemma runWithState_bad_preserved {Query Resp Output S : Type*}
    (O : (S × Bool) → Query → PMF (Resp × (S × Bool)))
    (hO : ∀ s q x, x ∈ (O (s, true) q).support → x.2.2 = true) :
    ∀ (p : OracleProg Query Resp Output) (s : S) (y : Output × (S × Bool)),
      y ∈ (p.runWithState O (s, true)).support → y.2.2 = true
  | .pure _, _, _, hy => by
    rw [OracleProg.runWithState_pure, PMF.mem_support_pure_iff] at hy; subst hy; rfl
  | .query q k, s, y, hy => by
    rw [OracleProg.runWithState_query, PMF.mem_support_bind_iff] at hy
    rcases hy with ⟨⟨r, ⟨s', b'⟩⟩, hrs, hy⟩
    obtain rfl : b' = true := hO s q _ hrs; exact runWithState_bad_preserved O hO (k r) s' y hy

private lemma runWithState_map_bad_true {Query Resp Output S : Type*}
    (O : (S × Bool) → Query → PMF (Resp × (S × Bool)))
    (hO : ∀ s q x, x ∈ (O (s, true) q).support → x.2.2 = true)
    (p : OracleProg Query Resp Output) (s : S) :
    (p.runWithState O (s, true)).map
      (fun y ↦ if y.2.2 then (Sum.inl () : Unit ⊕ (Output × S)) else Sum.inr (y.1, y.2.1)) =
      PMF.pure (Sum.inl ()) := by
  classical
  ext z; rw [PMF.map_apply]; rcases z with u | ⟨_, _⟩
  · obtain rfl : u = () := Subsingleton.elim u (); trans ∑' y, (p.runWithState O (s, true)) y
    · refine tsum_congr fun y ↦ ?_; by_cases hy : y ∈ (p.runWithState O (s, true)).support
      · rw [runWithState_bad_preserved O hO p s y hy, ite_eq_left rfl, ite_eq_left rfl]
      · rw [PMF.mem_support_iff, not_not] at hy; rw [hy, ite_self]
    · rw [PMF.tsum_coe, PMF.pure_apply, ite_eq_left rfl]
  · trans ∑' (_ : Output × S × Bool), (0 : ENNReal)
    · refine tsum_congr fun y ↦ ?_; by_cases hy : y ∈ (p.runWithState O (s, true)).support
      · rw [runWithState_bad_preserved O hO p s y hy, ite_eq_left rfl, ite_eq_right (by simp)]
      · rw [PMF.mem_support_iff, not_not] at hy; rw [hy, ite_self]
    · simp [PMF.pure_apply]

private lemma runWithState_identical_until_bad {Query Resp Output S : Type*}
    (O₁ O₂ : (S × Bool) → Query → PMF (Resp × (S × Bool)))
    (h₁ : ∀ s q x, x ∈ (O₁ (s, true) q).support → x.2.2 = true)
    (h₂ : ∀ s q x, x ∈ (O₂ (s, true) q).support → x.2.2 = true)
    (h_eq : ∀ s q,
      (O₁ (s, false) q).map
        (fun x ↦ if x.2.2 then (Sum.inl () : Unit ⊕ (Resp × S)) else Sum.inr (x.1, x.2.1)) =
      (O₂ (s, false) q).map
        (fun x ↦ if x.2.2 then (Sum.inl () : Unit ⊕ (Resp × S)) else Sum.inr (x.1, x.2.1))) :
    ∀ (p : OracleProg Query Resp Output) (s : S),
      (p.runWithState O₁ (s, false)).map
        (fun y ↦ if y.2.2 then (Sum.inl () : Unit ⊕ (Output × S)) else Sum.inr (y.1, y.2.1)) =
      (p.runWithState O₂ (s, false)).map
        (fun y ↦ if y.2.2 then (Sum.inl () : Unit ⊕ (Output × S)) else Sum.inr (y.1, y.2.1))
  | .pure _, _ => rfl
  | .query q k, s => by
    let φ : Resp × (S × Bool) → Unit ⊕ (Resp × S) := fun x ↦
      if x.2.2 then Sum.inl () else Sum.inr (x.1, x.2.1)
    let ψ : Output × (S × Bool) → Unit ⊕ (Output × S) := fun y ↦
      if y.2.2 then Sum.inl () else Sum.inr (y.1, y.2.1)
    let cont : ((S × Bool) → Query → PMF (Resp × (S × Bool))) →
        Unit ⊕ (Resp × S) → PMF (Unit ⊕ (Output × S))
      | _, .inl () => PMF.pure (Sum.inl ())
      | O, .inr (r, s') => ((k r).runWithState O (s', false)).map ψ
    have hb : ∀ (O : (S × Bool) → Query → PMF (Resp × (S × Bool))),
        (∀ s q x, x ∈ (O (s, true) q).support → x.2.2 = true) →
        ((O (s, false) q).bind fun x ↦ ((k x.1).runWithState O x.2).map ψ) =
        ((O (s, false) q).map φ).bind (cont O) := fun O hO ↦ by
      rw [PMF.bind_map]; refine congrArg (PMF.bind _) (funext fun ⟨r, ⟨s', b'⟩⟩ ↦ ?_)
      cases b' <;> [rfl; exact runWithState_map_bad_true O hO (k r) s']
    rw [OracleProg.runWithState_query, OracleProg.runWithState_query, PMF.map_bind, PMF.map_bind,
      hb O₁ h₁, hb O₂ h₂, h_eq s q]
    exact congrArg (PMF.bind _) (funext fun z ↦ by
      rcases z with ⟨⟩ | ⟨r, s'⟩; · rfl
      · exact runWithState_identical_until_bad O₁ O₂ h₁ h₂ h_eq (k r) s')

private lemma repairedForgeOracle_proj {k k₀ l a : ℕ} {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    {G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))}
    {mac : MacKey → SebqCiphertext k l k₀ → Tag} {L : SebqKey k} {km : MacKey}
    (st : Finset (SebqCiphertext k l k₀ × Tag) × Bool) (q) :
    ((repairedForgeOracle k k₀ l a G mac L km st q).map fun x ↦ (x.1, x.2.1)) =
      ccaOracle (repairedTildeSebqScheme k k₀ l a G mac) (L, km) st.1 q := by
  classical
  rcases q with M | c
  · simp only [repairedForgeOracle, ccaOracle_inl, repairedTildeSebqScheme_enc, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun rc ↦ by
      dsimp only [Function.comp_apply]; rw [finset_insert_decEq_congr])
  · dsimp only [repairedForgeOracle]; rw [ccaOracle_inr, repairedTildeSebqScheme_dec]
    split_ifs <;> simp [PMF.pure_map]

private lemma runWithState_repairedForgeOracle_proj {k k₀ l a : ℕ} {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    {G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))}
    {mac : MacKey → SebqCiphertext k l k₀ → Tag} {L : SebqKey k} {km : MacKey} {Output : Type*}
    (p : OracleProg (SebqPlaintext k l ⊕ (SebqCiphertext k l k₀ × Tag))
      ((SebqCiphertext k l k₀ × Tag) ⊕ Option (SebqPlaintext k l)) Output)
    (encOutputs : Finset (SebqCiphertext k l k₀ × Tag)) (b₀ : Bool) :
    ((p.runWithState (repairedForgeOracle k k₀ l a G mac L km) (encOutputs, b₀)).map
      fun x ↦ (x.1, x.2.1)) =
      p.runWithState (ccaOracle (repairedTildeSebqScheme k k₀ l a G mac) (L, km)) encOutputs := by
  induction p generalizing encOutputs b₀ with
  | pure _ => simp [PMF.pure_map]
  | query q f ih =>
    rw [OracleProg.runWithState_query, OracleProg.runWithState_query, PMF.map_bind,
      ← repairedForgeOracle_proj (encOutputs, b₀) q, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun rs ↦ ih rs.1 rs.2.1 rs.2.2)

private lemma runWithState_repairedSimOracle_proj {k k₀ l a : ℕ} {MacKey Tag : Type*}
    [DecidableEq Tag] {G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))}
    {mac : MacKey → SebqCiphertext k l k₀ → Tag} {L : SebqKey k} {km : MacKey} {Output : Type*}
    (p : OracleProg (SebqPlaintext k l ⊕ (SebqCiphertext k l k₀ × Tag))
      ((SebqCiphertext k l k₀ × Tag) ⊕ Option (SebqPlaintext k l)) Output)
    (encOutputs : Finset (SebqCiphertext k l k₀ × Tag)) (b₀ : Bool) :
    ((p.runWithState (repairedSimOracle k k₀ l a G mac L km) (encOutputs, b₀)).map Prod.fst) =
      (translateCcaToTildeCpa (mac km) p).run ((tildeSebqScheme k k₀ l a G).enc L) := by
  induction p generalizing encOutputs b₀ with
  | pure _ => simp [PMF.pure_map]
  | query q f ih =>
    rcases q with M | c
    · rw [OracleProg.runWithState_query, repairedSimOracle, PMF.map_bind, PMF.bind_map,
        translateCcaToTildeCpa_inl, OracleProg.run_query]
      exact congrArg (PMF.bind _) (funext fun rc ↦ ih (Sum.inl (rc, mac km rc)) _ b₀)
    · rw [OracleProg.runWithState_query, repairedSimOracle, PMF.pure_bind,
        translateCcaToTildeCpa_inr]; exact ih (Sum.inr none) _ _

private lemma repairedForgeOracle_bad_preserved {k k₀ l a : ℕ} {MacKey Tag : Type*}
    [DecidableEq Tag] {G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))}
    {mac : MacKey → SebqCiphertext k l k₀ → Tag} {L : SebqKey k} {km : MacKey}
    (s : Finset (SebqCiphertext k l k₀ × Tag)) (q) (x)
    (hx : x ∈ (repairedForgeOracle k k₀ l a G mac L km (s, true) q).support) : x.2.2 = true := by
  rcases q with M | c
  · simp only [repairedForgeOracle, PMF.mem_support_map_iff] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  · dsimp only [repairedForgeOracle] at hx
    split_ifs at hx <;> rw [PMF.mem_support_pure_iff] at hx <;> subst hx <;> rfl

private lemma repairedSimOracle_bad_preserved {k k₀ l a : ℕ} {MacKey Tag : Type*}
    [DecidableEq Tag] {G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))}
    {mac : MacKey → SebqCiphertext k l k₀ → Tag} {L : SebqKey k} {km : MacKey}
    (s : Finset (SebqCiphertext k l k₀ × Tag)) (q) (x)
    (hx : x ∈ (repairedSimOracle k k₀ l a G mac L km (s, true) q).support) : x.2.2 = true := by
  rcases q with M | c
  · simp only [repairedSimOracle, PMF.mem_support_map_iff] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  · dsimp only [repairedSimOracle] at hx; rw [PMF.mem_support_pure_iff] at hx; subst hx; simp

private lemma repairedOracles_eq_until_bad {k k₀ l a : ℕ} {MacKey Tag : Type*} [DecidableEq Tag]
    {G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))}
    {mac : MacKey → SebqCiphertext k l k₀ → Tag} {L : SebqKey k} {km : MacKey}
    (s : Finset (SebqCiphertext k l k₀ × Tag)) (q) :
    (repairedForgeOracle k k₀ l a G mac L km (s, false) q).map
      (fun x ↦ if x.2.2 then Sum.inl () else Sum.inr (x.1, x.2.1)) =
    (repairedSimOracle k k₀ l a G mac L km (s, false) q).map
      (fun x ↦ if x.2.2 then Sum.inl () else Sum.inr (x.1, x.2.1)) := by
  classical
  rcases q with M | c; · rfl
  · dsimp only [repairedForgeOracle, repairedSimOracle]; by_cases hmem : c ∈ s
    · rw [ite_eq_left hmem, PMF.pure_map, PMF.pure_map]; simp [hmem]
    · rw [ite_eq_right hmem]; by_cases hmac : c.2 = mac km c.1 <;>
        [rw [ite_eq_left hmac]; rw [ite_eq_right hmac]] <;> simp [PMF.pure_map, hmem, hmac]

private lemma pmf_bool_prod_fst_le (μ₁ μ₂ : PMF (Bool × Bool))
    (hgood : (μ₁.map (fun x ↦ x.1 && !x.2)) true = (μ₂.map (fun x ↦ x.1 && !x.2)) true)
    (hbad : (μ₁.map Prod.snd) true = (μ₂.map Prod.snd) true) :
    ((μ₁.map Prod.fst) true).toReal ≤
      ((μ₂.map Prod.fst) true).toReal + ((μ₁.map Prod.snd) true).toReal ∧
    ((μ₂.map Prod.fst) true).toReal ≤
      ((μ₁.map Prod.fst) true).toReal + ((μ₁.map Prod.snd) true).toReal := by
  have hdecomp : ∀ μ : PMF (Bool × Bool),
      ((μ.map Prod.fst) true).toReal = (μ (true, false)).toReal + (μ (true, true)).toReal ∧
      ((μ.map (fun x ↦ x.1 && !x.2)) true).toReal = (μ (true, false)).toReal ∧
      ((μ.map Prod.snd) true).toReal = (μ (false, true)).toReal + (μ (true, true)).toReal := by
    intro μ; refine ⟨?_, ?_, ?_⟩ <;>
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type] <;>
      simp [ENNReal.toReal_add (PMF.apply_ne_top μ _) (PMF.apply_ne_top μ _), add_comm]
  rcases hdecomp μ₁ with ⟨hf1, hg1, hb1⟩; rcases hdecomp μ₂ with ⟨hf2, hg2, hb2⟩
  have hgoodR : (μ₁ (true, false)).toReal = (μ₂ (true, false)).toReal := by rw [← hg1, ← hg2, hgood]
  have hbadR : (μ₁ (false, true)).toReal + (μ₁ (true, true)).toReal =
      (μ₂ (false, true)).toReal + (μ₂ (true, true)).toReal := by rw [← hb1, ← hb2, hbad]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := μ₁ (false, true)),
    ENNReal.toReal_nonneg (a := μ₂ (false, true)),
    ENNReal.toReal_nonneg (a := μ₁ (true, true)), ENNReal.toReal_nonneg (a := μ₂ (true, true))]

private abbrev RepairedOracle (k k₀ l : ℕ) (Tag : Type*) :=
  (Finset (SebqCiphertext k l k₀ × Tag) × Bool) →
    (SebqPlaintext k l ⊕ (SebqCiphertext k l k₀ × Tag)) →
    PMF (((SebqCiphertext k l k₀ × Tag) ⊕ Option (SebqPlaintext k l)) ×
      (Finset (SebqCiphertext k l k₀ × Tag) × Bool))

private noncomputable def repairedPairExpWith (k k₀ l a : ℕ) {MacKey Tag : Type*} [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) (b : Bool)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l))
    (L : SebqKey k) (km : MacKey) (O : RepairedOracle k k₀ l Tag) : PMF (Bool × Bool) :=
  (A.stage1.runWithState O (∅, false)).bind fun y ↦
    ((tildeSebqScheme k k₀ l a G).enc L (if b then y.1.1.1.2 else y.1.1.1.1)).bind fun rcStar ↦
      ((y.1.2 (rcStar, mac km rcStar)).runWithState O
        (insert (rcStar, mac km rcStar) y.2.1, y.2.2)).map fun x ↦ (x.1, x.2.2)

private abbrev Stage1Leaf (k k₀ l : ℕ) (Tag : Type*) :=
  {p : SebqPlaintext k l × SebqPlaintext k l // (fun _ ↦ l) p.1 = (fun _ ↦ l) p.2} ×
    ((SebqCiphertext k l k₀ × Tag) → OracleProg (SebqPlaintext k l ⊕ (SebqCiphertext k l k₀ × Tag))
      ((SebqCiphertext k l k₀ × Tag) ⊕ Option (SebqPlaintext k l)) Bool)

private lemma repairedPairExpWith_eq_until_bad {k k₀ l a : ℕ} {MacKey Tag : Type*} [DecidableEq Tag]
    {G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2))}
    {mac : MacKey → SebqCiphertext k l k₀ → Tag} (b : Bool)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l))
    (L : SebqKey k) (km : MacKey) (O₁ O₂ : RepairedOracle k k₀ l Tag)
    (h₁ : ∀ s q x, x ∈ (O₁ (s, true) q).support → x.2.2 = true)
    (h₂ : ∀ s q x, x ∈ (O₂ (s, true) q).support → x.2.2 = true)
    (heq : ∀ s q,
      (O₁ (s, false) q).map
        (fun x ↦ if x.2.2 then Sum.inl () else Sum.inr (x.1, x.2.1)) =
      (O₂ (s, false) q).map
        (fun x ↦ if x.2.2 then Sum.inl () else Sum.inr (x.1, x.2.1))) :
    (repairedPairExpWith k k₀ l a G mac b A L km O₁).map
      (fun x ↦ if x.2 then (Sum.inl () : Unit ⊕ Bool) else Sum.inr x.1) =
    (repairedPairExpWith k k₀ l a G mac b A L km O₂).map
      (fun x ↦ if x.2 then (Sum.inl () : Unit ⊕ Bool) else Sum.inr x.1) := by
  let proj : Unit ⊕ (Bool × Finset (SebqCiphertext k l k₀ × Tag)) → Unit ⊕ Bool
    | .inl () => .inl () | .inr x => .inr x.1
  have hproj : ∀ (O : RepairedOracle k k₀ l Tag)
      (p : OracleProg (SebqPlaintext k l ⊕ (SebqCiphertext k l k₀ × Tag))
        ((SebqCiphertext k l k₀ × Tag) ⊕ Option (SebqPlaintext k l)) Bool) s f,
      ((p.runWithState O (s, f)).map fun y ↦ if y.2.2 then Sum.inl () else Sum.inr y.1) =
        ((p.runWithState O (s, f)).map
          (fun y ↦ if y.2.2 then Sum.inl () else Sum.inr (y.1, y.2.1))).map proj := fun O p s f ↦ by
    rw [PMF.map_comp]; congr 1; ext ⟨_, ⟨_, b'⟩⟩; cases b' <;> rfl
  let cont : RepairedOracle k k₀ l Tag →
      Unit ⊕ (Stage1Leaf k k₀ l Tag × Finset (SebqCiphertext k l k₀ × Tag)) → PMF (Unit ⊕ Bool)
    | _, .inl () => PMF.pure (Sum.inl ())
    | O, .inr (⟨challengePair, stage2⟩, encOutputs₁) => ((tildeSebqScheme k k₀ l a G).enc L
        (if b then challengePair.1.2 else challengePair.1.1)).bind fun rcStar ↦
          ((stage2 (rcStar, mac km rcStar)).runWithState O
            (insert (rcStar, mac km rcStar) encOutputs₁, false)).map
            fun y ↦ if y.2.2 then Sum.inl () else Sum.inr y.1
  have hside : ∀ (O : RepairedOracle k k₀ l Tag),
      (∀ s q x, x ∈ (O (s, true) q).support → x.2.2 = true) →
      ((A.stage1.runWithState O (∅, false)).bind fun y : Stage1Leaf k k₀ l Tag ×
        (Finset (SebqCiphertext k l k₀ × Tag) × Bool) ↦
        ((tildeSebqScheme k k₀ l a G).enc L (if b = true then y.1.1.1.2 else y.1.1.1.1)).bind
          fun rcStar ↦ ((y.1.2 (rcStar, mac km rcStar)).runWithState O
            (insert (rcStar, mac km rcStar) y.2.1, y.2.2)).map
            fun x ↦ if x.2.2 = true then (Sum.inl () : Unit ⊕ Bool) else Sum.inr x.1) =
        ((A.stage1.runWithState O (∅, false)).map
          fun y ↦ if y.2.2 then Sum.inl () else Sum.inr (y.1, y.2.1)).bind (cont O) := fun O hO ↦ by
    rw [PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨⟨challengePair, stage2⟩, ⟨encOutputs₁, b₁⟩⟩ ↦ ?_)
    cases b₁; · rfl
    · simp_rw [show ∀ rcStar, ((stage2 (rcStar, mac km rcStar)).runWithState O
          (insert (rcStar, mac km rcStar) encOutputs₁, true)).map
          (fun y' ↦ if y'.2.2 = true then Sum.inl () else Sum.inr y'.1) = PMF.pure (Sum.inl ()) from
        fun rcStar ↦ by rw [hproj, runWithState_map_bad_true O hO, PMF.pure_map],
        PMF.bind_const]; rfl
  rw [repairedPairExpWith, repairedPairExpWith]; simp_rw [PMF.map_bind, PMF.map_comp]
  rw [show (fun x : Bool × Bool ↦ if x.2 then (Sum.inl () : Unit ⊕ Bool) else Sum.inr x.1) ∘
      (fun x : Bool × (Finset (SebqCiphertext k l k₀ × Tag) × Bool) ↦ (x.1, x.2.2)) =
      fun x ↦ if x.2.2 then Sum.inl () else Sum.inr x.1 from rfl, hside O₁ h₁, hside O₂ h₂,
    runWithState_identical_until_bad O₁ O₂ h₁ h₂ heq A.stage1 ∅]
  congr 1; funext x; rcases x with ⟨⟩ | ⟨⟨challengePair, stage2⟩, encOutputs₁⟩; · rfl
  · exact congrArg (PMF.bind _) (funext fun rcStar ↦ by
      rw [hproj O₁, hproj O₂, runWithState_identical_until_bad O₁ O₂ h₁ h₂ heq])

private lemma repairedPairExp_eq_indCca_and_forge {k k₀ l a : ℕ} {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) (b : Bool)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    let fullPair := (repairedTildeSebqScheme k k₀ l a G mac).keygen.bind fun kpair ↦
      repairedPairExpWith k k₀ l a G mac b A kpair.1 kpair.2
        (repairedForgeOracle k k₀ l a G mac kpair.1 kpair.2)
    fullPair.map Prod.fst = indCcaExp (repairedTildeSebqScheme k k₀ l a G mac) (fun _ ↦ l) b A ∧
    fullPair.map Prod.snd = repairedMacForgeExp k k₀ l a G mac b A := by
  dsimp only; constructor
  · rw [indCcaExp_def]; simp only [repairedPairExpWith, PMF.map_bind, PMF.map_comp]
    congr 1; funext ⟨L, km⟩; rw [← runWithState_repairedForgeOracle_proj A.stage1 ∅ false,
      PMF.bind_map]; congr 1; funext y; dsimp only [Function.comp_apply]
    rw [repairedTildeSebqScheme_enc, PMF.bind_map]; congr 1; funext rcStar
    have hst2 := @runWithState_repairedForgeOracle_proj k k₀ l a _ _ _ _ _ G mac L km _
      (y.1.2 (rcStar, mac km rcStar)) (insert (rcStar, mac km rcStar) y.2.1) y.2.2
    rw [show (Prod.fst ∘ fun x : Bool × (Finset (SebqCiphertext k l k₀ × Tag) × Bool) ↦
        (x.1, x.2.2)) = Prod.fst ∘ fun x ↦ (x.1, x.2.1) from rfl, ← PMF.map_comp, hst2]
    dsimp only [Function.comp_apply]; rw [finset_insert_decEq_congr]
  · rw [repairedMacForgeExp]; simp only [repairedPairExpWith, PMF.map_bind, PMF.map_comp]
    congr 1; funext ⟨L, km⟩; congr 1; funext y
    dsimp only [Function.comp_apply]; rw [repairedTildeSebqScheme_enc, PMF.bind_map]; rfl

private lemma repairedSimPairExp_fst_eq {k k₀ l a : ℕ} {MacKey Tag : Type*} [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag) (b : Bool)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l))
    (km : MacKey) : ((sebqKeygen k).bind fun L ↦
      (repairedPairExpWith k k₀ l a G mac b A L km
        (repairedSimOracle k k₀ l a G mac L km)).map Prod.fst) =
    indCpaExp (tildeSebqScheme k k₀ l a G) (fun _ ↦ l) b
      (repairedToTildeCpaAdvWithKey k k₀ l mac km A) := by
  rw [indCpaExp_def, tildeSebqScheme_keygen]; congr 1; funext L; rw [repairedPairExpWith,
    repairedToTildeCpaAdvWithKey, oracleProg_run_map, PMF.map_bind, PMF.bind_map]
  simp only [PMF.map_bind, PMF.map_comp, ← runWithState_repairedSimOracle_proj A.stage1 ∅ false,
    PMF.bind_map]
  exact congrArg (PMF.bind _) (funext fun y ↦ congrArg (PMF.bind _) (funext fun rcStar ↦
    runWithState_repairedSimOracle_proj (y.1.2 (rcStar, mac km rcStar))
      (insert (rcStar, mac km rcStar) y.2.1) y.2.2))

/-- Concrete game-hopping IND-CCA security reduction for `repairedTildeSebqScheme`: bounds
`indCcaAdv (repairedTildeSebqScheme ...) (fun _ ↦ l) A` by MAC forgery probability plus the
IND-CPA advantage of `repairedToTildeCpaAdv ... A` against `tildeSebqScheme` (noting that full
IND-CCA security requires an IND-CPA-secure inner scheme). -/
theorem repairedTildeSebqScheme_indCca_bound (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    indCcaAdv (repairedTildeSebqScheme k k₀ l a G mac) (fun _ ↦ l) A ≤
      indCpaAdv (tildeSebqScheme k k₀ l a G) (fun _ ↦ l)
        (repairedToTildeCpaAdv k k₀ l a G mac A) +
        2 * repairedMacForgeProb k k₀ l a G mac A := by
  let S := repairedTildeSebqScheme k k₀ l a G mac
  let fullReal : Bool → PMF (Bool × Bool) := fun b ↦ S.keygen.bind fun kpair ↦
    repairedPairExpWith k k₀ l a G mac b A kpair.1 kpair.2
      (repairedForgeOracle k k₀ l a G mac kpair.1 kpair.2)
  let fullSim : Bool → PMF (Bool × Bool) := fun b ↦ S.keygen.bind fun kpair ↦
    repairedPairExpWith k k₀ l a G mac b A kpair.1 kpair.2
      (repairedSimOracle k k₀ l a G mac kpair.1 kpair.2)
  have hhop : ∀ b : Bool,
      ((fullReal b).map Prod.fst true).toReal ≤
        ((fullSim b).map Prod.fst true).toReal + ((fullReal b).map Prod.snd true).toReal ∧
      ((fullSim b).map Prod.fst true).toReal ≤
        ((fullReal b).map Prod.fst true).toReal + ((fullReal b).map Prod.snd true).toReal := by
    intro b
    have hmap : (fullReal b).map (fun x ↦ if x.2 then (Sum.inl () : Unit ⊕ Bool) else Sum.inr x.1) =
        (fullSim b).map (fun x ↦ if x.2 then (Sum.inl () : Unit ⊕ Bool) else Sum.inr x.1) := by
      simp only [fullReal, fullSim, PMF.map_bind]; exact congrArg (PMF.bind _) (funext fun ⟨L, km⟩ ↦
        repairedPairExpWith_eq_until_bad b A L km _ _ repairedForgeOracle_bad_preserved
          repairedSimOracle_bad_preserved repairedOracles_eq_until_bad)
    have hproj2 : ∀ (f : Unit ⊕ Bool → Bool) (g : Bool × Bool → Bool),
        (∀ x, f (if x.2 then Sum.inl () else Sum.inr x.1) = g x) →
        ((fullReal b).map g) true = ((fullSim b).map g) true := fun f g hfg ↦ by
      have hm := congrArg (fun μ : PMF (Unit ⊕ Bool) ↦ μ.map f) hmap; simp only [PMF.map_comp] at hm
      rw [show f ∘ (fun x : Bool × Bool ↦ if x.2 then Sum.inl () else Sum.inr x.1) = g from
        funext hfg] at hm; exact congrFun (congrArg DFunLike.coe hm) true
    exact pmf_bool_prod_fst_le (fullReal b) (fullSim b)
      (hproj2 (fun | .inl () => false | .inr b' => b') _ fun ⟨_, f⟩ ↦ by cases f <;> simp)
      (hproj2 (fun | .inl () => true | .inr _ => false) _ fun ⟨_, f⟩ ↦ by cases f <;> rfl)
  have hreal_true := repairedPairExp_eq_indCca_and_forge G mac true A
  have hreal_false := repairedPairExp_eq_indCca_and_forge G mac false A
  have hsim_avg : ∀ b : Bool, ((fullSim b).map Prod.fst true).toReal =
      (Fintype.card MacKey : ℝ)⁻¹ * ∑ km : MacKey, (indCpaExp (tildeSebqScheme k k₀ l a G)
        (fun _ ↦ l) b (repairedToTildeCpaAdvWithKey k k₀ l mac km A) true).toReal := fun b ↦ by
    have hbind : (fullSim b).map Prod.fst = (uniformMacKeyPMF MacKey).bind fun km ↦
        indCpaExp (tildeSebqScheme k k₀ l a G) (fun _ ↦ l) b
          (repairedToTildeCpaAdvWithKey k k₀ l mac km A) := by
      dsimp only [fullSim]; rw [repairedTildeSebqScheme_keygen, PMF.bind_bind]
      simp_rw [PMF.bind_map]; rw [PMF.bind_comm, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun km ↦ ?_); dsimp only [Function.comp_apply]
      rw [PMF.map_bind]; exact repairedSimPairExp_fst_eq G mac b A km
    rw [hbind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun km _ ↦ ENNReal.mul_ne_top
      (PMF.apply_ne_top _ km) (PMF.apply_ne_top _ true))]; simp_rw [ENNReal.toReal_mul,
      uniformMacKeyPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum]
  have hsim_diff : ((fullSim true).map Prod.fst true).toReal -
        ((fullSim false).map Prod.fst true).toReal ≤ indCpaAdv (tildeSebqScheme k k₀ l a G)
        (fun _ ↦ l) (repairedToTildeCpaAdv k k₀ l a G mac A) := by
    rw [hsim_avg true, hsim_avg false, ← mul_sub, ← Finset.sum_sub_distrib]
    have hsum_le : ∑ km : MacKey, ((indCpaExp (tildeSebqScheme k k₀ l a G) (fun _ ↦ l) true
        (repairedToTildeCpaAdvWithKey k k₀ l mac km A) true).toReal - (indCpaExp
        (tildeSebqScheme k k₀ l a G) (fun _ ↦ l) false (repairedToTildeCpaAdvWithKey k k₀ l
        mac km A) true).toReal) ≤ ∑ _ : MacKey, indCpaAdv (tildeSebqScheme k k₀ l a G) (fun _ ↦ l)
        (repairedToTildeCpaAdv k k₀ l a G mac A) :=
      Finset.sum_le_sum fun km _ ↦ bestMacKey_spec k k₀ l a G mac A km
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_; rw [Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]
  have h1 := (hhop true).1; have h2 := (hhop false).2; rw [indCcaAdv_def, ← hreal_true.1,
    ← hreal_false.1, repairedMacForgeProb_def, ← hreal_true.2, ← hreal_false.2]; linarith

/-- LOR-CCA security reduction corollary for `repairedTildeSebqScheme` applied to
`indCcaToLorCca A`. -/
theorem repairedTildeSebqScheme_lorCca_bound (k k₀ l a : ℕ) {MacKey Tag : Type*}
    [Fintype MacKey] [Nonempty MacKey] [DecidableEq Tag]
    (G : (Fin k₀ → (Fin k → ZMod 2)) → (Fin a → (Fin k → ZMod 2)))
    (mac : MacKey → SebqCiphertext k l k₀ → Tag)
    (A : IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l k₀ × Tag) (fun _ ↦ l)) :
    lorCcaAdv (repairedTildeSebqScheme k k₀ l a G mac) (fun _ ↦ l) (indCcaToLorCca A) ≤
      indCpaAdv (tildeSebqScheme k k₀ l a G) (fun _ ↦ l)
        (repairedToTildeCpaAdv k k₀ l a G mac A) +
        2 * repairedMacForgeProb k k₀ l a G mac A := by
  rw [lorCcaAdv_indCcaToLorCca]
  exact repairedTildeSebqScheme_indCca_bound k k₀ l a G mac A

end RepairedTildeSebq

end

end Papers.arxiv_2408_04490

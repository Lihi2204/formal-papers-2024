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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Security Analysis of SEBQ (IND-CPA and IND-CCA2)

Formalization of the IND-CPA and IND-CCA2 security analysis of `SEBQ` in Section
`\ref{sec:security analysis of MOBQ}` of Kumar, Singh, Gupta, and Gupta, *"Symmetric Encryption
Scheme Based on Quasigroup Using Chained Mode of Operation"* (`arXiv:2408.04490v1`), in Lean with
standard Lean axioms (see `Papers.arxiv_2408_04490.LeftOrRightSecurity` for LOR-CPA / LOR-CCA
reductions and `Papers.arxiv_2408_04490.TildeSebqSecurity` for $\widetilde{\mathrm{SEBQ}}$ and
its Encrypt-then-MAC repair):

1. **Repeated-Message IND-CPA Attacks (`thm:indcpa`, Bullet 1)**:
   - `sebqChosenIVScheme`, `sebqChosenIVScheme_correct`, `sebqChosenIVCpaAdv`,
     `sebqChosenIVCpa_adv_eq_one` (1-query chosen-IV attack achieving advantage `1`).
   - `sebqRepeatedCpaAdv`, `sebqRepeatedCpa_adv_eq`, `sebqRepeatedCpa_adv_tendsto` (`q`-query
     attack against `sebqScheme k l n` with advantage `1 - (1 - ((2 ^ (n * k) : ℕ) : ℝ)⁻¹) ^ q`).
2. **Non-Repeated-Message Single-Block IND-CPA Security (`thm:indcpa`, Bullet 2, `l = 1, n = 1`)
   and Erratum 5 Counterexamples**:
   - `OracleProg.QueriesAvoid`, `OracleProg.AllLeaves`, `NonRepeatedSingleBlockCpaAdv`,
     `swapColsKey`, `swapColsEquiv`, `sebqEnc_swapColsKey_eq_of_ne`, `sebqEnc_swapColsKey_eq_swap`,
     and `sebq_indcpa_nonrepeated` (`indCpaAdv (sebqScheme k 1 1) (fun _ ↦ 1) A = 0`).
   - Erratum 5 (`thm:indcpa` Bullet 2 fails for multi-block `l ≥ 2` and multi-IV `n ≥ 2`):
     `sebqMultiBlockZeroQueryCpaAdv` (`0` queries, `l ≥ 2, n = 1`, exact advantage
     `((2 ^ (2 * k) : ℕ) : ℝ)⁻¹` for all `k ≥ 1`), `sebqMultiBlockOneBitCpaAdv` (`0` queries,
     `k = 1, l = 2, n = 1`, advantage `1`), and `sebqMultiIvZeroQueryCpaAdv` (`0` queries,
     `k = 1, l = 1, n = 2`, advantage `1`).
3. **SEBQ IND-CCA2 Insecurity (`prop:indcca`)**:
   - `sebqIndCcaAdv`, `sebqIndCca_adv_eq_one` (`l = 1`), and `sebqMultiBlockIndCcaAdv`,
     `sebqMultiBlockIndCca_adv_eq_one` (general `k ≥ 1, l ≥ 1, n ≥ 1`, `0` encryption queries,
     `2^k - 1` decryption queries, advantage `1`).

## Formalization Notes

- **Erratum 5 (Scope of `thm:indcpa` Bullet 2 — single-block single-IV restriction)**:
  Theorem `\ref{thm:indcpa}` claims IND-CPA security for general SEBQ when repeated messages are
  disallowed. The column-swap proof (`fig:IND-CPAattack`) establishes `indCpaAdv = 0` only when
  `l = 1` and `n = 1` (`sebq_indcpa_nonrepeated`); for `l ≥ 2` or `n ≥ 2`, zero-query non-repeated
  adversaries already achieve positive IND-CPA advantage (`sebqMultiBlockZeroQueryCpa_adv_pos`,
  `sebqMultiBlockOneBitCpa_adv_eq_one`, `sebqMultiIvZeroQueryCpa_adv_eq_one`).
-/

namespace Papers.arxiv_2408_04490

@[expose] public section

open scoped Papers.arxiv_2408_04490

/-! ### Common Helpers & `OracleProg.map` -/

private lemma zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

lemma fin_one_zmod2_add_one_ne_self (x : Fin 1 → ZMod 2) : x + 1 ≠ x := by
  intro h; have h0 := congrFun h 0; rw [Pi.add_apply, Pi.one_apply] at h0
  exact (by decide : ∀ a : ZMod 2, a + 1 ≠ a) (x 0) h0

lemma fin_one_zmod2_eq_zero_or_one (x : Fin 1 → ZMod 2) : x = 0 ∨ x = 1 := by
  rcases (by revert x; decide : x 0 = 0 ∨ x 0 = 1) with hx | hx
  · left; ext i; fin_cases i; exact hx
  · right; ext i; fin_cases i; exact hx

lemma sebqKey_one_apply (L : SebqKey 1) (x y : Fin 1 → ZMod 2) : L x y = x + y + L 0 0 := by
  have hab : L 0 1 0 ≠ L 0 0 0 := fun h ↦
    fin_one_zmod2_add_one_ne_self 0 ((L.row_injective 0) (funext fun i ↦ by fin_cases i; exact h))
  have hac : L 1 0 0 ≠ L 0 0 0 := fun h ↦
    fin_one_zmod2_add_one_ne_self 0 ((L.col_injective 0) (funext fun i ↦ by fin_cases i; exact h))
  have hbd : L 1 1 0 ≠ L 0 1 0 := fun h ↦
    fin_one_zmod2_add_one_ne_self 0 ((L.col_injective 1) (funext fun i ↦ by fin_cases i; exact h))
  have hrel : ∀ a b c d : ZMod 2, b ≠ a → c ≠ a → d ≠ b → b = 1 + a ∧ c = 1 + a ∧ d = a := by
    decide
  obtain ⟨hb, hc, hd⟩ := hrel (L 0 0 0) (L 0 1 0) (L 1 0 0) (L 1 1 0) hab hac hbd
  rcases fin_one_zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases fin_one_zmod2_eq_zero_or_one y with rfl | rfl
  · simp
  · ext i; fin_cases i; simpa using hb
  · ext i; fin_cases i; simpa using hc
  · ext i; fin_cases i; simpa using hd.trans ((by decide : ∀ a : ZMod 2, a = 1 + 1 + a) _)

lemma eVec_finOne {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) (a : Q) (R : Fin 1 → Q) :
    eVec L a R = ![L (R 0) a] := by
  ext i; obtain rfl : i = 0 := Fin.eq_zero i
  simp [xorTail_def, eVecAux_zero_idx]

lemma sebq_two_plaintexts_ne {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    (fun _ : Fin l ↦ (0 : Fin k → ZMod 2)) ≠
      (fun _ : Fin l ↦ basis0 k (Nat.succ_le_of_lt hk)) := by
  intro h; have h0 := congrFun (congrFun h ⟨0, hl⟩) ⟨0, hk⟩
  rw [Pi.zero_apply, basis0_self] at h0; exact zmod2_zero_ne_one h0

lemma pmf_bind_apply_eq_const {α β : Type*} (μ : PMF α) (f : α → PMF β)
    (y : β) (c : ENNReal) (h : ∀ x ∈ μ.support, f x y = c) : (μ.bind f) y = c := by
  rw [PMF.bind_apply, show (fun x ↦ μ x * f x y) = fun x ↦ μ x * c from funext fun x ↦ by
    by_cases hx : x ∈ μ.support
    · rw [h x hx]
    · rw [PMF.mem_support_iff, not_not] at hx; rw [hx, zero_mul, zero_mul],
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

lemma finset_insert_decEq_congr {α : Type*} (d₁ d₂ : DecidableEq α) (a : α)
    (s : Finset α) : @insert α (Finset α) (@Finset.instInsert α d₁) a s =
      @insert α (Finset α) (@Finset.instInsert α d₂) a s := by
  cases Subsingleton.elim d₁ d₂; rfl

lemma sebqScheme_enc_fn (k l n : ℕ) (L : SebqKey k) :
    (sebqScheme k l n).enc L = sebqEnc k l n L := rfl

lemma sebqEncryptWithIV_finZero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    ∀ (l : ℕ) (R : Fin 0 → Q) (M : Fin l → Q), sebqEncryptWithIV L R M = M
  | 0, _, _ => funext fun i ↦ i.elim0
  | l + 1, R, M => by
    rw [sebqEncryptWithIV_def, eTransformText_def, eTransform_succ, eFold_zero]
    ext i; induction i using Fin.induction with
    | zero => simp
    | succ j _ =>
      have ht := sebqEncryptWithIV_finZero L l (eVec L (M 0) R) (Fin.tail M)
      rw [sebqEncryptWithIV_def, eTransformText_def] at ht; exact congrFun ht j

lemma sebqDecryptWithIV_finZero {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    ∀ (l : ℕ) (R : Fin 0 → Q) (C : Fin l → Q), sebqDecryptWithIV L R C = C
  | 0, _, _ => funext fun i ↦ i.elim0
  | l + 1, R, C => by
    rw [sebqDecryptWithIV_def, dTransformText_def, dTransform_succ, dFold_zero]
    ext i; induction i using Fin.induction with
    | zero => simp
    | succ j _ =>
      have ht := sebqDecryptWithIV_finZero L l (dVec L (C 0) R) (Fin.tail C)
      rw [sebqDecryptWithIV_def, dTransformText_def] at ht; exact congrFun ht j

lemma sebqEncryptWithIV_injective_all {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (R : Fin n → Q) : Function.Injective (sebqEncryptWithIV (l := l) L R) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro M₁ M₂ h; rwa [sebqEncryptWithIV_finZero L l R M₁, sebqEncryptWithIV_finZero L l R M₂] at h
  · exact (sebqEncryptWithIV_bijective L hn R).injective

/-- Order-2 cancellation for 2-block chaining states: for any `L : SebqKey 1`,
`sebqEncryptWithIV L R ![m] 0 = R 0 + R 1 + m`. -/
lemma sebqEncryptWithIV_finOne_finTwo_keyOne (L : SebqKey 1) (R : Fin 2 → (Fin 1 → ZMod 2))
    (M : Fin 1 → (Fin 1 → ZMod 2)) :
    sebqEncryptWithIV L R M 0 = R 0 + R 1 + M 0 := by
  rw [show (0 : Fin 1) = ⟨0, Nat.zero_lt_one⟩ from rfl,
    sebqEncryptWithIV_zero L Nat.zero_lt_one (by decide) R M, eFold_succ, eFold_succ, eFold_zero,
    sebqKey_one_apply, sebqKey_one_apply]
  ext i; fin_cases i; simp only [Pi.add_apply]
  have h2 : ∀ r₀ r₁ m c : ZMod 2, r₁ + (r₀ + m + c) + c = r₀ + r₁ + m := by decide
  exact h2 (R 0 0) (R 1 0) (M 0 0) (L 0 0 0)

/-- Functorial map on the output of an adaptive `OracleProg`. -/
def OracleProg.map {Query Resp α β : Type*} (f : α → β) :
    OracleProg Query Resp α → OracleProg Query Resp β
  | .pure a => OracleProg.pure (f a)
  | .query q k => OracleProg.query q fun r ↦ (k r).map f

@[simp] lemma OracleProg.map_pure {Query Resp α β : Type*} (f : α → β) (a : α) :
    (OracleProg.pure a : OracleProg Query Resp α).map f = OracleProg.pure (f a) := rfl

@[simp] lemma OracleProg.map_query {Query Resp α β : Type*} (f : α → β) (q : Query)
    (k : Resp → OracleProg Query Resp α) : (OracleProg.query q k : OracleProg Query Resp α).map f =
      OracleProg.query q fun r ↦ (k r).map f := rfl

lemma oracleProg_run_map {Query Resp α β : Type*} (O : Query → PMF Resp) (f : α → β) :
    ∀ p : OracleProg Query Resp α, (p.map f).run O = (p.run O).map f
  | .pure _ => by rw [OracleProg.map_pure, OracleProg.run_pure, OracleProg.run_pure, PMF.pure_map]
  | .query q k => by
    rw [OracleProg.map_query, OracleProg.run_query, OracleProg.run_query, PMF.map_bind]
    exact congrArg (PMF.bind (O q)) (funext fun r ↦ oracleProg_run_map O f (k r))

lemma oracleProg_queryCountWith_map {Query Resp α β : Type*} (f : α → β) (cont : β → ℕ) :
    ∀ p : OracleProg Query Resp α, (p.map f).queryCountWith cont = p.queryCountWith (cont ∘ f)
  | .pure _ => rfl
  | .query _ k => by
    simp only [OracleProg.map_query, OracleProg.queryCountWith_query]
    exact congrArg (1 + iSup ·) (funext fun r ↦ oracleProg_queryCountWith_map f cont (k r))

/-! ### Section 1: Repeated-Message IND-CPA Attacks (`thm:indcpa`, Bullet 1) -/

section RepeatedMessageAttacks

/-- Chosen-IV variant of SEBQ where encryption takes `(M, R)` with explicit initial vector `R`. -/
noncomputable def sebqChosenIVScheme (k l n : ℕ) :
    SymmEncScheme (SebqKey k) (SebqPlaintext k l × (Fin n → (Fin k → ZMod 2)))
      (SebqCiphertext k l n) where
  keygen := sebqKeygen k
  enc L mr := PMF.pure (mr.2, sebqEncryptWithIV L mr.2 mr.1)
  dec L rc := some (sebqDecryptWithIV L rc.1 rc.2, rc.1)

lemma sebqChosenIVScheme_def (k l n : ℕ) : sebqChosenIVScheme k l n =
    ⟨sebqKeygen k, fun L mr ↦ PMF.pure (mr.2, sebqEncryptWithIV L mr.2 mr.1),
     fun L rc ↦ some (sebqDecryptWithIV L rc.1 rc.2, rc.1)⟩ := rfl

@[simp] theorem sebqChosenIVScheme_keygen (k l n : ℕ) :
    (sebqChosenIVScheme k l n).keygen = sebqKeygen k := rfl

@[simp] theorem sebqChosenIVScheme_enc (k l n : ℕ) (L : SebqKey k)
    (mr : SebqPlaintext k l × (Fin n → (Fin k → ZMod 2))) :
    (sebqChosenIVScheme k l n).enc L mr = PMF.pure (mr.2, sebqEncryptWithIV L mr.2 mr.1) := rfl

@[simp] theorem sebqChosenIVScheme_dec (k l n : ℕ) (L : SebqKey k) (rc : SebqCiphertext k l n) :
    (sebqChosenIVScheme k l n).dec L rc = some (sebqDecryptWithIV L rc.1 rc.2, rc.1) := rfl

/-- Decryption correctness of `sebqChosenIVScheme k l n` for every `0 < n`. -/
theorem sebqChosenIVScheme_correct (k l n : ℕ) (hn : 0 < n) :
    (sebqChosenIVScheme k l n).Correct := by
  rw [SymmEncScheme.correct_iff]; intro L _ mr c hc
  rw [sebqChosenIVScheme_enc, PMF.mem_support_pure_iff] at hc; subst hc
  rw [sebqChosenIVScheme_dec, sebqDecryptWithIV_sebqEncryptWithIV L hn mr.2 mr.1]

/-- Explicit 1-query IND-CPA adversary against `sebqChosenIVScheme k l n`. -/
def sebqChosenIVCpaAdv (k l n : ℕ) (hk : 0 < k) :
    IndCpaAdversary (SebqPlaintext k l × (Fin n → (Fin k → ZMod 2)))
      (SebqCiphertext k l n) (fun _ ↦ l) where
  stage1 :=
    OracleProg.query ((fun _ ↦ 0), (0 : Fin n → Fin k → ZMod 2)) fun c₀ ↦
      OracleProg.pure (⟨(((fun _ ↦ 0), 0), ((fun _ ↦ basis0 k (Nat.succ_le_of_lt hk)), 0)), rfl⟩,
        fun cStar ↦ OracleProg.pure (decide (cStar.2 ≠ c₀.2)))

lemma sebqChosenIVCpaAdv_def (k l n : ℕ) (hk : 0 < k) : sebqChosenIVCpaAdv k l n hk =
    ⟨OracleProg.query ((fun _ ↦ 0), (0 : Fin n → Fin k → ZMod 2)) fun c₀ ↦
      OracleProg.pure (⟨(((fun _ ↦ 0), 0), ((fun _ ↦ basis0 k (Nat.succ_le_of_lt hk)), 0)), rfl⟩,
        fun cStar ↦ OracleProg.pure (decide (cStar.2 ≠ c₀.2)))⟩ := rfl

/-- `sebqChosenIVCpaAdv k l n hk` makes `1` encryption query in total. -/
theorem sebqChosenIVCpaAdv_encQueryBound (k l n : ℕ) (hk : 0 < k) :
    (sebqChosenIVCpaAdv k l n hk).encQueryBound = 1 := by
  rw [IndCpaAdversary.encQueryBound_def]; simp only [sebqChosenIVCpaAdv_def,
    OracleProg.queryCountWith_query, OracleProg.queryCountWith_pure, OracleProg.queryCount_pure,
    ciSup_const, add_zero]

private lemma sebqChosenIVCpa_exp_eq (k l n : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hn : 0 < n) (b : Bool) :
    indCpaExp (sebqChosenIVScheme k l n) (fun _ ↦ l) b (sebqChosenIVCpaAdv k l n hk) =
      PMF.pure b := by
  rw [indCpaExp_def, ← PMF.bind_const (sebqChosenIVScheme k l n).keygen (PMF.pure b)]
  congr 1; funext L; simp only [sebqChosenIVCpaAdv_def, sebqChosenIVScheme_enc,
    OracleProg.run_query, OracleProg.run_pure, PMF.pure_bind]
  cases b; · simp
  · simp only [↓reduceIte, ne_eq, decide_eq_true ((sebqEncryptWithIV_bijective L hn 0).injective.ne
      (sebq_two_plaintexts_ne hk hl).symm)]

/-- Chosen-IV repeated-message attack: `sebqChosenIVCpaAdv` achieves IND-CPA advantage `1`
against `sebqChosenIVScheme k l n` for all `k ≥ 1`, `l ≥ 1`, `n ≥ 1`. -/
theorem sebqChosenIVCpa_adv_eq_one (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) (hn : 0 < n) :
    indCpaAdv (sebqChosenIVScheme k l n) (fun _ ↦ l) (sebqChosenIVCpaAdv k l n hk) = 1 := by
  rw [indCpaAdv_def, sebqChosenIVCpa_exp_eq k l n hk hl hn true,
    sebqChosenIVCpa_exp_eq k l n hk hl hn false]; simp [PMF.pure_apply]

/-- Stage-1 ciphertext-collection loop issuing `q` adaptive encryption queries on `M₀`. -/
def collectCiphertexts (k l n : ℕ) (M₀ : SebqPlaintext k l) :
    ℕ → Finset (SebqCiphertext k l n) →
      OracleProg (SebqPlaintext k l) (SebqCiphertext k l n) (Finset (SebqCiphertext k l n))
  | 0, seen => OracleProg.pure seen
  | q + 1, seen => OracleProg.query M₀ fun c ↦ collectCiphertexts k l n M₀ q (insert c seen)

@[simp] lemma collectCiphertexts_zero (k l n : ℕ) (M₀ : SebqPlaintext k l)
    (seen : Finset (SebqCiphertext k l n)) :
    collectCiphertexts k l n M₀ 0 seen = OracleProg.pure seen := rfl

@[simp] lemma collectCiphertexts_succ (k l n : ℕ) (M₀ : SebqPlaintext k l) (q : ℕ)
    (seen : Finset (SebqCiphertext k l n)) : collectCiphertexts k l n M₀ (q + 1) seen =
      OracleProg.query M₀ fun c ↦ collectCiphertexts k l n M₀ q (insert c seen) := rfl

private lemma collectCiphertexts_queryCountWith_const {k l n : ℕ} (M₀ : SebqPlaintext k l) (C : ℕ) :
    ∀ (q : ℕ) (seen : Finset (SebqCiphertext k l n)),
      (collectCiphertexts k l n M₀ q seen).queryCountWith (fun _ ↦ C) = q + C
  | 0, _ => by simp
  | q + 1, seen => by
    simp only [collectCiphertexts_succ, OracleProg.queryCountWith_query]
    rw [show (fun c ↦ (collectCiphertexts k l n M₀ q (insert c seen)).queryCountWith (fun _ ↦ C)) =
        fun _ ↦ q + C from funext fun c ↦ collectCiphertexts_queryCountWith_const M₀ C q _,
      ciSup_const]; omega

/-- Explicit `q`-query repeated-message IND-CPA adversary against standard random-IV
`sebqScheme k l n`: queries `M₀` `q` times in Stage 1 and checks whether `(R*, C*)` appeared. -/
def sebqRepeatedCpaAdv (k l n q : ℕ) (hk : 0 < k) :
    IndCpaAdversary (SebqPlaintext k l) (SebqCiphertext k l n) (fun _ ↦ l) where
  stage1 :=
    (collectCiphertexts k l n (fun _ ↦ 0) q ∅).map fun seen ↦
      (⟨((fun _ ↦ 0), (fun _ ↦ basis0 k (Nat.succ_le_of_lt hk))), rfl⟩,
        fun cStar ↦ OracleProg.pure (decide (cStar ∉ seen)))

lemma sebqRepeatedCpaAdv_def (k l n q : ℕ) (hk : 0 < k) :
    sebqRepeatedCpaAdv k l n q hk =
      ⟨(collectCiphertexts k l n (fun _ ↦ 0) q ∅).map fun seen ↦
        (⟨((fun _ ↦ 0), (fun _ ↦ basis0 k (Nat.succ_le_of_lt hk))), rfl⟩,
          fun cStar ↦ OracleProg.pure (decide (cStar ∉ seen)))⟩ := rfl

/-- `sebqRepeatedCpaAdv k l n q hk` makes `q` encryption queries in total. -/
theorem sebqRepeatedCpaAdv_encQueryBound (k l n q : ℕ) (hk : 0 < k) :
    (sebqRepeatedCpaAdv k l n q hk).encQueryBound = q := by
  rw [IndCpaAdversary.encQueryBound_def, sebqRepeatedCpaAdv_def, oracleProg_queryCountWith_map]
  simp only [Function.comp_def, OracleProg.queryCount_pure, ciSup_const,
    collectCiphertexts_queryCountWith_const, add_zero]

private noncomputable def probNotMem (k l n : ℕ) (L : SebqKey k) (M₀ : SebqPlaintext k l)
    (cStar : SebqCiphertext k l n) (q : ℕ) (seen : Finset (SebqCiphertext k l n)) : ENNReal :=
  ((collectCiphertexts k l n M₀ q seen).run (sebqEnc k l n L)).map
    (fun s ↦ decide (cStar ∉ s)) true

private lemma probNotMem_of_mem {k l n : ℕ} (L : SebqKey k) (M₀ : SebqPlaintext k l)
    (cStar : SebqCiphertext k l n) : ∀ (q : ℕ) (seen : Finset (SebqCiphertext k l n)),
      cStar ∈ seen → probNotMem k l n L M₀ cStar q seen = 0
  | 0, seen, hmem => by
    rw [probNotMem, collectCiphertexts_zero, OracleProg.run_pure, PMF.pure_map, PMF.pure_apply,
      decide_eq_false (not_not.mpr hmem)]; simp only [Bool.true_eq_false, ↓reduceIte]
  | q + 1, seen, hmem => by
    simp only [probNotMem, collectCiphertexts_succ, OracleProg.run_query, PMF.map_bind,
      PMF.bind_apply]
    rw [show (fun c : SebqCiphertext k l n ↦ (sebqEnc k l n L M₀) c *
        (((collectCiphertexts k l n M₀ q (insert c seen)).run (sebqEnc k l n L)).map
          (fun s ↦ decide (cStar ∉ s))) true) = fun _ ↦ 0 from funext fun c ↦ by
      have ih := probNotMem_of_mem L M₀ cStar q (insert c seen) (Finset.mem_insert_of_mem hmem)
      simp only [probNotMem] at ih; rw [ih, mul_zero], tsum_zero]

private lemma probNotMem_of_notMem_support {k l n : ℕ} (L : SebqKey k) (M₀ : SebqPlaintext k l)
    (cStar : SebqCiphertext k l n) (hnot : cStar ∉ (sebqEnc k l n L M₀).support) :
    ∀ (q : ℕ) (seen : Finset (SebqCiphertext k l n)),
      cStar ∉ seen → probNotMem k l n L M₀ cStar q seen = 1
  | 0, seen, hnmem => by
    rw [probNotMem, collectCiphertexts_zero, OracleProg.run_pure, PMF.pure_map, PMF.pure_apply,
      decide_eq_true hnmem, ite_eq_left rfl]
  | q + 1, seen, hnmem => by
    simp only [probNotMem, collectCiphertexts_succ, OracleProg.run_query, PMF.map_bind]
    refine pmf_bind_apply_eq_const (sebqEnc k l n L M₀) _ true 1 fun c hc ↦ ?_
    have hne : cStar ≠ c := fun h ↦ hnot (h ▸ hc)
    exact probNotMem_of_notMem_support L M₀ cStar hnot q (insert c seen)
      (by simp [Finset.mem_insert, hne, hnmem])

private lemma probNotMem_of_mem_support {k l n : ℕ} (L : SebqKey k) (M₀ : SebqPlaintext k l)
    (cStar : SebqCiphertext k l n) (hmem : cStar ∈ (sebqEnc k l n L M₀).support) :
    ∀ (q : ℕ) (seen : Finset (SebqCiphertext k l n)), cStar ∉ seen →
      probNotMem k l n L M₀ cStar q seen = (1 - ((2 ^ (n * k) : ℕ) : ENNReal)⁻¹) ^ q
  | 0, seen, hnmem => by
    rw [probNotMem, collectCiphertexts_zero, OracleProg.run_pure, PMF.pure_map, PMF.pure_apply,
      decide_eq_true hnmem, ite_eq_left rfl, pow_zero]
  | q + 1, seen, hnmem => by
    simp only [probNotMem, collectCiphertexts_succ, OracleProg.run_query, PMF.map_bind,
      PMF.bind_apply]
    set r : ENNReal := 1 - ((2 ^ (n * k) : ℕ) : ENNReal)⁻¹
    have hterm : ∀ c : SebqCiphertext k l n, (sebqEnc k l n L M₀) c *
        (((collectCiphertexts k l n M₀ q (insert c seen)).run (sebqEnc k l n L)).map
          (fun s ↦ decide (cStar ∉ s))) true =
        (if c = cStar then 0 else (sebqEnc k l n L M₀) c) * r ^ q := by
      intro c; by_cases hc : c = cStar
      · rcases hc with rfl
        have h0 := probNotMem_of_mem L M₀ c q (insert c seen) (Finset.mem_insert_self c seen)
        simp only [probNotMem] at h0; rw [h0, mul_zero, ite_eq_left rfl, zero_mul]
      · have ih := probNotMem_of_mem_support L M₀ cStar hmem q (insert c seen)
          (by simp [Finset.mem_insert, Ne.symm hc, hnmem])
        simp only [probNotMem] at ih; rw [ih, ite_eq_right hc]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    have hadd : (∑' c : SebqCiphertext k l n,
        ((if c = cStar then (0 : ENNReal) else (sebqEnc k l n L M₀) c) +
          if c = cStar then (sebqEnc k l n L M₀) cStar else 0)) =
        ∑' c : SebqCiphertext k l n, (sebqEnc k l n L M₀) c :=
      congrArg tsum (funext fun c ↦ by by_cases h : c = cStar <;> simp [h])
    rw [tsum_add, tsum_ite_eq, PMF.tsum_coe] at hadd
    rw [mem_support_sebqEnc_iff] at hmem; rw [sebqEnc_apply, ite_eq_left hmem] at hadd
    rw [ENNReal.eq_sub_of_add_eq (ENNReal.inv_ne_top.mpr (by positivity)) hadd, pow_succ']

private lemma sebqRepeatedCpa_exp_true (k l n q : ℕ) (hk : 0 < k) (hl : 0 < l) :
    indCpaExp (sebqScheme k l n) (fun _ ↦ l) true (sebqRepeatedCpaAdv k l n q hk) true = 1 := by
  rw [indCpaExp_def, sebqScheme_keygen]
  refine pmf_bind_apply_eq_const (sebqKeygen k) _ true 1 fun L _ ↦ ?_
  rw [sebqRepeatedCpaAdv_def, oracleProg_run_map, PMF.bind_map, Function.comp_def, PMF.bind_comm]
  refine pmf_bind_apply_eq_const _ _ true 1 fun cStar hcStar ↦ ?_
  rw [sebqScheme_enc, mem_support_sebqEnc_iff] at hcStar
  have hnot : cStar ∉ (sebqEnc k l n L (fun _ : Fin l ↦ 0)).support := by
    rw [mem_support_sebqEnc_iff, hcStar]; exact fun heq ↦
      sebq_two_plaintexts_ne hk hl (sebqEncryptWithIV_injective_all L cStar.1 heq).symm
  simpa [probNotMem, OracleProg.run_pure, PMF.pure_map, sebqScheme_enc_fn] using
    probNotMem_of_notMem_support L (fun _ : Fin l ↦ 0) cStar hnot q ∅ (Finset.notMem_empty cStar)

private lemma sebqRepeatedCpa_exp_false (k l n q : ℕ) (hk : 0 < k) :
    indCpaExp (sebqScheme k l n) (fun _ ↦ l) false (sebqRepeatedCpaAdv k l n q hk) true =
      (1 - ((2 ^ (n * k) : ℕ) : ENNReal)⁻¹) ^ q := by
  rw [indCpaExp_def, sebqScheme_keygen]
  refine pmf_bind_apply_eq_const (sebqKeygen k) _ true _ fun L _ ↦ ?_
  rw [sebqRepeatedCpaAdv_def, oracleProg_run_map, PMF.bind_map, Function.comp_def, PMF.bind_comm]
  refine pmf_bind_apply_eq_const _ _ true _ fun cStar hcStar ↦ ?_
  rw [sebqScheme_enc] at hcStar
  simpa [probNotMem, OracleProg.run_pure, PMF.pure_map, sebqScheme_enc_fn] using
    probNotMem_of_mem_support L (fun _ : Fin l ↦ 0) cStar hcStar q ∅ (Finset.notMem_empty cStar)

/-- Exact IND-CPA distinguishing advantage of `sebqRepeatedCpaAdv` against `sebqScheme k l n`. -/
theorem sebqRepeatedCpa_adv_eq (k l n q : ℕ) (hk : 0 < k) (hl : 0 < l) :
    indCpaAdv (sebqScheme k l n) (fun _ ↦ l) (sebqRepeatedCpaAdv k l n q hk) =
      1 - (1 - ((2 ^ (n * k) : ℕ) : ℝ)⁻¹) ^ q := by
  rw [indCpaAdv_def, sebqRepeatedCpa_exp_true k l n q hk hl,
    sebqRepeatedCpa_exp_false k l n q hk, ENNReal.toReal_one, ENNReal.toReal_pow]
  have hle : ((2 ^ (n * k) : ℕ) : ENNReal)⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one]; exact_mod_cast Nat.one_le_two_pow
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Asymptotic convergence: as `q → ∞`, the IND-CPA advantage of `sebqRepeatedCpaAdv` against
`sebqScheme k l n` converges to `1` for all `k ≥ 1`, `l ≥ 1`, `n ≥ 1`. -/
theorem sebqRepeatedCpa_adv_tendsto (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) (hn : 0 < n) :
    Filter.Tendsto
      (fun q ↦ indCpaAdv (sebqScheme k l n) (fun _ ↦ l) (sebqRepeatedCpaAdv k l n q hk))
      Filter.atTop (nhds 1) := by
  simp_rw [sebqRepeatedCpa_adv_eq k l n _ hk hl]
  set p : ℝ := ((2 ^ (n * k) : ℕ) : ℝ)⁻¹
  have hpow_ge : (2 : ℝ) ≤ ((2 ^ (n * k) : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_self_pow (Nat.mul_pos hn hk).ne' 2
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 := by dsimp only [p]; rw [inv_le_one₀ (by positivity)]; linarith
  simpa using tendsto_const_nhds.sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp_le) (sub_lt_self 1 hp_pos))

end RepeatedMessageAttacks

/-! ### Section 2: Non-Repeated Single-Block IND-CPA Security & Erratum 5 Counterexamples -/

section NonRepeatedMessageSecurity

/-- Predicate asserting that every encryption query of `p` lies outside `S`. -/
def OracleProg.QueriesAvoid {Query Resp Output : Type*} (S : Set Query) :
    OracleProg Query Resp Output → Prop
  | .pure _ => True
  | .query q k => q ∉ S ∧ ∀ r, (k r).QueriesAvoid S

lemma OracleProg.queriesAvoid_def {Query Resp Output : Type*} (S : Set Query)
    (p : OracleProg Query Resp Output) : p.QueriesAvoid S ↔
      match p with | .pure _ => True | .query q k => q ∉ S ∧ ∀ r, (k r).QueriesAvoid S := by
  cases p <;> rfl

@[simp] lemma OracleProg.queriesAvoid_pure {Query Resp Output : Type*} (S : Set Query)
    (out : Output) : (OracleProg.pure out : OracleProg Query Resp Output).QueriesAvoid S := trivial

@[simp] lemma OracleProg.queriesAvoid_query {Query Resp Output : Type*} (S : Set Query) (q : Query)
    (k : Resp → OracleProg Query Resp Output) : (OracleProg.query q k :
      OracleProg Query Resp Output).QueriesAvoid S ↔ q ∉ S ∧ ∀ r, (k r).QueriesAvoid S := Iff.rfl

/-- Predicate asserting that every leaf output `out` of `p` satisfies `P out`. -/
def OracleProg.AllLeaves {Query Resp Output : Type*} (P : Output → Prop) :
    OracleProg Query Resp Output → Prop
  | .pure out => P out
  | .query _ k => ∀ r, (k r).AllLeaves P

lemma OracleProg.allLeaves_def {Query Resp Output : Type*} (P : Output → Prop)
    (p : OracleProg Query Resp Output) : p.AllLeaves P ↔
      match p with | .pure out => P out | .query _ k => ∀ r, (k r).AllLeaves P := by
  cases p <;> rfl

@[simp] lemma OracleProg.allLeaves_pure {Query Resp Output : Type*} (P : Output → Prop)
    (out : Output) : (OracleProg.pure out : OracleProg Query Resp Output).AllLeaves P ↔ P out :=
  Iff.rfl

@[simp] lemma OracleProg.allLeaves_query {Query Resp Output : Type*} (P : Output → Prop) (q : Query)
    (k : Resp → OracleProg Query Resp Output) : (OracleProg.query q k :
      OracleProg Query Resp Output).AllLeaves P ↔ ∀ r, (k r).AllLeaves P := Iff.rfl

private lemma oracleProg_run_eq_of_queriesAvoid {Query Resp Output : Type*} (S : Set Query)
    (O₁ O₂ : Query → PMF Resp) (hO : ∀ q ∉ S, O₁ q = O₂ q) :
    ∀ p : OracleProg Query Resp Output, p.QueriesAvoid S → p.run O₁ = p.run O₂
  | .pure _, _ => rfl
  | .query q k, ⟨hq, hk⟩ => by
    rw [OracleProg.run_query, OracleProg.run_query, hO q hq]
    exact congrArg (PMF.bind (O₂ q))
      (funext fun r ↦ oracleProg_run_eq_of_queriesAvoid _ _ _ hO _ (hk r))

private lemma oracleProg_mem_support_run_of_allLeaves {Query Resp Output : Type*}
    (P : Output → Prop) (O : Query → PMF Resp) :
    ∀ (p : OracleProg Query Resp Output), p.AllLeaves P → ∀ x ∈ (p.run O).support, P x
  | .pure _, hout, _, hx => by
    rw [OracleProg.run_pure, PMF.mem_support_pure_iff] at hx; exact hx ▸ hout
  | .query _ k, hk, x, hx => by
    rw [OracleProg.run_query, PMF.mem_support_bind_iff] at hx
    rcases hx with ⟨r, _, hrx⟩; exact oracleProg_mem_support_run_of_allLeaves P O (k r) (hk r) x hrx

/-- Predicate characterizing non-repeated single-block (`l = 1, n = 1`) IND-CPA adversaries for
challenge plaintexts `(m₀, m₁)`. -/
def NonRepeatedSingleBlockCpaAdv (k : ℕ) (m₀ m₁ : SebqPlaintext k 1)
    (A : IndCpaAdversary (SebqPlaintext k 1) (SebqCiphertext k 1 1) (fun _ ↦ 1)) : Prop :=
  A.stage1.AllLeaves (fun x ↦ x.1.1 = (m₀, m₁) ∧ ∀ cStar, (x.2 cStar).QueriesAvoid {m₀, m₁}) ∧
    A.stage1.QueriesAvoid {m₀, m₁}

lemma nonRepeatedSingleBlockCpaAdv_def (k : ℕ) (m₀ m₁ : SebqPlaintext k 1)
    (A : IndCpaAdversary (SebqPlaintext k 1) (SebqCiphertext k 1 1) (fun _ ↦ 1)) :
    NonRepeatedSingleBlockCpaAdv k m₀ m₁ A ↔ A.stage1.AllLeaves (fun x ↦
      x.1.1 = (m₀, m₁) ∧ ∀ cStar, (x.2 cStar).QueriesAvoid {m₀, m₁}) ∧
      A.stage1.QueriesAvoid {m₀, m₁} := Iff.rfl

@[simp] lemma nonRepeatedSingleBlockCpaAdv_iff (k : ℕ) (m₀ m₁ : SebqPlaintext k 1)
    (A : IndCpaAdversary (SebqPlaintext k 1) (SebqCiphertext k 1 1) (fun _ ↦ 1)) :
    NonRepeatedSingleBlockCpaAdv k m₀ m₁ A ↔ A.stage1.AllLeaves (fun x ↦
      x.1.1 = (m₀, m₁) ∧ ∀ cStar, (x.2 cStar).QueriesAvoid {m₀, m₁}) ∧
      A.stage1.QueriesAvoid {m₀, m₁} := Iff.rfl

/-- Column-swap isotopism on `L : LatinSquare Q`, exchanging columns `a` and `b`. -/
noncomputable def swapColsKey {Q : Type*} (a b : Q) (L : LatinSquare Q) : LatinSquare Q :=
  have : DecidableEq Q := Classical.typeDecidableEq Q
  L.isotopicMap 1 (Equiv.swap a b) 1

lemma swapColsKey_def {Q : Type*} (a b : Q) (L : LatinSquare Q) : swapColsKey a b L =
    have : DecidableEq Q := Classical.typeDecidableEq Q
    L.isotopicMap 1 (Equiv.swap a b) 1 := rfl

@[simp, grind =]
lemma swapColsKey_apply {Q : Type*} [DecidableEq Q] (a b : Q) (L : LatinSquare Q) (i j : Q) :
    swapColsKey a b L i j = L i (Equiv.swap a b j) := by
  rw [swapColsKey]; simp only [LatinSquare.isotopicMap_apply, Equiv.symm_swap]
  rw [show Classical.typeDecidableEq Q = ‹DecidableEq Q› from Subsingleton.elim _ _]; rfl

/-- Swapping columns `a` and `b` in `LatinSquare Q` is an involution. -/
@[simp] theorem swapColsKey_involutive {Q : Type*} (a b : Q) :
    Function.Involutive (swapColsKey (Q := Q) a b) := by
  classical
  intro L; ext i j; rw [swapColsKey_apply, swapColsKey_apply, Equiv.swap_apply_self]

@[simp] theorem swapColsKey_swapColsKey {Q : Type*} (a b : Q) (L : LatinSquare Q) :
    swapColsKey a b (swapColsKey a b L) = L := swapColsKey_involutive a b L

/-- Column-swap involution packaged as an equivalence `Equiv.Perm (LatinSquare Q)`. -/
noncomputable def swapColsEquiv {Q : Type*} (a b : Q) : Equiv.Perm (LatinSquare Q) :=
  Function.Involutive.toPerm (swapColsKey a b) (swapColsKey_involutive a b)

lemma swapColsEquiv_def {Q : Type*} (a b : Q) : swapColsEquiv a b =
    Function.Involutive.toPerm (swapColsKey a b) (swapColsKey_involutive a b) := rfl

@[simp, grind =] lemma swapColsEquiv_apply {Q : Type*} (a b : Q) (L : LatinSquare Q) :
    swapColsEquiv a b L = swapColsKey a b L := rfl

@[simp] lemma swapColsEquiv_symm {Q : Type*} (a b : Q) :
    (swapColsEquiv a b).symm = swapColsEquiv (Q := Q) a b := rfl

/-- Swapping columns `m₀ 0` and `m₁ 0` preserves `sebqEnc k 1 1 L q` for `q ∉ {m₀, m₁}`. -/
theorem sebqEnc_swapColsKey_eq_of_ne {k : ℕ} (L : SebqKey k)
    (m₀ m₁ q : SebqPlaintext k 1) (hq₀ : q ≠ m₀) (hq₁ : q ≠ m₁) :
    sebqEnc k 1 1 (swapColsKey (m₀ 0) (m₁ 0) L) q = sebqEnc k 1 1 L q := by
  have hq0 : q 0 ≠ m₀ 0 := fun h ↦ hq₀ (funext fun i ↦ by fin_cases i; exact h)
  have hq1 : q 0 ≠ m₁ 0 := fun h ↦ hq₁ (funext fun i ↦ by fin_cases i; exact h)
  ext C; simp only [sebqEnc_apply]
  rw [show sebqEncryptWithIV (swapColsKey (m₀ 0) (m₁ 0) L) C.1 q = sebqEncryptWithIV L C.1 q from
    funext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rw [sebqEncryptWithIV_finOne_finOne,
      sebqEncryptWithIV_finOne_finOne, swapColsKey_apply, Equiv.swap_apply_of_ne_of_ne hq0 hq1]]

/-- Swapping columns `m₀ 0` and `m₁ 0` maps `sebqEnc k 1 1 _ m₁` to `sebqEnc k 1 1 L m₀`. -/
theorem sebqEnc_swapColsKey_eq_swap {k : ℕ} (L : SebqKey k) (m₀ m₁ : SebqPlaintext k 1) :
    sebqEnc k 1 1 (swapColsKey (m₀ 0) (m₁ 0) L) m₁ = sebqEnc k 1 1 L m₀ := by
  ext C; simp only [sebqEnc_apply]
  rw [show sebqEncryptWithIV (swapColsKey (m₀ 0) (m₁ 0) L) C.1 m₁ = sebqEncryptWithIV L C.1 m₀ from
    funext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; rw [sebqEncryptWithIV_finOne_finOne,
      sebqEncryptWithIV_finOne_finOne, swapColsKey_apply, Equiv.swap_apply_right]]

/-- Information-theoretic IND-CPA security of single-block, single-IV (`l = 1, n = 1`) SEBQ
under non-repeated-message queries: `indCpaAdv (sebqScheme k 1 1) (fun _ ↦ 1) A = 0`. -/
theorem sebq_indcpa_nonrepeated (k : ℕ) (m₀ m₁ : SebqPlaintext k 1)
    (A : IndCpaAdversary (SebqPlaintext k 1) (SebqCiphertext k 1 1) (fun _ ↦ 1))
    (hA : NonRepeatedSingleBlockCpaAdv k m₀ m₁ A) :
    indCpaAdv (sebqScheme k 1 1) (fun _ ↦ 1) A = 0 := by
  rw [nonRepeatedSingleBlockCpaAdv_iff] at hA; rcases hA with ⟨hleaves, havoid1⟩
  let σ : Equiv.Perm (SebqKey k) := swapColsEquiv (m₀ 0) (m₁ 0)
  let runKey : Bool → SebqKey k → PMF Bool := fun b L ↦
    (A.stage1.run (sebqEnc k 1 1 L)).bind fun ⟨challengePair, stage2⟩ ↦
      (sebqEnc k 1 1 L (if b then challengePair.1.2 else challengePair.1.1)).bind fun cStar ↦
        (stage2 cStar).run (sebqEnc k 1 1 L)
  have hrunKey : ∀ L : SebqKey k, runKey true (σ L) = runKey false L := by
    intro L; dsimp only [runKey]
    have hoff : ∀ q ∉ ({m₀, m₁} : Set (SebqPlaintext k 1)),
        sebqEnc k 1 1 (σ L) q = sebqEnc k 1 1 L q := fun q hq ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
      exact sebqEnc_swapColsKey_eq_of_ne L m₀ m₁ q hq.1 hq.2
    rw [oracleProg_run_eq_of_queriesAvoid {m₀, m₁} _ _ hoff A.stage1 havoid1]
    ext bOut; rw [PMF.bind_apply, PMF.bind_apply]; refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ (A.stage1.run (sebqEnc k 1 1 L)).support
    · obtain ⟨hpair, havoid2⟩ :=
        oracleProg_mem_support_run_of_allLeaves _ (sebqEnc k 1 1 L) A.stage1 hleaves x hx
      rcases x with ⟨challengePair, stage2⟩; dsimp only at hpair havoid2 ⊢
      simp only [↓reduceIte, Bool.false_eq_true, congrArg Prod.snd hpair, congrArg Prod.fst hpair]
      dsimp only [σ, swapColsEquiv_apply]; rw [sebqEnc_swapColsKey_eq_swap L m₀ m₁]
      rw [show ((sebqEnc k 1 1 L m₀).bind fun cStar ↦
          (stage2 cStar).run (sebqEnc k 1 1 (swapColsKey (m₀ 0) (m₁ 0) L))) =
          (sebqEnc k 1 1 L m₀).bind fun cStar ↦ (stage2 cStar).run (sebqEnc k 1 1 L) from
        congrArg (PMF.bind _) (funext fun cStar ↦
          oracleProg_run_eq_of_queriesAvoid {m₀, m₁} _ _ hoff (stage2 cStar) (havoid2 cStar))]
    · rw [PMF.mem_support_iff, not_not] at hx; rw [hx, zero_mul, zero_mul]
  have hexp : indCpaExp (sebqScheme k 1 1) (fun _ ↦ 1) true A =
      indCpaExp (sebqScheme k 1 1) (fun _ ↦ 1) false A := by
    ext bOut; rw [indCpaExp_def, indCpaExp_def, sebqScheme_keygen]
    simp only [sebqScheme_enc, PMF.bind_apply]; rw [← Equiv.tsum_eq σ]
    exact tsum_congr fun L ↦ by
      rw [sebqKeygen_apply, sebqKeygen_apply]
      exact congrArg _ (congrFun (congrArg DFunLike.coe (hrunKey L)) bOut)
  rw [indCpaAdv_def, hexp, sub_self]

/-! #### Erratum 5: Multi-Block (`l ≥ 2`) and Multi-IV (`n ≥ 2`) Counterexamples to Bullet 2 -/

private lemma sebqEncryptWithIV_finOne_block0 {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l : ℕ} (hl : 0 < l) (R : Fin 1 → Q) (M : Fin l → Q) :
    sebqEncryptWithIV L R M ⟨0, hl⟩ = L (R 0) (M ⟨0, hl⟩) := by
  have h := sebqEncryptWithIV_zero L hl Nat.zero_lt_one R M
  rw [eFold_succ, eFold_zero] at h; exact h

private lemma sebqEncryptWithIV_finOne_block1 {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l : ℕ} (hl : 2 ≤ l) (R : Fin 1 → Q) (M : Fin l → Q) :
    sebqEncryptWithIV L R M ⟨1, hl⟩ = L (L (R 0) (M ⟨0, by omega⟩)) (M ⟨1, hl⟩) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hl
  subst hm
  rw [sebqEncryptWithIV_def, eTransformText_apply, eTransform_succ]
  dsimp only
  change (eTransform L (Fin.tail M) (eVec L (M 0) R)).1 0 = _
  rw [eTransform_succ]
  simp only [Fin.cons_zero, eFold_succ, eFold_zero, eVec_finOne, Matrix.cons_val_zero]
  rfl

private noncomputable def sebqKeyShiftEquiv (k : ℕ) :
    SebqKey k ≃ (Fin k → ZMod 2) × {L : SebqKey k // L 0 0 = 0} where
  toFun L :=
    (L 0 0, ⟨L.isotopicMap (Equiv.refl _) (Equiv.refl _) (Equiv.addRight (-L 0 0)), by
      simp [LatinSquare.isotopicMap_apply]⟩)
  invFun p := p.2.1.isotopicMap (Equiv.refl _) (Equiv.refl _) (Equiv.addRight p.1)
  left_inv L := by
    have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
    ext x y i; simp [LatinSquare.isotopicMap_apply, h2]
  right_inv p := by
    have h2 : ∀ a b : ZMod 2, a + b + b = a := by decide
    ext x y i
    · simp [LatinSquare.isotopicMap_apply, p.2.2]
    · simp [LatinSquare.isotopicMap_apply, p.2.2, h2]

private lemma sebqKeygen_prob_origin_zero (k : ℕ) :
    (∑' L : SebqKey k, if L 0 0 = 0 then sebqKeygen k L else 0) = ((2 ^ k : ℕ) : ENNReal)⁻¹ := by
  classical
  have hcard_mul : Fintype.card (SebqKey k) =
      2 ^ k * Fintype.card {L : SebqKey k // L 0 0 = 0} := by
    rw [Fintype.card_congr (sebqKeyShiftEquiv k), Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  have hsum : (∑' L : SebqKey k, if L 0 0 = 0 then (1 : ENNReal) else 0) =
      (Fintype.card {L : SebqKey k // L 0 0 = 0} : ENNReal) := by
    rw [tsum_fintype, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]; simp
  calc (∑' L : SebqKey k, if L 0 0 = 0 then sebqKeygen k L else 0)
      = (Fintype.card (SebqKey k) : ENNReal)⁻¹ *
          ∑' L : SebqKey k, if L 0 0 = 0 then (1 : ENNReal) else 0 := by
        rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun L ↦ ?_
        split_ifs <;> simp [sebqKeygen_apply]
    _ = ((2 ^ k * Fintype.card {L : SebqKey k // L 0 0 = 0} : ℕ) : ENNReal)⁻¹ *
          (Fintype.card {L : SebqKey k // L 0 0 = 0} : ENNReal) := by
        rw [hsum, hcard_mul]
    _ = ((2 ^ k : ℕ) : ENNReal)⁻¹ := by
        have hc0 : Fintype.card {L : SebqKey k // L 0 0 = 0} ≠ 0 := by
          have : Nonempty {L : SebqKey k // L 0 0 = 0} :=
            ⟨⟨LatinSquare.add (Fin k → ZMod 2), by simp⟩⟩
          exact Fintype.card_ne_zero
        rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl (by positivity))
            (Or.inl (ENNReal.natCast_ne_top _)),
          mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hc0) (ENNReal.natCast_ne_top _),
          mul_one]

/-- Erratum 5 (`l ≥ 2`, general `k ≥ 1`): explicit `0`-query non-repeated IND-CPA adversary against
multi-block `sebqScheme k l 1`, testing `R* 0 = 0 ∧ C* 0 = 0 ∧ C* 1 ≠ 0` on
`(0^l, (0, e₀, 0, …, 0))`. -/
def sebqMultiBlockZeroQueryCpaAdv (k l : ℕ) (hk : 0 < k) (hl : 2 ≤ l) :
    IndCpaAdversary (SebqPlaintext k l) (SebqCiphertext k l 1) (fun _ ↦ l) where
  stage1 :=
    OracleProg.pure
      (⟨(fun _ ↦ 0, fun i ↦ if i.val = 1 then basis0 k (Nat.succ_le_of_lt hk) else 0), rfl⟩,
       fun cStar ↦ OracleProg.pure
        (decide (cStar.1 0 = 0 ∧ cStar.2 ⟨0, by omega⟩ = 0 ∧ cStar.2 ⟨1, hl⟩ ≠ 0)))

lemma sebqMultiBlockZeroQueryCpaAdv_def (k l : ℕ) (hk : 0 < k) (hl : 2 ≤ l) :
    sebqMultiBlockZeroQueryCpaAdv k l hk hl = ⟨OracleProg.pure
      (⟨(fun _ ↦ 0, fun i ↦ if i.val = 1 then basis0 k (Nat.succ_le_of_lt hk) else 0), rfl⟩,
       fun cStar ↦ OracleProg.pure
        (decide (cStar.1 0 = 0 ∧ cStar.2 ⟨0, by omega⟩ = 0 ∧ cStar.2 ⟨1, hl⟩ ≠ 0)))⟩ := rfl

/-- `sebqMultiBlockZeroQueryCpaAdv` issues `0` encryption queries. -/
theorem sebqMultiBlockZeroQueryCpaAdv_encQueryBound (k l : ℕ) (hk : 0 < k) (hl : 2 ≤ l) :
    (sebqMultiBlockZeroQueryCpaAdv k l hk hl).encQueryBound = 0 := by
  rw [IndCpaAdversary.encQueryBound_def, sebqMultiBlockZeroQueryCpaAdv_def]
  simp [OracleProg.queryCountWith_pure]

/-- `sebqMultiBlockZeroQueryCpaAdv` makes no queries at all, hence avoids every plaintext set. -/
theorem sebqMultiBlockZeroQueryCpaAdv_queriesAvoid (k l : ℕ) (hk : 0 < k) (hl : 2 ≤ l)
    (S : Set (SebqPlaintext k l)) :
    (sebqMultiBlockZeroQueryCpaAdv k l hk hl).stage1.QueriesAvoid S ∧
      (sebqMultiBlockZeroQueryCpaAdv k l hk hl).stage1.AllLeaves
        (fun x ↦ ∀ cStar, (x.2 cStar).QueriesAvoid S) := by
  simp [sebqMultiBlockZeroQueryCpaAdv_def]

/-- Erratum 5 (`l ≥ 2, k ≥ 1`): `sebqMultiBlockZeroQueryCpaAdv` achieves exact IND-CPA advantage
`((2 ^ (2 * k) : ℕ) : ℝ)⁻¹` against `sebqScheme k l 1` in `0` queries. -/
theorem sebqMultiBlockZeroQueryCpa_adv_eq (k l : ℕ) (hk : 0 < k) (hl : 2 ≤ l) :
    indCpaAdv (sebqScheme k l 1) (fun _ ↦ l) (sebqMultiBlockZeroQueryCpaAdv k l hk hl) =
      ((2 ^ (2 * k) : ℕ) : ℝ)⁻¹ := by
  let M₀ : SebqPlaintext k l := fun _ ↦ 0
  let M₁ : SebqPlaintext k l := fun i ↦ if i.val = 1 then basis0 k (Nat.succ_le_of_lt hk) else 0
  have hfalse : indCpaExp (sebqScheme k l 1) (fun _ ↦ l) false
      (sebqMultiBlockZeroQueryCpaAdv k l hk hl) true = 0 := by
    rw [indCpaExp_def, sebqScheme_keygen]
    refine pmf_bind_apply_eq_const (sebqKeygen k) _ true 0 fun L _ ↦ ?_
    simp only [sebqMultiBlockZeroQueryCpaAdv_def, OracleProg.run_pure, PMF.pure_bind,
      sebqScheme_enc, sebqEnc_def, PMF.bind_map, ↓reduceIte, Bool.false_eq_true]
    refine pmf_bind_apply_eq_const _ _ true 0 fun R _ ↦ ?_
    dsimp only [Function.comp_apply]
    have hbad : ¬(R 0 = 0 ∧ sebqEncryptWithIV L R M₀ ⟨0, by omega⟩ = 0 ∧
        sebqEncryptWithIV L R M₀ ⟨1, hl⟩ ≠ 0) := by
      rintro ⟨hR, h0, h1⟩
      rw [sebqEncryptWithIV_finOne_block0 L (by omega) R, hR] at h0
      rw [sebqEncryptWithIV_finOne_block1 L hl R] at h1
      apply h1; change L (L (R 0) 0) 0 = 0; rwa [hR, h0]
    rw [PMF.pure_apply, decide_eq_false hbad, ite_eq_right (by decide)]
  have htrue : indCpaExp (sebqScheme k l 1) (fun _ ↦ l) true
      (sebqMultiBlockZeroQueryCpaAdv k l hk hl) true = ((2 ^ (2 * k) : ℕ) : ENNReal)⁻¹ := by
    have hinner : ∀ L : SebqKey k,
        (∑' R : Fin 1 → (Fin k → ZMod 2),
          ((Fintype.card (Fin 1 → (Fin k → ZMod 2)) : ENNReal)⁻¹ *
            (PMF.pure (decide (R 0 = 0 ∧
              sebqEncryptWithIV L R M₁ ⟨0, by omega⟩ = 0 ∧
              sebqEncryptWithIV L R M₁ ⟨1, hl⟩ ≠ 0))) true)) =
        if L 0 0 = 0 then ((2 ^ k : ℕ) : ENNReal)⁻¹ else 0 := fun L ↦ by
      have hcardR : Fintype.card (Fin 1 → (Fin k → ZMod 2)) = 2 ^ k := by
        rw [Fintype.card_fun, Fintype.card_fin, pow_one, Fintype.card_fun, Fintype.card_fin,
          ZMod.card]
      have hbasis_ne : basis0 k (Nat.succ_le_of_lt hk) ≠ 0 := fun h ↦ by
        have h0 := congrFun h ⟨0, hk⟩; rw [basis0_self, Pi.zero_apply] at h0
        exact zmod2_zero_ne_one h0.symm
      rw [tsum_eq_single (0 : Fin 1 → (Fin k → ZMod 2))]
      · simp only [Pi.zero_apply, true_and, hcardR]
        have hb0 : sebqEncryptWithIV L (0 : Fin 1 → (Fin k → ZMod 2)) M₁ ⟨0, by omega⟩ = L 0 0 := by
          rw [sebqEncryptWithIV_finOne_block0 L (by omega)]; rfl
        have hb1 : sebqEncryptWithIV L (0 : Fin 1 → (Fin k → ZMod 2)) M₁ ⟨1, hl⟩ =
            L (L 0 0) (basis0 k (Nat.succ_le_of_lt hk)) := by
          rw [sebqEncryptWithIV_finOne_block1 L hl]; rfl
        rw [hb0, hb1]; by_cases hL0 : L 0 0 = 0
        · have hne : L 0 (basis0 k (Nat.succ_le_of_lt hk)) ≠ 0 :=
            fun h ↦ hbasis_ne ((L.row_injective 0) (h.trans hL0.symm))
          rw [ite_eq_left hL0, hL0, decide_eq_true ⟨rfl, hne⟩, PMF.pure_apply,
            ite_eq_left rfl, mul_one]
        · rw [ite_eq_right hL0, decide_eq_false (fun h ↦ hL0 h.1), PMF.pure_apply,
            ite_eq_right (by decide), mul_zero]
      · intro R hR
        have hR0 : R 0 ≠ 0 := fun h ↦
          hR (funext fun i ↦ by obtain rfl : i = 0 := Fin.eq_zero i; exact h)
        rw [PMF.pure_apply, decide_eq_false (fun h ↦ hR0 h.1),
          ite_eq_right (by decide), mul_zero]
    rw [indCpaExp_def, sebqScheme_keygen, PMF.bind_apply]
    trans ∑' L : SebqKey k, sebqKeygen k L *
        if L 0 0 = 0 then ((2 ^ k : ℕ) : ENNReal)⁻¹ else 0
    · refine tsum_congr fun L ↦ congrArg (sebqKeygen k L * ·) ?_
      simp only [sebqMultiBlockZeroQueryCpaAdv_def, OracleProg.run_pure, PMF.pure_bind,
        sebqScheme_enc, sebqEnc_def, PMF.bind_map, ↓reduceIte, PMF.bind_apply,
        Function.comp_apply, PMF.ofFintype_apply]
      exact hinner L
    · calc (∑' L : SebqKey k, sebqKeygen k L *
              if L 0 0 = 0 then ((2 ^ k : ℕ) : ENNReal)⁻¹ else 0)
          = (∑' L : SebqKey k, if L 0 0 = 0 then sebqKeygen k L else 0) *
              ((2 ^ k : ℕ) : ENNReal)⁻¹ := by
            rw [← ENNReal.tsum_mul_right]; refine tsum_congr fun L ↦ ?_
            split_ifs <;> simp
        _ = ((2 ^ k : ℕ) : ENNReal)⁻¹ * ((2 ^ k : ℕ) : ENNReal)⁻¹ := by
            rw [sebqKeygen_prob_origin_zero k]
        _ = ((2 ^ (2 * k) : ℕ) : ENNReal)⁻¹ := by
            rw [← ENNReal.mul_inv (Or.inl (by positivity))
              (Or.inl (ENNReal.natCast_ne_top _)), ← Nat.cast_mul, ← pow_add, two_mul]
  rw [indCpaAdv_def, htrue, hfalse, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- For every `k ≥ 1` and `l ≥ 2`, `sebqMultiBlockZeroQueryCpaAdv` breaks non-repeated IND-CPA on
`sebqScheme k l 1` with strictly positive `0`-query advantage. -/
theorem sebqMultiBlockZeroQueryCpa_adv_pos (k l : ℕ) (hk : 0 < k) (hl : 2 ≤ l) :
    0 < indCpaAdv (sebqScheme k l 1) (fun _ ↦ l) (sebqMultiBlockZeroQueryCpaAdv k l hk hl) := by
  rw [sebqMultiBlockZeroQueryCpa_adv_eq k l hk hl]; positivity

/-- Erratum 5 (`k = 1, l = 2, n = 1`): `0`-query adversary breaking non-repeated multi-block
`sebqScheme 1 2 1` with advantage `1`, using `C* 1 = R* 0 + M 0 + M 1`. -/
def sebqMultiBlockOneBitCpaAdv :
    IndCpaAdversary (SebqPlaintext 1 2) (SebqCiphertext 1 2 1) (fun _ ↦ 2) where
  stage1 :=
    OracleProg.pure (⟨(![0, 0], ![0, 1]), rfl⟩,
      fun cStar ↦ OracleProg.pure (decide (cStar.2 1 ≠ cStar.1 0)))

lemma sebqMultiBlockOneBitCpaAdv_def : sebqMultiBlockOneBitCpaAdv =
    ⟨OracleProg.pure (⟨(![0, 0], ![0, 1]), rfl⟩,
      fun cStar ↦ OracleProg.pure (decide (cStar.2 1 ≠ cStar.1 0)))⟩ := rfl

theorem sebqMultiBlockOneBitCpaAdv_encQueryBound :
    sebqMultiBlockOneBitCpaAdv.encQueryBound = 0 := by
  rw [IndCpaAdversary.encQueryBound_def, sebqMultiBlockOneBitCpaAdv_def]
  simp [OracleProg.queryCountWith_pure]

theorem sebqMultiBlockOneBitCpaAdv_queriesAvoid (S : Set (SebqPlaintext 1 2)) :
    sebqMultiBlockOneBitCpaAdv.stage1.QueriesAvoid S ∧
      sebqMultiBlockOneBitCpaAdv.stage1.AllLeaves
        (fun x ↦ ∀ cStar, (x.2 cStar).QueriesAvoid S) := by
  simp [sebqMultiBlockOneBitCpaAdv_def]

/-- Erratum 5 (`k = 1, l = 2, n = 1`): `sebqMultiBlockOneBitCpaAdv` achieves IND-CPA advantage `1`
in `0` queries. -/
theorem sebqMultiBlockOneBitCpa_adv_eq_one :
    indCpaAdv (sebqScheme 1 2 1) (fun _ ↦ 2) sebqMultiBlockOneBitCpaAdv = 1 := by
  have hexp : ∀ b : Bool,
      indCpaExp (sebqScheme 1 2 1) (fun _ ↦ 2) b sebqMultiBlockOneBitCpaAdv = PMF.pure b := by
    intro b; rw [indCpaExp_def, ← PMF.bind_const (sebqScheme 1 2 1).keygen (PMF.pure b)]
    congr 1; funext L; simp only [sebqMultiBlockOneBitCpaAdv_def, OracleProg.run_pure,
      PMF.pure_bind, sebqScheme_enc, sebqEnc_def, PMF.bind_map]
    rw [← PMF.bind_const _ (PMF.pure b)]; congr 1; funext R
    dsimp only [Function.comp_apply]; congr 1
    set M : SebqPlaintext 1 2 := if b then ![0, 1] else ![0, 0]
    have hC1 : sebqEncryptWithIV L R M 1 = R 0 + M 0 + M 1 := by
      rw [show (1 : Fin 2) = ⟨1, le_refl 2⟩ from rfl,
        sebqEncryptWithIV_finOne_block1 L (le_refl 2) R M, sebqKey_one_apply, sebqKey_one_apply]
      ext i; fin_cases i; simp only [Pi.add_apply]
      have h2 : ∀ u v w c : ZMod 2, (u + v + c) + w + c = u + v + w := by decide
      exact h2 _ _ _ _
    simp only [hC1]; cases b
    · simp only [↓reduceIte, Bool.false_eq_true, M, Matrix.cons_val_zero, Matrix.cons_val_one,
        add_zero, decide_eq_false_iff_not, not_not]
    · simp only [↓reduceIte, M, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
        decide_eq_true_eq]
      exact fin_one_zmod2_add_one_ne_self (R 0)
  rw [indCpaAdv_def, hexp true, hexp false]; simp [PMF.pure_apply]

/-- Erratum 5 (`k = 1, l = 1, n = 2`): `0`-query adversary breaking non-repeated multi-IV
`sebqScheme 1 1 2` with advantage `1`, using key cancellation
`eFold L ![r₀, r₁] m = r₀ + r₁ + m`. -/
def sebqMultiIvZeroQueryCpaAdv :
    IndCpaAdversary (SebqPlaintext 1 1) (SebqCiphertext 1 1 2) (fun _ ↦ 1) where
  stage1 :=
    OracleProg.pure (⟨(![0], ![1]), rfl⟩,
      fun cStar ↦ OracleProg.pure (decide (cStar.2 0 = cStar.1 0 + cStar.1 1 + 1)))

lemma sebqMultiIvZeroQueryCpaAdv_def : sebqMultiIvZeroQueryCpaAdv =
    ⟨OracleProg.pure (⟨(![0], ![1]), rfl⟩,
      fun cStar ↦ OracleProg.pure (decide (cStar.2 0 = cStar.1 0 + cStar.1 1 + 1)))⟩ := rfl

theorem sebqMultiIvZeroQueryCpaAdv_encQueryBound :
    sebqMultiIvZeroQueryCpaAdv.encQueryBound = 0 := by
  rw [IndCpaAdversary.encQueryBound_def, sebqMultiIvZeroQueryCpaAdv_def]
  simp [OracleProg.queryCountWith_pure]

theorem sebqMultiIvZeroQueryCpaAdv_queriesAvoid (S : Set (SebqPlaintext 1 1)) :
    sebqMultiIvZeroQueryCpaAdv.stage1.QueriesAvoid S ∧
      sebqMultiIvZeroQueryCpaAdv.stage1.AllLeaves
        (fun x ↦ ∀ cStar, (x.2 cStar).QueriesAvoid S) := by
  simp [sebqMultiIvZeroQueryCpaAdv_def]

/-- Erratum 5 (`k = 1, l = 1, n = 2`): `sebqMultiIvZeroQueryCpaAdv` achieves IND-CPA advantage `1`
against `sebqScheme 1 1 2` in `0` queries. -/
theorem sebqMultiIvZeroQueryCpa_adv_eq_one :
    indCpaAdv (sebqScheme 1 1 2) (fun _ ↦ 1) sebqMultiIvZeroQueryCpaAdv = 1 := by
  have hexp : ∀ b : Bool,
      indCpaExp (sebqScheme 1 1 2) (fun _ ↦ 1) b sebqMultiIvZeroQueryCpaAdv = PMF.pure b := by
    intro b; rw [indCpaExp_def, ← PMF.bind_const (sebqScheme 1 1 2).keygen (PMF.pure b)]
    congr 1; funext L; simp only [sebqMultiIvZeroQueryCpaAdv_def, OracleProg.run_pure,
      PMF.pure_bind, sebqScheme_enc, sebqEnc_def, PMF.bind_map]
    rw [← PMF.bind_const _ (PMF.pure b)]; congr 1; funext R
    dsimp only [Function.comp_apply]; congr 1
    simp only [sebqEncryptWithIV_finOne_finTwo_keyOne L R]
    cases b
    · simp only [↓reduceIte, Bool.false_eq_true, Matrix.cons_val_zero, add_zero,
        decide_eq_false_iff_not]
      exact (fin_one_zmod2_add_one_ne_self (R 0 + R 1)).symm
    · simp only [↓reduceIte, Matrix.cons_val_zero, decide_eq_true_eq]
  rw [indCpaAdv_def, hexp true, hexp false]; simp [PMF.pure_apply]

end NonRepeatedMessageSecurity

/-! ### Section 3: SEBQ IND-CCA2 Insecurity (`prop:indcca`) -/

section IndCcaInsecurity

/-- Stage-2 decryption-query loop of `sebqIndCcaAdv`, querying `(R, C)` for each `C` in `cs`. -/
noncomputable def sebqIndCcaStage2 (k n : ℕ)
    (R : Fin n → (Fin k → ZMod 2)) (M₀ : SebqPlaintext k 1) :
    List (Fin 1 → (Fin k → ZMod 2)) → Bool →
      OracleProg (SebqPlaintext k 1 ⊕ SebqCiphertext k 1 n)
        (SebqCiphertext k 1 n ⊕ Option (SebqPlaintext k 1)) Bool
  | [], found => OracleProg.pure found
  | C :: rest, found =>
    OracleProg.query (Sum.inr (R, C)) fun resp ↦
      match resp with
      | .inl _ => sebqIndCcaStage2 k n R M₀ rest found
      | .inr none => sebqIndCcaStage2 k n R M₀ rest found
      | .inr (some M) => sebqIndCcaStage2 k n R M₀ rest (found || decide (M = M₀))

@[simp] lemma sebqIndCcaStage2_nil (k n : ℕ) (R : Fin n → (Fin k → ZMod 2))
    (M₀ : SebqPlaintext k 1) (found : Bool) :
    sebqIndCcaStage2 k n R M₀ [] found = OracleProg.pure found := rfl

@[simp] lemma sebqIndCcaStage2_cons (k n : ℕ) (R : Fin n → (Fin k → ZMod 2))
    (M₀ : SebqPlaintext k 1) (C : Fin 1 → (Fin k → ZMod 2))
    (rest : List (Fin 1 → (Fin k → ZMod 2))) (found : Bool) :
    sebqIndCcaStage2 k n R M₀ (C :: rest) found =
      OracleProg.query (Sum.inr (R, C)) fun resp ↦
        match resp with
        | .inl _ => sebqIndCcaStage2 k n R M₀ rest found
        | .inr none => sebqIndCcaStage2 k n R M₀ rest found
        | .inr (some M) => sebqIndCcaStage2 k n R M₀ rest (found || decide (M = M₀)) := rfl

lemma sebqIndCcaStage2_encQueries (k n : ℕ) (R : Fin n → (Fin k → ZMod 2))
    (M₀ : SebqPlaintext k 1) : ∀ (cs : List (Fin 1 → (Fin k → ZMod 2))) (found : Bool),
      (sebqIndCcaStage2 k n R M₀ cs found).encQueries = 0
  | [], _ => rfl
  | _ :: rest, found => by
    simp only [sebqIndCcaStage2_cons, OracleProg.encQueries_inr]
    rw [show (fun resp : SebqCiphertext k 1 n ⊕ Option (SebqPlaintext k 1) ↦
        OracleProg.encQueries (match resp with
          | .inl _ => sebqIndCcaStage2 k n R M₀ rest found
          | .inr none => sebqIndCcaStage2 k n R M₀ rest found
          | .inr (some M) => sebqIndCcaStage2 k n R M₀ rest (found || decide (M = M₀)))) =
        fun _ ↦ 0 from funext fun resp ↦ by
      rcases resp with _ | _ | M <;> exact sebqIndCcaStage2_encQueries k n R M₀ rest _, ciSup_const]

lemma sebqIndCcaStage2_decQueries (k n : ℕ) (R : Fin n → (Fin k → ZMod 2))
    (M₀ : SebqPlaintext k 1) : ∀ (cs : List (Fin 1 → (Fin k → ZMod 2))) (found : Bool),
      (sebqIndCcaStage2 k n R M₀ cs found).decQueries = cs.length
  | [], _ => rfl
  | _ :: rest, found => by
    simp only [sebqIndCcaStage2_cons, OracleProg.decQueries_inr, List.length_cons]
    rw [show (fun resp : SebqCiphertext k 1 n ⊕ Option (SebqPlaintext k 1) ↦
        OracleProg.decQueries (match resp with
          | .inl _ => sebqIndCcaStage2 k n R M₀ rest found
          | .inr none => sebqIndCcaStage2 k n R M₀ rest found
          | .inr (some M) => sebqIndCcaStage2 k n R M₀ rest (found || decide (M = M₀)))) =
        fun _ ↦ rest.length from funext fun resp ↦ by
      rcases resp with _ | _ | M <;> exact sebqIndCcaStage2_decQueries k n R M₀ rest _,
      ciSup_const, add_comm]

/-- Explicit `0`-encryption-query, `(2^k - 1)`-decryption-query IND-CCA adversary against
single-block SEBQ (`l = 1`), querying `(R*, C)` for all `C ≠ C*`. -/
noncomputable def sebqIndCcaAdv (k n : ℕ) (hk : 0 < k) :
    IndCcaAdversary (SebqPlaintext k 1) (SebqCiphertext k 1 n) (fun _ ↦ 1) where
  stage1 :=
    OracleProg.pure (⟨((fun _ ↦ 0), (fun _ ↦ basis0 k (Nat.succ_le_of_lt hk))), rfl⟩,
      fun cStar ↦ sebqIndCcaStage2 k n cStar.1 (fun _ ↦ 0)
        (Finset.univ.erase cStar.2).toList false)

lemma sebqIndCcaAdv_def (k n : ℕ) (hk : 0 < k) : sebqIndCcaAdv k n hk =
    ⟨OracleProg.pure (⟨((fun _ ↦ 0), (fun _ ↦ basis0 k (Nat.succ_le_of_lt hk))), rfl⟩,
      fun cStar ↦ sebqIndCcaStage2 k n cStar.1 (fun _ ↦ 0)
        (Finset.univ.erase cStar.2).toList false)⟩ := rfl

/-- `sebqIndCcaAdv k n hk` makes `0` extra encryption queries. -/
theorem sebqIndCcaAdv_encQueryBound (k n : ℕ) (hk : 0 < k) :
    (sebqIndCcaAdv k n hk).encQueryBound = 0 := by
  rw [IndCcaAdversary.encQueryBound_def, sebqIndCcaAdv_def, OracleProg.encQueriesWith_pure,
    show (fun cStar : SebqCiphertext k 1 n ↦ (sebqIndCcaStage2 k n cStar.1 (fun _ ↦ 0)
      (Finset.univ.erase cStar.2).toList false).encQueries) = fun _ ↦ 0 from
      funext fun cStar ↦ sebqIndCcaStage2_encQueries k n cStar.1 _ _ false, ciSup_const]

/-- `sebqIndCcaAdv k n hk` makes `2^k - 1` decryption queries in total. -/
theorem sebqIndCcaAdv_decQueryBound (k n : ℕ) (hk : 0 < k) :
    (sebqIndCcaAdv k n hk).decQueryBound = 2 ^ k - 1 := by
  rw [IndCcaAdversary.decQueryBound_def, sebqIndCcaAdv_def, OracleProg.decQueriesWith_pure]
  have hcard : Fintype.card (Fin 1 → (Fin k → ZMod 2)) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card, pow_one]
  rw [show (fun cStar : SebqCiphertext k 1 n ↦ (sebqIndCcaStage2 k n cStar.1 (fun _ ↦ 0)
      (Finset.univ.erase cStar.2).toList false).decQueries) = fun _ ↦ 2 ^ k - 1 from
      funext fun cStar ↦ by rw [sebqIndCcaStage2_decQueries, Finset.length_toList,
        Finset.card_erase_of_mem (Finset.mem_univ cStar.2), Finset.card_univ, hcard], ciSup_const]

theorem sebqIndCcaAdv_decQueryBound_le (k n : ℕ) (hk : 0 < k) :
    (sebqIndCcaAdv k n hk).decQueryBound ≤ 2 ^ k - 1 := (sebqIndCcaAdv_decQueryBound k n hk).le

theorem sebqIndCcaAdv_decQueryBound_one (n : ℕ) :
    (sebqIndCcaAdv 1 n Nat.zero_lt_one).decQueryBound = 1 := by
  rw [sebqIndCcaAdv_decQueryBound]; norm_num

private lemma sebq_stage2_runWithState (k n : ℕ) (L : SebqKey k) (R : Fin n → (Fin k → ZMod 2))
    (M₀ : SebqPlaintext k 1) :
    ∀ (cs : List (Fin 1 → (Fin k → ZMod 2))) (encOutputs : Finset (SebqCiphertext k 1 n))
      (found : Bool), (∀ C ∈ cs, (R, C) ∉ encOutputs) →
      ((sebqIndCcaStage2 k n R M₀ cs found).runWithState
        (ccaOracle (sebqScheme k 1 n) L) encOutputs).map Prod.fst =
        PMF.pure (found || decide (∃ C ∈ cs, sebqDecryptWithIV L R C = M₀))
  | [], _, found, _ => by simp [PMF.pure_map]
  | C :: rest, encOutputs, found, hfresh => by
    classical
    rw [sebqIndCcaStage2_cons, OracleProg.runWithState_query, ccaOracle_inr,
      ite_eq_right (hfresh C List.mem_cons_self), PMF.pure_bind, sebqScheme_dec, sebqDec_apply]
    dsimp only
    rw [sebq_stage2_runWithState k n L R M₀ rest encOutputs _
      (fun C' hC' ↦ hfresh C' (List.mem_cons_of_mem C hC'))]
    congr 1; simp [Bool.or_assoc]

private lemma sebqIndCca_exp_eq (k n : ℕ) (hk : 0 < k) (hn : 0 < n) (b : Bool) :
    indCcaExp (sebqScheme k 1 n) (fun _ ↦ 1) b (sebqIndCcaAdv k n hk) = PMF.pure b := by
  rw [indCcaExp_def]; dsimp only
  rw [← PMF.bind_const (sebqScheme k 1 n).keygen (PMF.pure b)]; congr 1; funext L
  let M₀ : SebqPlaintext k 1 := fun _ ↦ 0
  let M₁ : SebqPlaintext k 1 := fun _ ↦ basis0 k (Nat.succ_le_of_lt hk)
  simp only [sebqIndCcaAdv_def, OracleProg.runWithState_pure, PMF.pure_bind, sebqScheme_enc,
    sebqEnc_def, PMF.bind_map]
  rw [← PMF.bind_const _ (PMF.pure b)]; congr 1; funext R; dsimp only [Function.comp_apply]
  set CStar : Fin 1 → (Fin k → ZMod 2) := sebqEncryptWithIV L R (if b then M₁ else M₀)
  have hst2 := sebq_stage2_runWithState k n L R (fun _ ↦ 0)
    (Finset.univ.erase CStar).toList (insert (R, CStar) ∅) false fun C hC hmem ↦ by
      rw [Finset.mem_toList, Finset.mem_erase] at hC
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
      exact hC.1 (Prod.ext_iff.mp hmem).2
  rw [finset_insert_decEq_congr _ (Classical.typeDecidableEq _)] at hst2; rw [hst2]; congr 1
  cases b
  · simp only [Bool.false_or, decide_eq_false_iff_not, not_exists, not_and]
    intro C hC hdec; rw [Finset.mem_toList, Finset.mem_erase] at hC; apply hC.1
    calc C = sebqEncryptWithIV L R (sebqDecryptWithIV L R C) :=
            (sebqEncryptWithIV_sebqDecryptWithIV L hn R C).symm
      _ = CStar := congrArg (sebqEncryptWithIV L R) hdec
  · simp only [Bool.false_or, decide_eq_true_eq]
    refine ⟨sebqEncryptWithIV L R M₀, ?_, sebqDecryptWithIV_sebqEncryptWithIV L hn R M₀⟩
    rw [Finset.mem_toList, Finset.mem_erase]
    exact ⟨(sebqEncryptWithIV_bijective L hn R).injective.ne
      (sebq_two_plaintexts_ne hk Nat.zero_lt_one), Finset.mem_univ _⟩

/-- Proposition `prop:indcca` (`l = 1`): single-block SEBQ is not IND-CCA2 secure. -/
theorem sebqIndCca_adv_eq_one (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    indCcaAdv (sebqScheme k 1 n) (fun _ ↦ 1) (sebqIndCcaAdv k n hk) = 1 := by
  rw [indCcaAdv_def, sebqIndCca_exp_eq k n hk hn true, sebqIndCca_exp_eq k n hk hn false]
  simp [PMF.pure_apply]

/-! #### General Multi-Block IND-CCA2 Attack (`sebqScheme k l n`, `k ≥ 1, l ≥ 1, n ≥ 1`) -/

private lemma eTransform_eq_on_init {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q) :
    ∀ {m : ℕ} (M₁ M₂ : Fin (m + 1) → Q) {n : ℕ} (R : Fin n → Q),
      (∀ i ≠ Fin.last m, M₁ i = M₂ i) →
      ∀ i ≠ Fin.last m, (eTransform L M₁ R).1 i = (eTransform L M₂ R).1 i
  | 0, _, _, _, _, _, i, hi => absurd (Fin.eq_zero i ▸ rfl : i = Fin.last 0) hi
  | m + 1, M₁, M₂, _, R, hM, i, hi => by
    have h0 : M₁ 0 = M₂ 0 := hM 0 (by simp [Fin.ext_iff])
    induction i using Fin.induction with
    | zero => rw [eTransform_succ, eTransform_succ]; exact congrArg (eFold L R) h0
    | succ j _ =>
      rw [eTransform_succ, eTransform_succ]; dsimp only
      simp only [Fin.cons_succ]
      have hj : j ≠ Fin.last m := fun h ↦ hi (by rw [h]; rfl)
      rw [h0]
      exact eTransform_eq_on_init L (Fin.tail M₁) (Fin.tail M₂) (eVec L (M₂ 0) R)
        (fun k hk ↦ hM k.succ (fun h ↦ hk (Fin.succ_inj.mp h))) j hj

private lemma sebqEncryptWithIV_eq_on_init {Q : Type*} [AddCommGroup Q] (L : LatinSquare Q)
    {l n : ℕ} (hl : 0 < l) (M₁ M₂ : Fin l → Q) (R : Fin n → Q)
    (hM : ∀ i : Fin l, i ≠ ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ → M₁ i = M₂ i) :
    ∀ i : Fin l, i ≠ ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ →
      sebqEncryptWithIV L R M₁ i = sebqEncryptWithIV L R M₂ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  exact eTransform_eq_on_init L M₁ M₂ R (fun i hi ↦ hM i hi)

/-- Stage-2 decryption-query loop of `sebqMultiBlockIndCcaAdv`, varying only the final block
`⟨l - 1, _⟩` of `CBase` across `cs` while preserving earlier ciphertext blocks. -/
noncomputable def sebqMultiBlockIndCcaStage2 (k l n : ℕ) (hl : 0 < l)
    (R : Fin n → (Fin k → ZMod 2)) (CBase : SebqPlaintext k l) (M₀ : SebqPlaintext k l) :
    List (Fin k → ZMod 2) → Bool →
      OracleProg (SebqPlaintext k l ⊕ SebqCiphertext k l n)
        (SebqCiphertext k l n ⊕ Option (SebqPlaintext k l)) Bool
  | [], found => OracleProg.pure found
  | c :: rest, found =>
    let C' := Function.update CBase ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ c
    OracleProg.query (Sum.inr (R, C')) fun resp ↦
      match resp with
      | .inl _ => sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest found
      | .inr none => sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest found
      | .inr (some M) =>
        sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest (found || decide (M = M₀))

@[simp] lemma sebqMultiBlockIndCcaStage2_nil (k l n : ℕ) (hl : 0 < l)
    (R : Fin n → (Fin k → ZMod 2)) (CBase M₀ : SebqPlaintext k l) (found : Bool) :
    sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ [] found = OracleProg.pure found := rfl

@[simp] lemma sebqMultiBlockIndCcaStage2_cons (k l n : ℕ) (hl : 0 < l)
    (R : Fin n → (Fin k → ZMod 2)) (CBase M₀ : SebqPlaintext k l)
    (c : Fin k → ZMod 2) (rest : List (Fin k → ZMod 2)) (found : Bool) :
    sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ (c :: rest) found =
      OracleProg.query
        (Sum.inr (R, Function.update CBase ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ c))
        fun resp ↦ match resp with
          | .inl _ => sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest found
          | .inr none => sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest found
          | .inr (some M) =>
            sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest (found || decide (M = M₀)) := rfl

private lemma sebqMultiBlockIndCcaStage2_encQueries (k l n : ℕ) (hl : 0 < l)
    (R : Fin n → (Fin k → ZMod 2)) (CBase M₀ : SebqPlaintext k l) :
    ∀ (cs : List (Fin k → ZMod 2)) (found : Bool),
      (sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ cs found).encQueries = 0
  | [], _ => rfl
  | _ :: rest, found => by
    simp only [sebqMultiBlockIndCcaStage2_cons, OracleProg.encQueries_inr]
    rw [show (fun resp : SebqCiphertext k l n ⊕ Option (SebqPlaintext k l) ↦
        OracleProg.encQueries (match resp with
          | .inl _ => sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest found
          | .inr none => sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest found
          | .inr (some M) =>
            sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest (found || decide (M = M₀)))) =
        fun _ ↦ 0 from funext fun resp ↦ by
      rcases resp with _ | _ | M <;>
        exact sebqMultiBlockIndCcaStage2_encQueries k l n hl R CBase M₀ rest _, ciSup_const]

private lemma sebqMultiBlockIndCcaStage2_decQueries (k l n : ℕ) (hl : 0 < l)
    (R : Fin n → (Fin k → ZMod 2)) (CBase M₀ : SebqPlaintext k l) :
    ∀ (cs : List (Fin k → ZMod 2)) (found : Bool),
      (sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ cs found).decQueries = cs.length
  | [], _ => rfl
  | _ :: rest, found => by
    simp only [sebqMultiBlockIndCcaStage2_cons, OracleProg.decQueries_inr, List.length_cons]
    rw [show (fun resp : SebqCiphertext k l n ⊕ Option (SebqPlaintext k l) ↦
        OracleProg.decQueries (match resp with
          | .inl _ => sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest found
          | .inr none => sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest found
          | .inr (some M) =>
            sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ rest (found || decide (M = M₀)))) =
        fun _ ↦ rest.length from funext fun resp ↦ by
      rcases resp with _ | _ | M <;>
        exact sebqMultiBlockIndCcaStage2_decQueries k l n hl R CBase M₀ rest _,
      ciSup_const, add_comm]

/-- General `0`-encryption-query, `(2^k - 1)`-decryption-query IND-CCA2 adversary against
`sebqScheme k l n` for ALL `k ≥ 1, l ≥ 1, n ≥ 1`: differs between `M₀` and `M₁` only at the last
block and queries all `(R*, Function.update C* last c)` with `c ≠ C* last`. -/
noncomputable def sebqMultiBlockIndCcaAdv (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) :
    IndCcaAdversary (SebqPlaintext k l) (SebqCiphertext k l n) (fun _ ↦ l) where
  stage1 :=
    let idx : Fin l := ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩
    let M₀ : SebqPlaintext k l := fun _ ↦ 0
    let M₁ : SebqPlaintext k l := fun i ↦ if i = idx then basis0 k (Nat.succ_le_of_lt hk) else 0
    OracleProg.pure (⟨(M₀, M₁), rfl⟩, fun cStar ↦
      sebqMultiBlockIndCcaStage2 k l n hl cStar.1 cStar.2 M₀
        (Finset.univ.erase (cStar.2 idx)).toList false)

lemma sebqMultiBlockIndCcaAdv_def (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) :
    sebqMultiBlockIndCcaAdv k l n hk hl =
      ⟨let idx : Fin l := ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩
       let M₀ : SebqPlaintext k l := fun _ ↦ 0
       let M₁ : SebqPlaintext k l := fun i ↦ if i = idx then basis0 k (Nat.succ_le_of_lt hk) else 0
       OracleProg.pure (⟨(M₀, M₁), rfl⟩, fun cStar ↦
        sebqMultiBlockIndCcaStage2 k l n hl cStar.1 cStar.2 M₀
          (Finset.univ.erase (cStar.2 idx)).toList false)⟩ := rfl

theorem sebqMultiBlockIndCcaAdv_encQueryBound (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (sebqMultiBlockIndCcaAdv k l n hk hl).encQueryBound = 0 := by
  rw [IndCcaAdversary.encQueryBound_def, sebqMultiBlockIndCcaAdv_def,
    OracleProg.encQueriesWith_pure]
  exact (show (fun cStar : SebqCiphertext k l n ↦
      (sebqMultiBlockIndCcaStage2 k l n hl cStar.1 cStar.2 (fun _ ↦ 0)
        (Finset.univ.erase (cStar.2 ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩)).toList
        false).encQueries) = fun _ ↦ 0 from funext fun cStar ↦
      sebqMultiBlockIndCcaStage2_encQueries k l n hl cStar.1 cStar.2 _ _ false) ▸ ciSup_const

theorem sebqMultiBlockIndCcaAdv_decQueryBound (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) :
    (sebqMultiBlockIndCcaAdv k l n hk hl).decQueryBound = 2 ^ k - 1 := by
  rw [IndCcaAdversary.decQueryBound_def, sebqMultiBlockIndCcaAdv_def,
    OracleProg.decQueriesWith_pure]
  have hcard : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rw [show (fun cStar : SebqCiphertext k l n ↦
      (sebqMultiBlockIndCcaStage2 k l n hl cStar.1 cStar.2 (fun _ ↦ 0)
        (Finset.univ.erase (cStar.2 ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩)).toList
        false).decQueries) = fun _ ↦ 2 ^ k - 1 from funext fun cStar ↦ by
      rw [sebqMultiBlockIndCcaStage2_decQueries, Finset.length_toList,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard], ciSup_const]

private lemma sebqMultiBlockStage2_runWithState (k l n : ℕ) (hl : 0 < l) (L : SebqKey k)
    (R : Fin n → (Fin k → ZMod 2)) (CBase M₀ : SebqPlaintext k l) :
    ∀ (cs : List (Fin k → ZMod 2)) (encOutputs : Finset (SebqCiphertext k l n)) (found : Bool),
      (∀ c ∈ cs, (R, Function.update CBase ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ c) ∉
        encOutputs) →
      ((sebqMultiBlockIndCcaStage2 k l n hl R CBase M₀ cs found).runWithState
        (ccaOracle (sebqScheme k l n) L) encOutputs).map Prod.fst =
        PMF.pure (found || decide (∃ c ∈ cs,
          sebqDecryptWithIV L R (Function.update CBase ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ c) =
            M₀))
  | [], _, found, _ => by simp [PMF.pure_map]
  | c :: rest, encOutputs, found, hfresh => by
    classical
    rw [sebqMultiBlockIndCcaStage2_cons, OracleProg.runWithState_query, ccaOracle_inr,
      ite_eq_right (hfresh c List.mem_cons_self), PMF.pure_bind, sebqScheme_dec, sebqDec_apply]
    dsimp only
    rw [sebqMultiBlockStage2_runWithState k l n hl L R CBase M₀ rest encOutputs _
      (fun c' hc' ↦ hfresh c' (List.mem_cons_of_mem c hc'))]
    congr 1; simp [Bool.or_assoc]

private lemma sebqMultiBlockIndCca_exp_eq (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) (hn : 0 < n)
    (b : Bool) :
    indCcaExp (sebqScheme k l n) (fun _ ↦ l) b (sebqMultiBlockIndCcaAdv k l n hk hl) =
      PMF.pure b := by
  let idx : Fin l := ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩
  let M₀ : SebqPlaintext k l := fun _ ↦ 0
  let M₁ : SebqPlaintext k l :=
    fun i ↦ if i = idx then basis0 k (Nat.succ_le_of_lt hk) else 0
  rw [indCcaExp_def]; dsimp only
  rw [← PMF.bind_const (sebqScheme k l n).keygen (PMF.pure b)]; congr 1; funext L
  simp only [sebqMultiBlockIndCcaAdv_def, OracleProg.runWithState_pure, PMF.pure_bind,
    sebqScheme_enc, sebqEnc_def, PMF.bind_map]
  rw [← PMF.bind_const _ (PMF.pure b)]; congr 1; funext R; dsimp only [Function.comp_apply]
  set CStar : SebqPlaintext k l := sebqEncryptWithIV L R (if b then M₁ else M₀)
  have hst2 := sebqMultiBlockStage2_runWithState k l n hl L R CStar M₀
    (Finset.univ.erase (CStar idx)).toList (insert (R, CStar) ∅) false fun c hc hmem ↦ by
      rw [Finset.mem_toList, Finset.mem_erase] at hc
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hmem
      have hupd := congrFun (Prod.ext_iff.mp hmem).2 idx
      change Function.update CStar idx c idx = CStar idx at hupd
      rw [Function.update_self] at hupd; exact hc.1 hupd
  rw [finset_insert_decEq_congr _ (Classical.typeDecidableEq _)] at hst2; rw [hst2]; congr 1
  cases b
  · simp only [Bool.false_or, decide_eq_false_iff_not, not_exists, not_and]
    intro c hc hdec; rw [Finset.mem_toList, Finset.mem_erase] at hc; apply hc.1
    have heq : Function.update CStar idx c = CStar :=
      calc Function.update CStar idx c
          = sebqEncryptWithIV L R (sebqDecryptWithIV L R (Function.update CStar idx c)) :=
              (sebqEncryptWithIV_sebqDecryptWithIV L hn R _).symm
        _ = CStar := congrArg (sebqEncryptWithIV L R) hdec
    simpa [Function.update_self] using congrFun heq idx
  · simp only [Bool.false_or, decide_eq_true_eq]
    let C₀ : SebqPlaintext k l := sebqEncryptWithIV L R M₀
    have hinit : ∀ i ≠ idx, C₀ i = CStar i :=
      sebqEncryptWithIV_eq_on_init L hl M₀ M₁ R fun i hi ↦ by
        change 0 = if i = idx then basis0 k (Nat.succ_le_of_lt hk) else 0
        rw [ite_eq_right hi]
    have hupd_eq : Function.update CStar idx (C₀ idx) = C₀ := by
      funext i; by_cases hi : i = idx
      · subst hi; simp
      · rw [Function.update_of_ne hi]; exact (hinit i hi).symm
    have hC₀_ne : C₀ ≠ CStar := (sebqEncryptWithIV_bijective L hn R).injective.ne (fun h ↦ by
      have hidx := congrFun h idx
      have h0 := congrFun (by simpa [M₀, M₁] using hidx : (0 : Fin k → ZMod 2) =
        basis0 k (Nat.succ_le_of_lt hk)) ⟨0, hk⟩
      rw [Pi.zero_apply, basis0_self] at h0; exact zmod2_zero_ne_one h0)
    have hc_ne : C₀ idx ≠ CStar idx := fun h ↦ hC₀_ne (by
      funext i; by_cases hi : i = idx
      · subst hi; exact h
      · exact hinit i hi)
    refine ⟨C₀ idx, ?_, ?_⟩
    · rw [Finset.mem_toList, Finset.mem_erase]; exact ⟨hc_ne, Finset.mem_univ _⟩
    · rw [hupd_eq]; exact sebqDecryptWithIV_sebqEncryptWithIV L hn R M₀

/-- Proposition `prop:indcca` (general parameters): for EVERY `k ≥ 1, l ≥ 1, n ≥ 1`,
`sebqMultiBlockIndCcaAdv` breaks `sebqScheme k l n` with IND-CCA advantage `1` using `0`
encryption queries and `2^k - 1` decryption queries. -/
theorem sebqMultiBlockIndCca_adv_eq_one (k l n : ℕ) (hk : 0 < k) (hl : 0 < l) (hn : 0 < n) :
    indCcaAdv (sebqScheme k l n) (fun _ ↦ l) (sebqMultiBlockIndCcaAdv k l n hk hl) = 1 := by
  rw [indCcaAdv_def, sebqMultiBlockIndCca_exp_eq k l n hk hl hn true,
    sebqMultiBlockIndCca_exp_eq k l n hk hl hn false]; simp [PMF.pure_apply]

end IndCcaInsecurity

end

end Papers.arxiv_2408_04490

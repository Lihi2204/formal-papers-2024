module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Hao Chen, Chun-I Fan, Yi-Fan Tseng,
   "CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage", arXiv:2410.08120,
   https://arxiv.org/abs/2410.08120. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_08120/README.md.
-/

public import Papers.arxiv_2410_08120.Scheme
public import Mathlib.Analysis.SpecialFunctions.Exp
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Case-2 Refutation of IND-1PRE-CCA and IND-2PRE-CCA Security (Sections 4.1 and 4.2)

Formalization and unconditional refutation of the two chosen-ciphertext security theorems claimed
in Sections 4.1 and 4.2 of Chen, Fan, and Tseng,
*CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage* (`arXiv:2410.08120`,
`main.tex:530-724`):

1. **Refutation of Theorem 4.2 (`main.tex:660-669`, IND-1PRE-CCA)**:
   In `Enc₁` and `Dec₁` (`main.tex:380-430`), the verification equation `(Eq. 4)` checks only
   `(k, c₁', c₃', c₄')` and does not authenticate `(c₅', c₆')`, while `(Eq. 6)` checks
   `H₁(K, c₅') = c₆'`. Given a challenge ciphertext `C'* = (k*, c₁'*, c₂'*, c₃'*, c₄'*, c₅'*, c₆'*)`
   for messages `(m₀, m₁)` with `m₀ ≠ m₁`:
   * if `c₁'* = c₅'*`, then `c₃'* ⊕ c₆'* = m_δ` directly (`0` decryption queries);
   * if `c₁'* ≠ c₅'*`, submitting the distinct ciphertext
     `C̃' = (k*, c₁'*, c₂'*, c₃'*, c₄'*, c₁'*, c₃'* ⊕ m₀) ≠ C'*` to `O_1d(pk*, C̃')`
     passes `(Eq. 4)` and satisfies `(Eq. 6)` iff `m_δ = m₀` (`1` decryption query).

   This yields an explicit valid IND-1PRE-CCA adversary `ind1PreCcaAttack` achieving exact
   advantage `1 / 2` (100% distinguishing accuracy) for **every** prime-order symmetric bilinear
   group, every generator tuple, every pair of hash functions `(H, H₁)` (even injective ones), and
   every XOR message space with `|M| ≥ 2`. Moreover, running the paper's Section 4.2 reduction `B₁`
   (`main.tex:671-724`) on `ind1PreCcaAttack` hits `α₁ h' + α₂ k* + α₃ = 0` with probability `1`
   whenever `c₁'* ≠ c₅'*`, yielding exact 3-wDBDHI advantage `0` unconditionally (strictly below
   the claimed lower bound `1 / (2e) - 1 / p` for all primes `p ≥ 7`).

2. **Refutation of Theorem 4.1 (`main.tex:530-546`, IND-2PRE-CCA)**:
   Two independent valid IND-2PRE-CCA attacks break the proposed scheme unconditionally:
   * **Zero-corruption attack (`ind2PreCcaAttackHonest`, `qSk = 0`, `qRk = 0`, `qRe = 1`,
     `qDec1 ≤ 1`)**: re-encrypt `C*` to an honest user `pk_j` via `O_re` to obtain `C'*`, then
     apply the level-1 `(c₅', c₆')` malleability attack via `O_1d(pk_j, C̃')` with `C̃' ≠ C'*`,
     achieving exact advantage `1 / 2`.
   * **Zero-decryption-oracle attack (`ind2PreCcaAttackCorrupt`, `qSk ≤ 1`, `qRk = 0`, `qRe ≤ 1`,
     `qDec1 = 0`)**: corrupt a distinct user `pk_j ≠ pk_i*`, mutate `c₈* ↦ c₈* + g ≠ c₈*` (which is
     unchecked by `(Eq. 1)`–`(Eq. 3)` and `(Eq. 5)`), query `O_re` on `C̃ ≠ C*`, and decrypt
     locally with `sk_j` (`reEnc_mutated_c8_recovers`).

   We also prove unconditionally that:
   * in the Section 4.1 simulation (`main.tex:622, 641-645`), the simulated challenge component
     `c₇* = B^{β₁ h'* + β₂ k* + β₃}` with `k* = -(α₁ h* + α₃) / α₂` fails to equal
     `(u^{h'*} · v^{k*} · w)^{r*}` (and fails `(Eq. 4)`) whenever `α₁ (h'* - h*) b ≠ 0 (mod p)`;
   * running the paper's Section 4.1 reduction `B₂` on `ind2PreCcaAttackCorrupt` hits `ReEErr`
     with probability `1`, yielding exact 3-wDBDHI advantage `0` unconditionally;
   * the Coron probability optimization formula `θ_opt = (q_sk + q_rk) / (2(1 + q_sk + q_rk))` at
     `main.tex:651` fails the stated bound at `q_sk + q_rk = 3`, whereas the true maximizer is
     `θ = 1 / (2(1 + q_sk + q_rk))`.

## Main definitions

* `Papers.arxiv_2410_08120.ind1PreCcaAttack`
* `Papers.arxiv_2410_08120.ind2PreCcaAttackHonest`, `ind2PreCcaAttackCorrupt`
* `Papers.arxiv_2410_08120.paperInd1ReductionOnAttack`, `paperInd2ReductionOnCorruptAttack`

## Main results

* `Papers.arxiv_2410_08120.ind1PreCcaAttack_isValid`, `ind1PreCcaAttack_advantage`,
  `not_isIND1PreCcaSecure_kapreScheme`, `refute_theorem_ind1PreCca_under_wDBDHI`
* `Papers.arxiv_2410_08120.ind2PreCcaAttackHonest_isValid`, `ind2PreCcaAttackHonest_advantage`,
  `reEnc_mutated_c8_recovers`, `ind2PreCcaAttackCorrupt_isValid`,
  `not_isIND2PreCcaSecure_kapreScheme`, `refute_theorem_ind2PreCca_under_wDBDHI`
* `Papers.arxiv_2410_08120.paperInd1ReductionOnAttack_advantage_zero`,
  `paperInd1Reduction_violates_bound`
* `Papers.arxiv_2410_08120.paperInd2Challenge_c7_eq_iff`,
  `paperInd2ReductionOnCorruptAttack_advantage_zero`
* `Papers.arxiv_2410_08120.coron_true_maximizer_bound`, `coron_paper_formula_counterexample`
-/

public section

namespace Papers.arxiv_2410_08120

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ### Attack 1: Unconditional 1-Query Break of IND-1PRE-CCA (Refuting Theorem 4.2) -/

/-- Explicit 1-query IND-1PRE-CCA adversary against the proposed KA-PRE scheme (`main.tex:376-430`):
requests one public key `pk*`, submits `(m₀, m₁)`, and on receiving `C'*`:
* if `c₁'* = c₅'*`, recovers `m_δ = c₃'* ⊕ c₆'*` locally (`0` decryption queries);
* otherwise queries `O_1d(pk*, C̃')` where `C̃'` replaces `(c₅', c₆')` by `(c₁'*, c₃'* ⊕ m₀)`. -/
def ind1PreCcaAttack (P : KAPREParams) (m0 m1 : P.M) :
    IND1Adversary (kapreScheme P) (PublicKey P) where
  phase1 _ := do
    let pk : PublicKey P ←
      ProbOracleComp.query (spec := ind1Spec (kapreScheme P)) (IND1Query.pk (0 : ℕ))
    pure (pk, (m0, m1), pk)
  phase2 _ cStar pk :=
    if cStar.c1 = cStar.c5 then
      pure (decide (cStar.c3 + cStar.c6 ≠ m0))
    else
      let cTilde : Ciphertext1 P := { cStar with c5 := cStar.c1, c6 := cStar.c3 + m0 }
      do
        let res : Option P.M ← ProbOracleComp.query (spec := ind1Spec (kapreScheme P))
          (IND1Query.dec1 pk cTilde)
        pure (decide (res ≠ some m0))

/-- Core decryption lemma for the forged level-1 ciphertext `C̃'`:
for any valid key pair `(pk, sk)` and any honestly encrypted `C'* = Enc₁(pk, m_δ)` with `m₀ ≠ m₁`,
`Dec₁(sk, C̃') = some m₀` if `δ = false`, and `Dec₁(sk, C̃') = none` if `δ = true`. -/
theorem dec1_forged_eq (P : KAPREParams) (sk : SecretKey P) {m0 m1 : P.M} (hm : m0 ≠ m1)
    (δ : Bool) (k r η : ZMod P.B.p) :
    let pk := pkOfSk P sk
    let cStar := enc1Det P pk (if δ then m1 else m0) k r η
    let cTilde : Ciphertext1 P := { cStar with c5 := cStar.c1, c6 := cStar.c3 + m0 }
    dec1Algo P pk sk cTilde = if δ then none else some m0 := by
  dsimp only
  set pk := pkOfSk P sk
  have hK (m : P.M) :
      ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • (enc1Det P pk m k r η).c2 = r • P.B.Z := by
    simp only [enc1Det_c2, pk, pkOfSk_pk1, LinearMap.map_smul₂, smul_smul,
      SymmetricBilinearGroup.e_g_g]
    have hinv : ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (sk.a1 : ZMod P.B.p) = 1 := by
      exact_mod_cast sk.a1.inv_mul
    have hc : ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (r * (sk.a1 : ZMod P.B.p)) = r := by
      calc
        ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (r * (sk.a1 : ZMod P.B.p))
            = r * (((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (sk.a1 : ZMod P.B.p)) := by ring
        _ = r := by rw [hinv, mul_one]
    rw [hc]
  cases δ
  · simp only [Bool.false_eq_true, ↓reduceIte]
    set cTilde : Ciphertext1 P := { enc1Det P pk m0 k r η with
      c5 := (enc1Det P pk m0 k r η).c1, c6 := (enc1Det P pk m0 k r η).c3 + m0 }
    have heq4 : eq4Check P cTilde = true := eq4Check_enc1Det P pk m0 k r η
    have heq6 : eq6Check P (r • P.B.Z) cTilde = true := by
      rw [eq6Check_eq_decide, decide_eq_true_eq]
      simp only [cTilde, enc1Det_c1, enc1Det_c3, P.xor_cancel_right]
    rw [dec1Algo_of_eq4 P pk sk cTilde heq4]
    dsimp only
    have hKc : ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • cTilde.c2 = r • P.B.Z := hK m0
    rw [hKc, heq6]
    simp only [↓reduceIte, cTilde, enc1Det_c1, enc1Det_c3, P.xor_cancel_left]
  · simp only [↓reduceIte]
    set cTilde : Ciphertext1 P := { enc1Det P pk m1 k r η with
      c5 := (enc1Det P pk m1 k r η).c1, c6 := (enc1Det P pk m1 k r η).c3 + m0 }
    have heq4 : eq4Check P cTilde = true := eq4Check_enc1Det P pk m1 k r η
    have heq6 : eq6Check P (r • P.B.Z) cTilde = false := by
      rw [eq6Check_eq_decide, decide_eq_false_iff_not]
      simp only [cTilde, enc1Det_c1, enc1Det_c3]
      intro hEq
      have h0 : m1 + m0 = 0 := by
        have h1 := congrArg (fun x => P.H₁ (r • P.B.Z) (r • P.d) + x) hEq
        rw [P.xor_self, add_assoc, P.xor_cancel_left] at h1
        exact h1.symm
      have hm_eq : m0 = m1 := by
        calc
          m0 = 0 + m0 := (zero_add m0).symm
          _ = (m1 + m0) + m0 := by rw [h0]
          _ = m1 := P.xor_cancel_right m1 m0
      exact hm hm_eq
    rw [dec1Algo_of_eq4 P pk sk cTilde heq4]
    dsimp only
    have hKc : ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • cTilde.c2 = r • P.B.Z := hK m1
    rw [hKc, heq6]
    rfl

/-- `ind1PreCcaAttack` is a strictly valid IND-1PRE-CCA adversary with query bounds
`(qPk = 1, qSk = 0, qRk = 0, qDec1 = 1)`: it never queries `O_sk(pk*)` and never queries
`O_1d(pk*, C'*)` on any execution path. -/
theorem ind1PreCcaAttack_isValid (P : KAPREParams) (m0 m1 : P.M) :
    (ind1PreCcaAttack P m0 m1).IsValid 1 0 0 1 := by
  intro par _ pkStar m0' m1' advSt st1 h1
  dsimp only [ind1PreCcaAttack] at h1
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ind1Oracle_pk] at h1
  obtain ⟨⟨pk, st⟩, hstep, hcont⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
  obtain ⟨⟨pk', sk'⟩, _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
  dsimp only at hEq
  injection hEq with hpk hst
  subst pk; subst st
  rw [ProbOracleComp.runWith_pure] at hcont
  have hcont' := (PMF.mem_support_pure_iff _ _).mp hcont
  injection hcont' with hfst hst1
  injection hfst with hpkS hrest
  injection hrest with hm' hadv
  subst pkStar; subst advSt; subst st1
  let e0 := PREOracleState.empty (Γ := kapreScheme P)
  have hhas :
      ({ e0 with keys := e0.keys ++ [(pk', sk')], qPk := e0.qPk + 1 }).hasPk pk' = true := by
    simp [e0, PREOracleState.hasPk_eq_isSome_find]
  have hcorr :
      ({ e0 with keys := e0.keys ++ [(pk', sk')], qPk := e0.qPk + 1 }).isCorrupted pk' = false := by
    simp [e0, PREOracleState.isCorrupted_eq_decide]
  refine ⟨hhas, hcorr, fun δ cStar _ δ' st2 h2 => ?_⟩
  dsimp only [ind1PreCcaAttack] at h2
  split_ifs at h2 with h15
  · rw [ProbOracleComp.runWith_pure] at h2
    have h2' := (PMF.mem_support_pure_iff _ _).mp h2
    injection h2' with _ hst2
    subst hst2
    simp
  · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ind1Oracle_dec1_of_inl _ _ _ pk' _ cStar _ rfl] at h2
    have hne : ({ cStar with c5 := cStar.c1, c6 := cStar.c3 + m0 } : Ciphertext1 P) ≠ cStar := by
      intro hEqc
      exact h15 (congrArg Ciphertext1.c5 hEqc)
    obtain ⟨⟨res, stMid⟩, hstep2, hcont2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
    simp only [hne, and_false, decide_false, Bool.false_eq_true, ↓reduceIte,
      PREOracleState.findSk_eq_find_map, PREOracleState.empty_keys, List.nil_append,
      List.find?_cons_of_pos, decide_true, Option.map_some] at hstep2
    have hstep2' := (PMF.mem_support_pure_iff _ _).mp hstep2
    injection hstep2' with _ hstMid
    subst hstMid
    rw [ProbOracleComp.runWith_pure] at hcont2
    have hcont2' := (PMF.mem_support_pure_iff _ _).mp hcont2
    injection hcont2' with _ hst2
    subst hst2
    simp

/-- **Exact IND-1PRE-CCA Advantage of `ind1PreCcaAttack` is `1 / 2` (100% Win Rate)**:
holds unconditionally for every prime-order symmetric bilinear group, every generator tuple, every
pair of hash functions `(H, H₁)`, and every distinct message pair `m₀ ≠ m₁`. -/
theorem ind1PreCcaAttack_advantage (P : KAPREParams) {m0 m1 : P.M} (hm : m0 ≠ m1) :
    ind1PreCcaAdvantage (kapreScheme P) (ind1PreCcaAttack P m0 m1) = 1 / 2 := by
  have hgame : ind1PreCcaGame (kapreScheme P) (ind1PreCcaAttack P m0 m1) = PMF.pure true := by
    rw [ind1PreCcaGame_eval]
    dsimp only [ind1PreCcaAttack]
    rw [ProbComp.eval_pure, PMF.pure_bind]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ind1Oracle_pk]
    rw [PMF.bind_map]
    simp only [Function.comp_def, ProbOracleComp.runWith_pure]
    rw [PMF.bind_bind]
    simp only [PMF.pure_bind]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) ?_).trans
      (PMF.bind_const _ _)
    rintro ⟨pk, sk⟩ hmem
    dsimp only
    have hval : pk = pkOfSk P sk :=
      (kapreScheme_isCorrect P).keyGen_valid () (by simp) 0 pk sk hmem
    subst hval
    have hcond :
        (({ PREOracleState.empty (Γ := kapreScheme P) with
            keys := (PREOracleState.empty (Γ := kapreScheme P)).keys ++ [(pkOfSk P sk, sk)],
            qPk := (PREOracleState.empty (Γ := kapreScheme P)).qPk + 1 }).hasPk (pkOfSk P sk) &&
         !({ PREOracleState.empty (Γ := kapreScheme P) with
            keys := (PREOracleState.empty (Γ := kapreScheme P)).keys ++ [(pkOfSk P sk, sk)],
            qPk := (PREOracleState.empty (Γ := kapreScheme P)).qPk + 1 }).isCorrupted
              (pkOfSk P sk)) = true := by
      simp [PREOracleState.hasPk_eq_isSome_find, PREOracleState.isCorrupted_eq_decide]
    rw [hcond]
    simp only [↓reduceIte]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) ?_).trans
      (PMF.bind_const _ _)
    intro δ _
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) ?_).trans
      (PMF.bind_const _ _)
    intro cStar hcMem
    rw [enc1Algo_eval] at hcMem
    obtain ⟨k, _, hcMem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hcMem
    obtain ⟨r, _, hcMem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hcMem
    obtain ⟨η, _, hcMem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hcMem
    have hce := (PMF.mem_support_pure_iff _ _).mp hcMem
    subst hce
    by_cases h15 : (enc1Det P (pkOfSk P sk) (if δ then m1 else m0) k r η).c1 =
        (enc1Det P (pkOfSk P sk) (if δ then m1 else m0) k r η).c5
    · simp only [h15, ↓reduceIte]
      rw [ProbOracleComp.runWith_pure, PMF.map, PMF.pure_bind]
      have hrec :
          (enc1Det P (pkOfSk P sk) (if δ then m1 else m0) k r η).c3 +
          (enc1Det P (pkOfSk P sk) (if δ then m1 else m0) k r η).c6 =
            if δ then m1 else m0 := by
        simp only [enc1Det_c1, enc1Det_c5] at h15
        simp only [enc1Det_c3, enc1Det_c6]
        rw [← h15, add_comm (P.H₁ (r • P.B.Z) (r • P.d)), P.xor_cancel_right]
      simp only [Function.comp_def, hrec]
      cases δ <;> simp [hm.symm]
    · simp only [h15, ↓reduceIte]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ind1Oracle_dec1_of_inl _ _ _ (pkOfSk P sk) _
          (enc1Det P (pkOfSk P sk) (if δ then m1 else m0) k r η) _ rfl]
      have hne : ({ enc1Det P (pkOfSk P sk) (if δ then m1 else m0) k r η with
          c5 := (enc1Det P (pkOfSk P sk) (if δ then m1 else m0) k r η).c1,
          c6 := (enc1Det P (pkOfSk P sk) (if δ then m1 else m0) k r η).c3 + m0 } :
          Ciphertext1 P) ≠ enc1Det P (pkOfSk P sk) (if δ then m1 else m0) k r η := by
        intro hEqc
        exact h15 (congrArg Ciphertext1.c5 hEqc)
      have hfind :
          ({ PREOracleState.empty (Γ := kapreScheme P) with
            keys := (PREOracleState.empty (Γ := kapreScheme P)).keys ++ [(pkOfSk P sk, sk)],
            qPk := (PREOracleState.empty (Γ := kapreScheme P)).qPk + 1,
            challenge := some (pkOfSk P sk,
              Sum.inl (enc1Det P (pkOfSk P sk) (if δ then m1 else m0) k r η)) }).findSk
            (pkOfSk P sk) = some sk := by
        simp [PREOracleState.findSk_eq_find_map]
      simp only [hne, and_false, decide_false, Bool.false_eq_true, ↓reduceIte, hfind,
        PMF.pure_bind, ProbOracleComp.runWith_pure, PMF.map, Function.comp_def]
      rw [dec1_forged_eq P sk hm δ k r η]
      cases δ <;> simp
  rw [ind1PreCcaAdvantage_eq, hgame]
  ext
  rw [Game.coe_guessingAdvantage]
  simp only [Game.succProbability, PMF.pure_apply_self]
  push_cast
  norm_num

/-- **Unconditional Refutation of IND-1PRE-CCA Security of the Proposed KA-PRE Scheme**:
for every prime-order bilinear setup `P` with `|M| ≥ 2`, `kapreScheme P` is not
`(qPk, qSk, qRk, qDec1, ε)`-IND-1PRE-CCA secure for any `qPk ≥ 1`, `qDec1 ≥ 1`, `ε ≤ 1 / 2`. -/
theorem not_isIND1PreCcaSecure_kapreScheme (P : KAPREParams) {m0 m1 : P.M} (hm : m0 ≠ m1)
    {qPk qSk qRk qDec1 : ℕ} {ε : ℝ≥0} (hpk : 1 ≤ qPk) (hd : 1 ≤ qDec1) (hε : ε ≤ 1 / 2) :
    ¬ IsIND1PreCcaSecure (kapreScheme P) qPk qSk qRk qDec1 ε := by
  intro hsec
  have hval : (ind1PreCcaAttack P m0 m1).IsValid qPk qSk qRk qDec1 := by
    intro par hpar pkStar m0' m1' advSt st1 h1
    have hv := ind1PreCcaAttack_isValid P m0 m1 par hpar pkStar m0' m1' advSt st1 h1
    refine ⟨hv.1, hv.2.1, fun δ cStar hc δ' st2 h2 => ?_⟩
    have hv2 := hv.2.2 δ cStar hc δ' st2 h2
    exact ⟨hv2.1, hv2.2.1.trans hpk, hv2.2.2.1.trans (Nat.zero_le _),
      hv2.2.2.2.1.trans (Nat.zero_le _), hv2.2.2.2.2.trans hd⟩
  have hlt := hsec (PublicKey P) (ind1PreCcaAttack P m0 m1) hval
  rw [ind1PreCcaAttack_advantage P hm] at hlt
  exact not_lt_of_ge hε hlt

/-- **Direct Refutation of Theorem 4.2 (`main.tex:660-669`) under 3-wDBDHI**:
if the 3-wDBDHI assumption holds with threshold `ε' < 1 / (2e) - 1 / p` for an admissible class of
distinguishers, then the reduction claim of Theorem 4.2 fails for `ind1PreCcaAttack` (with
`q_sk = 0`, `q_d = 1`, zero hash collisions, and `ε = 1 / 2`). -/
theorem refute_theorem_ind1PreCca_under_wDBDHI (P : KAPREParams) {m0 m1 : P.M} (hm : m0 ≠ m1)
    {Admissible : WDBDHI3Distinguisher P.B → Prop} {ε' : ℝ≥0}
    (hhard : IsWDBDHI3Hard P.B Admissible ε')
    (hbound : (ε' : ℝ) ≤ (1 / 2 : ℝ) / (Real.exp 1 * (1 + (0 : ℕ))) - (1 : ℕ) / (P.B.p : ℝ)) :
    ¬ (∀ (St : Type) (A : IND1Adversary (kapreScheme P) St), A.IsValid 1 0 0 1 →
      ∃ D : WDBDHI3Distinguisher P.B, Admissible D ∧
        (ind1PreCcaAdvantage (kapreScheme P) A : ℝ) / (Real.exp 1 * (1 + (0 : ℕ))) -
          (1 : ℕ) / (P.B.p : ℝ) ≤ (wdbdhi3FixedAdvantage P.B D : ℝ)) := by
  intro hthm
  obtain ⟨D, hDadm, hDge⟩ := hthm (PublicKey P) (ind1PreCcaAttack P m0 m1)
    (ind1PreCcaAttack_isValid P m0 m1)
  have hDlt : (wdbdhi3FixedAdvantage P.B D : ℝ) < (ε' : ℝ) := by
    exact_mod_cast hhard D hDadm
  rw [ind1PreCcaAttack_advantage P hm] at hDge
  push_cast at hDge
  linarith

/-! ### Attack 2B & Attack 2A: Unconditional Breaks of IND-2PRE-CCA (Refuting Theorem 4.1) -/

/-- Explicit zero-corruption IND-2PRE-CCA adversary (`qPk = 2, qSk = 0, qRk = 0, qRe = 1,
qDec1 ≤ 1`): re-encrypts the challenge `C*` to an honest user `pk_j` via `O_re` to obtain `C'*`,
then runs the level-1 `(c₅', c₆')` malleability attack under `pk_j` with `C̃' ≠ C'*`. -/
def ind2PreCcaAttackHonest (P : KAPREParams) (m0 m1 : P.M) :
    IND2Adversary (kapreScheme P) (PublicKey P × PublicKey P) where
  phase1 _ := do
    let pkI : PublicKey P ←
      ProbOracleComp.query (spec := ind2Spec (kapreScheme P)) (IND2Query.pk (0 : ℕ))
    let pkJ : PublicKey P ←
      ProbOracleComp.query (spec := ind2Spec (kapreScheme P)) (IND2Query.pk (1 : ℕ))
    pure (pkI, ⟨0, P.n_pos⟩, (m0, m1), (pkI, pkJ))
  phase2 _ cStar st := do
    let reRes : Option (Ciphertext1 P) ← ProbOracleComp.query (spec := ind2Spec (kapreScheme P))
      (IND2Query.reEnc {⟨0, P.n_pos⟩} st.1 st.2 ⟨0, P.n_pos⟩ cStar)
    match reRes with
    | none => pure false
    | some cPrime =>
        if cPrime.c1 = cPrime.c5 then
          pure (decide (cPrime.c3 + cPrime.c6 ≠ m0))
        else
          let cTilde : Ciphertext1 P := { cPrime with c5 := cPrime.c1, c6 := cPrime.c3 + m0 }
          let decRes : Option P.M ← ProbOracleComp.query (spec := ind2Spec (kapreScheme P))
            (IND2Query.dec1 st.2 cTilde)
          pure (decide (decRes ≠ some m0))

/-- `ind2PreCcaAttackHonest` is a strictly valid IND-2PRE-CCA adversary with query bounds
`(qPk = 2, qSk = 0, qRk = 0, qRe = 1, qDec1 = 1)`, satisfying all four IND-2PRE-CCA rules (i)–(iv)
with zero key corruptions. -/
theorem ind2PreCcaAttackHonest_isValid (P : KAPREParams) (m0 m1 : P.M) :
    (ind2PreCcaAttackHonest P m0 m1).IsValid 2 0 0 1 1 := by
  intro par _ pkStar ρStar m0' m1' advSt st1 h1
  dsimp only [ind2PreCcaAttackHonest] at h1
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ind2Oracle_pk] at h1
  obtain ⟨⟨pkI, stA⟩, hstepA, h1⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
  obtain ⟨⟨pkI', skI'⟩, _, hEqA⟩ := (PMF.mem_support_map_iff _ _ _).mp hstepA
  dsimp only at hEqA
  injection hEqA with hpkI hstA; subst pkI; subst stA
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ind2Oracle_pk] at h1
  obtain ⟨⟨pkJ, stB⟩, hstepB, h1⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
  obtain ⟨⟨pkJ', skJ'⟩, _, hEqB⟩ := (PMF.mem_support_map_iff _ _ _).mp hstepB
  dsimp only at hEqB
  injection hEqB with hpkJ hstB; subst pkJ; subst stB
  rw [ProbOracleComp.runWith_pure] at h1
  have h1' := (PMF.mem_support_pure_iff _ _).mp h1
  injection h1' with hfst hst1
  injection hfst with hpkS hrest
  injection hrest with hρS hrest2
  injection hrest2 with hm' hadv
  subst pkStar; subst ρStar; subst advSt; subst st1
  have hallow : ({ PREOracleState.empty (Γ := kapreScheme P) with
      keys := [(pkI', skI'), (pkJ', skJ')], qPk := 2 }).ind2ChallengeAllowed pkI' = true := by
    simp [PREOracleState.ind2ChallengeAllowed_eq, PREOracleState.hasPk_eq_isSome_find,
      PREOracleState.isCorrupted_eq_decide]
  refine ⟨by simpa using hallow, fun δ cStar _ δ' st2 h2 => ?_⟩
  dsimp only [ind2PreCcaAttackHonest] at h2
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ind2Oracle_reEnc_of_inr _ _ _ _ _ pkI' _ _ cStar _ rfl] at h2
  obtain ⟨⟨reRes, stMid⟩, hstepR, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
  have hstMid_props :
      stMid.ruleViolated = false ∧ stMid.qPk = 2 ∧ stMid.qSk = 0 ∧ stMid.qRk = 0 ∧
      stMid.qRe = 1 ∧ stMid.qDec1 = 0 ∧
      stMid.challenge = some (pkI', Sum.inr cStar) ∧
      (∀ cP, reRes = some cP → stMid.reChallengeCts = [(pkJ', cP)]) := by
    let e0 := PREOracleState.empty (Γ := kapreScheme P)
    have hfindI :
        ({ e0 with
          keys := e0.keys ++ [(pkI', skI')] ++ [(pkJ', skJ')],
          qPk := e0.qPk + 1 + 1,
          challenge := some (pkI', Sum.inr cStar) }).findSk pkI' = some skI' := by
      simp [e0, PREOracleState.findSk_eq_find_map]
    have hhasJ :
        ({ e0 with
          keys := e0.keys ++ [(pkI', skI')] ++ [(pkJ', skJ')],
          qPk := e0.qPk + 1 + 1,
          challenge := some (pkI', Sum.inr cStar) }).hasPk pkJ' = true := by
      by_cases hij : pkI' = pkJ'
      · subst hij; simp [e0, PREOracleState.hasPk_eq_isSome_find]
      · simp [e0, PREOracleState.hasPk_eq_isSome_find, hij]
    have hnc :
        ({ e0 with
          keys := e0.keys ++ [(pkI', skI')] ++ [(pkJ', skJ')],
          qPk := e0.qPk + 1 + 1,
          challenge := some (pkI', Sum.inr cStar) }).isCorrupted pkJ' = false := by
      simp [e0, PREOracleState.isCorrupted_eq_decide]
    dsimp only [e0] at hfindI hhasJ hnc
    simp only [hnc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hfindI, hhasJ,
      ProbComp.eval_pure] at hstepR
    obtain ⟨rk, hrk, hEqR⟩ := (PMF.mem_support_map_iff _ _ _).mp hstepR
    injection hEqR with hres hstM
    subst hres; subst hstM
    cases hrc : reEncAlgo P {⟨0, P.n_pos⟩} pkI' rk ⟨0, P.n_pos⟩ cStar with
    | none => simp
    | some cP =>
        simp only [and_self, decide_true, ↓reduceIte, PREOracleState.empty_ruleViolated,
          PREOracleState.empty_qPk, PREOracleState.empty_qSk, PREOracleState.empty_qRk,
          PREOracleState.empty_qRe, PREOracleState.empty_qDec1, PREOracleState.empty_reChallengeCts,
          Bool.or_false, Option.some.injEq, true_and]
        intro cP' hcP; subst hcP; rfl
  cases reRes with
  | none =>
      rw [ProbOracleComp.runWith_pure] at h2
      have h2' := (PMF.mem_support_pure_iff _ _).mp h2
      injection h2' with _ hst2; subst hst2
      exact ⟨hstMid_props.1, by omega, by omega, by omega, by omega, by omega⟩
  | some cPrime =>
      dsimp only at h2
      split_ifs at h2 with h15
      · rw [ProbOracleComp.runWith_pure] at h2
        have h2' := (PMF.mem_support_pure_iff _ _).mp h2
        injection h2' with _ hst2; subst hst2
        exact ⟨hstMid_props.1, by omega, by omega, by omega, by omega, by omega⟩
      · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
          ind2Oracle_dec1_of_inr _ _ _ pkI' _ cStar _ hstMid_props.2.2.2.2.2.2.1] at h2
        obtain ⟨⟨_, stF⟩, hstepD, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
        have hne : ({ cPrime with c5 := cPrime.c1, c6 := cPrime.c3 + m0 } : Ciphertext1 P) ≠
            cPrime := fun hEqc => h15 (congrArg Ciphertext1.c5 hEqc)
        have hcts := hstMid_props.2.2.2.2.2.2.2 cPrime rfl
        rw [hcts] at hstepD
        simp only [List.mem_singleton, Prod.mk.injEq, hne, and_false, decide_false,
          Bool.false_eq_true, ↓reduceIte, Bool.or_false] at hstepD
        have hstF : stF = { stMid with
            reChallengeCts := [(pkJ', cPrime)],
            qDec1 := stMid.qDec1 + 1 } := by
          cases hsk : stMid.findSk pkJ' with
          | none =>
              rw [hsk] at hstepD
              have hstepD' := (PMF.mem_support_pure_iff _ _).mp hstepD
              exact congrArg Prod.snd hstepD'
          | some sk =>
              rw [hsk] at hstepD
              have hstepD' := (PMF.mem_support_pure_iff _ _).mp hstepD
              exact congrArg Prod.snd hstepD'
        subst hstF
        rw [ProbOracleComp.runWith_pure] at h2
        have h2' := (PMF.mem_support_pure_iff _ _).mp h2
        have hst2 := congrArg Prod.snd h2'
        dsimp only at hst2
        subst hst2
        dsimp only
        exact ⟨hstMid_props.1, by omega, by omega, by omega, by omega, by omega⟩

/-- **Exact IND-2PRE-CCA Advantage of `ind2PreCcaAttackHonest` is `1 / 2` (100% Win Rate)**
with zero key corruptions (`qSk = 0`, `qRk = 0`), unconditional on all group and hash choices. -/
theorem ind2PreCcaAttackHonest_advantage (P : KAPREParams) {m0 m1 : P.M} (hm : m0 ≠ m1) :
    ind2PreCcaAdvantage (kapreScheme P) (ind2PreCcaAttackHonest P m0 m1) = 1 / 2 := by
  have hgame : ind2PreCcaGame (kapreScheme P) (ind2PreCcaAttackHonest P m0 m1) = PMF.pure true := by
    rw [ind2PreCcaGame_eval]
    dsimp only [ind2PreCcaAttackHonest]
    rw [ProbComp.eval_pure, PMF.pure_bind]
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ind2Oracle_pk]
    rw [PMF.bind_map, PMF.bind_bind]
    simp only [Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) ?_).trans
      (PMF.bind_const _ _)
    rintro ⟨pkI, skI⟩ hpI
    have hvalI : pkI = pkOfSk P skI :=
      (kapreScheme_isCorrect P).keyGen_valid () (by simp) 0 pkI skI hpI
    subst hvalI
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ind2Oracle_pk]
    rw [PMF.bind_map, PMF.bind_bind]
    simp only [Function.comp_def]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) ?_).trans
      (PMF.bind_const _ _)
    rintro ⟨pkJ, skJ⟩ hpJ
    have hvalJ : pkJ = pkOfSk P skJ :=
      (kapreScheme_isCorrect P).keyGen_valid () (by simp) 1 pkJ skJ hpJ
    subst hvalJ
    rw [ProbOracleComp.runWith_pure, PMF.pure_bind]
    set st1 : PREOracleState (kapreScheme P) :=
      { PREOracleState.empty (Γ := kapreScheme P) with
        keys := (PREOracleState.empty (Γ := kapreScheme P)).keys ++
          [(pkOfSk P skI, skI)] ++ [(pkOfSk P skJ, skJ)],
        qPk := (PREOracleState.empty (Γ := kapreScheme P)).qPk + 1 + 1 }
    have hallow : st1.ind2ChallengeAllowed (pkOfSk P skI) = true := by
      simp [st1, PREOracleState.ind2ChallengeAllowed_eq, PREOracleState.hasPk_eq_isSome_find,
        PREOracleState.isCorrupted_eq_decide]
    rw [hallow]
    simp only [↓reduceIte]
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) ?_).trans
      (PMF.bind_const _ _)
    intro δ _
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) ?_).trans
      (PMF.bind_const _ _)
    intro cStar hcMem
    rw [enc2Algo_eval] at hcMem
    obtain ⟨t, _, hcMem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hcMem
    obtain ⟨k, _, hcMem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hcMem
    obtain ⟨r, _, hcMem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hcMem
    obtain ⟨η, _, hcMem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hcMem
    have hce := (PMF.mem_support_pure_iff _ _).mp hcMem
    subst hce
    set cS : Ciphertext2 P := enc2Det P (pkOfSk P skI) ⟨0, P.n_pos⟩
      (if δ then m1 else m0) t k r η
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ind2Oracle_reEnc_of_inr _ _ _ _ _ (pkOfSk P skI) _ _ cS _ rfl]
    have hfindI : ({ st1 with challenge := some (pkOfSk P skI, Sum.inr cS) }).findSk
        (pkOfSk P skI) = some skI := by
      simp [st1, PREOracleState.findSk_eq_find_map]
    have hhasJ : ({ st1 with challenge := some (pkOfSk P skI, Sum.inr cS) }).hasPk
        (pkOfSk P skJ) = true := by
      by_cases hij : pkOfSk P skI = pkOfSk P skJ
      · rw [← hij]; simp [st1, PREOracleState.hasPk_eq_isSome_find]
      · simp [st1, PREOracleState.hasPk_eq_isSome_find, hij]
    have hnc : ({ st1 with challenge := some (pkOfSk P skI, Sum.inr cS) }).isCorrupted
        (pkOfSk P skJ) = false := by
      simp [st1, PREOracleState.isCorrupted_eq_decide]
    simp only [hnc, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hfindI, hhasJ,
      ProbComp.eval_pure, PMF.map, Function.comp_def, PMF.pure_bind]
    rw [reEnc_enc2Det P {⟨0, P.n_pos⟩} skI (pkOfSk P skJ) ⟨0, P.n_pos⟩
      (Finset.mem_singleton_self _) (if δ then m1 else m0) t k r η]
    simp only [and_self, decide_true, ↓reduceIte]
    set cPrime := enc1Det P (pkOfSk P skJ) (if δ then m1 else m0) k r η
    by_cases h15 : cPrime.c1 = cPrime.c5
    · simp only [h15, ↓reduceIte]
      rw [ProbOracleComp.runWith_pure, PMF.pure_bind]
      have hrec : cPrime.c3 + cPrime.c6 = if δ then m1 else m0 := by
        simp only [cPrime, enc1Det_c1, enc1Det_c5] at h15
        simp only [cPrime, enc1Det_c3, enc1Det_c6]
        rw [← h15, add_comm (P.H₁ (r • P.B.Z) (r • P.d)), P.xor_cancel_right]
      rw [hrec]
      cases δ <;> simp [hm.symm]
    · simp only [h15, ↓reduceIte]
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        ind2Oracle_dec1_of_inr _ _ _ (pkOfSk P skI) _ cS _ rfl]
      have hne : ({ cPrime with c5 := cPrime.c1, c6 := cPrime.c3 + m0 } : Ciphertext1 P) ≠
          cPrime := fun hEqc => h15 (congrArg Ciphertext1.c5 hEqc)
      -- Look up secret key for pkJ (even if pk_i = pk_j, skI is valid for pkJ)
      set stMid : PREOracleState (kapreScheme P) :=
        { st1 with
          reChallengeTargets := pkOfSk P skJ :: st1.reChallengeTargets,
          reChallengeCts := (pkOfSk P skJ, cPrime) :: st1.reChallengeCts,
          qRe := st1.qRe + 1,
          challenge := some (pkOfSk P skI, Sum.inr cS) }
      set cTilde : Ciphertext1 P :=
        { cPrime with c5 := cPrime.c1, c6 := cPrime.c3 + m0 }
      have hnotmem : (pkOfSk P skJ, cTilde) ∉ stMid.reChallengeCts := by
        simp [stMid, st1, cTilde, hne]
      have hfindJ : ∃ skAct, stMid.findSk (pkOfSk P skJ) = some skAct ∧
          pkOfSk P skAct = pkOfSk P skJ := by
        by_cases hij : pkOfSk P skI = pkOfSk P skJ
        · refine ⟨skI, ?_, hij⟩
          simp [stMid, st1, PREOracleState.findSk_eq_find_map, hij]
        · refine ⟨skJ, ?_, rfl⟩
          simp [stMid, st1, PREOracleState.findSk_eq_find_map, hij]
      obtain ⟨skAct, hskAct, hpkAct⟩ := hfindJ
      simp only [Bool.or_false]
      have hnotmem' : (pkOfSk P skJ, cTilde) ∉ (pkOfSk P skJ, cPrime) :: st1.reChallengeCts :=
        hnotmem
      dsimp only [stMid] at hskAct
      simp only [hnotmem', decide_false, Bool.false_eq_true, ↓reduceIte, hskAct,
        PMF.pure_bind, ProbOracleComp.runWith_pure]
      have hcP_eq : cPrime = enc1Det P (pkOfSk P skAct) (if δ then m1 else m0) k r η := by
        simp [cPrime, hpkAct]
      have hdec : dec1Algo P (pkOfSk P skAct) skAct
          { cPrime with c5 := cPrime.c1, c6 := cPrime.c3 + m0 } =
          if δ then none else some m0 := by
        simpa [hcP_eq] using dec1_forged_eq P skAct hm δ k r η
      dsimp only [cTilde]
      simp only [← hpkAct, hdec]
      cases δ <;> simp
  rw [ind2PreCcaAdvantage_eq, hgame]
  ext
  rw [Game.coe_guessingAdvantage]
  simp only [Game.succProbability, PMF.pure_apply_self]
  push_cast
  norm_num

/-- **Unconditional Refutation of IND-2PRE-CCA Security of the Proposed KA-PRE Scheme**:
for every prime-order bilinear setup `P` with `|M| ≥ 2`, `kapreScheme P` is not
`(qPk, qSk, qRk, qRe, qDec1, ε)`-IND-2PRE-CCA secure for any `qPk ≥ 2`, `qRe ≥ 1`, `qDec1 ≥ 1`,
`ε ≤ 1 / 2`. -/
theorem not_isIND2PreCcaSecure_kapreScheme (P : KAPREParams) {m0 m1 : P.M} (hm : m0 ≠ m1)
    {qPk qSk qRk qRe qDec1 : ℕ} {ε : ℝ≥0}
    (hpk : 2 ≤ qPk) (hre : 1 ≤ qRe) (hd : 1 ≤ qDec1) (hε : ε ≤ 1 / 2) :
    ¬ IsIND2PreCcaSecure (kapreScheme P) qPk qSk qRk qRe qDec1 ε := by
  intro hsec
  have hval : (ind2PreCcaAttackHonest P m0 m1).IsValid qPk qSk qRk qRe qDec1 := by
    intro par hpar pkStar ρStar m0' m1' advSt st1 h1
    have hv := ind2PreCcaAttackHonest_isValid P m0 m1 par hpar pkStar ρStar m0' m1' advSt st1 h1
    refine ⟨hv.1, fun δ cStar hc δ' st2 h2 => ?_⟩
    have hv2 := hv.2 δ cStar hc δ' st2 h2
    exact ⟨hv2.1, hv2.2.1.trans hpk, hv2.2.2.1.trans (Nat.zero_le _),
      hv2.2.2.2.1.trans (Nat.zero_le _), hv2.2.2.2.2.1.trans hre, hv2.2.2.2.2.2.trans hd⟩
  have hlt := hsec (PublicKey P × PublicKey P) (ind2PreCcaAttackHonest P m0 m1) hval
  rw [ind2PreCcaAttackHonest_advantage P hm] at hlt
  exact not_lt_of_ge hε hlt

/-- **Direct Refutation of Theorem 4.1 (`main.tex:530-546`) under 3-wDBDHI**:
if 3-wDBDHI holds with threshold `ε' ≤ 1 / (4e) - 2 / p`, then the reduction bound claimed by
Theorem 4.1 fails for `ind2PreCcaAttackHonest` (`q_sk = 0`, `q_rk = 0`, `q_re = 1`, `q_d = 1`,
`ε = 1 / 2`). -/
theorem refute_theorem_ind2PreCca_under_wDBDHI (P : KAPREParams) {m0 m1 : P.M} (hm : m0 ≠ m1)
    {Admissible : WDBDHI3Distinguisher P.B → Prop} {ε' : ℝ≥0}
    (hhard : IsWDBDHI3Hard P.B Admissible ε')
    (hbound : (ε' : ℝ) ≤
      (1 / 2 : ℝ) / (2 * Real.exp 1 * (1 + (0 : ℕ) + (0 : ℕ))) -
        ((1 : ℕ) + (1 : ℕ)) / (P.B.p : ℝ)) :
    ¬ (∀ (St : Type) (A : IND2Adversary (kapreScheme P) St), A.IsValid 2 0 0 1 1 →
      ∃ D : WDBDHI3Distinguisher P.B, Admissible D ∧
        (ind2PreCcaAdvantage (kapreScheme P) A : ℝ) /
            (2 * Real.exp 1 * (1 + (0 : ℕ) + (0 : ℕ))) -
          ((1 : ℕ) + (1 : ℕ)) / (P.B.p : ℝ) ≤ (wdbdhi3FixedAdvantage P.B D : ℝ)) := by
  intro hthm
  obtain ⟨D, hDadm, hDge⟩ := hthm (PublicKey P × PublicKey P)
    (ind2PreCcaAttackHonest P m0 m1) (ind2PreCcaAttackHonest_isValid P m0 m1)
  have hDlt : (wdbdhi3FixedAdvantage P.B D : ℝ) < (ε' : ℝ) := by
    exact_mod_cast hhard D hDadm
  rw [ind2PreCcaAttackHonest_advantage P hm] at hDge
  push_cast at hDge
  linarith

/-- Explicit zero-decryption-oracle IND-2PRE-CCA adversary (`qPk = 2, qSk ≤ 1, qRk = 0, qRe ≤ 1,
qDec1 = 0`): corrupts a distinct delegatee `pk_j ≠ pk_i*`, mutates the unchecked component
`c₈* ↦ c₈* + g ≠ c₈*`, submits `C̃ ≠ C*` to `O_re`, and recovers `m_δ` locally via `sk_j`. -/
def ind2PreCcaAttackCorrupt (P : KAPREParams) (m0 m1 : P.M) :
    IND2Adversary (kapreScheme P) (PublicKey P × PublicKey P × Option (SecretKey P)) where
  phase1 _ := do
    let pkI : PublicKey P ←
      ProbOracleComp.query (spec := ind2Spec (kapreScheme P)) (IND2Query.pk (0 : ℕ))
    let pkJ : PublicKey P ←
      ProbOracleComp.query (spec := ind2Spec (kapreScheme P)) (IND2Query.pk (1 : ℕ))
    if pkI = pkJ then
      pure (pkI, ⟨0, P.n_pos⟩, (m0, m1), (pkI, pkJ, none))
    else
      let skJ : Option (SecretKey P) ←
        ProbOracleComp.query (spec := ind2Spec (kapreScheme P)) (IND2Query.sk pkJ)
      pure (pkI, ⟨0, P.n_pos⟩, (m0, m1), (pkI, pkJ, skJ))
  phase2 _ cStar st :=
    match st.2.2 with
    | none => pure false
    | some skJ =>
        let cTilde : Ciphertext2 P := { cStar with c8 := cStar.c8 + P.B.g }
        do
          let reRes : Option (Ciphertext1 P) ←
            ProbOracleComp.query (spec := ind2Spec (kapreScheme P))
              (IND2Query.reEnc {⟨0, P.n_pos⟩} st.1 st.2.1 ⟨0, P.n_pos⟩ cTilde)
          match reRes with
          | none => pure false
          | some cPrime =>
              let K := ((skJ.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • cPrime.c2
              let mRec := P.H₁ K cPrime.c1 + cPrime.c3
              pure (decide (mRec ≠ m0))

/-- Mutating `c₈ ↦ c₈ + g` changes the ciphertext (`c₈ + g ≠ c₈`), preserves `(Eq. 1)`–`(Eq. 3)`,
and leaves the re-encrypted `(c₁', c₂', c₃')` untouched, so `sk_j` recovers `m` directly. -/
theorem reEnc_mutated_c8_recovers (P : KAPREParams) (sk_i sk_j : SecretKey P)
    (ρ : Fin P.n) (m : P.M) (t k r η : ZMod P.B.p) :
    let pk_i := pkOfSk P sk_i
    let pk_j := pkOfSk P sk_j
    let cStar := enc2Det P pk_i ρ m t k r η
    let cTilde : Ciphertext2 P := { cStar with c8 := cStar.c8 + P.B.g }
    cTilde ≠ cStar ∧
    ∃ cPrime,
      reEncAlgo P {ρ} pk_i (reKeyGenDet P {ρ} sk_i pk_j) ρ cTilde = some cPrime ∧
      P.H₁ (((sk_j.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • cPrime.c2) cPrime.c1 + cPrime.c3 = m := by
  dsimp only
  constructor
  · intro hEq
    have h8 : (enc2Det P (pkOfSk P sk_i) ρ m t k r η).c8 + P.B.g =
        (enc2Det P (pkOfSk P sk_i) ρ m t k r η).c8 := congrArg Ciphertext2.c8 hEq
    exact P.B.g_ne_zero (add_eq_left.mp h8)
  · have hre_orig := reEnc_enc2Det P {ρ} sk_i (pkOfSk P sk_j) ρ (Finset.mem_singleton_self ρ)
      m t k r η
    set cStar := enc2Det P (pkOfSk P sk_i) ρ m t k r η
    set cTilde : Ciphertext2 P := { cStar with c8 := cStar.c8 + P.B.g }
    have hre_mut :
        reEncAlgo P {ρ} (pkOfSk P sk_i) (reKeyGenDet P {ρ} sk_i (pkOfSk P sk_j)) ρ cTilde =
          some { enc1Det P (pkOfSk P sk_j) m k r η with c5 := cStar.c8 + P.B.g } := by
      have h1s : eq1Check P cStar = true := eq1Check_enc2Det P (pkOfSk P sk_i) ρ m t k r η
      have h2s : eq2Check P (pkOfSk P sk_i) cStar = true :=
        eq2Check_enc2Det P (pkOfSk P sk_i) ρ m t k r η
      have h3s : eq3Check P (pkOfSk P sk_i) ρ cStar = true :=
        eq3Check_enc2Det P (pkOfSk P sk_i) ρ m t k r η
      have h1 : eq1Check P cTilde = true := h1s
      have h2 : eq2Check P (pkOfSk P sk_i) cTilde = true := h2s
      have h3 : eq3Check P (pkOfSk P sk_i) ρ cTilde = true := h3s
      have hre_unfold :
          reEncAlgo P {ρ} (pkOfSk P sk_i) (reKeyGenDet P {ρ} sk_i (pkOfSk P sk_j)) ρ cStar =
            some (enc1Det P (pkOfSk P sk_j) m k r η) := hre_orig
      rw [reEncAlgo_of_valid P {ρ} (pkOfSk P sk_i) (reKeyGenDet P {ρ} sk_i (pkOfSk P sk_j)) ρ
        cStar (Finset.mem_singleton_self ρ) h1s h2s h3s] at hre_unfold
      rw [reEncAlgo_of_valid P {ρ} (pkOfSk P sk_i) (reKeyGenDet P {ρ} sk_i (pkOfSk P sk_j)) ρ
        cTilde (Finset.mem_singleton_self ρ) h1 h2 h3]
      injection hre_unfold with hct
      rw [← hct]
    refine ⟨{ enc1Det P (pkOfSk P sk_j) m k r η with c5 := cStar.c8 + P.B.g }, hre_mut, ?_⟩
    simp only [enc1Det_c1, enc1Det_c2, enc1Det_c3, pkOfSk_pk1]
    have hK : ((sk_j.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) •
        (r • (P.B.e ((sk_j.a1 : ZMod P.B.p) • P.B.g)) P.B.g) = r • P.B.Z := by
      simp only [LinearMap.map_smul₂, smul_smul, SymmetricBilinearGroup.e_g_g]
      have hinv : ((sk_j.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (sk_j.a1 : ZMod P.B.p) = 1 := by
        exact_mod_cast sk_j.a1.inv_mul
      have hc : ((sk_j.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (r * (sk_j.a1 : ZMod P.B.p)) = r := by
        calc
          ((sk_j.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (r * (sk_j.a1 : ZMod P.B.p))
              = r * (((sk_j.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (sk_j.a1 : ZMod P.B.p)) := by
                ring
          _ = r := by rw [hinv, mul_one]
      rw [hc]
    rw [hK, P.xor_cancel_left]

/-- `ind2PreCcaAttackCorrupt` is a strictly valid IND-2PRE-CCA adversary with query bounds
`(qPk = 2, qSk = 1, qRk = 0, qRe = 1, qDec1 = 0)`, making zero decryption oracle queries and
satisfying all four IND-2PRE-CCA rules (i)–(iv). -/
theorem ind2PreCcaAttackCorrupt_isValid (P : KAPREParams) (m0 m1 : P.M) :
    (ind2PreCcaAttackCorrupt P m0 m1).IsValid 2 1 0 1 0 := by
  intro par _ pkStar ρStar m0' m1' advSt st1 h1
  dsimp only [ind2PreCcaAttackCorrupt] at h1
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ind2Oracle_pk] at h1
  obtain ⟨⟨pkI, stA⟩, hstepA, h1⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
  obtain ⟨⟨pkI', skI'⟩, _, hEqA⟩ := (PMF.mem_support_map_iff _ _ _).mp hstepA
  dsimp only at hEqA
  injection hEqA with hpkI hstA; subst pkI; subst stA
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ind2Oracle_pk] at h1
  obtain ⟨⟨pkJ, stB⟩, hstepB, h1⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
  obtain ⟨⟨pkJ', skJ'⟩, _, hEqB⟩ := (PMF.mem_support_map_iff _ _ _).mp hstepB
  dsimp only at hEqB
  injection hEqB with hpkJ hstB; subst pkJ; subst stB
  split_ifs at h1 with hij
  · rw [ProbOracleComp.runWith_pure] at h1
    have h1' := (PMF.mem_support_pure_iff _ _).mp h1
    injection h1' with hfst hst1
    injection hfst with hpkS hrest
    injection hrest with hρS hrest2
    injection hrest2 with hm' hadv
    subst pkStar; subst ρStar; subst advSt; subst st1
    refine ⟨by simp [PREOracleState.ind2ChallengeAllowed_eq, PREOracleState.hasPk_eq_isSome_find,
      PREOracleState.isCorrupted_eq_decide],
      fun δ cStar _ δ' st2 h2 => ?_⟩
    dsimp only [ind2PreCcaAttackCorrupt] at h2
    rw [ProbOracleComp.runWith_pure] at h2
    have h2' := (PMF.mem_support_pure_iff _ _).mp h2
    injection h2' with _ hst2; subst hst2
    simp
  · rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ind2Oracle_sk_of_none _ _ _ _ rfl] at h1
    obtain ⟨⟨skJopt, stC⟩, hstepS, h1⟩ := (PMF.mem_support_bind_iff _ _ _).mp h1
    have hstepS' := (PMF.mem_support_pure_iff _ _).mp hstepS
    injection hstepS' with hskJ hstC; subst skJopt; subst stC
    rw [ProbOracleComp.runWith_pure] at h1
    have h1' := (PMF.mem_support_pure_iff _ _).mp h1
    injection h1' with hfst hst1
    injection hfst with hpkS hrest
    injection hrest with hρS hrest2
    injection hrest2 with hm' hadv
    subst pkStar; subst ρStar; subst advSt; subst st1
    let e0 := PREOracleState.empty (Γ := kapreScheme P)
    have hallow : ({ e0 with
        keys := e0.keys ++ [(pkI', skI')] ++ [(pkJ', skJ')],
        corrupted := pkJ' :: e0.corrupted,
        qPk := e0.qPk + 1 + 1,
        qSk := e0.qSk + 1 }).ind2ChallengeAllowed pkI' = true := by
      simp [e0, PREOracleState.ind2ChallengeAllowed_eq, PREOracleState.hasPk_eq_isSome_find,
        PREOracleState.isCorrupted_eq_decide, hij]
    refine ⟨by simpa [e0] using hallow, fun δ cStar _ δ' st2 h2 => ?_⟩
    dsimp only [ind2PreCcaAttackCorrupt] at h2
    have hfindJ :
        ({ e0 with
          keys := e0.keys ++ [(pkI', skI')] ++ [(pkJ', skJ')],
          qPk := e0.qPk + 1 + 1 }).findSk pkJ' = some skJ' := by
      simp [e0, PREOracleState.findSk_eq_find_map, hij]
    dsimp only [e0] at hfindJ
    rw [hfindJ] at h2
    rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ind2Oracle_reEnc_of_inr _ _ _ _ _ pkI' _ _ cStar _ rfl] at h2
    have hne : ({ cStar with c8 := cStar.c8 + P.B.g } : Ciphertext2 P) ≠ cStar := by
      intro hEqc
      have h8 := congrArg Ciphertext2.c8 hEqc
      exact P.B.g_ne_zero (add_eq_left.mp h8)
    obtain ⟨⟨reRes, stM⟩, hstepR, h2⟩ := (PMF.mem_support_bind_iff _ _ _).mp h2
    have hfindJ2 :
        List.find? (fun x : PublicKey P × SecretKey P => decide (x.1 = pkJ'))
          [(pkI', skI'), (pkJ', skJ')] = some (pkJ', skJ') := by
      simp [hij]
    simp only [PREOracleState.empty_keys, PREOracleState.empty_ruleViolated, List.nil_append,
      List.cons_append, Bool.or_false, hne, and_false, decide_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map,
      PREOracleState.findSk_eq_find_map, PREOracleState.hasPk_eq_isSome_find,
      List.find?_cons_of_pos, decide_true, hfindJ2, Option.map_some, Option.isSome_some] at hstepR
    have hstepR' := (PMF.mem_support_pure_iff _ _).mp hstepR
    injection hstepR' with hres hstM
    subst reRes; subst stM
    dsimp only at h2
    cases hrc : reEncAlgo P {⟨0, P.n_pos⟩} pkI' (reKeyGenDet P {⟨0, P.n_pos⟩} skI' pkJ')
        ⟨0, P.n_pos⟩ { cStar with c8 := cStar.c8 + P.B.g } with
    | none =>
        rw [hrc] at h2
        dsimp only at h2
        rw [ProbOracleComp.runWith_pure] at h2
        have h2' := (PMF.mem_support_pure_iff _ _).mp h2
        have hst2 := congrArg Prod.snd h2'
        dsimp only at hst2
        subst hst2
        simp
    | some cP =>
        rw [hrc] at h2
        dsimp only at h2
        rw [ProbOracleComp.runWith_pure] at h2
        have h2' := (PMF.mem_support_pure_iff _ _).mp h2
        have hst2 := congrArg Prod.snd h2'
        dsimp only at hst2
        subst hst2
        simp

/-! ### Unconditional Refutation of the Paper's Reductions `B₁` and `B₂` -/

private lemma eval_bind_congr {α β : Type} (p : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x, ProbComp.eval (f x) = ProbComp.eval (g x)) :
    ProbComp.eval (p >>= f) = ProbComp.eval (p >>= g) := by
  simp only [ProbComp.eval_bind]
  congr 1
  funext x
  exact h x

/-- Exact Section 4.2 reduction `B₁` (`main.tex:671-724`) executed against `ind1PreCcaAttack`:
sets up `d = α₀ • A₂`, `u = α₁ • A₁ + β₁ • A₂`, `v = α₂ • A₁ + β₂ • A₂`, `w = α₃ • A₁ + β₃ • A₂`,
generates `pk*` with coin `s ∈ {0, 1}`, aborts if `s = 1`, constructs the simulated challenge
`C'*` with `k* = -(α₁ h'* + α₃) / α₂`, and executes `B₁`'s decryption oracle (`main.tex:698-703`),
which rejects whenever `α₁ h' + α₂ k + α₃ = 0 (mod p)`. -/
noncomputable def paperInd1ReductionOnAttack (B : SymmetricBilinearGroup)
    (M : Type) [AddCommGroup M] [DecidableEq M]
    (H : B.G → M → ZMod B.p) (H₁ : B.GT → B.G → M) (m0 m1 : M) :
    WDBDHI3Distinguisher B :=
  fun g _A_neg1 _A1 _A2 B_elem Q => do
    let α0 ← $ᵗ (ZMod B.p)ˣ
    let α1 ← $ᵗ ZMod B.p
    let α2 ← $ᵗ (ZMod B.p)ˣ
    let α3 ← $ᵗ ZMod B.p
    let _β1 ← $ᵗ ZMod B.p
    let _β2 ← $ᵗ ZMod B.p
    let _β3 ← $ᵗ ZMod B.p
    let s ← $ᵗ Bool
    if s then
      -- Abort branch (s_{i*} = 1, main.tex:711): output false
      pure false
    else
      let δ ← $ᵗ Bool
      let η ← $ᵗ ZMod B.p
      let c1Star := (α0 : ZMod B.p) • B_elem
      let c3Star := H₁ Q c1Star + (if δ then m1 else m0)
      let hStar := H c1Star c3Star
      let kStar := -((α1 * hStar + α3) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p))
      let c5Star := η • g
      let c6Star := H₁ Q c5Star
      -- Run `ind1PreCcaAttack` phase 2 against `B₁`'s decryption oracle:
      if c1Star = c5Star then
        let δ' := decide (c3Star + c6Star ≠ m0)
        pure (decide (δ' = δ))
      else
        -- `cTilde` reuses `(kStar, c1Star, c3Star)` so `h' = hStar`:
        let denom := α1 * H c1Star c3Star + (α2 : ZMod B.p) * kStar + α3
        let decRes : Option M :=
          if denom = 0 then none
          else some m0
        let δ' := decide (decRes ≠ some m0)
        pure (decide (δ' = δ))

/-- **Unconditional Refutation of Section 4.2's Reduction `B₁` (Zero Hardness Assumptions)**:
when run on the valid 1-query adversary `ind1PreCcaAttack` (which achieves IND-1PRE-CCA advantage
`1 / 2`), the paper's Section 4.2 reduction `B₁` has **exact 3-wDBDHI advantage `0`**.
The failure is structural: whenever `c₁'* ≠ c₅'*`, `C̃'` reuses `(k*, c₁'*, c₃'*)` and triggers
`α₁ H(c₁'*, c₃'*) + α₂ k* + α₃ = 0` (`DecErr`) with probability `1` (contradicting the paper's
claim at `main.tex:698` that `DecErr` occurs with probability at most `1 / p`); and when
`c₁'* = c₅'*`, `c₃'* ⊕ c₆'* = m_δ` cancels `H₁(Q, c₁'*)` independently of `Q`. -/
theorem paperInd1ReductionOnAttack_advantage_zero (B : SymmetricBilinearGroup)
    (M : Type) [AddCommGroup M] [DecidableEq M] (xor_self : ∀ m : M, m + m = 0)
    (H : B.G → M → ZMod B.p) (H₁ : B.GT → B.G → M) (m0 m1 : M) :
    wdbdhi3FixedAdvantage B (paperInd1ReductionOnAttack B M H H₁ m0 m1) = 0 := by
  refine wdbdhi3FixedAdvantage_eq_zero_of_indep B _ fun g _A_neg1 _A1 _A2 B_elem q1 q2 => ?_
  dsimp only [paperInd1ReductionOnAttack]
  refine eval_bind_congr _ _ _ fun α0 => eval_bind_congr _ _ _ fun α1 =>
    eval_bind_congr _ _ _ fun α2 => eval_bind_congr _ _ _ fun α3 =>
    eval_bind_congr _ _ _ fun _β1 => eval_bind_congr _ _ _ fun _β2 =>
    eval_bind_congr _ _ _ fun _β3 => eval_bind_congr _ _ _ fun s => ?_
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine eval_bind_congr _ _ _ fun δ => eval_bind_congr _ _ _ fun η => ?_
    have hinv : (α2 : ZMod B.p) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) = 1 := by
      exact_mod_cast α2.mul_inv
    have hden (q : B.GT) :
        α1 * H ((α0 : ZMod B.p) • B_elem) (H₁ q ((α0 : ZMod B.p) • B_elem) +
          if δ then m1 else m0) +
        (α2 : ZMod B.p) * -((α1 * H ((α0 : ZMod B.p) • B_elem)
          (H₁ q ((α0 : ZMod B.p) • B_elem) + if δ then m1 else m0) + α3) *
          ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) + α3 = 0 := by
      set hv := H ((α0 : ZMod B.p) • B_elem)
        (H₁ q ((α0 : ZMod B.p) • B_elem) + if δ then m1 else m0)
      calc
        α1 * hv + (α2 : ZMod B.p) * -((α1 * hv + α3) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) + α3
            = (α1 * hv + α3) *
                (1 - (α2 : ZMod B.p) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) := by ring
        _ = 0 := by rw [hinv, sub_self, mul_zero]
    by_cases h15 : (α0 : ZMod B.p) • B_elem = η • g
    · simp only [h15, ↓reduceIte]
      have hrec (q : B.GT) :
          H₁ q (η • g) + (if δ then m1 else m0) + H₁ q (η • g) =
            if δ then m1 else m0 := by
        rw [add_comm (H₁ q (η • g)), add_assoc, xor_self, add_zero]
      rw [hrec q1, hrec q2]
    · simp only [h15, ↓reduceIte, hden q1, hden q2]
  · rfl

/-- For every prime `p ≥ 7`, the Section 4.2 lower bound `1 / (2e) - 1 / p` is strictly positive,
so `paperInd1ReductionOnAttack_advantage_zero` (`0`) strictly violates Theorem 4.2's inequality
(`main.tex:665`) unconditionally. -/
theorem paperInd1Reduction_violates_bound {p : ℕ} (hp : 7 ≤ p) :
    (0 : ℝ) < (1 / 2 : ℝ) / (Real.exp 1 * (1 + (0 : ℕ))) - (1 : ℕ) / (p : ℝ) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpR : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  simp only [Nat.cast_zero, add_zero, mul_one, Nat.cast_one]
  have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hpR
  have h2 : (1 / 2 : ℝ) / 2.7182818286 < (1 / 2 : ℝ) / Real.exp 1 :=
    div_lt_div_of_pos_left (by norm_num) he_pos he
  linarith

/-- **Unconditional Algebraic Disproof of `c₇*` Well-Formedness in Section 4.1
(`main.tex:622, 641-645`)**:
in Section 4.1, the reduction defines `k* = -(α₁ h* + α₃) / α₂` (cancelling `A₁` for `h*`, not
`h'*`) and sets `c₇* = (β₁ h'* + β₂ k* + β₃) • B`. With `r* = b / a²`, `c₇*` equals the required
value `r* • (h'* • u + k* • v + w)` if and only if `α₁ · (h'* - h*) · b = 0 (mod p)`.
Whenever `α₁ ≠ 0`, `h'* ≠ h*`, and `b ≠ 0`, `c₇*` is malformed and fails `(Eq. 4)`. -/
theorem paperInd2Challenge_c7_eq_iff (B : SymmetricBilinearGroup)
    (a : (ZMod B.p)ˣ) (b : ZMod B.p) (α1 : ZMod B.p) (α2 : (ZMod B.p)ˣ)
    (α3 β1 β2 β3 hStar hPrimeStar : ZMod B.p) :
    let A1 : B.G := (a : ZMod B.p) • B.g
    let A2 : B.G := ((a : ZMod B.p) ^ 2) • B.g
    let B_elem : B.G := b • B.g
    let u : B.G := α1 • A1 + β1 • A2
    let v : B.G := (α2 : ZMod B.p) • A1 + β2 • A2
    let w : B.G := α3 • A1 + β3 • A2
    let kStar : ZMod B.p := -((α1 * hStar + α3) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p))
    let rStar : ZMod B.p :=
      b * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p))
    let c7Star : B.G := (β1 * hPrimeStar + β2 * kStar + β3) • B_elem
    c7Star = rStar • (hPrimeStar • u + kStar • v + w) ↔
      α1 * (hPrimeStar - hStar) * b = 0 := by
  have : Fact B.p.Prime := ⟨B.prime_p⟩
  dsimp only
  have hinv_a : (a : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) = 1 := by
    exact_mod_cast a.mul_inv
  have hinv_α2 : (α2 : ZMod B.p) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) = 1 := by
    exact_mod_cast α2.mul_inv
  set kStar := -((α1 * hStar + α3) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p))
  set rStar := b * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p))
  have hlhs :
      (β1 * hPrimeStar + β2 * kStar + β3) • (b • B.g) =
        ((β1 * hPrimeStar + β2 * kStar + β3) * b) • B.g := by
    rw [smul_smul]
  have hrhs :
      rStar • (hPrimeStar • (α1 • ((a : ZMod B.p) • B.g) + β1 • (((a : ZMod B.p) ^ 2) • B.g)) +
        kStar • ((α2 : ZMod B.p) • ((a : ZMod B.p) • B.g) + β2 • (((a : ZMod B.p) ^ 2) • B.g)) +
        (α3 • ((a : ZMod B.p) • B.g) + β3 • (((a : ZMod B.p) ^ 2) • B.g))) =
      ((β1 * hPrimeStar + β2 * kStar + β3) * b +
        α1 * (hPrimeStar - hStar) * b * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) • B.g := by
    simp only [smul_smul, ← add_smul]
    congr 1
    have hk : (α2 : ZMod B.p) * kStar = -(α1 * hStar + α3) := by
      dsimp only [kStar]
      calc
        (α2 : ZMod B.p) * -((α1 * hStar + α3) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p))
            = -(α1 * hStar + α3) *
                ((α2 : ZMod B.p) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) := by ring
        _ = -(α1 * hStar + α3) := by rw [hinv_α2, mul_one]
    have ha1 : rStar * (a : ZMod B.p) = b * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) := by
      dsimp only [rStar]
      calc
        b * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) *
            (a : ZMod B.p)
            = b * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) *
                ((a : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) := by ring
        _ = b * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) := by rw [hinv_a, mul_one]
    have ha2 : rStar * ((a : ZMod B.p) ^ 2) = b := by
      dsimp only [rStar]
      calc
        b * (((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) *
            ((a : ZMod B.p) ^ 2)
            = b * ((a : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) *
                ((a : ZMod B.p) * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) := by ring
        _ = b := by rw [hinv_a, mul_one, mul_one]
    calc
      rStar * (hPrimeStar * (α1 * (a : ZMod B.p) + β1 * (a : ZMod B.p) ^ 2) +
          kStar * ((α2 : ZMod B.p) * (a : ZMod B.p) + β2 * (a : ZMod B.p) ^ 2) +
          (α3 * (a : ZMod B.p) + β3 * (a : ZMod B.p) ^ 2))
          = (β1 * hPrimeStar + β2 * kStar + β3) * (rStar * (a : ZMod B.p) ^ 2) +
              (α1 * hPrimeStar + (α2 : ZMod B.p) * kStar + α3) *
                (rStar * (a : ZMod B.p)) := by ring
      _ = (β1 * hPrimeStar + β2 * kStar + β3) * b +
            α1 * (hPrimeStar - hStar) * b * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) := by
          rw [ha2, ha1, hk]; ring
  rw [hlhs, hrhs]
  constructor
  · intro hEq
    have hcoeff := B.smul_g_injective hEq
    have hzero : α1 * (hPrimeStar - hStar) * b * ((a⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) = 0 := by
      linear_combination -hcoeff
    exact (mul_eq_zero.mp hzero).resolve_right (a⁻¹).ne_zero
  · intro hz
    rw [hz, zero_mul, add_zero]

/-- Exact Section 4.1 reduction `B₂` (`main.tex:548-656`) executed against the zero-decryption
adversary `ind2PreCcaAttackCorrupt`: on the non-aborting coin assignment `s_{i*} = 0`,
`s_j = '-'`, the re-encryption oracle query on `C̃` (with `c₈` mutated) triggers
`α₁ H(c₁*, c₅*) + α₂ k* + α₃ = 0` (`ReEErr`) with probability `1` and returns `none`. -/
noncomputable def paperInd2ReductionOnCorruptAttack (B : SymmetricBilinearGroup)
    (M : Type) [AddCommGroup M] [DecidableEq M]
    (H : B.G → M → ZMod B.p) (H₁ : B.GT → B.G → M) (m0 m1 : M) :
    WDBDHI3Distinguisher B :=
  fun _g _A_neg1 _A1 _A2 B_elem Q => do
    let α0 ← $ᵗ (ZMod B.p)ˣ
    let α1 ← $ᵗ ZMod B.p
    let α2 ← $ᵗ (ZMod B.p)ˣ
    let α3 ← $ᵗ ZMod B.p
    let sI ← $ᵗ Fin 3
    let sJ ← $ᵗ Fin 3
    -- Non-aborting coins for target `i*` (`sI = 0`) and corrupted `j` (`sJ = 2` stands for `'-'`)
    if sI ≠ 0 || sJ ≠ 2 then
      pure false
    else
      let δ ← $ᵗ Bool
      let t ← $ᵗ ZMod B.p
      let xI3 ← $ᵗ ZMod B.p
      let c1Star := (α0 : ZMod B.p) • B_elem
      let g1gn_t := (t * xI3 ^ 2) • B.Z
      let c5Star := H₁ Q c1Star + (if δ then m1 else m0) + H₁ g1gn_t c1Star
      let hStar := H c1Star c5Star
      let kStar := -((α1 * hStar + α3) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p))
      -- `O_re` in branch `(s_i = 0 ∧ s_j = '-')` (`main.tex:584-594`) divides by
      -- `α₁ H(c₁*, c₅*) + α₂ k* + α₃`, which vanishes identically:
      let denom := α1 * H c1Star c5Star + (α2 : ZMod B.p) * kStar + α3
      let reRes : Option M := if denom = 0 then none else some m0
      let δ' := match reRes with
        | none => false
        | some mRec => decide (mRec ≠ m0)
      pure (decide (δ' = δ))

/-- **Unconditional Refutation of Section 4.1's Reduction `B₂` (Zero Hardness Assumptions)**:
when run on `ind2PreCcaAttackCorrupt`, the paper's Section 4.1 reduction `B₂` has exact 3-wDBDHI
advantage `0` because `α₁ H(c₁*, c₅*) + α₂ k* + α₃ = 0` (`ReEErr`) triggers with probability `1`.
-/
theorem paperInd2ReductionOnCorruptAttack_advantage_zero (B : SymmetricBilinearGroup)
    (M : Type) [AddCommGroup M] [DecidableEq M]
    (H : B.G → M → ZMod B.p) (H₁ : B.GT → B.G → M) (m0 m1 : M) :
    wdbdhi3FixedAdvantage B (paperInd2ReductionOnCorruptAttack B M H H₁ m0 m1) = 0 := by
  refine wdbdhi3FixedAdvantage_eq_zero_of_indep B _ fun _g _A_neg1 _A1 _A2 B_elem q1 q2 => ?_
  dsimp only [paperInd2ReductionOnCorruptAttack]
  refine eval_bind_congr _ _ _ fun α0 => eval_bind_congr _ _ _ fun α1 =>
    eval_bind_congr _ _ _ fun α2 => eval_bind_congr _ _ _ fun α3 =>
    eval_bind_congr _ _ _ fun sI => eval_bind_congr _ _ _ fun sJ => ?_
  by_cases habort : (sI ≠ 0 || sJ ≠ 2) = true
  · simp only [habort, ite_true]
  · simp only [habort]
    refine eval_bind_congr _ _ _ fun δ => eval_bind_congr _ _ _ fun t =>
      eval_bind_congr _ _ _ fun xI3 => ?_
    have hinv : (α2 : ZMod B.p) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p) = 1 := by
      exact_mod_cast α2.mul_inv
    have hden (q : B.GT) :
        let c1Star := (α0 : ZMod B.p) • B_elem
        let c5Star := H₁ q c1Star + (if δ then m1 else m0) + H₁ ((t * xI3 ^ 2) • B.Z) c1Star
        let hStar := H c1Star c5Star
        α1 * hStar + (α2 : ZMod B.p) * -((α1 * hStar + α3) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) +
          α3 = 0 := by
      dsimp only
      set hv := H ((α0 : ZMod B.p) • B_elem)
        (H₁ q ((α0 : ZMod B.p) • B_elem) + (if δ then m1 else m0) +
          H₁ ((t * xI3 ^ 2) • B.Z) ((α0 : ZMod B.p) • B_elem))
      calc
        α1 * hv + (α2 : ZMod B.p) * -((α1 * hv + α3) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) + α3
            = (α1 * hv + α3) *
                (1 - (α2 : ZMod B.p) * ((α2⁻¹ : (ZMod B.p)ˣ) : ZMod B.p)) := by ring
        _ = 0 := by rw [hinv, sub_self, mul_zero]
    simp only [hden q1, hden q2, ↓reduceIte]

/-! ### Coron Optimization Discrepancy Note (`main.tex:651`) -/

/-- **True Coron Maximizer**: for every `N : ℕ`, setting `θ = 1 / (2 * (1 + N))` gives
`(1 - 2 * θ) ^ N * θ ≥ 1 / (2 * e * (1 + N))`. -/
theorem coron_true_maximizer_bound (N : ℕ) :
    let θ : ℝ := 1 / (2 * (1 + (N : ℝ)))
    1 / (2 * Real.exp 1 * (1 + (N : ℝ))) ≤ (1 - 2 * θ) ^ N * θ := by
  intro θ
  have hNpos : (0 : ℝ) < 1 + (N : ℝ) := by positivity
  have h1 : 1 - 2 * θ = (N : ℝ) / (1 + (N : ℝ)) := by
    dsimp only [θ]
    field_simp
    ring
  rw [h1]
  cases N with
  | zero =>
      dsimp only [θ]
      simp only [Nat.cast_zero, add_zero, zero_div, pow_zero, one_mul, mul_one]
      have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
      have hpos : (0 : ℝ) < 2 := by norm_num
      exact one_div_le_one_div_of_le hpos (by linarith)
  | succ k =>
      have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hbase : ((k + 1 : ℕ) : ℝ) / (1 + ((k + 1 : ℕ) : ℝ)) =
          (1 + 1 / ((k + 1 : ℕ) : ℝ))⁻¹ := by
        field_simp
        ring
      rw [hbase, inv_pow]
      have hexp : (1 + 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) ≤ Real.exp 1 := by
        have hle := Real.add_one_le_exp (1 / ((k + 1 : ℕ) : ℝ))
        have hnonneg : (0 : ℝ) ≤ 1 + 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        calc
          (1 + 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1)
              ≤ (Real.exp (1 / ((k + 1 : ℕ) : ℝ))) ^ (k + 1) := by
                gcongr
                linarith
          _ = Real.exp (((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))) := by
                rw [← Real.exp_nat_mul]
          _ = Real.exp 1 := by
                congr 1
                field_simp
      have hpow_pos : (0 : ℝ) < (1 + 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by positivity
      have hinv : (Real.exp 1)⁻¹ ≤ ((1 + 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1))⁻¹ :=
        inv_anti₀ hpow_pos hexp
      dsimp only [θ]
      calc
        1 / (2 * Real.exp 1 * (1 + ((k + 1 : ℕ) : ℝ)))
            = (Real.exp 1)⁻¹ * (1 / (2 * (1 + ((k + 1 : ℕ) : ℝ)))) := by
              field_simp
        _ ≤ ((1 + 1 / ((k + 1 : ℕ) : ℝ)) ^ (k + 1))⁻¹ *
              (1 / (2 * (1 + ((k + 1 : ℕ) : ℝ)))) := by
              gcongr

/-- **Counterexample to the Paper's Coron Formula (`main.tex:651`)**:
at `N = q_sk + q_rk = 3`, the paper's stated `θ_opt = N / (2 * (1 + N)) = 3 / 8` yields
`(1 - 2 * θ_opt) ^ 3 * θ_opt = 3 / 512`, which is strictly smaller than the stated lower bound
`1 / (2 * e * (1 + 3))`. -/
theorem coron_paper_formula_counterexample :
    let N : ℕ := 3
    let θ_paper : ℝ := (N : ℝ) / (2 * (1 + (N : ℝ)))
    (1 - 2 * θ_paper) ^ N * θ_paper < 1 / (2 * Real.exp 1 * (1 + (N : ℝ))) := by
  dsimp only
  simp only [Nat.cast_ofNat]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h1 : (1 - 2 * ((3 : ℝ) / (2 * (1 + 3)))) ^ 3 * ((3 : ℝ) / (2 * (1 + 3))) = 3 / 512 := by
    norm_num
  rw [h1]
  have h2 : (1 : ℝ) / (2 * 2.7182818286 * (1 + 3)) < 1 / (2 * Real.exp 1 * (1 + 3)) := by
    refine one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

end Papers.arxiv_2410_08120

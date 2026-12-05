module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennady Khalimov, Yevgen Kotukh, Maksym
   Kolisnyk, Svitlana Khalimova, Oleksandr Sievierinov, "SIGNLINE: Digital signature scheme
   based on linear equations cryptosystem", arXiv:2405.16227, https://arxiv.org/abs/2405.16227.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16227.Defs
public import Papers.arxiv_2405_16227.LogarithmicSignature
public import Papers.arxiv_2405_16227.SchemeCorrectness
public import CslibFrontier.Languages.Probabilistic.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Probability.PMF.Support
import Mathlib.Tactic.Linarith

/-!
# Cryptanalysis of SIGNLINE and Parameter Accounting (`arXiv:2405.16227` §3.3–§3.4)

This module formally refutes the core security claims of §3.3 (`paper.md:309–331`) and audits the
parameter/cost tables of §3.4 (`paper.md:104–113, 344–476`) strictly under standard Lean axioms:

1. **General public-key equation decoupling (`verifyD_eq_iff_publicSum_eq_publicTarget`)**:
   defining the publicly computable arrays `P_p := γ_p + λ_p` and target vector
   `Y := A_L⁻¹ (v + A_{K-L} P_{K-L}(h(x, v)))` from `(pk, x, v)` alone, the verification condition
   `D(R) = v` decouples into `L` independent single-array equations `P_p(R_p) = Y_p` (`p ∈ I_L`).
   Even for arbitrary black-box logarithmic signatures, this reduces search complexity from the
   claimed `2 ^ (L * m)` (`paper.md:330`) to `L * 2 ^ m` (`decoupled_search_cost_lt_claimed`).
2. **Deterministic zero-query universal forgery for type `(2, …, 2)` SIGNLINE (`forgeType2`,
   `eval_eufCma_type2Forger`)**: using only the public key `(γ, λ)`, the attacker recovers each
   affine `𝔽₂`-linear map `P_p` and produces the exact legitimate signature `signDet` on any
   message `x` and session key `v`, breaking `Cslib.Crypto.Signature.Scheme.eufCmaExperiment`
   with `0` signing queries and success probability `1`.
3. **Deterministic zero-query universal forgery for Step-1 type `(4, …, 4)` SIGNLINE
   (`forgeType4`, `eval_eufCma_type4Forger`)**: because every Step-1 array `step1Type4` has
   `BlockSumZero` and `P_p = β_p + (t_p + τ_p)` preserves `BlockSumZero`, the same zero-query
   linear-algebraic attack produces the exact legitimate signature `signDet` and breaks EUF-CMA
   with success probability `1` for every Step-1 type `(4, …, 4)` key.
4. **Parameter and cost accounting (§3.4 Tables 1–6)**: exact bit/byte formulas showing where
   Tables 1–6 agree and where concrete arithmetic discrepancies occur (`type2_key_storage_bytes`,
   `type2_key_storage_bytes_gt_table3`, `signature_bits_gt_table5`, `table1_row32_discrepancy`,
   `table2_grid_size_discrepancy`; `paper.md:109, 352–354, 367, 408`).
-/

public section

namespace Papers.arxiv_2405_16227

open Cslib Cslib.Crypto

/-! ### Refutation 1: General Public-Key Equation Decoupling (§3.3, `paper.md:316–330`) -/

section PublicSum

variable {F I : Type*} {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}

/-- Publicly computable combined array `P_p := γ_p + λ_p` (entrywise XOR of the two public keys,
requiring zero secret information). -/
def publicSum [Add F] (pk : PublicKey F I s r) (p : I) : BlockArray F (s p) (r p) :=
  pk.gamma p + pk.lambda p

/-- Entrywise identity `P_p = shiftBlocks (t_p + τ_p) β_p` for any key pair derived from `sk`. -/
theorem publicSum_eq_shiftBlocks [AddCommGroup F] [Module (ZMod 2) F] (sk : SecretKey F I s r)
    (p : I) :
    publicSum sk.toPublicKey p = shiftBlocks (sk.tShift p + sk.tauShift p) (sk.beta p) := by
  ext j i
  simp only [publicSum, BlockArray.add_entry, SecretKey.toPublicKey_gamma_entry,
    SecretKey.toPublicKey_lambda_entry, shiftBlocks_entry, Pi.add_apply]
  calc
    (sk.beta p).entry j i + sk.tShift p j + (sk.alpha p).entry j i +
        ((sk.alpha p).entry j i + sk.tauShift p j)
      = (sk.beta p).entry j i + (sk.tShift p j + sk.tauShift p j) +
          ((sk.alpha p).entry j i + (sk.alpha p).entry j i) := by abel
    _ = (sk.beta p).entry j i + (sk.tShift p j + sk.tauShift p j) := by
          rw [add_self_zmod2, add_zero]

/-- Evaluation of `publicSum` equals `γ_p(R_p) + λ_p(R_p)`. -/
theorem eval_publicSum [AddCommMonoid F] (pk : PublicKey F I s r) (p : I)
    (R : ArrayInput (s p) (r p)) :
    (publicSum pk p).eval R = (pk.gamma p).eval R + (pk.lambda p).eval R := by
  simp [publicSum, BlockArray.eval_add]

end PublicSum

section Decoupling

variable {F M I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F]
variable {L : ℕ} (spec : LinearSystemSpec I L)
variable {s : I → ℕ} {r : (p : I) → Fin (s p) → ℕ}

/-- Every public combined array `P_p = γ_p + λ_p` of a valid key pair is itself a bijective
logarithmic signature. -/
theorem publicSum_isLogSignature {sk : SecretKey F I s r} (hvalid : sk.IsValid spec) (p : I) :
    (publicSum sk.toPublicKey p).IsLogSignature := by
  rw [publicSum_eq_shiftBlocks]
  exact shiftBlocks_isLogSignature _ (hvalid.beta_isLogSig p)

/-- Publicly computable target vector `Y := A_L⁻¹ (v + A_{K-L} P_{K-L}(h(x, v)))` depending
**only** on `(pk, x, v)` and zero secret parameters. -/
noncomputable def publicTarget (h : HashFn F M I spec s r) (pk : PublicKey F I s r)
    (x : M) (v : Fin L → F) : Fin L → F :=
  linApply spec.depMatrix⁻¹
    (v + linApply spec.freeMatrix (fun p ↦ (publicSum pk p.1).eval (h x v p)))

/-- `verifyD` equals `linApply spec.eqMatrix` applied directly to `publicSum`. -/
theorem verifyD_eq_linApply_publicSum (pk : PublicKey F I s r) (R : SignatureTuple I s r) :
    verifyD spec pk R = linApply spec.eqMatrix (fun p ↦ (publicSum pk p).eval (R p)) := by
  rw [verifyD_eq, verifyW_eq, verifyV_eq, ← linApply_add]
  congr 1
  funext p
  exact (eval_publicSum pk p (R p)).symm

/-- **Refutation of §3.3 coupled-search security (`paper.md:316–330`)**:
for ANY public key `pk`, ANY message `x`, ANY session key `v`, and ANY candidate signature `R`
matching the hash on free indices (`spec.freePart R = h x v`), the `L` verification equations
`D_l(R) = v_l` decouple completely into `L` independent single-array equations
`P_p(R_p) = Y_p(pk, x, v)` computable solely from `pk`. -/
theorem verifyD_eq_iff_publicSum_eq_publicTarget (h : HashFn F M I spec s r)
    (pk : PublicKey F I s r) (x : M) (v : Fin L → F) (R : SignatureTuple I s r)
    (hfree : spec.freePart R = h x v) :
    verifyD spec pk R = v ↔
      ∀ l : Fin L,
        (publicSum pk (spec.depIdx l)).eval (R (spec.depIdx l)) =
          publicTarget spec h pk x v l := by
  rw [verifyD_eq_linApply_publicSum, spec.linApply_eq_iff, funext_iff]
  refine forall_congr' fun l ↦ ?_
  have hpart :
      spec.freePart (fun p ↦ (publicSum pk p).eval (R p)) =
        fun p ↦ (publicSum pk p.1).eval (h x v p) := by
    funext p
    have hp : R p.1 = h x v p := by
      rw [← LinearSystemSpec.freePart_apply spec R p]
      exact congrFun hfree p
    simp [LinearSystemSpec.freePart_apply, hp]
  rw [LinearSystemSpec.depPart_apply, hpart, publicTarget]

end Decoupling

/-- **Black-box complexity refutation (`paper.md:330`, Table 2 `paper.md:350–356`)**:
even without exploiting affine linearity, decoupled inversion tests at most `L * 2 ^ m` single-array
inputs, which is strictly below the claimed `2 ^ (L * m)` for all `L ≥ 2` and `m ≥ 2` (covering
every parameter set in Table 2). -/
theorem decoupled_search_cost_lt_claimed {L m : ℕ} (hL : 2 ≤ L) (hm : 2 ≤ m) :
    L * 2 ^ m < 2 ^ (L * m) := by
  have hpow : 2 ^ (L * m) = 2 ^ ((L - 1) * m) * 2 ^ m := by
    rw [← pow_add]
    congr 1
    have hL1 : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL1]
    ring
  rw [hpow]
  have hlt : L < 2 ^ ((L - 1) * m) := by
    have hstep : ∀ k : ℕ, 1 ≤ k → k + 1 < 2 ^ (2 * k) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ j _ ih =>
        have hpow' : 2 ^ (2 * (j + 1)) = 4 * 2 ^ (2 * j) := by
          rw [show 2 * (j + 1) = 2 * j + 2 from by omega, pow_add]
          ring
        rw [hpow']
        omega
    have hbase : L < 2 ^ (2 * (L - 1)) := by
      have h1 : 1 ≤ L - 1 := by omega
      have h := hstep (L - 1) h1
      have heq : (L - 1) + 1 = L := by omega
      rwa [heq] at h
    have hexp : 2 * (L - 1) ≤ (L - 1) * m := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left (L - 1) hm
    exact lt_of_lt_of_le hbase (Nat.pow_le_pow_right (by omega) hexp)
  exact Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos m)

/-! ### Refutation 2: Deterministic Zero-Query Universal Forgery for Type `(2, …, 2)` SIGNLINE -/

section Type2Forgery

variable {F M I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F]
variable {L m : ℕ} (spec : LinearSystemSpec I L)

/-- Public-key-only deterministic universal forgery algorithm for type `(2, …, 2)` SIGNLINE
(Tables 3–6 / `paper.md:359`): uses **only** `pk = (γ, λ)` to invert the affine `𝔽₂`-linear maps
`P_p = γ_p + λ_p` on the decoupled public targets `Y_l(pk, x, v)`. -/
noncomputable def forgeType2 (h : HashFn F M I spec (fun _ ↦ m) (fun _ _ ↦ 2))
    (pk : PublicKey F I (fun _ ↦ m) (fun _ _ ↦ 2)) (x : M) (v : Fin L → F) :
    SignatureTuple I (fun _ ↦ m) (fun _ _ ↦ 2) := by
  classical
  let rFree := h x v
  let target := publicTarget spec h pk x v
  let rDep : (l : Fin L) → ArrayInput m (fun _ ↦ 2) := fun l ↦
    let P := publicSum pk (spec.depIdx l)
    if hP : P.IsLogSignature then
      (inputToBits2 m).symm ((type2LinEquiv P hP).symm (target l + type2Offset P))
    else
      fun _ ↦ 0
  exact spec.combine rDep rFree

/-- **Exact signer equivalence (`forgeType2 = signDet`)**:
for every valid type `(2, …, 2)` secret key `sk` (satisfying every standing hypothesis of §3.2),
every message `x`, and every session key `v`, the public-key-only forgery `forgeType2` outputs
the **exact same signature** as the legitimate secret-key signer `signDet`. -/
theorem forgeType2_eq_signDet (h : HashFn F M I spec (fun _ ↦ m) (fun _ _ ↦ 2))
    {sk : SecretKey F I (fun _ ↦ m) (fun _ _ ↦ 2)} (hvalid : sk.IsValid spec)
    (x : M) (v : Fin L → F) :
    forgeType2 spec h sk.toPublicKey x v =
      signDet spec h sk hvalid.beta_isLogSig x v := by
  set R_forge := forgeType2 spec h sk.toPublicKey x v
  set R_honest := signDet spec h sk hvalid.beta_isLogSig x v
  have hfree_f : spec.freePart R_forge = h x v := by
    simp [R_forge, forgeType2]
  have hfree_h : spec.freePart R_honest = h x v := signDet_freePart spec h sk _ x v
  have hD_f : verifyD spec sk.toPublicKey R_forge = v := by
    rw [verifyD_eq_iff_publicSum_eq_publicTarget spec h sk.toPublicKey x v R_forge hfree_f]
    intro l
    have hP : (publicSum sk.toPublicKey (spec.depIdx l)).IsLogSignature :=
      publicSum_isLogSignature spec hvalid (spec.depIdx l)
    have hRl : R_forge (spec.depIdx l) =
        (publicSum sk.toPublicKey (spec.depIdx l)).factor hP
          (publicTarget spec h sk.toPublicKey x v l) := by
      rw [factor_type2_eq_affine_inv]
      simp [R_forge, forgeType2, hP]
    rw [hRl, BlockArray.eval_factor]
  have hD_h : verifyD spec sk.toPublicKey R_honest = v := verifyD_signDet spec h hvalid x v
  have hdep_eq : spec.depPart R_forge = spec.depPart R_honest := by
    funext l
    rw [LinearSystemSpec.depPart_apply, LinearSystemSpec.depPart_apply]
    have htarget_f := (verifyD_eq_iff_publicSum_eq_publicTarget spec h sk.toPublicKey x v R_forge
      hfree_f).mp hD_f l
    have htarget_h := (verifyD_eq_iff_publicSum_eq_publicTarget spec h sk.toPublicKey x v R_honest
      hfree_h).mp hD_h l
    have hP := publicSum_isLogSignature spec hvalid (spec.depIdx l)
    exact ((BlockArray.isLogSignature_iff _).mp hP).1 (htarget_f.trans htarget_h.symm)
  rw [← spec.combine_depPart_freePart R_forge, ← spec.combine_depPart_freePart R_honest,
    hdep_eq, hfree_f, hfree_h]

/-- **Deterministic universal forgery acceptance (type `(2, …, 2)`)**:
`forgeType2` produces a verifying signature on **every** message `x` and session key `v` using
only `pk`. -/
theorem verify_forgeType2 (h : HashFn F M I spec (fun _ ↦ m) (fun _ _ ↦ 2))
    {sk : SecretKey F I (fun _ ↦ m) (fun _ _ ↦ 2)} (hvalid : sk.IsValid spec)
    (x : M) (v : Fin L → F) :
    verify spec h sk.toPublicKey x (forgeType2 spec h sk.toPublicKey x v) = true := by
  rw [forgeType2_eq_signDet spec h hvalid x v]
  exact verify_signDet spec h hvalid x v

end Type2Forgery

/-- Zero-query `Cslib.Crypto.Signature.Forger` for type `(2, …, 2)` SIGNLINE outputting a valid
forgery on an arbitrary target message `msg`. -/
noncomputable def type2Forger {F M I : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module (ZMod 2) F] {L m : ℕ}
    (spec : LinearSystemSpec I L)
    (h : HashFn F M I spec (fun _ ↦ m) (fun _ _ ↦ 2)) (msg : M) (v₀ : Fin L → F) :
    Signature.Forger (PublicKey F I (fun _ ↦ m) (fun _ _ ↦ 2)) M
      (SignatureTuple I (fun _ ↦ m) (fun _ _ ↦ 2)) :=
  fun pk ↦ pure (msg, forgeType2 spec h pk msg v₀)

/-- `type2Forger` makes **zero** signing oracle queries. -/
theorem type2Forger_isQueryBounded {F M I : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module (ZMod 2) F] {L m : ℕ}
    (spec : LinearSystemSpec I L)
    (h : HashFn F M I spec (fun _ ↦ m) (fun _ _ ↦ 2)) (msg : M) (v₀ : Fin L → F)
    (pk : PublicKey F I (fun _ ↦ m) (fun _ _ ↦ 2)) :
    (type2Forger spec h msg v₀ pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ _

private theorem pmf_map_eq_pure_of_support {α β : Type*} (p : PMF α) (f : α → β) (b : β)
    (h : ∀ a ∈ p.support, f a = b) : p.map f = PMF.pure b := by
  have hmap : p.map f = p.map (fun _ ↦ b) := by
    ext y
    simp only [PMF.map_apply]
    refine tsum_congr fun a ↦ ?_
    by_cases ha : a ∈ p.support
    · rw [h a ha]
    · rw [PMF.mem_support_iff, not_not] at ha
      simp [ha]
  exact hmap.trans (PMF.map_const p b)

/-- **Total EUF-CMA break of type `(2, …, 2)` SIGNLINE (`paper.md:309–331, 359`)**:
the zero-query public-key forger `type2Forger` wins `Cslib.Crypto.Signature.Scheme.eufCmaExperiment`
with exact output distribution `PMF.pure true` (success probability `1`). -/
theorem eval_eufCma_type2Forger {F M I : Type} [Fintype F] [Nonempty F] [Fintype I]
    [DecidableEq I] [DecidableEq M] [AddCommGroup F] [Module (ZMod 2) F] {L m : ℕ}
    (spec : LinearSystemSpec I L)
    (h : HashFn F M I spec (fun _ ↦ m) (fun _ _ ↦ 2))
    (keyGen : ProbComp
      (PublicKey F I (fun _ ↦ m) (fun _ _ ↦ 2) ×
        { sk : SecretKey F I (fun _ ↦ m) (fun _ _ ↦ 2) // sk.IsValid spec }))
    (hsupp : ∀ keys ∈ (ProbComp.eval keyGen).support, keys.1 = keys.2.1.toPublicKey)
    (msg : M) (v₀ : Fin L → F) :
    ProbComp.eval
        ((signlineScheme spec h keyGen).eufCmaExperiment (type2Forger spec h msg v₀)) =
      PMF.pure true := by
  let _ : Inhabited (SignatureTuple I (fun _ ↦ m) (fun _ _ ↦ 2)) := ⟨fun _ _ ↦ 0⟩
  have hmap :
      ProbComp.eval
          ((signlineScheme spec h keyGen).eufCmaExperiment (type2Forger spec h msg v₀)) =
        (ProbComp.eval keyGen).map (fun keys ↦
          verify spec h keys.1 msg (forgeType2 spec h keys.1 msg v₀)) := by
    simp [Signature.Scheme.eufCmaExperiment, forgeExperiment, signlineScheme_keyGen,
      signlineScheme_verify, type2Forger, ProbOracleComp.runLogWith, StateT.run_pure,
      freshMessage]
  rw [hmap]
  refine pmf_map_eq_pure_of_support _ _ true fun keys hkeys ↦ ?_
  rw [hsupp keys hkeys, verify_forgeType2 spec h keys.2.2 msg v₀]

/-- The EUF-CMA success probability of the zero-query forger `type2Forger` is identically `1`. -/
theorem succProbability_eufCma_type2Forger {F M I : Type} [Fintype F] [Nonempty F] [Fintype I]
    [DecidableEq I] [DecidableEq M] [AddCommGroup F] [Module (ZMod 2) F] {L m : ℕ}
    (spec : LinearSystemSpec I L)
    (h : HashFn F M I spec (fun _ ↦ m) (fun _ _ ↦ 2))
    (keyGen : ProbComp
      (PublicKey F I (fun _ ↦ m) (fun _ _ ↦ 2) ×
        { sk : SecretKey F I (fun _ ↦ m) (fun _ _ ↦ 2) // sk.IsValid spec }))
    (hsupp : ∀ keys ∈ (ProbComp.eval keyGen).support, keys.1 = keys.2.1.toPublicKey)
    (msg : M) (v₀ : Fin L → F) :
    ((signlineScheme spec h keyGen).eufCmaExperiment (type2Forger spec h msg v₀)).succProbability =
      1 := by
  simp [Experiment.succProbability, Game.succProbability,
    eval_eufCma_type2Forger spec h keyGen hsupp msg v₀]

/-! ### Refutation 3: Zero-Query Universal Forgery for Step-1 Type `(4, …, 4)` SIGNLINE -/

/-- Masking cancellation preserves `BlockSumZero`: if `β_p` has zero block sums (in particular
for every Step-1 `step1Type4` array), then `P_p = γ_p + λ_p` also has zero block sums. -/
theorem publicSum_blockSumZero_of_beta {F I : Type*} [AddCommGroup F] [Module (ZMod 2) F] {h₀ : ℕ}
    (sk : SecretKey F I (fun _ ↦ h₀) (fun _ _ ↦ 4)) (p : I) (hzero : BlockSumZero (sk.beta p)) :
    BlockSumZero (publicSum sk.toPublicKey p) := by
  rw [publicSum_eq_shiftBlocks]
  exact shiftBlocks_blockSumZero _ hzero

section Type4Forgery

variable {F M I : Type*} [Fintype I] [DecidableEq I] [AddCommGroup F] [Module (ZMod 2) F]
variable {L h₀ : ℕ} (spec : LinearSystemSpec I L)

/-- Public-key-only deterministic universal forgery algorithm for Step-1 type `(4, …, 4)` SIGNLINE
(`paper.md:73–98, 309–331`): uses **only** `pk = (γ, λ)` to invert the affine `𝔽₂`-linear maps
`P_p = γ_p + λ_p` on the decoupled public targets `Y_l(pk, x, v)`. -/
noncomputable def forgeType4 (h : HashFn F M I spec (fun _ ↦ h₀) (fun _ _ ↦ 4))
    (pk : PublicKey F I (fun _ ↦ h₀) (fun _ _ ↦ 4)) (x : M) (v : Fin L → F) :
    SignatureTuple I (fun _ ↦ h₀) (fun _ _ ↦ 4) := by
  classical
  let rFree := h x v
  let target := publicTarget spec h pk x v
  let rDep : (l : Fin L) → ArrayInput h₀ (fun _ ↦ 4) := fun l ↦
    let P := publicSum pk (spec.depIdx l)
    if hP : BlockSumZero P ∧ P.IsLogSignature then
      (inputToBits4 h₀).symm ((type4LinEquiv P hP.1 hP.2).symm (target l + type4Offset P))
    else
      fun _ ↦ 0
  exact spec.combine rDep rFree

/-- **Exact signer equivalence (`forgeType4 = signDet`)**:
for every valid type `(4, …, 4)` secret key `sk` whose arrays satisfy `BlockSumZero` (in
particular every Step-1 `step1Type4` key produced by `ρ₁`–`ρ₇`), every message `x`, and every
session key `v`, `forgeType4` reproduces the **exact legitimate signature** `signDet` from `pk`
alone. -/
theorem forgeType4_eq_signDet (h : HashFn F M I spec (fun _ ↦ h₀) (fun _ _ ↦ 4))
    {sk : SecretKey F I (fun _ ↦ h₀) (fun _ _ ↦ 4)} (hvalid : sk.IsValid spec)
    (hzero : ∀ p, BlockSumZero (sk.beta p)) (x : M) (v : Fin L → F) :
    forgeType4 spec h sk.toPublicKey x v =
      signDet spec h sk hvalid.beta_isLogSig x v := by
  set R_forge := forgeType4 spec h sk.toPublicKey x v
  set R_honest := signDet spec h sk hvalid.beta_isLogSig x v
  have hfree_f : spec.freePart R_forge = h x v := by
    simp [R_forge, forgeType4]
  have hfree_h : spec.freePart R_honest = h x v := signDet_freePart spec h sk _ x v
  have hD_f : verifyD spec sk.toPublicKey R_forge = v := by
    rw [verifyD_eq_iff_publicSum_eq_publicTarget spec h sk.toPublicKey x v R_forge hfree_f]
    intro l
    have hP : BlockSumZero (publicSum sk.toPublicKey (spec.depIdx l)) ∧
        (publicSum sk.toPublicKey (spec.depIdx l)).IsLogSignature :=
      ⟨publicSum_blockSumZero_of_beta sk (spec.depIdx l) (hzero (spec.depIdx l)),
        publicSum_isLogSignature spec hvalid (spec.depIdx l)⟩
    have hRl : R_forge (spec.depIdx l) =
        (publicSum sk.toPublicKey (spec.depIdx l)).factor hP.2
          (publicTarget spec h sk.toPublicKey x v l) := by
      rw [factor_type4_eq_affine_inv _ hP.1 hP.2]
      simp [R_forge, forgeType4, hP]
    rw [hRl, BlockArray.eval_factor]
  have hD_h : verifyD spec sk.toPublicKey R_honest = v := verifyD_signDet spec h hvalid x v
  have hdep_eq : spec.depPart R_forge = spec.depPart R_honest := by
    funext l
    rw [LinearSystemSpec.depPart_apply, LinearSystemSpec.depPart_apply]
    have htarget_f := (verifyD_eq_iff_publicSum_eq_publicTarget spec h sk.toPublicKey x v R_forge
      hfree_f).mp hD_f l
    have htarget_h := (verifyD_eq_iff_publicSum_eq_publicTarget spec h sk.toPublicKey x v R_honest
      hfree_h).mp hD_h l
    have hP := publicSum_isLogSignature spec hvalid (spec.depIdx l)
    exact ((BlockArray.isLogSignature_iff _).mp hP).1 (htarget_f.trans htarget_h.symm)
  rw [← spec.combine_depPart_freePart R_forge, ← spec.combine_depPart_freePart R_honest,
    hdep_eq, hfree_f, hfree_h]

/-- **Deterministic universal forgery acceptance (Step-1 type `(4, …, 4)`)**:
`forgeType4` produces a verifying signature on **every** message `x` and session key `v` using
only `pk`. -/
theorem verify_forgeType4 (h : HashFn F M I spec (fun _ ↦ h₀) (fun _ _ ↦ 4))
    {sk : SecretKey F I (fun _ ↦ h₀) (fun _ _ ↦ 4)} (hvalid : sk.IsValid spec)
    (hzero : ∀ p, BlockSumZero (sk.beta p)) (x : M) (v : Fin L → F) :
    verify spec h sk.toPublicKey x (forgeType4 spec h sk.toPublicKey x v) = true := by
  rw [forgeType4_eq_signDet spec h hvalid hzero x v]
  exact verify_signDet spec h hvalid x v

end Type4Forgery

/-- Zero-query `Cslib.Crypto.Signature.Forger` for Step-1 type `(4, …, 4)` SIGNLINE. -/
noncomputable def type4Forger {F M I : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module (ZMod 2) F] {L h₀ : ℕ}
    (spec : LinearSystemSpec I L)
    (h : HashFn F M I spec (fun _ ↦ h₀) (fun _ _ ↦ 4)) (msg : M) (v₀ : Fin L → F) :
    Signature.Forger (PublicKey F I (fun _ ↦ h₀) (fun _ _ ↦ 4)) M
      (SignatureTuple I (fun _ ↦ h₀) (fun _ _ ↦ 4)) :=
  fun pk ↦ pure (msg, forgeType4 spec h pk msg v₀)

/-- `type4Forger` makes **zero** signing oracle queries. -/
theorem type4Forger_isQueryBounded {F M I : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup F] [Module (ZMod 2) F] {L h₀ : ℕ}
    (spec : LinearSystemSpec I L)
    (h : HashFn F M I spec (fun _ ↦ h₀) (fun _ _ ↦ 4)) (msg : M) (v₀ : Fin L → F)
    (pk : PublicKey F I (fun _ ↦ h₀) (fun _ _ ↦ 4)) :
    (type4Forger spec h msg v₀ pk).IsQueryBounded 0 :=
  OracleComp.IsCostBounded.pure _ _

/-- **Total EUF-CMA break of Step-1 type `(4, …, 4)` SIGNLINE (`paper.md:73–98, 309–331`)**:
for any key generator supported on valid Step-1 type `(4, …, 4)` keys (having `BlockSumZero`),
`type4Forger` breaks `eufCmaExperiment` with `0` signing queries and exact distribution
`PMF.pure true`. -/
theorem eval_eufCma_type4Forger {F M I : Type} [Fintype F] [Nonempty F] [Fintype I]
    [DecidableEq I] [DecidableEq M] [AddCommGroup F] [Module (ZMod 2) F] {L h₀ : ℕ}
    (spec : LinearSystemSpec I L)
    (h : HashFn F M I spec (fun _ ↦ h₀) (fun _ _ ↦ 4))
    (keyGen : ProbComp
      (PublicKey F I (fun _ ↦ h₀) (fun _ _ ↦ 4) ×
        { sk : SecretKey F I (fun _ ↦ h₀) (fun _ _ ↦ 4) // sk.IsValid spec }))
    (hsupp : ∀ keys ∈ (ProbComp.eval keyGen).support,
      keys.1 = keys.2.1.toPublicKey ∧ ∀ p, BlockSumZero (keys.2.1.beta p))
    (msg : M) (v₀ : Fin L → F) :
    ProbComp.eval
        ((signlineScheme spec h keyGen).eufCmaExperiment (type4Forger spec h msg v₀)) =
      PMF.pure true := by
  let _ : Inhabited (SignatureTuple I (fun _ ↦ h₀) (fun _ _ ↦ 4)) := ⟨fun _ _ ↦ 0⟩
  have hmap :
      ProbComp.eval
          ((signlineScheme spec h keyGen).eufCmaExperiment (type4Forger spec h msg v₀)) =
        (ProbComp.eval keyGen).map (fun keys ↦
          verify spec h keys.1 msg (forgeType4 spec h keys.1 msg v₀)) := by
    simp [Signature.Scheme.eufCmaExperiment, forgeExperiment, signlineScheme_keyGen,
      signlineScheme_verify, type4Forger, ProbOracleComp.runLogWith, StateT.run_pure,
      freshMessage]
  rw [hmap]
  refine pmf_map_eq_pure_of_support _ _ true fun keys hkeys ↦ ?_
  rcases hsupp keys hkeys with ⟨hpk, hzero⟩
  rw [hpk, verify_forgeType4 spec h keys.2.2 hzero msg v₀]

/-- The EUF-CMA success probability of the zero-query forger `type4Forger` is identically `1`. -/
theorem succProbability_eufCma_type4Forger {F M I : Type} [Fintype F] [Nonempty F] [Fintype I]
    [DecidableEq I] [DecidableEq M] [AddCommGroup F] [Module (ZMod 2) F] {L h₀ : ℕ}
    (spec : LinearSystemSpec I L)
    (h : HashFn F M I spec (fun _ ↦ h₀) (fun _ _ ↦ 4))
    (keyGen : ProbComp
      (PublicKey F I (fun _ ↦ h₀) (fun _ _ ↦ 4) ×
        { sk : SecretKey F I (fun _ ↦ h₀) (fun _ _ ↦ 4) // sk.IsValid spec }))
    (hsupp : ∀ keys ∈ (ProbComp.eval keyGen).support,
      keys.1 = keys.2.1.toPublicKey ∧ ∀ p, BlockSumZero (keys.2.1.beta p))
    (msg : M) (v₀ : Fin L → F) :
    ((signlineScheme spec h keyGen).eufCmaExperiment (type4Forger spec h msg v₀)).succProbability =
      1 := by
  simp [Experiment.succProbability, Game.succProbability,
    eval_eufCma_type4Forger spec h keyGen hsupp msg v₀]

/-- **Unconditional concrete end-to-end EUF-CMA break (type `(2, …, 2)`, `k = 4, L = 8, m = 8`)**:
on the paper's `4 × 4` grid `grid4System8` over `GaloisField 2 8`, there exists a valid non-trivial
secret key (`sk.totalTauShift ≠ 0`) whose `signlineScheme` instance is simultaneously
`Cslib.Crypto.Signature.Scheme.Correct` and broken with EUF-CMA success probability `1` by the
zero-query public-key forger `type2Forger`. -/
theorem exists_concrete_eufCma_break_grid4_type2 {M : Type} [DecidableEq M]
    (h : HashFn (GaloisField 2 8) M (Fin 4 × Fin 4) grid4System8 (fun _ ↦ 8) (fun _ _ ↦ 2))
    (msg : M) (v₀ : Fin 8 → GaloisField 2 8) :
    ∃ (_ : Fintype (GaloisField 2 8))
      (sk : SecretKey (GaloisField 2 8) (Fin 4 × Fin 4) (fun _ ↦ 8) (fun _ _ ↦ 2))
      (hvalid : sk.IsValid grid4System8),
      sk.totalTauShift ≠ 0 ∧
      (signlineScheme grid4System8 h (pure (sk.toPublicKey, ⟨sk, hvalid⟩))).Correct ∧
      ((signlineScheme grid4System8 h (pure (sk.toPublicKey, ⟨sk, hvalid⟩))).eufCmaExperiment
        (type2Forger grid4System8 h msg v₀)).succProbability = 1 := by
  have hfin : Finite (GaloisField 2 8) :=
    (Nat.card_pos_iff.mp (by rw [GaloisField.card 2 8 (by decide)]; exact Nat.two_pow_pos 8)).2
  let instFin : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
  obtain ⟨sk, hvalid, htau⟩ := exists_validSecretKey_grid4_type2
  let kg : ProbComp
      (PublicKey (GaloisField 2 8) (Fin 4 × Fin 4) (fun _ ↦ 8) (fun _ _ ↦ 2) ×
        { s : SecretKey (GaloisField 2 8) (Fin 4 × Fin 4) (fun _ ↦ 8) (fun _ _ ↦ 2) //
          s.IsValid grid4System8 }) :=
    pure (sk.toPublicKey, ⟨sk, hvalid⟩)
  have hsupp : ∀ keys ∈ (ProbComp.eval kg).support, keys.1 = keys.2.1.toPublicKey := by
    intro keys hkeys
    simp only [kg, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    rfl
  refine ⟨instFin, sk, hvalid, htau, ?_, ?_⟩
  · exact signlineScheme_correct grid4System8 h kg hsupp
  · exact succProbability_eufCma_type2Forger grid4System8 h kg hsupp msg v₀

/-- **Unconditional concrete end-to-end EUF-CMA break (`step1Type4`, `k = 4, L = 8`)**:
on `grid4System8` over `GaloisField 2 8`, there exists a valid non-trivial Step-1 secret key
(`BlockSumZero` and `sk.totalTauShift ≠ 0`) whose `signlineScheme` instance is simultaneously
`Cslib.Crypto.Signature.Scheme.Correct` and broken with EUF-CMA success probability `1` by the
zero-query public-key forger `type4Forger`. -/
theorem exists_concrete_eufCma_break_grid4_type4 {M : Type} [DecidableEq M]
    (h : HashFn (GaloisField 2 8) M (Fin 4 × Fin 4) grid4System8 (fun _ ↦ 4) (fun _ _ ↦ 4))
    (msg : M) (v₀ : Fin 8 → GaloisField 2 8) :
    ∃ (_ : Fintype (GaloisField 2 8))
      (sk : SecretKey (GaloisField 2 8) (Fin 4 × Fin 4) (fun _ ↦ 4) (fun _ _ ↦ 4))
      (hvalid : sk.IsValid grid4System8),
      (∀ p, BlockSumZero (sk.beta p)) ∧ sk.totalTauShift ≠ 0 ∧
      (signlineScheme grid4System8 h (pure (sk.toPublicKey, ⟨sk, hvalid⟩))).Correct ∧
      ((signlineScheme grid4System8 h (pure (sk.toPublicKey, ⟨sk, hvalid⟩))).eufCmaExperiment
        (type4Forger grid4System8 h msg v₀)).succProbability = 1 := by
  have hfin : Finite (GaloisField 2 8) :=
    (Nat.card_pos_iff.mp (by rw [GaloisField.card 2 8 (by decide)]; exact Nat.two_pow_pos 8)).2
  let instFin : Fintype (GaloisField 2 8) := Fintype.ofFinite (GaloisField 2 8)
  obtain ⟨sk, hvalid, hzero, htau⟩ := exists_validSecretKey_grid4_type4
  let kg : ProbComp
      (PublicKey (GaloisField 2 8) (Fin 4 × Fin 4) (fun _ ↦ 4) (fun _ _ ↦ 4) ×
        { s : SecretKey (GaloisField 2 8) (Fin 4 × Fin 4) (fun _ ↦ 4) (fun _ _ ↦ 4) //
          s.IsValid grid4System8 }) :=
    pure (sk.toPublicKey, ⟨sk, hvalid⟩)
  have hsupp : ∀ keys ∈ (ProbComp.eval kg).support, keys.1 = keys.2.1.toPublicKey := by
    intro keys hkeys
    simp only [kg, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    rfl
  have hsupp4 : ∀ keys ∈ (ProbComp.eval kg).support,
      keys.1 = keys.2.1.toPublicKey ∧ ∀ p, BlockSumZero (keys.2.1.beta p) := by
    intro keys hkeys
    simp only [kg, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hkeys
    subst hkeys
    exact ⟨rfl, hzero⟩
  refine ⟨instFin, sk, hvalid, hzero, htau, ?_, ?_⟩
  · exact signlineScheme_correct grid4System8 h kg hsupp
  · exact succProbability_eufCma_type4Forger grid4System8 h kg hsupp4 msg v₀

/-! ### Parameter and Cost Table Accounting (§3.4 Tables 1–6, `paper.md:104–113, 348–476`) -/

/-- Exact storage size (in bits) of `K` type `(2, …, 2)` arrays over `m`-bit field elements is
`2 * K * m ^ 2`, which equals `2 * K * m * (m / 8)` bytes when `8 ∣ m`. -/
theorem type2_key_storage_bytes {K m : ℕ} (h8 : 8 ∣ m) :
    (K * (2 * m) * m) / 8 = 2 * K * m * (m / 8) := by
  obtain ⟨q, rfl⟩ := h8
  have h1 : K * (2 * (8 * q)) * (8 * q) = 8 * (2 * K * (8 * q) * q) := by ring
  rw [h1, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]

/-- Comparison with Tables 3–4 (`paper.md:367, 394`): the true byte size of `β_K` (or `γ_K`)
equals Table 3's formula `2 * K * m` at `m = 8`, and strictly exceeds `2 * K * m` by a factor of
`m / 8` for every byte-aligned `m ≥ 16` (`m ∈ {16, 32, 64}`). -/
theorem type2_key_storage_bytes_gt_table3 {K m : ℕ} (hK : 0 < K) (h8 : 8 ∣ m) (hm : 16 ≤ m) :
    2 * K * m < (K * (2 * m) * m) / 8 := by
  rw [type2_key_storage_bytes h8]
  have hq : 2 ≤ m / 8 := by omega
  have hpos : 0 < 2 * K * m := by positivity
  calc
    2 * K * m = 2 * K * m * 1 := (Nat.mul_one _).symm
    _ < 2 * K * m * (m / 8) := Nat.mul_lt_mul_of_pos_left (by omega) hpos

/-- Signature bit-length comparison with Table 5 (`paper.md:276, 408`):
Step 4 outputs `K` `m`-bit entries (`K * m` bits), strictly exceeding Table 5's `L * m` bits
whenever `L < K` and `0 < m`. -/
theorem signature_bits_gt_table5 {K L m : ℕ} (hLK : L < K) (hm : 0 < m) :
    L * m < K * m :=
  Nat.mul_lt_mul_of_pos_right hLK hm

/-- Table 1 (`paper.md:109`) arithmetic discrepancy at `m = 32`:
the printed `n₆ = 256` disagrees with `0.5 * 32² = 512`, and even using `256` the row sum is
`1982 ≠ 1882`. -/
theorem table1_row32_discrepancy :
    32 ^ 2 / 2 = 512 ∧ 512 + 88 + 72 + 32 + 1022 + 256 = 1982 ∧
      512 + 88 + 72 + 32 + 1022 + 512 = 2238 := by
  decide

/-- Table 2 (`paper.md:352–354`) grid-size discrepancy relative to `K = k × k` (`paper.md:164`):
`k = 4` satisfies `k ^ 2 = 4 * k = 16`, whereas for `k = 6` and `k = 8` Table 2 lists `K = 24, 32`
(`= 4 * k`) instead of `k ^ 2 = 36, 64`. -/
theorem table2_grid_size_discrepancy :
    4 ^ 2 = 16 ∧ 6 ^ 2 = 36 ∧ 6 ^ 2 ≠ 24 ∧ 8 ^ 2 = 64 ∧ 8 ^ 2 ≠ 32 := by
  decide

end Papers.arxiv_2405_16227

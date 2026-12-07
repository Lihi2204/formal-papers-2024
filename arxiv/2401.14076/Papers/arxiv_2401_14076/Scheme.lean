module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Shamsazad, "Quantum Resistant
   Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure",
   arXiv:2401.14076, https://arxiv.org/abs/2401.14076. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2401_14076.AccessTree
import CslibFrontier.Foundations.Algebra.Negacyclic
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Sections 3.3–3.6: CP-ABE Construction, Decryption, and Correctness Refutation

Formalizes the four CP-ABE algorithms (`Setup`, `KeyGen`, `Enc`, `Dec`) from Sections 3.3–3.6 of
Shida Shamsazad, *Quantum Resistant Ciphertext-Policy Attribute-Based Encryption Scheme with
Flexible Access Structure* (`arXiv:2401.14076`, `paper.md:126-229`) over the canonical quotient
polynomial rings `R_q = ℤ_q[X] / (X^n + 1)` and `R_p = ℤ_p[X] / (X^n + 1)`.

## Main definitions

* `Papers.arxiv_2401_14076.Rp`: the plaintext ring `R_p = ℤ_p[X] / (X^n + 1)`.
* `Papers.arxiv_2401_14076.CPABEParams`: standing parameters (`n > 0`, primes `2 < p < q`,
  attribute universe size `numAttrs > 0`).
* `Papers.arxiv_2401_14076.reduceModP`, `Papers.arxiv_2401_14076.reduceModPCentered`,
  `Papers.arxiv_2401_14076.embedMsg`, `Papers.arxiv_2401_14076.invModP`: coefficientwise
  reductions, message embedding, and inverse modulo `(X^n + 1, p)`.
* `Papers.arxiv_2401_14076.PublicKey`, `Papers.arxiv_2401_14076.MasterSecretKey`,
  `Papers.arxiv_2401_14076.UserSecretKey`, `Papers.arxiv_2401_14076.Ciphertext`: scheme data
  structures (Eq. (6), (7), (10), (11)).
* `Papers.arxiv_2401_14076.setupWithCoins`, `Papers.arxiv_2401_14076.keyGenWithCoins`,
  `Papers.arxiv_2401_14076.encryptWithCoins`, `Papers.arxiv_2401_14076.decryptRq`,
  `Papers.arxiv_2401_14076.decryptRqCentered`: the four scheme algorithms (Eq. (6)–(16)).

## Main results

* `Papers.arxiv_2401_14076.decryptRq_correctness_refuted`: **Refutation** of Section 3.6
  decryption correctness (`paper.md:191-229`, Eq. (13)–(16)) in `R_q` for **every** valid parameter
  choice (`n > 0`, primes `2 < p < q`, `numAttrs > 0`), even with zero noise, single-leaf access
  tree, and units modulo both `p` and `q`, under both unsigned and centered modulo-`p` lifting.
* `Papers.arxiv_2401_14076.standing_hypotheses_nonvacuous`: unconditional non-vacuity witness
  showing all standing hypotheses (`p = 3`, `q = 7`, `n = 4 = 2^2`, `numAttrs = 4`) are jointly
  inhabited.
* `Papers.arxiv_2401_14076.decrypt_mod_p_algebraic` and
  `Papers.arxiv_2401_14076.public_key_keyfree_attack_mod_p`: if modulo-`q` reduction is omitted
  (working directly in `R_p` as assumed by the algebra in Eq. (13)–(16)), single-leaf decryption
  recovers `M` algebraically, **but** any adversary holding only `(a', PK_0, C', C)` recovers `M`
  deterministically via `C - [a']_p⁻¹ · PK_0 · C' = M` with zero secret-key queries.
-/

public section

namespace Papers.arxiv_2401_14076

open Cslib

/-- The plaintext polynomial ring `R_p = ℤ_p[X] / (X^n + 1)`. -/
abbrev Rp (n p : ℕ) : Type := Negacyclic (ZMod p) n

/-- Standing parameter tuple for the CP-ABE scheme (`paper.md:55, 131`): ring degree `n > 0`
(typically `n = 2^k`), distinct primes `2 < p < q`, and nonempty attribute universe
`Fin numAttrs`. -/
@[ext]
structure CPABEParams where
  /-- Degree `n` of the defining polynomial `X^n + 1`. -/
  n : ℕ
  /-- Small odd prime modulus `p > 2`. -/
  p : ℕ
  /-- Large prime ciphertext modulus `q > p`. -/
  q : ℕ
  /-- Size of the universal attribute set `U = {1, ..., numAttrs}`. -/
  numAttrs : ℕ
  /-- The ring degree is positive. -/
  hn : 0 < n
  /-- `p` is prime. -/
  hp : p.Prime
  /-- `q` is prime. -/
  hq : q.Prime
  /-- `p > 2` (`paper.md:131`). -/
  hp_gt_two : 2 < p
  /-- `q > p` (`paper.md:131`: `p` small, `q` large enough). -/
  hp_lt_q : p < q
  /-- The attribute universe is nonempty. -/
  hU : 0 < numAttrs

namespace CPABEParams

/-- `NeZero params.p` follows from `params.hp`. -/
theorem neZero_p (params : CPABEParams) : NeZero params.p :=
  ⟨params.hp.ne_zero⟩

/-- `NeZero params.q` follows from `params.hq`. -/
theorem neZero_q (params : CPABEParams) : NeZero params.q :=
  ⟨params.hq.ne_zero⟩

/-- Since `p` and `q` are distinct primes (`p < q`), `p` does not divide `q`. -/
theorem not_p_dvd_q (params : CPABEParams) : ¬ params.p ∣ params.q := by
  intro hdvd
  have hpeq := (Nat.prime_dvd_prime_iff_eq params.hp params.hq).mp hdvd
  have := params.hp_lt_q
  omega

/-- Since `p` and `q` are distinct primes, `p` and `q` are coprime. -/
theorem coprime_p_q (params : CPABEParams) : Nat.Coprime params.p params.q :=
  params.hp.coprime_iff_not_dvd.mpr params.not_p_dvd_q

/-- The plaintext modulus `p` is a unit in `ℤ_q`. -/
theorem isUnit_p_mod_q (params : CPABEParams) : IsUnit ((params.p : ℕ) : ZMod params.q) := by
  have : NeZero params.q := params.neZero_q
  exact (ZMod.isUnit_iff_coprime params.p params.q).mpr params.coprime_p_q

end CPABEParams

/-- Coefficientwise reduction from `R_q` to `R_p` via the canonical unsigned representative in
`{0, ..., q - 1}` (`paper.md:55, 227`). -/
def reduceModP {n q p : ℕ} (a : Rq n q) : Rp n p :=
  Negacyclic.ofCoeffs fun i => ((a.coeffs i).val : ZMod p)

/-- Coefficient formula for `reduceModP`. -/
@[simp]
theorem reduceModP_coeffs {n q p : ℕ} (a : Rq n q) (i : Fin n) :
    (reduceModP (p := p) a).coeffs i = ((a.coeffs i).val : ZMod p) := by
  simp [reduceModP]

/-- Coefficientwise reduction from `R_q` to `R_p` via the centered representative in
`(-(q - 1) / 2, (q - 1) / 2]`. -/
def reduceModPCentered {n q p : ℕ} (a : Rq n q) : Rp n p :=
  Negacyclic.ofCoeffs fun i => ((a.coeffs i).valMinAbs : ZMod p)

/-- Canonical embedding of a plaintext polynomial `m ∈ R_p` into `R_q` via `{0, ..., p - 1}`. -/
def embedMsg {n p q : ℕ} (m : Rp n p) : Rq n q :=
  Negacyclic.ofCoeffs fun i => ((m.coeffs i).val : ZMod q)

/-- Coefficient formula for `embedMsg`. -/
@[simp]
theorem embedMsg_coeffs {n p q : ℕ} (m : Rp n p) (i : Fin n) :
    (embedMsg (q := q) m).coeffs i = ((m.coeffs i).val : ZMod q) := by
  simp [embedMsg]

/-- Inverse of `a ∈ R_q` modulo `(X^n + 1, p)`, lifted back to `R_q` via canonical representatives
in `{0, ..., p - 1}` (`paper.md:160`: `[y]_p^{-1}`). Returns `0` when `reduceModP a` is not a unit
in `R_p`. -/
noncomputable def invModP {n q p : ℕ} (a : Rq n q) : Rq n q :=
  embedMsg (Ring.inverse (reduceModP (p := p) a))

/-- Definitional characterization of `invModP`. -/
theorem invModP_eq {n q p : ℕ} (a : Rq n q) :
    invModP (p := p) a = embedMsg (Ring.inverse (reduceModP (p := p) a)) := by
  rfl

/-- When `p < q`, reducing an embedded `R_p` element back modulo `p` is the identity. -/
theorem reduceModP_embedMsg {n p q : ℕ} [NeZero p] (hpq : p < q) (m : Rp n p) :
    reduceModP (p := p) (embedMsg (q := q) m) = m := by
  apply Negacyclic.ext
  funext i
  simp only [reduceModP, embedMsg, Negacyclic.coeffs_ofCoeffs]
  have hlt : (m.coeffs i).val < q := lt_trans (ZMod.val_lt (m.coeffs i)) hpq
  rw [ZMod.val_natCast_of_lt hlt, ZMod.natCast_zmod_val]

/-- Whenever `reduceModP a` is a unit in `R_p` and `p < q`, `invModP a` satisfies the paper's
defining congruence `a · [a]_p⁻¹ ≡ 1 (mod (X^n + 1, p))` (`paper.md:160`). -/
theorem reduceModP_mul_invModP {n q p : ℕ} [NeZero p] (hpq : p < q) {a : Rq n q}
    (hu : IsUnit (reduceModP (p := p) a)) :
    reduceModP (p := p) a * reduceModP (p := p) (invModP (p := p) a) = 1 := by
  rw [invModP, reduceModP_embedMsg hpq, Ring.mul_inverse_cancel _ hu]

/-- Public parameters `PK = (a', {PK_i}_{i=0}^U, p, q)` produced by `Setup` (`paper.md:134`,
Eq. (6)). -/
@[ext]
structure PublicKey (n q numAttrs : ℕ) where
  /-- Public random polynomial `a' ∈ R_q`. -/
  a' : Rq n q
  /-- Public key element `PK_0 = a · s + p · e ∈ R_q`. -/
  pk0 : Rq n q
  /-- Attribute public key elements `PK_i = a_i · s + p · e_i ∈ R_q` for `i ∈ U`. -/
  pkAttr : Fin numAttrs → Rq n q

/-- Master secret key `MSK = (s, a, {a_i}_{i=1}^U)` kept confidential by the CA (`paper.md:140`,
Eq. (7)). -/
@[ext]
structure MasterSecretKey (n q numAttrs : ℕ) where
  /-- Master secret polynomial `s ∈ R_q`. -/
  s : Rq n q
  /-- Base polynomial `a ∈ R_q`. -/
  a : Rq n q
  /-- Attribute polynomials `a_i ∈ R_q` for `i ∈ U`. -/
  aAttr : Fin numAttrs → Rq n q

/-- User attribute secret key `SK_Att = (SK_u, {SK_{i,u}})` (`paper.md:163`, Eq. (10)). -/
@[ext]
structure UserSecretKey (n q numAttrs : ℕ) where
  /-- User-specific key component `SK_u = u · s + p · e' ∈ R_q` (Eq. (8)). -/
  skU : Rq n q
  /-- Attribute key components `SK_{i,u} = [a_i]_p⁻¹ · u + p · e'_i ∈ R_q` (Eq. (9)). -/
  skAttr : Fin numAttrs → Rq n q

/-- Ciphertext `CT = (T, {C_i}_{i ∈ L_T}, C', C)` produced by `Enc` (`paper.md:173`, Eq. (11)). -/
@[ext]
structure Ciphertext (n q numAttrs : ℕ) where
  /-- Access tree policy `T`. -/
  tree : AccessTree (Fin numAttrs)
  /-- Leaf ciphertext components `C_i = r_i · PK_i + p · e''_i ∈ R_q` (Eq. (11)). -/
  cLeaf : Fin numAttrs → Rq n q
  /-- Auxiliary ciphertext component `C' = r · a' + p · e'' ∈ R_q` (Eq. (11)). -/
  cPrime : Rq n q
  /-- Main masked message component `C = r · PK_0 + p · e''' + M ∈ R_q` (Eq. (12)). -/
  cMain : Rq n q

/-- Deterministic `Setup` algorithm with explicit random coins (`paper.md:131-143`, Eq. (6)–(7)). -/
@[expose, simps]
def setupWithCoins {n q numAttrs : ℕ} (p : ℕ)
    (s a a' : Rq n q) (aAttr : Fin numAttrs → Rq n q)
    (e : Rq n q) (eAttr : Fin numAttrs → Rq n q) :
    PublicKey n q numAttrs × MasterSecretKey n q numAttrs :=
  let pMod : ZMod q := (p : ℕ)
  ({ a' := a'
     pk0 := a * s + pMod • e
     pkAttr := fun i => aAttr i * s + pMod • eAttr i },
   { s := s
     a := a
     aAttr := aAttr })

/-- Deterministic `KeyGen` algorithm with explicit random coins (`paper.md:148-165`,
Eq. (8)–(10)). -/
@[expose, simps]
noncomputable def keyGenWithCoins {n q numAttrs : ℕ} (p : ℕ)
    (msk : MasterSecretKey n q numAttrs)
    (u e' : Rq n q) (eAttr : Fin numAttrs → Rq n q) :
    UserSecretKey n q numAttrs :=
  let pMod : ZMod q := (p : ℕ)
  { skU := u * msk.s + pMod • e'
    skAttr := fun i => invModP (p := p) (msk.aAttr i) * u + pMod • eAttr i }

/-- Deterministic `Enc` algorithm with explicit random coins (`paper.md:170-190`,
Eq. (11)–(12)). Ciphertext leaf components are computed for leaf attributes `i ∈ L_T` (and set to
`0` outside `L_T`). -/
@[expose, simps]
def encryptWithCoins {n q numAttrs : ℕ} (p : ℕ)
    (pk : PublicKey n q numAttrs) (T : AccessTree (Fin numAttrs))
    (msg : Rq n q) (r : Rq n q) (rand : TreeRandomness (Rq n q) T)
    (eLeaf : Fin numAttrs → Rq n q) (e'' e''' : Rq n q) :
    Ciphertext n q numAttrs :=
  let pMod : ZMod q := (p : ℕ)
  let shares := shareMap T r rand
  { tree := T
    cLeaf := fun i => if i ∈ T.leafAttrs then shares i * pk.pkAttr i + pMod • eLeaf i else 0
    cPrime := r * pk.a' + pMod • e''
    cMain := r * pk.pk0 + pMod • e''' + msg }

/-- Pre-reduction decryption value `C - R' ∈ R_q` computed in Section 3.6 (`paper.md:194-228`,
Eq. (13)–(16)). -/
noncomputable def decryptPreModP (params : CPABEParams)
    (pk : PublicKey params.n params.q params.numAttrs)
    (ct : Ciphertext params.n params.q params.numAttrs)
    (sk : UserSecretKey params.n params.q params.numAttrs)
    (S : Finset (Fin params.numAttrs)) : Rq params.n params.q :=
  have : Fact params.q.Prime := ⟨params.hq⟩
  let R := combine ct.tree S fun i => ct.cLeaf i * sk.skAttr i
  let R' := R - invModP (p := params.p) pk.a' * (sk.skU - pk.pk0) * ct.cPrime
  ct.cMain - R'

/-- Section 3.6 decryption algorithm `Dec(CT, SK)` (`paper.md:194-228`, Eq. (16)) using canonical
unsigned `{0, ..., q - 1}` reduction modulo `p`. -/
noncomputable def decryptRq (params : CPABEParams)
    (pk : PublicKey params.n params.q params.numAttrs)
    (ct : Ciphertext params.n params.q params.numAttrs)
    (sk : UserSecretKey params.n params.q params.numAttrs)
    (S : Finset (Fin params.numAttrs)) : Rp params.n params.p :=
  reduceModP (decryptPreModP params pk ct sk S)

/-- Section 3.6 decryption algorithm `Dec(CT, SK)` (`paper.md:194-228`, Eq. (16)) using centered
`(-(q - 1) / 2, (q - 1) / 2]` reduction modulo `p`. -/
noncomputable def decryptRqCentered (params : CPABEParams)
    (pk : PublicKey params.n params.q params.numAttrs)
    (ct : Ciphertext params.n params.q params.numAttrs)
    (sk : UserSecretKey params.n params.q params.numAttrs)
    (S : Finset (Fin params.numAttrs)) : Rp params.n params.p :=
  reduceModPCentered (decryptPreModP params pk ct sk S)

private theorem p_odd_of_params (params : CPABEParams) : params.p % 2 = 1 := by
  have hp_gt := params.hp_gt_two
  have hne2 : params.p ≠ 2 := by omega
  rcases params.hp.eq_two_or_odd with h2 | hodd
  · exact (hne2 h2).elim
  · exact hodd

private theorem reduceModP_two_eq (params : CPABEParams) :
    reduceModP (p := params.p) (2 : Rq params.n params.q) =
      (2 : Rp params.n params.p) := by
  have : NeZero params.q := params.neZero_q
  have h2ltq : 2 < params.q := lt_trans params.hp_gt_two params.hp_lt_q
  apply Negacyclic.ext
  funext i
  simp only [reduceModP, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_ofNat]
  split_ifs with hi
  · rw [show (2 : ZMod params.q) = ((2 : ℕ) : ZMod params.q) from rfl,
      ZMod.val_natCast_of_lt h2ltq]
    rfl
  · simp

private theorem unit_two_mod_p (params : CPABEParams) :
    (2 : Rp params.n params.p) * (((params.p + 1) / 2 : ℕ) : Rp params.n params.p) = 1 := by
  have hodd := p_odd_of_params params
  have hp_gt := params.hp_gt_two
  have hmul_nat : 2 * ((params.p + 1) / 2) = params.p + 1 := by omega
  have hnat : ((2 * ((params.p + 1) / 2) : ℕ) : Rp params.n params.p) = 1 := by
    rw [hmul_nat, Nat.cast_add, Nat.cast_one]
    have hp0 : ((params.p : ℕ) : Rp params.n params.p) = 0 := by
      apply Negacyclic.ext
      funext i
      simp
    rw [hp0, zero_add]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hnat

private theorem invModP_two_eq (params : CPABEParams) :
    invModP (p := params.p) (2 : Rq params.n params.q) =
      (((params.p + 1) / 2 : ℕ) : Rq params.n params.q) := by
  have : NeZero params.p := params.neZero_p
  have : NeZero params.q := params.neZero_q
  have hp_gt := params.hp_gt_two
  have hhalf_lt : (params.p + 1) / 2 < params.p := by omega
  have hmul := unit_two_mod_p params
  let u : (Rp params.n params.p)ˣ :=
    ⟨2, (((params.p + 1) / 2 : ℕ) : Rp params.n params.p), hmul, by rw [mul_comm]; exact hmul⟩
  have hring_inv : Ring.inverse (reduceModP (p := params.p) (2 : Rq params.n params.q)) =
      (((params.p + 1) / 2 : ℕ) : Rp params.n params.p) := by
    rw [reduceModP_two_eq params]
    exact Ring.inverse_unit u
  rw [invModP, hring_inv]
  apply Negacyclic.ext
  funext i
  simp only [embedMsg, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_natCast]
  split_ifs with hi
  · rw [ZMod.val_natCast_of_lt hhalf_lt]
  · simp

private theorem isUnit_reduceModP_two (params : CPABEParams) :
    IsUnit (reduceModP (p := params.p) (2 : Rq params.n params.q)) := by
  rw [reduceModP_two_eq params]
  have hmul := unit_two_mod_p params
  exact (⟨2, (((params.p + 1) / 2 : ℕ) : Rp params.n params.p), hmul,
    by rw [mul_comm]; exact hmul⟩ : (Rp params.n params.p)ˣ).isUnit

private theorem isUnit_reduceModP_one (params : CPABEParams) :
    IsUnit (reduceModP (p := params.p) (1 : Rq params.n params.q)) := by
  have : NeZero params.q := params.neZero_q
  have h1ltq : 1 < params.q := by have := params.hp_gt_two; have := params.hp_lt_q; omega
  have hred1 : reduceModP (p := params.p) (1 : Rq params.n params.q) =
      (1 : Rp params.n params.p) := by
    apply Negacyclic.ext
    funext i
    simp only [reduceModP, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_one]
    split_ifs with hi
    · rw [show (1 : ZMod params.q) = ((1 : ℕ) : ZMod params.q) from Nat.cast_one.symm,
        ZMod.val_natCast_of_lt h1ltq]
      exact Nat.cast_one
    · simp
  rw [hred1]
  exact isUnit_one

/-- **Disproof of Section 3.6 Decryption Correctness (`paper.md:191-229`, Eq. (13)–(16))**:
For **every** valid parameter choice `params : CPABEParams` (any ring degree `n > 0`, any primes
`2 < p < q`, any nonempty attribute universe), on the single-leaf access tree `T = leaf 0`
satisfied by `S = {0}`, with **zero error polynomials** and invertible `a' = 1`, `a_0 = 2`
modulo `(X^n + 1, p)`, encrypting the zero message `M = 0 ∈ R_p` with
`r = ⌊q / (2p)⌋ + 1` causes **both** unsigned decryption `decryptRq` and centered decryption
`decryptRqCentered` to return a value distinct from `M`. -/
theorem decryptRq_correctness_refuted (params : CPABEParams) :
    let i0 : Fin params.numAttrs := ⟨0, params.hU⟩
    let T : AccessTree (Fin params.numAttrs) := .leaf i0
    let S : Finset (Fin params.numAttrs) := {i0}
    let M : Rp params.n params.p := 0
    let m : ℕ := params.q / (2 * params.p) + 1
    let r : Rq params.n params.q := (m : Rq params.n params.q)
    let keys := setupWithCoins (n := params.n) (q := params.q) (numAttrs := params.numAttrs)
      params.p 1 1 1 (fun _ => 2) 0 (fun _ => 0)
    let sk := keyGenWithCoins params.p keys.2 1 0 (fun _ => 0)
    let ct := encryptWithCoins params.p keys.1 T (embedMsg M) r (.leaf i0) (fun _ => 0) 0 0
    T.IsWellFormed params.q ∧
      T.HasDistinctLeaves ∧
      T.satisfies S ∧
      IsUnit (reduceModP (p := params.p) keys.1.a') ∧
      IsUnit (reduceModP (p := params.p) (keys.2.aAttr i0)) ∧
      decryptRq params keys.1 ct sk S ≠ M ∧
      decryptRqCentered params keys.1 ct sk S ≠ M := by
  have : NeZero params.p := params.neZero_p
  have : NeZero params.q := params.neZero_q
  have : Fact params.q.Prime := ⟨params.hq⟩
  have hodd := p_odd_of_params params
  have hp_gt := params.hp_gt_two
  have hp_lt := params.hp_lt_q
  let i0 : Fin params.numAttrs := ⟨0, params.hU⟩
  let T : AccessTree (Fin params.numAttrs) := .leaf i0
  let S : Finset (Fin params.numAttrs) := {i0}
  let M : Rp params.n params.p := 0
  let m : ℕ := params.q / (2 * params.p) + 1
  let r : Rq params.n params.q := (m : Rq params.n params.q)
  let keys := setupWithCoins (n := params.n) (q := params.q) (numAttrs := params.numAttrs)
    params.p 1 1 1 (fun _ => 2) 0 (fun _ => 0)
  let sk := keyGenWithCoins params.p keys.2 1 0 (fun _ => 0)
  let ct := encryptWithCoins params.p keys.1 T (embedMsg M) r (.leaf i0) (fun _ => 0) 0 0
  -- Step 1: Arithmetic bounds `0 < q - p * m` and `2 * (q - p * m) < q`.
  have hnotdvd2p : ¬ 2 * params.p ∣ params.q := by
    intro h
    exact params.not_p_dvd_q (dvd_trans (dvd_mul_left params.p 2) h)
  have hrem_pos : 0 < params.q % (2 * params.p) :=
    Nat.pos_of_ne_zero (fun h0 => hnotdvd2p (Nat.dvd_of_mod_eq_zero h0))
  have hrem_lt : params.q % (2 * params.p) < 2 * params.p :=
    Nat.mod_lt params.q (by omega)
  have hdiv_eq : 2 * params.p * (params.q / (2 * params.p)) + params.q % (2 * params.p) =
      params.q := Nat.div_add_mod params.q (2 * params.p)
  have hpm_lt_q : params.p * m < params.q := by
    change params.p * (params.q / (2 * params.p) + 1) < params.q
    by_cases hk0 : params.q / (2 * params.p) = 0
    · rw [hk0]; omega
    · have hk1 : 1 ≤ params.q / (2 * params.p) := Nat.pos_of_ne_zero hk0
      nlinarith
  have hq_lt_2pm : params.q < 2 * params.p * m := by
    change params.q < 2 * params.p * (params.q / (2 * params.p) + 1)
    nlinarith
  -- Step 2: Evaluate `decryptPreModP params keys.1 ct sk S = -(p * m)` in `R_q`.
  have hpre : decryptPreModP params keys.1 ct sk S =
      ((params.q - params.p * m : ℕ) : Rq params.n params.q) := by
    have hmul2 : (2 : Rq params.n params.q) * (((params.p + 1) / 2 : ℕ) : Rq params.n params.q) =
        ((params.p + 1 : ℕ) : Rq params.n params.q) := by
      have hnat : 2 * ((params.p + 1) / 2) = params.p + 1 := by omega
      calc (2 : Rq params.n params.q) * (((params.p + 1) / 2 : ℕ) : Rq params.n params.q)
          = ((2 * ((params.p + 1) / 2) : ℕ) : Rq params.n params.q) := by
            rw [Nat.cast_mul, Nat.cast_ofNat]
        _ = ((params.p + 1 : ℕ) : Rq params.n params.q) := by rw [hnat]
    have hsub_zero : sk.skU - keys.1.pk0 = 0 := by
      simp [sk, keys, keyGenWithCoins, setupWithCoins]
    have hcomb : combine ct.tree S (fun i => ct.cLeaf i * sk.skAttr i) =
        r * ((params.p + 1 : ℕ) : Rq params.n params.q) := by
      simp only [ct, sk, keys, encryptWithCoins, keyGenWithCoins, setupWithCoins, T, combine_leaf,
        AccessTree.leafAttrs_leaf, Finset.mem_singleton_self, shareMap_leaf, ite_true, smul_zero,
        add_zero, mul_one, invModP_two_eq, mul_assoc, hmul2]
    have hM0 : embedMsg (q := params.q) M = 0 := by
      apply Negacyclic.ext
      funext i
      simp [embedMsg, M]
    have hcMain : ct.cMain = r := by
      simp [ct, keys, encryptWithCoins, setupWithCoins, hM0]
    have hpre_eq : decryptPreModP params keys.1 ct sk S =
        -(r * (params.p : Rq params.n params.q)) := by
      dsimp only [decryptPreModP]
      rw [hcomb, hsub_zero, mul_zero, zero_mul, sub_zero, hcMain]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hpre_eq]
    have hq0 : ((params.q : ℕ) : Rq params.n params.q) = 0 := by
      apply Negacyclic.ext
      funext i
      simp
    have hadd : ((params.q - params.p * m : ℕ) : Rq params.n params.q) +
        r * (params.p : Rq params.n params.q) = 0 := by
      have hcomm : r * (params.p : Rq params.n params.q) =
          ((params.p * m : ℕ) : Rq params.n params.q) := by
        simp only [r, Nat.cast_mul, mul_comm]
      rw [hcomm, ← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hpm_lt_q), hq0]
    exact eq_neg_of_add_eq_zero_left hadd |>.symm
  -- Step 3: At degree `0`, both `.val` and `.valMinAbs` equal `q - p * m ≢ 0 (mod p)`.
  let c0 : Fin params.n := ⟨0, params.hn⟩
  have hval_c0 : (decryptPreModP params keys.1 ct sk S).coeffs c0 =
      ((params.q - params.p * m : ℕ) : ZMod params.q) := by
    rw [hpre, Negacyclic.coeffs_natCast]
    simp [c0]
  have hpm_pos : 0 < params.p * m := Nat.mul_pos (by omega) (Nat.succ_pos _)
  have h2pm : 2 * (params.p * m) = 2 * params.p * m := (mul_assoc 2 params.p m).symm
  have hdiff_lt_q : params.q - params.p * m < params.q := by omega
  have hdiff_two : 2 * (params.q - params.p * m) < params.q := by omega
  have hdiff_le_half : params.q - params.p * m ≤ params.q / 2 := by omega
  have hval_nat : ((decryptPreModP params keys.1 ct sk S).coeffs c0).val =
      params.q - params.p * m := by
    rw [hval_c0, ZMod.val_natCast_of_lt hdiff_lt_q]
  have hval_centered : ((decryptPreModP params keys.1 ct sk S).coeffs c0).valMinAbs =
      ((params.q - params.p * m : ℕ) : ℤ) := by
    rw [ZMod.valMinAbs_def_pos]
    simp only [hval_nat, hdiff_le_half, ite_true]
  have hmodp_ne : (((params.q - params.p * m : ℕ) : ZMod params.p)) ≠ 0 := by
    intro h0
    have hdvd : params.p ∣ params.q - params.p * m := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hdvd_q : params.p ∣ params.q := by
      have hsum := dvd_add hdvd (dvd_mul_right params.p m)
      rwa [Nat.sub_add_cancel (le_of_lt hpm_lt_q)] at hsum
    exact params.not_p_dvd_q hdvd_q
  dsimp only
  refine ⟨AccessTree.isWellFormed_leaf params.q i0, AccessTree.hasDistinctLeaves_leaf i0,
    (AccessTree.satisfies_leaf i0 S).mpr (Finset.mem_singleton_self i0),
    isUnit_reduceModP_one params, isUnit_reduceModP_two params, ?_, ?_⟩
  · intro heq
    have hc := congrArg (fun x : Rp params.n params.p => x.coeffs c0) heq
    change (((decryptPreModP params keys.1 ct sk S).coeffs c0).val : ZMod params.p) =
      (0 : Rp params.n params.p).coeffs c0 at hc
    rw [hval_nat, Negacyclic.coeffs_zero, Pi.zero_apply] at hc
    exact hmodp_ne hc
  · intro heq
    have hc := congrArg (fun x : Rp params.n params.p => x.coeffs c0) heq
    change (((decryptPreModP params keys.1 ct sk S).coeffs c0).valMinAbs : ZMod params.p) =
      (0 : Rp params.n params.p).coeffs c0 at hc
    rw [hval_centered, Int.cast_natCast, Negacyclic.coeffs_zero, Pi.zero_apply] at hc
    exact hmodp_ne hc

/-- Concrete non-vacuity witness showing all standing hypotheses (`CPABEParams`, with power-of-two
ring degree `n = 4 = 2^2`, primes `p = 3 < q = 7`, and attribute universe `numAttrs = 4`) are
jointly inhabited. -/
theorem standing_hypotheses_nonvacuous :
    ∃ params : CPABEParams, params.n = 2 ^ 2 ∧ params.p = 3 ∧ params.q = 7 ∧
      params.numAttrs = 4 :=
  ⟨{ n := 4
     p := 3
     q := 7
     numAttrs := 4
     hn := by decide
     hp := by decide
     hq := by decide
     hp_gt_two := by decide
     hp_lt_q := by decide
     hU := by decide }, rfl, rfl, rfl, rfl⟩

/-- **Algebraic decryption in `R_p` (without modulo-`q` wrap-around)**: if the scheme's defining
equations (6)–(12) hold directly in `R_p = ℤ_p[X] / (X^n + 1)` (where every `p`-multiple vanishes),
then for a single-leaf policy `a_1` with `IsUnit a_1` and `IsUnit a'`, the algebraic steps of
Eq. (13), (15), and (16) recover `M` identically in `R_p`. -/
theorem decrypt_mod_p_algebraic {n p : ℕ}
    (s a a₁ a' u r M : Rp n p)
    (ha₁ : IsUnit a₁) (ha' : IsUnit a') :
    let pk0 := a * s
    let pk₁ := a₁ * s
    let skU := u * s
    let sk₁ := Ring.inverse a₁ * u
    let c₁ := r * pk₁
    let c' := r * a'
    let c := r * pk0 + M
    let R := c₁ * sk₁
    let R' := R - Ring.inverse a' * (skU - pk0) * c'
    c - R' = M := by
  dsimp only
  have h1 : a₁ * Ring.inverse a₁ = 1 := Ring.mul_inverse_cancel a₁ ha₁
  have h2 : a' * Ring.inverse a' = 1 := Ring.mul_inverse_cancel a' ha'
  have hR : r * (a₁ * s) * (Ring.inverse a₁ * u) = r * u * s := by
    calc r * (a₁ * s) * (Ring.inverse a₁ * u)
        = (a₁ * Ring.inverse a₁) * (r * u * s) := by ring
      _ = 1 * (r * u * s) := by rw [h1]
      _ = r * u * s := one_mul _
  have hsub : Ring.inverse a' * (u * s - a * s) * (r * a') = r * u * s - r * a * s := by
    calc Ring.inverse a' * (u * s - a * s) * (r * a')
        = (a' * Ring.inverse a') * (r * u * s - r * a * s) := by ring
      _ = 1 * (r * u * s - r * a * s) := by rw [h2]
      _ = r * u * s - r * a * s := one_mul _
  rw [hR, hsub]
  ring

/-- **Key-free public-key attack in `R_p` (refuting semantic security when modulo-`q` reduction
is omitted)**: if Eq. (6)–(12) hold modulo `(X^n + 1, p)`, then **anyone** holding only the public
key `(a', PK_0)` (with `IsUnit a'`) and the ciphertext `(C', C)` — without making a single
`KeyGen` query or possessing any attribute — deterministically recovers the plaintext `M` with
probability `1` via `C - [a']_p⁻¹ · PK_0 · C' = M`. -/
theorem public_key_keyfree_attack_mod_p {n p : ℕ}
    (a' pk0 r M : Rp n p) (ha' : IsUnit a') :
    let cPrime := r * a'
    let cMain := r * pk0 + M
    cMain - Ring.inverse a' * pk0 * cPrime = M := by
  dsimp only
  have hinv : a' * Ring.inverse a' = 1 := Ring.mul_inverse_cancel a' ha'
  calc r * pk0 + M - Ring.inverse a' * pk0 * (r * a')
      = r * pk0 + M - (a' * Ring.inverse a') * (r * pk0) := by ring
    _ = r * pk0 + M - 1 * (r * pk0) := by rw [hinv]
    _ = M := by ring

end Papers.arxiv_2401_14076

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatsuru Kikuchi, "Towards A Post-Quantum
   Cryptography in Blockchain I: Basic Review on Theoretical Cryptography and Quantum
   Information Theory", arXiv:2407.18966, https://arxiv.org/abs/2407.18966. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Primitives.PRG.Asymptotic
public import CslibFrontier.Crypto.Computational.DiffieHellman.CyclicGroupFamily
public import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
public import CslibFrontier.Crypto.Computational.Encryption.Cipher.Perfect
public import CslibFrontier.Crypto.Computational.Encryption.ECB
public import CslibFrontier.Crypto.Computational.Encryption.Scheme
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Computational.TrapdoorFunction.RSA
public import CslibFrontier.Crypto.Primitives.UHF.Computational
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Papers.arxiv_2407_18966.PerfectSecrecy
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Perm.Fin

/-!
# Stream Ciphers, Block Ciphers (ECB), Universal Hashing, RSA, and Diffie–Hellman

Formalizes Sections 2.2–2.6 (Definitions 2.16–2.33 and Theorem 2.6, plus algebraic and protocol
properties) of `arXiv:2407.18966` (`main.tex`, lines 265–566):

- **Section 2.2 (Stream cipher, `main.tex:265-317`)**: Definitions 2.16–2.19 (`PRGGenerator`,
  `UniformPRG`, `prgRealExperiment`, `prgIdealExperiment`, `prgAdvantage`, `PRGSecure`,
  `streamCipher`), decryption correctness (`streamCipher_correct`), impossibility of perfect
  secrecy when `ℓ < L` (`streamCipherFixed_not_perfectlySecret`), and concrete semantic-security
  reduction to PRG security (`streamCipher_ssAdv_le_add_prgAdv`).
- **Section 2.3 (Block cipher & ECB, `main.tex:319-406`)**: Definitions 2.20–2.23
  (`BlockCipherScheme`, `prpRealExperiment`, `prpIdealExperiment`, `prpAdvantage`,
  `BlockCipherSecure`, `ecbCipher`), permutation-space cardinality `|Perm[S]| = |S|!`
  (`permSpace_card`), **Theorem 2.6** (`theorem_2_6_ecb_concrete`,
  `theorem_2_6_ecb_semanticallySecure`), two-block attack without distinctness
  (`ecb_not_semanticallySecure_with_repeats`), and iterated block-cipher decryption
  (`iteratedBlockCipher_decrypt_encrypt`).
- **Section 2.4 (Universal hash functions, `main.tex:407-447`)**: Definitions 2.24–2.26
  (`HashCollision`, `uhfCollisionExperiment`, `IsEpsilonUHF`, `IsStatisticalUHF`,
  `IsComputationalUHF`) and equivalence between pairwise collision bounds and adversarial game
  advantage (`isEpsilonUHF_iff_uhfAdv_le`).
- **Section 2.5 (Public-key encryption & RSA, `main.tex:449-514`)**: Definitions 2.27–2.31
  (`TrapdoorFunctionScheme`, `rsaTrapdoorScheme`, `PublicKeyEncryptionScheme`, `rsaSecurityGame`,
  `RSAAssumption`), correctness and bijectivity of RSA, plus a formalization-note lemma
  (`rsa_secret_exponent_challenge_trivial_inversion`) showing why the literal `c = m^d` typo in
  `main.tex:504` admits trivial inversion via the public exponent `e`.
- **Section 2.6 (Key-exchange protocol & DDH, `main.tex:515-566`)**: cyclic unit group
  characterization for `(ZMod n)ˣ` (`zmod_units_card_eq_totient`, `totient_prime_eq`,
  `totient_prime_pow_and_two_mul`, `zmod_units_isCyclic_iff`), Diffie–Hellman shared-secret
  agreement (`diffieHellman_shared_secret`, `diffieHellman_keyExchange_correct`), and
  Definitions 2.32–2.33 (`ddhRealExp`, `ddhRandomExp`, `ddhAdv`, `DDHAssumption`, `CDHAssumption`).
-/

public section

namespace Papers.arxiv_2407_18966

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Section 2.2: Pseudo-random generators and stream ciphers (Defs 2.16–2.19) -/

/-- **Definition 2.16 (Pseudo-random generator — finite carrier)** (`main.tex:272-284`). -/
abbrev PRGGenerator (Seed Output : Type*) := PRG.Generator Seed Output

/-- **Definition 2.16 & 2.18 (Uniform computational PRG)** (`main.tex:272-284, 303-305`):
deterministic polynomial-time stretching generator secure against all uniform PPT tests. -/
abbrev UniformPRG (generator : List Bool → List Bool) (length : ℕ → ℕ) : Prop :=
  PseudorandomGenerator generator length

/-- **Definition 2.17 (Attack Game 4 — PRG real experiment, `b = 0`)** (`main.tex:286-301`). -/
noncomputable abbrev prgRealExperiment {Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
    (G : PRGGenerator Seed Output) (A : PRG.Adversary Output) : PMF Bool :=
  G.realExperiment A

/-- **Definition 2.17 (Attack Game 4 — PRG ideal experiment, `b = 1`)** (`main.tex:286-301`). -/
noncomputable abbrev prgIdealExperiment {Output : Type*} [Fintype Output] [Nonempty Output]
    (A : PRG.Adversary Output) : PMF Bool :=
  PRG.Generator.idealExperiment A

/-- **Definition 2.17 (PRG advantage `PRGadv`)** (`main.tex:299`). -/
noncomputable abbrev prgAdvantage {Seed Output : Type*} [Fintype Seed] [Nonempty Seed]
    [Fintype Output] [Nonempty Output]
    (G : PRGGenerator Seed Output) (A : PRG.Adversary Output) : ℝ :=
  G.advantage A

/-- **Definition 2.18 (PRG security for a family)** (`main.tex:303-305`). -/
abbrev PRGSecure {Seed Output : ℕ → Type*} [∀ n, Fintype (Seed n)] [∀ n, Nonempty (Seed n)]
    [∀ n, Fintype (Output n)] [∀ n, Nonempty (Output n)]
    (G : PRG.Family Seed Output)
    (Admissible : (∀ n, PRG.Adversary (Output n)) → Prop) : Prop :=
  G.Secure Admissible

/-- **Definition 2.19 (Stream cipher from a PRG)** (`main.tex:307-316`): given
`G : {0, 1}^ℓ → {0, 1}^L`, encrypts and decrypts messages `m ∈ {0, 1}^{≤ L}` of length `v ≤ L` by
XORing with the prefix `G(s)[0..v-1]`. -/
def streamCipher {ℓ L : ℕ} (G : BitString ℓ → BitString L) :
    Cipher (BitString ℓ) {w : List Bool // w.length ≤ L} {w : List Bool // w.length ≤ L} :=
  Cipher.ofPure (fun s m => varXor L (G s) m) (fun s c => varXor L (G s) c)

/-- Correctness of the PRG stream cipher (`main.tex:307-316`): decryption recovers `m` for every
seed `s` and message `m ∈ {0, 1}^{≤ L}`. -/
theorem streamCipher_correct {ℓ L : ℕ} (G : BitString ℓ → BitString L) :
    (streamCipher G).Correct :=
  Cipher.ofPure_correct _ _ fun s m => varXor_varXor L (G s) m

/-- Fixed-length `L`-bit PRG stream cipher as an information-theoretic `EncScheme`
(`main.tex:266-270`). -/
noncomputable def streamCipherFixedScheme {ℓ L : ℕ} (G : BitString ℓ → BitString L) :
    EncryptionScheme (BitString L) (BitString ℓ) (BitString L) :=
  EncScheme.ofPure (PMF.uniformOfFintype (BitString ℓ))
    (fun s m i => G s i ^^ m i)
    (fun s c i => G s i ^^ c i)
    (fun s m => by
      funext i
      dsimp only
      cases G s i <;> cases m i <;> rfl)

/-- Impossibility of perfect security for a stretching stream cipher (`main.tex:270`): when
`ℓ < L`, the stream cipher over `{0, 1}^L` with seed space `{0, 1}^ℓ` cannot be perfectly
secure (by Theorem 2.1). -/
theorem streamCipherFixed_not_perfectlySecret {ℓ L : ℕ} (h : ℓ < L)
    (G : BitString ℓ → BitString L) :
    ¬ PerfectlySecure (streamCipherFixedScheme G) := by
  intro hsec
  have hle := theorem_2_1_keySpace_ge_messageSpace (streamCipherFixedScheme G) hsec
  have hcardL : Nat.card (BitString L) = 2 ^ L := by
    rw [Nat.card_eq_fintype_card]; simp [BitString]
  have hcardl : Nat.card (BitString ℓ) = 2 ^ ℓ := by
    rw [Nat.card_eq_fintype_card]; simp [BitString]
  rw [hcardL, hcardl] at hle
  have hlt : 2 ^ ℓ < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) h
  omega

/-- PRG distinguisher built from a two-stage semantic-security adversary `A` against
`streamCipher G` (`main.tex:270`): for fixed challenge bit `b`, runs `A` with pad `r ∈ {0, 1}^L`
in place of `G(s)`. -/
noncomputable def streamCipherPRGDistinguisher {L : ℕ} {σ : Type}
    (A : TwoStage Unit (MessagePair {w : List Bool // w.length ≤ L})
      {w : List Bool // w.length ≤ L} Bool σ)
    (b : Bool) : PRG.Adversary (BitString L) :=
  fun r => ProbComp.eval <|
    (Cipher.variableLengthOTPCipher L).oneTimeExperiment (pure r)
      (fun m₀ m₁ => decide (m₀.1.length = m₁.1.length)) A b

/-- **Stream-cipher semantic security from PRG security** (`main.tex:270`): for any PRG
`G : {0, 1}^ℓ → {0, 1}^L` and any two-stage adversary `A` against `streamCipher G` on
equal-length messages of length `≤ L`,
`SSadv[A, streamCipher G] ≤ PRGadv[B₀, G] + PRGadv[B₁, G]`. -/
theorem streamCipher_ssAdv_le_add_prgAdv {ℓ L : ℕ} {σ : Type}
    (G : PRGGenerator (BitString ℓ) (BitString L))
    (A : TwoStage Unit (MessagePair {w : List Bool // w.length ≤ L})
      {w : List Bool // w.length ≤ L} Bool σ) :
    (Experiment.advantage
        ((streamCipher G).oneTimeExperiment (ProbComp.uniform (BitString ℓ))
          (fun m₀ m₁ => decide (m₀.1.length = m₁.1.length)) A false)
        ((streamCipher G).oneTimeExperiment (ProbComp.uniform (BitString ℓ))
          (fun m₀ m₁ => decide (m₀.1.length = m₁.1.length)) A true) : ℝ) ≤
      prgAdvantage G (streamCipherPRGDistinguisher A false) +
        prgAdvantage G (streamCipherPRGDistinguisher A true) := by
  let valid : {w : List Bool // w.length ≤ L} → {w : List Bool // w.length ≤ L} → Bool :=
    fun m₀ m₁ => decide (m₀.1.length = m₁.1.length)
  let d₀ := streamCipherPRGDistinguisher A false
  let d₁ := streamCipherPRGDistinguisher A true
  have hreal (b : Bool) :
      ProbComp.eval ((streamCipher G).oneTimeExperiment (ProbComp.uniform (BitString ℓ))
          valid A b) =
        G.realExperiment (streamCipherPRGDistinguisher A b) := by
    simp only [Cipher.oneTimeExperiment, streamCipher, Cipher.ofPure, PRG.Generator.realExperiment,
      PRG.Generator.outputDist, ProbComp.eval_bind, ProbComp.eval_uniform,
      PMF.bind_map, Function.comp_def]
    congr 1
  have hideal (b : Bool) :
      ProbComp.eval ((Cipher.variableLengthOTPCipher L).oneTimeExperiment
          (ProbComp.uniform (BitString L)) valid A b) =
        PRG.Generator.idealExperiment (streamCipherPRGDistinguisher A b) := by
    simp only [Cipher.oneTimeExperiment, PRG.Generator.idealExperiment, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    congr 1
  have hotp :
      Game.advantage (PRG.Generator.idealExperiment d₀) (PRG.Generator.idealExperiment d₁) = 0 := by
    rw [← hideal false, ← hideal true]
    exact Cipher.advantage_oneTimeExperiment_variableLengthOTPCipher L A
  have hcomb :
      Game.advantage (G.realExperiment d₀) (G.realExperiment d₁) ≤
        Game.advantage (G.realExperiment d₀) (PRG.Generator.idealExperiment d₀) +
        Game.advantage (G.realExperiment d₁) (PRG.Generator.idealExperiment d₁) := by
    generalize G.realExperiment d₀ = r₀
    generalize G.realExperiment d₁ = r₁
    generalize PRG.Generator.idealExperiment d₀ = i₀ at hotp ⊢
    generalize PRG.Generator.idealExperiment d₁ = i₁ at hotp ⊢
    have htri := Game.advantage_triangle r₀ i₀ r₁
    have htri2 := Game.advantage_triangle i₀ i₁ r₁
    rw [hotp, zero_add] at htri2
    calc
      Game.advantage r₀ r₁ ≤ Game.advantage r₀ i₀ + Game.advantage i₀ r₁ := htri
      _ ≤ Game.advantage r₀ i₀ + Game.advantage i₁ r₁ := add_le_add le_rfl htri2
      _ = Game.advantage r₀ i₀ + Game.advantage r₁ i₁ := by rw [Game.advantage_comm i₁ r₁]
  rw [Experiment.advantage, hreal false, hreal true, prgAdvantage, prgAdvantage,
    PRG.Generator.advantage_eq_game, PRG.Generator.advantage_eq_game]
  exact_mod_cast hcomb

/-! ### Section 2.3: Block ciphers, ECB mode, Theorem 2.6, and iterated ciphers (Defs 2.20–2.23) -/

/-- **Definition 2.20 (Block cipher)** (`main.tex:320-322`): deterministic keyed family of
permutations on a data block space (asymptotic word-level carrier). -/
abbrev BlockCipherScheme := BlockCipher

/-- Permutation-space cardinality (`main.tex:324`): `|Perm[S]| = |S|!`. -/
theorem permSpace_card (S : Type*) [Fintype S] [DecidableEq S] :
    Fintype.card (Equiv.Perm S) = (Fintype.card S).factorial :=
  Fintype.card_perm

/-- **Definition 2.21 (Attack Game 5 — block cipher real experiment, `b = 0`)**
(`main.tex:330-348`). -/
noncomputable abbrev prpRealExperiment {Key D : Type} [Fintype Key] [Nonempty Key]
    (E : Key → Equiv.Perm D) (A : PRF.Adversary D D) : ProbComp Bool :=
  PRP.realExperiment E A

/-- **Definition 2.21 (Attack Game 5 — block cipher ideal experiment, `b = 1`)**
(`main.tex:330-348`). -/
noncomputable abbrev prpIdealExperiment {D : Type} [Fintype D] [DecidableEq D]
    (A : PRF.Adversary D D) : ProbComp Bool :=
  PRP.idealExperiment A

/-- **Definition 2.21 (Block cipher advantage `BCadv`)** (`main.tex:345`). -/
noncomputable abbrev prpAdvantage {Key D : Type} [Fintype Key] [Nonempty Key] [Fintype D]
    [DecidableEq D] (E : Key → Equiv.Perm D) (A : PRF.Adversary D D) : ℝ≥0 :=
  PRP.advantage E A

/-- **Definition 2.22 (Block cipher security / PRP)** (`main.tex:350-352`). -/
abbrev BlockCipherSecure (E : BlockCipherScheme) : Prop :=
  E.PRP

/-- **Definition 2.23 (ECB cipher — finite typed carrier)** (`main.tex:366-381`): blockwise
encryption and decryption on sequences of data blocks. -/
abbrev ecbCipher {Key D : Type} (E : Key → Equiv.Perm D) : Cipher Key (List D) (List D) :=
  Cipher.ecb E

/-- Correctness of the ECB cipher (`main.tex:366-381`). -/
theorem ecbCipher_correct {Key D : Type} (E : Key → Equiv.Perm D) :
    (ecbCipher E).Correct :=
  Cipher.ecb_correct E

/-- **Theorem 2.6 (concrete reduction identity)** (`main.tex:383-385`): for any block cipher `E`
over `(Key, D, D)`, block bound `ℓ`, and adversary `A` restricted to sequences of at most `ℓ`
distinct blocks, `SSadv[A, ECB(E)] = 2 * BCadv[B, E]` for an `ℓ`-query reduction `B`. -/
theorem theorem_2_6_ecb_concrete {Key D σ : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D]
    (E : Key → Equiv.Perm D) (ℓ : ℕ)
    (A : TwoStage Unit (MessagePair (List D)) (List D) Bool σ) :
    Experiment.advantage
        ((ecbCipher E).oneTimeExperiment (ProbComp.uniform Key)
          (ECB.distinctAdmissible ℓ) A false)
        ((ecbCipher E).oneTimeExperiment (ProbComp.uniform Key)
          (ECB.distinctAdmissible ℓ) A true) =
      2 * PRP.advantage E (ECB.reduction ℓ A) :=
  ECB.advantage_eq_two_mul_prpAdvantage E ℓ A

/-- **Theorem 2.6 (asymptotic)** (`main.tex:383-385`): if `E` is a secure block cipher and `ℓ` is
poly-bounded (computable in unary in polynomial time), then the `ℓ`-wise ECB cipher derived from
`E`, restricted to sequences of at most `ℓ n` distinct data blocks, is semantically secure. -/
theorem theorem_2_6_ecb_semanticallySecure {E : BlockCipherScheme} (hE : BlockCipherSecure E)
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    Encryption.DEMOneTimeKeyINDCPAOn (E.ecbValid ℓ) encBits E.keyLen E.ecbEncrypt :=
  hE.ecb_demOneTimeKeyINDCPAOn hℓ

/-- Sharpness of Theorem 2.6 (`main.tex:383-385`): without the distinct-block restriction, ECB
mode fails semantic security whenever `2 ≤ ℓ n` and `1 ≤ E.blockLen n` infinitely often. -/
theorem ecb_not_semanticallySecure_with_repeats (E : BlockCipherScheme) {ℓ : ℕ → ℕ}
    (h : Filter.Frequently (fun n => 2 ≤ ℓ n ∧ 1 ≤ E.blockLen n) Filter.atTop) :
    ¬ Encryption.DEMOneTimeKeyINDCPAOn (E.ecbAdmissible ℓ) encBits E.keyLen E.ecbEncrypt :=
  E.not_demOneTimeKeyINDCPAOn_ecbEncrypt h

/-- Iterated block cipher encryption (`main.tex:397`): applies round cipher `enc` sequentially
with round keys `k₁, …, kₙ`. -/
def iteratedEncrypt {K S : Type*} (enc : K → S → S) (roundKeys : List K) (x : S) : S :=
  roundKeys.foldl (fun acc k => enc k acc) x

/-- Iterated block cipher decryption (`main.tex:401`): applies round decryption `dec` in reverse
key order `kₙ, …, k₁`. -/
def iteratedDecrypt {K S : Type*} (dec : K → S → S) (roundKeys : List K) (y : S) : S :=
  roundKeys.foldr (fun k acc => dec k acc) y

/-- Correctness of iterated block cipher decryption (`main.tex:397-402`): reversing the round keys
inverts iterated encryption whenever `dec k` is a left inverse of `enc k`. -/
theorem iteratedBlockCipher_decrypt_encrypt {K S : Type*} (enc dec : K → S → S)
    (hcorr : ∀ k, Function.LeftInverse (dec k) (enc k)) (roundKeys : List K) (x : S) :
    iteratedDecrypt dec roundKeys (iteratedEncrypt enc roundKeys x) = x := by
  induction roundKeys generalizing x with
  | nil => rfl
  | cons k ks ih =>
    change dec k (iteratedDecrypt dec ks (iteratedEncrypt enc ks (enc k x))) = x
    rw [ih (enc k x), hcorr k x]

/-! ### Section 2.4: Universal hash functions (Defs 2.24–2.26) -/

/-- **Definition 2.24 (Hash collision)** (`main.tex:408-413`): distinct messages `m₁ ≠ m₂` that
produce the same digest `H k m₁ = H k m₂` under key `k`. -/
def HashCollision {K M T : Type*} (H : K → M → T) (k : K) (m₁ m₂ : M) : Prop :=
  m₁ ≠ m₂ ∧ H k m₁ = H k m₂

/-- **Definition 2.25 (Attack Game 6 — finite collision-less security experiment)**
(`main.tex:417-430`). -/
noncomputable abbrev uhfCollisionExperiment {K M T : Type} [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq T] (H : K → M → T) (A : ProbComp (UHF.CollisionGuess M)) :
    ProbComp Bool :=
  UHF.collisionExperiment H A

/-- **Definition 2.26 (`ε`-bounded universal hash function)** (`main.tex:432-440`): for every pair
of distinct messages `m₁ ≠ m₂`, `Pr_k[H(k, m₁) = H(k, m₂)] ≤ ε`. -/
abbrev IsEpsilonUHF {K M T : Type*} [Fintype K] [Nonempty K] (H : K → M → T) (ε : ℝ≥0∞) : Prop :=
  IsUniversalHash (PMF.uniformOfFintype K) H ε

/-- **Definition 2.26 (Equivalence of pairwise and adversarial `ε`-UHF bounds)**
(`main.tex:436-440`): `H` is an `ε`-UHF iff every adversary `A` has `UHFadv(A, H) ≤ ε`. -/
theorem isEpsilonUHF_iff_uhfAdv_le {K M T : Type} [Fintype K] [Nonempty K]
    [DecidableEq M] [DecidableEq T] (H : K → M → T) (ε : ℝ≥0∞) :
    IsEpsilonUHF H ε ↔ ∀ A, ProbComp.eval (uhfCollisionExperiment H A) true ≤ ε :=
  UHF.isUniversalHash_iff_eval_collisionExperiment_le H ε

/-- **Definition 2.26 (Statistical UHF)** (`main.tex:442`): a family of hash functions that is an
`ε n`-UHF for some negligible function `ε`. -/
def IsStatisticalUHF {K M T : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (H : ∀ n, K n → M n → T n) : Prop :=
  ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ n, IsEpsilonUHF (H n) (ε n : ℝ≥0∞)

/-- **Definition 2.26 (Computational UHF)** (`main.tex:444`). -/
abbrev IsComputationalUHF {D M : Type} {K Y : D → Type} [∀ d, Fintype (K d)] [∀ d, Nonempty (K d)]
    [DecidableEq M] [∀ d, DecidableEq (Y d)]
    (encD : D ↪ List Bool) (encM : M ↪ List Bool) (setup : ℕ → ProbComp D)
    (valid : ℕ → D → M → Bool) (H : ℕ → (d : D) → K d → M → Y d) : Prop :=
  UHF.IsComputationalUHF encD encM setup valid H

/-! ### Section 2.5: Trapdoor functions, RSA, and public-key encryption (Defs 2.27–2.31) -/

/-- **Definition 2.27 (Trapdoor function scheme)** (`main.tex:450-473`). -/
abbrev TrapdoorFunctionScheme (PK SK : Type) (X Y : PK → Type) :=
  TrapdoorFunction PK SK X Y

/-- **Definition 2.28 (RSA trapdoor permutation scheme)** (`main.tex:476-486`). -/
noncomputable abbrev rsaTrapdoorScheme (gen : PMF RSADesc) :
    TrapdoorFunctionScheme RSAPublicKey RSADesc (fun pk => Fin pk.N) (fun pk => Fin pk.N) :=
  rsaTrapdoor gen

/-- Correctness of the RSA trapdoor permutation scheme (`main.tex:476-486`). -/
theorem rsaTrapdoorScheme_correct (gen : PMF RSADesc) :
    (rsaTrapdoorScheme gen).Correct :=
  rsaTrapdoor_correct gen

/-- Bijectivity of RSA encryption `x ↦ x^e mod n` on `Fin desc.modulus` (`main.tex:476-486`). -/
theorem rsaTrapdoor_bijective (desc : RSADesc) :
    Function.Bijective desc.publicKey.eval :=
  rsaEval_bijective_fin desc

/-- **Definition 2.29 (Public key encryption scheme)** (`main.tex:488-498`).
(Corrects the swapped arguments `c = Dec(s_k, m)` in `main.tex:496` to `Dec(s_k, c) = some m`.) -/
abbrev PublicKeyEncryptionScheme (PK SK M C : Type) := PKE PK SK M C

/-- **Definition 2.30 (Attack Game 6 — RSA security)** (`main.tex:500-509`, with standard public
exponent challenge `c = m^e mod n`). -/
noncomputable abbrev rsaSecurityGame (gen : RSAGen) (inverter : RSAInverter) (n : ℕ) : Game :=
  rsaInversionGame gen inverter n

/-- **Definition 2.31 (RSA assumption)** (`main.tex:511-513`). -/
abbrev RSAAssumption (gen : RSAGen) : Prop :=
  RSAOneWay gen

/-- Formalization-note witness for `main.tex:504`: if the challenger instead sent `c = m^d mod n`
(using the secret exponent `d` rather than the public exponent `e`), then applying the public
exponent `e` deterministically recovers every `m < n` via `rsaEval n e (rsaInvert n d m) = m`. -/
theorem rsa_secret_exponent_challenge_trivial_inversion (desc : RSADesc) (m : Fin desc.modulus) :
    rsaEval desc.modulus desc.e (rsaInvert desc.modulus desc.d m.val) = m.val :=
  rsaEval_rsaInvert desc m.isLt

/-! ### Section 2.6: Multiplicative groups `(ZMod n)ˣ`, Diffie–Hellman, and DDH (Defs 2.32–2.33) -/

/-- Order of `(ZMod n)ˣ` (`main.tex:516`): `|(ZMod n)ˣ| = φ(n)`. -/
theorem zmod_units_card_eq_totient (n : ℕ) [NeZero n] :
    Fintype.card (ZMod n)ˣ = Nat.totient n :=
  ZMod.card_units_eq_totient n

/-- Euler's totient for a prime `p` (`main.tex:516`): `φ(p) = p - 1`. -/
theorem totient_prime_eq {p : ℕ} (hp : p.Prime) : Nat.totient p = p - 1 :=
  Nat.totient_prime hp

/-- Euler's totient for `p^k` and `2 p^k` (`main.tex:518`): for an odd prime `p` and `k ≥ 1`,
`φ(p^k) = φ(2 p^k) = p^k - p^{k - 1}`. -/
theorem totient_prime_pow_and_two_mul {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (hk : 1 ≤ k) :
    Nat.totient (p ^ k) = p ^ k - p ^ (k - 1) ∧
      Nat.totient (2 * p ^ k) = p ^ k - p ^ (k - 1) := by
  have hpk : Nat.totient (p ^ k) = p ^ k - p ^ (k - 1) := by
    rw [Nat.totient_prime_pow hp hk]
    have hsplit : p ^ (k - 1) * p = p ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    calc
      p ^ (k - 1) * (p - 1) = p ^ (k - 1) * p - p ^ (k - 1) * 1 := Nat.mul_sub_left_distrib ..
      _ = p ^ k - p ^ (k - 1) := by rw [hsplit, mul_one]
  have hcop : Nat.Coprime 2 (p ^ k) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      obtain ⟨r, hr⟩ := hodd
      omega).pow_right k
  have h2pk : Nat.totient (2 * p ^ k) = Nat.totient (p ^ k) := by
    rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]
  exact ⟨hpk, h2pk.trans hpk⟩

/-- Characterization of cyclic unit groups `(ZMod n)ˣ` for positive `n` (`main.tex:516`):
`(ZMod n)ˣ` is cyclic iff `n ∈ {1, 2, 4}` or `n = p^k` or `n = 2 p^k` for an odd prime `p` and
`k ≥ 1`. -/
theorem zmod_units_isCyclic_iff {n : ℕ} (hn : 1 ≤ n) :
    IsCyclic (ZMod n)ˣ ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ (p k : ℕ), p.Prime ∧ Odd p ∧ 1 ≤ k ∧ (n = p ^ k ∨ n = 2 * p ^ k) := by
  have hne : n ≠ 0 := by omega
  simpa [hne] using ZMod.isCyclic_units_iff n

/-- Diffie–Hellman shared-secret identity (`main.tex:537`):
`(g ^ β) ^ α = g ^ (α * β) = (g ^ α) ^ β`. -/
theorem diffieHellman_shared_secret {G : Type*} [Monoid G] (g : G) (α β : ℕ) :
    (g ^ β) ^ α = g ^ (α * β) ∧ (g ^ α) ^ β = g ^ (α * β) := by
  constructor
  · rw [← pow_mul, mul_comm]
  · rw [← pow_mul]

/-- Correctness of the Diffie–Hellman key-exchange protocol over any prime-order group family
(`main.tex:524-538`). -/
theorem diffieHellman_keyExchange_correct (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) :
    (F.dhKeyExchange setup).Correct :=
  F.dhKeyExchange_correct setup

/-- **Definition 2.32 (Attack Game 7 — finite DDH real experiment)** (`main.tex:545-561`). -/
noncomputable abbrev ddhRealExp {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (D : G → G → G → ProbComp Bool) : Experiment :=
  ddhRealExperiment q g D

/-- **Definition 2.32 (Attack Game 7 — finite DDH random experiment)** (`main.tex:545-561`). -/
noncomputable abbrev ddhRandomExp {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q]
    [Module (ZMod q) G] (g : G) (D : G → G → G → ProbComp Bool) : Experiment :=
  ddhRandomExperiment q g D

/-- **Definition 2.32 (Finite DDH advantage `DDHadv`)** (`main.tex:557`). -/
noncomputable abbrev ddhAdv {G : Type} [AddCommGroup G] (q : ℕ) [NeZero q] [Module (ZMod q) G]
    (g : G) (D : G → G → G → ProbComp Bool) : ℝ≥0 :=
  ddhAdvantage q g D

/-- **Definition 2.33 (Decisional Diffie–Hellman assumption)** (`main.tex:563-565`) over a cyclic
group family. -/
abbrev DDHAssumption (F : CyclicGroupFamily) (setup : ℕ → PMF F.Desc) : Prop :=
  F.DDH setup

/-- **Computational Diffie–Hellman (CDH) assumption** (`main.tex:539-543`) over a prime-order
group family. -/
abbrev CDHAssumption (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) : Prop :=
  F.CDH setup

/-- Relation between finite CDH and DDH advantages (`main.tex:539-565`):
`CDHadv(A) ≤ DDHadv(cdhToDDH A) + 1 / q`. -/
theorem cdhAdvantage_le_ddhAdvantage_add {G : Type} [AddCommGroup G] [DecidableEq G]
    (q : ℕ) [NeZero q] [Module (ZMod q) G] (g : G)
    (hg : Function.Injective fun c : ZMod q => c • g) (A : G → G → ProbComp G) :
    cdhAdvantage q g A ≤ ddhAdv q g (cdhToDDH A) + 1 / q :=
  cdhAdvantage_le_ddhAdvantage_cdhToDDH_add q g hg A

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness for RSA (`p = 5, q = 11, n = 55, e = 3, d = 27`) and cyclic unit groups
(`(ZMod 11)ˣ`, `φ(11) = 10`, `φ(25) = φ(50) = 20`). -/
theorem nonvacuity_rsa_and_zmod_units :
    (∃ desc : RSADesc, desc.modulus = 55 ∧ desc.e = 3 ∧ desc.d = 27 ∧
        rsaEval 55 3 (rsaInvert 55 27 7) = 7) ∧
      IsCyclic (ZMod 11)ˣ ∧ Fintype.card (ZMod 11)ˣ = 10 ∧
      Nat.totient (5 ^ 2) = 20 ∧ Nat.totient (2 * 5 ^ 2) = 20 := by
  have hp5 : Nat.Prime 5 := by decide
  have hq11 : Nat.Prime 11 := by decide
  let desc : RSADesc :=
    { p := 5
      q := 11
      e := 3
      d := 27
      hp := hp5
      hq := hq11
      hpq := by decide
      he := by decide
      hed := by decide }
  have htot := totient_prime_pow_and_two_mul hp5 (by decide : Odd 5) (by decide : 1 ≤ 2)
  refine ⟨⟨desc, rfl, rfl, rfl,
      rsa_secret_exponent_challenge_trivial_inversion desc ⟨7, by change 7 < 5 * 11; norm_num⟩⟩,
    ZMod.isCyclic_units_prime hq11, ?_, by simpa using htot.1, by simpa using htot.2⟩
  rw [zmod_units_card_eq_totient 11, totient_prime_eq hq11]

end Papers.arxiv_2407_18966

end

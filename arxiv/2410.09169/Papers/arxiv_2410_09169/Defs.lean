module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Emanuele Frontoni,
   Marco Arnesano, Kateryna Kuznetsova, "Efficient Zero-Knowledge Proofs for Set Membership in
   Blockchain-Based Sensor Networks: A Novel OR-Aggregation Approach", arXiv:2410.09169,
   https://arxiv.org/abs/2410.09169, DOI: https://doi.org/10.3390/jsan13060078. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.RSATrapdoor
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.Ring

/-!
# Theoretical Foundations for `arXiv:2410.09169`

Formalization of Section 3 (Definitions 1–6) of Kuznetsov, Frontoni, Arnesano, and Kuznetsova,
*"Efficient Zero-Knowledge Proofs for Set Membership in Blockchain-Based Sensor Networks:
A Novel OR-Aggregation Approach"* (`arXiv:2410.09169`, `paper.md`).

All cryptographic primitives are stated on canonical upstream carriers from `Mathlib`, `Cslib`,
and `CslibFrontier` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main definitions

- `RSAPublicKey`, `RSADesc`, `rsaEval`, `rsaInvert`, `IsStandardRSAKey` (Definition 1,
  `paper.md:142-151`): RSA key generation, encryption, and decryption via
  `Cslib.Crypto.RSADesc`.
- `IsRSASolution`, `RSAOneWay` (Definition 2, `paper.md:154-155`): the RSA inversion problem
  and computational RSA assumption via `Cslib.Crypto.RSAOneWay`.
- `shortWeierstrassCurve` (Definition 3, `paper.md:161-166`): short Weierstrass elliptic curves
  `y² = x³ + a x + b` with `4 a³ + 27 b² ≠ 0` via Mathlib's `WeierstrassCurve` and
  `WeierstrassCurve.Affine.Point`.
- `IsECDiscreteLog`, `PrimeOrderGroupFamily`, `DiscreteLogAssumption` (Definition 4,
  `paper.md:169`): the Elliptic Curve Discrete Logarithm Problem (ECDLP) and its computational
  hardness assumption via `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`.
- `SigmaProtocol` (Definition 5, `paper.md:183-192`): three-move interactive protocols with
  completeness, special soundness, and special honest-verifier zero-knowledge via
  `Cslib.Crypto.Protocols.SigmaProtocol`.
- `SetMembershipProofSystem` (Definition 6, `paper.md:210-222`): generic `(Setup, Prove, Verify)`
  set membership proof systems with completeness and non-member soundness predicates.

## Main results

- `rsa_decrypt_encrypt`, `rsa_encrypt_decrypt`, `rsa_eval_bijective_fin`,
  `rsa_eval_bijective_units`: correctness and bijectivity of RSA encryption/decryption.
- `shortWeierstrassCurve_equation_iff`, `shortWeierstrassCurve_Δ`,
  `shortWeierstrassCurve_isElliptic_iff`: exact correspondence between Mathlib's `WeierstrassCurve`
  and Definition 3 (`y² = x³ + a x + b`, `4 a³ + 27 b² ≠ 0`).
-/

public section

namespace Papers.arxiv_2410_09169

/-! ### Section 3.1.1: RSA Cryptosystem and RSA Problem (Definitions 1–2) -/

/-- Public RSA parameters `(N, e)` (Definition 1, `paper.md:142-151`), recalling
`Cslib.Crypto.RSAPublicKey`. -/
abbrev RSAPublicKey := Cslib.Crypto.RSAPublicKey

/-- Full RSA key parameters `(p, q, e, d)` with distinct primes `p, q`, `N = p * q`,
`φ(N) = (p - 1) * (q - 1)`, `gcd(e, φ(N)) = 1`, and `e * d ≡ 1 [MOD φ(N)]`
(Definition 1, `paper.md:142-151`), recalling `Cslib.Crypto.RSADesc`. -/
abbrev RSADesc := Cslib.Crypto.RSADesc

/-- RSA encryption `m ↦ m ^ e mod N` (Definition 1, `paper.md:150`), recalling
`Cslib.Crypto.rsaEval`. -/
abbrev rsaEval := Cslib.Crypto.rsaEval

/-- RSA decryption `c ↦ c ^ d mod N` (Definition 1, `paper.md:151`), recalling
`Cslib.Crypto.rsaInvert`. -/
abbrev rsaInvert := Cslib.Crypto.rsaInvert

/-- The standard range condition `1 < e < φ(n)` on the public RSA exponent `e` stated in
Definition 1 (`paper.md:147`). -/
def IsStandardRSAKey (desc : RSADesc) : Prop :=
  1 < desc.e ∧ desc.e < desc.totient

/-- Characterization of `IsStandardRSAKey`. -/
theorem isStandardRSAKey_iff (desc : RSADesc) :
    IsStandardRSAKey desc ↔ 1 < desc.e ∧ desc.e < desc.totient :=
  Iff.rfl

/-- RSA decryption recovers any message `m < N` from its ciphertext `c = m ^ e mod N`
(Definition 1, `paper.md:150-151`). -/
theorem rsa_decrypt_encrypt (desc : RSADesc) {m : ℕ} (hm : m < desc.modulus) :
    rsaInvert desc.modulus desc.d (rsaEval desc.modulus desc.e m) = m :=
  Cslib.Crypto.rsaInvert_rsaEval desc hm

/-- RSA encryption recovers any ciphertext `c < N` from its decryption `c ^ d mod N`
(Definition 1, `paper.md:150-151`). -/
theorem rsa_encrypt_decrypt (desc : RSADesc) {c : ℕ} (hc : c < desc.modulus) :
    rsaEval desc.modulus desc.e (rsaInvert desc.modulus desc.d c) = c :=
  Cslib.Crypto.rsaEval_rsaInvert desc hc

/-- RSA encryption is a bijection on residues `Fin N` (Definition 1, `paper.md:150-151`). -/
theorem rsa_eval_bijective_fin (desc : RSADesc) :
    Function.Bijective desc.publicKey.eval :=
  Cslib.Crypto.rsaEval_bijective_fin desc

/-- RSA encryption `x ↦ x ^ e` is a bijection on `(ZMod N)ˣ` (Definition 1, `paper.md:150-151`). -/
theorem rsa_eval_bijective_units (desc : RSADesc) :
    Function.Bijective (fun x : (ZMod desc.modulus)ˣ ↦ x ^ desc.e) :=
  Cslib.Crypto.rsaEval_bijective_units desc

/-- Search predicate for the RSA problem (Definition 2, `paper.md:154-155`): given `(N, e)` and
ciphertext `c`, `m` is a solution iff `m ^ e ≡ c [MOD N]`. -/
def IsRSASolution (pk : RSAPublicKey) (c m : ℕ) : Prop :=
  m ^ pk.e ≡ c [MOD pk.N]

/-- Characterization of `IsRSASolution`. -/
theorem isRSASolution_iff (pk : RSAPublicKey) (c m : ℕ) :
    IsRSASolution pk c m ↔ m ^ pk.e ≡ c [MOD pk.N] :=
  Iff.rfl

/-- Decryption produces a valid solution to the RSA problem for every `c : ℕ`
(Definitions 1–2, `paper.md:150-155`). -/
theorem rsaInvert_isRSASolution (desc : RSADesc) (c : ℕ) :
    IsRSASolution desc.publicKey c (rsaInvert desc.modulus desc.d c) := by
  rw [isRSASolution_iff, Nat.ModEq]
  exact Cslib.Crypto.rsaEval_rsaInvert_mod desc c

/-- The computational RSA one-wayness assumption (Definition 2, `paper.md:154-155`), recalling
`Cslib.Crypto.RSAOneWay`. -/
abbrev RSAOneWay := Cslib.Crypto.RSAOneWay

/-! ### Section 3.1.2: Elliptic Curve Cryptography and ECDLP (Definitions 3–4) -/

/-- The short Weierstrass curve `E : y² = x³ + a x + b` over a commutative ring `K`
(Definition 3, `paper.md:161-166`), realized as Mathlib's `WeierstrassCurve K` with
`a₁ = a₂ = a₃ = 0`, `a₄ = a`, and `a₆ = b`. -/
@[expose, simps] def shortWeierstrassCurve {K : Type*} [CommRing K] (a b : K) :
    WeierstrassCurve K :=
  ⟨0, 0, 0, a, b⟩

/-- The affine equation of `shortWeierstrassCurve a b` is literally `y² = x³ + a * x + b`
(Definition 3, `paper.md:163`). -/
theorem shortWeierstrassCurve_equation_iff {K : Type*} [CommRing K] (a b x y : K) :
    (shortWeierstrassCurve a b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [shortWeierstrassCurve]

/-- The discriminant of `shortWeierstrassCurve a b` equals `-16 * (4 * a ^ 3 + 27 * b ^ 2)`
(Definition 3, `paper.md:165`). -/
theorem shortWeierstrassCurve_Δ {K : Type*} [CommRing K] (a b : K) :
    (shortWeierstrassCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, shortWeierstrassCurve]
  ring

/-- Over a field `K` of characteristic not `2`, the discriminant of `shortWeierstrassCurve a b`
is nonzero iff `4 * a ^ 3 + 27 * b ^ 2 ≠ 0` (Definition 3, `paper.md:165`). -/
theorem shortWeierstrassCurve_Δ_ne_zero_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    (shortWeierstrassCurve a b).Δ ≠ 0 ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  rw [shortWeierstrassCurve_Δ]
  have h16 : (-16 : K) ≠ 0 := by
    have hpow : ((2 : K) ^ 4) ≠ 0 := pow_ne_zero 4 h2
    have heq : (-16 : K) = -((2 : K) ^ 4) := by ring
    rw [heq]
    exact neg_ne_zero.mpr hpow
  exact mul_ne_zero_iff_left h16

/-- Over a field `K` of characteristic not `2`, `shortWeierstrassCurve a b` is nonsingular
(elliptic, with `WeierstrassCurve.Affine.Point` forming an abelian group with identity `0`)
iff `4 * a ^ 3 + 27 * b ^ 2 ≠ 0` (Definition 3, `paper.md:165-166`). -/
theorem shortWeierstrassCurve_isUnit_Δ_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (a b : K) :
    IsUnit (shortWeierstrassCurve a b).Δ ↔ 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
  rw [isUnit_iff_ne_zero, shortWeierstrassCurve_Δ_ne_zero_iff h2]

/-- The Elliptic Curve Discrete Logarithm Problem (ECDLP) search relation
(Definition 4, `paper.md:169`): given points `P` and `Q` on an elliptic curve `W` over `K`,
an integer `k : ℤ` is a discrete logarithm of `Q` to base `P` iff `k • P = Q`. -/
def IsECDiscreteLog {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve K}
    (P Q : W.toAffine.Point) (k : ℤ) : Prop :=
  k • P = Q

/-- Characterization of `IsECDiscreteLog`. -/
theorem isECDiscreteLog_iff {K : Type*} [Field K] [DecidableEq K] {W : WeierstrassCurve K}
    (P Q : W.toAffine.Point) (k : ℤ) :
    IsECDiscreteLog P Q k ↔ k • P = Q :=
  Iff.rfl

/-- Canonical computational prime-order group family carrier (`Cslib.Crypto.PrimeOrderGroupFamily`)
for the computational discrete logarithm / ECDLP assumption (Section 3.1.2 & Section 4.1). -/
abbrev PrimeOrderGroupFamily := Cslib.Crypto.PrimeOrderGroupFamily

/-- The computational discrete logarithm assumption on a prime-order group family
(Definition 4 & Section 4.1(3b), `paper.md:169, 245`), recalling
`Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`. -/
abbrev DiscreteLogAssumption :=
  @Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog

/-! ### Section 3.2: Sigma Protocols (Definition 5) -/

/-- A three-move Sigma protocol `(commit, respond, verify)` (Definition 5, `paper.md:183-192`),
recalling `Cslib.Crypto.Protocols.SigmaProtocol`. -/
abbrev SigmaProtocol := Cslib.Crypto.Protocols.SigmaProtocol

/-! ### Section 3.3: Set Membership Proof Systems (Definition 6) -/

/-- A set membership proof system `(Setup, Prove, Verify)` for finite sets over `Elem`
(Definition 6, `paper.md:210-215`): `setup` maps a finite set `S` to public parameters `pp`,
`prove` takes `(pp, x)` and samples a proof `π`, and `verify` checks `(pp, π)`. -/
@[ext] structure SetMembershipProofSystem (Elem Param Proof : Type*) where
  /-- Generates public parameters `pp` for the finite set `S`. -/
  setup : Finset Elem → Param
  /-- Generates a (possibly randomized) proof `π` that `x ∈ S`. -/
  prove : Param → Elem → PMF Proof
  /-- Deterministic verifier returning `true` (`1`) iff the proof is valid. -/
  verify : Param → Proof → Bool

namespace SetMembershipProofSystem

variable {Elem Param Proof : Type*} (sys : SetMembershipProofSystem Elem Param Proof)

/-- Acceptance predicate: the verifier accepts proof `π` under public parameters `pp`. -/
def Accepts (pp : Param) (π : Proof) : Prop :=
  sys.verify pp π = true

/-- Characterization of `SetMembershipProofSystem.Accepts`. -/
theorem accepts_iff (pp : Param) (π : Proof) :
    sys.Accepts pp π ↔ sys.verify pp π = true :=
  Iff.rfl

/-- Completeness of a set membership proof system (Definition 6(1), `paper.md:219`):
for every finite set `S` and every `x ∈ S`, every proof in the support of `prove (setup S) x`
is accepted by `verify (setup S)`. -/
def CompleteOn (S : Finset Elem) : Prop :=
  ∀ x ∈ S, ∀ π ∈ (sys.prove (sys.setup S) x).support, sys.Accepts (sys.setup S) π

/-- Global completeness over all finite sets `S : Finset Elem`. -/
def Complete : Prop :=
  ∀ S : Finset Elem, sys.CompleteOn S

/-- Global completeness implies completeness on every finite set `S`. -/
theorem Complete.on {sys : SetMembershipProofSystem Elem Param Proof} (h : sys.Complete)
    (S : Finset Elem) : sys.CompleteOn S :=
  h S

/-- Non-member soundness against honest-prover transfer on a finite set `S`: no non-member
`x ∉ S` can have a proof generated by `prove (setup S) x` accepted by `verify (setup S)`
(a necessary condition for Definition 6(2), `paper.md:220`). -/
def SoundAgainstProveOn (S : Finset Elem) : Prop :=
  ∀ x ∉ S, ∀ π ∈ (sys.prove (sys.setup S) x).support, ¬ sys.Accepts (sys.setup S) π

/-- Collision obstruction for any set membership proof system: if two finite sets `S₁` and `S₂`
produce identical public parameters `setup S₁ = setup S₂` and there exists `x ∈ S₂ \ S₁`, then
completeness on `S₂` implies that every proof in the support of `prove (setup S₁) x` is accepted
under `setup S₁`, violating `SoundAgainstProveOn S₁`. -/
theorem not_soundAgainstProveOn_of_setup_eq {S₁ S₂ : Finset Elem} {x : Elem}
    (hsetup : sys.setup S₁ = sys.setup S₂) (hx₂ : x ∈ S₂) (hx₁ : x ∉ S₁)
    (hcomp : sys.CompleteOn S₂) :
    ¬ sys.SoundAgainstProveOn S₁ := by
  intro hsound
  obtain ⟨π, hπ⟩ := (sys.prove (sys.setup S₂) x).support_nonempty
  have hacc : sys.Accepts (sys.setup S₂) π := hcomp x hx₂ π hπ
  rw [← hsetup] at hπ hacc
  exact hsound x hx₁ π hπ hacc

end SetMembershipProofSystem

end Papers.arxiv_2410_09169

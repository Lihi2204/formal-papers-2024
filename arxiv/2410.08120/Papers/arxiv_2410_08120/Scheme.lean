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

public import Papers.arxiv_2410_08120.Bilinear
public import Papers.arxiv_2410_08120.PREModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# The Chen–Fan–Tseng Key-Aggregate Proxy Re-Encryption Scheme

Formalization of Section 3 of Chen, Fan, and Tseng,
*CCA-Secure Key-Aggregate Proxy Re-Encryption for Secure Cloud Storage* (`arXiv:2410.08120`,
`main.tex:296-524`):

* **Section 3.2 (`main.tex:318-431`)**: concrete system parameters `KAPREParams`, key-aggregate
  vector `DeltaVec` (`Δ_i = ⟨g₁, …, g_n, g_{n+2}, …, g_{2n}⟩`, explicitly omitting `g_{n+1}`),
  the eight algorithms `Setup`, `KeyGen`, `ReKeyGen`, `Enc₂`, `Enc₁`, `ReEnc`, `Dec₂`, `Dec₁`,
  and the six ciphertext validity equations `(Eq. 1)`–`(Eq. 6)`.
* **Section 3.2.3 (`main.tex:339-346`)**: concrete 10-type delegation example
  `S = {1, 3, 5, 8, 9}` (`reKeyGen_example_ten`).
* **Section 3.3 (`main.tex:432-524`)**: full algebraic correctness proofs for `ReEnc`, `Dec₁`,
  `Dec₂`, randomized batch verification `(Eq. 5)`, and bundled `kapreScheme_isCorrect`.

## Main definitions

* `Papers.arxiv_2410_08120.KAPREParams`, `DeltaVec`, `PublicKey`, `SecretKey`, `ReKey`,
  `Ciphertext2`, `Ciphertext1`
* `Papers.arxiv_2410_08120.eq1Check`–`eq6Check`
* `Papers.arxiv_2410_08120.reKeyGenDet`, `enc2Det`, `enc1Det`, `reEncAlgo`, `dec2Algo`, `dec1Algo`
* `Papers.arxiv_2410_08120.kapreScheme`: the proposed scheme packaged as a `KAPREScheme`.

## Main results

* `Papers.arxiv_2410_08120.reEnc_enc2Det`: Section 3.3 item 1 (`main.tex:437-500`) — re-encrypting
  a valid level-2 ciphertext yields the exact corresponding level-1 ciphertext.
* `Papers.arxiv_2410_08120.dec1_enc1Det`: Section 3.3 item 2 (`main.tex:505-513`).
* `Papers.arxiv_2410_08120.dec2_enc2Det`: Section 3.3 item 3 (`main.tex:514-523`).
* `Papers.arxiv_2410_08120.kapreScheme_isCorrect`: full `KAPREScheme.IsCorrect` proof.
* `Papers.arxiv_2410_08120.eq5Check_soundness`: randomized batch verification `(Eq. 5)` fails to
  catch a violation of `(Eq. 1) ∧ (Eq. 2)` with probability at most `1 / (p - 1)`.
-/

public section

namespace Papers.arxiv_2410_08120

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal BigOperators

/-- Public system parameters for the Chen–Fan–Tseng KA-PRE scheme (Section 3.2.1,
`main.tex:321-324`): a prime-order symmetric bilinear group `B`, generators `d, u, v, w ∈ G`,
total number of file types `n ≥ 1`, an XOR message space `M` (an abelian group of exponent `2`),
and hash functions `H : G × M → ZMod p` and `H₁ : GT × G → M`. -/
structure KAPREParams where
  /-- Underlying prime-order symmetric bilinear group `(G, GT, p, e, g)`. -/
  B : SymmetricBilinearGroup
  /-- Public generator `d ∈ G`. -/
  d : B.G
  /-- `d` is a generator (`d ≠ 0`). -/
  d_ne_zero : d ≠ 0
  /-- Public generator `u ∈ G`. -/
  u : B.G
  /-- `u` is a generator (`u ≠ 0`). -/
  u_ne_zero : u ≠ 0
  /-- Public generator `v ∈ G`. -/
  v : B.G
  /-- `v` is a generator (`v ≠ 0`). -/
  v_ne_zero : v ≠ 0
  /-- Public generator `w ∈ G`. -/
  w : B.G
  /-- `w` is a generator (`w ≠ 0`). -/
  w_ne_zero : w ≠ 0
  /-- Total number of file types `n ≥ 1`. -/
  n : ℕ
  /-- At least one file type exists (`0 < n`). -/
  n_pos : 0 < n
  /-- Message space `M` equipped with involutive XOR operation `+`. -/
  M : Type
  /-- Abelian group structure on `M`. -/
  [addCommGroupM : AddCommGroup M]
  /-- Decidable equality on `M`. -/
  [decEqM : DecidableEq M]
  /-- Characteristic-2 (XOR self-cancellation) law `m + m = 0`. -/
  xor_self : ∀ m : M, m + m = 0
  /-- Hash function `H : G × M → ZMod p`. -/
  H : B.G → M → ZMod B.p
  /-- Hash function `H₁ : GT × G → M`. -/
  H₁ : B.GT → B.G → M

namespace KAPREParams

variable (P : KAPREParams)

/-- `AddCommGroup` on `P.M`. -/
instance instAddCommGroupM : AddCommGroup P.M := P.addCommGroupM

/-- `DecidableEq` on `P.M`. -/
instance instDecidableEqM : DecidableEq P.M := P.decEqM

/-- XOR self-cancellation on the left: `x + (x + y) = y`. -/
theorem xor_cancel_left (x y : P.M) : x + (x + y) = y := by
  rw [← add_assoc, P.xor_self, zero_add]

/-- XOR self-cancellation on the right: `(x + y) + y = x`. -/
theorem xor_cancel_right (x y : P.M) : (x + y) + y = x := by
  rw [add_assoc, P.xor_self, add_zero]

/-- Negation equals identity in an XOR message space: `-x = x`. -/
theorem neg_eq_self (x : P.M) : -x = x :=
  (eq_neg_of_add_eq_zero_left (P.xor_self x)).symm

end KAPREParams

/-- The punctured power vector `Δ_i = ⟨g₁, …, g_n, g_{n+2}, …, g_{2n}⟩` (`main.tex:328`),
structurally omitting the secret target term `g_{n+1}`. -/
@[ext] structure DeltaVec (G : Type) (n : ℕ) where
  /-- Entries `g₁, …, g_n` (0-indexed: `low i` represents `g_{i + 1}`). -/
  low : Fin n → G
  /-- Entries `g_{n+2}, …, g_{2n}` (0-indexed: `high j` represents `g_{n + 2 + j}`). -/
  high : Fin (n - 1) → G
  deriving DecidableEq

namespace DeltaVec

/-- Construct `Δ_i` from secret scalar `a₃ ∈ ZMod p`: `g_ρ = a₃^ρ • g` for `ρ ∈ {1,…,2n}\{n+1}`.
-/
def ofScalar (B : SymmetricBilinearGroup) (n : ℕ) (a3 : ZMod B.p) : DeltaVec B.G n where
  low i := (a3 ^ (i.val + 1)) • B.g
  high j := (a3 ^ (n + 2 + j.val)) • B.g

/-- Complement entry `g_{n + 1 - (ν + 1)} = g_{n - ν}` for file type `ν : Fin n`. -/
def complement {G : Type} {n : ℕ} (Δ : DeltaVec G n) (ν : Fin n) : G :=
  Δ.low ⟨n - 1 - ν.val, by omega⟩

/-- Shifted entry `g_{n + 1 - (ν + 1) + (ρ + 1)} = g_{n + 1 + ρ - ν}` for `ν ≠ ρ`,
which always lies in `{2, …, 2n} \ {n + 1}` and hence in `Δ`. -/
def shift {G : Type} {n : ℕ} (Δ : DeltaVec G n) (ν ρ : Fin n) (hne : ν ≠ ρ) : G :=
  if h : ρ.val < ν.val then
    Δ.low ⟨n + ρ.val - ν.val, by omega⟩
  else
    Δ.high ⟨ρ.val - ν.val - 1, by
      have hne' : ν.val ≠ ρ.val := fun heq => hne (Fin.ext heq)
      omega⟩

/-- Exponent formula for `complement` on `ofScalar`. -/
theorem complement_ofScalar (B : SymmetricBilinearGroup) (n : ℕ) (a3 : ZMod B.p) (ν : Fin n) :
    (ofScalar B n a3).complement ν = (a3 ^ (n - ν.val)) • B.g := by
  simp only [complement, ofScalar]
  have h : n - 1 - ν.val + 1 = n - ν.val := by omega
  rw [h]

/-- Exponent formula for `shift` on `ofScalar`. -/
theorem shift_ofScalar (B : SymmetricBilinearGroup) (n : ℕ) (a3 : ZMod B.p)
    (ν ρ : Fin n) (hne : ν ≠ ρ) :
    (ofScalar B n a3).shift ν ρ hne = (a3 ^ (n - ν.val + (ρ.val + 1))) • B.g := by
  simp only [shift, ofScalar]
  split_ifs with h
  · have he : n + ρ.val - ν.val + 1 = n - ν.val + (ρ.val + 1) := by omega
    rw [he]
  · have hne' : ν.val ≠ ρ.val := fun heq => hne (Fin.ext heq)
    have he : n + 2 + (ρ.val - ν.val - 1) = n - ν.val + (ρ.val + 1) := by omega
    rw [he]

end DeltaVec

/-- User public key `pk_i = (g^{a_{i,1}}, g^{a_{i,2}}, Δ_i)` (Section 3.2.2, `main.tex:328`). -/
@[ext] structure PublicKey (P : KAPREParams) where
  /-- First public-key element `g^{a_{i,1}}`. -/
  pk1 : P.B.G
  /-- Second public-key element `g^{a_{i,2}}`. -/
  pk2 : P.B.G
  /-- Punctured power vector `Δ_i = ⟨g₁, …, g_n, g_{n+2}, …, g_{2n}⟩`. -/
  delta : DeltaVec P.B.G P.n

instance instDecidableEqPublicKey (P : KAPREParams) : DecidableEq (PublicKey P) := fun a b =>
  decidable_of_iff (a.pk1 = b.pk1 ∧ a.pk2 = b.pk2 ∧ a.delta = b.delta) (by
    cases a; cases b; simp [PublicKey.mk.injEq])

/-- User secret key `sk_i = (a_{i,1}, a_{i,2}, a_{i,3})` (Section 3.2.2, `main.tex:328`),
with `a_{i,1} ∈ (ZMod p)ˣ` so `1 / a_{i,1}` is well-defined in `ReKeyGen`, `Dec₂`, and `Dec₁`. -/
@[ext] structure SecretKey (P : KAPREParams) where
  /-- Invertible first secret exponent `a_{i,1} ∈ (ZMod p)ˣ`. -/
  a1 : (ZMod P.B.p)ˣ
  /-- Second secret exponent `a_{i,2} ∈ ZMod p`. -/
  a2 : ZMod P.B.p
  /-- Third secret exponent `a_{i,3} ∈ ZMod p` generating `Δ_i`. -/
  a3 : ZMod P.B.p

/-- Constant-size aggregate re-encryption key `rk_{i →_S j} = (r₁, r₂) ∈ G × G`
(Section 3.2.3, `main.tex:335-336`): always two group elements independent of `|S|` and `n`. -/
@[ext] structure ReKey (P : KAPREParams) where
  /-- First re-encryption key component `r₁ = (g^{a_{j,1}})^{1/a_{i,1}}`. -/
  r1 : P.B.G
  /-- Second aggregate component `r₂ = (∏_{ν ∈ S} g_{n+1-ν})^{a_{i,2}}`. -/
  r2 : P.B.G

/-- Second-level ciphertext `C = (k, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉)`
(Section 3.2.4, `main.tex:352-360`). -/
@[ext] structure Ciphertext2 (P : KAPREParams) where
  /-- Scalar tag `k ∈ ZMod p`. -/
  k : ZMod P.B.p
  /-- Component `c₁ = d^r`. -/
  c1 : P.B.G
  /-- Component `c₂ = g^{a_{i,1} r}`. -/
  c2 : P.B.G
  /-- Component `c₃ = g^t`. -/
  c3 : P.B.G
  /-- Component `c₄ = (g^{a_{i,2}} · g_ρ)^t`. -/
  c4 : P.B.G
  /-- Masked payload `c₅ = H₁(K, d^r) ⊕ m ⊕ H₁(e(g₁, g_n)^t, d^r)`. -/
  c5 : P.M
  /-- First validity tag `c₆ = (u^h · v^k · w)^r`. -/
  c6 : P.B.G
  /-- Re-encryption validity tag `c₇ = (u^{h'} · v^k · w)^r`. -/
  c7 : P.B.G
  /-- Fresh group element `c₈ = g^η`. -/
  c8 : P.B.G
  /-- Verification tag `c₉ = H₁(K, g^η)`. -/
  c9 : P.M

instance instDecidableEqCiphertext2 (P : KAPREParams) : DecidableEq (Ciphertext2 P) :=
  fun a b =>
    decidable_of_iff
      (a.k = b.k ∧ a.c1 = b.c1 ∧ a.c2 = b.c2 ∧ a.c3 = b.c3 ∧ a.c4 = b.c4 ∧
        a.c5 = b.c5 ∧ a.c6 = b.c6 ∧ a.c7 = b.c7 ∧ a.c8 = b.c8 ∧ a.c9 = b.c9)
      (by cases a; cases b; simp [Ciphertext2.mk.injEq])

/-- First-level ciphertext `C' = (k, c₁', c₂', c₃', c₄', c₅', c₆')`
(Section 3.2.5, `main.tex:380-384`). -/
@[ext] structure Ciphertext1 (P : KAPREParams) where
  /-- Scalar tag `k ∈ ZMod p`. -/
  k : ZMod P.B.p
  /-- Component `c₁' = d^r`. -/
  c1 : P.B.G
  /-- Target-group component `c₂' = e(g^{a_{j,1}}, g)^r`. -/
  c2 : P.B.GT
  /-- Masked payload `c₃' = H₁(K, d^r) ⊕ m`. -/
  c3 : P.M
  /-- Validity tag `c₄' = (u^h · v^k · w)^r`. -/
  c4 : P.B.G
  /-- Fresh group element `c₅' = g^η`. -/
  c5 : P.B.G
  /-- Verification tag `c₆' = H₁(K, g^η)`. -/
  c6 : P.M

instance instDecidableEqCiphertext1 (P : KAPREParams) : DecidableEq (Ciphertext1 P) :=
  fun a b =>
    decidable_of_iff
      (a.k = b.k ∧ a.c1 = b.c1 ∧ a.c2 = b.c2 ∧ a.c3 = b.c3 ∧
        a.c4 = b.c4 ∧ a.c5 = b.c5 ∧ a.c6 = b.c6)
      (by cases a; cases b; simp [Ciphertext1.mk.injEq])

/-! ### The Eight Algorithms and Validity Equations `(Eq. 1)`–`(Eq. 6)` -/

/-- Derive the canonical public key from a secret key `sk`. -/
@[expose, simps] def pkOfSk (P : KAPREParams) (sk : SecretKey P) : PublicKey P where
  pk1 := (sk.a1 : ZMod P.B.p) • P.B.g
  pk2 := sk.a2 • P.B.g
  delta := DeltaVec.ofScalar P.B P.n sk.a3

/-- `KeyGen` (Section 3.2.2, `main.tex:325-328`): samples `a₁ ∈ (ZMod p)ˣ` and `a₂, a₃ ∈ ZMod p`
uniformly at random and outputs `(pk, sk)`. -/
@[expose] noncomputable def keyGenAlgo (P : KAPREParams) (_i : ℕ) :
    ProbComp (PublicKey P × SecretKey P) := do
  let a1 ← $ᵗ (ZMod P.B.p)ˣ
  let a2 ← $ᵗ ZMod P.B.p
  let a3 ← $ᵗ ZMod P.B.p
  let sk : SecretKey P := ⟨a1, a2, a3⟩
  pure (pkOfSk P sk, sk)

/-- Evaluation of `keyGenAlgo` as an explicit `PMF.bind` over `(a₁, a₂, a₃)`. -/
theorem keyGenAlgo_eval (P : KAPREParams) (i : ℕ) :
    ProbComp.eval (keyGenAlgo P i) =
      (PMF.uniformOfFintype (ZMod P.B.p)ˣ).bind fun a1 =>
        (PMF.uniformOfFintype (ZMod P.B.p)).bind fun a2 =>
          (PMF.uniformOfFintype (ZMod P.B.p)).bind fun a3 =>
            PMF.pure (pkOfSk P ⟨a1, a2, a3⟩, ⟨a1, a2, a3⟩) := by
  simp only [keyGenAlgo, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Deterministic `ReKeyGen` (Section 3.2.3, `main.tex:329-337`):
`rk_{i →_S j} = (pk_{j,1}^{1/a_{i,1}}, (∏_{ν ∈ S} g_{n+1-ν})^{a_{i,2}})`. -/
@[expose, simps] def reKeyGenDet (P : KAPREParams) (S : Finset (Fin P.n)) (sk_i : SecretKey P)
    (pk_j : PublicKey P) : ReKey P where
  r1 := ((sk_i.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • pk_j.pk1
  r2 := sk_i.a2 • ∑ ν ∈ S, (DeltaVec.ofScalar P.B P.n sk_i.a3).complement ν

/-- Deterministic body of `Enc₂` (Section 3.2.4, `main.tex:347-360`) given randomness
`(t, k, r, η) ∈ (ZMod p)^4`. -/
@[expose] def enc2Det (P : KAPREParams) (pk : PublicKey P) (ρ : Fin P.n) (m : P.M)
    (t k r η : ZMod P.B.p) : Ciphertext2 P :=
  let K : P.B.GT := r • P.B.Z
  let c1 : P.B.G := r • P.d
  let c2 : P.B.G := r • pk.pk1
  let c3 : P.B.G := t • P.B.g
  let c4 : P.B.G := t • (pk.pk2 + pk.delta.low ρ)
  let g1 : P.B.G := pk.delta.low ⟨0, P.n_pos⟩
  let gn : P.B.G := pk.delta.low ⟨P.n - 1, Nat.sub_lt P.n_pos Nat.zero_lt_one⟩
  let c5 : P.M := P.H₁ K c1 + m + P.H₁ (t • P.B.e g1 gn) c1
  let h : ZMod P.B.p := P.H c1 c5
  let h' : ZMod P.B.p := P.H c1 (P.H₁ K c1 + m)
  let c6 : P.B.G := r • (h • P.u + k • P.v + P.w)
  let c7 : P.B.G := r • (h' • P.u + k • P.v + P.w)
  let c8 : P.B.G := η • P.B.g
  let c9 : P.M := P.H₁ K c8
  ⟨k, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩

/-- Probabilistic `Enc₂` (Section 3.2.4, `main.tex:347-360`). -/
@[expose] noncomputable def enc2Algo (P : KAPREParams) (pk : PublicKey P) (ρ : Fin P.n) (m : P.M) :
    ProbComp (Ciphertext2 P) := do
  let t ← $ᵗ ZMod P.B.p
  let k ← $ᵗ ZMod P.B.p
  let r ← $ᵗ ZMod P.B.p
  let η ← $ᵗ ZMod P.B.p
  pure (enc2Det P pk ρ m t k r η)

/-- Evaluation of `enc2Algo` as an explicit `PMF.bind` over `(t, k, r, η)`. -/
theorem enc2Algo_eval (P : KAPREParams) (pk : PublicKey P) (ρ : Fin P.n) (m : P.M) :
    ProbComp.eval (enc2Algo P pk ρ m) =
      (PMF.uniformOfFintype (ZMod P.B.p)).bind fun t =>
        (PMF.uniformOfFintype (ZMod P.B.p)).bind fun k =>
          (PMF.uniformOfFintype (ZMod P.B.p)).bind fun r =>
            (PMF.uniformOfFintype (ZMod P.B.p)).bind fun η =>
              PMF.pure (enc2Det P pk ρ m t k r η) := by
  simp only [enc2Algo, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Deterministic body of `Enc₁` (Section 3.2.5, `main.tex:376-384`) given randomness
`(k, r, η) ∈ (ZMod p)^3`. -/
@[expose, simps] def enc1Det (P : KAPREParams) (pk : PublicKey P) (m : P.M)
    (k r η : ZMod P.B.p) : Ciphertext1 P :=
  let K : P.B.GT := r • P.B.Z
  let c1 : P.B.G := r • P.d
  let c2 : P.B.GT := r • P.B.e pk.pk1 P.B.g
  let c3 : P.M := P.H₁ K c1 + m
  let h : ZMod P.B.p := P.H c1 c3
  let c4 : P.B.G := r • (h • P.u + k • P.v + P.w)
  let c5 : P.B.G := η • P.B.g
  let c6 : P.M := P.H₁ K c5
  ⟨k, c1, c2, c3, c4, c5, c6⟩

/-- Probabilistic `Enc₁` (Section 3.2.5, `main.tex:376-384`). -/
@[expose] noncomputable def enc1Algo (P : KAPREParams) (pk : PublicKey P) (m : P.M) :
    ProbComp (Ciphertext1 P) := do
  let k ← $ᵗ ZMod P.B.p
  let r ← $ᵗ ZMod P.B.p
  let η ← $ᵗ ZMod P.B.p
  pure (enc1Det P pk m k r η)

/-- Evaluation of `enc1Algo` as an explicit `PMF.bind` over `(k, r, η)`. -/
theorem enc1Algo_eval (P : KAPREParams) (pk : PublicKey P) (m : P.M) :
    ProbComp.eval (enc1Algo P pk m) =
      (PMF.uniformOfFintype (ZMod P.B.p)).bind fun k =>
        (PMF.uniformOfFintype (ZMod P.B.p)).bind fun r =>
          (PMF.uniformOfFintype (ZMod P.B.p)).bind fun η =>
            PMF.pure (enc1Det P pk m k r η) := by
  simp only [enc1Algo, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- Validity check `(Eq. 1)` (`main.tex:365`): `e(c₁, u^h · v^k · w) = e(c₆, d)` with
`h = H(c₁, c₅)`. -/
@[expose] def eq1Check (P : KAPREParams) (C : Ciphertext2 P) : Bool :=
  let h := P.H C.c1 C.c5
  decide (P.B.e C.c1 (h • P.u + C.k • P.v + P.w) = P.B.e C.c6 P.d)

/-- Validity check `(Eq. 2)` (`main.tex:368`): `e(c₁, g^{a_{i,1}}) = e(c₂, d)`. -/
@[expose] def eq2Check (P : KAPREParams) (pk : PublicKey P) (C : Ciphertext2 P) : Bool :=
  decide (P.B.e C.c1 pk.pk1 = P.B.e C.c2 P.d)

/-- Validity check `(Eq. 3)` (`main.tex:371`): `e(c₃, g^{a_{i,2}} · g_ρ) = e(c₄, g)`. -/
@[expose] def eq3Check (P : KAPREParams) (pk : PublicKey P) (ρ : Fin P.n) (C : Ciphertext2 P) :
    Bool :=
  decide (P.B.e C.c3 (pk.pk2 + pk.delta.low ρ) = P.B.e C.c4 P.B.g)

/-- Validity check `(Eq. 4)` (`main.tex:387`): `e(c₁', u^h · v^k · w) = e(c₄', d)` with
`h = H(c₁', c₃')`. -/
@[expose] def eq4Check (P : KAPREParams) (C' : Ciphertext1 P) : Bool :=
  let h := P.H C'.c1 C'.c3
  decide (P.B.e C'.c1 (h • P.u + C'.k • P.v + P.w) = P.B.e C'.c4 P.d)

/-- Randomized batch verification `(Eq. 5)` (`main.tex:408`) combining `(Eq. 1)` and `(Eq. 2)`
with random weights `d₁, d₂ ∈ (ZMod p)ˣ`. -/
@[expose] def eq5Check (P : KAPREParams) (pk : PublicKey P) (C : Ciphertext2 P)
    (d1 d2 : (ZMod P.B.p)ˣ) : Bool :=
  let h := P.H C.c1 C.c5
  decide (P.B.e C.c1
      ((d1 : ZMod P.B.p) • pk.pk1 + (d2 : ZMod P.B.p) • (h • P.u + C.k • P.v + P.w)) =
    P.B.e ((d1 : ZMod P.B.p) • C.c2 + (d2 : ZMod P.B.p) • C.c6) P.d)

/-- Verification equation `(Eq. 6)` (`main.tex:427`): `H₁(K, c₅') = c₆'`. -/
@[expose] def eq6Check (P : KAPREParams) (K : P.B.GT) (C' : Ciphertext1 P) : Bool :=
  decide (P.H₁ K C'.c5 = C'.c6)

/-- Semantic characterization of `(Eq. 6)`. -/
theorem eq6Check_eq_decide (P : KAPREParams) (K : P.B.GT) (C' : Ciphertext1 P) :
    eq6Check P K C' = decide (P.H₁ K C'.c5 = C'.c6) := rfl

/-- `ReEnc` (Section 3.2.6, `main.tex:392-404`): checks `ρ ∈ S` and `(Eq. 1)`–`(Eq. 3)`, then
transforms level-2 ciphertext `C` for user `i` into level-1 ciphertext `C'` for user `j`. -/
@[expose] def reEncAlgo (P : KAPREParams) (S : Finset (Fin P.n)) (pk_i : PublicKey P) (rk : ReKey P)
    (ρ : Fin P.n) (C : Ciphertext2 P) : Option (Ciphertext1 P) :=
  if decide (ρ ∈ S) && eq1Check P C && eq2Check P pk_i C && eq3Check P pk_i ρ C then
    let c1' := C.c1
    let c2' := P.B.e C.c2 rk.r1
    let num := P.B.e (∑ ν ∈ S, pk_i.delta.complement ν) C.c4
    let shiftSum : P.B.G :=
      ∑ ν ∈ (S.erase ρ).attach, pk_i.delta.shift ν.val ρ (Finset.ne_of_mem_erase ν.prop)
    let den := P.B.e (rk.r2 + shiftSum) C.c3
    let c3' := C.c5 + P.H₁ (num - den) C.c1
    some ⟨C.k, c1', c2', c3', C.c7, C.c8, C.c9⟩
  else
    none

/-- `Dec₂` (Section 3.2.7, `main.tex:411-418`): verifies `(Eq. 1)`–`(Eq. 3)`, recovers
`K = e(c₂, g)^{1/a_{i,1}}`, checks `H₁(K, c₈) = c₉`, and outputs
`H₁(K, c₁) ⊕ c₅ ⊕ H₁(e(c₃, g_{n+1}), c₁)`. -/
@[expose] def dec2Algo (P : KAPREParams) (pk_i : PublicKey P) (sk_i : SecretKey P)
    (ρ : Fin P.n) (C : Ciphertext2 P) : Option P.M :=
  if eq1Check P C && eq2Check P pk_i C && eq3Check P pk_i ρ C then
    let K := ((sk_i.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • P.B.e C.c2 P.B.g
    if P.H₁ K C.c8 = C.c9 then
      let gn1 := (sk_i.a3 ^ (P.n + 1)) • P.B.g
      some (P.H₁ K C.c1 + C.c5 + P.H₁ (P.B.e C.c3 gn1) C.c1)
    else
      none
  else
    none

/-- `Dec₁` (Section 3.2.8, `main.tex:420-430`): verifies `(Eq. 4)`, recovers
`K = (c₂')^{1/a_{j,1}}`, checks `(Eq. 6)` (`H₁(K, c₅') = c₆'`), and outputs
`H₁(K, c₁') ⊕ c₃'`. -/
@[expose] def dec1Algo (P : KAPREParams) (_pk_j : PublicKey P) (sk_j : SecretKey P)
    (C' : Ciphertext1 P) : Option P.M :=
  if eq4Check P C' then
    let K := ((sk_j.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • C'.c2
    if eq6Check P K C' then
      some (P.H₁ K C'.c1 + C'.c3)
    else
      none
  else
    none

/-- Semantic evaluation of `reEncAlgo` when `ρ ∈ S` and `(Eq. 1)`–`(Eq. 3)` hold. -/
theorem reEncAlgo_of_valid (P : KAPREParams) (S : Finset (Fin P.n)) (pk_i : PublicKey P)
    (rk : ReKey P) (ρ : Fin P.n) (C : Ciphertext2 P)
    (hρ : ρ ∈ S) (h1 : eq1Check P C = true) (h2 : eq2Check P pk_i C = true)
    (h3 : eq3Check P pk_i ρ C = true) :
    reEncAlgo P S pk_i rk ρ C =
      let c1' := C.c1
      let c2' := P.B.e C.c2 rk.r1
      let num := P.B.e (∑ ν ∈ S, pk_i.delta.complement ν) C.c4
      let shiftSum : P.B.G :=
        ∑ ν ∈ (S.erase ρ).attach, pk_i.delta.shift ν.val ρ (Finset.ne_of_mem_erase ν.prop)
      let den := P.B.e (rk.r2 + shiftSum) C.c3
      let c3' := C.c5 + P.H₁ (num - den) C.c1
      some ⟨C.k, c1', c2', c3', C.c7, C.c8, C.c9⟩ := by
  simp [reEncAlgo, hρ, h1, h2, h3]

/-- Semantic evaluation of `dec1Algo` when `(Eq. 4)` holds. -/
theorem dec1Algo_of_eq4 (P : KAPREParams) (pk_j : PublicKey P) (sk_j : SecretKey P)
    (C' : Ciphertext1 P) (h4 : eq4Check P C' = true) :
    dec1Algo P pk_j sk_j C' =
      let K := ((sk_j.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • C'.c2
      if eq6Check P K C' then some (P.H₁ K C'.c1 + C'.c3) else none := by
  simp [dec1Algo, h4]

/-- The proposed Chen–Fan–Tseng KA-PRE scheme packaged as an instance of `KAPREScheme`. -/
noncomputable abbrev kapreScheme (P : KAPREParams) : KAPREScheme where
  Param := Unit
  UserIdx := ℕ
  FileType := Fin P.n
  PK := PublicKey P
  SK := SecretKey P
  RK := ReKey P
  Msg := P.M
  CT1 := Ciphertext1 P
  CT2 := Ciphertext2 P
  setup := pure ()
  keyGen _ i := keyGenAlgo P i
  reKeyGen _ S sk_i pk_j := pure (reKeyGenDet P S sk_i pk_j)
  enc2 _ pk ρ m := enc2Algo P pk ρ m
  enc1 _ pk m := enc1Algo P pk m
  reEnc _ S pk_i rk ρ C := reEncAlgo P S pk_i rk ρ C
  dec2 _ pk_i sk_i ρ C := dec2Algo P pk_i sk_i ρ C
  dec1 _ pk_j sk_j C' := dec1Algo P pk_j sk_j C'
  validKey _ pk sk := pk = pkOfSk P sk

/-- `Setup` of `kapreScheme P` returns `pure ()`. -/
@[simp] theorem kapreScheme_setup (P : KAPREParams) : (kapreScheme P).setup = pure () := rfl

/-- `KeyGen` of `kapreScheme P` delegates to `keyGenAlgo P`. -/
@[simp] theorem kapreScheme_keyGen (P : KAPREParams) (i : ℕ) :
    (kapreScheme P).keyGen () i = keyGenAlgo P i := rfl

/-- `ReKeyGen` of `kapreScheme P` returns `pure (reKeyGenDet P ...)`. -/
@[simp] theorem kapreScheme_reKeyGen (P : KAPREParams) (S : Finset (Fin P.n))
    (sk_i : SecretKey P) (pk_j : PublicKey P) :
    (kapreScheme P).reKeyGen () S sk_i pk_j = pure (reKeyGenDet P S sk_i pk_j) := rfl

/-- `Enc₂` of `kapreScheme P` delegates to `enc2Algo P`. -/
@[simp] theorem kapreScheme_enc2 (P : KAPREParams) (pk : PublicKey P) (ρ : Fin P.n) (m : P.M) :
    (kapreScheme P).enc2 () pk ρ m = enc2Algo P pk ρ m := rfl

/-- `Enc₁` of `kapreScheme P` delegates to `enc1Algo P`. -/
@[simp] theorem kapreScheme_enc1 (P : KAPREParams) (pk : PublicKey P) (m : P.M) :
    (kapreScheme P).enc1 () pk m = enc1Algo P pk m := rfl

/-- `ReEnc` of `kapreScheme P` delegates to `reEncAlgo P`. -/
@[simp] theorem kapreScheme_reEnc (P : KAPREParams) (S : Finset (Fin P.n)) (pk_i : PublicKey P)
    (rk : ReKey P) (ρ : Fin P.n) (C : Ciphertext2 P) :
    (kapreScheme P).reEnc () S pk_i rk ρ C = reEncAlgo P S pk_i rk ρ C := rfl

/-- `Dec₁` of `kapreScheme P` delegates to `dec1Algo P`. -/
@[simp] theorem kapreScheme_dec1 (P : KAPREParams) (pk_j : PublicKey P) (sk_j : SecretKey P)
    (C' : Ciphertext1 P) :
    (kapreScheme P).dec1 () pk_j sk_j C' = dec1Algo P pk_j sk_j C' := rfl

/-- `validKey` of `kapreScheme P` is `pk = pkOfSk P sk`. -/
@[simp] theorem kapreScheme_validKey (P : KAPREParams) (pk : PublicKey P) (sk : SecretKey P) :
    (kapreScheme P).validKey () pk sk = (pk = pkOfSk P sk) := rfl

/-! ### Correctness Proofs (Section 3.3, `main.tex:432-524`) -/

section Correctness

variable (P : KAPREParams)

/-- Every honestly generated second-level ciphertext satisfies `(Eq. 1)` (`main.tex:365`). -/
theorem eq1Check_enc2Det (pk : PublicKey P) (ρ : Fin P.n) (m : P.M) (t k r η : ZMod P.B.p) :
    eq1Check P (enc2Det P pk ρ m t k r η) = true := by
  dsimp only [eq1Check, enc2Det]
  rw [decide_eq_true_eq, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    P.B.e_comm P.d]

/-- Every honestly generated second-level ciphertext satisfies `(Eq. 2)` (`main.tex:368`). -/
theorem eq2Check_enc2Det (pk : PublicKey P) (ρ : Fin P.n) (m : P.M) (t k r η : ZMod P.B.p) :
    eq2Check P pk (enc2Det P pk ρ m t k r η) = true := by
  dsimp only [eq2Check, enc2Det]
  rw [decide_eq_true_eq, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    P.B.e_comm P.d pk.pk1]

/-- Every honestly generated second-level ciphertext satisfies `(Eq. 3)` (`main.tex:371`). -/
theorem eq3Check_enc2Det (pk : PublicKey P) (ρ : Fin P.n) (m : P.M) (t k r η : ZMod P.B.p) :
    eq3Check P pk ρ (enc2Det P pk ρ m t k r η) = true := by
  dsimp only [eq3Check, enc2Det]
  rw [decide_eq_true_eq, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    P.B.e_comm P.B.g]

/-- Every honestly generated first-level ciphertext satisfies `(Eq. 4)` (`main.tex:387`). -/
theorem eq4Check_enc1Det (pk : PublicKey P) (m : P.M) (k r η : ZMod P.B.p) :
    eq4Check P (enc1Det P pk m k r η) = true := by
  dsimp only [eq4Check, enc1Det]
  rw [decide_eq_true_eq, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    P.B.e_comm P.d]

/-- Completeness of `(Eq. 5)`: if `(Eq. 1)` and `(Eq. 2)` hold, then `(Eq. 5)` holds for all
weights `d₁, d₂ ∈ (ZMod p)ˣ` (`main.tex:408`). -/
theorem eq5Check_of_eq1_eq2 (pk : PublicKey P) (C : Ciphertext2 P)
    (h1 : eq1Check P C = true) (h2 : eq2Check P pk C = true) (d1 d2 : (ZMod P.B.p)ˣ) :
    eq5Check P pk C d1 d2 = true := by
  dsimp only [eq1Check, eq2Check, eq5Check] at h1 h2 ⊢
  rw [decide_eq_true_eq] at h1 h2 ⊢
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, h2]

/-- Soundness of randomized batch verification `(Eq. 5)`: if either `(Eq. 1)` or `(Eq. 2)` fails,
then `(Eq. 5)` accepts for uniform `d₁, d₂ ∈ (ZMod p)ˣ` with probability at most `1 / (p - 1)`. -/
theorem eq5Check_soundness (pk : PublicKey P) (C : Ciphertext2 P)
    (hbad : eq1Check P C = false ∨ eq2Check P pk C = false) :
    ((PMF.uniformOfFintype (ZMod P.B.p)ˣ).bind fun d1 =>
      (PMF.uniformOfFintype (ZMod P.B.p)ˣ).bind fun d2 =>
        PMF.pure (eq5Check P pk C d1 d2)) true ≤ ((P.B.p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  have : Fact P.B.p.Prime := ⟨P.B.prime_p⟩
  let h := P.H C.c1 C.c5
  let Δ1 : P.B.GT := P.B.e C.c1 (h • P.u + C.k • P.v + P.w) - P.B.e C.c6 P.d
  let Δ2 : P.B.GT := P.B.e C.c1 pk.pk1 - P.B.e C.c2 P.d
  obtain ⟨δ1, hδ1⟩ := P.B.smul_Z_surjective Δ1
  obtain ⟨δ2, hδ2⟩ := P.B.smul_Z_surjective Δ2
  dsimp only at hδ1 hδ2
  have heq_iff (d1 d2 : (ZMod P.B.p)ˣ) :
      eq5Check P pk C d1 d2 = decide ((d1 : ZMod P.B.p) * δ2 + (d2 : ZMod P.B.p) * δ1 = 0) := by
    dsimp only [eq5Check]
    rw [decide_eq_decide]
    have hsub :
        (P.B.e C.c1 ((d1 : ZMod P.B.p) • pk.pk1 + (d2 : ZMod P.B.p) • (h • P.u + C.k • P.v + P.w)) =
          P.B.e ((d1 : ZMod P.B.p) • C.c2 + (d2 : ZMod P.B.p) • C.c6) P.d) ↔
        (d1 : ZMod P.B.p) • Δ2 + (d2 : ZMod P.B.p) • Δ1 = 0 := by
      rw [← sub_eq_zero]
      simp only [Δ1, Δ2, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_sub]
      constructor <;> intro heq <;> abel_nf at heq ⊢ <;> exact heq
    rw [hsub, ← hδ1, ← hδ2, smul_smul, smul_smul, ← add_smul]
    exact ⟨fun hz => P.B.smul_Z_injective (by simpa using hz), fun hz => by simp [hz]⟩
  have hcard : Fintype.card (ZMod P.B.p)ˣ = P.B.p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime P.B.prime_p]
  have hne : δ1 ≠ 0 ∨ δ2 ≠ 0 := by
    rcases hbad with h1 | h2
    · left
      intro hz
      have hΔ : Δ1 = 0 := by rw [← hδ1, hz, zero_smul]
      have heq : P.B.e C.c1 (h • P.u + C.k • P.v + P.w) = P.B.e C.c6 P.d := sub_eq_zero.mp hΔ
      dsimp only [eq1Check] at h1
      rw [decide_eq_false_iff_not] at h1
      exact h1 heq
    · right
      intro hz
      have hΔ : Δ2 = 0 := by rw [← hδ2, hz, zero_smul]
      have heq : P.B.e C.c1 pk.pk1 = P.B.e C.c2 P.d := sub_eq_zero.mp hΔ
      dsimp only [eq2Check] at h2
      rw [decide_eq_false_iff_not] at h2
      exact h2 heq
  simp_rw [heq_iff]
  rcases hne with hδ1_ne | hδ2_ne
  · refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun d1 _ => ?_
    have hsub : {d2 : (ZMod P.B.p)ˣ |
        decide ((d1 : ZMod P.B.p) * δ2 + (d2 : ZMod P.B.p) * δ1 = 0) = true}.Subsingleton := by
      intro x hx y hy
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hx hy
      have hdiff : ((x : ZMod P.B.p) - (y : ZMod P.B.p)) * δ1 = 0 := by linear_combination hx - hy
      have hxy : (x : ZMod P.B.p) = (y : ZMod P.B.p) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hδ1_ne)
      exact Units.ext hxy
    simpa only [hcard] using Cslib.Probability.PMF.uniformOfFintype_bind_pure_apply_true_le hsub
  · rw [PMF.bind_comm]
    refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun d2 _ => ?_
    have hsub : {d1 : (ZMod P.B.p)ˣ |
        decide ((d1 : ZMod P.B.p) * δ2 + (d2 : ZMod P.B.p) * δ1 = 0) = true}.Subsingleton := by
      intro x hx y hy
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hx hy
      have hdiff : ((x : ZMod P.B.p) - (y : ZMod P.B.p)) * δ2 = 0 := by linear_combination hx - hy
      have hxy : (x : ZMod P.B.p) = (y : ZMod P.B.p) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hδ2_ne)
      exact Units.ext hxy
    simpa only [hcard] using Cslib.Probability.PMF.uniformOfFintype_bind_pure_apply_true_le hsub

/-- Pairing identity `e(g₁, g_n) = e(g, g_{n+1}) = a₃^{n+1} • Z` (`main.tex:469, 518`). -/
theorem e_g1_gn_eq (a3 : ZMod P.B.p) :
    let Δ := DeltaVec.ofScalar P.B P.n a3
    P.B.e (Δ.low ⟨0, P.n_pos⟩) (Δ.low ⟨P.n - 1, Nat.sub_lt P.n_pos Nat.zero_lt_one⟩) =
      (a3 ^ (P.n + 1)) • P.B.Z := by
  simp only [DeltaVec.ofScalar, P.B.e_smul_g_smul_g, zero_add, pow_one]
  have h1 : P.n - 1 + 1 = P.n := Nat.sub_add_cancel P.n_pos
  rw [h1, ← pow_succ']

/-- Key-aggregate pairing cancellation lemma (Section 3.3 item 1, `main.tex:461-469`):
for `ρ ∈ S`, the quotient `e(∏_{ν ∈ S} g_{n+1-ν}, c₄) / e(r₂ · ∏_{ν ∈ S\{ρ}} g_{n+1-ν+ρ}, c₃)`
cancels to `e(g_{n+1}, g^t) = e(g₁, g_n)^t`. -/
theorem aggregate_pairing_cancel (S : Finset (Fin P.n)) (sk_i : SecretKey P) (pk_j : PublicKey P)
    (ρ : Fin P.n) (hρ : ρ ∈ S) (t : ZMod P.B.p) :
    let pk_i := pkOfSk P sk_i
    let rk := reKeyGenDet P S sk_i pk_j
    let c3 := t • P.B.g
    let c4 := t • (pk_i.pk2 + pk_i.delta.low ρ)
    let shiftSum : P.B.G :=
      ∑ ν ∈ (S.erase ρ).attach, pk_i.delta.shift ν.val ρ (Finset.ne_of_mem_erase ν.prop)
    P.B.e (∑ ν ∈ S, pk_i.delta.complement ν) c4 - P.B.e (rk.r2 + shiftSum) c3 =
      t • P.B.e (pk_i.delta.low ⟨0, P.n_pos⟩)
        (pk_i.delta.low ⟨P.n - 1, Nat.sub_lt P.n_pos Nat.zero_lt_one⟩) := by
  dsimp only
  have hnum :
      P.B.e (∑ ν ∈ S, (pkOfSk P sk_i).delta.complement ν)
          (t • ((pkOfSk P sk_i).pk2 + (pkOfSk P sk_i).delta.low ρ)) =
        P.B.e (reKeyGenDet P S sk_i pk_j).r2 (t • P.B.g) +
          ∑ ν ∈ S, (t * sk_i.a3 ^ (P.n - ν.val + (ρ.val + 1))) • P.B.Z := by
    rw [smul_add, map_add]
    congr 1
    · simp only [pkOfSk, reKeyGenDet, map_smul, LinearMap.smul_apply, smul_smul]
    · rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun ν _ => ?_
      dsimp only [pkOfSk]
      rw [DeltaVec.complement_ofScalar]
      dsimp only [DeltaVec.ofScalar]
      rw [smul_smul, P.B.e_smul_g_smul_g, pow_add]
      ring_nf
  have hden :
      P.B.e ((reKeyGenDet P S sk_i pk_j).r2 +
          ∑ ν ∈ (S.erase ρ).attach,
            (pkOfSk P sk_i).delta.shift ν.val ρ (Finset.ne_of_mem_erase ν.prop)) (t • P.B.g) =
        P.B.e (reKeyGenDet P S sk_i pk_j).r2 (t • P.B.g) +
          ∑ ν ∈ S.erase ρ, (t * sk_i.a3 ^ (P.n - ν.val + (ρ.val + 1))) • P.B.Z := by
    rw [map_add, LinearMap.add_apply]
    congr 1
    rw [map_sum, LinearMap.sum_apply]
    have hrew :
        ∑ ν ∈ (S.erase ρ).attach,
            P.B.e ((pkOfSk P sk_i).delta.shift ν.val ρ (Finset.ne_of_mem_erase ν.prop))
              (t • P.B.g) =
          ∑ ν ∈ (S.erase ρ).attach,
            (t * sk_i.a3 ^ (P.n - ν.val.val + (ρ.val + 1))) • P.B.Z := by
      refine Finset.sum_congr rfl fun ν _ => ?_
      simp only [pkOfSk, DeltaVec.shift_ofScalar, P.B.e_smul_g_smul_g, mul_comm]
    rw [hrew, Finset.sum_attach (S.erase ρ) (fun ν =>
      (t * sk_i.a3 ^ (P.n - ν.val + (ρ.val + 1))) • P.B.Z)]
  rw [hnum, hden, add_sub_add_left_eq_sub, ← Finset.add_sum_erase S _ hρ,
    add_sub_cancel_right]
  have hexp : P.n - ρ.val + (ρ.val + 1) = P.n + 1 := by omega
  rw [hexp, pkOfSk, e_g1_gn_eq, smul_smul]

/-- **Section 3.3 Item 1 (`main.tex:437-500`)**: re-encrypting a valid second-level ciphertext
for type `ρ ∈ S` yields the exact first-level ciphertext `enc1Det P pk_j m k r η`. -/
theorem reEnc_enc2Det (S : Finset (Fin P.n)) (sk_i : SecretKey P) (pk_j : PublicKey P)
    (ρ : Fin P.n) (hρ : ρ ∈ S) (m : P.M) (t k r η : ZMod P.B.p) :
    reEncAlgo P S (pkOfSk P sk_i) (reKeyGenDet P S sk_i pk_j) ρ
        (enc2Det P (pkOfSk P sk_i) ρ m t k r η) =
      some (enc1Det P pk_j m k r η) := by
  simp only [reEncAlgo, hρ, decide_true, eq1Check_enc2Det, eq2Check_enc2Det, eq3Check_enc2Det,
    Bool.and_self, ↓reduceIte]
  congr 1
  ext
  · rfl
  · rfl
  · simp only [enc2Det, enc1Det, pkOfSk, reKeyGenDet]
    rw [smul_smul, P.B.e_smul_smul, P.B.e_comm P.B.g pk_j.pk1]
    have hinv : (sk_i.a1 : ZMod P.B.p) * ((sk_i.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) = 1 := by
      exact_mod_cast sk_i.a1.mul_inv
    have hc' : r * (sk_i.a1 : ZMod P.B.p) * ((sk_i.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) = r := by
      rw [mul_assoc, hinv, mul_one]
    rw [hc']
  · simp only [enc2Det, enc1Det]
    rw [aggregate_pairing_cancel P S sk_i pk_j ρ hρ t, P.xor_cancel_right]
  · simp only [enc2Det, enc1Det]
  · rfl
  · rfl

/-- **Section 3.3 Item 2 (`main.tex:505-513`)**: `Dec₁` recovers `m` from every honestly generated
first-level ciphertext `enc1Det P (pkOfSk P sk) m k r η`. -/
theorem dec1_enc1Det (sk : SecretKey P) (m : P.M) (k r η : ZMod P.B.p) :
    dec1Algo P (pkOfSk P sk) sk (enc1Det P (pkOfSk P sk) m k r η) = some m := by
  simp only [dec1Algo, eq4Check_enc1Det, ↓reduceIte]
  have hK : ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) • (enc1Det P (pkOfSk P sk) m k r η).c2 =
      r • P.B.Z := by
    simp only [enc1Det, pkOfSk, LinearMap.map_smul₂, smul_smul, SymmetricBilinearGroup.e_g_g]
    have hinv : ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (sk.a1 : ZMod P.B.p) = 1 := by
      exact_mod_cast sk.a1.inv_mul
    have hc : ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (r * (sk.a1 : ZMod P.B.p)) = r := by
      calc
        ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (r * (sk.a1 : ZMod P.B.p))
            = r * (((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (sk.a1 : ZMod P.B.p)) := by ring
        _ = r := by rw [hinv, mul_one]
    rw [hc]
  rw [hK]
  simp only [eq6Check, enc1Det, decide_true, ↓reduceIte, P.xor_cancel_left]

/-- **Section 3.3 Item 3 (`main.tex:514-523`)**: `Dec₂` recovers `m` from every honestly generated
second-level ciphertext `enc2Det P (pkOfSk P sk) ρ m t k r η`. -/
theorem dec2_enc2Det (sk : SecretKey P) (ρ : Fin P.n) (m : P.M) (t k r η : ZMod P.B.p) :
    dec2Algo P (pkOfSk P sk) sk ρ (enc2Det P (pkOfSk P sk) ρ m t k r η) = some m := by
  simp only [dec2Algo, eq1Check_enc2Det, eq2Check_enc2Det, eq3Check_enc2Det, Bool.and_self,
    ↓reduceIte]
  have hK : ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) •
      P.B.e (enc2Det P (pkOfSk P sk) ρ m t k r η).c2 P.B.g = r • P.B.Z := by
    simp only [enc2Det, pkOfSk, smul_smul, LinearMap.map_smul₂, SymmetricBilinearGroup.e_g_g]
    have hinv : ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (sk.a1 : ZMod P.B.p) = 1 := by
      exact_mod_cast sk.a1.inv_mul
    have hc : ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (r * (sk.a1 : ZMod P.B.p)) = r := by
      calc
        ((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (r * (sk.a1 : ZMod P.B.p))
            = r * (((sk.a1⁻¹ : (ZMod P.B.p)ˣ) : ZMod P.B.p) * (sk.a1 : ZMod P.B.p)) := by ring
        _ = r := by rw [hinv, mul_one]
    rw [hc]
  rw [hK]
  simp only [enc2Det, ↓reduceIte]
  have hg :
      P.B.e (t • P.B.g) ((sk.a3 ^ (P.n + 1)) • P.B.g) =
        t • P.B.e ((pkOfSk P sk).delta.low ⟨0, P.n_pos⟩)
          ((pkOfSk P sk).delta.low ⟨P.n - 1, Nat.sub_lt P.n_pos Nat.zero_lt_one⟩) := by
    rw [pkOfSk, e_g1_gn_eq, P.B.e_smul_g_smul_g, smul_smul]
  rw [hg]
  congr 1
  rw [add_assoc, P.xor_cancel_right, P.xor_cancel_left]

/-- **Complete Correctness of the Proposed KA-PRE Scheme** (Section 3.3, `main.tex:432-524`). -/
theorem kapreScheme_isCorrect : (kapreScheme P).IsCorrect where
  keyGen_valid := by
    intro _ _ i pk sk hmem
    dsimp only [kapreScheme, keyGenAlgo] at hmem
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] at hmem
    obtain ⟨a1, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    obtain ⟨a2, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    obtain ⟨a3, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    have heq := (PMF.mem_support_pure_iff _ _).mp hmem
    injection heq with hpk hsk
    subst hpk; subst hsk; rfl
  dec1_enc1 := by
    intro _ _ pk sk hval m c1 hmem
    subst hval
    dsimp only [kapreScheme, enc1Algo] at hmem
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] at hmem
    obtain ⟨k, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    obtain ⟨r, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    obtain ⟨η, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    have heq := (PMF.mem_support_pure_iff _ _).mp hmem
    subst heq
    exact dec1_enc1Det P sk m k r η
  dec2_enc2 := by
    intro _ _ pk sk hval ρ m c2 hmem
    subst hval
    dsimp only [kapreScheme, enc2Algo] at hmem
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] at hmem
    obtain ⟨t, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    obtain ⟨k, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    obtain ⟨r, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    obtain ⟨η, _, hmem⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    have heq := (PMF.mem_support_pure_iff _ _).mp hmem
    subst heq
    exact dec2_enc2Det P sk ρ m t k r η
  dec1_reEnc_enc2 := by
    intro _ _ pk_i sk_i pk_j sk_j hvali hvalj S ρ hρ rk hrk m c2 hc2
    subst hvali; subst hvalj
    dsimp only [kapreScheme] at hrk hc2
    simp only [ProbComp.eval_pure] at hrk
    have hrk' := (PMF.mem_support_pure_iff _ _).mp hrk
    subst hrk'
    dsimp only [enc2Algo] at hc2
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure] at hc2
    obtain ⟨t, _, hc2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc2
    obtain ⟨k, _, hc2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc2
    obtain ⟨r, _, hc2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc2
    obtain ⟨η, _, hc2⟩ := (PMF.mem_support_bind_iff _ _ _).mp hc2
    have heq := (PMF.mem_support_pure_iff _ _).mp hc2
    subst heq
    refine ⟨enc1Det P (pkOfSk P sk_j) m k r η, ?_, dec1_enc1Det P sk_j m k r η⟩
    exact reEnc_enc2Det P S sk_i (pkOfSk P sk_j) ρ hρ m t k r η

end Correctness

/-- Concrete 10-type delegation example from Section 3.2.3 (`main.tex:339-346`):
for `n = 10` and `S = {1, 3, 5, 8, 9}` (0-indexed `{0, 2, 4, 7, 8}`), the aggregate component `r₂`
of `ReKeyGen` is `a_{i,2} • (g₁₀ + g₈ + g₆ + g₃ + g₂)`. -/
theorem reKeyGen_example_ten (P : KAPREParams) (hn : P.n = 10) (sk_i : SecretKey P)
    (pk_j : PublicKey P) :
    let S : Finset (Fin P.n) :=
      { ⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨7, by omega⟩, ⟨8, by omega⟩ }
    let Δ := DeltaVec.ofScalar P.B P.n sk_i.a3
    (reKeyGenDet P S sk_i pk_j).r2 =
      sk_i.a2 • (Δ.low ⟨9, by omega⟩ + Δ.low ⟨7, by omega⟩ + Δ.low ⟨5, by omega⟩ +
        Δ.low ⟨2, by omega⟩ + Δ.low ⟨1, by omega⟩) := by
  dsimp only [reKeyGenDet, DeltaVec.complement]
  rw [Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_insert (by simp [Fin.ext_iff]),
    Finset.sum_singleton]
  congr 1
  have h0 : (⟨P.n - 1 - 0, by omega⟩ : Fin P.n) = ⟨9, by omega⟩ :=
    Fin.ext (show P.n - 1 - 0 = 9 by omega)
  have h2 : (⟨P.n - 1 - 2, by omega⟩ : Fin P.n) = ⟨7, by omega⟩ :=
    Fin.ext (show P.n - 1 - 2 = 7 by omega)
  have h4 : (⟨P.n - 1 - 4, by omega⟩ : Fin P.n) = ⟨5, by omega⟩ :=
    Fin.ext (show P.n - 1 - 4 = 5 by omega)
  have h7 : (⟨P.n - 1 - 7, by omega⟩ : Fin P.n) = ⟨2, by omega⟩ :=
    Fin.ext (show P.n - 1 - 7 = 2 by omega)
  have h8 : (⟨P.n - 1 - 8, by omega⟩ : Fin P.n) = ⟨1, by omega⟩ :=
    Fin.ext (show P.n - 1 - 8 = 1 by omega)
  rw [h0, h2, h4, h7, h8]
  abel

end Papers.arxiv_2410_08120

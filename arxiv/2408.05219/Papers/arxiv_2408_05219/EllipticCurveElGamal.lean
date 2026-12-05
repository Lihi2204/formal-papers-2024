module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sefik Ilkin Serengil, Alper Ozpinar,
   "LightPHE: Integrating Partially Homomorphic Encryption into Python with Extensive Cloud
   Environment Evaluations", arXiv:2408.05219, https://arxiv.org/abs/2408.05219, DOI:
   https://doi.org/10.3390/sym18050832. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Elliptic Curve ElGamal (`arXiv:2408.05219`, Section 2.4)

Formalizes Elliptic Curve ElGamal on Weierstrass elliptic curves (`WeierstrassCurve.Affine F` and
its `AddCommGroup` of nonsingular affine points `W.Point`) from Section 2.4 (`sec:ec_elgamal`,
`eq:ecelgamal_generic`–`eq:ecelgamal_scalar_3`) of Serengil and Ozpinar (`arXiv:2408.05219`).

## Main definitions

* `Papers.arxiv_2408_05219.ECElGamalKey`: a Weierstrass curve `W : WeierstrassCurve.Affine F`
  over a field `F`, a base point `G : W.Point`, and a secret scalar `x : ℕ`, with public key
  `Q = x • G`.
* `Papers.arxiv_2408_05219.ecElGamalEncrypt`: `ε(m, r) = (r • G, r • Q + m • G)`
  (`eq:ecelgamal_generic`).
* `Papers.arxiv_2408_05219.ecElGamalDecryptRaw` and
  `Papers.arxiv_2408_05219.ecElGamalDecrypt`: raw elliptic-curve decryption returning `m • G`
  and bounded discrete-log decryption (`main.tex`, L447).

## Main results

* `Papers.arxiv_2408_05219.ecElGamal_add_homomorphic` and
  `Papers.arxiv_2408_05219.ecElGamal_decrypt_add_homomorphic`: additive homomorphism
  (`eq:ecelgamal_c1_times_c2`–`eq:ecelgamal_summary`).
* `Papers.arxiv_2408_05219.ecElGamal_scalar_mul` and
  `Papers.arxiv_2408_05219.ecElGamal_decrypt_scalar_mul`: scalar multiplication
  (`eq:ecelgamal_scalar_1`–`eq:ecelgamal_scalar_3`).
* `Papers.arxiv_2408_05219.ecElGamal_nonvacuity` and
  `Papers.arxiv_2408_05219.ecElGamal_not_multiplicatively_homomorphic`: concrete non-degenerate
  witness on the elliptic curve `y² = x³ + x + 1` over `ZMod 5`.
-/

public section

namespace Papers.arxiv_2408_05219

/-- Key parameters for Elliptic Curve ElGamal on a Weierstrass curve over a field `F`. -/
@[ext] structure ECElGamalKey (F : Type*) [Field F] where
  /-- Affine Weierstrass elliptic curve `W` over `F`. -/
  curve : WeierstrassCurve.Affine F
  /-- Public base point `G` on `W`. -/
  basePoint : curve.Point
  /-- Secret scalar `x`. -/
  secretKey : ℕ

namespace ECElGamalKey

/-- Public key point `Q = x • G` (`main.tex`, L393). -/
def publicKey {F : Type*} [Field F] [DecidableEq F] (key : ECElGamalKey F) : key.curve.Point :=
  key.secretKey • key.basePoint

end ECElGamalKey

/-- Elliptic Curve ElGamal encryption `ε(m, r) = (r • G, r • Q + m • G)` on a Weierstrass curve
(`main.tex`, `eq:ecelgamal_generic`). -/
def ecElGamalEncrypt {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}
    (G Q : W.Point) (m r : ℕ) : W.Point × W.Point :=
  (r • G, r • Q + m • G)

/-- Raw Elliptic Curve ElGamal decryption `D((C₁, C₂)) = C₂ - x • C₁`, recovering the cast point
`m • G` (`main.tex`, L447). -/
def ecElGamalDecryptRaw {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}
    (x : ℕ) (c : W.Point × W.Point) : W.Point :=
  c.2 - x • c.1

/-- Bounded elliptic-curve discrete-logarithm decryption searching `m < bound` for `m • G`
(`main.tex`, L447). -/
def ecElGamalDecrypt {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}
    (G : W.Point) (bound x : ℕ) (c : W.Point × W.Point) : Option ℕ :=
  (List.range bound).find? (fun m ↦ decide (m • G = ecElGamalDecryptRaw x c))

/-- **Elliptic Curve ElGamal additive homomorphism** (`main.tex`,
`eq:ecelgamal_c1_times_c2`–`eq:ecelgamal_summary`): componentwise ciphertext addition encrypts
`m₁ + m₂` with combined randomness `r₁ + r₂`. -/
theorem ecElGamal_add_homomorphic {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve.Affine F} (G Q : W.Point) (m₁ m₂ r₁ r₂ : ℕ) :
    ecElGamalEncrypt G Q m₁ r₁ + ecElGamalEncrypt G Q m₂ r₂ =
      ecElGamalEncrypt G Q (m₁ + m₂) (r₁ + r₂) := by
  ext
  · simp only [ecElGamalEncrypt, Prod.fst_add, add_nsmul]
  · simp only [ecElGamalEncrypt, Prod.snd_add, add_nsmul]
    abel

/-- **Raw Elliptic Curve ElGamal decryption correctness** (`main.tex`, L447): raw decryption of
`ecElGamalEncrypt key.basePoint key.publicKey m r` yields `m • key.basePoint`. -/
theorem ecElGamal_decryptRaw_encrypt {F : Type*} [Field F] [DecidableEq F] (key : ECElGamalKey F)
    (m r : ℕ) :
    ecElGamalDecryptRaw key.secretKey
        (ecElGamalEncrypt key.basePoint key.publicKey m r) =
      m • key.basePoint := by
  simp only [ecElGamalDecryptRaw, ecElGamalEncrypt, ECElGamalKey.publicKey]
  rw [smul_comm r key.secretKey key.basePoint, add_sub_cancel_left]

private theorem nsmul_eq_nsmul_of_lt_addOrderOf {G : Type*} [AddGroup G] {g : G} {a b : ℕ}
    (ha : a < addOrderOf g) (hb : b < addOrderOf g) (h : a • g = b • g) : a = b := by
  have hmod : a ≡ b [MOD addOrderOf g] := nsmul_eq_nsmul_iff_modEq.mp h
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod

/-- **Bounded Elliptic Curve ElGamal decryption correctness** (`main.tex`, L447): whenever
`m < bound` and `m < addOrderOf key.basePoint`, bounded ECDLP decryption returns `some m`. -/
theorem ecElGamal_decrypt_encrypt {F : Type*} [Field F] [DecidableEq F] (key : ECElGamalKey F)
    {bound m : ℕ} (r : ℕ) (hmb : m < bound) (hmo : m < addOrderOf key.basePoint) :
    ecElGamalDecrypt key.basePoint bound key.secretKey
        (ecElGamalEncrypt key.basePoint key.publicKey m r) =
      some m := by
  rw [ecElGamalDecrypt, ecElGamal_decryptRaw_encrypt]
  have hfind : ∀ k ≤ bound, m < k →
      (List.range k).find? (fun j ↦ decide (j • key.basePoint = m • key.basePoint)) = some m := by
    intro k hk hmk
    induction k with
    | zero => omega
    | succ k ih =>
      rw [List.range_succ, List.find?_append]
      by_cases hlt : m < k
      · rw [ih (by omega) hlt]
        rfl
      · have hmk_eq : m = k := by omega
        subst hmk_eq
        have hnone :
            (List.range m).find? (fun j ↦ decide (j • key.basePoint = m • key.basePoint)) =
              none := by
          rw [List.find?_eq_none]
          intro j hj
          rw [List.mem_range] at hj
          simp only [decide_eq_true_eq]
          intro heq
          have hjm := nsmul_eq_nsmul_of_lt_addOrderOf (lt_trans hj hmo) hmo heq
          omega
        simp [hnone]
  exact hfind bound (le_refl bound) hmb

/-- **Elliptic Curve ElGamal homomorphic addition under raw decryption**. -/
theorem ecElGamal_decryptRaw_add_homomorphic {F : Type*} [Field F] [DecidableEq F]
    (key : ECElGamalKey F) (m₁ m₂ r₁ r₂ : ℕ) :
    ecElGamalDecryptRaw key.secretKey
        (ecElGamalEncrypt key.basePoint key.publicKey m₁ r₁ +
          ecElGamalEncrypt key.basePoint key.publicKey m₂ r₂) =
      (m₁ + m₂) • key.basePoint := by
  rw [ecElGamal_add_homomorphic, ecElGamal_decryptRaw_encrypt]

/-- **Elliptic Curve ElGamal homomorphic addition under bounded decryption**. -/
theorem ecElGamal_decrypt_add_homomorphic {F : Type*} [Field F] [DecidableEq F]
    (key : ECElGamalKey F) {bound m₁ m₂ : ℕ} (r₁ r₂ : ℕ)
    (hmb : m₁ + m₂ < bound) (hmo : m₁ + m₂ < addOrderOf key.basePoint) :
    ecElGamalDecrypt key.basePoint bound key.secretKey
        (ecElGamalEncrypt key.basePoint key.publicKey m₁ r₁ +
          ecElGamalEncrypt key.basePoint key.publicKey m₂ r₂) =
      some (m₁ + m₂) := by
  rw [ecElGamal_add_homomorphic]
  exact ecElGamal_decrypt_encrypt key (r₁ + r₂) hmb hmo

/-! ### Section 2.4.1: Elliptic Curve ElGamal Scalar Multiplication -/

/-- **Elliptic Curve ElGamal scalar multiplication** (`main.tex`,
`eq:ecelgamal_scalar_1`–`eq:ecelgamal_scalar_3`): multiplying a ciphertext by `k` encrypts
`k * m₁` with randomness `k * r₁`. -/
theorem ecElGamal_scalar_mul {F : Type*} [Field F] [DecidableEq F]
    {W : WeierstrassCurve.Affine F} (G Q : W.Point) (m₁ r₁ k : ℕ) :
    k • ecElGamalEncrypt G Q m₁ r₁ = ecElGamalEncrypt G Q (k * m₁) (k * r₁) := by
  induction k with
  | zero =>
    ext <;> simp only [zero_smul, ecElGamalEncrypt, Prod.fst_zero, Prod.snd_zero, zero_mul,
      add_zero]
  | succ k ih =>
    rw [succ_nsmul, ih, ecElGamal_add_homomorphic, Nat.succ_mul, Nat.succ_mul]

/-- **Elliptic Curve ElGamal scalar multiplication under raw decryption** (`main.tex`, L470). -/
theorem ecElGamal_decryptRaw_scalar_mul {F : Type*} [Field F] [DecidableEq F]
    (key : ECElGamalKey F) (m₁ r₁ k : ℕ) :
    ecElGamalDecryptRaw key.secretKey (k • ecElGamalEncrypt key.basePoint key.publicKey m₁ r₁) =
      (k * m₁) • key.basePoint := by
  rw [ecElGamal_scalar_mul, ecElGamal_decryptRaw_encrypt]

/-- **Elliptic Curve ElGamal scalar multiplication under bounded decryption** (`main.tex`, L470). -/
theorem ecElGamal_decrypt_scalar_mul {F : Type*} [Field F] [DecidableEq F] (key : ECElGamalKey F)
    {bound m₁ k : ℕ} (r₁ : ℕ) (hmb : k * m₁ < bound) (hmo : k * m₁ < addOrderOf key.basePoint) :
    ecElGamalDecrypt key.basePoint bound key.secretKey
        (k • ecElGamalEncrypt key.basePoint key.publicKey m₁ r₁) =
      some (k * m₁) := by
  rw [ecElGamal_scalar_mul]
  exact ecElGamal_decrypt_encrypt key (k * r₁) hmb hmo

/-! ### Non-vacuity and Non-multiplicativity on a Concrete Weierstrass Curve -/

private def ecSampleCurve : WeierstrassCurve.Affine (ZMod 5) :=
  (⟨0, 0, 0, 1, 1⟩ : WeierstrassCurve (ZMod 5)).toAffine

private theorem ecSamplePoint_nonsingular : ecSampleCurve.Nonsingular 0 1 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff]
  decide

private def ecSampleBasePoint : ecSampleCurve.Point :=
  WeierstrassCurve.Affine.Point.some 0 1 ecSamplePoint_nonsingular

private theorem ecSampleBasePoint_ne_zero : ecSampleBasePoint ≠ 0 := by
  intro h
  cases h

/-- Non-vacuity witness for Elliptic Curve ElGamal on the genuine Weierstrass curve
`y² = x³ + x + 1` over `ZMod 5` (`G = (0, 1)` has order `> 2`). -/
theorem ecElGamal_nonvacuity :
    ∃ (p : ℕ) (_ : Fact p.Prime) (key : ECElGamalKey (ZMod p)),
      key.basePoint ≠ 0 ∧ (2 : ℕ) • key.basePoint ≠ 0 ∧
      ecElGamalDecryptRaw key.secretKey
        (ecElGamalEncrypt key.basePoint key.publicKey 2 4 +
          ecElGamalEncrypt key.basePoint key.publicKey 3 5) =
        (5 : ℕ) • key.basePoint ∧
      ecElGamalDecryptRaw key.secretKey
        ((3 : ℕ) • ecElGamalEncrypt key.basePoint key.publicKey 2 4) =
        (6 : ℕ) • key.basePoint := by
  have hne1 : (1 : ZMod 5) ≠ -(1 : ZMod 5) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let key : ECElGamalKey (ZMod 5) := ⟨ecSampleCurve, ecSampleBasePoint, 3⟩
  have h2 : (2 : ℕ) • ecSampleBasePoint ≠ 0 := by
    rw [two_nsmul, ecSampleBasePoint, WeierstrassCurve.Affine.Point.add_self_of_Y_ne]
    · intro h
      cases h
    · intro h
      have hval : (1 : ZMod 5) = -(1 : ZMod 5) := by
        simpa [WeierstrassCurve.Affine.negY, ecSampleCurve] using h
      exact hne1 hval
  refine ⟨5, inferInstance, key, ecSampleBasePoint_ne_zero, h2, ?_, ?_⟩
  · exact ecElGamal_decryptRaw_add_homomorphic key 2 3 4 5
  · exact ecElGamal_decryptRaw_scalar_mul key 2 4 3

/-- **Elliptic Curve ElGamal is not multiplicatively homomorphic** (Table 1, `tab:algorithms`,
`main.tex:147`): on `y² = x³ + x + 1` over `ZMod 5`, adding ciphertexts of `2` and `3` decrypts
to `5 • G ≠ 6 • G = (2 * 3) • G`. -/
theorem ecElGamal_not_multiplicatively_homomorphic :
    ∃ (p : ℕ) (_ : Fact p.Prime) (key : ECElGamalKey (ZMod p)) (m₁ m₂ r₁ r₂ : ℕ),
      ecElGamalDecryptRaw key.secretKey
        (ecElGamalEncrypt key.basePoint key.publicKey m₁ r₁ +
          ecElGamalEncrypt key.basePoint key.publicKey m₂ r₂) ≠
        (m₁ * m₂) • key.basePoint := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let key : ECElGamalKey (ZMod 5) := ⟨ecSampleCurve, ecSampleBasePoint, 3⟩
  refine ⟨5, inferInstance, key, 2, 3, 4, 5, ?_⟩
  rw [ecElGamal_decryptRaw_add_homomorphic]
  intro heq
  have hzero : ecSampleBasePoint = 0 := by
    have hsub := congrArg (fun P ↦ P - (5 : ℕ) • ecSampleBasePoint) heq
    have h6 : (6 : ℕ) • ecSampleBasePoint - (5 : ℕ) • ecSampleBasePoint = ecSampleBasePoint := by
      have : (6 : ℕ) • ecSampleBasePoint = (5 : ℕ) • ecSampleBasePoint + ecSampleBasePoint := by
        rw [show (6 : ℕ) = 5 + 1 from rfl, add_nsmul, one_nsmul]
      rw [this, add_sub_cancel_left]
    rw [sub_self, h6] at hsub
    exact hsub.symm
  exact ecSampleBasePoint_ne_zero hzero

end Papers.arxiv_2408_05219

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Su, Yongjiao Li, Zhu Cao, "Gait-Based
   Privacy Protection for Smart Wearable Devices", arXiv:2402.15797v1,
   https://arxiv.org/abs/2402.15797v1, DOI: https://doi.org/10.1109/JIOT.2023.3296650. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Pairing
public import CslibFrontier.Languages.Probabilistic.Notation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

/-!
# The Biometric-Based Encryption (BBE) Scheme and Correctness Analysis

This module formalizes the Biometric-Based Encryption (BBE) construction from Section III.D
(`main.tex:367-416`) and its correctness analysis from Section IV.B.1 (`main.tex:501-507`) of
`arXiv:2402.15797`.

Following `Cslib.Crypto.PairingGroupFamily`, prime-order cyclic groups `G` and `GT` are written
additively as `ZMod q`-modules, so textbook exponentiation `g ^ a` is `a • g`, group product is
`+`, identity is `0`, and decryption `C_I · e₁⁻¹ · e₀` is `ct.cMsg - e₁ + e₀`.

## Main definitions

- `BBEMPK`, `BBEMSK`, `BBESK`, `BBECiphertext`: master public key, master secret key, user
  private key, and ciphertext types.
- `bbeSetupDet`, `bbeKeyGenDet`, `bbeEncryptDet`, `bbeDecrypt`: deterministic core BBE
  algorithms given explicit randomness.
- `bbeSetup`, `bbeKeyGen`, `bbeEncrypt` (and unit-scalar variants `bbeSetupUnits`,
  `bbeEncryptUnits`): probabilistic `ProbComp` BBE algorithms.
- `symPair`: symmetric bilinear map extracted from any `Cslib.Crypto.PairingGroupFamily` with
  `P.G₁ = P.G₀.self`.

## Main results

- `bbeDecrypt_bbeEncryptDet`: exact decryption identity
  `bbeDecrypt e z sk ct = msg + (s * t * dotProduct w z) • e g g` (`main.tex:503-507`).
- `bbeDecrypt_bbeEncryptDet_eq_of_dotProduct_eq_zero`, `bbe_correct`: exact decryption recovery
  whenever `⟨w, z⟩ = 0` (`main.tex:412-415,501-507`).
- `bbeDecrypt_ne_of_dotProduct_ne_zero`: decryption fails to recover `msg` whenever `e g g ≠ 0`,
  `s ≠ 0`, `t ≠ 0`, and `⟨w, z⟩ ≠ 0`.
- `bbe_correctness_witness`: concrete non-degenerate prime-order (`q = 5`, `n = 2`) witness.
-/

public section

namespace Papers.arxiv_2402_15797

open Cslib Cslib.Crypto Cslib.Probability
open scoped Cslib.Probability.PMF

/-! ### BBE Key & Ciphertext Types (`main.tex:391-403`) -/

/-- Master public parameters `(T₁, …, Tₙ, Y, g₁, …, gₙ)` of the BBE scheme
(`main.tex:391-393`). -/
@[ext] structure BBEMPK (n : ℕ) (G GT : Type*) where
  /-- Reference template commitments `T_i = w_i • g`. -/
  T : Fin n → G
  /-- Pairing public key `Y = β • e(g, g)`. -/
  Y : GT
  /-- Attribute generators `g_i = α_i • g`. -/
  gVec : Fin n → G

/-- Master secret key `(α₁, …, αₙ, β) ∈ (ZMod q)ⁿ × ZMod q` (`main.tex:392`). -/
@[ext] structure BBEMSK (n q : ℕ) where
  /-- Secret vector `α ∈ (ZMod q)ⁿ`. -/
  alpha : Fin n → ZMod q
  /-- Secret master exponent `β ∈ ZMod q`. -/
  beta : ZMod q

/-- User private key `(D, K) = ((β + t ∑ α_i z_i) • g, t • g) ∈ G × G` (`main.tex:394`). -/
@[ext] structure BBESK (G : Type*) where
  /-- Key component `D = (β + t ∑ α_i z_i) • g`. -/
  D : G
  /-- Key component `K = t • g`. -/
  K : G

/-- BBE ciphertext `(C_I, C_0, C_1, …, C_n)` (`main.tex:396-403`). -/
@[ext] structure BBECiphertext (n : ℕ) (G GT : Type*) where
  /-- Masked message `C_I = E' = r • Y + I`. -/
  cMsg : GT
  /-- Randomness commitment `C_0 = r • g`. -/
  c0 : G
  /-- Vector components `C_i = E_i = r • g_i + s • T_i`. -/
  cVec : Fin n → G

/-! ### Deterministic BBE Algorithms (`main.tex:391-415`) -/

section Deterministic

variable {n q : ℕ} {G GT : Type*} [AddCommGroup G] [Module (ZMod q) G]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Deterministic BBE Setup (`main.tex:391-393`) given randomness `(α, β)`. -/
def bbeSetupDet (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w α : Fin n → ZMod q) (β : ZMod q) : BBEMPK n G GT × BBEMSK n q :=
  ({ T := fun i => w i • g
     Y := β • e g g
     gVec := fun i => α i • g },
   { alpha := α
     beta := β })

/-- `T` component of `bbeSetupDet`. -/
@[simp] theorem bbeSetupDet_T (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w α : Fin n → ZMod q) (β : ZMod q) (i : Fin n) :
    (bbeSetupDet g e w α β).1.T i = w i • g := by rfl

/-- `Y` component of `bbeSetupDet`. -/
@[simp] theorem bbeSetupDet_Y (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w α : Fin n → ZMod q) (β : ZMod q) :
    (bbeSetupDet g e w α β).1.Y = β • e g g := by rfl

/-- `gVec` component of `bbeSetupDet`. -/
@[simp] theorem bbeSetupDet_gVec (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w α : Fin n → ZMod q) (β : ZMod q) (i : Fin n) :
    (bbeSetupDet g e w α β).1.gVec i = α i • g := by rfl

/-- `alpha` component of the master secret key from `bbeSetupDet`. -/
@[simp] theorem bbeSetupDet_alpha (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w α : Fin n → ZMod q) (β : ZMod q) :
    (bbeSetupDet g e w α β).2.alpha = α := by rfl

/-- `beta` component of the master secret key from `bbeSetupDet`. -/
@[simp] theorem bbeSetupDet_beta (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w α : Fin n → ZMod q) (β : ZMod q) :
    (bbeSetupDet g e w α β).2.beta = β := by rfl

/-- Deterministic BBE Key Generation (`main.tex:394`) given randomness `t : ZMod q`. -/
def bbeKeyGenDet (g : G) (msk : BBEMSK n q) (z : Fin n → ZMod q) (t : ZMod q) : BBESK G :=
  { D := (msk.beta + t * dotProduct msk.alpha z) • g
    K := t • g }

/-- `D` component of `bbeKeyGenDet`. -/
@[simp] theorem bbeKeyGenDet_D (g : G) (msk : BBEMSK n q) (z : Fin n → ZMod q) (t : ZMod q) :
    (bbeKeyGenDet g msk z t).D = (msk.beta + t * dotProduct msk.alpha z) • g := by rfl

/-- `K` component of `bbeKeyGenDet`. -/
@[simp] theorem bbeKeyGenDet_K (g : G) (msk : BBEMSK n q) (z : Fin n → ZMod q) (t : ZMod q) :
    (bbeKeyGenDet g msk z t).K = t • g := by rfl

/-- Deterministic BBE Encryption (`main.tex:396-403`) given randomness `r, s : ZMod q`. -/
def bbeEncryptDet (g : G) (mpk : BBEMPK n G GT) (msg : GT) (r s : ZMod q) :
    BBECiphertext n G GT :=
  { cMsg := r • mpk.Y + msg
    c0 := r • g
    cVec := fun i => r • mpk.gVec i + s • mpk.T i }

/-- `cMsg` component of `bbeEncryptDet`. -/
@[simp] theorem bbeEncryptDet_cMsg (g : G) (mpk : BBEMPK n G GT) (msg : GT) (r s : ZMod q) :
    (bbeEncryptDet g mpk msg r s).cMsg = r • mpk.Y + msg := by rfl

/-- `c0` component of `bbeEncryptDet`. -/
@[simp] theorem bbeEncryptDet_c0 (g : G) (mpk : BBEMPK n G GT) (msg : GT) (r s : ZMod q) :
    (bbeEncryptDet g mpk msg r s).c0 = r • g := by rfl

/-- `cVec` component of `bbeEncryptDet`. -/
@[simp] theorem bbeEncryptDet_cVec (g : G) (mpk : BBEMPK n G GT) (msg : GT) (r s : ZMod q)
    (i : Fin n) :
    (bbeEncryptDet g mpk msg r s).cVec i = r • mpk.gVec i + s • mpk.T i := by rfl

/-- BBE Decryption (`main.tex:405-415`): computes `e₀ = e(K, ∑ z_i • C_i)`, `e₁ = e(D, C_0)`,
and returns `C_I - e₁ + e₀` (the additive-group form of `C_I · e₁⁻¹ · e₀`). -/
def bbeDecrypt (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT) (z : Fin n → ZMod q)
    (sk : BBESK G) (ct : BBECiphertext n G GT) : GT :=
  let e0 := e sk.K (∑ i : Fin n, z i • ct.cVec i)
  let e1 := e sk.D ct.c0
  ct.cMsg - e1 + e0

/-- **Exact BBE Decryption Identity** (Section IV.B.1, `main.tex:503-507`): for all `w, z, α`,
`β, t, r, s`, and `msg`, decryption evaluates to `msg + (s * t * ⟨w, z⟩) • e(g, g)`. -/
theorem bbeDecrypt_bbeEncryptDet (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w z α : Fin n → ZMod q) (β t r s : ZMod q) (msg : GT) :
    let setup := bbeSetupDet g e w α β
    let sk := bbeKeyGenDet g setup.2 z t
    let ct := bbeEncryptDet g setup.1 msg r s
    bbeDecrypt e z sk ct = msg + (s * t * dotProduct w z) • e g g := by
  dsimp only [bbeSetupDet, bbeKeyGenDet, bbeEncryptDet, bbeDecrypt]
  have hsum :
      (∑ i : Fin n, z i • (r • (α i • g) + s • (w i • g))) =
        (r * dotProduct α z + s * dotProduct w z) • g := by
    have hterm : ∀ i : Fin n,
        z i • (r • (α i • g) + s • (w i • g)) = (r * (α i * z i) + s * (w i * z i)) • g := by
      intro i
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      ring
    simp_rw [hterm, ← Finset.sum_smul, Finset.sum_add_distrib, ← Finset.mul_sum, dotProduct]
  rw [hsum]
  have he0 : e (t • g) ((r * dotProduct α z + s * dotProduct w z) • g) =
      (r * t * dotProduct α z + s * t * dotProduct w z) • e g g := by
    rw [LinearMap.map_smul₂, map_smul, smul_smul]
    congr 1
    ring
  have he1 : e ((β + t * dotProduct α z) • g) (r • g) =
      (r * β + r * t * dotProduct α z) • e g g := by
    rw [LinearMap.map_smul₂, map_smul, smul_smul]
    congr 1
    ring
  rw [he0, he1, smul_smul]
  rw [add_smul (r * β), add_smul (r * t * dotProduct α z)]
  abel

/-- **BBE Correctness (Deterministic)** (Section III.D `main.tex:412-415` & Section IV.B.1
`main.tex:501-507`): whenever `⟨w, z⟩ = 0` in `ZMod q`, decryption recovers `msg` identically. -/
theorem bbeDecrypt_bbeEncryptDet_eq_of_dotProduct_eq_zero
    (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w z α : Fin n → ZMod q) (β t r s : ZMod q) (msg : GT)
    (horth : dotProduct w z = 0) :
    let setup := bbeSetupDet g e w α β
    let sk := bbeKeyGenDet g setup.2 z t
    let ct := bbeEncryptDet g setup.1 msg r s
    bbeDecrypt e z sk ct = msg := by
  dsimp only
  rw [bbeDecrypt_bbeEncryptDet, horth, mul_zero, zero_smul, add_zero]

/-- **Non-orthogonal decryption mismatch**: in a prime-order pairing group with `e(g, g) ≠ 0`,
if `s ≠ 0`, `t ≠ 0`, and `⟨w, z⟩ ≠ 0`, decryption does not recover `msg`. -/
theorem bbeDecrypt_ne_of_dotProduct_ne_zero [Fact q.Prime]
    (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT) (hne : e g g ≠ 0)
    (w z α : Fin n → ZMod q) (β : ZMod q) {t r s : ZMod q}
    (hs : s ≠ 0) (ht : t ≠ 0) (hnonorth : dotProduct w z ≠ 0) (msg : GT) :
    let setup := bbeSetupDet g e w α β
    let sk := bbeKeyGenDet g setup.2 z t
    let ct := bbeEncryptDet g setup.1 msg r s
    bbeDecrypt e z sk ct ≠ msg := by
  dsimp only
  rw [bbeDecrypt_bbeEncryptDet]
  intro heq
  have hzero : (s * t * dotProduct w z) • e g g = 0 := by
    have h1 := congrArg (fun x => x - msg) heq
    simpa [add_sub_cancel_left] using h1
  have hcoeff : s * t * dotProduct w z ≠ 0 := mul_ne_zero (mul_ne_zero hs ht) hnonorth
  have hinv := congrArg (fun x => (s * t * dotProduct w z)⁻¹ • x) hzero
  rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul, smul_zero] at hinv
  exact hne hinv

end Deterministic

/-! ### Probabilistic `ProbComp` BBE Algorithms (`main.tex:391-403`) -/

section Probabilistic

variable {n : ℕ} (q : ℕ) [NeZero q] {G GT : Type} [AddCommGroup G] [Module (ZMod q) G]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- Probabilistic BBE Setup (`main.tex:391-393`): samples uniform `α ← (ZMod q)ⁿ` and
`β ← ZMod q`. -/
noncomputable def bbeSetup (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w : Fin n → ZMod q) : ProbComp (BBEMPK n G GT × BBEMSK n q) := do
  let α ← $ᵗ (Fin n → ZMod q)
  let β ← $ᵗ ZMod q
  return bbeSetupDet g e w α β

/-- Probabilistic BBE Key Generation (`main.tex:394`): samples uniform `t ← ZMod q`. -/
noncomputable def bbeKeyGen (g : G) (msk : BBEMSK n q) (z : Fin n → ZMod q) :
    ProbComp (BBESK G) := do
  let t ← $ᵗ ZMod q
  return bbeKeyGenDet g msk z t

/-- Probabilistic BBE Encryption (`main.tex:396-403`): samples uniform `r, s ← ZMod q`. -/
noncomputable def bbeEncrypt (g : G) (mpk : BBEMPK n G GT) (msg : GT) :
    ProbComp (BBECiphertext n G GT) := do
  let r ← $ᵗ ZMod q
  let s ← $ᵗ ZMod q
  return bbeEncryptDet g mpk msg r s

/-- Unit-scalar BBE Setup: samples uniform `α ← (ZMod q)ⁿ` and nonzero `β ← (ZMod q)ˣ`. -/
noncomputable def bbeSetupUnits [Fact q.Prime] (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w : Fin n → ZMod q) : ProbComp (BBEMPK n G GT × BBEMSK n q) := do
  let α ← $ᵗ (Fin n → ZMod q)
  let β ← $ᵗ (ZMod q)ˣ
  return bbeSetupDet g e w α β.1

/-- Unit-scalar BBE Encryption: samples nonzero `r, s ← (ZMod q)ˣ`. -/
noncomputable def bbeEncryptUnits [Fact q.Prime] (g : G) (mpk : BBEMPK n G GT) (msg : GT) :
    ProbComp (BBECiphertext n G GT) := do
  let r ← $ᵗ (ZMod q)ˣ
  let s ← $ᵗ (ZMod q)ˣ
  return bbeEncryptDet g mpk msg r.1 s.1

/-- `PMF` law of `bbeSetup`. -/
theorem eval_bbeSetup (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT) (w : Fin n → ZMod q) :
    ProbComp.eval (bbeSetup q g e w) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          PMF.pure (bbeSetupDet g e w α β) := by
  simp only [bbeSetup, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- `PMF` law of `bbeKeyGen`. -/
theorem eval_bbeKeyGen (g : G) (msk : BBEMSK n q) (z : Fin n → ZMod q) :
    ProbComp.eval (bbeKeyGen q g msk z) =
      (PMF.uniformOfFintype (ZMod q)).bind fun t =>
        PMF.pure (bbeKeyGenDet g msk z t) := by
  simp only [bbeKeyGen, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- `PMF` law of `bbeEncrypt`. -/
theorem eval_bbeEncrypt (g : G) (mpk : BBEMPK n G GT) (msg : GT) :
    ProbComp.eval (bbeEncrypt q g mpk msg) =
      (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)).bind fun s =>
          PMF.pure (bbeEncryptDet g mpk msg r s) := by
  simp only [bbeEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- `PMF` law of `bbeSetupUnits`. -/
theorem eval_bbeSetupUnits [Fact q.Prime] (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w : Fin n → ZMod q) :
    ProbComp.eval (bbeSetupUnits q g e w) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun β =>
          PMF.pure (bbeSetupDet g e w α β.1) := by
  simp only [bbeSetupUnits, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- `PMF` law of `bbeEncryptUnits`. -/
theorem eval_bbeEncryptUnits [Fact q.Prime] (g : G) (mpk : BBEMPK n G GT) (msg : GT) :
    ProbComp.eval (bbeEncryptUnits q g mpk msg) =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun s =>
          PMF.pure (bbeEncryptDet g mpk msg r.1 s.1) := by
  simp only [bbeEncryptUnits, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]

/-- **Probabilistic BBE Correctness** (`main.tex:412-415,501-507`): for every supported setup
key pair `(mpk, msk)`, private key `sk`, and ciphertext `ct`, if `⟨w, z⟩ = 0` then decryption
recovers `msg`. -/
theorem bbe_correct (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (w z : Fin n → ZMod q) (horth : dotProduct w z = 0) (msg : GT) :
    ∀ keys ∈ (ProbComp.eval (bbeSetup q g e w)).support,
      ∀ sk ∈ (ProbComp.eval (bbeKeyGen q g keys.2 z)).support,
        ∀ ct ∈ (ProbComp.eval (bbeEncrypt q g keys.1 msg)).support,
          bbeDecrypt e z sk ct = msg := by
  intro keys hkeys sk hsk ct hct
  simp only [bbeSetup, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkeys
  obtain ⟨α, _, β, _, rfl⟩ := hkeys
  simp only [bbeKeyGen, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsk
  obtain ⟨t, _, rfl⟩ := hsk
  simp only [bbeEncrypt, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  obtain ⟨r, _, s, _, rfl⟩ := hct
  exact bbeDecrypt_bbeEncryptDet_eq_of_dotProduct_eq_zero g e w z α β t r s msg horth

end Probabilistic

/-! ### Bridge to `Cslib.Crypto.PairingGroupFamily` -/

private def symPairAux {G₀ : PrimeOrderGroupFamily} {G₁ GT : G₀.Companion} (hSym : G₁ = G₀.self)
    (pair : ∀ d, G₀.Carrier d →ₗ[ZMod (G₀.order d)] G₁.Carrier d →ₗ[ZMod (G₀.order d)] GT.Carrier d)
    (d : G₀.Desc) :
    G₀.Carrier d →ₗ[ZMod (G₀.order d)]
      G₀.Carrier d →ₗ[ZMod (G₀.order d)] GT.Carrier d := by
  subst hSym
  exact pair d

/-- Extract the symmetric `ZMod (P.G₀.order d)`-bilinear pairing
`G₀ d →ₗ G₀ d →ₗ GT d` from a symmetric `Cslib.Crypto.PairingGroupFamily` (`P.G₁ = P.G₀.self`). -/
def symPair (P : PairingGroupFamily) (hSym : P.G₁ = P.G₀.self) (d : P.G₀.Desc) :
    P.G₀.Carrier d →ₗ[ZMod (P.G₀.order d)]
      P.G₀.Carrier d →ₗ[ZMod (P.G₀.order d)] P.GT.Carrier d :=
  symPairAux hSym P.pair d

/-- When `P.G₁` is definitionally `P.G₀.self`, `symPair` reduces to `P.pair`. -/
@[simp] theorem symPair_rfl {G₀ : PrimeOrderGroupFamily} {GT : G₀.Companion}
    {pair : ∀ d, G₀.Carrier d →ₗ[ZMod (G₀.order d)]
      G₀.self.Carrier d →ₗ[ZMod (G₀.order d)] GT.Carrier d}
    {hgen pe hpe hppt} (d : G₀.Desc) :
    symPair ⟨G₀, G₀.self, GT, pair, hgen, pe, hpe, hppt⟩ rfl d = pair d := by
  rfl

/-- Evaluating `symPair` on the generator `(g, g)` gives the target-group generator `g_T`. -/
theorem symPair_generator (P : PairingGroupFamily) (hSym : P.G₁ = P.G₀.self) (d : P.G₀.Desc) :
    symPair P hSym d (P.G₀.generator d) (P.G₀.generator d) = P.GT.generator d := by
  obtain ⟨G₀, G₁, GT, pair, hgen, pe, hpe, hppt⟩ := P
  dsimp only at hSym
  subst hSym
  simpa [symPair, symPairAux] using hgen d

/-- Non-degeneracy of `symPair`: `e(g, g) ≠ 0`. -/
theorem symPair_generator_ne_zero (P : PairingGroupFamily) (hSym : P.G₁ = P.G₀.self)
    (d : P.G₀.Desc) :
    symPair P hSym d (P.G₀.generator d) (P.G₀.generator d) ≠ 0 := by
  rw [symPair_generator]
  exact P.GT.generator_ne_zero d

/-- Every element of `P.GT.Carrier d` is a `ZMod (P.G₀.order d)`-multiple of `e(g, g)`. -/
theorem symPair_smul_surjective (P : PairingGroupFamily) (hSym : P.G₁ = P.G₀.self)
    (d : P.G₀.Desc) :
    Function.Surjective fun c : ZMod (P.G₀.order d) =>
      c • symPair P hSym d (P.G₀.generator d) (P.G₀.generator d) := by
  rw [symPair_generator]
  exact P.GT.toFamily.smul_generator_surjective d

/-! ### Concrete Non-Degenerate Pairing Witness (`q = 5`, `n = 2`) -/

/-- Concrete intended-domain witness (`q = 5`, `G = GT = ZMod 5`, `g = 1`, `e(x, y) = x * y`,
`n = 2`, `w = (1, 2)`, orthogonal `z = (2, 4)`, non-orthogonal `z' = (1, 0)`) verifying
non-vacuity of BBE correctness and non-orthogonal mismatch. -/
theorem bbe_correctness_witness :
    let e : ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5 := LinearMap.mul (ZMod 5) (ZMod 5)
    let w : Fin 2 → ZMod 5 := ![1, 2]
    let zOrth : Fin 2 → ZMod 5 := ![2, 4]
    let zNonOrth : Fin 2 → ZMod 5 := ![1, 0]
    e 1 1 ≠ 0 ∧
      dotProduct w zOrth = 0 ∧
      dotProduct w zNonOrth ≠ 0 ∧
      (∀ (α : Fin 2 → ZMod 5) (β t r s msg : ZMod 5),
        let setup := bbeSetupDet (1 : ZMod 5) e w α β
        bbeDecrypt e zOrth (bbeKeyGenDet (1 : ZMod 5) setup.2 zOrth t)
          (bbeEncryptDet (1 : ZMod 5) setup.1 msg r s) = msg) ∧
      (∀ (α : Fin 2 → ZMod 5) (β msg : ZMod 5),
        let setup := bbeSetupDet (1 : ZMod 5) e w α β
        bbeDecrypt e zNonOrth (bbeKeyGenDet (1 : ZMod 5) setup.2 zNonOrth (1 : ZMod 5))
          (bbeEncryptDet (1 : ZMod 5) setup.1 msg (1 : ZMod 5) (1 : ZMod 5)) ≠ msg) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e : ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5 := LinearMap.mul (ZMod 5) (ZMod 5)
  let w : Fin 2 → ZMod 5 := ![1, 2]
  let zOrth : Fin 2 → ZMod 5 := ![2, 4]
  let zNonOrth : Fin 2 → ZMod 5 := ![1, 0]
  have he : e 1 1 ≠ 0 := by simp [e]
  have horth : dotProduct w zOrth = 0 := by
    simp only [w, zOrth, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rfl
  have hnonorth : dotProduct w zNonOrth ≠ 0 := by
    simp only [w, zNonOrth, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero]
    exact one_ne_zero
  refine ⟨he, horth, hnonorth, ?_, ?_⟩
  · intro α β t r s msg
    exact bbeDecrypt_bbeEncryptDet_eq_of_dotProduct_eq_zero 1 e w zOrth α β t r s msg horth
  · intro α β msg
    exact bbeDecrypt_ne_of_dotProduct_ne_zero 1 e he w zNonOrth α β
      one_ne_zero one_ne_zero hnonorth msg

end Papers.arxiv_2402_15797

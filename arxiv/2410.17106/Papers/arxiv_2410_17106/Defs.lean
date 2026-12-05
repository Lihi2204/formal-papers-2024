module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huang Neng, "Feature Homomorphism -- A
   Cryptographic Scheme For Data Verification Under Ciphertext-Only Conditions",
   arXiv:2410.17106, https://arxiv.org/abs/2410.17106. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Algebra.Field.LinearFractional
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Feature Homomorphism: Core Framework and Cross-Ratio Foundations

This module formalizes Section 3 (Equations (1)–(6)) and Section 4.1 / 4.3 (Equations (7), (15),
(16), (18), (19)) of Huang Neng, *Feature Homomorphism -- A Cryptographic Scheme For Data
Verification Under Ciphertext-Only Conditions* (`arXiv:2410.17106`).

## Main definitions

* `Papers.arxiv_2410_17106.FeatureHomomorphicGroup`: abstract encryption, decryption, and
  Feature Homomorphic Algorithm (FHA) group (Section 3.1, Equations (1)–(3)).
* `Papers.arxiv_2410_17106.FeatureHomomorphicGroup.IsReversible` and
  `FeatureHomomorphicGroup.IsFeatureHomomorphic`: decryption reversibility (Equation (2)) and
  plaintext–ciphertext HFV equality (Equation (3)).
* `Papers.arxiv_2410_17106.FeatureHomomorphicGroup.verifyConsistency`: ciphertext-only data
  consistency check (Section 3.2, Equations (4)–(6)).
* `Papers.arxiv_2410_17106.FeatureHomomorphicGroup.toEncScheme`: bridge to
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`.
* `Papers.arxiv_2410_17106.FeatureHomomorphicGroup.withSHA256`: post-composition of an FHA with
  `Cslib.Crypto.SHA2.sha256` (Equations (18)–(19)).
* `Papers.arxiv_2410_17106.plainCrossRatio`, `plainCrossRatioSq`, `pointCrossRatioSq`, and
  `pointCrossRatioReal`: 1D signed cross-ratio (Equations (7), (15)), its square, and 2D squared
  and real Euclidean cross-ratios (Equation (16)).
* `Papers.arxiv_2410_17106.blockMap4`: 4-element chunking with trailing partial blocks assigned
  value `1` (Section 4.3, p. 283; Section 5.3.4, p. 464).

## Main results

* `Papers.arxiv_2410_17106.FeatureHomomorphicGroup.fha_eq_chain`: full Equation (3) chain
  `FHA(M) = FHA(C) = FHA(D(k_D, C)) = FHA(E(k_E, M))`.
* `Papers.arxiv_2410_17106.FeatureHomomorphicGroup.verifyConsistency_enc`: soundness of
  ciphertext-only verification (Equations (4)–(6)).
* `Papers.arxiv_2410_17106.plainCrossRatio_eq_expanded`: polynomial expansion of Equation (15).
* `Papers.arxiv_2410_17106.plainCrossRatio_eq_onePoint_crossRatio`: bridge to
  `OnePoint.crossRatio` from `TauCeti`.
* `Papers.arxiv_2410_17106.plainCrossRatio_moebius_invariant`: Möbius / linear-fractional
  invariance via `TauCeti.crossRatio_comp_eq_of_sub_eq_div`.
* `Papers.arxiv_2410_17106.plainCrossRatio_affine_invariant`,
  `plainCrossRatio_scale_invariant`, and `pointCrossRatioSq_scale_invariant`.
-/

public section

namespace Papers.arxiv_2410_17106

/-! ### Section 3: Abstract Feature Homomorphic Algorithm Group -/

/-- A **Feature Homomorphic Algorithm Group** (Section 3.1, Equations (1)–(3)), comprising
encryption `enc`, decryption `dec`, and Feature Homomorphic Algorithms `fhaPlain` / `fhaCipher`
producing Homomorphic Feature Values (HFVs) in `Feature`. -/
@[ext]
structure FeatureHomomorphicGroup
    (Plaintext Ciphertext EncKey DecKey Feature : Type*) where
  /-- Feature Homomorphic Encryption Algorithm `E(k_E, M)` (Equation (1)). -/
  enc : EncKey → Plaintext → Ciphertext
  /-- Feature Homomorphic Decryption Algorithm `D(k_D, C)` (Equation (2)). -/
  dec : DecKey → Ciphertext → Plaintext
  /-- Feature Homomorphic Algorithm on plaintexts `FHA(M)` (Equation (3)). -/
  fhaPlain : Plaintext → Feature
  /-- Feature Homomorphic Algorithm on ciphertexts `FHA(C)` (Equation (3)). -/
  fhaCipher : Ciphertext → Feature

namespace FeatureHomomorphicGroup

variable {M C KE KD V W : Type*}

/-- **Reversibility** (Section 3.1, Equation (2)): decrypting the encryption of any valid
plaintext under a valid key pair recovers the original plaintext. -/
def IsReversible (S : FeatureHomomorphicGroup M C KE KD V)
    (ValidKey : KE → KD → Prop) (ValidMsg : KE → M → Prop) : Prop :=
  ∀ kE kD m, ValidKey kE kD → ValidMsg kE m → S.dec kD (S.enc kE m) = m

/-- Characterization of `IsReversible`. -/
theorem isReversible_iff (S : FeatureHomomorphicGroup M C KE KD V)
    (ValidKey : KE → KD → Prop) (ValidMsg : KE → M → Prop) :
    S.IsReversible ValidKey ValidMsg ↔
      ∀ kE kD m, ValidKey kE kD → ValidMsg kE m → S.dec kD (S.enc kE m) = m := by
  rfl

/-- Applying `IsReversible` to a valid key pair and message recovers the plaintext. -/
theorem IsReversible.dec_enc {S : FeatureHomomorphicGroup M C KE KD V}
    {ValidKey : KE → KD → Prop} {ValidMsg : KE → M → Prop}
    (hRev : S.IsReversible ValidKey ValidMsg)
    {kE : KE} {kD : KD} {m : M} (hk : ValidKey kE kD) (hm : ValidMsg kE m) :
    S.dec kD (S.enc kE m) = m :=
  hRev kE kD m hk hm

/-- **Feature Homomorphism** (Section 3.1, Equation (3)): every valid plaintext and its
corresponding ciphertext yield the same Homomorphic Feature Value. -/
def IsFeatureHomomorphic (S : FeatureHomomorphicGroup M C KE KD V)
    (ValidKey : KE → KD → Prop) (ValidMsg : KE → M → Prop) : Prop :=
  ∀ kE kD m, ValidKey kE kD → ValidMsg kE m → S.fhaCipher (S.enc kE m) = S.fhaPlain m

/-- Characterization of `IsFeatureHomomorphic`. -/
theorem isFeatureHomomorphic_iff (S : FeatureHomomorphicGroup M C KE KD V)
    (ValidKey : KE → KD → Prop) (ValidMsg : KE → M → Prop) :
    S.IsFeatureHomomorphic ValidKey ValidMsg ↔
      ∀ kE kD m, ValidKey kE kD → ValidMsg kE m → S.fhaCipher (S.enc kE m) = S.fhaPlain m := by
  rfl

/-- Applying `IsFeatureHomomorphic` to a valid key pair and message yields equal HFVs. -/
theorem IsFeatureHomomorphic.fhaCipher_enc {S : FeatureHomomorphicGroup M C KE KD V}
    {ValidKey : KE → KD → Prop} {ValidMsg : KE → M → Prop}
    (hFH : S.IsFeatureHomomorphic ValidKey ValidMsg)
    {kE : KE} {kD : KD} {m : M} (hk : ValidKey kE kD) (hm : ValidMsg kE m) :
    S.fhaCipher (S.enc kE m) = S.fhaPlain m :=
  hFH kE kD m hk hm

/-- Full **Equation (3)** identity chain:
`HFV = FHA(M) = FHA(C) = FHA(D(k_D, C)) = FHA(E(k_E, M))` for `C = E(k_E, M)`. -/
theorem fha_eq_chain (S : FeatureHomomorphicGroup M C KE KD V)
    {ValidKey : KE → KD → Prop} {ValidMsg : KE → M → Prop}
    (hRev : S.IsReversible ValidKey ValidMsg)
    (hFH : S.IsFeatureHomomorphic ValidKey ValidMsg)
    {kE : KE} {kD : KD} {m : M} (hk : ValidKey kE kD) (hm : ValidMsg kE m) :
    let c := S.enc kE m
    S.fhaPlain m = S.fhaCipher c ∧
      S.fhaCipher c = S.fhaPlain (S.dec kD c) ∧
      S.fhaPlain (S.dec kD c) = S.fhaCipher (S.enc kE m) := by
  have h1 : S.fhaCipher (S.enc kE m) = S.fhaPlain m := hFH kE kD m hk hm
  have h2 : S.dec kD (S.enc kE m) = m := hRev kE kD m hk hm
  refine ⟨h1.symm, ?_, ?_⟩
  · rw [h2, h1]
  · rw [h2, h1]

/-- Ciphertext-only **data consistency verification** (Section 3.2, Equation (6)): compares the
claimed plaintext HFV against the HFV computed directly from the ciphertext without decryption. -/
def verifyConsistency (S : FeatureHomomorphicGroup M C KE KD V) [DecidableEq V]
    (hfv : V) (c : C) : Bool :=
  decide (S.fhaCipher c = hfv)

/-- Characterization of `verifyConsistency = true` (Equation (6)). -/
theorem verifyConsistency_eq_true_iff (S : FeatureHomomorphicGroup M C KE KD V) [DecidableEq V]
    (hfv : V) (c : C) :
    S.verifyConsistency hfv c = true ↔ S.fhaCipher c = hfv := by
  simp [verifyConsistency]

/-- **Soundness of ciphertext-only verification** (Section 3.2, Equations (4)–(6)): when the data
owner sends `HFV = FHA(M)` and `C = E(k_E, M)`, the verifier accepts `C` without decrypting. -/
theorem verifyConsistency_enc (S : FeatureHomomorphicGroup M C KE KD V) [DecidableEq V]
    {ValidKey : KE → KD → Prop} {ValidMsg : KE → M → Prop}
    (hFH : S.IsFeatureHomomorphic ValidKey ValidMsg)
    {kE : KE} {kD : KD} {m : M} (hk : ValidKey kE kD) (hm : ValidMsg kE m) :
    S.verifyConsistency (S.fhaPlain m) (S.enc kE m) = true := by
  rw [verifyConsistency_eq_true_iff]
  exact hFH kE kD m hk hm

/-- Post-compose the Feature Homomorphic Algorithm with a hash or digest map `H : V → W`
(Section 4.3, Equations (18)–(19)). -/
def withHash (S : FeatureHomomorphicGroup M C KE KD V) (H : V → W) :
    FeatureHomomorphicGroup M C KE KD W where
  enc := S.enc
  dec := S.dec
  fhaPlain m := H (S.fhaPlain m)
  fhaCipher c := H (S.fhaCipher c)

/-- Encryption of `S.withHash H` agrees with `S.enc`. -/
@[simp]
theorem withHash_enc (S : FeatureHomomorphicGroup M C KE KD V) (H : V → W) :
    (S.withHash H).enc = S.enc := by
  rfl

/-- Decryption of `S.withHash H` agrees with `S.dec`. -/
@[simp]
theorem withHash_dec (S : FeatureHomomorphicGroup M C KE KD V) (H : V → W) :
    (S.withHash H).dec = S.dec := by
  rfl

/-- Plaintext FHA of `S.withHash H` applies `H` to `S.fhaPlain`. -/
@[simp]
theorem withHash_fhaPlain (S : FeatureHomomorphicGroup M C KE KD V) (H : V → W) (m : M) :
    (S.withHash H).fhaPlain m = H (S.fhaPlain m) := by
  rfl

/-- Ciphertext FHA of `S.withHash H` applies `H` to `S.fhaCipher`. -/
@[simp]
theorem withHash_fhaCipher (S : FeatureHomomorphicGroup M C KE KD V) (H : V → W) (c : C) :
    (S.withHash H).fhaCipher c = H (S.fhaCipher c) := by
  rfl

/-- Post-composition with any hash function preserves reversibility. -/
theorem isReversible_withHash (S : FeatureHomomorphicGroup M C KE KD V) (H : V → W)
    {ValidKey : KE → KD → Prop} {ValidMsg : KE → M → Prop}
    (hRev : S.IsReversible ValidKey ValidMsg) :
    (S.withHash H).IsReversible ValidKey ValidMsg :=
  hRev

/-- Post-composition with any hash function preserves Feature Homomorphism (Equations (18)–(19)). -/
theorem isFeatureHomomorphic_withHash (S : FeatureHomomorphicGroup M C KE KD V) (H : V → W)
    {ValidKey : KE → KD → Prop} {ValidMsg : KE → M → Prop}
    (hFH : S.IsFeatureHomomorphic ValidKey ValidMsg) :
    (S.withHash H).IsFeatureHomomorphic ValidKey ValidMsg := by
  intro kE kD m hk hm
  exact congrArg H (hFH kE kD m hk hm)

/-- Post-compose a byte-valued FHA with FIPS 180-4 SHA-256 (`Cslib.Crypto.SHA2.sha256`). -/
def withSHA256 (S : FeatureHomomorphicGroup M C KE KD (List Cslib.Crypto.Byte)) :
    FeatureHomomorphicGroup M C KE KD (Cslib.Crypto.FixedBytes 32) :=
  S.withHash Cslib.Crypto.SHA2.sha256

/-- Post-composition with `Cslib.Crypto.SHA2.sha256` preserves Feature Homomorphism. -/
theorem isFeatureHomomorphic_withSHA256
    (S : FeatureHomomorphicGroup M C KE KD (List Cslib.Crypto.Byte))
    {ValidKey : KE → KD → Prop} {ValidMsg : KE → M → Prop}
    (hFH : S.IsFeatureHomomorphic ValidKey ValidMsg) :
    S.withSHA256.IsFeatureHomomorphic ValidKey ValidMsg :=
  S.isFeatureHomomorphic_withHash Cslib.Crypto.SHA2.sha256 hFH

/-- Bridge to `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`: any reversible
`FeatureHomomorphicGroup` whose encryption is valid on all plaintexts yields a `Cslib`
encryption scheme over valid key pairs. -/
noncomputable def toEncScheme.{u} {M C KE KD V : Type u}
    (S : FeatureHomomorphicGroup M C KE KD V)
    {ValidKey : KE → KD → Prop}
    (gen : PMF { p : KE × KD // ValidKey p.1 p.2 })
    (hRev : S.IsReversible ValidKey (fun _ _ ↦ True)) :
    Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme M { p : KE × KD // ValidKey p.1 p.2 } C :=
  Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.ofPure gen
    (fun k m ↦ S.enc k.1.1 m)
    (fun k c ↦ S.dec k.1.2 c)
    (fun k m ↦ hRev k.1.1 k.1.2 m k.2 trivial)

end FeatureHomomorphicGroup

/-! ### Section 4.1 & 4.3: Cross-Ratio Definitions and Projective Invariance -/

section CrossRatio

variable {K : Type*} [Field K]

/-- The **cross-ratio** of four collinear points `x₁, x₂, x₃, x₄` (Section 4.1, Equation (7);
Section 4.3, Equation (15)):
`ABCD = ((x₃ - x₁) * (x₄ - x₂)) / ((x₃ - x₂) * (x₄ - x₁))`. -/
def plainCrossRatio (x₁ x₂ x₃ x₄ : K) : K :=
  ((x₃ - x₁) * (x₄ - x₂)) / ((x₃ - x₂) * (x₄ - x₁))

/-- Defining formula for `plainCrossRatio`. -/
theorem plainCrossRatio_eq (x₁ x₂ x₃ x₄ : K) :
    plainCrossRatio x₁ x₂ x₃ x₄ = ((x₃ - x₁) * (x₄ - x₂)) / ((x₃ - x₂) * (x₄ - x₁)) := by
  rfl

/-- **Equation (7) / Equation (15) ratio-of-ratios form**:
`ABCD = ((x₃ - x₁) / (x₃ - x₂)) / ((x₄ - x₁) / (x₄ - x₂))`. -/
theorem plainCrossRatio_eq_div_div (x₁ x₂ x₃ x₄ : K) :
    plainCrossRatio x₁ x₂ x₃ x₄ =
      ((x₃ - x₁) / (x₃ - x₂)) / ((x₄ - x₁) / (x₄ - x₂)) := by
  simp only [plainCrossRatio, div_div_div_eq]

/-- **Equation (15) expanded polynomial form**:
`ABCD = (x₁ x₂ - x₁ x₄ - x₂ x₃ + x₃ x₄) / (x₁ x₂ - x₁ x₃ - x₂ x₄ + x₃ x₄)`. -/
theorem plainCrossRatio_eq_expanded (x₁ x₂ x₃ x₄ : K) :
    plainCrossRatio x₁ x₂ x₃ x₄ =
      (x₁ * x₂ - x₁ * x₄ - x₂ * x₃ + x₃ * x₄) /
        (x₁ * x₂ - x₁ * x₃ - x₂ * x₄ + x₃ * x₄) := by
  simp only [plainCrossRatio]
  congr 1 <;> ring

/-- Exact 1:1 identification with `TauCeti`'s projective cross-ratio `OnePoint.crossRatio`:
`OnePoint.crossRatio x₁ x₄ x₂ x₃ = plainCrossRatio x₁ x₂ x₃ x₄` for distinct finite points. -/
theorem plainCrossRatio_eq_onePoint_crossRatio [DecidableEq K]
    {x₁ x₂ x₃ x₄ : K} (h₁₄ : x₁ ≠ x₄) (h₁₂ : x₁ ≠ x₂) (h₄₂ : x₄ ≠ x₂) (h₃₂ : x₃ ≠ x₂) :
    OnePoint.crossRatio (x₁ : OnePoint K) x₄ x₂ x₃ =
      ((plainCrossRatio x₁ x₂ x₃ x₄ : K) : OnePoint K) := by
  rw [OnePoint.crossRatio_coe h₁₄ h₁₂ h₄₂ h₃₂, plainCrossRatio_eq]

/-- **Squared plaintext cross-ratio** `(ABCD)²` (Section 4.3, p. 283; Equations (18), (27)). -/
def plainCrossRatioSq (x₁ x₂ x₃ x₄ : K) : K :=
  (plainCrossRatio x₁ x₂ x₃ x₄) ^ 2

/-- Defining formula for `plainCrossRatioSq`. -/
theorem plainCrossRatioSq_eq_sq (x₁ x₂ x₃ x₄ : K) :
    plainCrossRatioSq x₁ x₂ x₃ x₄ = (plainCrossRatio x₁ x₂ x₃ x₄) ^ 2 := by
  rfl

/-- Expanded quotient form of `plainCrossRatioSq`. -/
theorem plainCrossRatioSq_eq_div (x₁ x₂ x₃ x₄ : K) :
    plainCrossRatioSq x₁ x₂ x₃ x₄ =
      ((x₃ - x₁) ^ 2 * (x₄ - x₂) ^ 2) / ((x₃ - x₂) ^ 2 * (x₄ - x₁) ^ 2) := by
  simp only [plainCrossRatioSq, plainCrossRatio, div_pow, mul_pow]

/-- **Squared Euclidean distance** between two planar points in `K × K`. -/
def sqDist2D (p q : K × K) : K :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Defining formula for `sqDist2D`. -/
theorem sqDist2D_eq (p q : K × K) :
    sqDist2D p q = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
  rfl

/-- Scaling both points by `s` multiplies `sqDist2D` by `s²`. -/
theorem sqDist2D_smul (s : K) (p q : K × K) :
    sqDist2D (s * p.1, s * p.2) (s * q.1, s * q.2) = s ^ 2 * sqDist2D p q := by
  simp only [sqDist2D]
  ring

/-- **Squared 2D ciphertext cross-ratio** `(A'B'C'D')²` (Section 4.3, Equation (16) squared;
Section 5.3.4; Section 5.4.3, Equation (33) squared). -/
def pointCrossRatioSq (p₁ p₂ p₃ p₄ : K × K) : K :=
  (sqDist2D p₃ p₁ * sqDist2D p₄ p₂) / (sqDist2D p₃ p₂ * sqDist2D p₄ p₁)

/-- Defining formula for `pointCrossRatioSq`. -/
theorem pointCrossRatioSq_eq (p₁ p₂ p₃ p₄ : K × K) :
    pointCrossRatioSq p₁ p₂ p₃ p₄ =
      (sqDist2D p₃ p₁ * sqDist2D p₄ p₂) / (sqDist2D p₃ p₂ * sqDist2D p₄ p₁) := by
  rfl

/-- **Real unsigned Euclidean ciphertext cross-ratio** `A'B'C'D'` (Section 4.3, Equation (16)). -/
noncomputable def pointCrossRatioReal (p₁ p₂ p₃ p₄ : ℝ × ℝ) : ℝ :=
  (Real.sqrt (sqDist2D p₃ p₁) * Real.sqrt (sqDist2D p₄ p₂)) /
    (Real.sqrt (sqDist2D p₃ p₂) * Real.sqrt (sqDist2D p₄ p₁))

/-- `pointCrossRatioReal` is always nonnegative. -/
theorem pointCrossRatioReal_nonneg (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    0 ≤ pointCrossRatioReal p₁ p₂ p₃ p₄ := by
  unfold pointCrossRatioReal
  positivity

/-- Squaring Equation (16) (`pointCrossRatioReal`) yields `pointCrossRatioSq` over `ℝ`. -/
theorem pointCrossRatioReal_sq (p₁ p₂ p₃ p₄ : ℝ × ℝ) :
    (pointCrossRatioReal p₁ p₂ p₃ p₄) ^ 2 = pointCrossRatioSq p₁ p₂ p₃ p₄ := by
  have hsq : ∀ p q : ℝ × ℝ, 0 ≤ sqDist2D p q := fun p q ↦ by
    unfold sqDist2D; positivity
  simp only [pointCrossRatioReal, pointCrossRatioSq, div_pow, mul_pow,
    Real.sq_sqrt (hsq _ _)]

/-- **Affine invariance of the cross-ratio** (Section 4.5.3; Section 5.3.6, p. 524):
applying `x ↦ α * x + β` (`α ≠ 0`) to all four points leaves `plainCrossRatio` unchanged. -/
theorem plainCrossRatio_affine_invariant {α β : K} (hα : α ≠ 0) (x₁ x₂ x₃ x₄ : K) :
    plainCrossRatio (α * x₁ + β) (α * x₂ + β) (α * x₃ + β) (α * x₄ + β) =
      plainCrossRatio x₁ x₂ x₃ x₄ := by
  simp only [plainCrossRatio]
  have hnum : (α * x₃ + β - (α * x₁ + β)) * (α * x₄ + β - (α * x₂ + β)) =
      α ^ 2 * ((x₃ - x₁) * (x₄ - x₂)) := by ring
  have hden : (α * x₃ + β - (α * x₂ + β)) * (α * x₄ + β - (α * x₁ + β)) =
      α ^ 2 * ((x₃ - x₂) * (x₄ - x₁)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hα)]

/-- **Scaling invariance of the cross-ratio** (used in Section 6.3, Equation (46)):
multiplying all four points by a nonzero scalar `s` preserves `plainCrossRatio`. -/
theorem plainCrossRatio_scale_invariant {s : K} (hs : s ≠ 0) (x₁ x₂ x₃ x₄ : K) :
    plainCrossRatio (s * x₁) (s * x₂) (s * x₃) (s * x₄) = plainCrossRatio x₁ x₂ x₃ x₄ := by
  simpa using plainCrossRatio_affine_invariant (β := 0) hs x₁ x₂ x₃ x₄

/-- **Scaling invariance of the 2D squared Euclidean cross-ratio** (used in Section 5.3.4):
multiplying all four ciphertext points `(xᵢ', yᵢ')` by a common nonzero factor `s` preserves
`pointCrossRatioSq`. -/
theorem pointCrossRatioSq_scale_invariant {s : K} (hs : s ≠ 0) (p₁ p₂ p₃ p₄ : K × K) :
    pointCrossRatioSq (s * p₁.1, s * p₁.2) (s * p₂.1, s * p₂.2)
      (s * p₃.1, s * p₃.2) (s * p₄.1, s * p₄.2) =
      pointCrossRatioSq p₁ p₂ p₃ p₄ := by
  simp only [pointCrossRatioSq, sqDist2D_smul]
  have hs4 : (s ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero 2 hs)
  calc
    (s ^ 2 * sqDist2D p₃ p₁ * (s ^ 2 * sqDist2D p₄ p₂)) /
        (s ^ 2 * sqDist2D p₃ p₂ * (s ^ 2 * sqDist2D p₄ p₁))
      = ((s ^ 2) ^ 2 * (sqDist2D p₃ p₁ * sqDist2D p₄ p₂)) /
          ((s ^ 2) ^ 2 * (sqDist2D p₃ p₂ * sqDist2D p₄ p₁)) := by ring
    _ = (sqDist2D p₃ p₁ * sqDist2D p₄ p₂) / (sqDist2D p₃ p₂ * sqDist2D p₄ p₁) :=
        mul_div_mul_left _ _ hs4

/-- **Möbius / linear-fractional invariance of `plainCrossRatio`**, derived directly from
`TauCeti.moebius_sub_moebius` and `TauCeti.crossRatio_comp_eq_of_sub_eq_div`. -/
theorem plainCrossRatio_moebius_invariant {a b c d : K} (hdet : a * d - b * c ≠ 0)
    {x₁ x₂ x₃ x₄ : K}
    (h₁ : c * x₁ + d ≠ 0) (h₂ : c * x₂ + d ≠ 0) (h₃ : c * x₃ + d ≠ 0) (h₄ : c * x₄ + d ≠ 0) :
    let φ : K → K := fun t ↦ (a * t + b) / (c * t + d)
    plainCrossRatio (φ x₁) (φ x₂) (φ x₃) (φ x₄) = plainCrossRatio x₁ x₂ x₃ x₄ := by
  intro φ
  simp only [plainCrossRatio]
  exact TauCeti.crossRatio_comp_eq_of_sub_eq_div
    (φ := φ) (d := fun t ↦ c * t + d) (κ := a * d - b * c) (S := { t | c * t + d ≠ 0 })
    hdet (fun _ ht ↦ ht) (fun s hs t ht ↦ TauCeti.moebius_sub_moebius ht hs) h₃ h₄ h₁ h₂

end CrossRatio

/-! ### 4-Element Block Cross-Ratio Aggregation (Sections 4.3 & 5.3.4) -/

section Blocks

/-- Apply a 4-point function `f` to consecutive blocks of 4 elements of a list; any trailing
nonempty block of fewer than 4 elements is assigned `1` (Section 4.3, line 283; Section 5.3.4,
line 464). -/
def blockMap4 {α β : Type*} [One β] (f : α → α → α → α → β) : List α → List β
  | [] => []
  | a :: b :: c :: d :: rest => f a b c d :: blockMap4 f rest
  | _ :: _ => [1]

/-- `blockMap4` on an empty list is empty. -/
@[simp]
theorem blockMap4_nil {α β : Type*} [One β] (f : α → α → α → α → β) :
    blockMap4 f [] = [] := by
  rfl

/-- `blockMap4` on four or more elements evaluates `f` on the first four and recurses. -/
@[simp]
theorem blockMap4_cons_four {α β : Type*} [One β] (f : α → α → α → α → β)
    (a b c d : α) (rest : List α) :
    blockMap4 f (a :: b :: c :: d :: rest) = f a b c d :: blockMap4 f rest := by
  rfl

/-- `blockMap4` on a 1-element tail emits `[1]`. -/
@[simp]
theorem blockMap4_singleton {α β : Type*} [One β] (f : α → α → α → α → β) (a : α) :
    blockMap4 f [a] = [1] := by
  rfl

/-- `blockMap4` on a 2-element tail emits `[1]`. -/
@[simp]
theorem blockMap4_pair {α β : Type*} [One β] (f : α → α → α → α → β) (a b : α) :
    blockMap4 f [a, b] = [1] := by
  rfl

/-- `blockMap4` on a 3-element tail emits `[1]`. -/
@[simp]
theorem blockMap4_triple {α β : Type*} [One β] (f : α → α → α → α → β) (a b c : α) :
    blockMap4 f [a, b, c] = [1] := by
  rfl

/-- Congruence of `blockMap4` across a mapped list `xs.map g` whenever `f₂ (g a) (g b) (g c) (g d)
= f₁ a b c d` on all elements satisfying `P`. -/
theorem blockMap4_map_eq {α β γ : Type*} [One γ]
    {f₁ : α → α → α → α → γ} {f₂ : β → β → β → β → γ} {g : α → β} {P : α → Prop}
    (h : ∀ a b c d, P a → P b → P c → P d → f₂ (g a) (g b) (g c) (g d) = f₁ a b c d) :
    ∀ xs : List α, (∀ x ∈ xs, P x) → blockMap4 f₂ (xs.map g) = blockMap4 f₁ xs
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | [_, _, _], _ => rfl
  | a :: b :: c :: d :: rest, hP => by
    simp only [List.map_cons, blockMap4_cons_four]
    have ha : P a := hP a (by simp)
    have hb : P b := hP b (by simp)
    have hc : P c := hP c (by simp)
    have hd : P d := hP d (by simp)
    have hrest : ∀ x ∈ rest, P x := fun x hx ↦ hP x (by simp [hx])
    rw [h a b c d ha hb hc hd, blockMap4_map_eq h rest hrest]

end Blocks

end Papers.arxiv_2410_17106

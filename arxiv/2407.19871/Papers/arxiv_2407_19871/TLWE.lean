module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon Soo Yoo, Mi Yeon Hong, Ji Won Heo,
   Kang Hoon Lee, Ji Won Yoon, "Fast Private Location-based Information Retrieval Over the
   Torus", arXiv:2407.19871, https://arxiv.org/abs/2407.19871. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# TLWE Ciphertexts and TFHE Homomorphic Gates over the Real Torus

Formalizes Section 2 (`main.tex:202-228`) and Algorithm 1 (`alg:preprocess`, `main.tex:248-265`)
of Joon Soo Yoo, Mi Yeon Hong, Ji Won Heo, Kang Hoon Lee, and Ji Won Yoon,
*Fast Private Location-based Information Retrieval Over the Torus* (`arXiv:2407.19871`).

## Main definitions

* `TLWESample`: TLWE ciphertext `(a, b) ∈ 𝕋ⁿ × 𝕋` over Mathlib's real torus
  `UnitAddCircle = ℝ / ℤ`.
* `encodeBit`, `phase`, `liftPhase`, `decrypt`: binary torus encoding `f(m) = m/4 - 1/8`,
  additive phase homomorphism `φ_K(a, b) = b - a · K`, canonical lift to `[-1/2, 1/2)`,
  and sign-based decryption (equivalent to nearest-point rounding to `{-1/8, 1/8}`).
* `Encrypts`, `ZeroEncryption`, `preprocessSample`, `preprocessTable`: noisy TLWE encryption
  predicates and Algorithm 1 (`Preprocess`).
* `homNot`, `homAndRaw`, `homXorRaw`, `homXnorRaw`, `homMuxCombine`, `GateBootstrap`,
  `homAnd`, `homXor`, `homXnor`, `homMux`: TFHE homomorphic gates and gate bootstrapping.

## Main results

* `decrypt_eq_of_encrypts`: decryption recovers `m` whenever `|e| < 1/8` (and in particular
  for `|e| < 1/16`, `main.tex:216`).
* `preprocessTable_encrypts`, `preprocessTable_decrypt`: correctness of Algorithm 1
  (`alg:preprocess`, `main.tex:248-265`).
* `phase_homAndRaw`, `decrypt_homAndRaw`, `homAndRaw_boundary_zero`: exact phase formula,
  sign correctness under `|e₁|, |e₂| < 1/16`, and sharpness at `e₁ = e₂ = 1/16`
  (`main.tex:217-225`).
* `homAnd_encrypts`, `homXor_encrypts`, `homXnor_encrypts`, `homMux_encrypts`: all TFHE
  homomorphic gates preserve the `< 1/16` noise invariant under gate bootstrapping.
-/

public section

namespace Papers.arxiv_2407_19871

/-- A TLWE ciphertext `(a, b) ∈ 𝕋ⁿ × 𝕋` over the real torus `𝕋 = ℝ / ℤ` (`main.tex:215`). -/
@[ext]
structure TLWESample (n : ℕ) where
  /-- The random masking vector `a ∈ 𝕋ⁿ`. -/
  mask : Fin n → UnitAddCircle
  /-- The masked body `b ∈ 𝕋`. -/
  body : UnitAddCircle

namespace TLWESample

variable {n : ℕ}

instance : Zero (TLWESample n) := ⟨⟨0, 0⟩⟩

instance : Add (TLWESample n) := ⟨fun c₁ c₂ ↦ ⟨c₁.mask + c₂.mask, c₁.body + c₂.body⟩⟩

instance : Neg (TLWESample n) := ⟨fun c ↦ ⟨-c.mask, -c.body⟩⟩

instance : Sub (TLWESample n) := ⟨fun c₁ c₂ ↦ ⟨c₁.mask - c₂.mask, c₁.body - c₂.body⟩⟩

instance : SMul ℕ (TLWESample n) := ⟨fun k c ↦ ⟨k • c.mask, k • c.body⟩⟩

instance : SMul ℤ (TLWESample n) := ⟨fun k c ↦ ⟨k • c.mask, k • c.body⟩⟩

@[simp]
theorem zero_mask : (0 : TLWESample n).mask = 0 := rfl

@[simp]
theorem zero_body : (0 : TLWESample n).body = 0 := rfl

@[simp]
theorem add_mask (c₁ c₂ : TLWESample n) : (c₁ + c₂).mask = c₁.mask + c₂.mask := rfl

@[simp]
theorem add_body (c₁ c₂ : TLWESample n) : (c₁ + c₂).body = c₁.body + c₂.body := rfl

@[simp]
theorem neg_mask (c : TLWESample n) : (-c).mask = -c.mask := rfl

@[simp]
theorem neg_body (c : TLWESample n) : (-c).body = -c.body := rfl

@[simp]
theorem sub_mask (c₁ c₂ : TLWESample n) : (c₁ - c₂).mask = c₁.mask - c₂.mask := rfl

@[simp]
theorem sub_body (c₁ c₂ : TLWESample n) : (c₁ - c₂).body = c₁.body - c₂.body := rfl

@[simp]
theorem nsmul_mask (k : ℕ) (c : TLWESample n) : (k • c).mask = k • c.mask := rfl

@[simp]
theorem nsmul_body (k : ℕ) (c : TLWESample n) : (k • c).body = k • c.body := rfl

@[simp]
theorem zsmul_mask (k : ℤ) (c : TLWESample n) : (k • c).mask = k • c.mask := rfl

@[simp]
theorem zsmul_body (k : ℤ) (c : TLWESample n) : (k • c).body = k • c.body := rfl

instance : AddCommGroup (TLWESample n) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ k a := by ext <;> simp [add_nsmul, add_comm]
  zsmul := (· • ·)
  zsmul_zero' a := by ext <;> simp
  zsmul_succ' k a := by ext <;> simp [add_zsmul, add_comm]
  zsmul_neg' k a := by
    ext x
    · exact SubNegMonoid.zsmul_neg' k (a.mask x)
    · exact SubNegMonoid.zsmul_neg' k a.body

end TLWESample

/-- Binary message encoding `f : 𝔹 → 𝕋`, `m ↦ m / 4 - 1 / 8` (`main.tex:215`). -/
noncomputable def encodeBit (m : Bool) : UnitAddCircle :=
  if m then ((1 / 8 : ℝ) : UnitAddCircle) else ((-1 / 8 : ℝ) : UnitAddCircle)

@[simp]
theorem encodeBit_false : encodeBit false = ((-1 / 8 : ℝ) : UnitAddCircle) := by
  rfl

@[simp]
theorem encodeBit_true : encodeBit true = ((1 / 8 : ℝ) : UnitAddCircle) := by
  rfl

/-- `encodeBit` coincides with the paper's formula `m ↦ m / 4 - 1 / 8` (`main.tex:215`). -/
theorem encodeBit_eq_formula (m : Bool) :
    encodeBit m = (((m.toNat : ℝ) / 4 - 1 / 8 : ℝ) : UnitAddCircle) := by
  cases m <;> norm_num [encodeBit]

/-- Negating the torus encoding corresponds to Boolean negation. -/
@[simp]
theorem neg_encodeBit (m : Bool) : -encodeBit m = encodeBit (!m) := by
  cases m
  · simp only [encodeBit_false, Bool.not_false, encodeBit_true]
    rw [← QuotientAddGroup.mk_neg]
    norm_num
  · simp only [encodeBit_true, Bool.not_true, encodeBit_false]
    rw [← QuotientAddGroup.mk_neg]
    norm_num

/-- Inner product `a · K = ∑ i, Kᵢ · aᵢ` between a torus vector and a binary secret key
(`main.tex:215-216`). -/
def innerProd {n : ℕ} (a : Fin n → UnitAddCircle) (K : Cslib.BitString n) : UnitAddCircle :=
  ∑ i : Fin n, if K i then a i else 0

@[simp]
theorem innerProd_zero {n : ℕ} (K : Cslib.BitString n) :
    innerProd (0 : Fin n → UnitAddCircle) K = 0 := by
  simp [innerProd]

@[simp]
theorem innerProd_add {n : ℕ} (a b : Fin n → UnitAddCircle) (K : Cslib.BitString n) :
    innerProd (a + b) K = innerProd a K + innerProd b K := by
  simp only [innerProd, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

@[simp]
theorem innerProd_neg {n : ℕ} (a : Fin n → UnitAddCircle) (K : Cslib.BitString n) :
    innerProd (-a) K = -innerProd a K := by
  simp only [innerProd, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- The TLWE phase function `φ_K(a, b) = b - a · K` as an additive homomorphism (`main.tex:216`). -/
def phase {n : ℕ} (K : Cslib.BitString n) : TLWESample n →+ UnitAddCircle where
  toFun ct := ct.body - innerProd ct.mask K
  map_zero' := by simp
  map_add' c₁ c₂ := by
    simp only [TLWESample.add_body, TLWESample.add_mask, innerProd_add]
    abel

@[simp]
theorem phase_mk {n : ℕ} (K : Cslib.BitString n) (a : Fin n → UnitAddCircle)
    (b : UnitAddCircle) :
    phase K ⟨a, b⟩ = b - innerProd a K := by
  rfl

/-- Canonical signed lift of a torus element `x ∈ 𝕋 = ℝ / ℤ` into `[-1/2, 1/2)`. -/
noncomputable def liftPhase (x : UnitAddCircle) : ℝ :=
  (QuotientAddGroup.equivIcoMod (zero_lt_one : (0 : ℝ) < 1) (-1 / 2 : ℝ) x : ℝ)

/-- Every lifted phase lies in `[-1/2, 1/2)`. -/
theorem liftPhase_mem_Ico (x : UnitAddCircle) :
    liftPhase x ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2) := by
  have h : liftPhase x ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    (QuotientAddGroup.equivIcoMod (zero_lt_one : (0 : ℝ) < 1) (-1 / 2 : ℝ) x).property
  exact ⟨h.1, by linarith [h.2]⟩

/-- Lifting a real representative already in `[-1/2, 1/2)` returns it unchanged. -/
theorem liftPhase_coe_of_mem {r : ℝ} (hlo : -1 / 2 ≤ r) (hhi : r < 1 / 2) :
    liftPhase (r : UnitAddCircle) = r := by
  have hr : r ∈ Set.Ico (-1 / 2 : ℝ) ((-1 / 2 : ℝ) + 1) := ⟨hlo, by linarith⟩
  have h : QuotientAddGroup.equivIcoMod (zero_lt_one : (0 : ℝ) < 1) (-1 / 2 : ℝ)
      (r : UnitAddCircle) = ⟨r, hr⟩ := by
    rw [← Equiv.eq_symm_apply, QuotientAddGroup.equivIcoMod_symm_apply]
  exact congrArg Subtype.val h

/-- Quotienting `liftPhase x` back to `𝕋` recovers `x`. -/
@[simp]
theorem coe_liftPhase (x : UnitAddCircle) : (liftPhase x : UnitAddCircle) = x := by
  exact (QuotientAddGroup.equivIcoMod (zero_lt_one : (0 : ℝ) < 1) (-1 / 2 : ℝ)).left_inv x

/-- Shifting a real representative by an integer does not change its image in `𝕋 = ℝ / ℤ`. -/
theorem coe_add_int_unitAddCircle (r : ℝ) (k : ℤ) :
    ((r + (k : ℝ) : ℝ) : UnitAddCircle) = (r : UnitAddCircle) := by
  have hk : ((k : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨k, by simp⟩
  rw [QuotientAddGroup.mk_add, hk, add_zero]

/-- Rounding a nonzero signed phase `r ∈ (-1/2, 1/2)` to the nearest plaintext in `{-1/8, 1/8}`
agrees with testing `0 < r` (`main.tex:216,225`). -/
theorem nearest_plaintext_iff {r : ℝ} :
    |r - 1 / 8| < |r - (-1 / 8)| ↔ 0 < r := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    have h1 : |r - 1 / 8| = 1 / 8 - r := by
      rw [abs_of_nonpos] <;> linarith
    have h2 : |r - (-1 / 8)| ≤ 1 / 8 - r := by
      rw [abs_le]
      constructor <;> linarith
    linarith
  · intro hpos
    have h2 : |r - (-1 / 8)| = r + 1 / 8 := by
      rw [abs_of_nonneg] <;> linarith
    have h1 : |r - 1 / 8| < r + 1 / 8 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith

/-- TLWE decryption (`Decrypt`, `main.tex:216`): evaluates the phase `φ_K(ct)` and outputs `true`
iff its signed lift in `[-1/2, 1/2)` is strictly positive (nearest to `+1/8`). -/
noncomputable def decrypt {n : ℕ} (K : Cslib.BitString n) (ct : TLWESample n) : Bool := by
  classical
  exact if 0 < liftPhase (phase K ct) then true else false

/-- Characterization of `decrypt K ct = true`. -/
theorem decrypt_eq_true_iff {n : ℕ} (K : Cslib.BitString n) (ct : TLWESample n) :
    decrypt K ct = true ↔ 0 < liftPhase (phase K ct) := by
  classical
  simp [decrypt]

/-- Characterization of `decrypt K ct = false`. -/
theorem decrypt_eq_false_iff {n : ℕ} (K : Cslib.BitString n) (ct : TLWESample n) :
    decrypt K ct = false ↔ liftPhase (phase K ct) ≤ 0 := by
  classical
  simp [decrypt]

/-- Deterministic TLWE encryption given masking vector `a` and real noise `e` (`main.tex:215`). -/
noncomputable def encryptWithNoise {n : ℕ} (K : Cslib.BitString n) (m : Bool)
    (a : Fin n → UnitAddCircle) (e : ℝ) : TLWESample n :=
  ⟨a, innerProd a K + encodeBit m + (e : UnitAddCircle)⟩

/-- Phase of a fresh TLWE sample is `f(m) + e` (`main.tex:216`). -/
@[simp]
theorem phase_encryptWithNoise {n : ℕ} (K : Cslib.BitString n) (m : Bool)
    (a : Fin n → UnitAddCircle) (e : ℝ) :
    phase K (encryptWithNoise K m a e) = encodeBit m + (e : UnitAddCircle) := by
  simp only [encryptWithNoise, phase_mk]
  abel

/-- Trivial noiseless plaintext sample `(0, f(m))` (`main.tex:245,250`). -/
noncomputable def trivialPlaintext {n : ℕ} (m : Bool) : TLWESample n :=
  ⟨0, encodeBit m⟩

@[simp]
theorem phase_trivialPlaintext {n : ℕ} (K : Cslib.BitString n) (m : Bool) :
    phase K (trivialPlaintext m) = encodeBit m := by
  simp [trivialPlaintext]

/-- A TLWE sample `ct` encrypts bit `m` under secret key `K` with strict noise bound `B`
(`main.tex:215-216`). -/
def Encrypts {n : ℕ} (K : Cslib.BitString n) (m : Bool) (B : ℝ) (ct : TLWESample n) : Prop :=
  ∃ e : ℝ, |e| < B ∧ phase K ct = encodeBit m + (e : UnitAddCircle)

/-- A fresh zero-phase TLWE sample `(a, b)` with `b = a · K + e` and `|e| < B`
(Algorithm 1 input, `main.tex:250`). -/
def ZeroEncryption {n : ℕ} (K : Cslib.BitString n) (B : ℝ) (ct : TLWESample n) : Prop :=
  ∃ e : ℝ, |e| < B ∧ phase K ct = (e : UnitAddCircle)

/-- Monotonicity of `Encrypts` in the noise bound. -/
theorem Encrypts.mono {n : ℕ} {K : Cslib.BitString n} {m : Bool} {B₁ B₂ : ℝ} {ct : TLWESample n}
    (hB : B₁ ≤ B₂) (h : Encrypts K m B₁ ct) : Encrypts K m B₂ ct := by
  rcases h with ⟨e, he, hph⟩
  exact ⟨e, lt_of_lt_of_le he hB, hph⟩

/-- `encryptWithNoise` satisfies `Encrypts` whenever `|e| < B`. -/
theorem encryptWithNoise_encrypts {n : ℕ} (K : Cslib.BitString n) (m : Bool)
    (a : Fin n → UnitAddCircle) {e B : ℝ} (he : |e| < B) :
    Encrypts K m B (encryptWithNoise K m a e) :=
  ⟨e, he, phase_encryptWithNoise K m a e⟩

/-- `trivialPlaintext m` satisfies `Encrypts K m B` for any `0 < B`. -/
theorem trivialPlaintext_encrypts {n : ℕ} (K : Cslib.BitString n) (m : Bool)
    {B : ℝ} (hB : 0 < B) :
    Encrypts K m B (trivialPlaintext m) := by
  refine ⟨0, by simpa using hB, ?_⟩
  simp [trivialPlaintext]

/-- Construct a `ZeroEncryption` sample `(a, a · K + e)` for any `|e| < B` (`main.tex:250`). -/
theorem zeroEncryption_mk {n : ℕ} (K : Cslib.BitString n) (a : Fin n → UnitAddCircle)
    {e B : ℝ} (he : |e| < B) :
    ZeroEncryption K B ⟨a, innerProd a K + (e : UnitAddCircle)⟩ := by
  refine ⟨e, he, ?_⟩
  simp only [phase_mk]
  abel

/-- Exact lifted phase of a ciphertext satisfying `Encrypts K m B` for `B ≤ 1/8`. -/
theorem liftPhase_of_encrypts {n : ℕ} {K : Cslib.BitString n} {m : Bool} {B : ℝ}
    {ct : TLWESample n} (hB : B ≤ 1 / 8) (h : Encrypts K m B ct) :
    ∃ e : ℝ, |e| < B ∧
      liftPhase (phase K ct) = (if m then 1 / 8 else -1 / 8) + e := by
  rcases h with ⟨e, he, hph⟩
  have hlt : |e| < 1 / 8 := lt_of_lt_of_le he hB
  rw [abs_lt] at hlt
  refine ⟨e, he, ?_⟩
  cases m
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hph, encodeBit_false, ← QuotientAddGroup.mk_add]
    exact liftPhase_coe_of_mem (by linarith) (by linarith)
  · simp only [↓reduceIte]
    rw [hph, encodeBit_true, ← QuotientAddGroup.mk_add]
    exact liftPhase_coe_of_mem (by linarith) (by linarith)

/-- Decryption correctness (`main.tex:216`): any ciphertext encrypting `m` with error
`|e| < B ≤ 1/8` decrypts to `m`. -/
theorem decrypt_eq_of_encrypts {n : ℕ} {K : Cslib.BitString n} {m : Bool} {B : ℝ}
    {ct : TLWESample n} (hB : B ≤ 1 / 8) (h : Encrypts K m B ct) :
    decrypt K ct = m := by
  rcases liftPhase_of_encrypts hB h with ⟨e, he, hlift⟩
  have hlt : |e| < 1 / 8 := lt_of_lt_of_le he hB
  rw [abs_lt] at hlt
  cases m
  · rw [decrypt_eq_false_iff, hlift]
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  · rw [decrypt_eq_true_iff, hlift]
    simp only [↓reduceIte]
    linarith

/-- Specialization of decryption correctness to the paper's standing noise threshold `|e| < 1/16`
(`main.tex:216`). -/
theorem decrypt_eq_of_encrypts_sixteenth {n : ℕ} {K : Cslib.BitString n} {m : Bool}
    {ct : TLWESample n} (h : Encrypts K m (1 / 16) ct) :
    decrypt K ct = m :=
  decrypt_eq_of_encrypts (by norm_num) h

/-- Decryption recovers `m` from `encryptWithNoise K m a e` whenever `|e| < 1/8`. -/
theorem decrypt_encryptWithNoise {n : ℕ} (K : Cslib.BitString n) (m : Bool)
    (a : Fin n → UnitAddCircle) {e : ℝ} (he : |e| < 1 / 8) :
    decrypt K (encryptWithNoise K m a e) = m :=
  decrypt_eq_of_encrypts le_rfl (encryptWithNoise_encrypts K m a he)

/-- Uniqueness of the encrypted bit under noise bound `B ≤ 1/8`. -/
theorem Encrypts.unique_bit {n : ℕ} {K : Cslib.BitString n} {m₁ m₂ : Bool} {B : ℝ}
    {ct : TLWESample n} (hB : B ≤ 1 / 8) (h₁ : Encrypts K m₁ B ct) (h₂ : Encrypts K m₂ B ct) :
    m₁ = m₂ := by
  rw [← decrypt_eq_of_encrypts hB h₁, decrypt_eq_of_encrypts hB h₂]

/-! ### Algorithm 1: `Preprocess` (`alg:preprocess`, `main.tex:248-265`) -/

/-- Single-bit preprocessing step `Sᵢ[j] ← (0, f(Sᵢ[j])) + ctᵢ,ⱼ` (`alg:preprocess`,
`main.tex:257`). -/
noncomputable def preprocessSample {n : ℕ} (bit : Bool) (ct : TLWESample n) : TLWESample n :=
  trivialPlaintext bit + ct

/-- Algorithm 1 (`Preprocess`, `alg:preprocess`, `main.tex:248-265`): encrypts an `N × m` binary
service table `S` using `N × m` fresh zero-phase TLWE samples `ct_{i,j}`. -/
noncomputable def preprocessTable {N m n : ℕ} (S : Fin N → Cslib.BitString m)
    (cts : Fin N → Fin m → TLWESample n) : Fin N → Fin m → TLWESample n :=
  fun i j ↦ preprocessSample (S i j) (cts i j)

/-- Single-bit correctness of Algorithm 1: adding a trivial noiseless plaintext `(0, f(bit))` to
a zero-phase TLWE sample (`b = a · K + e`, `main.tex:250`) yields a TLWE encryption of `bit`
with the same noise bound `B`. -/
theorem preprocessSample_encrypts {n : ℕ} {K : Cslib.BitString n} {B : ℝ}
    (bit : Bool) {ct : TLWESample n} (hct : ZeroEncryption K B ct) :
    Encrypts K bit B (preprocessSample bit ct) := by
  rcases hct with ⟨e, he, hph⟩
  refine ⟨e, he, ?_⟩
  simp [preprocessSample, hph]

/-- Full table correctness of Algorithm 1 (`alg:preprocess`, `main.tex:248-265`). -/
theorem preprocessTable_encrypts {N m n : ℕ} {K : Cslib.BitString n} {B : ℝ}
    (S : Fin N → Cslib.BitString m) (cts : Fin N → Fin m → TLWESample n)
    (hcts : ∀ i j, ZeroEncryption K B (cts i j)) :
    ∀ i j, Encrypts K (S i j) B (preprocessTable S cts i j) :=
  fun i j ↦ preprocessSample_encrypts (S i j) (hcts i j)

/-- Decrypting the output of Algorithm 1 recovers every plaintext service bit `S i j`
under `|e| < 1/16` (or `|e| < 1/8`). -/
theorem preprocessTable_decrypt {N m n : ℕ} {K : Cslib.BitString n} {B : ℝ}
    (hB : B ≤ 1 / 8) (S : Fin N → Cslib.BitString m) (cts : Fin N → Fin m → TLWESample n)
    (hcts : ∀ i j, ZeroEncryption K B (cts i j)) :
    ∀ i j, decrypt K (preprocessTable S cts i j) = S i j :=
  fun i j ↦ decrypt_eq_of_encrypts hB (preprocessTable_encrypts S cts hcts i j)

/-- Confirms why Algorithm 1 line 250 specifies a torus-zero phase (`b = a · K + e`, `μ = 0`)
rather than a binary-encoded `Encrypt(0)` sample (`μ = -1/8`): adding `(0, 1/8)` to a noiseless
binary `Encrypt(0)` produces phase `0` (not `1/8`), which fails to decrypt to `true`. -/
theorem preprocess_binary_zero_phase_zero {n : ℕ} (K : Cslib.BitString n)
    (a : Fin n → UnitAddCircle) :
    phase K (preprocessSample true (encryptWithNoise K false a 0)) = 0 ∧
      decrypt K (preprocessSample true (encryptWithNoise K false a 0)) = false := by
  have hph : phase K (preprocessSample true (encryptWithNoise K false a 0)) = 0 := by
    simp only [preprocessSample, map_add, phase_trivialPlaintext, encodeBit_true,
      phase_encryptWithNoise, encodeBit_false, QuotientAddGroup.mk_zero, add_zero]
    rw [← QuotientAddGroup.mk_add]
    norm_num
  refine ⟨hph, ?_⟩
  rw [decrypt_eq_false_iff, hph]
  have h0 : liftPhase (0 : UnitAddCircle) = 0 := by
    simpa using liftPhase_coe_of_mem (r := 0) (by norm_num) (by norm_num)
  linarith

/-! ### Homomorphic Gate Phase Analysis (`main.tex:217-225`) -/

/-- Homomorphic NOT gate: negation in `TLWESample n` (zero bootstrapping). -/
def homNot {n : ℕ} (ct : TLWESample n) : TLWESample n := -ct

/-- `homNot` flips the encrypted bit while preserving the exact noise bound `B`. -/
theorem homNot_encrypts {n : ℕ} {K : Cslib.BitString n} {m : Bool} {B : ℝ} {ct : TLWESample n}
    (h : Encrypts K m B ct) : Encrypts K (!m) B (homNot ct) := by
  rcases h with ⟨e, he, hph⟩
  refine ⟨-e, by simpa using he, ?_⟩
  simp only [homNot, map_neg, hph, neg_add, neg_encodeBit]
  rw [← QuotientAddGroup.mk_neg]

/-- Pre-bootstrapping linear combination for `HomAND`: `(0, -1/8) + ct₁ + ct₂` (`main.tex:219`). -/
noncomputable def homAndRaw {n : ℕ} (ct₁ ct₂ : TLWESample n) : TLWESample n :=
  ⟨0, ((-1 / 8 : ℝ) : UnitAddCircle)⟩ + ct₁ + ct₂

/-- Exact phase equation for `HomAND` (`main.tex:223`):
`φ_K((0, -1/8) + ct₁ + ct₂) = -1/8 + φ_K(ct₁) + φ_K(ct₂)`. -/
theorem phase_homAndRaw {n : ℕ} (K : Cslib.BitString n) (ct₁ ct₂ : TLWESample n) :
    phase K (homAndRaw ct₁ ct₂) =
      ((-1 / 8 : ℝ) : UnitAddCircle) + phase K ct₁ + phase K ct₂ := by
  simp [homAndRaw]

/-- Pre-bootstrapping sign and non-degeneracy theorem for `HomAND` (`main.tex:221-225`):
whenever both inputs have error `< 1/16`, the lifted phase lies strictly in `(-1/2, 0) ∪ (0, 1/2)`
and is positive iff `m₁ && m₂ = true`. -/
theorem liftPhase_homAndRaw_spec {n : ℕ} {K : Cslib.BitString n} {m₁ m₂ : Bool}
    {ct₁ ct₂ : TLWESample n}
    (h₁ : Encrypts K m₁ (1 / 16) ct₁) (h₂ : Encrypts K m₂ (1 / 16) ct₂) :
    liftPhase (phase K (homAndRaw ct₁ ct₂)) ≠ 0 ∧
      liftPhase (phase K (homAndRaw ct₁ ct₂)) ≠ -1 / 2 ∧
      decrypt K (homAndRaw ct₁ ct₂) = (m₁ && m₂) := by
  rcases h₁ with ⟨e₁, he₁, hph₁⟩
  rcases h₂ with ⟨e₂, he₂, hph₂⟩
  rw [abs_lt] at he₁ he₂
  cases m₁ <;> cases m₂
  · have hph : phase K (homAndRaw ct₁ ct₂) = ((-3 / 8 + e₁ + e₂ : ℝ) : UnitAddCircle) := by
      rw [phase_homAndRaw, hph₁, hph₂, encodeBit_false]
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
        ← QuotientAddGroup.mk_add]
      congr 1; ring
    have hlift : liftPhase (phase K (homAndRaw ct₁ ct₂)) = -3 / 8 + e₁ + e₂ := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.false_and, decrypt_eq_false_iff]; linarith
  · have hph : phase K (homAndRaw ct₁ ct₂) = ((-1 / 8 + e₁ + e₂ : ℝ) : UnitAddCircle) := by
      rw [phase_homAndRaw, hph₁, hph₂, encodeBit_false, encodeBit_true]
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
        ← QuotientAddGroup.mk_add]
      congr 1; ring
    have hlift : liftPhase (phase K (homAndRaw ct₁ ct₂)) = -1 / 8 + e₁ + e₂ := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.false_and, decrypt_eq_false_iff]; linarith
  · have hph : phase K (homAndRaw ct₁ ct₂) = ((-1 / 8 + e₁ + e₂ : ℝ) : UnitAddCircle) := by
      rw [phase_homAndRaw, hph₁, hph₂, encodeBit_true, encodeBit_false]
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
        ← QuotientAddGroup.mk_add]
      congr 1; ring
    have hlift : liftPhase (phase K (homAndRaw ct₁ ct₂)) = -1 / 8 + e₁ + e₂ := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.true_and, decrypt_eq_false_iff]; linarith
  · have hph : phase K (homAndRaw ct₁ ct₂) = ((1 / 8 + e₁ + e₂ : ℝ) : UnitAddCircle) := by
      rw [phase_homAndRaw, hph₁, hph₂, encodeBit_true]
      rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
        ← QuotientAddGroup.mk_add]
      congr 1; ring
    have hlift : liftPhase (phase K (homAndRaw ct₁ ct₂)) = 1 / 8 + e₁ + e₂ := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.true_and, decrypt_eq_true_iff]; linarith

/-- Direct sign-decryption corollary for `homAndRaw` (`main.tex:221-225`). -/
theorem decrypt_homAndRaw {n : ℕ} {K : Cslib.BitString n} {m₁ m₂ : Bool}
    {ct₁ ct₂ : TLWESample n}
    (h₁ : Encrypts K m₁ (1 / 16) ct₁) (h₂ : Encrypts K m₂ (1 / 16) ct₂) :
    decrypt K (homAndRaw ct₁ ct₂) = (m₁ && m₂) :=
  (liftPhase_homAndRaw_spec h₁ h₂).2.2

/-- Sharpness of the `|e| < 1/16` threshold for `HomAND` (`main.tex:216,221`):
at boundary noise `e₁ = e₂ = 1/16` with `(m₁, m₂) = (false, true)`, the pre-bootstrapping phase
hits `0` exactly (and thus fails strict negativity). -/
theorem homAndRaw_boundary_zero {n : ℕ} (K : Cslib.BitString n)
    (a₁ a₂ : Fin n → UnitAddCircle) :
    phase K (homAndRaw (encryptWithNoise K false a₁ (1 / 16))
      (encryptWithNoise K true a₂ (1 / 16))) = 0 := by
  rw [phase_homAndRaw, phase_encryptWithNoise, phase_encryptWithNoise,
    encodeBit_false, encodeBit_true]
  rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add,
    ← QuotientAddGroup.mk_add]
  have h : (-1 / 8 : ℝ) + (-1 / 8 + 1 / 16) + (1 / 8 + 1 / 16) = 0 := by norm_num
  rw [h, QuotientAddGroup.mk_zero]

/-- Pre-bootstrapping linear combination for TFHE `HomXOR`: `(0, 1/4) + 2 • (ct₁ + ct₂)`
(Chillotti et al. 2020 [5], used in Algorithm 5 `alg:homxor`). -/
noncomputable def homXorRaw {n : ℕ} (ct₁ ct₂ : TLWESample n) : TLWESample n :=
  ⟨0, ((1 / 4 : ℝ) : UnitAddCircle)⟩ + 2 • (ct₁ + ct₂)

/-- Pre-bootstrapping sign and non-degeneracy theorem for `HomXOR` under `|e₁|, |e₂| < 1/16`. -/
theorem liftPhase_homXorRaw_spec {n : ℕ} {K : Cslib.BitString n} {m₁ m₂ : Bool}
    {ct₁ ct₂ : TLWESample n}
    (h₁ : Encrypts K m₁ (1 / 16) ct₁) (h₂ : Encrypts K m₂ (1 / 16) ct₂) :
    liftPhase (phase K (homXorRaw ct₁ ct₂)) ≠ 0 ∧
      liftPhase (phase K (homXorRaw ct₁ ct₂)) ≠ -1 / 2 ∧
      decrypt K (homXorRaw ct₁ ct₂) = xor m₁ m₂ := by
  rcases h₁ with ⟨e₁, he₁, hph₁⟩
  rcases h₂ with ⟨e₂, he₂, hph₂⟩
  rw [abs_lt] at he₁ he₂
  have hphase : phase K (homXorRaw ct₁ ct₂) =
      ((1 / 4 : ℝ) : UnitAddCircle) +
        ((encodeBit m₁ + (e₁ : UnitAddCircle)) + (encodeBit m₂ + (e₂ : UnitAddCircle))) +
        ((encodeBit m₁ + (e₁ : UnitAddCircle)) + (encodeBit m₂ + (e₂ : UnitAddCircle))) := by
    simp only [homXorRaw, map_add, phase_mk, innerProd_zero, sub_zero,
      hph₁, hph₂, two_nsmul]
    abel
  cases m₁ <;> cases m₂
  · have hph : phase K (homXorRaw ct₁ ct₂) = ((-1 / 4 + 2 * (e₁ + e₂) : ℝ) : UnitAddCircle) := by
      rw [hphase, encodeBit_false]
      repeat rw [← QuotientAddGroup.mk_add]
      congr 1; ring
    have hlift : liftPhase (phase K (homXorRaw ct₁ ct₂)) = -1 / 4 + 2 * (e₁ + e₂) := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.xor_false, decrypt_eq_false_iff]; linarith
  · have hph : phase K (homXorRaw ct₁ ct₂) = ((1 / 4 + 2 * (e₁ + e₂) : ℝ) : UnitAddCircle) := by
      rw [hphase, encodeBit_false, encodeBit_true]
      repeat rw [← QuotientAddGroup.mk_add]
      congr 1; ring
    have hlift : liftPhase (phase K (homXorRaw ct₁ ct₂)) = 1 / 4 + 2 * (e₁ + e₂) := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.false_xor, decrypt_eq_true_iff]; linarith
  · have hph : phase K (homXorRaw ct₁ ct₂) = ((1 / 4 + 2 * (e₁ + e₂) : ℝ) : UnitAddCircle) := by
      rw [hphase, encodeBit_true, encodeBit_false]
      repeat rw [← QuotientAddGroup.mk_add]
      congr 1; ring
    have hlift : liftPhase (phase K (homXorRaw ct₁ ct₂)) = 1 / 4 + 2 * (e₁ + e₂) := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.xor_false, decrypt_eq_true_iff]; linarith
  · have hph : phase K (homXorRaw ct₁ ct₂) = ((-1 / 4 + 2 * (e₁ + e₂) : ℝ) : UnitAddCircle) := by
      rw [hphase, encodeBit_true]
      repeat rw [← QuotientAddGroup.mk_add]
      have hshift :
          (1 / 4 : ℝ) + ((1 / 8 + e₁) + (1 / 8 + e₂)) + ((1 / 8 + e₁) + (1 / 8 + e₂)) =
            (-1 / 4 + 2 * (e₁ + e₂)) + ((1 : ℤ) : ℝ) := by norm_num; ring
      rw [hshift, coe_add_int_unitAddCircle]
    have hlift : liftPhase (phase K (homXorRaw ct₁ ct₂)) = -1 / 4 + 2 * (e₁ + e₂) := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.xor_self, decrypt_eq_false_iff]; linarith

/-- Pre-bootstrapping linear combination for TFHE `HomXNOR`: `(0, -1/4) + 2 • (ct₁ + ct₂)`
(Chillotti et al. 2020 [5], used in Algorithm 2 `alg:homcomps`). -/
noncomputable def homXnorRaw {n : ℕ} (ct₁ ct₂ : TLWESample n) : TLWESample n :=
  ⟨0, ((-1 / 4 : ℝ) : UnitAddCircle)⟩ + 2 • (ct₁ + ct₂)

/-- Pre-bootstrapping sign and non-degeneracy theorem for `HomXNOR` under `|e₁|, |e₂| < 1/16`. -/
theorem liftPhase_homXnorRaw_spec {n : ℕ} {K : Cslib.BitString n} {m₁ m₂ : Bool}
    {ct₁ ct₂ : TLWESample n}
    (h₁ : Encrypts K m₁ (1 / 16) ct₁) (h₂ : Encrypts K m₂ (1 / 16) ct₂) :
    liftPhase (phase K (homXnorRaw ct₁ ct₂)) ≠ 0 ∧
      liftPhase (phase K (homXnorRaw ct₁ ct₂)) ≠ -1 / 2 ∧
      decrypt K (homXnorRaw ct₁ ct₂) = !(xor m₁ m₂) := by
  rcases h₁ with ⟨e₁, he₁, hph₁⟩
  rcases h₂ with ⟨e₂, he₂, hph₂⟩
  rw [abs_lt] at he₁ he₂
  have hphase : phase K (homXnorRaw ct₁ ct₂) =
      ((-1 / 4 : ℝ) : UnitAddCircle) +
        ((encodeBit m₁ + (e₁ : UnitAddCircle)) + (encodeBit m₂ + (e₂ : UnitAddCircle))) +
        ((encodeBit m₁ + (e₁ : UnitAddCircle)) + (encodeBit m₂ + (e₂ : UnitAddCircle))) := by
    simp only [homXnorRaw, map_add, phase_mk, innerProd_zero, sub_zero,
      hph₁, hph₂, two_nsmul]
    abel
  cases m₁ <;> cases m₂
  · have hph : phase K (homXnorRaw ct₁ ct₂) = ((1 / 4 + 2 * (e₁ + e₂) : ℝ) : UnitAddCircle) := by
      rw [hphase, encodeBit_false]
      repeat rw [← QuotientAddGroup.mk_add]
      have hshift :
          (-1 / 4 : ℝ) + ((-1 / 8 + e₁) + (-1 / 8 + e₂)) + ((-1 / 8 + e₁) + (-1 / 8 + e₂)) =
            (1 / 4 + 2 * (e₁ + e₂)) + ((-1 : ℤ) : ℝ) := by norm_num; ring
      rw [hshift, coe_add_int_unitAddCircle]
    have hlift : liftPhase (phase K (homXnorRaw ct₁ ct₂)) = 1 / 4 + 2 * (e₁ + e₂) := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.xor_false, Bool.not_false, decrypt_eq_true_iff]; linarith
  · have hph : phase K (homXnorRaw ct₁ ct₂) = ((-1 / 4 + 2 * (e₁ + e₂) : ℝ) : UnitAddCircle) := by
      rw [hphase, encodeBit_false, encodeBit_true]
      repeat rw [← QuotientAddGroup.mk_add]
      congr 1; ring
    have hlift : liftPhase (phase K (homXnorRaw ct₁ ct₂)) = -1 / 4 + 2 * (e₁ + e₂) := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.false_xor, Bool.not_true, decrypt_eq_false_iff]; linarith
  · have hph : phase K (homXnorRaw ct₁ ct₂) = ((-1 / 4 + 2 * (e₁ + e₂) : ℝ) : UnitAddCircle) := by
      rw [hphase, encodeBit_true, encodeBit_false]
      repeat rw [← QuotientAddGroup.mk_add]
      congr 1; ring
    have hlift : liftPhase (phase K (homXnorRaw ct₁ ct₂)) = -1 / 4 + 2 * (e₁ + e₂) := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.xor_false, Bool.not_true, decrypt_eq_false_iff]; linarith
  · have hph : phase K (homXnorRaw ct₁ ct₂) = ((1 / 4 + 2 * (e₁ + e₂) : ℝ) : UnitAddCircle) := by
      rw [hphase, encodeBit_true]
      repeat rw [← QuotientAddGroup.mk_add]
      congr 1; ring
    have hlift : liftPhase (phase K (homXnorRaw ct₁ ct₂)) = 1 / 4 + 2 * (e₁ + e₂) := by
      rw [hph]; exact liftPhase_coe_of_mem (by linarith) (by linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    rw [Bool.xor_self, Bool.not_false, decrypt_eq_true_iff]; linarith

/-- Noise-free linear combination step of TFHE `HomMUX`: `(0, 1/8) + ct₁ + ct₂`, combining
bootstrapped encryptions of `c ∧ d₁` and `¬c ∧ d₀` (Chillotti et al. 2020 [5], matching the
2-bootstrap cost of `HomMUX` in `main.tex:522`). -/
noncomputable def homMuxCombine {n : ℕ} (ct₁ ct₂ : TLWESample n) : TLWESample n :=
  ⟨0, ((1 / 8 : ℝ) : UnitAddCircle)⟩ + ct₁ + ct₂

/-- Combining two `< 1/32`-noise encryptions of `c ∧ d₁` and `¬c ∧ d₀` via `homMuxCombine` yields
a `< 1/16`-noise encryption of `if c then d₁ else d₀` with zero extra bootstrapping. -/
theorem homMuxCombine_encrypts {n : ℕ} {K : Cslib.BitString n} {c d₁ d₀ : Bool}
    {ct₁ ct₂ : TLWESample n}
    (h₁ : Encrypts K (c && d₁) (1 / 32) ct₁)
    (h₂ : Encrypts K ((!c) && d₀) (1 / 32) ct₂) :
    Encrypts K (if c then d₁ else d₀) (1 / 16) (homMuxCombine ct₁ ct₂) := by
  rcases h₁ with ⟨e₁, he₁, hph₁⟩
  rcases h₂ with ⟨e₂, he₂, hph₂⟩
  have he : |e₁ + e₂| < 1 / 16 := by
    calc
      |e₁ + e₂| ≤ |e₁| + |e₂| := abs_add_le e₁ e₂
      _ < 1 / 32 + 1 / 32 := add_lt_add he₁ he₂
      _ = 1 / 16 := by norm_num
  refine ⟨e₁ + e₂, he, ?_⟩
  have hphase : phase K (homMuxCombine ct₁ ct₂) =
      ((1 / 8 : ℝ) : UnitAddCircle) +
        (encodeBit (c && d₁) + (e₁ : UnitAddCircle)) +
        (encodeBit ((!c) && d₀) + (e₂ : UnitAddCircle)) := by
    simp [homMuxCombine, hph₁, hph₂]
  rw [hphase]
  cases c
  · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      encodeBit_false]
    have hcancel : ((1 / 8 : ℝ) : UnitAddCircle) + ((-1 / 8 : ℝ) : UnitAddCircle) = 0 := by
      rw [← QuotientAddGroup.mk_add]; norm_num
    calc
      ((1 / 8 : ℝ) : UnitAddCircle) + (((-1 / 8 : ℝ) : UnitAddCircle) + (e₁ : UnitAddCircle)) +
          (encodeBit d₀ + (e₂ : UnitAddCircle))
        = (((1 / 8 : ℝ) : UnitAddCircle) + ((-1 / 8 : ℝ) : UnitAddCircle)) +
            encodeBit d₀ + ((e₁ : UnitAddCircle) + (e₂ : UnitAddCircle)) := by abel
      _ = encodeBit d₀ + ((e₁ + e₂ : ℝ) : UnitAddCircle) := by
            rw [hcancel, zero_add, QuotientAddGroup.mk_add]
  · simp only [Bool.true_and, Bool.not_true, Bool.false_and, ↓reduceIte, encodeBit_false]
    have hcancel : ((1 / 8 : ℝ) : UnitAddCircle) + ((-1 / 8 : ℝ) : UnitAddCircle) = 0 := by
      rw [← QuotientAddGroup.mk_add]; norm_num
    calc
      ((1 / 8 : ℝ) : UnitAddCircle) + (encodeBit d₁ + (e₁ : UnitAddCircle)) +
          (((-1 / 8 : ℝ) : UnitAddCircle) + (e₂ : UnitAddCircle))
        = (((1 / 8 : ℝ) : UnitAddCircle) + ((-1 / 8 : ℝ) : UnitAddCircle)) +
            encodeBit d₁ + ((e₁ : UnitAddCircle) + (e₂ : UnitAddCircle)) := by abel
      _ = encodeBit d₁ + ((e₁ + e₂ : ℝ) : UnitAddCircle) := by
            rw [hcancel, zero_add, QuotientAddGroup.mk_add]

/-! ### TFHE Gate Bootstrapping and Bootstrapped Gates -/

/-- TFHE gate bootstrapping primitive (`Bootstrap`, `main.tex:219`, Chillotti et al. 2020 [5]):
refreshes any sign-extractable TLWE sample (`liftPhase ≠ 0, -1/2`) to a fresh encryption of its
decrypted sign bit with error `< 1/32` (so two outputs combine inside `< 1/16` in `HomMUX`). -/
structure GateBootstrap (n : ℕ) (K : Cslib.BitString n) where
  /-- The gate bootstrapping map on TLWE samples. -/
  eval : TLWESample n → TLWESample n
  /-- Noise-refreshing sign extraction specification. -/
  refresh : ∀ ct : TLWESample n,
    liftPhase (phase K ct) ≠ 0 →
    liftPhase (phase K ct) ≠ -1 / 2 →
    Encrypts K (decrypt K ct) (1 / 32) (eval ct)

/-- Non-degenerate concrete inhabitant of `GateBootstrap` with arbitrary masking vector `a` and
noise `e` satisfying `|e| < 1/32`. -/
noncomputable def canonicalBootstrap {n : ℕ} (K : Cslib.BitString n)
    (a : Fin n → UnitAddCircle) (e : ℝ) (he : |e| < 1 / 32) : GateBootstrap n K where
  eval ct := encryptWithNoise K (decrypt K ct) a e
  refresh ct _ _ := encryptWithNoise_encrypts K (decrypt K ct) a he

/-- Bootstrapped `HomAND` gate (`main.tex:219`). -/
noncomputable def homAnd {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    (ct₁ ct₂ : TLWESample n) : TLWESample n :=
  boot.eval (homAndRaw ct₁ ct₂)

/-- Bootstrapped `HomXOR` gate (`alg:homxor`, `main.tex:430`). -/
noncomputable def homXor {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    (ct₁ ct₂ : TLWESample n) : TLWESample n :=
  boot.eval (homXorRaw ct₁ ct₂)

/-- Bootstrapped `HomXNOR` gate (`alg:homcomps`, `main.tex:296`). -/
noncomputable def homXnor {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    (ct₁ ct₂ : TLWESample n) : TLWESample n :=
  boot.eval (homXnorRaw ct₁ ct₂)

/-- 2-bootstrap `HomMUX` gate (`alg:homcomps`, `main.tex:298,522`): selects `d₁` when `c` encrypts
`1` and `d₀` when `c` encrypts `0`. -/
noncomputable def homMux {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    (c d₁ d₀ : TLWESample n) : TLWESample n :=
  homMuxCombine (homAnd boot c d₁) (homAnd boot (homNot c) d₀)

/-- `homAnd` outputs a refreshed `< 1/32`-noise encryption of `m₁ && m₂`. -/
theorem homAnd_encrypts_32 {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    {m₁ m₂ : Bool} {ct₁ ct₂ : TLWESample n}
    (h₁ : Encrypts K m₁ (1 / 16) ct₁) (h₂ : Encrypts K m₂ (1 / 16) ct₂) :
    Encrypts K (m₁ && m₂) (1 / 32) (homAnd boot ct₁ ct₂) := by
  rcases liftPhase_homAndRaw_spec h₁ h₂ with ⟨hne0, hneh, hdec⟩
  simpa [homAnd, hdec] using boot.refresh (homAndRaw ct₁ ct₂) hne0 hneh

/-- `homAnd` preserves the `< 1/16` noise invariant (`main.tex:219-225`). -/
theorem homAnd_encrypts {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    {m₁ m₂ : Bool} {ct₁ ct₂ : TLWESample n}
    (h₁ : Encrypts K m₁ (1 / 16) ct₁) (h₂ : Encrypts K m₂ (1 / 16) ct₂) :
    Encrypts K (m₁ && m₂) (1 / 16) (homAnd boot ct₁ ct₂) :=
  (homAnd_encrypts_32 boot h₁ h₂).mono (by norm_num)

/-- `homXor` outputs a refreshed `< 1/32`-noise encryption of `xor m₁ m₂`. -/
theorem homXor_encrypts_32 {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    {m₁ m₂ : Bool} {ct₁ ct₂ : TLWESample n}
    (h₁ : Encrypts K m₁ (1 / 16) ct₁) (h₂ : Encrypts K m₂ (1 / 16) ct₂) :
    Encrypts K (xor m₁ m₂) (1 / 32) (homXor boot ct₁ ct₂) := by
  rcases liftPhase_homXorRaw_spec h₁ h₂ with ⟨hne0, hneh, hdec⟩
  simpa [homXor, hdec] using boot.refresh (homXorRaw ct₁ ct₂) hne0 hneh

/-- `homXor` preserves the `< 1/16` noise invariant. -/
theorem homXor_encrypts {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    {m₁ m₂ : Bool} {ct₁ ct₂ : TLWESample n}
    (h₁ : Encrypts K m₁ (1 / 16) ct₁) (h₂ : Encrypts K m₂ (1 / 16) ct₂) :
    Encrypts K (xor m₁ m₂) (1 / 16) (homXor boot ct₁ ct₂) :=
  (homXor_encrypts_32 boot h₁ h₂).mono (by norm_num)

/-- `homXnor` outputs a refreshed `< 1/32`-noise encryption of `!(xor m₁ m₂)`. -/
theorem homXnor_encrypts_32 {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    {m₁ m₂ : Bool} {ct₁ ct₂ : TLWESample n}
    (h₁ : Encrypts K m₁ (1 / 16) ct₁) (h₂ : Encrypts K m₂ (1 / 16) ct₂) :
    Encrypts K (!(xor m₁ m₂)) (1 / 32) (homXnor boot ct₁ ct₂) := by
  rcases liftPhase_homXnorRaw_spec h₁ h₂ with ⟨hne0, hneh, hdec⟩
  simpa [homXnor, hdec] using boot.refresh (homXnorRaw ct₁ ct₂) hne0 hneh

/-- `homXnor` preserves the `< 1/16` noise invariant. -/
theorem homXnor_encrypts {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    {m₁ m₂ : Bool} {ct₁ ct₂ : TLWESample n}
    (h₁ : Encrypts K m₁ (1 / 16) ct₁) (h₂ : Encrypts K m₂ (1 / 16) ct₂) :
    Encrypts K (!(xor m₁ m₂)) (1 / 16) (homXnor boot ct₁ ct₂) :=
  (homXnor_encrypts_32 boot h₁ h₂).mono (by norm_num)

/-- `homMux` preserves the `< 1/16` noise invariant using two bootstrapped `HomAND` calls. -/
theorem homMux_encrypts {n : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    {c d₁ d₀ : Bool} {ctC ct₁ ct₀ : TLWESample n}
    (hc : Encrypts K c (1 / 16) ctC)
    (h₁ : Encrypts K d₁ (1 / 16) ct₁)
    (h₀ : Encrypts K d₀ (1 / 16) ct₀) :
    Encrypts K (if c then d₁ else d₀) (1 / 16) (homMux boot ctC ct₁ ct₀) :=
  homMuxCombine_encrypts
    (homAnd_encrypts_32 boot hc h₁)
    (homAnd_encrypts_32 boot (homNot_encrypts hc) h₀)

end Papers.arxiv_2407_19871

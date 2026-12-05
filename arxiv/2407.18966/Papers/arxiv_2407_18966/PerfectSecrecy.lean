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

public import Cslib.Crypto.Protocols.PerfectSecrecy.Basic
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Information-Theoretic Encryption, One-Time Pad, and Shannon's Theorem

Formalizes Section 2.1 (Definitions 2.1–2.3 and Theorems 2.1–2.3) of `arXiv:2407.18966`
(`main.tex`, lines 84–135):

- **Definition 2.1** (`main.tex:85-95`): encryption scheme `EncScheme` (`EncryptionScheme`).
- **Definition 2.2** (`main.tex:97-102`): perfect security (`PerfectlySecure`,
  `CiphertextIndistinguishable`).
- **Theorem 2.1** (`main.tex:104-106`): `|K| ≥ |M|` for every perfectly secret encryption scheme
  (`theorem_2_1_keySpace_ge_messageSpace`).
- **Definition 2.3** (`main.tex:108-121`): one-time pad over `{0, 1}^ℓ` (`oneTimePad`).
- **Theorem 2.2** (`main.tex:123-125`): the one-time pad is perfectly secret
  (`theorem_2_2_oneTimePad_perfectlySecret`).
- **Theorem 2.3** (`main.tex:127-135`): Shannon's characterization theorem for deterministic
  encryption schemes with `|K| = |M| = |C|` (`theorem_2_3_shannon` and
  `theorem_2_3_shannon_ciphertextDist`).

## Formalization notes

In Theorem 2.3 (`main.tex:131`), the source writes "Every key `k ∈ K` is chosen with equal
probability `P(Enc(k, m) = c) = 1 / |M|` for every `m ∈ M` and `c ∈ C`", merging the uniform key
law `gen k = 1 / |K|` with the resulting uniform ciphertext distribution
`P_k(Enc(k, m) = c) = 1 / |M|`. For a deterministic scheme (`EncScheme.ofPure`) with
`|K| = |M| = |C|`, `theorem_2_3_shannon` proves the exact equivalence between perfect security and
`(gen = uniformOfFintype K) ∧ (∀ m c, ∃! k, enc k m = c)`, and `theorem_2_3_shannon_ciphertextDist`
records that under these conditions `ciphertextDist m c = 1 / |M|` for all `m` and `c`.
-/

public section

namespace Papers.arxiv_2407_18966

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability.PMF
open scoped ENNReal

universe u

/-- **Definition 2.1 (Encryption scheme)** (`main.tex:85-95`): an encryption scheme
`E = (Gen, Enc, Dec)` over message space `M`, key space `K`, and ciphertext space `C` with
perfect decryption correctness. -/
abbrev EncryptionScheme (M K C : Type u) := EncScheme M K C

/-- **Definition 2.2 (Perfect secure — ciphertext indistinguishability form)** (`main.tex:97-102`):
for all messages `m₀, m₁ ∈ M` and every ciphertext `c ∈ C`,
`P(Enc(k, m₀) = c) = P(Enc(k, m₁) = c)`. -/
abbrev CiphertextIndistinguishable {M K C : Type u} (E : EncryptionScheme M K C) : Prop :=
  E.CiphertextIndist

/-- **Definition 2.2 (Perfect secure — posterior equivalence)** (`main.tex:97-102`): equivalent
to `CiphertextIndistinguishable` by `perfectlySecure_iff_ciphertextIndist`. -/
abbrev PerfectlySecure {M K C : Type u} (E : EncryptionScheme M K C) : Prop :=
  E.PerfectlySecret

/-- Perfect security is equivalent to ciphertext indistinguishability. -/
theorem perfectlySecure_iff_ciphertextIndistinguishable {M K C : Type u}
    (E : EncryptionScheme M K C) :
    PerfectlySecure E ↔ CiphertextIndistinguishable E :=
  EncScheme.perfectlySecret_iff_ciphertextIndist E

/-- **Theorem 2.1** (`main.tex:104-106`): if `E = (Gen, Enc, Dec)` is a perfectly secure encryption
scheme over a finite key space `K` and message space `M`, then `|K| ≥ |M|`. -/
theorem theorem_2_1_keySpace_ge_messageSpace {M K C : Type u} [Finite K]
    (E : EncryptionScheme M K C) (h : PerfectlySecure E) :
    Nat.card M ≤ Nat.card K :=
  EncScheme.perfectlySecret_keySpace_ge E h

/-- **Theorem 2.1 (ciphertext-indistinguishability form)** (`main.tex:104-106`):
`|K| ≥ |M|` directly from `CiphertextIndistinguishable E`. -/
theorem theorem_2_1_keySpace_ge_messageSpace_of_indist {M K C : Type u} [Finite K]
    (E : EncryptionScheme M K C) (h : CiphertextIndistinguishable E) :
    Nat.card M ≤ Nat.card K :=
  EncScheme.perfectlySecret_keySpace_ge E
    ((EncScheme.perfectlySecret_iff_ciphertextIndist E).mpr h)

/-- **Definition 2.3 (One-time Pad)** (`main.tex:108-121`): encryption scheme over
`K = M = C = {0, 1}^ℓ` (`BitVec ℓ`) with uniform key generation and bitwise XOR encryption and
decryption. -/
noncomputable abbrev oneTimePad (ℓ : ℕ) : EncryptionScheme (BitVec ℓ) (BitVec ℓ) (BitVec ℓ) :=
  otp ℓ

/-- **Theorem 2.2** (`main.tex:123-125`): the one-time pad is a perfectly secure encryption
scheme. -/
theorem theorem_2_2_oneTimePad_perfectlySecret (ℓ : ℕ) :
    PerfectlySecure (oneTimePad ℓ) :=
  otp_perfectlySecret ℓ

/-- **Theorem 2.2 (ciphertext-indistinguishability form)** (`main.tex:123-125`): the one-time pad
induces identical (uniform) ciphertext distributions for all messages. -/
theorem theorem_2_2_oneTimePad_ciphertextIndistinguishable (ℓ : ℕ) :
    CiphertextIndistinguishable (oneTimePad ℓ) :=
  (EncScheme.perfectlySecret_iff_ciphertextIndist (oneTimePad ℓ)).mp (otp_perfectlySecret ℓ)

/-- **Theorem 2.3 (Shannon's theorem)** (`main.tex:127-135`): let `E = (Gen, Enc, Dec)` be a
deterministic encryption scheme over finite spaces `(M, K, C)` with `|K| = |M| = |C|`.
Then `E` is perfectly secure if and only if:
1. every key `k ∈ K` is chosen uniformly with probability `1 / |K| = 1 / |M|`, and
2. for every `m ∈ M` and `c ∈ C`, there exists a unique key `k ∈ K` such that `Enc(k, m) = c`. -/
theorem theorem_2_3_shannon {M K C : Type u} [Fintype M] [Fintype K] [Fintype C] [Nonempty K]
    (gen : PMF K) (enc : K → M → C) (dec : K → C → M)
    (hcorr : ∀ k, Function.LeftInverse (dec k) (enc k))
    (hKM : Fintype.card K = Fintype.card M) (hMC : Fintype.card M = Fintype.card C) :
    PerfectlySecure (EncScheme.ofPure gen enc dec hcorr) ↔
      gen = uniformOfFintype K ∧ ∀ m : M, ∀ c : C, ∃! k : K, enc k m = c := by
  classical
  have hKC : Fintype.card K = Fintype.card C := hKM.trans hMC
  rw [perfectlySecure_iff_ciphertextIndistinguishable]
  constructor
  · intro hind
    have hM_nonempty : Nonempty M :=
      Fintype.card_pos_iff.mp (hKM ▸ Fintype.card_pos)
    obtain ⟨k₀, hk₀⟩ := gen.support_nonempty
    -- Step 1: Every `enc k` is bijective because it is injective (`hcorr`) and `|M| = |C|`.
    have henc_bij : ∀ k : K, Function.Bijective (enc k) := fun k =>
      (Fintype.bijective_iff_injective_and_card (enc k)).mpr ⟨(hcorr k).injective, hMC⟩
    -- Step 2: Every ciphertext `c` has positive probability under every message `m`.
    have hpos_dist : ∀ (m : M) (c : C),
        (EncScheme.ofPure gen enc dec hcorr).ciphertextDist m c ≠ 0 := by
      intro m c
      obtain ⟨m', hm'⟩ := (henc_bij k₀).2 c
      rw [hind m m', EncScheme.ciphertextDist_ofPure, PMF.map_apply]
      intro hzero
      have hterm := tsum_eq_zero_iff.mp hzero k₀
      simp only [hm', ↓reduceIte] at hterm
      exact hk₀ hterm
    -- Step 3: For each fixed `m`, `k ↦ enc k m` surjects onto `C`, hence is bijective.
    have hkey_bij : ∀ m : M, Function.Bijective (fun k : K => enc k m) := by
      intro m
      refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun c => ?_, hKC⟩
      have hmem : c ∈ (gen.map (enc · m)).support := by
        rw [PMF.mem_support_iff]
        exact hpos_dist m c
      obtain ⟨k, _, hk⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
      exact ⟨k, hk⟩
    have huniq : ∀ m : M, ∀ c : C, ∃! k : K, enc k m = c := by
      intro m c
      obtain ⟨k, hk⟩ := (hkey_bij m).2 c
      exact ⟨k, hk, fun k' hk' => (hkey_bij m).1 (hk'.trans hk.symm)⟩
    -- Step 4: Under uniqueness, `ciphertextDist m (enc k m) = gen k`, forcing `gen` constant.
    have hdist_eq_gen : ∀ (k : K) (m : M),
        (EncScheme.ofPure gen enc dec hcorr).ciphertextDist m (enc k m) = gen k := by
      intro k m
      rw [EncScheme.ciphertextDist_ofPure, PMF.map_apply]
      rw [tsum_eq_single k]
      · simp
      · intro k' hk'
        have hne : enc k m ≠ enc k' m := fun h => hk' ((hkey_bij m).1 h.symm)
        simp [hne]
    have hgen_const : ∀ k₁ k₂ : K, gen k₁ = gen k₂ := by
      intro k₁ k₂
      obtain ⟨m₀⟩ := hM_nonempty
      set c := enc k₁ m₀
      obtain ⟨m₂, hm₂⟩ := (henc_bij k₂).2 c
      calc
        gen k₁ = (EncScheme.ofPure gen enc dec hcorr).ciphertextDist m₀ c :=
          (hdist_eq_gen k₁ m₀).symm
        _ = (EncScheme.ofPure gen enc dec hcorr).ciphertextDist m₂ c := by rw [hind m₀ m₂]
        _ = (EncScheme.ofPure gen enc dec hcorr).ciphertextDist m₂ (enc k₂ m₂) := by rw [hm₂]
        _ = gen k₂ := hdist_eq_gen k₂ m₂
    have hgen_unif : gen = uniformOfFintype K := by
      ext k
      rw [uniformOfFintype_apply]
      have hsum : ∑ k' : K, gen k' = 1 := by
        simpa [tsum_fintype] using gen.tsum_coe
      have hconst_sum : (Fintype.card K : ℝ≥0∞) * gen k = 1 := by
        calc
          (Fintype.card K : ℝ≥0∞) * gen k = ∑ _k' : K, gen k := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ = ∑ k' : K, gen k' := Finset.sum_congr rfl fun k' _ => hgen_const k k'
          _ = 1 := hsum
      have hcard_ne_zero : (Fintype.card K : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      have hcard_ne_top : (Fintype.card K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
      have hmul := congrArg ((Fintype.card K : ℝ≥0∞)⁻¹ * ·) hconst_sum
      simpa only [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne_zero hcard_ne_top,
        one_mul, mul_one] using hmul
    exact ⟨hgen_unif, huniq⟩
  · rintro ⟨rfl, huniq⟩
    exact EncScheme.ciphertextIndist_ofPure_uniformOfFintype_of_existsUnique enc dec hcorr huniq

/-- **Theorem 2.3 (uniform ciphertext law)** (`main.tex:131`): under the conditions of Shannon's
theorem (`|K| = |M| = |C|`, uniform key, unique key per `(m, c)`), every `(m, c)` satisfies
`P(Enc(k, m) = c) = 1 / |M|`. -/
theorem theorem_2_3_shannon_ciphertextDist {M K C : Type u}
    [Fintype M] [Fintype K] [Fintype C] [Nonempty K]
    (gen : PMF K) (enc : K → M → C) (dec : K → C → M)
    (hcorr : ∀ k, Function.LeftInverse (dec k) (enc k))
    (hKM : Fintype.card K = Fintype.card M) (hMC : Fintype.card M = Fintype.card C)
    (hsec : PerfectlySecure (EncScheme.ofPure gen enc dec hcorr)) (m : M) (c : C) :
    (EncScheme.ofPure gen enc dec hcorr).ciphertextDist m c = (Fintype.card M : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨rfl, huniq⟩ := (theorem_2_3_shannon gen enc dec hcorr hKM hMC).mp hsec
  rw [EncScheme.ciphertextDist_ofPure_uniformOfFintype_apply, hKM]
  have hcard1 : Nat.card {k : K // enc k m = c} = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Fintype.existsUnique_iff_card_one]
    exact huniq m c
  rw [hcard1, Nat.cast_one, one_div]

/-- Non-vacuity witness for Theorems 2.1–2.3 on a non-degenerate 4-bit one-time pad
(`|M| = |K| = |C| = 16`). -/
theorem nonvacuity_perfectSecrecy_fourBitOTP :
    PerfectlySecure (oneTimePad 4) ∧
      Nat.card (BitVec 4) = 16 ∧
      ∀ m c : BitVec 4, (oneTimePad 4).ciphertextDist m c = (16 : ℝ≥0∞)⁻¹ := by
  have hcard : Fintype.card (BitVec 4) = 16 := by decide
  refine ⟨theorem_2_2_oneTimePad_perfectlySecret 4, by rw [Nat.card_eq_fintype_card, hcard],
    fun m c => ?_⟩
  have h := otp_ciphertextDist_eq_uniform 4 m
  rw [h, uniformOfFintype_apply, hcard]
  norm_num

end Papers.arxiv_2407_18966

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Hüseyin Temel, Boris Skoric,
   Idelfonso Tafur Monroy, "Implementation of Entropically Secure Encryption: Securing Personal
   Health Data", arXiv:2404.16857, https://arxiv.org/abs/2404.16857, DOI:
   https://doi.org/10.1049/ell2.70065. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Protocols.PerfectSecrecy.Defs
public import Cslib.Crypto.Protocols.PerfectSecrecy.Encryption
public import Cslib.Crypto.Protocols.PerfectSecrecy.OneTimePad
public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.Collision
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2404_16857.Entropy
public import Papers.arxiv_2404_16857.SimpleMult

import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.HashFamily
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropically Secure Encryption (ESE), Key Length Bound, and Chunked Encryption

This module formalizes the cryptographic scheme, security bounds, and key-length equations of
*Implementation of Entropically Secure Encryption: Securing Personal Health Data*
(`arXiv:2404.16857`, `main.tex` Sections 1, 1.1, 3, and 5):

* One-Time Pad (OTP) perfect secrecy (`main.tex` §1, lines 276–279), directly recalling
  `Cslib.Crypto.Protocols.PerfectSecrecy.otp` and `otp_perfectlySecret`.
* The ESE key-length formula `ℓ = n - t + 2 log₂(1/ε)` (`main.tex` §1.1, Equation (1), line
  288), its uniform-source specialization `2 log₂(1/ε)` (`main.tex`
  line 538), the `ε = 2⁻¹²⁸` overhead `256` bits (`main.tex` §5, line 563), the chunked key-length
  overhead `(C - 1) * 2 log₂(1/ε)` (`main.tex` §5, lines 572–575), and the compression-gap key
  length identity (`main.tex` §5, line 618).
* Finite-field Entropically Secure Encryption `eseScheme` (`Enc_k(m) = (r, m + r · k)` in a finite
  field `F`) formalized as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, together with
  two-universality of `(m, k) ↦ m + r · k`, ciphertext indistinguishability via the Leftover Hash
  Lemma (`Cslib.Probability.IsTwoUniversal.leftover_hash`), and semantic/entropic security for
  arbitrary Boolean predicates and randomized adversaries.
* The concrete binary polynomial-field implementation `binaryPolyESE` over `Fin (deg f) → ZMod 2`
  that executes `simplemult`, modular reduction modulo an irreducible binary polynomial `f`, and
  bitwise XOR (`main.tex` §3 & §5), proving exact decryption correctness, Equation (1) ciphertext
  indistinguishability (`dist ≤ ε / 2`), Equation (1) predicate entropic security (`adv ≤ ε / √2`),
  and multi-chunk hybrid security (`dist ≤ C * (ε / 2)`).

## Main definitions

* `Papers.arxiv_2404_16857.oneTimePad`: One-Time Pad (`Cslib` recall).
* `Papers.arxiv_2404_16857.eseKeyLength`: key length `n - t + 2 log₂(1/ε)` (`main.tex` Eq. (1)).
* `Papers.arxiv_2404_16857.eseScheme`: Galois-field ESE as an `EncScheme`.
* `Papers.arxiv_2404_16857.binaryPolyESE`: complete `simplemult` + modulo-`f` reduction + XOR
  ESE scheme on `Fin f.natDegree → ZMod 2`.

## Main results

* `Papers.arxiv_2404_16857.oneTimePad_perfectlySecret`: OTP perfect secrecy (`main.tex` §1).
* `Papers.arxiv_2404_16857.isTwoUniversal_eseHash`: two-universality of finite-field masking.
* `Papers.arxiv_2404_16857.eseScheme_dist_le`: statistical-distance security of `eseScheme`.
* `Papers.arxiv_2404_16857.eseScheme_entropic_security_joint`,
  `eseScheme_predicate_advantage_le`: entropic security against arbitrary predicate adversaries.
* `Papers.arxiv_2404_16857.binaryPolyESE_dist_le_of_keyLength`: Equation (1) ciphertext
  indistinguishability for the complete `simplemult` + reduction implementation.
* `Papers.arxiv_2404_16857.binaryPolyESE_predicate_advantage_le_of_keyLength`: Equation (1)
  predicate entropic security for `binaryPolyESE`.
* `Papers.arxiv_2404_16857.chunked_eseKeyLength_sum`, `chunked_binaryPolyESE_dist_le`:
  multi-chunk key-length overhead and hybrid statistical security (`main.tex` §5).
-/

public section

namespace Papers.arxiv_2404_16857

open Cslib.Crypto.Protocols.PerfectSecrecy
open Cslib.Probability
open Cslib.Probability.PMF
open Polynomial
open scoped ENNReal

/-! ### One-Time Pad (`main.tex` §1, lines 276–279) -/

/-- The One-Time Pad encryption scheme over `l`-bit strings (`main.tex` §1, lines 276–279),
recalled directly from `Cslib.Crypto.Protocols.PerfectSecrecy.otp`. -/
noncomputable abbrev oneTimePad (l : ℕ) : EncScheme (BitVec l) (BitVec l) (BitVec l) :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp l

/-- The One-Time Pad provides perfect security (`main.tex` §1, lines 276–279), recalled directly
from `Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret`. -/
theorem oneTimePad_perfectlySecret (l : ℕ) : (oneTimePad l).PerfectlySecret :=
  Cslib.Crypto.Protocols.PerfectSecrecy.otp_perfectlySecret l

/-! ### ESE key-length formula and chunking identities (`main.tex` Eq. (1) & §5) -/

/-- Required ESE key length `ℓ = n - t + 2 log₂(1 / ε)` for message length `n`, collision-entropy
lower bound `t`, and security parameter `ε` (`main.tex` §1.1, Equation (1),
line 288). -/
noncomputable def eseKeyLength (n t ε : ℝ) : ℝ :=
  n - t + 2 * Real.logb 2 (1 / ε)

/-- Threshold characterization for the Equation (1) ESE key-length requirement. -/
theorem eseKeyLength_le_iff (n t ε ℓ : ℝ) :
    eseKeyLength n t ε ≤ ℓ ↔ n - t + 2 * Real.logb 2 (1 / ε) ≤ ℓ := by
  rfl

/-- For an ideally compressed (uniform) message with `t = n`, the ESE key length reduces to
`2 log₂(1 / ε)` (`main.tex` §4, lines 537–538). -/
theorem eseKeyLength_uniform (n ε : ℝ) :
    eseKeyLength n n ε = 2 * Real.logb 2 (1 / ε) := by
  simp [eseKeyLength]

/-- For the security parameter `ε = 2⁻¹²⁸`, the security overhead `2 log₂(1 / ε)` equals `256` bits
(`main.tex` §5, line 563). -/
theorem securityOverhead_two_neg_128 :
    2 * Real.logb 2 (1 / ((2 : ℝ) ^ (-128 : ℤ))) = 256 := by
  have h : 1 / ((2 : ℝ) ^ (-128 : ℤ)) = (2 : ℝ) ^ (128 : ℕ) := by
    rw [one_div, ← zpow_neg]
    norm_num
  rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

/-- Dividing a file into `C ≥ 1` chunks and encrypting each chunk separately increases the total
ESE key length by `2 log₂(1 / ε)` for each additional chunk (`main.tex` §5, lines 572–575). -/
theorem chunked_eseKeyLength_sum {C : ℕ} (hC : 1 ≤ C) (n t : Fin C → ℝ) (ε : ℝ) :
    ∑ i : Fin C, eseKeyLength (n i) (t i) ε =
      eseKeyLength (∑ i, n i) (∑ i, t i) ε +
        ((C - 1 : ℕ) : ℝ) * (2 * Real.logb 2 (1 / ε)) := by
  simp only [eseKeyLength, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub hC, Nat.cast_one]
  ring

/-- At `ε = 2⁻¹²⁸`, dividing a file into `C ≥ 1` chunks adds `256` bits per additional chunk
(`main.tex` §5, lines 563 and 573–574). -/
theorem chunked_eseKeyLength_sum_256 {C : ℕ} (hC : 1 ≤ C) (n t : Fin C → ℝ) :
    ∑ i : Fin C, eseKeyLength (n i) (t i) ((2 : ℝ) ^ (-128 : ℤ)) =
      eseKeyLength (∑ i, n i) (∑ i, t i) ((2 : ℝ) ^ (-128 : ℤ)) +
        ((C - 1 : ℕ) : ℝ) * 256 := by
  rw [chunked_eseKeyLength_sum hC, securityOverhead_two_neg_128]

/-- Heuristic per-chunk key-length gap from compression ratio `r_comp` and entropy ratio `r_ent`
(`main.tex` §5, line 618): if `chunkSize = r_comp * uncompressedSize` and `r_comp ≠ 0`, then
`chunkSize - r_ent * uncompressedSize = (chunkSize / r_comp) * (r_comp - r_ent)`. -/
theorem heuristic_chunk_key_gap {chunkSize uncompressedSize compRatio entRatio : ℝ}
    (hc : compRatio ≠ 0) (hS : chunkSize = compRatio * uncompressedSize) :
    chunkSize - entRatio * uncompressedSize =
      (chunkSize / compRatio) * (compRatio - entRatio) := by
  subst hS
  field_simp [hc]

/-! ### General finite-field ESE scheme and two-universal masking (`main.tex` §1.1 & §3) -/

section FiniteFieldESE

universe u

variable {F Key : Type u} [Field F] [Fintype F]

/-- The finite-field masking map `(r, (m, k)) ↦ m + r * embed k` underlying ESE. -/
def eseHash (embed : Key → F) (r : F) (mk : F × Key) : F :=
  mk.1 + r * embed mk.2

/-- When `embed : Key → F` is injective, the ESE masking family `{r ↦ (m, k) ↦ m + r * embed k}`
is two-universal over a uniform public seed `r ∈ F`. -/
theorem isTwoUniversal_eseHash {embed : Key → F} (hembed : Function.Injective embed) :
    IsTwoUniversal (uniformOfFintype F) (eseHash embed) := by
  classical
  have hcard :
      ∀ x y : F × Key, x ≠ y →
        (Finset.univ.filter fun r : F ↦ eseHash embed r x = eseHash embed r y).card ≤ 1 := by
    rintro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ hne
    by_cases hk : k₁ = k₂
    · subst hk
      have hm : m₁ ≠ m₂ := fun h ↦ hne (by rw [h])
      have hempty :
          (Finset.univ.filter fun r : F ↦
            eseHash embed r (m₁, k₁) = eseHash embed r (m₂, k₁)) = ∅ := by
        ext r
        simp [eseHash, hm]
      simp [hempty]
    · have hdk : embed k₁ - embed k₂ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hk (hembed h))
      have hsub :
          (Finset.univ.filter fun r : F ↦
            eseHash embed r (m₁, k₁) = eseHash embed r (m₂, k₂)) ⊆
            {(m₂ - m₁) / (embed k₁ - embed k₂)} := by
        intro r hr
        rw [Finset.mem_filter] at hr
        rw [Finset.mem_singleton]
        have heq : m₁ + r * embed k₁ = m₂ + r * embed k₂ := hr.2
        have hmul : r * (embed k₁ - embed k₂) = m₂ - m₁ := by
          calc
            r * (embed k₁ - embed k₂) = (m₁ + r * embed k₁) - (m₁ + r * embed k₂) := by ring
            _ = (m₂ + r * embed k₂) - (m₁ + r * embed k₂) := by rw [heq]
            _ = m₂ - m₁ := by ring
        exact eq_div_of_mul_eq hdk hmul
      exact (Finset.card_le_card hsub).trans (by simp)
  have h1 := IsUniversalHash.of_card_le (ι := F) (X := F × Key) (Y := F)
    (hash := eseHash embed) (c := 1) hcard
  simpa only [IsTwoUniversal, Nat.cast_one, one_div] using h1

variable [Fintype Key] [Nonempty Key]

/-- Galois-field Entropically Secure Encryption over a finite field `F` with key space `Key`
embedded via `embed : Key → F`: key generation is uniform on `Key`, encryption samples a public
random string `r ← U(F)` and outputs `(r, m + r * embed k)`, and decryption outputs
`c.2 - c.1 * embed k` (`main.tex` §1.1, lines 297–298; §3, lines 319–322). -/
noncomputable def eseScheme (embed : Key → F) : EncScheme F Key (F × F) where
  gen := uniformOfFintype Key
  enc k m := (uniformOfFintype F).map fun r ↦ (r, m + r * embed k)
  dec k c := c.2 - c.1 * embed k
  correct k _ m c hc := by
    rw [PMF.mem_support_map_iff] at hc
    obtain ⟨r, _, rfl⟩ := hc
    simp

/-- In characteristic `2` (such as `𝔽₂[x] / (f(x))`), subtraction equals addition (bitwise XOR), so
`eseScheme` decryption adds the expanded key `c.1 * embed k`. -/
theorem eseScheme_dec_charTwo [CharP F 2] (embed : Key → F) (k : Key) (c : F × F) :
    (eseScheme embed).dec k c = c.2 + c.1 * embed k := by
  change c.2 - c.1 * embed k = c.2 + c.1 * embed k
  rw [CharTwo.sub_eq_add]

private theorem uniformOfFintype_bind_pair_eq_prod {α β : Type*}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    (uniformOfFintype α).bind (fun a ↦ (uniformOfFintype β).map (a, ·)) =
      uniformOfFintype (α × β) := by
  ext ⟨a, b⟩
  rw [bind_map_prodMk_apply, uniformOfFintype_apply, uniformOfFintype_apply,
    uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]
  · exact Or.inr (ENNReal.natCast_ne_top _)
  · exact Or.inl (ENNReal.natCast_ne_top _)

/-- The marginal ciphertext distribution of `eseScheme embed` on message prior `msgDist` coincides
with `seededHash` applied to the independent product of `msgDist` and the uniform key. -/
theorem eseScheme_marginalCiphertextDist_eq_seededHash (embed : Key → F) (msgDist : PMF F) :
    (eseScheme embed).marginalCiphertextDist msgDist =
      seededHash (uniformOfFintype F)
        (msgDist.bind fun m ↦ (uniformOfFintype Key).map (m, ·)) (eseHash embed) := by
  rw [seededHash_eq_bind]
  change msgDist.bind (fun m ↦ (uniformOfFintype Key).bind fun k ↦
      (uniformOfFintype F).map fun r ↦ (r, m + r * embed k)) = _
  rw [PMF.bind_bind]
  refine congrArg (msgDist.bind ·) (funext fun m ↦ ?_)
  rw [PMF.bind_map]
  rfl

/-- **Ciphertext indistinguishability of finite-field ESE**: for any message distribution `msgDist`
on `F`, the statistical distance between the ciphertext `(R, M + R · K)` and uniform `(R, U)` is
at most `√(|F| * CP(M) / |Key|) / 2` (`main.tex` §1.1, Eq. (1)). -/
theorem eseScheme_dist_le {embed : Key → F} (hembed : Function.Injective embed)
    (msgDist : PMF F) :
    dist ((eseScheme embed).marginalCiphertextDist msgDist) (uniformOfFintype (F × F)) ≤
      Real.sqrt (Fintype.card F * collisionProbability msgDist / Fintype.card Key) / 2 := by
  have hlhl := (isTwoUniversal_eseHash hembed).leftover_hash
    (msgDist.bind fun m ↦ (uniformOfFintype Key).map (m, ·))
  rw [← eseScheme_marginalCiphertextDist_eq_seededHash, uniformOfFintype_bind_pair_eq_prod,
    collisionProbability_prod, collisionProbability_uniform] at hlhl
  simpa only [mul_assoc, div_eq_mul_inv] using hlhl

/-- **Joint entropic security for arbitrary functions `pred : F → Γ`**: the joint distribution
`(pred M, Enc_K(M))` is within statistical distance `√(|Γ| * |F| * CP(M) / |Key|) / 2` of the
independent product `(pred M, U(F × F))`. -/
theorem eseScheme_entropic_security_joint {Γ : Type*} [Fintype Γ]
    {embed : Key → F} (hembed : Function.Injective embed) (msgDist : PMF F) (pred : F → Γ) :
    dist
      (msgDist.bind fun m ↦ ((eseScheme embed).ciphertextDist m).map (pred m, ·))
      ((msgDist.map pred).bind fun γ ↦ (uniformOfFintype (F × F)).map (γ, ·)) ≤
      Real.sqrt (Fintype.card Γ *
        (Fintype.card F * collisionProbability msgDist / Fintype.card Key)) / 2 := by
  classical
  set J : PMF (Γ × F) := msgDist.map fun m ↦ (pred m, m)
  have hJfst : J.map Prod.fst = msgDist.map pred := by
    rw [PMF.map_comp]
    rfl
  have hreal :
      msgDist.bind (fun m ↦ ((eseScheme embed).ciphertextDist m).map (pred m, ·)) =
        (msgDist.map pred).bind fun γ ↦
          ((eseScheme embed).marginalCiphertextDist (conditionalSnd J γ)).map (γ, ·) := by
    have h1 :
        J.bind (fun p ↦ ((eseScheme embed).ciphertextDist p.2).map (p.1, ·)) =
          msgDist.bind (fun m ↦ ((eseScheme embed).ciphertextDist m).map (pred m, ·)) := by
      rw [PMF.bind_map]
      rfl
    conv_lhs => rw [← h1, ← bind_conditionalSnd J, hJfst, PMF.bind_bind]
    refine congrArg ((msgDist.map pred).bind ·) (funext fun γ ↦ ?_)
    rw [PMF.bind_map]
    change (conditionalSnd J γ).bind
        (fun m ↦ ((eseScheme embed).ciphertextDist m).map (γ, ·)) =
      ((conditionalSnd J γ).bind fun m ↦ (eseScheme embed).ciphertextDist m).map (γ, ·)
    rw [PMF.map_bind]
  rw [hreal, dist_bind_pair]
  set c : Γ → ℝ := fun γ ↦
    ∑ m ∈ Finset.univ.filter (fun m ↦ pred m = γ), (msgDist m).toReal ^ 2
  have hc_nonneg (γ : Γ) : 0 ≤ c γ :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_c : ∑ γ : Γ, c γ = collisionProbability msgDist := by
    rw [collisionProbability_eq_sum]
    simpa only [c] using
      Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset F))
        (t := (Finset.univ : Finset Γ)) (g := pred) (fun _ _ ↦ Finset.mem_univ _)
        (fun m ↦ (msgDist m).toReal ^ 2)
  have hratio_nonneg : 0 ≤ (Fintype.card F : ℝ) / (Fintype.card Key : ℝ) := by positivity
  have hbranch (γ : Γ) :
      ((msgDist.map pred) γ).toReal *
        dist ((eseScheme embed).marginalCiphertextDist (conditionalSnd J γ))
          (uniformOfFintype (F × F)) ≤
        Real.sqrt ((Fintype.card F : ℝ) / (Fintype.card Key : ℝ)) / 2 * Real.sqrt (c γ) := by
    by_cases hγ : γ ∈ (msgDist.map pred).support
    · have hw_pos : 0 < ((msgDist.map pred) γ).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hγ) (PMF.apply_ne_top _ _)
      have hcp_cond :
          collisionProbability (conditionalSnd J γ) =
            c γ / ((msgDist.map pred) γ).toReal ^ 2 := by
        rw [collisionProbability_eq_sum]
        have hγJ : γ ∈ (J.map Prod.fst).support := by rwa [hJfst]
        have hterm (m : F) :
            (conditionalSnd J γ m).toReal ^ 2 =
              (if pred m = γ then (msgDist m).toReal ^ 2 else 0) /
                ((msgDist.map pred) γ).toReal ^ 2 := by
          rw [conditionalSnd_apply J γ hγJ m, hJfst, ENNReal.toReal_div]
          have hJm : J (γ, m) = if pred m = γ then msgDist m else 0 := by
            rw [PMF.map_apply, tsum_eq_single m]
            · by_cases hpm : pred m = γ
              · simp [hpm]
              · have hne : (γ, m) ≠ (pred m, m) := fun h ↦ hpm (congrArg Prod.fst h).symm
                simp [hpm, hne]
            · intro m' hm'
              have hne : (γ, m) ≠ (pred m', m') := fun h ↦ hm' (congrArg Prod.snd h).symm
              simp [hne]
          rw [hJm]
          split_ifs <;> simp [div_pow]
        simp_rw [hterm]
        rw [← Finset.sum_div, ← Finset.sum_filter]
      have hdist := eseScheme_dist_le hembed (conditionalSnd J γ)
      rw [hcp_cond] at hdist
      calc
        ((msgDist.map pred) γ).toReal *
            dist ((eseScheme embed).marginalCiphertextDist (conditionalSnd J γ))
              (uniformOfFintype (F × F))
            ≤ ((msgDist.map pred) γ).toReal *
                (Real.sqrt (Fintype.card F * (c γ / ((msgDist.map pred) γ).toReal ^ 2) /
                  Fintype.card Key) / 2) :=
              mul_le_mul_of_nonneg_left hdist hw_pos.le
        _ = Real.sqrt ((Fintype.card F : ℝ) / (Fintype.card Key : ℝ)) / 2 * Real.sqrt (c γ) := by
            have hrew :
                Fintype.card F * (c γ / ((msgDist.map pred) γ).toReal ^ 2) / Fintype.card Key =
                  ((Fintype.card F : ℝ) / (Fintype.card Key : ℝ)) *
                    (c γ / ((msgDist.map pred) γ).toReal ^ 2) := by ring
            rw [hrew, Real.sqrt_mul hratio_nonneg, Real.sqrt_div (hc_nonneg γ),
              Real.sqrt_sq hw_pos.le]
            field_simp [hw_pos.ne']
    · have hw0 : ((msgDist.map pred) γ).toReal = 0 := by
        rw [(PMF.apply_eq_zero_iff _ _).mpr hγ, ENNReal.toReal_zero]
      rw [hw0, zero_mul]
      positivity
  have hcs :
      (∑ γ : Γ, Real.sqrt (c γ)) ≤ Real.sqrt (Fintype.card Γ * collisionProbability msgDist) := by
    apply Real.le_sqrt_of_sq_le
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Γ)
      (fun _ ↦ (1 : ℝ)) (fun γ ↦ Real.sqrt (c γ))
    have hsq : ∑ γ : Γ, Real.sqrt (c γ) ^ 2 = collisionProbability msgDist := by
      rw [← hsum_c]
      exact Finset.sum_congr rfl fun γ _ ↦ Real.sq_sqrt (hc_nonneg γ)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hsq] using h
  calc
    ∑ γ : Γ, ((msgDist.map pred) γ).toReal *
        dist ((eseScheme embed).marginalCiphertextDist (conditionalSnd J γ))
          (uniformOfFintype (F × F))
        ≤ ∑ γ : Γ, Real.sqrt ((Fintype.card F : ℝ) / (Fintype.card Key : ℝ)) / 2 *
            Real.sqrt (c γ) :=
          Finset.sum_le_sum fun γ _ ↦ hbranch γ
    _ = Real.sqrt ((Fintype.card F : ℝ) / (Fintype.card Key : ℝ)) / 2 *
          ∑ γ : Γ, Real.sqrt (c γ) := (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt ((Fintype.card F : ℝ) / (Fintype.card Key : ℝ)) / 2 *
          Real.sqrt (Fintype.card Γ * collisionProbability msgDist) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = Real.sqrt (Fintype.card Γ *
          (Fintype.card F * collisionProbability msgDist / Fintype.card Key)) / 2 := by
          rw [mul_comm (Real.sqrt _ / 2), ← mul_div_assoc,
            ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (collisionProbability_nonneg msgDist))]
          congr 2
          ring

private theorem abs_toReal_bool_sub_le_dist (p q : PMF Bool) :
    |(p true).toReal - (q true).toReal| ≤ dist p q := by
  have hp : (p true).toReal + (p false).toReal = 1 := by
    simpa [Fintype.sum_bool] using sum_toReal p
  have hq : (q true).toReal + (q false).toReal = 1 := by
    simpa [Fintype.sum_bool] using sum_toReal q
  rw [dist_eq, Fintype.sum_bool]
  have hfalse : |(p false).toReal - (q false).toReal| = |(p true).toReal - (q true).toReal| := by
    rw [show (p false).toReal - (q false).toReal = -((p true).toReal - (q true).toReal) by linarith,
      abs_neg]
  linarith

/-- **Entropic (semantic) security for arbitrary Boolean predicates**: no randomized adversary
`adv : F × F → PMF Bool` can predict any predicate `pred : F → Bool` from `Enc_K(M)` with
advantage exceeding `√(2 * |F| * CP(M) / |Key|) / 2` over a simulator given only uniform
randomness independent of `M`. -/
theorem eseScheme_predicate_advantage_le {embed : Key → F} (hembed : Function.Injective embed)
    (msgDist : PMF F) (pred : F → Bool) (adv : F × F → PMF Bool) :
    |((msgDist.bind fun m ↦ ((eseScheme embed).ciphertextDist m).bind fun c ↦
        (adv c).map fun g ↦ decide (g = pred m)) true).toReal -
      ((msgDist.bind fun m ↦ (uniformOfFintype (F × F)).bind fun c ↦
        (adv c).map fun g ↦ decide (g = pred m)) true).toReal| ≤
      Real.sqrt (2 * (Fintype.card F * collisionProbability msgDist / Fintype.card Key)) / 2 := by
  let test : Bool × (F × F) → PMF Bool := fun bc ↦ (adv bc.2).map fun g ↦ decide (g = bc.1)
  have hleft :
      (msgDist.bind fun m ↦ ((eseScheme embed).ciphertextDist m).map (pred m, ·)).bind test =
        msgDist.bind fun m ↦ ((eseScheme embed).ciphertextDist m).bind fun c ↦
          (adv c).map fun g ↦ decide (g = pred m) := by
    rw [PMF.bind_bind]
    refine congrArg (msgDist.bind ·) (funext fun m ↦ ?_)
    rw [PMF.bind_map]
    rfl
  have hright :
      ((msgDist.map pred).bind fun b ↦ (uniformOfFintype (F × F)).map (b, ·)).bind test =
        msgDist.bind fun m ↦ (uniformOfFintype (F × F)).bind fun c ↦
          (adv c).map fun g ↦ decide (g = pred m) := by
    rw [PMF.bind_bind, PMF.bind_map]
    refine congrArg (msgDist.bind ·) (funext fun m ↦ ?_)
    dsimp only [Function.comp_def]
    rw [PMF.bind_map]
    rfl
  calc
    |((msgDist.bind fun m ↦ ((eseScheme embed).ciphertextDist m).bind fun c ↦
        (adv c).map fun g ↦ decide (g = pred m)) true).toReal -
      ((msgDist.bind fun m ↦ (uniformOfFintype (F × F)).bind fun c ↦
        (adv c).map fun g ↦ decide (g = pred m)) true).toReal|
        ≤ dist
            ((msgDist.bind fun m ↦ ((eseScheme embed).ciphertextDist m).map (pred m, ·)).bind test)
            (((msgDist.map pred).bind fun b ↦
              (uniformOfFintype (F × F)).map (b, ·)).bind test) := by
          rw [hleft, hright]
          exact abs_toReal_bool_sub_le_dist _ _
    _ ≤ dist
          (msgDist.bind fun m ↦ ((eseScheme embed).ciphertextDist m).map (pred m, ·))
          ((msgDist.map pred).bind fun b ↦ (uniformOfFintype (F × F)).map (b, ·)) :=
        dist_bind_le _ _ test
    _ ≤ Real.sqrt (2 * (Fintype.card F * collisionProbability msgDist / Fintype.card Key)) / 2 := by
        simpa only [Fintype.card_bool, Nat.cast_ofNat] using
          eseScheme_entropic_security_joint hembed msgDist pred

end FiniteFieldESE

/-! ### Complete binary polynomial-field implementation (`main.tex` §1.1, §3 & §5) -/

/-- Complete binary-polynomial ESE implementation (`main.tex` §3 & §5):
* key generation samples a uniform `ℓ`-bit key `k : Fin ℓ → ZMod 2`;
* encryption samples a uniform `n`-bit public string `r : Fin (deg f) → ZMod 2`, computes the
  expanded key via `simplemult` and modulo-`f` reduction (`keyExpandBits f r k`), and XORs (`+`)
  with the message `m`;
* decryption re-computes `keyExpandBits f c.1 k` and XORs with `c.2`. -/
noncomputable def binaryPolyESE (f : (ZMod 2)[X]) (ℓ : ℕ) :
    EncScheme (Fin f.natDegree → ZMod 2) (Fin ℓ → ZMod 2)
      ((Fin f.natDegree → ZMod 2) × (Fin f.natDegree → ZMod 2)) where
  gen := uniformOfFintype (Fin ℓ → ZMod 2)
  enc k m :=
    (uniformOfFintype (Fin f.natDegree → ZMod 2)).map fun r ↦ (r, m + keyExpandBits f r k)
  dec k c := c.2 + keyExpandBits f c.1 k
  correct k _ m c hc := by
    rw [PMF.mem_support_map_iff] at hc
    obtain ⟨r, _, rfl⟩ := hc
    ext i
    have htwo : keyExpandBits f r k i + keyExpandBits f r k i = 0 :=
      CharTwo.add_self_eq_zero _
    simp [add_assoc, htwo]

private theorem dist_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    (p q : PMF α) (e : α ≃ β) :
    dist (p.map e) (q.map e) = dist p q := by
  apply le_antisymm
  · exact dist_map_le p q e
  · have hp : (p.map e).map e.symm = p := by
      rw [PMF.map_comp]
      simpa only [Equiv.symm_comp_self] using PMF.map_id p
    have hq : (q.map e).map e.symm = q := by
      rw [PMF.map_comp]
      simpa only [Equiv.symm_comp_self] using PMF.map_id q
    calc
      dist p q = dist ((p.map e).map e.symm) ((q.map e).map e.symm) := by rw [hp, hq]
      _ ≤ dist (p.map e) (q.map e) := dist_map_le _ _ e.symm

private theorem rpow_ratio_le_sq_of_keyLength {n ℓ : ℕ} {t ε : ℝ}
    (hε : 0 < ε) (hkey : eseKeyLength n t ε ≤ ℓ) :
    (2 : ℝ) ^ n * (2 : ℝ) ^ (-t) / (2 : ℝ) ^ ℓ ≤ ε ^ 2 := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hlog : (2 : ℝ) ^ (-2 * Real.logb 2 (1 / ε)) = ε ^ 2 := by
    have h1 : Real.logb 2 (1 / ε) = -Real.logb 2 ε := by
      rw [one_div, Real.logb_inv]
    have h2 : -2 * Real.logb 2 (1 / ε) = Real.logb 2 ε * (2 : ℕ) := by
      rw [h1]
      norm_num
      ring
    rw [h2, Real.rpow_mul h2pos.le, Real.rpow_logb h2pos (by norm_num) hε, Real.rpow_natCast]
  calc
    (2 : ℝ) ^ n * (2 : ℝ) ^ (-t) / (2 : ℝ) ^ ℓ
        = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-t) / (2 : ℝ) ^ (ℓ : ℝ) := by
          rw [Real.rpow_natCast, Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((n : ℝ) - t - (ℓ : ℝ)) := by
          rw [← Real.rpow_add h2pos, ← Real.rpow_sub h2pos]
          ring_nf
    _ ≤ (2 : ℝ) ^ (-2 * Real.logb 2 (1 / ε)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [eseKeyLength] at hkey
          linarith
    _ = ε ^ 2 := hlog

/-- **Ciphertext indistinguishability of `binaryPolyESE`** (`main.tex` §1.1 Eq. (1), §3 & §5):
for any irreducible binary polynomial `f ∈ (ZMod 2)[X]` of degree `n` and key length `ℓ ≤ n`,
the complete `simplemult` + modulo-`f` reduction + XOR implementation satisfies
`dist(Enc_K(M), U) ≤ √(2ⁿ * CP(M) / 2^ℓ) / 2`. -/
theorem binaryPolyESE_dist_le {f : (ZMod 2)[X]} (hf : Irreducible f)
    {ℓ : ℕ} (hℓ : ℓ ≤ f.natDegree) (msgDist : PMF (Fin f.natDegree → ZMod 2)) :
    dist ((binaryPolyESE f ℓ).marginalCiphertextDist msgDist)
      (uniformOfFintype ((Fin f.natDegree → ZMod 2) × (Fin f.natDegree → ZMod 2))) ≤
      Real.sqrt ((2 : ℝ) ^ f.natDegree * collisionProbability msgDist / (2 : ℝ) ^ ℓ) / 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Irreducible f) := ⟨hf⟩
  let e : (Fin f.natDegree → ZMod 2) ≃ AdjoinRoot f := bitsEquivAdjoinRoot f hf.ne_zero
  let _ : Fintype (AdjoinRoot f) := Fintype.ofEquiv (Fin f.natDegree → ZMod 2) e
  let eProd := Equiv.prodCongr e e
  let embed : (Fin ℓ → ZMod 2) → AdjoinRoot f := fun k ↦ AdjoinRoot.mk f (polyOfBits k)
  have hmap_ct (m : Fin f.natDegree → ZMod 2) :
      ((binaryPolyESE f ℓ).ciphertextDist m).map eProd =
        (eseScheme embed).ciphertextDist (e m) := by
    change ((uniformOfFintype (Fin ℓ → ZMod 2)).bind fun k ↦
      (uniformOfFintype (Fin f.natDegree → ZMod 2)).map fun r ↦
        (r, m + keyExpandBits f r k)).map eProd =
      (uniformOfFintype (Fin ℓ → ZMod 2)).bind fun k ↦
        (uniformOfFintype (AdjoinRoot f)).map fun r ↦ (r, e m + r * embed k)
    rw [PMF.map_bind]
    refine congrArg ((uniformOfFintype (Fin ℓ → ZMod 2)).bind ·) (funext fun k ↦ ?_)
    rw [PMF.map_comp, ← uniformOfFintype_map_equiv e, PMF.map_comp]
    refine congrArg ((uniformOfFintype (Fin f.natDegree → ZMod 2)).map ·) (funext fun r ↦ ?_)
    change (e r, e (m + keyExpandBits f r k)) = (e r, e m + e r * embed k)
    rw [bitsEquivAdjoinRoot_add, bitsEquivAdjoinRoot_keyExpandBits]
  have hmap_marg :
      ((binaryPolyESE f ℓ).marginalCiphertextDist msgDist).map eProd =
        (eseScheme embed).marginalCiphertextDist (msgDist.map e) := by
    change (msgDist.bind fun m ↦ (binaryPolyESE f ℓ).ciphertextDist m).map eProd =
      (msgDist.map e).bind fun m' ↦ (eseScheme embed).ciphertextDist m'
    rw [PMF.map_bind, PMF.bind_map]
    exact congrArg (msgDist.bind ·) (funext hmap_ct)
  have hcardF : (Fintype.card (AdjoinRoot f) : ℝ) = (2 : ℝ) ^ f.natDegree := by
    have hc : Fintype.card (AdjoinRoot f) = 2 ^ f.natDegree := by
      calc
        Fintype.card (AdjoinRoot f) = Fintype.card (Fin f.natDegree → ZMod 2) :=
          (Fintype.card_congr e).symm
        _ = 2 ^ f.natDegree := by simp
    exact_mod_cast hc
  have hcardK : (Fintype.card (Fin ℓ → ZMod 2) : ℝ) = (2 : ℝ) ^ ℓ := by
    have hc : Fintype.card (Fin ℓ → ZMod 2) = 2 ^ ℓ := by simp
    exact_mod_cast hc
  have hdist := eseScheme_dist_le (keyEmbed_injective hf.ne_zero hℓ) (msgDist.map e)
  rw [← hmap_marg, ← uniformOfFintype_map_equiv eProd, dist_map_equiv,
    collisionProbability_map_of_injective _ _ e.injective, hcardF, hcardK] at hdist
  exact hdist

/-- **Main Theorem (Equation (1), `main.tex` §1.1 `\label{keylength}`, §3 & §5)**:
if the plaintext distribution `msgDist` over `n = deg f` bits has collision entropy at least `t`
and the key length satisfies `ℓ ≥ n - t + 2 log₂(1 / ε)` (with `ℓ ≤ n`), then the ciphertext
produced by `binaryPolyESE` (using `simplemult`, reduction modulo `f`, and XOR) has statistical
distance at most `ε / 2` from uniform. -/
theorem binaryPolyESE_dist_le_of_keyLength {f : (ZMod 2)[X]} (hf : Irreducible f)
    {ℓ : ℕ} (hℓ : ℓ ≤ f.natDegree) (msgDist : PMF (Fin f.natDegree → ZMod 2))
    {t ε : ℝ} (hε : 0 < ε) (ht : t ≤ collisionEntropy msgDist)
    (hkey : eseKeyLength f.natDegree t ε ≤ ℓ) :
    dist ((binaryPolyESE f ℓ).marginalCiphertextDist msgDist)
      (uniformOfFintype ((Fin f.natDegree → ZMod 2) × (Fin f.natDegree → ZMod 2))) ≤ ε / 2 := by
  have hcp : collisionProbability msgDist ≤ (2 : ℝ) ^ (-t) :=
    (le_collisionEntropy_iff msgDist).mp ht
  have hbound :
      (2 : ℝ) ^ f.natDegree * collisionProbability msgDist / (2 : ℝ) ^ ℓ ≤ ε ^ 2 := by
    calc
      (2 : ℝ) ^ f.natDegree * collisionProbability msgDist / (2 : ℝ) ^ ℓ
          ≤ (2 : ℝ) ^ f.natDegree * (2 : ℝ) ^ (-t) / (2 : ℝ) ^ ℓ := by gcongr
      _ ≤ ε ^ 2 := rpow_ratio_le_sq_of_keyLength hε hkey
  calc
    dist ((binaryPolyESE f ℓ).marginalCiphertextDist msgDist)
        (uniformOfFintype ((Fin f.natDegree → ZMod 2) × (Fin f.natDegree → ZMod 2)))
        ≤ Real.sqrt ((2 : ℝ) ^ f.natDegree * collisionProbability msgDist / (2 : ℝ) ^ ℓ) / 2 :=
          binaryPolyESE_dist_le hf hℓ msgDist
    _ ≤ Real.sqrt (ε ^ 2) / 2 := by gcongr
    _ = ε / 2 := by rw [Real.sqrt_sq hε.le]

/-- **Main Theorem — Entropic Predicate Security (`main.tex` §1.1 Eq. (1), §3 & §5)**:
under the Equation (1) key-length condition `ℓ ≥ n - t + 2 log₂(1 / ε)` and collision entropy
`H₂(M) ≥ t`, no randomized adversary `adv` can predict any Boolean predicate `pred(M)` from the
`binaryPolyESE` ciphertext with advantage exceeding `ε / √2` (hence `< ε`) over an adversary given
only independent uniform randomness. -/
theorem binaryPolyESE_predicate_advantage_le_of_keyLength {f : (ZMod 2)[X]} (hf : Irreducible f)
    {ℓ : ℕ} (hℓ : ℓ ≤ f.natDegree) (msgDist : PMF (Fin f.natDegree → ZMod 2))
    {t ε : ℝ} (hε : 0 < ε) (ht : t ≤ collisionEntropy msgDist)
    (hkey : eseKeyLength f.natDegree t ε ≤ ℓ)
    (pred : (Fin f.natDegree → ZMod 2) → Bool)
    (adv : (Fin f.natDegree → ZMod 2) × (Fin f.natDegree → ZMod 2) → PMF Bool) :
    |((msgDist.bind fun m ↦ ((binaryPolyESE f ℓ).ciphertextDist m).bind fun c ↦
        (adv c).map fun g ↦ decide (g = pred m)) true).toReal -
      ((msgDist.bind fun m ↦
        (uniformOfFintype ((Fin f.natDegree → ZMod 2) × (Fin f.natDegree → ZMod 2))).bind
          fun c ↦ (adv c).map fun g ↦ decide (g = pred m)) true).toReal| ≤
      ε / Real.sqrt 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Irreducible f) := ⟨hf⟩
  let e : (Fin f.natDegree → ZMod 2) ≃ AdjoinRoot f := bitsEquivAdjoinRoot f hf.ne_zero
  let _ : Fintype (AdjoinRoot f) := Fintype.ofEquiv (Fin f.natDegree → ZMod 2) e
  let eProd := Equiv.prodCongr e e
  let embed : (Fin ℓ → ZMod 2) → AdjoinRoot f := fun k ↦ AdjoinRoot.mk f (polyOfBits k)
  let pred' : AdjoinRoot f → Bool := fun x ↦ pred (e.symm x)
  let adv' : AdjoinRoot f × AdjoinRoot f → PMF Bool := fun c ↦ adv (eProd.symm c)
  have hmap_ct (m : Fin f.natDegree → ZMod 2) :
      ((binaryPolyESE f ℓ).ciphertextDist m).map eProd =
        (eseScheme embed).ciphertextDist (e m) := by
    change ((uniformOfFintype (Fin ℓ → ZMod 2)).bind fun k ↦
      (uniformOfFintype (Fin f.natDegree → ZMod 2)).map fun r ↦
        (r, m + keyExpandBits f r k)).map eProd =
      (uniformOfFintype (Fin ℓ → ZMod 2)).bind fun k ↦
        (uniformOfFintype (AdjoinRoot f)).map fun r ↦ (r, e m + r * embed k)
    rw [PMF.map_bind]
    refine congrArg ((uniformOfFintype (Fin ℓ → ZMod 2)).bind ·) (funext fun k ↦ ?_)
    rw [PMF.map_comp, ← uniformOfFintype_map_equiv e, PMF.map_comp]
    refine congrArg ((uniformOfFintype (Fin f.natDegree → ZMod 2)).map ·) (funext fun r ↦ ?_)
    change (e r, e (m + keyExpandBits f r k)) = (e r, e m + e r * embed k)
    rw [bitsEquivAdjoinRoot_add, bitsEquivAdjoinRoot_keyExpandBits]
  have hreal_eq :
      ((msgDist.map e).bind fun m' ↦ ((eseScheme embed).ciphertextDist m').bind fun c' ↦
        (adv' c').map fun g ↦ decide (g = pred' m')) =
      (msgDist.bind fun m ↦ ((binaryPolyESE f ℓ).ciphertextDist m).bind fun c ↦
        (adv c).map fun g ↦ decide (g = pred m)) := by
    rw [PMF.bind_map]
    refine congrArg (msgDist.bind ·) (funext fun m ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← hmap_ct m, PMF.bind_map]
    simp [adv', pred', Function.comp_def]
  have hideal_eq :
      ((msgDist.map e).bind fun m' ↦ (uniformOfFintype (AdjoinRoot f × AdjoinRoot f)).bind
        fun c' ↦ (adv' c').map fun g ↦ decide (g = pred' m')) =
      (msgDist.bind fun m ↦
        (uniformOfFintype ((Fin f.natDegree → ZMod 2) × (Fin f.natDegree → ZMod 2))).bind
          fun c ↦ (adv c).map fun g ↦ decide (g = pred m)) := by
    rw [PMF.bind_map]
    refine congrArg (msgDist.bind ·) (funext fun m ↦ ?_)
    dsimp only [Function.comp_def]
    rw [← uniformOfFintype_map_equiv eProd, PMF.bind_map]
    simp [adv', pred', Function.comp_def]
  have hcardF : (Fintype.card (AdjoinRoot f) : ℝ) = (2 : ℝ) ^ f.natDegree := by
    have hc : Fintype.card (AdjoinRoot f) = 2 ^ f.natDegree := by
      calc
        Fintype.card (AdjoinRoot f) = Fintype.card (Fin f.natDegree → ZMod 2) :=
          (Fintype.card_congr e).symm
        _ = 2 ^ f.natDegree := by simp
    exact_mod_cast hc
  have hcardK : (Fintype.card (Fin ℓ → ZMod 2) : ℝ) = (2 : ℝ) ^ ℓ := by
    have hc : Fintype.card (Fin ℓ → ZMod 2) = 2 ^ ℓ := by simp
    exact_mod_cast hc
  have hadv := eseScheme_predicate_advantage_le (keyEmbed_injective hf.ne_zero hℓ)
    (msgDist.map e) pred' adv'
  rw [hreal_eq, hideal_eq, collisionProbability_map_of_injective _ _ e.injective,
    hcardF, hcardK] at hadv
  have hcp : collisionProbability msgDist ≤ (2 : ℝ) ^ (-t) :=
    (le_collisionEntropy_iff msgDist).mp ht
  have hbound :
      (2 : ℝ) ^ f.natDegree * collisionProbability msgDist / (2 : ℝ) ^ ℓ ≤ ε ^ 2 := by
    calc
      (2 : ℝ) ^ f.natDegree * collisionProbability msgDist / (2 : ℝ) ^ ℓ
          ≤ (2 : ℝ) ^ f.natDegree * (2 : ℝ) ^ (-t) / (2 : ℝ) ^ ℓ := by gcongr
      _ ≤ ε ^ 2 := rpow_ratio_le_sq_of_keyLength hε hkey
  calc
    |((msgDist.bind fun m ↦ ((binaryPolyESE f ℓ).ciphertextDist m).bind fun c ↦
        (adv c).map fun g ↦ decide (g = pred m)) true).toReal -
      ((msgDist.bind fun m ↦
        (uniformOfFintype ((Fin f.natDegree → ZMod 2) × (Fin f.natDegree → ZMod 2))).bind
          fun c ↦ (adv c).map fun g ↦ decide (g = pred m)) true).toReal|
        ≤ Real.sqrt (2 * ((2 : ℝ) ^ f.natDegree * collisionProbability msgDist / (2 : ℝ) ^ ℓ)) /
            2 := hadv
    _ ≤ Real.sqrt (2 * ε ^ 2) / 2 := by gcongr
    _ = ε / Real.sqrt 2 := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hε.le]
          have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
          have hsq2_ne : Real.sqrt 2 ≠ 0 := by positivity
          calc
            Real.sqrt 2 * ε / 2 = Real.sqrt 2 * ε / (Real.sqrt 2 * Real.sqrt 2) := by rw [← h2]
            _ = ε / Real.sqrt 2 := by field_simp [hsq2_ne]

/-! ### Multi-chunk encryption hybrid security (`main.tex` §5, lines 570–575) -/

/-- Hybrid / subadditivity inequality for statistical distance of independent product
distributions on `Fin C`: `dist (pi p) (pi q) ≤ ∑ i, dist (p i) (q i)`. -/
theorem dist_pi_le_sum :
    ∀ {C : ℕ} {α : Fin C → Type*} [∀ i, Fintype (α i)] (p q : ∀ i, PMF (α i)),
      dist (pi p) (pi q) ≤ ∑ i : Fin C, dist (p i) (q i)
  | 0, α, _, p, q => by
      have hpq : pi p = pi q := by
        ext x
        simp [pi_apply]
      simp [hpq]
  | C + 1, α, _, p, q => by
      rw [pi_fin_succ_dep p, pi_fin_succ_dep q, Fin.sum_univ_succ]
      let pTail : PMF (∀ i : Fin C, α i.succ) := pi fun i : Fin C ↦ p i.succ
      let qTail : PMF (∀ i : Fin C, α i.succ) := pi fun i : Fin C ↦ q i.succ
      let mid : PMF (∀ i : Fin (C + 1), α i) := (q 0).bind fun x ↦ pTail.map (Fin.cons x)
      have h1 :
          dist ((p 0).bind fun x ↦ pTail.map (Fin.cons x)) mid ≤ dist (p 0) (q 0) :=
        dist_bind_le (p 0) (q 0) (fun x ↦ pTail.map (Fin.cons x))
      have h2 :
          dist mid ((q 0).bind fun x ↦ qTail.map (Fin.cons x)) ≤ dist pTail qTail := by
        have hmap_mid :
            mid = ((q 0).bind fun x ↦ pTail.map (x, ·)).map (fun z ↦ Fin.cons z.1 z.2) := by
          rw [PMF.map_bind]
          refine congrArg ((q 0).bind ·) (funext fun x ↦ ?_)
          rw [PMF.map_comp]
          rfl
        have hmap_q :
            ((q 0).bind fun x ↦ qTail.map (Fin.cons x)) =
              ((q 0).bind fun x ↦ qTail.map (x, ·)).map (fun z ↦ Fin.cons z.1 z.2) := by
          rw [PMF.map_bind]
          refine congrArg ((q 0).bind ·) (funext fun x ↦ ?_)
          rw [PMF.map_comp]
          rfl
        calc
          dist mid ((q 0).bind fun x ↦ qTail.map (Fin.cons x))
              ≤ dist ((q 0).bind fun x ↦ pTail.map (x, ·))
                  ((q 0).bind fun x ↦ qTail.map (x, ·)) := by
                rw [hmap_mid, hmap_q]
                exact dist_map_le _ _ _
          _ = ∑ x, ((q 0) x).toReal * dist pTail qTail := dist_bind_pair (q 0) _ _
          _ = dist pTail qTail := by rw [← Finset.sum_mul, sum_toReal, one_mul]
      have hih := dist_pi_le_sum (fun i : Fin C ↦ p i.succ) (fun i : Fin C ↦ q i.succ)
      calc
        dist ((p 0).bind fun x ↦ pTail.map (Fin.cons x))
            ((q 0).bind fun x ↦ qTail.map (Fin.cons x))
            ≤ dist ((p 0).bind fun x ↦ pTail.map (Fin.cons x)) mid +
                dist mid ((q 0).bind fun x ↦ qTail.map (Fin.cons x)) := dist_triangle _ mid _
        _ ≤ dist (p 0) (q 0) + dist pTail qTail := add_le_add h1 h2
        _ ≤ dist (p 0) (q 0) + ∑ i : Fin C, dist (p i.succ) (q i.succ) := add_le_add le_rfl hih

/-- **Multi-chunk ESE hybrid security** (`main.tex` §5, lines 570–575): encrypting `C` independent
chunks separately with `binaryPolyESE` where each chunk satisfies the Equation (1) key-length
bound yields a joint ciphertext tuple within statistical distance `C * (ε / 2)` of uniform. -/
theorem chunked_binaryPolyESE_dist_le {f : (ZMod 2)[X]} (hf : Irreducible f)
    {C : ℕ} (ℓ : Fin C → ℕ) (hℓ : ∀ i, ℓ i ≤ f.natDegree)
    (msgDists : Fin C → PMF (Fin f.natDegree → ZMod 2))
    {t : Fin C → ℝ} {ε : ℝ} (hε : 0 < ε)
    (ht : ∀ i, t i ≤ collisionEntropy (msgDists i))
    (hkey : ∀ i, eseKeyLength f.natDegree (t i) ε ≤ ℓ i) :
    dist
      (pi fun i ↦ (binaryPolyESE f (ℓ i)).marginalCiphertextDist (msgDists i))
      (uniformOfFintype (Fin C → (Fin f.natDegree → ZMod 2) × (Fin f.natDegree → ZMod 2))) ≤
      (C : ℝ) * (ε / 2) := by
  rw [← pi_uniformOfFintype]
  calc
    dist (pi fun i ↦ (binaryPolyESE f (ℓ i)).marginalCiphertextDist (msgDists i))
        (pi fun _ : Fin C ↦
          uniformOfFintype ((Fin f.natDegree → ZMod 2) × (Fin f.natDegree → ZMod 2)))
        ≤ ∑ i : Fin C,
            dist ((binaryPolyESE f (ℓ i)).marginalCiphertextDist (msgDists i))
              (uniformOfFintype ((Fin f.natDegree → ZMod 2) × (Fin f.natDegree → ZMod 2))) :=
          dist_pi_le_sum _ _
    _ ≤ ∑ _i : Fin C, (ε / 2) :=
          Finset.sum_le_sum fun i _ ↦
            binaryPolyESE_dist_le_of_keyLength hf (hℓ i) (msgDists i) hε (ht i) (hkey i)
    _ = (C : ℝ) * (ε / 2) := by simp

end Papers.arxiv_2404_16857

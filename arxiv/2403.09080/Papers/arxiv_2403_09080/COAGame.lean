module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyam Murthy, Santosh Kumar Upadhyaya,
   Srinivas Vivek, "Ciphertext-Only Attack on a Secure $k$-NN Computation on Cloud",
   arXiv:2403.09080, https://arxiv.org/abs/2403.09080. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_09080/README.md.
-/

public import Cslib.Crypto.Negligible
public import CslibFrontier.Crypto.Game
public import Papers.arxiv_2403_09080.Probability
import CslibFrontier.Crypto.Game.HiddenBit
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Message COA Indistinguishability Game and Insecurity of Sanyashi et al.

This module formalizes the multi-message Ciphertext-Only Attack (COA) indistinguishability game
(Section 3.1, `main.tex:120-143`, citing Katz–Lindell) and proves that the Sanyashi et al.
ASPE-based encryption scheme is **not** COA secure (Section 1.1 `main.tex:68`, Section 3.2
`main.tex:144-255`, Section 4 `main.tex:257-270`, and Section 5 `main.tex:296-299`) of
Shyam Murthy, Santosh Kumar Upadhyaya, and Srinivas Vivek, *Ciphertext-Only Attack on a Secure
$k$-NN Computation on Cloud* (`arXiv:2403.09080`).

All security games, advantages, and negligibility predicates are built directly on upstream
`Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `Cslib.Crypto.Game`, `Cslib.Crypto.Negligible`,
and `CslibFrontier.Crypto.Game.HiddenBit`.

## Main definitions

- `Papers.arxiv_2403_09080.multiEncrypt`: independent multi-message encryption of an `m`-tuple
  under a single secret key of a `Cslib` `EncScheme`.
- `Papers.arxiv_2403_09080.MultiMessageCOAAdversary`, `coaBitGame`, `coaGuessGame`,
  `IsCOASecureAgainst`, `IsCOASecure`: the Katz–Lindell multi-message COA indistinguishability
  game (`main.tex:124-143`).
- `Papers.arxiv_2403_09080.deterministicAlg1Adversary`, `randomAlg1Adversary`,
  `randomDistinctAlg1Adversary`, `rankAttackAdversary`: concrete COA adversaries executing
  Algorithm 1 (`main.tex:221-255`) and the generalized subspace-rank distinguisher.

## Main results

- `Papers.arxiv_2403_09080.coaBitGame_algorithm1_false_eq_pure`: on challenge bit `0`,
  Algorithm 1 outputs `false` (`0`) with probability `1` for every key and nonce distribution.
- `Papers.arxiv_2403_09080.coaGame_deterministicAlg1_of_two_mul_le`: whenever `2ε ≤ d` and
  `3ε ≤ n`, Algorithm 1 achieves exact distinguishing advantage `1` and game win probability `1`
  deterministically (for every key and nonce distribution).
- `Papers.arxiv_2403_09080.coaGame_deterministicAlg1_advantage_ge`: whenever `ε ≤ d` and
  `3ε ≤ n` with uniform finite-set nonces on `S`, Algorithm 1 achieves distinguishing advantage
  at least `1 - (2ε - d) / |S|`.
- `Papers.arxiv_2403_09080.coaGame_randomAlg1_advantage_ge`,
  `Papers.arxiv_2403_09080.coaGame_randomDistinctAlg1_advantage_ge`: for the paper's randomized
  multi-message `b` (`main.tex:153, 260`) when `ε ≤ d`, Algorithm 1 achieves distinguishing
  advantage at least `1 - 2(2ε + 1) / |S|` (and the exact distinct-message ratio bound).
- `Papers.arxiv_2403_09080.coaGame_rankAttack_advantage_ge`: for ALL positive `d, ε ≥ 1`
  (including `d < ε`), `rankAttack` achieves advantage at least `1 - (ε - d) / |S|`.
- `Papers.arxiv_2403_09080.not_isCOASecure_sanyashi_algorithm1_deterministic`,
  `Papers.arxiv_2403_09080.not_isCOASecure_sanyashi_algorithm1_random`,
  `Papers.arxiv_2403_09080.not_isCOASecure_sanyashi_all_params`: asymptotic refutation of
  multi-message COA security under `Cslib.Crypto.Negligible`.
- `Papers.arxiv_2403_09080.section4_benchmark_nonvacuity_d8`,
  `Papers.arxiv_2403_09080.section4_benchmark_nonvacuity_d16`,
  `Papers.arxiv_2403_09080.asymptotic_nonvacuity_real`: concrete intended-domain instantiations
  over `ℝ` matching Section 4 (`d = 8, 16`, `c = ε = 5`, `n = η`).
-/

public section

namespace Papers.arxiv_2403_09080

open Cslib.Crypto Cslib.Crypto.Protocols.PerfectSecrecy Cslib.Probability
open scoped ENNReal NNReal

section MultiMessageCOA

/-- Independent `m`-fold draw from a probability mass function `μ : PMF α`. -/
noncomputable def iidTuplePMF {α : Type*} (μ : PMF α) : (m : ℕ) → PMF (Fin m → α)
  | 0 => PMF.pure Fin.elim0
  | m + 1 => μ.bind fun x₀ ↦ (iidTuplePMF μ m).map (Fin.cons x₀)

/-- Independent multi-message encryption of an `m`-tuple `msgs : Fin m → M` under a single key
`k : K` of a private-key encryption scheme `scheme` (`main.tex:129, 148`). -/
noncomputable def multiEncrypt {M K C : Type*} (scheme : EncScheme M K C) :
    (m : ℕ) → K → (Fin m → M) → PMF (Fin m → C)
  | 0, _, _ => PMF.pure Fin.elim0
  | m + 1, k, msgs =>
      (scheme.enc k (msgs 0)).bind fun c₀ ↦
        (multiEncrypt scheme m k (msgs ∘ Fin.succ)).map (Fin.cons c₀)

/-- Encrypting the empty `0`-tuple returns the deterministic empty ciphertext tuple. -/
@[simp]
theorem multiEncrypt_zero {M K C : Type*} (scheme : EncScheme M K C)
    (k : K) (msgs : Fin 0 → M) :
    multiEncrypt scheme 0 k msgs = PMF.pure Fin.elim0 := by
  rfl

/-- Recursive step of `multiEncrypt`: encrypt the head independently of the tail. -/
@[simp]
theorem multiEncrypt_succ {M K C : Type*} (scheme : EncScheme M K C)
    (m : ℕ) (k : K) (msgs : Fin (m + 1) → M) :
    multiEncrypt scheme (m + 1) k msgs =
      (scheme.enc k (msgs 0)).bind fun c₀ ↦
        (multiEncrypt scheme m k (msgs ∘ Fin.succ)).map (Fin.cons c₀) := by
  rfl

/-- A multi-message ciphertext-only attack (COA) adversary against a private-key encryption scheme
with message space `M`, ciphertext space `C`, and multi-message length `m`
(Section 3.1, `main.tex:124-133`). -/
@[ext]
structure MultiMessageCOAAdversary (M C : Type*) (m : ℕ) where
  /-- Stage 1: choose (possibly randomly) two multi-messages `(a, b)` of length `m`. -/
  choose : PMF ((Fin m → M) × (Fin m → M))
  /-- Stage 2: given `m` ciphertexts, output a guess bit `b' ∈ {false, true}` (`{0, 1}`). -/
  guess : (Fin m → C) → PMF Bool

/-- Left-or-right multi-message COA game with fixed challenge bit `b` (`false` encrypts `a`,
`true` encrypts `b`; Section 3.1, `main.tex:126-133`). -/
noncomputable def coaBitGame {M K C : Type*} (scheme : EncScheme M K C) (m : ℕ)
    (A : MultiMessageCOAAdversary M C m) (b : Bool) : Game :=
  A.choose.bind fun ab ↦
    scheme.gen.bind fun k ↦
      (multiEncrypt scheme m k (if b then ab.2 else ab.1)).bind A.guess

/-- On challenge bit `false` (`0`), `coaBitGame` encrypts the first multi-message `ab.1`. -/
theorem coaBitGame_false {M K C : Type*} (scheme : EncScheme M K C) (m : ℕ)
    (A : MultiMessageCOAAdversary M C m) :
    coaBitGame scheme m A false =
      A.choose.bind fun ab ↦ scheme.gen.bind fun k ↦ (multiEncrypt scheme m k ab.1).bind A.guess :=
  by simp [coaBitGame]

/-- On challenge bit `true` (`1`), `coaBitGame` encrypts the second multi-message `ab.2`. -/
theorem coaBitGame_true {M K C : Type*} (scheme : EncScheme M K C) (m : ℕ)
    (A : MultiMessageCOAAdversary M C m) :
    coaBitGame scheme m A true =
      A.choose.bind fun ab ↦ scheme.gen.bind fun k ↦ (multiEncrypt scheme m k ab.2).bind A.guess :=
  by simp [coaBitGame]

/-- Hidden-bit multi-message COA indistinguishability game (`main.tex:126-142`): sample a uniform
challenge bit `b ∈ {0, 1}`, run `coaBitGame scheme m A b`, and output `true` iff `b' = b`. -/
noncomputable def coaGuessGame {M K C : Type*} (scheme : EncScheme M K C) (m : ℕ)
    (A : MultiMessageCOAAdversary M C m) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b ↦
    (coaBitGame scheme m A b).map fun b' ↦ (b' == b)

/-- Express the winning probability `Pr[b' = b]` of `coaGuessGame` in terms of the two challenge-bit
games via `Cslib.Crypto.Game.succProbability_uniform_bool_beq`. -/
theorem succProbability_coaGuessGame {M K C : Type*} (scheme : EncScheme M K C) (m : ℕ)
    (A : MultiMessageCOAAdversary M C m) :
    (Game.succProbability (coaGuessGame scheme m A) : ℝ) =
      (1 - (Game.succProbability (coaBitGame scheme m A false) : ℝ) +
        (Game.succProbability (coaBitGame scheme m A true) : ℝ)) / 2 :=
  Game.succProbability_uniform_bool_beq (coaBitGame scheme m A)

/-- The distinguishing advantage between `coaBitGame ... false` and `coaBitGame ... true` is twice
the guessing advantage of `coaGuessGame` over `1 / 2`. -/
theorem advantage_coaBitGame_eq_two_mul_guessingAdvantage {M K C : Type*}
    (scheme : EncScheme M K C) (m : ℕ) (A : MultiMessageCOAAdversary M C m) :
    Game.advantage (coaBitGame scheme m A false) (coaBitGame scheme m A true) =
      2 * Game.guessingAdvantage (coaGuessGame scheme m A) :=
  Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq (coaBitGame scheme m A)

/-- A family of private-key encryption schemes is COA secure against an adversary family `A` if
there exists a negligible function `negl` (`Cslib.Crypto.Negligible`) such that
`Pr[b' = b] ≤ 1/2 + negl(n)` for all `n` (`main.tex:142`). -/
def IsCOASecureAgainst {M K C : ℕ → Type*} (scheme : ∀ n, EncScheme (M n) (K n) (C n))
    (msgLen : ℕ → ℕ) (A : ∀ n, MultiMessageCOAAdversary (M n) (C n) (msgLen n)) : Prop :=
  ∃ negl : ℕ → ℝ≥0, Negligible negl ∧
    ∀ n, (Game.succProbability (coaGuessGame (scheme n) (msgLen n) (A n)) : ℝ) ≤
      1 / 2 + (negl n : ℝ)

/-- Characterization of `IsCOASecureAgainst`. -/
theorem isCOASecureAgainst_iff {M K C : ℕ → Type*} {scheme : ∀ n, EncScheme (M n) (K n) (C n)}
    {msgLen : ℕ → ℕ} {A : ∀ n, MultiMessageCOAAdversary (M n) (C n) (msgLen n)} :
    IsCOASecureAgainst scheme msgLen A ↔
      ∃ negl : ℕ → ℝ≥0, Negligible negl ∧
        ∀ n, (Game.succProbability (coaGuessGame (scheme n) (msgLen n) (A n)) : ℝ) ≤
          1 / 2 + (negl n : ℝ) :=
  Iff.rfl

/-- A family of private-key encryption schemes is multi-message COA secure if it is COA secure
against every adversary family (`main.tex:142`). -/
def IsCOASecure {M K C : ℕ → Type*} (scheme : ∀ n, EncScheme (M n) (K n) (C n))
    (msgLen : ℕ → ℕ) : Prop :=
  ∀ A : ∀ n, MultiMessageCOAAdversary (M n) (C n) (msgLen n),
    IsCOASecureAgainst scheme msgLen A

/-- Characterization of `IsCOASecure`. -/
theorem isCOASecure_iff {M K C : ℕ → Type*} {scheme : ∀ n, EncScheme (M n) (K n) (C n)}
    {msgLen : ℕ → ℕ} :
    IsCOASecure scheme msgLen ↔
      ∀ A : ∀ n, MultiMessageCOAAdversary (M n) (C n) (msgLen n),
        IsCOASecureAgainst scheme msgLen A :=
  Iff.rfl

/-- If an adversary family eventually wins `coaGuessGame` with probability at least `1 / 2 + c` for
some constant `c > 0`, then the scheme is not COA secure against `A` (and hence not COA secure). -/
theorem not_isCOASecureAgainst_of_eventually_ge {M K C : ℕ → Type*}
    {scheme : ∀ n, EncScheme (M n) (K n) (C n)} {msgLen : ℕ → ℕ}
    {A : ∀ n, MultiMessageCOAAdversary (M n) (C n) (msgLen n)}
    {c : ℝ} (hc : 0 < c)
    (hwin : ∀ᶠ n in Filter.atTop,
      1 / 2 + c ≤ (Game.succProbability (coaGuessGame (scheme n) (msgLen n) (A n)) : ℝ)) :
    ¬ IsCOASecureAgainst scheme msgLen A := by
  rintro ⟨negl, hnegl, hbound⟩
  let cNN : ℝ≥0 := ⟨c, hc.le⟩
  have hcNN : (0 : ℝ≥0) < cNN := by exact_mod_cast hc
  rcases (negligible_iff negl).mp hnegl 0 cNN hcNN with ⟨m₀, hm₀⟩
  rcases (Filter.eventually_atTop.mp hwin) with ⟨m₁, hm₁⟩
  let n := max m₀ m₁
  have h1 : 1 / 2 + c ≤ (Game.succProbability (coaGuessGame (scheme n) (msgLen n) (A n)) : ℝ) :=
    hm₁ n (le_max_right _ _)
  have h2 : (Game.succProbability (coaGuessGame (scheme n) (msgLen n) (A n)) : ℝ) ≤
      1 / 2 + (negl n : ℝ) := hbound n
  have h3 : (negl n : ℝ) < c := by
    have hlt := hm₀ n (le_max_left _ _)
    simp only [pow_zero, one_mul] at hlt
    exact_mod_cast hlt
  linarith

end MultiMessageCOA

section PMFBridges

/-- Multi-message encryption under `sanyashiEncScheme` equals mapping `encryptMultiDet` over
`m` independent draws from `nonceDist`. -/
theorem multiEncrypt_sanyashiEncScheme {K : Type*} [Field K] [NeZero (2 : K)]
    {d c ε : ℕ} (keyGen : PMF (SecretKey K d c ε)) (nonceDist : PMF (Fin ε → K))
    (m : ℕ) (key : SecretKey K d c ε) (msgs : Fin m → Fin d → K) :
    multiEncrypt (sanyashiEncScheme keyGen nonceDist) m key msgs =
      (iidTuplePMF nonceDist m).map (encryptMultiDet key msgs) := by
  induction m with
  | zero =>
      simp only [multiEncrypt, iidTuplePMF, PMF.map, PMF.pure_bind]
      congr 1
      funext i
      exact Fin.elim0 i
  | succ m ih =>
      simp only [multiEncrypt, iidTuplePMF, sanyashiEncScheme_enc, ih, PMF.bind_map,
        PMF.map_bind]
      congr 1
      funext z₀
      dsimp only [Function.comp_apply]
      rw [PMF.map_comp, PMF.map_comp]
      congr 1
      funext zs
      ext i j
      refine Fin.cases ?_ (fun r ↦ ?_) i
      · simp
      · simp

/-- `m` independent uniform draws from `vecFinset S ε` equal the single uniform draw from
`tupleVecFinset S m ε`. -/
theorem iidTuplePMF_uniformVecPMF {K : Type*} (S : Finset K) (hS : S.Nonempty) (m ε : ℕ) :
    iidTuplePMF (uniformVecPMF S hS ε) m =
      PMF.uniformOfFinset (tupleVecFinset S m ε) (tupleVecFinset_nonempty hS m ε) := by
  classical
  induction m with
  | zero =>
      ext f
      have hf : f = Fin.elim0 := by ext i; exact Fin.elim0 i
      subst hf
      have hcard : (tupleVecFinset S 0 ε).card = 1 := by simp
      have hmem : (Fin.elim0 : Fin 0 → Fin ε → K) ∈ tupleVecFinset S 0 ε :=
        mem_tupleVecFinset.mpr fun i ↦ Fin.elim0 i
      simp [iidTuplePMF, PMF.uniformOfFinset_apply, hmem, hcard]
  | succ m ih =>
      ext f
      rw [iidTuplePMF, ih]
      simp only [PMF.bind_apply, PMF.map_apply, uniformVecPMF_eq, PMF.uniformOfFinset_apply]
      trans
        ((if f 0 ∈ vecFinset S ε then ((vecFinset S ε).card : ℝ≥0∞)⁻¹ else 0) *
          (if (f ∘ Fin.succ) ∈ tupleVecFinset S m ε then
            ((tupleVecFinset S m ε).card : ℝ≥0∞)⁻¹ else 0))
      · rw [tsum_eq_single (f 0)]
        · refine congrArg₂ (· * ·) (by by_cases h : f 0 ∈ vecFinset S ε <;> simp [h]) ?_
          rw [tsum_eq_single (f ∘ Fin.succ)]
          · have hcons : f = Fin.cons (f 0) (f ∘ Fin.succ) := (Fin.cons_self_tail f).symm
            simp only [eq_true hcons, ↓reduceIte]
            by_cases h : (f ∘ Fin.succ) ∈ tupleVecFinset S m ε <;> simp [h]
          · intro zs hzs
            have hne : f ≠ Fin.cons (f 0) zs := by
              intro h
              apply hzs
              ext i j
              have := congrFun (congrFun h i.succ) j
              simpa using this.symm
            simp only [hne, ↓reduceIte]
        · intro x₀ hx₀
          have hzero : ∀ zs : Fin m → Fin ε → K, f ≠ Fin.cons x₀ zs := by
            intro zs h
            apply hx₀
            have := congrFun h 0
            simpa using this.symm
          simp [hzero]
      · have hmem_iff : f ∈ tupleVecFinset S (m + 1) ε ↔
            f 0 ∈ vecFinset S ε ∧ (f ∘ Fin.succ) ∈ tupleVecFinset S m ε := by
          simp only [mem_tupleVecFinset, Function.comp_apply]
          constructor
          · intro h; exact ⟨h 0, fun i ↦ h i.succ⟩
          · rintro ⟨h0, hs⟩ i
            exact Fin.cases h0 hs i
        by_cases hf : f ∈ tupleVecFinset S (m + 1) ε
        · have hboth := hmem_iff.mp hf
          simp only [hf, hboth.1, hboth.2, ↓reduceIte, card_vecFinset, card_tupleVecFinset]
          have hpos1 : ((S.card ^ ε : ℕ) : ℝ≥0∞) ≠ 0 := by
            exact_mod_cast (pow_pos hS.card_pos ε).ne'
          rw [← ENNReal.mul_inv (Or.inl hpos1) (Or.inl (ENNReal.natCast_ne_top _))]
          congr 1
          norm_cast
          rw [← pow_add]
          congr 1
          ring
        · simp only [hf, ↓reduceIte]
          by_cases h0 : f 0 ∈ vecFinset S ε
          · have hnot : (f ∘ Fin.succ) ∉ tupleVecFinset S m ε := fun hs ↦ hf (hmem_iff.mpr ⟨h0, hs⟩)
            simp [h0, hnot]
          · simp [h0]

/-- Product of two uniform finite-set PMFs equals the uniform PMF on the Cartesian product. -/
private theorem uniformOfFinset_bind_uniformOfFinset {α β : Type*}
    (A : Finset α) (hA : A.Nonempty) (B : Finset β) (hB : B.Nonempty) :
    ((PMF.uniformOfFinset A hA).bind fun a ↦
        (PMF.uniformOfFinset B hB).map fun b ↦ (a, b)) =
      PMF.uniformOfFinset (A ×ˢ B) (hA.product hB) := by
  classical
  ext ⟨a, b⟩
  simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFinset_apply, Finset.mem_product,
    Finset.card_product]
  rw [tsum_eq_single a]
  · rw [tsum_eq_single b]
    · by_cases ha : a ∈ A <;> by_cases hb : b ∈ B
      · simp only [ha, hb, and_self, ↓reduceIte, Nat.cast_mul]
        have hA0 : (A.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
        rw [ENNReal.mul_inv (Or.inl hA0) (Or.inl (ENNReal.natCast_ne_top _))]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    · intro b' hb'; simp [Ne.symm hb']
  · intro a' ha'
    have hzero : ∀ b' : β, ¬ (a, b) = (a', b') := fun _ h ↦ ha' (Prod.mk.inj h).1.symm
    simp [hzero]

/-- Success probability of a deterministic Boolean test `f : α → Bool` on `PMF.uniformOfFinset`. -/
private theorem succProbability_uniformOfFinset_map {α : Type*}
    (A : Finset α) (hA : A.Nonempty) (f : α → Bool) :
    (Game.succProbability ((PMF.uniformOfFinset A hA).map f) : ℝ) =
      ((A.filter fun x ↦ f x = true).card : ℝ) / (A.card : ℝ) := by
  classical
  have happly : ((PMF.uniformOfFinset A hA).map f) true =
      ((A.filter fun x ↦ f x = true).card : ℝ≥0∞) * (A.card : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_sum (s := A)]
    · trans (∑ a ∈ A, if f a = true then (A.card : ℝ≥0∞)⁻¹ else 0)
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        by_cases h : f a = true <;> simp [PMF.uniformOfFinset_apply, ha, h]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    · intro a ha
      simp [PMF.uniformOfFinset_apply, ha]
  change (((PMF.uniformOfFinset A hA).map f) true).toReal = _
  rw [happly, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Lower bound on `succProbability` of a deterministic test `f` on `PMF.uniformOfFinset A`
obtained from an upper bound on the cardinality of a `bad` subset outside which `f = true`. -/
private theorem one_sub_le_succProbability_uniformOfFinset_map {α : Type*}
    (A : Finset α) (hA : A.Nonempty) (f : α → Bool) (bad : Finset α)
    (himp : ∀ x ∈ A, x ∉ bad → f x = true)
    {B : ℝ} (hbad : (bad.card : ℝ) ≤ B * (A.card : ℝ)) :
    1 - B ≤ (Game.succProbability ((PMF.uniformOfFinset A hA).map f) : ℝ) := by
  let _ := Classical.decEq α
  rw [succProbability_uniformOfFinset_map]
  have hpos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hpart : (A.filter fun x ↦ f x = true).card + bad.card ≥ A.card := by
    have hsub : A ⊆ (A.filter fun x ↦ f x = true) ∪ bad := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_filter]
      by_cases hbx : x ∈ bad
      · exact Or.inr hbx
      · exact Or.inl ⟨hx, himp x hx hbx⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpartR : (A.card : ℝ) ≤ ((A.filter fun x ↦ f x = true).card : ℝ) +
      (bad.card : ℝ) := by exact_mod_cast hpart
  rw [le_div_iff₀ hpos]
  nlinarith

end PMFBridges

section SanyashiAdversaries

/-- Deterministic COA adversary running **Algorithm 1** (`main.tex:221-255`) on the message pair
`(a, b) = (zeroMultiMessage, canonicalDistinctMultiMsg)`. -/
noncomputable def deterministicAlg1Adversary (K : Type*) [Field K] (d c ε n : ℕ)
    (h3 : 3 * ε ≤ n) :
    MultiMessageCOAAdversary (Fin d → K) (Fin (eta d c ε) → K) (n + 1) where
  choose := PMF.pure (zeroMultiMessage K d (n + 1), canonicalDistinctMultiMsg K d (n + 1))
  guess ct := PMF.pure (algorithm1 ct h3)

/-- Randomized COA adversary matching Section 3.2 & Section 4 (`main.tex:153, 260`): submits
`a = zeroMultiMessage` and `b` drawn uniformly from `(S^d)^{n+1}`, then runs **Algorithm 1**. -/
noncomputable def randomAlg1Adversary {K : Type*} [Field K] (S : Finset K) (hS : S.Nonempty)
    (d c ε n : ℕ) (h3 : 3 * ε ≤ n) :
    MultiMessageCOAAdversary (Fin d → K) (Fin (eta d c ε) → K) (n + 1) where
  choose := (PMF.uniformOfFinset (tupleVecFinset S (n + 1) d)
      (tupleVecFinset_nonempty hS (n + 1) d)).map fun b ↦
    (zeroMultiMessage K d (n + 1), b)
  guess ct := PMF.pure (algorithm1 ct h3)

/-- Randomized pairwise-distinct COA adversary matching literal `main.tex:153` ("elements drawn
randomly ..., such that every `b_i` is distinct from one another"): submits `a = zeroMultiMessage`
and `b` drawn uniformly from `distinctMsgFinset S (n + 1) d`, then runs **Algorithm 1**. -/
noncomputable def randomDistinctAlg1Adversary {K : Type*} [Field K] (S : Finset K) {d c ε n : ℕ}
    (hdist : n + 1 ≤ S.card ^ d) (h3 : 3 * ε ≤ n) :
    MultiMessageCOAAdversary (Fin d → K) (Fin (eta d c ε) → K) (n + 1) where
  choose := (PMF.uniformOfFinset (distinctMsgFinset S (n + 1) d)
      (distinctMsgFinset_nonempty hdist)).map fun b ↦
    (zeroMultiMessage K d (n + 1), b)
  guess ct := PMF.pure (algorithm1 ct h3)

/-- Deterministic COA adversary running the generalized subspace-rank distinguisher `rankAttack` on
`(a, b) = (zeroMultiMessage, canonicalDistinctMultiMsg)` (works for ALL positive `d, ε ≥ 1`,
including `d < ε`). -/
noncomputable def rankAttackAdversary (K : Type*) [Field K] (d c ε n : ℕ) :
    MultiMessageCOAAdversary (Fin d → K) (Fin (eta d c ε) → K) (n + 1) where
  choose := PMF.pure (zeroMultiMessage K d (n + 1), canonicalDistinctMultiMsg K d (n + 1))
  guess ct := PMF.pure (rankAttack ct)

/-- When a COA adversary outputs `false` with probability `1` on challenge bit `0`, its
distinguishing advantage equals its `b = 1` output-`true` probability `p₁`, and its `coaGuessGame`
win probability equals `(1 + p₁) / 2`. -/
private theorem coaAdvantage_and_guess_of_false_pure {M K C : Type*}
    {scheme : EncScheme M K C} {m : ℕ} {A : MultiMessageCOAAdversary M C m}
    (hfalse : coaBitGame scheme m A false = PMF.pure false)
    {p : ℝ} (hst : p ≤ (Game.succProbability (coaBitGame scheme m A true) : ℝ)) :
    p ≤ (Game.advantage (coaBitGame scheme m A false) (coaBitGame scheme m A true) : ℝ) ∧
      (1 + p) / 2 ≤ (Game.succProbability (coaGuessGame scheme m A) : ℝ) := by
  have hsf : Game.succProbability (coaBitGame scheme m A false) = 0 := by
    rw [hfalse]; simp [Game.succProbability]
  have hadv : (Game.advantage (coaBitGame scheme m A false)
      (coaBitGame scheme m A true) : ℝ) =
      (Game.succProbability (coaBitGame scheme m A true) : ℝ) := by
    rw [Game.coe_advantage, hsf, NNReal.coe_zero, zero_sub, abs_neg,
      abs_of_nonneg (NNReal.coe_nonneg _)]
  have hguess : (Game.succProbability (coaGuessGame scheme m A) : ℝ) =
      (1 + (Game.succProbability (coaBitGame scheme m A true) : ℝ)) / 2 := by
    rw [succProbability_coaGuessGame, hsf, NNReal.coe_zero, sub_zero]
  exact ⟨by linarith, by linarith⟩

variable {K : Type*} [Field K]

/-- **Exact `b = 0` game law for Algorithm 1**: for ANY adversary whose `a = zeroMultiMessage` and
whose distinguisher is `algorithm1`, ANY key distribution `keyGen`, and ANY nonce distribution
`nonceDist`, `coaBitGame ... false` equals `PMF.pure false` (returns `0` with probability `1`). -/
theorem coaBitGame_algorithm1_false_eq_pure [NeZero (2 : K)] {d c ε n : ℕ}
    (keyGen : PMF (SecretKey K d c ε)) (nonceDist : PMF (Fin ε → K))
    (h3 : 3 * ε ≤ n) (A : MultiMessageCOAAdversary (Fin d → K) (Fin (eta d c ε) → K) (n + 1))
    (ha : ∀ ab ∈ A.choose.support, ab.1 = zeroMultiMessage K d (n + 1))
    (hguess : ∀ ct, A.guess ct = PMF.pure (algorithm1 ct h3)) :
    coaBitGame (sanyashiEncScheme keyGen nonceDist) (n + 1) A false = PMF.pure false := by
  have hconst : ∀ ab ∈ A.choose.support,
      (keyGen.bind fun k ↦
        (multiEncrypt (sanyashiEncScheme keyGen nonceDist) (n + 1) k ab.1).bind A.guess) =
        PMF.pure false := by
    intro ab hab
    rw [ha ab hab]
    have hinner : ∀ k : SecretKey K d c ε,
        ((multiEncrypt (sanyashiEncScheme keyGen nonceDist) (n + 1) k
          (zeroMultiMessage K d (n + 1))).bind A.guess) = PMF.pure false := by
      intro k
      rw [multiEncrypt_sanyashiEncScheme, PMF.bind_map]
      have hfun : (A.guess ∘ encryptMultiDet k (zeroMultiMessage K d (n + 1))) =
          fun _ ↦ PMF.pure false := by
        funext z
        simp only [Function.comp_apply, hguess, algorithm1_zeroMultiMessage]
      rw [hfun, PMF.bind_const]
    simp only [hinner, PMF.bind_const]
  simp only [coaBitGame, Bool.false_eq_true, ↓reduceIte, sanyashiEncScheme_gen]
  calc A.choose.bind (fun ab ↦
        keyGen.bind fun k ↦
          (multiEncrypt (sanyashiEncScheme keyGen nonceDist) (n + 1) k ab.1).bind A.guess)
      = A.choose.bind (fun _ ↦ PMF.pure false) := by
          ext x
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_congr fun ab ↦ ?_
          by_cases hab : ab ∈ A.choose.support
          · rw [hconst ab hab]
          · rw [PMF.mem_support_iff, not_not] at hab
            simp [hab]
    _ = PMF.pure false := PMF.bind_const _ _

/-- **Exact `b = 0` game law for `rankAttackAdversary`**: `coaBitGame ... false = PMF.pure false`
for every key distribution and every nonce distribution. -/
theorem coaBitGame_rankAttack_false_eq_pure [NeZero (2 : K)] {d c ε n : ℕ}
    (keyGen : PMF (SecretKey K d c ε)) (nonceDist : PMF (Fin ε → K)) :
    coaBitGame (sanyashiEncScheme keyGen nonceDist) (n + 1)
      (rankAttackAdversary K d c ε n) false = PMF.pure false := by
  simp only [coaBitGame, rankAttackAdversary, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
    sanyashiEncScheme_gen, multiEncrypt_sanyashiEncScheme, PMF.bind_map]
  have hinner : ∀ k : SecretKey K d c ε,
      ((iidTuplePMF nonceDist (n + 1)).bind
        ((fun ct ↦ PMF.pure (rankAttack ct)) ∘
          encryptMultiDet k (zeroMultiMessage K d (n + 1)))) = PMF.pure false := by
    intro k
    have hfun : ((fun ct ↦ PMF.pure (rankAttack ct)) ∘
        encryptMultiDet k (zeroMultiMessage K d (n + 1))) = fun _ ↦ PMF.pure false := by
      funext z
      simp only [Function.comp_apply, rankAttack_zeroMultiMessage]
    rw [hfun, PMF.bind_const]
  simp only [hinner, PMF.bind_const]

/-- **Deterministic perfect COA break (`2 * ε ≤ d`)**: whenever `1 ≤ d`, `1 ≤ ε`, `2 * ε ≤ d`, and
`3 * ε ≤ n`, `deterministicAlg1Adversary` achieves **exact distinguishing advantage `1`** and
**exact win probability `1`** (`guessingAdvantage = 1 / 2`) against `sanyashiEncScheme` for EVERY
key distribution and EVERY nonce distribution (covering Section 4's `d ∈ {16, 32, 64, 128, 100}`
at `ε = 5`). -/
theorem coaGame_deterministicAlg1_of_two_mul_le [NeZero (2 : K)] {d c ε n : ℕ}
    (hd : 1 ≤ d) (hε : 1 ≤ ε) (h2ε : 2 * ε ≤ d) (h3 : 3 * ε ≤ n)
    (keyGen : PMF (SecretKey K d c ε)) (nonceDist : PMF (Fin ε → K)) :
    Game.advantage
        (coaBitGame (sanyashiEncScheme keyGen nonceDist) (n + 1)
          (deterministicAlg1Adversary K d c ε n h3) false)
        (coaBitGame (sanyashiEncScheme keyGen nonceDist) (n + 1)
          (deterministicAlg1Adversary K d c ε n h3) true) = 1 ∧
      Game.succProbability
        (coaGuessGame (sanyashiEncScheme keyGen nonceDist) (n + 1)
          (deterministicAlg1Adversary K d c ε n h3)) = 1 ∧
      Game.guessingAdvantage
        (coaGuessGame (sanyashiEncScheme keyGen nonceDist) (n + 1)
          (deterministicAlg1Adversary K d c ε n h3)) = 1 / 2 := by
  let S := sanyashiEncScheme keyGen nonceDist
  let A := deterministicAlg1Adversary K d c ε n h3
  have hfalse : coaBitGame S (n + 1) A false = PMF.pure false :=
    coaBitGame_algorithm1_false_eq_pure keyGen nonceDist h3 A
      (fun ab hab ↦ by
        simp only [A, deterministicAlg1Adversary, PMF.mem_support_pure_iff] at hab
        rw [hab]) (fun _ ↦ rfl)
  have htrue : coaBitGame S (n + 1) A true = PMF.pure true := by
    simp only [coaBitGame, S, A, deterministicAlg1Adversary, ↓reduceIte, PMF.pure_bind,
      sanyashiEncScheme_gen, multiEncrypt_sanyashiEncScheme, PMF.bind_map]
    have hinner : ∀ k : SecretKey K d c ε,
        ((iidTuplePMF nonceDist (n + 1)).bind
          ((fun ct ↦ PMF.pure (algorithm1 ct h3)) ∘
            encryptMultiDet k (canonicalDistinctMultiMsg K d (n + 1)))) = PMF.pure true := by
      intro k
      have hfun : ((fun ct ↦ PMF.pure (algorithm1 ct h3)) ∘
          encryptMultiDet k (canonicalDistinctMultiMsg K d (n + 1))) = fun _ ↦ PMF.pure true := by
        funext z
        simp only [Function.comp_apply,
          algorithm1_canonicalDistinctMultiMsg_of_two_mul_le hd hε h2ε h3]
      rw [hfun, PMF.bind_const]
    simp only [hinner, PMF.bind_const]
  have hsf : Game.succProbability (coaBitGame S (n + 1) A false) = 0 := by
    rw [hfalse]; simp [Game.succProbability]
  have hst : Game.succProbability (coaBitGame S (n + 1) A true) = 1 := by
    rw [htrue]; simp [Game.succProbability]
  have hadv : Game.advantage (coaBitGame S (n + 1) A false) (coaBitGame S (n + 1) A true) = 1 := by
    apply NNReal.coe_injective
    rw [Game.coe_advantage, hsf, hst]
    norm_num
  have hguess : Game.succProbability (coaGuessGame S (n + 1) A) = 1 := by
    apply NNReal.coe_injective
    rw [succProbability_coaGuessGame, hsf, hst]
    norm_num
  have hgadv : Game.guessingAdvantage (coaGuessGame S (n + 1) A) = 1 / 2 := by
    apply NNReal.coe_injective
    rw [Game.coe_guessingAdvantage, hguess]
    norm_num
  exact ⟨hadv, hguess, hgadv⟩

/-- **Quantitative COA advantage bound for Algorithm 1 on `canonicalDistinctMultiMsg` (`ε ≤ d`)**:
under uniform finite-set nonces on `S` (matching `main.tex:83`) and ANY key distribution `keyGen`,
Algorithm 1 distinguishes with advantage at least `1 - (2ε - d) / |S|` and wins `coaGuessGame`
with probability at least `1 - (2ε - d) / (2 |S|)` (covering Section 4's `d = 8, ε = 5` as well
as all `d ≥ ε`). -/
theorem coaGame_deterministicAlg1_advantage_ge [NeZero (2 : K)] {d c ε n : ℕ}
    (hd : 1 ≤ d) (hε : 1 ≤ ε) (hεd : ε ≤ d) (h3 : 3 * ε ≤ n)
    (S : Finset K) (hS : S.Nonempty) (keyGen : PMF (SecretKey K d c ε)) :
    1 - ((2 * ε - d : ℕ) : ℝ) / (S.card : ℝ) ≤
        (Game.advantage
          (coaBitGame (sanyashiEncScheme keyGen (uniformVecPMF S hS ε)) (n + 1)
            (deterministicAlg1Adversary K d c ε n h3) false)
          (coaBitGame (sanyashiEncScheme keyGen (uniformVecPMF S hS ε)) (n + 1)
            (deterministicAlg1Adversary K d c ε n h3) true) : ℝ) ∧
      1 - ((2 * ε - d : ℕ) : ℝ) / (2 * (S.card : ℝ)) ≤
        (Game.succProbability
          (coaGuessGame (sanyashiEncScheme keyGen (uniformVecPMF S hS ε)) (n + 1)
            (deterministicAlg1Adversary K d c ε n h3)) : ℝ) := by
  classical
  let sch := sanyashiEncScheme keyGen (uniformVecPMF S hS ε)
  let A := deterministicAlg1Adversary K d c ε n h3
  have hfalse : coaBitGame sch (n + 1) A false = PMF.pure false :=
    coaBitGame_algorithm1_false_eq_pure keyGen (uniformVecPMF S hS ε) h3 A
      (fun ab hab ↦ by
        simp only [A, deterministicAlg1Adversary, PMF.mem_support_pure_iff] at hab
        rw [hab]) (fun _ ↦ rfl)
  let key₀ : SecretKey K d c ε := ⟨0, 1, 0⟩
  have htrue_eq : coaBitGame sch (n + 1) A true =
      (PMF.uniformOfFinset (tupleVecFinset S (n + 1) ε) (tupleVecFinset_nonempty hS (n + 1) ε)).map
        fun z ↦ algorithm1 (encryptMultiDet key₀ (canonicalDistinctMultiMsg K d (n + 1)) z) h3 := by
    simp only [coaBitGame, sch, A, deterministicAlg1Adversary, ↓reduceIte, PMF.pure_bind,
      sanyashiEncScheme_gen, multiEncrypt_sanyashiEncScheme, iidTuplePMF_uniformVecPMF,
      PMF.bind_map]
    have hkey : ∀ k : SecretKey K d c ε,
        ((PMF.uniformOfFinset (tupleVecFinset S (n + 1) ε)
            (tupleVecFinset_nonempty hS (n + 1) ε)).bind
          ((fun ct ↦ PMF.pure (algorithm1 ct h3)) ∘
            encryptMultiDet k (canonicalDistinctMultiMsg K d (n + 1)))) =
        (PMF.uniformOfFinset (tupleVecFinset S (n + 1) ε)
            (tupleVecFinset_nonempty hS (n + 1) ε)).map fun z ↦
          algorithm1 (encryptMultiDet key₀ (canonicalDistinctMultiMsg K d (n + 1)) z) h3 := by
      intro k
      rw [PMF.map]
      congr 1
      funext z
      simp only [Function.comp_apply]
      rw [algorithm1_encryptMultiDet_key_indep k key₀]
    simp only [hkey, PMF.bind_const]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hcnt := card_dependent_fixedMsg_firstDiffs_le (K := K) (d := d) (ε := ε) (n := n)
    (k := 2 * ε + 1) hd (by omega) (by omega) S
  have hsub_eq : 2 * ε + 1 - (d + 1) = 2 * ε - d := by omega
  rw [hsub_eq] at hcnt
  have hbad :
      (((tupleVecFinset S (n + 1) ε).filter fun z ↦
        ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
          activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) z ⟨i.val, by omega⟩)).card : ℝ) ≤
      (((2 * ε - d : ℕ) : ℝ) / (S.card : ℝ)) * ((tupleVecFinset S (n + 1) ε).card : ℝ) := by
    rw [card_tupleVecFinset, div_mul_eq_mul_div, le_div_iff₀ hSpos]
    exact_mod_cast hcnt
  have hst : 1 - ((2 * ε - d : ℕ) : ℝ) / (S.card : ℝ) ≤
      (Game.succProbability (coaBitGame sch (n + 1) A true) : ℝ) := by
    rw [htrue_eq]
    refine one_sub_le_succProbability_uniformOfFinset_map _ _ _ _ (fun z hz hnot ↦ ?_) hbad
    have hli : LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
        activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) z ⟨i.val, by omega⟩) := by
      by_contra hdep
      exact hnot (Finset.mem_filter.mpr ⟨hz, hdep⟩)
    have hli_ct := (linearIndependent_firstDiffs_iff key₀
      (canonicalDistinctMultiMsg K d (n + 1)) z (by omega : 2 * ε + 1 ≤ n)).mpr hli
    exact algorithm1_eq_true_of_linearIndependent _ hε h3 hli_ct
  have hboth := coaAdvantage_and_guess_of_false_pure hfalse hst
  refine ⟨hboth.1, ?_⟩
  have hdiv : 1 - ((2 * ε - d : ℕ) : ℝ) / (2 * (S.card : ℝ)) =
      (1 + (1 - ((2 * ε - d : ℕ) : ℝ) / (S.card : ℝ))) / 2 := by ring
  linarith [hboth.2]

/-- **Quantitative COA advantage bound for the paper's randomized-`b` Algorithm 1 adversary**
(`main.tex:153, 210-214, 260`): for `1 ≤ d`, `1 ≤ ε`, `ε ≤ d`, `3 * ε ≤ n`, uniform finite-set
sampling on `S`, and ANY key distribution `keyGen`, `randomAlg1Adversary` achieves distinguishing
advantage at least `1 - 2(2ε + 1) / |S|` and wins `coaGuessGame` with probability at least
`1 - (2ε + 1) / |S|`. -/
theorem coaGame_randomAlg1_advantage_ge [NeZero (2 : K)] {d c ε n : ℕ}
    (hd : 1 ≤ d) (hε : 1 ≤ ε) (hεd : ε ≤ d) (h3 : 3 * ε ≤ n)
    (S : Finset K) (hS : S.Nonempty) (keyGen : PMF (SecretKey K d c ε)) :
    1 - (2 * (2 * ε + 1) : ℝ) / (S.card : ℝ) ≤
        (Game.advantage
          (coaBitGame (sanyashiEncScheme keyGen (uniformVecPMF S hS ε)) (n + 1)
            (randomAlg1Adversary S hS d c ε n h3) false)
          (coaBitGame (sanyashiEncScheme keyGen (uniformVecPMF S hS ε)) (n + 1)
            (randomAlg1Adversary S hS d c ε n h3) true) : ℝ) ∧
      1 - ((2 * ε + 1 : ℕ) : ℝ) / (S.card : ℝ) ≤
        (Game.succProbability
          (coaGuessGame (sanyashiEncScheme keyGen (uniformVecPMF S hS ε)) (n + 1)
            (randomAlg1Adversary S hS d c ε n h3)) : ℝ) := by
  classical
  let sch := sanyashiEncScheme keyGen (uniformVecPMF S hS ε)
  let A := randomAlg1Adversary S hS d c ε n h3
  have hfalse : coaBitGame sch (n + 1) A false = PMF.pure false :=
    coaBitGame_algorithm1_false_eq_pure keyGen (uniformVecPMF S hS ε) h3 A
      (fun ab hab ↦ by
        simp only [A, randomAlg1Adversary, PMF.mem_support_map_iff] at hab
        rcases hab with ⟨_, _, rfl⟩; rfl)
      (fun _ ↦ rfl)
  let key₀ : SecretKey K d c ε := ⟨0, 1, 0⟩
  have htrue_eq : coaBitGame sch (n + 1) A true =
      (PMF.uniformOfFinset (tupleVecFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε)
        ((tupleVecFinset_nonempty hS (n + 1) d).product
          (tupleVecFinset_nonempty hS (n + 1) ε))).map
        fun p ↦ algorithm1 (encryptMultiDet key₀ p.1 p.2) h3 := by
    rw [← uniformOfFinset_bind_uniformOfFinset (tupleVecFinset S (n + 1) d)
        (tupleVecFinset_nonempty hS (n + 1) d) (tupleVecFinset S (n + 1) ε)
        (tupleVecFinset_nonempty hS (n + 1) ε),
      PMF.map_bind]
    simp only [coaBitGame, sch, A, randomAlg1Adversary, ↓reduceIte, PMF.bind_map,
      sanyashiEncScheme_gen, multiEncrypt_sanyashiEncScheme, iidTuplePMF_uniformVecPMF]
    congr 1
    funext b
    simp only [Function.comp_apply]
    have hkey : ∀ k : SecretKey K d c ε,
        ((PMF.uniformOfFinset (tupleVecFinset S (n + 1) ε)
            (tupleVecFinset_nonempty hS (n + 1) ε)).bind
          ((fun ct ↦ PMF.pure (algorithm1 ct h3)) ∘ encryptMultiDet k b)) =
        ((PMF.uniformOfFinset (tupleVecFinset S (n + 1) ε)
            (tupleVecFinset_nonempty hS (n + 1) ε)).map fun z ↦ (b, z)).map
          fun p ↦ algorithm1 (encryptMultiDet key₀ p.1 p.2) h3 := by
      intro k
      rw [PMF.map_comp, PMF.map]
      congr 1
      funext z
      simp only [Function.comp_apply]
      rw [algorithm1_encryptMultiDet_key_indep k key₀]
    simp only [hkey, PMF.bind_const]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hcnt := card_dependent_random_firstDiffs_le (K := K) (d := d) (ε := ε) (n := n)
    (k := 2 * ε + 1) hd (by omega) (by omega) S
  have hprod_card : (tupleVecFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).card =
      S.card ^ ((n + 1) * (d + ε)) := by
    rw [Finset.card_product, card_tupleVecFinset, card_tupleVecFinset, ← pow_add]
    congr 1; ring
  have hcnt_eq :
      ((tupleVecFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
          activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card * S.card ≤
      2 * (2 * ε + 1) * S.card ^ ((n + 1) * (d + ε)) := by
    convert hcnt using 2
  have hcntR :
      (((tupleVecFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
          activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card : ℝ) * (S.card : ℝ) ≤
      (2 * (2 * ε + 1) : ℝ) * (S.card : ℝ) ^ ((n + 1) * (d + ε)) := by
    have hR : (((tupleVecFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
          activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card * S.card : ℕ) ≤
        (2 * (2 * ε + 1) * S.card ^ ((n + 1) * (d + ε)) : ℕ) := hcnt_eq
    have hcast : ((((tupleVecFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
          activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card * S.card : ℕ) : ℝ) ≤
        ((2 * (2 * ε + 1) * S.card ^ ((n + 1) * (d + ε)) : ℕ) : ℝ) := by
      exact_mod_cast hR
    push_cast at hcast
    exact hcast
  have hbad :
      (((tupleVecFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
          activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card : ℝ) ≤
      ((2 * (2 * ε + 1) : ℝ) / (S.card : ℝ)) *
        ((tupleVecFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).card : ℝ) := by
    rw [hprod_card, Nat.cast_pow, div_mul_eq_mul_div, le_div_iff₀ hSpos]
    exact hcntR
  have hst : 1 - (2 * (2 * ε + 1) : ℝ) / (S.card : ℝ) ≤
      (Game.succProbability (coaBitGame sch (n + 1) A true) : ℝ) := by
    rw [htrue_eq]
    refine one_sub_le_succProbability_uniformOfFinset_map _ _ _ _ (fun p hp hnot ↦ ?_) hbad
    have hli : LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
        activeDiffs p.1 p.2 ⟨i.val, by omega⟩) := by
      by_contra hdep
      exact hnot (Finset.mem_filter.mpr ⟨hp, hdep⟩)
    have hli_ct := (linearIndependent_firstDiffs_iff key₀ p.1 p.2
      (by omega : 2 * ε + 1 ≤ n)).mpr hli
    exact algorithm1_eq_true_of_linearIndependent _ hε h3 hli_ct
  have hboth := coaAdvantage_and_guess_of_false_pure hfalse hst
  refine ⟨hboth.1, ?_⟩
  have hcast : 1 - ((2 * ε + 1 : ℕ) : ℝ) / (S.card : ℝ) =
      (1 + (1 - (2 * (2 * ε + 1) : ℝ) / (S.card : ℝ))) / 2 := by push_cast; ring
  linarith [hboth.2]

/-- **Quantitative COA advantage bound for the literal pairwise-distinct random-`b` adversary**
(`main.tex:153`): drawing `b` uniformly from `distinctMsgFinset S (n + 1) d` (requiring
`n + 1 ≤ |S|^d`) and nonces uniformly from `S^ε` yields distinguishing advantage at least
`1 - 2(2ε + 1) * (|S|^d)^{n+1} / ((|S|^d).descFactorial (n + 1) * |S|)`. -/
theorem coaGame_randomDistinctAlg1_advantage_ge [NeZero (2 : K)] {d c ε n : ℕ}
    (hd : 1 ≤ d) (hε : 1 ≤ ε) (hεd : ε ≤ d) (h3 : 3 * ε ≤ n)
    (S : Finset K) (hS : S.Nonempty) (hdist : n + 1 ≤ S.card ^ d)
    (keyGen : PMF (SecretKey K d c ε)) :
    1 - (2 * (2 * ε + 1) : ℝ) * ((S.card ^ d : ℝ) ^ (n + 1)) /
        ((((S.card ^ d).descFactorial (n + 1) : ℕ) : ℝ) * (S.card : ℝ)) ≤
      (Game.advantage
        (coaBitGame (sanyashiEncScheme keyGen (uniformVecPMF S hS ε)) (n + 1)
          (randomDistinctAlg1Adversary S (c := c) (ε := ε) hdist h3) false)
        (coaBitGame (sanyashiEncScheme keyGen (uniformVecPMF S hS ε)) (n + 1)
          (randomDistinctAlg1Adversary S (c := c) (ε := ε) hdist h3) true) : ℝ) := by
  classical
  let sch := sanyashiEncScheme keyGen (uniformVecPMF S hS ε)
  let A := randomDistinctAlg1Adversary S (c := c) (ε := ε) hdist h3
  have hfalse : coaBitGame sch (n + 1) A false = PMF.pure false :=
    coaBitGame_algorithm1_false_eq_pure keyGen (uniformVecPMF S hS ε) h3 A
      (fun ab hab ↦ by
        simp only [A, randomDistinctAlg1Adversary, PMF.mem_support_map_iff] at hab
        rcases hab with ⟨_, _, rfl⟩; rfl)
      (fun _ ↦ rfl)
  let key₀ : SecretKey K d c ε := ⟨0, 1, 0⟩
  have htrue_eq : coaBitGame sch (n + 1) A true =
      (PMF.uniformOfFinset (distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε)
        ((distinctMsgFinset_nonempty hdist).product
          (tupleVecFinset_nonempty hS (n + 1) ε))).map
        fun p ↦ algorithm1 (encryptMultiDet key₀ p.1 p.2) h3 := by
    rw [← uniformOfFinset_bind_uniformOfFinset (distinctMsgFinset S (n + 1) d)
        (distinctMsgFinset_nonempty hdist) (tupleVecFinset S (n + 1) ε)
        (tupleVecFinset_nonempty hS (n + 1) ε),
      PMF.map_bind]
    simp only [coaBitGame, sch, A, randomDistinctAlg1Adversary, ↓reduceIte, PMF.bind_map,
      sanyashiEncScheme_gen, multiEncrypt_sanyashiEncScheme, iidTuplePMF_uniformVecPMF]
    congr 1
    funext b
    simp only [Function.comp_apply]
    have hkey : ∀ k : SecretKey K d c ε,
        ((PMF.uniformOfFinset (tupleVecFinset S (n + 1) ε)
            (tupleVecFinset_nonempty hS (n + 1) ε)).bind
          ((fun ct ↦ PMF.pure (algorithm1 ct h3)) ∘ encryptMultiDet k b)) =
        ((PMF.uniformOfFinset (tupleVecFinset S (n + 1) ε)
            (tupleVecFinset_nonempty hS (n + 1) ε)).map fun z ↦ (b, z)).map
          fun p ↦ algorithm1 (encryptMultiDet key₀ p.1 p.2) h3 := by
      intro k
      rw [PMF.map_comp, PMF.map]
      congr 1
      funext z
      simp only [Function.comp_apply]
      rw [algorithm1_encryptMultiDet_key_indep k key₀]
    simp only [hkey, PMF.bind_const]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hdescPos : (0 : ℝ) < (((S.card ^ d).descFactorial (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hdist
  have hcnt := card_dependent_random_distinct_firstDiffs_le (K := K) (d := d) (ε := ε) (n := n)
    (k := 2 * ε + 1) hd (by omega) (by omega) S
  have hcnt_eq :
      ((distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
          activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card * S.card ≤
      2 * (2 * ε + 1) * S.card ^ ((n + 1) * (d + ε)) := by
    convert hcnt using 2
  have hcntR :
      (((distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
          activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card : ℝ) * (S.card : ℝ) ≤
      (2 * (2 * ε + 1) : ℝ) * (S.card : ℝ) ^ ((n + 1) * (d + ε)) := by
    have hcast :
        ((((distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
          ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
            activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card * S.card : ℕ) : ℝ) ≤
        ((2 * (2 * ε + 1) * S.card ^ ((n + 1) * (d + ε)) : ℕ) : ℝ) := by
      exact_mod_cast hcnt_eq
    push_cast at hcast
    exact hcast
  have hprod_card :
      ((distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).card : ℝ) =
      (((S.card ^ d).descFactorial (n + 1) : ℕ) : ℝ) * (S.card : ℝ) ^ ((n + 1) * ε) := by
    rw [Finset.card_product, card_distinctMsgFinset, card_tupleVecFinset]
    push_cast
    rfl
  have hpow_split : (S.card : ℝ) ^ ((n + 1) * (d + ε)) =
      ((S.card ^ d : ℝ) ^ (n + 1)) * (S.card : ℝ) ^ ((n + 1) * ε) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hbad :
      (((distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
          activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card : ℝ) ≤
      ((2 * (2 * ε + 1) : ℝ) * ((S.card ^ d : ℝ) ^ (n + 1)) /
        ((((S.card ^ d).descFactorial (n + 1) : ℕ) : ℝ) * (S.card : ℝ))) *
        ((distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).card : ℝ) := by
    rw [hprod_card]
    have hdenom : ((((S.card ^ d).descFactorial (n + 1) : ℕ) : ℝ) * (S.card : ℝ)) > 0 :=
      mul_pos hdescPos hSpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hdenom]
    have hR : (((distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
        ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
          activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card : ℝ) *
        ((((S.card ^ d).descFactorial (n + 1) : ℕ) : ℝ) * (S.card : ℝ)) =
        (((S.card ^ d).descFactorial (n + 1) : ℕ) : ℝ) *
          ((((distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
            ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
              activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card : ℝ) * (S.card : ℝ)) := by ring
    rw [hR]
    calc (((S.card ^ d).descFactorial (n + 1) : ℕ) : ℝ) *
          ((((distinctMsgFinset S (n + 1) d ×ˢ tupleVecFinset S (n + 1) ε).filter fun p ↦
            ¬ LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
              activeDiffs p.1 p.2 ⟨i.val, by omega⟩)).card : ℝ) * (S.card : ℝ))
        ≤ (((S.card ^ d).descFactorial (n + 1) : ℕ) : ℝ) *
            ((2 * (2 * ε + 1) : ℝ) * (S.card : ℝ) ^ ((n + 1) * (d + ε))) :=
          mul_le_mul_of_nonneg_left hcntR hdescPos.le
      _ = (2 * (2 * ε + 1) : ℝ) * ((S.card ^ d : ℝ) ^ (n + 1)) *
            ((((S.card ^ d).descFactorial (n + 1) : ℕ) : ℝ) *
              (S.card : ℝ) ^ ((n + 1) * ε)) := by
          rw [hpow_split]; ring
  have hst : 1 - (2 * (2 * ε + 1) : ℝ) * ((S.card ^ d : ℝ) ^ (n + 1)) /
      ((((S.card ^ d).descFactorial (n + 1) : ℕ) : ℝ) * (S.card : ℝ)) ≤
      (Game.succProbability (coaBitGame sch (n + 1) A true) : ℝ) := by
    rw [htrue_eq]
    refine one_sub_le_succProbability_uniformOfFinset_map _ _ _ _ (fun p hp hnot ↦ ?_) hbad
    have hli : LinearIndependent K (fun i : Fin (2 * ε + 1) ↦
        activeDiffs p.1 p.2 ⟨i.val, by omega⟩) := by
      by_contra hdep
      exact hnot (Finset.mem_filter.mpr ⟨hp, hdep⟩)
    have hli_ct := (linearIndependent_firstDiffs_iff key₀ p.1 p.2
      (by omega : 2 * ε + 1 ≤ n)).mpr hli
    exact algorithm1_eq_true_of_linearIndependent _ hε h3 hli_ct
  exact (coaAdvantage_and_guess_of_false_pure hfalse hst).1

/-- **Quantitative COA advantage bound for the generalized `rankAttack` across ALL positive
dimensions `d ≥ 1, ε ≥ 1`** (including the `d < ε` regime where Algorithm 1's threshold fails):
under uniform finite-set nonces on `S` and ANY key distribution `keyGen`, `rankAttackAdversary`
achieves distinguishing advantage at least `1 - (ε - d) / |S|` and wins `coaGuessGame` with
probability at least `1 - (ε - d) / (2 |S|)`. -/
theorem coaGame_rankAttack_advantage_ge [NeZero (2 : K)] {d c ε n : ℕ}
    (hd : 1 ≤ d) (hn : ε + 1 ≤ n) (S : Finset K) (hS : S.Nonempty)
    (keyGen : PMF (SecretKey K d c ε)) :
    1 - ((ε - d : ℕ) : ℝ) / (S.card : ℝ) ≤
        (Game.advantage
          (coaBitGame (sanyashiEncScheme keyGen (uniformVecPMF S hS ε)) (n + 1)
            (rankAttackAdversary K d c ε n) false)
          (coaBitGame (sanyashiEncScheme keyGen (uniformVecPMF S hS ε)) (n + 1)
            (rankAttackAdversary K d c ε n) true) : ℝ) ∧
      1 - ((ε - d : ℕ) : ℝ) / (2 * (S.card : ℝ)) ≤
        (Game.succProbability
          (coaGuessGame (sanyashiEncScheme keyGen (uniformVecPMF S hS ε)) (n + 1)
            (rankAttackAdversary K d c ε n)) : ℝ) := by
  classical
  let sch := sanyashiEncScheme keyGen (uniformVecPMF S hS ε)
  let A := rankAttackAdversary K d c ε n
  have hfalse : coaBitGame sch (n + 1) A false = PMF.pure false :=
    coaBitGame_rankAttack_false_eq_pure keyGen (uniformVecPMF S hS ε)
  let key₀ : SecretKey K d c ε := ⟨0, 1, 0⟩
  have htrue_eq : coaBitGame sch (n + 1) A true =
      (PMF.uniformOfFinset (tupleVecFinset S (n + 1) ε) (tupleVecFinset_nonempty hS (n + 1) ε)).map
        fun z ↦ rankAttack (encryptMultiDet key₀ (canonicalDistinctMultiMsg K d (n + 1)) z) := by
    simp only [coaBitGame, sch, A, rankAttackAdversary, ↓reduceIte, PMF.pure_bind,
      sanyashiEncScheme_gen, multiEncrypt_sanyashiEncScheme, iidTuplePMF_uniformVecPMF,
      PMF.bind_map]
    have hkey : ∀ k : SecretKey K d c ε,
        ((PMF.uniformOfFinset (tupleVecFinset S (n + 1) ε)
            (tupleVecFinset_nonempty hS (n + 1) ε)).bind
          ((fun ct ↦ PMF.pure (rankAttack ct)) ∘
            encryptMultiDet k (canonicalDistinctMultiMsg K d (n + 1)))) =
        (PMF.uniformOfFinset (tupleVecFinset S (n + 1) ε)
            (tupleVecFinset_nonempty hS (n + 1) ε)).map fun z ↦
          rankAttack (encryptMultiDet key₀ (canonicalDistinctMultiMsg K d (n + 1)) z) := by
      intro k
      rw [PMF.map]
      congr 1
      funext z
      simp only [Function.comp_apply]
      rw [rankAttack_encryptMultiDet_key_indep k key₀]
    simp only [hkey, PMF.bind_const]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hcnt := card_dependent_fixedMsg_firstDiffs_le (K := K) (d := d) (ε := ε) (n := n)
    (k := ε + 1) hd (by omega) hn S
  have hsub_eq : ε + 1 - (d + 1) = ε - d := by omega
  rw [hsub_eq] at hcnt
  have hbad :
      (((tupleVecFinset S (n + 1) ε).filter fun z ↦
        ¬ LinearIndependent K (fun i : Fin (ε + 1) ↦
          activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) z ⟨i.val, by omega⟩)).card : ℝ) ≤
      (((ε - d : ℕ) : ℝ) / (S.card : ℝ)) * ((tupleVecFinset S (n + 1) ε).card : ℝ) := by
    rw [card_tupleVecFinset, div_mul_eq_mul_div, le_div_iff₀ hSpos]
    exact_mod_cast hcnt
  have hst : 1 - ((ε - d : ℕ) : ℝ) / (S.card : ℝ) ≤
      (Game.succProbability (coaBitGame sch (n + 1) A true) : ℝ) := by
    rw [htrue_eq]
    refine one_sub_le_succProbability_uniformOfFinset_map _ _ _ _ (fun z hz hnot ↦ ?_) hbad
    have hli : LinearIndependent K (fun i : Fin (ε + 1) ↦
        activeDiffs (canonicalDistinctMultiMsg K d (n + 1)) z ⟨i.val, by omega⟩) := by
      by_contra hdep
      exact hnot (Finset.mem_filter.mpr ⟨hz, hdep⟩)
    have hli_ct := (linearIndependent_firstDiffs_iff key₀
      (canonicalDistinctMultiMsg K d (n + 1)) z hn).mpr hli
    exact rankAttack_eq_true_of_linearIndependent _ hn hli_ct
  have hboth := coaAdvantage_and_guess_of_false_pure hfalse hst
  refine ⟨hboth.1, ?_⟩
  have hdiv : 1 - ((ε - d : ℕ) : ℝ) / (2 * (S.card : ℝ)) =
      (1 + (1 - ((ε - d : ℕ) : ℝ) / (S.card : ℝ))) / 2 := by ring
  linarith [hboth.2]

end SanyashiAdversaries

section AsymptoticInsecurity

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- **Main Theorem (Asymptotic COA Insecurity via Algorithm 1, deterministic `2ε ≤ d` regime)**
(Section 1.1 `main.tex:68`, Section 3.2 `main.tex:144-255`, Section 5 `main.tex:297`):
for any parameter sequence `(d, c, ε, n)` with `1 ≤ d λ`, `1 ≤ ε λ`, `2 * ε λ ≤ d λ`, and
`3 * ε λ ≤ n λ`, Sanyashi et al.'s encryption scheme is **not** multi-message COA secure,
for every choice of key-generation and nonce distributions. -/
theorem not_isCOASecure_sanyashi_algorithm1_deterministic
    (d c ε n : ℕ → ℕ)
    (hd : ∀ m, 1 ≤ d m) (hε : ∀ m, 1 ≤ ε m) (h2ε : ∀ m, 2 * ε m ≤ d m) (h3 : ∀ m, 3 * ε m ≤ n m)
    (keyGen : ∀ m, PMF (SecretKey K (d m) (c m) (ε m)))
    (nonceDist : ∀ m, PMF (Fin (ε m) → K)) :
    ¬ IsCOASecure (fun m ↦ sanyashiEncScheme (keyGen m) (nonceDist m)) (fun m ↦ n m + 1) := by
  intro hsec
  have hA := hsec fun m ↦ deterministicAlg1Adversary K (d m) (c m) (ε m) (n m) (h3 m)
  refine not_isCOASecureAgainst_of_eventually_ge (c := 1 / 2) (by norm_num) ?_ hA
  refine Filter.Eventually.of_forall fun m ↦ ?_
  have hwin := (coaGame_deterministicAlg1_of_two_mul_le (hd m) (hε m) (h2ε m) (h3 m)
    (keyGen m) (nonceDist m)).2.1
  rw [hwin]
  norm_num

/-- **Main Theorem (Asymptotic COA Insecurity via Algorithm 1 with randomized `b`, `ε ≤ d`)**
(Section 1.1 `main.tex:68`, Section 3.2 `main.tex:153, 210-214`, Section 4 `main.tex:260`):
for any parameter sequence with `1 ≤ d λ`, `1 ≤ ε λ`, `ε λ ≤ d λ`, `3 * ε λ ≤ n λ`, and finite
sampling domain `S λ` satisfying `4 * (2 * ε λ + 1) ≤ |S λ|`, the randomized-`b` Algorithm 1
adversary breaks multi-message COA security (winning with probability `≥ 3 / 4 = 1 / 2 + 1 / 4`). -/
theorem not_isCOASecure_sanyashi_algorithm1_random
    (d c ε n : ℕ → ℕ) (S : ℕ → Finset K) (hS : ∀ m, (S m).Nonempty)
    (hd : ∀ m, 1 ≤ d m) (hε : ∀ m, 1 ≤ ε m) (hεd : ∀ m, ε m ≤ d m) (h3 : ∀ m, 3 * ε m ≤ n m)
    (hcard : ∀ m, 4 * (2 * ε m + 1) ≤ (S m).card)
    (keyGen : ∀ m, PMF (SecretKey K (d m) (c m) (ε m))) :
    ¬ IsCOASecure
        (fun m ↦ sanyashiEncScheme (keyGen m) (uniformVecPMF (S m) (hS m) (ε m)))
        (fun m ↦ n m + 1) := by
  intro hsec
  have hA := hsec fun m ↦ randomAlg1Adversary (S m) (hS m) (d m) (c m) (ε m) (n m) (h3 m)
  refine not_isCOASecureAgainst_of_eventually_ge (c := 1 / 4) (by norm_num) ?_ hA
  refine Filter.Eventually.of_forall fun m ↦ ?_
  have hwin := (coaGame_randomAlg1_advantage_ge (hd m) (hε m) (hεd m) (h3 m)
    (S m) (hS m) (keyGen m)).2
  have hSpos : (0 : ℝ) < ((S m).card : ℝ) := by exact_mod_cast (hS m).card_pos
  have hcardR : 4 * ((2 * ε m + 1 : ℕ) : ℝ) ≤ ((S m).card : ℝ) := by exact_mod_cast hcard m
  have hfrac : ((2 * ε m + 1 : ℕ) : ℝ) / ((S m).card : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hSpos (by norm_num : (0 : ℝ) < 4)]
    linarith
  linarith

/-- **Main Theorem (Asymptotic COA Insecurity for ALL positive dimensions `d, ε ≥ 1`)**:
via `rankAttackAdversary`, Sanyashi et al.'s encryption scheme is **not** multi-message COA
secure for ANY positive dimensions `d λ, ε λ ≥ 1` (including `d λ < ε λ`) whenever
`ε λ + 1 ≤ n λ` and `2 * ε λ ≤ |S λ|` (winning with probability `≥ 3 / 4`). -/
theorem not_isCOASecure_sanyashi_all_params
    (d c ε n : ℕ → ℕ) (S : ℕ → Finset K) (hS : ∀ m, (S m).Nonempty)
    (hd : ∀ m, 1 ≤ d m) (hn : ∀ m, ε m + 1 ≤ n m)
    (hcard : ∀ m, 2 * ε m ≤ (S m).card)
    (keyGen : ∀ m, PMF (SecretKey K (d m) (c m) (ε m))) :
    ¬ IsCOASecure
        (fun m ↦ sanyashiEncScheme (keyGen m) (uniformVecPMF (S m) (hS m) (ε m)))
        (fun m ↦ n m + 1) := by
  intro hsec
  have hA := hsec fun m ↦ rankAttackAdversary K (d m) (c m) (ε m) (n m)
  refine not_isCOASecureAgainst_of_eventually_ge (c := 1 / 4) (by norm_num) ?_ hA
  refine Filter.Eventually.of_forall fun m ↦ ?_
  have hwin := (coaGame_rankAttack_advantage_ge (hd m) (hn m) (S m) (hS m) (keyGen m)).2
  have hSpos : (0 : ℝ) < ((S m).card : ℝ) := by exact_mod_cast (hS m).card_pos
  have hle : ((ε m - d m : ℕ) : ℝ) ≤ (ε m : ℝ) := by exact_mod_cast Nat.sub_le (ε m) (d m)
  have hcardR : 2 * (ε m : ℝ) ≤ ((S m).card : ℝ) := by exact_mod_cast hcard m
  have hfrac : ((ε m - d m : ℕ) : ℝ) / (2 * ((S m).card : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]
    linarith
  linarith

end AsymptoticInsecurity

section IntendedDomainNonVacuity

/-- Symmetric integer grid `{-B, ..., B} ⊂ ℝ` witnessing the finite fixed-point scaled integer
domain of Remark (`main.tex:83`). -/
noncomputable def intGridFinset (B : ℕ) : Finset ℝ := by
  classical
  exact (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (Int.cast : ℤ → ℝ)

/-- `0 ∈ intGridFinset B` for every `B`. -/
theorem zero_mem_intGridFinset (B : ℕ) : (0 : ℝ) ∈ intGridFinset B := by
  classical
  refine Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩

/-- `1 ∈ intGridFinset B` whenever `1 ≤ B`. -/
theorem one_mem_intGridFinset {B : ℕ} (hB : 1 ≤ B) : (1 : ℝ) ∈ intGridFinset B := by
  classical
  refine Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩

/-- Exact cardinality `#(intGridFinset B) = 2 * B + 1`. -/
theorem card_intGridFinset (B : ℕ) : (intGridFinset B).card = 2 * B + 1 := by
  classical
  rw [intGridFinset, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
  omega

/-- Concrete Section 4 benchmark encryption scheme (`d`, `c = 5`, `ε = 5`) over the symmetric
integer grid `intGridFinset 50 ⊂ ℝ` (`|S| = 101`) with `uniformKeyGen`. -/
noncomputable def benchmarkScheme (d : ℕ) :
    EncScheme (Fin d → ℝ) (SecretKey ℝ d 5 5) (Fin (eta d 5 5) → ℝ) :=
  sanyashiEncScheme
    (uniformKeyGen (intGridFinset 50) (zero_mem_intGridFinset 50)
      (one_mem_intGridFinset (by decide)) d 5 5)
    (uniformVecPMF (intGridFinset 50) ⟨0, zero_mem_intGridFinset 50⟩ 5)

/-- **Unconditional intended-domain non-vacuity (`d = 8, c = 5, ε = 5, n = η = 19` over `ℝ`,
matching Table 1 Row 1 of Section 4, `main.tex:266-283`)**:
on `{-50, ..., 50} ⊂ ℝ` (`|S| = 101`) with `uniformKeyGen`, `deterministicAlg1Adversary` achieves
distinguishing advantage `≥ 99 / 101` (`> 0.98`) and `randomAlg1Adversary` achieves distinguishing
advantage `≥ 79 / 101` (`> 0.78`). -/
theorem section4_benchmark_nonvacuity_d8 :
    (99 / 101 : ℝ) ≤
        (Game.advantage
          (coaBitGame (benchmarkScheme 8) (19 + 1)
            (deterministicAlg1Adversary ℝ 8 5 5 19 (by decide)) false)
          (coaBitGame (benchmarkScheme 8) (19 + 1)
            (deterministicAlg1Adversary ℝ 8 5 5 19 (by decide)) true) : ℝ) ∧
      (79 / 101 : ℝ) ≤
        (Game.advantage
          (coaBitGame (benchmarkScheme 8) (19 + 1)
            (randomAlg1Adversary (intGridFinset 50) ⟨0, zero_mem_intGridFinset 50⟩ 8 5 5 19
              (by decide)) false)
          (coaBitGame (benchmarkScheme 8) (19 + 1)
            (randomAlg1Adversary (intGridFinset 50) ⟨0, zero_mem_intGridFinset 50⟩ 8 5 5 19
              (by decide)) true) : ℝ) := by
  have hcard : (intGridFinset 50).card = 101 := card_intGridFinset 50
  have hdet := (coaGame_deterministicAlg1_advantage_ge (K := ℝ) (d := 8) (c := 5) (ε := 5)
    (n := 19) (by decide) (by decide) (by decide) (by decide)
    (intGridFinset 50) ⟨0, zero_mem_intGridFinset 50⟩
    (uniformKeyGen (intGridFinset 50) (zero_mem_intGridFinset 50)
      (one_mem_intGridFinset (by decide)) 8 5 5)).1
  have hrand := (coaGame_randomAlg1_advantage_ge (K := ℝ) (d := 8) (c := 5) (ε := 5)
    (n := 19) (by decide) (by decide) (by decide) (by decide)
    (intGridFinset 50) ⟨0, zero_mem_intGridFinset 50⟩
    (uniformKeyGen (intGridFinset 50) (zero_mem_intGridFinset 50)
      (one_mem_intGridFinset (by decide)) 8 5 5)).1
  rw [benchmarkScheme]
  refine ⟨le_trans ?_ hdet, le_trans ?_ hrand⟩
  · rw [hcard]; norm_num
  · rw [hcard]; norm_num

/-- **Unconditional intended-domain non-vacuity (`d = 16, c = 5, ε = 5, n = η = 27` over `ℝ`,
matching Table 1 Row 2 of Section 4, `main.tex:266-285`)**:
on `{-50, ..., 50} ⊂ ℝ` with `uniformKeyGen`, `deterministicAlg1Adversary` achieves **exact**
distinguishing advantage `1` and **exact** COA game win probability `1`. -/
theorem section4_benchmark_nonvacuity_d16 :
    Game.advantage
        (coaBitGame (benchmarkScheme 16) (27 + 1)
          (deterministicAlg1Adversary ℝ 16 5 5 27 (by decide)) false)
        (coaBitGame (benchmarkScheme 16) (27 + 1)
          (deterministicAlg1Adversary ℝ 16 5 5 27 (by decide)) true) = 1 ∧
      Game.succProbability
        (coaGuessGame (benchmarkScheme 16) (27 + 1)
          (deterministicAlg1Adversary ℝ 16 5 5 27 (by decide))) = 1 := by
  have h := coaGame_deterministicAlg1_of_two_mul_le (K := ℝ) (d := 16) (c := 5) (ε := 5)
    (n := 27) (by decide) (by decide) (by decide) (by decide)
    (uniformKeyGen (intGridFinset 50) (zero_mem_intGridFinset 50)
      (one_mem_intGridFinset (by decide)) 16 5 5)
    (uniformVecPMF (intGridFinset 50) ⟨0, zero_mem_intGridFinset 50⟩ 5)
  rw [benchmarkScheme]
  exact ⟨by convert h.1, by convert h.2.1⟩

/-- **Unconditional intended-domain asymptotic non-vacuity over `ℝ`**:
a concrete real-valued instantiation of Sanyashi et al.'s scheme family (`d = m + 16`, `c = 5`,
`ε = 5`, `n = η = m + 27`, uniform fixed-point integer grid `S_m = {-m - 50, ..., m + 50} ⊂ ℝ`,
`uniformKeyGen`) is provably **not** multi-message COA secure. -/
theorem asymptotic_nonvacuity_real :
    ¬ IsCOASecure
        (fun m ↦
          sanyashiEncScheme
            (uniformKeyGen (intGridFinset (m + 50))
              (zero_mem_intGridFinset (m + 50))
              (one_mem_intGridFinset (by omega)) (m + 16) 5 5)
            (uniformVecPMF (intGridFinset (m + 50))
              ⟨0, zero_mem_intGridFinset (m + 50)⟩ 5))
        (fun m ↦ (m + 27) + 1) :=
  not_isCOASecure_sanyashi_algorithm1_deterministic
    (fun m ↦ m + 16) (fun _ ↦ 5) (fun _ ↦ 5) (fun m ↦ m + 27)
    (fun m ↦ by omega) (fun _ ↦ by decide) (fun m ↦ by omega) (fun m ↦ by omega)
    (fun m ↦ uniformKeyGen (intGridFinset (m + 50))
      (zero_mem_intGridFinset (m + 50)) (one_mem_intGridFinset (by omega)) (m + 16) 5 5)
    (fun m ↦ uniformVecPMF (intGridFinset (m + 50)) ⟨0, zero_mem_intGridFinset (m + 50)⟩ 5)

end IntendedDomainNonVacuity

end Papers.arxiv_2403_09080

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

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import Papers.arxiv_2402_15797.BBE.Basic
import CslibFrontier.Crypto.Computational.DiffieHellman.Finite
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BBE Selective-ID Security Reduction to DBDH and Literal-Source Counterexamples

This module formalizes Section III.D (Definition 2, `main.tex:347-384`) and Section IV.B.2
(Security Proof, `main.tex:509-568`) of `arXiv:2402.15797`:

1. **Adaptive multi-query selective-ID BBE game** (`BBESelectiveAdversary`,
   `bbeLiteralSelectiveExperiment`, `bbeSelectiveExperiment`, `bbeSelectiveUnitsExperiment`):
   models all six stages (Initializing, Stage 1, Stage 2, Challenging, Stage 3, Guessing) with
   arbitrary adaptive private-key oracle queries in Stages 2 and 3.
2. **Literal-source discrepancies and compiling counterexamples** (logged in `README.md`
   `## Formalization Notes`):
   - `bbeLiteralSelectiveExperiment_broken` and `bbeLiteralAdvantage_zeroQuery_eq_half`: under the
     literal Stage-2 query condition `⟨w*, z⟩ = 0` (`main.tex:353,530`), a 1-query adversary
     querying `z = 0` decrypts the challenge ciphertext and wins with probability `1` (guessing
     advantage `1/2`).
   - `bbeLiteralSimSK1_sub_real`, `bbeLiteralSimSK1_ne_of_dotProduct_eq_zero`, and
     `bbeLiteralSimSK1_counterexample_nonorth`: the paper's Stage-2 formula `t = η⁻¹ φ₃ + t'`
     and `sk₁` (`main.tex:533-540`) omits the factor `⟨w*, z⟩⁻¹`, producing an error of
     `((1 - ⟨w*, z⟩) * φ₂ * φ₃) • g` whenever `⟨w*, z⟩ ≠ 1` and `φ₂ φ₃ ≠ 0`.
3. **Sharp repaired security reduction to DBDH** (under the standard selective-ID restriction
   `⟨w*, z⟩ ≠ 0`, `η ∈ (ZMod q)ˣ`, and `t = (η * ⟨w*, z⟩)⁻¹ * φ₃ + t'`):
   - Algebraic simulation identities (`bbeSimMPK_eq`, `bbeSimSKDet_eq`, `bbeSimCT_eq`,
     `eval_bbeSimKeyOracle_eq`).
   - Exact random-world one-time-pad hiding (`eval_dbdhRandomExperiment_bbeToDBDH`).
   - Exact unit-scalar reduction equality (`bbeUnitsAdvantage_eq_dbdhUnitsAdvantage`).
   - Concrete full-`ZMod q` security bound using `Cslib.Crypto.dbdhAdvantage`:
     `bbeAdvantage_le_dbdhAdvantage_add` (`bbeAdvantage ≤ dbdhAdvantage (bbeToDBDH A) + 3 / q`).
   - Asymptotic security over any symmetric `Cslib.Crypto.PairingGroupFamily` (`P.G₁ = P.G₀.self`)
     under `P.DecisionBDH setup` (`bbeSelectiveGame_guessingAdvantage_le`,
     `bbe_selective_secure_of_dbdh`, `bbe_selective_indistinguishable_of_dbdh`).
   - Concrete joint non-vacuity witness (`bbe_security_nonvacuity`).
-/

public section

namespace Papers.arxiv_2402_15797

open Cslib Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Selective-ID BBE Adversary & Games (`main.tex:347-364`) -/

/-- Typed oracle specification for BBE private-key queries on `n`-dimensional vectors over
`ZMod q`: valid queries return `some sk`, forbidden queries return `none`. -/
abbrev BBEKeyOracleSpec (n q : ℕ) (G : Type) : (Fin n → ZMod q) → Type :=
  fun _ => Option (BBESK G)

/-- An adaptive multi-query selective-ID adversary against BBE (`main.tex:350-357`) with
inter-stage saved state types `St₀, St₁`:
- `init` commits to the challenge biometric `w* ∈ (ZMod q)ⁿ` before seeing `mpk` (Initializing);
- `stage2` receives `mpk`, makes arbitrary adaptive key-oracle queries, and outputs challenge
  messages `(I₀, I₁)` (Stage 2 & Challenging);
- `stage3` receives the challenge ciphertext `E*`, makes further adaptive key-oracle queries,
  and outputs its guess `μ' : Bool` (Stage 3 & Guessing). -/
structure BBESelectiveAdversary (n q : ℕ) (G GT St₀ St₁ : Type) where
  /-- Initializing stage: choose target biometric `w*` and saved state `st₀`. -/
  init : ProbComp ((Fin n → ZMod q) × St₀)
  /-- Stage 2: given `st₀` and `mpk`, query the key oracle and output `((I₀, I₁), st₁)`. -/
  stage2 : St₀ → BBEMPK n G GT →
    ProbOracleComp (BBEKeyOracleSpec n q G) ((GT × GT) × St₁)
  /-- Stage 3 & Guessing: given `st₁` and `E*`, query the key oracle and guess `μ'`. -/
  stage3 : St₁ → BBECiphertext n G GT →
    ProbOracleComp (BBEKeyOracleSpec n q G) Bool

section FixedGroup

variable {n : ℕ} (q : ℕ) {G GT St₀ St₁ : Type} [AddCommGroup G] [Module (ZMod q) G]
  [AddCommGroup GT] [Module (ZMod q) GT]

/-- **Literal** Stage-2/3 key oracle (`main.tex:353,530`): answers key queries `z` satisfying
`⟨w*, z⟩ = 0` and rejects others with `none`. -/
noncomputable def bbeLiteralKeyOracle [NeZero q] (g : G) (wStar : Fin n → ZMod q)
    (msk : BBEMSK n q) (z : Fin n → ZMod q) : ProbComp (Option (BBESK G)) :=
  if dotProduct wStar z = 0 then some <$> bbeKeyGen q g msk z else pure none

/-- **Repaired** Stage-2/3 key oracle: enforces the standard selective-ID non-triviality
condition `⟨w*, z⟩ ≠ 0` (preventing trivial decryption of the challenge ciphertext). -/
noncomputable def bbeKeyOracle [NeZero q] (g : G) (wStar : Fin n → ZMod q)
    (msk : BBEMSK n q) (z : Fin n → ZMod q) : ProbComp (Option (BBESK G)) :=
  if dotProduct wStar z ≠ 0 then some <$> bbeKeyGen q g msk z else pure none

/-- The literal 6-stage selective-ID BBE experiment (`main.tex:350-357`) using the literal
`⟨w*, z⟩ = 0` key-query oracle `bbeLiteralKeyOracle`. -/
noncomputable def bbeLiteralSelectiveExperiment [NeZero q] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) : Experiment := do
  let ⟨wStar, st₀⟩ ← A.init
  let ⟨mpk, msk⟩ ← bbeSetup q g e wStar
  let oracle := bbeLiteralKeyOracle q g wStar msk
  let ⟨⟨msg0, msg1⟩, st₁⟩ ← (A.stage2 st₀ mpk).run oracle
  let μ ← $ᵗ Bool
  let ct ← bbeEncrypt q g mpk (if μ then msg1 else msg0)
  let μ' ← (A.stage3 st₁ ct).run oracle
  return μ' == μ

/-- Guessing advantage `|Pr[μ' = μ] - 1/2|` in the literal BBE selective experiment. -/
noncomputable def bbeLiteralAdvantage [NeZero q] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (bbeLiteralSelectiveExperiment q g e A))

/-- The repaired 6-stage selective-ID BBE experiment (Definition 2, `main.tex:350-363`) with
non-orthogonal key-query restriction `⟨w*, z⟩ ≠ 0` and full `ZMod q` randomness. -/
noncomputable def bbeSelectiveExperiment [NeZero q] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) : Experiment := do
  let ⟨wStar, st₀⟩ ← A.init
  let ⟨mpk, msk⟩ ← bbeSetup q g e wStar
  let oracle := bbeKeyOracle q g wStar msk
  let ⟨⟨msg0, msg1⟩, st₁⟩ ← (A.stage2 st₀ mpk).run oracle
  let μ ← $ᵗ Bool
  let ct ← bbeEncrypt q g mpk (if μ then msg1 else msg0)
  let μ' ← (A.stage3 st₁ ct).run oracle
  return μ' == μ

/-- Guessing advantage `Adv_A^BBE = |Pr[μ' = μ] - 1/2|` (Definition 2, `main.tex:361`). -/
noncomputable def bbeAdvantage [NeZero q] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (bbeSelectiveExperiment q g e A))

/-- Unit-scalar variant of the repaired 6-stage selective-ID BBE experiment, sampling
`β, r, s ← (ZMod q)ˣ` (matching the exact-equality regime of Section IV.B.2). -/
noncomputable def bbeSelectiveUnitsExperiment [Fact q.Prime] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) : Experiment := do
  let ⟨wStar, st₀⟩ ← A.init
  let ⟨mpk, msk⟩ ← bbeSetupUnits q g e wStar
  let oracle := bbeKeyOracle q g wStar msk
  let ⟨⟨msg0, msg1⟩, st₁⟩ ← (A.stage2 st₀ mpk).run oracle
  let μ ← $ᵗ Bool
  let ct ← bbeEncryptUnits q g mpk (if μ then msg1 else msg0)
  let μ' ← (A.stage3 st₁ ct).run oracle
  return μ' == μ

/-- Guessing advantage in the unit-scalar selective-ID BBE experiment. -/
noncomputable def bbeUnitsAdvantage [Fact q.Prime] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) : ℝ≥0 :=
  Game.guessingAdvantage (ProbComp.eval (bbeSelectiveUnitsExperiment q g e A))

/-! ### Counterexamples to Literal Stage-2 Specification (`main.tex:353,530-540`) -/

/-- Explicit 1-query adversary attacking the literal Stage-2 condition `⟨w*, z⟩ = 0`:
commits to any `wStar`, queries `z = 0` (which always satisfies `⟨w*, 0⟩ = 0`), challenges on
`(0, e(g, g))`, decrypts `E*` with the returned private key, and wins with probability `1`. -/
def bbeLiteralZeroQueryAdversary [DecidableEq GT] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT) (wStar : Fin n → ZMod q) :
    BBESelectiveAdversary n q G GT Unit (BBESK G) where
  init := pure (wStar, ())
  stage2 := fun _ _ => do
    let skOpt ← ProbOracleComp.query (0 : Fin n → ZMod q)
    return ((0, e g g), skOpt.getD ⟨0, 0⟩)
  stage3 := fun sk ct =>
    pure (decide (bbeDecrypt e 0 sk ct = e g g))

/-- **Counterexample to Literal Stage 2 (`main.tex:353,530`)**: whenever `e(g, g) ≠ 0`,
`bbeLiteralZeroQueryAdversary` wins the literal BBE selective experiment with probability `1`. -/
theorem bbeLiteralSelectiveExperiment_broken [NeZero q] [DecidableEq GT] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT) (hne : e g g ≠ 0) (wStar : Fin n → ZMod q) :
    ProbComp.eval (bbeLiteralSelectiveExperiment q g e
      (bbeLiteralZeroQueryAdversary q g e wStar)) = PMF.pure true := by
  have horth : dotProduct wStar 0 = 0 := by simp [dotProduct]
  have hdec : ∀ (α : Fin n → ZMod q) (β t r s : ZMod q) (μ : Bool),
      (decide (bbeDecrypt e 0 (bbeKeyGenDet g (bbeSetupDet g e wStar α β).2 0 t)
        (bbeEncryptDet g (bbeSetupDet g e wStar α β).1 (if μ then e g g else 0) r s) = e g g) ==
        μ) = true := by
    intro α β t r s μ
    rw [bbeDecrypt_bbeEncryptDet_eq_of_dotProduct_eq_zero g e wStar 0 α β t r s _ horth]
    cases μ
    · simp [hne.symm]
    · simp
  simp only [bbeLiteralSelectiveExperiment, bbeLiteralZeroQueryAdversary,
    bbeLiteralKeyOracle, horth, ↓reduceIte,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_pure,
    ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform, ProbComp.eval_map,
    eval_bbeSetup, eval_bbeKeyGen, eval_bbeEncrypt,
    PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map]
  simp only [Option.getD_some, hdec, PMF.bind_const]

/-- Under the literal Stage-2 condition `⟨w*, z⟩ = 0`, `bbeLiteralZeroQueryAdversary` achieves
constant guessing advantage `1/2`. -/
theorem bbeLiteralAdvantage_zeroQuery_eq_half [NeZero q] [DecidableEq GT] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT) (hne : e g g ≠ 0) (wStar : Fin n → ZMod q) :
    bbeLiteralAdvantage q g e (bbeLiteralZeroQueryAdversary q g e wStar) = 1 / 2 := by
  rw [bbeLiteralAdvantage, bbeLiteralSelectiveExperiment_broken q g e hne wStar]
  apply NNReal.coe_injective
  rw [Game.coe_guessingAdvantage]
  simp [Game.succProbability]
  norm_num

/-- Literal `sk₁` formula from Section IV.B.2 (`main.tex:533`), written additively. -/
def bbeLiteralSimSK1 [Fact q.Prime] (g : G) (wStar z ηVec : Fin n → ZMod q)
    (φ₂ φ₃ η t' : ZMod q) : G :=
  (-η * t' * dotProduct wStar z) • (φ₂ • g) +
    (η⁻¹ * dotProduct ηVec z) • (φ₃ • g) +
    (t' * dotProduct ηVec z) • g

/-- **Exact algebraic error of Eq. (`main.tex:533-540`)**: with the paper's literal
`t = η⁻¹ * φ₃ + t'`, `α_i = -η w*_i φ₂ + η_i`, and `β = φ₂ φ₃`, the real `D` component minus
the literal `sk₁` formula equals `((1 - ⟨w*, z⟩) * φ₂ * φ₃) • g`. -/
theorem bbeLiteralSimSK1_sub_real [Fact q.Prime] (g : G) (wStar z ηVec : Fin n → ZMod q)
    (φ₂ φ₃ : ZMod q) {η : ZMod q} (hη : η ≠ 0) (t' : ZMod q) :
    let α : Fin n → ZMod q := fun i => -η * wStar i * φ₂ + ηVec i
    let msk : BBEMSK n q := ⟨α, φ₂ * φ₃⟩
    (bbeKeyGenDet g msk z (η⁻¹ * φ₃ + t')).D -
      bbeLiteralSimSK1 q g wStar z ηVec φ₂ φ₃ η t' =
      ((1 - dotProduct wStar z) * φ₂ * φ₃) • g := by
  dsimp only [bbeLiteralSimSK1]
  rw [bbeKeyGenDet_D]
  have hdot : dotProduct (fun i => -η * wStar i * φ₂ + ηVec i) z =
      -η * φ₂ * dotProduct wStar z + dotProduct ηVec z := by
    simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdot, smul_smul, smul_smul, ← add_smul, ← add_smul, ← sub_smul]
  congr 1
  have hcancel : η⁻¹ * φ₃ * (-η * φ₂ * dotProduct wStar z) =
      -(dotProduct wStar z * φ₂ * φ₃) := by
    calc η⁻¹ * φ₃ * (-η * φ₂ * dotProduct wStar z)
        = -(η⁻¹ * η) * (dotProduct wStar z * φ₂ * φ₃) := by ring
      _ = -(dotProduct wStar z * φ₂ * φ₃) := by rw [inv_mul_cancel₀ hη]; ring
  calc φ₂ * φ₃ + (η⁻¹ * φ₃ + t') * (-η * φ₂ * dotProduct wStar z + dotProduct ηVec z) -
        (-η * t' * dotProduct wStar z * φ₂ + η⁻¹ * dotProduct ηVec z * φ₃ +
          t' * dotProduct ηVec z)
      = φ₂ * φ₃ + η⁻¹ * φ₃ * (-η * φ₂ * dotProduct wStar z) := by ring
    _ = φ₂ * φ₃ + -(dotProduct wStar z * φ₂ * φ₃) := by rw [hcancel]
    _ = (1 - dotProduct wStar z) * φ₂ * φ₃ := by ring

/-- Concrete counterexample showing Eq. (`main.tex:533-540`) fails both when `⟨w*, z⟩ = 0`
(literal Stage 2) and when `⟨w*, z⟩ = 2 ≠ 1` (non-orthogonal Stage 2) over `ZMod 5`. -/
theorem bbeLiteralSimSK1_counterexamples :
    let wStar : Fin 1 → ZMod 5 := ![2]
    let zOrth : Fin 1 → ZMod 5 := ![0]
    let zNonOne : Fin 1 → ZMod 5 := ![1]
    let ηVec : Fin 1 → ZMod 5 := ![0]
    let α : Fin 1 → ZMod 5 := fun i => -(1 : ZMod 5) * wStar i * 1 + ηVec i
    let msk : BBEMSK 1 5 := ⟨α, 1 * 1⟩
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    dotProduct wStar zOrth = 0 ∧
      dotProduct wStar zNonOne ≠ 0 ∧
      dotProduct wStar zNonOne ≠ 1 ∧
      bbeLiteralSimSK1 5 (1 : ZMod 5) wStar zOrth ηVec 1 1 1 0 ≠
        (bbeKeyGenDet (1 : ZMod 5) msk zOrth ((1 : ZMod 5)⁻¹ * 1 + 0)).D ∧
      bbeLiteralSimSK1 5 (1 : ZMod 5) wStar zNonOne ηVec 1 1 1 0 ≠
        (bbeKeyGenDet (1 : ZMod 5) msk zNonOne ((1 : ZMod 5)⁻¹ * 1 + 0)).D := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro heq
    have hsub := bbeLiteralSimSK1_sub_real 5 (1 : ZMod 5) ![2] ![0] ![0] 1 1
      one_ne_zero 0
    dsimp only at hsub
    rw [← heq, sub_self] at hsub
    have hne : ((1 - dotProduct (![2] : Fin 1 → ZMod 5) ![0]) * 1 * 1 : ZMod 5) • (1 : ZMod 5) ≠
        0 := by
      simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, mul_zero, sub_zero, mul_one,
        smul_eq_mul]
      exact one_ne_zero
    exact hne hsub.symm
  · intro heq
    have hsub := bbeLiteralSimSK1_sub_real 5 (1 : ZMod 5) ![2] ![1] ![0] 1 1
      one_ne_zero 0
    dsimp only at hsub
    rw [← heq, sub_self] at hsub
    have hne : ((1 - dotProduct (![2] : Fin 1 → ZMod 5) ![1]) * 1 * 1 : ZMod 5) • (1 : ZMod 5) ≠
        0 := by
      simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, mul_one, smul_eq_mul]
      intro h0
      have h12 : (1 : ZMod 5) = 2 := sub_eq_zero.mp h0
      cases h12
    exact hne hsub.symm

/-! ### Repaired BBE-to-DBDH Reduction (`main.tex:509-568`) -/

/-- Simulated master public key in Stage 1 (`main.tex:521-526`) from DBDH elements
`v₀ = φ₂ • g`, `w₁ = φ₃ • g` and simulator randomness `η, ηVec`. -/
def bbeSimMPK (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (wStar ηVec : Fin n → ZMod q) (η : ZMod q) (v₀ w₁ : G) : BBEMPK n G GT :=
  { T := fun i => wStar i • g
    Y := e v₀ w₁
    gVec := fun i => (-η * wStar i) • v₀ + ηVec i • g }

/-- Repaired simulated private key in Stage 2/3 (`main.tex:530-540`) with the required factor
`γ⁻¹ = ⟨w*, z⟩⁻¹`: sets `t = (η * γ)⁻¹ * φ₃ + t'`. -/
def bbeSimSKDet [Fact q.Prime] (g : G) (wStar z ηVec : Fin n → ZMod q)
    (η t' : ZMod q) (v₀ w₁ : G) : BBESK G :=
  let γ := dotProduct wStar z
  let σ := dotProduct ηVec z
  { D := (-η * t' * γ) • v₀ + ((η * γ)⁻¹ * σ) • w₁ + (t' * σ) • g
    K := (η * γ)⁻¹ • w₁ + t' • g }

/-- Simulated Stage-2/3 key oracle in the DBDH reduction. -/
noncomputable def bbeSimKeyOracle [Fact q.Prime] (g : G)
    (wStar ηVec : Fin n → ZMod q) (η : ZMod q) (v₀ w₁ : G)
    (z : Fin n → ZMod q) : ProbComp (Option (BBESK G)) :=
  if dotProduct wStar z ≠ 0 then do
    let t' ← $ᵗ ZMod q
    return some (bbeSimSKDet q g wStar z ηVec η t' v₀ w₁)
  else
    pure none

/-- Simulated challenge ciphertext `E* = (φ + I_μ, u₀, {η_i • u₀})` (`main.tex:546`). -/
def bbeSimCT (ηVec : Fin n → ZMod q) (u₀ : G) (φ msg : GT) : BBECiphertext n G GT :=
  { cMsg := φ + msg
    c0 := u₀
    cVec := fun i => ηVec i • u₀ }

/-- **Repaired DBDH reduction distinguisher `B`** (`main.tex:509-568`): given a symmetric DBDH
instance `(u₀, _u₁, v₀, w₁, φ)`, simulates the selective-ID BBE game for adversary `A` using
`η ← (ZMod q)ˣ` and `t = (η * ⟨w*, z⟩)⁻¹ * φ₃ + t'`, and outputs `1` (`true`) iff `A` guesses
the hidden challenge bit `μ` correctly. -/
noncomputable def bbeToDBDH [Fact q.Prime] (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁)
    (u₀ _u₁ v₀ w₁ : G) (φ : GT) : ProbComp Bool := do
  let ⟨wStar, st₀⟩ ← A.init
  let η ← $ᵗ (ZMod q)ˣ
  let ηVec ← $ᵗ (Fin n → ZMod q)
  let mpk := bbeSimMPK q g e wStar ηVec η.1 v₀ w₁
  let oracle := bbeSimKeyOracle q g wStar ηVec η.1 v₀ w₁
  let ⟨⟨msg0, msg1⟩, st₁⟩ ← (A.stage2 st₀ mpk).run oracle
  let μ ← $ᵗ Bool
  let ct := bbeSimCT q ηVec u₀ φ (if μ then msg1 else msg0)
  let μ' ← (A.stage3 st₁ ct).run oracle
  return μ' == μ

/-! #### Exact Algebraic Simulation Identities -/

/-- Stage 1 algebraic identity (`main.tex:523-526`): `bbeSimMPK` matches `bbeSetupDet` with
`α_i = -η w*_i φ₂ + η_i` and `β = φ₂ φ₃`. -/
theorem bbeSimMPK_eq (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (wStar ηVec : Fin n → ZMod q) (η φ₂ φ₃ : ZMod q) :
    bbeSimMPK q g e wStar ηVec η (φ₂ • g) (φ₃ • g) =
      (bbeSetupDet g e wStar (fun i => -η * wStar i * φ₂ + ηVec i) (φ₂ * φ₃)).1 := by
  ext i
  · simp only [bbeSimMPK, bbeSetupDet_T]
  · simp only [bbeSimMPK, bbeSetupDet_Y, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
  · simp only [bbeSimMPK, bbeSetupDet_gVec, smul_smul, ← add_smul]

/-- Stage 2/3 algebraic identity (repaired `main.tex:533-540`): when `η ≠ 0` and `⟨w*, z⟩ ≠ 0`,
`bbeSimSKDet` equals `bbeKeyGenDet` with `t = (η * ⟨w*, z⟩)⁻¹ * φ₃ + t'`. -/
theorem bbeSimSKDet_eq [Fact q.Prime] (g : G) (wStar z ηVec : Fin n → ZMod q)
    {η : ZMod q} (hη : η ≠ 0) (φ₂ φ₃ t' : ZMod q) (hγ : dotProduct wStar z ≠ 0) :
    let α : Fin n → ZMod q := fun i => -η * wStar i * φ₂ + ηVec i
    let t : ZMod q := (η * dotProduct wStar z)⁻¹ * φ₃ + t'
    bbeSimSKDet q g wStar z ηVec η t' (φ₂ • g) (φ₃ • g) =
      bbeKeyGenDet g ⟨α, φ₂ * φ₃⟩ z t := by
  dsimp only [bbeSimSKDet]
  have hdot : dotProduct (fun i => -η * wStar i * φ₂ + ηVec i) z =
      -η * φ₂ * dotProduct wStar z + dotProduct ηVec z := by
    simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hη_γ : η * dotProduct wStar z ≠ 0 := mul_ne_zero hη hγ
  ext
  · simp only [bbeKeyGenDet_D]
    rw [hdot, smul_smul, smul_smul, ← add_smul, ← add_smul]
    congr 1
    have hcancel : (η * dotProduct wStar z)⁻¹ * φ₃ * (-η * φ₂ * dotProduct wStar z) =
        -(φ₂ * φ₃) := by
      calc (η * dotProduct wStar z)⁻¹ * φ₃ * (-η * φ₂ * dotProduct wStar z)
          = -((η * dotProduct wStar z)⁻¹ * (η * dotProduct wStar z)) * (φ₂ * φ₃) := by ring
        _ = -(φ₂ * φ₃) := by rw [inv_mul_cancel₀ hη_γ]; ring
    calc (-η * t' * dotProduct wStar z) * φ₂ +
          ((η * dotProduct wStar z)⁻¹ * dotProduct ηVec z) * φ₃ +
          t' * dotProduct ηVec z
        = φ₂ * φ₃ + -(φ₂ * φ₃) +
          ((η * dotProduct wStar z)⁻¹ * φ₃ * dotProduct ηVec z +
            t' * (-η * φ₂ * dotProduct wStar z + dotProduct ηVec z)) := by ring
      _ = φ₂ * φ₃ + (η * dotProduct wStar z)⁻¹ * φ₃ * (-η * φ₂ * dotProduct wStar z) +
          ((η * dotProduct wStar z)⁻¹ * φ₃ * dotProduct ηVec z +
            t' * (-η * φ₂ * dotProduct wStar z + dotProduct ηVec z)) := by rw [hcancel]
      _ = φ₂ * φ₃ + ((η * dotProduct wStar z)⁻¹ * φ₃ + t') *
          (-η * φ₂ * dotProduct wStar z + dotProduct ηVec z) := by ring
  · simp only [bbeKeyGenDet_K]
    rw [smul_smul, ← add_smul]

/-- Challenge ciphertext algebraic identity (`main.tex:550-558`): when `φ = (φ₁ φ₂ φ₃) • e(g, g)`,
`bbeSimCT` equals `bbeEncryptDet` with `r = φ₁` and `s = η * φ₁ * φ₂`. -/
theorem bbeSimCT_eq (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (wStar ηVec : Fin n → ZMod q) (η φ₁ φ₂ φ₃ : ZMod q) (msg : GT) :
    let α : Fin n → ZMod q := fun i => -η * wStar i * φ₂ + ηVec i
    let mpk := (bbeSetupDet g e wStar α (φ₂ * φ₃)).1
    bbeSimCT q ηVec (φ₁ • g) ((φ₁ * φ₂ * φ₃) • e g g) msg =
      bbeEncryptDet g mpk msg φ₁ (η * φ₁ * φ₂) := by
  ext i
  · simp only [bbeSimCT, bbeEncryptDet_cMsg, bbeSetupDet_Y, smul_smul]
    congr 2
    ring
  · simp only [bbeSimCT, bbeEncryptDet_c0]
  · simp only [bbeSimCT, bbeEncryptDet_cVec, bbeSetupDet_gVec, bbeSetupDet_T, smul_smul, ← add_smul]
    congr 1
    ring

/-- **Pointwise distributional equivalence of the simulated and real key oracles**: for every
`η ≠ 0`, `φ₂, φ₃ : ZMod q`, and every query `z : Fin n → ZMod q`, `bbeSimKeyOracle` has the
exact same `PMF` as `bbeKeyOracle` under `α_i = -η w*_i φ₂ + η_i` and `β = φ₂ φ₃`. -/
theorem eval_bbeSimKeyOracle_eq [Fact q.Prime] (g : G) (wStar ηVec : Fin n → ZMod q)
    {η : ZMod q} (hη : η ≠ 0) (φ₂ φ₃ : ZMod q) (z : Fin n → ZMod q) :
    ProbComp.eval (bbeSimKeyOracle q g wStar ηVec η (φ₂ • g) (φ₃ • g) z) =
      ProbComp.eval (bbeKeyOracle q g wStar
        ⟨fun i => -η * wStar i * φ₂ + ηVec i, φ₂ * φ₃⟩ z) := by
  by_cases hγ : dotProduct wStar z = 0
  · simp only [bbeSimKeyOracle, bbeKeyOracle, hγ, ne_eq, not_true_eq_false, ↓reduceIte]
  · simp only [bbeSimKeyOracle, bbeKeyOracle, ne_eq, hγ, not_false_eq_true, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, ProbComp.eval_map,
      eval_bbeKeyGen, PMF.map_bind, PMF.pure_map]
    have heq : (fun t' : ZMod q =>
        PMF.pure (some (bbeSimSKDet q g wStar z ηVec η t' (φ₂ • g) (φ₃ • g)))) =
      (fun t' : ZMod q =>
        PMF.pure (some (bbeKeyGenDet g ⟨fun i => -η * wStar i * φ₂ + ηVec i, φ₂ * φ₃⟩ z
          ((η * dotProduct wStar z)⁻¹ * φ₃ + t')))) := by
      funext t'
      rw [bbeSimSKDet_eq q g wStar z ηVec hη φ₂ φ₃ t' hγ]
    rw [heq]
    exact PMF.uniformOfFintype_bind_equiv (Equiv.addLeft ((η * dotProduct wStar z)⁻¹ * φ₃))
      (fun t => PMF.pure (some (bbeKeyGenDet g
        ⟨fun i => -η * wStar i * φ₂ + ηVec i, φ₂ * φ₃⟩ z t)))

/-! #### Random-World Perfect Hiding (`main.tex:567`) -/

/-- Pointwise random-world perfect hiding: for fixed `(u₀, u₁, v₀, w₁)` and uniform `δ ← ZMod q`,
`bbeToDBDH A u₀ u₁ v₀ w₁ (δ • e(g, g))` has the exact distribution of a fair coin. -/
private lemma eval_bbeToDBDH_random_pointwise [Fact q.Prime] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (he : Function.Surjective fun c : ZMod q => c • e g g)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) (u₀ u₁ v₀ w₁ : G) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun δ =>
      ProbComp.eval (bbeToDBDH q g e A u₀ u₁ v₀ w₁ (δ • e g g))) =
      PMF.uniformOfFintype Bool := by
  simp only [bbeToDBDH, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  rw [PMF.bind_comm]
  have h1 : ∀ x : (Fin n → ZMod q) × St₀,
      ((PMF.uniformOfFintype (ZMod q)).bind fun δ =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun ηVec =>
            (ProbComp.eval ((A.stage2 x.2 (bbeSimMPK q g e x.1 ηVec η.1 v₀ w₁)).run
              (bbeSimKeyOracle q g x.1 ηVec η.1 v₀ w₁))).bind fun y =>
              (PMF.uniformOfFintype Bool).bind fun μ =>
                (ProbComp.eval ((A.stage3 y.2
                  (bbeSimCT q ηVec u₀ (δ • e g g) (if μ then y.1.2 else y.1.1))).run
                  (bbeSimKeyOracle q g x.1 ηVec η.1 v₀ w₁))).bind fun μ' =>
                  PMF.pure (μ' == μ)) = PMF.uniformOfFintype Bool := by
    intro ⟨wStar, st₀⟩
    rw [PMF.bind_comm]
    have h2 : ∀ η : (ZMod q)ˣ,
        ((PMF.uniformOfFintype (ZMod q)).bind fun δ =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun ηVec =>
            (ProbComp.eval ((A.stage2 st₀ (bbeSimMPK q g e wStar ηVec η.1 v₀ w₁)).run
              (bbeSimKeyOracle q g wStar ηVec η.1 v₀ w₁))).bind fun y =>
              (PMF.uniformOfFintype Bool).bind fun μ =>
                (ProbComp.eval ((A.stage3 y.2
                  (bbeSimCT q ηVec u₀ (δ • e g g) (if μ then y.1.2 else y.1.1))).run
                  (bbeSimKeyOracle q g wStar ηVec η.1 v₀ w₁))).bind fun μ' =>
                  PMF.pure (μ' == μ)) = PMF.uniformOfFintype Bool := by
      intro η
      rw [PMF.bind_comm]
      have h3 : ∀ ηVec : Fin n → ZMod q,
          ((PMF.uniformOfFintype (ZMod q)).bind fun δ =>
            (ProbComp.eval ((A.stage2 st₀ (bbeSimMPK q g e wStar ηVec η.1 v₀ w₁)).run
              (bbeSimKeyOracle q g wStar ηVec η.1 v₀ w₁))).bind fun y =>
              (PMF.uniformOfFintype Bool).bind fun μ =>
                (ProbComp.eval ((A.stage3 y.2
                  (bbeSimCT q ηVec u₀ (δ • e g g) (if μ then y.1.2 else y.1.1))).run
                  (bbeSimKeyOracle q g wStar ηVec η.1 v₀ w₁))).bind fun μ' =>
                  PMF.pure (μ' == μ)) = PMF.uniformOfFintype Bool := by
        intro ηVec
        rw [PMF.bind_comm]
        have h4 : ∀ y : (GT × GT) × St₁,
            ((PMF.uniformOfFintype (ZMod q)).bind fun δ =>
              (PMF.uniformOfFintype Bool).bind fun μ =>
                (ProbComp.eval ((A.stage3 y.2
                  (bbeSimCT q ηVec u₀ (δ • e g g) (if μ then y.1.2 else y.1.1))).run
                  (bbeSimKeyOracle q g wStar ηVec η.1 v₀ w₁))).bind fun μ' =>
                  PMF.pure (μ' == μ)) = PMF.uniformOfFintype Bool := by
          intro ⟨⟨msg0, msg1⟩, st₁⟩
          rw [PMF.bind_comm]
          have hmask : ∀ μ : Bool,
              ((PMF.uniformOfFintype (ZMod q)).bind fun δ =>
                (ProbComp.eval ((A.stage3 st₁
                  (bbeSimCT q ηVec u₀ (δ • e g g) (if μ then msg1 else msg0))).run
                  (bbeSimKeyOracle q g wStar ηVec η.1 v₀ w₁))).bind fun μ' =>
                  PMF.pure (μ' == μ)) =
              ((PMF.uniformOfFintype (ZMod q)).bind fun δ =>
                ProbComp.eval ((A.stage3 st₁
                  { cMsg := δ • e g g, c0 := u₀, cVec := fun i => ηVec i • u₀ }).run
                  (bbeSimKeyOracle q g wStar ηVec η.1 v₀ w₁))).map (fun μ' => μ' == μ) := by
            intro μ
            rw [PMF.map_bind]
            have hf : ∀ c : GT,
                (ProbComp.eval ((A.stage3 st₁
                  { cMsg := c, c0 := u₀, cVec := fun i => ηVec i • u₀ }).run
                  (bbeSimKeyOracle q g wStar ηVec η.1 v₀ w₁))).bind
                  (fun μ' => PMF.pure (μ' == μ)) =
                (ProbComp.eval ((A.stage3 st₁
                  { cMsg := c, c0 := u₀, cVec := fun i => ηVec i • u₀ }).run
                  (bbeSimKeyOracle q g wStar ηVec η.1 v₀ w₁))).map (fun μ' => μ' == μ) := by
              intro c; rfl
            simpa only [bbeSimCT, hf] using
              uniformOfFintype_bind_smul_add he (if μ then msg1 else msg0)
                (fun c => (ProbComp.eval ((A.stage3 st₁
                  { cMsg := c, c0 := u₀, cVec := fun i => ηVec i • u₀ }).run
                  (bbeSimKeyOracle q g wStar ηVec η.1 v₀ w₁))).map (fun μ' => μ' == μ))
          simp_rw [hmask]
          exact Game.uniform_bool_bind_map_beq_const _
        simp only [h4, PMF.bind_const]
      simp only [h3, PMF.bind_const]
    simp only [h2, PMF.bind_const]
  simp only [h1, PMF.bind_const]

/-- **Random-world perfect hiding**: in the random DBDH world (`φ = δ • e(g, g)` for uniform
`δ ← ZMod q`), whenever `c ↦ c • e(g, g)` is surjective onto `GT`, the masked challenge message
`δ • e(g, g) + I_μ` is independent of `μ`, so `bbeToDBDH A` outputs `true` with probability
exactly `1/2`. -/
theorem eval_dbdhRandomExperiment_bbeToDBDH [Fact q.Prime] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (he : Function.Surjective fun c : ZMod q => c • e g g)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) :
    ProbComp.eval (dbdhRandomExperiment q g g (e g g) (bbeToDBDH q g e A)) =
      PMF.uniformOfFintype Bool := by
  rw [eval_dbdhRandomExperiment]
  simp only [eval_bbeToDBDH_random_pointwise q g e he A, PMF.bind_const]

/-! #### Unit-Scalar Exact Reduction & Full-`ZMod q` Statistical Coupling -/

/-- Core post-initialization BBE experiment parameterized by explicit `(α, β, r, s)`. -/
private noncomputable def bbeCoreGame [NeZero q] (g : G) (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁)
    (wStar : Fin n → ZMod q) (st₀ : St₀) (α : Fin n → ZMod q) (β r s : ZMod q) : Game :=
  let mpk := (bbeSetupDet g e wStar α β).1
  let oracle := bbeKeyOracle q g wStar ⟨α, β⟩
  (ProbComp.eval ((A.stage2 st₀ mpk).run oracle)).bind fun y =>
    (PMF.uniformOfFintype Bool).bind fun μ =>
      (ProbComp.eval ((A.stage3 y.2 (bbeEncryptDet g mpk (if μ then y.1.2 else y.1.1) r s)).run
        oracle)).bind fun μ' =>
        PMF.pure (μ' == μ)

private lemma eval_bbeSelectiveExperiment_eq [NeZero q] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) :
    ProbComp.eval (bbeSelectiveExperiment q g e A) =
      (ProbComp.eval A.init).bind fun x =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun β =>
            (PMF.uniformOfFintype (ZMod q)).bind fun r =>
              (PMF.uniformOfFintype (ZMod q)).bind fun s =>
                bbeCoreGame q g e A x.1 x.2 α β r s := by
  simp only [bbeSelectiveExperiment, bbeCoreGame,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    eval_bbeSetup, eval_bbeEncrypt, PMF.bind_bind, PMF.pure_bind]
  congr 1; funext ⟨wStar, st₀⟩
  congr 1; funext α
  congr 1; funext β
  have hm : ∀ y : (GT × GT) × St₁,
      ((PMF.uniformOfFintype Bool).bind fun μ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).bind fun s =>
            (ProbComp.eval ((A.stage3 y.2
              (bbeEncryptDet g (bbeSetupDet g e wStar α β).1
                (if μ then y.1.2 else y.1.1) r s)).run
              (bbeKeyOracle q g wStar (bbeSetupDet g e wStar α β).2))).bind fun μ' =>
              PMF.pure (μ' == μ)) =
      (PMF.uniformOfFintype (ZMod q)).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)).bind fun s =>
          (PMF.uniformOfFintype Bool).bind fun μ =>
            (ProbComp.eval ((A.stage3 y.2
              (bbeEncryptDet g (bbeSetupDet g e wStar α β).1
                (if μ then y.1.2 else y.1.1) r s)).run
              (bbeKeyOracle q g wStar (bbeSetupDet g e wStar α β).2))).bind fun μ' =>
              PMF.pure (μ' == μ) := by
    intro y
    rw [PMF.bind_comm]
    congr 1; funext r
    rw [PMF.bind_comm]
  simp_rw [hm]
  rw [PMF.bind_comm]
  congr 1; funext r
  rw [PMF.bind_comm]
  congr 1; funext s
  have hmsk : (bbeSetupDet g e wStar α β).2 = ⟨α, β⟩ := by
    ext <;> simp
  simp only [hmsk]

private lemma eval_bbeSelectiveUnitsExperiment_eq [Fact q.Prime] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) :
    ProbComp.eval (bbeSelectiveUnitsExperiment q g e A) =
      (ProbComp.eval A.init).bind fun x =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)ˣ).bind fun β =>
            (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
              (PMF.uniformOfFintype (ZMod q)ˣ).bind fun s =>
                bbeCoreGame q g e A x.1 x.2 α β.1 r.1 s.1 := by
  simp only [bbeSelectiveUnitsExperiment, bbeCoreGame,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    eval_bbeSetupUnits, eval_bbeEncryptUnits, PMF.bind_bind, PMF.pure_bind]
  congr 1; funext ⟨wStar, st₀⟩
  congr 1; funext α
  congr 1; funext β
  have hm : ∀ y : (GT × GT) × St₁,
      ((PMF.uniformOfFintype Bool).bind fun μ =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)ˣ).bind fun s =>
            (ProbComp.eval ((A.stage3 y.2
              (bbeEncryptDet g (bbeSetupDet g e wStar α β.1).1
                (if μ then y.1.2 else y.1.1) r.1 s.1)).run
              (bbeKeyOracle q g wStar (bbeSetupDet g e wStar α β.1).2))).bind fun μ' =>
              PMF.pure (μ' == μ)) =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun s =>
          (PMF.uniformOfFintype Bool).bind fun μ =>
            (ProbComp.eval ((A.stage3 y.2
              (bbeEncryptDet g (bbeSetupDet g e wStar α β.1).1
                (if μ then y.1.2 else y.1.1) r.1 s.1)).run
              (bbeKeyOracle q g wStar (bbeSetupDet g e wStar α β.1).2))).bind fun μ' =>
              PMF.pure (μ' == μ) := by
    intro y
    rw [PMF.bind_comm]
    congr 1; funext r
    rw [PMF.bind_comm]
  simp_rw [hm]
  rw [PMF.bind_comm]
  congr 1; funext r
  rw [PMF.bind_comm]
  congr 1; funext s
  have hmsk : (bbeSetupDet g e wStar α β.1).2 = ⟨α, β.1⟩ := by
    ext <;> simp
  simp only [hmsk]

private lemma eval_bbeToDBDH_real_pointwise [Fact q.Prime] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) (φ₁ φ₂ φ₃ : ZMod q) :
    ProbComp.eval (bbeToDBDH q g e A (φ₁ • g) (φ₁ • g) (φ₂ • g) (φ₃ • g)
        ((φ₁ * φ₂ * φ₃) • e g g)) =
      (ProbComp.eval A.init).bind fun x =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
            bbeCoreGame q g e A x.1 x.2 α (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂) := by
  simp only [bbeToDBDH, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
  congr 1; funext ⟨wStar, st₀⟩
  have hη : ∀ η : (ZMod q)ˣ,
      ((PMF.uniformOfFintype (Fin n → ZMod q)).bind fun ηVec =>
        (ProbComp.eval ((A.stage2 st₀
          (bbeSimMPK q g e wStar ηVec η.1 (φ₂ • g) (φ₃ • g))).run
          (bbeSimKeyOracle q g wStar ηVec η.1 (φ₂ • g) (φ₃ • g)))).bind fun y =>
          (PMF.uniformOfFintype Bool).bind fun μ =>
            (ProbComp.eval ((A.stage3 y.2
              (bbeSimCT q ηVec (φ₁ • g) ((φ₁ * φ₂ * φ₃) • e g g)
                (if μ then y.1.2 else y.1.1))).run
              (bbeSimKeyOracle q g wStar ηVec η.1 (φ₂ • g) (φ₃ • g)))).bind fun μ' =>
              PMF.pure (μ' == μ)) =
      (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
        bbeCoreGame q g e A wStar st₀ α (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂) := by
    intro η
    have hstep : ∀ ηVec : Fin n → ZMod q,
        ((ProbComp.eval ((A.stage2 st₀
          (bbeSimMPK q g e wStar ηVec η.1 (φ₂ • g) (φ₃ • g))).run
          (bbeSimKeyOracle q g wStar ηVec η.1 (φ₂ • g) (φ₃ • g)))).bind fun y =>
          (PMF.uniformOfFintype Bool).bind fun μ =>
            (ProbComp.eval ((A.stage3 y.2
              (bbeSimCT q ηVec (φ₁ • g) ((φ₁ * φ₂ * φ₃) • e g g)
                (if μ then y.1.2 else y.1.1))).run
              (bbeSimKeyOracle q g wStar ηVec η.1 (φ₂ • g) (φ₃ • g)))).bind fun μ' =>
              PMF.pure (μ' == μ)) =
        bbeCoreGame q g e A wStar st₀ (fun i => -η.1 * wStar i * φ₂ + ηVec i)
          (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂) := by
      intro ηVec
      have horacle :
          (fun z => ProbComp.eval (bbeSimKeyOracle q g wStar ηVec η.1 (φ₂ • g) (φ₃ • g) z)) =
          (fun z => ProbComp.eval (bbeKeyOracle q g wStar
            ⟨fun i => -η.1 * wStar i * φ₂ + ηVec i, φ₂ * φ₃⟩ z)) :=
        funext fun z => eval_bbeSimKeyOracle_eq q g wStar ηVec η.ne_zero φ₂ φ₃ z
      have hct : ∀ msg : GT,
          bbeSimCT q ηVec (φ₁ • g) ((φ₁ * φ₂ * φ₃) • e g g) msg =
            bbeEncryptDet g (bbeSetupDet g e wStar
              (fun i => -η.1 * wStar i * φ₂ + ηVec i) (φ₂ * φ₃)).1 msg φ₁ (η.1 * φ₁ * φ₂) :=
        fun msg => bbeSimCT_eq q g e wStar ηVec η.1 φ₁ φ₂ φ₃ msg
      simp only [bbeCoreGame, bbeSimMPK_eq, hct, ProbOracleComp.eval_run, horacle]
    simp_rw [hstep]
    exact PMF.uniformOfFintype_bind_equiv
      (Equiv.addLeft (fun i : Fin n => -η.1 * wStar i * φ₂))
      (fun α => bbeCoreGame q g e A wStar st₀ α (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂))
  simp_rw [hη]
  exact PMF.bind_comm _ _ _

/-- Reparametrization of four independent uniform draws on `(ZMod q)ˣ`:
`(φ₂ * φ₃, φ₁, η * φ₁ * φ₂)` has the exact uniform distribution on `((ZMod q)ˣ)³`. -/
private lemma bind_units_triple_eq [Fact q.Prime] {α : Type*}
    (F : ZMod q → ZMod q → ZMod q → PMF α) :
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun φ₁ =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun φ₂ =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun φ₃ =>
          (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
            F (φ₂.1 * φ₃.1) φ₁.1 (η.1 * φ₁.1 * φ₂.1)) =
    (PMF.uniformOfFintype (ZMod q)ˣ).bind fun β =>
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun s =>
          F β.1 r.1 s.1 := by
  have hinner : ∀ (φ₁ φ₂ : (ZMod q)ˣ),
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun φ₃ =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
          F (φ₂.1 * φ₃.1) φ₁.1 (η.1 * φ₁.1 * φ₂.1)) =
      (PMF.uniformOfFintype (ZMod q)ˣ).bind fun β =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun s =>
          F β.1 φ₁.1 s.1 := by
    intro φ₁ φ₂
    have hη : ∀ φ₃ : (ZMod q)ˣ,
        ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
          F (φ₂.1 * φ₃.1) φ₁.1 (η.1 * φ₁.1 * φ₂.1)) =
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun s =>
          F (φ₂.1 * φ₃.1) φ₁.1 s.1 := by
      intro φ₃
      have hmul : ∀ η : (ZMod q)ˣ,
          η.1 * φ₁.1 * φ₂.1 = ((Equiv.mulRight (φ₁ * φ₂)) η).1 := by
        intro η
        simp [mul_assoc]
      simp_rw [hmul]
      exact PMF.uniformOfFintype_bind_equiv (Equiv.mulRight (φ₁ * φ₂))
        (fun s => F (φ₂.1 * φ₃.1) φ₁.1 s.1)
    simp_rw [hη]
    have hβ : ∀ φ₃ : (ZMod q)ˣ, φ₂.1 * φ₃.1 = ((Equiv.mulLeft φ₂) φ₃).1 := fun _ => rfl
    simp_rw [hβ]
    exact PMF.uniformOfFintype_bind_equiv (Equiv.mulLeft φ₂)
      (fun β => (PMF.uniformOfFintype (ZMod q)ˣ).bind fun s => F β.1 φ₁.1 s.1)
  simp_rw [hinner, PMF.bind_const]
  exact PMF.bind_comm _ _ _

/-- Real DBDH experiment sampling exponents from `(ZMod q)ˣ`. -/
noncomputable def dbdhRealUnitsExperiment [Fact q.Prime] (g : G) (gT : GT)
    (D : G → G → G → G → GT → ProbComp Bool) : Experiment := do
  let φ₁ ← $ᵗ (ZMod q)ˣ
  let φ₂ ← $ᵗ (ZMod q)ˣ
  let φ₃ ← $ᵗ (ZMod q)ˣ
  D (φ₁.1 • g) (φ₁.1 • g) (φ₂.1 • g) (φ₃.1 • g) ((φ₁.1 * φ₂.1 * φ₃.1) • gT)

/-- Random DBDH experiment sampling exponents from `(ZMod q)ˣ` and mask `δ` from `ZMod q`. -/
noncomputable def dbdhRandomUnitsExperiment [Fact q.Prime] (g : G) (gT : GT)
    (D : G → G → G → G → GT → ProbComp Bool) : Experiment := do
  let φ₁ ← $ᵗ (ZMod q)ˣ
  let φ₂ ← $ᵗ (ZMod q)ˣ
  let φ₃ ← $ᵗ (ZMod q)ˣ
  let δ ← $ᵗ ZMod q
  D (φ₁.1 • g) (φ₁.1 • g) (φ₂.1 • g) (φ₃.1 • g) (δ • gT)

/-- Unit-scalar DBDH distinguishing advantage. -/
noncomputable def dbdhUnitsAdvantage [Fact q.Prime] (g : G) (gT : GT)
    (D : G → G → G → G → GT → ProbComp Bool) : ℝ≥0 :=
  Experiment.advantage (dbdhRealUnitsExperiment q g gT D) (dbdhRandomUnitsExperiment q g gT D)

/-- **Exact unit-scalar real-world equivalence**: in the unit-scalar regime, running `bbeToDBDH A`
in `dbdhRealUnitsExperiment` has the EXACT same output distribution as
`bbeSelectiveUnitsExperiment`. -/
theorem eval_dbdhRealUnitsExperiment_bbeToDBDH [Fact q.Prime] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) :
    ProbComp.eval (dbdhRealUnitsExperiment q g (e g g) (bbeToDBDH q g e A)) =
      ProbComp.eval (bbeSelectiveUnitsExperiment q g e A) := by
  rw [eval_bbeSelectiveUnitsExperiment_eq]
  simp only [dbdhRealUnitsExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    eval_bbeToDBDH_real_pointwise]
  have h2 : ∀ φ₁ : (ZMod q)ˣ,
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun φ₂ =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun φ₃ =>
          (ProbComp.eval A.init).bind fun x =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
              (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
                bbeCoreGame q g e A x.1 x.2 α (φ₂.1 * φ₃.1) φ₁.1 (η.1 * φ₁.1 * φ₂.1)) =
      (ProbComp.eval A.init).bind fun x =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)ˣ).bind fun φ₂ =>
            (PMF.uniformOfFintype (ZMod q)ˣ).bind fun φ₃ =>
              (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
                bbeCoreGame q g e A x.1 x.2 α (φ₂.1 * φ₃.1) φ₁.1 (η.1 * φ₁.1 * φ₂.1) := by
    intro φ₁
    have h3 : ∀ φ₂ : (ZMod q)ˣ,
        ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun φ₃ =>
          (ProbComp.eval A.init).bind fun x =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
              (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
                bbeCoreGame q g e A x.1 x.2 α (φ₂.1 * φ₃.1) φ₁.1 (η.1 * φ₁.1 * φ₂.1)) =
        (ProbComp.eval A.init).bind fun x =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
            (PMF.uniformOfFintype (ZMod q)ˣ).bind fun φ₃ =>
              (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
                bbeCoreGame q g e A x.1 x.2 α (φ₂.1 * φ₃.1) φ₁.1 (η.1 * φ₁.1 * φ₂.1) := by
      intro φ₂
      rw [PMF.bind_comm]
      congr 1; funext x
      rw [PMF.bind_comm]
    simp_rw [h3]
    rw [PMF.bind_comm]
    congr 1; funext x
    rw [PMF.bind_comm]
  simp_rw [h2]
  rw [PMF.bind_comm]
  congr 1; funext x
  rw [PMF.bind_comm]
  congr 1; funext α
  exact bind_units_triple_eq q (bbeCoreGame q g e A x.1 x.2 α)

/-- In the unit-scalar random DBDH world, `bbeToDBDH A` also outputs a fair coin. -/
theorem eval_dbdhRandomUnitsExperiment_bbeToDBDH [Fact q.Prime] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (he : Function.Surjective fun c : ZMod q => c • e g g)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) :
    ProbComp.eval (dbdhRandomUnitsExperiment q g (e g g) (bbeToDBDH q g e A)) =
      PMF.uniformOfFintype Bool := by
  simp only [dbdhRandomUnitsExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    eval_bbeToDBDH_random_pointwise q g e he A, PMF.bind_const]

/-- **Exact Unit-Scalar Security Reduction** (matching the exact advantage equality stated in
Section IV.B.2, `main.tex:567`): when `β, r, s` and `φ₁, φ₂, φ₃` are sampled uniformly from
`(ZMod q)ˣ`, `bbeUnitsAdvantage = dbdhUnitsAdvantage (bbeToDBDH A)` identically. -/
theorem bbeUnitsAdvantage_eq_dbdhUnitsAdvantage [Fact q.Prime] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (he : Function.Surjective fun c : ZMod q => c • e g g)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) :
    bbeUnitsAdvantage q g e A = dbdhUnitsAdvantage q g (e g g) (bbeToDBDH q g e A) := by
  simp only [bbeUnitsAdvantage, dbdhUnitsAdvantage, Experiment.advantage, Game.guessingAdvantage,
    eval_dbdhRealUnitsExperiment_bbeToDBDH, eval_dbdhRandomUnitsExperiment_bbeToDBDH q g e he]

/-! #### Full-`ZMod q` Coupling Bound (`≤ 3 / q`) & Concrete DBDH Reduction -/

/-- Exact sum-reindexing lemma: for any `F : ZMod q → ZMod q → ZMod q → ℝ≥0∞` and prime `q`,
the sum of `F` over nonzero triples `(β, r, s) ∈ (ZMod q)³` equals the sum over
`((ZMod q)ˣ)³`, and also equals the `(ZMod q)ˣ`-averaged sum of `F (φ₂ φ₃) φ₁ (η φ₁ φ₂)` over
nonzero `(φ₁, φ₂, φ₃)`. -/
private lemma sum_nonzero_triple_eq_units [Fact q.Prime]
    (F : ZMod q → ZMod q → ZMod q → ℝ≥0∞) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod q × ZMod q × ZMod q =>
        x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0), F x.1 x.2.1 x.2.2 =
      ∑ u : (ZMod q)ˣ × (ZMod q)ˣ × (ZMod q)ˣ, F u.1.1 u.2.1.1 u.2.2.1 := by
  refine (Finset.sum_bij (fun u _ => (u.1.1, u.2.1.1, u.2.2.1)) ?_ ?_ ?_ ?_).symm
  · intro u _
    simp [Units.ne_zero]
  · intro u₁ _ u₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Units.ext h.1) (Prod.ext (Units.ext h.2.1) (Units.ext h.2.2))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨(Units.mk0 x.1 hx.1, Units.mk0 x.2.1 hx.2.1, Units.mk0 x.2.2 hx.2.2),
      Finset.mem_univ _, ?_⟩
    simp
  · intro _ _
    rfl

private lemma card_zmod_units [Fact q.Prime] : Fintype.card (ZMod q)ˣ = q - 1 := by
  have h := Fintype.card_units (α := ZMod q)
  rw [ZMod.card] at h
  omega

/-- Number of nonzero triples in `(ZMod q)³` is `(q - 1)³`. -/
private lemma card_filter_nonzero_triple [Fact q.Prime] :
    (Finset.univ.filter (fun x : ZMod q × ZMod q × ZMod q =>
      x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0)).card = (q - 1) ^ 3 := by
  have hcard_u : Fintype.card (ZMod q)ˣ = q - 1 := card_zmod_units q
  have hbij :
      (Finset.univ.filter (fun x : ZMod q × ZMod q × ZMod q =>
        x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0)).card =
      Fintype.card ((ZMod q)ˣ × (ZMod q)ˣ × (ZMod q)ˣ) := by
    refine (Finset.card_bij (fun u _ => (u.1.1, u.2.1.1, u.2.2.1)) ?_ ?_ ?_).symm
    · intro u _
      simp [Units.ne_zero]
    · intro u₁ _ u₂ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Units.ext h.1) (Prod.ext (Units.ext h.2.1) (Units.ext h.2.2))
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(Units.mk0 x.1 hx.1, Units.mk0 x.2.1 hx.2.1, Units.mk0 x.2.2 hx.2.2),
        Finset.mem_univ _, ?_⟩
      simp
  rw [hbij, Fintype.card_prod, Fintype.card_prod, hcard_u]
  ring

/-- Statistical-distance coupling between uniform `(β, r, s) ∈ (ZMod q)³` and
`(φ₂ * φ₃, φ₁, η * φ₁ * φ₂)` with `φ₁, φ₂, φ₃ ← ZMod q` and `η ← (ZMod q)ˣ`:
their games differ in acceptance probability by at most `3 / q`. -/
private lemma advantage_zmod_triple_le [Fact q.Prime]
    (F : ZMod q → ZMod q → ZMod q → Game) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun β =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).bind fun s => F β r s)
      ((PMF.uniformOfFintype (ZMod q)).bind fun φ₁ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun φ₂ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun φ₃ =>
            (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
              F (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂)) ≤
      (3 : ℝ≥0) / q := by
  set P₁ : Game := (PMF.uniformOfFintype (ZMod q)).bind fun β =>
    (PMF.uniformOfFintype (ZMod q)).bind fun r =>
      (PMF.uniformOfFintype (ZMod q)).bind fun s => F β r s
  set P₂ : Game := (PMF.uniformOfFintype (ZMod q)).bind fun φ₁ =>
    (PMF.uniformOfFintype (ZMod q)).bind fun φ₂ =>
      (PMF.uniformOfFintype (ZMod q)).bind fun φ₃ =>
        (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
          F (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂)
  set c : ℝ≥0∞ := ((q : ℝ≥0∞)⁻¹) ^ 3
  set good : Finset (ZMod q × ZMod q × ZMod q) :=
    Finset.univ.filter (fun x => x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0)
  set bad : Finset (ZMod q × ZMod q × ZMod q) :=
    Finset.univ.filter (fun x => ¬ (x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0))
  let f₁ : ZMod q × ZMod q × ZMod q → ℝ≥0∞ := fun x => F x.1 x.2.1 x.2.2 true
  let f₂ : ZMod q × ZMod q × ZMod q → ℝ≥0∞ := fun x =>
    ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
      F (x.2.1 * x.2.2) x.1 (η.1 * x.1 * x.2.1)) true
  have hP₁ : P₁ true = c * ∑ x : ZMod q × ZMod q × ZMod q, f₁ x := by
    simp only [P₁, PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card,
      tsum_fintype, ← Finset.mul_sum, Fintype.sum_prod_type, f₁, c]
    rw [pow_three, mul_assoc, mul_assoc]
  have hP₂ : P₂ true = c * ∑ x : ZMod q × ZMod q × ZMod q, f₂ x := by
    simp only [P₂, PMF.bind_apply, PMF.uniformOfFintype_apply, ZMod.card,
      tsum_fintype, ← Finset.mul_sum, Fintype.sum_prod_type, f₂, c]
    rw [pow_three, mul_assoc, mul_assoc]
  have hgood_eq : ∑ x ∈ good, f₁ x = ∑ x ∈ good, f₂ x := by
    have h1 := sum_nonzero_triple_eq_units q (fun a b d => F a b d true)
    have h2 := sum_nonzero_triple_eq_units q (fun a b d =>
      ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun η => F (b * d) a (η.1 * a * b)) true)
    change ∑ x ∈ good, F x.1 x.2.1 x.2.2 true =
      ∑ x ∈ good, ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
        F (x.2.1 * x.2.2) x.1 (η.1 * x.1 * x.2.1)) true
    rw [h1, h2]
    have hcard_pos : (Fintype.card (ZMod q)ˣ : ℝ≥0∞) ≠ 0 := by
      rw [card_zmod_units q]
      have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
      exact_mod_cast (by omega : q - 1 ≠ 0)
    have hcard_top : (Fintype.card (ZMod q)ˣ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hexpand : ∀ u : (ZMod q)ˣ × (ZMod q)ˣ × (ZMod q)ˣ,
        ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
          F (u.2.1.1 * u.2.2.1) u.1.1 (η.1 * u.1.1 * u.2.1.1)) true =
        (Fintype.card (ZMod q)ˣ : ℝ≥0∞)⁻¹ *
          ∑ η : (ZMod q)ˣ, F (u.2.1.1 * u.2.2.1) u.1.1 (η.1 * u.1.1 * u.2.1.1) true := by
      intro u
      rw [PMF.bind_apply, tsum_fintype]
      simp_rw [PMF.uniformOfFintype_apply]
      rw [← Finset.mul_sum]
    simp_rw [hexpand]
    rw [← Finset.mul_sum]
    simp_rw [Fintype.sum_prod_type]
    have h4 :
        ∑ φ₁ : (ZMod q)ˣ, ∑ φ₂ : (ZMod q)ˣ, ∑ φ₃ : (ZMod q)ˣ, ∑ η : (ZMod q)ˣ,
          F (φ₂.1 * φ₃.1) φ₁.1 (η.1 * φ₁.1 * φ₂.1) true =
        (Fintype.card (ZMod q)ˣ : ℝ≥0∞) *
          ∑ β : (ZMod q)ˣ, ∑ r : (ZMod q)ˣ, ∑ s : (ZMod q)ˣ, F β.1 r.1 s.1 true := by
      have hinner : ∀ (φ₁ φ₂ : (ZMod q)ˣ),
          ∑ φ₃ : (ZMod q)ˣ, ∑ η : (ZMod q)ˣ,
            F (φ₂.1 * φ₃.1) φ₁.1 (η.1 * φ₁.1 * φ₂.1) true =
          ∑ β : (ZMod q)ˣ, ∑ s : (ZMod q)ˣ, F β.1 φ₁.1 s.1 true := by
        intro φ₁ φ₂
        have hη : ∀ φ₃ : (ZMod q)ˣ,
            ∑ η : (ZMod q)ˣ, F (φ₂.1 * φ₃.1) φ₁.1 (η.1 * φ₁.1 * φ₂.1) true =
              ∑ s : (ZMod q)ˣ, F (φ₂.1 * φ₃.1) φ₁.1 s.1 true := by
          intro φ₃
          have hmul : ∀ η : (ZMod q)ˣ,
              η.1 * φ₁.1 * φ₂.1 = ((Equiv.mulRight (φ₁ * φ₂)) η).1 := by
            intro η; simp [mul_assoc]
          simp_rw [hmul]
          exact Equiv.sum_comp (Equiv.mulRight (φ₁ * φ₂))
            (fun s : (ZMod q)ˣ => F (φ₂.1 * φ₃.1) φ₁.1 s.1 true)
        simp_rw [hη]
        have hβ : ∀ φ₃ : (ZMod q)ˣ, φ₂.1 * φ₃.1 = ((Equiv.mulLeft φ₂) φ₃).1 := fun _ => rfl
        simp_rw [hβ]
        exact Equiv.sum_comp (Equiv.mulLeft φ₂)
          (fun β : (ZMod q)ˣ => ∑ s : (ZMod q)ˣ, F β.1 φ₁.1 s.1 true)
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    rw [h4, ← mul_assoc, ENNReal.inv_mul_cancel hcard_pos hcard_top, one_mul]
  have hbad_card : bad.card = q ^ 3 - (q - 1) ^ 3 := by
    have htot : good.card + bad.card = Fintype.card (ZMod q × ZMod q × ZMod q) :=
      Finset.card_filter_add_card_filter_not _
    rw [card_filter_nonzero_triple, Fintype.card_prod, Fintype.card_prod, ZMod.card] at htot
    have hpow : q * (q * q) = q ^ 3 := by ring
    omega
  have hbad_le₁ : ∑ x ∈ bad, f₁ x ≤ bad.card := by
    calc ∑ x ∈ bad, f₁ x ≤ ∑ _x ∈ bad, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun x _ => PMF.coe_le_one _ true
      _ = bad.card := by simp
  have hbad_le₂ : ∑ x ∈ bad, f₂ x ≤ bad.card := by
    calc ∑ x ∈ bad, f₂ x ≤ ∑ _x ∈ bad, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun x _ => PMF.coe_le_one _ true
      _ = bad.card := by simp
  have hsplit₁ : ∑ x : ZMod q × ZMod q × ZMod q, f₁ x =
      (∑ x ∈ good, f₁ x) + ∑ x ∈ bad, f₁ x :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ f₁).symm
  have hsplit₂ : ∑ x : ZMod q × ZMod q × ZMod q, f₂ x =
      (∑ x ∈ good, f₂ x) + ∑ x ∈ bad, f₂ x :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ f₂).symm
  set B : ℝ≥0∞ := c * (bad.card : ℝ≥0∞)
  have hB_top : B ≠ ⊤ := by
    have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hq0))
      (ENNReal.natCast_ne_top _)
  have hle12 : P₁ true ≤ P₂ true + B := by
    rw [hP₁, hP₂, hsplit₁, hsplit₂, mul_add, mul_add, hgood_eq]
    calc c * ∑ x ∈ good, f₂ x + c * ∑ x ∈ bad, f₁ x
        ≤ c * ∑ x ∈ good, f₂ x + B := add_le_add_right (mul_le_mul_right hbad_le₁ c) _
      _ ≤ (c * ∑ x ∈ good, f₂ x + c * ∑ x ∈ bad, f₂ x) + B := by
          rw [add_assoc]
          exact add_le_add_right le_add_self _
  have hle21 : P₂ true ≤ P₁ true + B := by
    rw [hP₁, hP₂, hsplit₁, hsplit₂, mul_add, mul_add, ← hgood_eq]
    calc c * ∑ x ∈ good, f₁ x + c * ∑ x ∈ bad, f₂ x
        ≤ c * ∑ x ∈ good, f₁ x + B := add_le_add_right (mul_le_mul_right hbad_le₂ c) _
      _ ≤ (c * ∑ x ∈ good, f₁ x + c * ∑ x ∈ bad, f₁ x) + B := by
          rw [add_assoc]
          exact add_le_add_right le_add_self _
  have hadv := Game.advantage_le_of_apply_le hB_top hle12 hle21
  rw [← NNReal.coe_le_coe]
  refine hadv.trans ?_
  have hB_real : B.toReal = ((q ^ 3 - (q - 1) ^ 3 : ℕ) : ℝ) / (q : ℝ) ^ 3 := by
    simp only [B, c, hbad_card, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, div_eq_mul_inv, inv_pow, mul_comm]
  rw [hB_real]
  push_cast
  have hq1 : 1 ≤ q := (Fact.out : q.Prime).one_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hnum : q ^ 3 - (q - 1) ^ 3 ≤ 3 * q ^ 2 := by
    have hpow_le : (q - 1) ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left (Nat.sub_le q 1) 3
    have hmul : (q - 1) ^ 3 + 3 * q ^ 2 ≥ q ^ 3 := by
      have : q = (q - 1) + 1 := (Nat.sub_add_cancel hq1).symm
      set m := q - 1
      rw [this]
      ring_nf
      omega
    omega
  have hnum_real : ((q ^ 3 - (q - 1) ^ 3 : ℕ) : ℝ) ≤ 3 * (q : ℝ) ^ 2 := by
    exact_mod_cast hnum
  rw [div_le_div_iff₀ (by positivity) hq_pos]
  nlinarith

/-- Statistical distance between `bbeSelectiveExperiment` and `dbdhRealExperiment (bbeToDBDH A)`
is at most `3 / q`. -/
theorem advantage_bbeSelective_dbdhReal_le [Fact q.Prime] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) :
    Game.advantage (ProbComp.eval (bbeSelectiveExperiment q g e A))
      (ProbComp.eval (dbdhRealExperiment q g g (e g g) (bbeToDBDH q g e A))) ≤
      (3 : ℝ≥0) / q := by
  rw [eval_bbeSelectiveExperiment_eq, eval_dbdhRealExperiment]
  simp_rw [eval_bbeToDBDH_real_pointwise]
  -- Pull `A.init` and `α` to the outside on the RHS
  have hrhs :
      ((PMF.uniformOfFintype (ZMod q)).bind fun φ₁ =>
        (PMF.uniformOfFintype (ZMod q)).bind fun φ₂ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun φ₃ =>
            (ProbComp.eval A.init).bind fun x =>
              (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
                (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
                  bbeCoreGame q g e A x.1 x.2 α (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂)) =
      (ProbComp.eval A.init).bind fun x =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
          (PMF.uniformOfFintype (ZMod q)).bind fun φ₁ =>
            (PMF.uniformOfFintype (ZMod q)).bind fun φ₂ =>
              (PMF.uniformOfFintype (ZMod q)).bind fun φ₃ =>
                (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
                  bbeCoreGame q g e A x.1 x.2 α (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂) := by
    have h2 : ∀ φ₁ : ZMod q,
        ((PMF.uniformOfFintype (ZMod q)).bind fun φ₂ =>
          (PMF.uniformOfFintype (ZMod q)).bind fun φ₃ =>
            (ProbComp.eval A.init).bind fun x =>
              (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
                (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
                  bbeCoreGame q g e A x.1 x.2 α (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂)) =
        (ProbComp.eval A.init).bind fun x =>
          (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
            (PMF.uniformOfFintype (ZMod q)).bind fun φ₂ =>
              (PMF.uniformOfFintype (ZMod q)).bind fun φ₃ =>
                (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
                  bbeCoreGame q g e A x.1 x.2 α (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂) := by
      intro φ₁
      have h3 : ∀ φ₂ : ZMod q,
          ((PMF.uniformOfFintype (ZMod q)).bind fun φ₃ =>
            (ProbComp.eval A.init).bind fun x =>
              (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
                (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
                  bbeCoreGame q g e A x.1 x.2 α (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂)) =
          (ProbComp.eval A.init).bind fun x =>
            (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun α =>
              (PMF.uniformOfFintype (ZMod q)).bind fun φ₃ =>
                (PMF.uniformOfFintype (ZMod q)ˣ).bind fun η =>
                  bbeCoreGame q g e A x.1 x.2 α (φ₂ * φ₃) φ₁ (η.1 * φ₁ * φ₂) := by
        intro φ₂
        rw [PMF.bind_comm]
        congr 1; funext x
        rw [PMF.bind_comm]
      simp_rw [h3]
      rw [PMF.bind_comm]
      congr 1; funext x
      rw [PMF.bind_comm]
    simp_rw [h2]
    rw [PMF.bind_comm]
    congr 1; funext x
    rw [PMF.bind_comm]
  rw [hrhs]
  refine Game.advantage_bind_le_nnreal (ProbComp.eval A.init) _ _ fun x => ?_
  refine Game.advantage_bind_le_nnreal (PMF.uniformOfFintype (Fin n → ZMod q)) _ _ fun α => ?_
  exact advantage_zmod_triple_le q (bbeCoreGame q g e A x.1 x.2 α)

/-- **Main Concrete BBE Security Theorem** (repaired Section IV.B.2, `main.tex:509-568`):
for any prime `q`, any symmetric bilinear pairing `(G, GT, g, e)` with `c ↦ c • e(g, g)`
surjective onto `GT`, and any adaptive multi-query selective-ID BBE adversary `A`,
`Adv_A^BBE ≤ Adv_{bbeToDBDH A}^DBDH + 3 / q`. -/
theorem bbeAdvantage_le_dbdhAdvantage_add [Fact q.Prime] (g : G)
    (e : G →ₗ[ZMod q] G →ₗ[ZMod q] GT)
    (he : Function.Surjective fun c : ZMod q => c • e g g)
    (A : BBESelectiveAdversary n q G GT St₀ St₁) :
    bbeAdvantage q g e A ≤ dbdhAdvantage q g g (e g g) (bbeToDBDH q g e A) + (3 : ℝ≥0) / q := by
  rw [bbeAdvantage, Game.guessingAdvantage, dbdhAdvantage, Experiment.advantage]
  rw [← eval_dbdhRandomExperiment_bbeToDBDH q g e he A]
  have htri := Game.advantage_triangle
    (ProbComp.eval (bbeSelectiveExperiment q g e A))
    (ProbComp.eval (dbdhRealExperiment q g g (e g g) (bbeToDBDH q g e A)))
    (ProbComp.eval (dbdhRandomExperiment q g g (e g g) (bbeToDBDH q g e A)))
  calc Game.advantage (ProbComp.eval (bbeSelectiveExperiment q g e A))
        (ProbComp.eval (dbdhRandomExperiment q g g (e g g) (bbeToDBDH q g e A)))
      ≤ Game.advantage (ProbComp.eval (bbeSelectiveExperiment q g e A))
          (ProbComp.eval (dbdhRealExperiment q g g (e g g) (bbeToDBDH q g e A))) +
        Game.advantage (ProbComp.eval (dbdhRealExperiment q g g (e g g) (bbeToDBDH q g e A)))
          (ProbComp.eval (dbdhRandomExperiment q g g (e g g) (bbeToDBDH q g e A))) := htri
    _ ≤ (3 : ℝ≥0) / q +
        Game.advantage (ProbComp.eval (dbdhRealExperiment q g g (e g g) (bbeToDBDH q g e A)))
          (ProbComp.eval (dbdhRandomExperiment q g g (e g g) (bbeToDBDH q g e A))) :=
        add_le_add_left (advantage_bbeSelective_dbdhReal_le q g e A) _
    _ = Game.advantage (ProbComp.eval (dbdhRealExperiment q g g (e g g) (bbeToDBDH q g e A)))
          (ProbComp.eval (dbdhRandomExperiment q g g (e g g) (bbeToDBDH q g e A))) +
        (3 : ℝ≥0) / q := add_comm _ _

end FixedGroup

/-! ### Asymptotic Security over a Symmetric `Cslib.Crypto.PairingGroupFamily` (Definition 2) -/

section Asymptotic

variable (P : PairingGroupFamily) (hSym : P.G₁ = P.G₀.self)

/-- A family of selective-ID BBE adversaries indexed by security parameter `l` and public
pairing-group parameters `d : P.G₀.Desc`, with template length `dim l`. -/
abbrev BBESelectiveAdversaryFamily (dim : ℕ → ℕ)
    (St₀ St₁ : (l : ℕ) → P.G₀.Desc → Type) : Type :=
  ∀ (l : ℕ) (d : P.G₀.Desc),
    BBESelectiveAdversary (dim l) (P.G₀.order d) (P.G₀.Carrier d) (P.GT.Carrier d)
      (St₀ l d) (St₁ l d)

/-- The asymptotic selective-ID BBE game over a symmetric `PairingGroupFamily` `P` and setup
distribution `setup : ℕ → PMF P.G₀.Desc`. -/
noncomputable def bbeSelectiveGame (setup : ℕ → PMF P.G₀.Desc) (dim : ℕ → ℕ)
    {St₀ St₁ : (l : ℕ) → P.G₀.Desc → Type}
    (A : BBESelectiveAdversaryFamily P dim St₀ St₁) (l : ℕ) : Game :=
  Game.withSetup (setup l) fun d =>
    bbeSelectiveExperiment (P.G₀.order d) (P.G₀.generator d) (symPair P hSym d) (A l d)

private noncomputable def bbeToDBDHDistinguisherAux {G₀ : PrimeOrderGroupFamily}
    {G₁ GT : G₀.Companion} (hSym : G₁ = G₀.self)
    (pair : ∀ d, G₀.Carrier d →ₗ[ZMod (G₀.order d)] G₁.Carrier d →ₗ[ZMod (G₀.order d)] GT.Carrier d)
    (dim : ℕ → ℕ) {St₀ St₁ : (l : ℕ) → G₀.Desc → Type}
    (A : ∀ (l : ℕ) (d : G₀.Desc),
      BBESelectiveAdversary (dim l) (G₀.order d) (G₀.Carrier d) (GT.Carrier d)
        (St₀ l d) (St₁ l d)) :
    ℕ → (d : G₀.Desc) → G₀.Carrier d → G₁.Carrier d → G₀.Carrier d → G₁.Carrier d →
      GT.Carrier d → ProbComp Bool := by
  subst hSym
  exact fun l d u₀ u₁ v₀ w₁ φ =>
    bbeToDBDH (G₀.order d) (G₀.generator d) (pair d) (A l d) u₀ u₁ v₀ w₁ φ

/-- The `PairingGroupFamily.DBDHDistinguisher` induced by a selective-ID BBE adversary family `A`
on a symmetric pairing group family `P` (`P.G₁ = P.G₀.self`). -/
noncomputable def bbeToDBDHDistinguisher (dim : ℕ → ℕ)
    {St₀ St₁ : (l : ℕ) → P.G₀.Desc → Type}
    (A : BBESelectiveAdversaryFamily P dim St₀ St₁) : P.DBDHDistinguisher :=
  bbeToDBDHDistinguisherAux hSym P.pair dim A

private lemma bbeToDBDHDistinguisher_eval_real (setup : ℕ → PMF P.G₀.Desc) (dim : ℕ → ℕ)
    {St₀ St₁ : (l : ℕ) → P.G₀.Desc → Type}
    (A : BBESelectiveAdversaryFamily P dim St₀ St₁) (l : ℕ) :
    P.dbdhRealGame setup (bbeToDBDHDistinguisher P hSym dim A) l =
      Game.withSetup (setup l) fun d =>
        dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₀.generator d)
          (symPair P hSym d (P.G₀.generator d) (P.G₀.generator d))
          (bbeToDBDH (P.G₀.order d) (P.G₀.generator d) (symPair P hSym d) (A l d)) := by
  obtain ⟨G₀, G₁, GT, pair, hgen, pe, hpe, hppt⟩ := P
  dsimp only at hSym
  subst hSym
  simp only [PairingGroupFamily.dbdhRealGame, bbeToDBDHDistinguisher, bbeToDBDHDistinguisherAux,
    symPair_rfl, hgen]

private lemma bbeToDBDHDistinguisher_eval_random (setup : ℕ → PMF P.G₀.Desc) (dim : ℕ → ℕ)
    {St₀ St₁ : (l : ℕ) → P.G₀.Desc → Type}
    (A : BBESelectiveAdversaryFamily P dim St₀ St₁) (l : ℕ) :
    P.dbdhRandomGame setup (bbeToDBDHDistinguisher P hSym dim A) l =
      PMF.uniformOfFintype Bool := by
  obtain ⟨G₀, G₁, GT, pair, hgen, pe, hpe, hppt⟩ := P
  dsimp only at hSym
  subst hSym
  simp only [PairingGroupFamily.dbdhRandomGame, bbeToDBDHDistinguisher, bbeToDBDHDistinguisherAux,
    Game.withSetup]
  have hd : ∀ d : G₀.Desc,
      ProbComp.eval (dbdhRandomExperiment (G₀.order d) (G₀.generator d) (G₀.generator d)
        (GT.generator d)
        (bbeToDBDH (G₀.order d) (G₀.generator d) (pair d) (A l d))) =
      PMF.uniformOfFintype Bool := by
    intro d
    rw [← hgen d]
    have hsurj : Function.Surjective fun c : ZMod (G₀.order d) =>
        c • pair d (G₀.generator d) (G₀.generator d) := by
      rw [hgen d]
      exact GT.toFamily.smul_generator_surjective d
    exact eval_dbdhRandomExperiment_bbeToDBDH (G₀.order d) (G₀.generator d) (pair d) hsurj (A l d)
  simp only [hd, PMF.bind_const]

/-- **Pointwise Family Security Bound**: if every group order `p` in the support of `setup l`
has bit-length at least `l` (`2 ^ (l - 1) ≤ p`, matching `main.tex:363,383`), then
`Adv_A^BBE(l) ≤ Adv_{B(A)}^DBDH(l) + 6 * (1/2)^l`. -/
theorem bbeSelectiveGame_guessingAdvantage_le (setup : ℕ → PMF P.G₀.Desc) (dim : ℕ → ℕ)
    {St₀ St₁ : (l : ℕ) → P.G₀.Desc → Type}
    (A : BBESelectiveAdversaryFamily P dim St₀ St₁) (l : ℕ)
    (hbits : ∀ d ∈ (setup l).support, 2 ^ (l - 1) ≤ P.G₀.order d) :
    Game.guessingAdvantage (bbeSelectiveGame P hSym setup dim A l) ≤
      Game.advantage
        (P.dbdhRealGame setup (bbeToDBDHDistinguisher P hSym dim A) l)
        (P.dbdhRandomGame setup (bbeToDBDHDistinguisher P hSym dim A) l) +
        6 * (1 / 2 : ℝ≥0) ^ l := by
  rw [Game.guessingAdvantage, ← bbeToDBDHDistinguisher_eval_random P hSym setup dim A l]
  have htri := Game.advantage_triangle
    (bbeSelectiveGame P hSym setup dim A l)
    (P.dbdhRealGame setup (bbeToDBDHDistinguisher P hSym dim A) l)
    (P.dbdhRandomGame setup (bbeToDBDHDistinguisher P hSym dim A) l)
  have hhop : Game.advantage (bbeSelectiveGame P hSym setup dim A l)
      (P.dbdhRealGame setup (bbeToDBDHDistinguisher P hSym dim A) l) ≤
      6 * (1 / 2 : ℝ≥0) ^ l := by
    rw [bbeSelectiveGame, bbeToDBDHDistinguisher_eval_real]
    refine Game.advantage_withSetup_le (setup l) _ _ fun d hd => ?_
    have hq := advantage_bbeSelective_dbdhReal_le (P.G₀.order d) (P.G₀.generator d)
      (symPair P hSym d) (A l d)
    refine hq.trans ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    have hq_pos : (0 : ℝ) < (P.G₀.order d : ℝ) := by
      exact_mod_cast (P.G₀.prime_order d).pos
    have hq2 : (2 : ℝ) ≤ (P.G₀.order d : ℝ) := by
      exact_mod_cast (P.G₀.prime_order d).two_le
    cases l with
    | zero =>
      rw [pow_zero, mul_one, div_le_iff₀ hq_pos]
      linarith
    | succ k =>
      have hbd : (2 : ℝ) ^ k ≤ (P.G₀.order d : ℝ) := by
        exact_mod_cast hbits d hd
      have hpow : (6 : ℝ) * (1 / 2) ^ (k + 1) = 3 / (2 : ℝ) ^ k := by
        rw [pow_succ, one_div, inv_pow]
        ring
      rw [hpow]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hbd
  calc Game.advantage (bbeSelectiveGame P hSym setup dim A l)
        (P.dbdhRandomGame setup (bbeToDBDHDistinguisher P hSym dim A) l)
      ≤ Game.advantage (bbeSelectiveGame P hSym setup dim A l)
          (P.dbdhRealGame setup (bbeToDBDHDistinguisher P hSym dim A) l) +
        Game.advantage (P.dbdhRealGame setup (bbeToDBDHDistinguisher P hSym dim A) l)
          (P.dbdhRandomGame setup (bbeToDBDHDistinguisher P hSym dim A) l) := htri
    _ ≤ 6 * (1 / 2 : ℝ≥0) ^ l +
        Game.advantage (P.dbdhRealGame setup (bbeToDBDHDistinguisher P hSym dim A) l)
          (P.dbdhRandomGame setup (bbeToDBDHDistinguisher P hSym dim A) l) :=
        add_le_add_left hhop _
    _ = Game.advantage (P.dbdhRealGame setup (bbeToDBDHDistinguisher P hSym dim A) l)
          (P.dbdhRandomGame setup (bbeToDBDHDistinguisher P hSym dim A) l) +
        6 * (1 / 2 : ℝ≥0) ^ l := add_comm _ _

/-- **Complexity-class-parametric asymptotic BBE security (Definition 2,
`main.tex:359-384,509-568`)**: for any distinguisher admissibility class `DBDHAdm` (such as
textbook PPT with uniform `ZMod q` sampling, or `PairingGroupFamily.DBDHDistinguisher.IsPPT`),
if DBDH is indistinguishable against `DBDHAdm` and `setup l` produces primes of bit-length at
least `l` (`2 ^ (l - 1) ≤ P.G₀.order d`), then every selective-ID BBE adversary family whose
induced DBDH distinguisher lies in `DBDHAdm` has negligible BBE guessing advantage. -/
theorem bbe_selective_indistinguishable_of_dbdh_class (setup : ℕ → PMF P.G₀.Desc) (dim : ℕ → ℕ)
    {St₀ St₁ : (l : ℕ) → P.G₀.Desc → Type}
    {DBDHAdm : P.DBDHDistinguisher → Prop}
    (hDBDH : Game.Indistinguishable (P.dbdhRealGame setup) (P.dbdhRandomGame setup) DBDHAdm)
    (hbits : ∀ l, ∀ d ∈ (setup l).support, 2 ^ (l - 1) ≤ P.G₀.order d)
    (Admissible : BBESelectiveAdversaryFamily P dim St₀ St₁ → Prop)
    (hAdm : ∀ A, Admissible A → DBDHAdm (bbeToDBDHDistinguisher P hSym dim A)) :
    Game.Indistinguishable
      (bbeSelectiveGame P hSym setup dim)
      (fun _ _ => PMF.uniformOfFintype Bool)
      Admissible := by
  intro A hA
  have h1 : Negligible fun l => Game.advantage
      (P.dbdhRealGame setup (bbeToDBDHDistinguisher P hSym dim A) l)
      (P.dbdhRandomGame setup (bbeToDBDHDistinguisher P hSym dim A) l) :=
    hDBDH _ (hAdm A hA)
  have h2 : Negligible fun l => (6 : ℝ≥0) * (1 / 2 : ℝ≥0) ^ l := by
    have hgeo : Negligible fun l => (1 / 2 : ℝ≥0) ^ l :=
      negligible_geometric (by norm_num : (1 / 2 : ℝ≥0) < 1)
    have hpoly : PolynomiallyBounded (fun _ : ℕ => 6) := by
      refine ⟨1, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop 6] with l hl
      simpa using hl
    simpa only [Nat.cast_ofNat] using hgeo.polynomiallyBounded_mul hpoly
  exact negligible_of_le (h1.add h2) fun l =>
    bbeSelectiveGame_guessingAdvantage_le P hSym setup dim A l (hbits l)

/-- **Main Asymptotic BBE Security Theorem under `Cslib.Crypto.PairingGroupFamily.DecisionBDH`**
(Definition 2, `main.tex:359-384,509-568`): specialization of
`bbe_selective_indistinguishable_of_dbdh_class` to `P.DecisionBDH setup`. -/
theorem bbe_selective_secure_of_dbdh (setup : ℕ → PMF P.G₀.Desc) (dim : ℕ → ℕ)
    {St₀ St₁ : (l : ℕ) → P.G₀.Desc → Type}
    (hDBDH : P.DecisionBDH setup)
    (hbits : ∀ l, ∀ d ∈ (setup l).support, 2 ^ (l - 1) ≤ P.G₀.order d)
    (A : BBESelectiveAdversaryFamily P dim St₀ St₁)
    (hPPT : (bbeToDBDHDistinguisher P hSym dim A).IsPPT) :
    Negligible fun l => Game.guessingAdvantage (bbeSelectiveGame P hSym setup dim A l) :=
  bbe_selective_indistinguishable_of_dbdh_class P hSym setup dim hDBDH hbits
    (fun A' => A' = A) (fun _ hEq => hEq ▸ hPPT) A rfl

/-- **Indistinguishability-class formulation under `P.DecisionBDH setup`** (via
`Cslib.Crypto.Game.Indistinguishable`): for any class `Admissible` of selective-ID BBE adversary
families whose induced DBDH distinguishers are PPT, `P.DecisionBDH setup` implies
`Game.Indistinguishable` between `bbeSelectiveGame` and a fair coin
(`PMF.uniformOfFintype Bool`). -/
theorem bbe_selective_indistinguishable_of_dbdh (setup : ℕ → PMF P.G₀.Desc) (dim : ℕ → ℕ)
    {St₀ St₁ : (l : ℕ) → P.G₀.Desc → Type}
    (hDBDH : P.DecisionBDH setup)
    (hbits : ∀ l, ∀ d ∈ (setup l).support, 2 ^ (l - 1) ≤ P.G₀.order d)
    (Admissible : BBESelectiveAdversaryFamily P dim St₀ St₁ → Prop)
    (hAdm : ∀ A, Admissible A → (bbeToDBDHDistinguisher P hSym dim A).IsPPT) :
    Game.Indistinguishable
      (bbeSelectiveGame P hSym setup dim)
      (fun _ _ => PMF.uniformOfFintype Bool)
      Admissible :=
  bbe_selective_indistinguishable_of_dbdh_class P hSym setup dim hDBDH hbits Admissible hAdm

end Asymptotic

/-! ### Joint Non-Vacuity Witness for the Concrete BBE Security Theorem -/

/-- Concrete intended-domain witness (`q = 5`, `G = GT = ZMod 5`, `g = 1`, `e(x, y) = x * y`,
`n = 2`) with a nontrivial adaptive adversary querying a non-orthogonal vector `z = (1, 0)` for
`w* = (1, 2)` and receiving a valid private key, showing all hypotheses of
`bbeAdvantage_le_dbdhAdvantage_add` and `bbeUnitsAdvantage_eq_dbdhUnitsAdvantage` are jointly
inhabited. -/
theorem bbe_security_nonvacuity :
    ∃ (A : BBESelectiveAdversary 2 5 (ZMod 5) (ZMod 5) Unit (Option (BBESK (ZMod 5)))),
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      let e : ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5 := LinearMap.mul (ZMod 5) (ZMod 5)
      (Function.Surjective fun c : ZMod 5 => c • e 1 1) ∧
      bbeAdvantage 5 (1 : ZMod 5) e A ≤
        dbdhAdvantage 5 (1 : ZMod 5) 1 (e 1 1) (bbeToDBDH 5 (1 : ZMod 5) e A) + (3 : ℝ≥0) / 5 ∧
      bbeUnitsAdvantage 5 (1 : ZMod 5) e A =
        dbdhUnitsAdvantage 5 (1 : ZMod 5) (e 1 1) (bbeToDBDH 5 (1 : ZMod 5) e A) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let e : ZMod 5 →ₗ[ZMod 5] ZMod 5 →ₗ[ZMod 5] ZMod 5 := LinearMap.mul (ZMod 5) (ZMod 5)
  have hsurj : Function.Surjective fun c : ZMod 5 => c • e 1 1 := fun y => ⟨y, by simp [e]⟩
  let A : BBESelectiveAdversary 2 5 (ZMod 5) (ZMod 5) Unit (Option (BBESK (ZMod 5))) :=
    { init := pure (![1, 2], ())
      stage2 := fun _ _ => do
        let sk ← ProbOracleComp.query (![1, 0] : Fin 2 → ZMod 5)
        return ((0, 1), sk)
      stage3 := fun _ ct => pure (decide (ct.cMsg = 1)) }
  exact ⟨A, hsurj,
    bbeAdvantage_le_dbdhAdvantage_add 5 (1 : ZMod 5) e hsurj A,
    bbeUnitsAdvantage_eq_dbdhUnitsAdvantage 5 (1 : ZMod 5) e hsurj A⟩

end Papers.arxiv_2402_15797

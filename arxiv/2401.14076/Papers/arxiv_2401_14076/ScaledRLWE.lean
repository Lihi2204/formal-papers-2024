module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Shamsazad, "Quantum Resistant
   Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure",
   arXiv:2401.14076, https://arxiv.org/abs/2401.14076. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_14076/README.md.
-/

public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.LWE.Module.Native
public import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Uniform

/-!
# Section 3.1: Ring-LWE and Scaled-Error Indistinguishability (Theorem 4)

Formalizes Section 3.1 of Shida Shamsazad, *Quantum Resistant Ciphertext-Policy Attribute-Based
Encryption Scheme with Flexible Access Structure* (`arXiv:2401.14076`, `paper.md:53-69`),
reusing the canonical negacyclic polynomial ring `Cslib.Negacyclic` (`R_q = ℤ_q[X] / (X^n + 1)`)
and `Cslib.Crypto.ModuleLWE` / `Cslib.Crypto.DecisionModuleLWE` specialized to module rank `d = 1`.

## Main definitions

* `Papers.arxiv_2401_14076.Rq`: the quotient polynomial ring `ℤ_q[X] / (X^n + 1)` as
  `Cslib.Negacyclic (ZMod q) n`.
* `Papers.arxiv_2401_14076.DecisionRLWE`: the asymptotic decisional Ring-LWE assumption
  (Definition 1 and Definition 3, `paper.md:57-60`), instantiated as
  `Cslib.Crypto.DecisionModuleLWE m (fun _ => 1) n q noise`.
* `Papers.arxiv_2401_14076.scaledNoise`: the error distribution `t • e` for `t : ZMod q`.
* `Papers.arxiv_2401_14076.scaleSampleWord`: deterministic polynomial-time transformation
  scaling the second component of an encoded Module-LWE / Ring-LWE sample by `t` modulo `q`.

## Main results

* `Papers.arxiv_2401_14076.scaledModuleLWE_advantage_eq`: exact fixed-parameter equality
  between scaled-error and unscaled Module-LWE advantage for any unit scalar `t : (ZMod q)ˣ`.
* `Papers.arxiv_2401_14076.theorem_4_scaled_module_lwe` and
  `Papers.arxiv_2401_14076.theorem_4_scaled_rlwe`: Theorem 4 (`paper.md:62-69`, Eq. (1)) —
  multiplying errors by a polynomial-time computable unit `t ∈ ℤ_q^*` preserves decisional
  Module-LWE and decisional Ring-LWE against all uniform strict PPT distinguishers.
* `Papers.arxiv_2401_14076.theorem_4_scaled_rlwe_encoded`: word-ensemble computational
  indistinguishability form of Theorem 4 (Eq. (1)).
* `Papers.arxiv_2401_14076.decisionRLWE_guessing_bound`: equivalence with the bit-guessing
  success-probability bound `≤ 1 / 2 + negl` (Definition 3, `paper.md:60`).
* `Papers.arxiv_2401_14076.theorem_4_hypotheses_nonvacuous`: unconditional non-vacuity witness
  for the hypotheses of Theorem 4.
-/

public section

namespace Papers.arxiv_2401_14076

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-- The quotient ring `R_q = ℤ_q[X] / (X^n + 1)` represented by degree-`< n` coefficient vectors
with negacyclic multiplication (`Cslib.Negacyclic`). -/
abbrev Rq (n q : ℕ) : Type := Negacyclic (ZMod q) n

/-- The asymptotic decisional Ring-LWE assumption (Definition 1 & Definition 3, `paper.md:57-60`):
decisional Module-LWE of rank `d = 1` over `R_q = ℤ_q[X] / (X^n + 1)` with uniform secret
`s ← R_q` and `m κ` independent polynomial errors drawn from `noise κ`. -/
abbrev DecisionRLWE (m n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))) : Prop :=
  DecisionModuleLWE m (fun _ => 1) n q noise

/-- Error distribution scaled by a scalar `t : ZMod q`, representing `t • e` for `e ← noise`. -/
noncomputable def scaledNoise {n q : ℕ} (t : ZMod q)
    (noise : PMF (Fin n → ZMod q)) : PMF (Fin n → ZMod q) :=
  noise.map (t • ·)

/-- Scaling a polynomial vector by a scalar commutes with `moduleSISMap`. -/
theorem moduleSISMap_smul {m d n q : ℕ} (t : ZMod q)
    (A : Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    (s : Fin d → Fin n → ZMod q) :
    moduleSISMap A (t • s) = t • moduleSISMap A s := by
  funext i c
  simp only [moduleSISMap, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrFun (negacyclicMul_smul t (A i j) (s j)) c
  simpa only [Pi.smul_apply, smul_eq_mul] using h

private theorem moduleLWE_sample_smul {m d n q : ℕ} (t : ZMod q)
    (A : Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    (s : Fin d → Fin n → ZMod q)
    (e : Fin m → Fin n → ZMod q) :
    t • ModuleLWE.sample A s e = ModuleLWE.sample A (t • s) (t • e) := by
  simp only [ModuleLWE.sample, smul_add, moduleSISMap_smul]

/-- Bijection scaling a vector of polynomials by a unit `u : (ZMod q)ˣ`. -/
def smulPolyVecEquiv {k n q : ℕ} (u : (ZMod q)ˣ) :
    (Fin k → Fin n → ZMod q) ≃ (Fin k → Fin n → ZMod q) where
  toFun v := (u : ZMod q) • v
  invFun v := ((u⁻¹ : (ZMod q)ˣ) : ZMod q) • v
  left_inv v := by
    funext i c
    simp [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
  right_inv v := by
    funext i c
    simp [Pi.smul_apply, smul_eq_mul, ← mul_assoc]

/-- Bijection scaling the second component of a Module-LWE pair `(A, b)` by a unit
`u : (ZMod q)ˣ`. -/
def scaleSampleEquiv {m d n q : ℕ} (u : (ZMod q)ˣ) :
    (Matrix (Fin m) (Fin d) (Fin n → ZMod q) × (Fin m → Fin n → ZMod q)) ≃
      (Matrix (Fin m) (Fin d) (Fin n → ZMod q) × (Fin m → Fin n → ZMod q)) :=
  (Equiv.refl _).prodCongr (smulPolyVecEquiv u)

/-- Pushing forward a product error law `PMF.pi (fun _ => noise)` by scalar multiplication
gives `PMF.pi (fun _ => scaledNoise t noise)`. -/
theorem pi_scaledNoise_eq_map {m n q : ℕ} [NeZero q] (t : ZMod q)
    (noise : PMF (Fin n → ZMod q)) :
    (PMF.pi fun _ : Fin m => noise).map (t • ·) =
      PMF.pi fun _ : Fin m => scaledNoise t noise := by
  have hpi := (PMF.pi_map (fun _ : Fin m => noise) (fun _ : Fin m => fun e => t • e)).symm
  have hfun : (fun (outcome : Fin m → Fin n → ZMod q) (i : Fin m) => t • outcome i) = (t • ·) :=
    funext fun _ => rfl
  rwa [hfun] at hpi

/-- Pushing forward the real Module-LWE sample law by `(A, b) ↦ (A, t • b)` for a unit
`t : ZMod q` yields the scaled-error Module-LWE sample law. -/
theorem sampleLaw_map_scaleSample {m d n q : ℕ} [NeZero q]
    {t : ZMod q} (ht : IsUnit t) (noise : PMF (Fin n → ZMod q)) :
    (ModuleLWE.sampleLaw
      (PMF.uniformOfFintype (Fin d → Fin n → ZMod q))
      (PMF.pi fun _ : Fin m => noise)).map (fun p => (p.1, t • p.2)) =
      ModuleLWE.sampleLaw
        (PMF.uniformOfFintype (Fin d → Fin n → ZMod q))
        (PMF.pi fun _ : Fin m => scaledNoise t noise) := by
  obtain ⟨u, rfl⟩ := ht
  unfold ModuleLWE.sampleLaw
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_equiv (smulPolyVecEquiv (k := d) (n := n) u),
      ← pi_scaledNoise_eq_map (u : ZMod q) noise]
  simp only [pmf_norm, smulPolyVecEquiv, Equiv.coe_fn_mk, moduleLWE_sample_smul]

/-- Pushing forward the uniform Module-LWE pair distribution by `(A, b) ↦ (A, t • b)` for a unit
`t : ZMod q` leaves it invariant. -/
theorem uniform_map_scaleSample {m d n q : ℕ} [NeZero q]
    {t : ZMod q} (ht : IsUnit t) :
    (PMF.uniformOfFintype
      (Matrix (Fin m) (Fin d) (Fin n → ZMod q) × (Fin m → Fin n → ZMod q))).map
        (fun p => (p.1, t • p.2)) =
      PMF.uniformOfFintype
        (Matrix (Fin m) (Fin d) (Fin n → ZMod q) × (Fin m → Fin n → ZMod q)) := by
  obtain ⟨u, rfl⟩ := ht
  exact PMF.uniformOfFintype_map_equiv (scaleSampleEquiv u)

/-- Exact fixed-parameter equality for the real Module-LWE game with scaled error `t • e`. -/
theorem scaledModuleLWE_realGame_eq {m d n q : ℕ} [NeZero q]
    {t : ZMod q} (ht : IsUnit t) (noise : PMF (Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    ModuleLWE.realGame
      (PMF.uniformOfFintype (Fin d → Fin n → ZMod q))
      (PMF.pi fun _ : Fin m => scaledNoise t noise) D =
      ModuleLWE.realGame
        (PMF.uniformOfFintype (Fin d → Fin n → ZMod q))
        (PMF.pi fun _ : Fin m => noise) (fun A b => D A (t • b)) := by
  have hreal : ∀ (err : PMF (Fin m → Fin n → ZMod q))
      (F : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool),
      ModuleLWE.realGame (PMF.uniformOfFintype (Fin d → Fin n → ZMod q)) err F =
        (ModuleLWE.sampleLaw (PMF.uniformOfFintype (Fin d → Fin n → ZMod q)) err).bind
          (fun p => ProbComp.eval (F p.1 p.2)) := by
    intro err F
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw, pmf_norm]
    congr 1 with s
    rw [PMF.bind_comm]
  rw [hreal, hreal, ← sampleLaw_map_scaleSample ht noise, PMF.bind_map]
  rfl

/-- Exact fixed-parameter equality for the random Module-LWE game under scaling by a unit `t`. -/
theorem scaledModuleLWE_randomGame_eq {m d n q : ℕ} [NeZero q]
    {t : ZMod q} (ht : IsUnit t)
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    ModuleLWE.randomGame D = ModuleLWE.randomGame (fun A b => D A (t • b)) := by
  rw [ModuleLWE.randomGame_eq, ModuleLWE.randomGame_eq]
  conv_lhs =>
    rw [← uniform_map_scaleSample (m := m) (d := d) (n := n) ht, PMF.bind_map]
  rfl

/-- **Fixed-parameter Theorem 4 (`paper.md:62-69`)**: for any unit `t : ZMod q` and any
distinguisher `D`, the Module-LWE advantage with scaled noise `t • e` equals the unscaled
Module-LWE advantage of the distinguisher that multiplies its second input by `t`. -/
theorem scaledModuleLWE_advantage_eq {m d n q : ℕ} [NeZero q]
    {t : ZMod q} (ht : IsUnit t) (noise : PMF (Fin n → ZMod q))
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool) :
    ModuleLWE.advantage
      (PMF.uniformOfFintype (Fin d → Fin n → ZMod q))
      (PMF.pi fun _ : Fin m => scaledNoise t noise) D =
      ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin d → Fin n → ZMod q))
        (PMF.pi fun _ : Fin m => noise) (fun A b => D A (t • b)) := by
  rw [ModuleLWE.advantage, ModuleLWE.advantage, scaledModuleLWE_realGame_eq ht,
    scaledModuleLWE_randomGame_eq ht]

/-- Deterministic word transformation scaling the flattened target residues of an encoded
Module-LWE sample by `t` modulo `q`. -/
def scaleSampleWord (t q : ℕ) (word : List Bool) : List Bool :=
  let pair := ModuleLWE.sampleDecoder.decode word
  encPair encBits (encList encNat) (pair.1, pair.2.map fun c => (t * c) % q)

/-- `scaleSampleWord t q` maps `ModuleLWE.encodeSample (A, b)` to
`ModuleLWE.encodeSample (A, (t : ZMod q) • b)`. -/
theorem scaleSampleWord_encodeSample {m d n q : ℕ} (t : ℕ)
    (A : Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    (b : Fin m → Fin n → ZMod q) :
    scaleSampleWord t q (ModuleLWE.encodeSample (A, b)) =
      ModuleLWE.encodeSample (A, (t : ZMod q) • b) := by
  simp only [scaleSampleWord, ModuleLWE.encodeSample, Decoder.decode_enc]
  congr 1
  simp only [Prod.mk.injEq, true_and, List.map_ofFn]
  congr 1
  funext c
  have hflat : flattenPolyVec ((t : ZMod q) • b) c = (t : ZMod q) * flattenPolyVec b c := by
    obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective c
    simp only [flattenPolyVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [hflat, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  rfl

/-- `scaleSampleWord` is computable in deterministic polynomial time when `t` and `q` are
computable in polynomial time from the unary security parameter. -/
theorem computableInPolyTime_scaleSampleWord {t q : ℕ → ℕ}
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat) :
    ComputableInPolyTime (fun p : ℕ × List Bool => scaleSampleWord (t p.1) (q p.1) p.2)
      (encPair encUnary encBits) encBits := by
  unfold scaleSampleWord
  have hdec : ComputableInPolyTime
      (fun p : ℕ × List Bool => ModuleLWE.sampleDecoder.decode p.2)
      (encPair encUnary encBits) (encPair encBits (encList encNat)) :=
    ModuleLWE.sampleDecoder.computableInPolyTime.comp
      (ComputableInPolyTime.snd encUnary encBits)
  have hfst : ComputableInPolyTime
      (fun p : ℕ × List Bool => (ModuleLWE.sampleDecoder.decode p.2).1)
      (encPair encUnary encBits) encBits :=
    (ComputableInPolyTime.fst encBits (encList encNat)).comp hdec
  have hsnd : ComputableInPolyTime
      (fun p : ℕ × List Bool => (ModuleLWE.sampleDecoder.decode p.2).2)
      (encPair encUnary encBits) (encList encNat) :=
    (ComputableInPolyTime.snd encBits (encList encNat)).comp hdec
  have ht' : ComputableInPolyTime (fun p : ℕ × List Bool => t p.1)
      (encPair encUnary encBits) encNat :=
    ht.comp (ComputableInPolyTime.fst encUnary encBits)
  have hq' : ComputableInPolyTime (fun p : ℕ × List Bool => q p.1)
      (encPair encUnary encBits) encNat :=
    hq.comp (ComputableInPolyTime.fst encUnary encBits)
  have hpar : ComputableInPolyTime (fun p : ℕ × List Bool => (t p.1, q p.1))
      (encPair encUnary encBits) (encPair encNat encNat) :=
    ComputableInPolyTime.pair ht' hq'
  have hstep : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => (x.1.1 * x.2) % x.1.2)
      (encPair (encPair encNat encNat) encNat) encNat := by
    have hmul : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.2)
        (encPair (encPair encNat encNat) encNat) encNat :=
      ComputableInPolyTime.binary_mul.comp
        (ComputableInPolyTime.pair
          ((ComputableInPolyTime.fst encNat encNat).comp
            (ComputableInPolyTime.fst (encPair encNat encNat) encNat))
          (ComputableInPolyTime.snd (encPair encNat encNat) encNat))
    have hmod : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ => x.1.2)
        (encPair (encPair encNat encNat) encNat) encNat :=
      (ComputableInPolyTime.snd encNat encNat).comp
        (ComputableInPolyTime.fst (encPair encNat encNat) encNat)
    exact ComputableInPolyTime.binary_mod' hmul hmod
  have hmapped : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (ModuleLWE.sampleDecoder.decode p.2).2.map fun c => (t p.1 * c) % q p.1)
      (encPair encUnary encBits) (encList encNat) :=
    ComputableInPolyTime.mapWith hstep hpar hsnd
  exact ComputableInPolyTime.encoding_comp (ComputableInPolyTime.pair hfst hmapped)

/-- **Theorem 4 (Generalized to Module-LWE, `paper.md:62-69`)**: for any polynomial-time
computable scaling family `t : ℕ → ℕ` taking unit values in `(ZMod (q κ))ˣ` (i.e. `t κ ∈ ℤ_q^*`),
`DecisionModuleLWE` implies `DecisionModuleLWE` with noise scaled by `t`. -/
theorem theorem_4_scaled_module_lwe {m d n q t : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))}
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hunit : ∀ κ, IsUnit ((t κ : ℕ) : ZMod (q κ)))
    (hLWE : DecisionModuleLWE m d n q noise) :
    DecisionModuleLWE m d n q (fun κ => scaledNoise ((t κ : ℕ) : ZMod (q κ)) (noise κ)) := by
  rw [decisionModuleLWE_iff_decisionModuleLWEWith, decisionModuleLWEWith_iff_encoded]
  have hbase := (decisionModuleLWEWith_iff_encoded m d n q _ _).mp
    ((decisionModuleLWE_iff_decisionModuleLWEWith m d n q noise).mp hLWE)
  have hmap := hbase.map (f := fun κ w => scaleSampleWord (t κ) (q κ) w)
    (computableInPolyTime_scaleSampleWord ht hq)
  have hreal_eq :
      (fun κ => (ModuleLWE.realEnsemble m d n q
          (fun κ => PMF.uniformOfFintype (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
          (fun κ => PMF.pi fun _ : Fin (m κ) => noise κ) κ).map
            (scaleSampleWord (t κ) (q κ))) =
        ModuleLWE.realEnsemble m d n q
          (fun κ => PMF.uniformOfFintype (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
          (fun κ => PMF.pi fun _ : Fin (m κ) =>
            scaledNoise ((t κ : ℕ) : ZMod (q κ)) (noise κ)) := by
    funext κ
    unfold ModuleLWE.realEnsemble
    rw [PMF.map_comp, ← sampleLaw_map_scaleSample (hunit κ) (noise κ), PMF.map_comp]
    refine congrArg (PMF.map · _) ?_
    funext p
    exact scaleSampleWord_encodeSample (t κ) p.1 p.2
  have hunif_eq :
      (fun κ => (ModuleLWE.uniformEnsemble m d n q κ).map (scaleSampleWord (t κ) (q κ))) =
        ModuleLWE.uniformEnsemble m d n q := by
    funext κ
    unfold ModuleLWE.uniformEnsemble
    conv_rhs =>
      rw [← uniform_map_scaleSample (m := m κ) (d := d κ) (n := n κ) (hunit κ)]
    rw [PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) ?_
    funext p
    exact scaleSampleWord_encodeSample (t κ) p.1 p.2
  rwa [hreal_eq, hunif_eq] at hmap

/-- **Theorem 4 (`paper.md:62-69`, Eq. (1))**: under the decisional Ring-LWE assumption, for any
polynomial-time computable unit family `t κ ∈ ℤ_{q κ}^*`, the scaled-error Ring-LWE problem
`{(a_i, a_i s + t e_i)}` remains computationally indistinguishable from uniform. -/
theorem theorem_4_scaled_rlwe {m n q t : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))}
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hunit : ∀ κ, IsUnit ((t κ : ℕ) : ZMod (q κ)))
    (hRLWE : DecisionRLWE m n q noise) :
    DecisionRLWE m n q (fun κ => scaledNoise ((t κ : ℕ) : ZMod (q κ)) (noise κ)) :=
  theorem_4_scaled_module_lwe ht hq hunit hRLWE

/-- **Theorem 4, Eq. (1) ensemble form (`paper.md:65`)**: encoded scaled-error Ring-LWE samples
`{(a_i, a_i s + t e_i)}` are computationally indistinguishable from uniform pairs `{(a_i, b_i)}`. -/
theorem theorem_4_scaled_rlwe_encoded {m n q t : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))}
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hunit : ∀ κ, IsUnit ((t κ : ℕ) : ZMod (q κ)))
    (hRLWE : DecisionRLWE m n q noise) :
    ComputationallyIndistinguishable
      (ModuleLWE.realEnsemble m (fun _ => 1) n q
        (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (n κ) → ZMod (q κ)))
        (fun κ => PMF.pi fun _ : Fin (m κ) =>
          scaledNoise ((t κ : ℕ) : ZMod (q κ)) (noise κ)))
      (ModuleLWE.uniformEnsemble m (fun _ => 1) n q) :=
  (theorem_4_scaled_rlwe ht hq hunit hRLWE).encoded

/-- **Bit-guessing form of Definition 3 (`paper.md:60`)**: under `DecisionRLWE`, every PPT
distinguisher guessing a hidden bit `b ∈ {false, true}` selecting between the real Ring-LWE
sample (`b = true`) and a uniform pair (`b = false`) succeeds with probability at most
`1 / 2 + negl κ` for a negligible function `negl`. -/
theorem decisionRLWE_guessing_bound {m n q : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    {noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))}
    (hRLWE : DecisionRLWE m n q noise)
    (D : ModuleLWE.Distinguisher m (fun _ => 1) n q)
    (hD : D.IsPPT) :
    ∃ negl : ℕ → ℝ≥0, Negligible negl ∧ ∀ κ,
      (Game.succProbability
        ((PMF.uniformOfFintype Bool).bind fun bit =>
          (if bit then
            ModuleLWE.realGame
              (PMF.uniformOfFintype (Fin 1 → Fin (n κ) → ZMod (q κ)))
              (PMF.pi fun _ : Fin (m κ) => noise κ) (D κ)
          else
            ModuleLWE.randomGame (D κ)).map (fun guess => guess == bit)) : ℝ) ≤
        1 / 2 + negl κ := by
  refine ⟨fun κ => ModuleLWE.advantage
      (PMF.uniformOfFintype (Fin 1 → Fin (n κ) → ZMod (q κ)))
      (PMF.pi fun _ : Fin (m κ) => noise κ) (D κ), hRLWE D hD, fun κ => ?_⟩
  let g : Bool → Game := fun bit =>
    if bit then
      ModuleLWE.realGame
        (PMF.uniformOfFintype (Fin 1 → Fin (n κ) → ZMod (q κ)))
        (PMF.pi fun _ : Fin (m κ) => noise κ) (D κ)
    else
      ModuleLWE.randomGame (D κ)
  have h2 := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq g
  have hcoe : (Game.advantage (g false) (g true) : ℝ) =
      2 * |(Game.succProbability ((PMF.uniformOfFintype Bool).bind fun bit =>
        (g bit).map (fun guess => guess == bit)) : ℝ) - 1 / 2| := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h2
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, Game.coe_guessingAdvantage] using this
  have hcomm : Game.advantage (g false) (g true) =
      ModuleLWE.advantage
        (PMF.uniformOfFintype (Fin 1 → Fin (n κ) → ZMod (q κ)))
        (PMF.pi fun _ : Fin (m κ) => noise κ) (D κ) := by
    simpa only [g, Bool.false_eq_true, ite_true, ite_false, ModuleLWE.advantage] using
      Game.advantage_comm (g false) (g true)
  rw [hcomm] at hcoe
  have hle : (Game.succProbability ((PMF.uniformOfFintype Bool).bind fun bit =>
      (g bit).map (fun guess => guess == bit)) : ℝ) - 1 / 2 ≤
      |(Game.succProbability ((PMF.uniformOfFintype Bool).bind fun bit =>
        (g bit).map (fun guess => guess == bit)) : ℝ) - 1 / 2| := le_abs_self _
  have hnn : (0 : ℝ) ≤ |(Game.succProbability ((PMF.uniformOfFintype Bool).bind fun bit =>
      (g bit).map (fun guess => guess == bit)) : ℝ) - 1 / 2| := abs_nonneg _
  linarith

private theorem pi_uniformOfFintype_eq {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] :
    (PMF.pi fun _ : ι => PMF.uniformOfFintype α) = PMF.uniformOfFintype (ι → α) := by
  ext v
  rw [PMF.pi_apply, PMF.uniformOfFintype_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, ENNReal.inv_pow]

private theorem decisionRLWE_of_uniform_noise (m n q : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    DecisionRLWE m n q (fun κ => PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))) := by
  intro D _
  have hzero : ∀ κ, Game.advantage
      (ModuleLWE.realGame
        (PMF.uniformOfFintype (Fin 1 → Fin (n κ) → ZMod (q κ)))
        (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))) (D κ))
      (ModuleLWE.randomGame (D κ)) = 0 := by
    intro κ
    have hreal : ModuleLWE.realGame
        (PMF.uniformOfFintype (Fin 1 → Fin (n κ) → ZMod (q κ)))
        (PMF.pi fun _ : Fin (m κ) => PMF.uniformOfFintype (Fin (n κ) → ZMod (q κ))) (D κ) =
        ModuleLWE.randomGame (D κ) := by
      rw [ModuleLWE.realGame_eq_uniform_bind, ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
      refine congrArg _ (funext fun A => ?_)
      rw [pi_uniformOfFintype_eq]
      have hshift : ∀ s : Fin 1 → Fin (n κ) → ZMod (q κ),
          (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).bind
            (fun e => ProbComp.eval (D κ A (ModuleLWE.sample A s e))) =
            (PMF.uniformOfFintype (Fin (m κ) → Fin (n κ) → ZMod (q κ))).bind
              (fun b => ProbComp.eval (D κ A b)) := by
        intro s
        have hbij := PMF.uniformOfFintype_map_equiv (Equiv.addLeft (moduleSISMap A s))
        conv_rhs => rw [← hbij, PMF.bind_map]
        rfl
      simp_rw [hshift]
      exact PMF.bind_const _ _
    rw [hreal, Game.advantage_self]
  exact negligible_zero.congr' (Filter.Eventually.of_forall fun κ => (hzero κ).symm)

/-- Joint non-vacuity witness for `theorem_4_scaled_rlwe`: with prime modulus `q = 7`, unit
multiplier `t = 3 ∈ ℤ_7^*`, ring degree `n = 2`, and `m = 3` samples (using uniform error so
`DecisionRLWE` holds unconditionally), every hypothesis of Theorem 4 is jointly satisfied. -/
theorem theorem_4_hypotheses_nonvacuous :
    let m : ℕ → ℕ := fun _ => 3
    let n : ℕ → ℕ := fun _ => 2
    let q : ℕ → ℕ := fun _ => 7
    let t : ℕ → ℕ := fun _ => 3
    let noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)) :=
      fun _ => PMF.uniformOfFintype _
    ComputableInPolyTime t encUnary encNat ∧
      ComputableInPolyTime q encUnary encNat ∧
      (∀ κ, IsUnit ((t κ : ℕ) : ZMod (q κ))) ∧
      DecisionRLWE m n q noise := by
  have hu3 : IsUnit ((3 : ℕ) : ZMod 7) :=
    ⟨⟨(3 : ZMod 7), (5 : ZMod 7), by decide, by decide⟩, rfl⟩
  exact ⟨ComputableInPolyTime.const 3, ComputableInPolyTime.const 7, fun _ => hu3,
    decisionRLWE_of_uniform_noise _ _ _⟩

end Papers.arxiv_2401_14076

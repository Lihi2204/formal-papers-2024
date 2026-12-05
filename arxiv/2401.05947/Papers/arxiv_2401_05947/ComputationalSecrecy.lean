/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuolun Li, Srijoni Majumdar, Evangelos
   Pournaras, "Send Message to the Future? Blockchain-based Time Machines for Decentralized
   Reveal of Locked Information", arXiv:2401.05947, https://arxiv.org/abs/2401.05947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import CslibFrontier.Crypto.Computational.Pairing.Assumptions
import Papers.arxiv_2401_05947.Protocol
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Data.Fintype.Pi

/-!
# Computational Co-CDH Reduction for External Share Secrecy

This module complements the symbolic Dolev–Yao analysis in `SymbolicSecrecy.lean` with an exact
computational security reduction over `Cslib.Crypto.PairingGroupFamily` and
`Cslib.Crypto.coCdhExperiment` (`CslibFrontier.Crypto.Computational.Pairing.Assumptions`).

In the maximal-threshold regime `t = n + 1` (`params.threshold = n`, which includes the exact
`n = 3, t = 3` setting of Lemma 6.1, `main.tex:349`, with public broadcast
`(g₁, g₂, pk₁, pk₂, pk₃, g₁^r, g₂^r, α₃)`), only a single masked ciphertext
`α_{n+1} = P(n+1) + φ(s_{n+1})` is published. Because the client chooses `k` uniformly from the
finite field `F` (`main.tex:313`) and the Lagrange basis weight of node `0` at `params.point last`
is nonzero, `α_{n+1}` is uniformly distributed on `F` independently of `(r, sk)`. Consequently,
any external adversary recovering a target holder's share `s_{i*}` from the public broadcast
immediately solves the co-Computational Diffie–Hellman (`co-CDH`) problem with the exact same
success probability.

## Main definitions

- `Papers.arxiv_2401_05947.externalShareExperiment`: the fixed-group share-recovery experiment
  for an external adversary observing `(pk, g₁^r, g₂^r, α_{last})`.
- `Papers.arxiv_2401_05947.externalShareAdvantage`: success probability of an external adversary
  in `externalShareExperiment`.
- `Papers.arxiv_2401_05947.externalToCoCDH`: explicit reduction turning any external adversary
  into a `co-CDH` adversary for `Cslib.Crypto.coCdhExperiment`.

## Main results

- `Papers.arxiv_2401_05947.eval_externalShareExperiment_eq_coCdh`: exact distributional equality
  between `externalShareExperiment` and `coCdhExperiment` of `externalToCoCDH`.
- `Papers.arxiv_2401_05947.externalShareAdvantage_eq_coCdhAdvantage`: exact advantage identity
  `externalShareAdvantage = coCdhAdvantage (externalToCoCDH A)`.
- `Papers.arxiv_2401_05947.lemma_6_1_computational_three_holders`: specialization to the exact
  3-holder, threshold-3 setting of Lemma 6.1 (`main.tex:348-355`).
-/

namespace Papers.arxiv_2401_05947

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal

section CoCDHReduction

variable (P : PairingGroupFamily) (d : P.G₀.Desc)
variable {F : Type} [Field F] [Fintype F] {n : ℕ}

/-- Fixed-group external share-recovery experiment in the maximal-threshold setting
(`params.threshold = n`, `n + 1` holders): the challenger draws uniform `r`, holder secret keys
`sk`, and symmetric key `k`, broadcasts `(pk, g₁^r, g₂^r, α_{last})`, and accepts when the
external adversary outputs `target`'s secret share `s_{target} = (r * sk target) • g₁`. -/
noncomputable def externalShareExperiment (params : Shamir.Params F (Fin (n + 1)))
    (shareToField : P.G₀.Carrier d → F) (target : Fin (n + 1))
    (A : (Fin (n + 1) → P.G₀.Carrier d) → P.G₀.Carrier d → P.G₁.Carrier d → F →
      ProbComp (P.G₀.Carrier d)) : Experiment := do
  let r ← $ᵗ ZMod (P.G₀.order d)
  let sk ← $ᵗ (Fin (n + 1) → ZMod (P.G₀.order d))
  let k ← $ᵗ F
  let pk : Fin (n + 1) → P.G₀.Carrier d := fun i ↦ publicKey P d (sk i)
  let sField : Fin (n + 1) → F := fun i ↦ shareToField (clientShare P d (pk i) r)
  let αLast : F := maskedEval params (OneTimeMask.add F) k sField (Fin.last n)
  let guess ← A pk (clientBroadcast P d r).1 (clientBroadcast P d r).2 αLast
  return guess = clientShare P d (pk target) r

/-- Success probability of an external adversary in `externalShareExperiment`. -/
noncomputable def externalShareAdvantage (params : Shamir.Params F (Fin (n + 1)))
    (shareToField : P.G₀.Carrier d → F) (target : Fin (n + 1))
    (A : (Fin (n + 1) → P.G₀.Carrier d) → P.G₀.Carrier d → P.G₁.Carrier d → F →
      ProbComp (P.G₀.Carrier d)) : ℝ≥0 :=
  Experiment.succProbability (externalShareExperiment P d params shareToField target A)

/-- Explicit co-CDH reduction: given challenge `(u₀, u₁, v₀) = (r • g₁, r • g₂, b • g₁)`, plant
`v₀` as holder `target`'s public key, sample the remaining secret keys and a uniform ciphertext
`α`, and invoke the external adversary `A`. -/
noncomputable def externalToCoCDH (target : Fin (n + 1))
    (A : (Fin (n + 1) → P.G₀.Carrier d) → P.G₀.Carrier d → P.G₁.Carrier d → F →
      ProbComp (P.G₀.Carrier d))
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d) :
    ProbComp (P.G₀.Carrier d) := do
  let skOther ← $ᵗ (Fin (n + 1) → ZMod (P.G₀.order d))
  let α ← $ᵗ F
  let pk : Fin (n + 1) → P.G₀.Carrier d :=
    fun i ↦ if i = target then v₀ else publicKey P d (skOther i)
  A pk u₀ u₁ α

/-- Involutive equivalence swapping a scalar `b` with coordinate `target` of a key vector `sk`. -/
private noncomputable def swapCoordEquiv {α : Type*} (target : Fin (n + 1)) :
    (α × (Fin (n + 1) → α)) ≃ (Fin (n + 1) → α) × α where
  toFun p := (Function.update p.2 target p.1, p.2 target)
  invFun q := (q.1 target, Function.update q.1 target q.2)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv q := by
    ext
    · simp
    · simp

/-- **Exact distributional reduction to co-CDH**: when `params.threshold = n` (so only the last
ciphertext `α_{last}` is published), `externalShareExperiment` has the exact same outcome
distribution as `coCdhExperiment` run on `externalToCoCDH P d target A`. -/
theorem eval_externalShareExperiment_eq_coCdh (params : Shamir.Params F (Fin (n + 1)))
    (hth : params.threshold = n) (shareToField : P.G₀.Carrier d → F) (target : Fin (n + 1))
    (A : (Fin (n + 1) → P.G₀.Carrier d) → P.G₀.Carrier d → P.G₁.Carrier d → F →
      ProbComp (P.G₀.Carrier d)) :
    ProbComp.eval (externalShareExperiment P d params shareToField target A) =
      ProbComp.eval (coCdhExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (externalToCoCDH P d target A)) := by
  have hlast : params.threshold ≤ (Fin.last n).1 := by
    simp [hth]
  simp only [externalShareExperiment, coCdhExperiment, externalToCoCDH,
    ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun r ↦ ?_)
  -- Step 1: Replace the affine masked ciphertext `αLast(k)` by a uniform draw `α ← F`.
  have hstep1 :
      (PMF.uniformOfFintype (Fin (n + 1) → ZMod (P.G₀.order d))).bind (fun sk ↦
        (PMF.uniformOfFintype F).bind fun k ↦
          (ProbComp.eval (A (fun i ↦ publicKey P d (sk i))
            (clientBroadcast P d r).1 (clientBroadcast P d r).2
            (maskedEval params (OneTimeMask.add F) k
              (fun i ↦ shareToField (clientShare P d (publicKey P d (sk i)) r))
              (Fin.last n)))).bind fun guess ↦
            PMF.pure (decide (guess = clientShare P d (publicKey P d (sk target)) r))) =
      (PMF.uniformOfFintype (Fin (n + 1) → ZMod (P.G₀.order d))).bind (fun sk ↦
        (PMF.uniformOfFintype F).bind fun α ↦
          (ProbComp.eval (A (fun i ↦ publicKey P d (sk i))
            (clientBroadcast P d r).1 (clientBroadcast P d r).2 α)).bind fun guess ↦
            PMF.pure (decide (guess = (r * sk target) • P.G₀.generator d))) := by
    refine congrArg (PMF.bind _) (funext fun sk ↦ ?_)
    simp_rw [clientShare_publicKey]
    let sField : Fin (n + 1) → F :=
      fun i ↦ shareToField ((r * sk i) • P.G₀.generator d)
    obtain ⟨c₀, offset, hc₀, haff⟩ := maskedEval_add_affine_of_masked params sField hlast
    let e : F ≃ F := (Equiv.mulLeft₀ c₀ hc₀).trans (Equiv.addRight offset)
    have he_eq : ∀ k : F, maskedEval params (OneTimeMask.add F) k sField (Fin.last n) = e k :=
      fun k ↦ haff k
    refine (congrArg (PMF.bind _) (funext fun k ↦ ?_)).trans
      (PMF.uniformOfFintype_bind_equiv e _)
    rw [he_eq k]
  rw [hstep1]
  -- Step 2: Match uniform `sk` with `(b, skOther) ↦ Function.update skOther target b`.
  have hstep2 :
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun b ↦
        (PMF.uniformOfFintype (Fin (n + 1) → ZMod (P.G₀.order d))).bind fun skOther ↦
          (PMF.uniformOfFintype F).bind fun α ↦
            (ProbComp.eval (A (fun i ↦ if i = target then b • P.G₀.generator d
                else publicKey P d (skOther i))
              (r • P.G₀.generator d) (r • P.G₁.generator d) α)).bind fun guess ↦
              PMF.pure (decide (guess = (r * b) • P.G₀.generator d))) =
      (PMF.uniformOfFintype (Fin (n + 1) → ZMod (P.G₀.order d))).bind (fun sk ↦
        (PMF.uniformOfFintype F).bind fun α ↦
          (ProbComp.eval (A (fun i ↦ publicKey P d (sk i))
            (r • P.G₀.generator d) (r • P.G₁.generator d) α)).bind fun guess ↦
            PMF.pure (decide (guess = (r * sk target) • P.G₀.generator d))) := by
    let body : (Fin (n + 1) → ZMod (P.G₀.order d)) → PMF Bool := fun sk ↦
      (PMF.uniformOfFintype F).bind fun α ↦
        (ProbComp.eval (A (fun i ↦ publicKey P d (sk i))
          (r • P.G₀.generator d) (r • P.G₁.generator d) α)).bind fun guess ↦
          PMF.pure (decide (guess = (r * sk target) • P.G₀.generator d))
    have hrew : ∀ (b : ZMod (P.G₀.order d)) (skOther : Fin (n + 1) → ZMod (P.G₀.order d)),
        (fun i ↦ if i = target then b • P.G₀.generator d else publicKey P d (skOther i)) =
          (fun i ↦ publicKey P d ((swapCoordEquiv target (b, skOther)).1 i)) := by
      intro b skOther
      funext i
      by_cases hi : i = target
      · subst hi
        have hupd : (swapCoordEquiv i (b, skOther)).1 i = b := by simp [swapCoordEquiv]
        simp only [↓reduceIte, hupd]
        rfl
      · simp [swapCoordEquiv, hi]
    have hrewb : ∀ (b : ZMod (P.G₀.order d)) (skOther : Fin (n + 1) → ZMod (P.G₀.order d)),
        b = (swapCoordEquiv target (b, skOther)).1 target := by
      intro b skOther
      simp [swapCoordEquiv]
    calc
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun b ↦
          (PMF.uniformOfFintype (Fin (n + 1) → ZMod (P.G₀.order d))).bind fun skOther ↦
            (PMF.uniformOfFintype F).bind fun α ↦
              (ProbComp.eval (A (fun i ↦ if i = target then b • P.G₀.generator d
                  else publicKey P d (skOther i))
                (r • P.G₀.generator d) (r • P.G₁.generator d) α)).bind fun guess ↦
                PMF.pure (decide (guess = (r * b) • P.G₀.generator d)))
          = (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun b ↦
              (PMF.uniformOfFintype (Fin (n + 1) → ZMod (P.G₀.order d))).bind fun skOther ↦
                body (swapCoordEquiv target (b, skOther)).1) := by
        refine congrArg (PMF.bind _) (funext fun b ↦
          congrArg (PMF.bind _) (funext fun skOther ↦ ?_))
        simp only [body, hrew b skOther]
        rw [← hrewb b skOther]
      _ = (PMF.uniformOfFintype (Fin (n + 1) → ZMod (P.G₀.order d))).bind body :=
        PMF.uniformOfFintype_bind_bind_fst_equiv (swapCoordEquiv target) body
  simpa only [clientBroadcast_fst, clientBroadcast_snd] using hstep2.symm

/-- **Exact computational co-CDH reduction**: the external adversary's probability of recovering
holder `target`'s secret share equals the co-CDH advantage of `externalToCoCDH P d target A`. -/
theorem externalShareAdvantage_eq_coCdhAdvantage (params : Shamir.Params F (Fin (n + 1)))
    (hth : params.threshold = n) (shareToField : P.G₀.Carrier d → F) (target : Fin (n + 1))
    (A : (Fin (n + 1) → P.G₀.Carrier d) → P.G₀.Carrier d → P.G₁.Carrier d → F →
      ProbComp (P.G₀.Carrier d)) :
    externalShareAdvantage P d params shareToField target A =
      coCdhAdvantage (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (externalToCoCDH P d target A) := by
  simp only [externalShareAdvantage, coCdhAdvantage, Experiment.succProbability,
    eval_externalShareExperiment_eq_coCdh P d params hth shareToField target A]

/-- **Computational co-CDH companion to Lemma 6.1** (`main.tex:348-355`): in the 3-holder,
threshold-3 system (`Fin 3`, `params.threshold = 2`, public broadcast
`(pk₁, pk₂, pk₃, g₁^r, g₂^r, α₃)`), any external adversary's probability of recovering holder
`target`'s secret share equals the co-CDH advantage of `externalToCoCDH P d target A`. -/
theorem lemma_6_1_computational_three_holders (params : Shamir.Params F (Fin 3))
    (hth : params.threshold = 2) (shareToField : P.G₀.Carrier d → F) (target : Fin 3)
    (A : (Fin 3 → P.G₀.Carrier d) → P.G₀.Carrier d → P.G₁.Carrier d → F →
      ProbComp (P.G₀.Carrier d)) :
    externalShareAdvantage P d params shareToField target A =
      coCdhAdvantage (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (externalToCoCDH P d target A) :=
  externalShareAdvantage_eq_coCdhAdvantage P d params hth shareToField target A

end CoCDHReduction

end Papers.arxiv_2401_05947

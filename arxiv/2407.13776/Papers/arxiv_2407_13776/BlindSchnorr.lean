module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kempen, Johan Pouwelse, "Offline
   Digital Euro: a Minimum Viable CBDC using Groth-Sahai proofs", arXiv:2407.13776,
   https://arxiv.org/abs/2407.13776. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.DiscreteLog
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Blind Schnorr Signatures and Security Assumptions

Formalizes Sections 4 and 5.1 (including Figure 1) of Leon Kempen and Johan Pouwelse,
"Offline Digital Euro: a Minimum Viable CBDC using Groth-Sahai proofs" (`arXiv:2407.13776`).

We instantiate the group carrier via `Cslib.Crypto.PrimeOrderGroupFamily`, whose additive
`ZMod q`-module convention writes `g ^ a` as `a • g` and `g * h` as `g + h`.

## Main definitions

* `BlindSchnorrSignature`: a Schnorr signature pair `(σ, c)` over `ZMod q`.
* `BlindSchnorrTranscript`: the signer's view `(r, c', σ')` during a blind signing session.
* `bssRun`, `bssVerify`: the 6-step hash-based Blind Schnorr Signature (BSS) protocol of §5.1.
* `schnorrSign`: plain Schnorr signing obtained from `bssRun` with zero blinding factors
  (used in §6.3 to sign `θ₁` under commitment randomness `r`).
* `bssJointDist`: the joint distribution of `(transcript, signature)` under uniform blinding.

## Main results

* `bss_recoveredCommitment_eq`, `bss_complete`: algebraic correctness of Blind Schnorr signatures.
* `bss_unique_blinding`: unique blinding factors linking any valid signer transcript to any valid
  signature over `ZMod q`.
* `bss_perfect_blindness`, `bss_view_independent_of_msg`, `bss_sig_independent_of_nonce`:
  exact statistical independence of signer view and resulting signature under uniform blinding
  in `ZMod q × ZMod q`.
* `bss_units_blinding_support_exclusion`: formalization note showing that restricting blinding
  factors to nonzero scalars `(ZMod q)ˣ` excludes transcripts with `c = c'` or `σ = σ'`.
* `bss_special_soundness`: two distinct challenges for the same commitment extract the secret key.
* `bss_unhashed_malleability`: homomorphic malleability when signing raw messages without hashing.
* `schnorr_eufCma_of_cdh`: EUF-CMA security of native ROM Schnorr signatures under CDH (via
  `CslibFrontier`).
-/

public section

namespace Papers.arxiv_2407_13776

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

section Protocol

variable (F : PrimeOrderGroupFamily) (d : F.Desc)

/-- A Blind Schnorr signature `(σ, c)` over the scalar field `ZMod (F.order d)` (§5.1, Step 5). -/
@[ext]
structure BlindSchnorrSignature where
  /-- Unblinded scalar response `σ = σ' - α`. -/
  sigma : ZMod (F.order d)
  /-- Hash challenge `c = H(r' || M)`. -/
  challenge : ZMod (F.order d)
  deriving DecidableEq

/-- The signing party's view `(r, c', σ')` of a Blind Schnorr session (§5.1, Steps 1–4). -/
@[ext]
structure BlindSchnorrTranscript where
  /-- Signer commitment `r = k • g`. -/
  commitment : F.Carrier d
  /-- Blinded challenge `c' = c + β` sent by the client. -/
  blindedChallenge : ZMod (F.order d)
  /-- Blinded response `σ' = k - c' * x` returned by the signer. -/
  blindedResponse : ZMod (F.order d)
  deriving DecidableEq

/-- Step 1 of §5.1: the signer forms commitment `r = k • g`. -/
def bssSignerCommit (k : ZMod (F.order d)) : F.Carrier d :=
  k • F.generator d

/-- Step 2 of §5.1: the client blinds commitment `r` using factors `(α, β)` and public key `y`,
producing `r' = r - α • g - β • y` (multiplicatively `r · g^(-α) · y^(-β)`). -/
def bssBlindCommit (y r : F.Carrier d) (α β : ZMod (F.order d)) : F.Carrier d :=
  r - α • F.generator d - β • y

/-- Step 4 of §5.1: the signer computes the blinded response `σ' = k - c' * x`. -/
def bssSignerRespond (x k c' : ZMod (F.order d)) : ZMod (F.order d) :=
  k - c' * x

/-- Step 5 of §5.1: the client unblinds the response to `σ = σ' - α`. -/
def bssUnblind (σ' α : ZMod (F.order d)) : ZMod (F.order d) :=
  σ' - α

/-- Runs Steps 1–5 of the Blind Schnorr Signature protocol (§5.1, Figure 1) for signer secret key
`x`, signer nonce `k`, client blinding factors `(α, β)`, hash function `H`, and message `m`,
returning both the signer's transcript and the client's final signature. -/
def bssRun {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k α β : ZMod (F.order d)) (m : Msg) :
    BlindSchnorrTranscript F d × BlindSchnorrSignature F d :=
  let y := x • F.generator d
  let r := bssSignerCommit F d k
  let r' := bssBlindCommit F d y r α β
  let c := H r' m
  let c' := c + β
  let σ' := bssSignerRespond F d x k c'
  let σ := bssUnblind F d σ' α
  (⟨r, c', σ'⟩, ⟨σ, c⟩)

/-- Step 6 of §5.1: recovered verification commitment `r_v = σ • g + c • y`
(multiplicatively `g^σ · y^c`). -/
def bssRecoveredCommit (y : F.Carrier d) (sig : BlindSchnorrSignature F d) : F.Carrier d :=
  sig.sigma • F.generator d + sig.challenge • y

/-- Step 6 of §5.1: verification predicate `c = H(r_v || M)` for signature `sig` on message `m`
under public key `y`. -/
def bssVerify {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (y : F.Carrier d) (m : Msg) (sig : BlindSchnorrSignature F d) : Prop :=
  sig.challenge = H (bssRecoveredCommit F d y sig) m

/-- Plain Schnorr signature on message `m` under secret key `x` and nonce `k`, obtained as the
unblinded (`α = 0, β = 0`) specialization of `bssRun` (used in §6.3 to sign `θ₁` with key `r`). -/
def schnorrSign {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k : ZMod (F.order d)) (m : Msg) : BlindSchnorrSignature F d :=
  (bssRun F d H x k 0 0 m).2

/-- A signer transcript `(r, c', σ')` is algebraically valid for public key `y` when
`σ' • g + c' • y = r`. -/
def bssTranscriptValid (y : F.Carrier d) (tr : BlindSchnorrTranscript F d) : Prop :=
  tr.blindedResponse • F.generator d + tr.blindedChallenge • y = tr.commitment

/-- The commitment recovered during verification matches the client's blinded commitment `r'`. -/
theorem bss_recoveredCommitment_eq {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k α β : ZMod (F.order d)) (m : Msg) :
    bssRecoveredCommit F d (x • F.generator d) (bssRun F d H x k α β m).2 =
      bssBlindCommit F d (x • F.generator d) (bssSignerCommit F d k) α β := by
  simp only [bssRecoveredCommit, bssRun, bssBlindCommit, bssSignerCommit,
    bssSignerRespond, bssUnblind, smul_smul]
  have h1 : (k - (H (k • F.generator d - α • F.generator d - (β * x) • F.generator d) m + β) * x -
      α) • F.generator d +
      (H (k • F.generator d - α • F.generator d - (β * x) • F.generator d) m * x) • F.generator d =
      (k - α - β * x) • F.generator d := by
    rw [← add_smul]
    congr 1
    ring
  have h2 : k • F.generator d - α • F.generator d - (β * x) • F.generator d =
      (k - α - β * x) • F.generator d := by
    simp only [sub_smul]
  rw [h1, h2]

/-- **Completeness of Blind Schnorr Signatures (§5.1)**: any honestly executed BSS session produces
a signature accepted by `bssVerify`. -/
theorem bss_complete {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k α β : ZMod (F.order d)) (m : Msg) :
    bssVerify F d H (x • F.generator d) m (bssRun F d H x k α β m).2 := by
  unfold bssVerify
  rw [bss_recoveredCommitment_eq]
  rfl

/-- **Completeness of plain Schnorr signatures**: `schnorrSign` always passes `bssVerify`. -/
theorem schnorrSign_complete {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k : ZMod (F.order d)) (m : Msg) :
    bssVerify F d H (x • F.generator d) m (schnorrSign F d H x k m) :=
  bss_complete F d H x k 0 0 m

/-- Every honest BSS transcript satisfies the Schnorr verification equation
`σ' • g + c' • y = r`. -/
theorem bss_transcript_valid {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k α β : ZMod (F.order d)) (m : Msg) :
    bssTranscriptValid F d (x • F.generator d) (bssRun F d H x k α β m).1 := by
  simp only [bssTranscriptValid, bssRun, bssSignerCommit, bssSignerRespond, smul_smul]
  rw [← add_smul]
  congr 1
  ring

/-- **Unique blinding correspondence (§5.1)**: given any valid signer transcript `(r, c', σ')` for
public key `y` and any valid signature `(σ, c)` on any message `m`, there exist unique blinding
factors `(α, β) ∈ ZMod q × ZMod q` linking that transcript to that signature. -/
theorem bss_unique_blinding {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (y : F.Carrier d) (m : Msg) (tr : BlindSchnorrTranscript F d)
    (sig : BlindSchnorrSignature F d)
    (htr : bssTranscriptValid F d y tr) (hsig : bssVerify F d H y m sig) :
    ∃! p : ZMod (F.order d) × ZMod (F.order d),
      let r' := bssBlindCommit F d y tr.commitment p.1 p.2
      H r' m = sig.challenge ∧
        sig.challenge + p.2 = tr.blindedChallenge ∧
        bssUnblind F d tr.blindedResponse p.1 = sig.sigma := by
  refine ⟨(tr.blindedResponse - sig.sigma, tr.blindedChallenge - sig.challenge), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hr' : bssBlindCommit F d y tr.commitment
          (tr.blindedResponse - sig.sigma) (tr.blindedChallenge - sig.challenge) =
          bssRecoveredCommit F d y sig := by
        unfold bssBlindCommit bssRecoveredCommit
        rw [← htr]
        simp only [sub_smul]
        abel
      rw [hr', ← hsig]
    · ring
    · unfold bssUnblind
      ring
  · rintro ⟨α, β⟩ ⟨_, hβ, hα⟩
    ext
    · unfold bssUnblind at hα
      linear_combination -hα
    · linear_combination hβ

/-- **Bijective blinding reparameterization**: for fixed secret key `x`, signer nonce `k`, and
message `m`, the map `(α, β) ↦ (k - α - β * x, H((k - α - β * x) • g, m) + β)` is an equivalence
on `ZMod q × ZMod q`. -/
def bssBlindingEquiv {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k : ZMod (F.order d)) (m : Msg) :
    (ZMod (F.order d) × ZMod (F.order d)) ≃ (ZMod (F.order d) × ZMod (F.order d)) where
  toFun p :=
    let u := k - p.1 - p.2 * x
    (u, H (u • F.generator d) m + p.2)
  invFun q :=
    let β := q.2 - H (q.1 • F.generator d) m
    (k - q.1 - β * x, β)
  left_inv p := by
    ext
    · dsimp only
      ring
    · dsimp only
      ring
  right_inv q := by
    ext
    · dsimp only
      ring
    · dsimp only
      have hu : k - (k - q.1 - (q.2 - H (q.1 • F.generator d) m) * x) -
          (q.2 - H (q.1 • F.generator d) m) * x = q.1 := by ring
      rw [hu]
      ring

/-- Joint distribution of `(transcript, signature)` when client blinding factors `(α, β)` are drawn
uniformly from `ZMod (F.order d) × ZMod (F.order d)`. -/
noncomputable def bssJointDist {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k : ZMod (F.order d)) (m : Msg) :
    PMF (BlindSchnorrTranscript F d × BlindSchnorrSignature F d) :=
  (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).map
    fun p => bssRun F d H x k p.1 p.2 m

/-- Product-factorization of `bssJointDist`: under uniform `(α, β) ∈ ZMod q × ZMod q`, the signer
view depends only on an independent uniform `c'` and the signature depends only on an independent
uniform `u`. -/
theorem bssJointDist_eq_product {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k : ZMod (F.order d)) (m : Msg) :
    bssJointDist F d H x k m =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c' =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun u =>
          (⟨k • F.generator d, c', k - c' * x⟩,
           ⟨u - H (u • F.generator d) m * x, H (u • F.generator d) m⟩) := by
  let e := bssBlindingEquiv F d H x k m
  let g : ZMod (F.order d) × ZMod (F.order d) →
      BlindSchnorrTranscript F d × BlindSchnorrSignature F d := fun q =>
    (⟨k • F.generator d, q.2, k - q.2 * x⟩,
     ⟨q.1 - H (q.1 • F.generator d) m * x, H (q.1 • F.generator d) m⟩)
  have hcomp : (fun p => bssRun F d H x k p.1 p.2 m) = g ∘ e := by
    funext ⟨α, β⟩
    simp only [Function.comp_def, g, e, bssBlindingEquiv, Equiv.coe_fn_mk, bssRun,
      bssSignerCommit, bssBlindCommit, bssSignerRespond, bssUnblind, smul_smul]
    have hr' : k • F.generator d - α • F.generator d - (β * x) • F.generator d =
        (k - α - β * x) • F.generator d := by
      simp only [sub_smul]
    rw [hr']
    congr 1
    ext
    · ring
    · rfl
  unfold bssJointDist
  rw [hcomp]
  change (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind
      (fun a => PMF.pure (g (e a))) = _
  rw [PMF.uniformOfFintype_bind_equiv e (fun p => PMF.pure (g p))]
  rw [PMF.uniformOfFintype_bind_map (f := fun c' u => g (u, c'))]
  change _ = (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind
      (fun p => PMF.pure (g ((Equiv.prodComm _ _) p)))
  exact (PMF.uniformOfFintype_bind_equiv (Equiv.prodComm _ _) (fun p => PMF.pure (g p))).symm

/-- The signer's marginal transcript distribution is completely independent of the message `m`. -/
theorem bss_view_independent_of_msg {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k : ZMod (F.order d)) (m₁ m₂ : Msg) :
    (bssJointDist F d H x k m₁).map Prod.fst = (bssJointDist F d H x k m₂).map Prod.fst := by
  have hmarg : ∀ m : Msg, (bssJointDist F d H x k m).map Prod.fst =
      (PMF.uniformOfFintype (ZMod (F.order d))).map
        fun c' => ⟨k • F.generator d, c', k - c' * x⟩ := by
    intro m
    rw [bssJointDist_eq_product, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    have hconst (a : ZMod (F.order d)) :
        (PMF.uniformOfFintype (ZMod (F.order d))).map
          (fun _ => (⟨k • F.generator d, a, k - a * x⟩ : BlindSchnorrTranscript F d)) =
          PMF.pure ⟨k • F.generator d, a, k - a * x⟩ :=
      PMF.map_const _ _
    simp only [hconst]
    rfl
  rw [hmarg m₁, hmarg m₂]

/-- The client's marginal signature distribution is completely independent of the signer nonce
`k`. -/
theorem bss_sig_independent_of_nonce {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k₁ k₂ : ZMod (F.order d)) (m : Msg) :
    (bssJointDist F d H x k₁ m).map Prod.snd = (bssJointDist F d H x k₂ m).map Prod.snd := by
  have hmarg : ∀ k : ZMod (F.order d), (bssJointDist F d H x k m).map Prod.snd =
      (PMF.uniformOfFintype (ZMod (F.order d))).map
        fun u => ⟨u - H (u • F.generator d) m * x, H (u • F.generator d) m⟩ := by
    intro k
    rw [bssJointDist_eq_product, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, PMF.bind_const]
  rw [hmarg k₁, hmarg k₂]

/-- **Perfect Blindness (§5.1)**: under uniform blinding `(α, β) ∈ ZMod q × ZMod q`, the signer's
view and the client's final signature are statistically independent (their joint PMF equals the
product of their marginals). -/
theorem bss_perfect_blindness {Msg : Type*} (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k : ZMod (F.order d)) (m : Msg)
    (tr : BlindSchnorrTranscript F d) (sig : BlindSchnorrSignature F d) :
    bssJointDist F d H x k m (tr, sig) =
      ((bssJointDist F d H x k m).map Prod.fst) tr *
        ((bssJointDist F d H x k m).map Prod.snd) sig := by
  let fTr : ZMod (F.order d) → BlindSchnorrTranscript F d :=
    fun c' => ⟨k • F.generator d, c', k - c' * x⟩
  let fSig : ZMod (F.order d) → BlindSchnorrSignature F d :=
    fun u => ⟨u - H (u • F.generator d) m * x, H (u • F.generator d) m⟩
  rw [bssJointDist_eq_product]
  have hfst : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c' =>
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun u =>
        (fTr c', fSig u)).map Prod.fst =
      (PMF.uniformOfFintype (ZMod (F.order d))).map fTr := by
    rw [PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    have hconst (c' : ZMod (F.order d)) :
        (PMF.uniformOfFintype (ZMod (F.order d))).map (fun _ => fTr c') = PMF.pure (fTr c') :=
      PMF.map_const _ _
    simp only [hconst]
    rfl
  have hsnd : ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c' =>
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun u =>
        (fTr c', fSig u)).map Prod.snd =
      (PMF.uniformOfFintype (ZMod (F.order d))).map fSig := by
    rw [PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, PMF.bind_const]
  change ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c' =>
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun u => (fTr c', fSig u)) (tr, sig) =
    (((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c' =>
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun u => (fTr c', fSig u)).map Prod.fst) tr *
    (((PMF.uniformOfFintype (ZMod (F.order d))).bind fun c' =>
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun u => (fTr c', fSig u)).map Prod.snd) sig
  rw [hfst, hsnd]
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, Prod.mk.injEq]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h1 : tr = fTr c' <;> by_cases h2 : sig = fSig u <;>
    simp [h1, h2, mul_comm]

/-- **Formalization note on `(ZMod q)ˣ` vs `ZMod q` blinding (§5.1, Step 2)**: when blinding factors
`α, β` are restricted to nonzero scalars `(ZMod (F.order d))ˣ`, the unblinded signature strictly
satisfies `sig.sigma ≠ tr.blindedResponse` and `sig.challenge ≠ tr.blindedChallenge`. Thus exact
perfect blindness holds over `ZMod q × ZMod q` (whereas `(ZMod q)ˣ × (ZMod q)ˣ` excludes those
boundary values). -/
theorem bss_units_blinding_support_exclusion {Msg : Type*}
    (H : F.Carrier d → Msg → ZMod (F.order d))
    (x k : ZMod (F.order d)) (α β : (ZMod (F.order d))ˣ) (m : Msg) :
    let res := bssRun F d H x k α.val β.val m
    res.2.sigma ≠ res.1.blindedResponse ∧ res.2.challenge ≠ res.1.blindedChallenge := by
  dsimp only [bssRun, bssUnblind]
  constructor
  · intro h
    have h0 : α.val = 0 := by linear_combination -h
    exact α.ne_zero h0
  · intro h
    have h0 : β.val = 0 := by linear_combination -h
    exact β.ne_zero h0

/-- **Special soundness of Schnorr equations**: if two signatures `(σ₁, c₁)` and `(σ₂, c₂)` for
public key `y = x • g` recover the same commitment `r_v` with distinct challenges `c₁ ≠ c₂`, then
the secret key is uniquely extracted as `x = (σ₁ - σ₂) * (c₂ - c₁)⁻¹`. -/
theorem bss_special_soundness (x : ZMod (F.order d))
    (sig₁ sig₂ : BlindSchnorrSignature F d)
    (hr : bssRecoveredCommit F d (x • F.generator d) sig₁ =
      bssRecoveredCommit F d (x • F.generator d) sig₂)
    (hc : sig₁.challenge ≠ sig₂.challenge) :
    x = (sig₁.sigma - sig₂.sigma) * (sig₂.challenge - sig₁.challenge)⁻¹ := by
  simp only [bssRecoveredCommit, smul_smul, ← add_smul] at hr
  have hscalar := F.smul_generator_injective d hr
  have hdiff : sig₂.challenge - sig₁.challenge ≠ 0 := sub_ne_zero.mpr hc.symm
  have hmul : (sig₂.challenge - sig₁.challenge) * x = sig₁.sigma - sig₂.sigma := by
    linear_combination -hscalar
  calc
    x = ((sig₂.challenge - sig₁.challenge) * x) * (sig₂.challenge - sig₁.challenge)⁻¹ := by
      rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hdiff, one_mul]
    _ = (sig₁.sigma - sig₂.sigma) * (sig₂.challenge - sig₁.challenge)⁻¹ := by
      rw [hmul]

/-- **Unhashed homomorphic malleability (§5.1, lines 292–296)**: without hashing, if `(σ, M)`
satisfies the algebraic Schnorr relation `σ • g + M • y = r_v`, then for every scalar `a`, the
scaled pair `(a * σ, a * M)` satisfies the relation for scaled commitment `a • r_v`. -/
theorem bss_unhashed_malleability (y : F.Carrier d) (sig : BlindSchnorrSignature F d)
    (a : ZMod (F.order d)) :
    bssRecoveredCommit F d y ⟨a * sig.sigma, a * sig.challenge⟩ =
      a • bssRecoveredCommit F d y sig := by
  simp only [bssRecoveredCommit, smul_add, mul_smul]

end Protocol

section SecurityBridge

/-- **Security bridge (§4 & §5.1)**: under the Computational Diffie–Hellman assumption (`CDH`)
from Section 4, the Discrete Logarithm assumption holds (`CDH.discreteLog`), and therefore
`CslibFrontier`'s native ROM Schnorr signature scheme is EUF-CMA secure. -/
theorem schnorr_eufCma_of_cdh (F : PrimeOrderGroupFamily) {description : ℕ → F.Desc}
    (hCDH : F.CDH fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hwq : ∀ n, 2 ^ width n ≤ F.order (description n))
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.EUFCMA (fun n => encBitString (width n))
      (fun n => F.schnorrNativeROMScheme n (description n) (width n)) :=
  hCDH.discreteLog.eufCma_schnorrNativeROMScheme hdescription hwidth hwq hchallenge

end SecurityBridge

end Papers.arxiv_2407_13776

end

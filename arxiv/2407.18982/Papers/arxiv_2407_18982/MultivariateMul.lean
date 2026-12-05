module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Lin, Yasir Glani, Ping Luo, "Low-Latency
   Privacy-Preserving Deep Learning Design via Secure MPC", arXiv:2407.18982,
   https://arxiv.org/abs/2407.18982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import Papers.arxiv_2407_18982.Defs
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Ring

/-!
# Multivariate Beaver Multiplication Protocol, Complexity, and Security (`arXiv:2407.18982`)

This module formalizes Section 4.1 (Algorithm 2 `\label{alg:multivariate_multiplication}`,
`main.tex:287-340`) and Section 5 (Equation (3) global system and Theorem 1, `main.tex:426-473`)
of Ke Lin, Yasir Glani, and Ping Luo, *"Low-Latency Privacy-Preserving Deep Learning Design via
Secure MPC"* (`arXiv:2407.18982`), on top of `CslibFrontier.Crypto.Protocols.MPC.Basic` and
`Broadcast`.

## Main definitions

* `Papers.arxiv_2407_18982.multivariateBeaverFunctionality`, `multivariateBeaverSpec`,
  `multivariateBeaverWorld`: ideal `m`-party TTP preprocessing functionality dealing uniform
  additive shares of `n` masks `a_1, ..., a_n` and all higher cross-terms `∏_{k ∈ S} a_k`
  (`|S| ≥ 2`) over `ZMod Q`.
* `Papers.arxiv_2407_18982.multivariateMulSchedule`, `multivariateMulProtocol`:
  synchronous `m`-party `n`-ary multivariate Beaver multiplication protocol (Algorithm 2).
* `Papers.arxiv_2407_18982.inputShareSetup`:
  additive secret-sharing setup dealing independent uniform additive shares of `x : Fin n → ZMod Q`.
* `Papers.arxiv_2407_18982.multivariateMulCoalitionViewDist`, `multivariateMulPartyViewDist`:
  coalition and single-party view distributions for Algorithm 2 on secret inputs `x`.
* `Papers.arxiv_2407_18982.sharedMultivariateMulFunctionality`, `multivariateMulSim`:
  ideal `n`-ary shared multiplication functionality and proper-coalition simulator (`n ≥ 2`).
* `Papers.arxiv_2407_18982.SatisfiesGlobalSystem`, `globalSystemAggregateEqCount`,
  `singlePartyUnknownCount`: Equation (3) global system and variable/equation counts
  (`main.tex:455-465`).

## Main results

* `Papers.arxiv_2407_18982.mem_support_multivariateBeaverFunctionality_iff`,
  `eval_restrict_multivariateBeaverFunctionality`: support characterization and proper-coalition
  uniformity of the TTP's multivariate Beaver tuple preprocessing.
* `Papers.arxiv_2407_18982.sum_output_multivariateMulProtocol`:
  output correctness of Algorithm 2 on every supported execution.
* `Papers.arxiv_2407_18982.satisfiesGlobalSystem_of_mem_support`,
  `globalSystemAggregateEqCount_eq`, `singlePartyUnknownCount_bounds`:
  Equation (3) satisfaction, exact equation count `2^n + 2n - 1`, and `Θ(2^n ‖𝒫‖)` unknown count.
* `Papers.arxiv_2407_18982.multivariateMul_coalition_view_indistinguishable`:
  collusion-resilient view indistinguishability for every proper coalition `I ≠ Finset.univ`
  (`main.tex:431, 468-470`).
* `Papers.arxiv_2407_18982.multivariateMul_party_view_indistinguishable`,
  `multivariateMul_random_input_view_indistinguishable`:
  Theorem 1 (`main.tex:468-470`) for deterministic and randomly distributed secret inputs `x', x''`.
* `Papers.arxiv_2407_18982.perfectSemiHonestPrivateProper_multivariateMul`:
  full Goldreich proper-coalition perfect semi-honest privacy (`PerfectSemiHonestPrivateProper`)
  for every `n ≥ 2`, generalizing `Cslib.Crypto.Protocols.MPC.Beaver`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2407_18982

open Cslib Cslib.Crypto.Protocols.MPC Cslib.ProbComp Cslib.Probability

/-! ### Ideal `m`-party multivariate Beaver tuple preprocessing (TTP) -/

/-- Randomized `m`-party TTP preprocessing functionality for `n`-ary multivariate Beaver
multiplication over `ZMod Q` (Section 4.1, `main.tex:294-296`): samples independent uniform
degree-1 mask shares `a : Fin n → Fin m → ZMod Q` and independent uniform additive shares of every
cross-term `∏_{k ∈ S} (∑_q a_k_q)` for `S ⊆ Fin n` with `|S| ≥ 2`. -/
@[expose] noncomputable def multivariateBeaverFunctionality (Q m n : ℕ) [NeZero Q] :
    Functionality m (fun _ => Unit) (fun _ => MultivariateShare (ZMod Q) n) :=
  fun _ => do
    let a ← ProbComp.uniform (Fin n → Fin m → ZMod Q)
    let init ← ProbComp.uniform (HigherSubset n → Fin (m - 1) → ZMod Q)
    return fun p =>
      { masks := fun k => a k p
        crossTerms := fun S =>
          ProbComp.completeShares m (∏ k ∈ S.1, ∑ q : Fin m, a k q) (init S) p }

/-- `m`-ary oracle specification for multivariate Beaver tuple preprocessing over `ZMod Q`. -/
@[expose, reducible] def multivariateBeaverSpec (Q m n : ℕ) : MultiOracleSpec where
  Op := Unit
  arity _ := m
  Query _ _ := Unit
  Answer _ _ := MultivariateShare (ZMod Q) n

/-- Ideal memoryless world for `multivariateBeaverSpec Q m n`. -/
@[expose] noncomputable def multivariateBeaverWorld (Q m n : ℕ) [NeZero Q] :
    MultiOracleWorld (multivariateBeaverSpec Q m n) :=
  fun _ q => multivariateBeaverFunctionality Q m n q

/-- Deterministically complete `m - 1` erased cross-term shares (outside party `j₀`) together with
degree-1 masks `a` into an `m`-party `MultivariateShare` tuple satisfying all product relations. -/
@[expose] def completeMultivariateTuple {R : Type} [CommRing R] {m n : ℕ}
    (j₀ : Fin m) (a : Fin n → Fin m → R)
    (cE : HigherSubset n → (k : Finset.univ.erase j₀) → R) :
    Fin m → MultivariateShare R n :=
  fun p =>
    { masks := fun k => a k p
      crossTerms := fun S =>
        ProbComp.completeSharesErase j₀ (∏ k ∈ S.1, ∑ q : Fin m, a k q) (cE S) p }

/-- Every `completeMultivariateTuple` satisfies `IsValidMultivariateTuple`. -/
theorem isValidMultivariateTuple_completeMultivariateTuple {R : Type} [CommRing R] {m n : ℕ}
    (j₀ : Fin m) (a : Fin n → Fin m → R)
    (cE : HigherSubset n → (k : Finset.univ.erase j₀) → R) :
    IsValidMultivariateTuple (completeMultivariateTuple j₀ a cE) := by
  intro S
  exact ProbComp.sum_completeSharesErase j₀ (∏ k ∈ S.1, ∑ q : Fin m, a k q) (cE S)

/-- Support characterization for `multivariateBeaverFunctionality`: an `m`-tuple of
`MultivariateShare (ZMod Q) n` lies in the support iff it satisfies `IsValidMultivariateTuple`. -/
theorem mem_support_multivariateBeaverFunctionality_iff {Q m n : ℕ} [NeZero Q] [NeZero m]
    (u : Fin m → Unit) (t : Fin m → MultivariateShare (ZMod Q) n) :
    t ∈ (ProbComp.eval (multivariateBeaverFunctionality Q m n u)).support ↔
      IsValidMultivariateTuple t := by
  simp only [multivariateBeaverFunctionality, bind_pure_comp, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_uniform, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]
  constructor
  · rintro ⟨a, _, init, _, rfl⟩ S
    exact ProbComp.sum_completeShares m (∏ k ∈ S.1, ∑ q : Fin m, a k q) (init S)
  · intro ht
    refine ⟨fun k p => (t p).masks k, PMF.mem_support_uniformOfFintype _,
      fun S => ProbComp.initOfShares m (fun p => (t p).crossTerms S),
      PMF.mem_support_uniformOfFintype _, ?_⟩
    funext p
    ext k
    · rfl
    · exact congrFun (ProbComp.completeShares_initOfShares m (ht k)) p

/-- Reparametrizing a single additive sharing from `completeShares` (omitting `⊤`) to
`completeSharesErase j₀` (omitting any chosen party `j₀`). -/
private def initToEraseEquiv {m : ℕ} [NeZero m] {G : Type} [AddCommGroup G]
    (j₀ : Fin m) (target : G) :
    (Fin (m - 1) → G) ≃ ((k : Finset.univ.erase j₀) → G) where
  toFun init := (Finset.univ.erase j₀).restrict (ProbComp.completeShares m target init)
  invFun sub := ProbComp.initOfShares m (ProbComp.completeSharesErase j₀ target sub)
  left_inv init := by
    dsimp only
    rw [ProbComp.completeSharesErase_restrict_erase j₀ (ProbComp.sum_completeShares m target init)]
    exact ProbComp.initOfShares_completeShares m target init
  right_inv sub := by
    dsimp only
    rw [ProbComp.completeShares_initOfShares m (ProbComp.sum_completeSharesErase j₀ target sub)]
    exact ProbComp.restrict_erase_completeSharesErase j₀ target sub

private theorem completeSharesErase_initToEraseEquiv {m : ℕ} [NeZero m] {G : Type} [AddCommGroup G]
    (j₀ : Fin m) (target : G) (init : Fin (m - 1) → G) :
    ProbComp.completeSharesErase j₀ target (initToEraseEquiv j₀ target init) =
      ProbComp.completeShares m target init :=
  ProbComp.completeSharesErase_restrict_erase j₀ (ProbComp.sum_completeShares m target init)

/-- For any chosen party `j₀ : Fin m`, `multivariateBeaverFunctionality` is the image of the
uniform distribution over `(a, cE)` under `completeMultivariateTuple j₀`. -/
theorem eval_multivariateBeaverFunctionality_eq_map_erase {Q m n : ℕ} [NeZero Q]
    (j₀ : Fin m) (u : Fin m → Unit) :
    ProbComp.eval (multivariateBeaverFunctionality Q m n u) =
      (PMF.uniformOfFintype
        ((Fin n → Fin m → ZMod Q) ×
          (HigherSubset n → (k : Finset.univ.erase j₀) → ZMod Q))).map
        fun q => completeMultivariateTuple j₀ q.1 q.2 := by
  have : NeZero m := ⟨Nat.ne_of_gt j₀.pos⟩
  simp only [multivariateBeaverFunctionality, bind_pure_comp, ProbComp.eval_bind,
    ProbComp.eval_map, ProbComp.eval_uniform]
  have hinner : ∀ a : Fin n → Fin m → ZMod Q,
      (PMF.uniformOfFintype (HigherSubset n → Fin (m - 1) → ZMod Q)).map
        (fun init p =>
          ({ masks := fun k => a k p
             crossTerms := fun S =>
               ProbComp.completeShares m (∏ k ∈ S.1, ∑ q : Fin m, a k q) (init S) p } :
            MultivariateShare (ZMod Q) n)) =
      (PMF.uniformOfFintype (HigherSubset n → (k : Finset.univ.erase j₀) → ZMod Q)).map
        (fun cE => completeMultivariateTuple j₀ a cE) := by
    intro a
    let e : (HigherSubset n → Fin (m - 1) → ZMod Q) ≃
        (HigherSubset n → (k : Finset.univ.erase j₀) → ZMod Q) :=
      Equiv.piCongrRight fun S => initToEraseEquiv j₀ (∏ k ∈ S.1, ∑ q : Fin m, a k q)
    rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
    congr 1
    funext init
    funext p
    ext k
    · rfl
    · exact (congrFun (completeSharesErase_initToEraseEquiv j₀ _ (init k)) p).symm
  simp_rw [hinner]
  exact PMF.uniformOfFintype_bind_map (fun a cE => completeMultivariateTuple j₀ a cE)

/-- For every proper coalition `I ≠ Finset.univ`, the marginal distribution of `I`'s auxiliary
shares from `multivariateBeaverFunctionality` is uniform on
`(i : I) → MultivariateShare (ZMod Q) n`. -/
theorem eval_restrict_multivariateBeaverFunctionality {Q m n : ℕ} [NeZero Q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (u : Fin m → Unit) :
    (ProbComp.eval (multivariateBeaverFunctionality Q m n u)).map I.restrict =
      PMF.uniformOfFintype ((i : I) → MultivariateShare (ZMod Q) n) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, j₀ ∉ I :=
    not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hI)
  rw [eval_multivariateBeaverFunctionality_eq_map_erase j₀ u, PMF.map_comp]
  let E : Finset (Fin m) := Finset.univ.erase j₀
  have hIE : ∀ i : I, i.1 ∈ E := fun i =>
    Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ i.2), Finset.mem_univ _⟩
  let emb : I ↪ E := ⟨fun i => ⟨i.1, hIE i⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  let eMask : (Fin n → Fin m → ZMod Q) ≃ (Fin m → Fin n → ZMod Q) := Equiv.piComm _
  let eCross : (HigherSubset n → E → ZMod Q) ≃ (E → HigherSubset n → ZMod Q) := Equiv.piComm _
  let eShare : ((i : I) → Fin n → ZMod Q) × ((i : I) → HigherSubset n → ZMod Q) ≃
      ((i : I) → MultivariateShare (ZMod Q) n) :=
    { toFun := fun ⟨mI, cI⟩ i => ⟨mI i, cI i⟩
      invFun := fun t => (fun i => (t i).masks, fun i => (t i).crossTerms)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun t => by ext i k <;> rfl }
  have hcomp : (I.restrict ∘ fun q : (Fin n → Fin m → ZMod Q) × (HigherSubset n → E → ZMod Q) =>
      completeMultivariateTuple j₀ q.1 q.2) =
      fun q => eShare (I.restrict (eMask q.1), fun i => eCross q.2 (emb i)) := by
    funext ⟨a, cE⟩
    ext ⟨i, hi⟩ k
    · rfl
    · have hne : i ≠ j₀ := fun h => hj₀ (h ▸ hi)
      simp only [Function.comp_apply, Finset.restrict, completeMultivariateTuple,
        ProbComp.completeSharesErase, hne, ↓reduceDIte]
      rfl
  rw [hcomp]
  rw [← PMF.uniformOfFintype_bind_map
    (f := fun (a : Fin n → Fin m → ZMod Q) (cE : HigherSubset n → E → ZMod Q) =>
      eShare (I.restrict (eMask a), fun i => eCross cE (emb i)))]
  have hstep1 : ∀ a : Fin n → Fin m → ZMod Q,
      (PMF.uniformOfFintype (HigherSubset n → E → ZMod Q)).map
        (fun cE => eShare (I.restrict (eMask a), fun i => eCross cE (emb i))) =
      (PMF.uniformOfFintype ((i : I) → HigherSubset n → ZMod Q)).map
        (fun cI => eShare (I.restrict (eMask a), cI)) := by
    intro a
    calc (PMF.uniformOfFintype (HigherSubset n → E → ZMod Q)).map
          (fun cE => eShare (I.restrict (eMask a), fun i => eCross cE (emb i)))
        = (((PMF.uniformOfFintype (HigherSubset n → E → ZMod Q)).map eCross).map
            (fun f i => f (emb i))).map (fun cI => eShare (I.restrict (eMask a), cI)) := by
          simp only [PMF.map_comp]
          rfl
      _ = (PMF.uniformOfFintype ((i : I) → HigherSubset n → ZMod Q)).map
            (fun cI => eShare (I.restrict (eMask a), cI)) := by
          rw [PMF.uniformOfFintype_map_equiv eCross,
            PMF.uniformOfFintype_pi_map_comp_embedding emb]
  simp_rw [hstep1]
  calc (PMF.uniformOfFintype (Fin n → Fin m → ZMod Q)).bind
        (fun a => (PMF.uniformOfFintype ((i : I) → HigherSubset n → ZMod Q)).map
          fun cI => eShare (I.restrict (eMask a), cI))
      = (((PMF.uniformOfFintype (Fin n → Fin m → ZMod Q)).map eMask).map I.restrict).bind
          (fun mI => (PMF.uniformOfFintype ((i : I) → HigherSubset n → ZMod Q)).map
            fun cI => eShare (mI, cI)) := by
        simp only [PMF.bind_map]
        rfl
    _ = (PMF.uniformOfFintype ((i : I) → Fin n → ZMod Q)).bind
          (fun mI => (PMF.uniformOfFintype ((i : I) → HigherSubset n → ZMod Q)).map
            fun cI => eShare (mI, cI)) := by
        rw [PMF.uniformOfFintype_map_equiv eMask, PMF.uniformOfFintype_pi_map_restrict I]
    _ = PMF.uniformOfFintype ((i : I) → MultivariateShare (ZMod Q) n) := by
        rw [PMF.uniformOfFintype_bind_map]
        exact PMF.uniformOfFintype_map_equiv eShare

/-! ### Synchronous `m`-party multivariate multiplication protocol (Algorithm 2) -/

/-- Schedule for `multivariateMulProtocol Q m n`: one joint `multivariateBeaverSpec Q m n`
preprocessing call followed by a single synchronous all-to-all broadcast of masked differences
`Fin n → ZMod Q` (Algorithm 2, `main.tex:318-336`). -/
@[expose, reducible] def multivariateMulSchedule (Q m n : ℕ) :
    Schedule m (multivariateBeaverSpec Q m n) :=
  .oracle () (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := multivariateBeaverSpec Q m n) (Fin n → ZMod Q)

/-- Synchronous `m`-party `n`-ary multivariate Beaver multiplication protocol over `ZMod Q`
(Algorithm 2, `main.tex:318-336`):
1. All `m` parties receive auxiliary tuple shares `t_p : MultivariateShare (ZMod Q) n` from TTP.
2. Each party `p` broadcasts its masked differences `localMaskedDiff x_p t_p = x_p - a_p` in one
   synchronous broadcast round.
3. Each party `p` reconstructs `δ = ∑ q, msgs q` and outputs `multivariateMulShare p δ t_p`. -/
@[expose] def multivariateMulProtocol (Q m n : ℕ) :
    Protocol m (multivariateBeaverSpec Q m n) (multivariateMulSchedule Q m n)
      (fun _ => Fin n → ZMod Q) (fun _ => Unit) (fun _ => ZMod Q) where
  sampleCoins _ := pure ()
  steps :=
    Steps.oracle (m := m) (spec := multivariateBeaverSpec Q m n)
      (State := fun _ => (Fin n → ZMod Q) × Unit)
      (Out := fun _ => ZMod Q)
      (op := ()) (parties := Function.Embedding.refl (Fin m))
      (sc := allToAllSchedule m (spec := multivariateBeaverSpec Q m n) (Fin n → ZMod Q))
      (fun _ _ => ())
      (broadcastSteps m (spec := multivariateBeaverSpec Q m n)
        (Msg := Fin n → ZMod Q)
        (State := fun i => ((Fin n → ZMod Q) × Unit) ×
          (Round.oracle (spec := multivariateBeaverSpec Q m n) ()
            (Function.Embedding.refl (Fin m))).Received i)
        (Out := fun _ => ZMod Q)
        (fun i ((x_i, _), recv) => localMaskedDiff x_i (recv i rfl))
        (fun i (_, recv) msgs => multivariateMulShare i (∑ j : Fin m, msgs j) (recv i rfl)))

/-- Construct party `p`'s complete `PartyView` in `multivariateMulProtocol` from its input shares
`x_p`, its auxiliary tuple share `t_p`, and all broadcast masked differences `msgs`. -/
@[expose] def multivariateViewOf {Q m n : ℕ} (p : Fin m) (x_p : Fin n → ZMod Q)
    (t_p : MultivariateShare (ZMod Q) n) (msgs : Fin m → Fin n → ZMod Q) :
    PartyView (fun _ => Fin n → ZMod Q) (fun _ => Unit) (multivariateMulSchedule Q m n) p where
  input := x_p
  coins := ()
  received := ((fun _ _ => t_p),
    receivedScheduleOfInbox (spec := multivariateBeaverSpec Q m n) p msgs (allPairs m))

/-- Closed-form evaluation of `multivariateMulProtocol Q m n` in `multivariateBeaverWorld Q m n`. -/
theorem evalWith_multivariateMulProtocol {Q m n : ℕ} [NeZero Q]
    (x : Fin m → Fin n → ZMod Q) :
    (multivariateMulProtocol Q m n).evalWith (multivariateBeaverWorld Q m n) x =
      (ProbComp.eval (multivariateBeaverFunctionality Q m n (fun _ => ()))).map fun t =>
        let msgs : Fin m → Fin n → ZMod Q := fun j => localMaskedDiff (x j) (t j)
        let δ : Fin n → ZMod Q := ∑ j : Fin m, msgs j
        (fun i => multivariateViewOf i (x i) (t i) msgs,
         fun i => multivariateMulShare i δ (t i)) := by
  rw [Protocol.evalWith_eq]
  change (ProbComp.eval (OracleComp.pi (fun _ : Fin m => (pure () : ProbComp Unit)))).bind _ = _
  rw [ProbComp.eval_pi_pure, PMF.pure_bind]
  simp only [multivariateMulProtocol, multivariateBeaverWorld, Steps.evalWith_oracle,
    evalWith_broadcastSteps, PMF.map_bind, PMF.pure_map]
  rw [PMF.map]
  refine congrArg
    (PMF.bind (ProbComp.eval (multivariateBeaverFunctionality Q m n (fun _ => ()))))
    (funext fun t => congrArg PMF.pure ?_)
  have hdeliv : ∀ i : Fin m,
      Round.deliverOracle (spec := multivariateBeaverSpec Q m n) (op := ())
        (Function.Embedding.refl (Fin m)) t i = fun _ _ => t i :=
    fun i => Round.received_oracle_ext fun _ hs => congrArg t hs
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · dsimp only
    refine PartyView.ext rfl rfl (Prod.ext (hdeliv i) rfl)
  · simp only [Protocol.outputOfView, Steps.outputAt, outputAt_broadcastSteps]
    rfl

/-- Output correctness of Algorithm 2 (`\label{alg:multivariate_multiplication}`,
`main.tex:318-336`, Section 5 `main.tex:427`): on every execution in the support of
`multivariateBeaverWorld Q m n`, the parties' output shares sum to
`∏ k : Fin n, (∑ p : Fin m, x p k)`. -/
theorem sum_output_multivariateMulProtocol {Q m n : ℕ} [NeZero Q] [NeZero m]
    (x : Fin m → Fin n → ZMod Q)
    {res : ((i : Fin m) → PartyView (fun _ => Fin n → ZMod Q) (fun _ => Unit)
        (multivariateMulSchedule Q m n) i) × ((i : Fin m) → ZMod Q)}
    (hres : res ∈ ((multivariateMulProtocol Q m n).evalWith
        (multivariateBeaverWorld Q m n) x).support) :
    (∑ i : Fin m, res.2 i) = ∏ k : Fin n, (∑ i : Fin m, x i k) := by
  rw [evalWith_multivariateMulProtocol, PMF.mem_support_map_iff] at hres
  obtain ⟨t, ht, rfl⟩ := hres
  exact sum_multivariateMulShare_eq_prod x t
    ((mem_support_multivariateBeaverFunctionality_iff (fun _ => ()) t).mp ht)

/-! ### Section 4.1 complexity counts & Section 5 Equation (3) global system -/

/-- Online communication rounds of naive sequential binary Beaver multiplication of `n` inputs
(Section 4.1, `main.tex:290, 338`): `n - 1` rounds. -/
@[expose] def naiveMulRounds (n : ℕ) : ℕ := n - 1

/-- Number of Beaver-triple ring elements transmitted in naive sequential `n`-ary multiplication
(Section 4.1, `main.tex:338`): `3 * (n - 1)`. -/
@[expose] def naiveBeaverElementCount (n : ℕ) : ℕ := 3 * (n - 1)

/-- Number of preshared auxiliary ring elements in `{𝒜_1, ..., 𝒜_n}` for `n`-ary multivariate
multiplication (Section 4.1, `main.tex:338`): `2^n - 1`. -/
@[expose] def multivariateAuxElementCount (n : ℕ) : ℕ := 2 ^ n - 1

/-- Latency-vs-throughput trade-off (Section 4.1, `main.tex:338`): `multivariateAuxElementCount n`
matches `Fintype.card (NonemptySubset n) = 2^n - 1`, and strictly exceeds the naive linear count
`3 * (n - 1)` for all `n ≥ 4`. -/
theorem multivariateAuxElementCount_gt_naive {n : ℕ} (hn : 4 ≤ n) :
    naiveBeaverElementCount n < multivariateAuxElementCount n := by
  unfold naiveBeaverElementCount multivariateAuxElementCount
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 3
    · subst hk
      decide
    · have hk4 : 4 ≤ k := by omega
      have hih := ih hk4
      rw [pow_succ]
      omega

/-- Global system of equations for multivariate multiplication (Section 5, Equation (3),
`main.tex:455-464`): all input-share reconstruction equations, all `2^n - 1` auxiliary monomial
reconstruction equations, and all masked-difference equations `[x_i]_p - [a_i]_p = [δ_i]_p`. -/
@[expose] def SatisfiesGlobalSystem {R : Type} [CommRing R] {m n : ℕ}
    (secrets : Fin n → R) (x : Fin m → Fin n → R)
    (t : Fin m → MultivariateShare R n) (δShare : Fin m → Fin n → R) : Prop :=
  (∀ k : Fin n, (∑ p : Fin m, x p k) = secrets k) ∧
    (∀ S : NonemptySubset n,
      (∑ p : Fin m, (t p).shareOfSubset S.1 S.2) =
        ∏ k ∈ S.1, (∑ p : Fin m, (t p).masks k)) ∧
    (∀ (p : Fin m) (k : Fin n), x p k - (t p).masks k = δShare p k)

/-- Every supported tuple of input shares and TTP auxiliary shares satisfies all equations of
Equation (3) (`main.tex:455-464`). -/
theorem satisfiesGlobalSystem_of_valid {R : Type} [CommRing R] {m n : ℕ}
    (secrets : Fin n → R) (x : Fin m → Fin n → R) (t : Fin m → MultivariateShare R n)
    (hx : ∀ k : Fin n, (∑ p : Fin m, x p k) = secrets k)
    (ht : IsValidMultivariateTuple t) :
    SatisfiesGlobalSystem secrets x t (fun p => localMaskedDiff (x p) (t p)) :=
  ⟨hx, fun S => sum_shareOfSubset_of_valid ht S.1 S.2, fun _ _ => rfl⟩

/-- Aggregate equation count of Equation (3) (`n` input-sum equations + `2^n - 1` auxiliary-sum
equations + `n` masked-difference equations = `2^n + 2n - 1`, `main.tex:465`). -/
@[expose] def globalSystemAggregateEqCount (n : ℕ) : ℕ :=
  n + Fintype.card (NonemptySubset n) + n

/-- Exact aggregate equation count `2^n + 2n - 1` (Section 5, `main.tex:465`). -/
theorem globalSystemAggregateEqCount_eq (n : ℕ) :
    globalSystemAggregateEqCount n = 2 ^ n + 2 * n - 1 := by
  unfold globalSystemAggregateEqCount
  rw [card_nonemptySubset]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  omega

/-- Number of unknown variables from a single party's view in Equation (3) (`main.tex:465`):
`2n` unknown plaintext values (`x_i`, `a_i`) plus `(n + (2^n - 1)) * (m - 1)` unknown shares
held by the other `m - 1` parties. -/
@[expose] def singlePartyUnknownCount (m n : ℕ) : ℕ :=
  2 * n + (n + Fintype.card (NonemptySubset n)) * (m - 1)

/-- Asymptotic `Θ(2^n ‖𝒫‖)` bounds on `singlePartyUnknownCount m n` for `m ≥ 2` parties and
`n ≥ 1` inputs (Section 5, `main.tex:465`):
`(1 / 2) * (2^n * m) ≤ singlePartyUnknownCount m n ≤ 3 * (2^n * m)`. -/
theorem singlePartyUnknownCount_theta_bounds {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    2 ^ n * m ≤ 2 * singlePartyUnknownCount m n ∧
      singlePartyUnknownCount m n ≤ 3 * (2 ^ n * m) := by
  unfold singlePartyUnknownCount
  rw [card_nonemptySubset]
  have hn_le : n ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega
  have h2n_ge : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  constructor
  · have h1 : 2 ^ n ≤ n + (2 ^ n - 1) := by omega
    have h2 : m ≤ 2 * (m - 1) := by omega
    calc 2 ^ n * m
        ≤ (n + (2 ^ n - 1)) * (2 * (m - 1)) := Nat.mul_le_mul h1 h2
      _ = 2 * ((n + (2 ^ n - 1)) * (m - 1)) := by ring
      _ ≤ 2 * (2 * n + (n + (2 ^ n - 1)) * (m - 1)) := by omega
  · have h1 : n + (2 ^ n - 1) ≤ 2 * 2 ^ n := by omega
    have h2 : (n + (2 ^ n - 1)) * (m - 1) ≤ (2 * 2 ^ n) * m :=
      Nat.mul_le_mul h1 (Nat.sub_le m 1)
    have h3 : 2 * n ≤ 2 ^ n * m := by
      calc 2 * n ≤ m * n := Nat.mul_le_mul_right n hm
        _ = n * m := mul_comm m n
        _ ≤ 2 ^ n * m := Nat.mul_le_mul_right m hn_le
    linarith

/-! ### Section 5 Theorem 1: Party and Coalition View Indistinguishability -/

/-- Additive secret-sharing input setup over `ZMod Q`: independently deals uniform additive shares
`[x_k]_p` summing to `x_k` for every input `k : Fin n` (Section 2.1, `main.tex:224-226`). -/
@[expose] noncomputable def inputShareSetup (Q m n : ℕ) [NeZero Q]
    (x : Fin n → ZMod Q) : PMF (Fin m → Fin n → ZMod Q) :=
  (PMF.uniformOfFintype (Fin n → Fin (m - 1) → ZMod Q)).map
    fun init p k => ProbComp.completeShares m (x k) (init k) p

/-- Every share tuple in the support of `inputShareSetup Q m n x` reconstructs to `x`. -/
theorem sum_of_mem_support_inputShareSetup {Q m n : ℕ} [NeZero Q] [NeZero m]
    {x : Fin n → ZMod Q} {X : Fin m → Fin n → ZMod Q}
    (hX : X ∈ (inputShareSetup Q m n x).support) (k : Fin n) :
    (∑ p : Fin m, X p k) = x k := by
  simp only [inputShareSetup, PMF.mem_support_map_iff] at hX
  obtain ⟨init, _, rfl⟩ := hX
  exact ProbComp.sum_completeShares m (x k) (init k)

/-- `inputShareSetup` coincides with independent coordinatewise calls to
`Cslib.ProbComp.sampleAdditiveShares m (x k)`. -/
theorem inputShareSetup_eq_eval_pi {Q m n : ℕ} [NeZero Q] (x : Fin n → ZMod Q) :
    inputShareSetup Q m n x =
      (ProbComp.eval (OracleComp.pi fun k : Fin n =>
        ProbComp.sampleAdditiveShares m (x k))).map (fun s p k => s k p) := by
  simp only [inputShareSetup, ProbComp.sampleAdditiveShares, ProbComp.eval_pi_map,
    ProbComp.eval_pi_uniform, PMF.map_comp]
  rfl

/-- Reparametrizing `inputShareSetup Q m n x` by erasing any chosen party `j₀ : Fin m`. -/
theorem inputShareSetup_eq_map_erase {Q m n : ℕ} [NeZero Q]
    (j₀ : Fin m) (x : Fin n → ZMod Q) :
    inputShareSetup Q m n x =
      (PMF.uniformOfFintype (Fin n → (k : Finset.univ.erase j₀) → ZMod Q)).map
        fun xE p k => ProbComp.completeSharesErase j₀ (x k) (xE k) p := by
  have : NeZero m := ⟨Nat.ne_of_gt j₀.pos⟩
  let e : (Fin n → Fin (m - 1) → ZMod Q) ≃ (Fin n → (k : Finset.univ.erase j₀) → ZMod Q) :=
    Equiv.piCongrRight fun k => initToEraseEquiv j₀ (x k)
  rw [inputShareSetup, ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext init p k
  exact (congrFun (completeSharesErase_initToEraseEquiv j₀ (x k) (init k)) p).symm

/-- Distribution of coalition `I`'s views during execution of Algorithm 2 on secret inputs
`x : Fin n → ZMod Q` dealt via `inputShareSetup Q m n x` (Section 5, `main.tex:431, 467-470`). -/
@[expose] noncomputable def multivariateMulCoalitionViewDist (Q m n : ℕ) [NeZero Q]
    (I : Finset (Fin m)) (x : Fin n → ZMod Q) :
    PMF ((i : I) → PartyView (fun _ => Fin n → ZMod Q) (fun _ => Unit)
      (multivariateMulSchedule Q m n) i) :=
  ((inputShareSetup Q m n x).bind
    ((multivariateMulProtocol Q m n).evalWith (multivariateBeaverWorld Q m n))).map
    (fun res => I.restrict res.1)

/-- Distribution of a single party `p`'s complete view during execution of Algorithm 2 on secret
inputs `x : Fin n → ZMod Q` (Section 5, Theorem 1, `main.tex:467-470`). -/
@[expose] noncomputable def multivariateMulPartyViewDist (Q m n : ℕ) [NeZero Q]
    (p : Fin m) (x : Fin n → ZMod Q) :
    PMF (PartyView (fun _ => Fin n → ZMod Q) (fun _ => Unit)
      (multivariateMulSchedule Q m n) p) :=
  ((inputShareSetup Q m n x).bind
    ((multivariateMulProtocol Q m n).evalWith (multivariateBeaverWorld Q m n))).map
    (fun res => res.1 p)

/-- Explicit input-independent view distribution for a proper coalition `I ≠ Finset.univ` (with
honest party `j₀ ∉ I` and `E = Finset.univ.erase j₀`). -/
private noncomputable def coalitionViewIndependentDist (Q m n : ℕ) [NeZero Q]
    (I : Finset (Fin m)) (j₀ : Fin m) (hj₀ : j₀ ∉ I) :
    PMF ((i : I) → PartyView (fun _ => Fin n → ZMod Q) (fun _ => Unit)
      (multivariateMulSchedule Q m n) i) :=
  let E : Finset (Fin m) := Finset.univ.erase j₀
  (PMF.uniformOfFintype (Fin n → (k : E) → ZMod Q)).bind fun xE =>
    (PMF.uniformOfFintype
      ((Fin n → Fin m → ZMod Q) × (HigherSubset n → (k : E) → ZMod Q))).map fun q =>
        let a := q.1
        let cE := q.2
        let msgs : Fin m → Fin n → ZMod Q := fun j k =>
          if hj : j ∈ I then
            xE k ⟨j, Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ hj), Finset.mem_univ _⟩⟩ - a k j
          else
            a k j
        fun i : I =>
          have hiE : i.1 ∈ E := Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ i.2), Finset.mem_univ _⟩
          multivariateViewOf i.1 (fun k => xE k ⟨i.1, hiE⟩)
            { masks := fun k => a k i.1
              crossTerms := fun S => cE S ⟨i.1, hiE⟩ }
            msgs

/-- For any proper coalition `I ≠ Finset.univ` (with `j₀ ∉ I`), `multivariateMulCoalitionViewDist`
equals the input-independent distribution `coalitionViewIndependentDist`. -/
private theorem multivariateMulCoalitionViewDist_eq_independent (Q m n : ℕ) [NeZero Q]
    (I : Finset (Fin m)) (j₀ : Fin m) (hj₀ : j₀ ∉ I) (x : Fin n → ZMod Q) :
    multivariateMulCoalitionViewDist Q m n I x =
      coalitionViewIndependentDist Q m n I j₀ hj₀ := by
  let E : Finset (Fin m) := Finset.univ.erase j₀
  have hIE : ∀ i : I, i.1 ∈ E := fun i =>
    Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ i.2), Finset.mem_univ _⟩
  simp only [multivariateMulCoalitionViewDist, inputShareSetup_eq_map_erase j₀ x,
    evalWith_multivariateMulProtocol, eval_multivariateBeaverFunctionality_eq_map_erase j₀,
    pmf_norm]
  unfold coalitionViewIndependentDist
  refine congrArg (PMF.bind _) (funext fun xE => ?_)
  let X : Fin m → Fin n → ZMod Q := fun p k => ProbComp.completeSharesErase j₀ (x k) (xE k) p
  let invA : (Fin n → Fin m → ZMod Q) → (Fin n → Fin m → ZMod Q) :=
    fun a k j => if j ∈ I then a k j else X j k - a k j
  have hinvA : Function.Involutive invA := by
    intro a
    funext k j
    dsimp only [invA]
    split_ifs <;> simp
  let e : ((Fin n → Fin m → ZMod Q) × (HigherSubset n → (k : E) → ZMod Q)) ≃
      ((Fin n → Fin m → ZMod Q) × (HigherSubset n → (k : E) → ZMod Q)) :=
    Equiv.prodCongr hinvA.toPerm (Equiv.refl _)
  conv_lhs => rw [← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  congr 1
  funext ⟨a, cE⟩
  funext i
  have hne : i.1 ≠ j₀ := fun h => hj₀ (h ▸ i.2)
  have hXi : X i.1 = fun k => xE k ⟨i.1, hIE i⟩ := by
    funext k
    simp [X, ProbComp.completeSharesErase, hne]
  have hShare : completeMultivariateTuple j₀ (invA a) cE i.1 =
      { masks := fun k => a k i.1, crossTerms := fun S => cE S ⟨i.1, hIE i⟩ } := by
    ext k
    · simp [completeMultivariateTuple, invA, i.2]
    · simp [completeMultivariateTuple, ProbComp.completeSharesErase, hne]
  have hMsgs : (fun j => localMaskedDiff (X j) (completeMultivariateTuple j₀ (invA a) cE j)) =
      fun j k =>
        if hj : j ∈ I then
          xE k ⟨j, Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ hj), Finset.mem_univ _⟩⟩ - a k j
        else
          a k j := by
    funext j k
    change X j k - (completeMultivariateTuple j₀ (invA a) cE j).masks k = _
    by_cases hj : j ∈ I
    · have hjne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
      simp [completeMultivariateTuple, invA, hj, X, ProbComp.completeSharesErase, hjne]
    · simp [completeMultivariateTuple, invA, hj]
  change multivariateViewOf i.1 (X i.1) (completeMultivariateTuple j₀ (invA a) cE i.1)
      (fun j => localMaskedDiff (X j) (completeMultivariateTuple j₀ (invA a) cE j)) = _
  rw [hXi, hShare, hMsgs]

/-- Collusion-resilient view indistinguishability (Section 5, `main.tex:431, 468-470`): for any
proper coalition `I ≠ Finset.univ` (any subset of colluding parties excluding at least one honest
party, and without the TTP), the distribution of coalition `I`'s views is identical for any two
input vectors `x'` and `x''`. -/
theorem multivariateMul_coalition_view_indistinguishable {Q m n : ℕ} [NeZero Q]
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (x' x'' : Fin n → ZMod Q) :
    multivariateMulCoalitionViewDist Q m n I x' =
      multivariateMulCoalitionViewDist Q m n I x'' := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, j₀ ∉ I :=
    not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hI)
  rw [multivariateMulCoalitionViewDist_eq_independent Q m n I j₀ hj₀ x',
    multivariateMulCoalitionViewDist_eq_independent Q m n I j₀ hj₀ x'']

/-- **Theorem 1** (`main.tex:468-470`): for `m ≥ 2` parties and any two input vectors `x', x''`,
the distribution of each party `p`'s complete view during Algorithm 2 is identical when `x = x'`
or `x = x''`. -/
theorem multivariateMul_party_view_indistinguishable {Q m n : ℕ} [NeZero Q]
    (hm : 2 ≤ m) (p : Fin m) (x' x'' : Fin n → ZMod Q) :
    multivariateMulPartyViewDist Q m n p x' =
      multivariateMulPartyViewDist Q m n p x'' := by
  have hne : ({p} : Finset (Fin m)) ≠ Finset.univ := by
    intro h
    have hcard := congrArg Finset.card h
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  have hmap : ∀ x : Fin n → ZMod Q,
      multivariateMulPartyViewDist Q m n p x =
        (multivariateMulCoalitionViewDist Q m n {p} x).map
          fun v => v ⟨p, Finset.mem_singleton_self p⟩ := by
    intro x
    simp only [multivariateMulPartyViewDist, multivariateMulCoalitionViewDist, PMF.map_comp]
    rfl
  rw [hmap x', hmap x'', multivariateMul_coalition_view_indistinguishable {p} hne x' x'']

/-- **Theorem 1** for randomly distributed inputs (`main.tex:468-470`): for `m ≥ 2` parties and any
two input distributions `μ', μ'' : PMF (Fin n → ZMod Q)`, the resulting distribution of each party
`p`'s view is identical. -/
theorem multivariateMul_random_input_view_indistinguishable {Q m n : ℕ} [NeZero Q]
    (hm : 2 ≤ m) (p : Fin m) (μ' μ'' : PMF (Fin n → ZMod Q)) :
    μ'.bind (multivariateMulPartyViewDist Q m n p) =
      μ''.bind (multivariateMulPartyViewDist Q m n p) := by
  have hconst : multivariateMulPartyViewDist Q m n p =
      fun _ => multivariateMulPartyViewDist Q m n p 0 :=
    funext fun x => multivariateMul_party_view_indistinguishable hm p x 0
  rw [hconst, PMF.bind_const, PMF.bind_const]

/-! ### Full Goldreich proper-coalition semi-honest privacy (`n ≥ 2`) -/

/-- Ideal `m`-party `n`-ary shared multiplication functionality over a finite commutative ring `R`:
samples uniform additive shares summing to `∏ k : Fin n, (∑ p : Fin m, x p k)`. -/
@[expose] noncomputable def sharedMultivariateMulFunctionality (m n : ℕ)
    {R : Type} [CommRing R] [Fintype R] :
    Functionality m (fun _ => Fin n → R) (fun _ => R) :=
  fun x => ProbComp.sampleAdditiveShares m (∏ k : Fin n, ∑ p : Fin m, x p k)

/-- Index type of higher subsets `2 ≤ |S| < n` (excluding the top full subset `Finset.univ`). -/
abbrev ProperHigherSubset (n : ℕ) : Type :=
  { S : HigherSubset n // S.1 ≠ Finset.univ }

/-- Proper-coalition simulator for `multivariateMulProtocol Q m n` (`n ≥ 2`), generalizing
`Cslib.Crypto.Protocols.MPC.Beaver.beaverMulSim`: samples uniform corrupted degree-1 masks `aI`,
uniform corrupted intermediate cross-terms `cProperI`, and uniform honest masked openings
`msgsCompl`, then sets each corrupted party's top-degree share `S = Finset.univ` to match its
ideal output share `zI i`. -/
@[expose] noncomputable def multivariateMulSim (Q m n : ℕ) [NeZero Q]
    (I : Finset (Fin m)) :
    CoalitionSimulator (multivariateMulSchedule Q m n)
      (fun _ => Fin n → ZMod Q) (fun _ => Unit) (fun _ => ZMod Q) I :=
  fun xI zI => do
    let aI ← ProbComp.uniform (Fin n → (i : I) → ZMod Q)
    let cProperI ← ProbComp.uniform (ProperHigherSubset n → (i : I) → ZMod Q)
    let msgsCompl ← ProbComp.uniform ((j : (Iᶜ : Finset (Fin m))) → Fin n → ZMod Q)
    let msgs : Fin m → Fin n → ZMod Q := fun j =>
      if hj : j ∈ I then fun k => xI ⟨j, hj⟩ k - aI k ⟨j, hj⟩
      else msgsCompl ⟨j, Finset.mem_compl.mpr hj⟩
    let δ : Fin n → ZMod Q := ∑ j : Fin m, msgs j
    return fun i =>
      let baseShare : MultivariateShare (ZMod Q) n :=
        { masks := fun k => aI k i
          crossTerms := fun S =>
            if hne : S.1 ≠ Finset.univ then cProperI ⟨S, hne⟩ i else 0 }
      let topVal : ZMod Q := zI i - multivariateBaseTerm i.1 δ baseShare
      let fullShare : MultivariateShare (ZMod Q) n :=
        { masks := fun k => aI k i
          crossTerms := fun S =>
            if hne : S.1 ≠ Finset.univ then cProperI ⟨S, hne⟩ i else topVal }
      multivariateViewOf i.1 (xI i) fullShare msgs

/-- Split a `HigherSubset n`-indexed family into its proper-subset entries (`S ≠ univ`) and its
top entry (`S = univ`), for `n ≥ 2`. -/
private def splitHigherEquiv {n : ℕ} (hn : 2 ≤ n) (α : Type*) :
    (HigherSubset n → α) ≃ ((ProperHigherSubset n → α) × α) where
  toFun f := (fun S => f S.1, f ⟨Finset.univ, by simpa using hn⟩)
  invFun p S := if hne : S.1 ≠ Finset.univ then p.1 ⟨S, hne⟩ else p.2
  left_inv f := by
    funext ⟨S, hS⟩
    dsimp only
    split_ifs with hne
    · rfl
    · have heq : S = Finset.univ := not_ne_iff.mp hne
      subst heq
      rfl
  right_inv p := by
    refine Prod.ext (funext fun ⟨S, hne⟩ => ?_) ?_
    · simp [hne]
    · simp

/-- Full Goldreich proper-coalition perfect semi-honest privacy of `multivariateMulProtocol Q m n`
in `multivariateBeaverWorld Q m n` for `sharedMultivariateMulFunctionality m n` (`n ≥ 2`),
generalizing `Cslib.Crypto.Protocols.MPC.Beaver.perfectSemiHonestPrivateProper_beaverMul`. -/
theorem perfectSemiHonestPrivateProper_multivariateMul (Q m n : ℕ) [NeZero Q] (hn : 2 ≤ n) :
    PerfectSemiHonestPrivateProper (multivariateMulProtocol Q m n)
      (multivariateBeaverWorld Q m n) (sharedMultivariateMulFunctionality m n)
      (multivariateMulSim Q m n) := by
  classical
  intro I hI x
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin m, j₀ ∉ I :=
    not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hI)
  have : NeZero m := ⟨Nat.ne_of_gt j₀.pos⟩
  let E : Finset (Fin m) := Finset.univ.erase j₀
  have hIE : ∀ i : I, i.1 ∈ E := fun i =>
    Finset.mem_erase.mpr ⟨fun h => hj₀ (h ▸ i.2), Finset.mem_univ _⟩
  let target : ZMod Q := ∏ k : Fin n, ∑ p : Fin m, x p k
  let eTop := splitHigherEquiv hn ((k : E) → ZMod Q)
  let eMaskSplit : (Fin n → Fin m → ZMod Q) ≃
      (Fin n → (i : I) → ZMod Q) × ((j : (Iᶜ : Finset (Fin m))) → Fin n → ZMod Q) :=
    { toFun := fun a => (fun k i => a k i.1, fun j k => x j.1 k - a k j.1)
      invFun := fun p k j =>
        if hj : j ∈ I then p.1 k ⟨j, hj⟩
        else x j k - p.2 ⟨j, Finset.mem_compl.mpr hj⟩ k
      left_inv := fun a => by
        funext k j
        by_cases hj : j ∈ I <;> simp [hj]
      right_inv := fun ⟨aI, mC⟩ => by
        refine Prod.ext (funext fun k => funext fun i => ?_)
          (funext fun j => funext fun k => ?_)
        · simp [i.2]
        · have hj : j.1 ∉ I := Finset.mem_compl.mp j.2
          simp [hj] }
  let emb : I ↪ E := ⟨fun i => ⟨i.1, hIE i⟩, fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  let eCommE : (ProperHigherSubset n → (k : E) → ZMod Q) ≃
      ((k : E) → ProperHigherSubset n → ZMod Q) := Equiv.piComm _
  let eCommI : ((i : I) → ProperHigherSubset n → ZMod Q) ≃
      (ProperHigherSubset n → (i : I) → ZMod Q) := Equiv.piComm _
  -- Step 1: Rewrite realJoint using `eval_multivariateBeaverFunctionality_eq_map_erase j₀` and
  -- split `cE` into `(cProperE, cTopE)`, then shift `cTopE` into `zE`.
  have hreal : (multivariateMulProtocol Q m n).realJoint (multivariateBeaverWorld Q m n) I x =
      (PMF.uniformOfFintype (Fin n → Fin m → ZMod Q)).bind fun a =>
      (PMF.uniformOfFintype (ProperHigherSubset n → (k : E) → ZMod Q)).bind fun cProperE =>
      (PMF.uniformOfFintype ((k : E) → ZMod Q)).map fun zE =>
        let msgs : Fin m → Fin n → ZMod Q := fun j k => x j k - a k j
        let δ : Fin n → ZMod Q := ∑ j : Fin m, msgs j
        let z : Fin m → ZMod Q := ProbComp.completeSharesErase j₀ target zE
        let viewsI : (i : I) → PartyView (fun _ => Fin n → ZMod Q) (fun _ => Unit)
            (multivariateMulSchedule Q m n) i := fun i =>
          let baseShare : MultivariateShare (ZMod Q) n :=
            { masks := fun k => a k i.1
              crossTerms := fun S =>
                if hne : S.1 ≠ Finset.univ then cProperE ⟨S, hne⟩ ⟨i.1, hIE i⟩ else 0 }
          let topVal : ZMod Q := z i.1 - multivariateBaseTerm i.1 δ baseShare
          let fullShare : MultivariateShare (ZMod Q) n :=
            { masks := fun k => a k i.1
              crossTerms := fun S =>
                if hne : S.1 ≠ Finset.univ then cProperE ⟨S, hne⟩ ⟨i.1, hIE i⟩ else topVal }
          multivariateViewOf i.1 (x i.1) fullShare msgs
        (viewsI, z) := by
    simp only [Protocol.realJoint, evalWith_multivariateMulProtocol,
      eval_multivariateBeaverFunctionality_eq_map_erase j₀, pmf_norm]
    rw [← PMF.uniformOfFintype_bind_map
      (f := fun (a : Fin n → Fin m → ZMod Q) (cE : HigherSubset n → (k : E) → ZMod Q) =>
        Prod.map I.restrict id
          (fun i => multivariateViewOf i (x i) (completeMultivariateTuple j₀ a cE i)
              (fun j => localMaskedDiff (x j) (completeMultivariateTuple j₀ a cE j)),
           fun i => multivariateMulShare i
              (∑ j : Fin m, localMaskedDiff (x j) (completeMultivariateTuple j₀ a cE j))
              (completeMultivariateTuple j₀ a cE i)))]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    rw [← PMF.uniformOfFintype_map_equiv eTop.symm, PMF.map_comp,
      ← PMF.uniformOfFintype_prod, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun cProperE => ?_)
    let msgs : Fin m → Fin n → ZMod Q := fun j k => x j k - a k j
    let δ : Fin n → ZMod Q := ∑ j : Fin m, msgs j
    let baseAt (k : E) : ZMod Q :=
      multivariateBaseTerm k.1 δ
        { masks := fun r => a r k.1
          crossTerms := fun S => if hne : S.1 ≠ Finset.univ then cProperE ⟨S, hne⟩ k else 0 }
    let shiftE : ((k : E) → ZMod Q) ≃ ((k : E) → ZMod Q) :=
      Equiv.addLeft baseAt
    conv_lhs => rw [← PMF.uniformOfFintype_map_equiv shiftE.symm, PMF.map_comp]
    congr 1
    funext zE
    let cTopE : (k : E) → ZMod Q := shiftE.symm zE
    let t : Fin m → MultivariateShare (ZMod Q) n :=
      completeMultivariateTuple j₀ a (eTop.symm (cProperE, cTopE))
    have ht_valid : IsValidMultivariateTuple t :=
      isValidMultivariateTuple_completeMultivariateTuple j₀ a (eTop.symm (cProperE, cTopE))
    have hmsgs_eq : (fun j => localMaskedDiff (x j) (t j)) = msgs := rfl
    let zReal : Fin m → ZMod Q := fun p => multivariateMulShare p δ (t p)
    have hz_sum : (∑ p : Fin m, zReal p) = target := by
      simpa [zReal, hmsgs_eq, target] using sum_multivariateMulShare_eq_prod x t ht_valid
    have hzE_eq : E.restrict zReal = zE := by
      ext ⟨k, hk⟩
      have hkne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
      have hdecomp := multivariateMulShare_eq_baseTerm_add_top hn k δ (t k)
      have hbase_eq : multivariateBaseTerm k δ (t k) = baseAt ⟨k, hk⟩ := by
        refine multivariateBaseTerm_congr k δ rfl fun S hne => ?_
        simp [t, completeMultivariateTuple, ProbComp.completeSharesErase, hkne, eTop,
          splitHigherEquiv, hne]
      have htop_eq : (t k).crossTerms ⟨Finset.univ, by simpa using hn⟩ = cTopE ⟨k, hk⟩ := by
        simp [t, completeMultivariateTuple, ProbComp.completeSharesErase, hkne, eTop,
          splitHigherEquiv]
      change multivariateMulShare k δ (t k) = zE ⟨k, hk⟩
      rw [hdecomp, hbase_eq, htop_eq]
      change baseAt ⟨k, hk⟩ + (-baseAt + zE) ⟨k, hk⟩ = zE ⟨k, hk⟩
      simp only [Pi.add_apply, Pi.neg_apply]
      ring
    have hz_eq : zReal = ProbComp.completeSharesErase j₀ target zE := by
      rw [← hzE_eq]
      exact (ProbComp.completeSharesErase_restrict_erase j₀ hz_sum).symm
    refine Prod.ext (funext fun i => ?_) ?_
    · change multivariateViewOf i.1 (x i.1) (t i.1) msgs = _
      have hine : i.1 ≠ j₀ := fun h => hj₀ (h ▸ i.2)
      congr 1
      ext r
      · rfl
      · by_cases hne : r.1 ≠ Finset.univ
        · simp [t, completeMultivariateTuple, ProbComp.completeSharesErase, hine, eTop,
            splitHigherEquiv, hne]
        · have heq : r = ⟨Finset.univ, by simpa using hn⟩ :=
            Subtype.ext (not_ne_iff.mp hne)
          subst heq
          have hzi : ProbComp.completeSharesErase j₀ target zE i.1 = zE ⟨i.1, hIE i⟩ := by
            simp [ProbComp.completeSharesErase, hine]
          have htop : (t i.1).crossTerms ⟨Finset.univ, by simpa using hn⟩ =
              cTopE ⟨i.1, hIE i⟩ := by
            simp [t, completeMultivariateTuple, ProbComp.completeSharesErase, hine, eTop,
              splitHigherEquiv]
          change (t i.1).crossTerms ⟨Finset.univ, by simpa using hn⟩ =
            if h : (Finset.univ : Finset (Fin n)) ≠ Finset.univ then _ else _
          rw [htop, dite_eq_right (not_not.mpr rfl), hzi]
          change (-baseAt + zE) ⟨i.1, hIE i⟩ = zE ⟨i.1, hIE i⟩ - baseAt ⟨i.1, hIE i⟩
          simp only [Pi.add_apply, Pi.neg_apply]
          ring
    · exact hz_eq
  -- Step 2: Project `cProperE` from `E` to `I`, split `a` via `eMaskSplit`, and match `idealJoint`.
  rw [hreal]
  have hproj : ∀ a : Fin n → Fin m → ZMod Q,
      ((PMF.uniformOfFintype (ProperHigherSubset n → (k : E) → ZMod Q)).bind fun cProperE =>
        (PMF.uniformOfFintype ((k : E) → ZMod Q)).map fun zE =>
          let msgs : Fin m → Fin n → ZMod Q := fun j k => x j k - a k j
          let δ : Fin n → ZMod Q := ∑ j : Fin m, msgs j
          let z : Fin m → ZMod Q := ProbComp.completeSharesErase j₀ target zE
          (fun i : I =>
            let baseShare : MultivariateShare (ZMod Q) n :=
              { masks := fun k => a k i.1
                crossTerms := fun S =>
                  if hne : S.1 ≠ Finset.univ then cProperE ⟨S, hne⟩ ⟨i.1, hIE i⟩ else 0 }
            let topVal : ZMod Q := z i.1 - multivariateBaseTerm i.1 δ baseShare
            let fullShare : MultivariateShare (ZMod Q) n :=
              { masks := fun k => a k i.1
                crossTerms := fun S =>
                  if hne : S.1 ≠ Finset.univ then cProperE ⟨S, hne⟩ ⟨i.1, hIE i⟩ else topVal }
            multivariateViewOf i.1 (x i.1) fullShare msgs, z)) =
      ((PMF.uniformOfFintype (ProperHigherSubset n → (i : I) → ZMod Q)).bind fun cProperI =>
        (PMF.uniformOfFintype ((k : E) → ZMod Q)).map fun zE =>
          let msgs : Fin m → Fin n → ZMod Q := fun j k => x j k - a k j
          let δ : Fin n → ZMod Q := ∑ j : Fin m, msgs j
          let z : Fin m → ZMod Q := ProbComp.completeSharesErase j₀ target zE
          (fun i : I =>
            let baseShare : MultivariateShare (ZMod Q) n :=
              { masks := fun k => a k i.1
                crossTerms := fun S =>
                  if hne : S.1 ≠ Finset.univ then cProperI ⟨S, hne⟩ i else 0 }
            let topVal : ZMod Q := z i.1 - multivariateBaseTerm i.1 δ baseShare
            let fullShare : MultivariateShare (ZMod Q) n :=
              { masks := fun k => a k i.1
                crossTerms := fun S =>
                  if hne : S.1 ≠ Finset.univ then cProperI ⟨S, hne⟩ i else topVal }
            multivariateViewOf i.1 (x i.1) fullShare msgs, z)) := by
    intro a
    have hlaw : ((PMF.uniformOfFintype (ProperHigherSubset n → (k : E) → ZMod Q)).map
        fun cProperE S i => cProperE S ⟨i.1, hIE i⟩) =
        PMF.uniformOfFintype (ProperHigherSubset n → (i : I) → ZMod Q) := by
      have hfac : (fun (cProperE : ProperHigherSubset n → (k : E) → ZMod Q) S i =>
            cProperE S ⟨i.1, hIE i⟩) =
          eCommI ∘ (fun f i => f (emb i)) ∘ eCommE := rfl
      rw [hfac, ← PMF.map_comp, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv eCommE,
        PMF.uniformOfFintype_pi_map_comp_embedding emb, PMF.uniformOfFintype_map_equiv eCommI]
    rw [← hlaw, PMF.bind_map]
    rfl
  simp_rw [hproj]
  rw [← PMF.uniformOfFintype_bind_bind_equiv eMaskSplit.symm]
  simp only [eval_idealJoint, sharedMultivariateMulFunctionality,
    ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase j₀,
    multivariateMulSim, pmf_norm, ProbComp.eval_uniform]
  -- Align the four independent uniform draws `(zE, aI, cProperI, msgsCompl)` on both sides.
  simp only [PMF.map]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun aI => ?_)
  conv_rhs => rw [PMF.bind_comm]
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun cProperI => ?_)
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun msgsCompl => ?_)
  refine congrArg (PMF.bind _) (funext fun zE => ?_)
  have hmsgs_match : (fun j k => x j k - eMaskSplit.symm (aI, msgsCompl) k j) =
      fun j =>
        if hj : j ∈ I then fun k => x j k - aI k ⟨j, hj⟩
        else msgsCompl ⟨j, Finset.mem_compl.mpr hj⟩ := by
    funext j k
    by_cases hj : j ∈ I <;> simp [eMaskSplit, hj]
  have haI_match : ∀ (i : I) (k : Fin n), eMaskSplit.symm (aI, msgsCompl) k i.1 = aI k i := by
    intro i k
    simp [eMaskSplit, i.2]
  simp only [hmsgs_match, haI_match]
  rfl

/-! ### Non-degenerate intended-domain joint non-vacuity witness -/

/-- Non-degenerate intended-domain witness for Algorithm 2 and Theorem 1 (`Q = 7`, `m = 3` parties
matching the 3-party CrypTen setting in Section 6, `n = 3` ternary multiplication over `ZMod 7`):
verifies `IsValidMultivariateTuple`, exact reconstruction `(2 * 3 * 5 = 30 ≡ 2 mod 7)`,
Equation (3) satisfaction, and non-trivial view indistinguishability. -/
theorem multivariateMul_nonvacuity_witness :
    ∃ (x : Fin 3 → Fin 3 → ZMod 7) (t : Fin 3 → MultivariateShare (ZMod 7) 3),
      IsValidMultivariateTuple t ∧
      (∑ p : Fin 3, multivariateMulShare p (∑ q : Fin 3, localMaskedDiff (x q) (t q)) (t p)) =
        ∏ k : Fin 3, (∑ p : Fin 3, x p k) ∧
      (∏ k : Fin 3, (∑ p : Fin 3, x p k)) = 2 ∧
      SatisfiesGlobalSystem ![2, 3, 5] x t (fun p => localMaskedDiff (x p) (t p)) ∧
      multivariateMulPartyViewDist 7 3 3 0 ![2, 3, 5] =
        multivariateMulPartyViewDist 7 3 3 0 ![4, 1, 6] := by
  let x : Fin 3 → Fin 3 → ZMod 7 :=
    ![![1, 2, 1], ![1, 0, 2], ![0, 1, 2]]
  let a : Fin 3 → Fin 3 → ZMod 7 :=
    ![![1, 1, 2], ![2, 0, 1], ![0, 2, 1]]
  let cE : HigherSubset 3 → (k : Finset.univ.erase (0 : Fin 3)) → ZMod 7 :=
    fun _ _ => 1
  let t : Fin 3 → MultivariateShare (ZMod 7) 3 := completeMultivariateTuple (0 : Fin 3) a cE
  have ht : IsValidMultivariateTuple t :=
    isValidMultivariateTuple_completeMultivariateTuple (0 : Fin 3) a cE
  have hx : ∀ k : Fin 3, (∑ p : Fin 3, x p k) = (![2, 3, 5] : Fin 3 → ZMod 7) k := by
    intro k
    fin_cases k <;> decide
  have hprod : (∏ k : Fin 3, (∑ p : Fin 3, x p k)) = 2 := by
    simp only [hx]
    decide
  exact ⟨x, t, ht, sum_multivariateMulShare_eq_prod x t ht, hprod,
    satisfiesGlobalSystem_of_valid ![2, 3, 5] x t hx ht,
    multivariateMul_party_view_indistinguishable (by decide) 0 ![2, 3, 5] ![4, 1, 6]⟩

end Papers.arxiv_2407_18982

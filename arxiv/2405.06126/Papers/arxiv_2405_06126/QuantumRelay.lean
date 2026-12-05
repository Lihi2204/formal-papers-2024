module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Saidur Rahman, Stephen DiAdamo,
   Miralem Mehic, Charles Fleming, "Quantum Secure Anonymous Communication Networks",
   arXiv:2405.06126, https://arxiv.org/abs/2405.06126. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06126.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Multiset.Basic

/-!
# Passive Quantum Relay Anonymity vs. Trusted-Node Relay Impossibility (`arXiv:2405.06126`)

Formalizes the quantum-relay architecture and impossibility comparisons from Sections III--IV of
Rahman, DiAdamo, Mehic, and Fleming (`arXiv:2405.06126`):

- **Unique-frequency capacity bound** (`main.tex:165, 221`): a passive wavelength-multiplexed
  quantum relay assigning a unique frequency to each Tor node requires at least as many distinct
  frequency channels as supported Tor nodes.
- **Passive quantum relay anonymity under concurrent clients** (`main.tex:168, 210, 214`): because
  the passive relay processes no classical headers and learns only the destination frequencies of
  incoming quantum signals, its pooled observation across `k` concurrent Tor circuits is strictly
  invariant under every permutation `π : Equiv.Perm (Fin k)` of client-to-circuit assignments.
  Consequently, the relay's posterior distribution over assignments equals the prior, and under a
  uniform prior its marginal probability of identifying which circuit belongs to a given client
  remains `1 / k`.
- **Trusted quantum relay impossibility** (`main.tex:71, 214`): by contrast, a trusted QKD relay
  observing point-to-point key-distribution pairs `(client, node)` deterministically reconstructs
  the full ordered Tor circuit `[entry, middle, exit]` of every client even under concurrent
  multi-client traffic, breaking Tor Requirement 1.

## Main definitions

- `Papers.arxiv_2405_06126.FrequencyAssignment`: injective assignment of unique quantum
  frequencies to Tor nodes.
- `Papers.arxiv_2405_06126.passiveRelayObs`: pooled multiset of destination frequencies observed
  by the passive quantum relay across `k` concurrent circuits.
- `Papers.arxiv_2405_06126.trustedRelayPoolLog` and
  `Papers.arxiv_2405_06126.trustedRelayReconstruct`: link log and circuit reconstruction at a
  trusted QKD relay.

## Main results

- `Papers.arxiv_2405_06126.FrequencyAssignment.card_le`: node count is bounded by frequency count
  (`main.tex:221`).
- `Papers.arxiv_2405_06126.passiveRelayObs_perm_invariant`: permutation invariance of passive
  relay observations (`main.tex:168, 214`).
- `Papers.arxiv_2405_06126.passiveRelay_hides_client_assignment` and
  `passiveRelay_uniform_client_circuit_prob`: information-theoretic anonymity and exact `1 / k`
  posterior probability against the passive relay (`main.tex:168, 214`).
- `Papers.arxiv_2405_06126.trustedRelay_reconstructs_full_circuit`: a trusted quantum relay
  deterministically recovers every client's full Tor circuit (`main.tex:71, 214`).
-/

public section

namespace Papers.arxiv_2405_06126

open Cslib.Probability.PMF

/-- A unique frequency assignment mapping each Tor node identity to a distinct optical frequency
channel on the passive quantum relay (`main.tex:165, 221`). -/
@[ext]
structure FrequencyAssignment (Node Freq : Type*) where
  /-- Assigned transmission frequency of each Tor node. -/
  freq : Node → Freq
  /-- Distinct Tor nodes receive distinct frequencies. -/
  injective : Function.Injective freq

/-- **Frequency-channel capacity bound** (`main.tex:221`):
if every Tor node requires a unique frequency on a single passive quantum relay, the number of
supportable nodes cannot exceed the number of available frequency channels. -/
theorem FrequencyAssignment.card_le {Node Freq : Type*} [Fintype Node] [Fintype Freq]
    (fa : FrequencyAssignment Node Freq) :
    Fintype.card Node ≤ Fintype.card Freq :=
  Fintype.card_le_of_injective fa.freq fa.injective

/-- The multiset of three destination frequencies observed by the passive quantum relay when
establishing keys `K₁, K₂, K₃` for a single Tor circuit `c` (`main.tex:168, 174, 214`). -/
def circuitFreqMultiset {l : ℕ} {Freq : Type*} (fa : FrequencyAssignment (BitVec l) Freq)
    (c : TorCircuit l) : Multiset Freq :=
  {fa.freq c.entry, fa.freq c.middle, fa.freq c.exit}

/-- Pooled multiset of destination frequencies observed at the passive quantum relay across `k`
concurrent Tor circuits under client-to-circuit permutation `π` (`main.tex:168, 214`). -/
def passiveRelayObs {k l : ℕ} {Freq : Type*} (fa : FrequencyAssignment (BitVec l) Freq)
    (circuits : Fin k → TorCircuit l) (π : Equiv.Perm (Fin k)) : Multiset Freq :=
  ∑ i : Fin k, circuitFreqMultiset fa (circuits (π i))

/-- **Permutation invariance of the passive quantum relay** (`main.tex:168, 214`):
because quantum signals carry no classical client identifier, the multiset of destination
frequencies observed by the passive relay is identical under every permutation `π` of
client-to-circuit assignments. -/
theorem passiveRelayObs_perm_invariant {k l : ℕ} {Freq : Type*}
    (fa : FrequencyAssignment (BitVec l) Freq) (circuits : Fin k → TorCircuit l)
    (π : Equiv.Perm (Fin k)) :
    passiveRelayObs fa circuits π = passiveRelayObs fa circuits 1 := by
  unfold passiveRelayObs
  exact Equiv.sum_comp π (fun j ↦ circuitFreqMultiset fa (circuits j))

/-- Channel distribution modeling the passive quantum relay's observation as a function of the
secret client-to-circuit assignment `π`. -/
noncomputable def passiveRelayViewDist {k l : ℕ} {Freq : Type*}
    (fa : FrequencyAssignment (BitVec l) Freq) (circuits : Fin k → TorCircuit l)
    (π : Equiv.Perm (Fin k)) : PMF (Multiset Freq) :=
  PMF.pure (passiveRelayObs fa circuits π)

/-- **Passive quantum relay hides client-to-circuit linkage** (`main.tex:168, 214`):
the passive relay's view distribution is identical for all client-to-circuit permutations. -/
theorem passiveRelay_hides_client_assignment {k l : ℕ} {Freq : Type*}
    (fa : FrequencyAssignment (BitVec l) Freq) (circuits : Fin k → TorCircuit l) :
    HidesSecret (passiveRelayViewDist fa circuits) := (hidesSecret_iff _).mpr fun π₀ π₁ ↦ by
  unfold passiveRelayViewDist
  rw [passiveRelayObs_perm_invariant fa circuits π₀,
    passiveRelayObs_perm_invariant fa circuits π₁]

/-- **Posterior anonymity against the passive quantum relay** (`main.tex:168, 214`):
for any prior over client-to-circuit assignments `Equiv.Perm (Fin k)`, conditioning on the
passive relay's observed frequencies leaves the prior completely unchanged. -/
theorem passiveRelay_posterior_eq_prior {k l : ℕ} {Freq : Type*}
    (fa : FrequencyAssignment (BitVec l) Freq) (circuits : Fin k → TorCircuit l)
    (prior : PMF (Equiv.Perm (Fin k))) (obs : Multiset Freq)
    (hobs : obs ∈ (prior.bind (passiveRelayViewDist fa circuits)).support) :
    posteriorDist prior (passiveRelayViewDist fa circuits) obs hobs = prior :=
  (passiveRelay_hides_client_assignment fa circuits).posteriorDist_eq_prior prior obs hobs

/-- Evaluating a uniform random permutation of `Fin k` at a fixed client `i` gives the uniform
distribution over `Fin k`. -/
private theorem uniformPerm_eval_eq_uniform {k : ℕ} (i : Fin k) :
    have : Nonempty (Fin k) := ⟨i⟩
    (uniformOfFintype (Equiv.Perm (Fin k))).map (fun π ↦ π i) = uniformOfFintype (Fin k) := by
  have : Nonempty (Fin k) := ⟨i⟩
  let μ : PMF (Fin k) := (uniformOfFintype (Equiv.Perm (Fin k))).map (fun π ↦ π i)
  have hconst : ∀ j₁ j₂ : Fin k, μ j₁ = μ j₂ := by
    intro j₁ j₂
    let e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
      Equiv.mulLeft (Equiv.swap j₁ j₂)
    have hmap : μ = (uniformOfFintype (Equiv.Perm (Fin k))).map (fun π ↦ (e π) i) := by
      have h1 : (fun π : Equiv.Perm (Fin k) ↦ (e π) i) = (fun π ↦ π i) ∘ e := rfl
      rw [h1, ← PMF.map_comp, uniformOfFintype_map_equiv]
    have hcomp : (fun π : Equiv.Perm (Fin k) ↦ (e π) i) =
        (Equiv.swap j₁ j₂) ∘ (fun π ↦ π i) := by
      funext π
      simp [e, Equiv.Perm.mul_apply]
    have hswap : μ = μ.map (Equiv.swap j₁ j₂) := by
      calc μ = (uniformOfFintype (Equiv.Perm (Fin k))).map (fun π ↦ (e π) i) := hmap
        _ = (uniformOfFintype (Equiv.Perm (Fin k))).map
              ((Equiv.swap j₁ j₂) ∘ (fun π ↦ π i)) := by rw [hcomp]
        _ = μ.map (Equiv.swap j₁ j₂) := (PMF.map_comp _ _ _).symm
    conv_lhs => rw [hswap]
    rw [PMF.map_apply, tsum_eq_single j₂]
    · simp
    · intro x hx
      have hne : Equiv.swap j₁ j₂ x ≠ j₁ := by
        intro h
        apply hx
        have h' := congrArg (Equiv.swap j₁ j₂) h
        simpa using h'
      simp [hne.symm]
  ext j
  have hsum : ∑ x : Fin k, μ x = 1 := by
    have htsum := μ.tsum_coe
    rwa [tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)] at htsum
  have heq : ∑ _x : Fin k, μ j = (1 : ENNReal) := by
    simpa [hconst _ j] using hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at heq
  have hk0 : (k : ENNReal) ≠ 0 := by
    exact_mod_cast (Fin.pos_iff_nonempty.mpr ⟨i⟩).ne'
  have hkt : (k : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top k
  rw [uniformOfFintype_apply, Fintype.card_fin]
  have hmul : (k : ENNReal) * μ j = (k : ENNReal) * (k : ENNReal)⁻¹ := by
    rw [heq, ENNReal.mul_inv_cancel hk0 hkt]
  exact (ENNReal.mul_right_inj hk0 hkt).mp hmul

/-- **Exact `1 / k` posterior client-circuit identification probability** (`main.tex:168, 214`):
with `k` concurrent clients under a uniform prior over permutations, after observing the passive
quantum relay's frequencies, the posterior probability that client `i` owns circuit `j` is
identically `1 / k`. -/
theorem passiveRelay_uniform_client_circuit_prob {k l : ℕ} {Freq : Type*}
    (fa : FrequencyAssignment (BitVec l) Freq) (circuits : Fin k → TorCircuit l)
    (obs : Multiset Freq)
    (hobs : obs ∈
      ((uniformOfFintype (Equiv.Perm (Fin k))).bind (passiveRelayViewDist fa circuits)).support)
    (i j : Fin k) :
    ((posteriorDist (uniformOfFintype (Equiv.Perm (Fin k)))
      (passiveRelayViewDist fa circuits) obs hobs).map (fun π ↦ π i)) j = (k : ENNReal)⁻¹ := by
  have : Nonempty (Fin k) := ⟨i⟩
  rw [passiveRelay_posterior_eq_prior fa circuits _ obs hobs,
    uniformPerm_eval_eq_uniform i, uniformOfFintype_apply, Fintype.card_fin]

/-- Point-to-point key-distribution link log observed by a **trusted** quantum relay for a single
Tor circuit `c`: the relay learns `(client, entry)`, `(client, middle)`, and `(client, exit)`
(`main.tex:71, 214`). -/
def trustedRelayCircuitLog {l : ℕ} (c : TorCircuit l) : List (BitVec l × BitVec l) :=
  [(c.client, c.entry), (c.client, c.middle), (c.client, c.exit)]

/-- Pooled link log observed by a trusted quantum relay across `k` concurrent Tor circuits. -/
def trustedRelayPoolLog {k l : ℕ} (circuits : Fin k → TorCircuit l) :
    List (BitVec l × BitVec l) :=
  (List.finRange k).flatMap fun i ↦ trustedRelayCircuitLog (circuits i)

/-- Circuit reconstruction procedure at a trusted quantum relay: filter the link log to entries
originating from `cl` and read off the ordered sequence of Tor relay nodes. -/
def trustedRelayReconstruct {l : ℕ} (log : List (BitVec l × BitVec l)) (cl : BitVec l) :
    List (BitVec l) :=
  (log.filter fun p ↦ p.1 == cl).map Prod.snd

/-- **Trusted Quantum Relay Breaks Tor Requirement 1** (`main.tex:71, 145, 214`):
even when `k` clients with distinct identities establish Tor circuits concurrently, a trusted
quantum relay deterministically reconstructs the exact ordered Tor circuit `[entry, middle, exit]`
of every client from its point-to-point key-distribution log. -/
theorem trustedRelay_reconstructs_full_circuit {k l : ℕ} (circuits : Fin k → TorCircuit l)
    (hDistinctClients : Function.Injective (fun i ↦ (circuits i).client)) (i : Fin k) :
    trustedRelayReconstruct (trustedRelayPoolLog circuits) (circuits i).client =
      [(circuits i).entry, (circuits i).middle, (circuits i).exit] := by
  unfold trustedRelayReconstruct trustedRelayPoolLog
  rw [List.filter_flatMap, List.map_flatMap]
  have hentry : ∀ j : Fin k,
      ((trustedRelayCircuitLog (circuits j)).filter
        (fun p ↦ p.1 == (circuits i).client)).map Prod.snd =
      if j = i then [(circuits i).entry, (circuits i).middle, (circuits i).exit] else [] := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp [trustedRelayCircuitLog]
    · have hne : (circuits j).client ≠ (circuits i).client :=
        fun h ↦ hji (hDistinctClients h)
      have hbeq : ((circuits j).client == (circuits i).client) = false :=
        beq_false_of_ne hne
      simp [trustedRelayCircuitLog, hji, hbeq]
  simp_rw [hentry]
  have hgen : ∀ (L : List (Fin k)), L.Nodup → i ∈ L →
      (L.flatMap fun j ↦
        if j = i then [(circuits i).entry, (circuits i).middle, (circuits i).exit] else []) =
      [(circuits i).entry, (circuits i).middle, (circuits i).exit] := by
    intro L hnd hmem
    induction L with
    | nil => cases hmem
    | cons a t ih =>
      rw [List.nodup_cons] at hnd
      rw [List.flatMap_cons]
      by_cases hai : a = i
      · subst hai
        have htail : (t.flatMap fun j ↦
            if j = a then [(circuits a).entry, (circuits a).middle, (circuits a).exit] else []) =
            [] := by
          rw [List.flatMap_eq_nil_iff]
          intro j hj
          have hja : j ≠ a := fun h ↦ hnd.1 (h ▸ hj)
          simp [hja]
        simp [htail]
      · have hmem' : i ∈ t := by
          rcases List.mem_cons.mp hmem with rfl | h
          · exact absurd rfl hai
          · exact h
        simp [hai, ih hnd.2 hmem']
  exact hgen (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i)

end Papers.arxiv_2405_06126

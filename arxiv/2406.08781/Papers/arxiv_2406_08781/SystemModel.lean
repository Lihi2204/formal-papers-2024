module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elias Benamira, Fatiha Merazka, Güneş
   Karabulut Kurt, "Outage Probability in Network Coding Based Cooperative Wireless Networks
   over Nakagami-m Fading Channels", arXiv:2406.08781 (v1), https://arxiv.org/abs/2406.08781.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_08781/README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Notation

import Mathlib.Tactic.FinCases

/-!
# Network-Coded Cooperative Wireless System Model and Equivalent SNR

Formalization of the system model, network link topologies, binary phase-shift keying (BPSK)
modulation and coherent channel-state-information (CSI) estimation, XOR network coding and
amplify-and-forward (AF) relaying protocol, superposed destination signal, overall equivalent
instantaneous signal-to-noise ratio (SNR), and simulated outage probability from Elias Benamira,
Fatiha Merazka, and Güneş Karabulut Kurt, *Outage Probability in Network Coding Based Cooperative
Wireless Networks over Nakagami-$m$ Fading Channels* (`arXiv:2406.08781v1`).

## Main declarations

- **Two-pair and extended network topologies**: `TwoPairNode`, `TwoPairLink` (`src`, `dst`,
  `hasLink`, `participatesInD1`, `card_twoPairLink`, `no_direct_S1_D1`, `no_direct_S2_D2`,
  `exists_cross_S1_D2`, `exists_cross_S2_D1`), `ExtendedPairLink` (`card_extendedPairLink`,
  `twoPairToD1Equiv`, `card_extendedPairLink_two_two`), `ExtendedNetworkNode`, and
  `ExtendedNetworkLink` (`card_extendedNetworkLink`, `extendedPairLinkEmbedding`,
  `twoPairNetworkEquiv`, `extendedNetworkLink_no_direct_S1_D1`).
- **Modulation, channel model, CSI estimation, network coding, AF relaying, and decoding**:
  `bpskMod`, `bpskDemod`, `channelOutput`, `csiEstimate`, `ncXor`, `ncXorMulti`,
  `afAmplification`, `afRelayOutput`, `decodeD1`, `decodeD2`, `decodeD1_noiseless_eq`,
  `decodeD2_noiseless_eq`, `afChainSignal`, `decodeMultiD1`, and `decodeMultiD1_noiseless_eq`.
- **Superposed signal, equivalent SNR, and simulated outage probability**: `superposedSignalD1`
  (`superposedSignalD1_eq_channelOutputs`, `superposedSignalD1_decomp`,
  `superposedSignalD1_noiseless`), `equivSNR`, `equivSNRIID` (`equivSNR_eq_iid`,
  `equivSNR_eq_iid_of_eq`, `equivSNR_nonneg`, `equivSNRIID_nonneg`, `strictMonoOn_equivSNRIID`,
  `equivSNRIID_le_snr`, `equivSNRIID_lt_snr`, `snr_sub_inv_le_equivSNRIID`,
  `equivSNRIID_high_snr_lower`, `equivSNRIID_low_snr_lower`, `equivSNRIID_low_snr_le_half_snr`,
  `equivSNRIID_low_snr_bounds`, `equivSNR_le_sum_link_snr`), `simOutageProb`, and
  `simOutageProbIID` (`simOutageProb_eq_iid`, `simOutageProb_eq_iid_of_normSq_eq`,
  `simOutageProb_eq_iid_of_eq`, `simOutageProb_nonneg`, `simOutageProbIID_nonneg`,
  `simOutageProb_le_one`, `simOutageProbIID_le_one`, `simOutageProbIID_mono_rate`,
  `simOutageProbIID_eq_zero_of_rate_nonpos`).

## Source correspondence

- Fig. 1 and Section 2 of `conference.tex` (`arXiv:2406.08781v1`):
  `TwoPairNode`, `TwoPairLink`, `TwoPairLink.src`, `TwoPairLink.dst`, `TwoPairLink.hasLink`,
  `TwoPairLink.participatesInD1`, `card_twoPairLink`, `no_direct_S1_D1`, `no_direct_S2_D2`,
  `exists_cross_S1_D2`, `exists_cross_S2_D1`.
- Fig. 2 and Eq. (24):
  `ExtendedPairLink`, `card_extendedPairLink`, `twoPairToD1Equiv`,
  `card_extendedPairLink_two_two`, `ExtendedNetworkNode`, `ExtendedNetworkLink`,
  `card_extendedNetworkLink`, `extendedPairLinkEmbedding`, `twoPairNetworkEquiv`.
- Section 2, Eq. (1.1), items 1–2, Eq. (1), and Eq. (2) (lines 69–90):
  `bpskMod`, `bpskDemod`, `channelOutput`, `csiEstimate`, `ncXor`, `ncXorMulti`,
  `afAmplification`, `afRelayOutput`, `decodeD1`, `decodeD2`, `decodeD1_noiseless_eq`,
  `decodeD2_noiseless_eq`, `afChainSignal`, `decodeMultiD1`, `decodeMultiD1_noiseless_eq`.
- Section 3, Eqs. (18)–(20) (lines 215–235) and Eqs. (25)–(27) (lines 303–335):
  `superposedSignalD1`, `superposedSignalD1_eq_channelOutputs`, `superposedSignalD1_decomp`,
  `equivSNR`, `equivSNRIID`, `equivSNR_eq_iid`, `equivSNR_nonneg`, `equivSNRIID_nonneg`,
  `strictMonoOn_equivSNRIID`, `equivSNRIID_le_snr`, `equivSNRIID_lt_snr`,
  `snr_sub_inv_le_equivSNRIID`, `equivSNRIID_high_snr_lower`, `equivSNRIID_low_snr_lower`,
  `equivSNRIID_low_snr_le_half_snr`, `equivSNRIID_low_snr_bounds`, `equivSNR_le_sum_link_snr`,
  `simOutageProb`, `simOutageProbIID`, `simOutageProb_eq_iid`.
-/

@[expose] public section

open MeasureTheory
open scoped ProbabilityTheory

namespace Papers.arxiv_2406_08781

/-! ### 1. Network Link Topologies -/

/-- Nodes of the two-source-destination-pair, two-relay cooperative wireless network. -/
inductive TwoPairNode where
  | S1
  | S2
  | R1
  | R2
  | D1
  | D2
  deriving DecidableEq, Repr

/-- Canonical equivalence enumerating the six nodes of `TwoPairNode`. -/
def twoPairNodeEquivFin : TwoPairNode ≃ Fin 6 where
  toFun
    | .S1 => ⟨0, by decide⟩
    | .S2 => ⟨1, by decide⟩
    | .R1 => ⟨2, by decide⟩
    | .R2 => ⟨3, by decide⟩
    | .D1 => ⟨4, by decide⟩
    | .D2 => ⟨5, by decide⟩
  invFun
    | ⟨0, _⟩ => .S1
    | ⟨1, _⟩ => .S2
    | ⟨2, _⟩ => .R1
    | ⟨3, _⟩ => .R2
    | ⟨4, _⟩ => .D1
    | ⟨5, _⟩ => .D2
  left_inv x := by cases x <;> rfl
  right_inv k := by fin_cases k <;> rfl

instance : Fintype TwoPairNode :=
  Fintype.ofEquiv (Fin 6) twoPairNodeEquivFin.symm

@[simp]
theorem card_twoPairNode : Fintype.card TwoPairNode = 6 := by
  rw [Fintype.card_congr twoPairNodeEquivFin, Fintype.card_fin]

/-- Directed wireless links of the two-pair, two-relay cooperative network. -/
inductive TwoPairLink where
  | S1R1
  | S2R1
  | S1D2
  | S2D1
  | R1R2
  | R2D1
  | R2D2
  deriving DecidableEq, Repr

/-- Canonical equivalence enumerating the seven directed links of `TwoPairLink`. -/
def twoPairLinkEquivFin : TwoPairLink ≃ Fin 7 where
  toFun
    | .S1R1 => ⟨0, by decide⟩
    | .S2R1 => ⟨1, by decide⟩
    | .S1D2 => ⟨2, by decide⟩
    | .S2D1 => ⟨3, by decide⟩
    | .R1R2 => ⟨4, by decide⟩
    | .R2D1 => ⟨5, by decide⟩
    | .R2D2 => ⟨6, by decide⟩
  invFun
    | ⟨0, _⟩ => .S1R1
    | ⟨1, _⟩ => .S2R1
    | ⟨2, _⟩ => .S1D2
    | ⟨3, _⟩ => .S2D1
    | ⟨4, _⟩ => .R1R2
    | ⟨5, _⟩ => .R2D1
    | ⟨6, _⟩ => .R2D2
  left_inv x := by cases x <;> rfl
  right_inv k := by fin_cases k <;> rfl

instance : Fintype TwoPairLink :=
  Fintype.ofEquiv (Fin 7) twoPairLinkEquivFin.symm

@[simp]
theorem card_twoPairLink : Fintype.card TwoPairLink = 7 := by
  rw [Fintype.card_congr twoPairLinkEquivFin, Fintype.card_fin]

/-- Transmitter (source) node of a directed link in the two-pair, two-relay network. -/
def TwoPairLink.src : TwoPairLink → TwoPairNode
  | .S1R1 => .S1
  | .S2R1 => .S2
  | .S1D2 => .S1
  | .S2D1 => .S2
  | .R1R2 => .R1
  | .R2D1 => .R2
  | .R2D2 => .R2

/-- Receiver (destination) node of a directed link in the two-pair, two-relay network. -/
def TwoPairLink.dst : TwoPairLink → TwoPairNode
  | .S1R1 => .R1
  | .S2R1 => .R1
  | .S1D2 => .D2
  | .S2D1 => .D1
  | .R1R2 => .R2
  | .R2D1 => .D1
  | .R2D2 => .D2

/-- Incidence predicate asserting that a directed radio link exists from node `u` to node `v`. -/
def TwoPairLink.hasLink (u v : TwoPairNode) : Prop :=
  ∃ ℓ : TwoPairLink, ℓ.src = u ∧ ℓ.dst = v

instance : DecidableRel TwoPairLink.hasLink :=
  fun _ _ ↦ Fintype.decidableExistsFintype

/-- Predicate selecting the five directed links that participate in `(S_1, D_1)` communication. -/
def TwoPairLink.participatesInD1 (ℓ : TwoPairLink) : Prop :=
  ℓ ≠ .S1D2 ∧ ℓ ≠ .R2D2

instance : DecidablePred TwoPairLink.participatesInD1 :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

theorem TwoPairLink.src_dst_injective {ℓ₁ ℓ₂ : TwoPairLink}
    (hsrc : ℓ₁.src = ℓ₂.src) (hdst : ℓ₁.dst = ℓ₂.dst) : ℓ₁ = ℓ₂ := by
  cases ℓ₁ <;> cases ℓ₂ <;> simp_all [TwoPairLink.src, TwoPairLink.dst]

/-- Source `S_1` has no direct radio link to its own destination `D_1`. -/
theorem no_direct_S1_D1 : ¬ TwoPairLink.hasLink .S1 .D1 := by
  decide

/-- Source `S_2` has no direct radio link to its own destination `D_2`. -/
theorem no_direct_S2_D2 : ¬ TwoPairLink.hasLink .S2 .D2 := by
  decide

/-- Cross-link `S_1 → D_2` is present in the two-pair network. -/
theorem exists_cross_S1_D2 : TwoPairLink.hasLink .S1 .D2 :=
  ⟨.S1D2, rfl, rfl⟩

/-- Cross-link `S_2 → D_1` is present in the two-pair network. -/
theorem exists_cross_S2_D1 : TwoPairLink.hasLink .S2 .D1 :=
  ⟨.S2D1, rfl, rfl⟩

theorem twoPairLink_participatesInD1_iff (ℓ : TwoPairLink) :
    ℓ.participatesInD1 ↔
      ℓ = .S1R1 ∨ ℓ = .S2R1 ∨ ℓ = .S2D1 ∨ ℓ = .R1R2 ∨ ℓ = .R2D1 := by
  cases ℓ <;> decide

/-- Directed links participating in end-to-end communication for the target source-destination
pair `(S_1, D_1)` in the extended `N`-pair, `M`-relay network. -/
inductive ExtendedPairLink (N M : ℕ) where
  | partnerDirect (i : Fin (N - 1))
  | sourceToRelay (k : Fin N)
  | interRelay (j : Fin (M - 1))
  | relayToDest
  deriving DecidableEq, Repr

/-- Canonical sum decomposition of `ExtendedPairLink N M`. -/
def extendedPairLinkEquivSum (N M : ℕ) :
    ExtendedPairLink N M ≃ (Fin (N - 1) ⊕ Fin N) ⊕ (Fin (M - 1) ⊕ Unit) where
  toFun
    | .partnerDirect i => Sum.inl (Sum.inl i)
    | .sourceToRelay k => Sum.inl (Sum.inr k)
    | .interRelay j => Sum.inr (Sum.inl j)
    | .relayToDest => Sum.inr (Sum.inr ())
  invFun
    | Sum.inl (Sum.inl i) => .partnerDirect i
    | Sum.inl (Sum.inr k) => .sourceToRelay k
    | Sum.inr (Sum.inl j) => .interRelay j
    | Sum.inr (Sum.inr ()) => .relayToDest
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with (i | k) | (j | ⟨⟩) <;> rfl

instance (N M : ℕ) : Fintype (ExtendedPairLink N M) :=
  Fintype.ofEquiv _ (extendedPairLinkEquivSum N M).symm

/-- For `1 ≤ N` and `1 ≤ M`, exactly `2 * N + M - 1` directed links participate in `(S_1, D_1)`
communication in the extended `N`-pair, `M`-relay network. -/
theorem card_extendedPairLink {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    Fintype.card (ExtendedPairLink N M) = 2 * N + M - 1 := by
  rw [Fintype.card_congr (extendedPairLinkEquivSum N M)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Explicit equivalence between `ExtendedPairLink 2 2` and the five links of `TwoPairLink`
participating in `(S_1, D_1)` communication. -/
def twoPairToD1Equiv :
    ExtendedPairLink 2 2 ≃ {ℓ : TwoPairLink // ℓ ≠ .S1D2 ∧ ℓ ≠ .R2D2} where
  toFun
    | .partnerDirect _ => ⟨.S2D1, by decide⟩
    | .sourceToRelay ⟨0, _⟩ => ⟨.S1R1, by decide⟩
    | .sourceToRelay ⟨1, _⟩ => ⟨.S2R1, by decide⟩
    | .interRelay _ => ⟨.R1R2, by decide⟩
    | .relayToDest => ⟨.R2D1, by decide⟩
  invFun
    | ⟨.S2D1, _⟩ => .partnerDirect ⟨0, Nat.zero_lt_one⟩
    | ⟨.S1R1, _⟩ => .sourceToRelay ⟨0, Nat.zero_lt_two⟩
    | ⟨.S2R1, _⟩ => .sourceToRelay ⟨1, Nat.one_lt_two⟩
    | ⟨.R1R2, _⟩ => .interRelay ⟨0, Nat.zero_lt_one⟩
    | ⟨.R2D1, _⟩ => .relayToDest
    | ⟨.S1D2, h⟩ => absurd rfl h.1
    | ⟨.R2D2, h⟩ => absurd rfl h.2
  left_inv x := by
    cases x with
    | partnerDirect i => fin_cases i; rfl
    | sourceToRelay k => fin_cases k <;> rfl
    | interRelay j => fin_cases j; rfl
    | relayToDest => rfl
  right_inv y := by
    rcases y with ⟨ℓ, h⟩
    cases ℓ <;> simp at h ⊢

@[simp]
theorem twoPairToD1Equiv_apply_partnerDirect (i : Fin (2 - 1)) :
    (twoPairToD1Equiv (.partnerDirect i)).1 = .S2D1 := rfl

@[simp]
theorem twoPairToD1Equiv_apply_sourceToRelay_zero :
    (twoPairToD1Equiv (.sourceToRelay 0)).1 = .S1R1 := rfl

@[simp]
theorem twoPairToD1Equiv_apply_sourceToRelay_one :
    (twoPairToD1Equiv (.sourceToRelay 1)).1 = .S2R1 := rfl

@[simp]
theorem twoPairToD1Equiv_apply_interRelay (j : Fin (2 - 1)) :
    (twoPairToD1Equiv (.interRelay j)).1 = .R1R2 := rfl

@[simp]
theorem twoPairToD1Equiv_apply_relayToDest :
    (twoPairToD1Equiv .relayToDest).1 = .R2D1 := rfl

@[simp]
theorem card_extendedPairLink_two_two : Fintype.card (ExtendedPairLink 2 2) = 5 := by
  simpa using card_extendedPairLink (N := 2) (M := 2) (by decide) (by decide)

/-- Nodes of the extended `N`-pair, `M`-relay cooperative wireless network. -/
inductive ExtendedNetworkNode (N M : ℕ) where
  | source (k : Fin N)
  | relay (j : Fin M)
  | dest (i : Fin N)
  deriving DecidableEq, Repr

/-- All directed wireless links of the extended `N`-pair, `M`-relay network topology, comprising
the links participating in `(S_1, D_1)` communication together with the cross-links
`S_1 → D_{i+2}` and `R_M → D_{i+2}` for `i ∈ {0, ..., N - 2}`. -/
inductive ExtendedNetworkLink (N M : ℕ) where
  | partnerDirect (i : Fin (N - 1))
  | sourceToRelay (k : Fin N)
  | interRelay (j : Fin (M - 1))
  | relayToDest
  | sourceOneToDest (i : Fin (N - 1))
  | relayToOtherDest (i : Fin (N - 1))
  deriving DecidableEq, Repr

/-- Canonical sum decomposition of `ExtendedNetworkLink N M`. -/
def extendedNetworkLinkEquivSum (N M : ℕ) :
    ExtendedNetworkLink N M ≃
      ((Fin (N - 1) ⊕ Fin N) ⊕ (Fin (M - 1) ⊕ Unit)) ⊕ (Fin (N - 1) ⊕ Fin (N - 1)) where
  toFun
    | .partnerDirect i => Sum.inl (Sum.inl (Sum.inl i))
    | .sourceToRelay k => Sum.inl (Sum.inl (Sum.inr k))
    | .interRelay j => Sum.inl (Sum.inr (Sum.inl j))
    | .relayToDest => Sum.inl (Sum.inr (Sum.inr ()))
    | .sourceOneToDest i => Sum.inr (Sum.inl i)
    | .relayToOtherDest i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl (Sum.inl (Sum.inl i)) => .partnerDirect i
    | Sum.inl (Sum.inl (Sum.inr k)) => .sourceToRelay k
    | Sum.inl (Sum.inr (Sum.inl j)) => .interRelay j
    | Sum.inl (Sum.inr (Sum.inr ())) => .relayToDest
    | Sum.inr (Sum.inl i) => .sourceOneToDest i
    | Sum.inr (Sum.inr i) => .relayToOtherDest i
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ((i | k) | (j | ⟨⟩)) | (i | i) <;> rfl

instance (N M : ℕ) : Fintype (ExtendedNetworkLink N M) :=
  Fintype.ofEquiv _ (extendedNetworkLinkEquivSum N M).symm

/-- For `1 ≤ N` and `1 ≤ M`, the full extended `N`-pair, `M`-relay network topology has
`4 * N + M - 3` directed links. -/
theorem card_extendedNetworkLink {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    Fintype.card (ExtendedNetworkLink N M) = 4 * N + M - 3 := by
  rw [Fintype.card_congr (extendedNetworkLinkEquivSum N M)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Canonical embedding of `(S_1, D_1)`-participating links into the full extended network. -/
def extendedPairLinkEmbedding (N M : ℕ) : ExtendedPairLink N M ↪ ExtendedNetworkLink N M where
  toFun
    | .partnerDirect i => .partnerDirect i
    | .sourceToRelay k => .sourceToRelay k
    | .interRelay j => .interRelay j
    | .relayToDest => .relayToDest
  inj' a b h := by
    cases a <;> cases b <;> simp_all

@[simp]
theorem extendedPairLinkEmbedding_apply_partnerDirect {N M : ℕ} (i : Fin (N - 1)) :
    extendedPairLinkEmbedding N M (.partnerDirect i) = .partnerDirect i := rfl

@[simp]
theorem extendedPairLinkEmbedding_apply_sourceToRelay {N M : ℕ} (k : Fin N) :
    extendedPairLinkEmbedding N M (.sourceToRelay k) = .sourceToRelay k := rfl

@[simp]
theorem extendedPairLinkEmbedding_apply_interRelay {N M : ℕ} (j : Fin (M - 1)) :
    extendedPairLinkEmbedding N M (.interRelay j) = .interRelay j := rfl

@[simp]
theorem extendedPairLinkEmbedding_apply_relayToDest {N M : ℕ} :
    extendedPairLinkEmbedding N M .relayToDest = .relayToDest := rfl

/-- Explicit equivalence between the `(2, 2)` extended network links and `TwoPairLink`. -/
def twoPairNetworkEquiv : ExtendedNetworkLink 2 2 ≃ TwoPairLink where
  toFun
    | .partnerDirect _ => .S2D1
    | .sourceToRelay ⟨0, _⟩ => .S1R1
    | .sourceToRelay ⟨1, _⟩ => .S2R1
    | .interRelay _ => .R1R2
    | .relayToDest => .R2D1
    | .sourceOneToDest _ => .S1D2
    | .relayToOtherDest _ => .R2D2
  invFun
    | .S2D1 => .partnerDirect ⟨0, Nat.zero_lt_one⟩
    | .S1R1 => .sourceToRelay ⟨0, Nat.zero_lt_two⟩
    | .S2R1 => .sourceToRelay ⟨1, Nat.one_lt_two⟩
    | .R1R2 => .interRelay ⟨0, Nat.zero_lt_one⟩
    | .R2D1 => .relayToDest
    | .S1D2 => .sourceOneToDest ⟨0, Nat.zero_lt_one⟩
    | .R2D2 => .relayToOtherDest ⟨0, Nat.zero_lt_one⟩
  left_inv x := by
    cases x with
    | partnerDirect i => fin_cases i; rfl
    | sourceToRelay k => fin_cases k <;> rfl
    | interRelay j => fin_cases j; rfl
    | relayToDest => rfl
    | sourceOneToDest i => fin_cases i; rfl
    | relayToOtherDest i => fin_cases i; rfl
  right_inv ℓ := by cases ℓ <;> rfl

/-- Transmitter node of a directed link in the extended `N`-pair, `M`-relay network. -/
def ExtendedNetworkLink.src {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    ExtendedNetworkLink N M → ExtendedNetworkNode N M
  | .partnerDirect i => .source ⟨i.val + 1, by omega⟩
  | .sourceToRelay k => .source k
  | .interRelay j => .relay ⟨j.val, by omega⟩
  | .relayToDest => .relay ⟨M - 1, by omega⟩
  | .sourceOneToDest _ => .source ⟨0, by omega⟩
  | .relayToOtherDest _ => .relay ⟨M - 1, by omega⟩

/-- Receiver node of a directed link in the extended `N`-pair, `M`-relay network. -/
def ExtendedNetworkLink.dst {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    ExtendedNetworkLink N M → ExtendedNetworkNode N M
  | .partnerDirect _ => .dest ⟨0, by omega⟩
  | .sourceToRelay _ => .relay ⟨0, by omega⟩
  | .interRelay j => .relay ⟨j.val + 1, by omega⟩
  | .relayToDest => .dest ⟨0, by omega⟩
  | .sourceOneToDest i => .dest ⟨i.val + 1, by omega⟩
  | .relayToOtherDest i => .dest ⟨i.val + 1, by omega⟩

/-- Source `S_1` has no direct radio link to destination `D_1` in the extended `N`-pair,
`M`-relay network for any `1 ≤ N` and `1 ≤ M`. -/
theorem extendedNetworkLink_no_direct_S1_D1 {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (ℓ : ExtendedNetworkLink N M) :
    ¬ (ℓ.src hN hM = .source ⟨0, by omega⟩ ∧ ℓ.dst hN hM = .dest ⟨0, by omega⟩) := by
  cases ℓ with
  | partnerDirect i =>
    simp only [ExtendedNetworkLink.src, ExtendedNetworkLink.dst, ExtendedNetworkNode.source.injEq,
      Fin.mk.injEq]
    omega
  | sourceToRelay k =>
    simp [ExtendedNetworkLink.dst]
  | interRelay j =>
    simp [ExtendedNetworkLink.src]
  | relayToDest =>
    simp [ExtendedNetworkLink.src]
  | sourceOneToDest i =>
    simp only [ExtendedNetworkLink.src, ExtendedNetworkLink.dst, ExtendedNetworkNode.dest.injEq,
      Fin.mk.injEq]
    omega
  | relayToOtherDest i =>
    simp [ExtendedNetworkLink.src]

/-! ### 2. BPSK Modulation, Channel Model, CSI Estimation, Network Coding, and AF Relaying -/

/-- Network-coding binary exclusive-OR operation (addition in `ZMod 2`). -/
def ncXor (m₁ m₂ : ZMod 2) : ZMod 2 :=
  m₁ + m₂

/-- Multi-user network-coding exclusive-OR over `N` binary symbols in `ZMod 2`. -/
def ncXorMulti {N : ℕ} (m : Fin N → ZMod 2) : ZMod 2 :=
  ∑ k, m k

theorem ncXor_def (m₁ m₂ : ZMod 2) : ncXor m₁ m₂ = m₁ + m₂ := rfl

theorem ncXorMulti_def {N : ℕ} (m : Fin N → ZMod 2) : ncXorMulti m = ∑ k, m k := rfl

@[simp]
theorem ncXor_self (m : ZMod 2) : ncXor m m = 0 := by
  fin_cases m <;> rfl

@[simp]
theorem ncXor_zero (m : ZMod 2) : ncXor m 0 = m :=
  add_zero m

@[simp]
theorem zero_ncXor (m : ZMod 2) : ncXor 0 m = m :=
  zero_add m

theorem ncXor_comm (m₁ m₂ : ZMod 2) : ncXor m₁ m₂ = ncXor m₂ m₁ :=
  add_comm m₁ m₂

theorem ncXor_assoc (m₁ m₂ m₃ : ZMod 2) :
    ncXor (ncXor m₁ m₂) m₃ = ncXor m₁ (ncXor m₂ m₃) :=
  add_assoc m₁ m₂ m₃

@[simp]
theorem ncXor_add_cancel_right (m₁ m₂ : ZMod 2) :
    ncXor (ncXor m₁ m₂) m₂ = m₁ := by
  rw [ncXor_assoc, ncXor_self, ncXor_zero]

@[simp]
theorem ncXor_add_cancel_left (m₁ m₂ : ZMod 2) :
    ncXor m₁ (ncXor m₁ m₂) = m₂ := by
  rw [← ncXor_assoc, ncXor_self, zero_ncXor]

/-- XORing the `N + 1`-user network-coded symbol with the sum of the `N` partner symbols recovers
the first user's symbol `m 0`. -/
theorem ncXorMulti_sub_partners {N : ℕ} (m : Fin (N + 1) → ZMod 2) :
    ncXor (ncXorMulti m) (∑ i : Fin N, m i.succ) = m 0 := by
  rw [ncXor_def, ncXorMulti_def, Fin.sum_univ_succ, add_assoc]
  have hself : (∑ i : Fin N, m i.succ) + (∑ i : Fin N, m i.succ) = 0 :=
    ncXor_self (∑ i : Fin N, m i.succ)
  rw [hself, add_zero]

end Papers.arxiv_2406_08781

noncomputable section

namespace Papers.arxiv_2406_08781

/-- Binary phase-shift keying (BPSK) constellation map sending `0 ↦ 1` and `1 ↦ -1`. -/
def bpskMod (m : ZMod 2) : ℂ :=
  if m = 0 then 1 else -1

/-- Hard-decision BPSK demodulator thresholding on the real part of the received estimate. -/
def bpskDemod (z : ℂ) : ZMod 2 :=
  if 0 ≤ z.re then 0 else 1

theorem bpskMod_def (m : ZMod 2) : bpskMod m = if m = 0 then 1 else -1 := rfl

theorem bpskDemod_def (z : ℂ) : bpskDemod z = if 0 ≤ z.re then 0 else 1 := rfl

@[simp]
theorem bpskMod_zero : bpskMod 0 = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem bpskMod_one : bpskMod 1 = -1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero

private lemma zmod_two_eq_zero_or_one (m : ZMod 2) : m = 0 ∨ m = 1 := by
  fin_cases m
  · left; rfl
  · right; rfl

@[simp]
theorem bpskMod_im (m : ZMod 2) : (bpskMod m).im = 0 := by
  rcases zmod_two_eq_zero_or_one m with rfl | rfl
  · rw [bpskMod_zero]; simp
  · rw [bpskMod_one]; simp

theorem bpskMod_re_eq_one_or_neg_one (m : ZMod 2) :
    (bpskMod m).re = 1 ∨ (bpskMod m).re = -1 := by
  rcases zmod_two_eq_zero_or_one m with rfl | rfl
  · left; rw [bpskMod_zero]; simp
  · right; rw [bpskMod_one]; simp

@[simp]
theorem normSq_bpskMod (m : ZMod 2) : Complex.normSq (bpskMod m) = 1 := by
  rcases zmod_two_eq_zero_or_one m with rfl | rfl
  · rw [bpskMod_zero]; simp
  · rw [bpskMod_one]; simp

@[simp]
theorem norm_bpskMod (m : ZMod 2) : ‖bpskMod m‖ = 1 := by
  rcases zmod_two_eq_zero_or_one m with rfl | rfl
  · rw [bpskMod_zero]; simp
  · rw [bpskMod_one]; simp

@[simp]
theorem bpskDemod_bpskMod (m : ZMod 2) : bpskDemod (bpskMod m) = m := by
  rcases zmod_two_eq_zero_or_one m with rfl | rfl
  · rw [bpskMod_zero, bpskDemod_def]; simp
  · rw [bpskMod_one, bpskDemod_def]; simp

/-- Scaling a BPSK symbol by any complex factor with strictly positive real part preserves
hard-decision BPSK demodulation. -/
theorem bpskDemod_mul_bpskMod_of_re_pos {w : ℂ} (hw : 0 < w.re) (m : ZMod 2) :
    bpskDemod (w * bpskMod m) = m := by
  rcases zmod_two_eq_zero_or_one m with rfl | rfl
  · rw [bpskMod_zero, mul_one, bpskDemod_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hw.le h
  · rw [bpskMod_one, mul_neg_one, bpskDemod_def]
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    simp only [Complex.neg_re] at h
    linarith

@[simp]
theorem bpskDemod_ofReal_mul_bpskMod {a : ℝ} (ha : 0 < a) (m : ZMod 2) :
    bpskDemod ((a : ℂ) * bpskMod m) = m :=
  bpskDemod_mul_bpskMod_of_re_pos (by simpa using ha) m

/-- Baseband received signal over a wireless link with transmit power `P`, channel fading
coefficient `h`, transmitted symbol `x`, and additive noise `n`. -/
def channelOutput (P : ℝ) (h x n : ℂ) : ℂ :=
  (Real.sqrt P : ℂ) * h * x + n

/-- Coherent channel-state-information (CSI) matched-filter symbol estimator `y ↦ y * star h`. -/
def csiEstimate (h y : ℂ) : ℂ :=
  y * star h

theorem channelOutput_def (P : ℝ) (h x n : ℂ) :
    channelOutput P h x n = (Real.sqrt P : ℂ) * h * x + n := rfl

theorem csiEstimate_def (h y : ℂ) :
    csiEstimate h y = y * star h := rfl

@[simp]
theorem channelOutput_zero_noise (P : ℝ) (h x : ℂ) :
    channelOutput P h x 0 = (Real.sqrt P : ℂ) * h * x :=
  add_zero _

theorem csiEstimate_channelOutput (P : ℝ) (h x n : ℂ) :
    csiEstimate h (channelOutput P h x n) =
      ((Real.sqrt P * Complex.normSq h : ℝ) : ℂ) * x + n * star h := by
  rw [csiEstimate_def, channelOutput_def, add_mul]
  congr 1
  have hconj : h * star h = (Complex.normSq h : ℂ) := by
    simpa using Complex.mul_conj h
  calc
    (Real.sqrt P : ℂ) * h * x * star h
        = (Real.sqrt P : ℂ) * (h * star h) * x := by ring
    _ = (Real.sqrt P : ℂ) * (Complex.normSq h : ℂ) * x := by rw [hconj]
    _ = ((Real.sqrt P * Complex.normSq h : ℝ) : ℂ) * x := by rw [Complex.ofReal_mul]

/-- Coherent CSI estimation on a noiseless link scales the transmitted symbol by `√P * |h|²`. -/
theorem csiEstimate_noiseless (P : ℝ) (h x : ℂ) :
    csiEstimate h (channelOutput P h x 0) =
      ((Real.sqrt P * Complex.normSq h : ℝ) : ℂ) * x := by
  rw [csiEstimate_channelOutput, zero_mul, add_zero]

/-- Noiseless single-hop BPSK transmission with positive power `P` and nonzero channel gain `h`
is recovered without error by coherent CSI estimation and BPSK demodulation. -/
theorem bpskDemod_csiEstimate_noiseless {P : ℝ} {h : ℂ} (hP : 0 < P) (hh : h ≠ 0) (m : ZMod 2) :
    bpskDemod (csiEstimate h (channelOutput P h (bpskMod m) 0)) = m := by
  rw [csiEstimate_noiseless]
  exact bpskDemod_ofReal_mul_bpskMod
    (mul_pos (Real.sqrt_pos.mpr hP) (Complex.normSq_pos.mpr hh)) m

/-- Amplify-and-forward (AF) relay gain `β_{R_1 R_2}` normalizing the relay transmit power to
`P_R2` given first-hop transmit power `P_R1`, inter-relay channel `h_R1R2`, and noise variance
`σ_sq`. -/
def afAmplification (P_R1 P_R2 : ℝ) (h_R1R2 : ℂ) (σ_sq : ℝ) : ℝ :=
  Real.sqrt (P_R2 / (P_R1 * Complex.normSq h_R1R2 + σ_sq))

/-- Signal received after amplify-and-forward relaying with amplification factor `β`, second-hop
channel `h`, and additive noise `n`. -/
def afRelayOutput (β : ℝ) (h y n : ℂ) : ℂ :=
  (β : ℂ) * y * h + n

theorem afAmplification_def (P_R1 P_R2 : ℝ) (h_R1R2 : ℂ) (σ_sq : ℝ) :
    afAmplification P_R1 P_R2 h_R1R2 σ_sq =
      Real.sqrt (P_R2 / (P_R1 * Complex.normSq h_R1R2 + σ_sq)) := rfl

theorem afRelayOutput_def (β : ℝ) (h y n : ℂ) :
    afRelayOutput β h y n = (β : ℂ) * y * h + n := rfl

@[simp]
theorem afAmplification_nonneg (P_R1 P_R2 : ℝ) (h_R1R2 : ℂ) (σ_sq : ℝ) :
    0 ≤ afAmplification P_R1 P_R2 h_R1R2 σ_sq :=
  Real.sqrt_nonneg _

theorem afAmplification_pos {P_R1 P_R2 : ℝ} {h_R1R2 : ℂ} {σ_sq : ℝ}
    (hP1 : 0 ≤ P_R1) (hP2 : 0 < P_R2) (hσ : 0 < σ_sq) :
    0 < afAmplification P_R1 P_R2 h_R1R2 σ_sq := by
  rw [afAmplification_def]
  have hns : 0 ≤ Complex.normSq h_R1R2 := Complex.normSq_nonneg h_R1R2
  exact Real.sqrt_pos.mpr (div_pos hP2 (by positivity))

theorem afAmplification_pos_of_chan_ne_zero {P_R1 P_R2 : ℝ} {h_R1R2 : ℂ} {σ_sq : ℝ}
    (hP1 : 0 < P_R1) (hh : h_R1R2 ≠ 0) (hP2 : 0 < P_R2) (hσ : 0 ≤ σ_sq) :
    0 < afAmplification P_R1 P_R2 h_R1R2 σ_sq := by
  rw [afAmplification_def]
  exact Real.sqrt_pos.mpr
    (div_pos hP2 (add_pos_of_pos_of_nonneg (mul_pos hP1 (Complex.normSq_pos.mpr hh)) hσ))

theorem afAmplification_sq_mul_denom {P_R1 P_R2 : ℝ} {h_R1R2 : ℂ} {σ_sq : ℝ}
    (hP2 : 0 ≤ P_R2) (hden : 0 < P_R1 * Complex.normSq h_R1R2 + σ_sq) :
    afAmplification P_R1 P_R2 h_R1R2 σ_sq ^ 2 * (P_R1 * Complex.normSq h_R1R2 + σ_sq) = P_R2 := by
  rw [afAmplification_def, Real.sq_sqrt (div_nonneg hP2 hden.le)]
  exact div_mul_cancel₀ P_R2 hden.ne'

/-- Destination `D_1` network-coding XOR decoder combining the relay branch `(y_R2D1, h_R2D1)`
and the partner direct branch `(y_S2D1, h_S2D1)`. -/
def decodeD1 (y_R2D1 h_R2D1 y_S2D1 h_S2D1 : ℂ) : ZMod 2 :=
  ncXor (bpskDemod (csiEstimate h_R2D1 y_R2D1)) (bpskDemod (csiEstimate h_S2D1 y_S2D1))

/-- Destination `D_2` network-coding XOR decoder combining the relay branch `(y_R2D2, h_R2D2)`
and the partner direct branch `(y_S1D2, h_S1D2)`. -/
def decodeD2 (y_R2D2 h_R2D2 y_S1D2 h_S1D2 : ℂ) : ZMod 2 :=
  ncXor (bpskDemod (csiEstimate h_R2D2 y_R2D2)) (bpskDemod (csiEstimate h_S1D2 y_S1D2))

theorem decodeD1_def (y_R2D1 h_R2D1 y_S2D1 h_S2D1 : ℂ) :
    decodeD1 y_R2D1 h_R2D1 y_S2D1 h_S2D1 =
      ncXor (bpskDemod (csiEstimate h_R2D1 y_R2D1)) (bpskDemod (csiEstimate h_S2D1 y_S2D1)) := rfl

theorem decodeD2_def (y_R2D2 h_R2D2 y_S1D2 h_S1D2 : ℂ) :
    decodeD2 y_R2D2 h_R2D2 y_S1D2 h_S1D2 =
      ncXor (bpskDemod (csiEstimate h_R2D2 y_R2D2)) (bpskDemod (csiEstimate h_S1D2 y_S1D2)) := rfl

private lemma csiEstimate_afRelay_noiseless
    (β P_R1 : ℝ) (h_inter h_last x : ℂ) :
    csiEstimate h_last
        (afRelayOutput β h_last (channelOutput P_R1 h_inter x 0) 0) =
      (((β * Real.sqrt P_R1 * Complex.normSq h_last : ℝ) : ℂ) * h_inter) * x := by
  rw [csiEstimate_def, afRelayOutput_def, channelOutput_zero_noise, add_zero]
  have hconj : h_last * star h_last = (Complex.normSq h_last : ℂ) := by
    simpa using Complex.mul_conj h_last
  calc
    (β : ℂ) * ((Real.sqrt P_R1 : ℂ) * h_inter * x) * h_last * star h_last
        = (β : ℂ) * (Real.sqrt P_R1 : ℂ) * (h_last * star h_last) * h_inter * x := by ring
    _ = (β : ℂ) * (Real.sqrt P_R1 : ℂ) * (Complex.normSq h_last : ℂ) * h_inter * x := by
        rw [hconj]
    _ = (((β * Real.sqrt P_R1 * Complex.normSq h_last : ℝ) : ℂ) * h_inter) * x := by
        rw [Complex.ofReal_mul, Complex.ofReal_mul]

private lemma bpskDemod_csiEstimate_twoHop_af_noiseless
    {P_R1 P_R2 σ_sq : ℝ} {h_R1R2 h_last : ℂ}
    (hP_R1 : 0 < P_R1) (hP_R2 : 0 < P_R2) (hσ : 0 ≤ σ_sq)
    (hh_R1R2 : 0 < h_R1R2.re) (hh_last : h_last ≠ 0) (m_R1 : ZMod 2) :
    bpskDemod (csiEstimate h_last
      (afRelayOutput (afAmplification P_R1 P_R2 h_R1R2 σ_sq) h_last
        (channelOutput P_R1 h_R1R2 (bpskMod m_R1) 0) 0)) = m_R1 := by
  have hh_ne : h_R1R2 ≠ 0 := fun h0 ↦ by simp [h0] at hh_R1R2
  have hβ : 0 < afAmplification P_R1 P_R2 h_R1R2 σ_sq :=
    afAmplification_pos_of_chan_ne_zero hP_R1 hh_ne hP_R2 hσ
  have hscale :
      0 < afAmplification P_R1 P_R2 h_R1R2 σ_sq * Real.sqrt P_R1 * Complex.normSq h_last :=
    mul_pos (mul_pos hβ (Real.sqrt_pos.mpr hP_R1)) (Complex.normSq_pos.mpr hh_last)
  have hre :
      0 < ((((afAmplification P_R1 P_R2 h_R1R2 σ_sq * Real.sqrt P_R1 *
        Complex.normSq h_last : ℝ) : ℂ) * h_R1R2)).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos hscale hh_R1R2
  rw [csiEstimate_afRelay_noiseless]
  exact bpskDemod_mul_bpskMod_of_re_pos hre m_R1

/-- Exact end-to-end noiseless recovery at destination `D_1`: under noiseless channels with
positive transmit powers, nonzero single-hop/last-hop gains, and positive real part on the AF
inter-relay channel `h_R1R2`, destination `D_1` recovers `m₁` without error. -/
theorem decodeD1_noiseless_eq
    {P_S1 P_S2 P_R1 P_R2 σ_sq : ℝ}
    {h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : ℂ}
    (hP_S1 : 0 < P_S1) (hP_S2 : 0 < P_S2) (hP_R1 : 0 < P_R1) (hP_R2 : 0 < P_R2)
    (hσ : 0 ≤ σ_sq)
    (hh_S1R1 : h_S1R1 ≠ 0) (hh_S2R1 : h_S2R1 ≠ 0)
    (hh_R1R2 : 0 < h_R1R2.re) (hh_R2D1 : h_R2D1 ≠ 0) (hh_S2D1 : h_S2D1 ≠ 0)
    (m₁ m₂ : ZMod 2) :
    let y_S1R1 := channelOutput P_S1 h_S1R1 (bpskMod m₁) 0
    let y_S2R1 := channelOutput P_S2 h_S2R1 (bpskMod m₂) 0
    let m_R1 := ncXor (bpskDemod (csiEstimate h_S1R1 y_S1R1))
      (bpskDemod (csiEstimate h_S2R1 y_S2R1))
    let y_R1R2 := channelOutput P_R1 h_R1R2 (bpskMod m_R1) 0
    let β := afAmplification P_R1 P_R2 h_R1R2 σ_sq
    let y_R2D1 := afRelayOutput β h_R2D1 y_R1R2 0
    let y_S2D1 := channelOutput P_S2 h_S2D1 (bpskMod m₂) 0
    decodeD1 y_R2D1 h_R2D1 y_S2D1 h_S2D1 = m₁ := by
  dsimp only
  rw [decodeD1_def,
    bpskDemod_csiEstimate_noiseless hP_S1 hh_S1R1 m₁,
    bpskDemod_csiEstimate_noiseless hP_S2 hh_S2R1 m₂,
    bpskDemod_csiEstimate_twoHop_af_noiseless hP_R1 hP_R2 hσ hh_R1R2 hh_R2D1 (ncXor m₁ m₂),
    bpskDemod_csiEstimate_noiseless hP_S2 hh_S2D1 m₂,
    ncXor_add_cancel_right]

/-- Exact end-to-end noiseless recovery at destination `D_2`: under noiseless channels with
positive transmit powers, nonzero single-hop/last-hop gains, and positive real part on the AF
inter-relay channel `h_R1R2`, destination `D_2` recovers `m₂` without error. -/
theorem decodeD2_noiseless_eq
    {P_S1 P_S2 P_R1 P_R2 σ_sq : ℝ}
    {h_S1R1 h_S2R1 h_R1R2 h_R2D2 h_S1D2 : ℂ}
    (hP_S1 : 0 < P_S1) (hP_S2 : 0 < P_S2) (hP_R1 : 0 < P_R1) (hP_R2 : 0 < P_R2)
    (hσ : 0 ≤ σ_sq)
    (hh_S1R1 : h_S1R1 ≠ 0) (hh_S2R1 : h_S2R1 ≠ 0)
    (hh_R1R2 : 0 < h_R1R2.re) (hh_R2D2 : h_R2D2 ≠ 0) (hh_S1D2 : h_S1D2 ≠ 0)
    (m₁ m₂ : ZMod 2) :
    let y_S1R1 := channelOutput P_S1 h_S1R1 (bpskMod m₁) 0
    let y_S2R1 := channelOutput P_S2 h_S2R1 (bpskMod m₂) 0
    let m_R1 := ncXor (bpskDemod (csiEstimate h_S1R1 y_S1R1))
      (bpskDemod (csiEstimate h_S2R1 y_S2R1))
    let y_R1R2 := channelOutput P_R1 h_R1R2 (bpskMod m_R1) 0
    let β := afAmplification P_R1 P_R2 h_R1R2 σ_sq
    let y_R2D2 := afRelayOutput β h_R2D2 y_R1R2 0
    let y_S1D2 := channelOutput P_S1 h_S1D2 (bpskMod m₁) 0
    decodeD2 y_R2D2 h_R2D2 y_S1D2 h_S1D2 = m₂ := by
  dsimp only
  rw [decodeD2_def,
    bpskDemod_csiEstimate_noiseless hP_S1 hh_S1R1 m₁,
    bpskDemod_csiEstimate_noiseless hP_S2 hh_S2R1 m₂,
    bpskDemod_csiEstimate_twoHop_af_noiseless hP_R1 hP_R2 hσ hh_R1R2 hh_R2D2 (ncXor m₁ m₂),
    bpskDemod_csiEstimate_noiseless hP_S1 hh_S1D2 m₁,
    ncXor_comm m₁ m₂, ncXor_add_cancel_right]

/-- Multi-hop amplify-and-forward relay chain output at the final relay `R_{L+1}` (or `R_1` when
`L = 0`) given first-relay transmit power `P_R1`, modulated symbol `x_R1`, amplification gains
`β : Fin L → ℝ`, inter-relay channel gains `h_inter : Fin L → ℂ`, and inter-relay noises
`n_inter : Fin L → ℂ`. -/
def afChainSignal (P_R1 : ℝ) (x_R1 : ℂ) :
    (L : ℕ) → (Fin L → ℝ) → (Fin L → ℂ) → (Fin L → ℂ) → ℂ
  | 0, _, _, _ => (Real.sqrt P_R1 : ℂ) * x_R1
  | L + 1, β, h_inter, n_inter =>
    (β (Fin.last L) : ℂ) *
      (afChainSignal P_R1 x_R1 L (Fin.init β) (Fin.init h_inter) (Fin.init n_inter) *
        h_inter (Fin.last L) + n_inter (Fin.last L))

/-- Multi-user destination `D_1` network-coding decoder combining the relay-chain received signal
`(y_RD, h_RD)` with the `N` partner direct received signals `(y_SD i, h_SD i)`. -/
def decodeMultiD1 {N : ℕ} (y_RD h_RD : ℂ) (y_SD h_SD : Fin N → ℂ) : ZMod 2 :=
  ncXor (bpskDemod (csiEstimate h_RD y_RD))
    (∑ i : Fin N, bpskDemod (csiEstimate (h_SD i) (y_SD i)))

theorem decodeMultiD1_def {N : ℕ} (y_RD h_RD : ℂ) (y_SD h_SD : Fin N → ℂ) :
    decodeMultiD1 y_RD h_RD y_SD h_SD =
      ncXor (bpskDemod (csiEstimate h_RD y_RD))
        (∑ i : Fin N, bpskDemod (csiEstimate (h_SD i) (y_SD i))) := rfl

theorem afChainSignal_noiseless (P_R1 : ℝ) (x_R1 : ℂ) :
    ∀ (L : ℕ) (β : Fin L → ℝ) (h_inter : Fin L → ℂ),
      afChainSignal P_R1 x_R1 L β h_inter 0 =
        ((Real.sqrt P_R1 * ∏ j : Fin L, β j : ℝ) : ℂ) * (∏ j : Fin L, h_inter j) * x_R1
  | 0, _, _ => by
    simp [afChainSignal]
  | L + 1, β, h_inter => by
    have ih := afChainSignal_noiseless P_R1 x_R1 L (Fin.init β) (Fin.init h_inter)
    have hinit : Fin.init (0 : Fin (L + 1) → ℂ) = 0 := rfl
    simp only [afChainSignal, Pi.zero_apply, add_zero, hinit, ih]
    rw [Fin.prod_univ_castSucc β, Fin.prod_univ_castSucc h_inter]
    simp only [Fin.init, Complex.ofReal_mul]
    ring

private lemma prod_pos_real_re_pos_and_im_zero :
    ∀ (L : ℕ) (g : Fin L → ℂ),
      (∀ j : Fin L, 0 < (g j).re ∧ (g j).im = 0) →
        0 < (∏ j : Fin L, g j).re ∧ (∏ j : Fin L, g j).im = 0
  | 0, _, _ => by simp
  | L + 1, g, hg => by
    have ih := prod_pos_real_re_pos_and_im_zero L (Fin.init g) (fun j ↦ hg j.castSucc)
    have hlast := hg (Fin.last L)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.init] at ih
    refine ⟨?_, ?_⟩
    · simp only [Complex.mul_re, ih.2, hlast.2, mul_zero, sub_zero]
      exact mul_pos ih.1 hlast.1
    · simp [Complex.mul_im, ih.2, hlast.2]

/-- General `(N + 1)`-user, `(L + 1)`-relay noiseless recovery at destination `D_1`: when all
links are noiseless with positive transmit powers, positive AF relay gains, nonzero
source-to-relay / partner-direct / last-hop channel gains, and positive real inter-relay gains,
destination `D_1` recovers `m 0` without error. -/
theorem decodeMultiD1_noiseless_eq {N L : ℕ}
    {P_S : Fin (N + 1) → ℝ} {P_R1 : ℝ} {β : Fin L → ℝ}
    {h_SR : Fin (N + 1) → ℂ} {h_inter : Fin L → ℂ} {h_RD : ℂ} {h_SD : Fin N → ℂ}
    (hP_S : ∀ k, 0 < P_S k) (hP_R1 : 0 < P_R1) (hβ : ∀ j, 0 < β j)
    (hh_SR : ∀ k, h_SR k ≠ 0)
    (hh_inter : ∀ j, 0 < (h_inter j).re ∧ (h_inter j).im = 0)
    (hh_RD : h_RD ≠ 0) (hh_SD : ∀ i, h_SD i ≠ 0)
    (m : Fin (N + 1) → ZMod 2) :
    let y_SR : Fin (N + 1) → ℂ := fun k ↦ channelOutput (P_S k) (h_SR k) (bpskMod (m k)) 0
    let m_R1 : ZMod 2 := ncXorMulti (fun k ↦ bpskDemod (csiEstimate (h_SR k) (y_SR k)))
    let y_RD : ℂ := afChainSignal P_R1 (bpskMod m_R1) L β h_inter 0 * h_RD
    let y_SD : Fin N → ℂ := fun i ↦ channelOutput (P_S i.succ) (h_SD i) (bpskMod (m i.succ)) 0
    decodeMultiD1 y_RD h_RD y_SD h_SD = m 0 := by
  dsimp only
  have hm_SR :
      (fun k : Fin (N + 1) ↦
        bpskDemod (csiEstimate (h_SR k) (channelOutput (P_S k) (h_SR k) (bpskMod (m k)) 0))) =
      m := by
    funext k
    exact bpskDemod_csiEstimate_noiseless (hP_S k) (hh_SR k) (m k)
  have hm_SD :
      (∑ i : Fin N,
        bpskDemod (csiEstimate (h_SD i)
          (channelOutput (P_S i.succ) (h_SD i) (bpskMod (m i.succ)) 0))) =
      ∑ i : Fin N, m i.succ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact bpskDemod_csiEstimate_noiseless (hP_S i.succ) (hh_SD i) (m i.succ)
  have hprod_β : 0 < ∏ j : Fin L, β j :=
    Finset.prod_pos fun j _ ↦ hβ j
  have hprod_re : 0 < (∏ j : Fin L, h_inter j).re :=
    (prod_pos_real_re_pos_and_im_zero L h_inter hh_inter).1
  have hconj : h_RD * star h_RD = (Complex.normSq h_RD : ℂ) := by
    simpa using Complex.mul_conj h_RD
  have hcsi_RD :
      csiEstimate h_RD
          (afChainSignal P_R1 (bpskMod (ncXorMulti m)) L β h_inter 0 * h_RD) =
        (((Real.sqrt P_R1 * (∏ j : Fin L, β j) * Complex.normSq h_RD : ℝ) : ℂ) *
          (∏ j : Fin L, h_inter j)) * bpskMod (ncXorMulti m) := by
    rw [csiEstimate_def, afChainSignal_noiseless]
    calc
      ((Real.sqrt P_R1 * ∏ j : Fin L, β j : ℝ) : ℂ) * (∏ j : Fin L, h_inter j) *
          bpskMod (ncXorMulti m) * h_RD * star h_RD
          = ((Real.sqrt P_R1 * ∏ j : Fin L, β j : ℝ) : ℂ) * (h_RD * star h_RD) *
              (∏ j : Fin L, h_inter j) * bpskMod (ncXorMulti m) := by ring
      _ = ((Real.sqrt P_R1 * ∏ j : Fin L, β j : ℝ) : ℂ) * (Complex.normSq h_RD : ℂ) *
              (∏ j : Fin L, h_inter j) * bpskMod (ncXorMulti m) := by rw [hconj]
      _ = (((Real.sqrt P_R1 * (∏ j : Fin L, β j) * Complex.normSq h_RD : ℝ) : ℂ) *
              (∏ j : Fin L, h_inter j)) * bpskMod (ncXorMulti m) := by
            simp only [Complex.ofReal_mul]
  have hscale :
      0 < Real.sqrt P_R1 * (∏ j : Fin L, β j) * Complex.normSq h_RD :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr hP_R1) hprod_β) (Complex.normSq_pos.mpr hh_RD)
  have hw_re :
      0 < ((((Real.sqrt P_R1 * (∏ j : Fin L, β j) * Complex.normSq h_RD : ℝ) : ℂ) *
        (∏ j : Fin L, h_inter j))).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_pos hscale hprod_re
  rw [decodeMultiD1_def, hm_SR, hm_SD, hcsi_RD,
    bpskDemod_mul_bpskMod_of_re_pos hw_re (ncXorMulti m), ncXorMulti_sub_partners]

/-! ### 3. Superposed Signal, Equivalent Instantaneous SNR, and Simulated Outage Probability -/

/-- Superposed signal received at destination `D_1` across the partner direct link `S_2 → D_1`
and the two-hop amplify-and-forward relay chain `S_1, S_2 → R_1 → R_2 → D_1`. -/
def superposedSignalD1
    (P_S1 P_S2 P_R1 P_R2 : ℝ)
    (x_S1 x_S2 : ℂ)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : ℂ)
    (n_S1R1 n_S2R1 n_R1R2 n_R2D1 n_S2D1 : ℂ) : ℂ :=
  (Real.sqrt P_S2 : ℂ) * x_S2 * h_S2D1 + n_S2D1 +
    (Real.sqrt P_R2 : ℂ) *
      ((Real.sqrt P_R1 : ℂ) *
        ((Real.sqrt P_S1 : ℂ) * x_S1 * h_S1R1 + n_S1R1 +
          (Real.sqrt P_S2 : ℂ) * x_S2 * h_S2R1 + n_S2R1) * h_R1R2 + n_R1R2) * h_R2D1 + n_R2D1

theorem superposedSignalD1_def
    (P_S1 P_S2 P_R1 P_R2 : ℝ)
    (x_S1 x_S2 : ℂ)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : ℂ)
    (n_S1R1 n_S2R1 n_R1R2 n_R2D1 n_S2D1 : ℂ) :
    superposedSignalD1 P_S1 P_S2 P_R1 P_R2 x_S1 x_S2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
      n_S1R1 n_S2R1 n_R1R2 n_R2D1 n_S2D1 =
    (Real.sqrt P_S2 : ℂ) * x_S2 * h_S2D1 + n_S2D1 +
      (Real.sqrt P_R2 : ℂ) *
        ((Real.sqrt P_R1 : ℂ) *
          ((Real.sqrt P_S1 : ℂ) * x_S1 * h_S1R1 + n_S1R1 +
            (Real.sqrt P_S2 : ℂ) * x_S2 * h_S2R1 + n_S2R1) * h_R1R2 + n_R1R2) * h_R2D1 +
      n_R2D1 := rfl

/-- Decomposition of `superposedSignalD1` as a composition of individual link `channelOutput`
maps. -/
theorem superposedSignalD1_eq_channelOutputs
    (P_S1 P_S2 P_R1 P_R2 : ℝ)
    (x_S1 x_S2 : ℂ)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : ℂ)
    (n_S1R1 n_S2R1 n_R1R2 n_R2D1 n_S2D1 : ℂ) :
    superposedSignalD1 P_S1 P_S2 P_R1 P_R2 x_S1 x_S2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
        n_S1R1 n_S2R1 n_R1R2 n_R2D1 n_S2D1 =
      channelOutput P_S2 h_S2D1 x_S2 n_S2D1 +
        channelOutput P_R2 h_R2D1
          (channelOutput P_R1 h_R1R2
            (channelOutput P_S1 h_S1R1 x_S1 n_S1R1 +
              channelOutput P_S2 h_S2R1 x_S2 n_S2R1) n_R1R2) n_R2D1 := by
  simp only [superposedSignalD1_def, channelOutput_def]
  ring

/-- Linear signal-plus-noise decomposition of `superposedSignalD1`, separating the desired and
partner symbol contributions from the five additive Gaussian noise terms. -/
theorem superposedSignalD1_decomp
    (P_S1 P_S2 P_R1 P_R2 : ℝ)
    (x_S1 x_S2 : ℂ)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : ℂ)
    (n_S1R1 n_S2R1 n_R1R2 n_R2D1 n_S2D1 : ℂ) :
    superposedSignalD1 P_S1 P_S2 P_R1 P_R2 x_S1 x_S2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
        n_S1R1 n_S2R1 n_R1R2 n_R2D1 n_S2D1 =
      ((Real.sqrt P_S2 : ℂ) * h_S2D1 * x_S2 +
        (Real.sqrt P_R2 : ℂ) * (Real.sqrt P_R1 : ℂ) * h_R1R2 * h_R2D1 *
          ((Real.sqrt P_S1 : ℂ) * h_S1R1 * x_S1 + (Real.sqrt P_S2 : ℂ) * h_S2R1 * x_S2)) +
      (n_S2D1 + n_R2D1 + (Real.sqrt P_R2 : ℂ) * h_R2D1 * n_R1R2 +
        (Real.sqrt P_R2 : ℂ) * (Real.sqrt P_R1 : ℂ) * h_R1R2 * h_R2D1 * (n_S1R1 + n_S2R1)) := by
  rw [superposedSignalD1_def]
  ring

theorem superposedSignalD1_noiseless
    (P_S1 P_S2 P_R1 P_R2 : ℝ)
    (x_S1 x_S2 : ℂ)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : ℂ) :
    superposedSignalD1 P_S1 P_S2 P_R1 P_R2 x_S1 x_S2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
        0 0 0 0 0 =
      (Real.sqrt P_S2 : ℂ) * h_S2D1 * x_S2 +
        (Real.sqrt P_R2 : ℂ) * (Real.sqrt P_R1 : ℂ) * h_R1R2 * h_R2D1 *
          ((Real.sqrt P_S1 : ℂ) * h_S1R1 * x_S1 + (Real.sqrt P_S2 : ℂ) * h_S2R1 * x_S2) := by
  rw [superposedSignalD1_decomp]
  ring

/-- Overall equivalent instantaneous signal-to-noise ratio (SNR) at destination `D_1` for general
link transmit powers, channel fading coefficients, and additive noise variances. -/
def equivSNR
    (P_S1 P_S2 P_R1 P_R2 : ℝ)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : ℂ)
    (N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 : ℝ) : ℝ :=
  (P_S2 * Complex.normSq h_S2D1 +
    P_R1 * P_R2 * Complex.normSq h_R1R2 * Complex.normSq h_R2D1 *
      (P_S1 * Complex.normSq h_S1R1 + P_S2 * Complex.normSq h_S2R1)) /
  (N_S2D1 + N_R2D1 + P_R2 * Complex.normSq h_R2D1 * N_R1R2 +
    P_R1 * P_R2 * Complex.normSq h_R1R2 * Complex.normSq h_R2D1 * (N_S1R1 + N_S2R1))

/-- Simplified equivalent instantaneous SNR at destination `D_1` under equal transmit powers `P`,
common noise variance `N₀`, and common squared channel magnitude `hNormSq`. -/
def equivSNRIID (P N₀ hNormSq : ℝ) : ℝ :=
  P * hNormSq * (1 + 2 * P ^ 2 * hNormSq ^ 2) /
    (N₀ * (2 + P * hNormSq + 2 * P ^ 2 * hNormSq ^ 2))

theorem equivSNR_def
    (P_S1 P_S2 P_R1 P_R2 : ℝ)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : ℂ)
    (N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 : ℝ) :
    equivSNR P_S1 P_S2 P_R1 P_R2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
      N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 =
    (P_S2 * Complex.normSq h_S2D1 +
      P_R1 * P_R2 * Complex.normSq h_R1R2 * Complex.normSq h_R2D1 *
        (P_S1 * Complex.normSq h_S1R1 + P_S2 * Complex.normSq h_S2R1)) /
    (N_S2D1 + N_R2D1 + P_R2 * Complex.normSq h_R2D1 * N_R1R2 +
      P_R1 * P_R2 * Complex.normSq h_R1R2 * Complex.normSq h_R2D1 * (N_S1R1 + N_S2R1)) := rfl

theorem equivSNRIID_def (P N₀ hNormSq : ℝ) :
    equivSNRIID P N₀ hNormSq =
      P * hNormSq * (1 + 2 * P ^ 2 * hNormSq ^ 2) /
        (N₀ * (2 + P * hNormSq + 2 * P ^ 2 * hNormSq ^ 2)) := rfl

/-- Reduction of the general equivalent instantaneous SNR `equivSNR` to `equivSNRIID` when all
transmit powers equal `P`, all noise variances equal `N₀`, and all link squared channel gains
equal `Complex.normSq h`. -/
theorem equivSNR_eq_iid
    {P_S1 P_S2 P_R1 P_R2 P : ℝ}
    {h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 h : ℂ}
    {N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 N₀ : ℝ}
    (hP_S1 : P_S1 = P) (hP_S2 : P_S2 = P) (hP_R1 : P_R1 = P) (hP_R2 : P_R2 = P)
    (hh_S1R1 : Complex.normSq h_S1R1 = Complex.normSq h)
    (hh_S2R1 : Complex.normSq h_S2R1 = Complex.normSq h)
    (hh_R1R2 : Complex.normSq h_R1R2 = Complex.normSq h)
    (hh_R2D1 : Complex.normSq h_R2D1 = Complex.normSq h)
    (hh_S2D1 : Complex.normSq h_S2D1 = Complex.normSq h)
    (hN_S1R1 : N_S1R1 = N₀) (hN_S2R1 : N_S2R1 = N₀) (hN_R1R2 : N_R1R2 = N₀)
    (hN_R2D1 : N_R2D1 = N₀) (hN_S2D1 : N_S2D1 = N₀) :
    equivSNR P_S1 P_S2 P_R1 P_R2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
        N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 =
      equivSNRIID P N₀ (Complex.normSq h) := by
  rw [equivSNR_def, equivSNRIID_def, hP_S1, hP_S2, hP_R1, hP_R2,
    hh_S1R1, hh_S2R1, hh_R1R2, hh_R2D1, hh_S2D1,
    hN_S1R1, hN_S2R1, hN_R1R2, hN_R2D1, hN_S2D1]
  congr 1 <;> ring

/-- Specialization of `equivSNR_eq_iid` when all five link channel coefficients equal `h`. -/
theorem equivSNR_eq_iid_of_eq
    {P_S1 P_S2 P_R1 P_R2 P : ℝ}
    {h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 h : ℂ}
    {N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 N₀ : ℝ}
    (hP_S1 : P_S1 = P) (hP_S2 : P_S2 = P) (hP_R1 : P_R1 = P) (hP_R2 : P_R2 = P)
    (hh_S1R1 : h_S1R1 = h) (hh_S2R1 : h_S2R1 = h) (hh_R1R2 : h_R1R2 = h)
    (hh_R2D1 : h_R2D1 = h) (hh_S2D1 : h_S2D1 = h)
    (hN_S1R1 : N_S1R1 = N₀) (hN_S2R1 : N_S2R1 = N₀) (hN_R1R2 : N_R1R2 = N₀)
    (hN_R2D1 : N_R2D1 = N₀) (hN_S2D1 : N_S2D1 = N₀) :
    equivSNR P_S1 P_S2 P_R1 P_R2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
        N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 =
      equivSNRIID P N₀ (Complex.normSq h) :=
  equivSNR_eq_iid hP_S1 hP_S2 hP_R1 hP_R2
    (congrArg Complex.normSq hh_S1R1) (congrArg Complex.normSq hh_S2R1)
    (congrArg Complex.normSq hh_R1R2) (congrArg Complex.normSq hh_R2D1)
    (congrArg Complex.normSq hh_S2D1) hN_S1R1 hN_S2R1 hN_R1R2 hN_R2D1 hN_S2D1

/-- Nonnegativity of the general equivalent instantaneous SNR for nonnegative transmit powers and
nonnegative noise variances. -/
theorem equivSNR_nonneg
    {P_S1 P_S2 P_R1 P_R2 : ℝ}
    (hP_S1 : 0 ≤ P_S1) (hP_S2 : 0 ≤ P_S2) (hP_R1 : 0 ≤ P_R1) (hP_R2 : 0 ≤ P_R2)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : ℂ)
    {N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 : ℝ}
    (hN_S1R1 : 0 ≤ N_S1R1) (hN_S2R1 : 0 ≤ N_S2R1) (hN_R1R2 : 0 ≤ N_R1R2)
    (hN_R2D1 : 0 ≤ N_R2D1) (hN_S2D1 : 0 ≤ N_S2D1) :
    0 ≤ equivSNR P_S1 P_S2 P_R1 P_R2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
      N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 := by
  rw [equivSNR_def]
  have h1 : 0 ≤ Complex.normSq h_S1R1 := Complex.normSq_nonneg _
  have h2 : 0 ≤ Complex.normSq h_S2R1 := Complex.normSq_nonneg _
  have h3 : 0 ≤ Complex.normSq h_R1R2 := Complex.normSq_nonneg _
  have h4 : 0 ≤ Complex.normSq h_R2D1 := Complex.normSq_nonneg _
  have h5 : 0 ≤ Complex.normSq h_S2D1 := Complex.normSq_nonneg _
  positivity

/-- Nonnegativity of `equivSNRIID` for nonnegative transmit power, noise variance, and channel
gain. -/
theorem equivSNRIID_nonneg {P N₀ hNormSq : ℝ}
    (hP : 0 ≤ P) (hN₀ : 0 ≤ N₀) (hh : 0 ≤ hNormSq) :
    0 ≤ equivSNRIID P N₀ hNormSq := by
  rw [equivSNRIID_def]
  positivity

@[simp]
theorem equivSNRIID_zero_power (N₀ hNormSq : ℝ) :
    equivSNRIID 0 N₀ hNormSq = 0 := by
  simp [equivSNRIID_def]

@[simp]
theorem equivSNRIID_zero_gain (P N₀ : ℝ) :
    equivSNRIID P N₀ 0 = 0 := by
  simp [equivSNRIID_def]

theorem equivSNRIID_one_one_one : equivSNRIID 1 1 1 = 3 / 5 := by
  rw [equivSNRIID_def]
  norm_num

/-- Strict monotonicity of `equivSNRIID P N₀` in the squared channel magnitude `hNormSq ≥ 0`
whenever `0 < P` and `0 < N₀`. -/
theorem strictMonoOn_equivSNRIID {P N₀ : ℝ} (hP : 0 < P) (hN₀ : 0 < N₀) :
    StrictMonoOn (equivSNRIID P N₀) (Set.Ici 0) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  have hg₁_nonneg : 0 ≤ g₁ := hg₁
  have hg₂_nonneg : 0 ≤ g₂ := hg₂
  set u₁ : ℝ := P * g₁
  set u₂ : ℝ := P * g₂
  have hu₁ : 0 ≤ u₁ := mul_nonneg hP.le hg₁_nonneg
  have hu₂ : 0 ≤ u₂ := mul_nonneg hP.le hg₂_nonneg
  have hu_lt : u₁ < u₂ := mul_lt_mul_of_pos_left hlt hP
  have hd₁ : 0 < N₀ * (2 + u₁ + 2 * u₁ ^ 2) := by positivity
  have hd₂ : 0 < N₀ * (2 + u₂ + 2 * u₂ ^ 2) := by positivity
  rw [equivSNRIID_def, equivSNRIID_def]
  have hrew₁ :
      P * g₁ * (1 + 2 * P ^ 2 * g₁ ^ 2) / (N₀ * (2 + P * g₁ + 2 * P ^ 2 * g₁ ^ 2)) =
        u₁ * (1 + 2 * u₁ ^ 2) / (N₀ * (2 + u₁ + 2 * u₁ ^ 2)) := by
    simp only [u₁]; congr 1 <;> ring
  have hrew₂ :
      P * g₂ * (1 + 2 * P ^ 2 * g₂ ^ 2) / (N₀ * (2 + P * g₂ + 2 * P ^ 2 * g₂ ^ 2)) =
        u₂ * (1 + 2 * u₂ ^ 2) / (N₀ * (2 + u₂ + 2 * u₂ ^ 2)) := by
    simp only [u₂]; congr 1 <;> ring
  rw [hrew₁, hrew₂, div_lt_div_iff₀ hd₁ hd₂]
  have hdiff : 0 < u₂ - u₁ := sub_pos.mpr hu_lt
  have hpos :
      0 < N₀ * (u₂ - u₁) *
        (2 + 4 * u₁ ^ 2 + 2 * u₁ * u₂ + 4 * u₂ ^ 2 +
          2 * u₁ ^ 2 * u₂ + 2 * u₁ * u₂ ^ 2 + 4 * u₁ ^ 2 * u₂ ^ 2) := by positivity
  linarith [show
    u₂ * (1 + 2 * u₂ ^ 2) * (N₀ * (2 + u₁ + 2 * u₁ ^ 2)) -
      u₁ * (1 + 2 * u₁ ^ 2) * (N₀ * (2 + u₂ + 2 * u₂ ^ 2)) =
    N₀ * (u₂ - u₁) *
      (2 + 4 * u₁ ^ 2 + 2 * u₁ * u₂ + 4 * u₂ ^ 2 +
        2 * u₁ ^ 2 * u₂ + 2 * u₁ * u₂ ^ 2 + 4 * u₁ ^ 2 * u₂ ^ 2) by ring]

/-- Global single-link SNR upper bound `equivSNRIID P N₀ hNormSq ≤ P * hNormSq / N₀`. -/
theorem equivSNRIID_le_snr {P N₀ hNormSq : ℝ}
    (hP : 0 ≤ P) (hN₀ : 0 < N₀) (hh : 0 ≤ hNormSq) :
    equivSNRIID P N₀ hNormSq ≤ P * hNormSq / N₀ := by
  rw [equivSNRIID_def]
  have hu : 0 ≤ P * hNormSq := mul_nonneg hP hh
  rw [div_le_div_iff₀ (by positivity) hN₀]
  have hnonneg : 0 ≤ N₀ * (P * hNormSq) * (1 + P * hNormSq) := by positivity
  linarith [show
    P * hNormSq * (N₀ * (2 + P * hNormSq + 2 * P ^ 2 * hNormSq ^ 2)) -
      P * hNormSq * (1 + 2 * P ^ 2 * hNormSq ^ 2) * N₀ =
    N₀ * (P * hNormSq) * (1 + P * hNormSq) by ring]

/-- Strict single-link SNR upper bound `equivSNRIID P N₀ hNormSq < P * hNormSq / N₀` when `P`,
`N₀`, and `hNormSq` are strictly positive. -/
theorem equivSNRIID_lt_snr {P N₀ hNormSq : ℝ}
    (hP : 0 < P) (hN₀ : 0 < N₀) (hh : 0 < hNormSq) :
    equivSNRIID P N₀ hNormSq < P * hNormSq / N₀ := by
  rw [equivSNRIID_def]
  have hu : 0 < P * hNormSq := mul_pos hP hh
  rw [div_lt_div_iff₀ (by positivity) hN₀]
  have hpos : 0 < N₀ * (P * hNormSq) * (1 + P * hNormSq) := by positivity
  linarith [show
    P * hNormSq * (N₀ * (2 + P * hNormSq + 2 * P ^ 2 * hNormSq ^ 2)) -
      P * hNormSq * (1 + 2 * P ^ 2 * hNormSq ^ 2) * N₀ =
    N₀ * (P * hNormSq) * (1 + P * hNormSq) by ring]

/-- High-SNR asymptotic gap bound: for all `P ≥ 0`, `N₀ > 0`, and `hNormSq ≥ 0`, the equivalent
SNR lies within `1 / N₀` below the single-link SNR `P * hNormSq / N₀`. -/
theorem snr_sub_inv_le_equivSNRIID {P N₀ hNormSq : ℝ}
    (hP : 0 ≤ P) (hN₀ : 0 < N₀) (hh : 0 ≤ hNormSq) :
    P * hNormSq / N₀ - 1 / N₀ ≤ equivSNRIID P N₀ hNormSq := by
  rw [equivSNRIID_def, ← sub_div]
  have hu : 0 ≤ P * hNormSq := mul_nonneg hP hh
  rw [div_le_div_iff₀ hN₀ (by positivity)]
  have hnonneg : 0 ≤ N₀ * (2 + (P * hNormSq) ^ 2) := by positivity
  linarith [show
    P * hNormSq * (1 + 2 * P ^ 2 * hNormSq ^ 2) * N₀ -
      (P * hNormSq - 1) * (N₀ * (2 + P * hNormSq + 2 * P ^ 2 * hNormSq ^ 2)) =
    N₀ * (2 + (P * hNormSq) ^ 2) by ring]

/-- High-SNR linear lower bound: whenever `1 ≤ P * hNormSq` and `0 < N₀`, `equivSNRIID` is at
least half of the single-link SNR `P * hNormSq / N₀`. -/
theorem equivSNRIID_high_snr_lower {P N₀ hNormSq : ℝ}
    (hN₀ : 0 < N₀) (hSNR : 1 ≤ P * hNormSq) :
    P * hNormSq / (2 * N₀) ≤ equivSNRIID P N₀ hNormSq := by
  rw [equivSNRIID_def]
  have hu : 0 ≤ P * hNormSq := by linarith
  have h2u : 0 ≤ 2 * (P * hNormSq) - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnonneg : 0 ≤ N₀ * (P * hNormSq) ^ 2 * (2 * (P * hNormSq) - 1) := by positivity
  linarith [show
    P * hNormSq * (1 + 2 * P ^ 2 * hNormSq ^ 2) * (2 * N₀) -
      P * hNormSq * (N₀ * (2 + P * hNormSq + 2 * P ^ 2 * hNormSq ^ 2)) =
    N₀ * (P * hNormSq) ^ 2 * (2 * (P * hNormSq) - 1) by ring]

/-- Global low-SNR lower bound
`P * hNormSq / (N₀ * (2 + P * hNormSq)) ≤ equivSNRIID P N₀ hNormSq`. -/
theorem equivSNRIID_low_snr_lower {P N₀ hNormSq : ℝ}
    (hP : 0 ≤ P) (hN₀ : 0 < N₀) (hh : 0 ≤ hNormSq) :
    P * hNormSq / (N₀ * (2 + P * hNormSq)) ≤ equivSNRIID P N₀ hNormSq := by
  rw [equivSNRIID_def]
  have hu : 0 ≤ P * hNormSq := mul_nonneg hP hh
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnonneg : 0 ≤ 2 * N₀ * (P * hNormSq) ^ 3 * (1 + P * hNormSq) := by positivity
  linarith [show
    P * hNormSq * (1 + 2 * P ^ 2 * hNormSq ^ 2) * (N₀ * (2 + P * hNormSq)) -
      P * hNormSq * (N₀ * (2 + P * hNormSq + 2 * P ^ 2 * hNormSq ^ 2)) =
    2 * N₀ * (P * hNormSq) ^ 3 * (1 + P * hNormSq) by ring]

/-- Low-SNR upper bound: for `0 ≤ P * hNormSq ≤ 1 / 2` and `0 < N₀`, `equivSNRIID` is bounded
above by `P * hNormSq / (2 * N₀)`. -/
theorem equivSNRIID_low_snr_le_half_snr {P N₀ hNormSq : ℝ}
    (hP : 0 ≤ P) (hN₀ : 0 < N₀) (hh : 0 ≤ hNormSq) (hSNR : P * hNormSq ≤ 1 / 2) :
    equivSNRIID P N₀ hNormSq ≤ P * hNormSq / (2 * N₀) := by
  rw [equivSNRIID_def]
  have hu : 0 ≤ P * hNormSq := mul_nonneg hP hh
  have hrem : 0 ≤ 1 - 2 * (P * hNormSq) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hnonneg : 0 ≤ N₀ * (P * hNormSq) ^ 2 * (1 - 2 * (P * hNormSq)) := by positivity
  linarith [show
    P * hNormSq * (N₀ * (2 + P * hNormSq + 2 * P ^ 2 * hNormSq ^ 2)) -
      P * hNormSq * (1 + 2 * P ^ 2 * hNormSq ^ 2) * (2 * N₀) =
    N₀ * (P * hNormSq) ^ 2 * (1 - 2 * (P * hNormSq)) by ring]

/-- Two-sided low-SNR sandwich bound: for `0 ≤ P * hNormSq ≤ 1` and `0 < N₀`,
`P * hNormSq / (3 * N₀) ≤ equivSNRIID P N₀ hNormSq ≤ P * hNormSq / N₀`. -/
theorem equivSNRIID_low_snr_bounds {P N₀ hNormSq : ℝ}
    (hP : 0 ≤ P) (hN₀ : 0 < N₀) (hh : 0 ≤ hNormSq) (hSNR : P * hNormSq ≤ 1) :
    P * hNormSq / (3 * N₀) ≤ equivSNRIID P N₀ hNormSq ∧
      equivSNRIID P N₀ hNormSq ≤ P * hNormSq / N₀ := by
  refine ⟨?_, equivSNRIID_le_snr hP hN₀ hh⟩
  have hu : 0 ≤ P * hNormSq := mul_nonneg hP hh
  have hrem : 0 ≤ 1 - P * hNormSq := by linarith
  have hstep : P * hNormSq / (3 * N₀) ≤ P * hNormSq / (N₀ * (2 + P * hNormSq)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnonneg : 0 ≤ N₀ * (P * hNormSq) * (1 - P * hNormSq) := by positivity
    linarith [show
      P * hNormSq * (3 * N₀) - P * hNormSq * (N₀ * (2 + P * hNormSq)) =
        N₀ * (P * hNormSq) * (1 - P * hNormSq) by ring]
  exact le_trans hstep (equivSNRIID_low_snr_lower hP hN₀ hh)

/-- General link-SNR sum upper bound on `equivSNR` for arbitrary nonnegative powers and positive
noise variances. -/
theorem equivSNR_le_sum_link_snr
    {P_S1 P_S2 P_R1 P_R2 : ℝ}
    (hP_S1 : 0 ≤ P_S1) (hP_S2 : 0 ≤ P_S2) (hP_R1 : 0 ≤ P_R1) (hP_R2 : 0 ≤ P_R2)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : ℂ)
    {N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 : ℝ}
    (hN_S1R1 : 0 < N_S1R1) (hN_S2R1 : 0 < N_S2R1) (hN_R1R2 : 0 < N_R1R2)
    (hN_R2D1 : 0 < N_R2D1) (hN_S2D1 : 0 < N_S2D1) :
    equivSNR P_S1 P_S2 P_R1 P_R2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
        N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 ≤
      P_S2 * Complex.normSq h_S2D1 / N_S2D1 +
        P_S1 * Complex.normSq h_S1R1 / N_S1R1 +
        P_S2 * Complex.normSq h_S2R1 / N_S2R1 := by
  rw [equivSNR_def]
  set g1 : ℝ := Complex.normSq h_S1R1
  set g2 : ℝ := Complex.normSq h_S2R1
  set g12 : ℝ := Complex.normSq h_R1R2
  set g21 : ℝ := Complex.normSq h_R2D1
  set gd : ℝ := Complex.normSq h_S2D1
  have hg1 : 0 ≤ g1 := Complex.normSq_nonneg _
  have hg2 : 0 ≤ g2 := Complex.normSq_nonneg _
  have hg12 : 0 ≤ g12 := Complex.normSq_nonneg _
  have hg21 : 0 ≤ g21 := Complex.normSq_nonneg _
  have hgd : 0 ≤ gd := Complex.normSq_nonneg _
  set A : ℝ := P_R1 * P_R2 * g12 * g21
  have hA : 0 ≤ A := by positivity
  set D : ℝ := N_S2D1 + N_R2D1 + P_R2 * g21 * N_R1R2 + A * (N_S1R1 + N_S2R1)
  have hD : 0 < D := by positivity
  have h1 : P_S2 * gd / D ≤ P_S2 * gd / N_S2D1 := by
    rw [div_le_div_iff₀ hD hN_S2D1]
    have hD_ge : N_S2D1 ≤ D := by
      have : 0 ≤ N_R2D1 + P_R2 * g21 * N_R1R2 + A * (N_S1R1 + N_S2R1) := by positivity
      linarith
    exact mul_le_mul_of_nonneg_left hD_ge (mul_nonneg hP_S2 hgd)
  have hrel : ∀ {P_k g_k N_k : ℝ}, 0 ≤ P_k → 0 ≤ g_k → 0 < N_k → A * N_k ≤ D →
      A * (P_k * g_k) / D ≤ P_k * g_k / N_k := by
    intro P_k g_k N_k hPk hgk hNk hle
    rw [div_le_div_iff₀ hD hNk]
    calc
      A * (P_k * g_k) * N_k = (P_k * g_k) * (A * N_k) := by ring
      _ ≤ (P_k * g_k) * D := mul_le_mul_of_nonneg_left hle (mul_nonneg hPk hgk)
  have h2 : A * (P_S1 * g1) / D ≤ P_S1 * g1 / N_S1R1 :=
    hrel hP_S1 hg1 hN_S1R1 (by
      have : 0 ≤ N_S2D1 + N_R2D1 + P_R2 * g21 * N_R1R2 + A * N_S2R1 := by positivity
      linarith [show D = N_S2D1 + N_R2D1 + P_R2 * g21 * N_R1R2 + A * N_S1R1 + A * N_S2R1 by ring])
  have h3 : A * (P_S2 * g2) / D ≤ P_S2 * g2 / N_S2R1 :=
    hrel hP_S2 hg2 hN_S2R1 (by
      have : 0 ≤ N_S2D1 + N_R2D1 + P_R2 * g21 * N_R1R2 + A * N_S1R1 := by positivity
      linarith [show D = N_S2D1 + N_R2D1 + P_R2 * g21 * N_R1R2 + A * N_S1R1 + A * N_S2R1 by ring])
  have hsplit :
      (P_S2 * gd + A * (P_S1 * g1 + P_S2 * g2)) / D =
        P_S2 * gd / D + A * (P_S1 * g1) / D + A * (P_S2 * g2) / D := by
    ring
  linarith

/-- Simulated end-to-end outage probability for destination `D_1` at target spectral efficiency
`R_t` (in bps/Hz), defined as the probability that the equivalent instantaneous SNR falls below
`2 ^ R_t - 1`. -/
def simOutageProb {Ω : Type*} [MeasureSpace Ω]
    (P_S1 P_S2 P_R1 P_R2 : ℝ)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : Ω → ℂ)
    (N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 R_t : ℝ) : ℝ :=
  (ℙ : Measure Ω).real {ω |
    equivSNR P_S1 P_S2 P_R1 P_R2
      (h_S1R1 ω) (h_S2R1 ω) (h_R1R2 ω) (h_R2D1 ω) (h_S2D1 ω)
      N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 < (2 : ℝ) ^ R_t - 1}

/-- Simplified simulated end-to-end outage probability for destination `D_1` at target spectral
efficiency `R_t` under equal transmit powers `P`, common noise variance `N₀`, and common channel
coefficient `h`. -/
def simOutageProbIID {Ω : Type*} [MeasureSpace Ω]
    (P N₀ : ℝ) (h : Ω → ℂ) (R_t : ℝ) : ℝ :=
  (ℙ : Measure Ω).real {ω | equivSNRIID P N₀ (Complex.normSq (h ω)) < (2 : ℝ) ^ R_t - 1}

theorem simOutageProb_def {Ω : Type*} [MeasureSpace Ω]
    (P_S1 P_S2 P_R1 P_R2 : ℝ)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : Ω → ℂ)
    (N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 R_t : ℝ) :
    simOutageProb P_S1 P_S2 P_R1 P_R2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
      N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 R_t =
    (ℙ : Measure Ω).real {ω |
      equivSNR P_S1 P_S2 P_R1 P_R2
        (h_S1R1 ω) (h_S2R1 ω) (h_R1R2 ω) (h_R2D1 ω) (h_S2D1 ω)
        N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 < (2 : ℝ) ^ R_t - 1} := rfl

theorem simOutageProbIID_def {Ω : Type*} [MeasureSpace Ω]
    (P N₀ : ℝ) (h : Ω → ℂ) (R_t : ℝ) :
    simOutageProbIID P N₀ h R_t =
      (ℙ : Measure Ω).real {ω | equivSNRIID P N₀ (Complex.normSq (h ω)) < (2 : ℝ) ^ R_t - 1} := rfl

/-- Reduction of `simOutageProb` to `simOutageProbIID` when link transmit powers, noise
variances, and pointwise squared channel magnitudes coincide. -/
theorem simOutageProb_eq_iid_of_normSq_eq {Ω : Type*} [MeasureSpace Ω]
    {P_S1 P_S2 P_R1 P_R2 P : ℝ}
    {h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 h : Ω → ℂ}
    {N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 N₀ : ℝ}
    (hP_S1 : P_S1 = P) (hP_S2 : P_S2 = P) (hP_R1 : P_R1 = P) (hP_R2 : P_R2 = P)
    (hh_S1R1 : ∀ ω, Complex.normSq (h_S1R1 ω) = Complex.normSq (h ω))
    (hh_S2R1 : ∀ ω, Complex.normSq (h_S2R1 ω) = Complex.normSq (h ω))
    (hh_R1R2 : ∀ ω, Complex.normSq (h_R1R2 ω) = Complex.normSq (h ω))
    (hh_R2D1 : ∀ ω, Complex.normSq (h_R2D1 ω) = Complex.normSq (h ω))
    (hh_S2D1 : ∀ ω, Complex.normSq (h_S2D1 ω) = Complex.normSq (h ω))
    (hN_S1R1 : N_S1R1 = N₀) (hN_S2R1 : N_S2R1 = N₀) (hN_R1R2 : N_R1R2 = N₀)
    (hN_R2D1 : N_R2D1 = N₀) (hN_S2D1 : N_S2D1 = N₀)
    (R_t : ℝ) :
    simOutageProb P_S1 P_S2 P_R1 P_R2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
        N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 R_t =
      simOutageProbIID P N₀ h R_t := by
  rw [simOutageProb_def, simOutageProbIID_def]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  rw [equivSNR_eq_iid hP_S1 hP_S2 hP_R1 hP_R2
    (hh_S1R1 ω) (hh_S2R1 ω) (hh_R1R2 ω) (hh_R2D1 ω) (hh_S2D1 ω)
    hN_S1R1 hN_S2R1 hN_R1R2 hN_R2D1 hN_S2D1]

/-- Reduction of `simOutageProb` to `simOutageProbIID` when link transmit powers, noise
variances, and pointwise channel magnitudes `‖h_ij ω‖ = ‖h ω‖` coincide. -/
theorem simOutageProb_eq_iid {Ω : Type*} [MeasureSpace Ω]
    {P_S1 P_S2 P_R1 P_R2 P : ℝ}
    {h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 h : Ω → ℂ}
    {N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 N₀ : ℝ}
    (hP_S1 : P_S1 = P) (hP_S2 : P_S2 = P) (hP_R1 : P_R1 = P) (hP_R2 : P_R2 = P)
    (hh_S1R1 : ∀ ω, ‖h_S1R1 ω‖ = ‖h ω‖)
    (hh_S2R1 : ∀ ω, ‖h_S2R1 ω‖ = ‖h ω‖)
    (hh_R1R2 : ∀ ω, ‖h_R1R2 ω‖ = ‖h ω‖)
    (hh_R2D1 : ∀ ω, ‖h_R2D1 ω‖ = ‖h ω‖)
    (hh_S2D1 : ∀ ω, ‖h_S2D1 ω‖ = ‖h ω‖)
    (hN_S1R1 : N_S1R1 = N₀) (hN_S2R1 : N_S2R1 = N₀) (hN_R1R2 : N_R1R2 = N₀)
    (hN_R2D1 : N_R2D1 = N₀) (hN_S2D1 : N_S2D1 = N₀)
    (R_t : ℝ) :
    simOutageProb P_S1 P_S2 P_R1 P_R2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
        N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 R_t =
      simOutageProbIID P N₀ h R_t := by
  have hsq : ∀ {z₁ z₂ : ℂ}, ‖z₁‖ = ‖z₂‖ → Complex.normSq z₁ = Complex.normSq z₂ := by
    intro z₁ z₂ hz
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hz]
  exact simOutageProb_eq_iid_of_normSq_eq hP_S1 hP_S2 hP_R1 hP_R2
    (fun ω ↦ hsq (hh_S1R1 ω)) (fun ω ↦ hsq (hh_S2R1 ω))
    (fun ω ↦ hsq (hh_R1R2 ω)) (fun ω ↦ hsq (hh_R2D1 ω))
    (fun ω ↦ hsq (hh_S2D1 ω)) hN_S1R1 hN_S2R1 hN_R1R2 hN_R2D1 hN_S2D1 R_t

/-- Reduction of `simOutageProb` to `simOutageProbIID` when link transmit powers, noise
variances, and channel random variables `h_ij = h` coincide pointwise. -/
theorem simOutageProb_eq_iid_of_eq {Ω : Type*} [MeasureSpace Ω]
    {P_S1 P_S2 P_R1 P_R2 P : ℝ}
    {h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 h : Ω → ℂ}
    {N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 N₀ : ℝ}
    (hP_S1 : P_S1 = P) (hP_S2 : P_S2 = P) (hP_R1 : P_R1 = P) (hP_R2 : P_R2 = P)
    (hh_S1R1 : ∀ ω, h_S1R1 ω = h ω) (hh_S2R1 : ∀ ω, h_S2R1 ω = h ω)
    (hh_R1R2 : ∀ ω, h_R1R2 ω = h ω) (hh_R2D1 : ∀ ω, h_R2D1 ω = h ω)
    (hh_S2D1 : ∀ ω, h_S2D1 ω = h ω)
    (hN_S1R1 : N_S1R1 = N₀) (hN_S2R1 : N_S2R1 = N₀) (hN_R1R2 : N_R1R2 = N₀)
    (hN_R2D1 : N_R2D1 = N₀) (hN_S2D1 : N_S2D1 = N₀)
    (R_t : ℝ) :
    simOutageProb P_S1 P_S2 P_R1 P_R2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
        N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 R_t =
      simOutageProbIID P N₀ h R_t :=
  simOutageProb_eq_iid_of_normSq_eq hP_S1 hP_S2 hP_R1 hP_R2
    (fun ω ↦ congrArg Complex.normSq (hh_S1R1 ω))
    (fun ω ↦ congrArg Complex.normSq (hh_S2R1 ω))
    (fun ω ↦ congrArg Complex.normSq (hh_R1R2 ω))
    (fun ω ↦ congrArg Complex.normSq (hh_R2D1 ω))
    (fun ω ↦ congrArg Complex.normSq (hh_S2D1 ω))
    hN_S1R1 hN_S2R1 hN_R1R2 hN_R2D1 hN_S2D1 R_t

theorem simOutageProb_nonneg {Ω : Type*} [MeasureSpace Ω]
    (P_S1 P_S2 P_R1 P_R2 : ℝ)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : Ω → ℂ)
    (N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 R_t : ℝ) :
    0 ≤ simOutageProb P_S1 P_S2 P_R1 P_R2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
      N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 R_t :=
  measureReal_nonneg

theorem simOutageProbIID_nonneg {Ω : Type*} [MeasureSpace Ω]
    (P N₀ : ℝ) (h : Ω → ℂ) (R_t : ℝ) :
    0 ≤ simOutageProbIID P N₀ h R_t :=
  measureReal_nonneg

theorem simOutageProb_le_one {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (P_S1 P_S2 P_R1 P_R2 : ℝ)
    (h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1 : Ω → ℂ)
    (N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 R_t : ℝ) :
    simOutageProb P_S1 P_S2 P_R1 P_R2 h_S1R1 h_S2R1 h_R1R2 h_R2D1 h_S2D1
      N_S1R1 N_S2R1 N_R1R2 N_R2D1 N_S2D1 R_t ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem simOutageProbIID_le_one {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)]
    (P N₀ : ℝ) (h : Ω → ℂ) (R_t : ℝ) :
    simOutageProbIID P N₀ h R_t ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Monotonicity of `simOutageProbIID` with respect to the target spectral efficiency `R_t`. -/
theorem simOutageProbIID_mono_rate {Ω : Type*} [MeasureSpace Ω]
    [IsFiniteMeasure (ℙ : Measure Ω)]
    (P N₀ : ℝ) (h : Ω → ℂ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    simOutageProbIID P N₀ h R₁ ≤ simOutageProbIID P N₀ h R₂ := by
  rw [simOutageProbIID_def, simOutageProbIID_def]
  refine measureReal_mono ?_
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hpow : (2 : ℝ) ^ R₁ ≤ (2 : ℝ) ^ R₂ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hR
  linarith

/-- For nonpositive target spectral efficiency `R_t ≤ 0`, the outage threshold `2 ^ R_t - 1` is
nonpositive, so `simOutageProbIID` vanishes identically whenever `0 ≤ P` and `0 ≤ N₀`. -/
theorem simOutageProbIID_eq_zero_of_rate_nonpos {Ω : Type*} [MeasureSpace Ω]
    {P N₀ : ℝ} (hP : 0 ≤ P) (hN₀ : 0 ≤ N₀) (h : Ω → ℂ) {R_t : ℝ} (hR : R_t ≤ 0) :
    simOutageProbIID P N₀ h R_t = 0 := by
  rw [simOutageProbIID_def]
  have hempty : {ω | equivSNRIID P N₀ (Complex.normSq (h ω)) < (2 : ℝ) ^ R_t - 1} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    have hpow : (2 : ℝ) ^ R_t ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hR
    have hsnr : 0 ≤ equivSNRIID P N₀ (Complex.normSq (h ω)) :=
      equivSNRIID_nonneg hP hN₀ (Complex.normSq_nonneg _)
    linarith
  rw [hempty, measureReal_empty]

end Papers.arxiv_2406_08781

end

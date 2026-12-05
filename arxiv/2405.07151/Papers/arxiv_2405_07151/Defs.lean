module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sina Eghbal, Badri N. Vellambi, Lawrence
   Ong, Parastoo Sadeghi, "Group Complete-$\{s\}$ Pliable Index Coding", arXiv:2405.07151 (v1),
   https://arxiv.org/abs/2405.07151v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Digraph.Basic

/-!
# Problem Formulation and Digraph Foundations for Group Complete-`{s}` Pliable Index Coding

This module formalizes the foundational objects, carriers, and invariants of the $g$-group
complete-$\{s\}$ pliable index coding ($\mathrm{PICOD}(t)$) problem over finite fields under
standard Lean axioms (`arXiv:2405.07151v1`, Sections II and III):

1. **Message groupings, receivers, and side information** (`msgGroup`, `mkMsg`, `groupMessages`,
   `Receiver`, `sideInfoMessages`): partition of $mg$ messages into $m$ disjoint groups of $g$
   messages each, the $\binom{m}{s}$ receivers possessing $s$ groups as side information, and the
   parameter feasibility equivalence $s \in \llbracket \lfloor (mg - t)/g \rfloor \rrbracket \iff
   1 \le s \le m \land t \le g(m - s)$ when $1 \le g$ and $t \le mg$.
2. **Decoding choices, pliable index codes, broadcast codes, and optimal rates**
   (`IsGenDecodingChoice`, `IsDecodingChoice`, `PliableIndexCode`, `PliableIndexCode.rate`,
   `achievableRates`, `optimalRate`, `PliableIndexCode.IsBroadcastCode`,
   `broadcastAchievableRates`, `optimalBroadcastRate`).
3. **Digraph representation and MAIS converse bound** (`NodeRep`, `picodDigraph`,
   `IsDistinctLabelAcyclic`, `maisSize`, `IsMAIS`, `maisSize_le_rate`): directed graph $G_D$ on
   $t \binom{m}{s}$ node representations $(r, j)$, maximum acyclic induced subgraphs with distinct
   message labels, and the zero-error converse bound $|\mathrm{MAIS}(G_D)| \le R_C$.
4. **DAG layering and group presence predicates** (`nodeLayer`, `layerNodes`,
   `IsGroupFullyPresentInLayer`, `IsGroupPartiallyPresentInLayer`, `IsGroupAbsentInLayer`,
   `IsLayerPerfectlyCovered`, `IsGroupFullyPresent`, `IsGroupPartiallyPresent`, `IsGroupAbsent`,
   `absentGroupCount`).
5. **Receiver emulation and emulation closure** (`CanEmulate`, `emulatedKnown`,
   `emulatedDecoded`, `emulationClosure`).

## Main declarations

- `Papers.arxiv_2405_07151.msgGroup`, `Papers.arxiv_2405_07151.groupMessages`
- `Papers.arxiv_2405_07151.Receiver`, `Papers.arxiv_2405_07151.sideInfoMessages`
- `Papers.arxiv_2405_07151.IsDecodingChoice`, `Papers.arxiv_2405_07151.IsGenDecodingChoice`
- `Papers.arxiv_2405_07151.PliableIndexCode`, `Papers.arxiv_2405_07151.optimalRate`
- `Papers.arxiv_2405_07151.PliableIndexCode.IsBroadcastCode`,
  `Papers.arxiv_2405_07151.optimalBroadcastRate`
- `Papers.arxiv_2405_07151.NodeRep`, `Papers.arxiv_2405_07151.picodDigraph`,
  `Papers.arxiv_2405_07151.IsDistinctLabelAcyclic`, `Papers.arxiv_2405_07151.maisSize`,
  `Papers.arxiv_2405_07151.IsMAIS`, `Papers.arxiv_2405_07151.maisSize_le_rate`
- `Papers.arxiv_2405_07151.nodeLayer`, `Papers.arxiv_2405_07151.layerNodes`,
  `Papers.arxiv_2405_07151.absentGroupCount`
- `Papers.arxiv_2405_07151.CanEmulate`, `Papers.arxiv_2405_07151.emulatedKnown`,
  `Papers.arxiv_2405_07151.emulatedDecoded`, `Papers.arxiv_2405_07151.emulationClosure`

## Source correspondence

- `main.tex` (`arXiv:2405.07151v1`):
  - Section II (`\label{sec:probform}`, lines 157--192): message groups $\mathcal{G}_i$, receivers
    $\mathfrak{R}$, side information $\mathcal{M}_r$, decoding choices $\mathcal{D}$, generalized
    decoding choices, pliable index codes $C = (\mathbb{E}, \{\mathbb{D}_r\})$, rate $R_C = \ell/L$,
    and optimal broadcast rate $R^*(m,s,g,t)$.
  - Section III (`\label{sec:notation}`, lines 193--212, 266--269): digraph $G_{\mathcal{D}}$
    (Rules R1--R2), emulation, $\mathrm{MAIS}(G_{\mathcal{D}})$ with distinct message labels,
    layers $\mathcal{L}_i$ (Rules R1$'$--R3$'$), group presence predicates, and emulation closure
    $\overline{\mathcal{D}}$.
  - Section IV (`\label{thm:restrictedconverse}`, lines 364--366): broadcast code family
    $\mathcal{C}_{m,s,g,t}$ and restricted optimal rate $R'(m,s,g,t)$.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Corollary 4 in `IncrementMAIS.lean`).
-/

public section

namespace Papers.arxiv_2405_07151

open Finset Function

/-! ### 1. Message groups, receivers, and side information -/

/-- The group index `i ∈ Fin m` containing message `j ∈ Fin (m * g)`, defined by `j.val / g`. -/
def msgGroup {m g : ℕ} (j : Fin (m * g)) : Fin m :=
  ⟨j.1 / g, Nat.div_lt_of_lt_mul (mul_comm m g ▸ j.2)⟩

theorem msgGroup_def {m g : ℕ} (j : Fin (m * g)) :
    msgGroup j = ⟨j.1 / g, Nat.div_lt_of_lt_mul (mul_comm m g ▸ j.2)⟩ := by
  unfold msgGroup; rfl

@[simp]
theorem val_msgGroup {m g : ℕ} (j : Fin (m * g)) : (msgGroup j).1 = j.1 / g := by
  unfold msgGroup; rfl

/-- The message index in `Fin (m * g)` corresponding to group `i : Fin m` and within-group offset
`u : Fin g`. -/
def mkMsg {m g : ℕ} (i : Fin m) (u : Fin g) : Fin (m * g) :=
  ⟨i.1 * g + u.1, by
    calc i.1 * g + u.1 < i.1 * g + g := Nat.add_lt_add_left u.2 _
      _ = (i.1 + 1) * g := by ring
      _ ≤ m * g := Nat.mul_le_mul_right g (Nat.succ_le_of_lt i.2)⟩

theorem mkMsg_def {m g : ℕ} (i : Fin m) (u : Fin g) :
    (mkMsg i u).1 = i.1 * g + u.1 := by
  unfold mkMsg; rfl

@[simp]
theorem val_mkMsg {m g : ℕ} (i : Fin m) (u : Fin g) : (mkMsg i u).1 = i.1 * g + u.1 := by
  unfold mkMsg; rfl

/-- Canonical equivalence between `(group, offset)` pairs `Fin m × Fin g` and `Fin (m * g)`. -/
def mkMsgEquiv (m g : ℕ) : Fin m × Fin g ≃ Fin (m * g) where
  toFun p := mkMsg p.1 p.2
  invFun j :=
    have hg : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
      have hj : j.1 < m * 0 := h0 ▸ j.2
      omega
    (msgGroup j, ⟨j.1 % g, Nat.mod_lt _ hg⟩)
  left_inv := fun ⟨i, u⟩ ↦ by
    have hg : 0 < g := u.pos
    ext
    · change (i.1 * g + u.1) / g = i.1
      rw [mul_comm, Nat.mul_add_div hg, Nat.div_eq_of_lt u.2, add_zero]
    · change (i.1 * g + u.1) % g = u.1
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
  right_inv j := by
    ext
    change j.1 / g * g + j.1 % g = j.1
    rw [mul_comm]
    exact Nat.div_add_mod j.1 g

@[simp]
theorem mkMsgEquiv_apply (m g : ℕ) (p : Fin m × Fin g) :
    mkMsgEquiv m g p = mkMsg p.1 p.2 := by
  unfold mkMsgEquiv; rfl

@[simp]
theorem msgGroup_mkMsg {m g : ℕ} (i : Fin m) (u : Fin g) :
    msgGroup (mkMsg i u) = i :=
  congrArg Prod.fst ((mkMsgEquiv m g).left_inv (i, u))

theorem mkMsg_injective {m g : ℕ} : Injective (fun p : Fin m × Fin g ↦ mkMsg p.1 p.2) :=
  (mkMsgEquiv m g).injective

@[simp]
theorem mkMsg_inj {m g : ℕ} {i₁ i₂ : Fin m} {u₁ u₂ : Fin g} :
    mkMsg i₁ u₁ = mkMsg i₂ u₂ ↔ i₁ = i₂ ∧ u₁ = u₂ := by
  rw [← Prod.mk.injEq]
  exact (mkMsgEquiv m g).injective.eq_iff (a := (i₁, u₁)) (b := (i₂, u₂))

/-- Message group $\mathcal{G}_i \subseteq \mathrm{Fin}(mg)$ consisting of all $g$ messages in
group `i`. -/
def groupMessages (m g : ℕ) (i : Fin m) : Finset (Fin (m * g)) :=
  univ.filter fun j ↦ msgGroup j = i

theorem groupMessages_def (m g : ℕ) (i : Fin m) :
    groupMessages m g i = univ.filter fun j ↦ msgGroup j = i := by
  unfold groupMessages; rfl

@[simp, grind =]
theorem mem_groupMessages_iff {m g : ℕ} {i : Fin m} {j : Fin (m * g)} :
    j ∈ groupMessages m g i ↔ msgGroup j = i := by
  simp [groupMessages]

theorem groupMessages_eq_image (m g : ℕ) (i : Fin m) :
    groupMessages m g i = univ.image (mkMsg i) := by
  ext j
  simp only [mem_groupMessages_iff, mem_image, mem_univ, true_and]
  refine ⟨fun hij ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ msgGroup_mkMsg i u⟩
  obtain ⟨⟨i', u⟩, hju⟩ := (mkMsgEquiv m g).surjective j
  rw [mkMsgEquiv_apply] at hju
  subst hju
  rw [msgGroup_mkMsg] at hij
  exact ⟨u, hij ▸ rfl⟩

@[simp]
theorem card_groupMessages (m g : ℕ) (i : Fin m) :
    (groupMessages m g i).card = g := by
  rw [groupMessages_eq_image, card_image_of_injective _ fun u₁ u₂ h ↦ (mkMsg_inj.mp h).2,
    card_fin]

theorem disjoint_groupMessages {m g : ℕ} {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) :
    Disjoint (groupMessages m g i₁) (groupMessages m g i₂) := by
  rw [disjoint_left]
  intro j h₁ h₂
  rw [mem_groupMessages_iff] at h₁ h₂
  exact hne (h₁.symm.trans h₂)

@[simp]
theorem biUnion_univ_groupMessages (m g : ℕ) :
    univ.biUnion (groupMessages m g) = univ := by
  ext j
  simp

/-- Equivalence between the standing singleton parameter condition
$s \in \llbracket \lfloor (mg - t)/g \rfloor \rrbracket$ (with $t \le mg$ and $1 \le g$) and
$1 \le s \le m \land t \le g(m - s)$. -/
theorem mem_Icc_div_iff_le_mul_sub {m s g t : ℕ} (hg : 1 ≤ g) (ht : t ≤ m * g) :
    s ∈ Icc 1 ((m * g - t) / g) ↔ 1 ≤ s ∧ s ≤ m ∧ t ≤ g * (m - s) := by
  rw [mem_Icc, Nat.le_div_iff_mul_le hg]
  constructor
  · rintro ⟨hs1, hmul⟩
    have hsm : s ≤ m := by
      have h1 : s * g ≤ m * g := hmul.trans (Nat.sub_le _ _)
      exact Nat.le_of_mul_le_mul_right h1 hg
    refine ⟨hs1, hsm, ?_⟩
    rw [Nat.mul_sub, mul_comm g m, mul_comm g s]
    omega
  · rintro ⟨hs1, hsm, htg⟩
    refine ⟨hs1, ?_⟩
    have hsg : s * g ≤ m * g := Nat.mul_le_mul_right g hsm
    rw [Nat.mul_sub, mul_comm g m, mul_comm g s] at htg
    omega

/-- A receiver in the $g$-group complete-$\{s\}$ $\mathrm{PICOD}(t)$ problem with $m$ groups,
uniquely determined by the set `groups` of $s$ message groups in its side information. -/
@[ext]
structure Receiver (m s : ℕ) where
  /-- The `s`-element set of group indices available as side information. -/
  groups : Finset (Fin m)
  /-- Every receiver possesses exactly `s` groups. -/
  card_groups : groups.card = s
  deriving DecidableEq

scoped[Papers.arxiv_2405_07151] attribute [simp] Receiver.card_groups

/-- Equivalence between `Receiver m s` and `powersetCard s (univ : Finset (Fin m))`. -/
def receiverEquivPowersetCard (m s : ℕ) :
    Receiver m s ≃ {A : Finset (Fin m) // A ∈ powersetCard s (univ : Finset (Fin m))} where
  toFun r := ⟨r.groups, mem_powersetCard.mpr ⟨subset_univ _, r.card_groups⟩⟩
  invFun A := ⟨A.1, (mem_powersetCard.mp A.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fintype instance on `Receiver m s` via `receiverEquivPowersetCard`. -/
instance instFintypeReceiver (m s : ℕ) : Fintype (Receiver m s) :=
  Fintype.ofEquiv _ (receiverEquivPowersetCard m s).symm

@[simp]
theorem card_receiver (m s : ℕ) : Fintype.card (Receiver m s) = m.choose s := by
  rw [Fintype.card_congr (receiverEquivPowersetCard m s), Fintype.card_coe, card_powersetCard,
    card_fin]

theorem receiver_nonempty {m s : ℕ} (hs : s ≤ m) : Nonempty (Receiver m s) := by
  rw [← Fintype.card_pos_iff, card_receiver]
  exact Nat.choose_pos hs

/-- The side-information message set $\mathcal{M}_r = \bigcup_{i \in r} \mathcal{G}_i$ of receiver
`r`. -/
def sideInfoMessages {m s : ℕ} (g : ℕ) (r : Receiver m s) : Finset (Fin (m * g)) :=
  r.groups.biUnion (groupMessages m g)

theorem sideInfoMessages_def {m s : ℕ} (g : ℕ) (r : Receiver m s) :
    sideInfoMessages g r = r.groups.biUnion (groupMessages m g) := by
  unfold sideInfoMessages; rfl

@[simp, grind =]
theorem mem_sideInfoMessages_iff {m s g : ℕ} {r : Receiver m s} {j : Fin (m * g)} :
    j ∈ sideInfoMessages g r ↔ msgGroup j ∈ r.groups := by
  simp [sideInfoMessages]

@[simp]
theorem card_sideInfoMessages {m s : ℕ} (g : ℕ) (r : Receiver m s) :
    (sideInfoMessages g r).card = s * g := by
  rw [sideInfoMessages, card_biUnion]
  · simp [r.card_groups]
  · intro i₁ _ i₂ _ hne
    exact disjoint_groupMessages hne

theorem card_compl_sideInfoMessages {m s : ℕ} (g : ℕ) (r : Receiver m s) :
    (univ \ sideInfoMessages g r).card = g * (m - s) := by
  have hsub : sideInfoMessages g r ⊆ univ := subset_univ _
  rw [card_sdiff_of_subset hsub, card_fin, card_sideInfoMessages, Nat.mul_sub,
    mul_comm g m, mul_comm g s]

/-! ### 2. Decoding choices, pliable index codes, broadcast codes, and optimal rates -/

/-- A generalized decoding choice assigns to each receiver `r` at least `t` messages outside its
side information $\mathcal{M}_r$. -/
def IsGenDecodingChoice (m s g t : ℕ) (D : Receiver m s → Finset (Fin (m * g))) : Prop :=
  ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r) ∧ t ≤ (D r).card

theorem isGenDecodingChoice_def (m s g t : ℕ) (D : Receiver m s → Finset (Fin (m * g))) :
    IsGenDecodingChoice m s g t D =
      ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r) ∧ t ≤ (D r).card := by
  unfold IsGenDecodingChoice; rfl

@[simp, grind =]
theorem isGenDecodingChoice_iff {m s g t : ℕ} {D : Receiver m s → Finset (Fin (m * g))} :
    IsGenDecodingChoice m s g t D ↔
      ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r) ∧ t ≤ (D r).card := by
  rw [isGenDecodingChoice_def]

/-- A decoding choice assigns to each receiver `r` precisely `t` messages outside its side
information $\mathcal{M}_r$. -/
def IsDecodingChoice (m s g t : ℕ) (D : Receiver m s → Finset (Fin (m * g))) : Prop :=
  ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r) ∧ (D r).card = t

theorem isDecodingChoice_def (m s g t : ℕ) (D : Receiver m s → Finset (Fin (m * g))) :
    IsDecodingChoice m s g t D =
      ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r) ∧ (D r).card = t := by
  unfold IsDecodingChoice; rfl

@[simp, grind =]
theorem isDecodingChoice_iff {m s g t : ℕ} {D : Receiver m s → Finset (Fin (m * g))} :
    IsDecodingChoice m s g t D ↔
      ∀ r : Receiver m s, Disjoint (D r) (sideInfoMessages g r) ∧ (D r).card = t := by
  rw [isDecodingChoice_def]

theorem IsDecodingChoice.isGenDecodingChoice {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D) :
    IsGenDecodingChoice m s g t D :=
  fun r ↦ ⟨(hD r).1, (hD r).2.ge⟩

theorem IsGenDecodingChoice.notMem_sideInfoMessages {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsGenDecodingChoice m s g t D)
    {r : Receiver m s} {j : Fin (m * g)} (hj : j ∈ D r) :
    j ∉ sideInfoMessages g r :=
  disjoint_left.mp (hD r).1 hj

theorem IsDecodingChoice.notMem_sideInfoMessages {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    {r : Receiver m s} {j : Fin (m * g)} (hj : j ∈ D r) :
    j ∉ sideInfoMessages g r :=
  hD.isGenDecodingChoice.notMem_sideInfoMessages hj

/-- Existence of a valid decoding choice whenever $t \le g(m - s)$. -/
theorem exists_isDecodingChoice {m s g t : ℕ} (ht : t ≤ g * (m - s)) :
    ∃ D : Receiver m s → Finset (Fin (m * g)), IsDecodingChoice m s g t D := by
  have hex : ∀ r : Receiver m s, ∃ S : Finset (Fin (m * g)),
      S ⊆ univ \ sideInfoMessages g r ∧ S.card = t := by
    intro r
    apply exists_subset_card_eq
    rw [card_compl_sideInfoMessages g r]
    exact ht
  choose D hD using hex
  refine ⟨D, fun r ↦ ⟨?_, (hD r).2⟩⟩
  rw [disjoint_left]
  intro j hj
  have hj' := (hD r).1 hj
  rw [mem_sdiff] at hj'
  exact hj'.2

/-- A zero-error pliable index code over alphabet field `F` working for choice map `D`, encoding
$mg$ messages in $F^L$ ($L > 0$) into a broadcast codeword in $F^\ell$ so that each receiver `r`
recovers $\{X_j : j \in D(r)\}$ from the broadcast codeword and $\{X_u : u \in \mathcal{M}_r\}$. -/
structure PliableIndexCode (F : Type*) (m s g : ℕ)
    (D : Receiver m s → Finset (Fin (m * g))) where
  /-- Number of field symbols $L > 0$ per message. -/
  blockLen : ℕ
  /-- Positivity $L > 0$ of the message length. -/
  blockLen_pos : 0 < blockLen
  /-- Number of broadcast field symbols $\ell$. -/
  codeLen : ℕ
  /-- Server broadcast encoder $\mathbb{E} : (F^L)^{mg} \to F^\ell$. -/
  encode : (Fin (m * g) → Fin blockLen → F) → (Fin codeLen → F)
  /-- Receiver decoders $\mathbb{D}_r$ recovering $\{X_j : j \in D(r)\}$. -/
  decode : ∀ r : Receiver m s,
    (Fin codeLen → F) × (sideInfoMessages g r → Fin blockLen → F) →
      (D r → Fin blockLen → F)
  /-- Zero-error recovery guarantee for every receiver `r` and message realization `X`. -/
  decode_spec : ∀ (r : Receiver m s) (X : Fin (m * g) → Fin blockLen → F) (j : D r),
    decode r (encode X, fun u ↦ X u.1) j = X j.1

/-- Normalized broadcast rate $R_C = \ell / L \in \mathbb{R}$ of a pliable index code `C`. -/
noncomputable def PliableIndexCode.rate {F : Type*} {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (C : PliableIndexCode F m s g D) : ℝ :=
  (C.codeLen : ℝ) / (C.blockLen : ℝ)

theorem PliableIndexCode.rate_def {F : Type*} {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (C : PliableIndexCode F m s g D) :
    C.rate = (C.codeLen : ℝ) / (C.blockLen : ℝ) := by
  unfold PliableIndexCode.rate; rfl

theorem PliableIndexCode.rate_nonneg {F : Type*} {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (C : PliableIndexCode F m s g D) :
    0 ≤ C.rate :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Agreement of the broadcast codeword and receiver `r`'s side information forces agreement on
every message in `D r`. -/
theorem PliableIndexCode.eq_of_encode_eq {F : Type*} {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (C : PliableIndexCode F m s g D)
    {r : Receiver m s} {X Y : Fin (m * g) → Fin C.blockLen → F}
    (henc : C.encode X = C.encode Y)
    (hside : ∀ u ∈ sideInfoMessages g r, X u = Y u)
    {j : Fin (m * g)} (hj : j ∈ D r) :
    X j = Y j := by
  have hres : (fun u : sideInfoMessages g r ↦ X u.1) = fun u ↦ Y u.1 := by
    ext u b
    exact congrFun (hside u.1 u.2) b
  have h1 := C.decode_spec r X ⟨j, hj⟩
  have h2 := C.decode_spec r Y ⟨j, hj⟩
  rw [← h1, ← h2, henc, hres]

/-- The uncoded pliable index code transmitting all $mg$ messages with $L = 1$ and $\ell = mg$. -/
def uncodedPliableIndexCode (F : Type*) (m s g : ℕ)
    (D : Receiver m s → Finset (Fin (m * g))) : PliableIndexCode F m s g D where
  blockLen := 1
  blockLen_pos := Nat.one_pos
  codeLen := m * g
  encode X j := X j 0
  decode _ p j _ := p.1 j.1
  decode_spec := by
    intro r X j
    ext b
    fin_cases b
    rfl

@[simp]
theorem rate_uncodedPliableIndexCode (F : Type*) (m s g : ℕ)
    (D : Receiver m s → Finset (Fin (m * g))) :
    (uncodedPliableIndexCode F m s g D).rate = ((m * g : ℕ) : ℝ) := by
  simp [PliableIndexCode.rate_def, uncodedPliableIndexCode]

/-- A pliable index code belongs to the broadcast code family $\mathcal{C}_{m,s,g,t}$ if whenever
a message `j` is conveyed to at least one receiver `r'`, every receiver `r` not possessing `j` in
its side information can also decode `j` from the broadcast codeword and its side information. -/
def PliableIndexCode.IsBroadcastCode {F : Type*} {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (C : PliableIndexCode F m s g D) : Prop :=
  ∀ (r' r : Receiver m s) (j : Fin (m * g)),
    j ∈ D r' → j ∉ sideInfoMessages g r →
      ∃ dec : (Fin C.codeLen → F) × (sideInfoMessages g r → Fin C.blockLen → F) →
        (Fin C.blockLen → F),
        ∀ X : Fin (m * g) → Fin C.blockLen → F, dec (C.encode X, fun u ↦ X u.1) = X j

theorem PliableIndexCode.isBroadcastCode_def {F : Type*} {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (C : PliableIndexCode F m s g D) :
    C.IsBroadcastCode =
      ∀ (r' r : Receiver m s) (j : Fin (m * g)),
        j ∈ D r' → j ∉ sideInfoMessages g r →
          ∃ dec : (Fin C.codeLen → F) × (sideInfoMessages g r → Fin C.blockLen → F) →
            (Fin C.blockLen → F),
            ∀ X : Fin (m * g) → Fin C.blockLen → F,
              dec (C.encode X, fun u ↦ X u.1) = X j := by
  unfold PliableIndexCode.IsBroadcastCode; rfl

theorem isBroadcastCode_uncodedPliableIndexCode (F : Type*) (m s g : ℕ)
    (D : Receiver m s → Finset (Fin (m * g))) :
    (uncodedPliableIndexCode F m s g D).IsBroadcastCode := by
  intro _ _ j _ _
  refine ⟨fun p _ ↦ p.1 j, fun X ↦ ?_⟩
  ext b
  fin_cases b
  rfl

/-- Set of broadcast rates achievable by valid pliable index codes over `F` for parameters
`(m, s, g, t)`. -/
def achievableRates (F : Type*) (m s g t : ℕ) : Set ℝ :=
  {R : ℝ | ∃ (D : Receiver m s → Finset (Fin (m * g))) (_ : IsDecodingChoice m s g t D)
    (C : PliableIndexCode F m s g D), C.rate = R}

theorem achievableRates_def (F : Type*) (m s g t : ℕ) :
    achievableRates F m s g t =
      {R : ℝ | ∃ (D : Receiver m s → Finset (Fin (m * g))) (_ : IsDecodingChoice m s g t D)
        (C : PliableIndexCode F m s g D), C.rate = R} := by
  unfold achievableRates; rfl

@[simp, grind =]
theorem mem_achievableRates_iff {F : Type*} {m s g t : ℕ} {R : ℝ} :
    R ∈ achievableRates F m s g t ↔
      ∃ (D : Receiver m s → Finset (Fin (m * g))) (_ : IsDecodingChoice m s g t D)
        (C : PliableIndexCode F m s g D), C.rate = R := by
  rw [achievableRates_def]; rfl

theorem bddBelow_achievableRates (F : Type*) (m s g t : ℕ) :
    BddBelow (achievableRates F m s g t) :=
  ⟨0, by rintro _ ⟨_, _, C, rfl⟩; exact C.rate_nonneg⟩

theorem achievableRates_nonempty (F : Type*) {m s g t : ℕ}
    (ht : t ≤ g * (m - s)) :
    (achievableRates F m s g t).Nonempty := by
  obtain ⟨D, hD⟩ := exists_isDecodingChoice ht
  exact ⟨(uncodedPliableIndexCode F m s g D).rate, D, hD, uncodedPliableIndexCode F m s g D, rfl⟩

/-- Optimal broadcast rate $R^*(m,s,g,t)$ over alphabet field `F`. -/
noncomputable def optimalRate (F : Type*) (m s g t : ℕ) : ℝ :=
  sInf (achievableRates F m s g t)

theorem optimalRate_def (F : Type*) (m s g t : ℕ) :
    optimalRate F m s g t = sInf (achievableRates F m s g t) := by
  unfold optimalRate; rfl

theorem optimalRate_le_rate {F : Type*} {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    (C : PliableIndexCode F m s g D) :
    optimalRate F m s g t ≤ C.rate :=
  csInf_le (bddBelow_achievableRates F m s g t) ⟨D, hD, C, rfl⟩

theorem le_optimalRate_iff {F : Type*} {m s g t : ℕ}
    (ht : t ≤ g * (m - s)) {b : ℝ} :
    b ≤ optimalRate F m s g t ↔
      ∀ (D : Receiver m s → Finset (Fin (m * g))), IsDecodingChoice m s g t D →
        ∀ C : PliableIndexCode F m s g D, b ≤ C.rate := by
  rw [optimalRate_def, le_csInf_iff (bddBelow_achievableRates F m s g t)
    (achievableRates_nonempty F ht)]
  constructor
  · intro h D hD C
    exact h C.rate ⟨D, hD, C, rfl⟩
  · rintro h _ ⟨D, hD, C, rfl⟩
    exact h D hD C

/-- Set of broadcast rates achievable by broadcast codes in $\mathcal{C}_{m,s,g,t}$ over `F`. -/
def broadcastAchievableRates (F : Type*) (m s g t : ℕ) : Set ℝ :=
  {R : ℝ | ∃ (D : Receiver m s → Finset (Fin (m * g))) (_ : IsDecodingChoice m s g t D)
    (C : PliableIndexCode F m s g D), C.IsBroadcastCode ∧ C.rate = R}

theorem broadcastAchievableRates_def (F : Type*) (m s g t : ℕ) :
    broadcastAchievableRates F m s g t =
      {R : ℝ | ∃ (D : Receiver m s → Finset (Fin (m * g))) (_ : IsDecodingChoice m s g t D)
        (C : PliableIndexCode F m s g D), C.IsBroadcastCode ∧ C.rate = R} := by
  unfold broadcastAchievableRates; rfl

@[simp, grind =]
theorem mem_broadcastAchievableRates_iff {F : Type*} {m s g t : ℕ} {R : ℝ} :
    R ∈ broadcastAchievableRates F m s g t ↔
      ∃ (D : Receiver m s → Finset (Fin (m * g))) (_ : IsDecodingChoice m s g t D)
        (C : PliableIndexCode F m s g D), C.IsBroadcastCode ∧ C.rate = R := by
  rw [broadcastAchievableRates_def]; rfl

theorem broadcastAchievableRates_subset_achievableRates (F : Type*) (m s g t : ℕ) :
    broadcastAchievableRates F m s g t ⊆ achievableRates F m s g t := by
  rintro _ ⟨D, hD, C, _, rfl⟩
  exact ⟨D, hD, C, rfl⟩

theorem bddBelow_broadcastAchievableRates (F : Type*) (m s g t : ℕ) :
    BddBelow (broadcastAchievableRates F m s g t) :=
  (bddBelow_achievableRates F m s g t).mono
    (broadcastAchievableRates_subset_achievableRates F m s g t)

theorem broadcastAchievableRates_nonempty (F : Type*) {m s g t : ℕ}
    (ht : t ≤ g * (m - s)) :
    (broadcastAchievableRates F m s g t).Nonempty := by
  obtain ⟨D, hD⟩ := exists_isDecodingChoice ht
  exact ⟨(uncodedPliableIndexCode F m s g D).rate, D, hD, uncodedPliableIndexCode F m s g D,
    isBroadcastCode_uncodedPliableIndexCode F m s g D, rfl⟩

/-- Optimal rate $R'(m,s,g,t)$ among broadcast codes $\mathcal{C}_{m,s,g,t}$ over `F`. -/
noncomputable def optimalBroadcastRate (F : Type*) (m s g t : ℕ) : ℝ :=
  sInf (broadcastAchievableRates F m s g t)

theorem optimalBroadcastRate_def (F : Type*) (m s g t : ℕ) :
    optimalBroadcastRate F m s g t = sInf (broadcastAchievableRates F m s g t) := by
  unfold optimalBroadcastRate; rfl

theorem optimalBroadcastRate_le_rate {F : Type*} {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D)
    (C : PliableIndexCode F m s g D) (hB : C.IsBroadcastCode) :
    optimalBroadcastRate F m s g t ≤ C.rate :=
  csInf_le (bddBelow_broadcastAchievableRates F m s g t) ⟨D, hD, C, hB, rfl⟩

theorem optimalRate_le_optimalBroadcastRate (F : Type*) {m s g t : ℕ}
    (ht : t ≤ g * (m - s)) :
    optimalRate F m s g t ≤ optimalBroadcastRate F m s g t :=
  csInf_le_csInf (bddBelow_achievableRates F m s g t)
    (broadcastAchievableRates_nonempty F ht)
    (broadcastAchievableRates_subset_achievableRates F m s g t)

theorem le_optimalBroadcastRate_iff {F : Type*} {m s g t : ℕ}
    (ht : t ≤ g * (m - s)) {b : ℝ} :
    b ≤ optimalBroadcastRate F m s g t ↔
      ∀ (D : Receiver m s → Finset (Fin (m * g))), IsDecodingChoice m s g t D →
        ∀ C : PliableIndexCode F m s g D, C.IsBroadcastCode → b ≤ C.rate := by
  rw [optimalBroadcastRate_def, le_csInf_iff (bddBelow_broadcastAchievableRates F m s g t)
    (broadcastAchievableRates_nonempty F ht)]
  constructor
  · intro h D hD C hB
    exact h C.rate ⟨D, hD, C, hB, rfl⟩
  · rintro h _ ⟨D, hD, C, hB, rfl⟩
    exact h D hD C hB

/-! ### 3. Digraph representation `G_D`, MAIS with distinct labels, and zero-error converse -/

/-- A node representation $(r, j)$ in $G_{\mathcal{D}}$ consisting of a receiver label `rcvr` and a
decoded message label `msg ∈ D rcvr` (Rule R1). -/
@[ext]
structure NodeRep {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) where
  /-- Receiver label $r \in \mathfrak{R}$. -/
  rcvr : Receiver m s
  /-- Decoded message label $j \in \mathcal{D}(r)$. -/
  msg : Fin (m * g)
  /-- Membership witness $j \in \mathcal{D}(r)$. -/
  mem_choice : msg ∈ D rcvr
  deriving DecidableEq

/-- Equivalence between `NodeRep D` and the sigma type `(r : Receiver m s) × D r`. -/
def nodeRepEquivSigma {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) :
    NodeRep D ≃ Σ r : Receiver m s, {j : Fin (m * g) // j ∈ D r} where
  toFun v := ⟨v.rcvr, ⟨v.msg, v.mem_choice⟩⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fintype instance on `NodeRep D` via `nodeRepEquivSigma`. -/
instance instFintypeNodeRep {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) :
    Fintype (NodeRep D) :=
  Fintype.ofEquiv _ (nodeRepEquivSigma D).symm

theorem card_nodeRep_of_isDecodingChoice {m s g t : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsDecodingChoice m s g t D) :
    Fintype.card (NodeRep D) = t * m.choose s := by
  rw [Fintype.card_congr (nodeRepEquivSigma D), Fintype.card_sigma]
  have hcard : ∀ r : Receiver m s, Fintype.card {j : Fin (m * g) // j ∈ D r} = t := by
    intro r
    rw [Fintype.card_coe, (hD r).2]
  simp [hcard, mul_comm]

/-- Digraph representation $G_{\mathcal{D}}$ of a (generalized) decoding choice $\mathcal{D}$:
a directed edge from $(r, j)$ to $(r', j')$ exists iff $X_{j'} \in \mathcal{M}_r$ (Rule R2). -/
def picodDigraph {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) :
    Digraph (NodeRep D) where
  Adj u v := v.msg ∈ sideInfoMessages g u.rcvr

theorem picodDigraph_def {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) :
    picodDigraph D = ⟨fun u v ↦ v.msg ∈ sideInfoMessages g u.rcvr⟩ := by
  unfold picodDigraph; rfl

@[simp, grind =]
theorem picodDigraph_adj {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    (u v : NodeRep D) :
    (picodDigraph D).Adj u v ↔ v.msg ∈ sideInfoMessages g u.rcvr := by
  rw [picodDigraph_def]

/-- Decidability of edge adjacency in `picodDigraph D`. -/
instance instDecidableRelPicodDigraphAdj {m s g : ℕ}
    (D : Receiver m s → Finset (Fin (m * g))) :
    DecidableRel (picodDigraph D).Adj := fun u v ↦
  decidable_of_iff (v.msg ∈ sideInfoMessages g u.rcvr) (picodDigraph_adj u v).symm

theorem isLoopless_picodDigraph {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    (hD : ∀ r, Disjoint (D r) (sideInfoMessages g r)) :
    (picodDigraph D).IsLoopless := by
  rw [Digraph.isLoopless_iff]
  intro v hv
  exact disjoint_left.mp (hD v.rcvr) v.mem_choice ((picodDigraph_adj v v).mp hv)

/-- A finite vertex subset `G` of `NodeRep D` induces an acyclic subgraph with distinct message
labels if `(picodDigraph D).induce G` is acyclic and `NodeRep.msg` is injective on `G`. -/
def IsDistinctLabelAcyclic {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) : Prop :=
  ((picodDigraph D).induce (G : Set (NodeRep D))).IsAcyclic ∧
    (G : Set (NodeRep D)).InjOn NodeRep.msg

theorem isDistinctLabelAcyclic_def {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) :
    IsDistinctLabelAcyclic D G =
      (((picodDigraph D).induce (G : Set (NodeRep D))).IsAcyclic ∧
        (G : Set (NodeRep D)).InjOn NodeRep.msg) := by
  unfold IsDistinctLabelAcyclic; rfl

@[simp, grind =]
theorem isDistinctLabelAcyclic_iff {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} :
    IsDistinctLabelAcyclic D G ↔
      ((picodDigraph D).induce (G : Set (NodeRep D))).IsAcyclic ∧
        (G : Set (NodeRep D)).InjOn NodeRep.msg := by
  rw [isDistinctLabelAcyclic_def]

theorem isDistinctLabelAcyclic_empty {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) :
    IsDistinctLabelAcyclic D ∅ := by
  refine ⟨?_, ?_⟩
  · rw [Digraph.isAcyclic_iff]
    intro v
    exact (Finset.notMem_empty v.1 v.2).elim
  · rw [Finset.coe_empty]
    exact Set.injOn_empty _

theorem IsDistinctLabelAcyclic.subset {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G₁ G₂ : Finset (NodeRep D)} (hsub : G₁ ⊆ G₂) (hG₂ : IsDistinctLabelAcyclic D G₂) :
    IsDistinctLabelAcyclic D G₁ := by
  refine ⟨?_, hG₂.2.mono (Finset.coe_subset.mpr hsub)⟩
  let φ : ((picodDigraph D).induce (G₁ : Set (NodeRep D))).Hom
      ((picodDigraph D).induce (G₂ : Set (NodeRep D))) :=
    ⟨fun v ↦ ⟨v.1, hsub v.2⟩, fun {u v} hadj ↦
      (Digraph.induce_adj (S := (G₂ : Set (NodeRep D)))).mpr
        ((Digraph.induce_adj (S := (G₁ : Set (NodeRep D)))).mp hadj)⟩
  exact φ.isAcyclic_of_codomain hG₂.1

/-- Message labels $\{j : (r, j) \in G\}$ of a node subset `G`. -/
def nodeMessages {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    (G : Finset (NodeRep D)) : Finset (Fin (m * g)) :=
  G.image NodeRep.msg

theorem nodeMessages_def {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    (G : Finset (NodeRep D)) :
    nodeMessages G = G.image NodeRep.msg := by
  unfold nodeMessages; rfl

@[simp, grind =]
theorem mem_nodeMessages_iff {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} {j : Fin (m * g)} :
    j ∈ nodeMessages G ↔ ∃ v ∈ G, v.msg = j := by
  simp [nodeMessages]

theorem IsDistinctLabelAcyclic.card_nodeMessages {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)}
    (hG : IsDistinctLabelAcyclic D G) :
    (nodeMessages G).card = G.card :=
  card_image_of_injOn hG.2

theorem IsDistinctLabelAcyclic.card_le_mul {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)}
    (hG : IsDistinctLabelAcyclic D G) :
    G.card ≤ m * g := by
  rw [← hG.card_nodeMessages]
  exact (card_le_univ _).trans (by simp)

/-- Size $|\mathrm{MAIS}(G_{\mathcal{D}})|$ of a maximum acyclic induced subgraph of
$G_{\mathcal{D}}$ with distinct message labels. -/
noncomputable def maisSize {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) : ℕ :=
  sSup {k : ℕ | ∃ G : Finset (NodeRep D), IsDistinctLabelAcyclic D G ∧ G.card = k}

theorem maisSize_def {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) :
    maisSize D =
      sSup {k : ℕ | ∃ G : Finset (NodeRep D), IsDistinctLabelAcyclic D G ∧ G.card = k} := by
  unfold maisSize; rfl

private theorem bddAbove_maisSize_set {m s g : ℕ}
    (D : Receiver m s → Finset (Fin (m * g))) :
    BddAbove {k : ℕ | ∃ G : Finset (NodeRep D), IsDistinctLabelAcyclic D G ∧ G.card = k} :=
  ⟨m * g, by rintro _ ⟨G, hG, rfl⟩; exact hG.card_le_mul⟩

private theorem nonempty_maisSize_set {m s g : ℕ}
    (D : Receiver m s → Finset (Fin (m * g))) :
    {k : ℕ | ∃ G : Finset (NodeRep D), IsDistinctLabelAcyclic D G ∧ G.card = k}.Nonempty :=
  ⟨0, ∅, isDistinctLabelAcyclic_empty D, card_empty⟩

theorem IsDistinctLabelAcyclic.card_le_maisSize {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)}
    (hG : IsDistinctLabelAcyclic D G) :
    G.card ≤ maisSize D :=
  le_csSup (bddAbove_maisSize_set D) ⟨G, hG, rfl⟩

theorem maisSize_le_mul {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) :
    maisSize D ≤ m * g :=
  csSup_le (nonempty_maisSize_set D) fun _ ⟨_, hG, hk⟩ ↦ hk ▸ hG.card_le_mul

/-- Predicate that `G` is a maximum acyclic induced subgraph (`MAIS`) of $G_{\mathcal{D}}$ with
distinct message labels. -/
def IsMAIS {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) : Prop :=
  IsDistinctLabelAcyclic D G ∧ G.card = maisSize D

theorem isMAIS_def {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) :
    IsMAIS D G = (IsDistinctLabelAcyclic D G ∧ G.card = maisSize D) := by
  unfold IsMAIS; rfl

@[simp, grind =]
theorem isMAIS_iff {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} :
    IsMAIS D G ↔ IsDistinctLabelAcyclic D G ∧ G.card = maisSize D := by
  rw [isMAIS_def]

theorem exists_isMAIS {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g))) :
    ∃ G : Finset (NodeRep D), IsMAIS D G := by
  have hmem := Nat.sSup_mem (nonempty_maisSize_set D) (bddAbove_maisSize_set D)
  rcases hmem with ⟨G, hG, hcard⟩
  exact ⟨G, hG, hcard⟩

theorem isMAIS_iff_forall_le {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} :
    IsMAIS D G ↔
      IsDistinctLabelAcyclic D G ∧
        ∀ G' : Finset (NodeRep D), IsDistinctLabelAcyclic D G' → G'.card ≤ G.card := by
  refine ⟨fun ⟨hG, hcard⟩ ↦ ⟨hG, fun G' hG' ↦ hcard ▸ hG'.card_le_maisSize⟩,
    fun ⟨hG, hmax⟩ ↦ ⟨hG, le_antisymm hG.card_le_maisSize ?_⟩⟩
  exact csSup_le (nonempty_maisSize_set D) fun _ ⟨G', hG', hk⟩ ↦ hk ▸ hmax G' hG'

/-- Every single receiver's decoded messages induce an edgeless (hence acyclic) distinct-label
subgraph, yielding `t ≤ maisSize D` whenever $s \le m$ and `D` is a generalized decoding choice. -/
theorem le_maisSize_of_isGenDecodingChoice {m s g t : ℕ} (hs : s ≤ m)
    {D : Receiver m s → Finset (Fin (m * g))} (hD : IsGenDecodingChoice m s g t D) :
    t ≤ maisSize D := by
  obtain ⟨r⟩ := receiver_nonempty hs
  let G : Finset (NodeRep D) := (D r).attach.map
    ⟨fun j ↦ ⟨r, j.1, j.2⟩, fun a b h ↦ Subtype.ext (congrArg NodeRep.msg h)⟩
  have hG : IsDistinctLabelAcyclic D G := by
    refine ⟨?_, ?_⟩
    · rw [Digraph.isAcyclic_iff]
      intro v hv
      obtain ⟨w, hadj, -⟩ := Relation.TransGen.head'_iff.mp hv
      have hvr : v.1.rcvr = r := by
        have hvG := v.2
        simp only [G, Finset.mem_coe, mem_map, mem_attach, true_and] at hvG
        rcases hvG with ⟨_, h⟩
        exact (congrArg NodeRep.rcvr h).symm
      have hwm : w.1.msg ∈ D r := by
        have hwG := w.2
        simp only [G, Finset.mem_coe, mem_map, mem_attach, true_and] at hwG
        rcases hwG with ⟨j, h⟩
        have hmsg : w.1.msg = j.1 := (congrArg NodeRep.msg h).symm
        exact hmsg ▸ j.2
      have hadj' : w.1.msg ∈ sideInfoMessages g r := by
        have h1 := (picodDigraph_adj v.1 w.1).mp (Digraph.induce_adj.mp hadj)
        rwa [hvr] at h1
      exact hD.notMem_sideInfoMessages hwm hadj'
    · intro a ha b hb hab
      simp only [G, Finset.mem_coe, mem_map, mem_attach, true_and] at ha hb
      rcases ha with ⟨ja, ha⟩
      rcases hb with ⟨jb, hb⟩
      have har : a.rcvr = r := (congrArg NodeRep.rcvr ha).symm
      have hbr : b.rcvr = r := (congrArg NodeRep.rcvr hb).symm
      exact NodeRep.ext (har.trans hbr.symm) hab
  have hcard : G.card = (D r).card := by simp [G]
  exact (hD r).2.trans (hcard ▸ hG.card_le_maisSize)

/-- **Zero-error MAIS converse bound** (Bar-Yossef et al.): for any finite field `F`, any
choice map `D`, and any pliable index code `C` working for `D`, the size of any acyclic induced
subgraph of $G_{\mathcal{D}}$ with distinct message labels is at most `C.rate`, so
`(maisSize D : ℝ) ≤ C.rate`. -/
theorem IsDistinctLabelAcyclic.card_le_rate {F : Type*} [Field F] [Finite F] {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))}
    (C : PliableIndexCode F m s g D)
    {G : Finset (NodeRep D)} (hG : IsDistinctLabelAcyclic D G) :
    (G.card : ℝ) ≤ C.rate := by
  classical
  have := Fintype.ofFinite F
  obtain ⟨σ, hσ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin
    (D := (picodDigraph D).induce (G : Set (NodeRep D)))).mp hG.1
  let k : ℕ := Fintype.card G
  have hk_eq : k = G.card := Fintype.card_coe G
  let vOf : Fin k ≃ G := σ.symm
  let embedX : (Fin k → Fin C.blockLen → F) → (Fin (m * g) → Fin C.blockLen → F) :=
    fun z u ↦ if hex : ∃ idx : Fin k, (vOf idx).1.msg = u then z (Classical.choose hex) else 0
  have hembed_at : ∀ (z : Fin k → Fin C.blockLen → F) (idx : Fin k),
      embedX z (vOf idx).1.msg = z idx := by
    intro z idx
    have hex : ∃ idx' : Fin k, (vOf idx').1.msg = (vOf idx).1.msg := ⟨idx, rfl⟩
    have hchoose : Classical.choose hex = idx := by
      have hspec := Classical.choose_spec hex
      have hinj := hG.2 (vOf (Classical.choose hex)).2 (vOf idx).2 hspec
      exact vOf.injective (Subtype.ext hinj)
    simp only [embedX, hex, ↓reduceDIte, hchoose]
  have hinj : Injective (fun z : Fin k → Fin C.blockLen → F ↦ C.encode (embedX z)) := by
    intro z₁ z₂ henc
    by_contra hne
    have hex_diff : ∃ idx : Fin k, z₁ idx ≠ z₂ idx := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let diffSet : Finset (Fin k) := univ.filter fun idx ↦ z₁ idx ≠ z₂ idx
    have hdiff_ne : diffSet.Nonempty := by
      rcases hex_diff with ⟨idx, hidx⟩
      exact ⟨idx, mem_filter.mpr ⟨mem_univ _, hidx⟩⟩
    let idxMax : Fin k := diffSet.max' hdiff_ne
    have hmax_mem : idxMax ∈ diffSet := max'_mem diffSet hdiff_ne
    have hmax_diff : z₁ idxMax ≠ z₂ idxMax := (mem_filter.mp hmax_mem).2
    have hside_eq : ∀ u ∈ sideInfoMessages g (vOf idxMax).1.rcvr,
        embedX z₁ u = embedX z₂ u := by
      intro u hu
      by_cases hex : ∃ idx : Fin k, (vOf idx).1.msg = u
      · let idx' := Classical.choose hex
        have hmsg : (vOf idx').1.msg = u := Classical.choose_spec hex
        have hadj : ((picodDigraph D).induce (G : Set (NodeRep D))).Adj
            (vOf idxMax) (vOf idx') := by
          rw [Digraph.induce_adj, picodDigraph_adj, hmsg]
          exact hu
        have hlt : idxMax < idx' := by
          have hσlt := hσ hadj
          simpa [vOf] using hσlt
        have hnot : idx' ∉ diffSet := fun hmem ↦
          not_le_of_gt hlt (le_max' diffSet idx' hmem)
        have heq_z : z₁ idx' = z₂ idx' := by
          by_contra hneq
          exact hnot (mem_filter.mpr ⟨mem_univ _, hneq⟩)
        simp only [embedX, hex, ↓reduceDIte]
        exact heq_z
      · simp only [embedX, hex, ↓reduceDIte]
    have heq_msg := C.eq_of_encode_eq henc hside_eq (vOf idxMax).1.mem_choice
    rw [hembed_at, hembed_at] at heq_msg
    exact hmax_diff heq_msg
  have hcard_le := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul] at hcard_le
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hmul_le : C.blockLen * k ≤ C.codeLen :=
    (Nat.pow_le_pow_iff_right hq).mp (by simpa [mul_comm] using hcard_le)
  rw [PliableIndexCode.rate_def, ← hk_eq]
  have hLpos : (0 : ℝ) < (C.blockLen : ℝ) := Nat.cast_pos.mpr C.blockLen_pos
  rw [le_div_iff₀ hLpos]
  exact_mod_cast (by linarith : k * C.blockLen ≤ C.codeLen)

theorem maisSize_le_rate {F : Type*} [Field F] [Finite F] {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))}
    (C : PliableIndexCode F m s g D) :
    (maisSize D : ℝ) ≤ C.rate := by
  obtain ⟨G, hG, hcard⟩ := exists_isMAIS D
  rw [← hcard]
  exact hG.card_le_rate C

theorem le_optimalRate_of_forall_maisSize_ge (F : Type*) [Field F] [Finite F]
    {m s g t k : ℕ} (ht : t ≤ g * (m - s))
    (hbound : ∀ D, IsDecodingChoice m s g t D → k ≤ maisSize D) :
    (k : ℝ) ≤ optimalRate F m s g t := by
  rw [le_optimalRate_iff ht]
  intro D hD C
  exact (Nat.cast_le.mpr (hbound D hD)).trans (maisSize_le_rate C)

/-! ### 4. DAG layering and group presence predicates -/

/-- Auxiliary `k`-step longest incoming path length (`1`-indexed) inside a node subset `G` of
$G_{\mathcal{D}}$. -/
def layerStep {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) : ℕ → NodeRep D → ℕ
  | 0, _ => 1
  | k + 1, v => 1 + (G.filter fun u ↦ (picodDigraph D).Adj u v).sup (layerStep D G k)

@[simp]
theorem layerStep_zero {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (v : NodeRep D) : layerStep D G 0 v = 1 := by
  unfold layerStep; rfl

@[simp]
theorem layerStep_succ {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (k : ℕ) (v : NodeRep D) :
    layerStep D G (k + 1) v =
      1 + (G.filter fun u ↦ (picodDigraph D).Adj u v).sup (layerStep D G k) := by
  unfold layerStep; rfl

/-- The `1`-indexed layer of node `v` in `G` (`0` if `v ∉ G`, and `1 + max_{u → v} layer(u)` on
acyclic `G`), matching Rules R1$'$, R2$'$, and R3$'$. -/
def nodeLayer {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (v : NodeRep D) : ℕ :=
  if v ∈ G then layerStep D G G.card v else 0

theorem nodeLayer_def {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (v : NodeRep D) :
    nodeLayer D G v = if v ∈ G then layerStep D G G.card v else 0 := by
  unfold nodeLayer; rfl

theorem nodeLayer_eq_zero_of_notMem {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} {v : NodeRep D} (hv : v ∉ G) :
    nodeLayer D G v = 0 := by
  simp [nodeLayer, hv]

theorem nodeLayer_pos_of_mem {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} {v : NodeRep D} (hv : v ∈ G) :
    1 ≤ nodeLayer D G v := by
  simp only [nodeLayer_def, hv, ↓reduceIte]
  cases G.card with
  | zero => simp [layerStep]
  | succ k => simp [layerStep]

/-- Layer $\mathcal{L}_i$ ($i \ge 1$) of a node subset `G` in $G_{\mathcal{D}}$. -/
def layerNodes {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (i : ℕ) : Finset (NodeRep D) :=
  G.filter fun v ↦ nodeLayer D G v = i

theorem layerNodes_def {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (i : ℕ) :
    layerNodes D G i = G.filter fun v ↦ nodeLayer D G v = i := by
  unfold layerNodes; rfl

@[simp, grind =]
theorem mem_layerNodes_iff {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} {i : ℕ} {v : NodeRep D} :
    v ∈ layerNodes D G i ↔ v ∈ G ∧ nodeLayer D G v = i := by
  simp [layerNodes]

/-- Index of the last (highest) layer of `G`, or `0` if `G` is empty. -/
def maxLayer {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) : ℕ :=
  G.sup (nodeLayer D G)

theorem maxLayer_def {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) :
    maxLayer D G = G.sup (nodeLayer D G) := by
  unfold maxLayer; rfl

/-- Group `i` is fully present in layer `x` of `G` if $\mathcal{G}_i \subseteq M(\mathcal{L}_x)$. -/
def IsGroupFullyPresentInLayer {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (i : Fin m) (x : ℕ) : Prop :=
  groupMessages m g i ⊆ nodeMessages (layerNodes D G x)

@[simp, grind =]
theorem isGroupFullyPresentInLayer_iff {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} {i : Fin m} {x : ℕ} :
    IsGroupFullyPresentInLayer D G i x ↔
      groupMessages m g i ⊆ nodeMessages (layerNodes D G x) := by
  unfold IsGroupFullyPresentInLayer; rfl

/-- Group `i` is partially present in layer `x` of `G` if
$0 < |\mathcal{G}_i \cap M(\mathcal{L}_x)| < g$. -/
def IsGroupPartiallyPresentInLayer {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (i : Fin m) (x : ℕ) : Prop :=
  0 < (groupMessages m g i ∩ nodeMessages (layerNodes D G x)).card ∧
    (groupMessages m g i ∩ nodeMessages (layerNodes D G x)).card < g

@[simp, grind =]
theorem isGroupPartiallyPresentInLayer_iff {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)} {i : Fin m} {x : ℕ} :
    IsGroupPartiallyPresentInLayer D G i x ↔
      0 < (groupMessages m g i ∩ nodeMessages (layerNodes D G x)).card ∧
        (groupMessages m g i ∩ nodeMessages (layerNodes D G x)).card < g := by
  unfold IsGroupPartiallyPresentInLayer; rfl

/-- Group `i` is absent in layer `x` of `G` if $\mathcal{G}_i \cap M(\mathcal{L}_x) = \emptyset$. -/
def IsGroupAbsentInLayer {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (i : Fin m) (x : ℕ) : Prop :=
  Disjoint (groupMessages m g i) (nodeMessages (layerNodes D G x))

@[simp, grind =]
theorem isGroupAbsentInLayer_iff {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} {i : Fin m} {x : ℕ} :
    IsGroupAbsentInLayer D G i x ↔
      Disjoint (groupMessages m g i) (nodeMessages (layerNodes D G x)) := by
  unfold IsGroupAbsentInLayer; rfl

/-- Layer `x` of `G` is perfectly covered by groups if its message labels equal the union of some
collection of full groups. -/
def IsLayerPerfectlyCovered {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (x : ℕ) : Prop :=
  ∃ I : Finset (Fin m), I.biUnion (groupMessages m g) = nodeMessages (layerNodes D G x)

@[simp, grind =]
theorem isLayerPerfectlyCovered_iff {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {G : Finset (NodeRep D)} {x : ℕ} :
    IsLayerPerfectlyCovered D G x ↔
      ∃ I : Finset (Fin m), I.biUnion (groupMessages m g) = nodeMessages (layerNodes D G x) := by
  unfold IsLayerPerfectlyCovered; rfl

/-- Group `i` is fully present in `G` if it is fully present in at least one layer of `G`. -/
def IsGroupFullyPresent {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (i : Fin m) : Prop :=
  ∃ x : ℕ, 1 ≤ x ∧ IsGroupFullyPresentInLayer D G i x

@[simp, grind =]
theorem isGroupFullyPresent_iff {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)} {i : Fin m} :
    IsGroupFullyPresent D G i ↔ ∃ x : ℕ, 1 ≤ x ∧ IsGroupFullyPresentInLayer D G i x := by
  unfold IsGroupFullyPresent; rfl

/-- Group `i` is partially present in `G` if it is partially present in at least one layer. -/
def IsGroupPartiallyPresent {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (i : Fin m) : Prop :=
  ∃ x : ℕ, 1 ≤ x ∧ IsGroupPartiallyPresentInLayer D G i x

@[simp, grind =]
theorem isGroupPartiallyPresent_iff {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)} {i : Fin m} :
    IsGroupPartiallyPresent D G i ↔
      ∃ x : ℕ, 1 ≤ x ∧ IsGroupPartiallyPresentInLayer D G i x := by
  unfold IsGroupPartiallyPresent; rfl

/-- Group `i` is absent from `G` if it is absent from every layer of `G`. -/
def IsGroupAbsent {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (G : Finset (NodeRep D)) (i : Fin m) : Prop :=
  ∀ x : ℕ, 1 ≤ x → IsGroupAbsentInLayer D G i x

@[simp, grind =]
theorem isGroupAbsent_iff {m s g : ℕ}
    {D : Receiver m s → Finset (Fin (m * g))} {G : Finset (NodeRep D)} {i : Fin m} :
    IsGroupAbsent D G i ↔ ∀ x : ℕ, 1 ≤ x → IsGroupAbsentInLayer D G i x := by
  unfold IsGroupAbsent; rfl

/-- Number of groups `i : Fin m` that have zero message labels in `G`. -/
def absentGroupCount {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    (G : Finset (NodeRep D)) : ℕ :=
  (univ.filter fun i : Fin m ↦ Disjoint (groupMessages m g i) (nodeMessages G)).card

theorem absentGroupCount_def {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    (G : Finset (NodeRep D)) :
    absentGroupCount G =
      (univ.filter fun i : Fin m ↦ Disjoint (groupMessages m g i) (nodeMessages G)).card := by
  unfold absentGroupCount; rfl

/-! ### 5. Receiver emulation and emulation closure -/

/-- Receiver `r` can directly emulate receiver `r₁` upon decoding `D r` iff
$\mathcal{M}_{r_1} \setminus \mathcal{M}_r \subseteq \mathcal{D}(r)$ (equivalently
$\mathcal{M}_{r_1} \subseteq \mathcal{M}_r \cup \mathcal{D}(r)$). -/
def CanEmulate {m s : ℕ} (g : ℕ) (D : Receiver m s → Finset (Fin (m * g)))
    (r r₁ : Receiver m s) : Prop :=
  sideInfoMessages g r₁ \ sideInfoMessages g r ⊆ D r

theorem canEmulate_def {m s : ℕ} (g : ℕ) (D : Receiver m s → Finset (Fin (m * g)))
    (r r₁ : Receiver m s) :
    CanEmulate g D r r₁ = (sideInfoMessages g r₁ \ sideInfoMessages g r ⊆ D r) := by
  unfold CanEmulate; rfl

@[simp, grind =]
theorem canEmulate_iff {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {r r₁ : Receiver m s} :
    CanEmulate g D r r₁ ↔ sideInfoMessages g r₁ ⊆ sideInfoMessages g r ∪ D r := by
  rw [canEmulate_def]
  constructor
  · intro h j hj
    rw [mem_union]
    by_cases hmem : j ∈ sideInfoMessages g r
    · exact Or.inl hmem
    · exact Or.inr (h (mem_sdiff.mpr ⟨hj, hmem⟩))
  · intro h j hj
    rw [mem_sdiff] at hj
    rcases mem_union.mp (h hj.1) with hmem | hmem
    · exact absurd hmem hj.2
    · exact hmem

/-- One round of emulation expansion from a currently known message set `K`: adjoins `D r'` for
every receiver `r'` whose side information $\mathcal{M}_{r'}$ is contained in `K`. -/
def emulateStep {m s : ℕ} (g : ℕ) (D : Receiver m s → Finset (Fin (m * g)))
    (K : Finset (Fin (m * g))) : Finset (Fin (m * g)) :=
  K ∪ (univ.filter fun r' : Receiver m s ↦ sideInfoMessages g r' ⊆ K).biUnion D

theorem emulateStep_def {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (K : Finset (Fin (m * g))) :
    emulateStep g D K =
      K ∪ (univ.filter fun r' : Receiver m s ↦ sideInfoMessages g r' ⊆ K).biUnion D := by
  unfold emulateStep; rfl

@[simp, grind =]
theorem mem_emulateStep_iff {m s g : ℕ} {D : Receiver m s → Finset (Fin (m * g))}
    {K : Finset (Fin (m * g))} {j : Fin (m * g)} :
    j ∈ emulateStep g D K ↔
      j ∈ K ∨ ∃ r' : Receiver m s, sideInfoMessages g r' ⊆ K ∧ j ∈ D r' := by
  rw [emulateStep_def]
  simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and]

theorem subset_emulateStep {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (K : Finset (Fin (m * g))) :
    K ⊆ emulateStep g D K :=
  subset_union_left

theorem emulateStep_mono {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    {K₁ K₂ : Finset (Fin (m * g))} (h : K₁ ⊆ K₂) :
    emulateStep g D K₁ ⊆ emulateStep g D K₂ := by
  refine union_subset_union h ?_
  intro j hj
  simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj with ⟨r', hr', hjD⟩
  exact ⟨r', hr'.trans h, hjD⟩

/-- All messages known to receiver `r` after `m * g` rounds of successive emulation starting from
$\mathcal{M}_r$. -/
def emulatedKnown {m s : ℕ} (g : ℕ) (D : Receiver m s → Finset (Fin (m * g)))
    (r : Receiver m s) : Finset (Fin (m * g)) :=
  (emulateStep g D)^[m * g] (sideInfoMessages g r)

theorem emulatedKnown_def {m s : ℕ} (g : ℕ) (D : Receiver m s → Finset (Fin (m * g)))
    (r : Receiver m s) :
    emulatedKnown g D r = (emulateStep g D)^[m * g] (sideInfoMessages g r) := by
  unfold emulatedKnown; rfl

/-- Innovative messages decoded by receiver `r` via its own decoder and successive emulation:
$\overline{\mathcal{D}}(r) = \mathrm{emulatedKnown}(r) \setminus \mathcal{M}_r$. -/
def emulatedDecoded {m s : ℕ} (g : ℕ) (D : Receiver m s → Finset (Fin (m * g)))
    (r : Receiver m s) : Finset (Fin (m * g)) :=
  emulatedKnown g D r \ sideInfoMessages g r

theorem emulatedDecoded_def {m s : ℕ} (g : ℕ) (D : Receiver m s → Finset (Fin (m * g)))
    (r : Receiver m s) :
    emulatedDecoded g D r = emulatedKnown g D r \ sideInfoMessages g r := by
  unfold emulatedDecoded; rfl

/-- The emulation closure $\overline{\mathcal{D}}$ of Remark 1 (`main.tex`, lines 266--269). -/
def emulationClosure {m s : ℕ} (g : ℕ) (D : Receiver m s → Finset (Fin (m * g))) :
    Receiver m s → Finset (Fin (m * g)) :=
  emulatedDecoded g D

theorem emulationClosure_def {m s : ℕ} (g : ℕ) (D : Receiver m s → Finset (Fin (m * g))) :
    emulationClosure g D = emulatedDecoded g D := by
  unfold emulationClosure; rfl

@[simp]
theorem emulationClosure_apply {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (r : Receiver m s) :
    emulationClosure g D r = emulatedDecoded g D r := by
  unfold emulationClosure; rfl

/-- Appending a single message `j` to `D r` (`\mathcal{D}_{\mathrm{app}}` in Lemma 2). -/
def appendDecChoice {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (r : Receiver m s) (j : Fin (m * g)) (x : Receiver m s) : Finset (Fin (m * g)) :=
  if x = r then insert j (D x) else D x

theorem appendDecChoice_def {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (r : Receiver m s) (j : Fin (m * g)) (x : Receiver m s) :
    appendDecChoice D r j x = if x = r then insert j (D x) else D x := by
  unfold appendDecChoice; rfl

@[simp]
theorem appendDecChoice_self {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    (r : Receiver m s) (j : Fin (m * g)) :
    appendDecChoice D r j r = insert j (D r) := by
  simp [appendDecChoice]

@[simp]
theorem appendDecChoice_of_ne {m s g : ℕ} (D : Receiver m s → Finset (Fin (m * g)))
    {r x : Receiver m s} (j : Fin (m * g)) (hx : x ≠ r) :
    appendDecChoice D r j x = D x := by
  simp [appendDecChoice, hx]

end Papers.arxiv_2405_07151

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyue Liu, Jingze Li, Mathieu Dahan,
   Benoit Montreuil, "Multi-Period Stochastic Logistic Hub Capacity Planning for Relay
   Transportation", arXiv:2406.16010 (v1), https://arxiv.org/abs/2406.16010. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16010.Defs
public import PaperLib.Computability.Complexity.SetCover

/-!
# Injective Finite-Alphabet Encoding of MSHCRP Decision Instances

Canonical injective finite-alphabet serialization of `MSHCRPDecisionInstance` in Lean with
standard axioms for `arXiv:2406.16010v1` (*Multi-Period Stochastic Logistic Hub Capacity Planning
for Relay Transportation* by Xiaoyue Liu, Jingze Li, Mathieu Dahan, and Benoit Montreuil):

1. Fixed-width Boolean block encoding `encodeFinEntry` for bounded integer entries in
   `Fin (entryBound + 1)` with exact recovery via `count true`.
2. Row-major bit-vector serializations of all network sets and multi-index parameter tables
   (`mshcrpPayloadBits`), paired with nested unary-product header encoding
   (`mshcrpHeaderAlphabet`, `encodeMSHCRPHeader`).
3. Full finite-alphabet encoding `encodeMSHCRPDecision` and injectivity theorem
   `encodeMSHCRPDecision_injective`.

## Source correspondence

Corresponds to `final_version.tex` (`arXiv:2406.16010v1`):
Abstract ($\mathrm{NP}$-hardness of MSHCRP) and `\label{Sec:model}`
(`\label{eq:1}`--`\label{eq:9}`).
-/

@[expose] public section

namespace Papers.arxiv_2406_16010

open Computability

/-! ### 1. Injective finite-alphabet encoding of `MSHCRPDecisionInstance` -/

/-- Finite alphabet for the 8-tuple of unary scalar header parameters of an
`MSHCRPDecisionInstance`. -/
abbrev mshcrpHeaderAlphabet : Type :=
  ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit)) ⊕ ((Unit ⊕ Unit) ⊕ (Unit ⊕ Unit))

/-- Finite alphabet for `encodeMSHCRPDecision`, pairing `mshcrpHeaderAlphabet` with `Bool`. -/
abbrev mshcrpAlphabet : Type := mshcrpHeaderAlphabet ⊕ Bool

/-- Fixed-width Boolean block of length `B` encoding `x : Fin (B + 1)` as `x.1` `true` bits
followed by `B - x.1` `false` bits. -/
def encodeFinEntry (B : ℕ) (x : Fin (B + 1)) : List Bool :=
  List.replicate x.1 true ++ List.replicate (B - x.1) false

lemma encodeFinEntry_def (B : ℕ) (x : Fin (B + 1)) :
    encodeFinEntry B x = List.replicate x.1 true ++ List.replicate (B - x.1) false := rfl

@[simp, grind =]
lemma length_encodeFinEntry (B : ℕ) (x : Fin (B + 1)) :
    (encodeFinEntry B x).length = B := by
  rw [encodeFinEntry_def, List.length_append, List.length_replicate, List.length_replicate]
  have hx : x.1 < B + 1 := x.2
  omega

/-- Counting `true` entries in `encodeFinEntry B x` recovers `x.1`. -/
@[simp, grind =]
theorem count_true_encodeFinEntry (B : ℕ) (x : Fin (B + 1)) :
    (encodeFinEntry B x).count true = x.1 := by
  rw [encodeFinEntry_def, List.count_append, List.count_replicate_self, List.count_replicate]
  simp

/-- `encodeFinEntry B` is injective on `Fin (B + 1)`. -/
theorem encodeFinEntry_injective (B : ℕ) : Function.Injective (encodeFinEntry B) := by
  intro x y h
  apply Fin.ext
  have hc := congrArg (List.count true) h
  simpa using hc

/-- Bit-vector indicator of a vertex subset `S : Finset (Fin V)` of length `V`. -/
def encodeVertexSet {V : ℕ} (S : Finset (Fin V)) : List Bool :=
  (List.finRange V).map fun i ↦ decide (i ∈ S)

lemma encodeVertexSet_def {V : ℕ} (S : Finset (Fin V)) :
    encodeVertexSet S = (List.finRange V).map fun i ↦ decide (i ∈ S) := rfl

/-- Row-major bit-vector indicator of a vertex-pair subset `S : Finset (Fin V × Fin V)` of length
`V * V`. -/
def encodePairSet {V : ℕ} (S : Finset (Fin V × Fin V)) : List Bool :=
  (List.finRange V).flatMap fun i ↦
    (List.finRange V).map fun j ↦ decide ((i, j) ∈ S)

lemma encodePairSet_def {V : ℕ} (S : Finset (Fin V × Fin V)) :
    encodePairSet S =
      ((List.finRange V).flatMap fun i ↦
        (List.finRange V).map fun j ↦ decide ((i, j) ∈ S)) := rfl

/-- Row-major fixed-width Boolean table of shipment demands of `I`. -/
def encodeDemandBits (I : MSHCRPDecisionInstance) : List Bool :=
  (List.finRange (I.numSeasonSteps + 1)).flatMap fun t ↦
    (List.finRange (I.numPeriods + 1)).flatMap fun φ ↦
      (List.finRange (I.numScenarios + 1)).flatMap fun ω ↦
        (List.finRange I.numNodes).flatMap fun o ↦
          (List.finRange I.numNodes).flatMap fun d ↦
            encodeFinEntry I.entryBound (I.demand t φ ω o d)

lemma encodeDemandBits_def (I : MSHCRPDecisionInstance) :
    encodeDemandBits I =
      ((List.finRange (I.numSeasonSteps + 1)).flatMap fun t ↦
        (List.finRange (I.numPeriods + 1)).flatMap fun φ ↦
          (List.finRange (I.numScenarios + 1)).flatMap fun ω ↦
            (List.finRange I.numNodes).flatMap fun o ↦
              (List.finRange I.numNodes).flatMap fun d ↦
                encodeFinEntry I.entryBound (I.demand t φ ω o d)) := rfl

/-- Row-major fixed-width Boolean table of arc travel times of `I`. -/
def encodeTravelTimeBits (I : MSHCRPDecisionInstance) : List Bool :=
  (List.finRange (I.numSeasonSteps + 1)).flatMap fun t ↦
    (List.finRange (I.numPeriods + 1)).flatMap fun φ ↦
      (List.finRange (I.numScenarios + 1)).flatMap fun ω ↦
        (List.finRange I.numNodes).flatMap fun i ↦
          (List.finRange I.numNodes).flatMap fun j ↦
            encodeFinEntry I.entryBound (I.travelTime t φ ω (i, j))

lemma encodeTravelTimeBits_def (I : MSHCRPDecisionInstance) :
    encodeTravelTimeBits I =
      ((List.finRange (I.numSeasonSteps + 1)).flatMap fun t ↦
        (List.finRange (I.numPeriods + 1)).flatMap fun φ ↦
          (List.finRange (I.numScenarios + 1)).flatMap fun ω ↦
            (List.finRange I.numNodes).flatMap fun i ↦
              (List.finRange I.numNodes).flatMap fun j ↦
                encodeFinEntry I.entryBound (I.travelTime t φ ω (i, j))) := rfl

/-- Row-major fixed-width Boolean table of hub capacity-transition and operating costs of `I`. -/
def encodeHubCostBits (I : MSHCRPDecisionInstance) : List Bool :=
  (List.finRange I.numNodes).flatMap fun h ↦
    (List.finRange (I.numCapLevels + 1)).flatMap fun l₁ ↦
      (List.finRange (I.numCapLevels + 1)).flatMap fun l₂ ↦
        encodeFinEntry I.entryBound (I.hubCost h l₁ l₂)

lemma encodeHubCostBits_def (I : MSHCRPDecisionInstance) :
    encodeHubCostBits I =
      ((List.finRange I.numNodes).flatMap fun h ↦
        (List.finRange (I.numCapLevels + 1)).flatMap fun l₁ ↦
          (List.finRange (I.numCapLevels + 1)).flatMap fun l₂ ↦
            encodeFinEntry I.entryBound (I.hubCost h l₁ l₂)) := rfl

/-- Row-major fixed-width Boolean table of extra-capacity unit penalties of `I`. -/
def encodeExtraCapPenaltyBits (I : MSHCRPDecisionInstance) : List Bool :=
  (List.finRange I.numNodes).flatMap fun h ↦
    encodeFinEntry I.entryBound (I.extraCapPenalty h)

lemma encodeExtraCapPenaltyBits_def (I : MSHCRPDecisionInstance) :
    encodeExtraCapPenaltyBits I =
      ((List.finRange I.numNodes).flatMap fun h ↦
        encodeFinEntry I.entryBound (I.extraCapPenalty h)) := rfl

/-- Row-major fixed-width Boolean table of modular hub capacities of `I`. -/
def encodeHubCapBits (I : MSHCRPDecisionInstance) : List Bool :=
  (List.finRange I.numNodes).flatMap fun h ↦
    (List.finRange (I.numCapLevels + 1)).flatMap fun l ↦
      encodeFinEntry I.entryBound (I.hubCap h l)

lemma encodeHubCapBits_def (I : MSHCRPDecisionInstance) :
    encodeHubCapBits I =
      ((List.finRange I.numNodes).flatMap fun h ↦
        (List.finRange (I.numCapLevels + 1)).flatMap fun l ↦
          encodeFinEntry I.entryBound (I.hubCap h l)) := rfl

/-- Row-major fixed-width Boolean table of unnormalized scenario weight increments of `I`. -/
def encodeProbExtraBits (I : MSHCRPDecisionInstance) : List Bool :=
  (List.finRange (I.numSeasonSteps + 1)).flatMap fun t ↦
    (List.finRange (I.numScenarios + 1)).flatMap fun ω ↦
      encodeFinEntry I.entryBound (I.probExtra t ω)

lemma encodeProbExtraBits_def (I : MSHCRPDecisionInstance) :
    encodeProbExtraBits I =
      ((List.finRange (I.numSeasonSteps + 1)).flatMap fun t ↦
        (List.finRange (I.numScenarios + 1)).flatMap fun ω ↦
          encodeFinEntry I.entryBound (I.probExtra t ω)) := rfl

/-- Row-major Boolean payload of an `MSHCRPDecisionInstance`, concatenating the five network
set indicators and the seven fixed-width `entryBound`-bit parameter tables. -/
def mshcrpPayloadBits (I : MSHCRPDecisionInstance) : List Bool :=
  encodeVertexSet I.origins ++
    encodeVertexSet I.destinations ++
    encodeVertexSet I.hubs ++
    encodePairSet I.odPairs ++
    encodePairSet I.arcs ++
    encodeDemandBits I ++
    encodeTravelTimeBits I ++
    encodeHubCostBits I ++
    encodeFinEntry I.entryBound I.flowUnitCost ++
    encodeExtraCapPenaltyBits I ++
    encodeHubCapBits I ++
    encodeProbExtraBits I

lemma mshcrpPayloadBits_def (I : MSHCRPDecisionInstance) :
    mshcrpPayloadBits I =
      encodeVertexSet I.origins ++
        encodeVertexSet I.destinations ++
        encodeVertexSet I.hubs ++
        encodePairSet I.odPairs ++
        encodePairSet I.arcs ++
        encodeDemandBits I ++
        encodeTravelTimeBits I ++
        encodeHubCostBits I ++
        encodeFinEntry I.entryBound I.flowUnitCost ++
        encodeExtraCapPenaltyBits I ++
        encodeHubCapBits I ++
        encodeProbExtraBits I := rfl

/-- Unary-product encoding of the 8-tuple of scalar dimensions and bounds of an
`MSHCRPDecisionInstance`. -/
def encodeMSHCRPHeader (I : MSHCRPDecisionInstance) : List mshcrpHeaderAlphabet :=
  let u2 := encodeProdList unaryUnit unaryUnit
  let u4 := encodeProdList u2 u2
  encodeProdList u4 u4
    (((I.numNodes, I.numSeasonSteps), (I.numCapLevels, I.numPeriods)),
     ((I.numScenarios, I.entryBound), (I.periodDaysMinusOne, I.budget)))

lemma encodeMSHCRPHeader_def (I : MSHCRPDecisionInstance) :
    encodeMSHCRPHeader I =
      encodeProdList
        (encodeProdList (encodeProdList unaryUnit unaryUnit)
          (encodeProdList unaryUnit unaryUnit))
        (encodeProdList (encodeProdList unaryUnit unaryUnit)
          (encodeProdList unaryUnit unaryUnit))
        (((I.numNodes, I.numSeasonSteps), (I.numCapLevels, I.numPeriods)),
         ((I.numScenarios, I.entryBound), (I.periodDaysMinusOne, I.budget))) := rfl

/-- Canonical finite-alphabet encoding of `MSHCRPDecisionInstance` pairing the unary scalar header
with `mshcrpPayloadBits`. -/
def encodeMSHCRPDecision (I : MSHCRPDecisionInstance) : List mshcrpAlphabet :=
  encodeProdList (id : List mshcrpHeaderAlphabet → List mshcrpHeaderAlphabet)
    (id : List Bool → List Bool) (encodeMSHCRPHeader I, mshcrpPayloadBits I)

lemma encodeMSHCRPDecision_def (I : MSHCRPDecisionInstance) :
    encodeMSHCRPDecision I =
      encodeProdList (id : List mshcrpHeaderAlphabet → List mshcrpHeaderAlphabet)
        (id : List Bool → List Bool) (encodeMSHCRPHeader I, mshcrpPayloadBits I) := rfl

private lemma prodList_inj {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (hea : Function.Injective ea) (heb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : ea a₁ = ea a₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hb : eb b₁ = eb b₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (hea ha) (heb hb)

private lemma unaryUnit_inj : Function.Injective unaryUnit := fun _ _ h ↦ by
  simpa [unaryUnit_def] using congrArg List.length h

private lemma append_inj_of_length_eq {α : Type*} {l₁ l₂ r₁ r₂ : List α}
    (hlen : l₁.length = l₂.length) (h : l₁ ++ r₁ = l₂ ++ r₂) : l₁ = l₂ ∧ r₁ = r₂ := by
  have h1 : (l₁ ++ r₁).take l₁.length = (l₂ ++ r₂).take l₂.length := by rw [h, hlen]
  rw [List.take_left, List.take_left] at h1
  subst h1
  exact ⟨rfl, List.append_cancel_left h⟩

private lemma flatMap_inj_of_const_len {α β : Type*} {m : ℕ} {L : List α}
    {f g : α → List β} (hf : ∀ a ∈ L, (f a).length = m) (hg : ∀ a ∈ L, (g a).length = m)
    (heq : L.flatMap f = L.flatMap g) : ∀ a ∈ L, f a = g a := by
  induction L with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [List.flatMap_cons] at heq
    have hlen : (f x).length = (g x).length :=
      (hf x List.mem_cons_self).trans (hg x List.mem_cons_self).symm
    obtain ⟨hhead, htail⟩ := append_inj_of_length_eq hlen heq
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact hhead
    · exact ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy))
        (fun y hy ↦ hg y (List.mem_cons_of_mem x hy)) htail a hxs

private lemma length_flatMap_const_finRange {β : Type*} (n m : ℕ) (f : Fin n → List β)
    (hf : ∀ i, (f i).length = m) : ((List.finRange n).flatMap f).length = n * m := by
  rw [List.length_flatMap]
  have hmap : (List.finRange n).map (fun i ↦ (f i).length) = List.replicate n m := by
    refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
    simp [hf]
  rw [hmap, List.sum_replicate, smul_eq_mul]

private lemma encodeVertexSet_len {V : ℕ} (S : Finset (Fin V)) :
    (encodeVertexSet S).length = V := by
  simp [encodeVertexSet_def]

private lemma encodeVertexSet_inj (V : ℕ) : Function.Injective (@encodeVertexSet V) := by
  intro S₁ S₂ h
  ext i
  have hi : (encodeVertexSet S₁)[i.1]? = (encodeVertexSet S₂)[i.1]? := by rw [h]
  simpa [encodeVertexSet_def, i.2] using hi

private lemma encodePairSet_len {V : ℕ} (S : Finset (Fin V × Fin V)) :
    (encodePairSet S).length = V * V :=
  length_flatMap_const_finRange V V _ fun _ ↦ by simp

private lemma encodePairSet_inj (V : ℕ) : Function.Injective (@encodePairSet V) := by
  intro S₁ S₂ h
  rw [encodePairSet_def, encodePairSet_def] at h
  have hrow := flatMap_inj_of_const_len (m := V)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) h
  ext ⟨i, j⟩
  have hi := hrow i (List.mem_finRange i)
  have hj : ((List.finRange V).map fun k ↦ decide ((i, k) ∈ S₁))[j.1]? =
      ((List.finRange V).map fun k ↦ decide ((i, k) ∈ S₂))[j.1]? := by rw [hi]
  simpa [j.2] using hj

/-- `encodeMSHCRPDecision` is injective on `MSHCRPDecisionInstance`. -/
theorem encodeMSHCRPDecision_injective : Function.Injective encodeMSHCRPDecision := by
  intro I₁ I₂ h
  have hprod := prodList_inj Function.injective_id Function.injective_id h
  injection hprod with hhdr hbits
  have hu2 := prodList_inj unaryUnit_inj unaryUnit_inj
  have hu4 := prodList_inj hu2 hu2
  have hu8 := prodList_inj hu4 hu4
  have hsc := hu8 hhdr
  cases I₁ with
  | mk V₁ K₁ L₁ P₁ W₁ B₁ orig₁ dest₁ hubs₁ od₁ arcs₁ dem₁ tt₁ hc₁ fc₁ ep₁ cap₁ pd₁ pe₁ bud₁ =>
  cases I₂ with
  | mk V₂ K₂ L₂ P₂ W₂ B₂ orig₂ dest₂ hubs₂ od₂ arcs₂ dem₂ tt₂ hc₂ fc₂ ep₂ cap₂ pd₂ pe₂ bud₂ =>
  dsimp only at hsc hbits
  injection hsc with hscL hscR
  injection hscL with hscLL hscLR
  injection hscR with hscRL hscRR
  injection hscLL with hV hK
  injection hscLR with hL hP
  injection hscRL with hW hB
  injection hscRR with hpd hbud
  subst hV; subst hK; subst hL; subst hP; subst hW; subst hB; subst hpd; subst hbud
  rw [mshcrpPayloadBits_def, mshcrpPayloadBits_def] at hbits
  dsimp only [encodeDemandBits, encodeTravelTimeBits, encodeHubCostBits,
    encodeExtraCapPenaltyBits, encodeHubCapBits, encodeProbExtraBits] at hbits
  have hlen_pe : ∀ f : Fin (K₁ + 1) → Fin (W₁ + 1) → Fin (B₁ + 1),
      ((List.finRange (K₁ + 1)).flatMap fun t ↦
        (List.finRange (W₁ + 1)).flatMap fun ω ↦ encodeFinEntry B₁ (f t ω)).length =
        (K₁ + 1) * ((W₁ + 1) * B₁) := fun f ↦
    length_flatMap_const_finRange _ _ _ fun _ ↦
      length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _
  have hlen_cap : ∀ f : Fin V₁ → Fin (L₁ + 1) → Fin (B₁ + 1),
      ((List.finRange V₁).flatMap fun h ↦
        (List.finRange (L₁ + 1)).flatMap fun l ↦ encodeFinEntry B₁ (f h l)).length =
        V₁ * ((L₁ + 1) * B₁) := fun f ↦
    length_flatMap_const_finRange _ _ _ fun _ ↦
      length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _
  have hlen_ep : ∀ f : Fin V₁ → Fin (B₁ + 1),
      ((List.finRange V₁).flatMap fun h ↦ encodeFinEntry B₁ (f h)).length = V₁ * B₁ := fun f ↦
    length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _
  have hlen_hc : ∀ f : Fin V₁ → Fin (L₁ + 1) → Fin (L₁ + 1) → Fin (B₁ + 1),
      ((List.finRange V₁).flatMap fun h ↦
        (List.finRange (L₁ + 1)).flatMap fun l₁ ↦
          (List.finRange (L₁ + 1)).flatMap fun l₂ ↦ encodeFinEntry B₁ (f h l₁ l₂)).length =
        V₁ * ((L₁ + 1) * ((L₁ + 1) * B₁)) := fun f ↦
    length_flatMap_const_finRange _ _ _ fun _ ↦
      length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _
  have hlen_tt : ∀ f : Fin (K₁ + 1) → Fin (P₁ + 1) → Fin (W₁ + 1) →
      (Fin V₁ × Fin V₁) → Fin (B₁ + 1),
      ((List.finRange (K₁ + 1)).flatMap fun t ↦
        (List.finRange (P₁ + 1)).flatMap fun φ ↦
          (List.finRange (W₁ + 1)).flatMap fun ω ↦
            (List.finRange V₁).flatMap fun i ↦
              (List.finRange V₁).flatMap fun j ↦ encodeFinEntry B₁ (f t φ ω (i, j))).length =
        (K₁ + 1) * ((P₁ + 1) * ((W₁ + 1) * (V₁ * (V₁ * B₁)))) := fun f ↦
    length_flatMap_const_finRange _ _ _ fun _ ↦
      length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦
          length_flatMap_const_finRange _ _ _ fun _ ↦
            length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _
  have hlen_dem : ∀ f : Fin (K₁ + 1) → Fin (P₁ + 1) → Fin (W₁ + 1) →
      Fin V₁ → Fin V₁ → Fin (B₁ + 1),
      ((List.finRange (K₁ + 1)).flatMap fun t ↦
        (List.finRange (P₁ + 1)).flatMap fun φ ↦
          (List.finRange (W₁ + 1)).flatMap fun ω ↦
            (List.finRange V₁).flatMap fun o ↦
              (List.finRange V₁).flatMap fun d ↦ encodeFinEntry B₁ (f t φ ω o d)).length =
        (K₁ + 1) * ((P₁ + 1) * ((W₁ + 1) * (V₁ * (V₁ * B₁)))) := fun f ↦
    length_flatMap_const_finRange _ _ _ fun _ ↦
      length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦
          length_flatMap_const_finRange _ _ _ fun _ ↦
            length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _
  simp only [List.append_assoc] at hbits
  obtain ⟨horig, hbits⟩ := append_inj_of_length_eq
    ((encodeVertexSet_len orig₁).trans (encodeVertexSet_len orig₂).symm) hbits
  obtain ⟨hdest, hbits⟩ := append_inj_of_length_eq
    ((encodeVertexSet_len dest₁).trans (encodeVertexSet_len dest₂).symm) hbits
  obtain ⟨hhubs, hbits⟩ := append_inj_of_length_eq
    ((encodeVertexSet_len hubs₁).trans (encodeVertexSet_len hubs₂).symm) hbits
  obtain ⟨hod, hbits⟩ := append_inj_of_length_eq
    ((encodePairSet_len od₁).trans (encodePairSet_len od₂).symm) hbits
  obtain ⟨harcs, hbits⟩ := append_inj_of_length_eq
    ((encodePairSet_len arcs₁).trans (encodePairSet_len arcs₂).symm) hbits
  obtain ⟨hdem, hbits⟩ := append_inj_of_length_eq
    ((hlen_dem dem₁).trans (hlen_dem dem₂).symm) hbits
  obtain ⟨htt, hbits⟩ := append_inj_of_length_eq
    ((hlen_tt tt₁).trans (hlen_tt tt₂).symm) hbits
  obtain ⟨hhc, hbits⟩ := append_inj_of_length_eq
    ((hlen_hc hc₁).trans (hlen_hc hc₂).symm) hbits
  obtain ⟨hfc, hbits⟩ := append_inj_of_length_eq
    ((length_encodeFinEntry B₁ fc₁).trans (length_encodeFinEntry B₁ fc₂).symm) hbits
  obtain ⟨hep, hbits⟩ := append_inj_of_length_eq
    ((hlen_ep ep₁).trans (hlen_ep ep₂).symm) hbits
  obtain ⟨hcap, hpe⟩ := append_inj_of_length_eq
    ((hlen_cap cap₁).trans (hlen_cap cap₂).symm) hbits
  have e_orig := encodeVertexSet_inj V₁ horig
  have e_dest := encodeVertexSet_inj V₁ hdest
  have e_hubs := encodeVertexSet_inj V₁ hhubs
  have e_od := encodePairSet_inj V₁ hod
  have e_arcs := encodePairSet_inj V₁ harcs
  have e_fc := encodeFinEntry_injective B₁ hfc
  have e_ep : ep₁ = ep₂ := funext fun h ↦ encodeFinEntry_injective B₁ <|
    flatMap_inj_of_const_len (fun _ _ ↦ length_encodeFinEntry _ _)
      (fun _ _ ↦ length_encodeFinEntry _ _) hep h (List.mem_finRange h)
  have e_cap : cap₁ = cap₂ := funext fun h ↦ funext fun l ↦ encodeFinEntry_injective B₁ <|
    flatMap_inj_of_const_len (fun _ _ ↦ length_encodeFinEntry _ _)
      (fun _ _ ↦ length_encodeFinEntry _ _)
      (flatMap_inj_of_const_len
        (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
        (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
        hcap h (List.mem_finRange h))
      l (List.mem_finRange l)
  have e_pe : pe₁ = pe₂ := funext fun t ↦ funext fun ω ↦ encodeFinEntry_injective B₁ <|
    flatMap_inj_of_const_len (fun _ _ ↦ length_encodeFinEntry _ _)
      (fun _ _ ↦ length_encodeFinEntry _ _)
      (flatMap_inj_of_const_len
        (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
        (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
        hpe t (List.mem_finRange t))
      ω (List.mem_finRange ω)
  have e_hc : hc₁ = hc₂ := funext fun h ↦ funext fun l₁ ↦ funext fun l₂ ↦
    encodeFinEntry_injective B₁ <|
      flatMap_inj_of_const_len (fun _ _ ↦ length_encodeFinEntry _ _)
        (fun _ _ ↦ length_encodeFinEntry _ _)
        (flatMap_inj_of_const_len
          (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
          (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
          (flatMap_inj_of_const_len
            (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
              length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
            (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
              length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
            hhc h (List.mem_finRange h))
          l₁ (List.mem_finRange l₁))
        l₂ (List.mem_finRange l₂)
  have e_dem : dem₁ = dem₂ := by
    funext t φ ω o d
    have h1 := flatMap_inj_of_const_len
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦
          length_flatMap_const_finRange _ _ _ fun _ ↦
            length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦
          length_flatMap_const_finRange _ _ _ fun _ ↦
            length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      hdem t (List.mem_finRange t)
    have h2 := flatMap_inj_of_const_len
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦
          length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦
          length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      h1 φ (List.mem_finRange φ)
    have h3 := flatMap_inj_of_const_len
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      h2 ω (List.mem_finRange ω)
    have h4 := flatMap_inj_of_const_len
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      h3 o (List.mem_finRange o)
    have h5 := flatMap_inj_of_const_len
      (fun _ _ ↦ length_encodeFinEntry _ _) (fun _ _ ↦ length_encodeFinEntry _ _)
      h4 d (List.mem_finRange d)
    exact encodeFinEntry_injective B₁ h5
  have e_tt : tt₁ = tt₂ := by
    funext t φ ω ⟨i, j⟩
    have h1 := flatMap_inj_of_const_len
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦
          length_flatMap_const_finRange _ _ _ fun _ ↦
            length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦
          length_flatMap_const_finRange _ _ _ fun _ ↦
            length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      htt t (List.mem_finRange t)
    have h2 := flatMap_inj_of_const_len
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦
          length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦
          length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      h1 φ (List.mem_finRange φ)
    have h3 := flatMap_inj_of_const_len
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦
        length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      h2 ω (List.mem_finRange ω)
    have h4 := flatMap_inj_of_const_len
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      (fun _ _ ↦ length_flatMap_const_finRange _ _ _ fun _ ↦ length_encodeFinEntry _ _)
      h3 i (List.mem_finRange i)
    have h5 := flatMap_inj_of_const_len
      (fun _ _ ↦ length_encodeFinEntry _ _) (fun _ _ ↦ length_encodeFinEntry _ _)
      h4 j (List.mem_finRange j)
    exact encodeFinEntry_injective B₁ h5
  subst e_orig; subst e_dest; subst e_hubs; subst e_od; subst e_arcs
  subst e_dem; subst e_tt; subst e_hc; subst e_fc; subst e_ep; subst e_cap; subst e_pe
  rfl


end Papers.arxiv_2406_16010

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
public import Papers.arxiv_2404_01733.AntiCompactness

/-!
# Creatures Living on Trees: Rosenthal's Spaces $S = X_{\mathcal{A}}$ and $B = X_{\mathcal{C}}$

This module formalizes Section 4.B (`\subsection{Creatures living on trees}`, Examples 4.3 and 4.4)
of *The zoo of combinatorial Banach spaces* (`arXiv:2404.01733`) under standard Lean axioms:

1. **Dyadic tree families (`treeAntichains`, `treeChains`)**: finite antichains $\mathcal{A}$ and
   finite chains $\mathcal{C}$ on $2^{<\mathbb{N}}$, with isometric copies of $c_0$ and $\ell_1$
   along infinite branches and infinite antichains.
2. **Example 4.3**: canonical linear isometry
   $M(2^{\mathbb{N}}) \hookrightarrow \mathrm{FIN}(\mathcal{A})$ (`radonMeasureToFinAntichains`) via
   $x_\mu(t) = \mu([t])$.
3. **Example 4.4**: dual linear isometric equivalences
   $X_{\mathcal{A}}^* \simeq_{\mathrm{isom}} \mathrm{FIN}(\mathcal{C})$ and
   $X_{\mathcal{C}}^* \simeq_{\mathrm{isom}} \mathrm{FIN}(\mathcal{A})$, closed dual-basis spans
   $[(a_t^*)] \simeq_{\mathrm{isom}} X_{\mathcal{C}}$ and
   $[(c_t^*)] \simeq_{\mathrm{isom}} X_{\mathcal{A}}$, and canonical linear isometry
   $C(2^{\mathbb{N}}) \hookrightarrow \mathrm{FIN}(\mathcal{C})$ (`continuousMapToFinChains`).

## Main declarations

- `Papers.arxiv_2404_01733.treeAntichains`, `Papers.arxiv_2404_01733.treeChains`,
  `Papers.arxiv_2404_01733.treeCylinder`, `Papers.arxiv_2404_01733.radonMeasureToFinAntichains`
- `Papers.arxiv_2404_01733.dualAntichainsEquivFinChains`,
  `Papers.arxiv_2404_01733.dualChainsEquivFinAntichains`,
  `Papers.arxiv_2404_01733.dualSpanAntichainsEquivCombChains`,
  `Papers.arxiv_2404_01733.dualSpanChainsEquivCombAntichains`,
  `Papers.arxiv_2404_01733.continuousMapToFinChains`

## Source correspondence

- `ZOO-fin.tex`, lines 475–494 (Examples 4.3 `\label{exa-antichains}`
  and 4.4 `\label{exa-chains}`).

## Formalization Notes

None in Section 4.B.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. Dyadic tree $2^{<\mathbb{N}}$, antichains $\mathcal{A}$, and chains $\mathcal{C}$ -/

section TreeFamilies

/-- Two nodes $s, t \in 2^{<\mathbb{N}}$ (`List Bool`) are comparable in the prefix order iff
$s \sqsubseteq t$ or $t \sqsubseteq s$. -/
def NodesComparable (s t : List Bool) : Prop :=
  s <+: t ∨ t <+: s

theorem nodesComparable_def (s t : List Bool) :
    NodesComparable s t ↔ s <+: t ∨ t <+: s := Iff.rfl

/-- Two nodes $s, t \in 2^{<\mathbb{N}}$ are incomparable iff neither is a prefix of the other. -/
def NodesIncomparable (s t : List Bool) : Prop :=
  ¬ (s <+: t) ∧ ¬ (t <+: s)

theorem nodesIncomparable_def (s t : List Bool) :
    NodesIncomparable s t ↔ ¬ (s <+: t) ∧ ¬ (t <+: s) := Iff.rfl

theorem NodesIncomparable.symm {s t : List Bool} (h : NodesIncomparable s t) :
    NodesIncomparable t s :=
  ⟨h.2, h.1⟩

theorem NodesComparable.symm {s t : List Bool} (h : NodesComparable s t) :
    NodesComparable t s :=
  Or.symm h

theorem NodesIncomparable.not_comparable {s t : List Bool} (h : NodesIncomparable s t) :
    ¬ NodesComparable s t := by
  rintro (hst | hts)
  · exact h.1 hst
  · exact h.2 hts

theorem eq_of_prefix_of_length_eq {s t : List Bool} (h : s <+: t) (hlen : s.length = t.length) :
    s = t := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b s ih =>
    cases t with
    | nil => simp at hlen
    | cons c t =>
      rw [List.cons_prefix_cons] at h
      rcases h with ⟨rfl, hst⟩
      exact congrArg (b :: ·) (ih hst (Nat.succ.inj hlen))

theorem prefix_antisymm {s t : List Bool} (hst : s <+: t) (hts : t <+: s) : s = t :=
  eq_of_prefix_of_length_eq hst (le_antisymm hst.length_le hts.length_le)

/-- **Example 4.3 (`\label{exa-antichains}`, `ZOO-fin.tex:478`)**: the family $\mathcal{A}$ of all
finite antichains in the dyadic tree $2^{<\mathbb{N}}$. -/
def treeAntichains : Set (Set (List Bool)) :=
  {F ∈ finiteSubsets (List Bool) | F.Pairwise NodesIncomparable}

theorem treeAntichains_def :
    treeAntichains = {F ∈ finiteSubsets (List Bool) | F.Pairwise NodesIncomparable} := by rfl

/-- **Example 4.4 (`\label{exa-chains}`, `ZOO-fin.tex:486`)**: the family $\mathcal{C}$ of all
finite chains in the dyadic tree $2^{<\mathbb{N}}$. -/
def treeChains : Set (Set (List Bool)) :=
  {E ∈ finiteSubsets (List Bool) | ∀ s ∈ E, ∀ t ∈ E, NodesComparable s t}

theorem treeChains_def :
    treeChains = {E ∈ finiteSubsets (List Bool) | ∀ s ∈ E, ∀ t ∈ E, NodesComparable s t} := by rfl

instance instIsFHCTreeAntichains : IsFHC treeAntichains where
  empty_mem := ⟨mem_finiteSubsets_iff.mpr finite_empty, pairwise_empty _⟩
  subset_mem {_ _} hAB hB :=
    ⟨mem_finiteSubsets_iff.mpr ((mem_finiteSubsets_iff.mp hB.1).subset hAB), hB.2.mono hAB⟩
  covers t := ⟨{t}, ⟨mem_finiteSubsets_iff.mpr (finite_singleton t), pairwise_singleton t _⟩,
    mem_singleton t⟩
  finite _ hF := mem_finiteSubsets_iff.mp hF.1

instance instIsFHCTreeChains : IsFHC treeChains where
  empty_mem := ⟨mem_finiteSubsets_iff.mpr finite_empty, fun _ h ↦ False.elim h⟩
  subset_mem {_ _} hAB hB :=
    ⟨mem_finiteSubsets_iff.mpr ((mem_finiteSubsets_iff.mp hB.1).subset hAB),
      fun s hs t ht ↦ hB.2 s (hAB hs) t (hAB ht)⟩
  covers t := ⟨{t}, ⟨mem_finiteSubsets_iff.mpr (finite_singleton t), by
      intro s hs u hu
      rw [mem_singleton_iff.mp hs, mem_singleton_iff.mp hu]
      exact Or.inl (List.prefix_refl _)⟩,
    mem_singleton t⟩
  finite _ hE := mem_finiteSubsets_iff.mp hE.1

/-- Every antichain and every chain in $2^{<\mathbb{N}}$ meet in at most one node. -/
theorem subsingleton_inter_of_antichain_of_chain {F E : Set (List Bool)}
    (hF : F ∈ treeAntichains) (hE : E ∈ treeChains) : (F ∩ E).Subsingleton := by
  intro s hs t ht
  by_contra hne
  exact (hF.2 hs.1 ht.1 hne).not_comparable (hE.2 s hs.2 t ht.2)

/-- Shift operator $\sigma(\alpha)(n) = \alpha(n + 1)$ on $2^{\mathbb{N}}$. -/
def shiftCantor (α : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ α (n + 1)

theorem shiftCantor_def (α : ℕ → Bool) : shiftCantor α = fun n ↦ α (n + 1) := by rfl

theorem continuous_shiftCantor : Continuous shiftCantor :=
  continuous_pi fun n ↦ continuous_apply (n + 1)

theorem measurable_shiftCantor : Measurable shiftCantor :=
  continuous_shiftCantor.measurable

/-- Prefix of length $n$ extracted from an infinite binary sequence $\alpha \in 2^{\mathbb{N}}$. -/
def cantorPrefix : (ℕ → Bool) → ℕ → List Bool
  | _, 0 => []
  | α, n + 1 => α 0 :: cantorPrefix (shiftCantor α) n

@[simp]
theorem length_cantorPrefix (α : ℕ → Bool) (n : ℕ) : (cantorPrefix α n).length = n := by
  induction n generalizing α with
  | zero => rfl
  | succ n ih => simp [cantorPrefix, ih]

theorem cantorPrefix_injective_length (α : ℕ → Bool) : Injective (cantorPrefix α) := by
  intro m n h
  rw [← length_cantorPrefix α m, ← length_cantorPrefix α n, h]

theorem cantorPrefix_prefix_of_le (α : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    cantorPrefix α m <+: cantorPrefix α n := by
  induction m generalizing α n with
  | zero => exact List.nil_prefix
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      simpa [cantorPrefix] using ih (shiftCantor α) (Nat.le_of_succ_le_succ hmn)

/-- Infinite branch $B_\alpha = \{\alpha \upharpoonright n : n \in \mathbb{N}\} \subseteq
2^{<\mathbb{N}}$ determined by $\alpha \in 2^{\mathbb{N}}$. -/
def branchSet (α : ℕ → Bool) : Set (List Bool) :=
  range (cantorPrefix α)

theorem branchSet_def (α : ℕ → Bool) : branchSet α = range (cantorPrefix α) := by rfl

theorem infinite_branchSet (α : ℕ → Bool) : (branchSet α).Infinite :=
  infinite_range_of_injective (cantorPrefix_injective_length α)

private theorem subsingleton_of_ncard_le_one {X : Type*} {G : Set X} (hfin : G.Finite)
    (hcard : G.ncard ≤ 1) : G.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have hpair : ({x, y} : Set X) ⊆ G := by
    intro z hz
    rcases mem_insert_iff.mp hz with rfl | hzy
    · exact hx
    · exact mem_singleton_iff.mp hzy ▸ hy
  have h2 := ncard_le_ncard hpair hfin
  rw [ncard_pair hxy] at h2
  omega

private def combSpaceCongr {Ω : Type*} {𝒞 𝒟 : Set (Set Ω)} [IsCover 𝒞] [IsCover 𝒟]
    (h : 𝒞 = 𝒟) : CombSpace 𝒞 ≃ₗᵢ[ℝ] CombSpace 𝒟 := by
  subst h
  exact LinearIsometryEquiv.refl ℝ (CombSpace 𝒞)

theorem restrictFamily_treeAntichains_branchSet (α : ℕ → Bool) :
    restrictFamily treeAntichains (branchSet α) = atMostSubsets (branchSet α) 1 := by
  ext G
  rw [mem_restrictFamily_iff, mem_atMostSubsets_iff, treeAntichains_def]
  change (Subtype.val '' G ∈ finiteSubsets (List Bool) ∧
    (Subtype.val '' G).Pairwise NodesIncomparable) ↔ G.Finite ∧ G.ncard ≤ 1
  rw [mem_finiteSubsets_iff]
  refine ⟨fun ⟨hfin, hanti⟩ ↦ ⟨hfin.of_finite_image Subtype.val_injective.injOn, ?_⟩,
    fun ⟨hGfin, hcard⟩ ↦ ⟨hGfin.image Subtype.val, ?_⟩⟩
  · have hsub1 : G.Subsingleton := by
      rintro ⟨_, ⟨m, rfl⟩⟩ hm ⟨_, ⟨n, rfl⟩⟩ hn
      apply Subtype.ext
      by_contra hne
      have hex := hanti (mem_image_of_mem _ hm) (mem_image_of_mem _ hn) hne
      rcases le_total m n with hmn | hnm
      · exact hex.1 (cantorPrefix_prefix_of_le α hmn)
      · exact hex.2 (cantorPrefix_prefix_of_le α hnm)
    rcases hsub1.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
  · rcases (subsingleton_of_ncard_le_one hGfin hcard).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
    · simp
    · simp

theorem restrictFamily_treeChains_branchSet (α : ℕ → Bool) :
    restrictFamily treeChains (branchSet α) = finiteSubsets (branchSet α) := by
  ext G
  rw [mem_restrictFamily_iff, treeChains_def, mem_finiteSubsets_iff]
  change (Subtype.val '' G ∈ finiteSubsets (List Bool) ∧
    ∀ s ∈ Subtype.val '' G, ∀ t ∈ Subtype.val '' G, NodesComparable s t) ↔ G.Finite
  rw [mem_finiteSubsets_iff]
  refine ⟨fun ⟨hfin, _⟩ ↦ hfin.of_finite_image Subtype.val_injective.injOn,
    fun hGfin ↦ ⟨hGfin.image Subtype.val, ?_⟩⟩
  rintro _ ⟨⟨_, ⟨m, rfl⟩⟩, _, rfl⟩ _ ⟨⟨_, ⟨n, rfl⟩⟩, _, rfl⟩
  rcases le_total m n with hmn | hnm
  · exact Or.inl (cantorPrefix_prefix_of_le α hmn)
  · exact Or.inr (cantorPrefix_prefix_of_le α hnm)

private theorem reindexFamily_atMostOne {Ω : Type*} (e : ℕ ≃ Ω) :
    reindexFamily e (atMostSubsets Ω 1) = atMostSubsets ℕ 1 := by
  ext E
  rw [mem_reindexFamily_iff, mem_atMostSubsets_iff, mem_atMostSubsets_iff,
    finite_image_iff e.injective.injOn, ncard_image_of_injective E e.injective]

/-- Restricting $S = X_{\mathcal{A}}$ to any infinite branch $B_\alpha$ yields a linear isometric
copy of $c_0$. -/
def CombSpace.branchAntichainsEquivC0 (α : ℕ → Bool) :
    CombSpace (restrictFamily treeAntichains (branchSet α)) ≃ₗᵢ[ℝ] C₀(ℕ, ℝ) :=
  let e : ℕ ≃ branchSet α := Equiv.ofInjective (cantorPrefix α) (cantorPrefix_injective_length α)
  (combSpaceCongr (restrictFamily_treeAntichains_branchSet α)).trans
    ((CombSpace.reindexLinearIsometryEquiv e (atMostSubsets (branchSet α) 1)).symm.trans
      ((combSpaceCongr (reindexFamily_atMostOne e)).trans
        (CombSpace.atMostOneEquivZeroAtInfty ℕ)))

/-- Restricting $B = X_{\mathcal{C}}$ to any infinite branch $B_\alpha$ yields a linear isometric
copy of $\ell_1(B_\alpha)$. -/
def CombSpace.branchChainsEquivLpOne (α : ℕ → Bool) :
    CombSpace (restrictFamily treeChains (branchSet α)) ≃ₗᵢ[ℝ]
      lp (fun _ : branchSet α ↦ ℝ) 1 :=
  (combSpaceCongr (restrictFamily_treeChains_branchSet α)).trans
    (CombSpace.finiteSubsetsEquivLpOne (branchSet α))

/-- Prefix-free encoding `antiWord : List Bool → List Bool` mapping $2^{<\mathbb{N}}$ injectively
onto an infinite pairwise-incomparable antichain inside $2^{<\mathbb{N}}$. -/
def antiWord : List Bool → List Bool
  | [] => [false]
  | b :: w => true :: b :: antiWord w

/-- Partial inverse decoding `antiWord w` back to `some w` and all other nodes to `none`. -/
def antiDecode : List Bool → Option (List Bool)
  | [false] => some []
  | true :: b :: u => Option.map (b :: ·) (antiDecode u)
  | _ => none

@[simp]
theorem antiDecode_antiWord (w : List Bool) : antiDecode (antiWord w) = some w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [antiWord, antiDecode, ih]

theorem eq_antiWord_of_antiDecode_eq_some {t w : List Bool} (h : antiDecode t = some w) :
    t = antiWord w := by
  match t with
  | [] => simp [antiDecode] at h
  | [false] =>
    simp only [antiDecode, Option.some.injEq] at h
    subst h; rfl
  | [true] => simp [antiDecode] at h
  | false :: _ :: _ => simp [antiDecode] at h
  | true :: b :: u =>
    simp only [antiDecode, Option.map_eq_some_iff] at h
    rcases h with ⟨v, hv, rfl⟩
    rw [antiWord, eq_antiWord_of_antiDecode_eq_some hv]

theorem antiWord_injective : Injective antiWord := fun u v h ↦ by
  have hd := congrArg antiDecode h
  simpa using hd

theorem eq_of_antiWord_prefix {u v : List Bool} (h : antiWord u <+: antiWord v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v => simp [antiWord] at h
  | cons b u ih =>
    cases v with
    | nil => simp [antiWord] at h
    | cons c v =>
      simp only [antiWord, List.cons_prefix_cons, true_and] at h
      rcases h with ⟨rfl, huv⟩
      exact congrArg (b :: ·) (ih huv)

theorem nodesIncomparable_antiWord {u v : List Bool} (hne : u ≠ v) :
    NodesIncomparable (antiWord u) (antiWord v) :=
  ⟨fun h ↦ hne (eq_of_antiWord_prefix h), fun h ↦ hne (eq_of_antiWord_prefix h).symm⟩

theorem restrictFamily_treeAntichains_range_antiWord :
    restrictFamily treeAntichains (range antiWord) = finiteSubsets (range antiWord) := by
  ext G
  rw [mem_restrictFamily_iff, treeAntichains_def, mem_finiteSubsets_iff]
  change (Subtype.val '' G ∈ finiteSubsets (List Bool) ∧
    (Subtype.val '' G).Pairwise NodesIncomparable) ↔ G.Finite
  rw [mem_finiteSubsets_iff]
  refine ⟨fun ⟨hfin, _⟩ ↦ hfin.of_finite_image Subtype.val_injective.injOn,
    fun hGfin ↦ ⟨hGfin.image Subtype.val, ?_⟩⟩
  rintro _ ⟨⟨_, ⟨u, rfl⟩⟩, _, rfl⟩ _ ⟨⟨_, ⟨v, rfl⟩⟩, _, rfl⟩ hne
  exact nodesIncomparable_antiWord fun huv ↦ hne (congrArg antiWord huv)

/-- Restricting $S = X_{\mathcal{A}}$ to the infinite antichain `range antiWord` yields a linear
isometric copy of $\ell_1$. -/
def CombSpace.antichainSetEquivLpOne :
    CombSpace (restrictFamily treeAntichains (range antiWord)) ≃ₗᵢ[ℝ]
      lp (fun _ : range antiWord ↦ ℝ) 1 :=
  (combSpaceCongr restrictFamily_treeAntichains_range_antiWord).trans
    (CombSpace.finiteSubsetsEquivLpOne (range antiWord))

/-- Restricting $B = X_{\mathcal{C}}$ to the infinite antichain `antiWord '' range (fun n ↦ ...)`
yields a linear isometric copy of $c_0$. -/
def CombSpace.antichainNatChainsEquivC0 :
    CombSpace (restrictFamily treeChains
      (range fun n : ℕ ↦ antiWord (List.replicate n true))) ≃ₗᵢ[ℝ] C₀(ℕ, ℝ) := by
  let f : ℕ → List Bool := fun n ↦ antiWord (List.replicate n true)
  have hf : Injective f := fun m n h ↦ by
    simpa using congrArg List.length (antiWord_injective h)
  let e : ℕ ≃ range f := Equiv.ofInjective f hf
  have hrest : restrictFamily treeChains (range f) = atMostSubsets (range f) 1 := by
    ext G
    rw [mem_restrictFamily_iff, mem_atMostSubsets_iff, treeChains_def]
    change (Subtype.val '' G ∈ finiteSubsets (List Bool) ∧
      ∀ s ∈ Subtype.val '' G, ∀ t ∈ Subtype.val '' G, NodesComparable s t) ↔
      G.Finite ∧ G.ncard ≤ 1
    rw [mem_finiteSubsets_iff]
    refine ⟨fun ⟨hfin, hch⟩ ↦ ⟨hfin.of_finite_image Subtype.val_injective.injOn, ?_⟩,
      fun ⟨hGfin, hcard⟩ ↦ ⟨hGfin.image Subtype.val, ?_⟩⟩
    · have hsub1 : G.Subsingleton := by
        rintro ⟨_, ⟨m, rfl⟩⟩ hm ⟨_, ⟨n, rfl⟩⟩ hn
        apply Subtype.ext
        by_contra hne
        exact (nodesIncomparable_antiWord fun hmn ↦ hne (by
            have hl : m = n := by simpa using congrArg List.length hmn
            simp [f, hl])).not_comparable
          (hch _ (mem_image_of_mem _ hm) _ (mem_image_of_mem _ hn))
      rcases hsub1.eq_empty_or_singleton with rfl | ⟨x, rfl⟩ <;> simp
    · rcases (subsingleton_of_ncard_le_one hGfin hcard).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
      · simp
      · intro s hs t ht
        rw [image_singleton] at hs ht
        rw [mem_singleton_iff.mp hs, mem_singleton_iff.mp ht]
        exact Or.inl (List.prefix_refl _)
  exact (combSpaceCongr hrest).trans
    ((CombSpace.reindexLinearIsometryEquiv e (atMostSubsets (range f) 1)).symm.trans
      ((combSpaceCongr (reindexFamily_atMostOne e)).trans
        (CombSpace.atMostOneEquivZeroAtInfty ℕ)))

end TreeFamilies

/-! ### 2. Example 4.3: Canonical isometric copy of $M(2^{\mathbb{N}})$ in
$\mathrm{FIN}(\mathcal{A})$ -/

section MeasureEmbedding

/-- Basic clopen cylinder $[t] = \{\alpha \in 2^{\mathbb{N}} : \alpha \text{ extends } t\}$
associated to a node $t \in 2^{<\mathbb{N}}$ (`ZOO-fin.tex:481`). -/
def treeCylinder : List Bool → Set (ℕ → Bool)
  | [] => univ
  | b :: t => {α : ℕ → Bool | α 0 = b} ∩ shiftCantor ⁻¹' treeCylinder t

@[simp]
theorem treeCylinder_nil : treeCylinder [] = univ := by rfl

@[simp]
theorem treeCylinder_cons (b : Bool) (t : List Bool) :
    treeCylinder (b :: t) = {α : ℕ → Bool | α 0 = b} ∩ shiftCantor ⁻¹' treeCylinder t := by rfl

/-- Zero-padded extension `padFalse t : ℕ → Bool` of $t \in 2^{<\mathbb{N}}$ by `false`. -/
def padFalse : List Bool → (ℕ → Bool)
  | [], _ => false
  | b :: _, 0 => b
  | _ :: t, n + 1 => padFalse t n

theorem mem_treeCylinder_padFalse (t : List Bool) : padFalse t ∈ treeCylinder t := by
  induction t with
  | nil => trivial
  | cons b t ih => exact ⟨rfl, ih⟩

theorem mem_treeCylinder_iff (t : List Bool) (α : ℕ → Bool) :
    α ∈ treeCylinder t ↔ ∀ (i : ℕ) (hi : i < t.length), α i = t[i] := by
  induction t generalizing α with
  | nil => simp
  | cons b t ih =>
    simp only [treeCylinder_cons, mem_inter_iff, mem_preimage, ih, List.length_cons]
    refine ⟨fun ⟨h0, hrest⟩ i hi ↦ ?_, fun h ↦ ⟨h 0 (Nat.zero_lt_succ _), fun j hj ↦ ?_⟩⟩
    · cases i with
      | zero => exact h0
      | succ j => exact hrest j (Nat.lt_of_succ_lt_succ hi)
    · exact h (j + 1) (Nat.succ_lt_succ hj)

theorem isOpen_treeCylinder (t : List Bool) : IsOpen (treeCylinder t) := by
  induction t with
  | nil => exact isOpen_univ
  | cons b t ih =>
    exact (isOpen_discrete ({b} : Set Bool) |>.preimage (continuous_apply 0)).inter
      (ih.preimage continuous_shiftCantor)

theorem isClosed_treeCylinder (t : List Bool) : IsClosed (treeCylinder t) := by
  induction t with
  | nil => exact isClosed_univ
  | cons b t ih =>
    exact (isClosed_discrete ({b} : Set Bool) |>.preimage (continuous_apply 0)).inter
      (ih.preimage continuous_shiftCantor)

theorem measurableSet_treeCylinder (t : List Bool) : MeasurableSet (treeCylinder t) :=
  (isOpen_treeCylinder t).measurableSet

theorem treeCylinder_anti {s t : List Bool} (h : s <+: t) : treeCylinder t ⊆ treeCylinder s := by
  induction s generalizing t with
  | nil => exact subset_univ _
  | cons b s ih =>
    cases t with
    | nil => simp at h
    | cons c t =>
      rw [List.cons_prefix_cons] at h
      rcases h with ⟨rfl, hst⟩
      exact inter_subset_inter_right _ (preimage_mono (ih hst))

theorem nodesComparable_of_nonempty_inter_treeCylinder {s t : List Bool}
    (hne : (treeCylinder s ∩ treeCylinder t).Nonempty) : NodesComparable s t := by
  induction s generalizing t with
  | nil => exact Or.inl List.nil_prefix
  | cons b s ih =>
    cases t with
    | nil => exact Or.inr List.nil_prefix
    | cons c t =>
      rcases hne with ⟨α, ⟨hb, hs⟩, ⟨hc, ht⟩⟩
      have hbc : b = c := hb.symm.trans hc
      subst hbc
      rcases ih ⟨shiftCantor α, hs, ht⟩ with hst | hts
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, hst⟩)
      · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, hts⟩)

theorem disjoint_treeCylinder_of_incomparable {s t : List Bool} (h : NodesIncomparable s t) :
    Disjoint (treeCylinder s) (treeCylinder t) := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra hne
  exact h.not_comparable
    (nodesComparable_of_nonempty_inter_treeCylinder (nonempty_iff_ne_empty.mpr hne))

/-- Finite set $2^N$ of binary words of exact length $N$. -/
def levelWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (levelWords n).biUnion fun t ↦ {false :: t, true :: t}

@[simp]
theorem mem_levelWords_iff {n : ℕ} {t : List Bool} : t ∈ levelWords n ↔ t.length = n := by
  induction n generalizing t with
  | zero =>
    cases t with
    | nil => simp [levelWords]
    | cons _ _ => simp [levelWords]
  | succ n ih =>
    simp only [levelWords, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, ih]
    cases t with
    | nil => simp
    | cons b u =>
      cases b <;> simp

theorem levelWords_mem_treeAntichains (n : ℕ) :
    (levelWords n : Set (List Bool)) ∈ treeAntichains := by
  refine ⟨mem_finiteSubsets_iff.mpr (Finset.finite_toSet _), ?_⟩
  intro s hs t ht hne
  have hlen : s.length = t.length :=
    (mem_levelWords_iff.mp (Finset.mem_coe.mp hs)).trans
      (mem_levelWords_iff.mp (Finset.mem_coe.mp ht)).symm
  exact ⟨fun h ↦ hne (eq_of_prefix_of_length_eq h hlen),
    fun h ↦ hne (eq_of_prefix_of_length_eq h hlen.symm).symm⟩

theorem mem_treeCylinder_cantorPrefix (α : ℕ → Bool) (n : ℕ) :
    α ∈ treeCylinder (cantorPrefix α n) := by
  induction n generalizing α with
  | zero => trivial
  | succ n ih => exact ⟨rfl, ih (shiftCantor α)⟩

theorem eq_cantorPrefix_of_mem_levelWords {α : ℕ → Bool} {n : ℕ} {u : List Bool}
    (hu : u ∈ levelWords n) (hα : α ∈ treeCylinder u) : u = cantorPrefix α n := by
  have hcomp := nodesComparable_of_nonempty_inter_treeCylinder
    ⟨α, hα, mem_treeCylinder_cantorPrefix α n⟩
  have hlen : u.length = (cantorPrefix α n).length :=
    (mem_levelWords_iff.mp hu).trans (length_cantorPrefix α n).symm
  rcases hcomp with h | h
  · exact eq_of_prefix_of_length_eq h hlen
  · exact (eq_of_prefix_of_length_eq h hlen.symm).symm

private def cylUnion (F : Finset (List Bool)) : Set (ℕ → Bool) :=
  ⋃ u ∈ F, treeCylinder u

private theorem measurableSet_cylUnion (F : Finset (List Bool)) :
    MeasurableSet (cylUnion F) :=
  Finset.measurableSet_biUnion F fun u _ ↦ measurableSet_treeCylinder u

private theorem mem_cylUnion_levelWords_iff {n : ℕ} {F : Finset (List Bool)}
    (hF : F ⊆ levelWords n) (α : ℕ → Bool) :
    α ∈ cylUnion F ↔ cantorPrefix α n ∈ F := by
  simp only [cylUnion, mem_iUnion, exists_prop]
  refine ⟨fun ⟨u, huF, hα⟩ ↦ eq_cantorPrefix_of_mem_levelWords (hF huF) hα ▸ huF,
    fun hmem ↦ ⟨cantorPrefix α n, hmem, mem_treeCylinder_cantorPrefix α n⟩⟩

private theorem cylUnion_compl_levelWords {n : ℕ} {F : Finset (List Bool)}
    (hF : F ⊆ levelWords n) :
    (cylUnion F)ᶜ = cylUnion (levelWords n \ F) := by
  ext α
  rw [mem_compl_iff, mem_cylUnion_levelWords_iff hF,
    mem_cylUnion_levelWords_iff Finset.sdiff_subset, Finset.mem_sdiff]
  simp [mem_levelWords_iff]

private theorem cylUnion_refine_levelWords {n m : ℕ} (hnm : n ≤ m) {F : Finset (List Bool)}
    (hF : F ⊆ levelWords n) :
    ∃ F' : Finset (List Bool), F' ⊆ levelWords m ∧ cylUnion F' = cylUnion F := by
  classical
  let F' := (levelWords m).filter fun v ↦ ∃ u ∈ F, u <+: v
  refine ⟨F', Finset.filter_subset _ _, ?_⟩
  ext α
  rw [mem_cylUnion_levelWords_iff (Finset.filter_subset _ _), mem_cylUnion_levelWords_iff hF,
    Finset.mem_filter]
  refine ⟨fun ⟨_, u, huF, huv⟩ ↦ ?_, fun hmem ↦ ⟨by simp [mem_levelWords_iff],
    cantorPrefix α n, hmem, cantorPrefix_prefix_of_le α hnm⟩⟩
  have hαu : α ∈ treeCylinder u := treeCylinder_anti huv (mem_treeCylinder_cantorPrefix α m)
  rwa [← eq_cantorPrefix_of_mem_levelWords (hF huF) hαu]

private theorem cylUnion_union_exists {n₁ n₂ : ℕ} {F₁ F₂ : Finset (List Bool)}
    (hF₁ : F₁ ⊆ levelWords n₁) (hF₂ : F₂ ⊆ levelWords n₂) :
    ∃ (m : ℕ) (F : Finset (List Bool)),
      F ⊆ levelWords m ∧ cylUnion F = cylUnion F₁ ∪ cylUnion F₂ := by
  classical
  obtain ⟨F₁', hF₁', hEq₁⟩ := cylUnion_refine_levelWords (le_max_left n₁ n₂) hF₁
  obtain ⟨F₂', hF₂', hEq₂⟩ := cylUnion_refine_levelWords (le_max_right n₁ n₂) hF₂
  refine ⟨max n₁ n₂, F₁' ∪ F₂', Finset.union_subset hF₁' hF₂', ?_⟩
  rw [ ← hEq₁, ← hEq₂, cylUnion, cylUnion, cylUnion, Finset.set_biUnion_union]

private theorem symmDiff_compl_eq {X : Type*} (A B : Set X) :
    symmDiff Aᶜ Bᶜ = symmDiff A B := by
  ext x
  simp only [Set.mem_symmDiff, mem_compl_iff]
  tauto

private theorem symmDiff_union_subset_union {X : Type*} (A₁ A₂ B₁ B₂ : Set X) :
    symmDiff (A₁ ∪ A₂) (B₁ ∪ B₂) ⊆ symmDiff A₁ B₁ ∪ symmDiff A₂ B₂ := by
  intro x hx
  simp only [Set.mem_symmDiff, mem_union, not_or] at hx ⊢
  tauto

/-- Every Borel set $S \subseteq 2^{\mathbb{N}}$ can be approximated in symmetric difference by a
disjoint union of level-$N$ dyadic cylinders under any finite Borel measure $\nu$. -/
private theorem exists_levelWords_symmDiff_lt (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    {S : Set (ℕ → Bool)} (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (F : Finset (List Bool)),
      F ⊆ levelWords N ∧ ν.real (symmDiff S (cylUnion F)) < ε := by
  let P : Set (ℕ → Bool) → Prop := fun A ↦
    MeasurableSet A ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (N : ℕ) (F : Finset (List Bool)),
        F ⊆ levelWords N ∧ ν.real (symmDiff A (cylUnion F)) < δ
  have hP_empty : P ∅ := ⟨MeasurableSet.empty, fun δ hδ ↦ ⟨0, ∅, Finset.empty_subset _, by
    have h0 : cylUnion ∅ = ∅ := by simp [cylUnion]
    simpa [h0] using hδ⟩⟩
  have hP_compl : ∀ A, P A → P Aᶜ := fun A ⟨hAm, hA⟩ ↦ ⟨hAm.compl, fun δ hδ ↦ by
    obtain ⟨N, F, hF, hlt⟩ := hA δ hδ
    refine ⟨N, levelWords N \ F, Finset.sdiff_subset, ?_⟩
    rw [← cylUnion_compl_levelWords hF, symmDiff_compl_eq]
    exact hlt⟩
  have hP_union : ∀ A B, P A → P B → P (A ∪ B) := fun A B ⟨hAm, hA⟩ ⟨hBm, hB⟩ ↦
    ⟨hAm.union hBm, fun δ hδ ↦ by
      obtain ⟨N₁, F₁, hF₁, hlt₁⟩ := hA (δ / 2) (half_pos hδ)
      obtain ⟨N₂, F₂, hF₂, hlt₂⟩ := hB (δ / 2) (half_pos hδ)
      obtain ⟨M, F, hF, hEq⟩ := cylUnion_union_exists hF₁ hF₂
      refine ⟨M, F, hF, ?_⟩
      calc ν.real (symmDiff (A ∪ B) (cylUnion F))
          = ν.real (symmDiff (A ∪ B) (cylUnion F₁ ∪ cylUnion F₂)) := by rw [hEq]
        _ ≤ ν.real (symmDiff A (cylUnion F₁) ∪ symmDiff B (cylUnion F₂)) :=
            measureReal_mono (symmDiff_union_subset_union _ _ _ _)
        _ ≤ ν.real (symmDiff A (cylUnion F₁)) + ν.real (symmDiff B (cylUnion F₂)) :=
            measureReal_union_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hlt₁ hlt₂
        _ = δ := add_halves δ⟩
  have hP_fin_iUnion : ∀ (f : ℕ → Set (ℕ → Bool)), (∀ k, P (f k)) → ∀ m : ℕ,
      P (⋃ k < m, f k) := by
    intro f hf m
    induction m with
    | zero => simpa using hP_empty
    | succ m ih =>
      have heq : (⋃ k < m + 1, f k) = (⋃ k < m, f k) ∪ f m := by
        ext α
        simp only [mem_iUnion, mem_union, Nat.lt_succ_iff, le_iff_lt_or_eq]
        constructor
        · rintro ⟨k, hk | rfl, hα⟩
          · exact Or.inl ⟨k, hk, hα⟩
          · exact Or.inr hα
        · rintro (⟨k, hk, hα⟩ | hα)
          · exact ⟨k, Or.inl hk, hα⟩
          · exact ⟨m, Or.inr rfl, hα⟩
      rw [heq]
      exact hP_union _ _ ih (hf m)
  let ms : MeasurableSpace (ℕ → Bool) :=
    { MeasurableSet' := P
      measurableSet_empty := hP_empty
      measurableSet_compl := hP_compl
      measurableSet_iUnion := fun f hf ↦ ⟨MeasurableSet.iUnion fun k ↦ (hf k).1, fun δ hδ ↦ by
        let M : ℕ → Set (ℕ → Bool) := fun m ↦ ⋃ k < m, f k
        have hmono : Monotone M := fun m₁ m₂ hle α ↦ by
          simp only [M, mem_iUnion]
          exact fun ⟨k, hk, hα⟩ ↦ ⟨k, lt_of_lt_of_le hk hle, hα⟩
        have hiUnionM : (⋃ m, M m) = ⋃ k, f k := by
          ext α
          simp only [M, mem_iUnion]
          exact ⟨fun ⟨_, k, _, hα⟩ ↦ ⟨k, hα⟩, fun ⟨k, hα⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hα⟩⟩
        have htend_enn : Tendsto (fun m ↦ ν (M m)) atTop (𝓝 (ν (⋃ k, f k))) := by
          rw [← hiUnionM]
          exact tendsto_measure_iUnion_atTop hmono
        have htend : Tendsto (fun m ↦ ν.real (M m)) atTop (𝓝 (ν.real (⋃ k, f k))) := by
          simp only [measureReal_def]
          exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp htend_enn
        obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend (δ / 2) (half_pos hδ))
        have hm_lt := hm m le_rfl
        have hM_meas : MeasurableSet (M m) :=
          MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ (hf k).1
        have hM_sub : M m ⊆ ⋃ k, f k := fun α hα ↦ by
          rw [← hiUnionM]; exact mem_iUnion.mpr ⟨m, hα⟩
        have hdiff_real : ν.real (symmDiff (⋃ k, f k) (M m)) < δ / 2 := by
          have hsd : symmDiff (⋃ k, f k) (M m) = (⋃ k, f k) \ M m :=
            symmDiff_of_ge hM_sub
          rw [hsd, measureReal_sdiff hM_sub hM_meas]
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (measureReal_mono hM_sub)), neg_sub]
            at hm_lt
          exact hm_lt
        obtain ⟨N, F, hF, hFM⟩ := (hP_fin_iUnion f hf m).2 (δ / 2) (half_pos hδ)
        refine ⟨N, F, hF, ?_⟩
        calc ν.real (symmDiff (⋃ k, f k) (cylUnion F))
            ≤ ν.real (symmDiff (⋃ k, f k) (M m) ∪ symmDiff (M m) (cylUnion F)) :=
              measureReal_mono (symmDiff_triangle _ _ _)
          _ ≤ ν.real (symmDiff (⋃ k, f k) (M m)) + ν.real (symmDiff (M m) (cylUnion F)) :=
              measureReal_union_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add hdiff_real hFM
          _ = δ := add_halves δ⟩ }
  have hle : (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) ≤ ms := by
    refine iSup_le fun n ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun B _ ↦ ?_
    classical
    let F : Finset (List Bool) := (levelWords (n + 1)).filter fun u ↦ padFalse u n ∈ B
    have hF : F ⊆ levelWords (n + 1) := Finset.filter_subset _ _
    have heq : (fun α : ℕ → Bool ↦ α n) ⁻¹' B = cylUnion F := by
      ext α
      rw [mem_preimage, mem_cylUnion_levelWords_iff hF, Finset.mem_filter]
      have hlen : n < (cantorPrefix α (n + 1)).length := by simp
      have hαp := (mem_treeCylinder_iff _ α).mp (mem_treeCylinder_cantorPrefix α (n + 1)) n hlen
      have hpad := (mem_treeCylinder_iff _ (padFalse (cantorPrefix α (n + 1)))).mp
        (mem_treeCylinder_padFalse (cantorPrefix α (n + 1))) n hlen
      rw [hαp, ← hpad]
      simp [mem_levelWords_iff]
    exact ⟨measurable_pi_apply n (MeasurableSet.of_discrete (s := B)), fun δ hδ ↦
      ⟨n + 1, F, hF, by rw [heq, symmDiff_self]; simpa using hδ⟩⟩
  exact (hle S hS).2 ε hε

/-- Sequence $x_\mu(t) = \mu([t])$ on $2^{<\mathbb{N}}$ induced by a finite signed Borel measure
$\mu \in M(2^{\mathbb{N}})$ (`ZOO-fin.tex:481`). -/
def measureToTreeSeq (μ : RadonSignedMeasure (ℕ → Bool)) (t : List Bool) : ℝ :=
  μ (treeCylinder t)

theorem measureToTreeSeq_def (μ : RadonSignedMeasure (ℕ → Bool)) (t : List Bool) :
    measureToTreeSeq μ t = μ (treeCylinder t) := by rfl

/-- Exact combinatorial norm identity $\|x_\mu\|_{\mathcal{A}} = \|\mu\|_{\mathrm{tv}}$ on
$M(2^{\mathbb{N}})$ (`ZOO-fin.tex:482`). -/
theorem combENorm_measureToTreeSeq (μ : RadonSignedMeasure (ℕ → Bool)) :
    combENorm treeAntichains (measureToTreeSeq μ) = ENNReal.ofReal ‖μ‖ := by
  have hup : combENorm treeAntichains (measureToTreeSeq μ) ≤ ENNReal.ofReal ‖μ‖ := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ instIsFHCTreeAntichains.finite hF)]
    refine iSup₂_le fun F hF ↦ ENNReal.ofReal_le_ofReal ?_
    let ν := μ.toSignedMeasure.totalVariation
    have hdisj : (F : Set (List Bool)).PairwiseDisjoint treeCylinder :=
      fun s hs t ht hne ↦ disjoint_treeCylinder_of_incomparable (hF.2 hs ht hne)
    calc ∑ t ∈ F, |measureToTreeSeq μ t|
        ≤ ∑ t ∈ F, ν.real (treeCylinder t) := Finset.sum_le_sum fun t _ ↦
          μ.toSignedMeasure.norm_le_totalVariation (treeCylinder t)
      _ = ν.real (⋃ t ∈ F, treeCylinder t) :=
          (measureReal_biUnion_finset hdisj fun t _ ↦ measurableSet_treeCylinder t).symm
      _ ≤ ν.real univ := measureReal_mono (subset_univ _)
      _ = ‖μ‖ := rfl
  refine le_antisymm hup ?_
  have hfin_enorm : combENorm treeAntichains (measureToTreeSeq μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  rw [← ENNReal.ofReal_toReal hfin_enorm]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun r hr ↦ ?_)
  let ε : ℝ := r / 4
  have hε : 0 < ε := by positivity
  let j := μ.toSignedMeasure.toJordanDecomposition
  let ν := μ.toSignedMeasure.totalVariation
  obtain ⟨S, hS, hSpos, hSneg⟩ := j.mutuallySingular
  obtain ⟨N, F, hF, hsd⟩ := exists_levelWords_symmDiff_lt ν hS hε
  let W := cylUnion F
  have hW : MeasurableSet W := measurableSet_cylUnion F
  have hcompl_real (ρ : Measure (ℕ → Bool)) [IsFiniteMeasure ρ] {A : Set (ℕ → Bool)}
      (hA : MeasurableSet A) (h0 : ρ A = 0) : ρ.real Aᶜ = ρ.real univ := by
    have huniv : (univ : Set (ℕ → Bool)) = A ∪ Aᶜ := (union_compl_self A).symm
    rw [huniv, measureReal_union disjoint_compl_right hA.compl]
    have h0' : ρ.real A = 0 := by simp [measureReal_def, h0]
    linarith
  have hμS : μ S = -j.negPart.real univ := by
    rw [← RadonSignedMeasure.coe_toSignedMeasure,
      μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hS,
      show j.posPart.real S = 0 by simp [measureReal_def, hSpos],
      show j.negPart.real S = j.negPart.real univ by
        simpa using hcompl_real j.negPart hS.compl hSneg]
    ring
  have hμSc : μ Sᶜ = j.posPart.real univ := by
    rw [← RadonSignedMeasure.coe_toSignedMeasure,
      μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real hS.compl,
      show j.negPart.real Sᶜ = 0 by simp [measureReal_def, hSneg],
      hcompl_real j.posPart hS hSpos]
    ring
  have hnorm_μ : ‖μ‖ = μ Sᶜ - μ S := by
    change ν.real univ = μ Sᶜ - μ S
    have htv : ν.real univ = j.posPart.real univ + j.negPart.real univ := by
      dsimp [ν]; rw [SignedMeasure.totalVariation, measureReal_add_apply]
    linarith
  have hdiff_bound : ∀ {A B : Set (ℕ → Bool)}, MeasurableSet A → MeasurableSet B →
      |μ A - μ B| ≤ ν.real (symmDiff A B) := by
    intro A B hA hB
    have hA_split : μ A = μ (A ∩ B) + μ (A \ B) := by
      change μ.toSignedMeasure A = μ.toSignedMeasure (A ∩ B) + μ.toSignedMeasure (A \ B)
      have hd1 : Disjoint (A ∩ B) (A \ B) := disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.2
      rw [← VectorMeasure.of_union hd1 (hA.inter hB) (hA.diff hB), inter_union_sdiff]
    have hB_split : μ B = μ (A ∩ B) + μ (B \ A) := by
      change μ.toSignedMeasure B = μ.toSignedMeasure (A ∩ B) + μ.toSignedMeasure (B \ A)
      have hd2 : Disjoint (A ∩ B) (B \ A) := disjoint_left.mpr fun _ hx hy ↦ hy.2 hx.1
      have heq : (A ∩ B) ∪ (B \ A) = B := by rw [inter_comm, inter_union_sdiff]
      rw [← VectorMeasure.of_union hd2 (hA.inter hB) (hB.diff hA), heq]
    have hsub : μ A - μ B = μ (A \ B) - μ (B \ A) := by linarith
    rw [hsub]
    calc |μ (A \ B) - μ (B \ A)|
        ≤ |μ (A \ B)| + |μ (B \ A)| := abs_sub _ _
      _ ≤ ν.real (A \ B) + ν.real (B \ A) := add_le_add
          (μ.toSignedMeasure.norm_le_totalVariation _)
          (μ.toSignedMeasure.norm_le_totalVariation _)
      _ = ν.real ((A \ B) ∪ (B \ A)) :=
          (measureReal_union (μ := ν) disjoint_sdiff_sdiff (hB.diff hA)).symm
      _ = ν.real (symmDiff A B) := rfl
  have hSW : |μ S - μ W| ≤ ν.real (symmDiff S W) := hdiff_bound hS hW
  have hScWc : |μ Sᶜ - μ Wᶜ| ≤ ν.real (symmDiff S W) := by
    simpa [symmDiff_compl_eq] using hdiff_bound hS.compl hW.compl
  have hμW_sum : ∀ {G : Finset (List Bool)}, G ⊆ levelWords N →
      μ (cylUnion G) = ∑ u ∈ G, μ (treeCylinder u) := by
    intro G hG
    induction G using Finset.cons_induction with
    | empty =>
      have h0 : cylUnion ∅ = ∅ := by simp [cylUnion]
      rw [h0]
      exact μ.toSignedMeasure.empty
    | cons u G huG ih =>
      have hdisj : Disjoint (treeCylinder u) (cylUnion G) := by
        rw [cylUnion, disjoint_iUnion₂_right]
        intro v hvG
        have huv : u ≠ v := fun h ↦ huG (h ▸ hvG)
        exact disjoint_treeCylinder_of_incomparable
          ((levelWords_mem_treeAntichains N).2
            (hG (Finset.mem_cons_self u G))
            (hG (Finset.mem_cons_of_mem hvG)) huv)
      have hunion : cylUnion (Finset.cons u G huG) = treeCylinder u ∪ cylUnion G := by
        ext α; simp [cylUnion]
      rw [hunion, show μ (treeCylinder u ∪ cylUnion G) =
          μ (treeCylinder u) + μ (cylUnion G) from
        VectorMeasure.of_union hdisj (measurableSet_treeCylinder u) (measurableSet_cylUnion G),
        Finset.sum_cons, ih (fun x hx ↦ hG (Finset.mem_cons_of_mem hx))]
  have hWc_eq : μ Wᶜ = ∑ u ∈ levelWords N \ F, μ (treeCylinder u) := by
    rw [show Wᶜ = cylUnion (levelWords N \ F) from cylUnion_compl_levelWords hF]
    exact hμW_sum Finset.sdiff_subset
  have hW_eq : μ W = ∑ u ∈ F, μ (treeCylinder u) := hμW_sum hF
  have hsum_abs : μ Wᶜ - μ W ≤ ∑ u ∈ levelWords N, |measureToTreeSeq μ u| := by
    rw [hWc_eq, hW_eq]
    have hpart : (levelWords N \ F) ∪ F = levelWords N := Finset.sdiff_union_of_subset hF
    conv_rhs => rw [← hpart, Finset.sum_union Finset.sdiff_disjoint]
    have h1 : ∑ u ∈ levelWords N \ F, μ (treeCylinder u) ≤
        ∑ u ∈ levelWords N \ F, |measureToTreeSeq μ u| :=
      Finset.sum_le_sum fun u _ ↦ le_abs_self _
    have h2 : -∑ u ∈ F, μ (treeCylinder u) ≤ ∑ u ∈ F, |measureToTreeSeq μ u| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun u _ ↦ neg_le_abs _
    linarith
  have hsum_le_enorm : ∑ u ∈ levelWords N, |measureToTreeSeq μ u| ≤
      (combENorm treeAntichains (measureToTreeSeq μ)).toReal := by
    have h1 : ENNReal.ofReal (∑ u ∈ levelWords N, |measureToTreeSeq μ u|) ≤
        combENorm treeAntichains (measureToTreeSeq μ) := by
      rw [combENorm_eq_iSup_of_forall_finite (fun _ hA ↦ instIsFHCTreeAntichains.finite hA)]
      exact le_iSup₂_of_le (levelWords N) (levelWords_mem_treeAntichains N) le_rfl
    have h2 := ENNReal.toReal_mono hfin_enorm h1
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h2
  have h1 := (abs_le.mp hSW).1
  have h2 := (abs_le.mp hScWc).2
  have hsd_lt : ν.real (symmDiff S W) < r / 4 := hsd
  linarith

theorem isFinMem_measureToTreeSeq (μ : RadonSignedMeasure (ℕ → Bool)) :
    IsFinMem treeAntichains (measureToTreeSeq μ) := by
  rw [isFinMem_iff, combENorm_measureToTreeSeq]
  exact ENNReal.ofReal_lt_top

/-- **Example 4.3 (`\label{exa-antichains}`, `ZOO-fin.tex:481–482`)**: canonical linear isometric
embedding $M(2^{\mathbb{N}}) \hookrightarrow \mathrm{FIN}(\mathcal{A})$ sending a finite signed
Borel measure $\mu$ on $2^{\mathbb{N}}$ to $x_\mu(t) = \mu([t])$. -/
def radonMeasureToFinAntichains :
    RadonSignedMeasure (ℕ → Bool) →ₗᵢ[ℝ] FinSpace treeAntichains where
  toFun μ := ⟨measureToTreeSeq μ, isFinMem_measureToTreeSeq μ⟩
  map_add' μ ν := by ext t; rfl
  map_smul' c μ := by ext t; rfl
  norm_map' μ := by
    change (combENorm treeAntichains (measureToTreeSeq μ)).toReal = ‖μ‖
    rw [combENorm_measureToTreeSeq, ENNReal.toReal_ofReal (norm_nonneg μ)]

@[simp]
theorem radonMeasureToFinAntichains_apply (μ : RadonSignedMeasure (ℕ → Bool)) (t : List Bool) :
    radonMeasureToFinAntichains μ t = μ (treeCylinder t) := by rfl

end MeasureEmbedding

/-! ### 3. Example 4.4: Duality $X_{\mathcal{A}}^* = \mathrm{FIN}(\mathcal{C})$,
$X_{\mathcal{C}}^* = \mathrm{FIN}(\mathcal{A})$, and $C(2^{\mathbb{N}}) \hookrightarrow
\mathrm{FIN}(\mathcal{C})$ -/

section TreeDuality

/-- Truncated dyadic tree $2^{<N} = \{t \in 2^{<\mathbb{N}} : |t| < N\}$. -/
def truncTree : ℕ → Finset (List Bool)
  | 0 => ∅
  | n + 1 =>
    insert [] ((truncTree n).biUnion fun t ↦ {false :: t, true :: t})

@[simp]
theorem mem_truncTree_iff {n : ℕ} {t : List Bool} : t ∈ truncTree n ↔ t.length < n := by
  induction n generalizing t with
  | zero => simp [truncTree]
  | succ n ih =>
    simp only [truncTree, Finset.mem_insert, Finset.mem_biUnion, ih]
    cases t with
    | nil => simp
    | cons b u =>
      cases b <;> simp

/-- Recursive antichain norm on the depth-$N$ truncated dyadic tree $2^{<N}$. -/
def antichainNormN : ℕ → (List Bool → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, f =>
    max |f []| (antichainNormN n (fun t ↦ f (false :: t)) +
      antichainNormN n (fun t ↦ f (true :: t)))

/-- Recursive chain norm on the depth-$N$ truncated dyadic tree $2^{<N}$. -/
def chainNormN : ℕ → (List Bool → ℝ) → ℝ
  | 0, _ => 0
  | n + 1, g =>
    |g []| + max (chainNormN n (fun t ↦ g (false :: t)))
      (chainNormN n (fun t ↦ g (true :: t)))

private theorem antichainNormN_nonneg (n : ℕ) (f : List Bool → ℝ) :
    0 ≤ antichainNormN n f := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (abs_nonneg _) (le_max_left _ _)

private theorem chainNormN_nonneg (n : ℕ) (g : List Bool → ℝ) :
    0 ≤ chainNormN n g := by
  induction n generalizing g with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (abs_nonneg _) (le_trans (ih _) (le_max_left _ _))

private theorem disjoint_image_cons_false_true (A B : Finset (List Bool)) :
    Disjoint (A.image (false :: ·)) (B.image (true :: ·)) := by
  rw [Finset.disjoint_left]
  rintro _ h₀ h₁
  rcases Finset.mem_image.mp h₀ with ⟨_, _, rfl⟩
  rcases Finset.mem_image.mp h₁ with ⟨_, _, hv⟩
  cases hv

private theorem truncTree_succ_sum {α : Type*} [AddCommMonoid α] (n : ℕ) (h : List Bool → α) :
    ∑ t ∈ truncTree (n + 1), h t =
      h [] + ∑ u ∈ truncTree n, h (false :: u) + ∑ u ∈ truncTree n, h (true :: u) := by
  classical
  let L₀ : Finset (List Bool) := (truncTree n).image (false :: ·)
  let L₁ : Finset (List Bool) := (truncTree n).image (true :: ·)
  have heq : truncTree (n + 1) = insert [] (L₀ ∪ L₁) := by
    ext t
    simp only [mem_truncTree_iff, Finset.mem_insert, Finset.mem_union, L₀, L₁, Finset.mem_image]
    cases t with
    | nil => simp
    | cons b u => cases b <;> simp
  rw [heq, Finset.sum_insert (Finset.notMem_union.mpr ⟨by simp [L₀], by simp [L₁]⟩),
    Finset.sum_union (disjoint_image_cons_false_true _ _),
    Finset.sum_image (fun _ _ _ _ h' ↦ List.cons.inj h' |>.2),
    Finset.sum_image (fun _ _ _ _ h' ↦ List.cons.inj h' |>.2), add_assoc]

private theorem pairing_truncTree_le (n : ℕ) (f g : List Bool → ℝ) :
    ∑ t ∈ truncTree n, |f t| * |g t| ≤ antichainNormN n f * chainNormN n g := by
  induction n generalizing f g with
  | zero => simp [truncTree, antichainNormN, chainNormN]
  | succ n ih =>
    rw [truncTree_succ_sum]
    set A₀ := antichainNormN n (fun t ↦ f (false :: t))
    set A₁ := antichainNormN n (fun t ↦ f (true :: t))
    set C₀ := chainNormN n (fun t ↦ g (false :: t))
    set C₁ := chainNormN n (fun t ↦ g (true :: t))
    set A := max |f []| (A₀ + A₁)
    set C := max C₀ C₁
    have hA₀ : 0 ≤ A₀ := antichainNormN_nonneg n _
    have hA₁ : 0 ≤ A₁ := antichainNormN_nonneg n _
    have hC₀ : 0 ≤ C₀ := chainNormN_nonneg n _
    have h0 : ∑ u ∈ truncTree n, |f (false :: u)| * |g (false :: u)| ≤ A₀ * C :=
      (ih _ _).trans (mul_le_mul_of_nonneg_left (le_max_left C₀ C₁) hA₀)
    have h1 : ∑ u ∈ truncTree n, |f (true :: u)| * |g (true :: u)| ≤ A₁ * C :=
      (ih _ _).trans (mul_le_mul_of_nonneg_left (le_max_right C₀ C₁) hA₁)
    have hroot : |f []| * |g []| ≤ A * |g []| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hsub : A₀ * C + A₁ * C ≤ A * C := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans hC₀ (le_max_left _ _))
    change _ ≤ A * (|g []| + C)
    linarith

private theorem exists_antichain_truncTree_eq (n : ℕ) (f : List Bool → ℝ) :
    ∃ F : Finset (List Bool), F ⊆ truncTree n ∧ (F : Set (List Bool)) ∈ treeAntichains ∧
      ∑ t ∈ F, |f t| = antichainNormN n f := by
  classical
  induction n generalizing f with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, by simpa using instIsFHCTreeAntichains.empty_mem, rfl⟩
  | succ n ih =>
    obtain ⟨F₀, hF₀sub, hF₀anti, hF₀sum⟩ := ih (fun t ↦ f (false :: t))
    obtain ⟨F₁, hF₁sub, hF₁anti, hF₁sum⟩ := ih (fun t ↦ f (true :: t))
    set ssum := antichainNormN n (fun t ↦ f (false :: t)) +
      antichainNormN n (fun t ↦ f (true :: t))
    rcases le_total ssum |f []| with hle | hle
    · refine ⟨{[]}, ?_, ?_, ?_⟩
      · intro t ht; simp [Finset.mem_singleton.mp ht]
      · exact ⟨mem_finiteSubsets_iff.mpr (Finset.finite_toSet _), by simp⟩
      · rw [Finset.sum_singleton, antichainNormN, max_eq_left hle]
    · let G₀ := F₀.image (false :: ·)
      let G₁ := F₁.image (true :: ·)
      have hdisj : Disjoint G₀ G₁ := disjoint_image_cons_false_true F₀ F₁
      have hcons_anti (b : Bool) {F : Finset (List Bool)}
          (hF : (F : Set (List Bool)) ∈ treeAntichains) {s t : List Bool}
          (hs : s ∈ F.image (b :: ·)) (ht : t ∈ F.image (b :: ·)) (hne : s ≠ t) :
          NodesIncomparable s t := by
        rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp ht with ⟨v, hv, rfl⟩
        have hinc := hF.2 (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv)
          (fun h ↦ hne (congrArg _ h))
        exact ⟨fun h ↦ hinc.1 (List.cons_prefix_cons.mp h).2,
          fun h ↦ hinc.2 (List.cons_prefix_cons.mp h).2⟩
      refine ⟨G₀ ∪ G₁, ?_, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_union.mp ht with h₀ | h₁
        · rcases Finset.mem_image.mp h₀ with ⟨u, hu, rfl⟩
          simp [mem_truncTree_iff.mp (hF₀sub hu)]
        · rcases Finset.mem_image.mp h₁ with ⟨u, hu, rfl⟩
          simp [mem_truncTree_iff.mp (hF₁sub hu)]
      · refine ⟨mem_finiteSubsets_iff.mpr (Finset.finite_toSet _), ?_⟩
        intro s hs t ht hne
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hs) with hs₀ | hs₁ <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp ht) with ht₀ | ht₁
        · exact hcons_anti false hF₀anti hs₀ ht₀ hne
        · rcases Finset.mem_image.mp hs₀ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ht₁ with ⟨_, _, rfl⟩
          exact ⟨by simp, by simp⟩
        · rcases Finset.mem_image.mp hs₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp ht₀ with ⟨_, _, rfl⟩
          exact ⟨by simp, by simp⟩
        · exact hcons_anti true hF₁anti hs₁ ht₁ hne
      · rw [Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h' ↦ List.cons.inj h' |>.2),
          Finset.sum_image (fun _ _ _ _ h' ↦ List.cons.inj h' |>.2),
          hF₀sum, hF₁sum, antichainNormN, max_eq_right hle]

private theorem exists_chain_truncTree_eq (n : ℕ) (g : List Bool → ℝ) :
    ∃ E : Finset (List Bool), E ⊆ truncTree n ∧ (E : Set (List Bool)) ∈ treeChains ∧
      ∑ t ∈ E, |g t| = chainNormN n g := by
  classical
  induction n generalizing g with
  | zero =>
    exact ⟨∅, Finset.empty_subset _, by simpa using instIsFHCTreeChains.empty_mem, rfl⟩
  | succ n ih =>
    obtain ⟨E₀, hE₀sub, hE₀ch, hE₀sum⟩ := ih (fun t ↦ g (false :: t))
    obtain ⟨E₁, hE₁sub, hE₁ch, hE₁sum⟩ := ih (fun t ↦ g (true :: t))
    let buildBranch (b : Bool) (Eb : Finset (List Bool))
        (hEb_sub : Eb ⊆ truncTree n) (hEb_ch : (Eb : Set (List Bool)) ∈ treeChains) :
        {E : Finset (List Bool) // E ⊆ truncTree (n + 1) ∧
          (E : Set (List Bool)) ∈ treeChains ∧
          ∑ t ∈ E, |g t| = |g []| + ∑ u ∈ Eb, |g (b :: u)|} := by
      let Gb := Eb.image (b :: ·)
      refine ⟨insert [] Gb, fun t ht ↦ ?_, ⟨mem_finiteSubsets_iff.mpr (Finset.finite_toSet _),
        fun s hs t ht ↦ ?_⟩, ?_⟩
      · rcases Finset.mem_insert.mp ht with rfl | htb
        · simp
        · rcases Finset.mem_image.mp htb with ⟨u, hu, rfl⟩
          simp [mem_truncTree_iff.mp (hEb_sub hu)]
      · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hs) with rfl | hs'
        · exact Or.inl List.nil_prefix
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp ht) with rfl | ht'
          · exact Or.inr List.nil_prefix
          · rcases Finset.mem_image.mp hs' with ⟨u, hu, rfl⟩
            rcases Finset.mem_image.mp ht' with ⟨v, hv, rfl⟩
            exact (hEb_ch.2 u (Finset.mem_coe.mpr hu) v (Finset.mem_coe.mpr hv)).imp
              (fun huv ↦ List.cons_prefix_cons.mpr ⟨rfl, huv⟩)
              (fun hvu ↦ List.cons_prefix_cons.mpr ⟨rfl, hvu⟩)
      · rw [Finset.sum_insert (by simp [Gb]),
          Finset.sum_image (fun _ _ _ _ h' ↦ List.cons.inj h' |>.2)]
    rcases le_total (chainNormN n (fun t ↦ g (true :: t)))
        (chainNormN n (fun t ↦ g (false :: t))) with hle | hle
    · obtain ⟨E, hsub, hch, hsum⟩ := buildBranch false E₀ hE₀sub hE₀ch
      exact ⟨E, hsub, hch, by rw [hsum, hE₀sum, chainNormN, max_eq_left hle]⟩
    · obtain ⟨E, hsub, hch, hsum⟩ := buildBranch true E₁ hE₁sub hE₁ch
      exact ⟨E, hsub, hch, by rw [hsum, hE₁sum, chainNormN, max_eq_right hle]⟩

private theorem ofReal_antichainNormN_le_combENorm (n : ℕ) (f : List Bool → ℝ) :
    ENNReal.ofReal (antichainNormN n f) ≤ combENorm treeAntichains f := by
  obtain ⟨F, _, hF, hsum⟩ := exists_antichain_truncTree_eq n f
  rw [← hsum, combENorm_eq_iSup_of_forall_finite (fun _ hA ↦ instIsFHCTreeAntichains.finite hA)]
  exact le_iSup₂_of_le F hF le_rfl

private theorem ofReal_chainNormN_le_combENorm (n : ℕ) (g : List Bool → ℝ) :
    ENNReal.ofReal (chainNormN n g) ≤ combENorm treeChains g := by
  obtain ⟨E, _, hE, hsum⟩ := exists_chain_truncTree_eq n g
  rw [← hsum, combENorm_eq_iSup_of_forall_finite (fun _ hC ↦ instIsFHCTreeChains.finite hC)]
  exact le_iSup₂_of_le E hE le_rfl

private theorem pairing_finset_le_combENorm_antichains_chains (S : Finset (List Bool))
    (f g : List Bool → ℝ) :
    ENNReal.ofReal (∑ t ∈ S, |f t| * |g t|) ≤
      combENorm treeAntichains f * combENorm treeChains g := by
  let N := S.sup List.length + 1
  have hsub : S ⊆ truncTree N := fun t ht ↦ by
    rw [mem_truncTree_iff]
    have hle : t.length ≤ S.sup List.length := Finset.le_sup (f := List.length) ht
    omega
  calc ENNReal.ofReal (∑ t ∈ S, |f t| * |g t|)
      ≤ ENNReal.ofReal (∑ t ∈ truncTree N, |f t| * |g t|) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ ENNReal.ofReal (antichainNormN N f * chainNormN N g) :=
        ENNReal.ofReal_le_ofReal (pairing_truncTree_le N f g)
    _ = ENNReal.ofReal (antichainNormN N f) * ENNReal.ofReal (chainNormN N g) :=
        ENNReal.ofReal_mul (antichainNormN_nonneg N f)
    _ ≤ combENorm treeAntichains f * combENorm treeChains g :=
        mul_le_mul' (ofReal_antichainNormN_le_combENorm N f) (ofReal_chainNormN_le_combENorm N g)

/-- Symmetric duality mechanism for orthogonal FHC pairs $(\mathcal{F}, \mathcal{G})$: if every
$F \in \mathcal{F}$ and $G \in \mathcal{G}$ meet in at most one point and every finite pairing sum
is bounded by $\|f\|_{\mathcal{F}} \|g\|_{\mathcal{G}}$, then $X_{\mathcal{F}}^*$ is linearly
isometric to $\mathrm{FIN}(\mathcal{G})$ via `dualToSeq ℱ`. -/
private def dualEquivFinSpaceOfOrthogonalPairing {Ω : Type*}
    (ℱ 𝒢 : Set (Set Ω)) [hℱ : IsFHC ℱ] [h𝒢 : IsFHC 𝒢]
    (horth : ∀ F ∈ ℱ, ∀ G ∈ 𝒢, (F ∩ G).Subsingleton)
    (hpair : ∀ (S : Finset Ω) (f g : Ω → ℝ),
      ENNReal.ofReal (∑ t ∈ S, |f t| * |g t|) ≤ combENorm ℱ f * combENorm 𝒢 g) :
    StrongDual ℝ (CombSpace ℱ) ≃ₗᵢ[ℝ] FinSpace 𝒢 := by
  classical
  have hdual_le (φ : StrongDual ℝ (CombSpace ℱ)) :
      combENorm 𝒢 (dualToSeq ℱ φ) ≤ ENNReal.ofReal ‖φ‖ := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hG ↦ h𝒢.finite hG)]
    refine iSup₂_le fun G hG ↦ ENNReal.ofReal_le_ofReal ?_
    let sgn : Ω → ℝ := fun t ↦ if 0 ≤ dualToSeq ℱ φ t then 1 else -1
    let v : CombSpace ℱ := ∑ t ∈ G, sgn t • CombSpace.basisVec ℱ t
    have hv_apply (t : Ω) : v t = if t ∈ G then sgn t else 0 := by
      simp only [v, CombSpace.sum_apply, CombSpace.smul_apply]
      by_cases ht : t ∈ G
      · rw [Finset.sum_eq_single t
          (fun u _ hut ↦ by rw [CombSpace.basisVec_apply_of_ne ℱ hut.symm, mul_zero])
          (fun h ↦ absurd ht h)]
        simp [ht]
      · refine (Finset.sum_eq_zero fun u hu ↦ ?_).trans (by simp [ht])
        have hut : t ≠ u := fun h ↦ ht (h ▸ hu)
        rw [CombSpace.basisVec_apply_of_ne ℱ hut, mul_zero]
    have hv_norm : ‖v‖ ≤ 1 := by
      rw [CombSpace.norm_le_iff zero_le_one,
        combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ hℱ.finite hF)]
      refine iSup₂_le fun F hF ↦ ?_
      rw [ENNReal.ofReal_one]
      refine (ENNReal.ofReal_le_one).mpr ?_
      have hsub1 : ((F ∩ G : Finset Ω) : Set Ω).Subsingleton := by
        rw [Finset.coe_inter]
        exact horth F hF G hG
      have hcard : (F ∩ G).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
        hsub1 (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb)
      have hsum_le : ∑ t ∈ F, |v t| ≤ ∑ t ∈ F ∩ G, (1 : ℝ) := by
        have hFG : F = (F \ G) ∪ (F ∩ G) := (Finset.sdiff_union_inter F G).symm
        conv_lhs => rw [hFG]
        rw [Finset.sum_union (Finset.disjoint_sdiff_inter F G)]
        have hdiff0 : ∑ t ∈ F \ G, |v t| = 0 := Finset.sum_eq_zero fun t ht ↦ by
          have htG : t ∉ G := (Finset.mem_sdiff.mp ht).2
          simp [hv_apply, htG]
        rw [hdiff0, zero_add]
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have htG : t ∈ G := (Finset.mem_inter.mp ht).2
        simp only [hv_apply, htG, ↓reduceIte, sgn]
        split_ifs <;> norm_num
      calc ∑ t ∈ F, |v t| ≤ ∑ _ ∈ F ∩ G, (1 : ℝ) := hsum_le
        _ = ((F ∩ G).card : ℝ) := by simp
        _ ≤ 1 := by exact_mod_cast hcard
    have hφv : φ v = ∑ t ∈ G, |dualToSeq ℱ φ t| := by
      simp only [v, map_sum, map_smul, smul_eq_mul, ← dualToSeq_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      dsimp [sgn]
      by_cases h0 : 0 ≤ dualToSeq ℱ φ t
      · simp [h0, abs_of_nonneg h0]
      · have hneg : dualToSeq ℱ φ t < 0 := not_le.mp h0
        simp [h0, abs_of_neg hneg]
    calc ∑ t ∈ G, |dualToSeq ℱ φ t| = φ v := hφv.symm
      _ ≤ |φ v| := le_abs_self _
      _ = ‖φ v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg φ)
      _ = ‖φ‖ := mul_one _
  have hsum_pair (y : FinSpace 𝒢) (x : CombSpace ℱ) :
      Summable (fun t : Ω ↦ |y t * x t|) ∧
        ∑' t : Ω, |y t * x t| ≤ ‖y‖ * ‖x‖ := by
    have hfin (S : Finset Ω) : ∑ t ∈ S, |y t * x t| ≤ ‖y‖ * ‖x‖ := by
      have h1 : ENNReal.ofReal (∑ t ∈ S, |x t| * |y t|) ≤
          ENNReal.ofReal (‖x‖ * ‖y‖) := by
        rw [ENNReal.ofReal_mul (norm_nonneg x), CombSpace.ofReal_norm ℱ x,
          FinSpace.ofReal_norm 𝒢 y]
        exact hpair S x y
      have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg x) (norm_nonneg y))).mp h1
      calc ∑ t ∈ S, |y t * x t| = ∑ t ∈ S, |x t| * |y t| :=
            Finset.sum_congr rfl fun t _ ↦ by rw [abs_mul, mul_comm]
        _ ≤ ‖x‖ * ‖y‖ := h2
        _ = ‖y‖ * ‖x‖ := mul_comm _ _
    have hsumm : Summable (fun t : Ω ↦ |y t * x t|) :=
      summable_of_sum_le (fun _ ↦ abs_nonneg _) hfin
    exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin⟩
  let mkDual (y : FinSpace 𝒢) : StrongDual ℝ (CombSpace ℱ) :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∑' t : Ω, y t * x t
        map_add' := fun x₁ x₂ ↦ by
          have hs₁ := (hsum_pair y x₁).1.of_abs
          have hs₂ := (hsum_pair y x₂).1.of_abs
          simp only [CombSpace.add_apply, mul_add]
          exact hs₁.tsum_add hs₂
        map_smul' := fun c x ↦ by
          simp only [CombSpace.smul_apply, RingHom.id_apply, smul_eq_mul]
          have hcongr : (fun t : Ω ↦ y t * (c * x t)) = fun t ↦ c * (y t * x t) := by
            ext t; ring
          rw [hcongr, tsum_mul_left] }
      ‖y‖
      (fun x ↦ by
        have hnorm_sum : Summable (fun t : Ω ↦ ‖y t * x t‖) := by
          simpa [Real.norm_eq_abs] using (hsum_pair y x).1
        refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
        simpa [Real.norm_eq_abs] using (hsum_pair y x).2)
  have hmkDual_seq (y : FinSpace 𝒢) : dualToSeq ℱ (mkDual y) = y := by
    ext k
    rw [dualToSeq_apply]
    change ∑' t : Ω, y t * CombSpace.basisVec ℱ k t = y k
    rw [tsum_eq_single k]
    · simp
    · intro t htk
      rw [CombSpace.basisVec_apply_of_ne ℱ htk, mul_zero]
  refine
    { toFun := fun φ ↦ ⟨dualToSeq ℱ φ,
        isFinMem_iff.mpr (lt_of_le_of_lt (hdual_le φ) ENNReal.ofReal_lt_top)⟩
      invFun := mkDual
      left_inv := fun φ ↦ dualToSeq_injective ℱ (hmkDual_seq _)
      right_inv := fun y ↦ by ext k; exact congrFun (hmkDual_seq y) k
      map_add' := fun _ _ ↦ by ext k; simp
      map_smul' := fun _ _ ↦ by ext k; simp
      norm_map' := fun φ ↦ by
        let y : FinSpace 𝒢 := ⟨dualToSeq ℱ φ,
          isFinMem_iff.mpr (lt_of_le_of_lt (hdual_le φ) ENNReal.ofReal_lt_top)⟩
        change ‖y‖ = ‖φ‖
        refine le_antisymm ?_ ?_
        · rw [FinSpace.norm_le_iff (norm_nonneg φ)]
          exact hdual_le φ
        · have hφ_eq : φ = mkDual y := (dualToSeq_injective ℱ (hmkDual_seq y)).symm
          rw [hφ_eq]
          exact LinearMap.mkContinuous_norm_le _ (norm_nonneg y) _ }

/-- **Example 4.4 ($X_{\mathcal{A}}^* = \mathrm{FIN}(\mathcal{C})$, `ZOO-fin.tex:487`)**: the strong
dual of Rosenthal's stopping time space $S = X_{\mathcal{A}}$ is linearly isometric to
$\mathrm{FIN}(\mathcal{C})$ via `dualToSeq treeAntichains`. -/
def dualAntichainsEquivFinChains :
    StrongDual ℝ (CombSpace treeAntichains) ≃ₗᵢ[ℝ] FinSpace treeChains :=
  dualEquivFinSpaceOfOrthogonalPairing treeAntichains treeChains
    (fun _ hF _ hE ↦ subsingleton_inter_of_antichain_of_chain hF hE)
    pairing_finset_le_combENorm_antichains_chains

@[simp]
theorem dualAntichainsEquivFinChains_apply (φ : StrongDual ℝ (CombSpace treeAntichains))
    (t : List Bool) :
    dualAntichainsEquivFinChains φ t = dualToSeq treeAntichains φ t := by rfl

/-- **Example 4.4 ($X_{\mathcal{C}}^* = \mathrm{FIN}(\mathcal{A})$, `ZOO-fin.tex:487`)**: the strong
dual of $B = X_{\mathcal{C}}$ is linearly isometric to $\mathrm{FIN}(\mathcal{A})$ via
`dualToSeq treeChains`. -/
def dualChainsEquivFinAntichains :
    StrongDual ℝ (CombSpace treeChains) ≃ₗᵢ[ℝ] FinSpace treeAntichains :=
  dualEquivFinSpaceOfOrthogonalPairing treeChains treeAntichains
    (fun E hE F hF ↦ by
      rw [inter_comm]
      exact subsingleton_inter_of_antichain_of_chain hF hE)
    (fun S f g ↦ by
      calc ENNReal.ofReal (∑ t ∈ S, |f t| * |g t|)
          = ENNReal.ofReal (∑ t ∈ S, |g t| * |f t|) := by
            congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ combENorm treeAntichains g * combENorm treeChains f :=
            pairing_finset_le_combENorm_antichains_chains S g f
        _ = combENorm treeChains f * combENorm treeAntichains g := mul_comm _ _)

@[simp]
theorem dualChainsEquivFinAntichains_apply (φ : StrongDual ℝ (CombSpace treeChains))
    (t : List Bool) :
    dualChainsEquivFinAntichains φ t = dualToSeq treeChains φ t := by rfl

private def closedCoordDualSpanEquivCombSpace {Ω : Type*} (ℱ 𝒢 : Set (Set Ω))
    [IsFHC ℱ] [IsFHC 𝒢]
    (e : StrongDual ℝ (CombSpace ℱ) ≃ₗᵢ[ℝ] FinSpace 𝒢)
    (he : ∀ (φ : StrongDual ℝ (CombSpace ℱ)) (k : Ω), e φ k = dualToSeq ℱ φ k) :
    (Submodule.span ℝ (range (CombSpace.coordCLM ℱ))).topologicalClosure ≃ₗᵢ[ℝ]
      CombSpace 𝒢 := by
  let S : Submodule ℝ (StrongDual ℝ (CombSpace ℱ)) :=
    (Submodule.span ℝ (range (CombSpace.coordCLM ℱ))).topologicalClosure
  let ι : CombSpace 𝒢 →ₗᵢ[ℝ] StrongDual ℝ (CombSpace ℱ) :=
    e.symm.toLinearIsometry.comp (CombSpace.toFinSpaceLI 𝒢)
  have hι_coord (k : Ω) : ι (CombSpace.basisVec 𝒢 k) = CombSpace.coordCLM ℱ k := by
    apply e.injective
    ext j
    rw [he, he]
    have hlhs : e (ι (CombSpace.basisVec 𝒢 k)) =
        CombSpace.toFinSpaceLI 𝒢 (CombSpace.basisVec 𝒢 k) := e.apply_symm_apply _
    have hlhs_j := congrArg (fun z : FinSpace 𝒢 ↦ (z : Ω → ℝ) j) hlhs
    rw [CombSpace.coe_toFinSpaceLI] at hlhs_j
    change (e (ι (CombSpace.basisVec 𝒢 k)) : Ω → ℝ) j =
        CombSpace.basisVec 𝒢 k j at hlhs_j
    rw [he] at hlhs_j
    rw [hlhs_j]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [CombSpace.basisVec_apply_of_ne 𝒢 hjk, dualToSeq_coordCLM_of_ne ℱ hjk]
  have hrange : range ι = (S : Set (StrongDual ℝ (CombSpace ℱ))) := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      have hmem_span : ∀ v ∈ Submodule.span ℝ (range (CombSpace.basisVec 𝒢)), ι v ∈ S := by
        intro v hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨k, rfl⟩
          rw [hι_coord k]
          exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
        · rw [map_zero]; exact S.zero_mem
        · intro u w _ _ hu hw; rw [map_add]; exact S.add_mem hu hw
        · intro c u _ hu; rw [map_smul]; exact S.smul_mem c hu
      have hcl : x ∈ closure (Submodule.span ℝ (range (CombSpace.basisVec 𝒢)) :
          Set (CombSpace 𝒢)) :=
        CombSpace.dense_span_basisVec 𝒢 x
      change ι x ∈ (S : Set _)
      exact closure_minimal
        (by rintro _ ⟨y, hy, rfl⟩; exact hmem_span y hy)
        (Submodule.isClosed_topologicalClosure _)
        (image_closure_subset_closure_image ι.continuous (mem_image_of_mem ι hcl))
    · have hclosed_range : IsClosed (range ι) :=
        ι.isometry.isUniformInducing.isComplete_range.isClosed
      change ((Submodule.span ℝ (range (CombSpace.coordCLM ℱ))).topologicalClosure : Set _) ⊆
        range ι
      rw [Submodule.topologicalClosure_coe]
      refine closure_minimal ?_ hclosed_range
      rintro _ hspan
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
      · rintro _ ⟨k, rfl⟩
        exact ⟨CombSpace.basisVec 𝒢 k, hι_coord k⟩
      · exact ⟨0, map_zero ι⟩
      · rintro u w _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
        exact ⟨x₁ + x₂, map_add ι x₁ x₂⟩
      · rintro c u _ ⟨x, rfl⟩
        exact ⟨c • x, map_smul ι c x⟩
  have hmemS (x : CombSpace 𝒢) : ι x ∈ S := by
    change ι x ∈ (S : Set _)
    rw [← hrange]
    exact ⟨x, rfl⟩
  have hexS (y : S) : ∃ x : CombSpace 𝒢, ι x = y.1 := by
    have hy : y.1 ∈ (S : Set _) := y.2
    rwa [← hrange] at hy
  exact
    { toFun := fun y ↦ (hexS y).choose
      invFun := fun x ↦ ⟨ι x, hmemS x⟩
      left_inv := fun y ↦ Subtype.ext (hexS y).choose_spec
      right_inv := fun x ↦ ι.injective (hexS ⟨ι x, hmemS x⟩).choose_spec
      map_add' := fun y₁ y₂ ↦ ι.injective (by
        rw [map_add, (hexS _).choose_spec, (hexS _).choose_spec, (hexS _).choose_spec]; rfl)
      map_smul' := fun c y ↦ ι.injective (by
        rw [map_smul, (hexS _).choose_spec, (hexS _).choose_spec]; rfl)
      norm_map' := fun y ↦ by
        change ‖(hexS y).choose‖ = ‖y.1‖
        rw [← ι.norm_map, (hexS y).choose_spec] }

/-- **Example 4.4 ($[(a_t^*)] = X_{\mathcal{C}}$, `ZOO-fin.tex:487`)**: the closed linear span of
the biorthogonal dual basis functionals $(a_t^*)_{t \in 2^{<\mathbb{N}}}$ inside $X_{\mathcal{A}}^*$
is linearly isometric to $B = X_{\mathcal{C}}$. -/
def dualSpanAntichainsEquivCombChains :
    (Submodule.span ℝ (range (CombSpace.coordCLM treeAntichains))).topologicalClosure ≃ₗᵢ[ℝ]
      CombSpace treeChains :=
  closedCoordDualSpanEquivCombSpace treeAntichains treeChains
    dualAntichainsEquivFinChains dualAntichainsEquivFinChains_apply

/-- **Example 4.4 ($[(c_t^*)] = X_{\mathcal{A}}$, `ZOO-fin.tex:487`)**: the closed linear span of
the biorthogonal dual basis functionals $(c_t^*)_{t \in 2^{<\mathbb{N}}}$ inside $X_{\mathcal{C}}^*$
is linearly isometric to $S = X_{\mathcal{A}}$. -/
def dualSpanChainsEquivCombAntichains :
    (Submodule.span ℝ (range (CombSpace.coordCLM treeChains))).topologicalClosure ≃ₗᵢ[ℝ]
      CombSpace treeAntichains :=
  closedCoordDualSpanEquivCombSpace treeChains treeAntichains
    dualChainsEquivFinAntichains dualChainsEquivFinAntichains_apply

/-- Sequence $y_f \in \mathbb{R}^{2^{<\mathbb{N}}}$ encoding $f \in C(2^{\mathbb{N}}, \mathbb{R})$
along the infinite antichain `range antiWord` via the dense sequence `padFalse`. -/
def contMapToTreeSeq (f : C(ℕ → Bool, ℝ)) (t : List Bool) : ℝ :=
  match antiDecode t with
  | some w => f (padFalse w)
  | none => 0

theorem contMapToTreeSeq_def (f : C(ℕ → Bool, ℝ)) (t : List Bool) :
    contMapToTreeSeq f t =
      match antiDecode t with
      | some w => f (padFalse w)
      | none => 0 := by rfl

@[simp]
theorem contMapToTreeSeq_antiWord (f : C(ℕ → Bool, ℝ)) (w : List Bool) :
    contMapToTreeSeq f (antiWord w) = f (padFalse w) := by
  simp [contMapToTreeSeq]

private theorem tendsto_padFalse_cantorPrefix (α : ℕ → Bool) :
    Tendsto (fun n : ℕ ↦ padFalse (cantorPrefix α n)) atTop (𝓝 α) := by
  rw [tendsto_pi_nhds]
  intro i
  refine tendsto_atTop_of_eventually_const (i₀ := i + 1) fun n hn ↦ ?_
  have hlen : i < (cantorPrefix α n).length := by simp; omega
  have h1 := (mem_treeCylinder_iff _ (padFalse (cantorPrefix α n))).mp
    (mem_treeCylinder_padFalse (cantorPrefix α n)) i hlen
  have h2 := (mem_treeCylinder_iff _ α).mp (mem_treeCylinder_cantorPrefix α n) i hlen
  exact h1.trans h2.symm

/-- Exact combinatorial norm identity $\|y_f\|_{\mathcal{C}} = \|f\|_\infty$ for all
$f \in C(2^{\mathbb{N}}, \mathbb{R})$. -/
theorem combENorm_contMapToTreeSeq (f : C(ℕ → Bool, ℝ)) :
    combENorm treeChains (contMapToTreeSeq f) = ENNReal.ofReal ‖f‖ := by
  classical
  have hup : combENorm treeChains (contMapToTreeSeq f) ≤ ENNReal.ofReal ‖f‖ := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hE ↦ instIsFHCTreeChains.finite hE)]
    refine iSup₂_le fun E hE ↦ ENNReal.ofReal_le_ofReal ?_
    let S := E.filter fun t ↦ (antiDecode t).isSome
    have hsum_eq : ∑ t ∈ E, |contMapToTreeSeq f t| = ∑ t ∈ S, |contMapToTreeSeq f t| := by
      rw [← Finset.sum_filter_add_sum_filter_not E (fun t ↦ (antiDecode t).isSome)]
      have h0 : ∑ t ∈ E.filter (fun t ↦ ¬ (antiDecode t).isSome), |contMapToTreeSeq f t| = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          simp [contMapToTreeSeq, Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp ht).2]
      linarith
    rw [hsum_eq]
    have hS_sub : (S : Set (List Bool)).Subsingleton := by
      intro s hs t ht
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp hs).2 with ⟨u, hu⟩
      rcases Option.isSome_iff_exists.mp (Finset.mem_filter.mp ht).2 with ⟨v, hv⟩
      have hsu := eq_antiWord_of_antiDecode_eq_some hu
      have htv := eq_antiWord_of_antiDecode_eq_some hv
      by_contra hne
      have huv : u ≠ v := fun h ↦ hne (by rw [hsu, htv, h])
      have hinc := nodesIncomparable_antiWord huv
      rw [← hsu, ← htv] at hinc
      exact hinc.not_comparable (hE.2 s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
        (Finset.card_le_one.mpr fun s hs t ht ↦
          hS_sub (Finset.mem_coe.mpr hs) (Finset.mem_coe.mpr ht)) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]; exact norm_nonneg f
    · obtain ⟨t, htS⟩ := Finset.card_eq_one.mp h1
      rw [htS, Finset.sum_singleton]
      cases hdec : antiDecode t with
      | none => simp [contMapToTreeSeq, hdec, norm_nonneg f]
      | some w =>
        simpa [contMapToTreeSeq, hdec, Real.norm_eq_abs] using f.norm_coe_le_norm (padFalse w)
  have hfin_enorm : combENorm treeChains (contMapToTreeSeq f) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  refine le_antisymm hup ?_
  rw [← ENNReal.ofReal_toReal hfin_enorm]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨α, _, hαmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_norm.comp f.continuous).continuousOn
  have hnorm_eq : ‖f‖ = |f α| := by
    refine le_antisymm ?_ (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm α)
    rw [ContinuousMap.norm_le _ (abs_nonneg (f α))]
    intro β
    simpa [Real.norm_eq_abs] using hαmax (mem_univ β)
  have htend : Tendsto (fun n : ℕ ↦ |f (padFalse (cantorPrefix α n))|) atTop (𝓝 |f α|) :=
    (continuous_abs.comp f.continuous).continuousAt.tendsto.comp
      (tendsto_padFalse_cantorPrefix α)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hdist := hn n le_rfl
  rw [Real.dist_eq] at hdist
  have hle_abs : ‖f‖ ≤ |f (padFalse (cantorPrefix α n))| + ε := by
    linarith [(abs_le.mp hdist.le).1]
  have hmem_ch : ({antiWord (cantorPrefix α n)} : Set (List Bool)) ∈ treeChains :=
    ⟨mem_finiteSubsets_iff.mpr (finite_singleton _), fun s hs t ht ↦ by
      rw [mem_singleton_iff.mp hs, mem_singleton_iff.mp ht]
      exact Or.inl (List.prefix_refl _)⟩
  have hle_enorm : ENNReal.ofReal |f (padFalse (cantorPrefix α n))| ≤
      combENorm treeChains (contMapToTreeSeq f) := by
    rw [combENorm_eq_iSup_of_forall_finite (fun _ hE ↦ instIsFHCTreeChains.finite hE)]
    refine le_iSup₂_of_le {antiWord (cantorPrefix α n)} (by simpa using hmem_ch) ?_
    simp
  have hreal := ENNReal.toReal_mono hfin_enorm hle_enorm
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hreal
  linarith

/-- Membership $y_f \in \mathrm{FIN}(\mathcal{C})$ for $f \in C(2^{\mathbb{N}}, \mathbb{R})$. -/
theorem isFinMem_contMapToTreeSeq (f : C(ℕ → Bool, ℝ)) :
    IsFinMem treeChains (contMapToTreeSeq f) := by
  rw [isFinMem_iff, combENorm_contMapToTreeSeq]
  exact ENNReal.ofReal_lt_top

/-- **Example 4.4 ($C(2^{\mathbb{N}}) \hookrightarrow \mathrm{FIN}(\mathcal{C})$,
`ZOO-fin.tex:490`)**: canonical linear isometric embedding of $C(2^{\mathbb{N}}, \mathbb{R})$ into
$\mathrm{FIN}(\mathcal{C})$. -/
def continuousMapToFinChains :
    C(ℕ → Bool, ℝ) →ₗᵢ[ℝ] FinSpace treeChains where
  toFun f := ⟨contMapToTreeSeq f, isFinMem_contMapToTreeSeq f⟩
  map_add' f g := by
    ext t
    change contMapToTreeSeq (f + g) t = contMapToTreeSeq f t + contMapToTreeSeq g t
    dsimp [contMapToTreeSeq]
    cases antiDecode t <;> simp
  map_smul' c f := by
    ext t
    change contMapToTreeSeq (c • f) t = c * contMapToTreeSeq f t
    dsimp [contMapToTreeSeq]
    cases antiDecode t <;> simp
  norm_map' f := by
    change (combENorm treeChains (contMapToTreeSeq f)).toReal = ‖f‖
    rw [combENorm_contMapToTreeSeq, ENNReal.toReal_ofReal (norm_nonneg f)]

end TreeDuality

end Papers.arxiv_2404_01733

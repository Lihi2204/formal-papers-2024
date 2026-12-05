module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jean Goubault-Larrecq,
"A Few Projective Classes of (Non-Hausdorff) Topological Spaces",
arXiv:2404.18614 (v2), https://arxiv.org/abs/2404.18614v2.
Original paper copyright (c) 2024 Jean Goubault-Larrecq (with Open Access CC-BY notice applied
by the author), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2404_18614.Coherence
public import Papers.arxiv_2404_18614.KnijnenburgExample

/-!
# Modified Knijnenburg Projective System of Compact Coherent Weakly Hausdorff Spaces

This module formalizes Example 5.3 from Section 5 of Jean
Goubault-Larrecq, *A Few Projective Classes of (Non-Hausdorff) Topological Spaces*
(`arXiv:2404.18614v2`). Modifying the ordering on each stage $X_n$ by adding the chain
$c_n \le' c_{n+1} \le' \cdots$ produces a poset $X'_n$ that is no longer a dcpo (and whose Scott
topology is therefore not sober), yet is Alexandroff-discrete, compact, coherent, and
Keimel--Lawson weakly Hausdorff, while its $\omega$-projective limit is still homeomorphic to
Knijnenburg's dcpo $X$ and hence fails to be Keimel--Lawson weakly Hausdorff.

## Main declarations

- `Papers.arxiv_2404_18614.KnijnenburgCohStage`: modified stage posets $X'_n$ with $c_i \le' c_j$
  for $n \le i \le j$.
- `Papers.arxiv_2404_18614.not_isDirectedComplete_knijnenburgCohStage`,
  `Papers.arxiv_2404_18614.not_quasiSober_knijnenburgCohStage`: $X'_n$ is not a dcpo and its
  Scott topology is not sober.
- `Papers.arxiv_2404_18614.compact_coherent_weaklyHausdorff_knijnenburgCohStage`: each stage
  `Topology.WithScott (KnijnenburgCohStage n)` is compact, coherent, and Keimel--Lawson weakly
  Hausdorff.
- `Papers.arxiv_2404_18614.knijnenburgCohProj`, `Papers.arxiv_2404_18614.knijnenburgCohDiagram`,
  `Papers.arxiv_2404_18614.knijnenburgCohCone`,
  `Papers.arxiv_2404_18614.isLimitKnijnenburgCohCone`,
  `Papers.arxiv_2404_18614.knijnenburgCohElemProj`,
  `Papers.arxiv_2404_18614.knijnenburgCohToElemCone`,
  `Papers.arxiv_2404_18614.knijnenburgCohLimitHomeomorph`,
  `Papers.arxiv_2404_18614.isLimitKnijnenburgCohToElemCone`,
  `Papers.arxiv_2404_18614.not_weaklyHausdorffSpace_knijnenburgCohLimit`: the $\omega$-projective
  system $(X'_n, p_{mn})_{m \le n}$ of compact coherent weakly Hausdorff spaces, verification that
  $(X, (p_n)_{n \in \mathbb{N}})$ is a projective limit of $(X'_n, p_{mn})$, and proof that the
  projective limit is not Keimel--Lawson weakly Hausdorff.
- `Papers.arxiv_2404_18614.not_isEpProjection_knijnenburgCohStageProj`,
  `Papers.arxiv_2404_18614.not_isEpSystem_knijnenburgCohDiagram`: explicit witnesses that
  $p_{01} \colon X'_1 \to X'_0$ admits no continuous section and `knijnenburgCohDiagram` is not
  an ep-system.

## Source correspondence

- `projlim.tex` (`arXiv:2404.18614v2`), Section 5:
  `\label{exa:knijnenburg:coh}` (and stage data for `\label{corl:wH:proj:coh}`).

## Formalization notes

In Example 5.3, `arXiv:2404.18614v2` states that the pairs
$(e_{mn}, p_{mn})$ with $m \le n$ form an ep-system on $(X'_n)_{n \in \mathbb{N}}$ (where
$e_{mn} \colon X'_m \hookrightarrow X'_n$ is the inclusion) with projective limit
$(X, (p_n)_{n \in \mathbb{N}})$. The limit-cone identification itself is valid: since
$\{c_k\} = \mathord{\uparrow}'_{k+1} c_k$ is Scott-open in $X'_{k+1}$, $(X, (p_n)_n)$
is a projective limit of $(X'_n, p_{mn})_{m \le n}$ (`knijnenburgCohLimitHomeomorph`,
`isLimitKnijnenburgCohToElemCone`). However, for $m < n$ we have $c_m \le'_m c_{m+1}$ in $X'_m$
while $c_m \not\le'_n c_{m+1}$ in $X'_n$, so $e_{mn}$ is neither monotone nor continuous,
$p_{01} \colon X'_1 \to X'_0$ admits no continuous section at all
(`not_isEpProjection_knijnenburgCohStageProj`), and `knijnenburgCohDiagram` is not an ep-system
(`not_isEpSystem_knijnenburgCohDiagram`). Thus $(X'_n, p_{mn})$ yields the $\omega$-projective
non-preservation claims (`not_weaklyHausdorffSpace_knijnenburgCohLimit`), while the ep-system
assertion of Corollary 5.4 is realized in
`Papers.arxiv_2404_18614.KnijnenburgCohEpExample` by imposing $c_i \le'' c_j$ for all
$i \le j \in \mathbb{N}$ independently of the stage index $n$.
-/

@[expose] public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Opposite Set TopologicalSpace Topology
open PaperLib PaperLib.TopologicalSpace

/-! ### 1. Modified Stage Posets $X'_n$ -/

/-- Elements of the modified $n$-th stage $X'_n$: identical underlying set to
`KnijnenburgStage n`. -/
inductive KnijnenburgCohStage (n : ℕ) : Type where
  | a (k : Fin (n + 1)) : KnijnenburgCohStage n
  | b (k : Fin (n + 1)) : KnijnenburgCohStage n
  | c (k : ℕ) : KnijnenburgCohStage n
  deriving DecidableEq

/-- Underlying-point map `KnijnenburgCohStage n → KnijnenburgStage n`. -/
def knijnenburgCohToStage {n : ℕ} : KnijnenburgCohStage n → KnijnenburgStage n
  | .a k => .a k
  | .b k => .b k
  | .c k => .c k

/-- Underlying-point map `KnijnenburgStage n → KnijnenburgCohStage n`. -/
def knijnenburgStageToCoh {n : ℕ} : KnijnenburgStage n → KnijnenburgCohStage n
  | .a k => .a k
  | .b k => .b k
  | .c k => .c k

@[simp] lemma knijnenburgCohToStage_toCoh {n : ℕ} (x : KnijnenburgStage n) :
    knijnenburgCohToStage (knijnenburgStageToCoh x) = x := by
  cases x <;> rfl

@[simp] lemma knijnenburgStageToCoh_toCoh {n : ℕ} (x : KnijnenburgCohStage n) :
    knijnenburgStageToCoh (knijnenburgCohToStage x) = x := by
  cases x <;> rfl

/-- Modified partial order $\le'$ on `KnijnenburgCohStage n`: $x \le' y$ iff $x \le y$ in $X_n$ or
$x = c_i$ and $y = c_j$ with $n \le i \le j$. -/
def KnijnenburgCohStage.le {n : ℕ} (x y : KnijnenburgCohStage n) : Prop :=
  knijnenburgCohToStage x ≤ knijnenburgCohToStage y ∨
    ∃ i j : ℕ, n ≤ i ∧ i ≤ j ∧ x = .c i ∧ y = .c j

instance instPartialOrderKnijnenburgCohStage (n : ℕ) : PartialOrder (KnijnenburgCohStage n) where
  le := KnijnenburgCohStage.le
  le_refl _ := Or.inl le_rfl
  le_trans x y z hxy hyz := by
    rcases hxy with h₁ | ⟨i, j, hni, hij, rfl, rfl⟩
    · rcases hyz with h₂ | ⟨i, j, hni, hij, hy, rfl⟩
      · exact Or.inl (h₁.trans h₂)
      · subst hy
        cases x with
        | a k =>
          refine Or.inl ?_
          change knijnenburgStageToElem (knijnenburgCohToStage (.a k)) ≤ KnijnenburgElem.c j
          change (k.1 : WithTop ℕ) ≤ (i : WithTop ℕ) at h₁
          exact WithTop.coe_le_coe.mpr ((WithTop.coe_le_coe.mp h₁).trans hij)
        | b k =>
          refine Or.inl ?_
          change knijnenburgStageToElem (knijnenburgCohToStage (.b k)) ≤ KnijnenburgElem.c j
          change (k.1 : WithTop ℕ) ≤ (i : WithTop ℕ) at h₁
          exact WithTop.coe_le_coe.mpr ((WithTop.coe_le_coe.mp h₁).trans hij)
        | c r =>
          rw [knijnenburgStage_le_iff] at h₁
          have hri : r = i := KnijnenburgElem.c_le_c_iff.mp h₁
          subst hri
          exact Or.inr ⟨r, j, hni, hij, rfl, rfl⟩
    · rcases hyz with h₂ | ⟨j', k, _, hjk, hjj', rfl⟩
      · change KnijnenburgElem.c j ≤ knijnenburgStageToElem (knijnenburgCohToStage z) at h₂
        cases z with
        | a _ | b _ => exact False.elim h₂
        | c r =>
          have hjr : j = r := KnijnenburgElem.c_le_c_iff.mp h₂
          subst hjr
          exact Or.inr ⟨i, j, hni, hij, rfl, rfl⟩
      · injection hjj' with hjeq
        subst hjeq
        exact Or.inr ⟨i, k, hni, hij.trans hjk, rfl, rfl⟩
  le_antisymm x y hxy hyx := by
    rcases hxy with h₁ | ⟨i, j, _, _, rfl, rfl⟩
    · rcases hyx with h₂ | ⟨i, j, _, _, hy, hx⟩
      · have h' := congrArg knijnenburgStageToCoh (le_antisymm h₁ h₂)
        simpa using h'
      · subst hx hy
        change KnijnenburgElem.c j ≤ KnijnenburgElem.c i at h₁
        simp only [KnijnenburgElem.c_le_c_iff] at h₁
        subst h₁
        rfl
    · rcases hyx with h₂ | ⟨_, _, _, hji, h2, h3⟩
      · change KnijnenburgElem.c j ≤ KnijnenburgElem.c i at h₂
        simp only [KnijnenburgElem.c_le_c_iff] at h₂
        subst h₂
        rfl
      · cases h2
        cases h3
        exact congrArg KnijnenburgCohStage.c (Nat.le_antisymm (by assumption) (by assumption))

/-- `KnijnenburgCohStage n` is not directed-complete: the chain $c_n \le' c_{n+1} \le' \cdots$
has no upper bound. -/
theorem not_isDirectedComplete_knijnenburgCohStage (n : ℕ) :
    ¬ Order.IsDirectedComplete (KnijnenburgCohStage n) := by
  intro hdc
  let D : Set (KnijnenburgCohStage n) := {x | ∃ k : ℕ, n ≤ k ∧ x = .c k}
  have hne : D.Nonempty := ⟨.c n, n, le_rfl, rfl⟩
  have hdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨i, hni, rfl⟩ _ ⟨j, hnj, rfl⟩
    refine ⟨.c (max i j), ⟨max i j, le_max_of_le_left hni, rfl⟩, ?_, ?_⟩
    · exact Or.inr ⟨i, max i j, hni, le_max_left i j, rfl, rfl⟩
    · exact Or.inr ⟨j, max i j, hnj, le_max_right i j, rfl, rfl⟩
  obtain ⟨u, hub, _⟩ := hdc.exists_isLUB hne hdir
  have hcn := hub ⟨n, le_rfl, rfl⟩
  cases u with
  | a k =>
    rcases hcn with h₁ | ⟨_, _, _, _, _, h⟩
    · exact h₁
    · cases h
  | b k =>
    rcases hcn with h₁ | ⟨_, _, _, _, _, h⟩
    · exact h₁
    · cases h
  | c r =>
    have hm1 := hub ⟨max n r + 1, Nat.le_succ_of_le (le_max_left n r), rfl⟩
    rcases hm1 with h₁ | ⟨_, _, _, hle, hc1, hc2⟩
    · rw [knijnenburgStage_le_iff] at h₁
      have := KnijnenburgElem.c_le_c_iff.mp h₁
      omega
    · cases hc1
      cases hc2
      omega

/-- Every upper set in `KnijnenburgCohStage n` is Scott-open, so
`Topology.WithScott (KnijnenburgCohStage n)` is Alexandroff-discrete. -/
instance instAlexandrovDiscreteWithScottKnijnenburgCohStage (n : ℕ) :
    AlexandrovDiscrete (Topology.WithScott (KnijnenburgCohStage n)) where
  isOpen_sInter S hS := by
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott (KnijnenburgCohStage n)) (D := univ),
      dirSupInaccOn_univ]
    refine ⟨fun x y hxy hx U hUS ↦
      ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (α := Topology.WithScott (KnijnenburgCohStage n)) (D := univ)).mp (hS U hUS)).1
        hxy (hx U hUS), fun D hDne hDdir u hDlub hu ↦ ?_⟩
    let D₀ : Set (KnijnenburgCohStage n) := Topology.WithScott.ofScott '' D
    have hD₀ne : D₀.Nonempty := hDne.image Topology.WithScott.ofScott
    have hD₀dir : DirectedOn (· ≤ ·) D₀ := directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)
    have hD₀fin : D₀.Finite := by
      have hsub : D₀ ⊆ (range (KnijnenburgCohStage.a (n := n))) ∪
          (range (KnijnenburgCohStage.b (n := n))) ∪
          (KnijnenburgCohStage.c (n := n) '' Iic (match Topology.WithScott.ofScott u with
            | .c k => k
            | _ => n)) := by
        rintro _ ⟨d, hdD, rfl⟩
        have hdu : d ≤ u := hDlub.1 hdD
        cases hd : Topology.WithScott.ofScott d with
        | a k => exact Or.inl (Or.inl ⟨k, rfl⟩)
        | b k => exact Or.inl (Or.inr ⟨k, rfl⟩)
        | c k =>
          refine Or.inr ⟨k, ?_, rfl⟩
          have hd' : d = Topology.WithScott.toScott (.c k) :=
            Topology.WithScott.ofScott.injective hd
          cases hu_eq : Topology.WithScott.ofScott u with
          | a r =>
            have hu' : u = Topology.WithScott.toScott (.a r) :=
              Topology.WithScott.ofScott.injective hu_eq
            rw [hd', hu'] at hdu
            rcases hdu with h₁ | ⟨_, _, _, _, _, h⟩
            · exact False.elim h₁
            · cases h
          | b r =>
            have hu' : u = Topology.WithScott.toScott (.b r) :=
              Topology.WithScott.ofScott.injective hu_eq
            rw [hd', hu'] at hdu
            rcases hdu with h₁ | ⟨_, _, _, _, _, h⟩
            · exact False.elim h₁
            · cases h
          | c m =>
            have hu' : u = Topology.WithScott.toScott (.c m) :=
              Topology.WithScott.ofScott.injective hu_eq
            rw [hd', hu'] at hdu
            rcases hdu with h₁ | ⟨_, _, _, hkm, h₁, h₂⟩
            · rw [knijnenburgStage_le_iff] at h₁
              have hkm : k = m := KnijnenburgElem.c_le_c_iff.mp h₁
              subst hkm
              exact (le_rfl : k ≤ k)
            · cases h₁
              cases h₂
              exact hkm
      exact (((finite_range (KnijnenburgCohStage.a (n := n))).union
        (finite_range (KnijnenburgCohStage.b (n := n)))).union
        ((finite_Iic _).image (KnijnenburgCohStage.c (n := n)))).subset hsub
    obtain ⟨v, hvmax⟩ := hD₀fin.exists_maximal hD₀ne
    obtain ⟨d, hdD, hdv⟩ := hvmax.prop
    have hdlub : IsLUB D d :=
      ⟨fun z hz ↦ by
        obtain ⟨w, hwD₀, hzw, hvw⟩ :=
          hD₀dir (Topology.WithScott.ofScott z) ⟨z, hz, rfl⟩ v hvmax.prop
        have hveq : v = w := le_antisymm hvw (hvmax.le_of_ge hwD₀ hvw)
        have hle : Topology.WithScott.ofScott z ≤ Topology.WithScott.ofScott d :=
          hzw.trans (hveq ▸ hdv.symm.le)
        exact hle,
        fun b hb ↦ hb hdD⟩
    exact ⟨d, ⟨hdD, hDlub.unique hdlub ▸ hu⟩⟩

/-- `Topology.WithScott (KnijnenburgCohStage n)` is not sober. -/
theorem not_quasiSober_knijnenburgCohStage (n : ℕ) :
    ¬ QuasiSober (Topology.WithScott (KnijnenburgCohStage n)) := by
  intro hsober
  let f : ℕ → Topology.WithScott (KnijnenburgCohStage n) :=
    fun k ↦ Topology.WithScott.toScott (KnijnenburgCohStage.c (n + k))
  have hpre : IsPreirreducible (range f) := by
    refine isPreirreducible_iff_isClosed_union_isClosed.mpr fun Z₁ Z₂ hZ₁ hZ₂ hsub ↦ ?_
    by_cases h1 : ∀ k : ℕ, f k ∈ Z₁
    · exact Or.inl fun _ ⟨k, hk⟩ ↦ hk ▸ h1 k
    · push Not at h1
      obtain ⟨k₁, hk₁⟩ := h1
      refine Or.inr ?_
      rintro _ ⟨k, rfl⟩
      have hle : f (max k k₁) ∈ Z₁ ∪ Z₂ := hsub ⟨max k k₁, rfl⟩
      rcases hle with hZ₁m | hZ₂m
      · exfalso
        apply hk₁
        have hspec : f (max k k₁) ⤳ f k₁ := by
          rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton]
          exact Or.inr ⟨n + k₁, n + max k k₁, Nat.le_add_right n k₁,
            Nat.add_le_add_left (le_max_right k k₁) n, rfl, rfl⟩
        exact ((closure_mono (singleton_subset_iff.mpr hZ₁m)).trans_eq hZ₁.closure_eq)
          (specializes_iff_mem_closure.mp hspec)
      · have hspec : f (max k k₁) ⤳ f k := by
          rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton]
          exact Or.inr ⟨n + k, n + max k k₁, Nat.le_add_right n k,
            Nat.add_le_add_left (le_max_left k k₁) n, rfl, rfl⟩
        exact ((closure_mono (singleton_subset_iff.mpr hZ₂m)).trans_eq hZ₂.closure_eq)
          (specializes_iff_mem_closure.mp hspec)
  have hirr : IsIrreducible (closure (range f)) :=
    ⟨⟨f 0, subset_closure (mem_range_self 0)⟩, hpre.closure⟩
  obtain ⟨g, hg⟩ := hsober.sober hirr isClosed_closure
  rw [isGenericPoint_def, Topology.IsScott.closure_singleton] at hg
  have hmem : ∀ k : ℕ, f k ∈ Iic g := fun k ↦ hg ▸ subset_closure (mem_range_self k)
  have h0 := hmem 0
  cases hg_eq : Topology.WithScott.ofScott g with
  | a k =>
    have hg' : g = Topology.WithScott.toScott (.a k) := Topology.WithScott.ofScott.injective hg_eq
    rw [hg'] at h0
    rcases h0 with h₁ | ⟨_, _, _, _, _, h⟩
    · rw [knijnenburgStage_le_iff] at h₁
      exact False.elim h₁
    · cases h
  | b k =>
    have hg' : g = Topology.WithScott.toScott (.b k) := Topology.WithScott.ofScott.injective hg_eq
    rw [hg'] at h0
    rcases h0 with h₁ | ⟨_, _, _, _, _, h⟩
    · rw [knijnenburgStage_le_iff] at h₁
      exact False.elim h₁
    · cases h
  | c m =>
    have hg' : g = Topology.WithScott.toScott (.c m) := Topology.WithScott.ofScott.injective hg_eq
    have hm1 := hmem (m + 1)
    rw [hg'] at hm1
    rcases hm1 with h₁ | ⟨_, _, _, hle, h₁, h₂⟩
    · rw [knijnenburgStage_le_iff] at h₁
      have := KnijnenburgElem.c_le_c_iff.mp h₁
      omega
    · dsimp only [f] at h₁
      cases h₁
      cases h₂
      omega

/-- Each stage `Topology.WithScott (KnijnenburgCohStage n)` is compact, coherent, and
Keimel--Lawson weakly Hausdorff. -/
theorem compact_coherent_weaklyHausdorff_knijnenburgCohStage (n : ℕ) :
    CompactSpace (Topology.WithScott (KnijnenburgCohStage n)) ∧
      IsCoherentSpace (Topology.WithScott (KnijnenburgCohStage n)) ∧
      WeaklyHausdorffSpace (Topology.WithScott (KnijnenburgCohStage n)) := by
  classical
  refine ⟨?_, ?_, WeaklyHausdorffSpace.of_alexandrovDiscrete⟩
  · refine ⟨isCompact_iff_finite_subcover.mpr fun U hU hcov ↦ ?_⟩
    obtain ⟨ia, hia⟩ := mem_iUnion.mp
      (hcov (mem_univ (Topology.WithScott.toScott (KnijnenburgCohStage.a ⟨0, Nat.zero_lt_succ n⟩))))
    obtain ⟨ib, hib⟩ := mem_iUnion.mp
      (hcov (mem_univ (Topology.WithScott.toScott (KnijnenburgCohStage.b ⟨0, Nat.zero_lt_succ n⟩))))
    have hUa := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott (KnijnenburgCohStage n)) (D := univ)).mp (hU ia)).1
    have hUb := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott (KnijnenburgCohStage n)) (D := univ)).mp (hU ib)).1
    refine ⟨{ia, ib}, fun x _ ↦ ?_⟩
    cases hx : Topology.WithScott.ofScott x with
    | a k =>
      refine mem_iUnion₂.mpr ⟨ia, Finset.mem_insert_self _ _, hUa (Or.inl ?_) hia⟩
      change knijnenburgStageToElem (.a ⟨0, Nat.zero_lt_succ n⟩) ≤
        knijnenburgStageToElem (knijnenburgCohToStage (Topology.WithScott.ofScott x))
      rw [hx]
      exact KnijnenburgElem.a_le_a_iff.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le k.1))
    | b k =>
      refine mem_iUnion₂.mpr
        ⟨ib, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hUb (Or.inl ?_) hib⟩
      change knijnenburgStageToElem (.b ⟨0, Nat.zero_lt_succ n⟩) ≤
        knijnenburgStageToElem (knijnenburgCohToStage (Topology.WithScott.ofScott x))
      rw [hx]
      exact KnijnenburgElem.b_le_b_iff.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le k.1))
    | c k =>
      refine mem_iUnion₂.mpr ⟨ia, Finset.mem_insert_self _ _, hUa (Or.inl ?_) hia⟩
      change knijnenburgStageToElem (.a ⟨0, Nat.zero_lt_succ n⟩) ≤
        knijnenburgStageToElem (knijnenburgCohToStage (Topology.WithScott.ofScott x))
      rw [hx]
      exact KnijnenburgElem.a_le_c_iff.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le k))
  · refine ⟨fun K₁ K₂ hK₁ hK₂ ↦
      ⟨?_, hK₁.stableUnderGeneralization.inter hK₂.stableUnderGeneralization⟩⟩
    refine isCompact_iff_finite_subcover.mpr fun U hU hcov ↦ ?_
    by_cases htail : ∃ k : ℕ, n ≤ k ∧
        Topology.WithScott.toScott (KnijnenburgCohStage.c k) ∈ K₁ ∩ K₂
    · let k₀ := Nat.find htail
      have hk₀ : n ≤ k₀ ∧ Topology.WithScott.toScott (KnijnenburgCohStage.c k₀) ∈ K₁ ∩ K₂ :=
        Nat.find_spec htail
      have hfin_set : ((range (KnijnenburgCohStage.a (n := n))) ∪
          (range (KnijnenburgCohStage.b (n := n))) ∪
          (KnijnenburgCohStage.c (n := n) '' Iio k₀)).Finite :=
        ((finite_range (KnijnenburgCohStage.a (n := n))).union
          (finite_range (KnijnenburgCohStage.b (n := n)))).union
          ((finite_Iio k₀).image (KnijnenburgCohStage.c (n := n)))
      let S₀ : Set (Topology.WithScott (KnijnenburgCohStage n)) :=
        (K₁ ∩ K₂) ∩ (Topology.WithScott.toScott ''
          ((range (KnijnenburgCohStage.a (n := n))) ∪
            (range (KnijnenburgCohStage.b (n := n))) ∪
            (KnijnenburgCohStage.c (n := n) '' Iio k₀)))
      have hS₀_fin : S₀.Finite := (hfin_set.image Topology.WithScott.toScott).inter_of_right _
      have hS₀_sub : S₀ ⊆ ⋃ i, U i := fun x hx ↦ hcov hx.1
      obtain ⟨t₀, ht₀⟩ := hS₀_fin.isCompact.elim_finite_subcover U hU hS₀_sub
      obtain ⟨ic₀, hic₀⟩ := mem_iUnion.mp (hcov hk₀.2)
      have hUic₀ := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (α := Topology.WithScott (KnijnenburgCohStage n)) (D := univ)).mp (hU ic₀)).1
      refine ⟨insert ic₀ t₀, fun x hxK ↦ ?_⟩
      cases hx : Topology.WithScott.ofScott x with
      | a r =>
        have hxS₀ : x ∈ S₀ := ⟨hxK, Topology.WithScott.ofScott x, Or.inl (Or.inl ⟨r, hx.symm⟩),
          Topology.WithScott.toScott_ofScott x⟩
        obtain ⟨i, hit₀, hxi⟩ := mem_iUnion₂.mp (ht₀ hxS₀)
        exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit₀, hxi⟩
      | b r =>
        have hxS₀ : x ∈ S₀ := ⟨hxK, Topology.WithScott.ofScott x, Or.inl (Or.inr ⟨r, hx.symm⟩),
          Topology.WithScott.toScott_ofScott x⟩
        obtain ⟨i, hit₀, hxi⟩ := mem_iUnion₂.mp (ht₀ hxS₀)
        exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit₀, hxi⟩
      | c r =>
        by_cases hr : r < k₀
        · have hxS₀ : x ∈ S₀ := ⟨hxK, Topology.WithScott.ofScott x, Or.inr ⟨r, hr, hx.symm⟩,
            Topology.WithScott.toScott_ofScott x⟩
          obtain ⟨i, hit₀, hxi⟩ := mem_iUnion₂.mp (ht₀ hxS₀)
          exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit₀, hxi⟩
        · have hle_r : k₀ ≤ r := Nat.le_of_not_lt hr
          refine mem_iUnion₂.mpr ⟨ic₀, Finset.mem_insert_self _ _, hUic₀ ?_ hic₀⟩
          exact Or.inr ⟨k₀, r, hk₀.1, hle_r, rfl, hx⟩
    · push Not at htail
      have hfin_set : ((range (KnijnenburgCohStage.a (n := n))) ∪
          (range (KnijnenburgCohStage.b (n := n))) ∪
          (KnijnenburgCohStage.c (n := n) '' Iio n)).Finite :=
        ((finite_range (KnijnenburgCohStage.a (n := n))).union
          (finite_range (KnijnenburgCohStage.b (n := n)))).union
          ((finite_Iio n).image (KnijnenburgCohStage.c (n := n)))
      have hK_fin : (K₁ ∩ K₂).Finite := by
        refine (hfin_set.image Topology.WithScott.toScott).subset fun x hxK ↦ ?_
        refine ⟨Topology.WithScott.ofScott x, ?_, Topology.WithScott.toScott_ofScott x⟩
        cases hx : Topology.WithScott.ofScott x with
        | a r => exact Or.inl (Or.inl ⟨r, rfl⟩)
        | b r => exact Or.inl (Or.inr ⟨r, rfl⟩)
        | c r =>
          refine Or.inr ⟨r, ?_, rfl⟩
          by_contra hr
          have hxr : x = Topology.WithScott.toScott (KnijnenburgCohStage.c r) := by
            rw [← hx, Topology.WithScott.toScott_ofScott]
          exact htail r (Nat.le_of_not_lt hr) (hxr ▸ hxK)
      exact hK_fin.isCompact.elim_finite_subcover U hU hcov

/-! ### 2. Projective System $(X'_n, p_{mn})_{m \le n}$ and Non-Weakly-Hausdorff Limit -/

/-- Transition projection $p_{mn} \colon X'_n \to X'_m$ for $m \le n$. -/
def knijnenburgCohStageBond {m n : ℕ} (h : m ≤ n) (x : KnijnenburgCohStage n) :
    KnijnenburgCohStage m :=
  knijnenburgStageToCoh (knijnenburgStageBond h (knijnenburgCohToStage x))

/-- Continuous bonding map `knijnenburgCohProj h : WithScott (KnijnenburgCohStage n) →
WithScott (KnijnenburgCohStage m)` for `m ≤ n`. -/
def knijnenburgCohProj {m n : ℕ} (h : m ≤ n) :
    Topology.WithScott (KnijnenburgCohStage n) → Topology.WithScott (KnijnenburgCohStage m) :=
  fun x ↦ Topology.WithScott.toScott (knijnenburgCohStageBond h (Topology.WithScott.ofScott x))

/-- Non-existence of a continuous section for $p_{01} \colon X'_1 \to X'_0$ (Formalization-note
witness): $c_0 \le'_0 c_1$ in $X'_0$ whereas $c_0 \not\le'_1 c_1$ in $X'_1$. -/
theorem not_isEpProjection_knijnenburgCohStageProj :
    ¬ IsEpProjection (knijnenburgCohProj (Nat.zero_le 1)) := by
  rintro ⟨e, hep⟩
  have hmono : Monotone e :=
    Topology.IsScott.monotone_of_continuous (D := univ) hep.continuous_emb
  have h01 : (Topology.WithScott.toScott (KnijnenburgCohStage.c 0) :
      Topology.WithScott (KnijnenburgCohStage 0)) ≤
      Topology.WithScott.toScott (KnijnenburgCohStage.c 1) :=
    Or.inr ⟨0, 1, Nat.zero_le 0, Nat.zero_le 1, rfl, rfl⟩
  have he01 := hmono h01
  have hp0 := Topology.WithScott.toScott.injective
    (hep.proj_comp_emb (Topology.WithScott.toScott (KnijnenburgCohStage.c 0)))
  have hp1 := Topology.WithScott.toScott.injective
    (hep.proj_comp_emb (Topology.WithScott.toScott (KnijnenburgCohStage.c 1)))
  have he0 : Topology.WithScott.ofScott
      (e (Topology.WithScott.toScott (KnijnenburgCohStage.c 0))) = KnijnenburgCohStage.c 0 := by
    have hp0' : knijnenburgCohStageBond (Nat.zero_le 1)
        (Topology.WithScott.ofScott (e (Topology.WithScott.toScott (KnijnenburgCohStage.c 0)))) =
        KnijnenburgCohStage.c 0 := hp0
    cases h : Topology.WithScott.ofScott
        (e (Topology.WithScott.toScott (KnijnenburgCohStage.c 0))) <;>
      rw [h] at hp0' <;> cases hp0'; rfl
  have he1 : Topology.WithScott.ofScott
      (e (Topology.WithScott.toScott (KnijnenburgCohStage.c 1))) = KnijnenburgCohStage.c 1 := by
    have hp1' : knijnenburgCohStageBond (Nat.zero_le 1)
        (Topology.WithScott.ofScott (e (Topology.WithScott.toScott (KnijnenburgCohStage.c 1)))) =
        KnijnenburgCohStage.c 1 := hp1
    cases h : Topology.WithScott.ofScott
        (e (Topology.WithScott.toScott (KnijnenburgCohStage.c 1))) <;>
      rw [h] at hp1' <;> cases hp1'; rfl
  change KnijnenburgCohStage.le
    (Topology.WithScott.ofScott (e (Topology.WithScott.toScott (KnijnenburgCohStage.c 0))))
    (Topology.WithScott.ofScott (e (Topology.WithScott.toScott (KnijnenburgCohStage.c 1)))) at he01
  rw [he0, he1] at he01
  rcases he01 with h₁ | ⟨_, _, h1i, _, hcw0, _⟩
  · have := KnijnenburgElem.c_le_c_iff.mp h₁
    omega
  · cases hcw0
    omega

private lemma knijnenburgCohStageBond_a {m n : ℕ} (h : m ≤ n) (k : Fin (n + 1)) :
    knijnenburgCohStageBond h (.a k) =
      .a ⟨min k.1 m, Nat.lt_succ_of_le (min_le_right _ _)⟩ := rfl

private lemma knijnenburgCohStageBond_b {m n : ℕ} (h : m ≤ n) (k : Fin (n + 1)) :
    knijnenburgCohStageBond h (.b k) =
      .b ⟨min k.1 m, Nat.lt_succ_of_le (min_le_right _ _)⟩ := rfl

private lemma knijnenburgCohStageBond_c {m n : ℕ} (h : m ≤ n) (k : ℕ) :
    knijnenburgCohStageBond h (.c k) = .c k := rfl

private lemma monotone_knijnenburgCohStageBond {m n : ℕ} (h : m ≤ n) :
    Monotone (knijnenburgCohStageBond h) := by
  intro x y hxy
  rcases hxy with h₁ | ⟨i, j, hni, hij, rfl, rfl⟩
  · refine Or.inl ?_
    cases x <;> cases y <;>
      simp only [knijnenburgCohStageBond_a, knijnenburgCohStageBond_b, knijnenburgCohStageBond_c,
        knijnenburgCohToStage, knijnenburgStage_le_iff] at h₁ ⊢ <;>
      try exact h₁
    · have hk := WithTop.coe_le_coe.mp h₁
      exact WithTop.coe_le_coe.mpr (min_le_min_right m hk)
    · have hk := WithTop.coe_le_coe.mp h₁
      exact WithTop.coe_le_coe.mpr ((min_le_left _ _).trans hk)
    · have hk := WithTop.coe_le_coe.mp h₁
      exact WithTop.coe_le_coe.mpr (min_le_min_right m hk)
    · have hk := WithTop.coe_le_coe.mp h₁
      exact WithTop.coe_le_coe.mpr ((min_le_left _ _).trans hk)
  · exact Or.inr ⟨i, j, h.trans hni, hij, rfl, rfl⟩

lemma knijnenburgCohProj_id (m : ℕ) (x : Topology.WithScott (KnijnenburgCohStage m)) :
    knijnenburgCohProj le_rfl x = x := by
  apply Topology.WithScott.toScott.injective
  change knijnenburgCohStageBond le_rfl (Topology.WithScott.ofScott x) =
    Topology.WithScott.ofScott x
  cases hx : Topology.WithScott.ofScott x with
  | a k =>
    have hk : min k.1 m = k.1 := min_eq_left (Nat.lt_succ_iff.mp k.2)
    rw [knijnenburgCohStageBond_a]
    exact congrArg KnijnenburgCohStage.a (Fin.ext hk)
  | b k =>
    have hk : min k.1 m = k.1 := min_eq_left (Nat.lt_succ_iff.mp k.2)
    rw [knijnenburgCohStageBond_b]
    exact congrArg KnijnenburgCohStage.b (Fin.ext hk)
  | c k => rfl

lemma knijnenburgCohProj_comp ⦃m n r : ℕ⦄ (h₁₂ : m ≤ n) (h₂₃ : n ≤ r)
    (x : Topology.WithScott (KnijnenburgCohStage r)) :
    knijnenburgCohProj (h₁₂.trans h₂₃) x =
      knijnenburgCohProj h₁₂ (knijnenburgCohProj h₂₃ x) := by
  apply Topology.WithScott.toScott.injective
  change knijnenburgCohStageBond (h₁₂.trans h₂₃) (Topology.WithScott.ofScott x) =
    knijnenburgCohStageBond h₁₂ (knijnenburgCohStageBond h₂₃ (Topology.WithScott.ofScott x))
  cases hx : Topology.WithScott.ofScott x with
  | a k =>
    simp only [knijnenburgCohStageBond_a]
    exact congrArg KnijnenburgCohStage.a
      (Fin.ext (by dsimp; rw [Nat.min_assoc, min_eq_right h₁₂, Nat.min_comm]))
  | b k =>
    simp only [knijnenburgCohStageBond_b]
    exact congrArg KnijnenburgCohStage.b
      (Fin.ext (by dsimp; rw [Nat.min_assoc, min_eq_right h₁₂, Nat.min_comm]))
  | c k => rfl

lemma continuous_knijnenburgCohProj ⦃m n : ℕ⦄ (h : m ≤ n) :
    Continuous (knijnenburgCohProj h) := by
  rw [continuous_def]
  intro U hUo
  have hUup := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (α := Topology.WithScott (KnijnenburgCohStage m)) (D := univ)).mp hUo).1
  exact isOpen_withScott_of_isUpperSet fun _ _ hxy hx ↦
    hUup (monotone_knijnenburgCohStageBond h hxy) hx

/-- Contravariant $\omega$-projective diagram `ℕᵒᵖ ⥤ TopCat.{0}` of compact coherent weakly
Hausdorff stages `Topology.WithScott (KnijnenburgCohStage n)`. -/
def knijnenburgCohDiagram : ℕᵒᵖ ⥤ TopCat.{0} :=
  projectiveSystemFunctor (fun n ↦ Topology.WithScott (KnijnenburgCohStage n))
    (fun _ _ h ↦ knijnenburgCohProj h)
    knijnenburgCohProj_id knijnenburgCohProj_comp continuous_knijnenburgCohProj

/-- Consequently, `knijnenburgCohDiagram` is not an ep-system (`IsEpSystem`). -/
theorem not_isEpSystem_knijnenburgCohDiagram : ¬ IsEpSystem knijnenburgCohDiagram :=
  fun h ↦ not_isEpProjection_knijnenburgCohStageProj (h.isEpProjection (Nat.zero_le 1))

/-- Canonical limit cone over `knijnenburgCohDiagram` in `TopCat.{0}` with vertex
`Topology.DirectedInverseLimit (fun n ↦ Topology.WithScott (KnijnenburgCohStage n))
(fun _ _ h ↦ knijnenburgCohProj h)`. -/
def knijnenburgCohCone : Cone knijnenburgCohDiagram :=
  projectiveSystemCone (fun n ↦ Topology.WithScott (KnijnenburgCohStage n))
    (fun _ _ h ↦ knijnenburgCohProj h)
    knijnenburgCohProj_id knijnenburgCohProj_comp continuous_knijnenburgCohProj

/-- `knijnenburgCohCone` is a limit cone in `TopCat.{0}`. -/
def isLimitKnijnenburgCohCone : IsLimit knijnenburgCohCone :=
  isLimitProjectiveSystemCone (fun n ↦ Topology.WithScott (KnijnenburgCohStage n))
    (fun _ _ h ↦ knijnenburgCohProj h)
    knijnenburgCohProj_id knijnenburgCohProj_comp continuous_knijnenburgCohProj

/-- Stage-$n$ projection map
`Topology.WithScott KnijnenburgElem → Topology.WithScott (KnijnenburgCohStage n)`. -/
def knijnenburgCohElemProj (n : ℕ) (x : Topology.WithScott KnijnenburgElem) :
    Topology.WithScott (KnijnenburgCohStage n) :=
  Topology.WithScott.toScott
    (knijnenburgStageToCoh (knijnenburgElemToStage n (Topology.WithScott.ofScott x)))

private lemma continuous_knijnenburgStageToCoh (n : ℕ) :
    Continuous fun x : Topology.WithScott (KnijnenburgStage n) ↦
      Topology.WithScott.toScott (knijnenburgStageToCoh (Topology.WithScott.ofScott x)) := by
  rw [continuous_def]
  intro U hUo
  have hUup := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (α := Topology.WithScott (KnijnenburgCohStage n)) (D := univ)).mp hUo).1
  refine isOpen_withScott_of_isUpperSet fun x y hxy hx ↦ hUup (Or.inl ?_) hx
  change knijnenburgCohToStage (knijnenburgStageToCoh (Topology.WithScott.ofScott x)) ≤
    knijnenburgCohToStage (knijnenburgStageToCoh (Topology.WithScott.ofScott y))
  rw [knijnenburgCohToStage_toCoh, knijnenburgCohToStage_toCoh]
  exact hxy

/-- Continuity of `knijnenburgCohElemProj n`. -/
lemma continuous_knijnenburgCohElemProj (n : ℕ) : Continuous (knijnenburgCohElemProj n) := by
  have hcomp : knijnenburgCohElemProj n =
      (fun y : Topology.WithScott (KnijnenburgStage n) ↦
        Topology.WithScott.toScott (knijnenburgStageToCoh (Topology.WithScott.ofScott y))) ∘
      (knijnenburgCone.π.app (op n)) := rfl
  rw [hcomp]
  exact (continuous_knijnenburgStageToCoh n).comp (knijnenburgCone.π.app (op n)).hom.continuous

/-- Cone over `knijnenburgCohDiagram` with vertex `TopCat.of (Topology.WithScott KnijnenburgElem)`,
realizing $(X, (p_n)_{n \in \mathbb{N}})$ as a projective cone. -/
def knijnenburgCohToElemCone : Cone knijnenburgCohDiagram where
  pt := TopCat.of (Topology.WithScott KnijnenburgElem)
  π :=
    { app := fun n ↦ TopCat.ofHom ⟨knijnenburgCohElemProj n.unop,
        continuous_knijnenburgCohElemProj n.unop⟩
      naturality := fun X Y φ ↦ by
        simp only [Functor.const_obj_map]
        refine ConcreteCategory.ext ?_
        ext x
        have hnat :
            knijnenburgElemToStage Y.unop (Topology.WithScott.ofScott x) =
              knijnenburgStageBond (leOfHom φ.unop)
                (knijnenburgElemToStage X.unop (Topology.WithScott.ofScott x)) :=
          congrArg Topology.WithScott.ofScott
            (ConcreteCategory.congr_hom (knijnenburgCone.π.naturality φ) x)
        apply Topology.WithScott.ofScott.injective
        change knijnenburgStageToCoh
            (knijnenburgElemToStage Y.unop (Topology.WithScott.ofScott x)) =
          knijnenburgStageToCoh
            (knijnenburgStageBond (leOfHom φ.unop)
              (knijnenburgCohToStage (knijnenburgStageToCoh
                (knijnenburgElemToStage X.unop (Topology.WithScott.ofScott x)))))
        rw [knijnenburgCohToStage_toCoh, hnat] }

end Papers.arxiv_2404_18614

end

public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Opposite Set TopologicalSpace Topology
open PaperLib PaperLib.TopologicalSpace

private structure CohDiscPt (α : Type) where
  val : α

private instance instTopologicalSpaceCohDiscPt (α : Type) : TopologicalSpace (CohDiscPt α) := ⊥

private instance instDiscreteTopologyCohDiscPt (α : Type) : DiscreteTopology (CohDiscPt α) :=
  discreteTopology_bot (CohDiscPt α)

private def cohStageMap (s : Cone knijnenburgCohDiagram) (n : ℕ) (z : s.pt) :
    Topology.WithScott (KnijnenburgCohStage n) :=
  s.π.app (op n) z

private lemma continuous_cohStageMap (s : Cone knijnenburgCohDiagram) (n : ℕ) :
    Continuous (cohStageMap s n) :=
  (s.π.app (op n)).hom.continuous

private def knijnenburgCohToDiscCone (s : Cone knijnenburgCohDiagram) :
    Cone knijnenburgDiagram where
  pt := TopCat.of (CohDiscPt s.pt)
  π :=
    { app := fun n ↦ TopCat.ofHom
        ⟨fun z ↦ Topology.WithScott.toScott
          (knijnenburgCohToStage (Topology.WithScott.ofScott (cohStageMap s n.unop z.val))),
          continuous_of_discreteTopology⟩
      naturality := fun X Y φ ↦ by
        simp only [Functor.const_obj_map]
        refine ConcreteCategory.ext ?_
        ext z
        have hnat :
            Topology.WithScott.ofScott (cohStageMap s Y.unop z.val) =
              knijnenburgCohStageBond (leOfHom φ.unop)
                (Topology.WithScott.ofScott (cohStageMap s X.unop z.val)) :=
          congrArg Topology.WithScott.ofScott
            (ConcreteCategory.congr_hom (s.π.naturality φ) z.val)
        apply Topology.WithScott.ofScott.injective
        change knijnenburgCohToStage (Topology.WithScott.ofScott (cohStageMap s Y.unop z.val)) =
          knijnenburgStageBond (leOfHom φ.unop)
            (knijnenburgCohToStage (Topology.WithScott.ofScott (cohStageMap s X.unop z.val)))
        rw [hnat, knijnenburgCohStageBond, knijnenburgCohToStage_toCoh] }

private noncomputable def knijnenburgCohLiftFun (s : Cone knijnenburgCohDiagram) (z : s.pt) :
    Topology.WithScott KnijnenburgElem :=
  knijnenburgConeLiftFun (knijnenburgCohToDiscCone s) ⟨z⟩

private lemma knijnenburgCohLiftFun_comp (s : Cone knijnenburgCohDiagram) (n : ℕ) (z : s.pt) :
    knijnenburgCohElemProj n (knijnenburgCohLiftFun s z) = cohStageMap s n z := by
  have h := congrArg Topology.WithScott.ofScott
    (knijnenburgConeLiftFun_comp (knijnenburgCohToDiscCone s) n ⟨z⟩)
  change knijnenburgElemToStage n (Topology.WithScott.ofScott (knijnenburgCohLiftFun s z)) =
    knijnenburgCohToStage (Topology.WithScott.ofScott (cohStageMap s n z)) at h
  apply Topology.WithScott.ofScott.injective
  change knijnenburgStageToCoh
      (knijnenburgElemToStage n (Topology.WithScott.ofScott (knijnenburgCohLiftFun s z))) =
    Topology.WithScott.ofScott (cohStageMap s n z)
  rw [h, knijnenburgStageToCoh_toCoh]

private lemma isOpen_withScott_coh_Ici {n : ℕ} (s₀ : KnijnenburgCohStage n) :
    IsOpen (Topology.WithScott.toScott '' Set.Ici s₀) :=
  isOpen_withScott_of_isUpperSet fun (u v : Topology.WithScott (KnijnenburgCohStage n)) huv
      ⟨y, hy, hyu⟩ ↦ by
    refine ⟨Topology.WithScott.ofScott v, ?_, Topology.WithScott.toScott_ofScott v⟩
    have hy' : s₀ ≤ y := hy
    have huv' : Topology.WithScott.ofScott u ≤ Topology.WithScott.ofScott v := huv
    have hyeq : y = Topology.WithScott.ofScott u := by
      rw [← hyu, Topology.WithScott.ofScott_toScott]
    exact (hyeq ▸ hy').trans huv'

/-- `knijnenburgCohToElemCone` is a limit cone in `TopCat.{0}`, confirming that
`Topology.WithScott KnijnenburgElem` is a projective limit of `knijnenburgCohDiagram`. -/
noncomputable def isLimitKnijnenburgCohToElemCone : IsLimit knijnenburgCohToElemCone where
  lift s := by
    refine TopCat.ofHom ⟨knijnenburgCohLiftFun s, ?_⟩
    rw [(Topology.IsScott.isTopologicalBasis_wayBelowIoi
      (P := Topology.WithScott KnijnenburgElem)).continuous_iff]
    rintro _ ⟨x, rfl⟩
    by_cases hxa : x = Topology.WithScott.toScott (KnijnenburgElem.a ⊤)
    · subst hxa
      have hemp : knijnenburgCohLiftFun s ⁻¹'
          Order.wayBelowIoi (Topology.WithScott.toScott (KnijnenburgElem.a ⊤)) = ∅ := by
        ext z
        simp only [mem_preimage, Order.mem_wayBelowIoi_iff, mem_empty_iff_false, iff_false]
        intro hwb
        exact not_wayBelow_a_top _ (KnijnenburgElem.wayBelow_withScott_iff.mp hwb)
      rw [hemp]
      exact isOpen_empty
    · by_cases hxb : x = Topology.WithScott.toScott (KnijnenburgElem.b ⊤)
      · subst hxb
        have hemp : knijnenburgCohLiftFun s ⁻¹'
            Order.wayBelowIoi (Topology.WithScott.toScott (KnijnenburgElem.b ⊤)) = ∅ := by
          ext z
          simp only [mem_preimage, Order.mem_wayBelowIoi_iff, mem_empty_iff_false, iff_false]
          intro hwb
          exact not_wayBelow_b_top _ (KnijnenburgElem.wayBelow_withScott_iff.mp hwb)
        rw [hemp]
        exact isOpen_empty
      · have hxcomp : IsCompactElement x :=
          KnijnenburgElem.wayBelow_withScott_iff.mpr
            (KnijnenburgElem.isCompactElement_of_ne_top
              (fun h ↦ hxa (congrArg Topology.WithScott.toScott h))
              (fun h ↦ hxb (congrArg Topology.WithScott.toScott h)))
        rw [Order.wayBelowIoi_eq_Ici_of_isCompactElement hxcomp]
        have hopen_stage : ∀ (n₀ : ℕ) (s₀ : KnijnenburgCohStage n₀),
            IsOpen (cohStageMap s n₀ ⁻¹' (Topology.WithScott.toScott '' Set.Ici s₀)) :=
          fun n₀ s₀ ↦ (isOpen_withScott_coh_Ici s₀).preimage (continuous_cohStageMap s n₀)
        cases hx : Topology.WithScott.ofScott x with
        | a m =>
          cases m with
          | top => exact False.elim (hxa (Topology.WithScott.ofScott.injective hx))
          | coe k =>
            have hpre_eq : knijnenburgCohLiftFun s ⁻¹' Set.Ici x =
                cohStageMap s k ⁻¹'
                  (Topology.WithScott.toScott '' Set.Ici (.a ⟨k, Nat.lt_succ_self k⟩)) := by
              ext z
              simp only [mem_preimage, Set.mem_Ici]
              have hproj := congrArg Topology.WithScott.ofScott
                (knijnenburgCohLiftFun_comp s k z)
              dsimp only [knijnenburgCohElemProj, Topology.WithScott.ofScott_toScott] at hproj
              have hxeq : x = Topology.WithScott.toScott (.a k) :=
                Topology.WithScott.ofScott.injective hx
              refine ⟨fun hle ↦ ⟨Topology.WithScott.ofScott (cohStageMap s k z), ?_,
                  Topology.WithScott.toScott_ofScott _⟩,
                fun ⟨y, hy, hyz⟩ ↦ ?_⟩
              · rw [← hproj]
                refine Or.inl ?_
                rw [knijnenburgCohToStage_toCoh]
                change knijnenburgStageToElem (.a ⟨k, Nat.lt_succ_self k⟩) ≤
                  knijnenburgStageToElem (knijnenburgElemToStage k
                    (Topology.WithScott.ofScott (knijnenburgCohLiftFun s z)))
                have hle' : KnijnenburgElem.a k ≤
                    Topology.WithScott.ofScott (knijnenburgCohLiftFun s z) := by
                  rwa [hxeq] at hle
                cases hgz : Topology.WithScott.ofScott (knijnenburgCohLiftFun s z) with
                | b _ => rw [hgz] at hle'; exact False.elim hle'
                | a w =>
                  cases w with
                  | top => exact KnijnenburgElem.a_le_a_iff.mpr le_rfl
                  | coe r =>
                    rw [hgz, KnijnenburgElem.a_le_a_iff] at hle'
                    exact KnijnenburgElem.a_le_a_iff.mpr
                      (WithTop.coe_le_coe.mpr (le_min (WithTop.coe_le_coe.mp hle') le_rfl))
                | c r =>
                  rw [hgz, KnijnenburgElem.a_le_c_iff] at hle'
                  exact KnijnenburgElem.a_le_c_iff.mpr hle'
              · have hyn : Topology.WithScott.ofScott (cohStageMap s k z) = y :=
                  Topology.WithScott.toScott.injective
                    (hyz.symm.trans (Topology.WithScott.toScott_ofScott _))
                rw [hyn] at hproj
                rw [hxeq]
                change KnijnenburgElem.a k ≤
                  Topology.WithScott.ofScott (knijnenburgCohLiftFun s z)
                rcases (Set.mem_Ici.mp hy) with h₁ | ⟨_, _, _, _, h₁, _⟩
                · change knijnenburgStageToElem (.a ⟨k, Nat.lt_succ_self k⟩) ≤
                    knijnenburgStageToElem (knijnenburgCohToStage y) at h₁
                  cases y with
                  | b _ => exact False.elim h₁
                  | c r =>
                    cases hgz : Topology.WithScott.ofScott (knijnenburgCohLiftFun s z) with
                    | a w =>
                      cases w <;> (rw [hgz] at hproj; cases hproj)
                    | b w =>
                      cases w <;> (rw [hgz] at hproj; cases hproj)
                    | c m =>
                      rw [hgz] at hproj
                      cases hproj
                      exact h₁
                  | a r =>
                    cases hgz : Topology.WithScott.ofScott (knijnenburgCohLiftFun s z) with
                    | b w => cases w <;> (rw [hgz] at hproj; cases hproj)
                    | c _ => rw [hgz] at hproj; cases hproj
                    | a w =>
                      cases w with
                      | top => exact KnijnenburgElem.a_le_a_iff.mpr le_top
                      | coe m =>
                        rw [hgz] at hproj
                        change KnijnenburgCohStage.a ⟨min m k, _⟩ = KnijnenburgCohStage.a r at hproj
                        injection hproj with hproj
                        have hkr : k ≤ r.1 :=
                          WithTop.coe_le_coe.mp (KnijnenburgElem.a_le_a_iff.mp h₁)
                        have hrk : r.1 = k :=
                          Nat.le_antisymm (Nat.lt_succ_iff.mp r.2) hkr
                        have hmin : min m k = k := (congrArg Fin.val hproj).trans hrk
                        exact KnijnenburgElem.a_le_a_iff.mpr
                          (WithTop.coe_le_coe.mpr (min_eq_right_iff.mp hmin))
                · cases h₁
            rw [hpre_eq]
            exact hopen_stage k (.a ⟨k, Nat.lt_succ_self k⟩)
        | b m =>
          cases m with
          | top => exact False.elim (hxb (Topology.WithScott.ofScott.injective hx))
          | coe k =>
            have hpre_eq : knijnenburgCohLiftFun s ⁻¹' Set.Ici x =
                cohStageMap s k ⁻¹'
                  (Topology.WithScott.toScott '' Set.Ici (.b ⟨k, Nat.lt_succ_self k⟩)) := by
              ext z
              simp only [mem_preimage, Set.mem_Ici]
              have hproj := congrArg Topology.WithScott.ofScott
                (knijnenburgCohLiftFun_comp s k z)
              dsimp only [knijnenburgCohElemProj, Topology.WithScott.ofScott_toScott] at hproj
              have hxeq : x = Topology.WithScott.toScott (.b k) :=
                Topology.WithScott.ofScott.injective hx
              refine ⟨fun hle ↦ ⟨Topology.WithScott.ofScott (cohStageMap s k z), ?_,
                  Topology.WithScott.toScott_ofScott _⟩,
                fun ⟨y, hy, hyz⟩ ↦ ?_⟩
              · rw [← hproj]
                refine Or.inl ?_
                rw [knijnenburgCohToStage_toCoh]
                change knijnenburgStageToElem (.b ⟨k, Nat.lt_succ_self k⟩) ≤
                  knijnenburgStageToElem (knijnenburgElemToStage k
                    (Topology.WithScott.ofScott (knijnenburgCohLiftFun s z)))
                have hle' : KnijnenburgElem.b k ≤
                    Topology.WithScott.ofScott (knijnenburgCohLiftFun s z) := by
                  rwa [hxeq] at hle
                cases hgz : Topology.WithScott.ofScott (knijnenburgCohLiftFun s z) with
                | a _ => rw [hgz] at hle'; exact False.elim hle'
                | b w =>
                  cases w with
                  | top => exact KnijnenburgElem.b_le_b_iff.mpr le_rfl
                  | coe r =>
                    rw [hgz, KnijnenburgElem.b_le_b_iff] at hle'
                    exact KnijnenburgElem.b_le_b_iff.mpr
                      (WithTop.coe_le_coe.mpr (le_min (WithTop.coe_le_coe.mp hle') le_rfl))
                | c r =>
                  rw [hgz, KnijnenburgElem.b_le_c_iff] at hle'
                  exact KnijnenburgElem.b_le_c_iff.mpr hle'
              · have hyn : Topology.WithScott.ofScott (cohStageMap s k z) = y :=
                  Topology.WithScott.toScott.injective
                    (hyz.symm.trans (Topology.WithScott.toScott_ofScott _))
                rw [hyn] at hproj
                rw [hxeq]
                change KnijnenburgElem.b k ≤
                  Topology.WithScott.ofScott (knijnenburgCohLiftFun s z)
                rcases (Set.mem_Ici.mp hy) with h₁ | ⟨_, _, _, _, h₁, _⟩
                · change knijnenburgStageToElem (.b ⟨k, Nat.lt_succ_self k⟩) ≤
                    knijnenburgStageToElem (knijnenburgCohToStage y) at h₁
                  cases y with
                  | a _ => exact False.elim h₁
                  | c r =>
                    cases hgz : Topology.WithScott.ofScott (knijnenburgCohLiftFun s z) with
                    | a w => cases w <;> (rw [hgz] at hproj; cases hproj)
                    | b w => cases w <;> (rw [hgz] at hproj; cases hproj)
                    | c m =>
                      rw [hgz] at hproj
                      cases hproj
                      exact h₁
                  | b r =>
                    cases hgz : Topology.WithScott.ofScott (knijnenburgCohLiftFun s z) with
                    | a w => cases w <;> (rw [hgz] at hproj; cases hproj)
                    | c _ => rw [hgz] at hproj; cases hproj
                    | b w =>
                      cases w with
                      | top => exact KnijnenburgElem.b_le_b_iff.mpr le_top
                      | coe m =>
                        rw [hgz] at hproj
                        change KnijnenburgCohStage.b ⟨min m k, _⟩ = KnijnenburgCohStage.b r at hproj
                        injection hproj with hproj
                        have hkr : k ≤ r.1 :=
                          WithTop.coe_le_coe.mp (KnijnenburgElem.b_le_b_iff.mp h₁)
                        have hrk : r.1 = k :=
                          Nat.le_antisymm (Nat.lt_succ_iff.mp r.2) hkr
                        have hmin : min m k = k := (congrArg Fin.val hproj).trans hrk
                        exact KnijnenburgElem.b_le_b_iff.mpr
                          (WithTop.coe_le_coe.mpr (min_eq_right_iff.mp hmin))
                · cases h₁
            rw [hpre_eq]
            exact hopen_stage k (.b ⟨k, Nat.lt_succ_self k⟩)
        | c k =>
          have hpre_eq : knijnenburgCohLiftFun s ⁻¹' Set.Ici x =
              cohStageMap s (k + 1) ⁻¹'
                (Topology.WithScott.toScott ''
                  Set.Ici (KnijnenburgCohStage.c k : KnijnenburgCohStage (k + 1))) := by
            ext z
            simp only [mem_preimage, Set.mem_Ici]
            have hproj := congrArg Topology.WithScott.ofScott
              (knijnenburgCohLiftFun_comp s (k + 1) z)
            dsimp only [knijnenburgCohElemProj, Topology.WithScott.ofScott_toScott] at hproj
            have hxeq : x = Topology.WithScott.toScott (.c k) :=
              Topology.WithScott.ofScott.injective hx
            refine ⟨fun hle ↦ ⟨Topology.WithScott.ofScott (cohStageMap s (k + 1) z), ?_,
                Topology.WithScott.toScott_ofScott _⟩,
              fun ⟨y, hy, hyz⟩ ↦ ?_⟩
            · rw [← hproj]
              have hle' : KnijnenburgElem.c k ≤
                  Topology.WithScott.ofScott (knijnenburgCohLiftFun s z) := by
                rwa [hxeq] at hle
              cases hgz : Topology.WithScott.ofScott (knijnenburgCohLiftFun s z) with
              | a _ | b _ => rw [hgz] at hle'; exact False.elim hle'
              | c r =>
                rw [hgz, KnijnenburgElem.c_le_c_iff] at hle'
                subst hle'
                exact Set.mem_Ici.mpr (le_rfl : KnijnenburgCohStage.c k ≤ KnijnenburgCohStage.c k)
            · have hyn : Topology.WithScott.ofScott (cohStageMap s (k + 1) z) = y :=
                Topology.WithScott.toScott.injective
                  (hyz.symm.trans (Topology.WithScott.toScott_ofScott _))
              rw [hyn] at hproj
              rw [hxeq]
              change KnijnenburgElem.c k ≤
                Topology.WithScott.ofScott (knijnenburgCohLiftFun s z)
              rcases (Set.mem_Ici.mp hy) with h₁ | ⟨i, _, hki, _, hci, _⟩
              · change knijnenburgStageToElem (.c k) ≤
                  knijnenburgStageToElem (knijnenburgCohToStage y) at h₁
                cases y with
                | a _ | b _ => exact False.elim h₁
                | c r =>
                  have hkr : k = r := KnijnenburgElem.c_le_c_iff.mp h₁
                  subst hkr
                  cases hgz : Topology.WithScott.ofScott (knijnenburgCohLiftFun s z) with
                  | a w => cases w <;> (rw [hgz] at hproj; cases hproj)
                  | b w => cases w <;> (rw [hgz] at hproj; cases hproj)
                  | c m =>
                    rw [hgz] at hproj
                    cases hproj
                    exact le_rfl
              · cases hci
                omega
          rw [hpre_eq]
          exact hopen_stage (k + 1) (.c k)
  fac s j := by
    refine ConcreteCategory.ext ?_
    ext z
    exact knijnenburgCohLiftFun_comp s j.unop z
  uniq s m hm := by
    refine ConcreteCategory.ext ?_
    ext z
    apply Topology.WithScott.ofScott.injective
    refine knijnenburgElem_eq_of_toStage_eq fun n ↦ ?_
    have hm_n :
        knijnenburgStageToCoh (knijnenburgElemToStage n (Topology.WithScott.ofScott (m z))) =
          Topology.WithScott.ofScott (cohStageMap s n z) :=
      congrArg Topology.WithScott.ofScott (ConcreteCategory.congr_hom (hm (op n)) z)
    have hcomp_n :
        knijnenburgStageToCoh
            (knijnenburgElemToStage n (Topology.WithScott.ofScott (knijnenburgCohLiftFun s z))) =
          Topology.WithScott.ofScott (cohStageMap s n z) :=
      congrArg Topology.WithScott.ofScott (knijnenburgCohLiftFun_comp s n z)
    have heq := congrArg knijnenburgCohToStage (hm_n.trans hcomp_n.symm)
    rw [knijnenburgCohToStage_toCoh, knijnenburgCohToStage_toCoh] at heq
    exact heq

/-- Canonical homeomorphism `knijnenburgCohCone.pt ≃ₜ Topology.WithScott KnijnenburgElem`
exhibiting Knijnenburg's dcpo as the projective limit of `knijnenburgCohDiagram`. -/
noncomputable def knijnenburgCohLimitHomeomorph :
    knijnenburgCohCone.pt ≃ₜ Topology.WithScott KnijnenburgElem :=
  TopCat.homeoOfIso
    (isLimitKnijnenburgCohCone.conePointUniqueUpToIso isLimitKnijnenburgCohToElemCone)

/-- The projective limit `knijnenburgCohCone.pt` of the compact coherent Keimel--Lawson weakly
Hausdorff $\omega$-projective system `knijnenburgCohDiagram` is not Keimel--Lawson weakly
Hausdorff. -/
theorem not_weaklyHausdorffSpace_knijnenburgCohLimit :
    ¬ WeaklyHausdorffSpace knijnenburgCohCone.pt := fun hwH ↦
  not_weaklyHausdorffSpace_knijnenburg
    ((weaklyHausdorffSpace_congr knijnenburgCohLimitHomeomorph).mp hwH)

end Papers.arxiv_2404_18614

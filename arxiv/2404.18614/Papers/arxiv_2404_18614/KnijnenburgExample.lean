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

public import Papers.arxiv_2404_18614.KnijnenburgDcpo
public import Mathlib.Topology.AlexandrovDiscrete

/-!
# Knijnenburg's Sober Weakly Hausdorff EP-System

This module constructs the $\omega$-projective ep-system $(X_n, e_{mn}, p_{mn})_{m \le n}$ of
compact, sober, Keimel--Lawson weakly Hausdorff, non-coherent
spaces approximating Knijnenburg's algebraic dcpo $X$ in Section 5 of Jean Goubault-Larrecq,
*A Few Projective Classes of (Non-Hausdorff) Topological Spaces* (`arXiv:2404.18614v2`).
For the modified ep-system $(X'_n, e_{mn}, p_{mn})_{m \le n}$,
see `Papers.arxiv_2404_18614.KnijnenburgCohExample`.

## Main declarations

- `Papers.arxiv_2404_18614.KnijnenburgStage`,
  `Papers.arxiv_2404_18614.knijnenburgStageToElem`,
  `Papers.arxiv_2404_18614.knijnenburgElemToStage`,
  `Papers.arxiv_2404_18614.knijnenburgStageBond`,
  `Papers.arxiv_2404_18614.knijnenburgStageEmb`: finite-height dcpo approximations $X_n$ and
  their bonding/section maps.
- `Papers.arxiv_2404_18614.compact_sober_weaklyHausdorff_knijnenburgStage`,
  `Papers.arxiv_2404_18614.not_isCoherentSpace_knijnenburgStage`: each stage
  `Topology.WithScott (KnijnenburgStage n)` is compact, sober, and Keimel--Lawson weakly Hausdorff,
  yet not coherent.
- `Papers.arxiv_2404_18614.knijnenburgStageProj`,
  `Papers.arxiv_2404_18614.knijnenburgStageEmbMap`,
  `Papers.arxiv_2404_18614.knijnenburgStageEmbMap_id`,
  `Papers.arxiv_2404_18614.knijnenburgStageEmbMap_comp`,
  `Papers.arxiv_2404_18614.isEpPair_knijnenburgStage`,
  `Papers.arxiv_2404_18614.knijnenburgDiagram`,
  `Papers.arxiv_2404_18614.isEpSystem_knijnenburgDiagram`,
  `Papers.arxiv_2404_18614.knijnenburgCone`,
  `Papers.arxiv_2404_18614.isLimitKnijnenburgCone`: ep-system structure and verification that
  `Topology.WithScott KnijnenburgElem` is its projective limit in `TopCat.{0}`.

## Source correspondence

- `projlim.tex` (`arXiv:2404.18614v2`), Section 5:
  `\label{exa:knijnenburg:wH}` (and stage data for `\label{corl:wH:proj}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_18614

open CategoryTheory CategoryTheory.Limits Filter Function Opposite Set TopologicalSpace Topology
open PaperLib PaperLib.TopologicalSpace

/-! ### Stagewise Subposets $X_n$ -/

/-- Elements of the $n$-th approximation $X_n$ of Knijnenburg's dcpo: $a_0, \dots, a_n$,
$b_0, \dots, b_n$, and all $c_k$ ($k \in \mathbb{N}$). -/
inductive KnijnenburgStage (n : ℕ) : Type where
  | a (k : Fin (n + 1)) : KnijnenburgStage n
  | b (k : Fin (n + 1)) : KnijnenburgStage n
  | c (k : ℕ) : KnijnenburgStage n
  deriving DecidableEq

/-- Canonical embedding $e_n \colon X_n \to X$ into Knijnenburg's dcpo. -/
def knijnenburgStageToElem {n : ℕ} : KnijnenburgStage n → KnijnenburgElem
  | .a k => .a (k.1 : WithTop ℕ)
  | .b k => .b (k.1 : WithTop ℕ)
  | .c k => .c k

/-- Canonical projection $p_n \colon X \to X_n$ clamping $a_k, b_k$ at $n$. -/
def knijnenburgElemToStage (n : ℕ) : KnijnenburgElem → KnijnenburgStage n
  | .a ⊤ => .a ⟨n, Nat.lt_succ_self n⟩
  | .a (k : ℕ) => .a ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩
  | .b ⊤ => .b ⟨n, Nat.lt_succ_self n⟩
  | .b (k : ℕ) => .b ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩
  | .c k => .c k

/-- Transition projection $p_{mn} \colon X_n \to X_m$ for $m \le n$. -/
def knijnenburgStageBond {m n : ℕ} (_ : m ≤ n) (x : KnijnenburgStage n) : KnijnenburgStage m :=
  knijnenburgElemToStage m (knijnenburgStageToElem x)

/-- Transition embedding $e_{mn} \colon X_m \to X_n$ for $m \le n$. -/
def knijnenburgStageEmb {m n : ℕ} (h : m ≤ n) : KnijnenburgStage m → KnijnenburgStage n
  | .a k => .a ⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.2) h)⟩
  | .b k => .b ⟨k.1, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp k.2) h)⟩
  | .c k => .c k

/-- Partial order on `KnijnenburgStage n` induced from `KnijnenburgElem`. -/
def KnijnenburgStage.le {n : ℕ} (x y : KnijnenburgStage n) : Prop :=
  knijnenburgStageToElem x ≤ knijnenburgStageToElem y

instance instPartialOrderKnijnenburgStage (n : ℕ) : PartialOrder (KnijnenburgStage n) where
  le := KnijnenburgStage.le
  le_refl _ := le_rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm x y h₁ h₂ := by
    have h := le_antisymm h₁ h₂
    cases x <;> cases y <;> dsimp [knijnenburgStageToElem] at h
    · exact congrArg KnijnenburgStage.a (Fin.ext (WithTop.coe_inj.mp (KnijnenburgElem.a.inj h)))
    · cases h
    · cases h
    · cases h
    · exact congrArg KnijnenburgStage.b (Fin.ext (WithTop.coe_inj.mp (KnijnenburgElem.b.inj h)))
    · cases h
    · cases h
    · cases h
    · exact congrArg KnijnenburgStage.c (KnijnenburgElem.c.inj h)

lemma knijnenburgStage_le_iff {n : ℕ} (x y : KnijnenburgStage n) :
    x ≤ y ↔ knijnenburgStageToElem x ≤ knijnenburgStageToElem y := Iff.rfl

lemma isOpen_withScott_of_isUpperSet {P : Type*} [Preorder P]
    [AlexandrovDiscrete (Topology.WithScott P)] {s : Set (Topology.WithScott P)}
    (hs : IsUpperSet s) : IsOpen s :=
  isOpen_iff_forall_specializes.mpr fun _ _ hxy hy ↦
    hs (by simpa [specializes_iff_mem_closure, Topology.IsScott.closure_singleton] using hxy) hy

lemma isClosed_withScott_of_isLowerSet {P : Type*} [Preorder P]
    [AlexandrovDiscrete (Topology.WithScott P)] {s : Set (Topology.WithScott P)}
    (hs : IsLowerSet s) : IsClosed s :=
  isOpen_compl_iff.mp (isOpen_withScott_of_isUpperSet hs.compl)

/-- In `KnijnenburgStage n`, every nonempty directed subset contains its supremum, so `X_n` is a
dcpo and its Scott topology is Alexandroff-discrete. -/
theorem exists_mem_isLUB_of_directed_knijnenburgStage (n : ℕ) {D : Set (KnijnenburgStage n)}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ∃ u ∈ D, IsLUB D u := by
  by_cases hc : ∃ k : ℕ, KnijnenburgStage.c k ∈ D
  · obtain ⟨k, hkD⟩ := hc
    refine ⟨KnijnenburgStage.c k, hkD, ⟨fun d hd ↦ ?_, fun b hb ↦ hb hkD⟩⟩
    obtain ⟨w, _, hcw, hdw⟩ := hdir (KnijnenburgStage.c k) hkD d hd
    have hweq : knijnenburgStageToElem w = KnijnenburgElem.c k :=
      KnijnenburgElem.eq_of_c_le hcw
    cases w <;> simp_all [knijnenburgStageToElem]
  · push Not at hc
    have hfin : D.Finite := by
      have hsub : D ⊆ (range KnijnenburgStage.a) ∪ (range KnijnenburgStage.b) := fun d hd ↦ by
        cases d with
        | a k => exact Or.inl ⟨k, rfl⟩
        | b k => exact Or.inr ⟨k, rfl⟩
        | c k => exact False.elim (hc k hd)
      exact ((finite_range KnijnenburgStage.a).union (finite_range KnijnenburgStage.b)).subset hsub
    obtain ⟨u, hmax⟩ := hfin.exists_maximal hne
    refine ⟨u, hmax.prop, ⟨fun d hd ↦ ?_, fun b hb ↦ hb hmax.prop⟩⟩
    obtain ⟨w, hwD, hdw, huw⟩ := hdir d hd u hmax.prop
    exact hdw.trans (hmax.le_of_ge hwD huw)

instance instIsDirectedCompleteKnijnenburgStage (n : ℕ) :
    Order.IsDirectedComplete (KnijnenburgStage n) where
  exists_isLUB _ hne hdir :=
    let ⟨u, _, hlu⟩ := exists_mem_isLUB_of_directed_knijnenburgStage n hne hdir
    ⟨u, hlu⟩

/-- Every upper set in `KnijnenburgStage n` is Scott-open, so
`Topology.WithScott (KnijnenburgStage n)` is Alexandroff-discrete. -/
instance instAlexandrovDiscreteWithScottKnijnenburgStage (n : ℕ) :
    AlexandrovDiscrete (Topology.WithScott (KnijnenburgStage n)) where
  isOpen_sInter S hS := by
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott (KnijnenburgStage n)) (D := univ),
      dirSupInaccOn_univ]
    refine ⟨?_, fun D hDne hDdir u hDlub hu ↦ ?_⟩
    · intro x y hxy hx U hUS
      have hUup := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (α := Topology.WithScott (KnijnenburgStage n)) (D := univ)).mp (hS U hUS)).1
      exact hUup hxy (hx U hUS)
    · let D₀ : Set (KnijnenburgStage n) := Topology.WithScott.ofScott '' D
      have hD₀dir : DirectedOn (· ≤ ·) D₀ :=
        directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)
      obtain ⟨v, hvD₀, hvlub⟩ := exists_mem_isLUB_of_directed_knijnenburgStage n
        (hDne.image Topology.WithScott.ofScott) hD₀dir
      obtain ⟨d, hdD, hdeq⟩ := hvD₀
      have hdlub : IsLUB D (Topology.WithScott.toScott v) :=
        ⟨fun z hz ↦ hvlub.1 ⟨z, hz, rfl⟩,
          fun b hb ↦ hvlub.2 fun _ ⟨z, hz, hzy⟩ ↦ hzy ▸ hb hz⟩
      rw [hDlub.unique hdlub] at hu
      have hdeq' : Topology.WithScott.toScott v = d := by
        rw [← hdeq, Topology.WithScott.toScott_ofScott]
      exact ⟨d, hdD, hdeq' ▸ hu⟩

/-- Each stage `Topology.WithScott (KnijnenburgStage n)` is compact, sober, and Keimel--Lawson
weakly Hausdorff. -/
theorem compact_sober_weaklyHausdorff_knijnenburgStage (n : ℕ) :
    CompactSpace (Topology.WithScott (KnijnenburgStage n)) ∧
      QuasiSober (Topology.WithScott (KnijnenburgStage n)) ∧
      T0Space (Topology.WithScott (KnijnenburgStage n)) ∧
      WeaklyHausdorffSpace (Topology.WithScott (KnijnenburgStage n)) := by
  classical
  refine ⟨?_, ?_, inferInstance, WeaklyHausdorffSpace.of_alexandrovDiscrete⟩
  · refine ⟨isCompact_iff_finite_subcover.mpr fun U hU hcov ↦ ?_⟩
    obtain ⟨ia, hia⟩ := mem_iUnion.mp
      (hcov (mem_univ (Topology.WithScott.toScott (KnijnenburgStage.a ⟨0, Nat.zero_lt_succ n⟩))))
    obtain ⟨ib, hib⟩ := mem_iUnion.mp
      (hcov (mem_univ (Topology.WithScott.toScott (KnijnenburgStage.b ⟨0, Nat.zero_lt_succ n⟩))))
    have hUa := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott (KnijnenburgStage n)) (D := univ)).mp (hU ia)).1
    have hUb := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott (KnijnenburgStage n)) (D := univ)).mp (hU ib)).1
    refine ⟨{ia, ib}, fun x _ ↦ ?_⟩
    cases hx : Topology.WithScott.ofScott x with
    | a k =>
      refine mem_iUnion₂.mpr ⟨ia, Finset.mem_insert_self _ _, hUa ?_ hia⟩
      change knijnenburgStageToElem (.a ⟨0, Nat.zero_lt_succ n⟩) ≤
        knijnenburgStageToElem (Topology.WithScott.ofScott x)
      rw [hx]
      exact KnijnenburgElem.a_le_a_iff.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le k.1))
    | b k =>
      refine mem_iUnion₂.mpr
        ⟨ib, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hUb ?_ hib⟩
      change knijnenburgStageToElem (.b ⟨0, Nat.zero_lt_succ n⟩) ≤
        knijnenburgStageToElem (Topology.WithScott.ofScott x)
      rw [hx]
      exact KnijnenburgElem.b_le_b_iff.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le k.1))
    | c k =>
      refine mem_iUnion₂.mpr ⟨ia, Finset.mem_insert_self _ _, hUa ?_ hia⟩
      change knijnenburgStageToElem (.a ⟨0, Nat.zero_lt_succ n⟩) ≤
        knijnenburgStageToElem (Topology.WithScott.ofScott x)
      rw [hx]
      exact KnijnenburgElem.a_le_c_iff.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le k))
  · refine ⟨fun {C} hCirr hCcl ↦ ?_⟩
    have hCdir : DirectedOn (· ≤ ·) (Topology.WithScott.ofScott '' C) := by
      rintro _ ⟨x, hxC, rfl⟩ _ ⟨y, hyC, rfl⟩
      have hUx : IsOpen (Topology.WithScott.toScott '' Ici (Topology.WithScott.ofScott x)) :=
        isOpen_withScott_of_isUpperSet fun u v huv ⟨z, hzx, hzu⟩ ↦ by
          refine ⟨Topology.WithScott.ofScott v, ?_, Topology.WithScott.toScott_ofScott v⟩
          have hzeq : z = Topology.WithScott.ofScott u := by
            rw [← hzu, Topology.WithScott.ofScott_toScott]
          have hzx' : Topology.WithScott.ofScott x ≤ Topology.WithScott.ofScott u := hzeq ▸ hzx
          exact hzx'.trans huv
      have hUy : IsOpen (Topology.WithScott.toScott '' Ici (Topology.WithScott.ofScott y)) :=
        isOpen_withScott_of_isUpperSet fun u v huv ⟨z, hzy, hzu⟩ ↦ by
          refine ⟨Topology.WithScott.ofScott v, ?_, Topology.WithScott.toScott_ofScott v⟩
          have hzeq : z = Topology.WithScott.ofScott u := by
            rw [← hzu, Topology.WithScott.ofScott_toScott]
          have hzy' : Topology.WithScott.ofScott y ≤ Topology.WithScott.ofScott u := hzeq ▸ hzy
          exact hzy'.trans huv
      obtain ⟨w, hwC, ⟨_, hxw, hwx⟩, ⟨_, hyw, hwy⟩⟩ :=
        hCirr.isPreirreducible _ _ hUx hUy
          ⟨x, hxC, Topology.WithScott.ofScott x,
            (le_rfl : Topology.WithScott.ofScott x ≤ Topology.WithScott.ofScott x),
            Topology.WithScott.toScott_ofScott x⟩
          ⟨y, hyC, Topology.WithScott.ofScott y,
            (le_rfl : Topology.WithScott.ofScott y ≤ Topology.WithScott.ofScott y),
            Topology.WithScott.toScott_ofScott y⟩
      refine ⟨Topology.WithScott.ofScott w, ⟨w, hwC, rfl⟩, ?_, ?_⟩
      · rwa [← Topology.WithScott.toScott.injective hwx]
      · rwa [← Topology.WithScott.toScott.injective hwy]
    obtain ⟨u, huC, hulub⟩ := exists_mem_isLUB_of_directed_knijnenburgStage n
      (hCirr.nonempty.image Topology.WithScott.ofScott) hCdir
    obtain ⟨w, hwC, hwu⟩ := huC
    refine ⟨w, ?_⟩
    rw [isGenericPoint_def, Topology.IsScott.closure_singleton]
    refine Subset.antisymm (fun z hz ↦ (Topology.IsScott.isLowerSet_of_isClosed hCcl).Iic_subset
      hwC hz) fun z hzC ↦ ?_
    have hle : Topology.WithScott.ofScott z ≤ u := hulub.1 ⟨z, hzC, rfl⟩
    rw [← hwu] at hle
    exact hle

/-- No stage `Topology.WithScott (KnijnenburgStage n)` is coherent, since
`nhdsKer {a 0} ∩ nhdsKer {b 0} = range c` is infinite discrete and hence not compact. -/
theorem not_isCoherentSpace_knijnenburgStage (n : ℕ) :
    ¬ IsCoherentSpace (Topology.WithScott (KnijnenburgStage n)) := by
  intro hcoh
  let xa := Topology.WithScott.toScott (KnijnenburgStage.a ⟨0, Nat.zero_lt_succ n⟩)
  let xb := Topology.WithScott.toScott (KnijnenburgStage.b ⟨0, Nat.zero_lt_succ n⟩)
  have hcomp := (hcoh.isCompactSaturated_inter
    (isCompactSaturated_nhdsKer_singleton xa) (isCompactSaturated_nhdsKer_singleton xb)).isCompact
  let f : ℕ → Topology.WithScott (KnijnenburgStage n) :=
    fun k ↦ Topology.WithScott.toScott (KnijnenburgStage.c k)
  have hsub : range f ⊆ nhdsKer ({xa} : Set _) ∩ nhdsKer ({xb} : Set _) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨mem_nhdsKer_singleton.mpr ?_, mem_nhdsKer_singleton.mpr ?_⟩
    · rw [specializes_iff_forall_open]
      intro U hUo hxaU
      have hUup := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (α := Topology.WithScott (KnijnenburgStage n)) (D := univ)).mp hUo).1
      exact hUup (KnijnenburgElem.a_le_c_iff.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le k))) hxaU
    · rw [specializes_iff_forall_open]
      intro U hUo hxbU
      have hUup := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
        (α := Topology.WithScott (KnijnenburgStage n)) (D := univ)).mp hUo).1
      exact hUup (KnijnenburgElem.b_le_c_iff.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le k))) hxbU
  have hrange_eq : nhdsKer ({xa} : Set _) ∩ nhdsKer ({xb} : Set _) = range f := by
    refine Subset.antisymm (fun z ⟨hza, hzb⟩ ↦ ?_) hsub
    have ha' : xa ≤ z := by
      have h := specializes_iff_mem_closure.mp (mem_nhdsKer_singleton.mp hza)
      rwa [Topology.IsScott.closure_singleton] at h
    have hb' : xb ≤ z := by
      have h := specializes_iff_mem_closure.mp (mem_nhdsKer_singleton.mp hzb)
      rwa [Topology.IsScott.closure_singleton] at h
    change knijnenburgStageToElem (.a ⟨0, Nat.zero_lt_succ n⟩) ≤
      knijnenburgStageToElem (Topology.WithScott.ofScott z) at ha'
    change knijnenburgStageToElem (.b ⟨0, Nat.zero_lt_succ n⟩) ≤
      knijnenburgStageToElem (Topology.WithScott.ofScott z) at hb'
    cases hz : Topology.WithScott.ofScott z with
    | a _ => simp only [hz, knijnenburgStageToElem] at hb'; exact False.elim hb'
    | b _ => simp only [hz, knijnenburgStageToElem] at ha'; exact False.elim ha'
    | c k =>
      exact ⟨k, Topology.WithScott.ofScott.injective (by simp only [f, hz,
        Topology.WithScott.ofScott_toScott])⟩
  have hcomp_range : IsCompact (range f) := hrange_eq ▸ hcomp
  have hopen_c : ∀ k : ℕ, IsOpen ({f k} : Set (Topology.WithScott (KnijnenburgStage n))) :=
    fun k ↦ by
      refine isOpen_withScott_of_isUpperSet fun u v huv hu ↦ ?_
      rw [mem_singleton_iff] at hu ⊢
      subst hu
      have hle : knijnenburgStageToElem (.c k) ≤
          knijnenburgStageToElem (Topology.WithScott.ofScott v) := huv
      have heq : knijnenburgStageToElem (Topology.WithScott.ofScott v) = KnijnenburgElem.c k :=
        KnijnenburgElem.eq_of_c_le hle
      cases hv : Topology.WithScott.ofScott v with
      | a _ | b _ => simp_all [knijnenburgStageToElem]
      | c r =>
        simp only [hv, knijnenburgStageToElem] at heq
        cases heq
        exact Topology.WithScott.ofScott.injective hv
  obtain ⟨t, ht⟩ := (isCompact_iff_finite_subcover.mp hcomp_range)
    (fun k ↦ ({f k} : Set _)) hopen_c fun z ⟨k, hk⟩ ↦
      mem_iUnion.mpr ⟨k, mem_singleton_iff.mpr hk.symm⟩
  let m : ℕ := t.sup id + 1
  have hm := ht ⟨m, rfl⟩
  obtain ⟨k, hkt, hmk⟩ := mem_iUnion₂.mp hm
  have heq : m = k := by
    have := Topology.WithScott.toScott.injective (mem_singleton_iff.mp hmk)
    cases this; rfl
  have hle : k ≤ t.sup id := Finset.le_sup (f := id) hkt
  omega

/-- Bonding map `knijnenburgStageProj h : WithScott (KnijnenburgStage n) →
WithScott (KnijnenburgStage m)` for `m ≤ n`. -/
def knijnenburgStageProj {m n : ℕ} (h : m ≤ n) :
    Topology.WithScott (KnijnenburgStage n) → Topology.WithScott (KnijnenburgStage m) :=
  fun x ↦ Topology.WithScott.toScott (knijnenburgStageBond h (Topology.WithScott.ofScott x))

/-- Section embedding `knijnenburgStageEmbMap h : WithScott (KnijnenburgStage m) →
WithScott (KnijnenburgStage n)` for `m ≤ n`. -/
def knijnenburgStageEmbMap {m n : ℕ} (h : m ≤ n) :
    Topology.WithScott (KnijnenburgStage m) → Topology.WithScott (KnijnenburgStage n) :=
  fun x ↦ Topology.WithScott.toScott (knijnenburgStageEmb h (Topology.WithScott.ofScott x))

private lemma monotone_knijnenburgStageBond {m n : ℕ} (h : m ≤ n) :
    Monotone (knijnenburgStageBond h) := by
  intro x y hxy
  change knijnenburgStageToElem (knijnenburgStageBond h x) ≤
    knijnenburgStageToElem (knijnenburgStageBond h y)
  change knijnenburgStageToElem x ≤ knijnenburgStageToElem y at hxy
  cases x <;> cases y <;>
    simp_all [knijnenburgStageBond, knijnenburgElemToStage, knijnenburgStageToElem]

private lemma monotone_knijnenburgStageEmb {m n : ℕ} (h : m ≤ n) :
    Monotone (knijnenburgStageEmb h) := by
  intro x y hxy
  change knijnenburgStageToElem (knijnenburgStageEmb h x) ≤
    knijnenburgStageToElem (knijnenburgStageEmb h y)
  change knijnenburgStageToElem x ≤ knijnenburgStageToElem y at hxy
  cases x <;> cases y <;>
    simp_all [knijnenburgStageEmb, knijnenburgStageToElem]

private lemma continuous_withScott_of_alexandrov_monotone {P Q : Type*} [Preorder P] [Preorder Q]
    [AlexandrovDiscrete (Topology.WithScott P)] {f : P → Q} (hf : Monotone f) :
    Continuous fun x : Topology.WithScott P ↦
      Topology.WithScott.toScott (f (Topology.WithScott.ofScott x)) := by
  rw [continuous_def]
  intro U hUo
  have hUup := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (α := Topology.WithScott Q) (D := univ)).mp hUo).1
  exact isOpen_withScott_of_isUpperSet fun _ _ hxy hx ↦ hUup (hf hxy) hx

/-- For all `m ≤ n`, `(knijnenburgStageEmbMap h, knijnenburgStageProj h)` is an ep-pair. -/
theorem isEpPair_knijnenburgStage {m n : ℕ} (h : m ≤ n) :
    IsEpPair (knijnenburgStageEmbMap h) (knijnenburgStageProj h) where
  continuous_emb := continuous_withScott_of_alexandrov_monotone (monotone_knijnenburgStageEmb h)
  continuous_proj := continuous_withScott_of_alexandrov_monotone (monotone_knijnenburgStageBond h)
  proj_comp_emb x := by
    apply Topology.WithScott.ofScott.injective
    cases hx : Topology.WithScott.ofScott x with
    | a k =>
      have hk : min k.1 m = k.1 := min_eq_left (Nat.lt_succ_iff.mp k.2)
      simp only [knijnenburgStageProj, knijnenburgStageEmbMap, knijnenburgStageBond,
        knijnenburgStageEmb, knijnenburgStageToElem, knijnenburgElemToStage, hx,
        Topology.WithScott.ofScott_toScott]
      exact congrArg KnijnenburgStage.a (Fin.ext hk)
    | b k =>
      have hk : min k.1 m = k.1 := min_eq_left (Nat.lt_succ_iff.mp k.2)
      simp only [knijnenburgStageProj, knijnenburgStageEmbMap, knijnenburgStageBond,
        knijnenburgStageEmb, knijnenburgStageToElem, knijnenburgElemToStage, hx,
        Topology.WithScott.ofScott_toScott]
      exact congrArg KnijnenburgStage.b (Fin.ext hk)
    | c k =>
      simp only [knijnenburgStageProj, knijnenburgStageEmbMap, knijnenburgStageBond,
        knijnenburgStageEmb, knijnenburgStageToElem, knijnenburgElemToStage, hx,
        Topology.WithScott.ofScott_toScott]
  specializes_emb_proj y := by
    rw [specializes_iff_forall_open]
    intro U hUo hyU
    have hUup := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
      (α := Topology.WithScott (KnijnenburgStage n)) (D := univ)).mp hUo).1
    refine hUup ?_ hyU
    change knijnenburgStageEmb h (knijnenburgStageBond h (Topology.WithScott.ofScott y)) ≤
      Topology.WithScott.ofScott y
    rw [knijnenburgStage_le_iff]
    cases hy : Topology.WithScott.ofScott y with
    | a k =>
      simp only [knijnenburgStageBond, knijnenburgStageEmb,
        knijnenburgStageToElem, knijnenburgElemToStage, KnijnenburgElem.a_le_a_iff]
      exact WithTop.coe_le_coe.mpr (min_le_left _ _)
    | b k =>
      simp only [knijnenburgStageBond, knijnenburgStageEmb,
        knijnenburgStageToElem, knijnenburgElemToStage, KnijnenburgElem.b_le_b_iff]
      exact WithTop.coe_le_coe.mpr (min_le_left _ _)
    | c k =>
      simp only [knijnenburgStageBond, knijnenburgStageEmb,
        knijnenburgStageToElem, knijnenburgElemToStage, KnijnenburgElem.c_le_c_iff]

/-- Contravariant ep-diagram `ℕᵒᵖ ⥤ TopCat.{0}` of compact sober weakly Hausdorff stages
`Topology.WithScott (KnijnenburgStage n)`. -/
def knijnenburgDiagram : ℕᵒᵖ ⥤ TopCat.{0} :=
  projectiveSystemFunctor (fun n ↦ Topology.WithScott (KnijnenburgStage n))
    (fun _ _ h ↦ knijnenburgStageProj h)
    (fun m x ↦ by
      apply Topology.WithScott.ofScott.injective
      cases hx : Topology.WithScott.ofScott x with
      | a k =>
        have hk : min k.1 m = k.1 := min_eq_left (Nat.lt_succ_iff.mp k.2)
        simp only [knijnenburgStageProj, knijnenburgStageBond, knijnenburgStageToElem,
          knijnenburgElemToStage, hx, Topology.WithScott.ofScott_toScott]
        exact congrArg KnijnenburgStage.a (Fin.ext hk)
      | b k =>
        have hk : min k.1 m = k.1 := min_eq_left (Nat.lt_succ_iff.mp k.2)
        simp only [knijnenburgStageProj, knijnenburgStageBond, knijnenburgStageToElem,
          knijnenburgElemToStage, hx, Topology.WithScott.ofScott_toScott]
        exact congrArg KnijnenburgStage.b (Fin.ext hk)
      | c k =>
        simp only [knijnenburgStageProj, knijnenburgStageBond, knijnenburgStageToElem,
          knijnenburgElemToStage, hx, Topology.WithScott.ofScott_toScott])
    (fun _ _ _ h₁₂ h₂₃ x ↦ by
      apply Topology.WithScott.ofScott.injective
      cases hx : Topology.WithScott.ofScott x with
      | a k =>
        simp only [knijnenburgStageProj, knijnenburgStageBond, knijnenburgStageToElem,
          knijnenburgElemToStage, hx, Topology.WithScott.ofScott_toScott]
        exact congrArg KnijnenburgStage.a
          (Fin.ext (by dsimp; rw [min_assoc, min_eq_right h₁₂]))
      | b k =>
        simp only [knijnenburgStageProj, knijnenburgStageBond, knijnenburgStageToElem,
          knijnenburgElemToStage, hx, Topology.WithScott.ofScott_toScott]
        exact congrArg KnijnenburgStage.b
          (Fin.ext (by dsimp; rw [min_assoc, min_eq_right h₁₂]))
      | c k =>
        simp only [knijnenburgStageProj, knijnenburgStageBond, knijnenburgStageToElem,
          knijnenburgElemToStage, hx, Topology.WithScott.ofScott_toScott])
    (fun _ _ h ↦ (isEpPair_knijnenburgStage h).continuous_proj)

/-- Identity law for `knijnenburgStageEmbMap`. -/
theorem knijnenburgStageEmbMap_id (m : ℕ) (x : Topology.WithScott (KnijnenburgStage m)) :
    knijnenburgStageEmbMap (le_refl m) x = x := by
  apply Topology.WithScott.ofScott.injective
  cases hx : Topology.WithScott.ofScott x <;>
    simp only [knijnenburgStageEmbMap, Topology.WithScott.ofScott_toScott,
      knijnenburgStageEmb, hx]

/-- Composition law for `knijnenburgStageEmbMap`. -/
theorem knijnenburgStageEmbMap_comp {m n r : ℕ} (hmn : m ≤ n) (hnr : n ≤ r)
    (x : Topology.WithScott (KnijnenburgStage m)) :
    knijnenburgStageEmbMap (hmn.trans hnr) x =
      knijnenburgStageEmbMap hnr (knijnenburgStageEmbMap hmn x) := by
  apply Topology.WithScott.ofScott.injective
  cases hx : Topology.WithScott.ofScott x <;>
    simp only [knijnenburgStageEmbMap, Topology.WithScott.ofScott_toScott,
      knijnenburgStageEmb, hx]

/-- `knijnenburgDiagram` is an ep-system (`IsEpSystem`). -/
theorem isEpSystem_knijnenburgDiagram : IsEpSystem knijnenburgDiagram :=
  ⟨fun _ _ h ↦ knijnenburgStageEmbMap h, knijnenburgStageEmbMap_id,
    fun _ _ _ hij hjk x ↦ knijnenburgStageEmbMap_comp hij hjk x,
    fun _ _ h ↦ isEpPair_knijnenburgStage h⟩

private def knijnenburgElemLeStageA (n : ℕ) (z : KnijnenburgElem) (k : Fin (n + 1)) : Prop :=
  match z with
  | .a ⊤ => n ≤ k.1
  | .a (m : ℕ) => min m n ≤ k.1
  | .b _ | .c _ => False

private lemma le_of_knijnenburgElemToStage_le_a {n : ℕ} {z : KnijnenburgElem} {k : Fin (n + 1)}
    (h : knijnenburgStageToElem (knijnenburgElemToStage n z) ≤
      knijnenburgStageToElem (KnijnenburgStage.a k)) :
    knijnenburgElemLeStageA n z k := by
  cases z with
  | a m =>
    cases m with
    | top =>
      simp only [knijnenburgElemToStage, knijnenburgStageToElem,
        KnijnenburgElem.a_le_a_iff] at h
      exact WithTop.coe_le_coe.mp h
    | coe m =>
      simp only [knijnenburgElemToStage, knijnenburgStageToElem,
        KnijnenburgElem.a_le_a_iff] at h
      exact WithTop.coe_le_coe.mp h
  | b _ =>
    simp only [knijnenburgElemToStage, knijnenburgStageToElem] at h
    cases ‹WithTop ℕ› <;> exact False.elim h
  | c _ =>
    simp only [knijnenburgElemToStage, knijnenburgStageToElem] at h
    exact False.elim h

private def knijnenburgElemLeStageB (n : ℕ) (z : KnijnenburgElem) (k : Fin (n + 1)) : Prop :=
  match z with
  | .b ⊤ => n ≤ k.1
  | .b (m : ℕ) => min m n ≤ k.1
  | .a _ | .c _ => False

private lemma le_of_knijnenburgElemToStage_le_b {n : ℕ} {z : KnijnenburgElem} {k : Fin (n + 1)}
    (h : knijnenburgStageToElem (knijnenburgElemToStage n z) ≤
      knijnenburgStageToElem (KnijnenburgStage.b k)) :
    knijnenburgElemLeStageB n z k := by
  cases z with
  | b m =>
    cases m with
    | top =>
      simp only [knijnenburgElemToStage, knijnenburgStageToElem,
        KnijnenburgElem.b_le_b_iff] at h
      exact WithTop.coe_le_coe.mp h
    | coe m =>
      simp only [knijnenburgElemToStage, knijnenburgStageToElem,
        KnijnenburgElem.b_le_b_iff] at h
      exact WithTop.coe_le_coe.mp h
  | a _ =>
    simp only [knijnenburgElemToStage, knijnenburgStageToElem] at h
    cases ‹WithTop ℕ› <;> exact False.elim h
  | c _ =>
    simp only [knijnenburgElemToStage, knijnenburgStageToElem] at h
    exact False.elim h

lemma monotone_knijnenburgElemToStage (n : ℕ) : Monotone (knijnenburgElemToStage n) := by
  intro x y hxy
  rw [knijnenburgStage_le_iff]
  cases x with
  | a mx =>
    cases y with
    | b _ => exact False.elim hxy
    | a my =>
      rw [KnijnenburgElem.a_le_a_iff] at hxy
      cases mx <;> cases my <;> simp only [knijnenburgElemToStage, knijnenburgStageToElem,
        KnijnenburgElem.a_le_a_iff]
      · exact le_rfl
      · exact (not_top_lt (lt_of_le_of_lt hxy (WithTop.coe_lt_top _))).elim
      · exact WithTop.coe_le_coe.mpr (min_le_right _ _)
      · exact WithTop.coe_le_coe.mpr
          (Nat.le_min.mpr ⟨(min_le_left _ _).trans (WithTop.coe_le_coe.mp hxy), min_le_right _ _⟩)
    | c ky =>
      rw [KnijnenburgElem.a_le_c_iff] at hxy
      cases mx <;> simp only [knijnenburgElemToStage, knijnenburgStageToElem,
        KnijnenburgElem.a_le_c_iff]
      · exact (not_top_lt (lt_of_le_of_lt hxy (WithTop.coe_lt_top _))).elim
      · exact WithTop.coe_le_coe.mpr ((min_le_left _ _).trans (WithTop.coe_le_coe.mp hxy))
  | b mx =>
    cases y with
    | a _ => exact False.elim hxy
    | b my =>
      rw [KnijnenburgElem.b_le_b_iff] at hxy
      cases mx <;> cases my <;> simp only [knijnenburgElemToStage, knijnenburgStageToElem,
        KnijnenburgElem.b_le_b_iff]
      · exact le_rfl
      · exact (not_top_lt (lt_of_le_of_lt hxy (WithTop.coe_lt_top _))).elim
      · exact WithTop.coe_le_coe.mpr (min_le_right _ _)
      · exact WithTop.coe_le_coe.mpr
          (Nat.le_min.mpr ⟨(min_le_left _ _).trans (WithTop.coe_le_coe.mp hxy), min_le_right _ _⟩)
    | c ky =>
      rw [KnijnenburgElem.b_le_c_iff] at hxy
      cases mx <;> simp only [knijnenburgElemToStage, knijnenburgStageToElem,
        KnijnenburgElem.b_le_c_iff]
      · exact (not_top_lt (lt_of_le_of_lt hxy (WithTop.coe_lt_top _))).elim
      · exact WithTop.coe_le_coe.mpr ((min_le_left _ _).trans (WithTop.coe_le_coe.mp hxy))
  | c kx =>
    cases y with
    | a _ | b _ => exact False.elim hxy
    | c ky =>
      rw [KnijnenburgElem.c_le_c_iff] at hxy
      subst hxy
      exact le_rfl

/-- Stage-$n$ projection map
`Topology.WithScott KnijnenburgElem → Topology.WithScott (KnijnenburgStage n)`. -/
def knijnenburgConeProj (n : ℕ) (x : Topology.WithScott KnijnenburgElem) :
    Topology.WithScott (KnijnenburgStage n) :=
  Topology.WithScott.toScott (knijnenburgElemToStage n (Topology.WithScott.ofScott x))

/-- Cone over `knijnenburgDiagram` with vertex `TopCat.of (Topology.WithScott KnijnenburgElem)`. -/
def knijnenburgCone : Cone knijnenburgDiagram where
  pt := TopCat.of (Topology.WithScott KnijnenburgElem)
  π :=
    { app := fun n ↦ TopCat.ofHom
        ⟨knijnenburgConeProj n.unop,
          by
            rw [continuous_def]
            intro U hUo
            rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
              (α := Topology.WithScott KnijnenburgElem) (D := univ),
              dirSupInaccOn_univ]
            have hUprops := ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
              (α := Topology.WithScott (KnijnenburgStage n.unop)) (D := univ)).mp hUo)
            rw [dirSupInaccOn_univ] at hUprops
            let f : KnijnenburgElem → KnijnenburgStage n.unop := knijnenburgElemToStage n.unop
            have hf_mono : Monotone f := monotone_knijnenburgElemToStage n.unop
            refine ⟨fun x y hxy hx ↦ hUprops.1 (hf_mono hxy) hx,
              fun D hDne hDdir u hDlub hu ↦ ?_⟩
            let D₀ : Set KnijnenburgElem := Topology.WithScott.ofScott '' D
            have hD₀ne : D₀.Nonempty := hDne.image Topology.WithScott.ofScott
            have hD₀dir : DirectedOn (· ≤ ·) D₀ :=
              directedOn_image.mpr (hDdir.mono fun _ _ h ↦ h)
            let supD₀ : KnijnenburgElem := Order.directedSup D₀ hD₀ne hD₀dir
            have hsupD₀_lub : IsLUB D₀ supD₀ := Order.isLUB_directedSup hD₀ne hD₀dir
            have hfdlub : IsLUB (f '' D₀) (f supD₀) := by
              obtain ⟨v, hvD₀, hvlub⟩ :=
                exists_mem_isLUB_of_directed_knijnenburgStage n.unop
                  (hD₀ne.image f) (directedOn_image.mpr (hD₀dir.mono fun _ _ h ↦ hf_mono h))
              have hveq : f supD₀ = v := by
                obtain ⟨d₀, hd₀D₀, hfd₀⟩ := hvD₀
                refine le_antisymm ?_ (hfd₀ ▸ hf_mono (hsupD₀_lub.1 hd₀D₀))
                change knijnenburgStageToElem (f supD₀) ≤ knijnenburgStageToElem v
                by_contra hnot
                have hupper : ∀ z ∈ D₀, knijnenburgStageToElem (f z) ≤ knijnenburgStageToElem v :=
                  fun z hz ↦ hvlub.1 (mem_image_of_mem f hz)
                cases hv : v with
                | c r =>
                  have hcr : KnijnenburgElem.c r ∈ D₀ := by
                    dsimp only [f] at hfd₀
                    rw [hv] at hfd₀
                    cases d₀ with
                    | a m =>
                      cases m <;> (simp only [knijnenburgElemToStage] at hfd₀; cases hfd₀)
                    | b m =>
                      cases m <;> (simp only [knijnenburgElemToStage] at hfd₀; cases hfd₀)
                    | c k =>
                      simp only [knijnenburgElemToStage, KnijnenburgStage.c.injEq] at hfd₀
                      subst hfd₀
                      exact hd₀D₀
                  have hclub : IsLUB D₀ (KnijnenburgElem.c r) :=
                    ⟨fun z hz ↦ by
                      obtain ⟨w, _, hcw, hzw⟩ := hD₀dir (KnijnenburgElem.c r) hcr z hz
                      rwa [KnijnenburgElem.eq_of_c_le hcw] at hzw, fun b hb ↦ hb hcr⟩
                  rw [hsupD₀_lub.unique hclub] at hnot
                  exact hnot (by
                    simp only [f, knijnenburgElemToStage, hv,
                      knijnenburgStageToElem, KnijnenburgElem.c_le_c_iff])
                | a k =>
                  by_cases hk_lt : k.1 < n.unop
                  · have hub : ∀ z ∈ D₀, z ≤ KnijnenburgElem.a (k.1 : WithTop ℕ) := by
                      intro z hz
                      have h1 := hupper z hz
                      rw [hv] at h1
                      have h1' := le_of_knijnenburgElemToStage_le_a h1
                      cases z with
                      | a m =>
                        cases m with
                        | top => dsimp only [knijnenburgElemLeStageA] at h1'; omega
                        | coe r =>
                          dsimp only [knijnenburgElemLeStageA] at h1'
                          exact KnijnenburgElem.a_le_a_iff.mpr
                            (WithTop.coe_le_coe.mpr
                              ((min_le_iff.mp h1').resolve_right (Nat.not_le_of_lt hk_lt)))
                      | b _ => exact False.elim h1'
                      | c _ => exact False.elim h1'
                    have hle := hf_mono (hsupD₀_lub.2 hub)
                    have hkeq : f (KnijnenburgElem.a (k.1 : WithTop ℕ)) = KnijnenburgStage.a k :=
                      congrArg KnijnenburgStage.a (Fin.ext (min_eq_left (Nat.lt_succ_iff.mp k.2)))
                    rw [hkeq] at hle
                    rw [hv] at hnot
                    exact hnot hle
                  · have hk_eq : k.1 = n.unop := by have := k.2; omega
                    have hsup_le : supD₀ ≤ KnijnenburgElem.a ⊤ :=
                      hsupD₀_lub.2 fun w hw ↦ by
                        have hw1 := hupper w hw
                        rw [hv] at hw1
                        have hw1' := le_of_knijnenburgElemToStage_le_a hw1
                        cases w with
                        | a wm =>
                          cases wm with
                          | top => exact le_rfl
                          | coe _ => exact KnijnenburgElem.a_le_a_iff.mpr le_top
                        | b _ => exact False.elim hw1'
                        | c _ => exact False.elim hw1'
                    have hmono := hf_mono hsup_le
                    have hkeq_fin : k = ⟨n.unop, Nat.lt_succ_self n.unop⟩ := Fin.ext hk_eq
                    rw [hv, hkeq_fin] at hnot
                    exact hnot hmono
                | b k =>
                  by_cases hk_lt : k.1 < n.unop
                  · have hub : ∀ z ∈ D₀, z ≤ KnijnenburgElem.b (k.1 : WithTop ℕ) := by
                      intro z hz
                      have h1 := hupper z hz
                      rw [hv] at h1
                      have h1' := le_of_knijnenburgElemToStage_le_b h1
                      cases z with
                      | b m =>
                        cases m with
                        | top => dsimp only [knijnenburgElemLeStageB] at h1'; omega
                        | coe r =>
                          dsimp only [knijnenburgElemLeStageB] at h1'
                          exact KnijnenburgElem.b_le_b_iff.mpr
                            (WithTop.coe_le_coe.mpr
                              ((min_le_iff.mp h1').resolve_right (Nat.not_le_of_lt hk_lt)))
                      | a _ => exact False.elim h1'
                      | c _ => exact False.elim h1'
                    have hle := hf_mono (hsupD₀_lub.2 hub)
                    have hkeq : f (KnijnenburgElem.b (k.1 : WithTop ℕ)) = KnijnenburgStage.b k :=
                      congrArg KnijnenburgStage.b (Fin.ext (min_eq_left (Nat.lt_succ_iff.mp k.2)))
                    rw [hkeq] at hle
                    rw [hv] at hnot
                    exact hnot hle
                  · have hk_eq : k.1 = n.unop := by have := k.2; omega
                    have hsup_le : supD₀ ≤ KnijnenburgElem.b ⊤ :=
                      hsupD₀_lub.2 fun w hw ↦ by
                        have hw1 := hupper w hw
                        rw [hv] at hw1
                        have hw1' := le_of_knijnenburgElemToStage_le_b hw1
                        dsimp only [knijnenburgElemLeStageB] at hw1'
                        cases w with
                        | b wm =>
                          cases wm with
                          | top => exact le_rfl
                          | coe _ => exact KnijnenburgElem.b_le_b_iff.mpr le_top
                        | a _ => exact False.elim hw1'
                        | c _ => exact False.elim hw1'
                    have hmono := hf_mono hsup_le
                    have hkeq_fin : k = ⟨n.unop, Nat.lt_succ_self n.unop⟩ := Fin.ext hk_eq
                    rw [hv, hkeq_fin] at hnot
                    exact hnot hmono
              rw [hveq]
              exact hvlub
            have himg_eq :
                (fun x ↦ Topology.WithScott.toScott (f (Topology.WithScott.ofScott x))) '' D =
                  Topology.WithScott.toScott '' (f '' D₀) := by
              refine Subset.antisymm ?_ ?_
              · rintro _ ⟨x, hxD, rfl⟩
                exact ⟨f (Topology.WithScott.ofScott x), ⟨Topology.WithScott.ofScott x,
                  ⟨x, hxD, rfl⟩, rfl⟩, rfl⟩
              · rintro _ ⟨_, ⟨_, ⟨x, hxD, rfl⟩, rfl⟩, rfl⟩
                exact ⟨x, hxD, rfl⟩
            have hsup_eq : u = Topology.WithScott.toScott supD₀ := by
              refine hDlub.unique ⟨?_, ?_⟩
              · intro d hd
                exact hsupD₀_lub.1 ⟨d, hd, rfl⟩
              · intro w hw
                exact hsupD₀_lub.2 fun _ ⟨d, hd, hdw⟩ ↦ hdw ▸ hw hd
            have hfdlub' : IsLUB (Topology.WithScott.toScott '' (f '' D₀))
                (Topology.WithScott.toScott (f supD₀)) := by
              refine ⟨?_, ?_⟩
              · rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
                exact hfdlub.1 ⟨d, hd, rfl⟩
              · intro b hb
                exact hfdlub.2 fun _ ⟨d, hd, hfd⟩ ↦
                  hb ⟨Topology.WithScott.toScott _, ⟨d, hd, hfd⟩, rfl⟩
            rw [hsup_eq] at hu
            have hdir_img : DirSupInacc U := hUprops.2
            obtain ⟨_, ⟨d, hdD, rfl⟩, hfdU⟩ :=
              hdir_img
                (d := (fun x ↦ Topology.WithScott.toScott
                  (f (Topology.WithScott.ofScott x))) '' D)
                (by rw [himg_eq]; exact (hD₀ne.image f).image _)
                (by rw [himg_eq]; exact directedOn_image.mpr (directedOn_image.mpr
                  (hD₀dir.mono fun _ _ h ↦ hf_mono h)))
                (by rw [himg_eq]; exact hfdlub') hu
            exact ⟨d, hdD, hfdU⟩⟩
      naturality := fun X Y φ ↦ by
        simp only [Functor.const_obj_map]
        refine ConcreteCategory.ext ?_
        ext x
        rcases Topology.WithScott.toScott.surjective x with ⟨x₀, hx⟩
        rw [← hx]
        apply Topology.WithScott.toScott.injective
        change knijnenburgElemToStage Y.unop x₀ =
          knijnenburgStageBond (leOfHom φ.unop) (knijnenburgElemToStage X.unop x₀)
        cases x₀ with
        | a m =>
          cases m with
          | top =>
            simp only [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage]
            refine congrArg KnijnenburgStage.a (Fin.ext ?_)
            exact (min_eq_right (leOfHom φ.unop)).symm
          | coe k =>
            simp only [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage]
            refine congrArg KnijnenburgStage.a (Fin.ext ?_)
            dsimp
            rw [min_assoc, min_eq_right (leOfHom φ.unop)]
        | b m =>
          cases m with
          | top =>
            simp only [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage]
            refine congrArg KnijnenburgStage.b (Fin.ext ?_)
            exact (min_eq_right (leOfHom φ.unop)).symm
          | coe k =>
            simp only [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage]
            refine congrArg KnijnenburgStage.b (Fin.ext ?_)
            dsimp
            rw [min_assoc, min_eq_right (leOfHom φ.unop)]
        | c k =>
          simp only [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage] }

/-- Stage coordinate of a point `z` in a cone over `knijnenburgDiagram`. -/
def coneStage {s : Cone knijnenburgDiagram} (z : s.pt) (m : ℕ) : KnijnenburgStage m :=
  Topology.WithScott.ofScott (s.π.app (op m) z)

/-- Bonding compatibility of stage coordinates in a cone over `knijnenburgDiagram`. -/
lemma coneStage_bond {s : Cone knijnenburgDiagram} (z : s.pt) {m r : ℕ} (hmr : m ≤ r) :
    knijnenburgStageBond hmr (coneStage z r) = coneStage z m :=
  congrArg Topology.WithScott.ofScott (ConcreteCategory.congr_hom (s.w (homOfLE hmr).op) z)

/-- Universal lift function from any cone over `knijnenburgDiagram` into
`Topology.WithScott KnijnenburgElem`. -/
noncomputable def knijnenburgConeLiftFun (s : Cone knijnenburgDiagram) (z : s.pt) :
    Topology.WithScott KnijnenburgElem := by
  classical
  exact Topology.WithScott.toScott <|
    match coneStage z 0 with
    | .c k => .c k
    | .a _ =>
      if h : ∃ m : ℕ, ∃ k : Fin (m + 1), coneStage z m = .a k ∧ k.1 < m then
        .a ((h.choose_spec.choose).1 : WithTop ℕ)
      else .a ⊤
    | .b _ =>
      if h : ∃ m : ℕ, ∃ k : Fin (m + 1), coneStage z m = .b k ∧ k.1 < m then
        .b ((h.choose_spec.choose).1 : WithTop ℕ)
      else .b ⊤

/-- Factorization property for `knijnenburgConeLiftFun`. -/
theorem knijnenburgConeLiftFun_comp (s : Cone knijnenburgDiagram) (n : ℕ) (z : s.pt) :
    knijnenburgConeProj n (knijnenburgConeLiftFun s z) = s.π.app (op n) z := by
  classical
  apply Topology.WithScott.toScott.injective
  change knijnenburgElemToStage n (Topology.WithScott.ofScott (knijnenburgConeLiftFun s z)) =
    coneStage z n
  cases h0 : coneStage z 0 with
  | c k =>
    have hn : coneStage z n = .c k := by
      have hb := coneStage_bond z (Nat.zero_le n)
      rw [h0] at hb
      cases hn' : coneStage z n <;>
        simp_all [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage]
    simp [knijnenburgConeLiftFun, knijnenburgElemToStage, h0, hn]
  | a r =>
    have hn_ex : ∃ kn : Fin (n + 1), coneStage z n = .a kn := by
      have hb := coneStage_bond z (Nat.zero_le n)
      rw [h0] at hb
      cases hn' : coneStage z n <;>
        simp_all [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage]
    obtain ⟨kn, hkn⟩ := hn_ex
    by_cases hlt : ∃ m : ℕ, ∃ km : Fin (m + 1), coneStage z m = .a km ∧ km.1 < m
    · let m₀ := hlt.choose
      let km₀ := hlt.choose_spec.choose
      have hkm₀ : coneStage z m₀ = .a km₀ := hlt.choose_spec.choose_spec.1
      have hkm₀_lt : km₀.1 < m₀ := hlt.choose_spec.choose_spec.2
      let M := max n m₀
      obtain ⟨kM, hkM⟩ : ∃ kM : Fin (M + 1), coneStage z M = .a kM := by
        have hb := coneStage_bond z (Nat.zero_le M)
        rw [h0] at hb
        cases hM' : coneStage z M <;>
          simp_all [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage]
      have hm₀M := coneStage_bond z (le_max_right n m₀)
      rw [hkm₀, hkM] at hm₀M
      simp only [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage] at hm₀M
      have hkM_eq : kM.1 = km₀.1 := by
        have hval : (⟨min kM.1 m₀, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m₀ + 1)).1 =
            km₀.1 := congrArg Fin.val (KnijnenburgStage.a.inj hm₀M)
        dsimp at hval
        omega
      have hnM := coneStage_bond z (le_max_left n m₀)
      rw [hkn, hkM] at hnM
      simp only [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage] at hnM
      have hmin_eq : min km₀.1 n = kn.1 := by
        have hval : (⟨min kM.1 n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)).1 =
            kn.1 := congrArg Fin.val (KnijnenburgStage.a.inj hnM)
        dsimp at hval
        rw [hkM_eq] at hval
        exact hval
      simp only [knijnenburgConeLiftFun, h0, Topology.WithScott.ofScott_toScott, hkn]
      split_ifs
      simp only [knijnenburgElemToStage]
      exact congrArg KnijnenburgStage.a (Fin.ext (by dsimp; exact hmin_eq))
    · have hkn_eq : kn.1 = n := by
        have hnotlt : ¬ kn.1 < n := fun hlt' ↦ hlt ⟨n, kn, hkn, hlt'⟩
        have hle_n : kn.1 ≤ n := Nat.lt_succ_iff.mp kn.2
        omega
      simp only [knijnenburgConeLiftFun, h0, dite_eq_right fun h ↦ absurd h hlt,
        Topology.WithScott.ofScott_toScott, knijnenburgElemToStage, hkn]
      exact congrArg KnijnenburgStage.a
        (Fin.ext (show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 = kn.1 from hkn_eq.symm))
  | b r =>
    have hn_ex : ∃ kn : Fin (n + 1), coneStage z n = .b kn := by
      have hb := coneStage_bond z (Nat.zero_le n)
      rw [h0] at hb
      cases hn' : coneStage z n <;>
        simp_all [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage]
    obtain ⟨kn, hkn⟩ := hn_ex
    by_cases hlt : ∃ m : ℕ, ∃ km : Fin (m + 1), coneStage z m = .b km ∧ km.1 < m
    · let m₀ := hlt.choose
      let km₀ := hlt.choose_spec.choose
      have hkm₀ : coneStage z m₀ = .b km₀ := hlt.choose_spec.choose_spec.1
      have hkm₀_lt : km₀.1 < m₀ := hlt.choose_spec.choose_spec.2
      let M := max n m₀
      obtain ⟨kM, hkM⟩ : ∃ kM : Fin (M + 1), coneStage z M = .b kM := by
        have hb := coneStage_bond z (Nat.zero_le M)
        rw [h0] at hb
        cases hM' : coneStage z M <;>
          simp_all [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage]
      have hm₀M := coneStage_bond z (le_max_right n m₀)
      rw [hkm₀, hkM] at hm₀M
      simp only [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage] at hm₀M
      have hkM_eq : kM.1 = km₀.1 := by
        have hval : (⟨min kM.1 m₀, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (m₀ + 1)).1 =
            km₀.1 := congrArg Fin.val (KnijnenburgStage.b.inj hm₀M)
        dsimp at hval
        omega
      have hnM := coneStage_bond z (le_max_left n m₀)
      rw [hkn, hkM] at hnM
      simp only [knijnenburgStageBond, knijnenburgStageToElem, knijnenburgElemToStage] at hnM
      have hmin_eq : min km₀.1 n = kn.1 := by
        have hval : (⟨min kM.1 n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)).1 =
            kn.1 := congrArg Fin.val (KnijnenburgStage.b.inj hnM)
        dsimp at hval
        rw [hkM_eq] at hval
        exact hval
      simp only [knijnenburgConeLiftFun, h0, Topology.WithScott.ofScott_toScott, hkn]
      split_ifs
      simp only [knijnenburgElemToStage]
      exact congrArg KnijnenburgStage.b (Fin.ext (by dsimp; exact hmin_eq))
    · have hkn_eq : kn.1 = n := by
        have hnotlt : ¬ kn.1 < n := fun hlt' ↦ hlt ⟨n, kn, hkn, hlt'⟩
        have hle_n : kn.1 ≤ n := Nat.lt_succ_iff.mp kn.2
        omega
      simp only [knijnenburgConeLiftFun, h0, dite_eq_right fun h ↦ absurd h hlt,
        Topology.WithScott.ofScott_toScott, knijnenburgElemToStage, hkn]
      exact congrArg KnijnenburgStage.b
        (Fin.ext (show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).1 = kn.1 from hkn_eq.symm))

/-- Two elements of `WithTop ℕ` with identical minima against all natural numbers are equal. -/
lemma eq_of_min_withTop_eq {mu mv : WithTop ℕ}
    (h : ∀ n : ℕ, min mu (n : WithTop ℕ) = min mv (n : WithTop ℕ)) : mu = mv := by
  cases mu with
  | top =>
    cases mv with
    | top => rfl
    | coe kv =>
      have h1 : min (⊤ : WithTop ℕ) ((kv + 1 : ℕ) : WithTop ℕ) =
          min (kv : WithTop ℕ) ((kv + 1 : ℕ) : WithTop ℕ) := h (kv + 1)
      have hle : (kv : WithTop ℕ) ≤ ((kv + 1 : ℕ) : WithTop ℕ) :=
        WithTop.coe_le_coe.mpr (Nat.le_succ kv)
      rw [min_top_left, min_eq_left hle] at h1
      have h1' : kv + 1 = kv := WithTop.coe_eq_coe.mp h1
      omega
  | coe ku =>
    cases mv with
    | top =>
      have h1 : min (ku : WithTop ℕ) ((ku + 1 : ℕ) : WithTop ℕ) =
          min (⊤ : WithTop ℕ) ((ku + 1 : ℕ) : WithTop ℕ) := h (ku + 1)
      have hle : (ku : WithTop ℕ) ≤ ((ku + 1 : ℕ) : WithTop ℕ) :=
        WithTop.coe_le_coe.mpr (Nat.le_succ ku)
      rw [min_top_left, min_eq_left hle] at h1
      have h1' : ku = ku + 1 := WithTop.coe_eq_coe.mp h1
      omega
    | coe kv =>
      have h1 : min ku (max ku kv) = min kv (max ku kv) :=
        WithTop.coe_eq_coe.mp (h (max ku kv))
      rw [min_eq_left (le_max_left ku kv), min_eq_left (le_max_right ku kv)] at h1
      exact congrArg WithTop.some h1

/-- Stage-$n$ projection map from a cone vertex `s.pt` into
`Topology.WithScott (KnijnenburgStage n)`. -/
def coneStageMap {s : Cone knijnenburgDiagram} (n : ℕ) (z : s.pt) :
    Topology.WithScott (KnijnenburgStage n) :=
  s.π.app (op n) z

lemma continuous_coneStageMap (s : Cone knijnenburgDiagram) (n : ℕ) :
    Continuous (coneStageMap (s := s) n) :=
  (s.π.app (op n)).hom.continuous

lemma isOpen_withScott_Ici {n : ℕ} (s₀ : KnijnenburgStage n) :
    IsOpen (Topology.WithScott.toScott '' Set.Ici s₀) :=
  isOpen_withScott_of_isUpperSet fun (u v : Topology.WithScott (KnijnenburgStage n)) huv
      ⟨y, hy, hyu⟩ ↦ by
    refine ⟨Topology.WithScott.ofScott v, ?_, Topology.WithScott.toScott_ofScott v⟩
    have hy' : s₀ ≤ y := hy
    have huv' : Topology.WithScott.ofScott u ≤ Topology.WithScott.ofScott v := huv
    have hyeq : y = Topology.WithScott.ofScott u := by
      rw [← hyu, Topology.WithScott.ofScott_toScott]
    rw [hyeq] at hy'
    exact hy'.trans huv'

lemma not_wayBelow_a_top (y : KnijnenburgElem) :
    ¬ Order.WayBelow (KnijnenburgElem.a ⊤) y := by
  intro hwb
  have hle := hwb.le_of_preorder
  cases y with
  | b _ => exact False.elim hle
  | c k =>
    rw [KnijnenburgElem.a_le_c_iff] at hle
    exact not_top_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top k))
  | a m =>
    cases m with
    | coe k =>
      rw [KnijnenburgElem.a_le_a_iff] at hle
      exact not_top_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top k))
    | top =>
      let D : Set KnijnenburgElem := Set.range fun n : ℕ ↦ KnijnenburgElem.a (n : WithTop ℕ)
      have hDne : D.Nonempty := ⟨.a (0 : ℕ), 0, rfl⟩
      have hDdir : DirectedOn (· ≤ ·) D := by
        rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
        exact ⟨.a ((max m n : ℕ) : WithTop ℕ), ⟨max m n, rfl⟩,
          KnijnenburgElem.a_le_a_iff.mpr (WithTop.coe_le_coe.mpr (le_max_left m n)),
          KnijnenburgElem.a_le_a_iff.mpr (WithTop.coe_le_coe.mpr (le_max_right m n))⟩
      have hDlub : IsLUB D (.a ⊤) := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨n, rfl⟩
          exact KnijnenburgElem.a_le_a_iff.mpr le_top
        · intro u hu
          cases u with
          | b _ => exact False.elim (hu ⟨0, rfl⟩)
          | c k =>
            have hk := hu ⟨k + 1, rfl⟩
            rw [KnijnenburgElem.a_le_c_iff] at hk
            have hk' : k + 1 ≤ k := WithTop.coe_le_coe.mp hk
            omega
          | a mu =>
            cases mu with
            | top => exact le_rfl
            | coe k =>
              have hk := hu ⟨k + 1, rfl⟩
              rw [KnijnenburgElem.a_le_a_iff] at hk
              have hk' : k + 1 ≤ k := WithTop.coe_le_coe.mp hk
              omega
      obtain ⟨d, ⟨n, rfl⟩, htop_le⟩ := hwb (D := D) (.a ⊤) hDne hDdir hDlub le_rfl
      rw [KnijnenburgElem.a_le_a_iff] at htop_le
      exact not_top_lt (lt_of_le_of_lt htop_le (WithTop.coe_lt_top n))

lemma not_wayBelow_b_top (y : KnijnenburgElem) :
    ¬ Order.WayBelow (KnijnenburgElem.b ⊤) y := by
  intro hwb
  have hle := hwb.le_of_preorder
  cases y with
  | a _ => exact False.elim hle
  | c k =>
    rw [KnijnenburgElem.b_le_c_iff] at hle
    exact not_top_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top k))
  | b m =>
    cases m with
    | coe k =>
      rw [KnijnenburgElem.b_le_b_iff] at hle
      exact not_top_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top k))
    | top =>
      let D : Set KnijnenburgElem := Set.range fun n : ℕ ↦ KnijnenburgElem.b (n : WithTop ℕ)
      have hDne : D.Nonempty := ⟨.b (0 : ℕ), 0, rfl⟩
      have hDdir : DirectedOn (· ≤ ·) D := by
        rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
        exact ⟨.b ((max m n : ℕ) : WithTop ℕ), ⟨max m n, rfl⟩,
          KnijnenburgElem.b_le_b_iff.mpr (WithTop.coe_le_coe.mpr (le_max_left m n)),
          KnijnenburgElem.b_le_b_iff.mpr (WithTop.coe_le_coe.mpr (le_max_right m n))⟩
      have hDlub : IsLUB D (.b ⊤) := by
        refine ⟨?_, ?_⟩
        · rintro _ ⟨n, rfl⟩
          exact KnijnenburgElem.b_le_b_iff.mpr le_top
        · intro u hu
          cases u with
          | a _ => exact False.elim (hu ⟨0, rfl⟩)
          | c k =>
            have hk := hu ⟨k + 1, rfl⟩
            rw [KnijnenburgElem.b_le_c_iff] at hk
            have hk' : k + 1 ≤ k := WithTop.coe_le_coe.mp hk
            omega
          | b mu =>
            cases mu with
            | top => exact le_rfl
            | coe k =>
              have hk := hu ⟨k + 1, rfl⟩
              rw [KnijnenburgElem.b_le_b_iff] at hk
              have hk' : k + 1 ≤ k := WithTop.coe_le_coe.mp hk
              omega
      obtain ⟨d, ⟨n, rfl⟩, htop_le⟩ := hwb (D := D) (.b ⊤) hDne hDdir hDlub le_rfl
      rw [KnijnenburgElem.b_le_b_iff] at htop_le
      exact not_top_lt (lt_of_le_of_lt htop_le (WithTop.coe_lt_top n))

/-- Two elements of `KnijnenburgElem` with identical stage projections at all `n : ℕ` are equal. -/
lemma knijnenburgElem_eq_of_toStage_eq {u v : KnijnenburgElem}
    (h : ∀ n : ℕ, knijnenburgElemToStage n u = knijnenburgElemToStage n v) : u = v := by
  cases u <;> cases v
  · rename_i mu mv
    have hall : ∀ n : ℕ, min mu (n : WithTop ℕ) = min mv (n : WithTop ℕ) := fun n ↦ by
      have hn := congrArg knijnenburgStageToElem (h n)
      cases mu <;> cases mv <;>
        simp only [knijnenburgElemToStage, knijnenburgStageToElem,
          KnijnenburgElem.a.injEq] at hn ⊢
      · exact hn
      · exact hn
      · exact hn
    exact congrArg KnijnenburgElem.a (eq_of_min_withTop_eq hall)
  · have hn := h 0
    cases ‹WithTop ℕ› <;> cases ‹WithTop ℕ› <;> simp [knijnenburgElemToStage] at hn
  · have hn := h 0
    cases ‹WithTop ℕ› <;> simp [knijnenburgElemToStage] at hn
  · have hn := h 0
    cases ‹WithTop ℕ› <;> cases ‹WithTop ℕ› <;> simp [knijnenburgElemToStage] at hn
  · rename_i mu mv
    have hall : ∀ n : ℕ, min mu (n : WithTop ℕ) = min mv (n : WithTop ℕ) := fun n ↦ by
      have hn := congrArg knijnenburgStageToElem (h n)
      cases mu <;> cases mv <;>
        simp only [knijnenburgElemToStage, knijnenburgStageToElem,
          KnijnenburgElem.b.injEq] at hn ⊢
      · exact hn
      · exact hn
      · exact hn
    exact congrArg KnijnenburgElem.b (eq_of_min_withTop_eq hall)
  · have hn := h 0
    cases ‹WithTop ℕ› <;> simp [knijnenburgElemToStage] at hn
  · have hn := h 0
    cases ‹WithTop ℕ› <;> simp [knijnenburgElemToStage] at hn
  · have hn := h 0
    cases ‹WithTop ℕ› <;> simp [knijnenburgElemToStage] at hn
  · have hn := h 0
    simp only [knijnenburgElemToStage, KnijnenburgStage.c.injEq] at hn
    exact congrArg KnijnenburgElem.c hn

/-- `knijnenburgCone` is a limit cone in `TopCat.{0}`, exhibiting Knijnenburg's non-weakly-Hausdorff
dcpo `Topology.WithScott KnijnenburgElem` as the projective limit of the compact sober weakly
Hausdorff ep-system `knijnenburgDiagram`. -/
noncomputable def isLimitKnijnenburgCone : IsLimit knijnenburgCone where
  lift s := by
    refine TopCat.ofHom ⟨knijnenburgConeLiftFun s, ?_⟩
    rw [(Topology.IsScott.isTopologicalBasis_wayBelowIoi
      (P := Topology.WithScott KnijnenburgElem)).continuous_iff]
    rintro _ ⟨x, rfl⟩
    by_cases hxa : x = Topology.WithScott.toScott (.a ⊤)
    · subst hxa
      have hemp : knijnenburgConeLiftFun s ⁻¹'
          Order.wayBelowIoi (Topology.WithScott.toScott (.a ⊤)) = ∅ := by
        ext z
        simp only [mem_preimage, Order.mem_wayBelowIoi_iff, mem_empty_iff_false, iff_false]
        intro hwb
        exact not_wayBelow_a_top _ (KnijnenburgElem.wayBelow_withScott_iff.mp hwb)
      rw [hemp]
      exact isOpen_empty
    · by_cases hxb : x = Topology.WithScott.toScott (.b ⊤)
      · subst hxb
        have hemp : knijnenburgConeLiftFun s ⁻¹'
            Order.wayBelowIoi (Topology.WithScott.toScott (.b ⊤)) = ∅ := by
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
        have hopen_stage : ∀ (n₀ : ℕ) (s₀ : KnijnenburgStage n₀),
            IsOpen (coneStageMap (s := s) n₀ ⁻¹' (Topology.WithScott.toScott '' Set.Ici s₀)) :=
          fun n₀ s₀ ↦ (isOpen_withScott_Ici s₀).preimage (continuous_coneStageMap s n₀)
        cases hx : Topology.WithScott.ofScott x with
        | a m =>
          cases m with
          | top =>
            exact False.elim (hxa (Topology.WithScott.ofScott.injective hx))
          | coe k =>
            have hpre_eq : knijnenburgConeLiftFun s ⁻¹' Set.Ici x =
                coneStageMap (s := s) k ⁻¹'
                  (Topology.WithScott.toScott '' Set.Ici (.a ⟨k, Nat.lt_succ_self k⟩)) := by
              ext z
              simp only [mem_preimage, Set.mem_Ici]
              have hproj := congrArg Topology.WithScott.ofScott (knijnenburgConeLiftFun_comp s k z)
              change knijnenburgElemToStage k
                (Topology.WithScott.ofScott (knijnenburgConeLiftFun s z)) = coneStage z k at hproj
              refine ⟨fun hle ↦ ⟨coneStage z k, ?_, Topology.WithScott.toScott_ofScott _⟩,
                fun ⟨y, hy, hyz⟩ ↦ ?_⟩
              · rw [← hproj, Set.mem_Ici, knijnenburgStage_le_iff]
                have hle' : KnijnenburgElem.a k ≤
                    Topology.WithScott.ofScott (knijnenburgConeLiftFun s z) := by
                  have hxeq : x = Topology.WithScott.toScott (.a k) :=
                    Topology.WithScott.ofScott.injective hx
                  rwa [hxeq] at hle
                cases hgz : Topology.WithScott.ofScott (knijnenburgConeLiftFun s z) with
                | b _ => rw [hgz] at hle'; exact False.elim hle'
                | a w =>
                  cases w with
                  | top =>
                    simp only [knijnenburgElemToStage, knijnenburgStageToElem]
                    exact KnijnenburgElem.a_le_a_iff.mpr le_rfl
                  | coe r =>
                    rw [hgz, KnijnenburgElem.a_le_a_iff] at hle'
                    have hkr : k ≤ r := WithTop.coe_le_coe.mp hle'
                    simp only [knijnenburgElemToStage, knijnenburgStageToElem]
                    exact KnijnenburgElem.a_le_a_iff.mpr
                      (WithTop.coe_le_coe.mpr (le_min hkr le_rfl))
                | c r =>
                  rw [hgz, KnijnenburgElem.a_le_c_iff] at hle'
                  simp only [knijnenburgElemToStage, knijnenburgStageToElem]
                  exact KnijnenburgElem.a_le_c_iff.mpr hle'
              · have hyn : coneStage z k = y :=
                  Topology.WithScott.toScott.injective
                    (hyz.symm.trans (Topology.WithScott.toScott_ofScott _))
                rw [hyn] at hproj
                have hxeq : x = Topology.WithScott.toScott (.a k) :=
                  Topology.WithScott.ofScott.injective hx
                rw [hxeq]
                change KnijnenburgElem.a k ≤
                  Topology.WithScott.ofScott (knijnenburgConeLiftFun s z)
                rw [Set.mem_Ici, knijnenburgStage_le_iff] at hy
                dsimp only [knijnenburgStageToElem] at hy
                cases y with
                | b _ => exact False.elim hy
                | c r =>
                  cases hgz : Topology.WithScott.ofScott (knijnenburgConeLiftFun s z) with
                  | a w =>
                    cases w <;>
                      (rw [hgz] at hproj; simp only [knijnenburgElemToStage] at hproj; cases hproj)
                  | b w =>
                    cases w <;>
                      (rw [hgz] at hproj; simp only [knijnenburgElemToStage] at hproj; cases hproj)
                  | c m =>
                    rw [hgz] at hproj
                    simp only [knijnenburgElemToStage, KnijnenburgStage.c.injEq] at hproj
                    subst hproj
                    exact hy
                | a r =>
                  cases hgz : Topology.WithScott.ofScott (knijnenburgConeLiftFun s z) with
                  | b w =>
                    cases w <;>
                      (rw [hgz] at hproj; simp only [knijnenburgElemToStage] at hproj; cases hproj)
                  | c _ =>
                    rw [hgz] at hproj; simp only [knijnenburgElemToStage] at hproj; cases hproj
                  | a w =>
                    cases w with
                    | top => exact KnijnenburgElem.a_le_a_iff.mpr le_top
                    | coe m =>
                      rw [hgz] at hproj
                      simp only [knijnenburgElemToStage, KnijnenburgStage.a.injEq] at hproj
                      have hkr : k ≤ r.1 :=
                        WithTop.coe_le_coe.mp (KnijnenburgElem.a_le_a_iff.mp hy)
                      have hrk : r.1 = k :=
                        Nat.le_antisymm (Nat.lt_succ_iff.mp r.2) hkr
                      have hmin : min m k = k := (congrArg Fin.val hproj).trans hrk
                      exact KnijnenburgElem.a_le_a_iff.mpr
                        (WithTop.coe_le_coe.mpr (min_eq_right_iff.mp hmin))
            rw [hpre_eq]
            exact hopen_stage k (.a ⟨k, Nat.lt_succ_self k⟩)
        | b m =>
          cases m with
          | top =>
            exact False.elim (hxb (Topology.WithScott.ofScott.injective hx))
          | coe k =>
            have hpre_eq : knijnenburgConeLiftFun s ⁻¹' Set.Ici x =
                coneStageMap (s := s) k ⁻¹'
                  (Topology.WithScott.toScott '' Set.Ici (.b ⟨k, Nat.lt_succ_self k⟩)) := by
              ext z
              simp only [mem_preimage, Set.mem_Ici]
              have hproj := congrArg Topology.WithScott.ofScott (knijnenburgConeLiftFun_comp s k z)
              change knijnenburgElemToStage k
                (Topology.WithScott.ofScott (knijnenburgConeLiftFun s z)) = coneStage z k at hproj
              refine ⟨fun hle ↦ ⟨coneStage z k, ?_, Topology.WithScott.toScott_ofScott _⟩,
                fun ⟨y, hy, hyz⟩ ↦ ?_⟩
              · rw [← hproj, Set.mem_Ici, knijnenburgStage_le_iff]
                have hle' : KnijnenburgElem.b k ≤
                    Topology.WithScott.ofScott (knijnenburgConeLiftFun s z) := by
                  have hxeq : x = Topology.WithScott.toScott (.b k) :=
                    Topology.WithScott.ofScott.injective hx
                  rwa [hxeq] at hle
                cases hgz : Topology.WithScott.ofScott (knijnenburgConeLiftFun s z) with
                | a _ => rw [hgz] at hle'; exact False.elim hle'
                | b w =>
                  cases w with
                  | top =>
                    simp only [knijnenburgElemToStage, knijnenburgStageToElem]
                    exact KnijnenburgElem.b_le_b_iff.mpr le_rfl
                  | coe r =>
                    rw [hgz, KnijnenburgElem.b_le_b_iff] at hle'
                    have hkr : k ≤ r := WithTop.coe_le_coe.mp hle'
                    simp only [knijnenburgElemToStage, knijnenburgStageToElem]
                    exact KnijnenburgElem.b_le_b_iff.mpr
                      (WithTop.coe_le_coe.mpr (le_min hkr le_rfl))
                | c r =>
                  rw [hgz, KnijnenburgElem.b_le_c_iff] at hle'
                  simp only [knijnenburgElemToStage, knijnenburgStageToElem]
                  exact KnijnenburgElem.b_le_c_iff.mpr hle'
              · have hyn : coneStage z k = y :=
                  Topology.WithScott.toScott.injective
                    (hyz.symm.trans (Topology.WithScott.toScott_ofScott _))
                rw [hyn] at hproj
                have hxeq : x = Topology.WithScott.toScott (.b k) :=
                  Topology.WithScott.ofScott.injective hx
                rw [hxeq]
                change KnijnenburgElem.b k ≤
                  Topology.WithScott.ofScott (knijnenburgConeLiftFun s z)
                rw [Set.mem_Ici, knijnenburgStage_le_iff] at hy
                dsimp only [knijnenburgStageToElem] at hy
                cases y with
                | a _ => exact False.elim hy
                | c r =>
                  cases hgz : Topology.WithScott.ofScott (knijnenburgConeLiftFun s z) with
                  | a w =>
                    cases w <;>
                      (rw [hgz] at hproj; simp only [knijnenburgElemToStage] at hproj; cases hproj)
                  | b w =>
                    cases w <;>
                      (rw [hgz] at hproj; simp only [knijnenburgElemToStage] at hproj; cases hproj)
                  | c m =>
                    rw [hgz] at hproj
                    simp only [knijnenburgElemToStage, KnijnenburgStage.c.injEq] at hproj
                    subst hproj
                    exact hy
                | b r =>
                  cases hgz : Topology.WithScott.ofScott (knijnenburgConeLiftFun s z) with
                  | a w =>
                    cases w <;>
                      (rw [hgz] at hproj; simp only [knijnenburgElemToStage] at hproj; cases hproj)
                  | c _ =>
                    rw [hgz] at hproj; simp only [knijnenburgElemToStage] at hproj; cases hproj
                  | b w =>
                    cases w with
                    | top => exact KnijnenburgElem.b_le_b_iff.mpr le_top
                    | coe m =>
                      rw [hgz] at hproj
                      simp only [knijnenburgElemToStage, KnijnenburgStage.b.injEq] at hproj
                      have hkr : k ≤ r.1 :=
                        WithTop.coe_le_coe.mp (KnijnenburgElem.b_le_b_iff.mp hy)
                      have hrk : r.1 = k :=
                        Nat.le_antisymm (Nat.lt_succ_iff.mp r.2) hkr
                      have hmin : min m k = k := (congrArg Fin.val hproj).trans hrk
                      exact KnijnenburgElem.b_le_b_iff.mpr
                        (WithTop.coe_le_coe.mpr (min_eq_right_iff.mp hmin))
            rw [hpre_eq]
            exact hopen_stage k (.b ⟨k, Nat.lt_succ_self k⟩)
        | c k =>
          have hpre_eq : knijnenburgConeLiftFun s ⁻¹' Set.Ici x =
              coneStageMap (s := s) k ⁻¹'
                (Topology.WithScott.toScott '' Set.Ici (.c k)) := by
            ext z
            simp only [mem_preimage, Set.mem_Ici]
            have hproj := congrArg Topology.WithScott.ofScott (knijnenburgConeLiftFun_comp s k z)
            change knijnenburgElemToStage k
              (Topology.WithScott.ofScott (knijnenburgConeLiftFun s z)) = coneStage z k at hproj
            refine ⟨fun hle ↦ ⟨coneStage z k, ?_, Topology.WithScott.toScott_ofScott _⟩,
              fun ⟨y, hy, hyz⟩ ↦ ?_⟩
            · rw [← hproj, Set.mem_Ici, knijnenburgStage_le_iff]
              have hle' : KnijnenburgElem.c k ≤
                  Topology.WithScott.ofScott (knijnenburgConeLiftFun s z) := by
                have hxeq : x = Topology.WithScott.toScott (.c k) :=
                  Topology.WithScott.ofScott.injective hx
                rwa [hxeq] at hle
              cases hgz : Topology.WithScott.ofScott (knijnenburgConeLiftFun s z) with
              | a _ | b _ => rw [hgz] at hle'; exact False.elim hle'
              | c r =>
                rw [hgz, KnijnenburgElem.c_le_c_iff] at hle'
                subst hle'
                simp only [knijnenburgElemToStage, knijnenburgStageToElem]
                exact KnijnenburgElem.c_le_c_iff.mpr rfl
            · have hyn : coneStage z k = y :=
                Topology.WithScott.toScott.injective
                  (hyz.symm.trans (Topology.WithScott.toScott_ofScott _))
              rw [hyn] at hproj
              have hxeq : x = Topology.WithScott.toScott (.c k) :=
                Topology.WithScott.ofScott.injective hx
              rw [hxeq]
              change KnijnenburgElem.c k ≤
                Topology.WithScott.ofScott (knijnenburgConeLiftFun s z)
              rw [Set.mem_Ici, knijnenburgStage_le_iff] at hy
              dsimp only [knijnenburgStageToElem] at hy
              cases y with
              | a _ | b _ => exact False.elim hy
              | c r =>
                change KnijnenburgElem.c k ≤ KnijnenburgElem.c r at hy
                rw [KnijnenburgElem.c_le_c_iff] at hy
                subst hy
                cases hgz : Topology.WithScott.ofScott (knijnenburgConeLiftFun s z) with
                | a w =>
                  cases w <;>
                    (rw [hgz] at hproj; simp only [knijnenburgElemToStage] at hproj; cases hproj)
                | b w =>
                  cases w <;>
                    (rw [hgz] at hproj; simp only [knijnenburgElemToStage] at hproj; cases hproj)
                | c m =>
                  rw [hgz] at hproj
                  simp only [knijnenburgElemToStage, KnijnenburgStage.c.injEq] at hproj
                  subst hproj
                  exact le_rfl
          rw [hpre_eq]
          exact hopen_stage k (.c k)
  fac s j := by
    refine ConcreteCategory.ext ?_
    ext z
    change knijnenburgConeProj j.unop (knijnenburgConeLiftFun s z) = s.π.app j z
    exact knijnenburgConeLiftFun_comp s j.unop z
  uniq s m hm := by
    refine ConcreteCategory.ext ?_
    ext z
    apply Topology.WithScott.ofScott.injective
    refine knijnenburgElem_eq_of_toStage_eq fun n ↦ ?_
    have hm_n := congrArg Topology.WithScott.ofScott (ConcreteCategory.congr_hom (hm (op n)) z)
    have hcomp_n := congrArg Topology.WithScott.ofScott (knijnenburgConeLiftFun_comp s n z)
    dsimp [coneStage, knijnenburgCone] at hm_n hcomp_n ⊢
    exact hm_n.trans hcomp_n.symm

end Papers.arxiv_2404_18614

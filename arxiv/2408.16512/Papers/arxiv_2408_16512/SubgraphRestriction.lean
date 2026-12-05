module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gunnar Brinkmann, "Generating Maps on
   Oriented Surfaces Using the Homomorphism Principle", arXiv:2408.16512,
   https://arxiv.org/abs/2408.16512, DOI: https://doi.org/10.1007/s00454-025-00734-5. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16512.CanonicalString
public import Papers.arxiv_2408_16512.Enumeration

/-!
# Uniquely-Embeddable Base Subgraphs and Spanning-Subgraph Restrictions

This module formalizes the spanning-subgraph foundation for partial-embedding map generation
(`arXiv:2408.16512`), proved under standard Lean axioms:

* **Uniquely-embeddable base subgraphs**: characterizations of finite graphs admitting a unique
  labeled rotation system ($\forall v,\, \deg(v) \le 2$) and a unique mirror-unoriented embedding
  ($\prod_v (\deg(v) - 1)! \le 2$, equivalently $\deg(v) \le 3$ everywhere with at most one
  degree-$3$ vertex).
* **Spanning-subgraph dart inclusion and first-return restriction**: `Dart.ofLE`,
  `RotationScheme.restrictSubgraph`, first-return characterization
  `RotationScheme.rot_restrictSubgraph_eq_iff`, transitivity, reversal equivariance, and agreement
  with single-edge deletion `SimpleGraph.RotationScheme.deleteEdge`.
* **Universal completion existence and vertex-saturation invariance**: every partial embedding
  $R_0$ on $G_0 \le G$ extends to at least one embedding $R$ on $G$
  (`RotationScheme.exists_restrictSubgraph_eq`), and any vertex whose $G$-incident edges already
  lie in $G_0$ (including via a planned edge-insertion schedule $t : E(G) \to \mathbb{N}$) has
  invariant local strings `RotationScheme.vertexString R v` and
  `RotationScheme.vertexString R.rev v` across all completions.

## Main declarations

* `Papers.arxiv_2408_16512.instNonemptyRotationScheme`,
  `Papers.arxiv_2408_16512.instNonemptyUnorientedRotationScheme`,
  `Papers.arxiv_2408_16512.subsingleton_rotationScheme_iff_forall_degree_le_two`,
  `Papers.arxiv_2408_16512.subsingleton_unorientedRotationScheme_iff_prod_le_two`,
  `Papers.arxiv_2408_16512.subsingleton_unorientedRotationScheme_iff_degree_le_three_and_ncard`.
* `Papers.arxiv_2408_16512.instFiniteDart`, `Papers.arxiv_2408_16512.Dart.ofLE`,
  `Papers.arxiv_2408_16512.RotationScheme.restrictSubgraph`,
  `Papers.arxiv_2408_16512.RotationScheme.rot_restrictSubgraph_eq_iff`,
  `Papers.arxiv_2408_16512.RotationScheme.restrictSubgraph_refl`,
  `Papers.arxiv_2408_16512.RotationScheme.restrictSubgraph_trans`,
  `Papers.arxiv_2408_16512.RotationScheme.restrictSubgraph_rev`,
  `Papers.arxiv_2408_16512.Iso.mapRotationScheme_restrictSubgraph`,
  `Papers.arxiv_2408_16512.RotationScheme.restrictSubgraph_deleteEdges_singleton_dart`,
  `Papers.arxiv_2408_16512.RotationScheme.restrictSubgraph_deleteEdges_singleton`,
  `Papers.arxiv_2408_16512.RotationScheme.exists_restrictSubgraph_eq`,
  `Papers.arxiv_2408_16512.RotationScheme.rot_restrictSubgraph_of_adj_imp`,
  `Papers.arxiv_2408_16512.RotationScheme.rot_eq_of_restrictSubgraph_eq`,
  `Papers.arxiv_2408_16512.RotationScheme.vertexString_eq_of_restrictSubgraph_eq`,
  `Papers.arxiv_2408_16512.RotationScheme.vertexString_rev_eq_of_restrictSubgraph_eq`,
  `Papers.arxiv_2408_16512.adj_subgraph_of_schedule_lt`,
  `Papers.arxiv_2408_16512.RotationScheme.vertexString_eq_of_schedule_lt`.

## Source correspondence

* Section 3 (The Algorithm, lines 519–523: uniquely-embeddable initial base subgraphs, partial
  embeddings $M_0$ on $G_0 \le G$, completions $M$, and planned edge-insertion schedules $t(e)$):
  `subsingleton_rotationScheme_iff_forall_degree_le_two`,
  `subsingleton_unorientedRotationScheme_iff_prod_le_two`,
  `subsingleton_unorientedRotationScheme_iff_degree_le_three_and_ncard`,
  `RotationScheme.restrictSubgraph`, `RotationScheme.exists_restrictSubgraph_eq`,
  `RotationScheme.vertexString_eq_of_restrictSubgraph_eq`, `adj_subgraph_of_schedule_lt`,
  `RotationScheme.vertexString_eq_of_schedule_lt`.

## Formalization Notes

None in this module (see `Papers.arxiv_2408_16512.PrefixPruning` for the Section 3 line 525
saturation erratum).
-/

@[expose] public section

namespace Papers.arxiv_2408_16512

open SimpleGraph
open scoped Iso

/-! ### 1. Uniquely-Embeddable Base Subgraphs -/

section UniqueBaseSubgraphs

private lemma nonempty_isSingleCyclePerm (α : Type*) [Finite α] :
    Nonempty {σ : Equiv.Perm α // IsSingleCyclePerm σ} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hpos : 0 < Nat.card {τ : Equiv.Perm (Fin (Fintype.card α)) // IsSingleCyclePerm τ} := by
    rw [natCard_isSingleCyclePerm]; exact Nat.factorial_pos _
  obtain ⟨⟨⟨τ, hτ⟩⟩, -⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨⟨e.symm.permCongr τ, (isSingleCyclePerm_permCongr e.symm).mpr hτ⟩⟩

/-- Every simple graph on a finite vertex type admits at least one combinatorial rotation system. -/
scoped instance instNonemptyRotationScheme {V : Type*} [Finite V] {G : SimpleGraph V} :
    Nonempty G.RotationScheme := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  exact ⟨(rotationSchemeFiberEquiv G).symm fun v ↦
    Classical.choice (nonempty_isSingleCyclePerm {d : G.Dart // d.fst = v})⟩

/-- Every simple graph on a finite vertex type admits at least one mirror-unoriented rotation
system. -/
scoped instance instNonemptyUnorientedRotationScheme {V : Type*} [Finite V] {G : SimpleGraph V} :
    Nonempty (UnorientedRotationScheme G) :=
  let ⟨R⟩ := (inferInstance : Nonempty G.RotationScheme)
  ⟨Quotient.mk (mirrorSetoid G) R⟩

private lemma subsingleton_iff_natCard_le_one {α : Type*} [Finite α] :
    Subsingleton α ↔ Nat.card α ≤ 1 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]

/-- A finite simple graph `G₀` admits a unique labeled rotation system if and only if every vertex
of `G₀` has degree at most `2`. -/
theorem subsingleton_rotationScheme_iff_forall_degree_le_two {V : Type*} [Fintype V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] :
    Subsingleton G₀.RotationScheme ↔ ∀ v : V, G₀.degree v ≤ 2 := by
  rw [subsingleton_iff_natCard_le_one, natCard_rotationScheme]
  refine ⟨fun hle v ↦ ?_, fun hdeg ↦ ?_⟩
  · have hv := Finset.single_le_prod (f := fun u : V ↦ (G₀.degree u - 1).factorial)
      (fun u _ ↦ Nat.factorial_pos (G₀.degree u - 1)) (Finset.mem_univ v)
    by_contra hgt
    have hge2 : 2 ≤ (G₀.degree v - 1).factorial :=
      (by decide : (2 : ℕ) = (2 : ℕ).factorial) ▸ Nat.factorial_le (by omega)
    omega
  · simp [show ∀ v : V, (G₀.degree v - 1).factorial = 1 from fun v ↦ by
      have hv := hdeg v
      rcases (by omega : G₀.degree v - 1 = 0 ∨ G₀.degree v - 1 = 1) with h | h <;> rw [h] <;> rfl]

/-- A finite simple graph `G₀` admits a unique mirror-unoriented rotation system (embedding unique
up to global reversal) if and only if `∏ v : V, (G₀.degree v - 1)! ≤ 2`. -/
theorem subsingleton_unorientedRotationScheme_iff_prod_le_two {V : Type*} [Fintype V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] :
    Subsingleton (UnorientedRotationScheme G₀) ↔ ∏ v : V, (G₀.degree v - 1).factorial ≤ 2 := by
  have _ : Finite (UnorientedRotationScheme G₀) := finite_unorientedRotationScheme G₀
  rw [subsingleton_iff_natCard_le_one]
  by_cases hdeg : ∃ v : V, 3 ≤ G₀.degree v
  · have h2 := two_mul_natCard_unorientedRotationScheme hdeg; omega
  · push Not at hdeg
    have _ : Subsingleton G₀.RotationScheme :=
      subsingleton_rotationScheme_iff_forall_degree_le_two.mpr fun v ↦ Nat.le_of_lt_succ (hdeg v)
    have hsubQ : Subsingleton (UnorientedRotationScheme G₀) :=
      ⟨Quotient.ind₂ fun a b ↦ congrArg (Quotient.mk _) (Subsingleton.elim a b)⟩
    have hcard : Nat.card (UnorientedRotationScheme G₀) ≤ 1 :=
      subsingleton_iff_natCard_le_one.mp hsubQ
    have hprod1 : (∏ v : V, (G₀.degree v - 1).factorial) = 1 := by
      rw [← natCard_rotationScheme]
      have hle1 : Nat.card G₀.RotationScheme ≤ 1 := subsingleton_iff_natCard_le_one.mp inferInstance
      have hpos : 0 < Nat.card G₀.RotationScheme := Nat.card_pos
      omega
    omega

/-- Structural degree characterization of uniquely-embeddable base graphs up to global orientation
reversal: `UnorientedRotationScheme G₀` is a subsingleton if and only if every vertex of `G₀` has
degree at most `3` and at most one vertex of `G₀` has degree equal to `3`. -/
theorem subsingleton_unorientedRotationScheme_iff_degree_le_three_and_ncard {V : Type*} [Fintype V]
    {G₀ : SimpleGraph V} [DecidableRel G₀.Adj] :
    Subsingleton (UnorientedRotationScheme G₀) ↔
      (∀ v : V, G₀.degree v ≤ 3) ∧ {v : V | G₀.degree v = 3}.ncard ≤ 1 := by
  classical
  rw [subsingleton_unorientedRotationScheme_iff_prod_le_two]
  let s := Finset.univ.filter fun v : V ↦ G₀.degree v = 3
  have hs_eq : ({v : V | G₀.degree v = 3} : Set V) = (s : Set V) := by ext v; simp [s]
  rw [hs_eq, Set.ncard_coe_finset]
  refine ⟨fun hprod ↦ ⟨fun v ↦ ?_, ?_⟩, fun ⟨hle3, hncard⟩ ↦ ?_⟩
  · have hv := Finset.single_le_prod (f := fun u : V ↦ (G₀.degree u - 1).factorial)
      (fun u _ ↦ Nat.factorial_pos (G₀.degree u - 1)) (Finset.mem_univ v)
    by_contra hgt
    have hge6 : 6 ≤ (G₀.degree v - 1).factorial :=
      (by decide : (6 : ℕ) = (3 : ℕ).factorial) ▸ Nat.factorial_le (by omega)
    omega
  · by_contra hgt
    obtain ⟨u, w, hu, hw, huw⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < s.card)
    rw [Finset.mem_filter] at hu hw
    have hpair : (∏ x ∈ ({u, w} : Finset V), (G₀.degree x - 1).factorial) ≤
        ∏ x : V, (G₀.degree x - 1).factorial :=
      Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun x _ _ ↦
        Nat.factorial_pos (G₀.degree x - 1)
    rw [Finset.prod_pair huw, hu.2, hw.2] at hpair
    have h4 : (3 - 1).factorial * (3 - 1).factorial = 4 := rfl
    omega
  · by_cases hemp : s.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hemp
      have hprod_eq : (∏ v : V, (G₀.degree v - 1).factorial) = (G₀.degree v₀ - 1).factorial :=
        Finset.prod_eq_single v₀ (fun v _ hne ↦ by
          have hv3 := hle3 v
          have hle2 : G₀.degree v ≤ 2 := by
            by_contra hgt
            have hlt1 : 1 < s.card := Finset.one_lt_card_iff.mpr
              ⟨v, v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩, hv₀, hne⟩
            omega
          rcases (by omega : G₀.degree v - 1 = 0 ∨ G₀.degree v - 1 = 1) with h' | h' <;>
            rw [h'] <;> rfl) (fun hnot ↦ (hnot (Finset.mem_univ v₀)).elim)
      rw [hprod_eq, (Finset.mem_filter.mp hv₀).2]; decide
    · have h1 : ∀ v : V, (G₀.degree v - 1).factorial = 1 := fun v ↦ by
        have hv3 := hle3 v; have hnot : v ∉ s := fun hm ↦ hemp ⟨v, hm⟩
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
        rcases (by omega : G₀.degree v - 1 = 0 ∨ G₀.degree v - 1 = 1) with h | h <;> rw [h] <;> rfl
      simp [h1]

end UniqueBaseSubgraphs

/-! ### 2. Spanning-Subgraph Restriction, Completions, and Schedules -/

section SubgraphRestriction

/-- On a finite vertex type, the dart type `G.Dart` is finite. -/
scoped instance instFiniteDart {V : Type*} [Finite V] {G : SimpleGraph V} : Finite G.Dart :=
  Finite.of_injective Dart.toProd Dart.toProd_injective

/-- Inclusion of darts along a spanning-subgraph relation `hle : G₀ ≤ G`. -/
def Dart.ofLE {V : Type*} {G₀ G : SimpleGraph V} (hle : G₀ ≤ G) (d : G₀.Dart) : G.Dart :=
  ⟨d.toProd, hle d.adj⟩

lemma Dart.ofLE_def {V : Type*} {G₀ G : SimpleGraph V} (hle : G₀ ≤ G) (d : G₀.Dart) :
    Dart.ofLE hle d = ⟨d.toProd, hle d.adj⟩ := rfl
@[simp, grind =] lemma Dart.ofLE_toProd {V : Type*} {G₀ G : SimpleGraph V} (hle : G₀ ≤ G)
    (d : G₀.Dart) : (Dart.ofLE hle d).toProd = d.toProd := rfl
@[simp, grind =] lemma Dart.ofLE_fst {V : Type*} {G₀ G : SimpleGraph V} (hle : G₀ ≤ G)
    (d : G₀.Dart) : (Dart.ofLE hle d).fst = d.fst := rfl
@[simp, grind =] lemma Dart.ofLE_snd {V : Type*} {G₀ G : SimpleGraph V} (hle : G₀ ≤ G)
    (d : G₀.Dart) : (Dart.ofLE hle d).snd = d.snd := rfl
@[simp, grind =] lemma Dart.ofLE_symm {V : Type*} {G₀ G : SimpleGraph V} (hle : G₀ ≤ G)
    (d : G₀.Dart) : (Dart.ofLE hle d).symm = Dart.ofLE hle d.symm := rfl
@[simp, grind =] lemma Dart.ofLE_edge {V : Type*} {G₀ G : SimpleGraph V} (hle : G₀ ≤ G)
    (d : G₀.Dart) : (Dart.ofLE hle d).edge = d.edge := rfl

/-- `Dart.ofLE hle` is injective. -/
theorem Dart.ofLE_injective {V : Type*} {G₀ G : SimpleGraph V} (hle : G₀ ≤ G) :
    Function.Injective (Dart.ofLE hle) :=
  fun _ _ h ↦ Dart.ext _ _ (congrArg (fun x : G.Dart ↦ x.toProd) h)

section FirstReturnPerm

variable {α : Type*} [Finite α]

private lemma exists_pos_pow_mem (σ : Equiv.Perm α) {P : α → Prop} {x : α} (hx : P x) :
    ∃ k : ℕ, 0 < k ∧ P ((σ ^ k) x) :=
  ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; exact hx⟩

private noncomputable def firstReturnStep (σ : Equiv.Perm α) (P : α → Prop)
    (u : {x : α // P x}) : {x : α // P x} :=
  let hex := exists_pos_pow_mem σ u.2
  ⟨(σ ^ @Nat.find _ (Classical.decPred _) hex) u.1, (@Nat.find_spec _ (Classical.decPred _) hex).2⟩

private lemma firstReturnStep_spec (σ : Equiv.Perm α) (P : α → Prop) (u : {x : α // P x}) :
    ∃ k : ℕ, 0 < k ∧ (σ ^ k) u.1 = (firstReturnStep σ P u).1 ∧
      ∀ j : ℕ, 0 < j → j < k → ¬ P ((σ ^ j) u.1) :=
  let hex := exists_pos_pow_mem σ u.2
  ⟨@Nat.find _ (Classical.decPred _) hex, (@Nat.find_spec _ (Classical.decPred _) hex).1, rfl,
    fun j hj_pos hj_lt hjP ↦ @Nat.find_min _ (Classical.decPred _) hex j hj_lt ⟨hj_pos, hjP⟩⟩

private lemma firstReturnStep_eq_iff (σ : Equiv.Perm α) (P : α → Prop) (u v : {x : α // P x}) :
    firstReturnStep σ P u = v ↔
      ∃ k : ℕ, 0 < k ∧ (σ ^ k) u.1 = v.1 ∧ ∀ j : ℕ, 0 < j → j < k → ¬ P ((σ ^ j) u.1) := by
  obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := firstReturnStep_spec σ P u
  refine ⟨fun h ↦ ⟨m, hm_pos, hm_eq.trans (congrArg Subtype.val h), hm_min⟩, ?_⟩
  rintro ⟨k, hk_pos, hk_eq, hk_min⟩
  have hmk : m = k := by
    rcases lt_trichotomy m k with hlt | rfl | hgt
    · exact (hk_min m hm_pos hlt (hm_eq ▸ (firstReturnStep σ P u).2)).elim
    · rfl
    · exact (hm_min k hk_pos hgt (hk_eq ▸ v.2)).elim
  exact Subtype.ext (hm_eq.symm.trans (hmk ▸ hk_eq))

private lemma firstReturnStep_inv_cancel (σ : Equiv.Perm α) (P : α → Prop)
    (u : {x : α // P x}) : firstReturnStep σ⁻¹ P (firstReturnStep σ P u) = u := by
  obtain ⟨k, hk_pos, hk_eq, hk_min⟩ := firstReturnStep_spec σ P u
  refine (firstReturnStep_eq_iff σ⁻¹ P (firstReturnStep σ P u) u).mpr ⟨k, hk_pos, ?_, ?_⟩
  · rw [← hk_eq, inv_pow, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  · intro j hj_pos hj_lt
    have hpow : (σ⁻¹ ^ j) (firstReturnStep σ P u).1 = (σ ^ (k - j)) u.1 := by
      rw [← hk_eq, inv_pow, Equiv.Perm.inv_def, Equiv.symm_apply_eq, ← Equiv.Perm.mul_apply,
        ← pow_add, Nat.add_sub_of_le hj_lt.le]
    rw [hpow]; exact hk_min (k - j) (Nat.sub_pos_of_lt hj_lt) (Nat.sub_lt hk_pos hj_pos)

private noncomputable def firstReturnPerm (σ : Equiv.Perm α) (P : α → Prop) :
    Equiv.Perm {x : α // P x} where
  toFun := firstReturnStep σ P
  invFun := firstReturnStep σ⁻¹ P
  left_inv := firstReturnStep_inv_cancel σ P
  right_inv u := by have h := firstReturnStep_inv_cancel σ⁻¹ P u; rwa [inv_inv] at h

private lemma firstReturnPerm_apply_iff (σ : Equiv.Perm α) (P : α → Prop)
    (u v : {x : α // P x}) :
    firstReturnPerm σ P u = v ↔
      ∃ k : ℕ, 0 < k ∧ (σ ^ k) u.1 = v.1 ∧ ∀ j : ℕ, 0 < j → j < k → ¬ P ((σ ^ j) u.1) :=
  firstReturnStep_eq_iff σ P u v

private lemma firstReturnPerm_sameCycle (σ : Equiv.Perm α) (P : α → Prop)
    {u v : {x : α // P x}} (hsc : σ.SameCycle u.1 v.1) :
    (firstReturnPerm σ P).SameCycle u v := by
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq; clear hsc
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact (Subtype.ext hn : u = v) ▸ Equiv.Perm.SameCycle.rfl
    · let u' := firstReturnPerm σ P u
      obtain ⟨k, hk_pos, hk_eq, hk_min⟩ := (firstReturnPerm_apply_iff σ P u u').mp rfl
      have hkn : k ≤ n := by by_contra hgt; exact hk_min n hn_pos (by omega) (hn ▸ v.2)
      have hstep : (firstReturnPerm σ P).SameCycle u u' := ⟨1, by rw [zpow_one]⟩
      exact hstep.trans (ih (n - k) (Nat.sub_lt hn_pos hk_pos) (by
        rw [← hk_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkn, hn]))

private lemma firstReturnPerm_trans (σ : Equiv.Perm α) {P₀ P₁ : α → Prop}
    (himp : ∀ x, P₀ x → P₁ x) (u v : {x : α // P₀ x}) :
    firstReturnPerm (firstReturnPerm σ P₁) (fun w ↦ P₀ w.1)
        ⟨⟨u.1, himp u.1 u.2⟩, u.2⟩ = ⟨⟨v.1, himp v.1 v.2⟩, v.2⟩ ↔
      firstReturnPerm σ P₀ u = v := by
  let f₁ := firstReturnPerm σ P₁
  have haux : ∀ (k : ℕ), 0 < k → ∀ (x : {z : α // P₁ z}),
      P₁ ((σ ^ k) x.1) → (∀ j, 0 < j → j < k → ¬ P₀ ((σ ^ j) x.1)) →
      ∃ r : ℕ, 0 < r ∧ ((f₁ ^ r) x).1 = (σ ^ k) x.1 ∧
        ∀ i, 0 < i → i < r → ¬ P₀ ((f₁ ^ i) x).1 := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk_pos x hx_end hk_min; let x' := f₁ x
      obtain ⟨m, hm_pos, hm_eq, hm_min⟩ := (firstReturnPerm_apply_iff σ P₁ x x').mp rfl
      have hmk : m ≤ k := by by_contra hgt; exact hm_min k hk_pos (by omega) hx_end
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · exact ⟨1, Nat.one_pos, by rw [pow_one]; exact hm_eq.symm, fun i hi1 hi2 ↦ by omega⟩
      · have hnot0 : ¬ P₀ x'.1 := hm_eq ▸ hk_min m hm_pos hlt
        have heq_sub : ∀ j : ℕ, (σ ^ j) x'.1 = (σ ^ (j + m)) x.1 := fun j ↦ by
          rw [← hm_eq, ← Equiv.Perm.mul_apply, ← pow_add]
        obtain ⟨r', hr'_pos, hr'_eq, hr'_min⟩ :=
          ih (k - m) (Nat.sub_lt hk_pos hm_pos) (Nat.sub_pos_of_lt hlt) x'
            (by rw [heq_sub, Nat.sub_add_cancel hlt.le]; exact hx_end)
            (fun j hj0 hjlt ↦ by rw [heq_sub]; exact hk_min (j + m) (by omega) (by omega))
        refine ⟨r' + 1, Nat.succ_pos _, ?_, fun i hi0 hilt ↦ ?_⟩
        · rw [pow_add, pow_one, Equiv.Perm.mul_apply, hr'_eq, heq_sub, Nat.sub_add_cancel hlt.le]
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi0) with rfl | hi_gt1
          · simpa only [pow_one] using hnot0
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            rw [pow_add, pow_one, Equiv.Perm.mul_apply]; exact hr'_min i' (by omega) (by omega)
  have hfwd : ∀ (a b : {x : α // P₀ x}), firstReturnPerm σ P₀ a = b →
      firstReturnPerm f₁ (fun w ↦ P₀ w.1) ⟨⟨a.1, himp a.1 a.2⟩, a.2⟩ =
        ⟨⟨b.1, himp b.1 b.2⟩, b.2⟩ := fun a b hab ↦ by
    obtain ⟨k, hk_pos, hk_eq, hk_min⟩ := (firstReturnPerm_apply_iff σ P₀ a b).mp hab
    obtain ⟨r, hr_pos, hr_eq, hr_min⟩ :=
      haux k hk_pos ⟨a.1, himp a.1 a.2⟩ (hk_eq ▸ himp b.1 b.2) hk_min
    exact (firstReturnPerm_apply_iff f₁ (fun w ↦ P₀ w.1) _ _).mpr
      ⟨r, hr_pos, Subtype.ext (hr_eq.trans hk_eq), hr_min⟩
  refine ⟨fun h ↦ ?_, hfwd u v⟩
  exact Subtype.ext (congrArg (fun q : {w : {z : α // P₁ z} // P₀ w.1} ↦ q.1.1)
    ((hfwd u (firstReturnPerm σ P₀ u) rfl).symm.trans h))

private lemma exists_singleCyclePerm_firstReturn (P : α → Prop)
    (σ₀ : Equiv.Perm {x : α // P x}) (hσ₀ : IsSingleCyclePerm σ₀) :
    ∃ σ : Equiv.Perm α, IsSingleCyclePerm σ ∧ firstReturnPerm σ P = σ₀ := by
  classical
  by_cases hemp : IsEmpty {x : α // P x}
  · obtain ⟨⟨σ, hσ⟩⟩ := nonempty_isSingleCyclePerm α; exact ⟨σ, hσ, Subsingleton.elim _ _⟩
  · rw [not_isEmpty_iff] at hemp
    suffices ∀ (n : ℕ) (Q : α → Prop) (_ : Nonempty {x : α // Q x})
        (τ₀ : Equiv.Perm {x : α // Q x}), IsSingleCyclePerm τ₀ →
        Nat.card {x : α // ¬ Q x} = n →
        ∃ σ : Equiv.Perm α, IsSingleCyclePerm σ ∧ firstReturnPerm σ Q = τ₀ from
      this (Nat.card {x : α // ¬ P x}) P hemp σ₀ hσ₀ rfl
    intro n; induction n with
    | zero =>
      intro Q _ τ₀ hτ₀ hcard0
      have hall : ∀ x : α, Q x := fun x ↦ by
        by_contra hnot
        have hpos : 0 < Nat.card {y : α // ¬ Q y} :=
          Nat.card_pos_iff.mpr ⟨⟨⟨x, hnot⟩⟩, inferInstance⟩
        omega
      let e : α ≃ {x : α // Q x} := ⟨fun x ↦ ⟨x, hall x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
      refine ⟨e.symm.permCongr τ₀, (isSingleCyclePerm_permCongr e.symm).mpr hτ₀,
        Equiv.ext fun u ↦ (firstReturnPerm_apply_iff _ Q u (τ₀ u)).mpr
          ⟨1, Nat.one_pos, by rw [pow_one, Equiv.permCongr_apply, Equiv.symm_symm]; rfl,
            fun j hj1 hj2 ↦ by omega⟩⟩
    | succ n ih =>
      intro Q ⟨a₀⟩ τ₀ hτ₀ hcard
      obtain ⟨⟨⟨z, hz⟩⟩, -⟩ := Nat.card_pos_iff.mp (by omega : 0 < Nat.card {x : α // ¬ Q x})
      let Q' : α → Prop := fun x ↦ Q x ∨ x = z
      let base : Equiv.Perm {x : α // Q' x} :=
        { toFun := fun ⟨x, hx⟩ ↦ if h : Q x then ⟨(τ₀ ⟨x, h⟩).1, Or.inl (τ₀ ⟨x, h⟩).2⟩ else ⟨x, hx⟩
          invFun := fun ⟨x, hx⟩ ↦
            if h : Q x then ⟨(τ₀.symm ⟨x, h⟩).1, Or.inl (τ₀.symm ⟨x, h⟩).2⟩ else ⟨x, hx⟩
          left_inv := fun ⟨x, _⟩ ↦ by by_cases h : Q x <;> simp [h, (τ₀ _).2]
          right_inv := fun ⟨x, _⟩ ↦ by by_cases h : Q x <;> simp [h, (τ₀.symm _).2] }
      let z' : {x : α // Q' x} := ⟨z, Or.inr rfl⟩
      let a' : {x : α // Q' x} := ⟨a₀.1, Or.inl a₀.2⟩
      let b' : {x : α // Q' x} := ⟨(τ₀ a₀).1, Or.inl (τ₀ a₀).2⟩
      let τ₁ : Equiv.Perm {x : α // Q' x} := Equiv.swap z' b' * base
      have hbase_q : ∀ u : {x : α // Q x},
          base ⟨u.1, Or.inl u.2⟩ = ⟨(τ₀ u).1, Or.inl (τ₀ u).2⟩ := fun u ↦ by simp [base, u.2]
      have hτ₁_a : τ₁ a' = z' := by
        change Equiv.swap z' b' (base a') = z'; rw [hbase_q a₀, Equiv.swap_apply_right]
      have hτ₁_z : τ₁ z' = b' := by
        have hbz : base z' = z' := Subtype.ext (by dsimp only [base, z']; simp [hz])
        change Equiv.swap z' b' (base z') = b'; rw [hbz, Equiv.swap_apply_left]
      have hτ₁_other : ∀ u : {x : α // Q x}, u ≠ a₀ →
          τ₁ ⟨u.1, Or.inl u.2⟩ = ⟨(τ₀ u).1, Or.inl (τ₀ u).2⟩ := fun u hne ↦ by
        change Equiv.swap z' b' (base ⟨u.1, Or.inl u.2⟩) = _; rw [hbase_q u]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ by
            have hval : (τ₀ u).1 = z := congrArg (fun w : {x : α // Q' x} ↦ w.1) h
            exact hz (hval ▸ (τ₀ u).2))
          (fun h ↦ hne (τ₀.injective (Subtype.ext (congrArg (fun w : {x : α // Q' x} ↦ w.1) h))))
      have hfr₁ : ∀ u : {x : α // Q x},
          firstReturnPerm τ₁ (fun w ↦ Q w.1) ⟨⟨u.1, Or.inl u.2⟩, u.2⟩ =
            ⟨⟨(τ₀ u).1, Or.inl (τ₀ u).2⟩, (τ₀ u).2⟩ := fun u ↦ by
        by_cases hu : u = a₀
        · subst hu; refine (firstReturnPerm_apply_iff τ₁ (fun w ↦ Q w.1) _ _).mpr ⟨2, by decide,
            by rw [sq, Equiv.Perm.mul_apply, hτ₁_a, hτ₁_z], fun j hj1 hj2 ↦ by
              have hj : j = 1 := by omega
              rw [hj, pow_one, hτ₁_a]; exact hz⟩
        · exact (firstReturnPerm_apply_iff τ₁ (fun w ↦ Q w.1) _ _).mpr
            ⟨1, Nat.one_pos, by rw [pow_one, hτ₁_other u hu], fun j hj1 hj2 ↦ by omega⟩
      have hsc₁ : IsSingleCyclePerm τ₁ := by
        have hall_a : ∀ w : {x : α // Q' x}, τ₁.SameCycle a' w := by
          rintro ⟨x, hx | rfl⟩
          · obtain ⟨m, hm⟩ := (hτ₀ a₀ ⟨x, hx⟩).exists_nat_pow_eq
            suffices ∀ k : ℕ, τ₁.SameCycle a' ⟨((τ₀ ^ k) a₀).1, Or.inl ((τ₀ ^ k) a₀).2⟩ by
              have h := this m; rwa [hm] at h
            intro k; induction k with
            | zero => exact Equiv.Perm.SameCycle.rfl
            | succ k ihk =>
              rw [pow_succ', Equiv.Perm.mul_apply]; refine ihk.trans ?_
              by_cases hu : (τ₀ ^ k) a₀ = a₀
              · rw [hu]
                exact ⟨(2 : ℕ), by rw [zpow_natCast, sq, Equiv.Perm.mul_apply, hτ₁_a, hτ₁_z]⟩
              · exact ⟨1, by rw [zpow_one]; exact hτ₁_other _ hu⟩
          · exact ⟨1, by rw [zpow_one]; exact hτ₁_a⟩
        exact fun w₁ w₂ ↦ (hall_a w₁).symm.trans (hall_a w₂)
      have hcard' : Nat.card {x : α // ¬ Q' x} = n := by
        let eCompl : {x : α // ¬ Q' x} ⊕ Unit ≃ {x : α // ¬ Q x} :=
          { toFun := Sum.elim (fun ⟨x, hx⟩ ↦ ⟨x, fun hq ↦ hx (Or.inl hq)⟩) (fun _ ↦ ⟨z, hz⟩)
            invFun := fun ⟨x, hnq⟩ ↦
              if hxz : x = z then Sum.inr () else Sum.inl ⟨x, fun hq' ↦ hq'.elim hnq hxz⟩
            left_inv := by
              rintro (⟨x, hx⟩ | ⟨⟩)
              · have hxz : x ≠ z := fun h ↦ hx (Or.inr h); simp [hxz]
              · simp
            right_inv := fun ⟨x, _⟩ ↦ by by_cases hxz : x = z <;> simp [hxz] }
        have hc := Nat.card_congr eCompl
        rw [Nat.card_sum, Nat.card_unique (α := Unit)] at hc; omega
      obtain ⟨σ, hσ_sc, hσ_fr⟩ := ih Q' ⟨a'⟩ τ₁ hsc₁ hcard'
      refine ⟨σ, hσ_sc, Equiv.ext fun u ↦ ?_⟩
      apply (firstReturnPerm_trans σ (fun x (hx : Q x) ↦ (Or.inl hx : Q' x)) u (τ₀ u)).mp
      rw [hσ_fr]; exact hfr₁ u

end FirstReturnPerm

/-- Equivalence between `G₀.Dart` and `G.Dart` elements whose endpoints are adjacent in `G₀`. -/
def dartSubgraphEquiv {V : Type*} {G₀ G : SimpleGraph V} (hle : G₀ ≤ G) :
    G₀.Dart ≃ {d : G.Dart // G₀.Adj d.fst d.snd} where
  toFun d := ⟨Dart.ofLE hle d, d.adj⟩
  invFun d := ⟨d.1.toProd, d.2⟩
  left_inv _ := Dart.ext _ _ rfl
  right_inv _ := Subtype.ext (Dart.ext _ _ rfl)

lemma dartSubgraphEquiv_def {V : Type*} {G₀ G : SimpleGraph V} (hle : G₀ ≤ G) (d : G₀.Dart) :
    dartSubgraphEquiv hle d = ⟨Dart.ofLE hle d, d.adj⟩ := rfl

@[simp, grind =] lemma dartSubgraphEquiv_apply_val {V : Type*} {G₀ G : SimpleGraph V}
    (hle : G₀ ≤ G) (d : G₀.Dart) : (dartSubgraphEquiv hle d).1 = Dart.ofLE hle d := rfl

@[simp, grind =] lemma dartSubgraphEquiv_symm_toProd {V : Type*} {G₀ G : SimpleGraph V}
    (hle : G₀ ≤ G) (d : {d : G.Dart // G₀.Adj d.fst d.snd}) :
    ((dartSubgraphEquiv hle).symm d).toProd = d.1.toProd := rfl

/-- Canonical induced rotation system on a spanning subgraph `G₀ ≤ G` of a finite graph, mapping
each dart `d : G₀.Dart` to the first positive `R.rot`-iterate of `Dart.ofLE hle d` whose endpoints
are adjacent in `G₀`. -/
noncomputable def RotationScheme.restrictSubgraph {V : Type*} [Finite V] {G₀ G : SimpleGraph V}
    (hle : G₀ ≤ G) (R : G.RotationScheme) : G₀.RotationScheme :=
  let hexF : ∀ (σ : Equiv.Perm G.Dart) (d : G₀.Dart),
      ∃ k : ℕ, 0 < k ∧ G₀.Adj ((σ ^ k) (Dart.ofLE hle d)).fst ((σ ^ k) (Dart.ofLE hle d)).snd :=
    fun σ d ↦ ⟨orderOf σ, orderOf_pos σ, by rw [pow_orderOf_eq_one]; exact d.adj⟩
  let fwd : G₀.Dart → G₀.Dart := fun d ↦
    ⟨((R.rot ^ @Nat.find _ (Classical.decPred _) (hexF R.rot d)) (Dart.ofLE hle d)).toProd,
      (@Nat.find_spec _ (Classical.decPred _) (hexF R.rot d)).2⟩
  let bwd : G₀.Dart → G₀.Dart := fun d ↦
    ⟨((R.rot⁻¹ ^ @Nat.find _ (Classical.decPred _) (hexF R.rot⁻¹ d)) (Dart.ofLE hle d)).toProd,
      (@Nat.find_spec _ (Classical.decPred _) (hexF R.rot⁻¹ d)).2⟩
  have hli : Function.LeftInverse bwd fwd := fun d ↦ by
    let subPerm := firstReturnPerm R.rot (fun x : G.Dart ↦ G₀.Adj x.fst x.snd)
    have hfr : ∀ (σ : Equiv.Perm G.Dart) (x : G₀.Dart),
        (⟨((σ ^ @Nat.find _ (Classical.decPred _) (hexF σ x)) (Dart.ofLE hle x)).toProd,
          (@Nat.find_spec _ (Classical.decPred _) (hexF σ x)).2⟩ : G₀.Dart) =
          (dartSubgraphEquiv hle).symm
            (firstReturnPerm σ (fun y : G.Dart ↦ G₀.Adj y.fst y.snd)
              (dartSubgraphEquiv hle x)) := fun σ x ↦ by
      apply Dart.ext; change ((σ ^ @Nat.find _ (Classical.decPred _) (hexF σ x)) _).toProd =
        (firstReturnStep σ (fun y : G.Dart ↦ G₀.Adj y.fst y.snd)
          ⟨Dart.ofLE hle x, x.adj⟩).1.toProd
      simp only [firstReturnStep]
    dsimp only [fwd, bwd]; rw [hfr R.rot d, hfr R.rot⁻¹, Equiv.apply_symm_apply]
    exact (dartSubgraphEquiv hle).symm_apply_eq.mpr (subPerm.left_inv (dartSubgraphEquiv hle d))
  have hri : Function.RightInverse bwd fwd := fun d ↦ by
    let subPerm := firstReturnPerm R.rot (fun x : G.Dart ↦ G₀.Adj x.fst x.snd)
    have hfr : ∀ (σ : Equiv.Perm G.Dart) (x : G₀.Dart),
        (⟨((σ ^ @Nat.find _ (Classical.decPred _) (hexF σ x)) (Dart.ofLE hle x)).toProd,
          (@Nat.find_spec _ (Classical.decPred _) (hexF σ x)).2⟩ : G₀.Dart) =
          (dartSubgraphEquiv hle).symm
            (firstReturnPerm σ (fun y : G.Dart ↦ G₀.Adj y.fst y.snd)
              (dartSubgraphEquiv hle x)) := fun σ x ↦ by
      apply Dart.ext; change ((σ ^ @Nat.find _ (Classical.decPred _) (hexF σ x)) _).toProd =
        (firstReturnStep σ (fun y : G.Dart ↦ G₀.Adj y.fst y.snd)
          ⟨Dart.ofLE hle x, x.adj⟩).1.toProd
      simp only [firstReturnStep]
    dsimp only [fwd, bwd]; rw [hfr R.rot⁻¹ d, hfr R.rot, Equiv.apply_symm_apply]
    exact (dartSubgraphEquiv hle).symm_apply_eq.mpr (subPerm.right_inv (dartSubgraphEquiv hle d))
  { rot := ⟨fwd, bwd, hli, hri⟩
    fst_rot := fun d ↦ by
      change ((R.rot ^ @Nat.find _ (Classical.decPred _) (hexF R.rot d))
        (Dart.ofLE hle d)).fst = d.fst
      generalize @Nat.find _ (Classical.decPred _) (hexF R.rot d) = k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, R.fst_rot, ih]
    sameCycle_of_fst_eq := fun {d₁ d₂} hfst ↦ by
      let subPerm := firstReturnPerm R.rot (fun x : G.Dart ↦ G₀.Adj x.fst x.snd)
      let e := dartSubgraphEquiv hle
      obtain ⟨k, hk⟩ := firstReturnPerm_sameCycle R.rot _
        (R.sameCycle_of_fst_eq (d₁ := (e d₁).1) (d₂ := (e d₂).1) hfst)
      refine ⟨k, ?_⟩
      have heq_perm : (⟨fwd, bwd, hli, hri⟩ : Equiv.Perm G₀.Dart) = e.symm.permCongr subPerm :=
        Equiv.ext fun x ↦ by
          apply Dart.ext
          change ((R.rot ^ @Nat.find _ (Classical.decPred _) (hexF R.rot x)) _).toProd =
            (firstReturnStep R.rot _ ⟨Dart.ofLE hle x, x.adj⟩).1.toProd
          simp only [firstReturnStep]
      have hpow : (e.symm.permCongr subPerm) ^ k = e.symm.permCongr (subPerm ^ k) :=
        (map_zpow (Equiv.permCongrHom e.symm) subPerm k).symm
      rw [heq_perm, hpow, Equiv.permCongr_apply, Equiv.symm_symm, hk]; rfl }

private lemma rot_restrictSubgraph_apply {V : Type*} [Finite V] {G₀ G : SimpleGraph V}
    (hle : G₀ ≤ G) (R : G.RotationScheme) (d : G₀.Dart) :
    (RotationScheme.restrictSubgraph hle R).rot d =
      (dartSubgraphEquiv hle).symm
        (firstReturnPerm R.rot (fun x : G.Dart ↦ G₀.Adj x.fst x.snd)
          (dartSubgraphEquiv hle d)) := by
  apply Dart.ext
  change ((R.rot ^ @Nat.find _ (Classical.decPred _) _) (Dart.ofLE hle d)).toProd =
    (firstReturnStep R.rot (fun x : G.Dart ↦ G₀.Adj x.fst x.snd)
      ⟨Dart.ofLE hle d, d.adj⟩).1.toProd
  simp only [firstReturnStep]

lemma RotationScheme.restrictSubgraph_def {V : Type*} [Finite V] {G₀ G : SimpleGraph V}
    (hle : G₀ ≤ G) (R : G.RotationScheme) (d : G₀.Dart)
    (hex : ∃ k : ℕ, 0 < k ∧
      G₀.Adj ((R.rot ^ k) (Dart.ofLE hle d)).fst ((R.rot ^ k) (Dart.ofLE hle d)).snd) :
    ((RotationScheme.restrictSubgraph hle R).rot d).toProd =
      ((R.rot ^ @Nat.find _ (Classical.decPred _) hex) (Dart.ofLE hle d)).toProd := by
  rw [rot_restrictSubgraph_apply]
  change (firstReturnStep R.rot (fun x : G.Dart ↦ G₀.Adj x.fst x.snd)
    ⟨Dart.ofLE hle d, d.adj⟩).1.toProd = _
  simp only [firstReturnStep]

/-- First-return characterization of `(RotationScheme.restrictSubgraph hle R).rot`:
`(RotationScheme.restrictSubgraph hle R).rot d` equals `d'` if and only if `Dart.ofLE hle d'` is
the first positive `R.rot`-iterate of `Dart.ofLE hle d` landing back in `G₀`. -/
theorem RotationScheme.rot_restrictSubgraph_eq_iff {V : Type*} [Finite V] {G₀ G : SimpleGraph V}
    (hle : G₀ ≤ G) (R : G.RotationScheme) (d d' : G₀.Dart) :
    (RotationScheme.restrictSubgraph hle R).rot d = d' ↔
      ∃ k : ℕ, 0 < k ∧ (R.rot ^ k) (Dart.ofLE hle d) = Dart.ofLE hle d' ∧
        ∀ j : ℕ, 0 < j → j < k → ¬ G₀.Adj ((R.rot ^ j) (Dart.ofLE hle d)).fst
          ((R.rot ^ j) (Dart.ofLE hle d)).snd := by
  rw [rot_restrictSubgraph_apply, (dartSubgraphEquiv hle).symm_apply_eq]
  exact firstReturnPerm_apply_iff R.rot (fun x : G.Dart ↦ G₀.Adj x.fst x.snd) _ _

@[simp, grind =] theorem RotationScheme.restrictSubgraph_refl {V : Type*} [Finite V]
    {G : SimpleGraph V} (R : G.RotationScheme) :
    RotationScheme.restrictSubgraph (le_rfl : G ≤ G) R = R := by
  ext d : 2
  exact (RotationScheme.rot_restrictSubgraph_eq_iff le_rfl R d (R.rot d)).mpr
    ⟨1, Nat.one_pos, pow_one R.rot ▸ rfl, fun j hj1 hj2 ↦ by omega⟩

/-- Transitivity of spanning-subgraph restriction along `G₀ ≤ G₁ ≤ G₂`. -/
@[simp, grind =] theorem RotationScheme.restrictSubgraph_trans {V : Type*} [Finite V]
    {G₀ G₁ G₂ : SimpleGraph V} (h₀₁ : G₀ ≤ G₁) (h₁₂ : G₁ ≤ G₂) (R : G₂.RotationScheme) :
    RotationScheme.restrictSubgraph h₀₁ (RotationScheme.restrictSubgraph h₁₂ R) =
      RotationScheme.restrictSubgraph (h₀₁.trans h₁₂) R := by
  apply SimpleGraph.RotationScheme.ext; apply Equiv.ext; intro d
  let d' := (RotationScheme.restrictSubgraph (h₀₁.trans h₁₂) R).rot d
  have hd' : firstReturnPerm R.rot (fun x : G₂.Dart ↦ G₀.Adj x.fst x.snd)
      (dartSubgraphEquiv (h₀₁.trans h₁₂) d) = dartSubgraphEquiv (h₀₁.trans h₁₂) d' := by
    obtain ⟨k, hk0, hkeq, hkmin⟩ :=
      (RotationScheme.rot_restrictSubgraph_eq_iff (h₀₁.trans h₁₂) R d d').mp rfl
    exact (firstReturnPerm_apply_iff R.rot _ _ _).mpr ⟨k, hk0, hkeq, hkmin⟩
  have htr := (firstReturnPerm_trans R.rot (fun x : G₂.Dart ↦ @h₀₁ x.fst x.snd)
    (dartSubgraphEquiv (h₀₁.trans h₁₂) d) (dartSubgraphEquiv (h₀₁.trans h₁₂) d')).mpr hd'
  obtain ⟨r, hr0, hreq, hrmin⟩ := (firstReturnPerm_apply_iff _ _ _ _).mp htr
  have hpow : ∀ m : ℕ,
      Dart.ofLE h₁₂ (((RotationScheme.restrictSubgraph h₁₂ R).rot ^ m) (Dart.ofLE h₀₁ d)) =
      (((firstReturnPerm R.rot (fun x : G₂.Dart ↦ G₁.Adj x.fst x.snd)) ^ m)
        ⟨Dart.ofLE (h₀₁.trans h₁₂) d, h₀₁ d.adj⟩).1 := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        rot_restrictSubgraph_apply]
      have harg :
          dartSubgraphEquiv h₁₂
            (((RotationScheme.restrictSubgraph h₁₂ R).rot ^ m) (Dart.ofLE h₀₁ d)) =
          ((firstReturnPerm R.rot (fun x : G₂.Dart ↦ G₁.Adj x.fst x.snd)) ^ m)
            ⟨Dart.ofLE (h₀₁.trans h₁₂) d, h₀₁ d.adj⟩ := Subtype.ext ihm
      rw [harg]; rfl
  refine (RotationScheme.rot_restrictSubgraph_eq_iff h₀₁
      (RotationScheme.restrictSubgraph h₁₂ R) d d').mpr
    ⟨r, hr0, Dart.ofLE_injective h₁₂ ((hpow r).trans (congrArg Subtype.val hreq)),
      fun j hj0 hjr ↦ ?_⟩
  have hfst : (((RotationScheme.restrictSubgraph h₁₂ R).rot ^ j) (Dart.ofLE h₀₁ d)).toProd.1 =
      (((firstReturnPerm R.rot _) ^ j) ⟨Dart.ofLE (h₀₁.trans h₁₂) d, h₀₁ d.adj⟩).1.toProd.1 :=
    congrArg (fun x : G₂.Dart ↦ x.toProd.1) (hpow j)
  have hsnd : (((RotationScheme.restrictSubgraph h₁₂ R).rot ^ j) (Dart.ofLE h₀₁ d)).toProd.2 =
      (((firstReturnPerm R.rot _) ^ j) ⟨Dart.ofLE (h₀₁.trans h₁₂) d, h₀₁ d.adj⟩).1.toProd.2 :=
    congrArg (fun x : G₂.Dart ↦ x.toProd.2) (hpow j)
  change ¬ G₀.Adj (((RotationScheme.restrictSubgraph h₁₂ R).rot ^ j) (Dart.ofLE h₀₁ d)).toProd.1
    (((RotationScheme.restrictSubgraph h₁₂ R).rot ^ j) (Dart.ofLE h₀₁ d)).toProd.2
  rw [hfst, hsnd]; exact hrmin j hj0 hjr

/-- Spanning-subgraph restriction commutes with global mirror reversal
`SimpleGraph.RotationScheme.rev`. -/
@[simp, grind =] theorem RotationScheme.restrictSubgraph_rev {V : Type*} [Finite V]
    {G₀ G : SimpleGraph V} (hle : G₀ ≤ G) (R : G.RotationScheme) :
    RotationScheme.restrictSubgraph hle R.rev = (RotationScheme.restrictSubgraph hle R).rev := by
  apply SimpleGraph.RotationScheme.ext; apply Equiv.ext; intro d
  rw [SimpleGraph.RotationScheme.rev_rot, Equiv.Perm.inv_def]
  symm
  rw [(RotationScheme.restrictSubgraph hle R).rot.symm_apply_eq, rot_restrictSubgraph_apply,
    rot_restrictSubgraph_apply, Equiv.apply_symm_apply, R.rev_rot]
  symm
  rw [(dartSubgraphEquiv hle).symm_apply_eq]
  have hinv : firstReturnPerm R.rot⁻¹ (fun x : G.Dart ↦ G₀.Adj x.fst x.snd) =
      (firstReturnPerm R.rot (fun x : G.Dart ↦ G₀.Adj x.fst x.snd))⁻¹ := rfl
  rw [hinv, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Equivariance of `RotationScheme.restrictSubgraph` under graph isomorphisms `φ₀ : G₀ ≃g H₀` and
`φ : G ≃g H` agreeing on vertices. -/
theorem Iso.mapRotationScheme_restrictSubgraph {V W : Type*} [Finite V] [Finite W]
    {G₀ G : SimpleGraph V} {H₀ H : SimpleGraph W} (hleG : G₀ ≤ G) (hleH : H₀ ≤ H)
    (φ₀ : G₀ ≃g H₀) (φ : G ≃g H) (hφ : ∀ v : V, φ₀ v = φ v) (R : G.RotationScheme) :
    φ₀.mapRotationScheme (RotationScheme.restrictSubgraph hleG R) =
      RotationScheme.restrictSubgraph hleH (φ.mapRotationScheme R) := by
  apply SimpleGraph.RotationScheme.ext; apply Equiv.ext; intro d
  let d₀ := φ₀.symm.dartEquiv d; let d₀' := (RotationScheme.restrictSubgraph hleG R).rot d₀
  have hlift : ∀ x : G₀.Dart, Dart.ofLE hleH (φ₀.dartEquiv x) = φ.dartEquiv (Dart.ofLE hleG x) :=
    fun x ↦ Dart.ext _ _ (Prod.ext (hφ x.fst) (hφ x.snd))
  have hd_eq : Dart.ofLE hleH d = φ.dartEquiv (Dart.ofLE hleG d₀) := by
    have h1 := hlift d₀; rwa [Iso.dartEquiv_symm_apply] at h1
  obtain ⟨k, hk0, hkeq, hkmin⟩ :=
    (RotationScheme.rot_restrictSubgraph_eq_iff hleG R d₀ d₀').mp rfl
  have hpow : ∀ m : ℕ, ((φ.mapRotationScheme R).rot ^ m) (Dart.ofLE hleH d) =
      φ.dartEquiv ((R.rot ^ m) (Dart.ofLE hleG d₀)) := fun m ↦ by
    induction m with
    | zero => exact hd_eq
    | succ m ihm =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihm,
        Iso.rot_mapRotationScheme_dartEquiv]
  symm; rw [Iso.rot_mapRotationScheme_apply]
  refine (RotationScheme.rot_restrictSubgraph_eq_iff hleH (φ.mapRotationScheme R)
      d (φ₀.dartEquiv d₀')).mpr
    ⟨k, hk0, (hpow k).trans (congrArg φ.dartEquiv hkeq |>.trans (hlift d₀').symm),
      fun j hj0 hjk ↦ ?_⟩
  rw [hpow j, SimpleGraph.Iso.dartEquiv_fst, SimpleGraph.Iso.dartEquiv_snd, ← hφ, ← hφ,
    φ₀.map_adj_iff]
  exact hkmin j hj0 hjk

/-- Restricting along single-edge deletion `G.deleteEdges_le {d₁.edge}` agrees with
`SimpleGraph.RotationScheme.deleteEdgeDart`. -/
theorem RotationScheme.restrictSubgraph_deleteEdges_singleton_dart {V : Type*} [Finite V]
    {G : SimpleGraph V} (R : G.RotationScheme) (d₁ : G.Dart) :
    RotationScheme.restrictSubgraph (G.deleteEdges_le {d₁.edge}) R = R.deleteEdgeDart d₁ := by
  classical
  apply SimpleGraph.RotationScheme.ext; apply Equiv.ext; intro d
  let d' := (R.deleteEdgeDart d₁).rot d
  have hrot_del : Dart.ofLE (G.deleteEdges_le {d₁.edge}) d' =
      Equiv.swap d₁.symm (R.rot d₁.symm)
        (Equiv.swap d₁ (R.rot d₁) (R.rot (Dart.ofLE (G.deleteEdges_le {d₁.edge}) d))) := by
    have hval := congrArg
      (fun p : Equiv.Perm (G.deleteEdges {d₁.edge}).Dart ↦
        (deleteEdgeDartEquiv G d₁.edge (p d.symm)).1)
      (R.facePerm_deleteEdgeDart_eq d₁).2.2.2
    have hd'_eq : d' = (R.deleteEdgeDart d₁).facePerm d.symm := by
      rw [SimpleGraph.RotationScheme.facePerm_apply, Dart.symm_symm]
    rw [← hd'_eq] at hval
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply] at hval
    have he_ds : (deleteEdgeDartEquiv G d₁.edge d.symm).1 =
        (Dart.ofLE (G.deleteEdges_le {d₁.edge}) d).symm := Dart.ext _ _ rfl
    exact hval.trans (by rw [he_ds, R.facePerm_apply, Dart.symm_symm])
  let x := Dart.ofLE (G.deleteEdges_le {d₁.edge}) d
  have hx_edge : x.edge ≠ d₁.edge := (deleteEdges_adj.mp d.adj).2
  have hx_ne1 : x ≠ d₁ := fun h ↦ hx_edge (congrArg Dart.edge h)
  have hx_ne2 : x ≠ d₁.symm := fun h ↦ hx_edge ((congrArg Dart.edge h).trans d₁.edge_symm)
  have hadj_iff : ∀ y : G.Dart, (G.deleteEdges {d₁.edge}).Adj y.fst y.snd ↔ y.edge ≠ d₁.edge :=
    fun y ↦ ⟨fun h ↦ (deleteEdges_adj.mp h).2, fun h ↦ deleteEdges_adj.mpr ⟨y.adj, h⟩⟩
  refine (RotationScheme.rot_restrictSubgraph_eq_iff (G.deleteEdges_le {d₁.edge}) R d d').mpr ?_
  by_cases h1 : R.rot x = d₁
  · have hne_s1 : R.rot d₁ ≠ d₁.symm := fun h ↦
      d₁.fst_ne_snd ((R.fst_rot d₁).symm.trans (congrArg (fun y : G.Dart ↦ y.fst) h))
    have hne_s2 : R.rot d₁ ≠ R.rot d₁.symm := fun h ↦
      d₁.fst_ne_snd ((R.fst_rot d₁).symm.trans
        ((congrArg (fun y : G.Dart ↦ y.fst) h).trans (R.fst_rot d₁.symm)))
    refine ⟨2, by decide, ?_, fun j hj1 hj2 ↦ ?_⟩
    · rw [sq, Equiv.Perm.mul_apply, h1, hrot_del, h1, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hne_s1 hne_s2]
    · have hj : j = 1 := by omega
      rw [hj, pow_one, h1, hadj_iff]; exact not_not.mpr rfl
  · by_cases h2 : R.rot x = d₁.symm
    · refine ⟨2, by decide, ?_, fun j hj1 hj2 ↦ ?_⟩
      · rw [sq, Equiv.Perm.mul_apply, h2, hrot_del,
          Equiv.swap_apply_of_ne_of_ne h1 (fun h ↦ hx_ne1 (R.rot.injective h)),
          h2, Equiv.swap_apply_left]
      · have hj : j = 1 := by omega
        rw [hj, pow_one, h2, hadj_iff]; exact not_not.mpr d₁.edge_symm
    · refine ⟨1, Nat.one_pos, ?_, fun j hj1 hj2 ↦ by omega⟩
      rw [pow_one, hrot_del,
        Equiv.swap_apply_of_ne_of_ne h1 (fun h ↦ hx_ne1 (R.rot.injective h)),
        Equiv.swap_apply_of_ne_of_ne h2 (fun h ↦ hx_ne2 (R.rot.injective h))]

private lemma deleteEdge_eq_dite_local {V : Type*} {G : SimpleGraph V}
    (R : G.RotationScheme) (e : Sym2 V) :
    R.deleteEdge e =
      @dite _ (∃ d : G.Dart, d.edge = e) (Classical.propDecidable _)
        (fun he ↦ (isoOfEq (by rw [he.choose_spec])).mapRotationScheme
          (R.deleteEdgeDart he.choose))
        (fun he ↦ (isoOfEq (by
          ext u v; simp only [deleteEdges_adj, Set.mem_singleton_iff, iff_self_and]
          intro hadj hse; exact he ⟨⟨(u, v), hadj⟩, hse⟩)).mapRotationScheme R) := rfl

/-- Restricting along single-edge deletion `G.deleteEdges_le {e}` agrees with
`SimpleGraph.RotationScheme.deleteEdge e` for every `e : Sym2 V`. -/
theorem RotationScheme.restrictSubgraph_deleteEdges_singleton {V : Type*} [Finite V]
    {G : SimpleGraph V} (R : G.RotationScheme) (e : Sym2 V) :
    RotationScheme.restrictSubgraph (G.deleteEdges_le {e}) R = R.deleteEdge e := by
  rw [deleteEdge_eq_dite_local]
  split_ifs with he
  · rw [← RotationScheme.restrictSubgraph_deleteEdges_singleton_dart R he.choose,
      Iso.mapRotationScheme_restrictSubgraph (G.deleteEdges_le {he.choose.edge})
        (G.deleteEdges_le {e}) _ SimpleGraph.Iso.refl (fun _ ↦ rfl), Iso.mapRotationScheme_refl]
  · have hEq : G = G.deleteEdges {e} := by
      ext u v; simp only [deleteEdges_adj, Set.mem_singleton_iff, iff_self_and]
      intro hadj hse; exact he ⟨⟨(u, v), hadj⟩, hse⟩
    have hiso := Iso.mapRotationScheme_restrictSubgraph le_rfl (G.deleteEdges_le {e})
      (isoOfEq hEq) SimpleGraph.Iso.refl (fun _ ↦ rfl) R
    rw [RotationScheme.restrictSubgraph_refl, Iso.mapRotationScheme_refl] at hiso; exact hiso.symm

/-- **Universal existence of completions**: every rotation system `R₀` on a spanning subgraph
`G₀ ≤ G` of a finite graph extends to at least one rotation system `R` on `G` whose restriction to
`G₀` equals `R₀`. -/
theorem RotationScheme.exists_restrictSubgraph_eq {V : Type*} [Finite V] {G₀ G : SimpleGraph V}
    (hle : G₀ ≤ G) (R₀ : G₀.RotationScheme) :
    ∃ R : G.RotationScheme, RotationScheme.restrictSubgraph hle R = R₀ := by
  let eFib (v : V) : {d : G₀.Dart // d.fst = v} ≃
      {x : {d : G.Dart // d.fst = v} // G₀.Adj x.1.fst x.1.snd} :=
    { toFun := fun ⟨d, hd⟩ ↦ ⟨⟨Dart.ofLE hle d, hd⟩, d.adj⟩
      invFun := fun ⟨⟨d, hd⟩, hadj⟩ ↦ ⟨⟨d.toProd, hadj⟩, hd⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Dart.ext _ _ rfl)
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext (Subtype.ext (Dart.ext _ _ rfl)) }
  have hex : ∀ v : V, ∃ s : {σ : Equiv.Perm {d : G.Dart // d.fst = v} // IsSingleCyclePerm σ},
      firstReturnPerm s.1 (fun x ↦ G₀.Adj x.1.fst x.1.snd) =
        (eFib v).permCongr (rotationSchemeFiberEquiv G₀ R₀ v).1 := fun v ↦ by
    obtain ⟨σ, hsc, hfr⟩ := exists_singleCyclePerm_firstReturn
      (fun x : {d : G.Dart // d.fst = v} ↦ G₀.Adj x.1.fst x.1.snd)
      ((eFib v).permCongr (rotationSchemeFiberEquiv G₀ R₀ v).1)
      ((isSingleCyclePerm_permCongr (eFib v)).mpr (rotationSchemeFiberEquiv G₀ R₀ v).2)
    exact ⟨⟨σ, hsc⟩, hfr⟩
  let f := fun v : V ↦ Classical.choose (hex v)
  have haux : ∀ (w : V) (y : {e : G.Dart // e.fst = w}),
      ((f y.1.fst).1 ⟨y.1, rfl⟩).1 = ((f w).1 y).1 := by rintro w ⟨_, rfl⟩; rfl
  let R : G.RotationScheme := (rotationSchemeFiberEquiv G).symm f
  refine ⟨R, SimpleGraph.RotationScheme.ext <| Equiv.ext fun d ↦ ?_⟩
  have hf_eq : firstReturnPerm (f d.fst).1 (fun x ↦ G₀.Adj x.1.fst x.1.snd)
      ⟨⟨Dart.ofLE hle d, rfl⟩, d.adj⟩ =
        ⟨⟨Dart.ofLE hle (R₀.rot d), R₀.fst_rot d⟩, (R₀.rot d).adj⟩ := by
    rw [Classical.choose_spec (hex d.fst), Equiv.permCongr_apply]; rfl
  obtain ⟨k, hk0, hkeq, hkmin⟩ := (firstReturnPerm_apply_iff (f d.fst).1 _ _ _).mp hf_eq
  have hpow : ∀ m : ℕ, (R.rot ^ m) (Dart.ofLE hle d) =
      (((f d.fst).1 ^ m) ⟨Dart.ofLE hle d, rfl⟩).1 :=
    fun m ↦ by induction m with
    | zero => rfl
    | succ m ihm =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihm]
      exact haux d.fst (((f d.fst).1 ^ m) ⟨Dart.ofLE hle d, rfl⟩)
  exact (RotationScheme.rot_restrictSubgraph_eq_iff hle R d (R₀.rot d)).mpr
    ⟨k, hk0, (hpow k).trans (congrArg Subtype.val hkeq),
      fun j hj0 hjk ↦ (hpow j).symm ▸ hkmin j hj0 hjk⟩

/-- At a vertex `v` whose `G`-incident edges all belong to `G₀`, `R.rot` and
`(RotationScheme.restrictSubgraph hle R).rot` agree on every outgoing dart at `v`. -/
theorem RotationScheme.rot_restrictSubgraph_of_adj_imp {V : Type*} [Finite V]
    {G₀ G : SimpleGraph V} (hle : G₀ ≤ G) (R : G.RotationScheme) {v : V}
    (hsat : ∀ w : V, G.Adj v w → G₀.Adj v w) {d : G₀.Dart} (hd : d.fst = v) :
    Dart.ofLE hle ((RotationScheme.restrictSubgraph hle R).rot d) = R.rot (Dart.ofLE hle d) := by
  have hfst : (R.rot (Dart.ofLE hle d)).fst = v := (R.fst_rot _).trans hd
  let d' : G₀.Dart := ⟨(R.rot (Dart.ofLE hle d)).toProd,
    hfst ▸ hsat _ (hfst ▸ (R.rot (Dart.ofLE hle d)).adj)⟩
  have heq : (RotationScheme.restrictSubgraph hle R).rot d = d' :=
    (RotationScheme.rot_restrictSubgraph_eq_iff hle R d d').mpr
      ⟨1, Nat.one_pos, pow_one R.rot ▸ Dart.ext _ _ rfl, fun j hj1 hj2 ↦ by omega⟩
  rw [heq]; exact Dart.ext _ _ rfl

/-- If `RotationScheme.restrictSubgraph hle R = R₀` and `v` has all its `G`-incident edges in `G₀`,
then `R.rot` agrees with `R₀.rot` on all outgoing darts at `v`. -/
theorem RotationScheme.rot_eq_of_restrictSubgraph_eq {V : Type*} [Finite V]
    {G₀ G : SimpleGraph V} {hle : G₀ ≤ G} {R : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR : RotationScheme.restrictSubgraph hle R = R₀) {v : V}
    (hsat : ∀ w : V, G.Adj v w → G₀.Adj v w) {d : G₀.Dart} (hd : d.fst = v) :
    R.rot (Dart.ofLE hle d) = Dart.ofLE hle (R₀.rot d) := by
  rw [← hR, RotationScheme.rot_restrictSubgraph_of_adj_imp hle R hsat hd]

/-- Vertex-saturation invariance of `RotationScheme.vertexString`: if all `G`-edges incident to
`v : Fin n` belong to `G₀`, every completion `R` of `R₀`
(`RotationScheme.restrictSubgraph hle R = R₀`) has
`RotationScheme.vertexString R v = RotationScheme.vertexString R₀ v`. -/
theorem RotationScheme.vertexString_eq_of_restrictSubgraph_eq {n : ℕ}
    {G₀ G : SimpleGraph (Fin n)} {hle : G₀ ≤ G} {R : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR : RotationScheme.restrictSubgraph hle R = R₀) {v : Fin n}
    (hsat : ∀ w : Fin n, G.Adj v w → G₀.Adj v w) :
    RotationScheme.vertexString R v = RotationScheme.vertexString R₀ v := by
  classical
  have hfs : G.neighborFinset v = G₀.neighborFinset v := by
    ext w; simp only [mem_neighborFinset]; exact ⟨hsat w, fun h ↦ hle h⟩
  have hdeg : G.degree v = G₀.degree v := by
    rw [← G.card_neighborFinset_eq_degree, ← G₀.card_neighborFinset_eq_degree, hfs]
  rw [RotationScheme.vertexString_eq_neighborFinset, RotationScheme.vertexString_eq_neighborFinset]
  by_cases hne : (G₀.neighborFinset v).Nonempty
  · have hneG : (G.neighborFinset v).Nonempty := hfs ▸ hne
    simp only [hneG, hne, ↓reduceDIte, hdeg]
    let d₀ : G₀.Dart := ⟨(v, (G₀.neighborFinset v).min' hne),
      (G₀.mem_neighborFinset v _).mp (Finset.min'_mem _ hne)⟩
    have hdG : (⟨(v, (G.neighborFinset v).min' hneG),
        (G.mem_neighborFinset v _).mp (Finset.min'_mem _ hneG)⟩ : G.Dart) = Dart.ofLE hle d₀ :=
      Dart.ext _ _ (Prod.ext rfl (le_antisymm
        (Finset.min'_le _ _ (by rw [hfs]; exact Finset.min'_mem _ hne))
        (Finset.min'_le _ _ (by rw [← hfs]; exact Finset.min'_mem _ hneG))))
    have hpow : ∀ k : ℕ, (R.rot ^ k) (Dart.ofLE hle d₀) = Dart.ofLE hle ((R₀.rot ^ k) d₀) :=
      fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          have hfst : ((R₀.rot ^ k) d₀).fst = v := by
            clear ih; induction k with
            | zero => rfl
            | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, R₀.fst_rot, ihm]
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
            RotationScheme.rot_eq_of_restrictSubgraph_eq hR hsat hfst]
    refine List.map_congr_left fun k _ ↦ ?_; rw [hdG, hpow k, Dart.ofLE_snd]
  · have hneG : ¬ (G.neighborFinset v).Nonempty := hfs ▸ hne
    simp only [hneG, hne, ↓reduceDIte]

/-- Vertex-saturation invariance of the reversed vertex string
`RotationScheme.vertexString R.rev v`. -/
theorem RotationScheme.vertexString_rev_eq_of_restrictSubgraph_eq {n : ℕ}
    {G₀ G : SimpleGraph (Fin n)} {hle : G₀ ≤ G} {R : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR : RotationScheme.restrictSubgraph hle R = R₀) {v : Fin n}
    (hsat : ∀ w : Fin n, G.Adj v w → G₀.Adj v w) :
    RotationScheme.vertexString R.rev v = RotationScheme.vertexString R₀.rev v :=
  RotationScheme.vertexString_eq_of_restrictSubgraph_eq
    ((RotationScheme.restrictSubgraph_rev hle R).trans
      (congrArg SimpleGraph.RotationScheme.rev hR)) hsat

/-- Under a planned edge-insertion schedule `t : G.edgeSet → ℕ`, if at iteration `T` all edges `e`
with `t e < T` have already been embedded in `G₀ ≤ G` and every `G`-edge incident to `v` has
`t e < T`, then every `G`-neighbor of `v` is already adjacent to `v` in `G₀`. -/
theorem adj_subgraph_of_schedule_lt {V : Type*} {G₀ G : SimpleGraph V} {t : G.edgeSet → ℕ}
    {T : ℕ} (hsched : ∀ e : G.edgeSet, t e < T → e.1 ∈ G₀.edgeSet) {v : V}
    (hv : ∀ e : G.edgeSet, v ∈ e.1 → t e < T) :
    ∀ w : V, G.Adj v w → G₀.Adj v w := fun w hadj ↦
  hsched ⟨s(v, w), hadj⟩ (hv ⟨s(v, w), hadj⟩ (Sym2.mem_mk_left v w))

/-- Under a planned edge-insertion schedule `t : G.edgeSet → ℕ`, once iteration `T` exceeds `t e`
for every `G`-edge incident to `v : Fin n` and all edges with `t e < T` lie in `G₀ ≤ G`, both
`RotationScheme.vertexString R v` and `RotationScheme.vertexString R.rev v` are uniquely determined
by `R₀` across all completions `R` (`RotationScheme.restrictSubgraph hle R = R₀`). -/
theorem RotationScheme.vertexString_eq_of_schedule_lt {n : ℕ} {G₀ G : SimpleGraph (Fin n)}
    {hle : G₀ ≤ G} {t : G.edgeSet → ℕ} {T : ℕ}
    (hsched : ∀ e : G.edgeSet, t e < T → e.1 ∈ G₀.edgeSet) {v : Fin n}
    (hv : ∀ e : G.edgeSet, v ∈ e.1 → t e < T) {R : G.RotationScheme} {R₀ : G₀.RotationScheme}
    (hR : RotationScheme.restrictSubgraph hle R = R₀) :
    RotationScheme.vertexString R v = RotationScheme.vertexString R₀ v ∧
      RotationScheme.vertexString R.rev v = RotationScheme.vertexString R₀.rev v :=
  ⟨RotationScheme.vertexString_eq_of_restrictSubgraph_eq hR
      (adj_subgraph_of_schedule_lt hsched hv),
    RotationScheme.vertexString_rev_eq_of_restrictSubgraph_eq hR
      (adj_subgraph_of_schedule_lt hsched hv)⟩

end SubgraphRestriction

end Papers.arxiv_2408_16512



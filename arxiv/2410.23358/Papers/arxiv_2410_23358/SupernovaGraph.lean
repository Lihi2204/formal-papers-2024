module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Boalch, "Counting the fission trees
   and nonabelian Hodge graphs (untwisted case)", arXiv:2410.23358,
   https://arxiv.org/abs/2410.23358, DOI: https://doi.org/10.1016/j.geomphys.2025.105512.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_23358.FissionGraph

/-!
# Supernova Graphs, Core Uniqueness, and Higher-Multiplicity Enumeration

This module formalizes supernova multigraphs, inverse tree reconstruction from ultrametric
fission graphs, and the higher-multiplicity bijection (`k ≥ 2`) from §1.2 (`lines 341–385`),
§3 Remark 6 (`lines 1120–1129`), and §4 Proposition 7 (`lines 1153–1190`) of Philip Boalch,
*Counting the fission trees and nonabelian Hodge graphs* (`arXiv:2410.23358v3`):

1. **Supernova multigraphs (`supernovaGraphOfCore`, `supernovaGraphOfEquipped`)**: attaching a
   path leg of length $l_i \ge 0$ to each core vertex $i \in V(\Gamma)$, preserving connectedness
   and maximum edge multiplicity $\ge 1$, with $|V(\widehat{\Gamma}(\mathbf{l}))| = |V(\Gamma)| +
   \sum_i l_i$.
2. **Realized fission graphs & tree uniqueness (`iso_of_fissionGraphOfTree_iso_on_leaves`,
   `iso_of_fissionGraphOfTree_iso`)**: recovering fission tree isomorphisms from ultrametric
   fission graph isomorphisms on leaves.
3. **Core uniqueness (`IsCoreVertex`) & Proposition 7**: for $k \ge 2$, the core vertices of a
   supernova graph are intrinsically characterized as vertices incident to an edge of multiplicity
   $\ge 2$ or adjacent to both endpoints of such an edge, yielding an isomorphism-class bijection
   between rank-$n$ equipped fission graphs of maximum edge multiplicity $k$ and $n$-node
   supernova graphs of maximum edge multiplicity $k$.
-/

@[expose] public section

namespace Papers.arxiv_2410_23358

/-! ### Supernova multigraph construction (§1.2 `\label{defn: supernova}` & §4) -/

/-- Vertex type of the supernova multigraph $\widehat{\Gamma}(\mathbf{l})$: pairs `(i, m)`
with `i : G.V` and `0 ≤ m ≤ legLen i`, where `m = 0` is the core vertex `i` and `m > 0`
are the `legLen i` attached leg vertices. -/
abbrev SupernovaV (G : FissionGraph) (legLen : G.V → ℕ) : Type :=
  Σ i : G.V, Fin (legLen i + 1)

/-- Edge multiplicity of the supernova multigraph $\widehat{\Gamma}(\mathbf{l})$: $1$ along
consecutive vertices of each attached leg, $m_\Gamma(i, j)$ between core vertices $(i, 0)$
and $(j, 0)$, and $0$ otherwise. -/
noncomputable def supernovaMult (G : FissionGraph) (legLen : G.V → ℕ)
    (x y : SupernovaV G legLen) : ℕ := by
  classical
  exact if x.1 = y.1 then
    if x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val then 1 else 0
  else
    if x.2.val = 0 ∧ y.2.val = 0 then G.mult x.1 y.1 else 0

theorem supernovaMult_def (G : FissionGraph) [DecidableEq G.V] (legLen : G.V → ℕ)
    (x y : SupernovaV G legLen) :
    supernovaMult G legLen x y =
      if x.1 = y.1 then
        if x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val then 1 else 0
      else
        if x.2.val = 0 ∧ y.2.val = 0 then G.mult x.1 y.1 else 0 := by
  classical
  unfold supernovaMult
  split_ifs <;> rfl

/-- Symmetry of `supernovaMult`. -/
theorem supernovaMult_symm (G : FissionGraph) (legLen : G.V → ℕ)
    (x y : SupernovaV G legLen) :
    supernovaMult G legLen x y = supernovaMult G legLen y x := by
  classical
  unfold supernovaMult
  split_ifs <;> grind [G.symm]

/-- Looplessness of `supernovaMult`. -/
theorem supernovaMult_loopless (G : FissionGraph) (legLen : G.V → ℕ)
    (x : SupernovaV G legLen) :
    supernovaMult G legLen x x = 0 := by
  classical
  unfold supernovaMult
  simp

/-- Supernova multigraph $\widehat{\Gamma}(\mathbf{l})$ obtained from a core fission graph
`G` by attaching a path leg of length `legLen i` to each core vertex `i : G.V`
(`counting.tex:365–385`, `1153–1169`). -/
noncomputable abbrev supernovaGraphOfCore (G : FissionGraph) (legLen : G.V → ℕ) :
    FissionGraph where
  V := SupernovaV G legLen
  finiteV := inferInstance
  mult := supernovaMult G legLen
  symm := supernovaMult_symm G legLen
  loopless := supernovaMult_loopless G legLen

/-- Total number of vertices of $\widehat{\Gamma}(\mathbf{l})$ equals
$|V(\Gamma)| + \sum_{i \in V(\Gamma)} l_i$. -/
theorem card_supernovaGraphOfCore_V (G : FissionGraph) (legLen : G.V → ℕ) [Fintype G.V] :
    Fintype.card (supernovaGraphOfCore G legLen).V =
      Fintype.card G.V + ∑ i : G.V, legLen i := by
  change Fintype.card (Σ i : G.V, Fin (legLen i + 1)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, add_comm]

/-- Attaching legs to a connected core fission graph yields a connected supernova graph. -/
theorem isConnected_supernovaGraphOfCore (G : FissionGraph) (legLen : G.V → ℕ)
    (hc : G.IsConnected) : (supernovaGraphOfCore G legLen).IsConnected := by
  classical
  rcases hc with ⟨⟨i₀⟩, hconn⟩
  let _ : Nonempty (supernovaGraphOfCore G legLen).V := ⟨⟨i₀, ⟨0, Nat.succ_pos _⟩⟩⟩
  refine ⟨⟨⟨i₀, ⟨0, Nat.succ_pos _⟩⟩⟩, SimpleGraph.Connected.mk fun x y ↦ ?_⟩
  let S := supernovaGraphOfCore G legLen
  have hleg : ∀ (i : G.V) (m : ℕ) (hm : m < legLen i + 1),
      S.supportSimpleGraph.Reachable ⟨i, ⟨0, Nat.succ_pos _⟩⟩ ⟨i, ⟨m, hm⟩⟩ := by
    intro i m
    induction m with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have hm' : m < legLen i + 1 := Nat.lt_of_succ_lt hm
      refine (ih hm').trans (SimpleGraph.Adj.reachable ?_)
      change 0 < supernovaMult G legLen ⟨i, ⟨m, hm'⟩⟩ ⟨i, ⟨m + 1, hm⟩⟩
      unfold supernovaMult
      simp
  have hcore : ∀ i j : G.V,
      S.supportSimpleGraph.Reachable ⟨i, ⟨0, Nat.succ_pos _⟩⟩ ⟨j, ⟨0, Nat.succ_pos _⟩⟩ := by
    intro i j
    obtain ⟨w⟩ := hconn i j
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w hadj _ ih =>
      refine (SimpleGraph.Adj.reachable ?_).trans ih
      change 0 < supernovaMult G legLen ⟨u, ⟨0, Nat.succ_pos _⟩⟩ ⟨v, ⟨0, Nat.succ_pos _⟩⟩
      have huv : u ≠ v := G.supportSimpleGraph.ne_of_adj hadj
      unfold supernovaMult
      simp only [huv, ↓reduceIte, and_self]
      exact hadj
  exact (hleg x.1 x.2.val x.2.isLt).symm.trans ((hcore x.1 y.1).trans (hleg y.1 y.2.val y.2.isLt))

/-- If `G.maxMult ≥ 1`, attaching legs does not change the maximum edge multiplicity. -/
theorem maxMult_supernovaGraphOfCore_of_one_le (G : FissionGraph) (legLen : G.V → ℕ)
    (hmax : 1 ≤ G.maxMult) : (supernovaGraphOfCore G legLen).maxMult = G.maxMult := by
  classical
  apply le_antisymm
  · rw [FissionGraph.maxMult_le_iff]
    intro x y
    change supernovaMult G legLen x y ≤ G.maxMult
    unfold supernovaMult
    by_cases h1 : x.1 = y.1
    · simp only [h1, ↓reduceIte]
      split_ifs
      · exact hmax
      · exact Nat.zero_le _
    · simp only [h1, ↓reduceIte]
      split_ifs
      · exact G.mult_le_maxMult _ _
      · exact Nat.zero_le _
  · rw [FissionGraph.maxMult_le_iff]
    intro u v
    have h := (supernovaGraphOfCore G legLen).mult_le_maxMult
      ⟨u, ⟨0, Nat.succ_pos _⟩⟩ ⟨v, ⟨0, Nat.succ_pos _⟩⟩
    by_cases huv : u = v
    · subst huv; rw [G.loopless]; exact Nat.zero_le _
    · change supernovaMult G legLen ⟨u, ⟨0, Nat.succ_pos _⟩⟩ ⟨v, ⟨0, Nat.succ_pos _⟩⟩ ≤ _ at h
      unfold supernovaMult at h
      simpa [huv] using h

/-- Supernova graph associated to an equipped fission graph `(Γ, d)` by attaching legs of
length `l_i = d_i - 1` (`counting.tex:1164–1168`). -/
noncomputable abbrev supernovaGraphOfEquipped (E : EquippedFissionGraph) : FissionGraph :=
  supernovaGraphOfCore E.toFissionGraph (fun i ↦ (E.weight i : ℕ) - 1)

/-- The number of vertices of `supernovaGraphOfEquipped E` equals `E.rank`
(`counting.tex:1166–1168`). -/
theorem card_supernovaGraphOfEquipped_V (E : EquippedFissionGraph) :
    Nat.card (supernovaGraphOfEquipped E).V = E.rank := by
  let _ := Fintype.ofFinite E.V
  rw [Nat.card_eq_fintype_card, card_supernovaGraphOfCore_V, EquippedFissionGraph.rank_eq_sum]
  have h1 : ∀ i : E.V, 1 + ((E.weight i : ℕ) - 1) = (E.weight i : ℕ) := fun i ↦ by
    have hp := (E.weight i).pos; omega
  calc Fintype.card E.V + ∑ i : E.V, ((E.weight i : ℕ) - 1)
      = ∑ _ : E.V, 1 + ∑ i : E.V, ((E.weight i : ℕ) - 1) := by simp
    _ = ∑ i : E.V, (1 + ((E.weight i : ℕ) - 1)) := Finset.sum_add_distrib.symm
    _ = ∑ i : E.V, (E.weight i : ℕ) := Finset.sum_congr rfl fun i _ ↦ h1 i

/-! ### Realized fission graphs and inverse tree reconstruction (§1.2 & §3 Remark 6) -/

/-- A fission graph is *realized* if it is isomorphic to `fissionGraphOfTree T` for some
untwisted multiplicity-1 fission tree `T` of slope `≥ 2` (`counting.tex:341–348`). -/
def IsRealizedFissionGraph (G : FissionGraph) : Prop :=
  ∃ T : FissionTree, 2 ≤ T.slope ∧ Nonempty (G.Iso (fissionGraphOfTree T))

/-- A multigraph is a *supernova graph* if it is isomorphic to `supernovaGraphOfCore G legLen`
for a realized fission graph `G` and leg lengths `legLen : G.V → ℕ` (`counting.tex:365–375`). -/
def IsSupernovaGraph (S : FissionGraph) : Prop :=
  ∃ (G : FissionGraph) (legLen : G.V → ℕ),
    IsRealizedFissionGraph G ∧ Nonempty (S.Iso (supernovaGraphOfCore G legLen))

private theorem surjective_leafAncestor (T : FissionTree) (h : ℕ+) :
    Function.Surjective (leafAncestor T h) := by
  rcases h with ⟨hval, hp⟩
  induction hval with
  | zero => omega
  | succ hval ih =>
    cases hval with
    | zero => exact Function.surjective_id
    | succ hval =>
      intro y
      obtain ⟨z, hz⟩ := T.surjective_π ⟨hval + 1, Nat.succ_pos _⟩ y
      obtain ⟨i, hi⟩ := ih (Nat.succ_pos _) z
      refine ⟨i, ?_⟩
      have hle1 : (1 : ℕ+) ≤ ⟨hval + 1, Nat.succ_pos hval⟩ := Nat.succ_le_succ (Nat.zero_le _)
      have hstep := T.ancestor_step_right hle1 i
      exact hstep.trans ((congrArg (T.π ⟨hval + 1, Nat.succ_pos hval⟩) hi).trans hz)

/-- Exact maximum edge multiplicity of `fissionGraphOfTree T` is `T.slope - 1` when
`2 ≤ T.slope`. -/
theorem maxMult_fissionGraphOfTree_eq {T : FissionTree} (hs : 2 ≤ T.slope) :
    (fissionGraphOfTree T).maxMult = T.slope - 1 := by
  apply le_antisymm (maxMult_fissionGraphOfTree_le T)
  have hspos : 0 < T.slope := by omega
  have h2 : 2 ≤ Nat.card (T.J ⟨T.slope, hspos⟩) :=
    T.two_le_card_J_of_le_slope (le_refl _)
  let _ := T.finiteJ ⟨T.slope, hspos⟩
  let _ := Fintype.ofFinite (T.J ⟨T.slope, hspos⟩)
  rw [Nat.card_eq_fintype_card] at h2
  obtain ⟨y₁, y₂, hy12⟩ := Fintype.one_lt_card_iff.mp (Nat.lt_of_lt_of_le Nat.one_lt_two h2)
  obtain ⟨i, hi⟩ := surjective_leafAncestor T ⟨T.slope, hspos⟩ y₁
  obtain ⟨j, hj⟩ := surjective_leafAncestor T ⟨T.slope, hspos⟩ y₂
  have hij : i ≠ j := fun heq ↦ hy12 (hi.symm.trans ((congrArg _ heq).trans hj))
  have hnotle : ¬ branchHeight T i j ≤ T.slope := by
    rw [branchHeight_le_iff T i j T.slope hspos]
    exact fun h ↦ hy12 (hi.symm.trans (h.trans hj))
  have hle_succ := branchHeight_le_slope_succ T i j
  have hbh : branchHeight T i j = T.slope + 1 := by omega
  have hmult := (fissionGraphOfTree T).mult_le_maxMult i j
  change treeEdgeMult T i j ≤ (fissionGraphOfTree T).maxMult at hmult
  rw [treeEdgeMult_of_ne T hij, hbh] at hmult
  omega

/-- Strong uniqueness of fission tree up to isomorphism (§1.2 `counting.tex:341–348`):
any isomorphism `eG` of fission graphs lifts to a tree isomorphism `eT : T₁.Iso T₂`
restricting to `eG.equiv` at height `1`. -/
theorem iso_of_fissionGraphOfTree_iso_on_leaves {T₁ T₂ : FissionTree}
    (eG : (fissionGraphOfTree T₁).Iso (fissionGraphOfTree T₂)) :
    ∃ eT : T₁.Iso T₂, eT.levelEquiv 1 = eG.equiv := by
  let e : T₁.J 1 ≃ T₂.J 1 := eG.equiv
  have hequiv : ∀ h : ℕ+, ∀ i j : T₁.J 1,
      leafAncestor T₁ h i = leafAncestor T₁ h j ↔
        leafAncestor T₂ h (e i) = leafAncestor T₂ h (e j) := by
    intro h i j
    rcases h with ⟨_ | h', hp⟩
    · omega
    · cases h' with
      | zero =>
        change i = j ↔ e i = e j
        exact e.injective.eq_iff.symm
      | succ h'' =>
        by_cases hij : i = j
        · subst hij; simp
        · have hij' : e i ≠ e j := fun h' ↦ hij (e.injective h')
          have hm : treeEdgeMult T₂ (e i) (e j) = treeEdgeMult T₁ i j :=
            eG.mult_comm i j
          rw [treeEdgeMult_of_ne T₂ hij', treeEdgeMult_of_ne T₁ hij] at hm
          rw [← branchHeight_le_iff T₁ i j (h'' + 2) (by omega),
            ← branchHeight_le_iff T₂ (e i) (e j) (h'' + 2) (by omega)]
          omega
  refine ⟨
    { levelEquiv := fun h ↦
        { toFun := fun x ↦ leafAncestor T₂ h (e (Classical.choose
            (surjective_leafAncestor T₁ h x)))
          invFun := fun y ↦ leafAncestor T₁ h (e.symm (Classical.choose
            (surjective_leafAncestor T₂ h y)))
          left_inv := fun x ↦ by
            set i := Classical.choose (surjective_leafAncestor T₁ h x)
            have hi : leafAncestor T₁ h i = x :=
              Classical.choose_spec (surjective_leafAncestor T₁ h x)
            set y := leafAncestor T₂ h (e i)
            set j₂ := Classical.choose (surjective_leafAncestor T₂ h y)
            have hj₂ : leafAncestor T₂ h j₂ = y :=
              Classical.choose_spec (surjective_leafAncestor T₂ h y)
            have heq₂ : leafAncestor T₂ h (e (e.symm j₂)) = leafAncestor T₂ h (e i) := by
              rw [Equiv.apply_symm_apply]; exact hj₂
            exact ((hequiv h (e.symm j₂) i).mpr heq₂).trans hi
          right_inv := fun y ↦ by
            set j := Classical.choose (surjective_leafAncestor T₂ h y)
            have hj : leafAncestor T₂ h j = y :=
              Classical.choose_spec (surjective_leafAncestor T₂ h y)
            set x := leafAncestor T₁ h (e.symm j)
            set i₁ := Classical.choose (surjective_leafAncestor T₁ h x)
            have hi₁ : leafAncestor T₁ h i₁ = x :=
              Classical.choose_spec (surjective_leafAncestor T₁ h x)
            have heq₂ : leafAncestor T₂ h (e i₁) = leafAncestor T₂ h (e (e.symm j)) :=
              (hequiv h i₁ (e.symm j)).mp hi₁
            rw [Equiv.apply_symm_apply] at heq₂
            exact heq₂.trans hj }
      comm := fun h x ↦ by
        set i₁ := Classical.choose (surjective_leafAncestor T₁ h x)
        have hi₁ : leafAncestor T₁ h i₁ = x :=
          Classical.choose_spec (surjective_leafAncestor T₁ h x)
        set i₂ := Classical.choose (surjective_leafAncestor T₁ (h + 1) (T₁.π h x))
        have hi₂ : leafAncestor T₁ (h + 1) i₂ = T₁.π h x :=
          Classical.choose_spec (surjective_leafAncestor T₁ (h + 1) (T₁.π h x))
        have h1le : (1 : ℕ+) ≤ h := Subtype.mk_le_mk.mpr h.pos
        have hstep1 : leafAncestor T₁ (h + 1) i₁ = T₁.π h (leafAncestor T₁ h i₁) :=
          T₁.ancestor_step_right h1le i₁
        have hπ₁ : leafAncestor T₁ (h + 1) i₁ = T₁.π h x :=
          hstep1.trans (congrArg (T₁.π h) hi₁)
        have hsame₁ : leafAncestor T₁ (h + 1) i₂ = leafAncestor T₁ (h + 1) i₁ :=
          hi₂.trans hπ₁.symm
        have hsame₂ : leafAncestor T₂ (h + 1) (e i₂) = leafAncestor T₂ (h + 1) (e i₁) :=
          (hequiv (h + 1) i₂ i₁).mp hsame₁
        have hstep2 : leafAncestor T₂ (h + 1) (e i₁) = T₂.π h (leafAncestor T₂ h (e i₁)) :=
          T₂.ancestor_step_right h1le (e i₁)
        exact hsame₂.trans hstep2 }, ?_⟩
  ext x
  exact congrArg e (Classical.choose_spec (surjective_leafAncestor T₁ 1 x))

/-- **Uniqueness of fission tree up to isomorphism (§1.2 `counting.tex:341–348`)**:
if two fission trees `T₁, T₂` have isomorphic fission graphs, then `T₁` and `T₂`
are isomorphic (`Nonempty (T₁.Iso T₂)`). -/
theorem iso_of_fissionGraphOfTree_iso {T₁ T₂ : FissionTree}
    (eG : (fissionGraphOfTree T₁).Iso (fissionGraphOfTree T₂)) :
    Nonempty (T₁.Iso T₂) :=
  let ⟨eT, _⟩ := iso_of_fissionGraphOfTree_iso_on_leaves eG
  ⟨eT⟩

private theorem leafAncestor_expandLeavesTree (W : WeightedFissionTree) (k : ℕ)
    (i : W.J 1) (m : Fin (W.mult i)) :
    leafAncestor (expandLeavesTree W) ⟨k + 2, Nat.succ_pos _⟩ ⟨i, m⟩ =
      leafAncestor W.toFissionTree ⟨k + 1, Nat.succ_pos _⟩ i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1le1 : (1 : ℕ+) ≤ ⟨k + 2, Nat.succ_pos _⟩ := Nat.succ_le_succ (Nat.zero_le _)
    have h1le2 : (1 : ℕ+) ≤ ⟨k + 1, Nat.succ_pos _⟩ := Nat.succ_le_succ (Nat.zero_le _)
    have hstep1 : leafAncestor (expandLeavesTree W) ⟨k + 3, Nat.succ_pos _⟩ ⟨i, m⟩ =
        W.π ⟨k + 1, Nat.succ_pos _⟩
          (leafAncestor (expandLeavesTree W) ⟨k + 2, Nat.succ_pos _⟩ ⟨i, m⟩) :=
      (expandLeavesTree W).ancestor_step_right h1le1 ⟨i, m⟩
    have hstep2 : leafAncestor W.toFissionTree ⟨k + 2, Nat.succ_pos _⟩ i =
        W.π ⟨k + 1, Nat.succ_pos _⟩
          (leafAncestor W.toFissionTree ⟨k + 1, Nat.succ_pos _⟩ i) :=
      W.toFissionTree.ancestor_step_right h1le2 i
    exact hstep1.trans ((congrArg (W.π ⟨k + 1, Nat.succ_pos _⟩) ih).trans hstep2.symm)

private theorem branchHeight_expandLeavesTree_of_ne (W : WeightedFissionTree)
    {i₁ i₂ : W.J 1} (hi12 : i₁ ≠ i₂)
    (m₁ : Fin (W.mult i₁)) (m₂ : Fin (W.mult i₂)) :
    branchHeight (expandLeavesTree W) ⟨i₁, m₁⟩ ⟨i₂, m₂⟩ =
      branchHeight W.toFissionTree i₁ i₂ + 1 := by
  let p₁ : (expandLeavesTree W).J 1 := ⟨i₁, m₁⟩
  let p₂ : (expandLeavesTree W).J 1 := ⟨i₂, m₂⟩
  have hp12 : p₁ ≠ p₂ := fun h ↦ hi12 (congrArg Sigma.fst h)
  apply le_antisymm
  · have hpos := branchHeight_pos W.toFissionTree i₁ i₂
    rcases hb_eq : branchHeight W.toFissionTree i₁ i₂ with _ | k
    · omega
    · rw [branchHeight_le_iff (expandLeavesTree W) p₁ p₂ (k + 2) (by omega),
        leafAncestor_expandLeavesTree, leafAncestor_expandLeavesTree]
      exact (branchHeight_le_iff W.toFissionTree i₁ i₂ (k + 1) (by omega)).mp (by omega)
  · by_contra hlt
    push Not at hlt
    have h2 := two_le_branchHeight (expandLeavesTree W) hp12
    have hb := ancestor_branchHeight (expandLeavesTree W) p₁ p₂
    rcases hb_eq : branchHeight (expandLeavesTree W) p₁ p₂ with _ | _ | k
    · omega
    · omega
    · have hanc : leafAncestor (expandLeavesTree W) ⟨k + 2, Nat.succ_pos _⟩ p₁ =
          leafAncestor (expandLeavesTree W) ⟨k + 2, Nat.succ_pos _⟩ p₂ := by
        have hsub : (⟨branchHeight (expandLeavesTree W) p₁ p₂,
            branchHeight_pos (expandLeavesTree W) p₁ p₂⟩ : ℕ+) = ⟨k + 2, Nat.succ_pos _⟩ :=
          Subtype.ext hb_eq
        exact hsub ▸ hb
      rw [leafAncestor_expandLeavesTree, leafAncestor_expandLeavesTree] at hanc
      have hle_bh := (branchHeight_le_iff W.toFissionTree i₁ i₂ (k + 1) (by omega)).mpr hanc
      change branchHeight (expandLeavesTree W) p₁ p₂ < branchHeight W.toFissionTree i₁ i₂ + 1 at hlt
      omega

/-- **Uniqueness of equipped fission tree up to isomorphism (Remark 6, `counting.tex:1125–1128`)**:
if two equipped fission graphs `equippedFissionGraphOfWeightedTree W₁` and
`equippedFissionGraphOfWeightedTree W₂` are isomorphic, then `W₁` and `W₂`
are isomorphic (`Nonempty (WeightedFissionTree.Iso W₁ W₂)`). -/
theorem iso_of_equippedFissionGraphOfWeightedTree_iso {W₁ W₂ : WeightedFissionTree}
    (eE : (equippedFissionGraphOfWeightedTree W₁).toFissionGraph.Iso
      (equippedFissionGraphOfWeightedTree W₂).toFissionGraph)
    (hw : ∀ i : W₁.J 1, W₂.mult (eE.equiv i) = W₁.mult i) :
    Nonempty (WeightedFissionTree.Iso W₁ W₂) := by
  let e : W₁.J 1 ≃ W₂.J 1 := eE.equiv
  have hw' : ∀ i : W₁.J 1, W₂.mult (e i) = W₁.mult i := hw
  have hsig1 : ∀ (i₁ i₂ : W₁.J 1) (h : i₁ = i₂) (m₁ : Fin (W₁.mult i₁)) (m₂ : Fin (W₁.mult i₂)),
      m₁.1 = m₂.1 → (⟨i₁, m₁⟩ : (expandLeavesTree W₁).J 1) = ⟨i₂, m₂⟩ := by
    intro i₁ i₂ h; subst h; intro m₁ m₂ hm; exact congrArg (Sigma.mk i₁) (Fin.ext hm)
  have hsig2 : ∀ (j₁ j₂ : W₂.J 1) (h : j₁ = j₂) (m₁ : Fin (W₂.mult j₁)) (m₂ : Fin (W₂.mult j₂)),
      m₁.1 = m₂.1 → (⟨j₁, m₁⟩ : (expandLeavesTree W₂).J 1) = ⟨j₂, m₂⟩ := by
    intro j₁ j₂ h; subst h; intro m₁ m₂ hm; exact congrArg (Sigma.mk j₁) (Fin.ext hm)
  let eExp : (expandLeavesTree W₁).J 1 ≃ (expandLeavesTree W₂).J 1 :=
    { toFun := fun ⟨i, m⟩ ↦ ⟨e i, ⟨m.1, by rw [hw' i]; exact m.2⟩⟩
      invFun := fun ⟨j, m⟩ ↦ ⟨e.symm j, ⟨m.1, by
        have h0 : W₂.mult j = W₁.mult (e.symm j) := by
          have h1 := hw' (e.symm j)
          rwa [e.apply_symm_apply] at h1
        have h : (W₂.mult j : ℕ) = (W₁.mult (e.symm j) : ℕ) := congrArg Subtype.val h0
        omega⟩⟩
      left_inv := fun ⟨i, m⟩ ↦ hsig1 _ _ (e.symm_apply_apply i) _ _ rfl
      right_inv := fun ⟨j, m⟩ ↦ hsig2 _ _ (e.apply_symm_apply j) _ _ rfl }
  obtain ⟨eT, heT1⟩ := iso_of_fissionGraphOfTree_iso_on_leaves
    (T₁ := expandLeavesTree W₁) (T₂ := expandLeavesTree W₂)
    { equiv := eExp
      mult_comm := fun p₁ p₂ ↦ by
        by_cases heq : p₁ = p₂
        · subst heq
          exact ((fissionGraphOfTree (expandLeavesTree W₂)).loopless _).trans
            ((fissionGraphOfTree (expandLeavesTree W₁)).loopless _).symm
        · rcases p₁ with ⟨i₁, m₁⟩
          rcases p₂ with ⟨i₂, m₂⟩
          have heq' : eExp ⟨i₁, m₁⟩ ≠ eExp ⟨i₂, m₂⟩ := fun h ↦ heq (eExp.injective h)
          change treeEdgeMult (expandLeavesTree W₂) (eExp ⟨i₁, m₁⟩) (eExp ⟨i₂, m₂⟩) =
            treeEdgeMult (expandLeavesTree W₁) ⟨i₁, m₁⟩ ⟨i₂, m₂⟩
          rw [treeEdgeMult_of_ne (expandLeavesTree W₂) heq',
            treeEdgeMult_of_ne (expandLeavesTree W₁) heq]
          congr 1
          by_cases hi12 : i₁ = i₂
          · subst hi12
            have hbh1 : branchHeight (expandLeavesTree W₁) ⟨i₁, m₁⟩ ⟨i₁, m₂⟩ = 2 := by
              apply le_antisymm
              · exact (branchHeight_le_iff (expandLeavesTree W₁) ⟨i₁, m₁⟩ ⟨i₁, m₂⟩ 2
                  (by omega)).mpr rfl
              · exact two_le_branchHeight (expandLeavesTree W₁) heq
            have hbh2 : branchHeight (expandLeavesTree W₂)
                (eExp ⟨i₁, m₁⟩) (eExp ⟨i₁, m₂⟩) = 2 := by
              apply le_antisymm
              · exact (branchHeight_le_iff (expandLeavesTree W₂) (eExp ⟨i₁, m₁⟩) (eExp ⟨i₁, m₂⟩)
                  2 (by omega)).mpr rfl
              · exact two_le_branchHeight (expandLeavesTree W₂) heq'
            rw [hbh1, hbh2]
          · have hi12' : e i₁ ≠ e i₂ := fun h ↦ hi12 (e.injective h)
            have hm := eE.mult_comm i₁ i₂
            change treeEdgeMult W₂.toFissionTree (e i₁) (e i₂) =
              treeEdgeMult W₁.toFissionTree i₁ i₂ at hm
            rw [treeEdgeMult_of_ne W₂.toFissionTree hi12',
              treeEdgeMult_of_ne W₁.toFissionTree hi12] at hm
            have h2_1 := two_le_branchHeight W₁.toFissionTree hi12
            have h2_2 := two_le_branchHeight W₂.toFissionTree hi12'
            have hbh1 := branchHeight_expandLeavesTree_of_ne W₁ hi12 m₁ m₂
            have hbh2 : branchHeight (expandLeavesTree W₂) (eExp ⟨i₁, m₁⟩) (eExp ⟨i₂, m₂⟩) =
                branchHeight W₂.toFissionTree (e i₁) (e i₂) + 1 :=
              branchHeight_expandLeavesTree_of_ne W₂ hi12' _ _
            omega }
  exact ⟨
    { levelEquiv := fun h ↦ match h with
        | ⟨1, _⟩ => eE.equiv
        | ⟨k + 2, _⟩ => eT.levelEquiv ⟨k + 3, Nat.succ_pos _⟩
      comm := fun h x ↦ by
        rcases h with ⟨_ | k, hp⟩
        · omega
        · cases k with
          | zero =>
            let i : (expandLeavesTree W₁).J 1 := ⟨x, ⟨0, (W₁.mult x).pos⟩⟩
            have hcomm1 : eT.levelEquiv 2 x = (eT.levelEquiv 1 i).1 := eT.comm 1 i
            have hcomm2 := eT.comm 2 x
            have hlev1 : (eT.levelEquiv 1 i).1 = eE.equiv x := by
              rw [heT1]
              rfl
            have hlev2 : eT.levelEquiv 2 x = eE.equiv x := hcomm1.trans hlev1
            exact hcomm2.trans (congrArg (W₂.π 1) hlev2)
          | succ k' =>
            exact eT.comm ⟨k' + 3, Nat.succ_pos _⟩ x
      mult_comm := fun i ↦ hw i }⟩

/-! ### Core uniqueness for `k ≥ 2` and Proposition 7 (`counting.tex:1178–1190`) -/

/-- Intrinsic graph-theoretic predicate identifying core vertices of a supernova multigraph
when `maxMult ≥ 2`: a vertex `v` is a core vertex iff it is incident to an edge of multiplicity
`≥ 2` or is adjacent to both endpoints of an edge of multiplicity `≥ 2`. -/
def FissionGraph.IsCoreVertex (S : FissionGraph) (v : S.V) : Prop :=
  (∃ w : S.V, 2 ≤ S.mult v w) ∨
    (∃ a b : S.V, 2 ≤ S.mult a b ∧ 1 ≤ S.mult v a ∧ 1 ≤ S.mult v b)

/-- Core vertex status is preserved by any fission graph isomorphism. -/
theorem FissionGraph.Iso.isCoreVertex_iff {S₁ S₂ : FissionGraph} (e : S₁.Iso S₂) (v : S₁.V) :
    S₁.IsCoreVertex v ↔ S₂.IsCoreVertex (e.equiv v) := by
  constructor
  · rintro (⟨w, hw⟩ | ⟨a, b, hab, hva, hvb⟩)
    · exact Or.inl ⟨e.equiv w, by rwa [e.mult_comm]⟩
    · exact Or.inr ⟨e.equiv a, e.equiv b, by rwa [e.mult_comm], by rwa [e.mult_comm],
        by rwa [e.mult_comm]⟩
  · rintro (⟨w, hw⟩ | ⟨a, b, hab, hva, hvb⟩)
    · refine Or.inl ⟨e.equiv.symm w, ?_⟩
      have h := e.mult_comm v (e.equiv.symm w)
      rw [Equiv.apply_symm_apply] at h; omega
    · refine Or.inr ⟨e.equiv.symm a, e.equiv.symm b, ?_, ?_, ?_⟩
      · have h := e.mult_comm (e.equiv.symm a) (e.equiv.symm b)
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h; omega
      · have h := e.mult_comm v (e.equiv.symm a)
        rw [Equiv.apply_symm_apply] at h; omega
      · have h := e.mult_comm v (e.equiv.symm b)
        rw [Equiv.apply_symm_apply] at h; omega

/-- **Core identification lemma (§4 Proposition 7)**: when `G` is a realized fission graph
with `2 ≤ G.maxMult`, a vertex `x` of `supernovaGraphOfCore G legLen` satisfies `IsCoreVertex`
if and only if `x.2.val = 0` (i.e., `x` belongs to the core `G`). -/
theorem isCoreVertex_supernovaGraphOfCore_iff {G : FissionGraph} (hG : IsRealizedFissionGraph G)
    (hmax : 2 ≤ G.maxMult) (legLen : G.V → ℕ) (x : (supernovaGraphOfCore G legLen).V) :
    (supernovaGraphOfCore G legLen).IsCoreVertex x ↔ x.2.val = 0 := by
  classical
  rcases hG with ⟨T, hs, ⟨eG⟩⟩
  have hmaxT : 2 ≤ (fissionGraphOfTree T).maxMult := by rwa [← eG.maxMult_eq]
  have hs3 : 3 ≤ T.slope := by
    have := maxMult_fissionGraphOfTree_eq hs; omega
  have hconnG : G.IsConnected :=
    eG.isConnected_iff.mpr (isConnected_fissionGraphOfTree_of_two_le_slope hs)
  have hex2 : ∃ u₀ v₀ : G.V, 2 ≤ G.mult u₀ v₀ := by
    by_contra hnone
    push Not at hnone
    have hle1 : G.maxMult ≤ 1 := (G.maxMult_le_iff 1).mpr fun u v ↦ Nat.lt_succ_iff.mp (hnone u v)
    omega
  obtain ⟨u₀, v₀, huv₀⟩ := hex2
  have hu₀v₀_ne : u₀ ≠ v₀ := fun h ↦ by subst h; rw [G.loopless] at huv₀; omega
  constructor
  · rintro (⟨w, hw⟩ | ⟨a, b, hab, hva, hvb⟩)
    · change 2 ≤ supernovaMult G legLen x w at hw
      unfold supernovaMult at hw
      by_cases h1 : x.1 = w.1
      · simp only [h1, ↓reduceIte] at hw
        split_ifs at hw <;> omega
      · simp only [h1, ↓reduceIte] at hw
        split_ifs at hw with h3
        · exact h3.1
        · omega
    · change 2 ≤ supernovaMult G legLen a b at hab
      change 1 ≤ supernovaMult G legLen x a at hva
      change 1 ≤ supernovaMult G legLen x b at hvb
      unfold supernovaMult at hab hva hvb
      have ha0 : a.2.val = 0 := by
        by_cases h1 : a.1 = b.1
        · simp only [h1, ↓reduceIte] at hab; split_ifs at hab <;> omega
        · simp only [h1, ↓reduceIte] at hab; split_ifs at hab with h3 <;> [exact h3.1; omega]
      have hb0 : b.2.val = 0 := by
        by_cases h1 : a.1 = b.1
        · simp only [h1, ↓reduceIte] at hab; split_ifs at hab <;> omega
        · simp only [h1, ↓reduceIte] at hab; split_ifs at hab with h3 <;> [exact h3.2; omega]
      have hab_ne : a.1 ≠ b.1 := by
        intro h1
        simp only [h1, ↓reduceIte] at hab; split_ifs at hab <;> omega
      by_cases hx0 : x.2.val = 0
      · exact hx0
      · exfalso
        have hxa1 : x.1 = a.1 := by
          by_contra hne
          simp only [hne, ↓reduceIte, hx0, false_and] at hva
          omega
        have hxb1 : x.1 = b.1 := by
          by_contra hne
          simp only [hne, ↓reduceIte, hx0, false_and] at hvb
          omega
        exact hab_ne (hxa1.symm.trans hxb1)
  · intro hx0
    by_cases hbig : ∃ j : G.V, 2 ≤ G.mult x.1 j
    · obtain ⟨j, hj⟩ := hbig
      have hxj : x.1 ≠ j := fun h ↦ by subst h; rw [G.loopless] at hj; omega
      refine Or.inl ⟨⟨j, ⟨0, Nat.succ_pos _⟩⟩, ?_⟩
      change 2 ≤ supernovaMult G legLen x ⟨j, ⟨0, Nat.succ_pos _⟩⟩
      unfold supernovaMult
      simp only [hxj, ↓reduceIte, hx0, and_self]
      exact hj
    · push Not at hbig
      have hxu₀ : x.1 ≠ u₀ := fun h ↦ by subst h; have := hbig v₀; omega
      have hxv₀ : x.1 ≠ v₀ := fun h ↦ by subst h; have := hbig u₀; rw [G.symm] at huv₀; omega
      exfalso
      have hultra : (fissionGraphOfTree T).IsUltrametric := isUltrametric_fissionGraphOfTree T
      have hultraG : G.IsUltrametric := eG.isUltrametric_iff.mpr hultra
      have hu := hultraG u₀ x.1 v₀
      have h1 := hbig u₀
      have h2 := hbig v₀
      rw [G.symm] at h1
      omega

private theorem supernovaV_ext {G : FissionGraph} {legLen : G.V → ℕ}
    {x y : (supernovaGraphOfCore G legLen).V} (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) :
    x = y := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  dsimp only at h1 h2
  subst h1
  exact congrArg (Sigma.mk x1) (Fin.ext h2)

private theorem supernovaGraphOfCore_mult_zero_zero {G : FissionGraph} {legLen : G.V → ℕ}
    {x y : (supernovaGraphOfCore G legLen).V} (hx : x.2.val = 0) (hy : y.2.val = 0) :
    (supernovaGraphOfCore G legLen).mult x y = G.mult x.1 y.1 := by
  classical
  change supernovaMult G legLen x y = G.mult x.1 y.1
  unfold supernovaMult
  by_cases h1 : x.1 = y.1
  · have hxy : x = y := supernovaV_ext h1 (hx.trans hy.symm)
    subst hxy
    simp [G.loopless]
  · simp [h1, hx, hy]

private theorem supernovaGraphOfCore_mult_eq_one_iff {G : FissionGraph} {legLen : G.V → ℕ}
    {x y : (supernovaGraphOfCore G legLen).V} (hnot0 : x.2.val ≠ 0 ∨ y.2.val ≠ 0) :
    (supernovaGraphOfCore G legLen).mult x y = 1 ↔
      x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) := by
  classical
  change supernovaMult G legLen x y = 1 ↔ _
  unfold supernovaMult
  split_ifs with h1 h2 h3
  · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩
  · simp [h1, h2]
  · exfalso; omega
  · simp [h1]

private def supernovaCoreV (E : EquippedFissionGraph) (i : E.V) :
    (supernovaGraphOfEquipped E).V :=
  ⟨i, ⟨0, Nat.succ_pos _⟩⟩

private def supernovaLegV (E : EquippedFissionGraph) (i : E.V) {m : ℕ}
    (hm : m < (E.weight i : ℕ)) : (supernovaGraphOfEquipped E).V :=
  ⟨i, ⟨m, by change m < (E.weight i : ℕ) - 1 + 1; have := (E.weight i).pos; omega⟩⟩

private theorem supernovaLegV_snd (E : EquippedFissionGraph) (i : E.V) {m : ℕ}
    {hm : m < (E.weight i : ℕ)} : (supernovaLegV E i hm).2.val = m := rfl

/-- **Uniqueness of equipped fission graph for `k ≥ 2` (Proposition 7, `counting.tex:1178–1190`)**:
if `E₁, E₂` are realized equipped fission graphs with `2 ≤ E₁.maxMult` and their supernova graphs
`supernovaGraphOfEquipped E₁` and `supernovaGraphOfEquipped E₂` are isomorphic, then `E₁` and
`E₂` are isomorphic as equipped fission graphs. -/
theorem equippedIso_of_supernovaIso {E₁ E₂ : EquippedFissionGraph}
    (hE₁ : IsRealizedFissionGraph E₁.toFissionGraph)
    (hE₂ : IsRealizedFissionGraph E₂.toFissionGraph)
    (hmax₁ : 2 ≤ E₁.maxMult)
    (eS : (supernovaGraphOfEquipped E₁).Iso (supernovaGraphOfEquipped E₂)) :
    ∃ eC : E₁.toFissionGraph.Iso E₂.toFissionGraph,
      ∀ i : E₁.V, E₂.weight (eC.equiv i) = E₁.weight i := by
  have hmax₂ : 2 ≤ E₂.maxMult := by
    have hm1 := maxMult_supernovaGraphOfCore_of_one_le E₁.toFissionGraph
      (fun i ↦ (E₁.weight i : ℕ) - 1) (by omega)
    have hpos₂ : 1 ≤ E₂.maxMult := by
      rcases hE₂ with ⟨T₂, hs₂, ⟨e₂⟩⟩
      have := maxMult_fissionGraphOfTree_eq hs₂
      have := e₂.maxMult_eq
      omega
    have hm2 := maxMult_supernovaGraphOfCore_of_one_le E₂.toFissionGraph
      (fun i ↦ (E₂.weight i : ℕ) - 1) hpos₂
    have heq := eS.maxMult_eq
    change (supernovaGraphOfCore E₁.toFissionGraph (fun i ↦ (E₁.weight i : ℕ) - 1)).maxMult =
      (supernovaGraphOfCore E₂.toFissionGraph (fun i ↦ (E₂.weight i : ℕ) - 1)).maxMult at heq
    omega
  have hcore1 : ∀ x : (supernovaGraphOfEquipped E₁).V,
      (supernovaGraphOfEquipped E₁).IsCoreVertex x ↔ x.2.val = 0 :=
    isCoreVertex_supernovaGraphOfCore_iff hE₁ hmax₁ _
  have hcore2 : ∀ y : (supernovaGraphOfEquipped E₂).V,
      (supernovaGraphOfEquipped E₂).IsCoreVertex y ↔ y.2.val = 0 :=
    isCoreVertex_supernovaGraphOfCore_iff hE₂ hmax₂ _
  have hmap0 : ∀ i : E₁.V, (eS.equiv (supernovaCoreV E₁ i)).2.val = 0 := fun i ↦
    (hcore2 _).mp ((eS.isCoreVertex_iff _).mp ((hcore1 _).mpr rfl))
  have hinv0 : ∀ j : E₂.V, (eS.equiv.symm (supernovaCoreV E₂ j)).2.val = 0 := fun j ↦
    (hcore1 _).mp ((eS.symm.isCoreVertex_iff _).mp ((hcore2 _).mpr rfl))
  let eC : E₁.toFissionGraph.Iso E₂.toFissionGraph :=
    { equiv :=
        { toFun := fun i ↦ (eS.equiv (supernovaCoreV E₁ i)).1
          invFun := fun j ↦ (eS.equiv.symm (supernovaCoreV E₂ j)).1
          left_inv := fun i ↦ by
            have heq : supernovaCoreV E₂ (eS.equiv (supernovaCoreV E₁ i)).1 =
                eS.equiv (supernovaCoreV E₁ i) :=
              supernovaV_ext rfl (hmap0 i).symm
            change (eS.equiv.symm (supernovaCoreV E₂ (eS.equiv (supernovaCoreV E₁ i)).1)).1 = i
            rw [heq, Equiv.symm_apply_apply]
            rfl
          right_inv := fun j ↦ by
            have heq : supernovaCoreV E₁ (eS.equiv.symm (supernovaCoreV E₂ j)).1 =
                eS.equiv.symm (supernovaCoreV E₂ j) :=
              supernovaV_ext rfl (hinv0 j).symm
            change (eS.equiv (supernovaCoreV E₁ (eS.equiv.symm (supernovaCoreV E₂ j)).1)).1 = j
            rw [heq, Equiv.apply_symm_apply]
            rfl }
      mult_comm := fun u v ↦ by
        have hm := eS.mult_comm (supernovaCoreV E₁ u) (supernovaCoreV E₁ v)
        change (supernovaGraphOfCore E₂.toFissionGraph (fun i ↦ (E₂.weight i : ℕ) - 1)).mult _ _ =
          (supernovaGraphOfCore E₁.toFissionGraph (fun i ↦ (E₁.weight i : ℕ) - 1)).mult _ _ at hm
        rw [supernovaGraphOfCore_mult_zero_zero (hmap0 u) (hmap0 v),
          supernovaGraphOfCore_mult_zero_zero rfl rfl] at hm
        exact hm }
  have hleg_le : ∀ (A B : EquippedFissionGraph)
      (hcoreA : ∀ x : (supernovaGraphOfEquipped A).V,
        (supernovaGraphOfEquipped A).IsCoreVertex x ↔ x.2.val = 0)
      (hcoreB : ∀ y : (supernovaGraphOfEquipped B).V,
        (supernovaGraphOfEquipped B).IsCoreVertex y ↔ y.2.val = 0)
      (f : (supernovaGraphOfEquipped A).Iso (supernovaGraphOfEquipped B)) (i : A.V),
      (A.weight i : ℕ) ≤ (B.weight (f.equiv (supernovaLegV A i (A.weight i).pos)).1 : ℕ) := by
    intro A B hcoreA hcoreB f i
    have hf0 : (f.equiv (supernovaLegV A i (A.weight i).pos)).2.val = 0 :=
      (hcoreB _).mp ((f.isCoreVertex_iff _).mp ((hcoreA _).mpr rfl))
    have hwalk : ∀ (m : ℕ) (hm : m < (A.weight i : ℕ)),
        (f.equiv (supernovaLegV A i hm)).1 =
          (f.equiv (supernovaLegV A i (A.weight i).pos)).1 ∧
          (f.equiv (supernovaLegV A i hm)).2.val = m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        cases m with
        | zero =>
          intro hm
          exact ⟨rfl, hf0⟩
        | succ m =>
          intro hm
          have hm' : m < (A.weight i : ℕ) := Nat.lt_of_succ_lt hm
          obtain ⟨ih1, ih2⟩ := ih m (Nat.lt_succ_self m) hm'
          have hadjA : (supernovaGraphOfEquipped A).mult
              (supernovaLegV A i hm') (supernovaLegV A i hm) = 1 :=
            (supernovaGraphOfCore_mult_eq_one_iff
              (Or.inr (by rw [supernovaLegV_snd]; omega))).mpr ⟨rfl, Or.inl rfl⟩
          have hadjB : (supernovaGraphOfEquipped B).mult
              (f.equiv (supernovaLegV A i hm')) (f.equiv (supernovaLegV A i hm)) = 1 :=
            (f.mult_comm _ _).trans hadjA
          have hnot0 : (f.equiv (supernovaLegV A i hm)).2.val ≠ 0 := by
            intro h0
            have hc := (hcoreB _).mpr h0
            have hcA := (f.isCoreVertex_iff (supernovaLegV A i hm)).mpr hc
            have h0A := (hcoreA _).mp hcA
            rw [supernovaLegV_snd] at h0A
            omega
          obtain ⟨hsame1, hor⟩ :=
            (supernovaGraphOfCore_mult_eq_one_iff (Or.inr hnot0)).mp hadjB
          refine ⟨hsame1.symm.trans ih1, ?_⟩
          rcases hor with hup | hdn
          · omega
          · exfalso
            cases m with
            | zero => omega
            | succ m' =>
              have hm'' : m' < (A.weight i : ℕ) := Nat.lt_of_succ_lt hm'
              obtain ⟨ih1', ih2'⟩ := ih m' (by omega) hm''
              have heq_sig : f.equiv (supernovaLegV A i hm) =
                  f.equiv (supernovaLegV A i hm'') :=
                supernovaV_ext (hsame1.symm.trans (ih1.trans ih1'.symm)) (by omega)
              have hinj := congrArg (fun z : (supernovaGraphOfEquipped A).V ↦ z.2.val)
                (f.equiv.injective heq_sig)
              rw [supernovaLegV_snd, supernovaLegV_snd] at hinj
              omega
    by_contra hgt
    push Not at hgt
    have hm : (B.weight (f.equiv (supernovaLegV A i (A.weight i).pos)).1 : ℕ) <
        (A.weight i : ℕ) := hgt
    obtain ⟨h1, h2⟩ := hwalk (B.weight (f.equiv (supernovaLegV A i (A.weight i).pos)).1 : ℕ) hm
    have hlt0 : (f.equiv (supernovaLegV A i hm)).2.val <
        (B.weight (f.equiv (supernovaLegV A i hm)).1 : ℕ) - 1 + 1 :=
      (f.equiv (supernovaLegV A i hm)).2.isLt
    have hwb : (B.weight (f.equiv (supernovaLegV A i hm)).1 : ℕ) =
        (B.weight (f.equiv (supernovaLegV A i (A.weight i).pos)).1 : ℕ) :=
      congrArg (fun u ↦ (B.weight u : ℕ)) h1
    have hpos := (B.weight (f.equiv (supernovaLegV A i (A.weight i).pos)).1).pos
    omega
  refine ⟨eC, fun i ↦ ?_⟩
  apply Subtype.ext
  apply le_antisymm
  · have hback := hleg_le E₂ E₁ hcore2 hcore1 eS.symm (eC.equiv i)
    have h0 : supernovaLegV E₂ (eC.equiv i) (E₂.weight (eC.equiv i)).pos =
        eS.equiv (supernovaLegV E₁ i (E₁.weight i).pos) :=
      supernovaV_ext rfl (hmap0 i).symm
    have hsym : (eS.symm.equiv (supernovaLegV E₂ (eC.equiv i)
        (E₂.weight (eC.equiv i)).pos)).1 = i := by
      change (eS.equiv.symm (supernovaLegV E₂ (eC.equiv i)
        (E₂.weight (eC.equiv i)).pos)).1 = i
      rw [h0, Equiv.symm_apply_apply]
      rfl
    rw [hsym] at hback
    exact hback
  · exact hleg_le E₁ E₂ hcore1 hcore2 eS i

end Papers.arxiv_2410_23358

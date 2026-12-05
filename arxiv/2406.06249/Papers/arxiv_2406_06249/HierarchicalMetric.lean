module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v1, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06249.CubeNeighborhoods

/-!
# Join Semilattice and Hierarchical Ultrametric on Dyadic Cubes

Constructive least common ancestor `joinCube`, `SemilatticeSup (HierCube d)`, lowest common scale
`lsc`, strict join `strictJoinCube`, hierarchical ultrametric `hierDist`, the ultrametric
inequality, and sup-norm diameter bounds.

## Main declarations

* `Papers.arxiv_2406_06249.joinCube`,
  `Papers.arxiv_2406_06249.instSemilatticeSupHierCube`: least common ancestor and join
  semilattice on `HierCube d`.
* `Papers.arxiv_2406_06249.lsc`, `Papers.arxiv_2406_06249.lsc_spec`: lowest common scale
  containing both `B` and `B'`.
* `Papers.arxiv_2406_06249.strictJoinCube`,
  `Papers.arxiv_2406_06249.blocksStrictAbove_inter`: unique minimal block strictly above both
  `B` and `B'`.
* `Papers.arxiv_2406_06249.hierDist`, `Papers.arxiv_2406_06249.hierDist_le_max`,
  `Papers.arxiv_2406_06249.dist_lt_two_zpow_lsc`: hierarchical ultrametric and Euclidean bound.
* `Papers.arxiv_2406_06249.blocksAbove_symmDiff_finite`: finiteness of the symmetric difference
  of ancestor rays.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249`), Sections 2.3 ($\mathrm{lsc}$, $D(B, B')$, sup-norm bound)
and 3.3 ($\min(\mathbb{A}_B^* \cap \mathbb{A}_{B'}^*)$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Set

section SemilatticeAndUltrametric

private def joinBound {d : ℕ} (B B' : HierCube d) : ℕ :=
  (Finset.univ.sup fun i : Fin d ↦ max (B.coord i) (B'.coord i)) + 1

private def joinSet {d : ℕ} (B B' : HierCube d) : Finset ℕ :=
  (Finset.range (joinBound B B' + 1)).filter fun k ↦
    B.iterParent ((max B.scale B'.scale - B.scale).toNat + k) =
      B'.iterParent ((max B.scale B'.scale - B'.scale).toNat + k)

private lemma joinBound_mem_joinSet {d : ℕ} (B B' : HierCube d) :
    joinBound B B' ∈ joinSet B B' := by
  rw [joinSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.lt_succ_self _, ?_⟩
  have hlt : ∀ i : Fin d, B.coord i < joinBound B B' ∧ B'.coord i < joinBound B B' := by
    intro i
    have hs := Finset.le_sup (f := fun j : Fin d ↦ max (B.coord j) (B'.coord j)) (Finset.mem_univ i)
    have h₁ : B.coord i ≤ max (B.coord i) (B'.coord i) := le_max_left _ _
    have h₂ : B'.coord i ≤ max (B.coord i) (B'.coord i) := le_max_right _ _
    rw [joinBound]; exact ⟨by omega, by omega⟩
  have h2pow : joinBound B B' < 2 ^ joinBound B B' := Nat.lt_two_pow_self
  ext i
  · simp only [HierCube.iterParent_scale]; omega
  · simp only [HierCube.iterParent_coord]
    have h₁ : B.coord i < 2 ^ ((max B.scale B'.scale - B.scale).toNat + joinBound B B') :=
      lt_of_lt_of_le ((hlt i).1.trans h2pow) (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
    have h₂ : B'.coord i < 2 ^ ((max B.scale B'.scale - B'.scale).toNat + joinBound B B') :=
      lt_of_lt_of_le ((hlt i).2.trans h2pow) (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
    rw [Nat.div_eq_of_lt h₁, Nat.div_eq_of_lt h₂]

/-- The least common ancestor cube containing both `B` and `B'`. -/
def joinCube {d : ℕ} (B B' : HierCube d) : HierCube d :=
  let bound := (Finset.univ.sup fun i : Fin d ↦ max (B.coord i) (B'.coord i)) + 1
  let s := (Finset.range (bound + 1)).filter fun k ↦
    B.iterParent ((max B.scale B'.scale - B.scale).toNat + k) =
      B'.iterParent ((max B.scale B'.scale - B'.scale).toNat + k)
  let k := if h : s.Nonempty then s.min' h else bound
  B.iterParent ((max B.scale B'.scale - B.scale).toNat + k)

private lemma joinCube_eq_min' {d : ℕ} (B B' : HierCube d) :
    joinCube B B' = B.iterParent ((max B.scale B'.scale - B.scale).toNat +
      (joinSet B B').min' ⟨joinBound B B', joinBound_mem_joinSet B B'⟩) := by
  simp only [joinCube]
  exact congrArg (fun k ↦ B.iterParent ((max B.scale B'.scale - B.scale).toNat + k))
    (dite_eq_left ⟨joinBound B B', joinBound_mem_joinSet B B'⟩)

private lemma joinCube_eq_right {d : ℕ} (B B' : HierCube d) :
    joinCube B B' = B'.iterParent ((max B.scale B'.scale - B'.scale).toNat +
      (joinSet B B').min' ⟨joinBound B B', joinBound_mem_joinSet B B'⟩) := by
  rw [joinCube_eq_min']
  have hmem := Finset.min'_mem (joinSet B B') ⟨joinBound B B', joinBound_mem_joinSet B B'⟩
  dsimp only [joinSet] at hmem
  rw [Finset.mem_filter] at hmem
  exact hmem.2

variable {d : ℕ} [NeZero d]

/-- `B` is contained in `joinCube B B'`. -/
theorem le_joinCube_left (B B' : HierCube d) : B ≤ joinCube B B' := by
  rw [joinCube_eq_min']; exact B.le_iterParent _

/-- `B'` is contained in `joinCube B B'`. -/
theorem le_joinCube_right (B B' : HierCube d) : B' ≤ joinCube B B' := by
  rw [joinCube_eq_right]; exact B'.le_iterParent _

/-- `joinCube B B'` is the least upper bound of `B` and `B'`. -/
theorem joinCube_le {B B' C : HierCube d} (hBC : B ≤ C) (hB'C : B' ≤ C) : joinCube B B' ≤ C := by
  have hsB := scale_le_of_le hBC; have hsB' := scale_le_of_le hB'C
  set s₀ := max B.scale B'.scale; have hs₀ : s₀ ≤ C.scale := max_le hsB hsB'
  set k := (C.scale - s₀).toNat
  have hC₁ : B.iterParent ((s₀ - B.scale).toNat + k) = C := by
    have hn : (s₀ - B.scale).toNat + k = (C.scale - B.scale).toNat := by omega
    rw [hn]; exact HierCube.iterParent_eq_of_le hBC
  have hC₂ : B'.iterParent ((s₀ - B'.scale).toNat + k) = C := by
    have hn : (s₀ - B'.scale).toNat + k = (C.scale - B'.scale).toNat := by omega
    rw [hn]; exact HierCube.iterParent_eq_of_le hB'C
  have hne : (joinSet B B').Nonempty := ⟨joinBound B B', joinBound_mem_joinSet B B'⟩
  have hoff : (joinSet B B').min' hne ≤ k := by
    by_cases hk : k ≤ joinBound B B'
    · refine Finset.min'_le _ _ ?_
      dsimp only [joinSet]; rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hC₁.trans hC₂.symm⟩
    · have hmem : (joinSet B B').min' hne ∈ Finset.range (joinBound B B' + 1) :=
        (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1
      rw [Finset.mem_range] at hmem; omega
  have hsle : (joinCube B B').scale ≤ C.scale := by
    rw [joinCube_eq_min', HierCube.iterParent_scale]
    have hmin : (joinSet B B').min' ⟨joinBound B B', joinBound_mem_joinSet B B'⟩ ≤ k := hoff
    omega
  rcases comparable_of_le (le_joinCube_left B B') hBC with hle | hge
  · exact hle
  · exact (eq_of_le_of_scale_eq hge (le_antisymm (scale_le_of_le hge) hsle)).symm.le

/-- `HierCube d` forms a join-semilattice with least upper bound `joinCube`. -/
instance instSemilatticeSupHierCube : SemilatticeSup (HierCube d) where
  sup := joinCube
  le_sup_left := le_joinCube_left
  le_sup_right := le_joinCube_right
  sup_le _ _ _ := joinCube_le

theorem sup_def (B B' : HierCube d) : B ⊔ B' = joinCube B B' := by rfl

/-- The lowest common scale `lsc B B'` at which a cube covers both `B` and `B'`. -/
def lsc (B B' : HierCube d) : ℤ := (B ⊔ B').scale

theorem lsc_def (B B' : HierCube d) : lsc B B' = (B ⊔ B').scale := by rw [lsc]

/-- `lsc B B'` is symmetric. -/
theorem lsc_comm (B B' : HierCube d) : lsc B B' = lsc B' B := by simp only [lsc_def, sup_comm]

@[simp] theorem lsc_self (B : HierCube d) : lsc B B = B.scale := by simp only [lsc_def, sup_idem]

/-- `lsc B B'` is the least scale admitting a cube containing both `B` and `B'`. -/
theorem lsc_spec (B B' : HierCube d) :
    IsLeast {j : ℤ | ∃ B'' : HierCube d, B''.scale = j ∧ B ≤ B'' ∧ B' ≤ B''} (lsc B B') :=
  ⟨⟨B ⊔ B', rfl, le_sup_left, le_sup_right⟩,
    fun _ ⟨_, hj, h₁, h₂⟩ ↦ hj ▸ scale_le_of_le (sup_le h₁ h₂)⟩

/-- The unique minimal block strictly above both `B` and `B'`. -/
def strictJoinCube (B B' : HierCube d) : HierCube d :=
  if B ≤ B' then B'.parent else if B' ≤ B then B.parent else B ⊔ B'

theorem strictJoinCube_def (B B' : HierCube d) :
    strictJoinCube B B' =
      if B ≤ B' then B'.parent else if B' ≤ B then B.parent else B ⊔ B' := by
  rw [strictJoinCube]

/-- `blocksStrictAbove B ∩ blocksStrictAbove B'` equals `blocksAbove (strictJoinCube B B')`. -/
theorem blocksStrictAbove_inter (B B' : HierCube d) :
    blocksStrictAbove B ∩ blocksStrictAbove B' = blocksAbove (strictJoinCube B B') := by
  ext C
  simp only [mem_inter_iff, mem_blocksStrictAbove, mem_blocksAbove, strictJoinCube_def]
  split_ifs with h₁ h₂
  · refine ⟨fun ⟨_, hB'C⟩ ↦ HierCube.parent_le_of_lt hB'C, fun hC ↦ ?_⟩
    have hB'lt : B' < C := lt_of_lt_of_le B'.lt_parent hC
    exact ⟨lt_of_le_of_lt h₁ hB'lt, hB'lt⟩
  · refine ⟨fun ⟨hBC, _⟩ ↦ HierCube.parent_le_of_lt hBC, fun hC ↦ ?_⟩
    have hBlt : B < C := lt_of_lt_of_le B.lt_parent hC
    exact ⟨hBlt, lt_of_le_of_lt h₂ hBlt⟩
  · refine ⟨fun ⟨hBC, hB'C⟩ ↦ sup_le hBC.le hB'C.le, fun hC ↦ ?_⟩
    exact ⟨lt_of_le_of_ne (le_sup_left.trans hC)
        fun h ↦ h₂ ((le_sup_right.trans hC).trans h.symm.le),
      lt_of_le_of_ne (le_sup_right.trans hC)
        fun h ↦ h₁ ((le_sup_left.trans hC).trans h.symm.le)⟩

/-- `strictJoinCube B B'` is the unique minimal block strictly above both `B` and `B'`. -/
theorem minBlocks_inter_blocksStrictAbove (B B' : HierCube d) :
    minBlocks (blocksStrictAbove B ∩ blocksStrictAbove B') = {strictJoinCube B B'} := by
  rw [blocksStrictAbove_inter]; ext C
  simp only [mem_minBlocks, mem_blocksAbove, mem_singleton_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ (h₂ _ le_rfl h₁).symm,
    fun h ↦ h ▸ ⟨le_rfl, fun _ h₁ h₂ ↦ le_antisymm h₂ h₁⟩⟩

/-- When `B` and `B'` are disjoint, `strictJoinCube B B'` coincides with `B ⊔ B'`. -/
theorem disjoint_strictJoinCube_eq_sup {B B' : HierCube d} (hdisj : Disjoint B.toSet B'.toSet) :
    strictJoinCube B B' = B ⊔ B' := by
  have hcomp : ¬(B ≤ B' ∨ B' ≤ B) := fun h ↦ not_disjoint_iff_comparable.2 h hdisj
  have h₁ : ¬B ≤ B' := fun h ↦ hcomp (Or.inl h)
  have h₂ : ¬B' ≤ B := fun h ↦ hcomp (Or.inr h)
  simp [strictJoinCube_def, h₁, h₂]

/-- The hierarchical ultrametric distance `D(B, B') = 2 ^ (d * lsc B B') * 1_{B ≠ B'}` on
`HierCube d`. -/
noncomputable def hierDist (B B' : HierCube d) : ℝ :=
  if B = B' then 0 else (2 : ℝ) ^ ((d : ℤ) * lsc B B')

theorem hierDist_def (B B' : HierCube d) :
    hierDist B B' = if B = B' then 0 else (2 : ℝ) ^ ((d : ℤ) * lsc B B') := by rw [hierDist]

@[simp] theorem hierDist_self (B : HierCube d) : hierDist B B = 0 := by simp [hierDist_def]

/-- `hierDist` is symmetric. -/
theorem hierDist_comm (B B' : HierCube d) : hierDist B B' = hierDist B' B := by
  simp only [hierDist_def, eq_comm, lsc_comm]

/-- `hierDist` is nonnegative. -/
theorem hierDist_nonneg (B B' : HierCube d) : 0 ≤ hierDist B B' := by
  rw [hierDist_def]; split_ifs <;> positivity

/-- `hierDist B B' = 0` if and only if `B = B'`. -/
theorem hierDist_eq_zero {B B' : HierCube d} : hierDist B B' = 0 ↔ B = B' := by
  rw [hierDist_def]; split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (zpow_pos two_pos _).ne' h

/-- Distinct cubes have strictly positive hierarchical distance. -/
theorem hierDist_pos {B B' : HierCube d} (h : B ≠ B') : 0 < hierDist B B' :=
  (hierDist_nonneg B B').lt_of_ne' (mt hierDist_eq_zero.1 h)

/-- Ultrametric inequality for the lowest common scale `lsc`. -/
theorem lsc_le_max (A B C : HierCube d) : lsc A C ≤ max (lsc A B) (lsc B C) := by
  rcases comparable_of_le (le_sup_right : B ≤ A ⊔ B) (le_sup_left : B ≤ B ⊔ C) with h | h
  · exact (scale_le_of_le (sup_le (le_sup_left.trans h) le_sup_right)).trans (le_max_right _ _)
  · exact (scale_le_of_le (sup_le le_sup_left (le_sup_right.trans h))).trans (le_max_left _ _)

/-- Ultrametric inequality for `hierDist`. -/
theorem hierDist_le_max (A B C : HierCube d) :
    hierDist A C ≤ max (hierDist A B) (hierDist B C) := by
  by_cases hAC : A = C
  · subst hAC; simp [hierDist_nonneg]
  by_cases hAB : A = B
  · subst hAB; simp
  by_cases hBC : B = C
  · subst hBC; simp
  simp only [hierDist_def, hAC, hAB, hBC, ↓reduceIte]
  rcases le_total (lsc A B) (lsc B C) with h | h
  · refine le_trans (zpow_le_zpow_right₀ one_le_two ?_) (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left ((lsc_le_max A B C).trans (max_eq_right h).le)
      (Int.natCast_nonneg d)
  · refine le_trans (zpow_le_zpow_right₀ one_le_two ?_) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_left ((lsc_le_max A B C).trans (max_eq_left h).le)
      (Int.natCast_nonneg d)

/-- Triangle inequality for `hierDist`. -/
theorem hierDist_triangle (A B C : HierCube d) :
    hierDist A C ≤ hierDist A B + hierDist B C :=
  (hierDist_le_max A B C).trans
    (max_le (le_add_of_nonneg_right (hierDist_nonneg B C))
      (le_add_of_nonneg_left (hierDist_nonneg A B)))

/-- Any two points `x ∈ B.toSet` and `x' ∈ B'.toSet` are at sup-norm distance strictly less than
`2 ^ lsc B B'`. -/
theorem dist_lt_two_zpow_lsc {B B' : HierCube d} {x x' : Fin d → ℝ}
    (hx : x ∈ B.toSet) (hx' : x' ∈ B'.toSet) :
    dist x x' < (2 : ℝ) ^ lsc B B' := by
  have hxSup : x ∈ (B ⊔ B').toSet := le_iff_toSet_subset.1 le_sup_left hx
  have hx'Sup : x' ∈ (B ⊔ B').toSet := le_iff_toSet_subset.1 le_sup_right hx'
  rw [HierCube.toSet_def] at hxSup hx'Sup
  rw [lsc_def]
  exact TauCeti.dist_lt_of_mem_dyadicCube hxSup hx'Sup

/-- The supremum of sup-norm distances between `B.toSet` and `B'.toSet` is bounded above by
`2 ^ lsc B B'`. -/
theorem iSup_dist_le_two_zpow_lsc (B B' : HierCube d) :
    ⨆ (x : B.toSet) (x' : B'.toSet), dist (x : Fin d → ℝ) x' ≤ (2 : ℝ) ^ lsc B B' := by
  have : Nonempty B.toSet := B.toSet_nonempty.to_subtype
  have : Nonempty B'.toSet := B'.toSet_nonempty.to_subtype
  exact ciSup_le fun x ↦ ciSup_le fun x' ↦ (dist_lt_two_zpow_lsc x.2 x'.2).le

/-- For any two cubes `B` and `B₀`, `blocksAbove B \ blocksAbove B₀` is finite. -/
theorem blocksAbove_symmDiff_finite (B B₀ : HierCube d) :
    (blocksAbove B \ blocksAbove B₀).Finite := by
  refine (blocksAbove_inter_blocksBelow_finite B (B ⊔ B₀)).subset fun C hC ↦ ?_
  rw [mem_sdiff, mem_blocksAbove, mem_blocksAbove] at hC
  exact ⟨mem_blocksAbove.2 hC.1, mem_blocksBelow.2
    ((comparable_of_le hC.1 le_sup_left).resolve_right fun h ↦ hC.2 (le_sup_right.trans h))⟩

end SemilatticeAndUltrametric

end Papers.arxiv_2406_06249

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quy Thuong Lê, Hoang Long Nguyen, "The
   Igusa local zeta function of certain Thom-Sebastiani type functions", arXiv:2412.08354v1,
   https://arxiv.org/abs/2412.08354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Papers.arxiv_2412_08354.Defs

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Simplicial Cone Partition and Lattice Fundamental Parallelepiped

This module proves the two polyhedral decomposition results needed for the Newton-polyhedron
computations in Quy Thuong Lê and Hoang Long Nguyen, *The Igusa local zeta function of certain
Thom-Sebastiani type functions* (`arXiv:2412.08354`):

1. **Denef--Hoornaert simplicial cone partition** (Section 3.1): every strictly positively spanned
   cone in `ℝ^ι` is a finite disjoint union of simplicial cones strictly positively spanned by
   `ℝ`-linearly independent subsets of the original generators. The proof proceeds by induction on
   the number of generators using a closed-cone partition via algebraic cone separation
   (`Submodule.FG.exists_cone_dual_nonneg_and_lt_zero`) and filtering to the strictly positively
   spanned cone.
2. **Lattice fundamental parallelepiped decomposition** (Section 4.2): for an `ℝ`-linearly
   independent family `a : α → ι → ℕ`, the set `strictPosCone a ∩ ℕ^ι` is the finite disjoint
   union of the translates `p + ⨁_j ℕ a_j`, where `p` ranges over the finite fundamental
   parallelepiped `ℕ^ι ∩ {∑_j c_j a_j | 0 < c_j ≤ 1}`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_08354.exists_simplicialCone_partition_hull`
* `Papers.arxiv_2412_08354.exists_simplicialCone_partition`
* `Papers.arxiv_2412_08354.exists_simplicialCone_partition_sets`
* `Papers.arxiv_2412_08354.exists_simplicialCone_partition_nonneg`
* `Papers.arxiv_2412_08354.exists_rationalSimplicialCone_partition_nat`
* `Papers.arxiv_2412_08354.fundamentalParallelepiped`
* `Papers.arxiv_2412_08354.finite_fundamentalParallelepiped`
* `Papers.arxiv_2412_08354.nat_mem_strictPosCone_iff_existsUnique`
* `Papers.arxiv_2412_08354.pairwiseDisjoint_translate_natCone`
* `Papers.arxiv_2412_08354.strictPosCone_inter_nat_eq_biUnion_translate_natCone`

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  - Section 3.1 (L349--359): `exists_simplicialCone_partition`,
    `exists_simplicialCone_partition_sets`, `exists_simplicialCone_partition_nonneg`.
  - Section 4.2 (L870--875): `fundamentalParallelepiped`, `finite_fundamentalParallelepiped`,
    `nat_mem_strictPosCone_iff_existsUnique`, `pairwiseDisjoint_translate_natCone`,
    `strictPosCone_inter_nat_eq_biUnion_translate_natCone`.
-/

public section

open Function Set

namespace Papers.arxiv_2412_08354

/-! ### Basic Properties of Strictly Positively Spanned and Finitely Generated Cones -/

section ConeBasics

variable {ι α β : Type*}

/-- Reindexing generators by an equivalence preserves `strictPosCone`. -/
theorem strictPosCone_comp_equiv [Fintype α] [Fintype β]
    (a : β → ι → ℝ) (e : α ≃ β) :
    strictPosCone (a ∘ e) = strictPosCone a := by
  ext x
  simp only [mem_strictPosCone_iff, Function.comp_apply]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ e.symm, fun j ↦ hc (e.symm j), ?_⟩
    rw [← Equiv.sum_comp e]
    simp
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c ∘ e, fun i ↦ hc (e i), ?_⟩
    exact (Equiv.sum_comp e (fun j ↦ c j • a j)).symm

/-- The strictly positively spanned cone of an empty family of generators is `{0}`. -/
theorem strictPosCone_eq_singleton_zero_of_isEmpty [Fintype α] [IsEmpty α]
    (a : α → ι → ℝ) :
    strictPosCone a = {0} := by
  ext x
  simp only [mem_strictPosCone_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨isEmptyElim, fun i ↦ isEmptyElim i, by simp⟩

/-- A strictly positively spanned cone is closed under positive scalar multiplication. -/
theorem smul_mem_strictPosCone [Fintype α] {a : α → ι → ℝ} {x : ι → ℝ} {t : ℝ}
    (ht : 0 < t) (hx : x ∈ strictPosCone a) :
    t • x ∈ strictPosCone a := by
  rw [mem_strictPosCone_iff] at hx ⊢
  rcases hx with ⟨c, hc, rfl⟩
  refine ⟨fun j ↦ t * c j, fun j ↦ mul_pos ht (hc j), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]

/-- Membership in `PointedCone.hull ℝ (Set.range a)` is equivalent to being a nonnegative finite
linear combination of `a`. -/
theorem mem_pointedCone_hull_range_iff [Fintype α] {a : α → ι → ℝ} {x : ι → ℝ} :
    x ∈ PointedCone.hull ℝ (Set.range a) ↔
      ∃ c : α → ℝ, (∀ j, 0 ≤ c j) ∧ x = ∑ j, c j • a j := by
  classical
  constructor
  · intro hx
    rw [PointedCone.mem_hull_set] at hx
    rcases hx with ⟨d, hsupp, hnn, rfl⟩
    have hex : ∀ y : d.support, ∃ j : α, a j = y.1 := fun y ↦ hsupp y.2
    choose idx hidx using hex
    refine ⟨fun j ↦ ∑ y ∈ d.support.attach, if idx y = j then d y.1 else 0, ?_, ?_⟩
    · intro j
      refine Finset.sum_nonneg fun y _ ↦ ?_
      split_ifs
      · exact hnn y.1
      · exact le_rfl
    · rw [Finsupp.sum]
      calc ∑ y ∈ d.support, d y • y
          = ∑ y ∈ d.support.attach, d y.1 • a (idx y) := by
            rw [← Finset.sum_attach d.support (fun y ↦ d y • y)]
            refine Finset.sum_congr rfl fun y _ ↦ by rw [hidx y]
        _ = ∑ y ∈ d.support.attach,
              ∑ j : α, (if idx y = j then d y.1 else 0) • a j := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.sum_eq_single (idx y)]
            · simp
            · intro j _ hj; simp [hj.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ j : α, (∑ y ∈ d.support.attach,
              if idx y = j then d y.1 else 0) • a j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_smul]
  · rintro ⟨c, hc, rfl⟩
    exact (PointedCone.hull ℝ (Set.range a)).sum_mem fun j _ ↦
      PointedCone.smul_mem _ (hc j) (PointedCone.subset_hull ⟨j, rfl⟩)

/-- Every strictly positively spanned cone is contained in the pointed cone hull of its
generators. -/
theorem strictPosCone_subset_hull [Fintype α] (a : α → ι → ℝ) :
    strictPosCone a ⊆ (PointedCone.hull ℝ (Set.range a) : Set (ι → ℝ)) := by
  intro x hx
  rw [mem_strictPosCone_iff] at hx
  rcases hx with ⟨c, hc, rfl⟩
  exact mem_pointedCone_hull_range_iff.mpr ⟨c, fun j ↦ (hc j).le, rfl⟩

/-- Adding a point of the closed cone hull to a point of `strictPosCone a` remains in
`strictPosCone a`. -/
theorem add_mem_strictPosCone_of_mem_hull [Fintype α] {a : α → ι → ℝ} {x y : ι → ℝ}
    (hx : x ∈ PointedCone.hull ℝ (Set.range a)) (hy : y ∈ strictPosCone a) :
    x + y ∈ strictPosCone a := by
  rw [mem_pointedCone_hull_range_iff] at hx
  rw [mem_strictPosCone_iff] at hy ⊢
  rcases hx with ⟨d, hd, rfl⟩
  rcases hy with ⟨c, hc, rfl⟩
  refine ⟨fun j ↦ d j + c j, fun j ↦ add_pos_of_nonneg_of_pos (hd j) (hc j), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ (add_smul (d j) (c j) (a j)).symm

/-- The pointed cone hull of a finite family of vectors is finitely generated. -/
private lemma fg_pointedCone_hull_range [Finite α] (a : α → ι → ℝ) :
    (PointedCone.hull ℝ (Set.range a)).FG := by
  classical
  have := Fintype.ofFinite α
  refine ⟨Finset.univ.image a, ?_⟩
  simp [PointedCone.hull]

/-- Every finitely generated pointed cone in finite-dimensional `ℝ^ι` is topologically closed. -/
private lemma isClosed_pointedCone_of_fg [Finite ι] {C : PointedCone ℝ (ι → ℝ)} (hC : C.FG) :
    IsClosed (C : Set (ι → ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨f, hfC, hfx⟩ := hC.exists_cone_dual_nonneg_and_lt_zero hx
  have hopen : IsOpen (f ⁻¹' Set.Iio 0) :=
    isOpen_Iio.preimage f.continuous_of_finiteDimensional
  refine Filter.mem_of_superset (hopen.mem_nhds hfx) ?_
  intro y hy hyC
  exact not_lt_of_ge (hfC y hyC) hy

/-- For any two points `y₁, y₂` in a strictly positively spanned cone `strictPosCone b`, there
exists `t > 0` such that `y₂ - t • y₁ ∈ strictPosCone b`. -/
private lemma exists_pos_sub_smul_mem_strictPosCone [Fintype α] {b : α → ι → ℝ} {y₁ y₂ : ι → ℝ}
    (hy₁ : y₁ ∈ strictPosCone b) (hy₂ : y₂ ∈ strictPosCone b) :
    ∃ t : ℝ, 0 < t ∧ y₂ - t • y₁ ∈ strictPosCone b := by
  rw [mem_strictPosCone_iff] at hy₁ hy₂
  rcases hy₁ with ⟨d, hd, rfl⟩
  rcases hy₂ with ⟨c, hc, rfl⟩
  by_cases hne : (Finset.univ : Finset α).Nonempty
  · let m := Finset.univ.inf' hne (fun j : α ↦ c j / d j)
    have hm : 0 < m :=
      (Finset.lt_inf'_iff hne).mpr fun j _ ↦ div_pos (hc j) (hd j)
    refine ⟨m / 2, half_pos hm, ?_⟩
    rw [mem_strictPosCone_iff]
    refine ⟨fun j ↦ c j - (m / 2) * d j, ?_, ?_⟩
    · intro j
      have hle : m ≤ c j / d j := Finset.inf'_le (fun j : α ↦ c j / d j) (Finset.mem_univ j)
      have hlt : m / 2 < c j / d j := lt_of_lt_of_le (half_lt_self hm) hle
      have hmul : (m / 2) * d j < c j := (lt_div_iff₀ (hd j)).mp hlt
      linarith
    · rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, sub_smul]
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [mem_strictPosCone_iff]
    refine ⟨fun j ↦ c j - 1 * d j, fun j ↦ ?_, ?_⟩
    · exfalso
      have := Finset.mem_univ j
      rw [hne] at this
      exact Finset.notMem_empty j this
    · simp [hne]

end ConeBasics

/-! ### Denef--Hoornaert Simplicial Cone Partition (Section 3.1) -/

section SimplicialPartition

variable {ι : Type*}

/-- Adding one generator `v = a (Fin.last e)` to a finitely generated cone `K` produces
`{y + t • v | y ∈ K, 0 ≤ t}`. -/
private lemma mem_hull_fin_succ_iff {e : ℕ} (a : Fin (e + 1) → ι → ℝ) (x : ι → ℝ) :
    x ∈ PointedCone.hull ℝ (Set.range a) ↔
      ∃ y ∈ PointedCone.hull ℝ (Set.range (fun j : Fin e ↦ a j.castSucc)),
        ∃ t : ℝ, 0 ≤ t ∧ x = y + t • a (Fin.last e) := by
  rw [mem_pointedCone_hull_range_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨∑ j : Fin e, c j.castSucc • a j.castSucc,
      mem_pointedCone_hull_range_iff.mpr ⟨fun j ↦ c j.castSucc, fun j ↦ hc j.castSucc, rfl⟩,
      c (Fin.last e), hc (Fin.last e), ?_⟩
    exact Fin.sum_univ_castSucc (fun j ↦ c j • a j)
  · rintro ⟨y, hy, t, ht, rfl⟩
    rw [mem_pointedCone_hull_range_iff] at hy
    rcases hy with ⟨c, hc, rfl⟩
    refine ⟨Fin.snoc c t, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ ?_ j
      · simpa using ht
      · intro k; simpa using hc k
    · rw [Fin.sum_univ_castSucc]
      simp

/-- Every point `x` in `K' \ K` (where `K' = K + ℝ≥0 v`) admits a representation `x = y + t • v`
with `y ∈ K`, `t > 0`, and `∀ s > 0, y + s • v ∉ K`. -/
private lemma exists_visible_decomp [Finite ι] {e : ℕ} (a : Fin (e + 1) → ι → ℝ)
    {x : ι → ℝ} (hx' : x ∈ PointedCone.hull ℝ (Set.range a))
    (hx : x ∉ PointedCone.hull ℝ (Set.range (fun j : Fin e ↦ a j.castSucc))) :
    ∃ y ∈ PointedCone.hull ℝ (Set.range (fun j : Fin e ↦ a j.castSucc)),
      ∃ t : ℝ, 0 < t ∧ x = y + t • a (Fin.last e) ∧
        ∀ s : ℝ, 0 < s →
          y + s • a (Fin.last e) ∉
            PointedCone.hull ℝ (Set.range (fun j : Fin e ↦ a j.castSucc)) := by
  let a' : Fin e → ι → ℝ := fun j ↦ a j.castSucc
  let v : ι → ℝ := a (Fin.last e)
  let K : PointedCone ℝ (ι → ℝ) := PointedCone.hull ℝ (Set.range a')
  let A : Set ℝ := {t : ℝ | 0 ≤ t ∧ x - t • v ∈ K}
  have hA_ne : A.Nonempty := by
    obtain ⟨y, hy, t, ht, hxy⟩ := (mem_hull_fin_succ_iff a x).mp hx'
    refine ⟨t, ht, ?_⟩
    have : x - t • v = y := by rw [hxy]; abel
    rw [this]
    exact hy
  have hA_bdd : BddBelow A := ⟨0, fun _ ht ↦ ht.1⟩
  have hK_closed : IsClosed (K : Set (ι → ℝ)) :=
    isClosed_pointedCone_of_fg (fg_pointedCone_hull_range a')
  have hcont : Continuous (fun t : ℝ ↦ x - t • v) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hA_closed : IsClosed A :=
    isClosed_Ici.inter (hK_closed.preimage hcont)
  let t₀ : ℝ := sInf A
  have ht₀_mem : t₀ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_mem.1 ?_
    intro h0
    have hy0 : x - (0 : ℝ) • v ∈ K := by
      have := ht₀_mem.2
      rwa [← h0] at this
    simp only [zero_smul, sub_zero] at hy0
    exact hx hy0
  refine ⟨x - t₀ • v, ht₀_mem.2, t₀, ht₀_pos, by abel, ?_⟩
  intro s hs hmem
  let δ : ℝ := min s t₀
  have hδ_pos : 0 < δ := lt_min hs ht₀_pos
  have hδ_le_s : δ ≤ s := min_le_left s t₀
  have hδ_le_t₀ : δ ≤ t₀ := min_le_right s t₀
  have hconv : (x - t₀ • v) + δ • v ∈ K := by
    have h1 : 0 ≤ 1 - δ / s := by
      have : δ / s ≤ 1 := (div_le_one hs).mpr hδ_le_s
      linarith
    have h2 : 0 ≤ δ / s := div_nonneg hδ_pos.le hs.le
    have hsum : (1 - δ / s) • (x - t₀ • v) + (δ / s) • ((x - t₀ • v) + s • v) ∈ K :=
      K.add_mem (PointedCone.smul_mem K h1 ht₀_mem.2) (PointedCone.smul_mem K h2 hmem)
    have heq : (1 - δ / s) • (x - t₀ • v) + (δ / s) • ((x - t₀ • v) + s • v) =
        (x - t₀ • v) + δ • v := by
      rw [smul_add, smul_smul, div_mul_cancel₀ δ hs.ne', ← add_assoc, ← add_smul]
      ring_nf
      simp
    rwa [heq] at hsum
  have hmemA : t₀ - δ ∈ A := by
    refine ⟨by linarith, ?_⟩
    have : x - (t₀ - δ) • v = (x - t₀ • v) + δ • v := by
      rw [sub_smul]; abel
    rw [this]
    exact hconv
  have hle : t₀ ≤ t₀ - δ := csInf_le hA_bdd hmemA
  linarith

/-- Uniqueness of the visible-boundary decomposition `x = y + t • v`. -/
private lemma visible_decomp_unique {K : PointedCone ℝ (ι → ℝ)} {v y₁ y₂ : ι → ℝ} {t₁ t₂ : ℝ}
    (hy₁ : y₁ ∈ K) (hy₂ : y₂ ∈ K)
    (h₁ : ∀ s : ℝ, 0 < s → y₁ + s • v ∉ K) (h₂ : ∀ s : ℝ, 0 < s → y₂ + s • v ∉ K)
    (heq : y₁ + t₁ • v = y₂ + t₂ • v) :
    y₁ = y₂ ∧ t₁ = t₂ := by
  have ht : t₁ = t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | he | hgt
    · exfalso
      have hsub : y₂ + (t₂ - t₁) • v = y₁ := by
        rw [sub_smul]
        have := congrArg (fun z ↦ z - t₁ • v) heq.symm
        simpa [add_sub_cancel_right, add_sub_assoc] using this
      exact h₂ (t₂ - t₁) (sub_pos.mpr hlt) (hsub.symm ▸ hy₁)
    · exact he
    · exfalso
      have hsub : y₁ + (t₁ - t₂) • v = y₂ := by
        rw [sub_smul]
        have := congrArg (fun z ↦ z - t₂ • v) heq
        simpa [add_sub_cancel_right, add_sub_assoc] using this
      exact h₁ (t₁ - t₂) (sub_pos.mpr hgt) (hsub.symm ▸ hy₂)
  refine ⟨?_, ht⟩
  subst ht
  exact add_right_cancel heq

/-- Visibility from `v` is all-or-nothing on each open simplicial cone contained in `K`. -/
private lemma visible_all_or_nothing {α : Type*} [Fintype α] {K : PointedCone ℝ (ι → ℝ)}
    {b : α → ι → ℝ} {v y₁ y₂ : ι → ℝ} {s₁ : ℝ}
    (hsub : strictPosCone b ⊆ (K : Set (ι → ℝ)))
    (hy₁ : y₁ ∈ strictPosCone b) (hy₂ : y₂ ∈ strictPosCone b)
    (hs₁ : 0 < s₁) (hmem : y₁ + s₁ • v ∈ K) :
    ∃ s₂ : ℝ, 0 < s₂ ∧ y₂ + s₂ • v ∈ K := by
  obtain ⟨t, ht, hdiff⟩ := exists_pos_sub_smul_mem_strictPosCone hy₁ hy₂
  refine ⟨t * s₁, mul_pos ht hs₁, ?_⟩
  have h1 : y₂ - t • y₁ ∈ K := hsub hdiff
  have h2 : t • (y₁ + s₁ • v) ∈ K := PointedCone.smul_mem K ht.le hmem
  have hsum : (y₂ - t • y₁) + t • (y₁ + s₁ • v) ∈ K := K.add_mem h1 h2
  have heq : (y₂ - t • y₁) + t • (y₁ + s₁ • v) = y₂ + (t * s₁) • v := by
    rw [smul_add, smul_smul]; abel
  rwa [heq] at hsum

/-- Every element of `S.map Fin.castSuccEmb` is distinct from `Fin.last e`. -/
private lemma ne_last_of_mem_map_castSucc {e : ℕ} {S : Finset (Fin e)} {k : Fin (e + 1)}
    (hk : k ∈ S.map Fin.castSuccEmb) : k ≠ Fin.last e := by
  rcases Finset.mem_map.mp hk with ⟨i, _, rfl⟩
  exact Fin.castSucc_ne_last i

/-- Equivalence between `S : Finset (Fin e)` and `S.map Fin.castSuccEmb`. -/
private def equivMapCastSucc {e : ℕ} (S : Finset (Fin e)) :
    S ≃ ↥(S.map Fin.castSuccEmb) where
  toFun j := ⟨j.1.castSucc, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
  invFun j := ⟨j.1.castPred (ne_last_of_mem_map_castSucc j.2), by
    rcases Finset.mem_map.mp j.2 with ⟨k, hk, hkj⟩
    have hk' : j.1.castPred (ne_last_of_mem_map_castSucc j.2) = k := by
      apply Fin.castSucc_injective e
      simpa [Fin.castSucc_castPred] using hkj.symm
    rwa [hk']⟩
  left_inv j := Subtype.ext (by simp)
  right_inv j := Subtype.ext (Fin.castSucc_castPred j.1 (ne_last_of_mem_map_castSucc j.2))

/-- Equivalence between `Option S` and `insert (Fin.last e) (S.map Fin.castSuccEmb)`. -/
private def equivInsertLast {e : ℕ} (S : Finset (Fin e)) :
    Option S ≃ ↥(insert (Fin.last e) (S.map Fin.castSuccEmb)) where
  toFun o := o.elim ⟨Fin.last e, Finset.mem_insert_self _ _⟩
    (fun j ↦ ⟨j.1.castSucc, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩)⟩)
  invFun j :=
    if h : j.1 = Fin.last e then none
    else some ⟨j.1.castPred h, by
      have hmap : j.1 ∈ S.map Fin.castSuccEmb := (Finset.mem_insert.mp j.2).resolve_left h
      rcases Finset.mem_map.mp hmap with ⟨k, hk, hkj⟩
      have hk' : j.1.castPred h = k := by
        apply Fin.castSucc_injective e
        simpa [Fin.castSucc_castPred] using hkj.symm
      rwa [hk']⟩
  left_inv o := by
    cases o with
    | none => simp
    | some j =>
      have hne : j.1.castSucc ≠ Fin.last e := Fin.castSucc_ne_last j.1
      simp [hne, Fin.castPred_castSucc]
  right_inv j := by
    by_cases h : j.1 = Fin.last e
    · apply Subtype.ext; simp [h]
    · apply Subtype.ext; simp [h, Fin.castSucc_castPred]

/-- Adjoining `Fin.last e` to a visible linearly independent subset preserves linear
independence. -/
private lemma linearIndependent_insert_last_of_visible {e : ℕ} (a : Fin (e + 1) → ι → ℝ)
    {S : Finset (Fin e)}
    (hli : LinearIndependent ℝ (fun j : S ↦ a j.1.castSucc))
    (hsub : strictPosCone (fun j : S ↦ a j.1.castSucc) ⊆
      (PointedCone.hull ℝ (Set.range (fun j : Fin e ↦ a j.castSucc)) : Set (ι → ℝ)))
    (hvis : ∀ y ∈ strictPosCone (fun j : S ↦ a j.1.castSucc), ∀ s : ℝ, 0 < s →
      y + s • a (Fin.last e) ∉ PointedCone.hull ℝ (Set.range (fun j : Fin e ↦ a j.castSucc))) :
    LinearIndependent ℝ
      (fun j : ↥(insert (Fin.last e) (S.map Fin.castSuccEmb)) ↦ a j.1) := by
  let a' : Fin e → ι → ℝ := fun j ↦ a j.castSucc
  let v : ι → ℝ := a (Fin.last e)
  let eT := equivInsertLast S
  have hv_notin : v ∉ Submodule.span ℝ (Set.range (fun j : S ↦ a' j.1)) := by
    intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨α, hα⟩
    let c : S → ℝ := fun j ↦ |α j| + 1
    have hc : ∀ j : S, 0 < c j := fun j ↦ by positivity
    let y : ι → ℝ := ∑ j : S, c j • a' j.1
    have hy : y ∈ strictPosCone (fun j : S ↦ a' j.1) :=
      mem_strictPosCone_iff.mpr ⟨c, hc, rfl⟩
    have hy_v : y + (1 : ℝ) • v ∈ strictPosCone (fun j : S ↦ a' j.1) := by
      rw [mem_strictPosCone_iff]
      refine ⟨fun j ↦ c j + α j, fun j ↦ ?_, ?_⟩
      · have hle : -|α j| ≤ α j := neg_abs_le (α j)
        change 0 < |α j| + 1 + α j
        linarith
      · rw [one_smul, ← hα]
        simp only [y, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ (add_smul (c j) (α j) (a' j.1)).symm
    exact hvis y hy 1 zero_lt_one (hsub hy_v)
  have hli_opt : LinearIndependent ℝ (fun o : Option S ↦ a (eT o).1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_option] at hg
    change g none • v + ∑ j : S, g (some j) • a' j.1 = 0 at hg
    have hnone : g none = 0 := by
      by_contra hne
      apply hv_notin
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun j ↦ -(g none)⁻¹ * g (some j), ?_⟩
      have h1 : g none • v = -(∑ j : S, g (some j) • a' j.1) := eq_neg_of_add_eq_zero_left hg
      have h2 : v = (g none)⁻¹ • (-(∑ j : S, g (some j) • a' j.1)) := by
        rw [← h1, inv_smul_smul₀ hne]
      rw [h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      rw [smul_smul, neg_mul, neg_smul]
    rw [hnone, zero_smul, zero_add] at hg
    have hsome := Fintype.linearIndependent_iff.mp hli _ hg
    intro o
    cases o with
    | none => exact hnone
    | some j => exact hsome j
  have hcomp : (fun j : ↥(insert (Fin.last e) (S.map Fin.castSuccEmb)) ↦ a j.1) =
      (fun o : Option S ↦ a (eT o).1) ∘ eT.symm := by
    funext j
    simp
  rw [hcomp]
  exact hli_opt.comp eT.symm eT.symm.injective

/-- The `strictPosCone` of `S.map Fin.castSuccEmb` equals that of `S` along `a ∘ Fin.castSucc`. -/
private lemma strictPosCone_map_castSucc {e : ℕ} (a : Fin (e + 1) → ι → ℝ) (S : Finset (Fin e)) :
    strictPosCone (fun j : ↥(S.map Fin.castSuccEmb) ↦ a j.1) =
      strictPosCone (fun j : S ↦ a j.1.castSucc) := by
  exact (strictPosCone_comp_equiv (fun j : ↥(S.map Fin.castSuccEmb) ↦ a j.1)
    (equivMapCastSucc S)).symm

/-- Linear independence is preserved when embedding `S : Finset (Fin e)` via `Fin.castSuccEmb`. -/
private lemma linearIndependent_map_castSucc {e : ℕ} (a : Fin (e + 1) → ι → ℝ)
    {S : Finset (Fin e)} (hli : LinearIndependent ℝ (fun j : S ↦ a j.1.castSucc)) :
    LinearIndependent ℝ (fun j : ↥(S.map Fin.castSuccEmb) ↦ a j.1) := by
  let eqv := (equivMapCastSucc S).symm
  have hcomp : (fun j : ↥(S.map Fin.castSuccEmb) ↦ a j.1) =
      (fun j : S ↦ a j.1.castSucc) ∘ eqv := by
    funext j
    simp only [Function.comp_apply, eqv, equivMapCastSucc, Equiv.coe_fn_symm_mk,
      Fin.castSucc_castPred]
  rw [hcomp]
  exact hli.comp eqv eqv.injective

/-- Characterization of `strictPosCone` after adjoining `Fin.last e` to
`S.map Fin.castSuccEmb`. -/
private lemma mem_strictPosCone_insert_last_iff {e : ℕ} (a : Fin (e + 1) → ι → ℝ)
    (S : Finset (Fin e)) (x : ι → ℝ) :
    x ∈ strictPosCone (fun j : ↥(insert (Fin.last e) (S.map Fin.castSuccEmb)) ↦ a j.1) ↔
      ∃ y ∈ strictPosCone (fun j : S ↦ a j.1.castSucc),
        ∃ t : ℝ, 0 < t ∧ x = y + t • a (Fin.last e) := by
  let eT := equivInsertLast S
  rw [← strictPosCone_comp_equiv
    (fun j : ↥(insert (Fin.last e) (S.map Fin.castSuccEmb)) ↦ a j.1) eT, mem_strictPosCone_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨∑ j : S, c (some j) • a j.1.castSucc,
      mem_strictPosCone_iff.mpr ⟨fun j ↦ c (some j), fun j ↦ hc (some j), rfl⟩,
      c none, hc none, ?_⟩
    rw [Fintype.sum_option, add_comm]
    rfl
  · rintro ⟨y, hy, t, ht, rfl⟩
    rw [mem_strictPosCone_iff] at hy
    rcases hy with ⟨c, hc, rfl⟩
    refine ⟨fun o ↦ o.elim t c, fun o ↦ by cases o <;> simp [ht, hc], ?_⟩
    rw [Fintype.sum_option, add_comm]
    rfl

/-- Every finitely generated pointed cone in `ℝ^ι` admits a finite disjoint partition into
strictly positively spanned simplicial cones generated by subsets of the generators. -/
theorem exists_simplicialCone_partition_hull [Finite ι] {e : ℕ} (a : Fin e → ι → ℝ) :
    ∃ (m : ℕ) (S : Fin m → Finset (Fin e)),
      (∀ i, LinearIndependent ℝ (fun j : S i ↦ a j.1)) ∧
      Pairwise (Disjoint on fun i ↦ strictPosCone (fun j : S i ↦ a j.1)) ∧
      (PointedCone.hull ℝ (Set.range a) : Set (ι → ℝ)) =
        ⋃ i : Fin m, strictPosCone (fun j : S i ↦ a j.1) := by
  classical
  induction e with
  | zero =>
    refine ⟨1, fun _ ↦ ∅, ?_, ?_, ?_⟩
    · intro _; exact linearIndependent_empty_type
    · exact Subsingleton.pairwise
    · ext x
      simp only [Set.iUnion_const, strictPosCone_eq_singleton_zero_of_isEmpty,
        Set.mem_singleton_iff, SetLike.mem_coe, mem_pointedCone_hull_range_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; simp
      · rintro rfl; exact ⟨isEmptyElim, fun j ↦ isEmptyElim j, by simp⟩
  | succ e ih =>
    let a' : Fin e → ι → ℝ := fun j ↦ a j.castSucc
    let v : ι → ℝ := a (Fin.last e)
    let K : PointedCone ℝ (ι → ℝ) := PointedCone.hull ℝ (Set.range a')
    obtain ⟨m, S, hli, hdisj, hcov⟩ := ih a'
    let Δ : Fin m → Set (ι → ℝ) := fun i ↦ strictPosCone (fun j : S i ↦ a' j.1)
    have hΔ_sub : ∀ i : Fin m, Δ i ⊆ (K : Set (ι → ℝ)) := fun i x hx ↦ by
      rw [hcov]; exact Set.mem_iUnion.mpr ⟨i, hx⟩
    let Ivis : Finset (Fin m) :=
      Finset.univ.filter fun i ↦ ∀ y ∈ Δ i, ∀ s : ℝ, 0 < s → y + s • v ∉ K
    let idxType := Fin m ⊕ Ivis
    let eqv : Fin (Fintype.card idxType) ≃ idxType := (Fintype.equivFin idxType).symm
    let S' : idxType → Finset (Fin (e + 1)) := fun
      | Sum.inl i => (S i).map Fin.castSuccEmb
      | Sum.inr i => insert (Fin.last e) ((S i.1).map Fin.castSuccEmb)
    have hS'_cone_inl : ∀ i : Fin m,
        strictPosCone (fun j : S' (Sum.inl i) ↦ a j.1) = Δ i :=
      fun i ↦ strictPosCone_map_castSucc a (S i)
    have hS'_li : ∀ u : idxType, LinearIndependent ℝ (fun j : S' u ↦ a j.1) := by
      intro u
      cases u with
      | inl i => exact linearIndependent_map_castSucc a (hli i)
      | inr i =>
        have hi : ∀ y ∈ Δ i.1, ∀ s : ℝ, 0 < s → y + s • v ∉ K :=
          (Finset.mem_filter.mp i.2).2
        exact linearIndependent_insert_last_of_visible a (hli i.1) (hΔ_sub i.1) hi
    have hS'_disj : Pairwise (Disjoint on fun u : idxType ↦
        strictPosCone (fun j : S' u ↦ a j.1)) := by
      intro u₁ u₂ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      dsimp only at hx₁ hx₂
      cases u₁ with
      | inl i₁ =>
        cases u₂ with
        | inl i₂ =>
          have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
          rw [hS'_cone_inl] at hx₁ hx₂
          exact Set.disjoint_left.mp (hdisj hi) hx₁ hx₂
        | inr i₂ =>
          rw [hS'_cone_inl] at hx₁
          obtain ⟨y, hy, t, ht, rfl⟩ := (mem_strictPosCone_insert_last_iff a (S i₂.1) x).mp hx₂
          have hi₂ := (Finset.mem_filter.mp i₂.2).2
          exact hi₂ y hy t ht (hΔ_sub i₁ hx₁)
      | inr i₁ =>
        cases u₂ with
        | inl i₂ =>
          rw [hS'_cone_inl] at hx₂
          obtain ⟨y, hy, t, ht, rfl⟩ := (mem_strictPosCone_insert_last_iff a (S i₁.1) x).mp hx₁
          have hi₁ := (Finset.mem_filter.mp i₁.2).2
          exact hi₁ y hy t ht (hΔ_sub i₂ hx₂)
        | inr i₂ =>
          have hi : i₁.1 ≠ i₂.1 := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
          obtain ⟨y₁, hy₁, t₁, _, hxy₁⟩ :=
            (mem_strictPosCone_insert_last_iff a (S i₁.1) x).mp hx₁
          obtain ⟨y₂, hy₂, t₂, _, hxy₂⟩ :=
            (mem_strictPosCone_insert_last_iff a (S i₂.1) x).mp hx₂
          have hi₁ := (Finset.mem_filter.mp i₁.2).2
          have hi₂ := (Finset.mem_filter.mp i₂.2).2
          have hy_eq : y₁ = y₂ :=
            (visible_decomp_unique (hΔ_sub i₁.1 hy₁) (hΔ_sub i₂.1 hy₂)
              (hi₁ y₁ hy₁) (hi₂ y₂ hy₂) (hxy₁.symm.trans hxy₂)).1
          exact Set.disjoint_left.mp (hdisj hi) hy₁ (hy_eq ▸ hy₂)
    have hS'_cov : (PointedCone.hull ℝ (Set.range a) : Set (ι → ℝ)) =
        ⋃ u : idxType, strictPosCone (fun j : S' u ↦ a j.1) := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_iUnion]
      constructor
      · intro hx'
        by_cases hx : x ∈ K
        · have hx_cov : x ∈ ⋃ i : Fin m, Δ i := by rwa [← hcov]
          rcases Set.mem_iUnion.mp hx_cov with ⟨i, hi⟩
          exact ⟨Sum.inl i, by rwa [hS'_cone_inl]⟩
        · obtain ⟨y, hyK, t, ht, hxy, hvis_y⟩ := exists_visible_decomp a hx' hx
          have hy_cov : y ∈ ⋃ i : Fin m, Δ i := by rwa [← hcov]
          rcases Set.mem_iUnion.mp hy_cov with ⟨i, hyi⟩
          have hi_vis : i ∈ Ivis := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ i, fun y' hy' s hs hmem ↦ ?_⟩
            obtain ⟨s', hs', hmem'⟩ :=
              visible_all_or_nothing (hΔ_sub i) hy' hyi hs hmem
            exact hvis_y s' hs' hmem'
          refine ⟨Sum.inr ⟨i, hi_vis⟩, ?_⟩
          exact (mem_strictPosCone_insert_last_iff a (S i) x).mpr ⟨y, hyi, t, ht, hxy⟩
      · rintro ⟨u, hu⟩
        cases u with
        | inl i =>
          rw [hS'_cone_inl] at hu
          exact (mem_hull_fin_succ_iff a x).mpr
            ⟨x, hΔ_sub i hu, 0, le_rfl, by simp⟩
        | inr i =>
          obtain ⟨y, hy, t, ht, rfl⟩ := (mem_strictPosCone_insert_last_iff a (S i.1) x).mp hu
          exact (mem_hull_fin_succ_iff a _).mpr ⟨y, hΔ_sub i.1 hy, t, ht.le, rfl⟩
    refine ⟨Fintype.card idxType, fun k ↦ S' (eqv k), fun k ↦ hS'_li (eqv k), ?_, ?_⟩
    · intro k₁ k₂ hne
      exact hS'_disj (eqv.injective.ne hne)
    · rw [hS'_cov]
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨k, rfl⟩ := eqv.surjective u
        exact ⟨k, hu⟩
      · rintro ⟨k, hk⟩
        exact ⟨eqv k, hk⟩

/-- Denef--Hoornaert simplicial cone partition: every strictly positively spanned cone in `ℝ^ι`
is a finite disjoint union of strictly positively spanned cones generated by `ℝ`-linearly
independent subsets of the generators. -/
theorem exists_simplicialCone_partition [Finite ι] {e : ℕ} (a : Fin e → ι → ℝ) :
    ∃ (m : ℕ) (S : Fin m → Finset (Fin e)),
      (∀ i, LinearIndependent ℝ (fun j : S i ↦ a j.1)) ∧
      Pairwise (Disjoint on fun i ↦ strictPosCone (fun j : S i ↦ a j.1)) ∧
      strictPosCone a = ⋃ i : Fin m, strictPosCone (fun j : S i ↦ a j.1) := by
  classical
  obtain ⟨m, S, hli, hdisj, hcov⟩ := exists_simplicialCone_partition_hull a
  let Δ : Fin m → Set (ι → ℝ) := fun i ↦ strictPosCone (fun j : S i ↦ a j.1)
  have hΔ_sub : ∀ i : Fin m, Δ i ⊆ (PointedCone.hull ℝ (Set.range a) : Set (ι → ℝ)) :=
    fun i x hx ↦ by rw [hcov]; exact Set.mem_iUnion.mpr ⟨i, hx⟩
  let Ipos : Finset (Fin m) := Finset.univ.filter fun i ↦ Δ i ⊆ strictPosCone a
  let eqv := (Fintype.equivFin Ipos).symm
  refine ⟨Fintype.card Ipos, fun k ↦ S (eqv k).1, fun k ↦ hli (eqv k).1, ?_, ?_⟩
  · intro k₁ k₂ hne
    exact hdisj (fun h ↦ hne (eqv.injective (Subtype.ext h)))
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      have hxK : x ∈ (PointedCone.hull ℝ (Set.range a) : Set (ι → ℝ)) :=
        strictPosCone_subset_hull a hx
      rw [hcov] at hxK
      rcases Set.mem_iUnion.mp hxK with ⟨i, hxi⟩
      have hi_pos : i ∈ Ipos := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ i, fun y hy ↦ ?_⟩
        obtain ⟨t, ht, hdiff⟩ := exists_pos_sub_smul_mem_strictPosCone hxi hy
        have h1 : y - t • x ∈ PointedCone.hull ℝ (Set.range a) := hΔ_sub i hdiff
        have h2 : t • x ∈ strictPosCone a := smul_mem_strictPosCone ht hx
        have hsum : (y - t • x) + t • x ∈ strictPosCone a :=
          add_mem_strictPosCone_of_mem_hull h1 h2
        simpa [sub_add_cancel] using hsum
      obtain ⟨k, hk⟩ := eqv.surjective ⟨i, hi_pos⟩
      refine ⟨k, ?_⟩
      have hki : (eqv k).1 = i := congrArg Subtype.val hk
      cases hki
      exact hxi
    · rintro ⟨k, hk⟩
      exact (Finset.mem_filter.mp (eqv k).2).2 hk

/-- Set-level corollary of `exists_simplicialCone_partition`: every strictly positively spanned
cone is a finite disjoint union of simplicial cones spanned by subsets of its generators. -/
theorem exists_simplicialCone_partition_sets [Finite ι] {e : ℕ} (a : Fin e → ι → ℝ) :
    ∃ (m : ℕ) (Δ : Fin m → Set (ι → ℝ)),
      (∀ i, IsSimplicialCone (Δ i)) ∧
      (∀ i, ∃ S : Finset (Fin e), LinearIndependent ℝ (fun j : S ↦ a j.1) ∧
        Δ i = strictPosCone (fun j : S ↦ a j.1)) ∧
      Pairwise (Disjoint on Δ) ∧
      strictPosCone a = ⋃ i : Fin m, Δ i := by
  obtain ⟨m, S, hli, hdisj, hcov⟩ := exists_simplicialCone_partition a
  refine ⟨m, fun i ↦ strictPosCone (fun j : S i ↦ a j.1), ?_,
    fun i ↦ ⟨S i, hli i, rfl⟩, hdisj, hcov⟩
  intro i
  rw [isSimplicialCone_def]
  let eqv := (Fintype.equivFin (S i)).symm
  refine ⟨Fintype.card (S i), (fun j : S i ↦ a j.1) ∘ eqv, (hli i).comp eqv eqv.injective, ?_⟩
  exact (strictPosCone_comp_equiv (fun j : S i ↦ a j.1) eqv).symm

/-- Nonnegative-orthant version of Denef--Hoornaert's simplicial cone partition: when the
generators are nonzero vectors in `(ℝ⁺)^ι` (`e > 0`), every subset in the partition is
nonempty. -/
theorem exists_simplicialCone_partition_nonneg [Finite ι] {e : ℕ}
    (he : 0 < e) (a : Fin e → ι → ℝ) (ha_nn : ∀ j, a j ∈ nonnegOrthant ι)
    (ha_ne : ∀ j, a j ≠ 0) :
    ∃ (m : ℕ) (S : Fin m → Finset (Fin e)),
      (∀ i, (S i).Nonempty) ∧
      (∀ i, LinearIndependent ℝ (fun j : S i ↦ a j.1)) ∧
      Pairwise (Disjoint on fun i ↦ strictPosCone (fun j : S i ↦ a j.1)) ∧
      strictPosCone a = ⋃ i : Fin m, strictPosCone (fun j : S i ↦ a j.1) := by
  obtain ⟨m, S, hli, hdisj, hcov⟩ := exists_simplicialCone_partition a
  refine ⟨m, S, ?_, hli, hdisj, hcov⟩
  intro i
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hzero_piece : (0 : ι → ℝ) ∈ strictPosCone (fun j : S i ↦ a j.1) := by
    rw [mem_strictPosCone_iff]
    refine ⟨fun j ↦ (Finset.notMem_empty j.1 (hemp ▸ j.2)).elim, fun j ↦
      (Finset.notMem_empty j.1 (hemp ▸ j.2)).elim, ?_⟩
    symm
    exact Finset.sum_eq_zero fun j _ ↦ (Finset.notMem_empty j.1 (hemp ▸ j.2)).elim
  have hzero : (0 : ι → ℝ) ∈ strictPosCone a := by
    rw [hcov]
    exact Set.mem_iUnion.mpr ⟨i, hzero_piece⟩
  rw [mem_strictPosCone_iff] at hzero
  rcases hzero with ⟨c, hc, hsum⟩
  let j₀ : Fin e := ⟨0, he⟩
  have hne0 : a j₀ ≠ 0 := ha_ne j₀
  obtain ⟨r, hr⟩ : ∃ r : ι, a j₀ r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne0 (funext hall)
  have hr_pos : 0 < a j₀ r := lt_of_le_of_ne (mem_nonnegOrthant_iff.mp (ha_nn j₀) r) hr.symm
  have heval : (0 : ℝ) = ∑ j : Fin e, c j * a j r := by
    have := congrFun hsum r
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hpos : 0 < ∑ j : Fin e, c j * a j r := by
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hc j).le (mem_nonnegOrthant_iff.mp (ha_nn j) r))
      ⟨j₀, Finset.mem_univ j₀, mul_pos (hc j₀) hr_pos⟩
  linarith

/-- Rational simplicial cone partition for nonzero natural-number generator vectors. -/
theorem exists_rationalSimplicialCone_partition_nat [Finite ι] {e : ℕ}
    (he : 0 < e) (a : Fin e → ι → ℕ) (ha_ne : ∀ j, a j ≠ 0) :
    ∃ (m : ℕ) (S : Fin m → Finset (Fin e)),
      (∀ i, (S i).Nonempty) ∧
      (∀ i, LinearIndependent ℝ (fun j : S i ↦ fun r ↦ (a j.1 r : ℝ))) ∧
      (∀ i, IsRationalSimplicialCone (strictPosCone (fun j : S i ↦ fun r ↦ (a j.1 r : ℝ)))) ∧
      Pairwise (Disjoint on fun i ↦ strictPosCone (fun j : S i ↦ fun r ↦ (a j.1 r : ℝ))) ∧
      strictPosCone (fun j r ↦ (a j r : ℝ)) =
        ⋃ i : Fin m, strictPosCone (fun j : S i ↦ fun r ↦ (a j.1 r : ℝ)) := by
  have ha_nn : ∀ j : Fin e, (fun r ↦ (a j r : ℝ)) ∈ nonnegOrthant ι :=
    fun j ↦ mem_nonnegOrthant_iff.mpr fun r ↦ Nat.cast_nonneg (a j r)
  have ha_ne' : ∀ j : Fin e, (fun r ↦ (a j r : ℝ)) ≠ 0 := by
    intro j h
    apply ha_ne j
    funext r
    have := congrFun h r
    simpa using this
  obtain ⟨m, S, hne, hli, hdisj, hcov⟩ :=
    exists_simplicialCone_partition_nonneg he (fun j r ↦ (a j r : ℝ)) ha_nn ha_ne'
  refine ⟨m, S, hne, hli, ?_, hdisj, hcov⟩
  intro i
  rw [isRationalSimplicialCone_def]
  let eqv := (Fintype.equivFin (S i)).symm
  refine ⟨Fintype.card (S i), fun k r ↦ (a (eqv k).1 r : ℤ), ?_, ?_⟩
  · have hcast : (fun k r ↦ (((a (eqv k).1 r : ℤ) : ℝ))) =
        (fun j : S i ↦ fun r ↦ (a j.1 r : ℝ)) ∘ eqv := by
      funext k r; simp
    rw [hcast]
    exact (hli i).comp eqv eqv.injective
  · have hcast : (fun k r ↦ (((a (eqv k).1 r : ℤ) : ℝ))) =
        (fun j : S i ↦ fun r ↦ (a j.1 r : ℝ)) ∘ eqv := by
      funext k r; simp
    rw [hcast]
    exact (strictPosCone_comp_equiv (fun j : S i ↦ fun r ↦ (a j.1 r : ℝ)) eqv).symm

end SimplicialPartition

/-! ### Lattice Fundamental Parallelepiped Decomposition (Section 4.2) -/

section FundamentalParallelepiped

variable {ι α : Type*}

/-- The lattice fundamental parallelepiped `ℕ^ι ∩ {∑_j c_j a_j | 0 < c_j ≤ 1}` associated to a
finite family `a : α → ι → ℕ`. -/
def fundamentalParallelepiped [Fintype α] (a : α → ι → ℕ) : Set (ι → ℕ) :=
  {p : ι → ℕ | ∃ c : α → ℝ, (∀ j, 0 < c j ∧ c j ≤ 1) ∧
    (fun r ↦ (p r : ℝ)) = ∑ j, c j • (fun r ↦ (a j r : ℝ))}

/-- Defining formula for `fundamentalParallelepiped`. -/
theorem fundamentalParallelepiped_def [Fintype α] (a : α → ι → ℕ) :
    fundamentalParallelepiped a =
      {p : ι → ℕ | ∃ c : α → ℝ, (∀ j, 0 < c j ∧ c j ≤ 1) ∧
        (fun r ↦ (p r : ℝ)) = ∑ j, c j • (fun r ↦ (a j r : ℝ))} := by rfl

/-- Membership characterization for `fundamentalParallelepiped`. -/
@[simp]
theorem mem_fundamentalParallelepiped_iff [Fintype α] {a : α → ι → ℕ} {p : ι → ℕ} :
    p ∈ fundamentalParallelepiped a ↔
      ∃ c : α → ℝ, (∀ j, 0 < c j ∧ c j ≤ 1) ∧
        (fun r ↦ (p r : ℝ)) = ∑ j, c j • (fun r ↦ (a j r : ℝ)) := by rfl

/-- The fundamental parallelepiped of a finite family of vectors in `ℕ^ι` is finite. -/
theorem finite_fundamentalParallelepiped [Finite ι] [Fintype α] (a : α → ι → ℕ) :
    (fundamentalParallelepiped a).Finite := by
  let B : ι → ℕ := fun r ↦ ∑ j : α, a j r
  have hsub : fundamentalParallelepiped a ⊆ Set.Iic B := by
    intro p hp r
    rw [mem_fundamentalParallelepiped_iff] at hp
    rcases hp with ⟨c, hc, hpeq⟩
    have hreal : (p r : ℝ) ≤ (B r : ℝ) := by
      have heval := congrFun hpeq r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
      rw [heval]
      calc ∑ j : α, c j * (a j r : ℝ)
          ≤ ∑ j : α, 1 * (a j r : ℝ) :=
            Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hc j).2 (Nat.cast_nonneg (a j r))
        _ = (B r : ℝ) := by simp [B]
    exact Nat.cast_le.mp hreal
  have hfin : (Set.Iic B).Finite := by
    have hpi : Set.Iic B = {p : ι → ℕ | ∀ r : ι, p r ∈ Set.Iic (B r)} := by
      ext p; rfl
    rw [hpi]
    exact Set.Finite.pi' fun r ↦ Set.finite_Iic (B r)
  exact hfin.subset hsub

/-- Membership characterization for a translate of `natCone a` by `p : ι → ℕ`. -/
theorem mem_translate_natCone_iff [Fintype α] (a : α → ι → ℕ) (p : ι → ℕ) (y : ι → ℝ) :
    y ∈ (fun z ↦ (fun r ↦ (p r : ℝ)) + z) '' natCone a ↔
      ∃ k : α → ℕ, y = fun r ↦ ((p r + ∑ j, k j * a j r : ℕ) : ℝ) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_natCone_iff] at hz
    rcases hz with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    funext r
    simp [Pi.add_apply, Nat.cast_add]
  · rintro ⟨k, rfl⟩
    refine ⟨fun r ↦ ((∑ j, k j * a j r : ℕ) : ℝ), mem_natCone_iff.mpr ⟨k, rfl⟩, ?_⟩
    funext r
    simp [Pi.add_apply, Nat.cast_add]

/-- Uniqueness of the decomposition `x = c + k` with `c ∈ (0, 1]` and `k : ℕ`. -/
private lemma eq_of_add_nat_eq_of_mem_Ioc {c₁ c₂ : ℝ} {k₁ k₂ : ℕ}
    (hc₁ : 0 < c₁ ∧ c₁ ≤ 1) (hc₂ : 0 < c₂ ∧ c₂ ≤ 1)
    (heq : c₁ + (k₁ : ℝ) = c₂ + (k₂ : ℝ)) :
    k₁ = k₂ ∧ c₁ = c₂ := by
  have hk : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith
    · have h1 : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      linarith
  refine ⟨hk, ?_⟩
  subst hk
  linarith

/-- Adding a nonnegative integer combination of `a` to a point in `fundamentalParallelepiped a`
yields a point in `strictPosCone a`. -/
private lemma add_natCone_mem_strictPosCone [Fintype α] {a : α → ι → ℕ} {p : ι → ℕ}
    (hp : p ∈ fundamentalParallelepiped a) (k : α → ℕ) :
    (fun r ↦ (((p + fun r ↦ ∑ j, k j * a j r) r : ℕ) : ℝ)) ∈
      strictPosCone (fun j r ↦ (a j r : ℝ)) := by
  obtain ⟨c, hc, hp_eq⟩ := mem_fundamentalParallelepiped_iff.mp hp
  rw [mem_strictPosCone_iff]
  refine ⟨fun j ↦ c j + (k j : ℝ),
    fun j ↦ add_pos_of_pos_of_nonneg (hc j).1 (Nat.cast_nonneg (k j)), ?_⟩
  funext r
  have hpr := congrFun hp_eq r
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpr ⊢
  rw [Nat.cast_add, hpr]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ (add_mul (c j) (k j : ℝ) (a j r : ℝ)).symm

/-- Decomposition of an integer point in a simplicial cone into a unique pair `(p, k)` with
`p ∈ fundamentalParallelepiped a` and `k : α → ℕ`. -/
theorem nat_mem_strictPosCone_iff_existsUnique_pair [Fintype α]
    (a : α → ι → ℕ) (hli : LinearIndependent ℝ (fun j r ↦ (a j r : ℝ))) (x : ι → ℕ) :
    (fun r ↦ (x r : ℝ)) ∈ strictPosCone (fun j r ↦ (a j r : ℝ)) ↔
      ∃! pk : fundamentalParallelepiped a × (α → ℕ),
        x = pk.1.1 + fun r ↦ ∑ j, pk.2 j * a j r := by
  constructor
  · intro hx
    rw [mem_strictPosCone_iff] at hx
    rcases hx with ⟨c, hc, hx_eq⟩
    let k : α → ℕ := fun j ↦ Nat.ceil (c j) - 1
    let c' : α → ℝ := fun j ↦ c j - (k j : ℝ)
    have hceil_pos : ∀ j, 1 ≤ Nat.ceil (c j) := fun j ↦ Nat.ceil_pos.mpr (hc j)
    have hc'_mem : ∀ j, 0 < c' j ∧ c' j ≤ 1 := by
      intro j
      have hk_cast : (k j : ℝ) = (Nat.ceil (c j) : ℝ) - 1 := by
        simp only [k, Nat.cast_sub (hceil_pos j), Nat.cast_one]
      have hle1 : c' j ≤ 1 := by
        have hle_ceil : c j ≤ (Nat.ceil (c j) : ℝ) := Nat.le_ceil (c j)
        simp only [c', hk_cast]
        linarith
      have hpos : 0 < c' j := by
        by_contra hle
        push Not at hle
        have hck : c j ≤ (k j : ℝ) := by simp only [c'] at hle; linarith
        have hceil_le : Nat.ceil (c j) ≤ Nat.ceil (c j) - 1 := Nat.ceil_le.mpr hck
        have := hceil_pos j
        omega
      exact ⟨hpos, hle1⟩
    have hle_x : ∀ r : ι, ∑ j : α, k j * a j r ≤ x r := by
      intro r
      have heval := congrFun hx_eq r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
      have hreal : ((∑ j : α, k j * a j r : ℕ) : ℝ) ≤ (x r : ℝ) := by
        rw [heval]
        push_cast
        have hdiff : ∑ j : α, c j * (a j r : ℝ) - ∑ j : α, (k j : ℝ) * (a j r : ℝ) =
            ∑ j : α, c' j * (a j r : ℝ) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by simp only [c', sub_mul]
        have hnn : 0 ≤ ∑ j : α, c' j * (a j r : ℝ) :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc'_mem j).1.le (Nat.cast_nonneg (a j r))
        linarith
      exact Nat.cast_le.mp hreal
    let p : ι → ℕ := fun r ↦ x r - ∑ j : α, k j * a j r
    have hp_mem : p ∈ fundamentalParallelepiped a := by
      rw [mem_fundamentalParallelepiped_iff]
      refine ⟨c', hc'_mem, ?_⟩
      funext r
      have heval := congrFun hx_eq r
      simp only [p, Nat.cast_sub (hle_x r), Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        at heval ⊢
      rw [heval]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by simp only [c', sub_mul]
    have hx_decomp : x = p + fun r ↦ ∑ j : α, k j * a j r := by
      funext r
      simp only [p, Pi.add_apply]
      exact (Nat.sub_add_cancel (hle_x r)).symm
    refine ⟨(⟨p, hp_mem⟩, k), hx_decomp, ?_⟩
    rintro ⟨⟨p₂, hp₂⟩, k₂⟩ hdecomp₂
    rw [mem_fundamentalParallelepiped_iff] at hp₂
    rcases hp₂ with ⟨c₂, hc₂, hp₂_eq⟩
    have hsum_eq : ∑ j : α, (c₂ j + (k₂ j : ℝ)) • (fun r ↦ (a j r : ℝ)) =
        ∑ j : α, (c' j + (k j : ℝ)) • (fun r ↦ (a j r : ℝ)) := by
      have h1 : (fun r ↦ (x r : ℝ)) =
          ∑ j : α, (c₂ j + (k₂ j : ℝ)) • (fun r ↦ (a j r : ℝ)) := by
        funext r
        have hx2 := congrFun hdecomp₂ r
        have hp2r := congrFun hp₂_eq r
        simp only [Pi.add_apply] at hx2
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hp2r ⊢
        rw [hx2, Nat.cast_add, hp2r]
        push_cast
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ (add_mul (c₂ j) (k₂ j : ℝ) (a j r : ℝ)).symm
      have h2 : (fun r ↦ (x r : ℝ)) =
          ∑ j : α, (c' j + (k j : ℝ)) • (fun r ↦ (a j r : ℝ)) := by
        rw [hx_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [c', sub_add_cancel]
      exact h1.symm.trans h2
    have hdiff_zero : ∑ j : α, ((c₂ j + (k₂ j : ℝ)) - (c' j + (k j : ℝ))) •
        (fun r ↦ (a j r : ℝ)) = 0 := by
      calc ∑ j : α, ((c₂ j + (k₂ j : ℝ)) - (c' j + (k j : ℝ))) • (fun r ↦ (a j r : ℝ))
          = ∑ j : α, (c₂ j + (k₂ j : ℝ)) • (fun r ↦ (a j r : ℝ)) -
              ∑ j : α, (c' j + (k j : ℝ)) • (fun r ↦ (a j r : ℝ)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ _
        _ = 0 := sub_eq_zero.mpr hsum_eq
    have hcoeff := Fintype.linearIndependent_iff.mp hli _ hdiff_zero
    have hk_eq : k₂ = k := by
      funext j
      have hj : c₂ j + (k₂ j : ℝ) = c' j + (k j : ℝ) := sub_eq_zero.mp (hcoeff j)
      exact (eq_of_add_nat_eq_of_mem_Ioc (hc₂ j) (hc'_mem j) hj).1
    have hp_eq : p₂ = p := by
      funext r
      have h1 := congrFun hdecomp₂ r
      have h2 := congrFun hx_decomp r
      simp only [Pi.add_apply, hk_eq] at h1 h2
      exact Nat.add_right_cancel (h1.symm.trans h2)
    exact Prod.ext (Subtype.ext hp_eq) hk_eq
  · rintro ⟨⟨⟨p, hp⟩, k⟩, rfl, _⟩
    exact add_natCone_mem_strictPosCone hp k

/-- Every integer point in a simplicial cone generated by `a : α → ι → ℕ` lies in a unique
translate `p + ⨁_j ℕ a_j` with `p ∈ fundamentalParallelepiped a`. -/
theorem nat_mem_strictPosCone_iff_existsUnique [Fintype α]
    (a : α → ι → ℕ) (hli : LinearIndependent ℝ (fun j r ↦ (a j r : ℝ))) (x : ι → ℕ) :
    (fun r ↦ (x r : ℝ)) ∈ strictPosCone (fun j r ↦ (a j r : ℝ)) ↔
      ∃! p : fundamentalParallelepiped a, ∃ k : α → ℕ,
        x = p.1 + fun r ↦ ∑ j, k j * a j r := by
  rw [nat_mem_strictPosCone_iff_existsUnique_pair a hli x]
  constructor
  · rintro ⟨⟨p, k⟩, hpk, huniq⟩
    refine ⟨p, ⟨k, hpk⟩, ?_⟩
    rintro p' ⟨k', hp'k'⟩
    exact congrArg Prod.fst (huniq (p', k') hp'k')
  · rintro ⟨p, ⟨k, rfl⟩, _⟩
    exact (nat_mem_strictPosCone_iff_existsUnique_pair a hli _).mp
      (add_natCone_mem_strictPosCone p.2 k)

/-- The translates `p + natCone a` for `p ∈ fundamentalParallelepiped a` are pairwise disjoint
when `a` is `ℝ`-linearly independent. -/
theorem pairwiseDisjoint_translate_natCone [Fintype α]
    (a : α → ι → ℕ) (hli : LinearIndependent ℝ (fun j r ↦ (a j r : ℝ))) :
    (fundamentalParallelepiped a).PairwiseDisjoint
      (fun p ↦ (fun z ↦ (fun r ↦ (p r : ℝ)) + z) '' natCone a) := by
  intro p₁ hp₁ p₂ hp₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_translate_natCone_iff] at hy₁ hy₂
  rcases hy₁ with ⟨k₁, rfl⟩
  rcases hy₂ with ⟨k₂, hy₂⟩
  let x : ι → ℕ := p₁ + fun r ↦ ∑ j : α, k₁ j * a j r
  have hx₁ : x = p₁ + fun r ↦ ∑ j : α, k₁ j * a j r := rfl
  have hx₂ : x = p₂ + fun r ↦ ∑ j : α, k₂ j * a j r := by
    funext r
    exact Nat.cast_injective (congrFun hy₂ r)
  have hx_mem : (fun r ↦ (x r : ℝ)) ∈ strictPosCone (fun j r ↦ (a j r : ℝ)) :=
    add_natCone_mem_strictPosCone hp₁ k₁
  obtain ⟨p₀, _, huniq⟩ := (nat_mem_strictPosCone_iff_existsUnique a hli x).mp hx_mem
  have h1 : (⟨p₁, hp₁⟩ : fundamentalParallelepiped a) = p₀ := huniq ⟨p₁, hp₁⟩ ⟨k₁, hx₁⟩
  have h2 : (⟨p₂, hp₂⟩ : fundamentalParallelepiped a) = p₀ := huniq ⟨p₂, hp₂⟩ ⟨k₂, hx₂⟩
  exact hne (congrArg Subtype.val (h1.trans h2.symm))

/-- Lattice decomposition of a simplicial cone in `ℝ^ι`: the integer points of `strictPosCone a`
form the disjoint union of translates `p + natCone a` over `p ∈ fundamentalParallelepiped a`. -/
theorem strictPosCone_inter_nat_eq_biUnion_translate_natCone [Fintype α]
    (a : α → ι → ℕ) (hli : LinearIndependent ℝ (fun j r ↦ (a j r : ℝ))) :
    strictPosCone (fun j r ↦ (a j r : ℝ)) ∩
        {y : ι → ℝ | ∃ x : ι → ℕ, y = fun r ↦ (x r : ℝ)} =
      ⋃ p ∈ fundamentalParallelepiped a,
        (fun z ↦ (fun r ↦ (p r : ℝ)) + z) '' natCone a := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hy_cone, x, rfl⟩
    obtain ⟨⟨p, hp⟩, ⟨k, hxk⟩, _⟩ := (nat_mem_strictPosCone_iff_existsUnique a hli x).mp hy_cone
    refine ⟨p, hp, ?_⟩
    rw [mem_translate_natCone_iff]
    refine ⟨k, ?_⟩
    funext r
    have hxr := congrFun hxk r
    simp only [Pi.add_apply] at hxr
    rw [hxr]
  · rintro ⟨p, hp, hy⟩
    rw [mem_translate_natCone_iff] at hy
    rcases hy with ⟨k, rfl⟩
    let x : ι → ℕ := p + fun r ↦ ∑ j : α, k j * a j r
    have hxeq : (fun r ↦ ((p r + ∑ j : α, k j * a j r : ℕ) : ℝ)) = fun r ↦ (x r : ℝ) := rfl
    rw [hxeq]
    exact ⟨add_natCone_mem_strictPosCone hp k, x, rfl⟩

end FundamentalParallelepiped

end Papers.arxiv_2412_08354

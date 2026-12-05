module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Wawrykow, "Homology generators and
   relations for the ordered configuration space of a star graph", arXiv:2401.13821,
   https://arxiv.org/abs/2401.13821, DOI: https://doi.org/10.1090/btran/241. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13821.StarGraphConfig

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# Embedding `|K_n(Γ_k)| ↪ F_n(Γ_k)` and Radial Order Statistics

This module constructs the explicit $S_n$-equivariant embedding `starConfigEmbed` from
Lütgehetmann's $1$-dimensional cube complex $|K_n(\Gamma_k)|$ into $F_n(\Gamma_k)$,
together with the combinatorial vertex extraction map `configVertex`, radial order statistics
`minRadius`, `secondMinRadius`, continuous edge parameter `retractParam`, and local order
stability `eventually_ray_order`.

The continuous retraction `starConfigRetract`, strong deformation homotopy
`starConfigDeformHomotopy`, homotopy equivalence `F_n(Γ_k) ≃ₕ |K_n(Γ_k)|`, and the homology
and fundamental-group corollaries are established in
`Papers.arxiv_2401_13821.StarGraphHomotopy`.

## Main declarations

- `StarGraphConfig.raySlotRadius`, `StarGraphConfig.vertexParticleCoord`,
  `StarGraphConfig.starConfigComplex_cases`, `StarGraphConfig.starConfigEmbed`,
  `StarGraphConfig.starConfigEmbed_coord`, `StarGraphConfig.starConfigEmbed_smul`:
  piecewise-linear $S_n$-equivariant embedding $|K_n(\Gamma_k)| \hookrightarrow F_n(\Gamma_k)$.
- `StarGraphConfig.configOrder`, `StarGraphConfig.configRayList`,
  `StarGraphConfig.configVertex`, `StarGraphConfig.configVertex_smul`,
  `StarGraphConfig.minRadius`, `StarGraphConfig.secondMinRadius`,
  `StarGraphConfig.retractParam`, `StarGraphConfig.eventually_ray_order`:
  combinatorial vertex extraction, two smallest particle radii, continuous retraction parameter,
  and local stability of ray orderings.

## Source correspondence

References are to `RepStabStarGraphspostsubmissionfixes.tex`:

- `\label{cube complex for configuration space}` (embedding and order-statistic ingredients):
  `StarGraphConfig.starConfigEmbed`, `StarGraphConfig.starConfigEmbed_smul`,
  `StarGraphConfig.configVertex`, `StarGraphConfig.retractParam`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_13821

open AbstractSimplicialComplex CategoryTheory Limits Set Topology
open PaperLib.Topology
open scoped ContinuousMap unitInterval

namespace StarGraphConfig

/-! ### 1. Embedding `|K_n(Γ_k)| ↪ F_n(Γ_k)` -/

section Embedding

/-- Canonical radius `2/3 + a / (6 * m) ∈ [2/3, 5/6)` of the `a`-th particle on a length-`m` ray
for `n ≥ 2` (and `1` for `n = 1`). -/
def raySlotRadius (n m a : ℕ) : ℝ :=
  if n = 1 then 1 else (2 / 3 : ℝ) + (a : ℝ) / (6 * (m : ℝ))

lemma raySlotRadius_ge_two_thirds {n m a : ℕ} (hn : n ≠ 1) :
    (2 / 3 : ℝ) ≤ raySlotRadius n m a := by
  unfold raySlotRadius; rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
  have h : (0 : ℝ) ≤ (a : ℝ) / (6 * (m : ℝ)) := by positivity
  linarith

private lemma raySlotRadius_lt_five_sixths {n m a : ℕ} (hn : n ≠ 1) (ha : a < m) :
    raySlotRadius n m a < 5 / 6 := by
  unfold raySlotRadius; rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have ham : (a : ℝ) < (m : ℝ) := Nat.cast_lt.mpr ha
  have hdiv : (a : ℝ) / (6 * (m : ℝ)) < 1 / 6 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

lemma raySlotRadius_strictMono {n m : ℕ} (hn : n ≠ 1) (hm : 0 < m)
    {a b : ℕ} (hab : a < b) : raySlotRadius n m a < raySlotRadius n m b := by
  unfold raySlotRadius; simp only [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
  have hm' : (0 : ℝ) < 6 * (m : ℝ) := by positivity
  have hab' : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
  linarith [div_lt_div_of_pos_right hab' hm']

lemma raySlotRadius_zero {n m : ℕ} (hn : n ≠ 1) : raySlotRadius n m 0 = 2 / 3 := by
  unfold raySlotRadius; simp [hn]

/-- For `n = 1`, `raySlotRadius 1 m a = 1`. -/
@[simp]
lemma raySlotRadius_one (m a : ℕ) : raySlotRadius 1 m a = 1 := by
  unfold raySlotRadius; simp

private lemma raySlotRadius_mem_I {n m a : ℕ} (ha : a < m) :
    raySlotRadius n m a ∈ I := by
  by_cases hn : n = 1
  · subst hn; simp [raySlotRadius]
  · exact ⟨by linarith [raySlotRadius_ge_two_thirds (m := m) (a := a) hn],
      by linarith [raySlotRadius_lt_five_sixths hn ha]⟩

/-- Target barycentric coordinate vector in `Option (Fin k) → ℝ` of particle `p` at vertex `v` of
`K_n(Γ_k)`. -/
def vertexParticleCoord {k n : ℕ} (v : StarConfigVertex k n) (p : Fin n) (u : Option (Fin k)) : ℝ :=
  if v.center = some p then
    match u with | none => 1 | some _ => 0
  else
    match u with
    | none =>
      1 - ∑ j : Fin k, if p ∈ v.rays j then
        raySlotRadius n (v.rays j).length ((v.rays j).idxOf p) else 0
    | some j =>
      if p ∈ v.rays j then
        raySlotRadius n (v.rays j).length ((v.rays j).idxOf p) else 0

lemma vertexParticleCoord_center {k n : ℕ} {v : StarConfigVertex k n} {p : Fin n}
    (hp : v.center = some p) (u : Option (Fin k)) :
    vertexParticleCoord v p u = match u with | none => 1 | some _ => 0 := by
  unfold vertexParticleCoord; rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
  rfl

lemma vertexParticleCoord_ray_some {k n : ℕ} {v : StarConfigVertex k n} {p : Fin n}
    {j : Fin k} (hj : p ∈ v.rays j) (l : Fin k) :
    vertexParticleCoord v p (some l) =
      if l = j then raySlotRadius n (v.rays j).length ((v.rays j).idxOf p) else 0 := by
  have hnc : v.center ≠ some p := fun hc ↦ v.notMem_rays_of_center hc j hj
  unfold vertexParticleCoord
  rw [ite_eq_right_iff.mpr fun h ↦ (hnc h).elim]
  dsimp only
  by_cases hlj : l = j
  · subst hlj; simp [hj]
  · have hnot : p ∉ v.rays l := fun hl ↦ v.disjoint_rays hlj hl hj
    simp [hlj, hnot]

lemma vertexParticleCoord_ray_none {k n : ℕ} {v : StarConfigVertex k n} {p : Fin n}
    {j : Fin k} (hj : p ∈ v.rays j) :
    vertexParticleCoord v p none =
      1 - raySlotRadius n (v.rays j).length ((v.rays j).idxOf p) := by
  have hnc : v.center ≠ some p := fun hc ↦ v.notMem_rays_of_center hc j hj
  unfold vertexParticleCoord
  rw [ite_eq_right_iff.mpr fun h ↦ (hnc h).elim]
  dsimp only
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro l _ hlj
    have hnot : p ∉ v.rays l := fun hl ↦ v.disjoint_rays hlj hl hj
    simp [hnot]
  · intro h; exact (h (Finset.mem_univ j)).elim

private lemma vertexParticleCoord_nonneg {k n : ℕ} (v : StarConfigVertex k n) (p : Fin n)
    (u : Option (Fin k)) : 0 ≤ vertexParticleCoord v p u := by
  by_cases hc : v.center = some p
  · rw [vertexParticleCoord_center hc]; cases u <;> norm_num
  · obtain ⟨j, hj, _⟩ := v.existsUnique_ray_of_ne_center hc
    have hmem := raySlotRadius_mem_I (n := n) (List.idxOf_lt_length_of_mem hj)
    cases u with
    | none => rw [vertexParticleCoord_ray_none hj]; linarith [hmem.2]
    | some l =>
      rw [vertexParticleCoord_ray_some hj]; split_ifs
      · exact hmem.1
      · exact le_rfl

private lemma vertexParticleCoord_sum {k n : ℕ} (v : StarConfigVertex k n) (p : Fin n) :
    vertexParticleCoord v p none + ∑ j : Fin k, vertexParticleCoord v p (some j) = 1 := by
  by_cases hc : v.center = some p
  · simp [vertexParticleCoord_center hc]
  · obtain ⟨j, hj, _⟩ := v.existsUnique_ray_of_ne_center hc
    rw [vertexParticleCoord_ray_none hj,
      Finset.sum_eq_single j (fun l _ hlj ↦ by simp [vertexParticleCoord_ray_some hj, hlj])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp [vertexParticleCoord_ray_some hj]

private lemma vertexParticleCoord_smul {k n : ℕ} (g : Equiv.Perm (Fin n))
    (v : StarConfigVertex k n) (p : Fin n) (u : Option (Fin k)) :
    vertexParticleCoord (g • v) (g p) u = vertexParticleCoord v p u := by
  by_cases hc : v.center = some p
  · have hc' : (g • v).center = some (g p) := by simp [hc]
    rw [vertexParticleCoord_center hc', vertexParticleCoord_center hc]
  · obtain ⟨j, hj, _⟩ := v.existsUnique_ray_of_ne_center hc
    have hj' : g p ∈ (g • v).rays j := List.mem_map.mpr ⟨p, hj, rfl⟩
    have hidx : ((g • v).rays j).idxOf (g p) = (v.rays j).idxOf p := by
      simp only [StarConfigVertex.smul_rays]
      induction (v.rays j) with
      | nil => simp
      | cons a tl ih =>
        by_cases h : a = p
        · subst h; simp
        · have hg : g a ≠ g p := fun heq ↦ h (g.injective heq)
          simp [List.idxOf_cons_ne, h, hg, ih]
    have hlen : ((g • v).rays j).length = (v.rays j).length := by simp
    cases u with
    | none => rw [vertexParticleCoord_ray_none hj', vertexParticleCoord_ray_none hj, hidx, hlen]
    | some l => rw [vertexParticleCoord_ray_some hj', vertexParticleCoord_ray_some hj, hidx, hlen]

/-- Helper: every point `y : StarConfigComplexSpace k n` is either a vertex `w` (`y.1 w = 1`)
or lies in an open edge `{u, v}` with `u.center = some p`, `v = u.pushCenter p hp j`,
`y.1 u = 1 - s`, `y.1 v = s` (`s ∈ (0, 1)`). -/
lemma starConfigComplex_cases {k n : ℕ} (y : StarConfigComplexSpace k n) :
    (∃ w : StarConfigVertex k n, y.1 w = 1 ∧ ∀ w' ≠ w, y.1 w' = 0) ∨
    (∃ (u v : StarConfigVertex k n) (p : Fin n) (hp : u.center = some p) (j : Fin k),
      v = u.pushCenter p hp j ∧ 0 < y.1 u ∧ 0 < y.1 v ∧ y.1 u + y.1 v = 1 ∧
      ∀ w, w ≠ u → w ≠ v → y.1 w = 0) := by
  have hmem := TauCeti.mem_standardGeometricComplex_space_iff.mp y.2
  have hsupp := hmem.2.2
  rw [SimpleGraph.mem_toSimplicialComplex_iff] at hsupp
  have hsum : ∑ w : StarConfigVertex k n, y.1 w = 1 := by
    have h := hmem.2.1; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
  rcases Nat.le_iff_lt_or_eq.mp hsupp.2.1 with hlt | hcard2
  · have hcard1 : y.1.support.card = 1 := by
      have hpos := Finset.card_pos.mpr hsupp.1; omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
    left
    have hzero : ∀ w' ≠ w, y.1 w' = 0 := fun w' hne ↦
      Finsupp.notMem_support_iff.mp (by rw [hw]; simp [hne])
    have hw1 : y.1 w = 1 := by
      rw [← hsum, Finset.sum_eq_single w (fun w' _ hne ↦ hzero w' hne)
        (fun h ↦ (h (Finset.mem_univ w)).elim)]
    exact ⟨w, hw1, hzero⟩
  · obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hcard2
    have ha_mem : a ∈ y.1.support := by rw [hpair]; simp
    have hb_mem : b ∈ y.1.support := by rw [hpair]; simp
    have ha_pos : 0 < y.1 a :=
      lt_of_le_of_ne (hmem.1 a) (Ne.symm (Finsupp.mem_support_iff.mp ha_mem))
    have hb_pos : 0 < y.1 b :=
      lt_of_le_of_ne (hmem.1 b) (Ne.symm (Finsupp.mem_support_iff.mp hb_mem))
    have hzero : ∀ w, w ≠ a → w ≠ b → y.1 w = 0 := fun w hwa hwb ↦
      Finsupp.notMem_support_iff.mp (by rw [hpair]; simp [hwa, hwb])
    have hab_sum : y.1 a + y.1 b = 1 := by
      rw [← hsum]
      have hsum_supp : ∑ w : StarConfigVertex k n, y.1 w = ∑ w ∈ y.1.support, y.1 w :=
        (Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦
          Finsupp.notMem_support_iff.mp hw).symm
      rw [hsum_supp, hpair, Finset.sum_pair hab]
    have hadj : (starConfigGraph k n).Adj a b := hsupp.2.2 a ha_mem b hb_mem hab
    rcases hadj with ⟨p, hp, j, rfl⟩ | ⟨p, hp, j, rfl⟩
    · exact Or.inr ⟨a, a.pushCenter p hp j, p, hp, j, rfl, ha_pos, hb_pos, hab_sum, hzero⟩
    · exact Or.inr ⟨b, b.pushCenter p hp j, p, hp, j, rfl, hb_pos, ha_pos, by linarith,
        fun w hwb hwa ↦ hzero w hwa hwb⟩

/-- Coordinate function of particle `p` in `StarGraphSpace k` evaluated at `y : |K_n(Γ_k)|`:
convex combination `∑ w, y.1 w * vertexParticleCoord w p u`! -/
private def embedCoord {k n : ℕ} (y : StarConfigComplexSpace k n) (p : Fin n)
    (u : Option (Fin k)) : ℝ :=
  ∑ w : StarConfigVertex k n, y.1 w * vertexParticleCoord w p u

private lemma embedCoord_nonneg {k n : ℕ} (y : StarConfigComplexSpace k n) (p : Fin n)
    (u : Option (Fin k)) : 0 ≤ embedCoord y p u :=
  Finset.sum_nonneg fun w _ ↦
    mul_nonneg ((TauCeti.mem_standardGeometricComplex_space_iff.mp y.2).1 w)
      (vertexParticleCoord_nonneg w p u)

private lemma embedCoord_sum {k n : ℕ} (y : StarConfigComplexSpace k n) (p : Fin n) :
    embedCoord y p none + ∑ j : Fin k, embedCoord y p (some j) = 1 := by
  unfold embedCoord
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have h1 : ∀ w : StarConfigVertex k n,
      y.1 w * vertexParticleCoord w p none +
        ∑ j : Fin k, y.1 w * vertexParticleCoord w p (some j) = y.1 w := fun w ↦ by
    rw [← Finset.mul_sum, ← mul_add, vertexParticleCoord_sum, mul_one]
  simp_rw [h1]
  have hsum := (TauCeti.mem_standardGeometricComplex_space_iff.mp y.2).2.1
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsum

/-- On an edge `y = (1 - s) u + s v` with `v = u.pushCenter p₀ hp₀ j₀`, every particle `p` has
coordinate support contained in `{none, some j}` for a single ray `j`, and distinct particles
map to distinct points of `StarGraphSpace k`. -/
private lemma embedCoord_on_vertex {k n : ℕ} {y : StarConfigComplexSpace k n}
    {w : StarConfigVertex k n} (hw1 : y.1 w = 1) (hzero : ∀ w' ≠ w, y.1 w' = 0)
    (p : Fin n) (u : Option (Fin k)) :
    embedCoord y p u = vertexParticleCoord w p u := by
  unfold embedCoord
  rw [Finset.sum_eq_single w (fun w' _ hne ↦ by simp [hzero w' hne])
    (fun h ↦ (h (Finset.mem_univ w)).elim), hw1, one_mul]

private lemma embedCoord_on_edge {k n : ℕ} {y : StarConfigComplexSpace k n}
    {u v : StarConfigVertex k n} (huv : u ≠ v) (hzero : ∀ w, w ≠ u → w ≠ v → y.1 w = 0)
    (p : Fin n) (a : Option (Fin k)) :
    embedCoord y p a = y.1 u * vertexParticleCoord u p a + y.1 v * vertexParticleCoord v p a := by
  unfold embedCoord
  rw [← Finset.sum_subset (s₁ := {u, v}) (Finset.subset_univ _) fun w _ hw ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    simp [hzero w hw.1 hw.2]]
  rw [Finset.sum_pair huv]

private lemma embedCoord_support_mem {k n : ℕ} (y : StarConfigComplexSpace k n) (p : Fin n) :
    (Finsupp.equivFunOnFinite.symm (embedCoord y p)).support ∈
      (starSimpleGraph k).toSimplicialComplex := by
  have hne : (Finsupp.equivFunOnFinite.symm (embedCoord y p)).support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∀ a, embedCoord y p a = 0 := fun a ↦ by
      have := Finsupp.notMem_support_iff.mp (by rw [hempty]; simp : a ∉ _)
      simpa [Finsupp.equivFunOnFinite_symm_apply_apply] using this
    have hsum := embedCoord_sum y p
    simp [h0] at hsum
  rcases starConfigComplex_cases y with ⟨w, hw1, hzero⟩ |
      ⟨u, v, p₀, hp₀, j₀, rfl, _, _, _, hzero⟩
  · by_cases hpc : w.center = some p
    · have hsub : (Finsupp.equivFunOnFinite.symm (embedCoord y p)).support ⊆ {none} := by
        intro a ha
        simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply,
          embedCoord_on_vertex hw1 hzero, vertexParticleCoord_center hpc] at ha
        cases a with | none => simp | some _ => exact (ha rfl).elim
      rw [SimpleGraph.mem_toSimplicialComplex_iff]
      refine ⟨hne, (Finset.card_le_card hsub).trans (by simp), fun a ha b hb hab ↦ ?_⟩
      have ha' := Finset.mem_singleton.mp (hsub ha)
      have hb' := Finset.mem_singleton.mp (hsub hb)
      exact (hab (ha'.trans hb'.symm)).elim
    · obtain ⟨j, hj, _⟩ := w.existsUnique_ray_of_ne_center hpc
      refine subset_pair_mem_starComplex j hne fun a ha ↦ ?_
      simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply,
        embedCoord_on_vertex hw1 hzero] at ha
      cases a with
      | none => simp
      | some l =>
        rw [vertexParticleCoord_ray_some hj] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
          reduceCtorEq, false_or]
        by_contra hlj; exact ha (by simp [hlj])
  · have huv : u ≠ u.pushCenter p₀ hp₀ j₀ := fun h ↦ by
      have hc := congrArg StarConfigVertex.center h; simp [hp₀] at hc
    by_cases hpp : p = p₀
    · subst hpp
      have hjv : p ∈ (u.pushCenter p hp₀ j₀).rays j₀ := by simp
      refine subset_pair_mem_starComplex j₀ hne fun a ha ↦ ?_
      simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply,
        embedCoord_on_edge huv hzero] at ha
      cases a with
      | none => simp
      | some l =>
        rw [vertexParticleCoord_center hp₀, vertexParticleCoord_ray_some hjv] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
          reduceCtorEq, false_or]
        by_contra hlj; exact ha (by simp [hlj])
    · have hnc : u.center ≠ some p := by rw [hp₀]; exact fun h ↦ hpp (Option.some.inj h).symm
      obtain ⟨j, hj, _⟩ := u.existsUnique_ray_of_ne_center hnc
      have hjv : p ∈ (u.pushCenter p₀ hp₀ j₀).rays j := by
        simp only [StarConfigVertex.pushCenter_rays]; split_ifs with hjj
        · subst hjj; exact List.mem_cons_of_mem _ hj
        · exact hj
      refine subset_pair_mem_starComplex j hne fun a ha ↦ ?_
      simp only [Finsupp.mem_support_iff, Finsupp.equivFunOnFinite_symm_apply_apply,
        embedCoord_on_edge huv hzero] at ha
      cases a with
      | none => simp
      | some l =>
        rw [vertexParticleCoord_ray_some hj, vertexParticleCoord_ray_some hjv] at ha
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
          reduceCtorEq, false_or]
        by_contra hlj; exact ha (by simp [hlj])

/-- Point of `StarGraphSpace k` assigned to particle `p` at `y : |K_n(Γ_k)|`. -/
private def embedParticle {k n : ℕ} (y : StarConfigComplexSpace k n) (p : Fin n) :
    StarGraphSpace k :=
  mkStarGraphPoint (embedCoord y p) (embedCoord_nonneg y p) (embedCoord_sum y p)
    (embedCoord_support_mem y p)

private lemma embedParticle_injective {k n : ℕ} (y : StarConfigComplexSpace k n) :
    Function.Injective (embedParticle y) := by
  intro p q hpq
  by_contra hne
  have hn2 : n ≠ 1 := fun h1 ↦ hne (Subsingleton.elim (α := Fin n) (h := h1 ▸ inferInstance) p q)
  rcases starConfigComplex_cases y with ⟨w, hw1, hzero⟩ |
      ⟨u, v, p₀, hp₀, j₀, rfl, hu_pos, hv_pos, huv_sum, hzero⟩
  · by_cases hpc : w.center = some p
    · have hqc : w.center ≠ some q := by rw [hpc]; exact fun h ↦ hne (Option.some.inj h)
      obtain ⟨j, hj, _⟩ := w.existsUnique_ray_of_ne_center hqc
      have hcoord := congrArg (fun z : StarGraphSpace k ↦ z.1 (some j)) hpq
      simp only [embedParticle, mkStarGraphPoint_val, embedCoord_on_vertex hw1 hzero,
        vertexParticleCoord_center hpc, vertexParticleCoord_ray_some hj, ↓reduceIte] at hcoord
      linarith [raySlotRadius_ge_two_thirds (m := (w.rays j).length)
        (a := (w.rays j).idxOf q) hn2]
    · by_cases hqc : w.center = some q
      · obtain ⟨j, hj, _⟩ := w.existsUnique_ray_of_ne_center hpc
        have hcoord := congrArg (fun z : StarGraphSpace k ↦ z.1 (some j)) hpq
        simp only [embedParticle, mkStarGraphPoint_val, embedCoord_on_vertex hw1 hzero,
          vertexParticleCoord_center hqc, vertexParticleCoord_ray_some hj, ↓reduceIte] at hcoord
        linarith [raySlotRadius_ge_two_thirds (m := (w.rays j).length)
          (a := (w.rays j).idxOf p) hn2]
      · obtain ⟨jp, hjp, _⟩ := w.existsUnique_ray_of_ne_center hpc
        obtain ⟨jq, hjq, _⟩ := w.existsUnique_ray_of_ne_center hqc
        have hcoord := congrArg (fun z : StarGraphSpace k ↦ z.1 (some jp)) hpq
        simp only [embedParticle, mkStarGraphPoint_val, embedCoord_on_vertex hw1 hzero,
          vertexParticleCoord_ray_some hjp, vertexParticleCoord_ray_some hjq, ↓reduceIte] at hcoord
        by_cases hjeq : jp = jq
        · subst hjeq
          simp only [↓reduceIte] at hcoord
          have hidx_ne : (w.rays jp).idxOf p ≠ (w.rays jp).idxOf q := fun heq ↦ by
            have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hjp)
            have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hjq)
            exact hne (by rw [← h1, ← h2]; congr 1)
          have hlen_pos : 0 < (w.rays jp).length := List.length_pos_of_mem hjp
          rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
          · exact (raySlotRadius_strictMono hn2 hlen_pos hlt).ne hcoord
          · exact (raySlotRadius_strictMono hn2 hlen_pos hgt).ne hcoord.symm
        · simp only [ite_eq_right_iff.mpr fun h ↦ (hjeq h).elim] at hcoord
          linarith [raySlotRadius_ge_two_thirds (m := (w.rays jp).length)
            (a := (w.rays jp).idxOf p) hn2]
  · have huv : u ≠ u.pushCenter p₀ hp₀ j₀ := fun h ↦ by
      have hc := congrArg StarConfigVertex.center h; simp [hp₀] at hc
    -- `p₀` has ray coordinate `< 2/3` while every `x ≠ p₀` has ray coordinate `≥ 2/3`.
    have hp₀_coord : ∀ l : Fin k, embedCoord y p₀ (some l) =
        if l = j₀ then y.1 (u.pushCenter p₀ hp₀ j₀) * (2 / 3 : ℝ) else 0 := fun l ↦ by
      have hjv : p₀ ∈ (u.pushCenter p₀ hp₀ j₀).rays j₀ := by simp
      have hidx0 : ((u.pushCenter p₀ hp₀ j₀).rays j₀).idxOf p₀ = 0 := by simp
      rw [embedCoord_on_edge huv hzero, vertexParticleCoord_center hp₀,
        vertexParticleCoord_ray_some hjv, mul_zero, zero_add, hidx0, raySlotRadius_zero hn2]
      split_ifs <;> simp
    have hother_coord : ∀ (x : Fin n) (_ : x ≠ p₀) (j : Fin k) (_ : x ∈ u.rays j) (l : Fin k),
        embedCoord y x (some l) = if l = j then
          y.1 u * raySlotRadius n (u.rays j).length ((u.rays j).idxOf x) +
          y.1 (u.pushCenter p₀ hp₀ j₀) *
            raySlotRadius n ((u.pushCenter p₀ hp₀ j₀).rays j).length
              (((u.pushCenter p₀ hp₀ j₀).rays j).idxOf x) else 0 := fun x _ j hj l ↦ by
      have hjv : x ∈ (u.pushCenter p₀ hp₀ j₀).rays j := by
        simp only [StarConfigVertex.pushCenter_rays]; split_ifs with hjj
        · subst hjj; exact List.mem_cons_of_mem _ hj
        · exact hj
      rw [embedCoord_on_edge huv hzero, vertexParticleCoord_ray_some hj,
        vertexParticleCoord_ray_some hjv]
      split_ifs <;> simp
    by_cases hp0 : p = p₀
    · subst hp0
      have hne' : q ≠ p := fun h ↦ hne h.symm
      have hqc : u.center ≠ some q := by rw [hp₀]; exact fun h ↦ hne (Option.some.inj h)
      obtain ⟨jq, hjq, _⟩ := u.existsUnique_ray_of_ne_center hqc
      have hcoord := congrArg (fun z : StarGraphSpace k ↦ z.1 (some jq)) hpq
      simp only [embedParticle, mkStarGraphPoint_val, hp₀_coord,
        hother_coord q hne' jq hjq] at hcoord
      simp only [↓reduceIte] at hcoord
      have hge1 : (2 / 3 : ℝ) ≤ raySlotRadius n (u.rays jq).length ((u.rays jq).idxOf q) :=
        raySlotRadius_ge_two_thirds hn2
      have hge2 : (2 / 3 : ℝ) ≤
          raySlotRadius n ((u.pushCenter p hp₀ j₀).rays jq).length
            (((u.pushCenter p hp₀ j₀).rays jq).idxOf q) :=
        raySlotRadius_ge_two_thirds hn2
      have hrhs : (2 / 3 : ℝ) ≤
          y.1 u * raySlotRadius n (u.rays jq).length ((u.rays jq).idxOf q) +
          y.1 (u.pushCenter p hp₀ j₀) *
            raySlotRadius n ((u.pushCenter p hp₀ j₀).rays jq).length
              (((u.pushCenter p hp₀ j₀).rays jq).idxOf q) := by nlinarith
      split_ifs at hcoord <;> nlinarith
    · by_cases hq0 : q = p₀
      · subst hq0
        have hpc : u.center ≠ some p := by rw [hp₀]; exact fun h ↦ hp0 (Option.some.inj h).symm
        obtain ⟨jp, hjp, _⟩ := u.existsUnique_ray_of_ne_center hpc
        have hcoord := congrArg (fun z : StarGraphSpace k ↦ z.1 (some jp)) hpq
        simp only [embedParticle, mkStarGraphPoint_val, hp₀_coord,
          hother_coord p hp0 jp hjp] at hcoord
        simp only [↓reduceIte] at hcoord
        have hge1 := raySlotRadius_ge_two_thirds (m := (u.rays jp).length)
          (a := (u.rays jp).idxOf p) hn2
        have hge2 := raySlotRadius_ge_two_thirds
          (m := ((u.pushCenter q hp₀ j₀).rays jp).length)
          (a := ((u.pushCenter q hp₀ j₀).rays jp).idxOf p) hn2
        have hlhs : (2 / 3 : ℝ) ≤
            y.1 u * raySlotRadius n (u.rays jp).length ((u.rays jp).idxOf p) +
            y.1 (u.pushCenter q hp₀ j₀) *
              raySlotRadius n ((u.pushCenter q hp₀ j₀).rays jp).length
                (((u.pushCenter q hp₀ j₀).rays jp).idxOf p) := by nlinarith
        split_ifs at hcoord <;> nlinarith
      · have hpc : u.center ≠ some p := by rw [hp₀]; exact fun h ↦ hp0 (Option.some.inj h).symm
        have hqc : u.center ≠ some q := by rw [hp₀]; exact fun h ↦ hq0 (Option.some.inj h).symm
        obtain ⟨jp, hjp, _⟩ := u.existsUnique_ray_of_ne_center hpc
        obtain ⟨jq, hjq, _⟩ := u.existsUnique_ray_of_ne_center hqc
        have hcoord := congrArg (fun z : StarGraphSpace k ↦ z.1 (some jp)) hpq
        simp only [embedParticle, mkStarGraphPoint_val, hother_coord p hp0 jp hjp,
          hother_coord q hq0 jq hjq] at hcoord
        simp only [↓reduceIte] at hcoord
        by_cases hjeq : jp = jq
        · subst hjeq
          simp only [↓reduceIte] at hcoord
          have hidx_ne : (u.rays jp).idxOf p ≠ (u.rays jp).idxOf q := fun heq ↦ by
            have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hjp)
            have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hjq)
            exact hne (by rw [← h1, ← h2]; congr 1)
          have hlen_u : 0 < (u.rays jp).length := List.length_pos_of_mem hjp
          have hlen_v : 0 < ((u.pushCenter p₀ hp₀ j₀).rays jp).length := by
            rw [StarConfigVertex.pushCenter_rays]; split_ifs <;> [simp; exact hlen_u]
          have hidx_v : ∀ a b : Fin n, a ≠ p₀ → b ≠ p₀ →
              (u.rays jp).idxOf a < (u.rays jp).idxOf b →
              ((u.pushCenter p₀ hp₀ j₀).rays jp).idxOf a <
                ((u.pushCenter p₀ hp₀ j₀).rays jp).idxOf b := fun a b ha hb hlt ↦ by
            simp only [StarConfigVertex.pushCenter_rays]; split_ifs with hjj
            · subst hjj; rw [List.idxOf_cons_ne _ ha.symm, List.idxOf_cons_ne _ hb.symm]; omega
            · exact hlt
          rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
          · have h1 := raySlotRadius_strictMono hn2 hlen_u hlt
            have h2 := raySlotRadius_strictMono hn2 hlen_v (hidx_v p q hp0 hq0 hlt)
            nlinarith
          · have h1 := raySlotRadius_strictMono hn2 hlen_u hgt
            have h2 := raySlotRadius_strictMono hn2 hlen_v (hidx_v q p hq0 hp0 hgt)
            nlinarith
        · simp only [ite_eq_right_iff.mpr fun h ↦ (hjeq h).elim] at hcoord
          have hge1 := raySlotRadius_ge_two_thirds (m := (u.rays jp).length)
            (a := (u.rays jp).idxOf p) hn2
          have hge2 := raySlotRadius_ge_two_thirds
            (m := ((u.pushCenter p₀ hp₀ j₀).rays jp).length)
            (a := ((u.pushCenter p₀ hp₀ j₀).rays jp).idxOf p) hn2
          nlinarith

/-- The continuous `S_n`-equivariant embedding `ι : |K_n(Γ_k)| ↪ F_n(Γ_k)`. -/
def starConfigEmbed (k n : ℕ) :
    C(StarConfigComplexSpace k n, OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) where
  toFun y := ⟨embedParticle y, embedParticle_injective y⟩
  continuous_toFun := OrderedConfigurationSpace.continuous_iff.mpr fun p ↦
    continuous_realization_iff.mpr fun u ↦ by
      have hcoord : (fun y : StarConfigComplexSpace k n ↦
          ((⟨embedParticle y, embedParticle_injective y⟩ :
            OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) p).1 u) =
          fun y ↦ embedCoord y p u := funext fun y ↦
            mkStarGraphPoint_val (embedCoord y p) (embedCoord_nonneg y p)
              (embedCoord_sum y p) (embedCoord_support_mem y p) u
      rw [hcoord]
      unfold embedCoord
      have hterm : ∀ w : StarConfigVertex k n, Continuous (fun y : StarConfigComplexSpace k n ↦
          y.1 w * vertexParticleCoord w p u) := fun w ↦
        ((continuous_apply w).comp
          (continuous_realization_coe (starConfigGraph k n).toSimplicialComplex)).mul
          continuous_const
      refine Finset.induction_on (Finset.univ : Finset (StarConfigVertex k n))
        (by simpa using continuous_const) (fun w s hw ih ↦ ?_)
      simp_rw [Finset.sum_insert hw]
      exact (hterm w).add ih

/-- Coordinate evaluation of `starConfigEmbed k n y p`. -/
lemma starConfigEmbed_coord {k n : ℕ} (y : StarConfigComplexSpace k n) (p : Fin n)
    (u : Option (Fin k)) :
    (starConfigEmbed k n y p).1 u =
      ∑ w : StarConfigVertex k n, y.1 w * vertexParticleCoord w p u := by
  change (embedParticle y p).1 u = embedCoord y p u
  exact mkStarGraphPoint_val (embedCoord y p) (embedCoord_nonneg y p)
    (embedCoord_sum y p) (embedCoord_support_mem y p) u

/-- `starConfigEmbed` is `S_n`-equivariant. -/
theorem starConfigEmbed_smul (k n : ℕ) (g : Equiv.Perm (Fin n))
    (y : StarConfigComplexSpace k n) :
    starConfigEmbed k n (g • y) = g • starConfigEmbed k n y := by
  refine OrderedConfigurationSpace.ext fun p ↦ Subtype.ext <| Finsupp.ext fun u ↦ ?_
  rw [OrderedConfigurationSpace.perm_smul_apply, starConfigEmbed_coord, starConfigEmbed_coord]
  simp only [smul_starConfigComplex_val]
  refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun w ↦ ?_
  change y.1 (g⁻¹ • w) * vertexParticleCoord w p u =
    y.1 (g⁻¹ • w) * vertexParticleCoord (g⁻¹ • w) (g⁻¹ p) u
  congr 1
  have h := vertexParticleCoord_smul g (g⁻¹ • w) (g⁻¹ p) u
  rw [smul_inv_smul, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  exact h

end Embedding

/-! ### 2. Combinatorial vertex extraction and radial order statistics -/

section ConfigOrder

/-- Strict radius-first linear order on `Fin n` associated to a configuration `x`. -/
def configOrder {k n : ℕ} (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n))
    (a b : Fin n) : Prop :=
  starRadius (x a) < starRadius (x b) ∨ (starRadius (x a) = starRadius (x b) ∧ a ≤ b)

private lemma configOrder_trans {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) {a b c : Fin n}
    (h1 : configOrder x a b) (h2 : configOrder x b c) : configOrder x a c := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩

private lemma configOrder_antisymm {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) {a b : Fin n}
    (h1 : configOrder x a b) (h2 : configOrder x b a) : a = b := by
  rcases h1 with h1 | ⟨_, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact (lt_asymm h1 h2).elim
  · exact (lt_irrefl _ (e2 ▸ h1)).elim
  · exact (lt_irrefl _ (h2.trans_eq (by linarith))).elim
  · exact le_antisymm l1 l2

private lemma configOrder_total {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (a b : Fin n) :
    configOrder x a b ∨ configOrder x b a := by
  rcases lt_trichotomy (starRadius (x a)) (starRadius (x b)) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total a b with hab | hba
    · exact Or.inl (Or.inr ⟨h, hab⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hba⟩)
  · exact Or.inr (Or.inl h)

/-- Ordered list of particles of `x` on ray `j`, sorted by strictly increasing radius. -/
def configRayList {k n : ℕ} (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n))
    (j : Fin k) : List (Fin n) := by
  classical
  have : Std.Total (configOrder x) := ⟨configOrder_total x⟩
  have : IsTrans (Fin n) (configOrder x) := ⟨fun _ _ _ ↦ configOrder_trans x⟩
  have : Std.Antisymm (configOrder x) := ⟨fun _ _ ↦ configOrder_antisymm x⟩
  exact (Finset.univ.filter fun p : Fin n ↦ 0 < (x p).1 (some j)).sort (configOrder x)

/-- Membership characterization for `configRayList`. -/
lemma mem_configRayList {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (j : Fin k) (p : Fin n) :
    p ∈ configRayList x j ↔ 0 < (x p).1 (some j) := by
  classical
  unfold configRayList
  simp only [Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `configRayList x j` has no duplicates. -/
lemma nodup_configRayList {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (j : Fin k) :
    (configRayList x j).Nodup := by
  classical
  have : Std.Total (configOrder x) := ⟨configOrder_total x⟩
  have : IsTrans (Fin n) (configOrder x) := ⟨fun _ _ _ ↦ configOrder_trans x⟩
  have : Std.Antisymm (configOrder x) := ⟨fun _ _ ↦ configOrder_antisymm x⟩
  unfold configRayList
  exact Finset.sort_nodup _ _

/-- `configRayList x j` is sorted by strictly increasing radius. -/
lemma pairwise_lt_configRayList {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (j : Fin k) :
    (configRayList x j).Pairwise (fun a b ↦ starRadius (x a) < starRadius (x b)) := by
  classical
  have : Std.Total (configOrder x) := ⟨configOrder_total x⟩
  have : IsTrans (Fin n) (configOrder x) := ⟨fun _ _ _ ↦ configOrder_trans x⟩
  have : Std.Antisymm (configOrder x) := ⟨fun _ _ ↦ configOrder_antisymm x⟩
  have hpw : (configRayList x j).Pairwise (configOrder x) := by
    unfold configRayList; exact Finset.pairwise_sort _ _
  have hnd := nodup_configRayList x j
  have hmem : ∀ a ∈ configRayList x j, 0 < (x a).1 (some j) := fun a ha ↦
    (mem_configRayList x j a).mp ha
  have hpw' : (configRayList x j).Pairwise
      (fun a b ↦ a ≠ b ∧ 0 < (x a).1 (some j) ∧ 0 < (x b).1 (some j) ∧ configOrder x a b) := by
    refine List.pairwise_iff_getElem.mpr fun i₁ i₂ hi₁ hi₂ hlt ↦ ?_
    refine ⟨fun heq ↦ hlt.ne ((List.Nodup.getElem_inj_iff hnd).mp heq),
      hmem _ (List.getElem_mem hi₁), hmem _ (List.getElem_mem hi₂),
      List.pairwise_iff_getElem.mp hpw i₁ i₂ hi₁ hi₂ hlt⟩
  exact hpw'.imp fun {a b} ⟨hne, ha, hb, hord⟩ ↦ by
    rcases hord with hlt | ⟨heq, _⟩
    · exact hlt
    · exfalso
      have hxab : x a = x b := by
        rw [eq_starPoint_of_coord_pos ha, eq_starPoint_of_coord_pos hb]
        congr 1; exact Subtype.ext heq
      exact hne (x.injective hxab)

/-- Uniqueness of strictly radius-ordered lists with the same membership. -/
lemma list_eq_of_pairwise_lt {α : Type*} {r : α → ℝ} {L₁ L₂ : List α}
    (h1 : L₁.Pairwise (fun a b ↦ r a < r b)) (h2 : L₂.Pairwise (fun a b ↦ r a < r b))
    (hmem : ∀ a, a ∈ L₁ ↔ a ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b tl => exfalso; exact (List.not_mem_nil (a := b)) ((hmem b).mpr (by simp))
  | cons a tl₁ ih =>
    cases L₂ with
    | nil => exfalso; exact (List.not_mem_nil (a := a)) ((hmem a).mp (by simp))
    | cons b tl₂ =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        by_contra hne
        have ha2 : a ∈ tl₂ := (List.mem_cons.mp ((hmem a).mp (by simp))).resolve_left hne
        have hb1 : b ∈ tl₁ :=
          (List.mem_cons.mp ((hmem b).mpr (by simp))).resolve_left (fun h ↦ hne h.symm)
        exact lt_asymm (h1.1 b hb1) (h2.1 a ha2)
      subst hab
      congr 1
      refine ih h1.2 h2.2 fun c ↦ ?_
      have hna1 : a ∉ tl₁ := fun ha ↦ lt_irrefl _ (h1.1 a ha)
      have hna2 : a ∉ tl₂ := fun ha ↦ lt_irrefl _ (h2.1 a ha)
      constructor
      · intro hc
        have hne : c ≠ a := fun h ↦ hna1 (h ▸ hc)
        exact (List.mem_cons.mp ((hmem c).mp (List.mem_cons_of_mem a hc))).resolve_left hne
      · intro hc
        have hne : c ≠ a := fun h ↦ hna2 (h ▸ hc)
        exact (List.mem_cons.mp ((hmem c).mpr (List.mem_cons_of_mem a hc))).resolve_left hne

/-- The combinatorial vertex of `K_n(Γ_k)` determined by `x : F_n(Γ_k)`: records any particle at
`starCenter k` and the strictly radius-ordered ray lists `configRayList x`. -/
def configVertex {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) : StarConfigVertex k n := by
  classical
  let c : Option (Fin n) :=
    if h : ∃ p : Fin n, x p = starCenter k then some (Classical.choose h) else none
  have hc_iff : ∀ p : Fin n, c = some p ↔ x p = starCenter k := fun p ↦ by
    dsimp only [c]
    split_ifs with h
    · simp only [Option.some.injEq]
      exact ⟨fun heq ↦ heq ▸ Classical.choose_spec h,
        fun hp ↦ x.injective ((Classical.choose_spec h).trans hp.symm)⟩
    · simp only [false_iff]
      intro hp; exact h ⟨p, hp⟩
  refine ⟨c, configRayList x, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · cases c <;> simp
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ ↦ nodup_configRayList x j, ?_⟩
      refine List.pairwise_iff_getElem.mpr fun i₁ i₂ hi₁ hi₂ hlt ↦ ?_
      simp only [Function.onFun, List.getElem_finRange]
      intro p hp₁ hp₂
      rw [mem_configRayList] at hp₁ hp₂
      have hne : (⟨i₂, by simpa using hi₂⟩ : Fin k) ≠ ⟨i₁, by simpa using hi₁⟩ := fun h ↦
        hlt.ne (congrArg Fin.val h).symm
      exact hp₂.ne' (starGraph_coord_eq_zero_of_ne hne hp₁)
    · intro p hp q hq heq
      subst heq
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hq
      have hcp : c = some p := by
        cases hc : c with
        | none => simp [hc] at hp
        | some r => simp only [hc, Option.toList_some, List.mem_singleton] at hp; rw [hp]
      have hxc := (hc_iff p).mp hcp
      have hjpos := (mem_configRayList x j p).mp hj
      rw [hxc, starCenter_val_some] at hjpos
      exact lt_irrefl 0 hjpos
  · intro p
    by_cases hpc : x p = starCenter k
    · exact List.mem_append_left _ (by simp [(hc_iff p).mpr hpc])
    · obtain ⟨j, hj, _⟩ := existsUnique_ray_of_ne_center hpc
      exact List.mem_append_right _
        (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, (mem_configRayList x j p).mpr hj⟩)

/-- Center characterization of `configVertex x`. -/
lemma configVertex_center_iff {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (p : Fin n) :
    (configVertex x).center = some p ↔ x p = starCenter k := by
  classical
  change (if h : ∃ q : Fin n, x q = starCenter k then some (Classical.choose h) else none) =
    some p ↔ x p = starCenter k
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun heq ↦ heq ▸ Classical.choose_spec h,
      fun hp ↦ x.injective ((Classical.choose_spec h).trans hp.symm)⟩
  · simp only [false_iff]
    intro hp; exact h ⟨p, hp⟩

/-- Centerless characterization of `configVertex x`. -/
lemma configVertex_center_none_iff {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    (configVertex x).center = none ↔ ∀ p : Fin n, x p ≠ starCenter k := by
  cases hc : (configVertex x).center with
  | none =>
    simp only [true_iff]; intro p hp
    have := (configVertex_center_iff x p).mpr hp; simp [hc] at this
  | some p =>
    simp only [reduceCtorEq, false_iff, not_forall, not_not]
    exact ⟨p, (configVertex_center_iff x p).mp hc⟩

/-- Ray list of `configVertex x`. -/
lemma configVertex_rays {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (j : Fin k) :
    (configVertex x).rays j = configRayList x j := by
  unfold configVertex; rfl

/-- `configVertex` is `S_n`-equivariant. -/
lemma configVertex_smul {k n : ℕ} (g : Equiv.Perm (Fin n))
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    configVertex (g • x) = g • configVertex x := by
  refine StarConfigVertex.ext ?_ (funext fun j ↦ ?_)
  · cases hc : (configVertex x).center with
    | none =>
      simp only [StarConfigVertex.smul_center, hc, Option.map_none]
      rw [configVertex_center_none_iff]
      intro p; rw [OrderedConfigurationSpace.perm_smul_apply]
      exact (configVertex_center_none_iff x).mp hc (g⁻¹ p)
    | some p =>
      simp only [StarConfigVertex.smul_center, hc, Option.map_some]
      rw [configVertex_center_iff, OrderedConfigurationSpace.perm_smul_apply,
        Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      exact (configVertex_center_iff x p).mp hc
  · simp only [StarConfigVertex.smul_rays, configVertex_rays]
    refine list_eq_of_pairwise_lt (r := fun p ↦ starRadius ((g • x) p))
      (pairwise_lt_configRayList (g • x) j) ?_ fun p ↦ ?_
    · rw [List.pairwise_map]
      exact (pairwise_lt_configRayList x j).imp fun {a b} hlt ↦ by
        simpa only [OrderedConfigurationSpace.perm_smul_apply, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply] using hlt
    · rw [mem_configRayList, OrderedConfigurationSpace.perm_smul_apply, List.mem_map]
      constructor
      · intro hp
        exact ⟨g⁻¹ p, (mem_configRayList x j (g⁻¹ p)).mpr hp,
          by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]⟩
      · rintro ⟨q, hq, rfl⟩
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        exact (mem_configRayList x j q).mp hq

/-- Smallest particle radius `ρ₁(x)` for `n ≥ 1`. -/
def minRadius {k n : ℕ} (hn : 1 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) : ℝ :=
  Finset.inf' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun p ↦ starRadius (x p))

/-- Second-smallest particle radius `ρ₂(x) = min_{p ≠ q} max(ρ(x, p), ρ(x, q))` for `n ≥ 2`. -/
def secondMinRadius {k n : ℕ} (hn : 2 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) : ℝ :=
  Finset.inf' (Finset.univ.offDiag : Finset (Fin n × Fin n))
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _,
        fun h ↦ by have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega⟩⟩
    (fun pq ↦ max (starRadius (x pq.1)) (starRadius (x pq.2)))

private lemma continuous_finset_inf' {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (hs : s.Nonempty) (f : α → X → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ s.inf' hs (fun a ↦ f a x)) := by
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a t ha ih =>
    by_cases ht : t.Nonempty
    · have hfn : (fun x ↦ (Finset.cons a t ha).inf' hs (fun b ↦ f b x)) =
          fun x ↦ min (f a x) (t.inf' ht (fun b ↦ f b x)) :=
        funext fun x ↦ Finset.inf'_cons ht (fun b ↦ f b x)
      rw [hfn]
      exact (hf a (Finset.mem_cons_self a t)).min
        (ih ht fun b hb ↦ hf b (Finset.mem_cons.mpr (Or.inr hb)))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have hfn : (fun x ↦ (Finset.cons a ∅ ha).inf' hs (fun b ↦ f b x)) = f a :=
        funext fun x ↦ by simp
      rw [hfn]; exact hf a (Finset.mem_cons_self a ∅)

/-- `minRadius` is continuous. -/
lemma continuous_minRadius {k n : ℕ} (hn : 1 ≤ n) : Continuous (minRadius (k := k) hn) :=
  continuous_finset_inf' _ _ _ fun p _ ↦
    (continuous_starRadius k).comp (OrderedConfigurationSpace.continuous_eval p)

/-- `secondMinRadius` is continuous. -/
lemma continuous_secondMinRadius {k n : ℕ} (hn : 2 ≤ n) :
    Continuous (secondMinRadius (k := k) hn) :=
  continuous_finset_inf' _ _ _ fun pq _ ↦
    ((continuous_starRadius k).comp (OrderedConfigurationSpace.continuous_eval pq.1)).max
      ((continuous_starRadius k).comp (OrderedConfigurationSpace.continuous_eval pq.2))

/-- Lower bound helper for `minRadius`. -/
lemma le_minRadius {k n : ℕ} (hn : 1 ≤ n)
    {x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)} {c : ℝ}
    (hc : ∀ p : Fin n, c ≤ starRadius (x p)) : c ≤ minRadius hn x :=
  (Finset.le_inf'_iff _ _).mpr fun p _ ↦ hc p

/-- `minRadius hn x ≥ 0`. -/
lemma minRadius_nonneg {k n : ℕ} (hn : 1 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) : 0 ≤ minRadius hn x :=
  le_minRadius hn fun p ↦ starRadius_nonneg (x p)

/-- `minRadius hn x ≤ starRadius (x p)` for every `p`. -/
lemma minRadius_le {k n : ℕ} (hn : 1 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (p : Fin n) :
    minRadius hn x ≤ starRadius (x p) :=
  Finset.inf'_le _ (Finset.mem_univ p)

/-- `minRadius` is attained by some particle. -/
lemma exists_minRadius {k n : ℕ} (hn : 1 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    ∃ p : Fin n, starRadius (x p) = minRadius hn x := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun p ↦ starRadius (x p))
  exact ⟨p, hp.symm⟩

/-- Lower bound helper for `secondMinRadius`. -/
lemma le_secondMinRadius {k n : ℕ} (hn : 2 ≤ n)
    {x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)} {c : ℝ}
    (hc : ∀ p q : Fin n, p ≠ q → c ≤ max (starRadius (x p)) (starRadius (x q))) :
    c ≤ secondMinRadius hn x :=
  (Finset.le_inf'_iff _ _).mpr fun pq hpq ↦ hc pq.1 pq.2 (Finset.mem_offDiag.mp hpq).2.2

/-- Strict positivity of `secondMinRadius` on `F_n(Γ_k)` (`n ≥ 2`). -/
lemma secondMinRadius_pos {k n : ℕ} (hn : 2 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) : 0 < secondMinRadius hn x := by
  refine (Finset.lt_inf'_iff _).mpr fun pq hpq ↦ ?_
  have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
  by_cases hp : starRadius (x pq.1) = 0
  · have hq : starRadius (x pq.2) ≠ 0 := fun hq0 ↦
      hne (x.injective ((starRadius_eq_zero_iff.mp hp).trans (starRadius_eq_zero_iff.mp hq0).symm))
    exact lt_max_of_lt_right (lt_of_le_of_ne (starRadius_nonneg (x pq.2)) (Ne.symm hq))
  · exact lt_max_of_lt_left (lt_of_le_of_ne (starRadius_nonneg (x pq.1)) (Ne.symm hp))

/-- Upper bound `secondMinRadius hn x ≤ max (starRadius (x p)) (starRadius (x q))` for `p ≠ q`. -/
lemma secondMinRadius_le_max {k n : ℕ} (hn : 2 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) {p q : Fin n} (hpq : p ≠ q) :
    secondMinRadius hn x ≤ max (starRadius (x p)) (starRadius (x q)) := by
  unfold secondMinRadius
  exact Finset.inf'_le
    (f := fun pq : Fin n × Fin n ↦ max (starRadius (x pq.1)) (starRadius (x pq.2)))
    (b := (p, q)) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ p, Finset.mem_univ q, hpq⟩)

/-- `minRadius` is `S_n`-invariant. -/
lemma minRadius_smul {k n : ℕ} (hn : 1 ≤ n) (g : Equiv.Perm (Fin n))
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    minRadius hn (g • x) = minRadius hn x :=
  le_antisymm
    (le_minRadius hn fun p ↦ by
      simpa [OrderedConfigurationSpace.perm_smul_apply] using minRadius_le hn (g • x) (g p))
    (le_minRadius hn fun p ↦ by
      rw [OrderedConfigurationSpace.perm_smul_apply]
      exact minRadius_le hn x (g⁻¹ p))

/-- `secondMinRadius` is `S_n`-invariant. -/
lemma secondMinRadius_smul {k n : ℕ} (hn : 2 ≤ n) (g : Equiv.Perm (Fin n))
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    secondMinRadius hn (g • x) = secondMinRadius hn x :=
  le_antisymm
    (le_secondMinRadius hn fun p q hne ↦ by
      simpa [OrderedConfigurationSpace.perm_smul_apply] using
        secondMinRadius_le_max hn (g • x) (g.injective.ne hne))
    (le_secondMinRadius hn fun p q hne ↦ by
      rw [OrderedConfigurationSpace.perm_smul_apply, OrderedConfigurationSpace.perm_smul_apply]
      exact secondMinRadius_le_max hn x (g⁻¹.injective.ne hne))

/-- If `starRadius (x p) < secondMinRadius hn x`, then every `q ≠ p` has
`secondMinRadius hn x ≤ starRadius (x q)`. -/
lemma secondMinRadius_le_of_ne {k n : ℕ} (hn : 2 ≤ n)
    {x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)} {p q : Fin n}
    (hp : starRadius (x p) < secondMinRadius hn x) (hpq : q ≠ p) :
    secondMinRadius hn x ≤ starRadius (x q) := by
  have hmax := secondMinRadius_le_max hn x hpq.symm
  rcases max_cases (starRadius (x p)) (starRadius (x q)) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Continuous edge parameter `s(x) = min 1 (ρ₁(x) / min (2/3) ρ₂(x)) ∈ [0, 1]` for `n ≥ 2`. -/
def retractParam {k n : ℕ} (hn : 2 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) : ℝ :=
  min 1 (minRadius (by omega) x / min (2 / 3 : ℝ) (secondMinRadius hn x))

lemma retractParam_nonneg {k n : ℕ} (hn : 2 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) : 0 ≤ retractParam hn x := by
  unfold retractParam
  exact le_min zero_le_one (div_nonneg (minRadius_nonneg _ x)
    (lt_min (by norm_num) (secondMinRadius_pos hn x)).le)

lemma retractParam_le_one {k n : ℕ} (hn : 2 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) : retractParam hn x ≤ 1 :=
  min_le_left _ _

lemma continuous_retractParam {k n : ℕ} (hn : 2 ≤ n) : Continuous (retractParam (k := k) hn) := by
  unfold retractParam
  exact continuous_const.min ((continuous_minRadius (by omega)).div
    (continuous_const.min (continuous_secondMinRadius hn))
    fun x ↦ (lt_min (by norm_num) (secondMinRadius_pos hn x)).ne')

lemma retractParam_smul {k n : ℕ} (hn : 2 ≤ n) (g : Equiv.Perm (Fin n))
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    retractParam hn (g • x) = retractParam hn x := by
  simp only [retractParam, minRadius_smul, secondMinRadius_smul]

lemma retractParam_eq_zero_iff {k n : ℕ} (hn : 2 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    retractParam hn x = 0 ↔ ∃ p : Fin n, x p = starCenter k := by
  have hden : 0 < min (2 / 3 : ℝ) (secondMinRadius hn x) :=
    lt_min (by norm_num) (secondMinRadius_pos hn x)
  unfold retractParam
  constructor
  · intro h
    have hdiv : minRadius (by omega) x / min (2 / 3 : ℝ) (secondMinRadius hn x) = 0 := by
      rcases min_cases (1 : ℝ) (minRadius (by omega) x / min (2 / 3 : ℝ) (secondMinRadius hn x))
        with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
    have hmin0 : minRadius (by omega) x = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hden.ne'
    obtain ⟨p, hp⟩ := exists_minRadius (by omega) x
    exact ⟨p, starRadius_eq_zero_iff.mp (hp.trans hmin0)⟩
  · rintro ⟨p, hp⟩
    have hle : minRadius (by omega) x ≤ 0 := by
      have := minRadius_le (by omega) x p; rwa [hp, starRadius_starCenter] at this
    have hmin0 : minRadius (by omega) x = 0 := le_antisymm hle (minRadius_nonneg _ x)
    simp [hmin0]

lemma minRadius_lt_secondMinRadius_of_retractParam_lt_one {k n : ℕ} (hn : 2 ≤ n)
    {x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)} (hs : retractParam hn x < 1) :
    minRadius (by omega) x < secondMinRadius hn x := by
  have hden : 0 < min (2 / 3 : ℝ) (secondMinRadius hn x) :=
    lt_min (by norm_num) (secondMinRadius_pos hn x)
  unfold retractParam at hs
  have hdiv : minRadius (by omega) x / min (2 / 3 : ℝ) (secondMinRadius hn x) < 1 := by
    by_contra hge; push Not at hge; rw [min_eq_left hge] at hs; exact lt_irrefl 1 hs
  exact lt_of_lt_of_le ((div_lt_one hden).mp hdiv) (min_le_right _ _)

/-- Local stability lemma for `configRayList`. -/
lemma eventually_ray_order {k n : ℕ}
    (x₀ : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (S : Finset (Fin n)) :
    ∀ᶠ x in nhds x₀,
      (∀ p ∈ S, ∀ j : Fin k, 0 < (x₀ p).1 (some j) → 0 < (x p).1 (some j)) ∧
      (∀ p ∈ S, ∀ q ∈ S, starRadius (x₀ p) < starRadius (x₀ q) →
        starRadius (x p) < starRadius (x q)) := by
  have h1 : ∀ p ∈ S, ∀ j : Fin k, 0 < (x₀ p).1 (some j) →
      ∀ᶠ x in nhds x₀, 0 < (x p).1 (some j) := fun p _ j hj ↦ by
    have hcont : Continuous (fun x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n) ↦
        (x p).1 (some j)) :=
      ((continuous_apply (some j)).comp
        (continuous_realization_coe (starSimpleGraph k).toSimplicialComplex)).comp
        (OrderedConfigurationSpace.continuous_eval p)
    exact (isOpen_lt continuous_const hcont).mem_nhds hj
  have h2 : ∀ p ∈ S, ∀ q ∈ S, starRadius (x₀ p) < starRadius (x₀ q) →
      ∀ᶠ x in nhds x₀, starRadius (x p) < starRadius (x q) := fun p _ q _ hlt ↦
    (isOpen_lt ((continuous_starRadius k).comp (OrderedConfigurationSpace.continuous_eval p))
      ((continuous_starRadius k).comp (OrderedConfigurationSpace.continuous_eval q))).mem_nhds hlt
  have hA : ∀ᶠ x in nhds x₀, ∀ p ∈ S, ∀ j : Fin k, 0 < (x₀ p).1 (some j) → 0 < (x p).1 (some j) :=
    Filter.eventually_all_finset S |>.mpr fun p hp ↦
      Filter.eventually_all.mpr fun j ↦
        if hj : 0 < (x₀ p).1 (some j) then (h1 p hp j hj).mono fun _ hx _ ↦ hx
        else Filter.Eventually.of_forall fun _ h ↦ (hj h).elim
  have hB : ∀ᶠ x in nhds x₀, ∀ p ∈ S, ∀ q ∈ S,
      starRadius (x₀ p) < starRadius (x₀ q) → starRadius (x p) < starRadius (x q) :=
    Filter.eventually_all_finset S |>.mpr fun p hp ↦
      Filter.eventually_all_finset S |>.mpr fun q hq ↦
        if hlt : starRadius (x₀ p) < starRadius (x₀ q) then (h2 p hp q hq hlt).mono fun _ hx _ ↦ hx
        else Filter.Eventually.of_forall fun _ h ↦ (hlt h).elim
  exact hA.and hB

/-- Definitional formula for `retractParam`. -/
lemma retractParam_def {k n : ℕ} (hn : 2 ≤ n)
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) :
    retractParam hn x =
      min 1 (minRadius (by omega) x / min (2 / 3 : ℝ) (secondMinRadius hn x)) := by
  unfold retractParam; rfl

/-- Membership in `(configVertex x).rays j`. -/
lemma mem_configVertex_rays_iff {k n : ℕ}
    (x : OrderedConfigurationSpace (StarGraphSpace k) (Fin n)) (j : Fin k) (p : Fin n) :
    p ∈ (configVertex x).rays j ↔ 0 < (x p).1 (some j) := by
  rw [configVertex_rays, mem_configRayList]

end ConfigOrder

end StarGraphConfig

end Papers.arxiv_2401_13821

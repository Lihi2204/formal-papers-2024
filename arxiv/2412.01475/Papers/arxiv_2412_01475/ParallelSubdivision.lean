module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01475.PolygonSubdivision

/-!
# Parallel-Side and Parallel-Diagonal Alternating Subdivisions

This module constructs alternating generating families for a general-position convex polygon
$K \subseteq \mathbb{R}^2$ along directions $u_0$ parallel to a polygon side or a polygon
diagonal, so that the parallel chord appears as a single distinguished generator $z_0$ or
$z_{k_0}$ while all remaining generators stay strictly oriented on a small ball around $u_0$.

## Main declarations

- `Papers.arxiv_2412_01475.exists_altGenerators_for_parallel_side`.
- `Papers.arxiv_2412_01475.exists_altGenerators_for_parallel_diagonal`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_cones}`, Proposition `\label{prop_cone_union_vertex}` (alternating
  generating family with $z_0$ equal to the unique side parallel to $x_0$, Figure `\ref{fig_side}`).
- Section `\label{sec_cones}`, Proposition `\label{prop_cone_union_tangent}` (alternating
  generating family with an interior generator $z_{k_0}$ equal to the unique diagonal parallel to
  $x_0$, Figure `\ref{fig_fakefunctions}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

/-! ### Auxiliary list and chord-height helpers -/

section Helpers

private lemma inner_self_rotRight (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rotRight x⟫ = 0 := by
  rw [real_inner_comm, inner_rotRight_self]

private lemma inner_rotRight_eq_inner_rotLeft (a b : EuclideanSpace ℝ (Fin 2)) :
    ⟪a, rotRight b⟫ = ⟪b, rotLeft a⟫ := by rw [real_inner_comm, inner_rotRight_left]

private lemma inner_rotLeft_eq_zero_of_rotRight_zero {u₀ a b : EuclideanSpace ℝ (Fin 2)}
    (hu₀ : ‖u₀‖ = 1) (ha : ⟪a, rotRight u₀⟫ = 0) (hb : ⟪b, rotRight u₀⟫ = 0) :
    ⟪rotLeft a, b⟫ = 0 := by
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀
  refine inner_rotLeft_eq_zero_of_ortho hu₀_ne ?_ ?_
  · rw [← inner_rotRight_eq_inner_rotLeft]; exact ha
  · rw [← inner_rotRight_eq_inner_rotLeft]; exact hb

private lemma height_ne_of_pair_ne {k : ℕ} {q : Fin k → EuclideanSpace ℝ (Fin 2)}
    (hchords : HasPairwiseNonParallelChords q) {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    {i_a i_b : Fin k} (hab : i_a ≠ i_b) {lam : ℝ} (hchord : q i_b - q i_a = lam • u₀)
    {i j : Fin k} (hij : i ≠ j) (hne_pair : ({i, j} : Finset (Fin k)) ≠ {i_a, i_b}) :
    ⟪q i, rotRight u₀⟫ ≠ ⟪q j, rotRight u₀⟫ := by
  intro heq
  have h1 : ⟪q i - q j, rotRight u₀⟫ = 0 := by rw [inner_sub_left, heq, sub_self]
  have h2 : ⟪q i_b - q i_a, rotRight u₀⟫ = 0 := by
    rw [hchord, real_inner_smul_left, inner_self_rotRight, mul_zero]
  exact hchords hij hab.symm (by simpa [Finset.pair_comm] using hne_pair)
    (inner_rotLeft_eq_zero_of_rotRight_zero hu₀ h1 h2)

private lemma list_eq_of_pairwise_lt_mem_iff :
    ∀ {l₁ l₂ : List ℝ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: l₂, _, _, hmem => False.elim <| by simpa using (hmem y).mpr List.mem_cons_self
  | x :: l₁, [], _, _, hmem => False.elim <| by simpa using (hmem x).mp List.mem_cons_self
  | x :: l₁, y :: l₂, h₁, h₂, hmem => by
    have hx_mem : x ∈ y :: l₂ := (hmem x).mp List.mem_cons_self
    have hy_mem : y ∈ x :: l₁ := (hmem y).mpr List.mem_cons_self
    have hxy : x = y := by
      rcases List.mem_cons.mp hx_mem with rfl | hx2
      · rfl
      · rcases List.mem_cons.mp hy_mem with rfl | hy1
        · rfl
        · exfalso
          exact lt_asymm ((List.pairwise_cons.mp h₂).1 x hx2)
            ((List.pairwise_cons.mp h₁).1 y hy1)
    subst hxy
    congr 1
    refine list_eq_of_pairwise_lt_mem_iff (List.pairwise_cons.mp h₁).2
      (List.pairwise_cons.mp h₂).2 fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hzx : x < z := (List.pairwise_cons.mp h₁).1 z hz
      exact (List.mem_cons.mp ((hmem z).mp (List.mem_cons_of_mem x hz))).resolve_left hzx.ne'
    · have hzx : x < z := (List.pairwise_cons.mp h₂).1 z hz
      exact (List.mem_cons.mp ((hmem z).mpr (List.mem_cons_of_mem x hz))).resolve_left hzx.ne'

private lemma split_sorted_list_at_mem {l : List ℝ} (hl : l.Pairwise (· < ·)) {h : ℝ}
    (hh : h ∈ l) :
    ∃ l₁ l₂ : List ℝ, l = l₁ ++ h :: l₂ ∧ (∀ x ∈ l₁, x < h) ∧ (∀ x ∈ l₂, h < x) := by
  classical
  let l₁ : List ℝ := l.filter (fun x ↦ decide (x < h))
  let l₂ : List ℝ := l.filter (fun x ↦ decide (h < x))
  have hl₁_lt : ∀ x ∈ l₁, x < h := fun x hx ↦ by
    simpa [l₁] using (List.mem_filter.mp hx).2
  have hl₂_gt : ∀ x ∈ l₂, h < x := fun x hx ↦ by
    simpa [l₂] using (List.mem_filter.mp hx).2
  have hpair_rhs : (l₁ ++ h :: l₂).Pairwise (· < ·) := by
    refine List.pairwise_append.mpr ⟨hl.filter _, List.pairwise_cons.mpr ⟨hl₂_gt, hl.filter _⟩,
      fun x hx y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy2
    · exact hl₁_lt x hx
    · exact (hl₁_lt x hx).trans (hl₂_gt y hy2)
  have heq : l = l₁ ++ h :: l₂ := list_eq_of_pairwise_lt_mem_iff hl hpair_rhs fun x ↦ by
    simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq, l₁, l₂]
    constructor
    · intro hx
      rcases lt_trichotomy x h with hlt | rfl | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hx, hgt⟩)
    · rintro (⟨hx, _⟩ | rfl | ⟨hx, _⟩)
      · exact hx
      · exact hh
      · exact hx
  exact ⟨l₁, l₂, heq, hl₁_lt, hl₂_gt⟩

private lemma not_extreme_height_of_diagonal {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q)
    (hchords : HasPairwiseNonParallelChords q)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    {i_a i_b : Fin k} (hab : i_a ≠ i_b) {lam : ℝ} (hlam : 0 < lam)
    (hdiag : q i_b - q i_a = lam • u₀)
    (hnot_side : ∀ i : Fin k, ({i_a, i_b} : Finset (Fin k)) ≠ {i, nextFin hpoly.pos_k i})
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ¬ (∀ i : Fin k, sgn * ⟪q i_a, rotRight u₀⟫ ≤ sgn * ⟪q i, rotRight u₀⟫) := by
  intro hext
  have hht_eq : ⟪q i_b, rotRight u₀⟫ = ⟪q i_a, rotRight u₀⟫ := by
    have h0 : ⟪q i_b - q i_a, rotRight u₀⟫ = 0 := by
      rw [hdiag, real_inner_smul_left, inner_self_rotRight, mul_zero]
    rw [inner_sub_left] at h0; linarith
  have hK_ext : ∀ y ∈ K, sgn * ⟪q i_a, rotRight u₀⟫ ≤ sgn * ⟪y, rotRight u₀⟫ := by
    intro y hy
    rw [hpoly.eq_convexHull] at hy
    refine convexHull_min (s := range q)
      (t := {z | sgn * ⟪q i_a, rotRight u₀⟫ ≤ sgn * ⟪z, rotRight u₀⟫}) ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩; exact hext i
    · intro a ha b hb u v hu hv huv
      change sgn * ⟪q i_a, rotRight u₀⟫ ≤ sgn * ⟪a, rotRight u₀⟫ at ha
      change sgn * ⟪q i_a, rotRight u₀⟫ ≤ sgn * ⟪b, rotRight u₀⟫ at hb
      change sgn * ⟪q i_a, rotRight u₀⟫ ≤ sgn * ⟪u • a + v • b, rotRight u₀⟫
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc sgn * ⟪q i_a, rotRight u₀⟫
          = u * (sgn * ⟪q i_a, rotRight u₀⟫) + v * (sgn * ⟪q i_a, rotRight u₀⟫) := by
            rw [← add_mul, huv, one_mul]
        _ ≤ u * (sgn * ⟪a, rotRight u₀⟫) + v * (sgn * ⟪b, rotRight u₀⟫) :=
            add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
        _ = sgn * (u * ⟪a, rotRight u₀⟫ + v * ⟪b, rotRight u₀⟫) := by ring
  let mid : EuclideanSpace ℝ (Fin 2) := ((1 : ℝ) / 2) • q i_a + ((1 : ℝ) / 2) • q i_b
  have hqa_mem : q i_a ∈ K := hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q) ⟨i_a, rfl⟩
  have hqb_mem : q i_b ∈ K := hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ (range q) ⟨i_b, rfl⟩
  have hmid_K : mid ∈ K := hpoly.isConvexBody.convex hqa_mem hqb_mem (by norm_num) (by norm_num)
    (by norm_num)
  have hmid_ht : ⟪mid, rotRight u₀⟫ = ⟪q i_a, rotRight u₀⟫ := by
    dsimp only [mid]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hht_eq]; ring
  have hmid_not_int : mid ∉ interior K := by
    intro hint
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior mid hint
    have hnr : ‖rotRight u₀‖ = 1 := by rw [norm_rotRight, hu₀]
    have hnsgn : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hpt : mid - (sgn * (r / 2)) • rotRight u₀ ∈ K := (hr_ball.trans interior_subset) <| by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_mul, hnsgn, one_mul, abs_of_pos (half_pos hr_pos), hnr, mul_one]
      exact half_lt_self hr_pos
    have hle := hK_ext _ hpt
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnr, one_pow, mul_one,
      hmid_ht] at hle
    have hsq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    nlinarith
  have hmid_front : mid ∈ frontier K :=
    ⟨hpoly.isConvexBody.isClosed.closure_eq.symm ▸ hmid_K, hmid_not_int⟩
  rw [hpoly.frontier_eq] at hmid_front
  obtain ⟨i₀, a, b, ha, hb, hab1, heq_mid⟩ := mem_iUnion.mp hmid_front
  set j₀ : Fin k := nextFin hpoly.pos_k i₀
  have hne_ij : i₀ ≠ j₀ := fun h ↦ hpoly.ne_next i₀ (congrArg q h)
  have hcol_mid : ∀ i : Fin k, q i = mid → False := fun i hi ↦ by
    have hia : i ≠ i_a := fun h ↦ by
      rw [h] at hi
      have hhalf : ((1 : ℝ) / 2) • (q i_b - q i_a) = 0 := by
        calc ((1 : ℝ) / 2) • (q i_b - q i_a) = mid - q i_a := by dsimp only [mid]; module
          _ = 0 := sub_eq_zero.mpr hi.symm
      have h0 : q i_b - q i_a = 0 := (smul_eq_zero.mp hhalf).resolve_left (by norm_num)
      rw [hdiag] at h0
      exact (smul_eq_zero.mp h0).elim hlam.ne' (fun h' ↦ by simp [h'] at hu₀)
    have hib : i ≠ i_b := fun h ↦ by
      rw [h] at hi
      have hhalf : ((1 : ℝ) / 2) • (q i_b - q i_a) = 0 := by
        calc ((1 : ℝ) / 2) • (q i_b - q i_a) = q i_b - mid := by dsimp only [mid]; module
          _ = 0 := sub_eq_zero.mpr hi
      have h0 : q i_b - q i_a = 0 := (smul_eq_zero.mp hhalf).resolve_left (by norm_num)
      rw [hdiag] at h0
      exact (smul_eq_zero.mp h0).elim hlam.ne' (fun h' ↦ by simp [h'] at hu₀)
    have hdiff : q i - q i_a = ((1 : ℝ) / 2) • (q i_b - q i_a) := by
      rw [hi]; dsimp only [mid]; module
    have h0 : ⟪rotLeft (q i_b - q i_a), q i - q i_a⟫ = 0 := by
      rw [hdiff, real_inner_smul_right, inner_rotLeft_self, mul_zero]
    exact hchords.not_collinear_three hab hia.symm hib.symm h0
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [zero_smul, zero_add, hb1, one_smul] at heq_mid
    exact hcol_mid j₀ heq_mid
  · rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      rw [ha1, one_smul, zero_smul, add_zero] at heq_mid
      exact hcol_mid i₀ heq_mid
    · have hcomb : a * (sgn * ⟪q i₀, rotRight u₀⟫ - sgn * ⟪q i_a, rotRight u₀⟫) +
          b * (sgn * ⟪q j₀, rotRight u₀⟫ - sgn * ⟪q i_a, rotRight u₀⟫) = 0 := by
        have hht_mid := congrArg (fun v ↦ sgn * ⟪v, rotRight u₀⟫) heq_mid
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hmid_ht] at hht_mid
        have h1 : a * (sgn * ⟪q i_a, rotRight u₀⟫) + b * (sgn * ⟪q i_a, rotRight u₀⟫) =
            sgn * ⟪q i_a, rotRight u₀⟫ := by rw [← add_mul, hab1, one_mul]
        linarith
      have hterm1 : 0 ≤ a * (sgn * ⟪q i₀, rotRight u₀⟫ - sgn * ⟪q i_a, rotRight u₀⟫) :=
        mul_nonneg ha_pos.le (sub_nonneg.mpr (hext i₀))
      have hterm2 : 0 ≤ b * (sgn * ⟪q j₀, rotRight u₀⟫ - sgn * ⟪q i_a, rotRight u₀⟫) :=
        mul_nonneg hb_pos.le (sub_nonneg.mpr (hext j₀))
      have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
      have hi₀_ht : ⟪q i₀, rotRight u₀⟫ = ⟪q i_a, rotRight u₀⟫ :=
        mul_left_cancel₀ hsgn_ne (by nlinarith)
      have hj₀_ht : ⟪q j₀, rotRight u₀⟫ = ⟪q i_a, rotRight u₀⟫ :=
        mul_left_cancel₀ hsgn_ne (by nlinarith)
      exact height_ne_of_pair_ne hchords hu₀ hab hdiag hne_ij (hnot_side i₀).symm
        (hi₀_ht.trans hj₀_ht.symm)

end Helpers

/-! ### Parallel-side alternating subdivision -/

section ParallelSide

/-- **Parallel-side alternating subdivision**: for a convex polygon $K \subseteq \mathbb{R}^2$ with
pairwise non-parallel chords and a boundary side $q_{i_b} - q_{i_a} = \lambda u_0$ ($\lambda > 0$,
$\|u_0\| = 1$) such that $K$ lies in the half-plane $\langle y - q_{i_a}, R u_0 \rangle \ge 0$,
there exist a translation $a \in \mathbb{R}^2$ and an alternating generating family
$z \colon \mathrm{Fin}\,m \to \mathbb{R}^2$ of $a + K$ ($m \ge 2$) such that $z_0 = \lambda u_0$,
$u_0 \in C_Z$, and on a small ball around $u_0$, $z$ is oriented with all $x$ having
$\langle x, R u_0 \rangle < 0$ while every $z_j$ with $j \ne 0$ satisfies
$\langle z_j, R x \rangle > 0$. -/
theorem exists_altGenerators_for_parallel_side {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q)
    (hchords : HasPairwiseNonParallelChords q)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    {i_a i_b : Fin k} (hab : i_a ≠ i_b) {lam : ℝ} (hlam : 0 < lam)
    (hside : q i_b - q i_a = lam • u₀)
    (hge0 : ∀ i : Fin k, 0 ≤ ⟪q i - q i_a, rotRight u₀⟫) :
    ∃ (a : EuclideanSpace ℝ (Fin 2)) (m : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin 2)),
      2 ≤ m ∧ IsGeneratedBy (a +ᵥ K) z ∧
      (∃ hm0 : 0 < m, z ⟨0, hm0⟩ = lam • u₀) ∧ u₀ ∈ altCone z ∧
      ∃ ε > 0, ∀ x ∈ ball u₀ ε,
        (⟪x, rotRight u₀⟫ < 0 → IsOrientedWith z x) ∧
        (∀ j : Fin m, j.1 ≠ 0 → 0 < ⟪z j, rotRight x⟫) := by
  classical
  have hpos_k : 0 < k := hpoly.pos_k
  have : Nonempty (Fin k) := ⟨⟨0, hpos_k⟩⟩
  let a : EuclideanSpace ℝ (Fin 2) := -q i_a
  let K' : Set (EuclideanSpace ℝ (Fin 2)) := a +ᵥ K
  let q' : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ a + q i
  have hpoly' : IsPolygonBoundary K' q' := hpoly.vadd a
  have hq'_a : q' i_a = 0 := by simp [q', a]
  have hq'_b : q' i_b = lam • u₀ := by
    have : q' i_b = q i_b - q i_a := by dsimp only [q', a]; abel
    rw [this, hside]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K' :=
    hq'_a ▸ hpoly'.eq_convexHull.symm ▸ subset_convexHull ℝ (range q') ⟨i_a, rfl⟩
  have hqb_mem : lam • u₀ ∈ K' :=
    hq'_b ▸ hpoly'.eq_convexHull.symm ▸ subset_convexHull ℝ (range q') ⟨i_b, rfl⟩
  have hq'_ht : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ = ⟪q i - q i_a, rotRight u₀⟫ := fun i ↦ by
    have : q' i = q i - q i_a := by dsimp only [q', a]; abel
    rw [this]
  have hq'_ge0 : ∀ i : Fin k, 0 ≤ ⟪q' i, rotRight u₀⟫ := fun i ↦ hq'_ht i ▸ hge0 i
  have hq'_ht_a : ⟪q' i_a, rotRight u₀⟫ = 0 := by rw [hq'_a, inner_zero_left]
  have hq'_ht_b : ⟪q' i_b, rotRight u₀⟫ = 0 := by
    rw [hq'_b, real_inner_smul_left, inner_self_rotRight, mul_zero]
  have hq'_ne : ∀ i j : Fin k, i ≠ j → ({i, j} : Finset (Fin k)) ≠ {i_a, i_b} →
      ⟪q' i, rotRight u₀⟫ ≠ ⟪q' j, rotRight u₀⟫ := fun i j hij hne heq ↦ by
    rw [hq'_ht, hq'_ht, inner_sub_left, inner_sub_left] at heq
    exact height_ne_of_pair_ne hchords hu₀ hab hside hij hne (by linarith)
  have hq'_pos_other : ∀ i : Fin k, i ≠ i_a → i ≠ i_b → 0 < ⟪q' i, rotRight u₀⟫ :=
    fun i hia hib ↦ lt_of_le_of_ne (hq'_ge0 i) <| fun heq ↦ by
      have hne_pair : ({i, i_a} : Finset (Fin k)) ≠ {i_a, i_b} := fun h ↦ by
        have : i ∈ ({i_a, i_b} : Finset (Fin k)) := h ▸ Finset.mem_insert_self i {i_a}
        rcases Finset.mem_insert.mp this with h1 | h2
        · exact hia h1
        · exact hib (Finset.mem_singleton.mp h2)
      exact hq'_ne i i_a hia hne_pair (heq.symm.trans hq'_ht_a.symm)
  obtain ⟨i_max, -, hi_max_le⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin k ↦ ⟪q' i, rotRight u₀⟫) Finset.univ_nonempty
  obtain ⟨hH_pos, hht_mem⟩ := polygon_height_pos_of_min_zero hpoly' hu₀ i_max hq'_ge0
    (fun i ↦ hi_max_le i (Finset.mem_univ i))
  set H : ℝ := ⟪q' i_max, rotRight u₀⟫
  have himax_ne_a : i_max ≠ i_a := fun h ↦ by
    dsimp only [H] at hH_pos; rw [h, hq'_ht_a] at hH_pos; exact lt_irrefl 0 hH_pos
  have himax_ne_b : i_max ≠ i_b := fun h ↦ by
    dsimp only [H] at hH_pos; rw [h, hq'_ht_b] at hH_pos; exact lt_irrefl 0 hH_pos
  have hmax_gt : ∀ i : Fin k, i ≠ i_max → ⟪q' i, rotRight u₀⟫ < H := fun i hi ↦ by
    refine lt_of_le_of_ne (hi_max_le i (Finset.mem_univ i)) (hq'_ne i i_max hi fun h ↦ ?_)
    have : i_max ∈ ({i_a, i_b} : Finset (Fin k)) := h ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self i_max)
    rcases Finset.mem_insert.mp this with h1 | h2
    · exact himax_ne_a h1
    · exact himax_ne_b (Finset.mem_singleton.mp h2)
  have huniq_max : ∀ y ∈ K', ⟪y, rotRight u₀⟫ = H → y = q' i_max := fun y hy heq ↦
    (unique_extreme_of_strict_vertices hpoly' (rotRight u₀) i_max hmax_gt y hy).2 heq
  have hslice0_eq : {s : ℝ | (0 : ℝ) • rotRight u₀ + s • u₀ ∈ K'} = Icc 0 lam := by
    ext s
    simp only [zero_smul, zero_add, mem_ofPred_eq, Set.mem_Icc]
    constructor
    · intro hs
      rw [hpoly'.eq_convexHull, convexHull_range_eq_exists_affineCombination] at hs
      obtain ⟨S, w, hw_nn, hw_sum, hcomb⟩ := hs
      rw [S.affineCombination_eq_linear_combination q' w hw_sum] at hcomb
      have hsum_ht : ∑ i ∈ S, w i * ⟪q' i, rotRight u₀⟫ = 0 := by
        have h1 : ∑ i ∈ S, w i * ⟪q' i, rotRight u₀⟫ = ⟪∑ i ∈ S, w i • q' i, rotRight u₀⟫ := by
          rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
        rw [h1, hcomb, real_inner_smul_left, inner_self_rotRight, mul_zero]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
        mul_nonneg (hw_nn i hi) (hq'_ge0 i)).mp hsum_ht
      have hw0 : ∀ i ∈ S, i ≠ i_a → i ≠ i_b → w i = 0 := fun i hi hia hib ↦
        (mul_eq_zero.mp (hzero i hi)).resolve_right (hq'_pos_other i hia hib).ne'
      have hval_u : s = ∑ i ∈ S, w i * ⟪q' i, u₀⟫ := by
        have h1 := congrArg (fun v ↦ ⟪v, u₀⟫) hcomb.symm
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀, one_pow, mul_one,
          sum_inner] at h1
        exact h1.trans (Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _)
      have hwb : s = (if i_b ∈ S then w i_b else 0) * lam := by
        rw [hval_u]
        by_cases hbi : i_b ∈ S
        · simp only [hbi, ↓reduceIte]
          rw [← Finset.add_sum_erase S _ hbi,
            Finset.sum_eq_zero fun i hi ↦ by
              by_cases hia : i = i_a
              · simp [hia, hq'_a]
              · rw [hw0 i (Finset.mem_of_mem_erase hi) hia (Finset.ne_of_mem_erase hi), zero_mul],
            add_zero, hq'_b, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀, one_pow,
            mul_one]
        · simp only [hbi, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          by_cases hia : i = i_a
          · simp [hia, hq'_a]
          · rw [hw0 i hi hia (fun h ↦ hbi (h ▸ hi)), zero_mul]
      have hwb_nn : 0 ≤ (if i_b ∈ S then w i_b else 0) := by
        split_ifs with hbi
        · exact hw_nn i_b hbi
        · exact le_rfl
      have hwb_le1 : (if i_b ∈ S then w i_b else 0) ≤ 1 := by
        split_ifs with hbi
        · rw [← hw_sum]; exact Finset.single_le_sum hw_nn hbi
        · exact zero_le_one
      rw [hwb]; exact ⟨mul_nonneg hwb_nn hlam.le, by nlinarith⟩
    · rintro ⟨hs0, hslam⟩
      have hcomb : (1 - s / lam) • (0 : EuclideanSpace ℝ (Fin 2)) + (s / lam) • (lam • u₀) =
          s • u₀ := by
        rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ s hlam.ne']
      rw [← hcomb]
      exact hpoly'.isConvexBody.convex h0_mem hqb_mem
        (sub_nonneg.mpr ((div_le_one hlam).mpr hslam)) (div_nonneg hs0 hlam.le)
        (sub_add_cancel 1 (s / lam))
  have hlo0 : sliceLo K' u₀ 0 = 0 := by
    rw [sliceLo_def, hslice0_eq, csInf_Icc hlam.le]
  have hhi0 : sliceHi K' u₀ 0 = lam := by
    rw [sliceHi_def, hslice0_eq, csSup_Icc hlam.le]
  let loSet : Finset ℝ :=
    (Finset.univ.filter fun i : Fin k ↦ ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 H ∧
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceLo K' u₀ ⟪q' i, rotRight u₀⟫ • u₀).image
    fun i ↦ ⟪q' i, rotRight u₀⟫
  let hiSet : Finset ℝ :=
    (Finset.univ.filter fun i : Fin k ↦ ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 H ∧
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceHi K' u₀ ⟪q' i, rotRight u₀⟫ • u₀).image
    fun i ↦ ⟪q' i, rotRight u₀⟫
  let ls : List ℝ := loSet.sort (· ≤ ·)
  let us : List ℝ := hiSet.sort (· ≤ ·)
  have hls_lt : ls.Pairwise (· < ·) := (loSet.sortedLT_sort).pairwise
  have hus_lt : us.Pairwise (· < ·) := (hiSet.sortedLT_sort).pairwise
  let xs : List (ℝ × Bool) := mergeLabeled ls us
  have hxs_mem : ∀ p ∈ xs, p.1 ∈ Ioo 0 H := by
    rintro ⟨t, b⟩ hp
    rw [mem_mergeLabeled] at hp; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ls, Finset.mem_sort] at hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp hi).2.1
    · simp only [↓reduceIte, us, Finset.mem_sort] at hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp hi).2.1
  have hdisj_xs : ∀ t : ℝ, ¬ ((t, false) ∈ xs ∧ (t, true) ∈ xs) := by
    rintro t ⟨h1, h2⟩
    rw [mem_mergeLabeled] at h1 h2
    simp only [Bool.false_eq_true, ↓reduceIte, ls, us, Finset.mem_sort] at h1 h2
    obtain ⟨i₁, hi₁, ht₁⟩ := Finset.mem_image.mp h1
    obtain ⟨i₂, hi₂, ht₂⟩ := Finset.mem_image.mp h2
    have hf₁ := (Finset.mem_filter.mp hi₁).2
    have hf₂ := (Finset.mem_filter.mp hi₂).2
    have hi₁_ne_a : i₁ ≠ i_a := fun h ↦ by rw [h, hq'_ht_a] at hf₁; exact lt_irrefl 0 hf₁.1.1
    have hi₁_ne_b : i₁ ≠ i_b := fun h ↦ by rw [h, hq'_ht_b] at hf₁; exact lt_irrefl 0 hf₁.1.1
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      refine hq'_ne i₁ i₂ hne (fun h ↦ ?_) (ht₁.trans ht₂.symm)
      have : i₁ ∈ ({i_a, i_b} : Finset (Fin k)) := h ▸ Finset.mem_insert_self i₁ {i₂}
      rcases Finset.mem_insert.mp this with h1' | h2'
      · exact hi₁_ne_a h1'
      · exact hi₁_ne_b (Finset.mem_singleton.mp h2')
    subst hi_eq
    have hcoord := congrArg (fun v ↦ ⟪v, u₀⟫) (hf₁.2.symm.trans hf₂.2)
    rw [(inner_add_smul_rotRight hu₀ _ _).2, (inner_add_smul_rotRight hu₀ _ _).2] at hcoord
    have hpMax_mem : q' i_max ∈ K' :=
      hpoly'.eq_convexHull.symm ▸ subset_convexHull ℝ (range q') ⟨i_max, rfl⟩
    exact (sliceLo_lt_and_frontier_height_eq hpoly'.isConvexBody hu₀ h0_mem hpMax_mem hH_pos
      hht_mem hf₁.1).1.ne hcoord
  let L : List ℝ := altInsert 0 false xs
  have hprop : AltInsertProp H xs 0 false L := altInsert_weak_props xs.length xs 0 false le_rfl
    hxs_mem (pairwise_le_mergeLabeled ls us hls_lt hus_lt)
    (mergeLabeled_eq_strict_or_pair ls us hls_lt hus_lt)
  obtain ⟨hts_len, hm2, hts0, hts1, htsm, hts_pair, hts_lt2, hts_lt_H, hts_strict_ge1, hts_adj,
    hts_lo', hts_hi'⟩ := ts_cons_cons_append_props hH_pos hprop hdisj_xs
  set ts : List ℝ := 0 :: 0 :: L ++ [H]
  set m : ℕ := L.length + 2
  have hchain := altChain_isGeneratedBy hpoly' hu₀ h0_mem hH_pos hht_mem huniq_max hlo0 hts_len hm2
    hts0 htsm hts_pair hts_lt2 hts_lt_H (Or.inl ⟨hts1, hhi0.symm ▸ hlam⟩) hts_adj
    (fun i hi_Ioo hi_lo ↦ hts_lo' ⟪q' i, rotRight u₀⟫ <| by
      rw [mem_mergeLabeled]; simp only [Bool.false_eq_true, ↓reduceIte, ls, Finset.mem_sort]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_Ioo, hi_lo⟩, rfl⟩)
    (fun i hi_Ioo hi_hi ↦ hts_hi' ⟪q' i, rotRight u₀⟫ <| by
      rw [mem_mergeLabeled]; simp only [↓reduceIte, us, Finset.mem_sort]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_Ioo, hi_hi⟩, rfl⟩)
    (fun h ↦ False.elim (hlam.ne' (hhi0.symm.trans h)))
  rcases hchain with ⟨hgen, hu₀_cone, ε, hε_pos, hball⟩
  refine ⟨a, m, altChainVec K' u₀ ts m, hm2, hgen, ⟨by omega, ?_⟩, hu₀_cone, ε, hε_pos,
    fun x hx ↦ ⟨(hball x hx).1, fun j hj0 ↦ (hball x hx).2 j (hts_strict_ge1 j.1 (by omega) j.2)⟩⟩
  rw [altChainVec_def, altChainPoint_def, altChainPoint_def]
  simp only [Nat.zero_mod, ↓reduceIte, show (0 + 1) % 2 ≠ 0 by omega, hts0, hts1, hlo0, hhi0,
    zero_smul, zero_add, sub_zero]

end ParallelSide

/-! ### Parallel-diagonal alternating subdivision -/

section ParallelDiagonal

/-- **Parallel-diagonal alternating subdivision**: for a convex polygon $K \subseteq \mathbb{R}^2$
with pairwise non-parallel chords and a strict diagonal $q_{i_b} - q_{i_a} = \lambda u_0$
($\lambda > 0$, $\|u_0\| = 1$, $\{i_a, i_b\}$ not an edge of $K$), there exist a translation
$a \in \mathbb{R}^2$, an even interior index $k_0$ with $2 \le k_0$ and $k_0 + 1 < m$, and an
alternating generating family $z \colon \mathrm{Fin}\,m \to \mathbb{R}^2$ of $a + K$ such that
$z_{k_0} = \lambda u_0$, $u_0 \in C_Z$, and on a small ball around $u_0$, $z$ is oriented with all
$x$ having $\langle x, R u_0 \rangle < 0$ while every $z_j$ with $j \ne k_0$ satisfies
$\langle z_j, R x \rangle > 0$. -/
theorem exists_altGenerators_for_parallel_diagonal {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q)
    (hchords : HasPairwiseNonParallelChords q)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    {i_a i_b : Fin k} (hab : i_a ≠ i_b) {lam : ℝ} (hlam : 0 < lam)
    (hdiag : q i_b - q i_a = lam • u₀)
    (hnot_side : ∀ i : Fin k, ({i_a, i_b} : Finset (Fin k)) ≠ {i, nextFin hpoly.pos_k i}) :
    ∃ (a : EuclideanSpace ℝ (Fin 2)) (m k₀ : ℕ) (z : Fin m → EuclideanSpace ℝ (Fin 2)),
      2 ≤ k₀ ∧ k₀ + 1 < m ∧ k₀ % 2 = 0 ∧ IsGeneratedBy (a +ᵥ K) z ∧
      (∃ hk₀ : k₀ < m, z ⟨k₀, hk₀⟩ = lam • u₀) ∧ u₀ ∈ altCone z ∧
      ∃ ε > 0, ∀ x ∈ ball u₀ ε,
        (⟪x, rotRight u₀⟫ < 0 → IsOrientedWith z x) ∧
        (∀ j : Fin m, j.1 ≠ k₀ → 0 < ⟪z j, rotRight x⟫) := by
  classical
  have hpos_k : 0 < k := hpoly.pos_k
  have : Nonempty (Fin k) := ⟨⟨0, hpos_k⟩⟩
  have hht_ab : ⟪q i_b, rotRight u₀⟫ = ⟪q i_a, rotRight u₀⟫ := by
    have h0 : ⟪q i_b - q i_a, rotRight u₀⟫ = 0 := by
      rw [hdiag, real_inner_smul_left, inner_self_rotRight, mul_zero]
    rw [inner_sub_left] at h0; linarith
  obtain ⟨i_min, -, hi_min_le⟩ :=
    Finset.exists_min_image Finset.univ (fun i : Fin k ↦ ⟪q i, rotRight u₀⟫) Finset.univ_nonempty
  obtain ⟨i_max, -, hi_max_le⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin k ↦ ⟪q i, rotRight u₀⟫) Finset.univ_nonempty
  have himin_ne_a : i_min ≠ i_a := fun h ↦
    not_extreme_height_of_diagonal hpoly hchords hu₀ hab hlam hdiag hnot_side (Or.inl rfl)
      (fun i ↦ by simpa [h] using hi_min_le i (Finset.mem_univ i))
  have himin_ne_b : i_min ≠ i_b := fun h ↦
    not_extreme_height_of_diagonal hpoly hchords hu₀ hab hlam hdiag hnot_side (Or.inl rfl)
      (fun i ↦ by simpa [h, hht_ab] using hi_min_le i (Finset.mem_univ i))
  have himax_ne_a : i_max ≠ i_a := fun h ↦
    not_extreme_height_of_diagonal hpoly hchords hu₀ hab hlam hdiag hnot_side (Or.inr rfl)
      (fun i ↦ by simpa [h] using hi_max_le i (Finset.mem_univ i))
  have himax_ne_b : i_max ≠ i_b := fun h ↦
    not_extreme_height_of_diagonal hpoly hchords hu₀ hab hlam hdiag hnot_side (Or.inr rfl)
      (fun i ↦ by simpa [h, hht_ab] using hi_max_le i (Finset.mem_univ i))
  let a : EuclideanSpace ℝ (Fin 2) := -q i_min
  let K' : Set (EuclideanSpace ℝ (Fin 2)) := a +ᵥ K
  let q' : Fin k → EuclideanSpace ℝ (Fin 2) := fun i ↦ a + q i
  have hpoly' : IsPolygonBoundary K' q' := hpoly.vadd a
  have hq'_min : q' i_min = 0 := by simp [q', a]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K' :=
    hq'_min ▸ hpoly'.eq_convexHull.symm ▸ subset_convexHull ℝ (range q') ⟨i_min, rfl⟩
  have hq'_ht : ∀ i : Fin k, ⟪q' i, rotRight u₀⟫ = ⟪q i, rotRight u₀⟫ - ⟪q i_min, rotRight u₀⟫ :=
    fun i ↦ by dsimp only [q', a]; rw [inner_add_left, inner_neg_left]; ring
  have hq'_ne : ∀ i j : Fin k, i ≠ j → ({i, j} : Finset (Fin k)) ≠ {i_a, i_b} →
      ⟪q' i, rotRight u₀⟫ ≠ ⟪q' j, rotRight u₀⟫ := fun i j hij hne heq ↦ by
    rw [hq'_ht, hq'_ht] at heq
    exact height_ne_of_pair_ne hchords hu₀ hab hdiag hij hne (by linarith)
  have hmin_lt : ∀ i : Fin k, i ≠ i_min → 0 < ⟪q' i, rotRight u₀⟫ := fun i hi ↦ by
    have hne : ({i_min, i} : Finset (Fin k)) ≠ {i_a, i_b} := fun h ↦ by
      have : i_min ∈ ({i_a, i_b} : Finset (Fin k)) := h ▸ Finset.mem_insert_self i_min {i}
      rcases Finset.mem_insert.mp this with h1 | h2
      · exact himin_ne_a h1
      · exact himin_ne_b (Finset.mem_singleton.mp h2)
    rw [hq'_ht]
    exact sub_pos.mpr (lt_of_le_of_ne (hi_min_le i (Finset.mem_univ i))
      (height_ne_of_pair_ne hchords hu₀ hab hdiag hi.symm hne))
  have hmax_gt : ∀ i : Fin k, i ≠ i_max → ⟪q' i, rotRight u₀⟫ < ⟪q' i_max, rotRight u₀⟫ :=
    fun i hi ↦ by
      have hne : ({i, i_max} : Finset (Fin k)) ≠ {i_a, i_b} := fun h ↦ by
        have : i_max ∈ ({i_a, i_b} : Finset (Fin k)) :=
          h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i_max)
        rcases Finset.mem_insert.mp this with h1 | h2
        · exact himax_ne_a h1
        · exact himax_ne_b (Finset.mem_singleton.mp h2)
      rw [hq'_ht, hq'_ht]
      have hlt := lt_of_le_of_ne (hi_max_le i (Finset.mem_univ i))
        (height_ne_of_pair_ne hchords hu₀ hab hdiag hi hne)
      linarith
  obtain ⟨hH_pos, hht_mem⟩ := polygon_height_pos_of_min_zero hpoly' hu₀ i_max
    (fun i ↦ if h : i = i_min then by simp [h, hq'_min] else (hmin_lt i h).le)
    (fun i ↦ if h : i = i_max then by simp [h] else (hmax_gt i h).le)
  set H : ℝ := ⟪q' i_max, rotRight u₀⟫
  have hpMax_mem : q' i_max ∈ K' :=
    hpoly'.eq_convexHull.symm ▸ subset_convexHull ℝ (range q') ⟨i_max, rfl⟩
  have huniq_max : ∀ y ∈ K', ⟪y, rotRight u₀⟫ = H → y = q' i_max := fun y hy heq ↦
    (unique_extreme_of_strict_vertices hpoly' (rotRight u₀) i_max hmax_gt y hy).2 heq
  have huniq_min : ∀ y ∈ K', ⟪y, rotRight u₀⟫ = 0 → y = 0 := fun y hy heq ↦ by
    have hstrict_min : ∀ i : Fin k, i ≠ i_min →
        ⟪q' i, -rotRight u₀⟫ < ⟪q' i_min, -rotRight u₀⟫ := fun i hi ↦ by
      rw [hq'_min, inner_zero_left, inner_neg_right]; linarith [hmin_lt i hi]
    have hres := (unique_extreme_of_strict_vertices hpoly' (-rotRight u₀) i_min hstrict_min y hy).2
      (by rw [inner_neg_right, heq, neg_zero, hq'_min, inner_zero_left])
    rwa [hq'_min] at hres
  obtain ⟨⟨hlo0, hhi0⟩, -⟩ := sliceEndpoints_zero_and_H hpoly' hu₀ hq'_min hmin_lt hmax_gt
  set h_diag : ℝ := ⟪q' i_a, rotRight u₀⟫
  have h_diag_b : ⟪q' i_b, rotRight u₀⟫ = h_diag := by
    dsimp only [h_diag]; rw [hq'_ht, hq'_ht, hht_ab]
  have h_diag_Ioo : h_diag ∈ Ioo 0 H := ⟨hmin_lt i_a himin_ne_a.symm, hmax_gt i_a himax_ne_a.symm⟩
  have hq'_diff : q' i_b - q' i_a = lam • u₀ := by
    have : q' i_b - q' i_a = q i_b - q i_a := by dsimp only [q']; abel
    rw [this, hdiag]
  have hslice_diag := sliceLo_lt_and_frontier_height_eq hpoly'.isConvexBody hu₀ h0_mem hpMax_mem
    hH_pos hht_mem h_diag_Ioo
  have hqa_front : q' i_a ∈ frontier K' := by
    rw [hpoly'.frontier_eq]; exact mem_iUnion.mpr ⟨i_a, left_mem_segment ℝ _ _⟩
  have hqb_front : q' i_b ∈ frontier K' := by
    rw [hpoly'.frontier_eq]; exact mem_iUnion.mpr ⟨i_b, left_mem_segment ℝ _ _⟩
  have hqa_cls := (hslice_diag.2 (q' i_a)).1 ⟨hqa_front, rfl⟩
  have hqb_cls := (hslice_diag.2 (q' i_b)).1 ⟨hqb_front, h_diag_b⟩
  have hu_lt : ⟪q' i_a, u₀⟫ < ⟪q' i_b, u₀⟫ := by
    have h1 := congrArg (fun v ↦ ⟪v, u₀⟫) hq'_diff
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu₀, one_pow,
      mul_one] at h1
    linarith
  have hqa_lo : q' i_a = h_diag • rotRight u₀ + sliceLo K' u₀ h_diag • u₀ := by
    rcases hqa_cls with h1 | h1
    · exact h1
    · exfalso
      have ha_u : ⟪q' i_a, u₀⟫ = sliceHi K' u₀ h_diag := by
        rw [h1, (inner_add_smul_rotRight hu₀ _ _).2]
      rcases hqb_cls with h2 | h2
      · have hb_u : ⟪q' i_b, u₀⟫ = sliceLo K' u₀ h_diag := by
          rw [h2, (inner_add_smul_rotRight hu₀ _ _).2]
        linarith [hslice_diag.1]
      · have hb_u : ⟪q' i_b, u₀⟫ = sliceHi K' u₀ h_diag := by
          rw [h2, (inner_add_smul_rotRight hu₀ _ _).2]
        linarith
  have hqb_hi : q' i_b = h_diag • rotRight u₀ + sliceHi K' u₀ h_diag • u₀ := by
    rcases hqb_cls with h2 | h2
    · exfalso
      have ha_u : ⟪q' i_a, u₀⟫ = sliceLo K' u₀ h_diag := by
        rw [hqa_lo, (inner_add_smul_rotRight hu₀ _ _).2]
      have hb_u : ⟪q' i_b, u₀⟫ = sliceLo K' u₀ h_diag := by
        rw [h2, (inner_add_smul_rotRight hu₀ _ _).2]
      linarith
    · exact h2
  let loSet : Finset ℝ :=
    (Finset.univ.filter fun i : Fin k ↦ ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 H ∧
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceLo K' u₀ ⟪q' i, rotRight u₀⟫ • u₀).image
    fun i ↦ ⟪q' i, rotRight u₀⟫
  let hiSet : Finset ℝ :=
    (Finset.univ.filter fun i : Fin k ↦ ⟪q' i, rotRight u₀⟫ ∈ Ioo 0 H ∧
      q' i = ⟪q' i, rotRight u₀⟫ • rotRight u₀ + sliceHi K' u₀ ⟪q' i, rotRight u₀⟫ • u₀).image
    fun i ↦ ⟪q' i, rotRight u₀⟫
  let ls : List ℝ := loSet.sort (· ≤ ·)
  let us : List ℝ := hiSet.sort (· ≤ ·)
  have hls_lt : ls.Pairwise (· < ·) := (loSet.sortedLT_sort).pairwise
  have hus_lt : us.Pairwise (· < ·) := (hiSet.sortedLT_sort).pairwise
  have hdiag_mem_ls : h_diag ∈ ls := by
    rw [Finset.mem_sort]
    exact Finset.mem_image.mpr ⟨i_a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_diag_Ioo,
      hqa_lo⟩, rfl⟩
  have hdiag_mem_us : h_diag ∈ us := by
    rw [Finset.mem_sort]
    exact Finset.mem_image.mpr ⟨i_b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      h_diag_b.symm ▸ h_diag_Ioo, h_diag_b.symm ▸ hqb_hi⟩, h_diag_b⟩
  let xs : List (ℝ × Bool) := mergeLabeled ls us
  have hxs_mem : ∀ p ∈ xs, p.1 ∈ Ioo 0 H := by
    rintro ⟨t, b⟩ hp
    rw [mem_mergeLabeled] at hp; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ls, Finset.mem_sort] at hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp hi).2.1
    · simp only [↓reduceIte, us, Finset.mem_sort] at hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp hi).2.1
  have hshared_eq : ∀ t : ℝ, (t, false) ∈ xs → (t, true) ∈ xs → t = h_diag := by
    intro t h1 h2
    rw [mem_mergeLabeled] at h1 h2
    simp only [Bool.false_eq_true, ↓reduceIte, ls, us, Finset.mem_sort] at h1 h2
    obtain ⟨i₁, hi₁, ht₁⟩ := Finset.mem_image.mp h1
    obtain ⟨i₂, hi₂, ht₂⟩ := Finset.mem_image.mp h2
    have hf₁ := (Finset.mem_filter.mp hi₁).2
    have hf₂ := (Finset.mem_filter.mp hi₂).2
    have hi_ne : i₁ ≠ i₂ := fun heq ↦ by
      subst heq
      have hcoord := congrArg (fun v ↦ ⟪v, u₀⟫) (hf₁.2.symm.trans hf₂.2)
      rw [(inner_add_smul_rotRight hu₀ _ _).2, (inner_add_smul_rotRight hu₀ _ _).2] at hcoord
      exact (sliceLo_lt_and_frontier_height_eq hpoly'.isConvexBody hu₀ h0_mem hpMax_mem hH_pos
        hht_mem hf₁.1).1.ne hcoord
    have hpair_eq : ({i₁, i₂} : Finset (Fin k)) = {i_a, i_b} := by
      by_contra hne; exact hq'_ne i₁ i₂ hi_ne hne (ht₁.trans ht₂.symm)
    have hi₁_mem : i₁ ∈ ({i_a, i_b} : Finset (Fin k)) := hpair_eq ▸ Finset.mem_insert_self i₁ {i₂}
    rcases Finset.mem_insert.mp hi₁_mem with rfl | h2'
    · exact ht₁.symm
    · rw [Finset.mem_singleton.mp h2'] at ht₁; exact ht₁.symm.trans h_diag_b
  obtain ⟨l₁, l₂, hls_eq, hl₁_lt, hl₂_gt⟩ := split_sorted_list_at_mem hls_lt hdiag_mem_ls
  obtain ⟨u₁, u₂, hus_eq, hu₁_lt, hu₂_gt⟩ := split_sorted_list_at_mem hus_lt hdiag_mem_us
  have hxs_split : xs = mergeLabeled l₁ u₁ ++
      (h_diag, false) :: (h_diag, true) :: mergeLabeled l₂ u₂ := by
    dsimp only [xs]
    rw [hls_eq, hus_eq, mergeLabeled_append_of_lt l₁ u₁ (h_diag :: l₂) (h_diag :: u₂)
      (fun x hx y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hl₁_lt x hx)
        fun hy' ↦ (hl₁_lt x hx).trans (hu₂_gt y hy'))
      (fun y hy x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hu₁_lt y hy)
        fun hx' ↦ (hu₁_lt y hy).trans (hl₂_gt x hx'))
      (fun x hx y hy ↦ (List.mem_cons.mp hy).elim (fun h ↦ h ▸ hl₁_lt x hx)
        fun hy' ↦ (hl₁_lt x hx).trans (hl₂_gt y hy'))
      (fun y hy x hx ↦ (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hu₁_lt y hy)
        fun hx' ↦ (hu₁_lt y hy).trans (hu₂_gt x hx')),
      mergeLabeled_cons_eq h_diag l₂ u₂ hl₂_gt]
  let L : List ℝ := altInsert 0 true xs
  have hprop : AltInsertProp H xs 0 true L := altInsert_weak_props xs.length xs 0 true le_rfl
    hxs_mem (pairwise_le_mergeLabeled ls us hls_lt hus_lt)
    (mergeLabeled_eq_strict_or_pair ls us hls_lt hus_lt)
  obtain ⟨j, hj_lt₀, hLj₀, hLj1₀, hj_par⟩ :=
    altInsert_pair_false_true (mergeLabeled l₁ u₁) (mergeLabeled l₂ u₂) 0 h_diag h_diag true
  have hL_eq : L = altInsert 0 true (mergeLabeled l₁ u₁ ++
      (h_diag, false) :: (h_diag, true) :: mergeLabeled l₂ u₂) :=
    congrArg (altInsert 0 true) hxs_split
  have hj_lt : j + 1 < L.length := by rw [hL_eq]; exact hj_lt₀
  have hLj : L[j]'(by omega) = h_diag := by simp only [hL_eq]; exact hLj₀
  have hLj1 : L[j + 1]'hj_lt = h_diag := by simp only [hL_eq]; exact hLj1₀
  have hj_odd : j % 2 = 1 := by
    have : ¬ (j % 2 = 0) := by simpa using hj_par
    omega
  have hL_ne : L ≠ [] := fun hnil ↦ by rw [hnil] at hj_lt; simp at hj_lt
  obtain ⟨hts_len, hm2, hts0, htsm, hts_pair, hts_lt2, hts_lt_H, hts1_pos, hts_adj', hts_lo',
    hts_hi'⟩ := ts_cons_append_props hH_pos hprop hL_ne
  set ts : List ℝ := 0 :: L ++ [H]
  set m : ℕ := L.length + 1
  set k₀ : ℕ := j + 1
  have hk₀_ge2 : 2 ≤ k₀ := by omega
  have hk₀_lt : k₀ + 1 < m := by dsimp only [m, k₀]; omega
  have hk₀_ev : k₀ % 2 = 0 := by omega
  have hts_get_mid : ∀ i : ℕ, (hi : i < L.length) → ts[i + 1]! = L[i] := fun i hi ↦ by
    have hlt : i + 1 < (0 :: (L ++ [H])).length := by simp; omega
    rw [getElem!_pos ts (i + 1) (by omega)]
    change (0 :: (L ++ [H]))[i + 1]'hlt = L[i]
    rw [List.getElem_cons_succ, List.getElem_append_left hi]
  have hts_k0 : ts[k₀]! = h_diag := by rw [hts_get_mid j (by omega)]; exact hLj
  have hts_k01 : ts[k₀ + 1]! = h_diag := by rw [hts_get_mid (j + 1) hj_lt]; exact hLj1
  have hts_strict_ne : ∀ r : ℕ, r < m → r ≠ k₀ → ts[r]! < ts[r + 1]! := fun r hr hne ↦ by
    have hle := list_pairwise_le_getElem hts_pair (Nat.le_succ r) (by omega)
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨-, h1, h2⟩ := hts_adj' r (by omega) heq
      have htr : ts[r]! = h_diag := hshared_eq ts[r]! h1 h2
      rcases lt_or_gt_of_ne hne with hlt_r | hgt_r
      · by_cases hrm : r + 1 = k₀
        · have := hts_lt2 r (by omega)
          rw [show r + 2 = k₀ + 1 by omega, hts_k01, htr] at this; exact lt_irrefl _ this
        · have h1' := hts_lt2 r (by omega)
          have h2' := list_pairwise_le_getElem hts_pair (by omega : r + 2 ≤ k₀) (by omega)
          linarith [htr, hts_k0]
      · have h1' := hts_lt2 k₀ (by omega)
        have h2' := list_pairwise_le_getElem hts_pair (by omega : k₀ + 2 ≤ r + 1) (by omega)
        linarith [htr, hts_k0, heq]
  have hchain := altChain_isGeneratedBy hpoly' hu₀ h0_mem hH_pos hht_mem huniq_max hlo0 hts_len hm2
    hts0 htsm hts_pair hts_lt2 hts_lt_H (Or.inr ⟨hts1_pos, hhi0⟩)
    (fun r hr heq ↦ (hts_adj' r hr heq).1)
    (fun i hi_Ioo hi_lo ↦ hts_lo' ⟪q' i, rotRight u₀⟫ <| by
      rw [mem_mergeLabeled]; simp only [Bool.false_eq_true, ↓reduceIte, ls, Finset.mem_sort]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_Ioo, hi_lo⟩, rfl⟩)
    (fun i hi_Ioo hi_hi ↦ hts_hi' ⟪q' i, rotRight u₀⟫ <| by
      rw [mem_mergeLabeled]; simp only [↓reduceIte, us, Finset.mem_sort]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_Ioo, hi_hi⟩, rfl⟩)
    (fun _ ↦ huniq_min)
  rcases hchain with ⟨hgen, hu₀_cone, ε, hε_pos, hball⟩
  refine ⟨a, m, k₀, altChainVec K' u₀ ts m, hk₀_ge2, hk₀_lt, hk₀_ev, hgen, ⟨by omega, ?_⟩,
    hu₀_cone, ε, hε_pos, fun x hx ↦ ⟨(hball x hx).1, fun r hr ↦
      (hball x hx).2 r (hts_strict_ne r.1 r.2 hr)⟩⟩
  rw [altChainVec_def, altChainPoint_def, altChainPoint_def]
  have hk01_odd : (k₀ + 1) % 2 ≠ 0 := by omega
  simp only [hk₀_ev, hk01_odd, ↓reduceIte, hts_k0, hts_k01]
  rw [← hqa_lo, ← hqb_hi, hq'_diff]

end ParallelDiagonal

end Papers.arxiv_2412_01475

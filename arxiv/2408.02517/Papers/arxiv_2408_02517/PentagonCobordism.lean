module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.Defs
public import Papers.arxiv_2408_02517.PlanarReduction
public import Papers.arxiv_2408_02517.PlanarPacking

/-!
# Planar 2-Packing Reduction and Pentagon Cobordism

This module formalizes the planar $2$-packing reduction via Steinitz rearrangement (`Lemma 2.2`),
the small-length base cases ($n = 2, 3, 4$), and the pentagon cobordism into at most $3$ unit
rhombi (`Theorem 1.3`, $n = 5$ case) from Section 2 of Robert Miranda's *Cobordism of Domes Over
Curves* (arXiv:2408.02517).

## Main declarations

* Planar $2$-packing reduction: `prefixEdgeSum`, `curveOfPerm`,
  `exists_isPacking_two_of_isPlanar`.
* Small-length base cases: `integralCurve_two_isOrientablyCobordantToRhombi`,
  `integralCurve_three_isOrientablyCobordantToRhombi`,
  `unitRhombus_isOrientablyCobordantToRhombi`.
* Pentagon circumradius and two/three-rhombus cobordism:
  `exists_unit_dist_point_of_circumradius_le_one`, `pentagon_isOrientablyCobordantToRhombi`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 2 (`lines 146–184`, `\label{lemma-packing}` and `\label{thm:finite-cobordism}`):
  `exists_isPacking_two_of_isPlanar`, `exists_unit_dist_point_of_circumradius_le_one`,
  `pentagon_isOrientablyCobordantToRhombi`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace

/-! ### 0. Shared Euclidean Helpers -/

section SharedHelpers

private theorem finrank_orthogonal_singleton_eq_two {u : E3} (hu : u ≠ 0) :
    Module.finrank ℝ ((Submodule.span ℝ {u})ᗮ) = 2 := by
  have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hspan : Module.finrank ℝ (Submodule.span ℝ {u}) = 1 := finrank_span_singleton hu
  have hsum : Module.finrank ℝ (Submodule.span ℝ {u}) +
      Module.finrank ℝ ((Submodule.span ℝ {u})ᗮ) = 3 := by
    rw [Submodule.finrank_add_finrank_orthogonal]; exact hfinE
  omega

private theorem exists_unit_orthogonal_pair (p q : E3) :
    ∃ n : E3, ‖n‖ = 1 ∧ ∀ x ∈ Submodule.span ℝ ({p, q} : Set E3), ⟪x, n⟫_ℝ = 0 := by
  let V : Submodule ℝ E3 := Submodule.span ℝ ({p, q} : Set E3)
  have hV_le : Module.finrank ℝ V ≤ 2 :=
    (finrank_span_le_card ({p, q} : Set E3)).trans (by simpa using Finset.card_insert_le p {q})
  have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have horth_dim : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = 3 := by
    rw [Submodule.finrank_add_finrank_orthogonal]; exact hfinE
  obtain ⟨⟨n₀, hn₀⟩, hn₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega :
    0 < Module.finrank ℝ Vᗮ)
  have hn₀_ne' : n₀ ≠ 0 := fun h ↦ hn₀_ne (Subtype.ext h)
  refine ⟨‖n₀‖⁻¹ • n₀, ?_, fun x hx ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn₀_ne')]
  · rw [inner_smul_right, hn₀ x hx, mul_zero]

end SharedHelpers

/-! ### 1. Planar 2-Packing Reduction via Steinitz Rearrangement -/

section PlanarPackingReduction

/-- Partial sum of the first `r` edge vectors of `γ` permuted by `τ`. -/
def prefixEdgeSum {n : ℕ} (γ : IntegralCurve n) (τ : Equiv.Perm (Fin n)) (r : ℕ) : E3 :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r), γ.edgeVec (τ j)

private theorem prefixEdgeSum_zero {n : ℕ} (γ : IntegralCurve n) (τ : Equiv.Perm (Fin n)) :
    prefixEdgeSum γ τ 0 = 0 := by
  have hempty : Finset.univ.filter (fun j : Fin n ↦ j.1 < 0) = ∅ := by ext j; simp
  rw [prefixEdgeSum, hempty, Finset.sum_empty]

private theorem prefixEdgeSum_succ {n : ℕ} (γ : IntegralCurve n) (τ : Equiv.Perm (Fin n))
    (k : Fin n) :
    prefixEdgeSum γ τ (k.1 + 1) = prefixEdgeSum γ τ k.1 + γ.edgeVec (τ k) := by
  have hnot : k ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1) := by simp
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1 + 1) =
      insert k (Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun h ↦ by
        by_cases hjk : j.1 = k.1
        · exact Or.inl (Fin.ext hjk)
        · exact Or.inr (by omega),
      fun h ↦ h.elim (fun hjk ↦ by subst hjk; omega) (fun h ↦ by omega)⟩
  simp only [prefixEdgeSum, hfilt, Finset.sum_insert hnot, add_comm]

private theorem prefixEdgeSum_all {n : ℕ} (γ : IntegralCurve n) (τ : Equiv.Perm (Fin n)) :
    prefixEdgeSum γ τ n = 0 := by
  have hall : Finset.univ.filter (fun j : Fin n ↦ j.1 < n) = Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact j.isLt
  simp only [prefixEdgeSum, hall]
  exact (Fintype.sum_bijective τ τ.bijective _ _ fun _ ↦ rfl).trans γ.sum_edgeVec

/-- Integral curve obtained by starting at `γ.vertex ⟨0, hn⟩` and applying the permuted edge
vectors `j ↦ γ.edgeVec (τ j)`. -/
def curveOfPerm {n : ℕ} (hn : 0 < n) (γ : IntegralCurve n) (τ : Equiv.Perm (Fin n)) :
    IntegralCurve n where
  vertex k := γ.vertex ⟨0, hn⟩ + prefixEdgeSum γ τ k.1
  unit_edge k := by
    by_cases hlast : k.1 + 1 < n
    · have hnext : nextIdx k = ⟨k.1 + 1, hlast⟩ := by
        ext; simp [nextIdx_val, Nat.mod_eq_of_lt hlast]
      rw [hnext, dist_comm, dist_eq_norm, add_sub_add_left_eq_sub, prefixEdgeSum_succ,
        add_sub_cancel_left, γ.norm_edgeVec]
    · have hk_eq : k.1 + 1 = n := by have := k.isLt; omega
      have hnext : nextIdx k = ⟨0, hn⟩ := by
        ext; simp [nextIdx_val, hk_eq]
      rw [hnext, dist_eq_norm, prefixEdgeSum_zero, add_zero, add_sub_cancel_left]
      have h0 : prefixEdgeSum γ τ (k.1 + 1) = 0 := hk_eq.symm ▸ prefixEdgeSum_all γ τ
      rw [prefixEdgeSum_succ] at h0
      have heq : prefixEdgeSum γ τ k.1 = -γ.edgeVec (τ k) := eq_neg_of_add_eq_zero_left h0
      rw [heq, norm_neg, γ.norm_edgeVec]

@[simp, grind =] theorem curveOfPerm_vertex {n : ℕ} (hn : 0 < n) (γ : IntegralCurve n)
    (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    (curveOfPerm hn γ τ).vertex k = γ.vertex ⟨0, hn⟩ + prefixEdgeSum γ τ k.1 := rfl

private theorem curveOfPerm_one {n : ℕ} (hn : 0 < n) (γ : IntegralCurve n) :
    curveOfPerm hn γ 1 = γ := by
  refine IntegralCurve.ext (funext fun k ↦ ?_)
  rw [curveOfPerm_vertex]
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => simp [prefixEdgeSum_zero]
  | succ m ih =>
    have hm' : m < n := by omega
    have hstep := prefixEdgeSum_succ γ 1 ⟨m, hm'⟩
    have hnext : nextIdx (⟨m, hm'⟩ : Fin n) = ⟨m + 1, hm⟩ := by
      ext; simp [nextIdx_val, Nat.mod_eq_of_lt hm]
    simp only [Equiv.Perm.coe_one, id_eq, IntegralCurve.edgeVec_def, hnext] at hstep
    rw [hstep, ← add_assoc, ih hm', add_sub_cancel]

private theorem curveOfPerm_isPlanar {n : ℕ} (hn : 0 < n) (γ : IntegralCurve n)
    (hγ : γ.IsPlanar) (τ : Equiv.Perm (Fin n)) : (curveOfPerm hn γ τ).IsPlanar := by
  rw [IntegralCurve.isPlanar_iff_exists_normal] at hγ ⊢
  rcases hγ with ⟨p₀, normal, hne, horth⟩
  refine ⟨γ.vertex ⟨0, hn⟩, normal, hne, fun k ↦ ?_⟩
  rw [curveOfPerm_vertex, add_sub_cancel_left]
  unfold prefixEdgeSum
  rw [sum_inner]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [IntegralCurve.edgeVec_def,
    show γ.vertex (nextIdx (τ j)) - γ.vertex (τ j) =
      (γ.vertex (nextIdx (τ j)) - p₀) - (γ.vertex (τ j) - p₀) by module,
    inner_sub_left, horth _, horth _, sub_self]

private theorem curveOfPerm_adjSwap_isOrientablyRhombusEquiv {n : ℕ} (hn : 3 ≤ n)
    (γ : IntegralCurve n) (τ : Equiv.Perm (Fin n)) (s : AdjSwapIdx n) :
    IsOrientablyRhombusEquiv 1 (curveOfPerm (by omega) γ τ)
      (curveOfPerm (by omega) γ (τ * adjSwap s)) := by
  let hn0 : 0 < n := by omega
  let γ₁ := curveOfPerm hn0 γ τ
  let γ₂ := curveOfPerm hn0 γ (τ * adjSwap s)
  let i₀ : Fin n := ⟨s.1.1 + 1, s.2⟩
  have hprev_idx : prevIdx i₀ = s.1 := by
    ext; simp only [i₀, prevIdx_val]; have hs := s.1.isLt
    rw [show s.1.1 + 1 + n - 1 = s.1.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  have hadj_eq : adjSwap s = Equiv.swap s.1 i₀ := rfl
  have hsame : ∀ k : Fin n, k ≠ i₀ → γ₂.vertex k = γ₁.vertex k := by
    intro k hk
    rw [show γ₂.vertex k = γ.vertex ⟨0, hn0⟩ + prefixEdgeSum γ (τ * adjSwap s) k.1 from rfl,
      show γ₁.vertex k = γ.vertex ⟨0, hn0⟩ + prefixEdgeSum γ τ k.1 from rfl]
    congr 1
    by_cases hk_le : k.1 ≤ s.1.1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      have hne1 : j ≠ s.1 := fun h ↦ by rw [h] at hj_lt; omega
      have hne2 : j ≠ i₀ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [i₀] at this; omega
      rw [Equiv.Perm.mul_apply, hadj_eq, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · have hk_gt : s.1.1 + 1 < k.1 := by
        have hne_val : k.1 ≠ s.1.1 + 1 := fun h ↦ hk (Fin.ext h)
        omega
      let S := Finset.univ.filter (fun j : Fin n ↦ j.1 < k.1)
      have hbij : ∀ j ∈ S, adjSwap s j ∈ S := by
        intro j hj
        have hj_lt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hadj_eq]
        by_cases hj1 : j = s.1
        · rw [hj1, Equiv.swap_apply_left]; exact hk_gt
        · by_cases hj2 : j = i₀
          · rw [hj2, Equiv.swap_apply_right]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]; exact hj_lt
      exact Finset.sum_bij (fun j _ ↦ adjSwap s j) hbij
        (fun j₁ _ j₂ _ h ↦ (adjSwap s).injective h)
        (fun j hj ↦ ⟨adjSwap s j, hbij j hj, Equiv.swap_apply_self _ _ j⟩)
        (fun j _ ↦ by rw [Equiv.Perm.mul_apply])
  have hnext_ne : nextIdx i₀ ≠ i₀ := fun h ↦ by
    have := congrArg prevIdx h; rw [prevIdx_nextIdx, hprev_idx] at this
    have hv := congrArg Fin.val this; dsimp [i₀] at hv; omega
  have hprev_ne : prevIdx i₀ ≠ i₀ := fun h ↦ by
    rw [hprev_idx] at h; have hv := congrArg Fin.val h; dsimp [i₀] at hv; omega
  have hprev_dist : dist (γ₁.vertex (prevIdx i₀)) (γ₂.vertex i₀) = 1 := by
    rw [← hsame (prevIdx i₀) hprev_ne]
    have hunit := γ₂.unit_edge (prevIdx i₀)
    rwa [nextIdx_prevIdx] at hunit
  have hnext_dist : dist (γ₂.vertex i₀) (γ₁.vertex (nextIdx i₀)) = 1 := by
    rw [← hsame (nextIdx i₀) hnext_ne]
    exact γ₂.unit_edge i₀
  have hcurve_eq : γ₂ = IntegralCurve.setVertex γ₁ i₀ (γ₂.vertex i₀) hprev_dist hnext_dist := by
    refine IntegralCurve.ext (funext fun k ↦ ?_)
    change γ₂.vertex k = if k = i₀ then γ₂.vertex i₀ else γ₁.vertex k
    split_ifs with hk
    · rw [hk]
    · exact hsame k hk
  change IsOrientablyRhombusEquiv 1 γ₁ γ₂
  rw [hcurve_eq]
  exact rhombusFlip_isOrientablyRhombusEquiv hn γ₁ i₀ (γ₂.vertex i₀) hprev_dist hnext_dist

private theorem adjSwapProd_append_singleton {n : ℕ} (L : List (AdjSwapIdx n))
    (s : AdjSwapIdx n) : adjSwapProd (L ++ [s]) = adjSwapProd L * adjSwap s := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.cons_append, adjSwapProd_cons, ih, mul_assoc]

private theorem curveOfPerm_adjSwapProd_isOrientablyRhombusEquiv {n : ℕ} (hn : 3 ≤ n)
    (γ : IntegralCurve n) (L : List (AdjSwapIdx n)) :
    IsOrientablyRhombusEquiv L.length (curveOfPerm (by omega) γ 1)
      (curveOfPerm (by omega) γ (adjSwapProd L)) := by
  induction L using List.reverseRecOn with
  | nil =>
    simpa using isOrientablyRhombusEquiv_refl (by omega : 1 ≤ n) (curveOfPerm (by omega) γ 1)
  | append_singleton L s ih =>
    rw [List.length_append, List.length_singleton, adjSwapProd_append_singleton]
    exact IsOrientablyRhombusEquiv.trans (by omega : 1 ≤ n) ih
      (curveOfPerm_adjSwap_isOrientablyRhombusEquiv hn γ (adjSwapProd L) s)

/-- Every planar integral curve of length `n ≥ 2` is orientably rhombus equivalent using at most
`Nat.choose n 2` rhombi to a planar integral curve that is `2`-packing around vertex `0`. -/
theorem exists_isPacking_two_of_isPlanar {n : ℕ} (hn : 2 ≤ n) (γ : IntegralCurve n)
    (hγ : γ.IsPlanar) :
    ∃ (γ' : IntegralCurve n) (k : ℕ),
      γ'.IsPlanar ∧ γ'.IsPackingAround 2 ⟨0, by omega⟩ ∧ k ≤ Nat.choose n 2 ∧
        IsOrientablyRhombusEquiv k γ γ' := by
  by_cases hn2 : n = 2
  · subst hn2
    refine ⟨γ, 0, hγ, fun j ↦ ?_, Nat.zero_le _, isOrientablyRhombusEquiv_refl (by omega) γ⟩
    fin_cases j
    · simp
    · have h0 := γ.unit_edge 0
      rw [show nextIdx (0 : Fin 2) = 1 by decide] at h0
      change dist (γ.vertex 0) (γ.vertex 1) < 2; linarith
  · have hn3 : 3 ≤ n := by omega
    obtain ⟨p₀, normal, hne, horth⟩ := (IntegralCurve.isPlanar_iff_exists_normal γ).mp hγ
    let D : Submodule ℝ E3 := (Submodule.span ℝ {normal})ᗮ
    have hdimD : Module.finrank ℝ D = 2 := finrank_orthogonal_singleton_eq_two hne
    let b₂ : OrthonormalBasis (Fin 2) ℝ D :=
      (stdOrthonormalBasis ℝ D).reindex (finCongr hdimD)
    let ι : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] E3 :=
      D.subtypeₗᵢ.comp b₂.repr.symm.toLinearIsometry
    have hedge_D : ∀ i : Fin n, γ.edgeVec i ∈ D := fun i ↦ by
      change γ.edgeVec i ∈ (Submodule.span ℝ {normal})ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, IntegralCurve.edgeVec_def,
        show γ.vertex (nextIdx i) - γ.vertex i =
          (γ.vertex (nextIdx i) - p₀) - (γ.vertex i - p₀) by module,
        inner_sub_left, horth _, horth _, sub_self]
    let u : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ b₂.repr ⟨γ.edgeVec i, hedge_D i⟩
    have hιu : ∀ i : Fin n, ι (u i) = γ.edgeVec i := fun i ↦ by simp [ι, u]
    have hu_norm : ∀ i : Fin n, ‖u i‖ = 1 := fun i ↦ by
      rw [← ι.norm_map, hιu, γ.norm_edgeVec]
    have hu_sum : ∑ i : Fin n, u i = 0 := by
      apply ι.injective
      rw [map_sum, map_zero]
      simp_rw [hιu]
      exact γ.sum_edgeVec
    obtain ⟨σ, hσ⟩ := steinitz_rearrangement_twoD u hu_norm hu_sum
    obtain ⟨L, hlen, hprod⟩ := exists_adjSwapProd_eq σ
    let γ' := curveOfPerm (by omega) γ σ
    refine ⟨γ', L.length, curveOfPerm_isPlanar (by omega) γ hγ σ, fun j ↦ ?_, hlen, ?_⟩
    · rw [curveOfPerm_vertex, curveOfPerm_vertex, prefixEdgeSum_zero, add_zero, dist_comm,
        dist_eq_norm, add_sub_cancel_left]
      have hmap : prefixEdgeSum γ σ j.1 =
          ι (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < j.1), u (σ i)) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hιu (σ i)).symm
      rw [hmap, ι.norm_map]
      exact hσ j.1 (Nat.le_of_lt j.isLt)
    · have heq := curveOfPerm_adjSwapProd_isOrientablyRhombusEquiv hn3 γ L
      rwa [curveOfPerm_one, hprod] at heq

end PlanarPackingReduction

/-! ### 2. Small-Length Base Cases (`n = 2, 3, 4`) -/

section SmallLengthBaseCases

private def twoEdgeSurface : OrientedGraphSurface 1 where
  numVerts := 2; numEdges := 2; rev e := ⟨1 - e.1, by omega⟩
  rev_rev e := by fin_cases e <;> decide
  rev_ne e := by fin_cases e <;> decide
  src e := match e with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  dst e := match e with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 0
  src_rev e := by fin_cases e <;> decide
  numTris := 0; tri t _ := t.elim0; tri_closed t _ := t.elim0
  bdry _ := [0, 1]; bdry_nonempty _ := by decide
  bdry_closed i j := by fin_cases i; fin_cases j <;> decide
  oriented_edge_count e := by fin_cases e <;> decide

/-- Any integral curve of length `2` admits a zero-triangle orientable dome (`0` rhombi). -/
theorem integralCurve_two_isOrientablyCobordantToRhombi (γ : IntegralCurve 2) :
    IsOrientablyCobordantToRhombi γ 0 Fin.elim0 := by
  refine ⟨twoEdgeSurface, γ.vertex, fun e ↦ ?_, fun i ↦ ?_⟩
  · fin_cases e
    · have h0 := γ.unit_edge 0; rw [show nextIdx (0 : Fin 2) = 1 by decide] at h0; exact h0
    · have h1 := γ.unit_edge 1; rw [show nextIdx (1 : Fin 2) = 0 by decide] at h1; exact h1
  · rcases i with ⟨_ | m, hi⟩
    · refine ⟨rfl, false, fun j ↦ ?_⟩; fin_cases j <;> rfl
    · omega

private def threeEdgeTriangleSurface : OrientedGraphSurface 1 where
  numVerts := 3; numEdges := 6; numTris := 1
  rev e := ⟨(e.1 + 3) % 6, Nat.mod_lt _ (by omega)⟩
  rev_rev e := by fin_cases e <;> decide
  rev_ne e := by fin_cases e <;> decide
  src e := match e with
    | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 1 | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 0
  dst e := match e with
    | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 0 | ⟨4, _⟩ => 1 | ⟨5, _⟩ => 2
  src_rev e := by fin_cases e <;> decide
  tri _ k := match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2
  tri_closed t k := by fin_cases t; fin_cases k <;> decide
  bdry _ := [0, 1, 2]; bdry_nonempty _ := by decide
  bdry_closed i j := by fin_cases i; fin_cases j <;> decide
  oriented_edge_count e := by fin_cases e <;> decide

/-- Any integral curve of length `3` is domed by a single equilateral triangle (`0` rhombi). -/
theorem integralCurve_three_isOrientablyCobordantToRhombi (γ : IntegralCurve 3) :
    IsOrientablyCobordantToRhombi γ 0 Fin.elim0 := by
  refine ⟨threeEdgeTriangleSurface, γ.vertex, fun e ↦ ?_, fun i ↦ ?_⟩
  · fin_cases e
    · exact γ.unit_edge 0
    · exact γ.unit_edge 1
    · exact γ.unit_edge 2
    · rw [dist_comm]; exact γ.unit_edge 0
    · rw [dist_comm]; exact γ.unit_edge 1
    · rw [dist_comm]; exact γ.unit_edge 2
  · rcases i with ⟨_ | m, hi⟩
    · refine ⟨rfl, false, fun j ↦ ?_⟩; fin_cases j <;> rfl
    · omega

/-- Any unit rhombus (`IntegralCurve 4`) is orientably cobordant to itself (`1` rhombus). -/
theorem unitRhombus_isOrientablyCobordantToRhombi (ρ : UnitRhombus) :
    IsOrientablyCobordantToRhombi ρ 1 (fun _ ↦ ρ) := by
  obtain ⟨_, h⟩ := isOrientablyRhombusEquiv_refl (by omega : 1 ≤ 4) ρ
  exact HasOrientableDome.of_equiv (Equiv.refl (Fin 2)) (fun i ↦ by fin_cases i <;> rfl)
    (fun i _ ↦ by fin_cases i <;> rfl) h

end SmallLengthBaseCases

/-! ### 3. Pentagon Circumradius and Two-Rhombus Cobordism (`n = 5`) -/

section PentagonCobordism

/-- If `v₂` and `v₃` lie at unit distance and `4 ⟪v₂ - v₀, v₃ - v₀⟫² ≤ 3 ‖v₂ - v₀‖² ‖v₃ - v₀‖²`,
there exists a point `z ∈ E3` at Euclidean distance `1` from each of `v₀`, `v₂`, and `v₃`. -/
theorem exists_unit_dist_point_of_circumradius_le_one (v₀ v₂ v₃ : E3) (h23 : dist v₂ v₃ = 1)
    (hcirc : 4 * ⟪v₂ - v₀, v₃ - v₀⟫_ℝ ^ 2 ≤ 3 * ‖v₂ - v₀‖ ^ 2 * ‖v₃ - v₀‖ ^ 2) :
    ∃ z : E3, dist z v₀ = 1 ∧ dist z v₂ = 1 ∧ dist z v₃ = 1 := by
  let p : E3 := v₂ - v₀
  let q : E3 := v₃ - v₀
  have hqp : ‖q - p‖ = 1 := by
    have : q - p = v₃ - v₂ := by simp only [p, q]; module
    rw [this, ← dist_eq_norm, dist_comm]; exact h23
  have hex_c : ∃ c ∈ Submodule.span ℝ ({p, q} : Set E3),
      ‖c‖ ^ 2 ≤ 1 ∧ 2 * ⟪c, p⟫_ℝ = ‖p‖ ^ 2 ∧ 2 * ⟪c, q⟫_ℝ = ‖q‖ ^ 2 := by
    by_cases hp0 : p = 0
    · have hq1 : ‖q‖ = 1 := by simpa [hp0] using hqp
      refine ⟨(1 / 2 : ℝ) • q,
        Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), ?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hq1]; norm_num
      · simp [hp0]
      · rw [inner_smul_left, real_inner_self_eq_norm_sq, hq1]; norm_num
    · by_cases hq0 : q = 0
      · have hp1 : ‖p‖ = 1 := by simpa [hq0] using hqp
        refine ⟨(1 / 2 : ℝ) • p,
          Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), ?_, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), hp1]; norm_num
        · rw [inner_smul_left, real_inner_self_eq_norm_sq, hp1]; norm_num
        · simp [hq0]
      · have hp_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp0)
        have hq_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq0)
        let D : ℝ := ‖p‖ ^ 2 * ‖q‖ ^ 2 - ⟪p, q⟫_ℝ ^ 2
        have hD_pos : 0 < D := by dsimp [D]; nlinarith [mul_pos hp_pos hq_pos]
        let α : ℝ := (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖q‖ ^ 2 * ⟪p, q⟫_ℝ) / (2 * D)
        let β : ℝ := (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖p‖ ^ 2 * ⟪p, q⟫_ℝ) / (2 * D)
        let c : E3 := α • p + β • q
        have hc_mem : c ∈ Submodule.span ℝ ({p, q} : Set E3) :=
          Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        have hcp : 2 * ⟪c, p⟫_ℝ = ‖p‖ ^ 2 := by
          simp only [c, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
            starRingEnd_apply, star_trivial, real_inner_comm p q]
          dsimp [α, β]
          have hnum : (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖q‖ ^ 2 * ⟪p, q⟫_ℝ) * ‖p‖ ^ 2 +
              (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖p‖ ^ 2 * ⟪p, q⟫_ℝ) * ⟪p, q⟫_ℝ = ‖p‖ ^ 2 * D := by
            dsimp [D]; ring
          calc 2 * ((‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖q‖ ^ 2 * ⟪p, q⟫_ℝ) / (2 * D) * ‖p‖ ^ 2 +
                (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖p‖ ^ 2 * ⟪p, q⟫_ℝ) / (2 * D) * ⟪p, q⟫_ℝ)
              = (((‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖q‖ ^ 2 * ⟪p, q⟫_ℝ) * ‖p‖ ^ 2 +
                  (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖p‖ ^ 2 * ⟪p, q⟫_ℝ) * ⟪p, q⟫_ℝ)) * 2 / (2 * D) := by
                ring
            _ = (‖p‖ ^ 2 * D) * 2 / (D * 2) := by rw [hnum, mul_comm 2 D]
            _ = ‖p‖ ^ 2 := by
              rw [mul_div_mul_right _ _ two_ne_zero, mul_div_cancel_right₀ _ hD_pos.ne']
        have hcq : 2 * ⟪c, q⟫_ℝ = ‖q‖ ^ 2 := by
          simp only [c, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
            starRingEnd_apply, star_trivial]
          dsimp [α, β]
          have hnum : (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖q‖ ^ 2 * ⟪p, q⟫_ℝ) * ⟪p, q⟫_ℝ +
              (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖p‖ ^ 2 * ⟪p, q⟫_ℝ) * ‖q‖ ^ 2 = ‖q‖ ^ 2 * D := by
            dsimp [D]; ring
          calc 2 * ((‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖q‖ ^ 2 * ⟪p, q⟫_ℝ) / (2 * D) * ⟪p, q⟫_ℝ +
                (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖p‖ ^ 2 * ⟪p, q⟫_ℝ) / (2 * D) * ‖q‖ ^ 2)
              = ((‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖q‖ ^ 2 * ⟪p, q⟫_ℝ) * ⟪p, q⟫_ℝ +
                  (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖p‖ ^ 2 * ⟪p, q⟫_ℝ) * ‖q‖ ^ 2) * 2 / (2 * D) := by
                ring
            _ = (‖q‖ ^ 2 * D) * 2 / (D * 2) := by rw [hnum, mul_comm 2 D]
            _ = ‖q‖ ^ 2 := by
              rw [mul_div_mul_right _ _ two_ne_zero, mul_div_cancel_right₀ _ hD_pos.ne']
        have hqp_exp : ‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * ⟪p, q⟫_ℝ = 1 := by
          have h1 : ‖q - p‖ ^ 2 = 1 := by rw [hqp, one_pow]
          rw [norm_sub_sq_real, real_inner_comm p q] at h1; linarith
        have hc_sq : ‖c‖ ^ 2 = (‖p‖ ^ 2 * ‖q‖ ^ 2) / (4 * D) := by
          rw [← real_inner_self_eq_norm_sq]
          have hcc : ⟪c, c⟫_ℝ = α * ⟪c, p⟫_ℝ + β * ⟪c, q⟫_ℝ := by
            conv_lhs => rhs; change α • p + β • q
            rw [inner_add_right, inner_smul_right, inner_smul_right]
          rw [hcc, show ⟪c, p⟫_ℝ = ‖p‖ ^ 2 / 2 by linarith, show ⟪c, q⟫_ℝ = ‖q‖ ^ 2 / 2 by linarith]
          dsimp [α, β]
          rw [div_mul_div_comm, div_mul_div_comm, ← add_div,
            show 2 * D * 2 = 4 * D by ring]
          congr 1
          calc (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖q‖ ^ 2 * ⟪p, q⟫_ℝ) * ‖p‖ ^ 2 +
                (‖p‖ ^ 2 * ‖q‖ ^ 2 - ‖p‖ ^ 2 * ⟪p, q⟫_ℝ) * ‖q‖ ^ 2
              = ‖p‖ ^ 2 * ‖q‖ ^ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2 - 2 * ⟪p, q⟫_ℝ) := by ring
            _ = ‖p‖ ^ 2 * ‖q‖ ^ 2 := by rw [hqp_exp, mul_one]
        refine ⟨c, hc_mem, ?_, hcp, hcq⟩
        rw [hc_sq, div_le_one (by linarith)]
        dsimp [D]; linarith
  obtain ⟨c, hc_mem, hc_le1, hcp, hcq⟩ := hex_c
  obtain ⟨n, hn_norm, hn_orth⟩ := exists_unit_orthogonal_pair p q
  have hnp : ⟪p, n⟫_ℝ = 0 := hn_orth p (Submodule.subset_span (by simp))
  have hnq : ⟪q, n⟫_ℝ = 0 := hn_orth q (Submodule.subset_span (by simp))
  have hnc : ⟪c, n⟫_ℝ = 0 := hn_orth c hc_mem
  let h : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  have hh_sq : h ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt (by linarith)
  let z : E3 := v₀ + (c + h • n)
  have hz0 : ‖z - v₀‖ ^ 2 = 1 := by
    have : z - v₀ = c + h • n := by simp only [z]; module
    rw [this, norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      hn_norm, mul_one, inner_smul_right, hnc, mul_zero]
    linarith
  have hz2 : ‖z - v₂‖ ^ 2 = 1 := by
    have : z - v₂ = (c - p) + h • n := by simp only [z, p]; module
    rw [this, norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hn_norm, mul_one, inner_sub_left, inner_smul_right,
      inner_smul_right, hnc, hnp]
    linarith
  have hz3 : ‖z - v₃‖ ^ 2 = 1 := by
    have : z - v₃ = (c - q) + h • n := by simp only [z, q]; module
    rw [this, norm_add_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), hn_norm, mul_one, inner_sub_left, inner_smul_right,
      inner_smul_right, hnc, hnq]
    linarith
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [dist_eq_norm]; exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hz0)
  · rw [dist_eq_norm]; exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hz2)
  · rw [dist_eq_norm]; exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hz3)

private def pentagonTwoRhombiSurface : OrientedGraphSurface 3 where
  numVerts := 6; numEdges := 16; numTris := 1
  rev e := if h : e.1 < 8 then ⟨e.1 + 8, by omega⟩ else ⟨e.1 - 8, by omega⟩
  rev_rev e := by fin_cases e <;> decide
  rev_ne e := by fin_cases e <;> decide
  src e := ![0, 1, 2, 3, 4, 5, 5, 5, 1, 2, 3, 4, 0, 0, 2, 3] e
  dst e := ![1, 2, 3, 4, 0, 0, 2, 3, 0, 1, 2, 3, 4, 5, 5, 5] e
  src_rev e := by fin_cases e <;> decide
  tri _ := ![2, 15, 6]
  tri_closed t k := by fin_cases t; fin_cases k <;> decide
  bdry := ![[0, 1, 2, 3, 4], [9, 8, 13, 6], [12, 11, 15, 5]]
  bdry_nonempty c := by fin_cases c <;> decide
  bdry_closed c j := by fin_cases c <;> (fin_cases j <;> decide)
  oriented_edge_count e := by fin_cases e <;> decide

private theorem pentagon_two_rhombi_of_exists_center (γ : IntegralCurve 5) (z : E3)
    (hz0 : dist z (γ.vertex 0) = 1) (hz2 : dist z (γ.vertex 2) = 1)
    (hz3 : dist z (γ.vertex 3) = 1) :
    ∃ ρ : Fin 2 → UnitRhombus, IsOrientablyCobordantToRhombi γ 2 ρ := by
  have h01 : dist (γ.vertex 0) (γ.vertex 1) = 1 := by
    have h := γ.unit_edge 0; rw [show nextIdx (0 : Fin 5) = 1 by decide] at h; exact h
  have h12 : dist (γ.vertex 1) (γ.vertex 2) = 1 := by
    have h := γ.unit_edge 1; rw [show nextIdx (1 : Fin 5) = 2 by decide] at h; exact h
  have h23 : dist (γ.vertex 2) (γ.vertex 3) = 1 := by
    have h := γ.unit_edge 2; rw [show nextIdx (2 : Fin 5) = 3 by decide] at h; exact h
  have h34 : dist (γ.vertex 3) (γ.vertex 4) = 1 := by
    have h := γ.unit_edge 3; rw [show nextIdx (3 : Fin 5) = 4 by decide] at h; exact h
  have h40 : dist (γ.vertex 4) (γ.vertex 0) = 1 := by
    have h := γ.unit_edge 4; rw [show nextIdx (4 : Fin 5) = 0 by decide] at h; exact h
  let ρ₁ : UnitRhombus :=
    { vertex := ![γ.vertex 2, γ.vertex 1, γ.vertex 0, z]
      unit_edge := fun k ↦ by
        fin_cases k
        · rw [show nextIdx ⟨0, by decide⟩ = ⟨1, by decide⟩ by decide, dist_comm]; exact h12
        · rw [show nextIdx ⟨1, by decide⟩ = ⟨2, by decide⟩ by decide, dist_comm]; exact h01
        · rw [show nextIdx ⟨2, by decide⟩ = ⟨3, by decide⟩ by decide, dist_comm]; exact hz0
        · rw [show nextIdx ⟨3, by decide⟩ = ⟨0, by decide⟩ by decide]; exact hz2 }
  let ρ₂ : UnitRhombus :=
    { vertex := ![γ.vertex 0, γ.vertex 4, γ.vertex 3, z]
      unit_edge := fun k ↦ by
        fin_cases k
        · rw [show nextIdx ⟨0, by decide⟩ = ⟨1, by decide⟩ by decide, dist_comm]; exact h40
        · rw [show nextIdx ⟨1, by decide⟩ = ⟨2, by decide⟩ by decide, dist_comm]; exact h34
        · rw [show nextIdx ⟨2, by decide⟩ = ⟨3, by decide⟩ by decide, dist_comm]; exact hz3
        · rw [show nextIdx ⟨3, by decide⟩ = ⟨0, by decide⟩ by decide]; exact hz0 }
  let v : Fin 6 → E3 := ![γ.vertex 0, γ.vertex 1, γ.vertex 2, γ.vertex 3, γ.vertex 4, z]
  refine ⟨![ρ₁, ρ₂], pentagonTwoRhombiSurface, v, fun e ↦ ?_, fun c ↦ ?_⟩
  · fin_cases e
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h40
    · exact hz0
    · exact hz2
    · exact hz3
    · rw [dist_comm]; exact h01
    · rw [dist_comm]; exact h12
    · rw [dist_comm]; exact h23
    · rw [dist_comm]; exact h34
    · rw [dist_comm]; exact h40
    · rw [dist_comm]; exact hz0
    · rw [dist_comm]; exact hz2
    · rw [dist_comm]; exact hz3
  · fin_cases c
    · refine ⟨rfl, false, fun j ↦ ?_⟩; fin_cases j <;> rfl
    · refine ⟨rfl, false, fun j ↦ ?_⟩; fin_cases j <;> rfl
    · refine ⟨rfl, false, fun j ↦ ?_⟩; fin_cases j <;> rfl

private theorem exists_diagonal_norm_sq_le_three (γ : IntegralCurve 5) :
    ∃ i : Fin 5, ‖γ.vertex (nextIdx (nextIdx i)) - γ.vertex i‖ ^ 2 ≤ 3 := by
  by_contra hall
  push Not at hall
  have hdot : ∀ i : Fin 5, (1 / 2 : ℝ) < ⟪γ.edgeVec i, γ.edgeVec (nextIdx i)⟫_ℝ := by
    intro i
    have hgt := hall i
    have hsum : γ.vertex (nextIdx (nextIdx i)) - γ.vertex i =
        γ.edgeVec i + γ.edgeVec (nextIdx i) := by
      simp only [IntegralCurve.edgeVec_def]; module
    rw [hsum, norm_add_sq_real, γ.norm_edgeVec, γ.norm_edgeVec] at hgt
    linarith
  have hdiff_lt1 : ∀ i : Fin 5, ‖γ.edgeVec (nextIdx i) - γ.edgeVec i‖ < 1 := by
    intro i
    have hsq : ‖γ.edgeVec (nextIdx i) - γ.edgeVec i‖ ^ 2 < 1 := by
      rw [norm_sub_sq_real, γ.norm_edgeVec, γ.norm_edgeVec, real_inner_comm]
      linarith [hdot i]
    nlinarith [norm_nonneg (γ.edgeVec (nextIdx i) - γ.edgeVec i)]
  have hinner_gt_neg1 : ∀ a b : Fin 5, ‖γ.edgeVec a - γ.edgeVec b‖ < 2 →
      -1 < ⟪γ.edgeVec a, γ.edgeVec b⟫_ℝ := by
    intro a b hlt
    have hsq : ‖γ.edgeVec a - γ.edgeVec b‖ ^ 2 < 4 := by
      nlinarith [norm_nonneg (γ.edgeVec a - γ.edgeVec b)]
    rw [norm_sub_sq_real, γ.norm_edgeVec, γ.norm_edgeVec] at hsq
    linarith
  have h20 : -1 < ⟪γ.edgeVec 2, γ.edgeVec 0⟫_ℝ := by
    apply hinner_gt_neg1
    calc ‖γ.edgeVec 2 - γ.edgeVec 0‖
        = ‖(γ.edgeVec 2 - γ.edgeVec 1) + (γ.edgeVec 1 - γ.edgeVec 0)‖ := by congr 1; module
      _ ≤ ‖γ.edgeVec 2 - γ.edgeVec 1‖ + ‖γ.edgeVec 1 - γ.edgeVec 0‖ := norm_add_le _ _
      _ < 1 + 1 := add_lt_add (hdiff_lt1 1) (hdiff_lt1 0)
      _ = 2 := by norm_num
  have h24 : -1 < ⟪γ.edgeVec 2, γ.edgeVec 4⟫_ℝ := by
    apply hinner_gt_neg1
    calc ‖γ.edgeVec 2 - γ.edgeVec 4‖
        = ‖(γ.edgeVec 2 - γ.edgeVec 3) + (γ.edgeVec 3 - γ.edgeVec 4)‖ := by congr 1; module
      _ ≤ ‖γ.edgeVec 2 - γ.edgeVec 3‖ + ‖γ.edgeVec 3 - γ.edgeVec 4‖ := norm_add_le _ _
      _ < 1 + 1 := add_lt_add (by rw [norm_sub_rev]; exact hdiff_lt1 2)
          (by rw [norm_sub_rev]; exact hdiff_lt1 3)
      _ = 2 := by norm_num
  have hsum0 : ⟪γ.edgeVec 2, ∑ i : Fin 5, γ.edgeVec i⟫_ℝ = 0 := by
    rw [γ.sum_edgeVec, inner_zero_right]
  rw [Fin.sum_univ_five, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
    γ.inner_edgeVec_self] at hsum0
  have h21 : (1 / 2 : ℝ) < ⟪γ.edgeVec 2, γ.edgeVec 1⟫_ℝ := by
    rw [real_inner_comm]; exact hdot 1
  have h23 : (1 / 2 : ℝ) < ⟪γ.edgeVec 2, γ.edgeVec 3⟫_ℝ := hdot 2
  linarith

private theorem exists_circle_flip_circumradius_le_one (v₀ v₁ v₂ v₃ : E3)
    (h01 : dist v₀ v₁ = 1) (h12 : dist v₁ v₂ = 1) (h23 : dist v₂ v₃ = 1)
    (hplan : ∃ (p₀ normal : E3), normal ≠ 0 ∧
      ⟪v₀ - p₀, normal⟫_ℝ = 0 ∧ ⟪v₁ - p₀, normal⟫_ℝ = 0 ∧
      ⟪v₂ - p₀, normal⟫_ℝ = 0 ∧ ⟪v₃ - p₀, normal⟫_ℝ = 0)
    (hb3 : ‖v₃ - v₀‖ ^ 2 ≤ 3) :
    ∃ v₂' : E3, dist v₁ v₂' = 1 ∧ dist v₂' v₃ = 1 ∧
      4 * ⟪v₂' - v₀, v₃ - v₀⟫_ℝ ^ 2 ≤ 3 * ‖v₂' - v₀‖ ^ 2 * ‖v₃ - v₀‖ ^ 2 := by
  obtain ⟨p₀, normal, hnorm_ne, hv0, hv1, _, hv3⟩ := hplan
  let a : E3 := v₁ - v₀
  let p : E3 := v₂ - v₀
  let b : E3 := v₃ - v₀
  let m : E3 := (1 / 2 : ℝ) • (v₁ + v₃)
  let r₀ : E3 := v₂ - m
  let w : E3 := v₃ - v₁
  have ha_sq : ‖a‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, h01, one_pow]
  have hpa_sq : ‖p - a‖ ^ 2 = 1 := by
    have : p - a = v₂ - v₁ := by simp only [p, a]; module
    rw [this, ← dist_eq_norm, dist_comm, h12, one_pow]
  have hbp_sq : ‖b - p‖ ^ 2 = 1 := by
    have : b - p = v₃ - v₂ := by simp only [b, p]; module
    rw [this, ← dist_eq_norm, dist_comm, h23, one_pow]
  have hpb_sq : ‖p - b‖ ^ 2 = 1 := by rw [norm_sub_rev]; exact hbp_sq
  have hba_exp : ‖b - a‖ ^ 2 = 1 + ‖b‖ ^ 2 - 2 * ⟪a, b⟫_ℝ := by
    rw [norm_sub_sq_real, ha_sq, real_inner_comm a b]; ring
  have hm_sub : m - v₀ = (1 / 2 : ℝ) • (a + b) := by simp only [m, a, b]; module
  have hpa_vec : p - a = r₀ + (1 / 2 : ℝ) • (b - a) := by simp only [r₀, m, a, p, b]; module
  have hpb_vec : p - b = r₀ - (1 / 2 : ℝ) • (b - a) := by simp only [r₀, m, a, p, b]; module
  have hr₀_sq : ‖r₀‖ ^ 2 = 1 - (1 / 4 : ℝ) * ‖b - a‖ ^ 2 := by
    have h1 : ‖p - a‖ ^ 2 = ‖r₀ + (1 / 2 : ℝ) • (b - a)‖ ^ 2 := by rw [hpa_vec]
    have h2 : ‖p - b‖ ^ 2 = ‖r₀ - (1 / 2 : ℝ) • (b - a)‖ ^ 2 := by rw [hpb_vec]
    rw [hpa_sq] at h1; rw [hpb_sq] at h2
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
      mul_pow, inner_smul_right] at h1
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num),
      mul_pow, inner_smul_right] at h2
    linarith only [h1, h2]
  let e : E3 := ‖normal‖⁻¹ • normal
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnorm_ne)]
  have ha_n : ⟪a, normal⟫_ℝ = 0 := by
    rw [show a = (v₁ - p₀) - (v₀ - p₀) by simp only [a]; module, inner_sub_left, hv1, hv0,
      sub_self]
  have hb_n : ⟪b, normal⟫_ℝ = 0 := by
    rw [show b = (v₃ - p₀) - (v₀ - p₀) by simp only [b]; module, inner_sub_left, hv3, hv0,
      sub_self]
  have hae : ⟪a, e⟫_ℝ = 0 := by rw [inner_smul_right, ha_n, mul_zero]
  have hbe : ⟪b, e⟫_ℝ = 0 := by rw [inner_smul_right, hb_n, mul_zero]
  have hew : ⟪w, e⟫_ℝ = 0 := by
    rw [show w = b - a by simp only [w, a, b]; module, inner_sub_left, hbe, hae, sub_self]
  let p_mid : E3 := m + ‖r₀‖ • e
  have h_quad : ∀ x : E3, dist v₁ x = 1 → dist x v₃ = 1 →
      ((‖x - v₀‖ ^ 2 + ‖b‖ ^ 2 - 1) ^ 2 ≤ 3 * ‖x - v₀‖ ^ 2 * ‖b‖ ^ 2 ↔
        4 * ⟪x - v₀, b⟫_ℝ ^ 2 ≤ 3 * ‖x - v₀‖ ^ 2 * ‖b‖ ^ 2) := by
    intro x _ hx3
    have hbx : ‖b - (x - v₀)‖ ^ 2 = 1 := by
      have : b - (x - v₀) = v₃ - x := by simp only [b]; module
      rw [this, ← dist_eq_norm, dist_comm, hx3, one_pow]
    rw [norm_sub_sq_real, real_inner_comm (x - v₀) b] at hbx
    have h2 : 2 * ⟪x - v₀, b⟫_ℝ = ‖x - v₀‖ ^ 2 + ‖b‖ ^ 2 - 1 := by linarith only [hbx]
    have h4 : 4 * ⟪x - v₀, b⟫_ℝ ^ 2 = (2 * ⟪x - v₀, b⟫_ℝ) ^ 2 := by ring
    rw [h4, h2]
  have hmid_dist : dist v₁ p_mid = 1 ∧ dist p_mid v₃ = 1 := by
    have h1 : p_mid - v₁ = (1 / 2 : ℝ) • w + ‖r₀‖ • e := by simp only [p_mid, m, w]; module
    have h2 : p_mid - v₃ = -(1 / 2 : ℝ) • w + ‖r₀‖ • e := by simp only [p_mid, m, w]; module
    have hw_vec : w = b - a := by simp only [w, a, b]; module
    have hw_ba : ‖w‖ ^ 2 = ‖b - a‖ ^ 2 := by rw [hw_vec]
    have hsq1 : ‖p_mid - v₁‖ ^ 2 = 1 := by
      rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by norm_num), abs_norm, he_norm, mul_one, mul_pow,
        inner_smul_left, inner_smul_right, hew, hw_ba]
      linarith only [hr₀_sq]
    have hsq2 : ‖p_mid - v₃‖ ^ 2 = 1 := by
      rw [h2, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_neg (by norm_num), abs_norm, he_norm, mul_one, mul_pow,
        inner_smul_left, inner_smul_right, hew, hw_ba]
      linarith only [hr₀_sq]
    exact ⟨by
        rw [dist_comm, dist_eq_norm]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq1),
      by
        rw [dist_eq_norm]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq2)⟩
  have hX_mid : ‖p_mid - v₀‖ ^ 2 = 1 + ⟪a, b⟫_ℝ := by
    have hsub : p_mid - v₀ = (1 / 2 : ℝ) • (a + b) + ‖r₀‖ • e := by
      calc p_mid - v₀ = (m - v₀) + ‖r₀‖ • e := by simp only [p_mid]; module
        _ = (1 / 2 : ℝ) • (a + b) + ‖r₀‖ • e := by rw [hm_sub]
    rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num), abs_norm, he_norm, mul_one, mul_pow,
      norm_add_sq_real, ha_sq, inner_smul_left, inner_smul_right,
      inner_add_left, hae, hbe]
    linarith only [hr₀_sq, hba_exp]
  set B : ℝ := ‖b‖ ^ 2
  set Xm : ℝ := ‖p_mid - v₀‖ ^ 2
  have hB_nonneg : 0 ≤ B := sq_nonneg _
  have hab_sq : ⟪a, b⟫_ℝ ^ 2 ≤ B := by
    have hcs := abs_real_inner_le_norm a b
    have hcs2 : ⟪a, b⟫_ℝ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    calc ⟪a, b⟫_ℝ ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := hcs2
      _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by ring
      _ = B := by rw [ha_sq, one_mul]
  have hab_lb : B - 3 ≤ 2 * ⟪a, b⟫_ℝ := by
    have hnn : 0 ≤ ‖r₀‖ ^ 2 := sq_nonneg _
    linarith only [hnn, hr₀_sq, hba_exp]
  have hmid_ok : (Xm + B - 1) ^ 2 ≤ 3 * Xm * B := by
    by_contra hlt; push Not at hlt
    have hB_gt1 : 1 < B := by
      by_contra hB1; push Not at hB1
      set r : ℝ := Real.sqrt B
      have hr0 : 0 ≤ r := Real.sqrt_nonneg B
      have hr_sq : r ^ 2 = B := Real.sq_sqrt hB_nonneg
      have hr1 : r ≤ 1 := by nlinarith only [hr_sq, hB1, hr0]
      have hsq_le : ⟪a, b⟫_ℝ ^ 2 ≤ r ^ 2 := by linarith only [hab_sq, hr_sq]
      have hab_lo : -r ≤ ⟪a, b⟫_ℝ := by nlinarith only [hsq_le, hr0]
      have hab_hi : ⟪a, b⟫_ℝ ≤ r := by nlinarith only [hsq_le, hr0]
      have hXm_lo : 1 - r ≤ Xm := by linarith only [hX_mid, hab_lo]
      have hXm_hi : Xm ≤ 1 + r := by linarith only [hX_mid, hab_hi]
      have h1 : (Xm - (1 - r)) * (Xm - (1 + r)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hXm_lo]) (by linarith only [hXm_hi])
      have h2 : r ^ 2 * (r ^ 2 - 1 - Xm) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (by linarith only [hr_sq, hB1, hXm_lo, hr1])
      have hid : (Xm + B - 1) ^ 2 - 3 * Xm * B =
          (Xm - (1 - r)) * (Xm - (1 + r)) + r ^ 2 * (r ^ 2 - 1 - Xm) := by
        rw [← hr_sq]; ring
      linarith only [hid, h1, h2, hlt]
    have hab_neg : ⟪a, b⟫_ℝ < 0 := by
      by_contra hab0; push Not at hab0
      have hXm_lo : 1 ≤ Xm := by linarith only [hX_mid, hab0]
      have hXm_hi : Xm ≤ 1 + B := by
        have h1 : ⟪a, b⟫_ℝ ≤ B := by nlinarith only [hab_sq, hB_gt1]
        linarith only [hX_mid, h1]
      have h1 : (Xm - 1) * (Xm - (1 + B)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith only [hXm_lo]) (by linarith only [hXm_hi])
      have h2 : B * (B - 3) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hB_nonneg (by linarith only [hb3])
      have hid : (Xm + B - 1) ^ 2 - 3 * Xm * B =
          (Xm - 1) * (Xm - (1 + B)) + B * (B - 3) := by ring
      linarith only [hid, h1, h2, hlt]
    let t : ℝ := -⟪a, b⟫_ℝ
    have ht_pos : 0 < t := by linarith only [hab_neg]
    have ht_ub : t ≤ (3 - B) / 2 := by linarith only [hab_lb]
    have ht_sq : t ^ 2 ≤ ((3 - B) / 2) ^ 2 := by nlinarith only [ht_pos, ht_ub]
    have hBt : B * t ≤ B * ((3 - B) / 2) := mul_le_mul_of_nonneg_left ht_ub hB_nonneg
    have hid : (Xm + B - 1) ^ 2 - 3 * Xm * B = t ^ 2 + B * t + B ^ 2 - 3 * B := by
      rw [hX_mid]; dsimp [t]; ring
    have hquad_le : ((3 - B) / 2) ^ 2 + B * ((3 - B) / 2) + B ^ 2 - 3 * B =
        3 * (B - 3) * (B - 1) / 4 := by ring
    have hprod_nonpos : 3 * (B - 3) * (B - 1) / 4 ≤ 0 := by nlinarith only [hb3, hB_gt1]
    linarith only [hlt, hid, ht_sq, hBt, hquad_le, hprod_nonpos]
  exact ⟨p_mid, hmid_dist.1, hmid_dist.2, (h_quad p_mid hmid_dist.1 hmid_dist.2).mp hmid_ok⟩

private def cyclicShiftCurve {n : ℕ} (γ : IntegralCurve n) (s : Fin n) : IntegralCurve n where
  vertex j := γ.vertex ⟨(s.1 + j.1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩
  unit_edge j := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
    have hidx : (⟨(s.1 + (nextIdx j).1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
        nextIdx ⟨(s.1 + j.1) % n, Nat.mod_lt _ hn⟩ := by
      ext; simp only [nextIdx_val]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show s.1 + (j.1 + 1) = (s.1 + j.1) + 1 by omega,
        Nat.add_mod ((s.1 + j.1) % n) 1 n, Nat.mod_mod, ← Nat.add_mod]
    rw [hidx]; exact γ.unit_edge _

private theorem cyclicShiftCurve_isPlanar {n : ℕ} (γ : IntegralCurve n) (hγ : γ.IsPlanar)
    (s : Fin n) : (cyclicShiftCurve γ s).IsPlanar := by
  rcases hγ with ⟨H, hdim, hmem⟩
  exact ⟨H, hdim, fun j ↦ hmem _⟩

private theorem fin_val_eq_rec' {a b : ℕ} (h : a = b) (j : Fin a) :
    (h ▸ j : Fin b).1 = j.1 := by subst h; rfl

private theorem getElem_cast_nat {α : Type*} (L : List α) {n : ℕ} (hlen : L.length = n)
    (j : Fin n) : L[hlen.symm ▸ j] = L[j.1]'(hlen ▸ j.2) := by
  have : (hlen.symm ▸ j).1 = j.1 := fin_val_eq_rec' hlen.symm j
  simp only [Fin.getElem_fin, this]

private theorem getElem_cast_congr {α : Type*} (L : List α) {n : ℕ} (hlen : L.length = n)
    {a b : Fin n} (hab : a = b) : L[hlen.symm ▸ a] = L[hlen.symm ▸ b] := by
  subst hab; rfl

private theorem getElem_ofFn_cast_idx {α : Type*} {n : ℕ} (f : Fin n → α)
    {L : List α} (hL : L = List.ofFn f) (hlen : L.length = n) (j : Fin n) :
    L[hlen.symm ▸ j] = f j := by
  rw [getElem_cast_nat L hlen j]
  subst hL
  simp

private theorem getElem_ofFn_len {α : Type*} {n : ℕ} (f : Fin n → α)
    {L : List α} (hL : L = List.ofFn f) (hlen : L.length = n) (j : Fin L.length) :
    L[j] = f ⟨j.1, by have := j.isLt; omega⟩ := by
  have hj : j.1 < (List.ofFn f).length := hL ▸ j.isLt
  have heq : L[j] = (List.ofFn f)[j.1]'hj := by subst hL; rfl
  rw [heq, List.getElem_ofFn]

private theorem nextIdx_cast' {a b : ℕ} (h : a = b) (k : Fin a) :
    nextIdx (h ▸ k) = h ▸ nextIdx k := by
  subst h; rfl

private theorem cyclicShiftCurve_cobordant_iff {n k : ℕ} (γ : IntegralCurve n) (s : Fin n)
    (ρ : Fin k → UnitRhombus) :
    IsOrientablyCobordantToRhombi (cyclicShiftCurve γ s) k ρ →
      IsOrientablyCobordantToRhombi γ k ρ := by
  rintro ⟨S, v, hunit, hbdry⟩
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt
  have hs := s.isLt
  obtain ⟨hlen0, rev0, hv0⟩ := hbdry 0
  have hlen0' : (S.bdry 0).length = n := hlen0
  have hv0' : ∀ j : Fin n, v (S.src ((S.bdry 0)[hlen0'.symm ▸ j])) =
      (if rev0 = true then (cyclicShiftCurve γ s).reverse else cyclicShiftCurve γ s).vertex j :=
    fun j ↦ hv0 j
  let shift : ℕ := if rev0 then s.1 else n - s.1
  let invShift : ℕ := if rev0 then n - s.1 else s.1
  have hsum1 : shift + invShift = n := by dsimp [shift, invShift]; split_ifs <;> omega
  have hsum2 : invShift + shift = n := by omega
  let rot : Fin n ≃ Fin n :=
    { toFun := fun j ↦ ⟨(j.1 + shift) % n, Nat.mod_lt _ hn⟩
      invFun := fun j ↦ ⟨(j.1 + invShift) % n, Nat.mod_lt _ hn⟩
      left_inv := fun j ↦ by
        have hj := j.isLt; ext; dsimp
        rw [Nat.mod_add_mod, add_assoc, hsum1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      right_inv := fun j ↦ by
        have hj := j.isLt; ext; dsimp
        rw [Nat.mod_add_mod, add_assoc, hsum2, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  let L0' : List (Fin S.numEdges) := List.ofFn (fun j : Fin n ↦ (S.bdry 0)[hlen0'.symm ▸ rot j])
  let S' : OrientedGraphSurface (k + 1) :=
    { S with
      bdry := Fin.cases L0' (fun i ↦ S.bdry i.succ)
      bdry_nonempty := Fin.cases (by
        intro h; have := congrArg List.length h; simp [L0'] at this; omega)
        (fun i ↦ S.bdry_nonempty i.succ)
      bdry_closed := Fin.cases (fun j ↦ by
        simp only [Fin.cases_zero] at j ⊢
        have hlenL0 : L0'.length = n := by simp [L0']
        have hj : j.1 < n := hlenL0 ▸ j.isLt
        have hj_next : (nextIdx j).1 < n := hlenL0 ▸ (nextIdx j).isLt
        have hnext_eq : (⟨(nextIdx j).1, hj_next⟩ : Fin n) = nextIdx ⟨j.1, hj⟩ := by
          ext; simp [nextIdx_val, hlenL0]
        have hrot_next : rot (nextIdx ⟨j.1, hj⟩) = nextIdx (rot ⟨j.1, hj⟩) := by
          ext; dsimp only [rot]; simp only [nextIdx_val]
          calc ((j.1 + 1) % n + shift) % n
              = ((j.1 + 1) + shift) % n := Nat.mod_add_mod _ _ _
            _ = ((j.1 + shift) + 1) % n := by rw [Nat.add_right_comm]
            _ = ((j.1 + shift) % n + 1) % n := (Nat.mod_add_mod _ _ _).symm
        have hget1 : L0'[j] = (S.bdry 0)[hlen0'.symm ▸ rot ⟨j.1, hj⟩] :=
          getElem_ofFn_len _ rfl hlenL0 j
        have hget2 : L0'[nextIdx j] = (S.bdry 0)[hlen0'.symm ▸ nextIdx (rot ⟨j.1, hj⟩)] :=
          (getElem_ofFn_len _ rfl hlenL0 (nextIdx j)).trans
            (getElem_cast_congr (S.bdry 0) hlen0' ((congrArg rot hnext_eq).trans hrot_next))
        rw [hget1, hget2, S.bdry_closed 0 (hlen0'.symm ▸ rot ⟨j.1, hj⟩)]
        congr 2; exact nextIdx_cast' hlen0'.symm (rot ⟨j.1, hj⟩))
        (fun i j ↦ S.bdry_closed i.succ j)
      oriented_edge_count := fun e ↦ by
        have htot := S.oriented_edge_count e
        rw [Fin.sum_univ_succ] at htot ⊢
        simp only [Fin.cases_zero, Fin.cases_succ]
        have hcount_rev : ∀ xs : List (Fin S.numEdges),
            (xs.map S.rev).count e = xs.count (S.rev e) := by
          intro xs; induction xs with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.map_cons, List.count_cons, ih, beq_iff_eq]
            have hiff : S.rev x = e ↔ x = S.rev e :=
              ⟨fun h ↦ by rw [← h, S.rev_rev], fun h ↦ by rw [h, S.rev_rev]⟩
            simp only [hiff]
        rw [hcount_rev L0']
        rw [hcount_rev (S.bdry 0)] at htot
        have hL0_cnt : L0'.count (S.rev e) = (S.bdry 0).count (S.rev e) := by
          simp only [L0', List.count_ofFn]
          have hcnt : (Finset.univ.filter fun m : Fin n ↦
              (S.bdry 0)[hlen0'.symm ▸ rot m] = S.rev e).card =
              (Finset.univ.filter fun m : Fin (S.bdry 0).length ↦
                (S.bdry 0)[m] = S.rev e).card := by
            refine Finset.card_bij (fun m _ ↦ hlen0'.symm ▸ rot m)
              (fun _ hm ↦ by simpa using hm)
              (fun m₁ _ m₂ _ h ↦ rot.injective (by
                have hv := congrArg Fin.val h
                have hv1 : (hlen0'.symm ▸ rot m₁).1 = (rot m₁).1 := by cases hlen0'; rfl
                have hv2 : (hlen0'.symm ▸ rot m₂).1 = (rot m₂).1 := by cases hlen0'; rfl
                rw [hv1, hv2] at hv; exact Fin.ext hv))
              (fun m hm ↦ ?_)
            obtain ⟨m₀, hm₀⟩ := rot.surjective (hlen0' ▸ m)
            refine ⟨m₀, ?_, ?_⟩
            · have heq : hlen0'.symm ▸ rot m₀ = m := by rw [hm₀]; cases hlen0'; rfl
              simpa [heq] using hm
            · rw [hm₀]; cases hlen0'; rfl
          rw [hcnt, ← List.count_ofFn]
          congr 1; simp only [Fin.getElem_fin, List.ofFn_getElem]
        rw [hL0_cnt]
        exact htot }
  refine ⟨S', v, hunit, Fin.cases ?_ (fun i ↦ hbdry i.succ)⟩
  dsimp only
  have hlen' : (S'.bdry 0).length = n := by simp [S', L0']
  refine ⟨hlen', rev0, fun j ↦ ?_⟩
  have hj : j.1 < n := j.isLt
  have hvj := hv0' (rot j)
  have hbdry0 : S'.bdry 0 = L0' := by simp [S']
  have hget : (S'.bdry 0)[hlen'.symm ▸ j] = (S.bdry 0)[hlen0'.symm ▸ rot j] :=
    getElem_ofFn_cast_idx _ hbdry0 hlen' j
  change v (S.src ((S'.bdry 0)[hlen'.symm ▸ j])) =
    (if rev0 = true then γ.reverse else γ).vertex j
  rw [hget, hvj]
  cases rev0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine congrArg γ.vertex (Fin.ext ?_)
    change (s.1 + (j.1 + (n - s.1)) % n) % n = j.1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show s.1 + (j.1 + (n - s.1)) = j.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · simp only [↓reduceIte, IntegralCurve.reverse_vertex]
    change (cyclicShiftCurve γ s).vertex (revIdx (rot j)) = γ.vertex (revIdx j)
    refine congrArg γ.vertex (Fin.ext ?_)
    change (s.1 + (n - (j.1 + s.1) % n) % n) % n = (n - j.1) % n
    rw [Nat.add_mod_mod]
    rcases eq_or_ne j.1 0 with hj0 | hjpos
    · rw [hj0, zero_add, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt hs,
        Nat.add_sub_cancel' hs.le, Nat.mod_self]
    · rw [Nat.mod_eq_of_lt (by omega : n - j.1 < n)]
      by_cases hjs : j.1 + s.1 < n
      · rw [Nat.mod_eq_of_lt hjs, show s.1 + (n - (j.1 + s.1)) = n - j.1 by omega,
          Nat.mod_eq_of_lt (by omega : n - j.1 < n)]
      · have hmod : (j.1 + s.1) % n = j.1 + s.1 - n := by
          nth_rw 1 [show j.1 + s.1 = (j.1 + s.1 - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, show s.1 + (n - (j.1 + s.1 - n)) = (n - j.1) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : n - j.1 < n)]

/-- Every planar pentagon (`IntegralCurve 5`) is orientably cobordant to at most `3` unit rhombi. -/
theorem pentagon_isOrientablyCobordantToRhombi (γ : IntegralCurve 5) (hγ : γ.IsPlanar) :
    ∃ (k : ℕ) (ρ : Fin k → UnitRhombus), k ≤ 3 ∧ IsOrientablyCobordantToRhombi γ k ρ := by
  obtain ⟨s₀, hs₀⟩ := exists_diagonal_norm_sq_le_three γ
  let s : Fin 5 := nextIdx (nextIdx s₀)
  let γs := cyclicShiftCurve γ s
  have hγs_plan : γs.IsPlanar := cyclicShiftCurve_isPlanar γ hγ s
  have hdiag3 : ‖γs.vertex 3 - γs.vertex 0‖ ^ 2 ≤ 3 := by
    have h3 : (⟨(s.1 + 3) % 5, by omega⟩ : Fin 5) = s₀ := by
      dsimp [s]; fin_cases s₀ <;> ext <;> decide
    have h0 : (⟨(s.1 + 0) % 5, by omega⟩ : Fin 5) = nextIdx (nextIdx s₀) := by
      dsimp [s]; fin_cases s₀ <;> ext <;> decide
    change ‖γ.vertex ⟨(s.1 + 3) % 5, by omega⟩ - γ.vertex ⟨(s.1 + 0) % 5, by omega⟩‖ ^ 2 ≤ 3
    rw [h3, h0, norm_sub_rev]; exact hs₀
  obtain ⟨p₀, normal, hnorm_ne, horth⟩ := (IntegralCurve.isPlanar_iff_exists_normal γs).mp hγs_plan
  have he0 : dist (γs.vertex 0) (γs.vertex 1) = 1 := by
    have h := γs.unit_edge 0; rw [show nextIdx (0 : Fin 5) = 1 by decide] at h; exact h
  have he1 : dist (γs.vertex 1) (γs.vertex 2) = 1 := by
    have h := γs.unit_edge 1; rw [show nextIdx (1 : Fin 5) = 2 by decide] at h; exact h
  have he2 : dist (γs.vertex 2) (γs.vertex 3) = 1 := by
    have h := γs.unit_edge 2; rw [show nextIdx (2 : Fin 5) = 3 by decide] at h; exact h
  obtain ⟨v₂', h12', h23', hcirc⟩ := exists_circle_flip_circumradius_le_one
    (γs.vertex 0) (γs.vertex 1) (γs.vertex 2) (γs.vertex 3) he0 he1 he2
    ⟨p₀, normal, hnorm_ne, horth 0, horth 1, horth 2, horth 3⟩ hdiag3
  have hprev2 : dist (γs.vertex (prevIdx 2)) v₂' = 1 := by
    rw [show prevIdx (2 : Fin 5) = 1 by decide]; exact h12'
  have hnext2 : dist v₂' (γs.vertex (nextIdx 2)) = 1 := by
    rw [show nextIdx (2 : Fin 5) = 3 by decide]; exact h23'
  let γs' := IntegralCurve.setVertex γs 2 v₂' hprev2 hnext2
  have hequiv1 : IsOrientablyRhombusEquiv 1 γs γs' :=
    rhombusFlip_isOrientablyRhombusEquiv (by omega) γs 2 v₂' hprev2 hnext2
  have he2' : dist (γs'.vertex 2) (γs'.vertex 3) = 1 := by
    have h := γs'.unit_edge 2; rw [show nextIdx (2 : Fin 5) = 3 by decide] at h; exact h
  obtain ⟨z, hz0, hz2, hz3⟩ := exists_unit_dist_point_of_circumradius_le_one
    (γs'.vertex 0) (γs'.vertex 2) (γs'.vertex 3) he2' hcirc
  obtain ⟨ρ₂, hcob₂⟩ := pentagon_two_rhombi_of_exists_center γs' z hz0 hz2 hz3
  obtain ⟨ρ₃, hcob₃⟩ :=
    IsOrientablyRhombusEquiv.trans_cobordantToRhombi (by omega : 1 ≤ 5) hequiv1 hcob₂
  exact ⟨1 + 2, ρ₃, by omega, cyclicShiftCurve_cobordant_iff γ s ρ₃ hcob₃⟩

end PentagonCobordism

end Papers.arxiv_2408_02517

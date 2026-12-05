module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "The Dyn–Farkhi conjecture and
   the convex hull of a sumset in two dimensions", arXiv:2407.07033,
   https://arxiv.org/abs/2407.07033, DOI: https://doi.org/10.1090/proc/17313. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07033.OneDimensional
public import Papers.arxiv_2407_07033.PlanarSumsetHull
public import Papers.arxiv_2407_07033.TrianglesParallelograms

/-!
# Resolution of the Planar Dyn–Farkhi Conjecture (Theorem 1.4)

This module proves the main theorem (`\label{dyn_farkhi_2_dimension}`, `main.tex:90–96`, proof at
`main.tex:435–449`) of Mark Meyer's paper *"The Dyn–Farkhi conjecture and the convex hull of a
sumset in two dimensions"* (`arXiv:2407.07033`), showing that for compact subsets
$A, B \subseteq \mathbb{R}^2$,
$$d^2(A + B) \le d^2(A) + d^2(B),$$
and that this bound is optimal: for any $d_A, d_B \ge 0$ there exist compact sets
$A, B \subseteq \mathbb{R}^2$ with $d(A) = d_A$, $d(B) = d_B$, and
$d^2(A + B) = d_A^2 + d_B^2$.

## Main declarations

- `Papers.arxiv_2407_07033.hullHausdorffDist_add_sq_le_two_dim`: subadditivity of $d^2$ on
  compact sets in $\mathbb{R}^2$.
- `Papers.arxiv_2407_07033.exists_compact_hullHausdorffDist_eq_two_dim`: optimality of the
  planar bound for arbitrary $d_A, d_B \ge 0$.
- `Papers.arxiv_2407_07033.dyn_farkhi_2_dimension`: combined Theorem 1.4 statement.
- `Papers.arxiv_2407_07033.intended_domain_planar_sumset_witness`: concrete full-dimensional
  intended-domain witness in $\mathbb{R}^2$ jointly inhabiting the hypotheses of
  `sumset_convexhull_two_dimension` and `dyn_farkhi_2_dimension`.

## Source correspondence

- Section 1 (`main.tex:90–96`) & Section 3 (`main.tex:435–449`):
  `hullHausdorffDist_add_sq_le_two_dim`, `exists_compact_hullHausdorffDist_eq_two_dim`,
  `dyn_farkhi_2_dimension`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_07033

open Metric Set
open scoped Pointwise RealInnerProductSpace

/-! ### Translation Helpers for Affine Dimension and Sumset Decomposition -/

private lemma affineDim_add_singleton {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Set E)
    (c : E) : Convex.affineDim (A + {c}) = Convex.affineDim A := by
  rw [Convex.affineDim_eq_finrank_span_sub, Convex.affineDim_eq_finrank_span_sub]
  refine congrArg (fun S : Set E ↦ Module.finrank ℝ (Submodule.span ℝ S)) ?_
  ext x
  simp only [Set.add_singleton, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨v, hv, w, hw, by abel⟩
  · rintro ⟨v, hv, w, hw, rfl⟩
    exact ⟨v + c, ⟨v, hv, rfl⟩, w + c, ⟨w, hw, rfl⟩, by abel⟩

private lemma affineDim_le_two_euclidean_fin_two (A : Set (EuclideanSpace ℝ (Fin 2))) :
    Convex.affineDim A ≤ 2 := by
  rw [Convex.affineDim_def]
  exact (Submodule.finrank_le (vectorSpan ℝ A)).trans (by simp)

private lemma segment_add_segment_eq_convexHull_parallelogramVertices {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a₁ a₂ b₁ b₂ : E) :
    segment ℝ a₁ a₂ + segment ℝ b₁ b₂ =
      convexHull ℝ (parallelogramVertices (a₁ + b₁) (a₂ - a₁) (b₂ - b₁)) := by
  rw [convexHull_parallelogramVertices_eq]
  ext x
  simp only [Set.mem_add, segment_eq_image_lineMap, mem_image, AffineMap.lineMap_apply_module',
    mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s, hs, t, ht, by abel⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨s • (a₂ - a₁) + a₁, ⟨s, hs, rfl⟩, t • (b₂ - b₁) + b₁, ⟨t, ht, rfl⟩, by abel⟩

private lemma parallelogramVertices_subset_add {E : Type*} [AddCommGroup E] {A B : Set E}
    {a₁ a₂ b₁ b₂ : E} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) :
    parallelogramVertices (a₁ + b₁) (a₂ - a₁) (b₂ - b₁) ⊆ A + B := by
  intro z hz
  rw [mem_parallelogramVertices] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact Set.add_mem_add ha₁ hb₁
  · have heq : a₁ + b₁ + (a₂ - a₁) = a₂ + b₁ := by abel
    rw [heq]
    exact Set.add_mem_add ha₂ hb₁
  · have heq : a₁ + b₁ + (b₂ - b₁) = a₁ + b₂ := by abel
    rw [heq]
    exact Set.add_mem_add ha₁ hb₂
  · have heq : a₁ + b₁ + (a₂ - a₁) + (b₂ - b₁) = a₂ + b₂ := by abel
    rw [heq]
    exact Set.add_mem_add ha₂ hb₂

/-! ### Main Theorem: Subadditivity and Optimality of $d^2$ in $\mathbb{R}^2$ -/

/-- Full-dimensional centered case: if $A, B \subseteq \mathbb{R}^2$ are compact sets with
$0 \in B$ and $\dim(A) = 2$, then $d^2(A + B) \le d^2(A) + d^2(B)$. -/
private lemma hullHausdorffDist_add_sq_le_of_zero_mem_affineDim_two
    {A B : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsCompact A) (hB : IsCompact B)
    (hB0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B) (hAdim : Convex.affineDim A = 2) :
    hullHausdorffDist (A + B) ^ 2 ≤ hullHausdorffDist A ^ 2 + hullHausdorffDist B ^ 2 := by
  set R := Real.sqrt (hullHausdorffDist A ^ 2 + hullHausdorffDist B ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = hullHausdorffDist A ^ 2 + hullHausdorffDist B ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hd_le : hullHausdorffDist (A + B) ≤ R := by
    refine hullHausdorffDist_le_of_nonneg (hA.isBounded.add hB.isBounded) hR_nn fun x hx ↦ ?_
    by_cases hx1 : x ∈ A + convexHull ℝ B
    · have hcomm : x ∈ convexHull ℝ B + A := by rwa [add_comm]
      have hinf := infDist_add_le_hullHausdorffDist hB.isBounded hcomm
      rw [add_comm B A] at hinf
      refine hinf.trans ?_
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (hullHausdorffDist A)])
    · by_cases hx2 : x ∈ convexHull ℝ A + B
      · refine (infDist_add_le_hullHausdorffDist hA.isBounded hx2).trans ?_
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (hullHausdorffDist B)])
      · obtain ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hda, hdb, hx_seg⟩ :=
          sumset_convexhull_two_dimension hA hB hB0 hAdim ⟨⟨hx, hx1⟩, hx2⟩
        rw [segment_add_segment_eq_convexHull_parallelogramVertices] at hx_seg
        set P := parallelogramVertices (a₁ + b₁) (a₂ - a₁) (b₂ - b₁)
        have hP_sub : P ⊆ A + B := parallelogramVertices_subset_add ha₁ ha₂ hb₁ hb₂
        have hinf1 : Metric.infDist x (A + B) ≤ Metric.infDist x P :=
          Metric.infDist_le_infDist_of_subset hP_sub (parallelogramVertices_nonempty _ _ _)
        have hinf2 : Metric.infDist x P ≤ hullHausdorffDist P :=
          infDist_le_hullHausdorffDist (isBounded_parallelogramVertices _ _ _) hx_seg
        have hP_le : hullHausdorffDist P ≤
            Real.sqrt (‖a₂ - a₁‖ ^ 2 + ‖b₂ - b₁‖ ^ 2) / 2 :=
          hullHausdorffDist_parallelogram_le (a₁ + b₁) (a₂ - a₁) (b₂ - b₁)
        have hna : ‖a₂ - a₁‖ ≤ 2 * hullHausdorffDist A := by
          rwa [← dist_eq_norm, dist_comm]
        have hnb : ‖b₂ - b₁‖ ≤ 2 * hullHausdorffDist B := by
          rwa [← dist_eq_norm, dist_comm]
        have hsq_le : (Real.sqrt (‖a₂ - a₁‖ ^ 2 + ‖b₂ - b₁‖ ^ 2) / 2) ^ 2 ≤ R ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity), hR_sq]
          have ha2 : ‖a₂ - a₁‖ ^ 2 ≤ 4 * hullHausdorffDist A ^ 2 := by
            have h := pow_le_pow_left₀ (norm_nonneg _) hna 2
            linarith
          have hb2 : ‖b₂ - b₁‖ ^ 2 ≤ 4 * hullHausdorffDist B ^ 2 := by
            have h := pow_le_pow_left₀ (norm_nonneg _) hnb 2
            linarith
          linarith
        have hbound_R : Real.sqrt (‖a₂ - a₁‖ ^ 2 + ‖b₂ - b₁‖ ^ 2) / 2 ≤ R :=
          (sq_le_sq₀ (by positivity) hR_nn).mp hsq_le
        exact hinf1.trans (hinf2.trans (hP_le.trans hbound_R))
  calc hullHausdorffDist (A + B) ^ 2
      ≤ R ^ 2 := pow_le_pow_left₀ hullHausdorffDist_nonneg hd_le 2
    _ = hullHausdorffDist A ^ 2 + hullHausdorffDist B ^ 2 := hR_sq

/-- Subadditivity of $d^2$ in $\mathbb{R}^2$: for any compact sets $A, B \subseteq \mathbb{R}^2$,
$d^2(A + B) \le d^2(A) + d^2(B)$. -/
theorem hullHausdorffDist_add_sq_le_two_dim {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : IsCompact A) (hB : IsCompact B) :
    hullHausdorffDist (A + B) ^ 2 ≤ hullHausdorffDist A ^ 2 + hullHausdorffDist B ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp [sq_nonneg]
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp [sq_nonneg]
  have hAdim_le : Convex.affineDim A ≤ 2 := affineDim_le_two_euclidean_fin_two A
  rcases eq_or_ne (Convex.affineDim A) 0 with hA0dim | hA_ne0
  · have hAsub : A.Subsingleton := Convex.affineDim_eq_zero_iff_subsingleton.mp hA0dim
    have hA_eq : A = {a₀} := hAsub.eq_singleton_of_mem ha₀
    rw [hA_eq, hullHausdorffDist_singleton_add, hullHausdorffDist_singleton]
    linarith
  rcases eq_or_ne (Convex.affineDim A) 1 with hA1dim | hA_ne1
  · exact one_set_one_dimensional hA hB hA1dim
  have hAdim2 : Convex.affineDim A = 2 := by omega
  let A' : Set (EuclideanSpace ℝ (Fin 2)) := A + {-a₀}
  let B' : Set (EuclideanSpace ℝ (Fin 2)) := B + {-b₀}
  have hA'_comp : IsCompact A' := hA.add isCompact_singleton
  have hB'_comp : IsCompact B' := hB.add isCompact_singleton
  have hB'0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B' :=
    ⟨b₀, hb₀, -b₀, rfl, add_neg_cancel b₀⟩
  have hA'dim : Convex.affineDim A' = 2 := by
    rw [affineDim_add_singleton, hAdim2]
  have hAB_eq : A' + B' = (A + B) + {-(a₀ + b₀)} := by
    ext x
    simp only [A', B', Set.add_singleton, mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, Set.add_mem_add ha hb, by abel⟩
    · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a + -a₀, ⟨a, ha, rfl⟩, b + -b₀, ⟨b, hb, rfl⟩, by abel⟩
  have hdA' : hullHausdorffDist A' = hullHausdorffDist A :=
    hullHausdorffDist_add_singleton A (-a₀)
  have hdB' : hullHausdorffDist B' = hullHausdorffDist B :=
    hullHausdorffDist_add_singleton B (-b₀)
  have hdAB' : hullHausdorffDist (A' + B') = hullHausdorffDist (A + B) := by
    rw [hAB_eq, hullHausdorffDist_add_singleton]
  rw [← hdAB', ← hdA', ← hdB']
  exact hullHausdorffDist_add_sq_le_of_zero_mem_affineDim_two hA'_comp hB'_comp hB'0 hA'dim

/-- Optimality of the planar Dyn–Farkhi bound: for any nonnegative real numbers $d_A, d_B \ge 0$,
there exist compact sets $A, B \subseteq \mathbb{R}^2$ such that $d(A) = d_A$, $d(B) = d_B$, and
$d^2(A + B) = d_A^2 + d_B^2$. -/
theorem exists_compact_hullHausdorffDist_eq_two_dim {dA dB : ℝ} (hdA : 0 ≤ dA) (hdB : 0 ≤ dB) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A ∧ IsCompact B ∧
      hullHausdorffDist A = dA ∧ hullHausdorffDist B = dB ∧
        hullHausdorffDist (A + B) ^ 2 = dA ^ 2 + dB ^ 2 := by
  obtain ⟨hA_eq, hB_eq, hAB_eq⟩ := example_2_1 hdA hdB
  refine ⟨{!₂[0, 0], !₂[2 * dA, 0]}, {!₂[0, 0], !₂[0, 2 * dB]},
    (isCompact_singleton.insert _), (isCompact_singleton.insert _), hA_eq, hB_eq, ?_⟩
  rw [hAB_eq, Real.sq_sqrt (by positivity)]

/-- Resolution of the Dyn–Farkhi conjecture in two dimensions: $d^2$ is subadditive on compact
subsets of $\mathbb{R}^2$, and for every $d_A, d_B \ge 0$ equality is attained by compact sets in
$\mathbb{R}^2$. -/
theorem dyn_farkhi_2_dimension :
    (∀ A B : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A → IsCompact B →
      hullHausdorffDist (A + B) ^ 2 ≤ hullHausdorffDist A ^ 2 + hullHausdorffDist B ^ 2) ∧
    (∀ {dA dB : ℝ}, 0 ≤ dA → 0 ≤ dB →
      ∃ A B : Set (EuclideanSpace ℝ (Fin 2)), IsCompact A ∧ IsCompact B ∧
        hullHausdorffDist A = dA ∧ hullHausdorffDist B = dB ∧
          hullHausdorffDist (A + B) ^ 2 = dA ^ 2 + dB ^ 2) :=
  ⟨fun _ _ hA hB ↦ hullHausdorffDist_add_sq_le_two_dim hA hB,
    fun hdA hdB ↦ exists_compact_hullHausdorffDist_eq_two_dim hdA hdB⟩

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

/-- Non-degenerate full-dimensional witness in $\mathbb{R}^2$ jointly inhabiting the hypotheses of
`sumset_convexhull_two_dimension` and `dyn_farkhi_2_dimension`: two 3-point L-shaped sets
$A = \{(0, 0), (2, 0), (0, 2)\}$ and $B = \{(0, 0), (2, 0), (0, -2)\}$ containing $0$ with
$\dim(A) = \dim(B) = 2$ and point $x = (3 / 2, 1) \in \mathrm{conv}(A + B) \setminus
((A + \mathrm{conv}(B)) \cup (\mathrm{conv}(A) + B))$. -/
theorem intended_domain_planar_sumset_witness :
    ∃ (A B : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)),
      IsCompact A ∧ IsCompact B ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ A ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ B ∧
      Convex.affineDim A = 2 ∧ Convex.affineDim B = 2 ∧
      x ∈ (convexHull ℝ (A + B) \ (A + convexHull ℝ B)) \ (convexHull ℝ A + B) ∧
      0 < hullHausdorffDist A ∧ 0 < hullHausdorffDist B ∧
      hullHausdorffDist (A + B) ^ 2 ≤ hullHausdorffDist A ^ 2 + hullHausdorffDist B ^ 2 := by
  let p0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
  let e2 : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
  let ne2 : EuclideanSpace ℝ (Fin 2) := !₂[0, -2]
  let x : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, 1]
  let A : Set (EuclideanSpace ℝ (Fin 2)) := {p0, e1, e2}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := {p0, e1, ne2}
  have hp0 : p0 = 0 := by ext i; fin_cases i <;> simp [p0]
  have hA_comp : IsCompact A := ((isCompact_singleton.insert _).insert _)
  have hB_comp : IsCompact B := ((isCompact_singleton.insert _).insert _)
  have hA0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ A := by rw [← hp0]; simp [A]
  have hB0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ B := by rw [← hp0]; simp [B]
  have hAdim : Convex.affineDim A = 2 := by
    refine le_antisymm (affineDim_le_two_euclidean_fin_two A) ?_
    rw [Convex.affineDim_def]
    have he1_mem : e1 ∈ vectorSpan ℝ A := by
      have := vsub_mem_vectorSpan ℝ (by simp [A] : e1 ∈ A) (by simp [A] : p0 ∈ A)
      simpa [hp0] using this
    have he2_mem : e2 ∈ vectorSpan ℝ A := by
      have := vsub_mem_vectorSpan ℝ (by simp [A] : e2 ∈ A) (by simp [A] : p0 ∈ A)
      simpa [hp0] using this
    have htop : vectorSpan ℝ A = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = (v 0 / 2) • e1 + (v 1 / 2) • e2 := by
        ext i; fin_cases i <;> simp [e1, e2]
      rw [hv]
      exact (vectorSpan ℝ A).add_mem ((vectorSpan ℝ A).smul_mem _ he1_mem)
        ((vectorSpan ℝ A).smul_mem _ he2_mem)
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hBdim : Convex.affineDim B = 2 := by
    refine le_antisymm (affineDim_le_two_euclidean_fin_two B) ?_
    rw [Convex.affineDim_def]
    have he1_mem : e1 ∈ vectorSpan ℝ B := by
      have := vsub_mem_vectorSpan ℝ (by simp [B] : e1 ∈ B) (by simp [B] : p0 ∈ B)
      simpa [hp0] using this
    have hne2_mem : ne2 ∈ vectorSpan ℝ B := by
      have := vsub_mem_vectorSpan ℝ (by simp [B] : ne2 ∈ B) (by simp [B] : p0 ∈ B)
      simpa [hp0] using this
    have htop : vectorSpan ℝ B = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = (v 0 / 2) • e1 + (-v 1 / 2) • ne2 := by
        ext i; fin_cases i <;> simp [e1, ne2]
      rw [hv]
      exact (vectorSpan ℝ B).add_mem ((vectorSpan ℝ B).smul_mem _ he1_mem)
        ((vectorSpan ℝ B).smul_mem _ hne2_mem)
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hx_conv : x ∈ convexHull ℝ (A + B) := by
    have h1 : p0 + e1 ∈ A + B := Set.add_mem_add (by simp [A]) (by simp [B])
    have h2 : e2 + e1 ∈ A + B := Set.add_mem_add (by simp [A]) (by simp [B])
    have h3 : p0 + p0 ∈ A + B := Set.add_mem_add (by simp [A]) (by simp [B])
    have hm : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ (A + B) := by
      have hm_eq : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = midpoint ℝ (p0 + p0) (p0 + e1) := by
        ext i; fin_cases i <;> simp [p0, e1, midpoint_eq_smul_add]
      rw [hm_eq]
      exact (convex_convexHull ℝ (A + B)).midpoint_mem
        (subset_convexHull ℝ (A + B) h3) (subset_convexHull ℝ (A + B) h1)
    have hx_mid : x = midpoint ℝ (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) (e2 + e1) := by
      ext i
      fin_cases i
      · simp [x, e1, e2, midpoint_eq_smul_add]
        norm_num
      · simp [x, e1, e2, midpoint_eq_smul_add]
    rw [hx_mid]
    exact (convex_convexHull ℝ (A + B)).midpoint_mem hm (subset_convexHull ℝ (A + B) h2)
  have hconvA_sub : convexHull ℝ A ⊆
      {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v.ofLp 0 ∧ 0 ≤ v.ofLp 1 ∧ v.ofLp 0 + v.ofLp 1 ≤ 2} := by
    refine convexHull_min ?_ ?_
    · rintro v (rfl | rfl | rfl) <;> simp [p0, e1, e2]
    · intro u hu v hv a b ha hb hab
      simp only [mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hu hv ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hconvB_sub : convexHull ℝ B ⊆
      {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v.ofLp 0 ∧ v.ofLp 1 ≤ 0 ∧ v.ofLp 0 - v.ofLp 1 ≤ 2} := by
    refine convexHull_min ?_ ?_
    · rintro v (rfl | rfl | rfl) <;> simp [p0, e1, ne2]
    · intro u hu v hv a b ha hb hab
      simp only [mem_ofPred_eq, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at hu hv ⊢
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hx_not_AB : x ∉ A + convexHull ℝ B := by
    rintro ⟨a, ha, b, hb, hEq⟩
    have hb' := hconvB_sub hb
    simp only [mem_ofPred_eq] at hb'
    have h0 := congrFun (congrArg WithLp.ofLp hEq) 0
    have h1 := congrFun (congrArg WithLp.ofLp hEq) 1
    simp only [WithLp.ofLp_add, Pi.add_apply, x] at h0 h1
    rcases ha with rfl | rfl | rfl <;> simp [p0, e1, e2] at h0 h1 <;> linarith
  have hx_not_convAB : x ∉ convexHull ℝ A + B := by
    rintro ⟨a, ha, b, hb, hEq⟩
    have ha' := hconvA_sub ha
    simp only [mem_ofPred_eq] at ha'
    have h0 := congrFun (congrArg WithLp.ofLp hEq) 0
    have h1 := congrFun (congrArg WithLp.ofLp hEq) 1
    simp only [WithLp.ofLp_add, Pi.add_apply, x] at h0 h1
    rcases hb with rfl | rfl | rfl <;> simp [p0, e1, ne2] at h0 h1 <;> linarith
  have hdA_pos : 0 < hullHausdorffDist A := by
    have hm : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ A := by
      have hm_eq : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = midpoint ℝ p0 e1 := by
        ext i; fin_cases i <;> simp [p0, e1, midpoint_eq_smul_add]
      rw [hm_eq]
      exact (convex_convexHull ℝ A).midpoint_mem
        (subset_convexHull ℝ A (by simp [A])) (subset_convexHull ℝ A (by simp [A]))
    have hinf_ge : (1 : ℝ) ≤ Metric.infDist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) A := by
      refine (Metric.le_infDist ⟨p0, by simp [A]⟩).mpr fun v hv ↦ ?_
      have hsq : 1 ≤ dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) v ^ 2 := by
        rcases hv with rfl | rfl | rfl
        · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [p0]
        · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [e1, Real.dist_eq]; norm_num
        · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [e2]
      nlinarith [dist_nonneg (x := (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) (y := v)]
    exact lt_of_lt_of_le zero_lt_one
      (hinf_ge.trans (infDist_le_hullHausdorffDist hA_comp.isBounded hm))
  have hdB_pos : 0 < hullHausdorffDist B := by
    have hm : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ convexHull ℝ B := by
      have hm_eq : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) = midpoint ℝ p0 e1 := by
        ext i; fin_cases i <;> simp [p0, e1, midpoint_eq_smul_add]
      rw [hm_eq]
      exact (convex_convexHull ℝ B).midpoint_mem
        (subset_convexHull ℝ B (by simp [B])) (subset_convexHull ℝ B (by simp [B]))
    have hinf_ge : (1 : ℝ) ≤ Metric.infDist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) B := by
      refine (Metric.le_infDist ⟨p0, by simp [B]⟩).mpr fun v hv ↦ ?_
      have hsq : 1 ≤ dist (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) v ^ 2 := by
        rcases hv with rfl | rfl | rfl
        · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [p0]
        · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [e1, Real.dist_eq]; norm_num
        · rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]; simp [ne2]
      nlinarith [dist_nonneg (x := (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))) (y := v)]
    exact lt_of_lt_of_le zero_lt_one
      (hinf_ge.trans (infDist_le_hullHausdorffDist hB_comp.isBounded hm))
  exact ⟨A, B, x, hA_comp, hB_comp, hA0, hB0, hAdim, hBdim, ⟨⟨hx_conv, hx_not_AB⟩, hx_not_convAB⟩,
    hdA_pos, hdB_pos, hullHausdorffDist_add_sq_le_two_dim hA_comp hB_comp⟩

end Papers.arxiv_2407_07033

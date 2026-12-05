module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.RefinedDiamCore

/-!
# Refinement of the Projective Lipschitz Constants for Width and Diameter

Formalizes Subsections 4.1 and 4.2 (`main.tex`, lines 482–747) of
Mushkarov, Nikolov, and Thomas (*Lipschitzness of the width and diameter functions of convex
bodies in $\mathbb{R}^n$*, `arXiv:2406.12537`):

* Re-exports Subsection 4.1 (`RefinedWidthCore` and `RefinedWidthBounds`: $s_K(u)$, $p_K(u)$,
  $\hat{M}_K$, $\tilde{M}_K$, Lemma 11, Proposition 12, Corollary 13, and Proposition 14).
* **Local and refined diameter Lipschitz bounds (Subsection 4.2)**:
  - Minimal supporting-slab separation $r_K(u)$ (`diamSlabDist`), local diameter Lipschitz function
    $q_K(u) = d_K(u)\sqrt{d_K(u)^2 / r_K(u)^2 - 1}$ (`localDiamLip`), and refined constant
    $\hat{N}_K = \max_{u \in S^{n-1}} q_K(u)$ (`refinedDiamLipConst`).
  - **Lemma 15**: lower semicontinuity of $r_K$ and upper semicontinuity of $q_K$ along decreasing
    sequences of convex bodies and on $S^{n-1}$, and attainment of $\hat{N}_K$.
  - **Proposition 16**: for any convex body $K$ with nonempty interior,
    $\sup_{u \ne \pm v \in S^{n-1}} \Delta d_K(u, v) \le \hat{N}_K$ and $d_K'(u) \le q_K(u)$.

## Main declarations

* `Papers.arxiv_2406_12537.diamSlabDist`, `Papers.arxiv_2406_12537.localDiamLip`,
  `Papers.arxiv_2406_12537.refinedDiamLipConst`.
* `Papers.arxiv_2406_12537.liminf_diamSlabDist_ge_of_antitone_iInter`,
  `Papers.arxiv_2406_12537.limsup_localDiamLip_le_of_antitone_iInter`,
  `Papers.arxiv_2406_12537.lowerSemicontinuousOn_diamSlabDist`,
  `Papers.arxiv_2406_12537.upperSemicontinuousOn_localDiamLip`,
  `Papers.arxiv_2406_12537.exists_mem_sphere_localDiamLip_eq_refinedDiamLipConst`: Lemma 15.
* `Papers.arxiv_2406_12537.deltaDiam_le_refinedDiamLipConst`,
  `Papers.arxiv_2406_12537.abs_dirDiam_sub_le_mul_projSphereDist_refined`,
  `Papers.arxiv_2406_12537.diamUpperDeriv_le_localDiamLip`: Proposition 16.

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 4, lines 482–747):
  - Subsection 4.1 (lines 485–674): re-exported from `RefinedWidthCore` and `RefinedWidthBounds`.
  - Subsection 4.2 definitions (lines 682–698): `diamSlabDist`, `localDiamLip`,
    `refinedDiamLipConst`.
  - Lemma 15 (`\label{qlsc}`, lines 708–734):
    `liminf_diamSlabDist_ge_of_antitone_iInter`, `limsup_localDiamLip_le_of_antitone_iInter`,
    `lowerSemicontinuousOn_diamSlabDist`, `upperSemicontinuousOn_localDiamLip`,
    `exists_mem_sphere_localDiamLip_eq_refinedDiamLipConst`.
  - Proposition 16 (`\label{dbodies}`, lines 736–747):
    `deltaDiam_le_refinedDiamLipConst`, `abs_dirDiam_sub_le_mul_projSphereDist_refined`,
    `diamUpperDeriv_le_localDiamLip`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Subsection 4.2: Refined Diameter Lipschitz Bounds -/

section DiamRefinement

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Minimal separation $r_K(u)$ between parallel supporting hyperplanes at the endpoints of a
diametral chord $[AB]$ of $K$ in direction $u \in S^{n-1}$. -/
noncomputable def diamSlabDist (K : ConvexBody E) (u : E) : ℝ :=
  sInf {w : ℝ | ∃ v ∈ sphere (0 : E) 1, ∃ A B : E,
    A ∈ K ∧ B ∈ K ∧ A ≠ B ∧ ‖B - A‖ = dirDiam K u ∧ B - A = dirDiam K u • u ∧
    inner ℝ B v = K.innerSupportFun v ∧ inner ℝ A (-v) = K.innerSupportFun (-v) ∧
    w = dirWidth K v}

/-- Definitional unfolding of `diamSlabDist`. -/
theorem diamSlabDist_def (K : ConvexBody E) (u : E) :
    diamSlabDist K u =
      sInf {w : ℝ | ∃ v ∈ sphere (0 : E) 1, ∃ A B : E,
        A ∈ K ∧ B ∈ K ∧ A ≠ B ∧ ‖B - A‖ = dirDiam K u ∧ B - A = dirDiam K u • u ∧
        inner ℝ B v = K.innerSupportFun v ∧ inner ℝ A (-v) = K.innerSupportFun (-v) ∧
        w = dirWidth K v} := (rfl)

private lemma diamSlabDist_set_nonempty [CompleteSpace E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    {w : ℝ | ∃ v ∈ sphere (0 : E) 1, ∃ A B : E,
      A ∈ K ∧ B ∈ K ∧ A ≠ B ∧ ‖B - A‖ = dirDiam K u ∧ B - A = dirDiam K u • u ∧
      inner ℝ B v = K.innerSupportFun v ∧ inner ℝ A (-v) = K.innerSupportFun (-v) ∧
      w = dirWidth K v}.Nonempty := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  let d : ℝ := dirDiam K u
  have hd_pos : 0 < d := dirDiam_pos_of_nonempty_interior hK hu
  obtain ⟨A, hA, hB⟩ := exists_chord_eq_dirDiam K hu_ne
  let B : E := A + d • u
  have hBA : B - A = d • u := add_sub_cancel_left A _
  have hAB : A ≠ B := fun h ↦ by
    have h0 : d • u = 0 := by rw [← hBA, h, sub_self]
    rcases smul_eq_zero.mp h0 with hd0 | hu0
    · exact hd_pos.ne' hd0
    · exact hu_ne hu0
  have hnorm : ‖B - A‖ = d := by
    rw [hBA, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hd_pos.le]
  let D : Set E := (K : Set E) - (K : Set E)
  have hD_conv : Convex ℝ D := K.convex.sub K.convex
  have h0_int : (0 : E) ∈ interior D := by
    obtain ⟨z₀, hz₀⟩ := hK
    have hsub : (fun x ↦ x - z₀) '' interior (K : Set E) ⊆ D := by
      rintro _ ⟨x, hx, rfl⟩
      exact Set.sub_mem_sub (interior_subset hx) (interior_subset hz₀)
    have hopen : IsOpen ((fun x ↦ x - z₀) '' interior (K : Set E)) :=
      (Homeomorph.subRight z₀).isOpenMap _ isOpen_interior
    exact interior_maximal hsub hopen ⟨z₀, hz₀, sub_self z₀⟩
  have hnot_int : d • u ∉ interior D := by
    intro hint
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (d • u) hint
    have hmem : (d + ε / 2) • u ∈ Metric.ball (d • u) ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_smul, add_sub_cancel_left, norm_smul, hu_norm,
        mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨y, hy, x, hx, hxy⟩ := interior_subset (hball hmem)
    have hx' : x + (d + ε / 2) • u ∈ (K : Set E) := by
      have : x + (y - x) = y := add_sub_cancel x y
      rwa [← hxy, this]
    have hle := le_dirDiam_of_mem hu_ne (by positivity) hx hx'
    change d + ε / 2 ≤ d at hle
    linarith
  obtain ⟨f, hf_lt⟩ := geometric_hahn_banach_point_open hD_conv.interior isOpen_interior hnot_int
  let w : E := -((InnerProductSpace.toDual ℝ E).symm f)
  have hf_eq : ∀ z : E, f z = -inner ℝ z w := fun z ↦ by
    have h1 : inner ℝ z ((InnerProductSpace.toDual ℝ E).symm f) = f z := by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [← h1, show (InnerProductSpace.toDual ℝ E).symm f = -w by simp [w], inner_neg_right]
  have h0_lt : 0 < inner ℝ (d • u) w := by
    have h1 := hf_lt 0 h0_int
    rw [map_zero, hf_eq] at h1
    linarith
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    rw [hw0, inner_zero_right] at h0_lt
    exact lt_irrefl 0 h0_lt
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let v : E := ‖w‖⁻¹ • w
  have hv_sph : v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_norm_pos.le),
      inv_mul_cancel₀ hw_norm_pos.ne']
  have hpos_uv : 0 < inner ℝ u v := by
    rw [real_inner_smul_left] at h0_lt
    have h1 : 0 < inner ℝ u w := pos_of_mul_pos_right h0_lt hd_pos.le
    dsimp only [v]
    rw [real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hw_norm_pos) h1
  have hle_D : ∀ z ∈ D, inner ℝ z v ≤ d * inner ℝ u v := by
    have hcl : D ⊆ closure (interior D) := by
      rw [hD_conv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0_int⟩]
      exact subset_closure
    intro z hz
    have hz_le : f (d • u) ≤ f z :=
      (isClosed_le continuous_const f.continuous).closure_subset_iff.mpr
        (fun x hx ↦ (hf_lt x hx).le) (hcl hz)
    rw [hf_eq, hf_eq] at hz_le
    have hzw : inner ℝ z w ≤ inner ℝ (d • u) w := by linarith
    have hdu : inner ℝ (d • u) v = d * inner ℝ u v := real_inner_smul_left u v d
    rw [← hdu]
    calc inner ℝ z v = ‖w‖⁻¹ * inner ℝ z w := by
          dsimp only [v]; exact real_inner_smul_right z w ‖w‖⁻¹
      _ ≤ ‖w‖⁻¹ * inner ℝ (d • u) w :=
          mul_le_mul_of_nonneg_left hzw (inv_nonneg.mpr (norm_nonneg w))
      _ = inner ℝ (d • u) v := by
          dsimp only [v]; exact (real_inner_smul_right (d • u) w ‖w‖⁻¹).symm
  have hsum : inner ℝ B v + inner ℝ A (-v) = d * inner ℝ u v := by
    rw [inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left, hBA, real_inner_smul_left]
  have hleB : inner ℝ B v ≤ K.innerSupportFun v := K.inner_le_innerSupportFun v hB
  have hleA : inner ℝ A (-v) ≤ K.innerSupportFun (-v) := K.inner_le_innerSupportFun (-v) hA
  have hsup_le : K.innerSupportFun v + K.innerSupportFun (-v) ≤ d * inner ℝ u v := by
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := K.exists_mem_inner_eq_innerSupportFun v
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (-v)
    rw [← hy₀_eq, ← hx₀_eq, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    exact hle_D (y₀ - x₀) (Set.sub_mem_sub hy₀ hx₀)
  have hvB : inner ℝ B v = K.innerSupportFun v := by linarith
  have hvA : inner ℝ A (-v) = K.innerSupportFun (-v) := by linarith
  exact ⟨dirWidth K v, v, hv_sph, A, B, hA, hB, hAB, hnorm, hBA, hvB, hvA, rfl⟩

private lemma diamSlabDist_set_bddBelow (K : ConvexBody E) (u : E) :
    BddBelow {w : ℝ | ∃ v ∈ sphere (0 : E) 1, ∃ A B : E,
      A ∈ K ∧ B ∈ K ∧ A ≠ B ∧ ‖B - A‖ = dirDiam K u ∧ B - A = dirDiam K u • u ∧
      inner ℝ B v = K.innerSupportFun v ∧ inner ℝ A (-v) = K.innerSupportFun (-v) ∧
      w = dirWidth K v} := by
  refine ⟨thickness K, ?_⟩
  rintro w ⟨v, hv_sph, _, _, _, _, _, _, _, _, _, hw⟩
  rw [hw]
  exact thickness_le_dirWidth K hv_sph

/-- Minimal supporting-slab separation is nonnegative. -/
theorem diamSlabDist_nonneg (K : ConvexBody E) (u : E) :
    0 ≤ diamSlabDist K u := by
  by_cases hne : {w : ℝ | ∃ v ∈ sphere (0 : E) 1, ∃ A B : E,
      A ∈ K ∧ B ∈ K ∧ A ≠ B ∧ ‖B - A‖ = dirDiam K u ∧ B - A = dirDiam K u • u ∧
      inner ℝ B v = K.innerSupportFun v ∧ inner ℝ A (-v) = K.innerSupportFun (-v) ∧
      w = dirWidth K v}.Nonempty
  · exact le_csInf hne fun w ⟨v, _, _, _, _, _, _, _, _, _, _, hw⟩ ↦ hw ▸ dirWidth_nonneg K v
  · rw [diamSlabDist_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- For a convex body $K$ with nonempty interior and $u \in S^{n-1}$, $\omega_K \le r_K(u)$. -/
theorem thickness_le_diamSlabDist [CompleteSpace E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    thickness K ≤ diamSlabDist K u :=
  le_csInf (diamSlabDist_set_nonempty hK hu) fun _ ⟨_, hv_sph, _, _, _, _, _, _, _, _, _, hw⟩ ↦
    hw ▸ thickness_le_dirWidth K hv_sph

/-- For a convex body $K$ with nonempty interior and $u \in S^{n-1}$, $r_K(u) \le d_K(u)$. -/
theorem diamSlabDist_le_dirDiam [CompleteSpace E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    diamSlabDist K u ≤ dirDiam K u := by
  obtain ⟨_, v, hv_sph, A, B, hA, hB, hAB, hnorm, hBA, hvB, hvA, _⟩ :=
    diamSlabDist_set_nonempty hK hu
  refine (csInf_le (diamSlabDist_set_bddBelow K u)
    ⟨v, hv_sph, A, B, hA, hB, hAB, hnorm, hBA, hvB, hvA, rfl⟩).trans ?_
  have hw_eq : dirWidth K v = inner ℝ (B - A) v := by
    rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hvB, ← hvA, inner_neg_right]
    ring
  rw [hw_eq, ← hnorm]
  calc inner ℝ (B - A) v ≤ ‖B - A‖ * ‖v‖ := real_inner_le_norm _ _
    _ = ‖B - A‖ := by rw [mem_sphere_zero_iff_norm.mp hv_sph, mul_one]

/-- Minimal supporting-slab separation is even: $r_K(-u) = r_K(u)$. -/
@[simp, grind =]
theorem diamSlabDist_neg (K : ConvexBody E) (u : E) :
    diamSlabDist K (-u) = diamSlabDist K u := by
  rw [diamSlabDist_def, diamSlabDist_def]
  congr 1; ext w
  simp only [Set.mem_ofPred_eq, dirDiam_neg]
  constructor
  · rintro ⟨v, hv, A, B, hA, hB, hAB, hnorm, hBA, hvB, hvA, hw⟩
    refine ⟨-v, by simpa [mem_sphere_zero_iff_norm] using hv, B, A, hB, hA, hAB.symm,
      by rwa [norm_sub_rev], ?_, by simpa using hvA, by simpa using hvB, by simpa using hw⟩
    calc A - B = -(B - A) := (neg_sub B A).symm
      _ = -(dirDiam K u • (-u)) := by rw [hBA]
      _ = dirDiam K u • u := by rw [smul_neg, neg_neg]
  · rintro ⟨v, hv, A, B, hA, hB, hAB, hnorm, hBA, hvB, hvA, hw⟩
    refine ⟨-v, by simpa [mem_sphere_zero_iff_norm] using hv, B, A, hB, hA, hAB.symm,
      by rwa [norm_sub_rev], ?_, by simpa using hvA, by simpa using hvB, by simpa using hw⟩
    calc A - B = -(B - A) := (neg_sub B A).symm
      _ = -(dirDiam K u • u) := by rw [hBA]
      _ = dirDiam K u • (-u) := by rw [smul_neg]

/-- In finite dimension, the infimum $r_K(u)$ is attained by a diametral chord $[AB]$ in direction
$u$ and parallel supporting hyperplanes orthogonal to some $v \in S^{n-1}$. -/
theorem exists_witness_dirWidth_eq_diamSlabDist [FiniteDimensional ℝ E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    ∃ v ∈ sphere (0 : E) 1, ∃ A B : E,
      A ∈ K ∧ B ∈ K ∧ A ≠ B ∧ ‖B - A‖ = dirDiam K u ∧ B - A = dirDiam K u • u ∧
      inner ℝ B v = K.innerSupportFun v ∧ inner ℝ A (-v) = K.innerSupportFun (-v) ∧
      dirWidth K v = diamSlabDist K u := by
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hd_pos : 0 < dirDiam K u := dirDiam_pos_of_nonempty_interior hK hu
  let C : Set (E × E × E) :=
    (sphere (0 : E) 1 ×ˢ ((K : Set E) ×ˢ (K : Set E))) ∩
      {t : E × E × E |
        t.2.2 - t.2.1 = dirDiam K u • u ∧
        (∀ x ∈ (K : Set E), inner ℝ x t.1 ≤ inner ℝ t.2.2 t.1) ∧
        (∀ x ∈ (K : Set E), inner ℝ x (-t.1) ≤ inner ℝ t.2.1 (-t.1))}
  have hC_closed : IsClosed {t : E × E × E |
      t.2.2 - t.2.1 = dirDiam K u • u ∧
      (∀ x ∈ (K : Set E), inner ℝ x t.1 ≤ inner ℝ t.2.2 t.1) ∧
      (∀ x ∈ (K : Set E), inner ℝ x (-t.1) ≤ inner ℝ t.2.1 (-t.1))} := by
    have h1 : IsClosed {t : E × E × E | t.2.2 - t.2.1 = dirDiam K u • u} :=
      isClosed_eq (continuous_snd.snd.sub continuous_snd.fst) continuous_const
    have h2 : IsClosed {t : E × E × E | ∀ x ∈ (K : Set E), inner ℝ x t.1 ≤ inner ℝ t.2.2 t.1} := by
      have heq : {t : E × E × E | ∀ x ∈ (K : Set E), inner ℝ x t.1 ≤ inner ℝ t.2.2 t.1} =
          ⋂ (x : E) (_ : x ∈ (K : Set E)), {t : E × E × E | inner ℝ x t.1 ≤ inner ℝ t.2.2 t.1} := by
        ext t; simp
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_const.inner continuous_fst)
          (continuous_snd.snd.inner continuous_fst)
    have h3 : IsClosed {t : E × E × E |
        ∀ x ∈ (K : Set E), inner ℝ x (-t.1) ≤ inner ℝ t.2.1 (-t.1)} := by
      have heq : {t : E × E × E | ∀ x ∈ (K : Set E), inner ℝ x (-t.1) ≤ inner ℝ t.2.1 (-t.1)} =
          ⋂ (x : E) (_ : x ∈ (K : Set E)),
            {t : E × E × E | inner ℝ x (-t.1) ≤ inner ℝ t.2.1 (-t.1)} := by
        ext t; simp
      rw [heq]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_const.inner continuous_fst.neg)
          (continuous_snd.fst.inner continuous_fst.neg)
    exact h1.inter (h2.inter h3)
  have hC_cpt : IsCompact C :=
    ((isCompact_sphere (0 : E) 1).prod (K.isCompact.prod K.isCompact)).inter_right hC_closed
  have hC_ne : C.Nonempty := by
    obtain ⟨_, v, hv, A, B, hA, hB, _, _, hBA, hvB, hvA, _⟩ := diamSlabDist_set_nonempty hK hu
    refine ⟨(v, A, B), ⟨hv, hA, hB⟩, hBA, ?_, ?_⟩
    · intro x hx; exact (K.inner_le_innerSupportFun v hx).trans_eq hvB.symm
    · intro x hx; exact (K.inner_le_innerSupportFun (-v) hx).trans_eq hvA.symm
  have hcont : ContinuousOn (fun t : E × E × E ↦ dirWidth K t.1) C :=
    ((continuous_dirWidth K).comp continuous_fst).continuousOn
  obtain ⟨⟨v, A, B⟩, ⟨⟨hv, hA, hB⟩, hBA, hvB_all, hvA_all⟩, hmin⟩ :=
    hC_cpt.exists_isMinOn hC_ne hcont
  have hvB : inner ℝ B v = K.innerSupportFun v :=
    le_antisymm (K.inner_le_innerSupportFun v hB) (K.innerSupportFun_le_iff.mpr hvB_all)
  have hvA : inner ℝ A (-v) = K.innerSupportFun (-v) :=
    le_antisymm (K.inner_le_innerSupportFun (-v) hA) (K.innerSupportFun_le_iff.mpr hvA_all)
  have hAB : A ≠ B := fun h ↦ by
    have h0 : dirDiam K u • u = 0 := by rw [← hBA, h, sub_self]
    rcases smul_eq_zero.mp h0 with hd0 | hu0
    · exact hd_pos.ne' hd0
    · exact hu_ne hu0
  have hnorm : ‖B - A‖ = dirDiam K u := by
    rw [hBA, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hd_pos.le]
  refine ⟨v, hv, A, B, hA, hB, hAB, hnorm, hBA, hvB, hvA, le_antisymm ?_ ?_⟩
  · refine le_csInf (diamSlabDist_set_nonempty hK hu) ?_
    rintro w' ⟨v', hv', A', B', hA', hB', _, _, hBA', hvB', hvA', hw'⟩
    rw [hw']
    have hmem : (v', A', B') ∈ C := by
      refine ⟨⟨hv', hA', hB'⟩, hBA', ?_, ?_⟩
      · intro x hx; exact (K.inner_le_innerSupportFun v' hx).trans_eq hvB'.symm
      · intro x hx; exact (K.inner_le_innerSupportFun (-v') hx).trans_eq hvA'.symm
    exact hmin hmem
  · exact csInf_le (diamSlabDist_set_bddBelow K u)
      ⟨v, hv, A, B, hA, hB, hAB, hnorm, hBA, hvB, hvA, rfl⟩

/-- Local diameter Lipschitz function
$q_K(u) = d_K(u)\sqrt{\frac{d_K(u)^2}{r_K(u)^2} - 1}$. -/
noncomputable def localDiamLip (K : ConvexBody E) (u : E) : ℝ :=
  dirDiam K u * Real.sqrt (dirDiam K u ^ 2 / diamSlabDist K u ^ 2 - 1)

/-- Definitional unfolding of `localDiamLip`. -/
theorem localDiamLip_def (K : ConvexBody E) (u : E) :
    localDiamLip K u = dirDiam K u * Real.sqrt (dirDiam K u ^ 2 / diamSlabDist K u ^ 2 - 1) :=
  (rfl)

/-- Local diameter Lipschitz function is nonnegative. -/
theorem localDiamLip_nonneg (K : ConvexBody E) (u : E) :
    0 ≤ localDiamLip K u :=
  mul_nonneg (dirDiam_nonneg K u) (Real.sqrt_nonneg _)

/-- Local diameter Lipschitz function is even: $q_K(-u) = q_K(u)$. -/
@[simp, grind =]
theorem localDiamLip_neg (K : ConvexBody E) (u : E) :
    localDiamLip K (-u) = localDiamLip K u := by
  simp [localDiamLip_def]

/-- Algebraic rewrite $q_K(u) = \frac{d_K(u)}{r_K(u)}\sqrt{d_K(u)^2 - r_K(u)^2}$ whenever
$r_K(u) > 0$. -/
theorem localDiamLip_eq_div_mul_sqrt {K : ConvexBody E} {u : E} (hr : 0 < diamSlabDist K u) :
    localDiamLip K u =
      (dirDiam K u / diamSlabDist K u) * Real.sqrt (dirDiam K u ^ 2 - diamSlabDist K u ^ 2) := by
  rw [localDiamLip_def]
  have hr2 : diamSlabDist K u ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  have h1 : dirDiam K u ^ 2 / diamSlabDist K u ^ 2 - 1 =
      (dirDiam K u ^ 2 - diamSlabDist K u ^ 2) / diamSlabDist K u ^ 2 := by
    field_simp [hr2]
  rw [h1]
  by_cases hle : diamSlabDist K u ≤ dirDiam K u
  · rw [Real.sqrt_div (by nlinarith), Real.sqrt_sq hr.le]
    ring
  · push Not at hle
    have hneg1 : (dirDiam K u ^ 2 - diamSlabDist K u ^ 2) / diamSlabDist K u ^ 2 ≤ 0 := by
      rw [div_le_iff₀ (sq_pos_of_pos hr), zero_mul]
      nlinarith [dirDiam_nonneg K u]
    have hneg2 : dirDiam K u ^ 2 - diamSlabDist K u ^ 2 ≤ 0 := by nlinarith [dirDiam_nonneg K u]
    rw [Real.sqrt_eq_zero_of_nonpos hneg1, Real.sqrt_eq_zero_of_nonpos hneg2]
    ring

/-- For a convex body $K$ with nonempty interior and $u \in S^{n-1}$, $q_K(u) \le N_K$. -/
theorem localDiamLip_le_diamLipConst [CompleteSpace E] [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {u : E} (hu : u ∈ sphere (0 : E) 1) :
    localDiamLip K u ≤ diamLipConst K := by
  have hω_pos : 0 < thickness K := thickness_pos hK
  have hr_ge : thickness K ≤ diamSlabDist K u := thickness_le_diamSlabDist hK hu
  have hr_pos : 0 < diamSlabDist K u := hω_pos.trans_le hr_ge
  have hd_le : dirDiam K u ≤ maxDiam K := by
    rw [maxDiam_def]; exact dirDiam_le_diam K hu
  have hd_nn : 0 ≤ dirDiam K u := dirDiam_nonneg K u
  rw [localDiamLip_eq_div_mul_sqrt hr_pos, diamLipConst_def]
  have hdiv : dirDiam K u / diamSlabDist K u ≤ maxDiam K / thickness K := by
    rw [div_le_div_iff₀ hr_pos hω_pos]
    nlinarith
  have hsqrt : Real.sqrt (dirDiam K u ^ 2 - diamSlabDist K u ^ 2) ≤
      Real.sqrt (maxDiam K ^ 2 - thickness K ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    nlinarith
  exact mul_le_mul hdiv hsqrt (Real.sqrt_nonneg _) (div_nonneg (maxDiam_nonneg K) hω_pos.le)

/-- Refined diameter Lipschitz constant $\hat{N}_K = \sup_{u \in S^{n-1}} q_K(u)$. -/
noncomputable def refinedDiamLipConst (K : ConvexBody E) : ℝ :=
  sSup (localDiamLip K '' sphere (0 : E) 1)

/-- Definitional unfolding of `refinedDiamLipConst`. -/
theorem refinedDiamLipConst_def (K : ConvexBody E) :
    refinedDiamLipConst K = sSup (localDiamLip K '' sphere (0 : E) 1) := (rfl)

/-- Refined diameter Lipschitz constant is nonnegative. -/
theorem refinedDiamLipConst_nonneg [CompleteSpace E] [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    0 ≤ refinedDiamLipConst K := by
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu⟩ := hs_ne
  have hbdd : BddAbove (localDiamLip K '' sphere (0 : E) 1) :=
    ⟨diamLipConst K, by rintro y ⟨v, hv, hy⟩; rw [← hy]; exact localDiamLip_le_diamLipConst hK hv⟩
  exact (localDiamLip_nonneg K u).trans (le_csSup hbdd ⟨u, hu, rfl⟩)

/-- Refined diameter Lipschitz constant never exceeds the global diameter Lipschitz constant
$N_K$: $\hat{N}_K \le N_K$. -/
theorem refinedDiamLipConst_le_diamLipConst [CompleteSpace E] [Nontrivial E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    refinedDiamLipConst K ≤ diamLipConst K := by
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  exact csSup_le (hs_ne.image _)
    fun y ⟨v, hv, hy⟩ ↦ hy ▸ localDiamLip_le_diamLipConst hK hv

/-! ### Lemma 15 (`qlsc`): Semicontinuity of $r_K$ and $q_K$ -/

private lemma tendsto_dirDiam_of_antitone_iInter_seq {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E))
    {u_seq : ℕ → E} {u : E} (hu_sph : ∀ j, u_seq j ∈ sphere (0 : E) 1)
    (hu_lim : Tendsto u_seq atTop (nhds u)) :
    Tendsto (fun j ↦ dirDiam (K_seq j) (u_seq j)) atTop (nhds (dirDiam K u)) := by
  have hu_sph_lim : u ∈ sphere (0 : E) 1 :=
    isClosed_sphere.mem_of_tendsto hu_lim (Eventually.of_forall hu_sph)
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph_lim
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hK_anti : Antitone (fun j ↦ (K_seq j : Set E)) := antitone_nat_of_succ_le hanti
  have hK_sub : ∀ j, (K : Set E) ⊆ K_seq j := fun j ↦ by
    cases j with
    | zero => exact (hsub 0).trans (hanti 0)
    | succ k => exact hsub k
  have hd_mono : ∀ {L₁ L₂ : ConvexBody E} (hsubL : (L₁ : Set E) ⊆ L₂) (w : E),
      dirDiam L₁ w ≤ dirDiam L₂ w := by
    intro L₁ L₂ hsubL w
    by_cases hw : w = 0
    · subst hw
      have heq1 : {t : ℝ | 0 ≤ t ∧ ∃ x ∈ (L₁ : Set E), x + t • (0 : E) ∈ (L₁ : Set E)} =
          Set.Ici 0 := by
        ext t
        simp only [Set.mem_ofPred_eq, smul_zero, add_zero, Set.mem_Ici, and_iff_left_iff_imp]
        exact fun _ ↦ let ⟨x, hx⟩ := L₁.nonempty; ⟨x, hx, hx⟩
      have heq2 : {t : ℝ | 0 ≤ t ∧ ∃ x ∈ (L₂ : Set E), x + t • (0 : E) ∈ (L₂ : Set E)} =
          Set.Ici 0 := by
        ext t
        simp only [Set.mem_ofPred_eq, smul_zero, add_zero, Set.mem_Ici, and_iff_left_iff_imp]
        exact fun _ ↦ let ⟨x, hx⟩ := L₂.nonempty; ⟨x, hx, hx⟩
      rw [dirDiam_def, dirDiam_def, heq1, heq2]
    · rw [dirDiam_def]
      refine csSup_le ⟨0, le_rfl, L₁.nonempty.some, L₁.nonempty.some_mem,
        by simpa using L₁.nonempty.some_mem⟩ ?_
      rintro t ⟨ht, x, hx, hxt⟩
      exact le_dirDiam_of_mem hw ht (hsubL hx) (hsubL hxt)
  have hlim_K : Tendsto (fun j ↦ dirDiam K (u_seq j)) atTop (nhds (dirDiam K u)) := by
    have hwithin : Tendsto u_seq atTop (nhdsWithin u (sphere (0 : E) 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u_seq hu_lim
        (Eventually.of_forall hu_sph)
    exact ((continuousOn_sphere_dirDiam hK u hu_sph_lim).tendsto).comp hwithin
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlim_K (ε / 2) (half_pos hε)
  have hupper : ∃ N₂ : ℕ, ∀ j ≥ N₂, dirDiam (K_seq j) (u_seq j) < dirDiam K u + ε := by
    by_contra hno
    push Not at hno
    choose φ_of hφ_ge hφ_gt using hno
    let φ : ℕ → ℕ := Nat.rec (φ_of 0) fun _ prev ↦ φ_of (prev + 1)
    have hφ_gt_all : ∀ n, dirDiam K u + ε ≤ dirDiam (K_seq (φ n)) (u_seq (φ n)) := fun n ↦ by
      cases n with
      | zero => exact hφ_gt 0
      | succ k => exact hφ_gt (φ k + 1)
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hφ_ge (φ k + 1))
    have hex : ∀ k : ℕ, ∃ x ∈ (K_seq (φ k) : Set E),
        x + dirDiam (K_seq (φ k)) (u_seq (φ k)) • u_seq (φ k) ∈ (K_seq (φ k) : Set E) := by
      intro k
      have hne : u_seq (φ k) ≠ 0 := fun h ↦ by
        have := hu_sph (φ k); simp [h] at this
      exact exists_chord_eq_dirDiam (K_seq (φ k)) hne
    choose x hx_mem hxt_mem using hex
    have hx_in0 : ∀ k, x k ∈ (K_seq 0 : Set E) := fun k ↦ hK_anti (Nat.zero_le _) (hx_mem k)
    have hd_bdd : ∀ k, dirDiam (K_seq (φ k)) (u_seq (φ k)) ≤ maxDiam (K_seq 0) := fun k ↦ by
      refine (dirDiam_le_diam (K_seq (φ k)) (hu_sph (φ k))).trans ?_
      rw [maxDiam_def]
      exact Metric.diam_mono (hK_anti (Nat.zero_le _)) (K_seq 0).isBounded
    obtain ⟨x_star, _, ψ₁, hψ₁_mono, hx_lim⟩ := (K_seq 0).isCompact.tendsto_subseq hx_in0
    obtain ⟨L_star, hL_mem, ψ₂, hψ₂_mono, hL_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun m ↦
        ⟨dirDiam_nonneg _ _, hd_bdd (ψ₁ m)⟩)
    let σ : ℕ → ℕ := fun r ↦ φ (ψ₁ (ψ₂ r))
    have hσ_mono : StrictMono σ := hφ_mono.comp (hψ₁_mono.comp hψ₂_mono)
    have hx_tend : Tendsto (fun r ↦ x (ψ₁ (ψ₂ r))) atTop (nhds x_star) :=
      hx_lim.comp hψ₂_mono.tendsto_atTop
    have hu_tend : Tendsto (fun r ↦ u_seq (σ r)) atTop (nhds u) :=
      hu_lim.comp hσ_mono.tendsto_atTop
    have hxt_tend : Tendsto (fun r ↦
        x (ψ₁ (ψ₂ r)) + dirDiam (K_seq (σ r)) (u_seq (σ r)) • u_seq (σ r)) atTop
        (nhds (x_star + L_star • u)) :=
      hx_tend.add (hL_lim.smul hu_tend)
    have hx_K : x_star ∈ (K : Set E) := by
      rw [← hiInter, mem_iInter]
      intro m
      refine (K_seq m).isClosed.mem_of_tendsto hx_tend ?_
      filter_upwards [eventually_ge_atTop m] with r hr
      exact hK_anti (hr.trans (hσ_mono.id_le r)) (hx_mem _)
    have hxt_K : x_star + L_star • u ∈ (K : Set E) := by
      rw [← hiInter, mem_iInter]
      intro m
      refine (K_seq m).isClosed.mem_of_tendsto hxt_tend ?_
      filter_upwards [eventually_ge_atTop m] with r hr
      exact hK_anti (hr.trans (hσ_mono.id_le r)) (hxt_mem _)
    have hL_le : L_star ≤ dirDiam K u := le_dirDiam_of_mem hu_ne hL_mem.1 hx_K hxt_K
    have hL_ge : dirDiam K u + ε ≤ L_star :=
      ge_of_tendsto hL_lim (Eventually.of_forall fun r ↦ hφ_gt_all _)
    linarith
  obtain ⟨N₂, hN₂⟩ := hupper
  refine ⟨max N₁ N₂, fun j hj ↦ ?_⟩
  have h1 := hN₁ j ((le_max_left N₁ N₂).trans hj)
  have h2 := hN₂ j ((le_max_right N₁ N₂).trans hj)
  have h3 : dirDiam K (u_seq j) ≤ dirDiam (K_seq j) (u_seq j) := hd_mono (hK_sub j) (u_seq j)
  rw [Real.dist_eq] at h1 ⊢
  rw [abs_lt] at h1 ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Lemma 15, Part (1)** (`arXiv:2406.12537`, Section 4.2, Lemma 15): along a decreasing sequence
of convex bodies $K_j \downarrow K$ and $u_j \to u \in S^{n-1}$,
$$\liminf_{j \to \infty} r_{K_j}(u_j) \ge r_K(u).$$ -/
theorem liminf_diamSlabDist_ge_of_antitone_iInter [FiniteDimensional ℝ E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E))
    {u_seq : ℕ → E} {u : E} (hu_sph : ∀ j, u_seq j ∈ sphere (0 : E) 1)
    (hu_lim : Tendsto u_seq atTop (nhds u)) :
    diamSlabDist K u ≤ Filter.liminf (fun j ↦ diamSlabDist (K_seq j) (u_seq j)) atTop := by
  have hu_sph_lim : u ∈ sphere (0 : E) 1 :=
    isClosed_sphere.mem_of_tendsto hu_lim (Eventually.of_forall hu_sph)
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph_lim
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  have hd_pos : 0 < dirDiam K u := dirDiam_pos_of_nonempty_interior hK hu_sph_lim
  have hK_anti : Antitone (fun j ↦ (K_seq j : Set E)) := antitone_nat_of_succ_le hanti
  have hK_sub : ∀ j, (K : Set E) ⊆ K_seq j := fun j ↦ by
    cases j with
    | zero => exact (hsub 0).trans (hanti 0)
    | succ k => exact hsub k
  have hK_int_seq : ∀ j, (interior (K_seq j : Set E)).Nonempty := fun j ↦
    hK.mono (interior_mono (hK_sub j))
  have hr_bdd : ∀ j, diamSlabDist (K_seq j) (u_seq j) ≤ maxDiam (K_seq 0) := fun j ↦ by
    calc diamSlabDist (K_seq j) (u_seq j)
        ≤ dirDiam (K_seq j) (u_seq j) := diamSlabDist_le_dirDiam (hK_int_seq j) (hu_sph j)
      _ ≤ maxDiam (K_seq j) := by rw [maxDiam_def]; exact dirDiam_le_diam (K_seq j) (hu_sph j)
      _ ≤ maxDiam (K_seq 0) := by
          rw [maxDiam_def, maxDiam_def]
          exact Metric.diam_mono (hK_anti (Nat.zero_le j)) (K_seq 0).isBounded
  obtain ⟨φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_liminf_real (fun j ↦ diamSlabDist_nonneg (K_seq j) (u_seq j)) hr_bdd
  have hex : ∀ k : ℕ, ∃ v ∈ sphere (0 : E) 1, ∃ A B : E,
      A ∈ K_seq (φ k) ∧ B ∈ K_seq (φ k) ∧ A ≠ B ∧
      ‖B - A‖ = dirDiam (K_seq (φ k)) (u_seq (φ k)) ∧
      B - A = dirDiam (K_seq (φ k)) (u_seq (φ k)) • u_seq (φ k) ∧
      inner ℝ B v = (K_seq (φ k)).innerSupportFun v ∧
      inner ℝ A (-v) = (K_seq (φ k)).innerSupportFun (-v) ∧
      dirWidth (K_seq (φ k)) v = diamSlabDist (K_seq (φ k)) (u_seq (φ k)) := fun k ↦
    exists_witness_dirWidth_eq_diamSlabDist (hK_int_seq (φ k)) (hu_sph (φ k))
  choose v hv_sph A B hA_mem hB_mem _ _ hBA_eq hvB hvA hw_eq using hex
  have hA_in0 : ∀ k, A k ∈ (K_seq 0 : Set E) := fun k ↦ hK_anti (Nat.zero_le _) (hA_mem k)
  have hB_in0 : ∀ k, B k ∈ (K_seq 0 : Set E) := fun k ↦ hK_anti (Nat.zero_le _) (hB_mem k)
  obtain ⟨v_star, hv_star_sph, ψ₁, hψ₁_mono, hv_lim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq hv_sph
  obtain ⟨A_star, _, ψ₂, hψ₂_mono, hA_lim⟩ :=
    (K_seq 0).isCompact.tendsto_subseq (fun m ↦ hA_in0 (ψ₁ m))
  obtain ⟨B_star, _, ψ₃, hψ₃_mono, hB_lim⟩ :=
    (K_seq 0).isCompact.tendsto_subseq (fun r ↦ hB_in0 (ψ₁ (ψ₂ r)))
  let ψ : ℕ → ℕ := fun r ↦ φ (ψ₁ (ψ₂ (ψ₃ r)))
  have hψ_mono : StrictMono ψ := hφ_mono.comp (hψ₁_mono.comp (hψ₂_mono.comp hψ₃_mono))
  have hv_tend : Tendsto (fun r ↦ v (ψ₁ (ψ₂ (ψ₃ r)))) atTop (nhds v_star) :=
    hv_lim.comp (hψ₂_mono.comp hψ₃_mono).tendsto_atTop
  have hA_tend : Tendsto (fun r ↦ A (ψ₁ (ψ₂ (ψ₃ r)))) atTop (nhds A_star) :=
    hA_lim.comp hψ₃_mono.tendsto_atTop
  have hB_tend : Tendsto (fun r ↦ B (ψ₁ (ψ₂ (ψ₃ r)))) atTop (nhds B_star) := hB_lim
  have hu_tend : Tendsto (fun r ↦ u_seq (ψ r)) atTop (nhds u) :=
    hu_lim.comp hψ_mono.tendsto_atTop
  have hd_tend : Tendsto (fun r ↦ dirDiam (K_seq (ψ r)) (u_seq (ψ r))) atTop
      (nhds (dirDiam K u)) :=
    (tendsto_dirDiam_of_antitone_iInter_seq hK hsub hanti hiInter hu_sph hu_lim).comp
      hψ_mono.tendsto_atTop
  have hA_K : A_star ∈ (K : Set E) := by
    rw [← hiInter, mem_iInter]
    intro m
    refine (K_seq m).isClosed.mem_of_tendsto hA_tend ?_
    filter_upwards [eventually_ge_atTop m] with r hr
    exact hK_anti (hr.trans (hψ_mono.id_le r)) (hA_mem _)
  have hB_K : B_star ∈ (K : Set E) := by
    rw [← hiInter, mem_iInter]
    intro m
    refine (K_seq m).isClosed.mem_of_tendsto hB_tend ?_
    filter_upwards [eventually_ge_atTop m] with r hr
    exact hK_anti (hr.trans (hψ_mono.id_le r)) (hB_mem _)
  have hBA_star : B_star - A_star = dirDiam K u • u :=
    tendsto_nhds_unique (hB_tend.sub hA_tend)
      ((hd_tend.smul hu_tend).congr fun r ↦ (hBA_eq _).symm)
  have hAB_star : A_star ≠ B_star := fun h ↦ by
    have h0 : dirDiam K u • u = 0 := by rw [← hBA_star, h, sub_self]
    rcases smul_eq_zero.mp h0 with hd0 | hu0
    · exact hd_pos.ne' hd0
    · exact hu_ne hu0
  have hnorm_star : ‖B_star - A_star‖ = dirDiam K u := by
    rw [hBA_star, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hd_pos.le]
  have hvB_star : inner ℝ B_star v_star = K.innerSupportFun v_star := by
    refine le_antisymm (K.inner_le_innerSupportFun v_star hB_K) ?_
    rw [K.innerSupportFun_def]
    refine csSup_le (K.nonempty.image _) ?_
    rintro _ ⟨y, hyK, rfl⟩
    have hlhs : Tendsto (fun r ↦ inner ℝ y (v (ψ₁ (ψ₂ (ψ₃ r))))) atTop
        (nhds (inner ℝ y v_star)) :=
      tendsto_const_nhds.inner hv_tend
    have hrhs : Tendsto (fun r ↦ inner ℝ (B (ψ₁ (ψ₂ (ψ₃ r)))) (v (ψ₁ (ψ₂ (ψ₃ r))))) atTop
        (nhds (inner ℝ B_star v_star)) :=
      hB_tend.inner hv_tend
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun r ↦ by
      dsimp only
      rw [hvB _]
      exact (K_seq (ψ r)).inner_le_innerSupportFun _ (hK_sub (ψ r) hyK))
  have hvA_star : inner ℝ A_star (-v_star) = K.innerSupportFun (-v_star) := by
    refine le_antisymm (K.inner_le_innerSupportFun (-v_star) hA_K) ?_
    rw [K.innerSupportFun_def]
    refine csSup_le (K.nonempty.image _) ?_
    rintro _ ⟨y, hyK, rfl⟩
    have hlhs : Tendsto (fun r ↦ inner ℝ y (-v (ψ₁ (ψ₂ (ψ₃ r))))) atTop
        (nhds (inner ℝ y (-v_star))) :=
      tendsto_const_nhds.inner hv_tend.neg
    have hrhs : Tendsto (fun r ↦ inner ℝ (A (ψ₁ (ψ₂ (ψ₃ r)))) (-v (ψ₁ (ψ₂ (ψ₃ r))))) atTop
        (nhds (inner ℝ A_star (-v_star))) :=
      hA_tend.inner hv_tend.neg
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun r ↦ by
      dsimp only
      rw [hvA _]
      exact (K_seq (ψ r)).inner_le_innerSupportFun _ (hK_sub (ψ r) hyK))
  have hw_star_eq : dirWidth K v_star =
      Filter.liminf (fun j ↦ diamSlabDist (K_seq j) (u_seq j)) atTop := by
    have h1 : Tendsto (fun r ↦ dirWidth (K_seq (ψ r)) (v (ψ₁ (ψ₂ (ψ₃ r))))) atTop
        (nhds (dirWidth K v_star)) := by
      have hsub_inner : Tendsto (fun r ↦
          inner ℝ (B (ψ₁ (ψ₂ (ψ₃ r))) - A (ψ₁ (ψ₂ (ψ₃ r)))) (v (ψ₁ (ψ₂ (ψ₃ r))))) atTop
          (nhds (inner ℝ (B_star - A_star) v_star)) :=
        (hB_tend.sub hA_tend).inner hv_tend
      have heq1 : ∀ r, dirWidth (K_seq (ψ r)) (v (ψ₁ (ψ₂ (ψ₃ r)))) =
          inner ℝ (B (ψ₁ (ψ₂ (ψ₃ r))) - A (ψ₁ (ψ₂ (ψ₃ r)))) (v (ψ₁ (ψ₂ (ψ₃ r)))) := by
        intro r
        rw [dirWidth_def, (K_seq (ψ r)).innerWidth_def, inner_sub_left, hvB _, ← hvA _,
          inner_neg_right]
        ring
      have heq2 : dirWidth K v_star = inner ℝ (B_star - A_star) v_star := by
        rw [dirWidth_def, K.innerWidth_def, inner_sub_left, hvB_star, ← hvA_star, inner_neg_right]
        ring
      rw [heq2]
      exact hsub_inner.congr fun r ↦ (heq1 r).symm
    have h2 : Tendsto (fun r ↦ diamSlabDist (K_seq (ψ r)) (u_seq (ψ r))) atTop
        (nhds (Filter.liminf (fun j ↦ diamSlabDist (K_seq j) (u_seq j)) atTop)) :=
      hφ_lim.comp (hψ₁_mono.comp (hψ₂_mono.comp hψ₃_mono)).tendsto_atTop
    exact tendsto_nhds_unique (h1.congr fun r ↦ hw_eq _) h2
  rw [← hw_star_eq]
  exact csInf_le (diamSlabDist_set_bddBelow K u)
    ⟨v_star, hv_star_sph, A_star, B_star, hA_K, hB_K, hAB_star, hnorm_star, hBA_star,
      hvB_star, hvA_star, rfl⟩

/-- **Lemma 15, Part (2)** (`arXiv:2406.12537`, Section 4.2, Lemma 15): along a decreasing sequence
of convex bodies $K_j \downarrow K$ and $u_j \to u \in S^{n-1}$,
$$\limsup_{j \to \infty} q_{K_j}(u_j) \le q_K(u).$$ -/
theorem limsup_localDiamLip_le_of_antitone_iInter [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) {K_seq : ℕ → ConvexBody E}
    (hsub : ∀ j, (K : Set E) ⊆ K_seq (j + 1)) (hanti : ∀ j, (K_seq (j + 1) : Set E) ⊆ K_seq j)
    (hiInter : (⋂ j, (K_seq j : Set E)) = (K : Set E))
    {u_seq : ℕ → E} {u : E} (hu_sph : ∀ j, u_seq j ∈ sphere (0 : E) 1)
    (hu_lim : Tendsto u_seq atTop (nhds u)) :
    Filter.limsup (fun j ↦ localDiamLip (K_seq j) (u_seq j)) atTop ≤ localDiamLip K u := by
  have hu_sph_lim : u ∈ sphere (0 : E) 1 :=
    isClosed_sphere.mem_of_tendsto hu_lim (Eventually.of_forall hu_sph)
  have hK_anti : Antitone (fun j ↦ (K_seq j : Set E)) := antitone_nat_of_succ_le hanti
  have hK_sub : ∀ j, (K : Set E) ⊆ K_seq j := fun j ↦ by
    cases j with
    | zero => exact (hsub 0).trans (hanti 0)
    | succ k => exact hsub k
  have hK_int_seq : ∀ j, (interior (K_seq j : Set E)).Nonempty := fun j ↦
    hK.mono (interior_mono (hK_sub j))
  have hω_pos : 0 < thickness K := thickness_pos hK
  have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hbdd_top : ∀ j, localDiamLip (K_seq j) (u_seq j) ≤
      (maxDiam (K_seq 0) / thickness K) * maxDiam (K_seq 0) := fun j ↦ by
    have hω_j : thickness K ≤ thickness (K_seq j) := by
      rw [thickness_def, thickness_def]
      refine le_csInf (hs_ne.image _) ?_
      rintro y ⟨w, hw, hy⟩
      rw [← hy, ← thickness_def]
      refine (thickness_le_dirWidth K hw).trans ?_
      rw [dirWidth_def, dirWidth_def, (K_seq j).innerWidth_def, K.innerWidth_def]
      exact add_le_add
        (K.innerSupportFun_le_iff.mpr fun x hx ↦ (K_seq j).inner_le_innerSupportFun w (hK_sub j hx))
        (K.innerSupportFun_le_iff.mpr fun x hx ↦
          (K_seq j).inner_le_innerSupportFun (-w) (hK_sub j hx))
    have hd_j : maxDiam (K_seq j) ≤ maxDiam (K_seq 0) := by
      rw [maxDiam_def, maxDiam_def]
      exact Metric.diam_mono (hK_anti (Nat.zero_le j)) (K_seq 0).isBounded
    calc localDiamLip (K_seq j) (u_seq j)
        ≤ diamLipConst (K_seq j) := localDiamLip_le_diamLipConst (hK_int_seq j) (hu_sph j)
      _ ≤ (maxDiam (K_seq j) / thickness (K_seq j)) * maxDiam (K_seq j) := by
          rw [diamLipConst_def]
          refine mul_le_mul_of_nonneg_left ?_
            (div_nonneg (maxDiam_nonneg _) (thickness_nonneg _))
          refine Real.sqrt_le_iff.mpr ⟨maxDiam_nonneg _, ?_⟩
          nlinarith [sq_nonneg (thickness (K_seq j))]
      _ ≤ (maxDiam (K_seq 0) / thickness K) * maxDiam (K_seq 0) := by
          have hdiv : maxDiam (K_seq j) / thickness (K_seq j) ≤
              maxDiam (K_seq 0) / thickness K := by
            rw [div_le_div_iff₀ (hω_pos.trans_le hω_j) hω_pos]
            nlinarith [maxDiam_nonneg (K_seq j)]
          exact mul_le_mul hdiv hd_j (maxDiam_nonneg _)
            (div_nonneg (maxDiam_nonneg _) hω_pos.le)
  obtain ⟨φ, hφ_mono, hφ_lim⟩ :=
    exists_subseq_tendsto_limsup_real (fun j ↦ localDiamLip_nonneg (K_seq j) (u_seq j)) hbdd_top
  have hr_bdd : ∀ k, diamSlabDist (K_seq (φ k)) (u_seq (φ k)) ∈
      Set.Icc (thickness K) (maxDiam (K_seq 0)) := fun k ↦ by
    have hω_j : thickness K ≤ thickness (K_seq (φ k)) := by
      rw [thickness_def, thickness_def]
      refine le_csInf (hs_ne.image _) ?_
      rintro y ⟨w, hw, hy⟩
      rw [← hy, ← thickness_def]
      refine (thickness_le_dirWidth K hw).trans ?_
      rw [dirWidth_def, dirWidth_def, (K_seq (φ k)).innerWidth_def, K.innerWidth_def]
      exact add_le_add
        (K.innerSupportFun_le_iff.mpr fun x hx ↦
          (K_seq (φ k)).inner_le_innerSupportFun w (hK_sub (φ k) hx))
        (K.innerSupportFun_le_iff.mpr fun x hx ↦
          (K_seq (φ k)).inner_le_innerSupportFun (-w) (hK_sub (φ k) hx))
    refine ⟨hω_j.trans (thickness_le_diamSlabDist (hK_int_seq (φ k)) (hu_sph (φ k))), ?_⟩
    calc diamSlabDist (K_seq (φ k)) (u_seq (φ k))
        ≤ dirDiam (K_seq (φ k)) (u_seq (φ k)) :=
            diamSlabDist_le_dirDiam (hK_int_seq (φ k)) (hu_sph (φ k))
      _ ≤ maxDiam (K_seq (φ k)) := by
          rw [maxDiam_def]; exact dirDiam_le_diam (K_seq (φ k)) (hu_sph (φ k))
      _ ≤ maxDiam (K_seq 0) := by
          rw [maxDiam_def, maxDiam_def]
          exact Metric.diam_mono (hK_anti (Nat.zero_le _)) (K_seq 0).isBounded
  obtain ⟨R_star, hR_mem, ψ, hψ_mono, hR_lim⟩ := isCompact_Icc.tendsto_subseq hr_bdd
  let σ : ℕ → ℕ := fun m ↦ φ (ψ m)
  have hσ_mono : StrictMono σ := hφ_mono.comp hψ_mono
  have hR_pos : 0 < R_star := hω_pos.trans_le hR_mem.1
  have hR_ge : diamSlabDist K u ≤ R_star := by
    have hbdd_r : Filter.IsBoundedUnder (· ≥ ·) atTop
        (fun j ↦ diamSlabDist (K_seq j) (u_seq j)) :=
      Filter.isBoundedUnder_of_eventually_ge (a := 0)
        (Eventually.of_forall fun j ↦ diamSlabDist_nonneg (K_seq j) (u_seq j))
    refine (liminf_diamSlabDist_ge_of_antitone_iInter hK hsub hanti hiInter hu_sph hu_lim).trans ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ j in atTop,
        Filter.liminf (fun i ↦ diamSlabDist (K_seq i) (u_seq i)) atTop - ε <
          diamSlabDist (K_seq j) (u_seq j) :=
      Filter.eventually_lt_of_lt_liminf (by linarith) hbdd_r
    have hev_m : ∀ᶠ m in atTop,
        Filter.liminf (fun i ↦ diamSlabDist (K_seq i) (u_seq i)) atTop - ε ≤
          diamSlabDist (K_seq (σ m)) (u_seq (σ m)) :=
      (hσ_mono.tendsto_atTop.eventually hev).mono fun _ h ↦ h.le
    have hle := ge_of_tendsto hR_lim hev_m
    linarith
  have hd_tend : Tendsto (fun m ↦ dirDiam (K_seq (σ m)) (u_seq (σ m))) atTop
      (nhds (dirDiam K u)) :=
    (tendsto_dirDiam_of_antitone_iInter_seq hK hsub hanti hiInter hu_sph hu_lim).comp
      hσ_mono.tendsto_atTop
  have hq_sub : Tendsto (fun m ↦ localDiamLip (K_seq (σ m)) (u_seq (σ m))) atTop
      (nhds ((dirDiam K u / R_star) * Real.sqrt (dirDiam K u ^ 2 - R_star ^ 2))) := by
    have hev_eq : (fun m ↦ localDiamLip (K_seq (σ m)) (u_seq (σ m))) =
        fun m ↦ (dirDiam (K_seq (σ m)) (u_seq (σ m)) / diamSlabDist (K_seq (σ m)) (u_seq (σ m))) *
          Real.sqrt (dirDiam (K_seq (σ m)) (u_seq (σ m)) ^ 2 -
            diamSlabDist (K_seq (σ m)) (u_seq (σ m)) ^ 2) := by
      ext m
      exact localDiamLip_eq_div_mul_sqrt (hω_pos.trans_le (hr_bdd (ψ m)).1)
    rw [hev_eq]
    exact (hd_tend.div hR_lim hR_pos.ne').mul (((hd_tend.pow 2).sub (hR_lim.pow 2)).sqrt)
  have hq_eq : Filter.limsup (fun j ↦ localDiamLip (K_seq j) (u_seq j)) atTop =
      (dirDiam K u / R_star) * Real.sqrt (dirDiam K u ^ 2 - R_star ^ 2) :=
    tendsto_nhds_unique (hφ_lim.comp hψ_mono.tendsto_atTop) hq_sub
  have hr_K_pos : 0 < diamSlabDist K u := hω_pos.trans_le (thickness_le_diamSlabDist hK hu_sph_lim)
  rw [hq_eq, localDiamLip_eq_div_mul_sqrt hr_K_pos]
  have hdiv : dirDiam K u / R_star ≤ dirDiam K u / diamSlabDist K u := by
    rw [div_le_div_iff₀ hR_pos hr_K_pos]
    nlinarith [dirDiam_nonneg K u]
  have hsqrt : Real.sqrt (dirDiam K u ^ 2 - R_star ^ 2) ≤
      Real.sqrt (dirDiam K u ^ 2 - diamSlabDist K u ^ 2) := by
    refine Real.sqrt_le_sqrt ?_
    nlinarith [hr_K_pos.le]
  exact mul_le_mul hdiv hsqrt (Real.sqrt_nonneg _) (div_nonneg (dirDiam_nonneg K u) hr_K_pos.le)

/-- **Lemma 15, Part (3)** (`arXiv:2406.12537`, Section 4.2, Lemma 15): $r_K$ is lower
semicontinuous on $S^{n-1}$. -/
theorem lowerSemicontinuousOn_diamSlabDist [FiniteDimensional ℝ E] {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    LowerSemicontinuousOn (diamSlabDist K) (sphere (0 : E) 1) :=
  lowerSemicontinuousOn_of_seq_liminf (m := 0) (fun x _ ↦ diamSlabDist_nonneg K x)
    fun _ _ _u_seq hu_sph hu_lim ↦
      liminf_diamSlabDist_ge_of_antitone_iInter hK (K_seq := fun _ ↦ K)
        (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl) (iInter_const _) hu_sph hu_lim

/-- **Lemma 15, Part (4)** (`arXiv:2406.12537`, Section 4.2, Lemma 15): $q_K$ is upper
semicontinuous on $S^{n-1}$. -/
theorem upperSemicontinuousOn_localDiamLip [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E}
    (hK : (interior (K : Set E)).Nonempty) :
    UpperSemicontinuousOn (localDiamLip K) (sphere (0 : E) 1) :=
  upperSemicontinuousOn_of_seq_limsup (M := diamLipConst K)
    (fun _ hx ↦ localDiamLip_le_diamLipConst hK hx)
    fun _ _ _u_seq hu_sph hu_lim ↦
      limsup_localDiamLip_le_of_antitone_iInter hK (K_seq := fun _ ↦ K)
        (fun _ ↦ Subset.rfl) (fun _ ↦ Subset.rfl) (iInter_const _) hu_sph hu_lim

/-- **Lemma 15, Part (5)** (`arXiv:2406.12537`, Section 4.2, Lemma 15): in finite dimension,
$\hat{N}_K = \max_{u \in S^{n-1}} q_K(u)$ is attained on $S^{n-1}$. -/
theorem exists_mem_sphere_localDiamLip_eq_refinedDiamLipConst [FiniteDimensional ℝ E]
    [Nontrivial E] {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty) :
    ∃ u ∈ sphere (0 : E) 1, localDiamLip K u = refinedDiamLipConst K :=
  exists_mem_isMaxOn_of_upperSemicontinuousOn (isCompact_sphere (0 : E) 1)
    (NormedSpace.sphere_nonempty.mpr zero_le_one)
    (upperSemicontinuousOn_localDiamLip hK)
    ⟨diamLipConst K, by rintro y ⟨v, hv, hy⟩; rw [← hy]; exact localDiamLip_le_diamLipConst hK hv⟩

/-! ### Proposition 16 (`dbodies`): Refined Diameter Bounds for Convex Bodies -/

private lemma exists_local_dirDiam_lip_of_nonempty_interior [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u₀ : E} (hu₀ : u₀ ∈ sphere (0 : E) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w' ∈ sphere (0 : E) 1, ∀ w'' ∈ sphere (0 : E) 1,
      ‖w' - u₀‖ < δ → ‖w'' - u₀‖ < δ →
        |dirDiam K w' - dirDiam K w''| ≤
          (localDiamLip K u₀ + ε) * Metric.projSphereDist w' w'' := by
  classical
  obtain ⟨K_seq, hP_seq, hsub_seq, hanti_seq, hiInter_seq⟩ :=
    exists_antitone_polytope_iInter_eq hK
  have hK_sub : ∀ j, (K : Set E) ⊆ K_seq j := fun j ↦ by
    cases j with
    | zero => exact (hsub_seq 0).trans (hanti_seq 0)
    | succ k => exact hsub_seq k
  have hK_int_seq : ∀ j, (interior (K_seq j : Set E)).Nonempty := fun j ↦
    hK.mono (interior_mono (hK_sub j))
  have husc := upperSemicontinuousOn_localDiamLip hK u₀ hu₀
    (localDiamLip K u₀ + ε / 2) (by linarith)
  obtain ⟨δ₀, hδ₀, hball₀⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp husc)
  let N : Set E := Metric.closedBall u₀ (δ₀ / 2) ∩ sphere (0 : E) 1
  have hN_cpt : IsCompact N :=
    (ProperSpace.isCompact_closedBall u₀ (δ₀ / 2)).inter_right isClosed_sphere
  have hN_sub : ∀ w ∈ N, localDiamLip K w < localDiamLip K u₀ + ε / 2 := fun w hw ↦
    hball₀ ((Metric.mem_closedBall.mp hw.1).trans_lt (half_lt_self hδ₀)) hw.2
  have hex_J : ∃ J : ℕ, ∀ j ≥ J, ∀ w ∈ N, localDiamLip (K_seq j) w ≤ localDiamLip K u₀ + ε := by
    by_contra hno
    push Not at hno
    choose j_of hj_ge w_of hw_N hw_gt using hno
    let idx : ℕ → ℕ := Nat.rec (j_of 0) fun _ prev ↦ j_of (prev + 1)
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hj_ge (idx k + 1))
    let w_seq : ℕ → E := fun k ↦ w_of (idx k + 1)
    have hw_seq_N : ∀ k, w_seq k ∈ N := fun k ↦ hw_N (idx k + 1)
    obtain ⟨w_star, hw_star_N, ψ, hψ_mono, hw_sub⟩ := hN_cpt.tendsto_subseq hw_seq_N
    let σ : ℕ → ℕ := fun m ↦ idx (ψ m + 1)
    have hσ_mono : StrictMono σ := hidx_mono.comp (fun _ _ h ↦ Nat.add_lt_add_right (hψ_mono h) 1)
    have hK_anti : Antitone (fun j ↦ (K_seq j : Set E)) := antitone_nat_of_succ_le hanti_seq
    have hsub_σ : ∀ m, (K : Set E) ⊆ K_seq (σ (m + 1)) := fun m ↦ by
      have hpos : 1 ≤ σ (m + 1) :=
        Nat.succ_le_of_lt ((Nat.zero_le (σ 0)).trans_lt (hσ_mono (Nat.zero_lt_succ m)))
      rw [← Nat.sub_add_cancel hpos]
      exact hsub_seq (σ (m + 1) - 1)
    have hanti_σ : ∀ m, (K_seq (σ (m + 1)) : Set E) ⊆ K_seq (σ m) := fun m ↦
      hK_anti (hσ_mono (Nat.lt_succ_self m)).le
    have hiInter_σ : (⋂ m, (K_seq (σ m) : Set E)) = (K : Set E) := by
      rw [← hiInter_seq]
      refine Subset.antisymm (fun x hx ↦ mem_iInter.mpr fun j ↦ ?_)
        (fun x hx ↦ mem_iInter.mpr fun m ↦ mem_iInter.mp hx (σ m))
      exact hK_anti (hσ_mono.id_le j) (mem_iInter.mp hx j)
    have hω_pos : 0 < thickness K := thickness_pos hK
    have hs_ne : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    have hbdd_σ : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun m ↦ localDiamLip (K_seq (σ m)) (w_seq (ψ m))) := by
      refine Filter.isBoundedUnder_of_eventually_le
        (a := (maxDiam (K_seq 0) / thickness K) * maxDiam (K_seq 0))
        (Eventually.of_forall fun m ↦ ?_)
      have hω_m : thickness K ≤ thickness (K_seq (σ m)) := by
        rw [thickness_def, thickness_def]
        refine le_csInf (hs_ne.image _) ?_
        rintro y ⟨w, hw, hy⟩
        rw [← hy, ← thickness_def]
        refine (thickness_le_dirWidth K hw).trans ?_
        rw [dirWidth_def, dirWidth_def, (K_seq (σ m)).innerWidth_def, K.innerWidth_def]
        exact add_le_add
          (K.innerSupportFun_le_iff.mpr fun x hx ↦
            (K_seq (σ m)).inner_le_innerSupportFun w (hK_sub (σ m) hx))
          (K.innerSupportFun_le_iff.mpr fun x hx ↦
            (K_seq (σ m)).inner_le_innerSupportFun (-w) (hK_sub (σ m) hx))
      have hd_m : maxDiam (K_seq (σ m)) ≤ maxDiam (K_seq 0) := by
        rw [maxDiam_def, maxDiam_def]
        exact Metric.diam_mono (hK_anti (Nat.zero_le _)) (K_seq 0).isBounded
      calc localDiamLip (K_seq (σ m)) (w_seq (ψ m))
          ≤ diamLipConst (K_seq (σ m)) :=
              localDiamLip_le_diamLipConst (hK_int_seq (σ m)) (hw_seq_N (ψ m)).2
        _ ≤ (maxDiam (K_seq (σ m)) / thickness (K_seq (σ m))) * maxDiam (K_seq (σ m)) := by
              rw [diamLipConst_def]
              refine mul_le_mul_of_nonneg_left ?_
                (div_nonneg (maxDiam_nonneg _) (thickness_nonneg _))
              refine Real.sqrt_le_iff.mpr ⟨maxDiam_nonneg _, ?_⟩
              nlinarith [sq_nonneg (thickness (K_seq (σ m)))]
        _ ≤ (maxDiam (K_seq 0) / thickness K) * maxDiam (K_seq 0) := by
              have hdiv : maxDiam (K_seq (σ m)) / thickness (K_seq (σ m)) ≤
                  maxDiam (K_seq 0) / thickness K := by
                rw [div_le_div_iff₀ (hω_pos.trans_le hω_m) hω_pos]
                nlinarith [maxDiam_nonneg (K_seq (σ m))]
              exact mul_le_mul hdiv hd_m (maxDiam_nonneg _)
                (div_nonneg (maxDiam_nonneg _) hω_pos.le)
    have hge_lim : localDiamLip K u₀ + ε ≤
        Filter.limsup (fun m ↦ localDiamLip (K_seq (σ m)) (w_seq (ψ m))) atTop :=
      Filter.le_limsup_of_frequently_le
        (Eventually.of_forall fun m ↦ (hw_gt (idx (ψ m) + 1)).le).frequently hbdd_σ
    have hle_lim : Filter.limsup (fun m ↦ localDiamLip (K_seq (σ m)) (w_seq (ψ m))) atTop ≤
        localDiamLip K w_star :=
      limsup_localDiamLip_le_of_antitone_iInter hK hsub_σ hanti_σ hiInter_σ
        (fun m ↦ (hw_seq_N (ψ m)).2) hw_sub
    linarith [hN_sub w_star hw_star_N, hge_lim]
  obtain ⟨J, hJ⟩ := hex_J
  let C_pi : ℝ := Real.pi / (2 * Real.sqrt 2) + 1
  have hC_pos : 0 < C_pi := by positivity
  let δ : ℝ := min (δ₀ / (8 * C_pi)) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  refine ⟨δ, hδ, fun w' hw' w'' hw'' dw' dw'' ↦ ?_⟩
  have hw''_norm : ‖w''‖ = 1 := mem_sphere_zero_iff_norm.mp hw''
  let vb : sphere (0 : E) 1 := ⟨w'', hw''⟩
  have hpoly_step : ∀ j ≥ J, |dirDiam (K_seq j) w' - dirDiam (K_seq j) w''| ≤
      (localDiamLip K u₀ + ε) * Metric.projSphereDist w' w'' := by
    intro j hj
    let Vfin : Finset E := (hP_seq j).extremePoints_finite.toFinset
    let PolyIdx := {D : Finset E // (D : Set E) ⊆ (K_seq j : Set E).extremePoints ℝ ∧
      D.card = Module.finrank ℝ E}
    have : Finite PolyIdx := by
      refine Finite.of_injective (fun D : PolyIdx ↦ (⟨D.1, Finset.mem_powerset.mpr fun x hx ↦
        (hP_seq j).extremePoints_finite.mem_toFinset.mpr (D.2.1 (Finset.mem_coe.mpr hx))⟩ :
        {D : Finset E // D ∈ Vfin.powerset})) fun D₁ D₂ h ↦
        Subtype.ext (congrArg (Subtype.val : {D : Finset E // D ∈ Vfin.powerset} → Finset E) h)
    let M : PolyIdx → Submodule ℝ E := fun D ↦ vectorSpan ℝ (D.1 : Set E)
    have hM_proper : ∀ D : PolyIdx, M D ≠ ⊤ := by
      intro D htop
      rcases D.1.eq_empty_or_nonempty with hemp | hDne
      · rw [show M D = vectorSpan ℝ (D.1 : Set E) from rfl, hemp, Finset.coe_empty,
          vectorSpan_empty] at htop
        have hpos := Module.finrank_pos (R := ℝ) (M := E)
        have hdim : Module.finrank ℝ (⊥ : Submodule ℝ E) = Module.finrank ℝ (⊤ : Submodule ℝ E) :=
          congrArg (fun S : Submodule ℝ E ↦ Module.finrank ℝ S) htop
        rw [finrank_bot, finrank_top] at hdim
        omega
      · have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) D.1
          (Nat.sub_add_cancel hDne.card_pos).symm
        have hcard := D.2.2
        rw [Finset.coe_image, Set.image_id, show vectorSpan ℝ (D.1 : Set E) = M D from rfl,
          htop, finrank_top, hcard] at hle
        have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
        set dE := Module.finrank ℝ E
        omega
    let H : Set E := ⋃ D : PolyIdx, (M D : Set E)
    have hreg_pair : ∀ {a b : E} (ha_reg : a ∈ sphere (0 : E) 1 \ H)
        (hb_sph : b ∈ sphere (0 : E) 1) (hab_nn : 0 ≤ inner ℝ a b)
        (hslerp_N : ∀ t ∈ Icc (0 : ℝ) 1,
          (Metric.slerp ⟨a, ha_reg.1⟩ ⟨b, hb_sph⟩ t : E) ∈ N),
        |dirDiam (K_seq j) a - dirDiam (K_seq j) b| ≤
          (localDiamLip K u₀ + ε) * Metric.projSphereDist a b := by
      intro a b ha_reg hb_sph hab_nn hslerp_N
      let ua' : sphere (0 : E) 1 := ⟨a, ha_reg.1⟩
      let vb' : sphere (0 : E) 1 := ⟨b, hb_sph⟩
      let F_exc : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | (Metric.slerp ua' vb' t : E) ∈ H}
      have hF_fin : F_exc.Finite := by
        have heq : F_exc = ⋃ D : PolyIdx,
            {t ∈ Icc (0 : ℝ) 1 | (Metric.slerp ua' vb' t : E) ∈ M D} := by
          ext t; simp [F_exc, H]
        rw [heq]
        refine Set.finite_iUnion fun D ↦ finite_slerp_mem_submodule_rc hab_nn fun haM ↦ ha_reg.2 ?_
        exact mem_iUnion.mpr ⟨D, haM⟩
      have himg : ((fun t : ℝ ↦ (Metric.slerp ua' vb' t : E)) '' Icc 0 1) ⊆ sphere (0 : E) 1 := by
        rintro _ ⟨t, _, rfl⟩; exact (Metric.slerp ua' vb' t).2
      refine Metric.abs_sub_le_mul_projSphereDist_of_slerp_local_bound (u := ua') (v := vb') hab_nn
        ((continuousOn_sphere_dirDiam (hK_int_seq j)).mono himg) hF_fin
        (by linarith [localDiamLip_nonneg K u₀]) ?_
      intro t ht η hη
      have ht_notH : (Metric.slerp ua' vb' t : E) ∉ H := fun htH ↦ ht.2 ⟨ht.1, htH⟩
      have ht_reg : (Metric.slerp ua' vb' t : E) ∈ polytopeDiamRegSet (K_seq j) := by
        refine mem_polytopeDiamRegSet_iff.mpr
          ⟨(Metric.slerp ua' vb' t).2, fun D hDV hDcard hwD ↦ ?_⟩
        exact ht_notH (mem_iUnion.mpr ⟨⟨D, hDV, hDcard⟩, hwD⟩)
      have hneg' : ua' ≠ -vb' := by
        intro h
        have h1 := (Metric.inner_unitSphere_eq_neg_one_iff ua' vb').2 h
        linarith
      let w_t : E := (Metric.slerp ua' vb' t : E)
      obtain ⟨A, B, v₀, z, c, hAK, hBK, hBA, hv₀_sph, hv₀B, hv₀A, hdt_pos, hzu, hg_cont, hg_nn,
        hg_eq, _, heq_near⟩ :=
        exists_dirDiam_local_ortho_decomp_of_mem_polytopeDiamRegSet_rc
          (hP_seq j) (hK_int_seq j) ht_reg
      have hdiff_t : ∀ᶠ p : E × E in nhdsWithin (w_t, w_t) (sphere (0 : E) 1 ×ˢ sphere (0 : E) 1),
          |dirDiam (K_seq j) p.1 - dirDiam (K_seq j) p.2| ≤
            (dirDiam (K_seq j) p.1 / Real.sqrt (dirDiam (K_seq j) w_t)) *
              (dirDiam (K_seq j) p.2 / Real.sqrt (dirDiam (K_seq j) w_t)) *
              |inner ℝ (z + c • w_t) (p.1 - p.2)| :=
        heq_near.mono fun _ hp ↦ hp.le
      obtain ⟨δ_t, hδ_t, hlip_t⟩ := local_projSphereDist_bound_of_ortho_decomp
        hg_cont hg_nn hdiff_t η hη
      obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.continuousAt_iff.mp
        (Metric.continuousAt_coe_slerp hneg' t) δ_t hδ_t
      have hw_t_norm : ‖w_t‖ = 1 := mem_sphere_zero_iff_norm.mp (Metric.slerp ua' vb' t).2
      have hw_t_ne : w_t ≠ 0 := fun h ↦ by simp [h] at hw_t_norm
      have hd_t_pos : 0 < dirDiam (K_seq j) w_t :=
        dirDiam_pos_of_nonempty_interior (hK_int_seq j) (Metric.slerp ua' vb' t).2
      have hAB_ne : A ≠ B := fun h ↦ by
        have h0 : dirDiam (K_seq j) w_t • w_t = 0 := by rw [← hBA, h, sub_self]
        rcases smul_eq_zero.mp h0 with hd0 | hw0
        · exact hd_t_pos.ne' hd0
        · exact hw_t_ne hw0
      have hAB_norm : ‖B - A‖ = dirDiam (K_seq j) w_t := by
        rw [hBA, norm_smul, hw_t_norm, mul_one, Real.norm_of_nonneg hd_t_pos.le]
      let d_tilde : ℝ := inner ℝ (B - A) v₀
      have hd_tilde_eq : d_tilde = dirWidth (K_seq j) v₀ := by
        dsimp [d_tilde]
        rw [dirWidth_def, (K_seq j).innerWidth_def, inner_sub_left, hv₀B, ← hv₀A, inner_neg_right]
        ring
      have hr_le_dt : diamSlabDist (K_seq j) w_t ≤ d_tilde := by
        rw [hd_tilde_eq]
        exact csInf_le (diamSlabDist_set_bddBelow (K_seq j) w_t)
          ⟨v₀, hv₀_sph, A, B, hAK, hBK, hAB_ne, hAB_norm, hBA, hv₀B, hv₀A, rfl⟩
      have hr_pos : 0 < diamSlabDist (K_seq j) w_t :=
        (thickness_pos (hK_int_seq j)).trans_le
          (thickness_le_diamSlabDist (hK_int_seq j) (Metric.slerp ua' vb' t).2)
      have hdt_le_d : d_tilde ≤ dirDiam (K_seq j) w_t := by
        dsimp [d_tilde]
        calc inner ℝ (B - A) v₀ ≤ ‖B - A‖ * ‖v₀‖ := real_inner_le_norm _ _
          _ = dirDiam (K_seq j) w_t := by
              rw [hAB_norm, mem_sphere_zero_iff_norm.mp hv₀_sph, mul_one]
      have hg_le_q : (dirDiam (K_seq j) w_t / Real.sqrt (dirDiam (K_seq j) w_t)) ^ 2 * ‖z‖ ≤
          localDiamLip (K_seq j) w_t := by
        rw [hg_eq, localDiamLip_eq_div_mul_sqrt hr_pos]
        have hdiv : dirDiam (K_seq j) w_t / d_tilde ≤
            dirDiam (K_seq j) w_t / diamSlabDist (K_seq j) w_t := by
          rw [div_le_div_iff₀ hdt_pos hr_pos]
          nlinarith [hd_t_pos.le]
        have hsqrt : Real.sqrt (dirDiam (K_seq j) w_t ^ 2 - d_tilde ^ 2) ≤
            Real.sqrt (dirDiam (K_seq j) w_t ^ 2 - diamSlabDist (K_seq j) w_t ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          nlinarith [hr_pos.le, hdt_pos.le]
        exact mul_le_mul hdiv hsqrt (Real.sqrt_nonneg _)
          (div_nonneg hd_t_pos.le hr_pos.le)
      have hq_le : localDiamLip (K_seq j) w_t ≤ localDiamLip K u₀ + ε := hJ j hj _ (hslerp_N t ht.1)
      refine ⟨δ_s, hδ_s, fun t' ht' t'' ht'' d1 d2 ↦ ?_⟩
      have hw1 : ‖(Metric.slerp ua' vb' t' : E) - w_t‖ < δ_t := by
        have hd1 : dist (ua', vb', t') (ua', vb', t) < δ_s := by
          simpa [Prod.dist_eq, Real.dist_eq] using d1
        simpa [dist_eq_norm, w_t] using hball_s hd1
      have hw2 : ‖(Metric.slerp ua' vb' t'' : E) - w_t‖ < δ_t := by
        have hd2 : dist (ua', vb', t'') (ua', vb', t) < δ_s := by
          simpa [Prod.dist_eq, Real.dist_eq] using d2
        simpa [dist_eq_norm, w_t] using hball_s hd2
      refine (hlip_t (Metric.slerp ua' vb' t' : E) (Metric.slerp ua' vb' t').2
        (Metric.slerp ua' vb' t'' : E) (Metric.slerp ua' vb' t'').2 hw1 hw2).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (Metric.projSphereDist_nonneg _ _)
    have hex_a : ∀ k : ℕ, ∃ a ∈ sphere (0 : E) 1 \ H,
        ‖a - w'‖ < min (δ - ‖w' - u₀‖) ((1 : ℝ) / ((k : ℝ) + 1)) := by
      intro k
      have hpos : (0 : ℝ) < min (δ - ‖w' - u₀‖) (1 / ((k : ℝ) + 1)) :=
        lt_min (sub_pos.mpr dw') (by positivity)
      exact exists_mem_sphere_sdiff_iUnion_close_rc M hM_proper hw' hpos
    choose a ha_reg ha_dist using hex_a
    have ha_tend : Tendsto a atTop (nhds w') := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N_η, hN_η⟩ := exists_nat_gt (1 / η)
      refine ⟨N_η, fun k hk ↦ ?_⟩
      rw [dist_eq_norm]
      refine (ha_dist k).trans_le ((min_le_right _ _).trans ?_)
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < (k : ℝ) * η := (div_lt_iff₀ hη).mp (hN_η.trans_le (Nat.cast_le.mpr hk))
      linarith
    have ha_near : ∀ k, ‖a k - u₀‖ < δ := fun k ↦ by
      calc ‖a k - u₀‖ = ‖(a k - w') + (w' - u₀)‖ := by abel_nf
        _ ≤ ‖a k - w'‖ + ‖w' - u₀‖ := norm_add_le _ _
        _ < (δ - ‖w' - u₀‖) + ‖w' - u₀‖ :=
            add_lt_add_left ((ha_dist k).trans_le (min_le_left _ _)) _
        _ = δ := sub_add_cancel _ _
    have hwithin_a : Tendsto a atTop (nhdsWithin w' (sphere (0 : E) 1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tend
        (Eventually.of_forall fun k ↦ (ha_reg k).1)
    have hlhs : Tendsto (fun k ↦ |dirDiam (K_seq j) (a k) - dirDiam (K_seq j) w''|) atTop
        (nhds |dirDiam (K_seq j) w' - dirDiam (K_seq j) w''|) :=
      ((((continuousOn_sphere_dirDiam (hK_int_seq j) w' hw').tendsto.comp hwithin_a)).sub
        tendsto_const_nhds).abs
    have hrhs : Tendsto
        (fun k ↦ (localDiamLip K u₀ + ε) * Metric.projSphereDist (a k) w'') atTop
        (nhds ((localDiamLip K u₀ + ε) * Metric.projSphereDist w' w'')) := by
      refine tendsto_const_nhds.mul ?_
      have hpair : Tendsto (fun k ↦ (a k, w'')) atTop (nhds (w', w'')) := by
        rw [nhds_prod_eq]; exact ha_tend.prodMk tendsto_const_nhds
      exact (Metric.continuous_projSphereDist.continuousAt (x := (w', w''))).tendsto.comp hpair
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦ ?_)
    have hC1 : 1 ≤ C_pi := by
      dsimp [C_pi]
      linarith [div_nonneg Real.pi_pos.le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)]
    have hδ_le_8 : δ ≤ δ₀ / 8 :=
      (min_le_left _ _).trans (div_le_div_of_nonneg_left hδ₀.le (by positivity) (by linarith))
    have hak_w''_nn : 0 ≤ inner ℝ (a k) w'' := by
      have hdiff_ak : ‖a k - w''‖ < 1 / 2 := by
        calc ‖a k - w''‖ = ‖(a k - u₀) - (w'' - u₀)‖ := by abel_nf
          _ ≤ ‖a k - u₀‖ + ‖w'' - u₀‖ := norm_sub_le _ _
          _ < δ + δ := add_lt_add (ha_near k) dw''
          _ ≤ 1 / 4 + 1 / 4 := add_le_add (min_le_right _ _) (min_le_right _ _)
          _ = 1 / 2 := by norm_num
      have hsq : ‖a k - w''‖ ^ 2 < 1 := by nlinarith [norm_nonneg (a k - w'')]
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp (ha_reg k).1, hw''_norm] at hsq
      linarith
    have hpdist_ak : Metric.projSphereDist (a k) w'' < δ₀ / 4 := by
      have h1 := Metric.projSphereDist_le_pi_div_two_sqrt_two_mul_norm_sub (ha_reg k).1 hw''
      have hpi : Real.pi / (2 * Real.sqrt 2) ≤ C_pi := by dsimp [C_pi]; linarith
      have hnorm_lt : ‖a k - w''‖ < δ₀ / (4 * C_pi) := by
        calc ‖a k - w''‖ = ‖(a k - u₀) - (w'' - u₀)‖ := by abel_nf
          _ ≤ ‖a k - u₀‖ + ‖w'' - u₀‖ := norm_sub_le _ _
          _ < δ + δ := add_lt_add (ha_near k) dw''
          _ ≤ δ₀ / (8 * C_pi) + δ₀ / (8 * C_pi) := add_le_add (min_le_left _ _) (min_le_left _ _)
          _ = δ₀ / (4 * C_pi) := by ring_nf
      calc Metric.projSphereDist (a k) w''
          ≤ (Real.pi / (2 * Real.sqrt 2)) * ‖a k - w''‖ := h1
        _ ≤ C_pi * ‖a k - w''‖ := mul_le_mul_of_nonneg_right hpi (norm_nonneg _)
        _ < C_pi * (δ₀ / (4 * C_pi)) := mul_lt_mul_of_pos_left hnorm_lt hC_pos
        _ = δ₀ / 4 := by field_simp [hC_pos.ne']
    refine hreg_pair (ha_reg k) hw'' hak_w''_nn fun t ht ↦ ?_
    refine ⟨Metric.mem_closedBall.mpr ?_, (Metric.slerp _ _ t).2⟩
    let ua_k : sphere (0 : E) 1 := ⟨a k, (ha_reg k).1⟩
    have hneg_k : ua_k ≠ -vb := by
      intro h
      have h1 := (Metric.inner_unitSphere_eq_neg_one_iff ua_k vb).2 h
      linarith
    have hinner_st : 0 ≤ inner ℝ (Metric.slerp ua_k vb t : E) (a k) := by
      have h1 := Metric.inner_slerp_left hneg_k t
      have hθ0 : 0 ≤ Real.arccos (inner ℝ (a k) w'') := Real.arccos_nonneg _
      have hθ_pi2 : Real.arccos (inner ℝ (a k) w'') ≤ Real.pi / 2 :=
        Real.arccos_le_pi_div_two.2 hak_w''_nn
      have hle_pi2 : t * Real.arccos (inner ℝ (a k) w'') ≤ Real.pi / 2 :=
        (mul_le_of_le_one_left hθ0 ht.2).trans hθ_pi2
      have hge_0 : 0 ≤ t * Real.arccos (inner ℝ (ua_k : E) (vb : E)) :=
        mul_nonneg ht.1 (Real.arccos_nonneg _)
      change 0 ≤ inner ℝ (Metric.slerp ua_k vb t : E) (ua_k : E)
      rw [h1]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hle_pi2⟩
    have hnorm_st : ‖(Metric.slerp ua_k vb t : E) - a k‖ ≤
        Metric.projSphereDist (Metric.slerp ua_k vb t : E) (a k) :=
      Metric.norm_sub_le_projSphereDist_of_inner_nonneg (Metric.slerp ua_k vb t).2 (ha_reg k).1
        hinner_st
    have hpdist_st : Metric.projSphereDist (Metric.slerp ua_k vb t : E) (a k) ≤
        Metric.projSphereDist (a k) w'' := by
      have h0 : (ua_k : E) = (Metric.slerp ua_k vb 0 : E) := by simp
      change Metric.projSphereDist (Metric.slerp ua_k vb t : E) (ua_k : E) ≤ _
      rw [h0, Metric.projSphereDist_slerp hak_w''_nn ht ⟨le_rfl, zero_le_one⟩, sub_zero,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (Metric.projSphereDist_nonneg _ _) ht.2
    rw [dist_eq_norm]
    calc ‖(Metric.slerp ua_k vb t : E) - u₀‖
        = ‖((Metric.slerp ua_k vb t : E) - a k) + (a k - u₀)‖ := by abel_nf
      _ ≤ ‖(Metric.slerp ua_k vb t : E) - a k‖ + ‖a k - u₀‖ := norm_add_le _ _
      _ ≤ δ₀ / 4 + δ₀ / 8 := add_le_add (hnorm_st.trans (hpdist_st.trans hpdist_ak.le))
          ((ha_near k).le.trans hδ_le_8)
      _ ≤ δ₀ / 2 := by linarith
  have hlhs_d : Tendsto (fun j ↦ |dirDiam (K_seq j) w' - dirDiam (K_seq j) w''|) atTop
      (nhds |dirDiam K w' - dirDiam K w''|) :=
    ((tendsto_dirDiam_of_antitone_iInter hsub_seq hanti_seq hiInter_seq w').sub
      (tendsto_dirDiam_of_antitone_iInter hsub_seq hanti_seq hiInter_seq w'')).abs
  exact le_of_tendsto hlhs_d
    (Eventually.mono (eventually_ge_atTop J) fun j hj ↦ hpoly_step j hj)

/-- **Proposition 16, Part (1)** (`arXiv:2406.12537`, Section 4.2, Proposition 16): for any convex
body $K$ with nonempty interior and all $u, v \in S^{n-1}$,
$$|d_K(u) - d_K(v)| \le \hat{N}_K\,\rho(u, v).$$ -/
theorem abs_dirDiam_sub_le_mul_projSphereDist_refined [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1) :
    |dirDiam K u - dirDiam K v| ≤ refinedDiamLipConst K * Metric.projSphereDist u v := by
  refine Metric.abs_sub_le_mul_projSphereDist_of_even_of_local_bound
    (continuousOn_sphere_dirDiam hK) (fun w _ ↦ dirDiam_neg K w)
    (refinedDiamLipConst_nonneg hK) ?_ hu hv
  intro u₀ hu₀ ε hε
  obtain ⟨δ, hδ, hlip⟩ := exists_local_dirDiam_lip_of_nonempty_interior hK hu₀ hε
  have hbdd_sph : BddAbove (localDiamLip K '' sphere (0 : E) 1) :=
    ⟨diamLipConst K, by rintro _ ⟨w, hw, rfl⟩; exact localDiamLip_le_diamLipConst hK hw⟩
  have hle_hat : localDiamLip K u₀ ≤ refinedDiamLipConst K := by
    rw [refinedDiamLipConst_def]; exact le_csSup hbdd_sph ⟨u₀, hu₀, rfl⟩
  refine ⟨δ, hδ, fun w' hw' w'' hw'' dw' dw'' ↦ ?_⟩
  exact (hlip w' hw' w'' hw'' dw' dw'').trans
    (mul_le_mul_of_nonneg_right (by linarith) (Metric.projSphereDist_nonneg _ _))

/-- **Proposition 16, Part (1) (quotient form)** (`arXiv:2406.12537`, Section 4.2, Proposition 16):
for any convex body $K$ with nonempty interior and all $u, v \in S^{n-1}$ with $u \ne \pm v$,
$$\Delta d_K(u, v) \le \hat{N}_K.$$ -/
theorem deltaDiam_le_refinedDiamLipConst [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u v : E} (hu : u ∈ sphere (0 : E) 1) (hv : v ∈ sphere (0 : E) 1)
    (hne : u ≠ v) (hneg : u ≠ -v) :
    deltaDiam K u v ≤ refinedDiamLipConst K := by
  rw [deltaDiam_def, div_le_iff₀ ((Metric.projSphereDist_pos_iff hu hv).mpr ⟨hne, hneg⟩)]
  exact abs_dirDiam_sub_le_mul_projSphereDist_refined hK hu hv

/-- **Proposition 16, Part (2)** (`arXiv:2406.12537`, Section 4.2, Proposition 16): for any convex
body $K$ with nonempty interior and every $u \in S^{n-1}$, $d_K'(u) \le q_K(u)$. -/
theorem diamUpperDeriv_le_localDiamLip [FiniteDimensional ℝ E] [Nontrivial E]
    {K : ConvexBody E} (hK : (interior (K : Set E)).Nonempty)
    {u : E} (hu : u ∈ sphere (0 : E) 1) :
    diamUpperDeriv K u ≤ localDiamLip K u := by
  by_cases h2 : 2 ≤ Module.finrank ℝ E
  · have hneBot := Metric.nhdsWithin_sphereOffAntipodalPairs_neBot h2 hu
    rw [diamUpperDeriv_def]
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·)
        (nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E))
        (fun p : E × E ↦ deltaDiam K p.1 p.2) :=
      Filter.isCoboundedUnder_le_of_le _ fun p ↦ by
        rw [deltaDiam_def]; exact div_nonneg (abs_nonneg _) (Metric.projSphereDist_nonneg _ _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hlip⟩ := exists_local_dirDiam_lip_of_nonempty_interior hK hu hε
    have hev : ∀ᶠ p : E × E in nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E),
        deltaDiam K p.1 p.2 ≤ localDiamLip K u + ε := by
      have hball : Metric.ball (u, u) δ ∈ nhdsWithin (u, u) (Metric.sphereOffAntipodalPairs E) :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (u, u) hδ)
      filter_upwards [self_mem_nhdsWithin, hball] with p hp hdist
      obtain ⟨hp1, hp2, hne, hneg⟩ := Metric.mem_sphereOffAntipodalPairs.mp hp
      rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hdist
      have hd_pos : 0 < Metric.projSphereDist p.1 p.2 :=
        (Metric.projSphereDist_pos_iff hp1 hp2).mpr ⟨hne, hneg⟩
      rw [deltaDiam_def, div_le_iff₀ hd_pos]
      exact hlip p.1 hp1 p.2 hp2 (max_lt_iff.mp hdist).1 (max_lt_iff.mp hdist).2
    exact Filter.limsup_le_of_le hcobdd hev
  · have hfr1 : Module.finrank ℝ E = 1 := by
      have := Module.finrank_pos (R := ℝ) (M := E)
      omega
    have hemp : Metric.sphereOffAntipodalPairs E = ∅ := by
      ext ⟨w₁, w₂⟩
      simp only [Metric.mem_sphereOffAntipodalPairs, mem_empty_iff_false, iff_false, not_and]
      intro hw₁ hw₂ hne hneg
      let b := Module.finBasisOfFinrankEq ℝ E hfr1
      have hb_norm : ‖b 0‖ ≠ 0 := norm_ne_zero_iff.mpr (b.ne_zero 0)
      have hw₁_eq : w₁ = b.equivFun w₁ 0 • b 0 := by
        conv_lhs => rw [← b.sum_equivFun w₁]
        rw [Fin.sum_univ_one]
      have hw₂_eq : w₂ = b.equivFun w₂ 0 • b 0 := by
        conv_lhs => rw [← b.sum_equivFun w₂]
        rw [Fin.sum_univ_one]
      have ha1 : |b.equivFun w₁ 0| * ‖b 0‖ = 1 := by
        have := mem_sphere_zero_iff_norm.mp hw₁
        rw [hw₁_eq, norm_smul, Real.norm_eq_abs] at this; exact this
      have ha2 : |b.equivFun w₂ 0| * ‖b 0‖ = 1 := by
        have := mem_sphere_zero_iff_norm.mp hw₂
        rw [hw₂_eq, norm_smul, Real.norm_eq_abs] at this; exact this
      rcases abs_eq_abs.mp (mul_right_cancel₀ hb_norm (ha1.trans ha2.symm)) with hpos | hneg_a
      · exact hne (by rw [hw₁_eq, hw₂_eq, hpos])
      · exact hneg (by rw [hw₁_eq, hw₂_eq, hneg_a, neg_smul])
    simp only [diamUpperDeriv_def, hemp, nhdsWithin_empty, Filter.limsup_eq, Filter.eventually_bot,
      Set.ofPred_true, Real.sInf_univ]
    exact localDiamLip_nonneg K u

end DiamRefinement

end Papers.arxiv_2406_12537

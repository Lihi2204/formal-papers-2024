module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús F. Espinoza, Cynthia G. Esquer-Pérez,
   "Intersection properties of finite disk collections", arXiv:2401.05661,
   https://arxiv.org/abs/2401.05661. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05661.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sphere Systems, Extreme-Value Poles, and Two-Sphere Formulas (Section 2 & Subsection 2.1)

Formalization of Section 2 and Subsection 2.1 (`main.tex:97-271`) of
"Intersection properties of finite disk collections" (`arXiv:2401.05661`):

- **Lemma 2** (`main.tex:115-122`, `DiskSystem.sphereIntersection_trichotomy`): under general
  position, the intersection of `m` spheres in `ℝ^d` is empty, a singleton, or a
  `(d - m + 1)`-sphere.
- **Lemma 4** (`Lemma:extreme values`, `main.tex:135-151`, `DiskSystem.extreme_min_isSouthPole`
  and `DiskSystem.extreme_max_isNorthPole`): every `e_q`-extreme point of `⋂ D_j` is an `e_q`-pole
  of some sub-intersection `i`-sphere `⋂_{j ∈ J} ∂D_j`.
- **Lemma 5** (`two-disk border poles`, `main.tex:163-202`, `twoSphere_inter_eq` and
  `twoSphere_center_and_radius_eq`): center and Heron-type radius of `∂D_1 ∩ ∂D_2`.
- **Lemma 6** (`Lemma:poles of two spheres`, `main.tex:205-271`):
  - `twoSphere_poles_paper_formula_counterexample` and `twoSphere_poles_parallel_normal_degenerate`:
    compiling counterexamples to the literal sign `+ |π_i(c₂ - c₁) π_q(c₂ - c₁)|` and missing
    non-parallelism hypothesis `c₂ - c₁ ∦ e_q` (documented in `README.md` `## Formalization Notes`).
  - `twoSphere_poles_eq` and `twoSphere_poles_of_parallel`: sharp repaired formula (with sign
    `- π_i(c₂ - c₁) π_q(c₂ - c₁)` when `(c₂ q - c₁ q)^2 < ‖c₂ - c₁‖^2`) and the degenerate
    parallel-normal characterization.

Subsection 2.2 (multi-sphere Gram-matrix formulas) is formalized in `MultiSpherePoles.lean`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_05661

/-- Radical-hyperplane characterization of the intersection of two metric spheres. -/
theorem sphere_radical_iff {d : ℕ} (c₁ c₂ x : Euc d) {r₁ r₂ : ℝ}
    (hr₂ : 0 < r₂) (hx₁ : dist x c₁ = r₁) :
    dist x c₂ = r₂ ↔
      2 * @inner ℝ _ _ (c₂ - c₁) (x - c₁) = ‖c₂ - c₁‖ ^ 2 + r₁ ^ 2 - r₂ ^ 2 := by
  rw [dist_eq_norm] at hx₁ ⊢
  have hsq : ‖x - c₂‖ = r₂ ↔ ‖x - c₂‖ ^ 2 = r₂ ^ 2 := by
    constructor
    · intro h; rw [h]
    · intro h
      nlinarith [norm_nonneg (x - c₂), hr₂]
  rw [hsq]
  have hsub : x - c₂ = (x - c₁) - (c₂ - c₁) := by abel
  rw [hsub, norm_sub_sq_real, hx₁, real_inner_comm]
  constructor <;> intro h <;> linarith

/-! ### Section 2: General `i`-sphere structure, Lemma 2, and Lemma 4 -/

namespace DiskSystem

variable {d m : ℕ}

/-- Any nonempty sub-sphere intersection `⋂ j ∈ J, ∂D_j` (for `J.Nonempty`) is an `i`-sphere
whose affine subspace is `p + (span {c_j - c_{j₀} | j ∈ J})ᗮ`. -/
theorem subSphereIntersection_eq_sphere_inter_affineSubspace (M : DiskSystem d m)
    {J : Finset (Fin m)} {j₀ : Fin m} (hj₀ : j₀ ∈ J) {p : Euc d}
    (hp : p ∈ M.subSphereIntersection J) :
    let W : Submodule ℝ (Euc d) :=
      (Submodule.span ℝ (Set.range fun j : J ↦ M.center j.1 - M.center j₀))ᗮ
    M.subSphereIntersection J =
      Metric.sphere (M.center j₀) (M.radius j₀) ∩ (AffineSubspace.mk' p W : Set (Euc d)) := by
  intro W
  rw [mem_subSphereIntersection_iff] at hp
  have hp₀ : dist p (M.center j₀) = M.radius j₀ := (M.mem_sphere_iff j₀ p).mp (hp j₀ hj₀)
  ext x
  simp only [mem_subSphereIntersection_iff, Set.mem_inter_iff, Metric.mem_sphere,
    AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
  dsimp only [W]
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hx
    have hx₀ : dist x (M.center j₀) = M.radius j₀ := (M.mem_sphere_iff j₀ x).mp (hx j₀ hj₀)
    refine ⟨hx₀, ?_⟩
    intro u hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      have hxj : dist x (M.center j) = M.radius j := (M.mem_sphere_iff j x).mp (hx j hj)
      have hpj : dist p (M.center j) = M.radius j := (M.mem_sphere_iff j p).mp (hp j hj)
      have h1 := (sphere_radical_iff (M.center j₀) (M.center j) x (M.radius_pos j) hx₀).mp hxj
      have h2 := (sphere_radical_iff (M.center j₀) (M.center j) p (M.radius_pos j) hp₀).mp hpj
      have hlin : @inner ℝ _ _ (M.center j - M.center j₀) (x - p) =
          @inner ℝ _ _ (M.center j - M.center j₀) (x - M.center j₀) -
          @inner ℝ _ _ (M.center j - M.center j₀) (p - M.center j₀) := by
        have : x - p = (x - M.center j₀) - (p - M.center j₀) := by abel
        rw [this, inner_sub_right]
      linarith
    · simp
    · intro u₁ u₂ _ _ h₁ h₂
      rw [inner_add_left, h₁, h₂, add_zero]
    · intro a u _ hu
      rw [inner_smul_left, hu, mul_zero]
  · rintro ⟨hx₀, horth⟩ j hj
    rw [M.mem_sphere_iff]
    rw [sphere_radical_iff (M.center j₀) (M.center j) x (M.radius_pos j) hx₀]
    have hpj : dist p (M.center j) = M.radius j := (M.mem_sphere_iff j p).mp (hp j hj)
    have h2 := (sphere_radical_iff (M.center j₀) (M.center j) p (M.radius_pos j) hp₀).mp hpj
    have hmem : M.center j - M.center j₀ ∈
        Submodule.span ℝ (Set.range fun k : J ↦ M.center k.1 - M.center j₀) :=
      Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    have h0 := horth (M.center j - M.center j₀) hmem
    have hlin : @inner ℝ _ _ (M.center j - M.center j₀) (x - p) =
        @inner ℝ _ _ (M.center j - M.center j₀) (x - M.center j₀) -
        @inner ℝ _ _ (M.center j - M.center j₀) (p - M.center j₀) := by
      have : x - p = (x - M.center j₀) - (p - M.center j₀) := by abel
      rw [this, inner_sub_right]
    linarith

/-- Any nonempty sub-sphere intersection `⋂ j ∈ J, ∂D_j` (with `J` nonempty) is an `i`-sphere for
some `i ≤ d`. -/
theorem exists_isISphere_subSphereIntersection (M : DiskSystem d m)
    {J : Finset (Fin m)} (hJ : J.Nonempty) (hS : (M.subSphereIntersection J).Nonempty) :
    ∃ i : ℕ, i ≤ d ∧ IsISphere i (M.subSphereIntersection J) := by
  obtain ⟨j₀, hj₀⟩ := hJ
  obtain ⟨p, hp⟩ := hS
  let W : Submodule ℝ (Euc d) :=
    (Submodule.span ℝ (Set.range fun j : J ↦ M.center j.1 - M.center j₀))ᗮ
  have heq := M.subSphereIntersection_eq_sphere_inter_affineSubspace hj₀ hp
  refine ⟨Module.finrank ℝ W, ?_, (isISphere_iff _ _).mpr ?_⟩
  · calc
      Module.finrank ℝ W ≤ Module.finrank ℝ (Euc d) := Submodule.finrank_le W
      _ = d := by simp
  · exact ⟨M.center j₀, M.radius j₀, AffineSubspace.mk' p W,
      M.radius_pos j₀, ⟨p, AffineSubspace.self_mem_mk' p W⟩,
      by rw [AffineSubspace.direction_mk'], heq⟩

/-- **Lemma 2** (`main.tex:115-122`): If the centers of a `d`-disk system `M` (`0 < m`) are in
general position in `ℝ^d`, then the sphere intersection `⋂_{j=1}^m ∂D_j` is either:
1. the empty set,
2. a single point, or
3. a `(d - m + 1)`-sphere (with `m ≤ d + 1`). -/
theorem sphereIntersection_trichotomy (M : DiskSystem d m) (hm : 0 < m)
    (hgp : InGeneralPosition M.center) :
    M.sphereIntersection = ∅ ∨
      (∃ p : Euc d, M.sphereIntersection = {p}) ∨
      (m ≤ d + 1 ∧ IsISphere (d + 1 - m) M.sphereIntersection) := by
  rw [inGeneralPosition_iff] at hgp
  by_cases hempty : M.sphereIntersection = ∅
  · exact Or.inl hempty
  obtain ⟨p₁, hp₁⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  by_cases hsub : M.sphereIntersection.Subsingleton
  · refine Or.inr (Or.inl ⟨p₁, ?_⟩)
    ext x
    exact ⟨fun hx ↦ hsub hx hp₁, fun hx ↦ hx ▸ hp₁⟩
  rw [Set.not_subsingleton_iff] at hsub
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hsub
  have hle : m ≤ d + 1 := by
    by_contra hgt
    push Not at hgt
    have hcard_univ : d + 1 ≤ (Finset.univ : Finset (Fin m)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨s, _, hscard⟩ := Finset.exists_subset_card_eq hcard_univ
    have hs_nonempty : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j₀, hj₀⟩ := hs_nonempty
    have hind : AffineIndependent ℝ (fun i : s ↦ M.center i.1) := hgp s hscard.le
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨j₀, hj₀⟩] at hind
    have hind' : LinearIndependent ℝ
        (fun j : {x : s // x ≠ ⟨j₀, hj₀⟩} ↦ M.center j.1.1 - M.center j₀) := by
      simpa [vsub_eq_sub] using hind
    let K : Submodule ℝ (Euc d) :=
      Submodule.span ℝ (Set.range fun j : {x : s // x ≠ ⟨j₀, hj₀⟩} ↦
        M.center j.1.1 - M.center j₀)
    have hK_finrank : Module.finrank ℝ K = d := by
      dsimp only [K]
      rw [finrank_span_eq_card hind']
      have hcard : Fintype.card {x : s // x ≠ ⟨j₀, hj₀⟩} = s.card - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
      omega
    have hK_top : K = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hK_finrank, finrank_euclideanSpace_fin])
    have hx₁s : x₁ ∈ M.subSphereIntersection s := by
      rw [mem_subSphereIntersection_iff]
      intro j _
      exact (M.mem_sphereIntersection_iff x₁).mp hx₁ j
    have hx₂s : x₂ ∈ M.subSphereIntersection s := by
      rw [mem_subSphereIntersection_iff]
      intro j _
      exact (M.mem_sphereIntersection_iff x₂).mp hx₂ j
    have heq := M.subSphereIntersection_eq_sphere_inter_affineSubspace hj₀ hx₁s
    rw [heq] at hx₂s
    have hmemW : x₂ - x₁ ∈
        (Submodule.span ℝ (Set.range fun j : s ↦ M.center j.1 - M.center j₀))ᗮ := by
      simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hx₂s.2
    have hK_le : K ≤ Submodule.span ℝ (Set.range fun j : s ↦ M.center j.1 - M.center j₀) := by
      refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨j.1, rfl⟩
    have horth_top : x₂ - x₁ ∈ (⊤ : Submodule ℝ (Euc d))ᗮ := by
      rw [← hK_top]
      exact Submodule.orthogonal_le hK_le hmemW
    have hzero : x₂ - x₁ = 0 := by
      have hinner := (Submodule.mem_orthogonal (⊤ : Submodule ℝ (Euc d)) _).mp horth_top
        (x₂ - x₁) Submodule.mem_top
      exact inner_self_eq_zero.mp hinner
    exact hne (sub_eq_zero.mp hzero).symm
  refine Or.inr (Or.inr ⟨hle, (isISphere_iff _ _).mpr ?_⟩)
  let j₀ : Fin m := ⟨0, hm⟩
  have hsub_eq : M.sphereIntersection = M.subSphereIntersection Finset.univ := by
    ext x
    simp [mem_sphereIntersection_iff, mem_subSphereIntersection_iff]
  have hp₁' : p₁ ∈ M.subSphereIntersection Finset.univ := hsub_eq ▸ hp₁
  have heq := M.subSphereIntersection_eq_sphere_inter_affineSubspace (Finset.mem_univ j₀) hp₁'
  rw [← hsub_eq] at heq
  let S₀ : Submodule ℝ (Euc d) :=
    Submodule.span ℝ (Set.range fun j : (Finset.univ : Finset (Fin m)) ↦ M.center j.1 - M.center j₀)
  refine ⟨M.center j₀, M.radius j₀, AffineSubspace.mk' p₁ S₀ᗮ, M.radius_pos j₀,
    ⟨p₁, AffineSubspace.self_mem_mk' p₁ S₀ᗮ⟩, ?_, heq⟩
  rw [AffineSubspace.direction_mk']
  have hind : AffineIndependent ℝ (fun i : (Finset.univ : Finset (Fin m)) ↦ M.center i.1) :=
    hgp Finset.univ (by simp [hle])
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨j₀, Finset.mem_univ j₀⟩] at hind
  have hind' : LinearIndependent ℝ
      (fun j : {x : (Finset.univ : Finset (Fin m)) // x ≠ ⟨j₀, Finset.mem_univ j₀⟩} ↦
        M.center j.1.1 - M.center j₀) := by
    simpa [vsub_eq_sub] using hind
  let S₁ : Submodule ℝ (Euc d) :=
    Submodule.span ℝ (Set.range fun j : {x : (Finset.univ : Finset (Fin m)) //
      x ≠ ⟨j₀, Finset.mem_univ j₀⟩} ↦ M.center j.1.1 - M.center j₀)
  have hS_eq : S₀ = S₁ := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : j = ⟨j₀, Finset.mem_univ j₀⟩
      · subst hj
        simp
      · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · refine Submodule.span_mono ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨j.1, rfl⟩
  have hS₀_dim : Module.finrank ℝ S₀ = m - 1 := by
    rw [hS_eq]
    dsimp only [S₁]
    rw [finrank_span_eq_card hind']
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_coe]
    simp
  have hsum := Submodule.finrank_add_finrank_orthogonal S₀
  rw [hS₀_dim, finrank_euclideanSpace_fin] at hsum
  omega

/-- **Lemma 4 (south-pole case)** (`Lemma:extreme values`, `main.tex:135-151`): If `p ∈ ⋂ D_j`
minimizes the `q`-th coordinate on `⋂ D_j`, then there exists a nonempty subset `J` of disks such
that `S = ⋂_{j ∈ J} ∂D_j` is an `i`-sphere (for some `i ≤ d`) and `p` is an `e_q`-south pole of
`S`. -/
theorem extreme_min_isSouthPole (M : DiskSystem d m) (q : Fin d) {p : Euc d}
    (hp : p ∈ M.intersection) (hmin : ∀ x ∈ M.intersection, p q ≤ x q) :
    ∃ (J : Finset (Fin m)) (i : ℕ),
      J.Nonempty ∧ i ≤ d ∧ IsISphere i (M.subSphereIntersection J) ∧
      IsSouthPole q (M.subSphereIntersection J) p := by
  classical
  let J : Finset (Fin m) := Finset.univ.filter fun j ↦ p ∈ M.sphere j
  have hp_in_S : p ∈ M.subSphereIntersection J := by
    rw [mem_subSphereIntersection_iff]
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hopen : IsOpen (⋂ j ∈ (Finset.univ \ J), Metric.ball (M.center j) (M.radius j)) := by
    refine isOpen_biInter_finset fun j _ ↦ Metric.isOpen_ball
  have hp_open : p ∈ ⋂ j ∈ (Finset.univ \ J), Metric.ball (M.center j) (M.radius j) := by
    simp only [Set.mem_iInter, Metric.mem_ball]
    intro j hj
    have hnotJ : p ∉ M.sphere j := by
      intro hmem
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
    rw [M.mem_sphere_iff] at hnotJ
    have hle : dist p (M.center j) ≤ M.radius j := (M.mem_intersection_iff p).mp hp j
    exact lt_of_le_of_ne hle hnotJ
  have hJ_nonempty : J.Nonempty := by
    by_contra hJ_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hJ_empty
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hp_open
    let p' : Euc d := p - (ε / 2) • stdBasis d q
    have hp'_ball : p' ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : p' - p = -(ε / 2) • stdBasis d q := by
        dsimp [p']
        module
      rw [this, norm_smul, norm_stdBasis, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos (half_pos hε)]
      linarith
    have hp'_inter : p' ∈ M.intersection := by
      rw [mem_intersection_iff]
      intro j
      have hj_sdiff : j ∈ Finset.univ \ J := by simp [hJ_empty]
      have hmem := hball hp'_ball
      simp only [Set.mem_iInter, Metric.mem_ball] at hmem
      exact (hmem j hj_sdiff).le
    have hle := hmin p' hp'_inter
    have hcoord : p' q = p q - ε / 2 := by
      simp [p']
    linarith
  obtain ⟨i, hi_le, hi_sph⟩ :=
    M.exists_isISphere_subSphereIntersection hJ_nonempty ⟨p, hp_in_S⟩
  refine ⟨J, i, hJ_nonempty, hi_le, hi_sph, (isSouthPole_iff _ _ _).mpr ⟨hp_in_S, ?_⟩⟩
  intro x hx
  by_contra hlt
  push Not at hlt
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen p hp_open
  have hx_ne : x ≠ p := by
    intro h
    subst h
    exact lt_irrefl _ hlt
  have hnorm_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
  let t : ℝ := min 1 (ε / (2 * ‖x - p‖))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hε (by positivity))
  have ht_le1 : t ≤ 1 := min_le_left _ _
  let y : Euc d := (1 - t) • p + t • x
  have hy_sub : y ∈ M.subIntersection J := by
    have hp_sub : p ∈ M.subIntersection J :=
      M.subSphereIntersection_subset_subIntersection J hp_in_S
    have hx_sub : x ∈ M.subIntersection J :=
      M.subSphereIntersection_subset_subIntersection J hx
    exact M.convex_subIntersection J hp_sub hx_sub (by linarith) ht_pos.le (by ring)
  have hy_ball : y ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : y - p = t • (x - p) := by
      dsimp [y]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc
      t * ‖x - p‖ ≤ (ε / (2 * ‖x - p‖)) * ‖x - p‖ := by
        gcongr
        exact min_le_right _ _
      _ = ε / 2 := by
        field_simp [hnorm_pos.ne']
      _ < ε := half_lt_self hε
  have hy_inter : y ∈ M.intersection := by
    rw [mem_intersection_iff]
    intro j
    by_cases hj : j ∈ J
    · exact (M.mem_disk_iff j y).mp ((M.mem_subIntersection_iff J y).mp hy_sub j hj)
    · have hj_sdiff : j ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      have hmem := hball hy_ball
      simp only [Set.mem_iInter, Metric.mem_ball] at hmem
      exact (hmem j hj_sdiff).le
  have hy_ge := hmin y hy_inter
  have hy_coord : y q = (1 - t) * p q + t * x q := by
    simp [y]
  nlinarith

/-- **Lemma 4 (north-pole case)** (`Lemma:extreme values`, `main.tex:135-151`): If `p ∈ ⋂ D_j`
maximizes the `q`-th coordinate on `⋂ D_j`, then there exists a nonempty subset `J` of disks such
that `S = ⋂_{j ∈ J} ∂D_j` is an `i`-sphere (for some `i ≤ d`) and `p` is an `e_q`-north pole of
`S`. -/
theorem extreme_max_isNorthPole (M : DiskSystem d m) (q : Fin d) {p : Euc d}
    (hp : p ∈ M.intersection) (hmax : ∀ x ∈ M.intersection, x q ≤ p q) :
    ∃ (J : Finset (Fin m)) (i : ℕ),
      J.Nonempty ∧ i ≤ d ∧ IsISphere i (M.subSphereIntersection J) ∧
      IsNorthPole q (M.subSphereIntersection J) p := by
  let M' : DiskSystem d m :=
    { center := fun j ↦ -M.center j
      radius := M.radius
      radius_pos := M.radius_pos }
  have hdist_neg : ∀ (x c : Euc d), dist x (-c) = dist (-x) c := fun x c ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← norm_neg]
    congr 1
    abel
  have hmem_neg : ∀ x : Euc d, x ∈ M'.intersection ↔ -x ∈ M.intersection := by
    intro x
    simp only [mem_intersection_iff, M', hdist_neg]
  have hneg_mem : -p ∈ M'.intersection := by
    rw [hmem_neg, neg_neg]
    exact hp
  have hmin : ∀ x ∈ M'.intersection, (-p) q ≤ x q := by
    intro x hx
    have h := hmax (-x) ((hmem_neg x).mp hx)
    simpa using neg_le_neg h
  obtain ⟨J, i, hJ, hi_le, hi_sph, hsp⟩ := M'.extreme_min_isSouthPole q hneg_mem hmin
  obtain ⟨hsp_mem, hsp_min⟩ := (isSouthPole_iff _ _ _).mp hsp
  have hS_neg : ∀ x : Euc d, x ∈ M'.subSphereIntersection J ↔ -x ∈ M.subSphereIntersection J := by
    intro x
    simp only [mem_subSphereIntersection_iff, mem_sphere_iff, M', hdist_neg]
  obtain ⟨c, r, L, hr, ⟨x₀, hx₀⟩, hdim, hSeq⟩ := (isISphere_iff _ _).mp hi_sph
  let L' : AffineSubspace ℝ (Euc d) := AffineSubspace.mk' (-x₀) L.direction
  have hL_eq : L = AffineSubspace.mk' x₀ L.direction :=
    (AffineSubspace.mk'_eq (p := x₀) (s := L) hx₀).symm
  have hL'_eq : ∀ x : Euc d, x ∈ (L' : Set (Euc d)) ↔ -x ∈ (L : Set (Euc d)) := by
    intro x
    rw [hL_eq]
    simp only [L', AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    have hneg_eq : x - -x₀ = -(-x - x₀) := by abel
    rw [hneg_eq, Submodule.neg_mem_iff]
  have hM_eq : M.subSphereIntersection J = Metric.sphere (-c) r ∩ (L' : Set (Euc d)) := by
    ext x
    have h1 : x ∈ M.subSphereIntersection J ↔ -x ∈ M'.subSphereIntersection J := by
      simpa using (hS_neg (-x)).symm
    rw [h1, hSeq]
    simp only [Set.mem_inter_iff, Metric.mem_sphere, hL'_eq, hdist_neg]
  have hL'_dim : Module.finrank ℝ L'.direction = i := by
    dsimp only [L']
    rw [AffineSubspace.direction_mk', hdim]
  refine ⟨J, i, hJ, hi_le,
    (isISphere_iff _ _).mpr
      ⟨-c, r, L', hr, ⟨-x₀, AffineSubspace.self_mem_mk' (-x₀) L.direction⟩, hL'_dim, hM_eq⟩,
    (isNorthPole_iff _ _ _).mpr ⟨by simpa using (hS_neg (-p)).mp hsp_mem, ?_⟩⟩
  intro y hy
  have hy' : -y ∈ M'.subSphereIntersection J := (hS_neg (-y)).mpr (by simpa using hy)
  have hle := hsp_min (-y) hy'
  simpa using neg_le_neg hle

end DiskSystem

/-! ### Subsection 2.1: Sphere systems with two spheres (Lemmas 5 and 6) -/

/-- Center of the `(d - 1)`-sphere `∂D₁ ∩ ∂D₂` from Lemma 5 (`main.tex:167`). -/
public noncomputable def twoSphereCenter {d : ℕ} (c₁ c₂ : Euc d) (r₁ r₂ : ℝ) : Euc d :=
  ((1 + (r₂ ^ 2 - r₁ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2) • c₁ +
    ((1 + (r₁ ^ 2 - r₂ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2) • c₂

/-- Radius of the `(d - 1)`-sphere `∂D₁ ∩ ∂D₂` via Heron's formula from Lemma 5
(`main.tex:171-173`). -/
public noncomputable def twoSphereRadius {d : ℕ} (c₁ c₂ : Euc d) (r₁ r₂ : ℝ) : ℝ :=
  let a := ‖c₂ - c₁‖
  let s := (a + r₁ + r₂) / 2
  2 * Real.sqrt (s * (s - a) * (s - r₁) * (s - r₂)) / a

/-- The Heron-formula intersection radius `twoSphereRadius` is always nonnegative. -/
theorem twoSphereRadius_nonneg {d : ℕ} (c₁ c₂ : Euc d) (r₁ r₂ : ℝ) :
    0 ≤ twoSphereRadius c₁ c₂ r₁ r₂ := by
  dsimp [twoSphereRadius]
  positivity

private lemma heron_identity (a r₁ r₂ : ℝ) (ha : a ≠ 0) :
    let s := (a + r₁ + r₂) / 2
    4 * (s * (s - a) * (s - r₁) * (s - r₂)) / a ^ 2 =
      r₁ ^ 2 - ((1 + (r₁ ^ 2 - r₂ ^ 2) / a ^ 2) / 2) ^ 2 * a ^ 2 := by
  dsimp only
  field_simp [ha]
  ring

private lemma twoSphereCenter_sub_left {d : ℕ} (c₁ c₂ : Euc d) (r₁ r₂ : ℝ) (h : c₁ ≠ c₂) :
    twoSphereCenter c₁ c₂ r₁ r₂ - c₁ =
      ((1 + (r₁ ^ 2 - r₂ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2) • (c₂ - c₁) := by
  have ha : ‖c₂ - c₁‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h.symm)
  have hsum : (1 + (r₂ ^ 2 - r₁ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2 +
      (1 + (r₁ ^ 2 - r₂ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2 = 1 := by
    field_simp [ha]
    ring
  ext i
  simp only [twoSphereCenter, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hcoef : (1 + (r₂ ^ 2 - r₁ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2 - 1 =
      -((1 + (r₁ ^ 2 - r₂ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2) := by linarith
  calc
    (1 + (r₂ ^ 2 - r₁ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2 * c₁ i +
        (1 + (r₁ ^ 2 - r₂ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2 * c₂ i - c₁ i
      = ((1 + (r₂ ^ 2 - r₁ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2 - 1) * c₁ i +
          (1 + (r₁ ^ 2 - r₂ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2 * c₂ i := by ring
    _ = (1 + (r₁ ^ 2 - r₂ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2 * (c₂ i - c₁ i) := by rw [hcoef]; ring

/-- **Lemma 5 (forward characterization)** (`two-disk border poles`, `main.tex:163-202`):
For two disks with distinct centers `c₁ ≠ c₂` and positive radii satisfying the triangle
inequalities `|r₁ - r₂| ≤ ‖c₂ - c₁‖ ≤ r₁ + r₂`, the intersection `∂D₁ ∩ ∂D₂` equals the sphere
centered at `twoSphereCenter c₁ c₂ r₁ r₂` of radius `twoSphereRadius c₁ c₂ r₁ r₂` intersected with
the radical hyperplane `c + (ℝ ∙ (c₂ - c₁))ᗮ`. -/
theorem twoSphere_inter_eq {d : ℕ} (c₁ c₂ : Euc d) (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : c₁ ≠ c₂)
    (hlow : |r₁ - r₂| ≤ ‖c₂ - c₁‖) (hhigh : ‖c₂ - c₁‖ ≤ r₁ + r₂) :
    let c := twoSphereCenter c₁ c₂ r₁ r₂
    let r := twoSphereRadius c₁ c₂ r₁ r₂
    let H : AffineSubspace ℝ (Euc d) := AffineSubspace.mk' c (ℝ ∙ (c₂ - c₁))ᗮ
    Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ = Metric.sphere c r ∩ (H : Set (Euc d)) := by
  intro c r H
  have ha_pos : 0 < ‖c₂ - c₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let t : ℝ := (1 + (r₁ ^ 2 - r₂ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2
  have hc_sub : c - c₁ = t • (c₂ - c₁) := twoSphereCenter_sub_left c₁ c₂ r₁ r₂ hne
  have hs_nonneg : 0 ≤ ((‖c₂ - c₁‖ + r₁ + r₂) / 2) *
      ((‖c₂ - c₁‖ + r₁ + r₂) / 2 - ‖c₂ - c₁‖) *
      ((‖c₂ - c₁‖ + r₁ + r₂) / 2 - r₁) *
      ((‖c₂ - c₁‖ + r₁ + r₂) / 2 - r₂) := by
    have h1 : 0 ≤ (‖c₂ - c₁‖ + r₁ + r₂) / 2 := by linarith
    have h2 : 0 ≤ (‖c₂ - c₁‖ + r₁ + r₂) / 2 - ‖c₂ - c₁‖ := by linarith
    have h3 : 0 ≤ (‖c₂ - c₁‖ + r₁ + r₂) / 2 - r₁ := by
      have := (abs_le.mp hlow).2
      linarith
    have h4 : 0 ≤ (‖c₂ - c₁‖ + r₁ + r₂) / 2 - r₂ := by
      have := (abs_le.mp hlow).1
      linarith
    positivity
  have hr_nonneg : 0 ≤ r := by
    dsimp [r, twoSphereRadius]
    positivity
  have hr_sq : r ^ 2 = r₁ ^ 2 - ‖c - c₁‖ ^ 2 := by
    have hheron := heron_identity ‖c₂ - c₁‖ r₁ r₂ ha_pos.ne'
    have hr_sq1 : r ^ 2 = 4 * (((‖c₂ - c₁‖ + r₁ + r₂) / 2) *
        ((‖c₂ - c₁‖ + r₁ + r₂) / 2 - ‖c₂ - c₁‖) *
        ((‖c₂ - c₁‖ + r₁ + r₂) / 2 - r₁) *
        ((‖c₂ - c₁‖ + r₁ + r₂) / 2 - r₂)) / ‖c₂ - c₁‖ ^ 2 := by
      dsimp [r, twoSphereRadius]
      rw [div_pow, mul_pow, Real.sq_sqrt hs_nonneg]
      ring
    have hnorm_c : ‖c - c₁‖ ^ 2 = t ^ 2 * ‖c₂ - c₁‖ ^ 2 := by
      rw [hc_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hr_sq1, hheron, hnorm_c]
  have hinner_c : 2 * @inner ℝ _ _ (c₂ - c₁) (c - c₁) = ‖c₂ - c₁‖ ^ 2 + r₁ ^ 2 - r₂ ^ 2 := by
    rw [hc_sub, inner_smul_right, real_inner_self_eq_norm_sq]
    dsimp [t]
    field_simp [ha_pos.ne']
    ring
  ext x
  dsimp only [H]
  simp only [Set.mem_inter_iff, Metric.mem_sphere, AffineSubspace.mem_coe, AffineSubspace.mem_mk',
    vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hpyth : @inner ℝ _ _ (c₂ - c₁) (x - c) = 0 →
      ‖x - c₁‖ ^ 2 = ‖x - c‖ ^ 2 + ‖c - c₁‖ ^ 2 := by
    intro horth
    have hxc : x - c₁ = (x - c) + (c - c₁) := by abel
    rw [hxc, norm_add_sq_real, hc_sub, inner_smul_right, real_inner_comm (c₂ - c₁) (x - c), horth,
      mul_zero, mul_zero, add_zero]
  constructor
  · rintro ⟨hx₁, hx₂⟩
    have hrad := (sphere_radical_iff c₁ c₂ x hr₂ hx₁).mp hx₂
    have horth : @inner ℝ _ _ (c₂ - c₁) (x - c) = 0 := by
      have hlin : @inner ℝ _ _ (c₂ - c₁) (x - c) =
          @inner ℝ _ _ (c₂ - c₁) (x - c₁) - @inner ℝ _ _ (c₂ - c₁) (c - c₁) := by
        have : x - c = (x - c₁) - (c - c₁) := by abel
        rw [this, inner_sub_right]
      linarith
    refine ⟨?_, horth⟩
    rw [dist_eq_norm] at hx₁ ⊢
    have hsq := hpyth horth
    nlinarith [norm_nonneg (x - c), hr_nonneg, hsq, hr_sq, hx₁]
  · rintro ⟨hxr, horth⟩
    rw [dist_eq_norm] at hxr
    have hsq := hpyth horth
    have hx₁ : dist x c₁ = r₁ := by
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (x - c₁), hr₁, hsq, hr_sq, hxr]
    refine ⟨hx₁, ?_⟩
    rw [sphere_radical_iff c₁ c₂ x hr₂ hx₁]
    have hlin : @inner ℝ _ _ (c₂ - c₁) (x - c) =
        @inner ℝ _ _ (c₂ - c₁) (x - c₁) - @inner ℝ _ _ (c₂ - c₁) (c - c₁) := by
      have : x - c = (x - c₁) - (c - c₁) := by abel
      rw [this, inner_sub_right]
    linarith

/-- **Lemma 5 (uniqueness of center and radius)** (`two-disk border poles`, `main.tex:163-202`):
If `∂D₁ ∩ ∂D₂` is a `(d - 1)`-sphere `S(c; r) ∩ L` in `ℝ^d` (`d ≥ 2`) with center `c ∈ L`,
positive radius `r > 0`, and hyperplane `L` (`dim L = d - 1`), then `c` and `r` are given by the
explicit formulas `twoSphereCenter` and `twoSphereRadius`. -/
theorem twoSphere_center_and_radius_eq {d : ℕ} (hd : 2 ≤ d)
    (c₁ c₂ c : Euc d) (r₁ r₂ r : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : 0 < r)
    (L : AffineSubspace ℝ (Euc d)) (hcL : c ∈ L) (hdim : Module.finrank ℝ L.direction = d - 1)
    (hS : Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ = Metric.sphere c r ∩ (L : Set (Euc d))) :
    c = twoSphereCenter c₁ c₂ r₁ r₂ ∧ r = twoSphereRadius c₁ c₂ r₁ r₂ := by
  have hpos_dim : 0 < Module.finrank ℝ L.direction := by omega
  have hne_bot : L.direction ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos_dim
    omega
  obtain ⟨u₀, hu₀L, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let u : Euc d := ‖u₀‖⁻¹ • u₀
  have huL : u ∈ L.direction := L.direction.smul_mem _ hu₀L
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀_ne)]
  have hmem_pm : ∀ v ∈ L.direction, ‖v‖ = 1 →
      c + r • v ∈ Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ ∧
      c - r • v ∈ Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₂ := by
    intro v hvL hv_norm
    rw [hS]
    constructor
    · refine ⟨?_, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr.le, hv_norm, mul_one]
      · rw [AffineSubspace.mem_coe]
        have hadd : c + r • v = (r • v) +ᵥ c := by simp [vadd_eq_add, add_comm]
        rw [hadd, AffineSubspace.vadd_mem_iff_mem_direction _ hcL]
        exact L.direction.smul_mem r hvL
    · refine ⟨?_, ?_⟩
      · rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hr.le, hv_norm, mul_one]
      · rw [AffineSubspace.mem_coe]
        have hsub : c - r • v = ((-r) • v) +ᵥ c := by
          simp [vadd_eq_add, sub_eq_add_neg, add_comm]
        rw [hsub, AffineSubspace.vadd_mem_iff_mem_direction _ hcL]
        exact L.direction.smul_mem (-r) hvL
  have hne : c₁ ≠ c₂ := by
    intro heq
    subst heq
    by_cases hr_eq : r₁ = r₂
    · subst hr_eq
      have hsubL : Metric.sphere c₁ r₁ ⊆ (L : Set (Euc d)) := by
        intro x hx
        have hx' : x ∈ Metric.sphere c₁ r₁ ∩ Metric.sphere c₁ r₁ := ⟨hx, hx⟩
        rw [hS] at hx'
        exact hx'.2
      have htop : L.direction = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx_sum : x = ∑ k : Fin d, x k • stdBasis d k := by
          ext i
          simp [Finset.sum_apply]
        rw [hx_sum]
        refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
        have hp : c₁ + r₁ • stdBasis d k ∈ (L : Set (Euc d)) := by
          apply hsubL
          rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hr₁.le, norm_stdBasis, mul_one]
        have hm : c₁ - r₁ • stdBasis d k ∈ (L : Set (Euc d)) := by
          apply hsubL
          rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg hr₁.le, norm_stdBasis, mul_one]
        have hdiff : (c₁ + r₁ • stdBasis d k) -ᵥ (c₁ - r₁ • stdBasis d k) ∈ L.direction :=
          AffineSubspace.vsub_mem_direction hp hm
        have h2 : (c₁ + r₁ • stdBasis d k) -ᵥ (c₁ - r₁ • stdBasis d k) =
            (2 * r₁) • stdBasis d k := by
          rw [vsub_eq_sub]
          module
        rw [h2] at hdiff
        have hinv := L.direction.smul_mem (2 * r₁)⁻¹ hdiff
        rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at hinv
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hdim
      omega
    · have hpt := (hmem_pm u huL hu_norm).1
      simp only [Set.mem_inter_iff, Metric.mem_sphere] at hpt
      exact hr_eq (hpt.1.symm.trans hpt.2)
  have horth_diff : ∀ v ∈ L.direction,
      @inner ℝ _ _ (c - c₁) v = 0 ∧ @inner ℝ _ _ (c - c₂) v = 0 := by
    intro v hvL
    by_cases hv0 : v = 0
    · simp [hv0]
    · let vn : Euc d := ‖v‖⁻¹ • v
      have hvnL : vn ∈ L.direction := L.direction.smul_mem _ hvL
      have hvn_norm : ‖vn‖ = 1 := by
        dsimp [vn]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      obtain ⟨⟨hp₁, hp₂⟩, ⟨hm₁, hm₂⟩⟩ := hmem_pm vn hvnL hvn_norm
      rw [Metric.mem_sphere, dist_eq_norm] at hp₁ hp₂ hm₁ hm₂
      have hsq1p : ‖(c - c₁) + r • vn‖ ^ 2 = r₁ ^ 2 := by
        have : (c - c₁) + r • vn = c + r • vn - c₁ := by abel
        rw [this, hp₁]
      have hsq1m : ‖(c - c₁) - r • vn‖ ^ 2 = r₁ ^ 2 := by
        have : (c - c₁) - r • vn = c - r • vn - c₁ := by abel
        rw [this, hm₁]
      have hsq2p : ‖(c - c₂) + r • vn‖ ^ 2 = r₂ ^ 2 := by
        have : (c - c₂) + r • vn = c + r • vn - c₂ := by abel
        rw [this, hp₂]
      have hsq2m : ‖(c - c₂) - r • vn‖ ^ 2 = r₂ ^ 2 := by
        have : (c - c₂) - r • vn = c - r • vn - c₂ := by abel
        rw [this, hm₂]
      rw [norm_add_sq_real] at hsq1p hsq2p
      rw [norm_sub_sq_real] at hsq1m hsq2m
      have hi1 : @inner ℝ _ _ (c - c₁) vn = 0 := by
        rw [inner_smul_right] at hsq1p hsq1m
        nlinarith
      have hi2 : @inner ℝ _ _ (c - c₂) vn = 0 := by
        rw [inner_smul_right] at hsq2p hsq2m
        nlinarith
      have hv_eq : v = ‖v‖ • vn := by
        dsimp [vn]
        rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), one_smul]
      constructor
      · conv_lhs => rw [hv_eq]
        rw [inner_smul_right, hi1, mul_zero]
      · conv_lhs => rw [hv_eq]
        rw [inner_smul_right, hi2, mul_zero]
  have hspan_orth : ℝ ∙ (c₂ - c₁) = L.directionᗮ := by
    have hle : ℝ ∙ (c₂ - c₁) ≤ L.directionᗮ := by
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
      intro v hv
      have h := horth_diff v hv
      have hsub : c₂ - c₁ = (c - c₁) - (c - c₂) := by abel
      rw [real_inner_comm, hsub, inner_sub_left, h.1, h.2, sub_self]
    have hdim_orth : Module.finrank ℝ L.directionᗮ = 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal L.direction
      rw [hdim, finrank_euclideanSpace_fin] at hsum
      omega
    have hdim_span : Module.finrank ℝ (ℝ ∙ (c₂ - c₁)) = 1 :=
      finrank_span_singleton (sub_ne_zero.mpr hne.symm)
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_span, hdim_orth])
  have hc_in_span : c - c₁ ∈ ℝ ∙ (c₂ - c₁) := by
    rw [hspan_orth, Submodule.mem_orthogonal]
    intro v hv
    rw [real_inner_comm]
    exact (horth_diff v hv).1
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hc_in_span
  have hc_eq_t : c - c₁ = t • (c₂ - c₁) := ht.symm
  obtain ⟨⟨hp₁, hp₂⟩, _⟩ := hmem_pm u huL hu_norm
  rw [Metric.mem_sphere, dist_eq_norm] at hp₁ hp₂
  have hr1_eq : ‖c - c₁‖ ^ 2 + r ^ 2 = r₁ ^ 2 := by
    have h1 : (c - c₁) + r • u = c + r • u - c₁ := by abel
    have h2 : ‖(c - c₁) + r • u‖ ^ 2 = r₁ ^ 2 := by rw [h1, hp₁]
    rw [norm_add_sq_real, inner_smul_right, (horth_diff u huL).1, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_of_nonneg hr.le, hu_norm, mul_one] at h2
    exact h2
  have hr2_eq : ‖c - c₂‖ ^ 2 + r ^ 2 = r₂ ^ 2 := by
    have h1 : (c - c₂) + r • u = c + r • u - c₂ := by abel
    have h2 : ‖(c - c₂) + r • u‖ ^ 2 = r₂ ^ 2 := by rw [h1, hp₂]
    rw [norm_add_sq_real, inner_smul_right, (horth_diff u huL).2, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_of_nonneg hr.le, hu_norm, mul_one] at h2
    exact h2
  have ha_pos : 0 < ‖c₂ - c₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hc2_eq : c - c₂ = (t - 1) • (c₂ - c₁) := by
    have : c - c₂ = (c - c₁) - (c₂ - c₁) := by abel
    rw [this, hc_eq_t]
    module
  have hn1 : ‖c - c₁‖ ^ 2 = t ^ 2 * ‖c₂ - c₁‖ ^ 2 := by
    rw [hc_eq_t, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hn2 : ‖c - c₂‖ ^ 2 = (t - 1) ^ 2 * ‖c₂ - c₁‖ ^ 2 := by
    rw [hc2_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have ht_val : t = (1 + (r₁ ^ 2 - r₂ ^ 2) / ‖c₂ - c₁‖ ^ 2) / 2 := by
    have hdiff : (2 * t - 1) * ‖c₂ - c₁‖ ^ 2 = r₁ ^ 2 - r₂ ^ 2 := by
      have h1 : ‖c - c₁‖ ^ 2 - ‖c - c₂‖ ^ 2 = r₁ ^ 2 - r₂ ^ 2 := by linarith
      rw [hn1, hn2] at h1
      linarith
    have ha2 : ‖c₂ - c₁‖ ^ 2 ≠ 0 := by positivity
    field_simp [ha2]
    linarith
  have hc_final : c = twoSphereCenter c₁ c₂ r₁ r₂ := by
    have hsub := twoSphereCenter_sub_left c₁ c₂ r₁ r₂ hne
    rw [← ht_val, ← hc_eq_t] at hsub
    exact sub_left_inj.mp hsub.symm
  refine ⟨hc_final, ?_⟩
  let a : ℝ := ‖c₂ - c₁‖
  let s : ℝ := (a + r₁ + r₂) / 2
  let P : ℝ := s * (s - a) * (s - r₁) * (s - r₂)
  have hheron : 4 * P / a ^ 2 = r₁ ^ 2 - t ^ 2 * a ^ 2 := by
    rw [ht_val]
    exact heron_identity a r₁ r₂ ha_pos.ne'
  have hr_sq_eq1 : r ^ 2 = r₁ ^ 2 - t ^ 2 * a ^ 2 := by
    have : ‖c - c₁‖ ^ 2 = t ^ 2 * a ^ 2 := hn1
    linarith
  have hP_nonneg : 0 ≤ P := by
    have h1 : 0 ≤ 4 * P / a ^ 2 := by rw [hheron, ← hr_sq_eq1]; exact sq_nonneg r
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha_pos
    have h2 : 0 ≤ 4 * P :=
      (div_nonneg_iff.mp h1).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le.mpr ha2))
    linarith
  have hr_rhs_nonneg : 0 ≤ twoSphereRadius c₁ c₂ r₁ r₂ := by
    dsimp [twoSphereRadius]
    positivity
  have hr_sq_eq : (twoSphereRadius c₁ c₂ r₁ r₂) ^ 2 = r ^ 2 := by
    have hdef : twoSphereRadius c₁ c₂ r₁ r₂ = 2 * Real.sqrt P / a := rfl
    rw [hdef, div_pow, mul_pow, Real.sq_sqrt hP_nonneg]
    have h4 : (2 : ℝ) ^ 2 * P / a ^ 2 = 4 * P / a ^ 2 := by ring
    rw [h4, hheron, hr_sq_eq1]
  have hdiff_sq : (r - twoSphereRadius c₁ c₂ r₁ r₂) * (r + twoSphereRadius c₁ c₂ r₁ r₂) = 0 := by
    linarith
  rcases mul_eq_zero.mp hdiff_sq with hsub0 | hadd0
  · linarith
  · linarith

/-- Literal pole-offset vector printed in Lemma 6 (`main.tex:209-214`), using
`+|π_i(c₂ - c₁) π_q(c₂ - c₁)|` for `i ≠ q`. -/
public noncomputable def twoSpherePolePaperOffset {d : ℕ} (c₁ c₂ : Euc d) (r : ℝ) (q : Fin d) :
    Euc d :=
  WithLp.toLp 2 fun i : Fin d ↦
    if i = q then
      r * Real.sqrt (‖c₂ - c₁‖ ^ 2 - (c₂ q - c₁ q) ^ 2) / ‖c₂ - c₁‖
    else
      r * |(c₂ i - c₁ i) * (c₂ q - c₁ q)| /
        (‖c₂ - c₁‖ * Real.sqrt (‖c₂ - c₁‖ ^ 2 - (c₂ q - c₁ q) ^ 2))

/-- Corrected pole-offset vector for Lemma 6 (`main.tex:209-214`), restoring the sign
`-(c₂ i - c₁ i) * (c₂ q - c₁ q)` for `i ≠ q`. -/
public noncomputable def twoSpherePoleOffset {d : ℕ} (c₁ c₂ : Euc d) (r : ℝ) (q : Fin d) :
    Euc d :=
  WithLp.toLp 2 fun i : Fin d ↦
    if i = q then
      r * Real.sqrt (‖c₂ - c₁‖ ^ 2 - (c₂ q - c₁ q) ^ 2) / ‖c₂ - c₁‖
    else
      -(r * ((c₂ i - c₁ i) * (c₂ q - c₁ q))) /
        (‖c₂ - c₁‖ * Real.sqrt (‖c₂ - c₁‖ ^ 2 - (c₂ q - c₁ q) ^ 2))

/-- **Counterexample to the literal Lemma 6 formula** (`Lemma:poles of two spheres`,
`main.tex:209-214`): for `c₁ = (-1/2, -1/2)`, `c₂ = (1/2, 1/2)`, `r₁ = r₂ = √(3/2)` in `ℝ²`,
`∂D₁ ∩ ∂D₂` is a `(2 - 1)`-sphere of center `(0, 0)` and radius `1`, yet `c + x` from the printed
`+|π_i(c₂ - c₁) π_q(c₂ - c₁)|` formula does not lie in `∂D₁ ∩ ∂D₂` (hence is not an `e₁`-pole). -/
theorem twoSphere_poles_paper_formula_counterexample :
    let c₁ : Euc 2 := !₂[-1 / 2, -1 / 2]
    let c₂ : Euc 2 := !₂[1 / 2, 1 / 2]
    let r₁ : ℝ := Real.sqrt (3 / 2)
    let c : Euc 2 := twoSphereCenter c₁ c₂ r₁ r₁
    let r : ℝ := twoSphereRadius c₁ c₂ r₁ r₁
    0 < r₁ ∧
    c = 0 ∧
    r = 1 ∧
    Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₁ =
      Metric.sphere c r ∩ (AffineSubspace.mk' c (ℝ ∙ (c₂ - c₁))ᗮ : Set (Euc 2)) ∧
    ¬ IsNorthPole 0 (Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₁)
        (c + twoSpherePolePaperOffset c₁ c₂ r 0) := by
  intro c₁ c₂ r₁ c r
  have hr₁ : 0 < r₁ := Real.sqrt_pos.mpr (by norm_num)
  have hdiff : c₂ - c₁ = !₂[1, 1] := by
    ext i
    fin_cases i <;> simp [c₁, c₂] <;> norm_num
  have hnorm_sq : ‖c₂ - c₁‖ ^ 2 = 2 := by
    rw [hdiff, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have hnorm : ‖c₂ - c₁‖ = Real.sqrt 2 := by
    have h0 : 0 ≤ ‖c₂ - c₁‖ := norm_nonneg _
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hc_zero : c = 0 := by
    ext i
    dsimp [c, twoSphereCenter]
    fin_cases i <;> simp [c₁, c₂] <;> norm_num
  have hr_one : r = 1 := by
    dsimp [r, twoSphereRadius]
    rw [hnorm]
    have hprod : ((Real.sqrt 2 + r₁ + r₁) / 2) *
        ((Real.sqrt 2 + r₁ + r₁) / 2 - Real.sqrt 2) *
        ((Real.sqrt 2 + r₁ + r₁) / 2 - r₁) *
        ((Real.sqrt 2 + r₁ + r₁) / 2 - r₁) = 1 / 2 := by
      have h1 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2 : r₁ ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hprod]
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hhalf : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
      rw [← Real.sqrt_mul (by norm_num)]
      norm_num
    field_simp [hsq2.ne']
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hS : Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₁ =
      Metric.sphere c r ∩ (AffineSubspace.mk' c (ℝ ∙ (c₂ - c₁))ᗮ : Set (Euc 2)) := by
    apply twoSphere_inter_eq c₁ c₂ r₁ r₁ hr₁ hr₁
    · intro h
      have h0 : c₂ 0 - c₁ 0 = 0 := by simp [h]
      have h1 : (c₂ - c₁) 0 = 1 := by simp [hdiff]
      simp only [PiLp.sub_apply] at h1
      linarith
    · simp
    · rw [hnorm]
      have h1 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2 : r₁ ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 2, hr₁]
  refine ⟨hr₁, hc_zero, hr_one, hS, ?_⟩
  intro hnp
  have hmem := ((isNorthPole_iff _ _ _).mp hnp).1
  rw [hS, hc_zero, zero_add, hr_one] at hmem
  have horth : @inner ℝ _ _ (c₂ - c₁) (twoSpherePolePaperOffset c₁ c₂ 1 0) = 0 := by
    have h2 := hmem.2
    simpa [AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_orthogonal_singleton_iff_inner_right] using h2
  have hval : @inner ℝ _ _ (c₂ - c₁) (twoSpherePolePaperOffset c₁ c₂ 1 0) = Real.sqrt 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have h0 : (c₂ - c₁) 0 = 1 := by simp [hdiff]
    have h1 : (c₂ - c₁) 1 = 1 := by simp [hdiff]
    have hc0 : c₂ 0 - c₁ 0 = 1 := by simpa [PiLp.sub_apply] using h0
    have hc1 : c₂ 1 - c₁ 1 = 1 := by simpa [PiLp.sub_apply] using h1
    simp only [star_trivial, twoSpherePolePaperOffset, Fin.isValue, ↓reduceIte,
      show (1 : Fin 2) ≠ 0 by decide, h0, h1, hc0, hc1, hnorm]
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hsq2.ne']
    norm_num
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- **Counterexample to the omitted non-parallelism hypothesis in Lemma 6** (`main.tex:207-214`):
when `c₂ - c₁ ∥ e₁` (`c₁ = (0, 0)`, `c₂ = (2, 0)`, `r₁ = r₂ = √2`), the denominator
`√(‖c₂ - c₁‖² - π₁(c₂ - c₁)²)` vanishes and every point of `∂D₁ ∩ ∂D₂ = {(1, 1), (1, -1)}` is both
an `e₁`-north pole and an `e₁`-south pole, whereas the printed formula evaluates (under totalized
division) to `c = (1, 0) ∉ ∂D₁ ∩ ∂D₂`. -/
theorem twoSphere_poles_parallel_normal_degenerate :
    let c₁ : Euc 2 := !₂[0, 0]
    let c₂ : Euc 2 := !₂[2, 0]
    let r₁ : ℝ := Real.sqrt 2
    let c : Euc 2 := twoSphereCenter c₁ c₂ r₁ r₁
    let r : ℝ := twoSphereRadius c₁ c₂ r₁ r₁
    ‖c₂ - c₁‖ ^ 2 - (c₂ 0 - c₁ 0) ^ 2 = 0 ∧
    c + twoSpherePolePaperOffset c₁ c₂ r 0 ∉ Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₁ ∧
    (!₂[1, 1] : Euc 2) ∈ Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₁ ∧
    (!₂[1, -1] : Euc 2) ∈ Metric.sphere c₁ r₁ ∩ Metric.sphere c₂ r₁ := by
  intro c₁ c₂ r₁ c r
  have hdiff : c₂ - c₁ = !₂[2, 0] := by
    ext i
    fin_cases i <;> simp [c₁, c₂]
  have hnorm_sq : ‖c₂ - c₁‖ ^ 2 = 4 := by
    rw [hdiff, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
    norm_num
  have hdeg : ‖c₂ - c₁‖ ^ 2 - (c₂ 0 - c₁ 0) ^ 2 = 0 := by
    rw [hnorm_sq]
    simp [c₁, c₂]
    norm_num
  have hc : c = !₂[1, 0] := by
    ext i
    dsimp [c, twoSphereCenter]
    fin_cases i <;> simp [c₁, c₂]
  have hoff : twoSpherePolePaperOffset c₁ c₂ r 0 = 0 := by
    ext i
    dsimp [twoSpherePolePaperOffset]
    rw [hdeg, Real.sqrt_zero]
    split_ifs <;> simp
  refine ⟨hdeg, ?_, ?_, ?_⟩
  · rw [hoff, add_zero, hc]
    intro hmem
    have h1 := hmem.1
    rw [Metric.mem_sphere, dist_eq_norm] at h1
    have hnorm1 : ‖(!₂[1, 0] : Euc 2) - c₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [c₁, Fin.sum_univ_two]
    have hsq : r₁ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [h1] at hnorm1
    linarith
  · simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_eq_norm]
    constructor
    · have h1 : ‖(!₂[1, 1] : Euc 2) - c₁‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [c₁, Fin.sum_univ_two]
        norm_num
      nlinarith [norm_nonneg ((!₂[1, 1] : Euc 2) - c₁),
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    · have h2 : ‖(!₂[1, 1] : Euc 2) - c₂‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [c₂, Fin.sum_univ_two]
        norm_num
      nlinarith [norm_nonneg ((!₂[1, 1] : Euc 2) - c₂),
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  · simp only [Set.mem_inter_iff, Metric.mem_sphere, dist_eq_norm]
    constructor
    · have h1 : ‖(!₂[1, -1] : Euc 2) - c₁‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [c₁, Fin.sum_univ_two]
        norm_num
      nlinarith [norm_nonneg ((!₂[1, -1] : Euc 2) - c₁),
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    · have h2 : ‖(!₂[1, -1] : Euc 2) - c₂‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [c₂, Fin.sum_univ_two]
        norm_num
      nlinarith [norm_nonneg ((!₂[1, -1] : Euc 2) - c₂),
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- **Repaired Lemma 6 (non-degenerate case)** (`Lemma:poles of two spheres`, `main.tex:205-271`):
When `∂D₁ ∩ ∂D₂ = Metric.sphere c r ∩ (c + (ℝ ∙ (c₂ - c₁))ᗮ)` with `r > 0` and
`c₂ - c₁` is not parallel to `e_q` (i.e., `(c₂ q - c₁ q)² < ‖c₂ - c₁‖²`), the unique `e_q`-north
pole and `e_q`-south pole of `∂D₁ ∩ ∂D₂` are `c + twoSpherePoleOffset c₁ c₂ r q` and
`c - twoSpherePoleOffset c₁ c₂ r q`. -/
theorem twoSphere_poles_eq {d : ℕ} (c₁ c₂ c : Euc d) (r : ℝ) (hr : 0 < r) (q : Fin d)
    (hnonpar : (c₂ q - c₁ q) ^ 2 < ‖c₂ - c₁‖ ^ 2) :
    let S : Set (Euc d) :=
      Metric.sphere c r ∩ (AffineSubspace.mk' c (ℝ ∙ (c₂ - c₁))ᗮ : Set (Euc d))
    (∀ x : Euc d, IsNorthPole q S x ↔ x = c + twoSpherePoleOffset c₁ c₂ r q) ∧
    (∀ x : Euc d, IsSouthPole q S x ↔ x = c - twoSpherePoleOffset c₁ c₂ r q) := by
  intro S
  let N : Euc d := c₂ - c₁
  have hN_sq_pos : 0 < ‖N‖ ^ 2 := lt_of_le_of_lt (sq_nonneg _) hnonpar
  have hN_pos : 0 < ‖N‖ := by nlinarith [norm_nonneg N]
  have hD_pos : 0 < ‖N‖ ^ 2 - (N q) ^ 2 := by simpa [N] using sub_pos.mpr hnonpar
  let v : Euc d := stdBasis d q - (N q / ‖N‖ ^ 2) • N
  have hv_orth : @inner ℝ _ _ N v = 0 := by
    dsimp [v]
    rw [inner_sub_right, inner_smul_right, inner_stdBasis_right, real_inner_self_eq_norm_sq]
    field_simp [hN_pos.ne']
    ring
  have hv_norm_sq : ‖v‖ ^ 2 = (‖N‖ ^ 2 - (N q) ^ 2) / ‖N‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 : @inner ℝ _ _ v v = @inner ℝ _ _ (stdBasis d q) v := by
      conv_lhs => rw [show v = stdBasis d q - (N q / ‖N‖ ^ 2) • N from rfl]
      rw [inner_sub_left, inner_smul_left, hv_orth, mul_zero, sub_zero]
    rw [h1, inner_stdBasis_left]
    simp only [v, PiLp.sub_apply, stdBasis_apply, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
    field_simp [hN_pos.ne']
  have hv_norm : ‖v‖ = Real.sqrt (‖N‖ ^ 2 - (N q) ^ 2) / ‖N‖ := by
    have h0 : 0 ≤ Real.sqrt (‖N‖ ^ 2 - (N q) ^ 2) / ‖N‖ := by positivity
    have hsq : (Real.sqrt (‖N‖ ^ 2 - (N q) ^ 2) / ‖N‖) ^ 2 = ‖v‖ ^ 2 := by
      rw [div_pow, Real.sq_sqrt hD_pos.le, hv_norm_sq]
    nlinarith [norm_nonneg v]
  have hv_pos : 0 < ‖v‖ := by
    rw [hv_norm]
    exact div_pos (Real.sqrt_pos.mpr hD_pos) hN_pos
  have hoff_eq : twoSpherePoleOffset c₁ c₂ r q = (r / ‖v‖) • v := by
    ext i
    dsimp [twoSpherePoleOffset]
    rw [hv_norm]
    have hsqD : 0 < Real.sqrt (‖N‖ ^ 2 - (N q) ^ 2) := Real.sqrt_pos.mpr hD_pos
    split_ifs with hi
    · subst hi
      simp only [v, PiLp.sub_apply, stdBasis_apply, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, N]
      have hsq : Real.sqrt (‖c₂ - c₁‖ ^ 2 - (c₂ i - c₁ i) ^ 2) ^ 2 =
          ‖c₂ - c₁‖ ^ 2 - (c₂ i - c₁ i) ^ 2 := Real.sq_sqrt hD_pos.le
      have hnum : r * Real.sqrt (‖c₂ - c₁‖ ^ 2 - (c₂ i - c₁ i) ^ 2) / ‖c₂ - c₁‖ *
          (Real.sqrt (‖c₂ - c₁‖ ^ 2 - (c₂ i - c₁ i) ^ 2) / ‖c₂ - c₁‖) =
          r * (1 - (c₂ i - c₁ i) / ‖c₂ - c₁‖ ^ 2 * (c₂ i - c₁ i)) := by
        have h1 : r * Real.sqrt (‖c₂ - c₁‖ ^ 2 - (c₂ i - c₁ i) ^ 2) / ‖c₂ - c₁‖ *
            (Real.sqrt (‖c₂ - c₁‖ ^ 2 - (c₂ i - c₁ i) ^ 2) / ‖c₂ - c₁‖) =
            r * Real.sqrt (‖c₂ - c₁‖ ^ 2 - (c₂ i - c₁ i) ^ 2) ^ 2 / ‖c₂ - c₁‖ ^ 2 := by ring
        rw [h1, hsq]
        have hNne : ‖c₂ - c₁‖ ≠ 0 := hN_pos.ne'
        field_simp [hNne]
      have hv_ne : Real.sqrt (‖c₂ - c₁‖ ^ 2 - (c₂ i - c₁ i) ^ 2) / ‖c₂ - c₁‖ ≠ 0 :=
        div_ne_zero hsqD.ne' hN_pos.ne'
      rw [div_mul_eq_mul_div, eq_div_iff hv_ne]
      exact hnum
    · simp only [v, PiLp.sub_apply, stdBasis_apply, hi, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
        zero_sub, N]
      field_simp [hN_pos.ne', hsqD.ne']
  have hv_inner_eq : ∀ y : Euc d, @inner ℝ _ _ N y = 0 → y q = @inner ℝ _ _ y v := by
    intro y hy
    dsimp [v]
    rw [inner_sub_right, inner_smul_right, inner_stdBasis_right, real_inner_comm N y, hy,
      mul_zero, sub_zero]
  have hS_iff : ∀ x : Euc d, x ∈ S ↔ ‖x - c‖ = r ∧ @inner ℝ _ _ N (x - c) = 0 := by
    intro x
    simp [S, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_orthogonal_singleton_iff_inner_right, N]
  have hplus_mem : c + (r / ‖v‖) • v ∈ S := by
    rw [hS_iff]
    refine ⟨?_, ?_⟩
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hv_pos.le),
        div_mul_cancel₀ r hv_pos.ne']
    · rw [add_sub_cancel_left, inner_smul_right, hv_orth, mul_zero]
  have hminus_mem : c - (r / ‖v‖) • v ∈ S := by
    rw [hS_iff]
    refine ⟨?_, ?_⟩
    · rw [sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (div_nonneg hr.le hv_pos.le), div_mul_cancel₀ r hv_pos.ne']
    · rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, hv_orth, mul_zero, neg_zero]
  have hplus_q : (c + (r / ‖v‖) • v) q = c q + r * ‖v‖ := by
    have h1 : ((r / ‖v‖) • v) q = @inner ℝ _ _ ((r / ‖v‖) • v) v :=
      hv_inner_eq _ (by rw [inner_smul_right, hv_orth, mul_zero])
    rw [PiLp.add_apply, h1, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [hv_pos.ne']
  have hminus_q : (c - (r / ‖v‖) • v) q = c q - r * ‖v‖ := by
    have h1 : ((r / ‖v‖) • v) q = @inner ℝ _ _ ((r / ‖v‖) • v) v :=
      hv_inner_eq _ (by rw [inner_smul_right, hv_orth, mul_zero])
    rw [PiLp.sub_apply, h1, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp [hv_pos.ne']
  have hbound : ∀ y ∈ S, c q - r * ‖v‖ ≤ y q ∧ y q ≤ c q + r * ‖v‖ := by
    intro y hy
    obtain ⟨hyn, hyo⟩ := (hS_iff y).mp hy
    have hyq : y q - c q = @inner ℝ _ _ (y - c) v := by
      simpa [PiLp.sub_apply] using hv_inner_eq (y - c) hyo
    have hcs := abs_real_inner_le_norm (y - c) v
    rw [hyn] at hcs
    have habs := abs_le.mp hcs
    constructor <;> linarith
  rw [hoff_eq]
  constructor
  · intro x
    rw [isNorthPole_iff]
    constructor
    · rintro ⟨hxS, hmax⟩
      obtain ⟨hxn, hxo⟩ := (hS_iff x).mp hxS
      have hge : (c + (r / ‖v‖) • v) q ≤ x q := hmax _ hplus_mem
      have hle : x q ≤ c q + r * ‖v‖ := (hbound x hxS).2
      have hxq : x q - c q = r * ‖v‖ := by linarith [hplus_q]
      have hinner : @inner ℝ _ _ (x - c) v = r * ‖v‖ := by
        rw [← hv_inner_eq (x - c) hxo]
        simpa [PiLp.sub_apply] using hxq
      have hsq0 : ‖(x - c) - (r / ‖v‖) • v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hxn, inner_smul_right, hinner, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr.le hv_pos.le), div_mul_cancel₀ r hv_pos.ne']
        field_simp [hv_pos.ne']
        ring
      have hzero : (x - c) - (r / ‖v‖) • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hzero)
    · rintro rfl
      refine ⟨hplus_mem, fun y hy ↦ ?_⟩
      rw [hplus_q]
      exact (hbound y hy).2
  · intro x
    rw [isSouthPole_iff]
    constructor
    · rintro ⟨hxS, hmin⟩
      obtain ⟨hxn, hxo⟩ := (hS_iff x).mp hxS
      have hle : x q ≤ (c - (r / ‖v‖) • v) q := hmin _ hminus_mem
      have hge : c q - r * ‖v‖ ≤ x q := (hbound x hxS).1
      have hxq : x q - c q = -(r * ‖v‖) := by linarith [hminus_q]
      have hinner : @inner ℝ _ _ (x - c) v = -(r * ‖v‖) := by
        rw [← hv_inner_eq (x - c) hxo]
        simpa [PiLp.sub_apply] using hxq
      have hsq0 : ‖(x - c) + (r / ‖v‖) • v‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hxn, inner_smul_right, hinner, norm_smul,
          Real.norm_of_nonneg (div_nonneg hr.le hv_pos.le), div_mul_cancel₀ r hv_pos.ne']
        field_simp [hv_pos.ne']
        ring
      have hzero : (x - c) + (r / ‖v‖) • v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hsub : x - c = -((r / ‖v‖) • v) := eq_neg_of_add_eq_zero_left hzero
      rw [sub_eq_add_neg, ← hsub]
      abel
    · rintro rfl
      refine ⟨hminus_mem, fun y hy ↦ ?_⟩
      rw [hminus_q]
      exact (hbound y hy).1

/-- **Degenerate companion to Lemma 6** (`main.tex:133, 205-216`): When `c₂ - c₁` is parallel to
`e_q` (and `c₁ ≠ c₂`), the `q`-th coordinate is constant on the radical hyperplane
`c + (ℝ ∙ (c₂ - c₁))ᗮ`, so every point of `S` is both an `e_q`-north pole and an `e_q`-south
pole. -/
theorem twoSphere_poles_of_parallel {d : ℕ} (c₁ c₂ c : Euc d) (r : ℝ) (hne : c₁ ≠ c₂)
    (q : Fin d) (hpar : (c₂ q - c₁ q) ^ 2 = ‖c₂ - c₁‖ ^ 2) :
    let S : Set (Euc d) :=
      Metric.sphere c r ∩ (AffineSubspace.mk' c (ℝ ∙ (c₂ - c₁))ᗮ : Set (Euc d))
    ∀ x ∈ S, IsNorthPole q S x ∧ IsSouthPole q S x := by
  intro S x hx
  let N : Euc d := c₂ - c₁
  have hNq_ne : N q ≠ 0 := by
    intro h0
    have hnorm0 : ‖N‖ ^ 2 = 0 := by
      have : (c₂ q - c₁ q) ^ 2 = 0 := by simpa [N] using h0
      linarith
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))).symm
  have hN_eq : N = (N q) • stdBasis d q := by
    have hsum : ∑ i : Fin d, (N i) ^ 2 = (N q) ^ 2 := by
      have hsq := EuclideanSpace.norm_sq_eq N
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      simpa [N] using hsq.symm.trans hpar.symm
    have hother : ∀ i : Fin d, i ≠ q → N i = 0 := by
      intro i hi
      have hle : (N i) ^ 2 + (N q) ^ 2 ≤ ∑ j : Fin d, (N j) ^ 2 := by
        have hsub : ({i, q} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ sq_nonneg (N j))
        rwa [Finset.sum_pair hi] at h2
      have : (N i) ^ 2 ≤ 0 := by linarith
      exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    ext i
    simp only [PiLp.smul_apply, stdBasis_apply, smul_eq_mul]
    split_ifs with hi
    · subst hi; ring
    · rw [mul_zero]; exact hother i hi
  have hconst : ∀ y ∈ S, y q = c q := by
    intro y hy
    have horth : @inner ℝ _ _ N (y - c) = 0 := by
      simpa [S, AffineSubspace.mem_mk', vsub_eq_sub,
        Submodule.mem_orthogonal_singleton_iff_inner_right, N] using hy.2
    rw [hN_eq, inner_smul_left, inner_stdBasis_left] at horth
    simp only [conj_trivial, PiLp.sub_apply] at horth
    rcases mul_eq_zero.mp horth with h0 | h0
    · exact absurd h0 hNq_ne
    · linarith
  exact ⟨(isNorthPole_iff _ _ _).mpr ⟨hx, fun y hy ↦ by rw [hconst y hy, hconst x hx]⟩,
    (isSouthPole_iff _ _ _).mpr ⟨hx, fun y hy ↦ by rw [hconst y hy, hconst x hx]⟩⟩

end Papers.arxiv_2401_05661

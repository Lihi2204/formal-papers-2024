module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Lorand, "K5 and K3,3 are Toroidal
   Penny Graphs", arXiv:2410.10673, https://arxiv.org/abs/2410.10673. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.FlatTorusDrawing
public import PaperLib.Geometry.SpherePacking.HarborthBound
public import PaperLib.Geometry.SpherePacking.HexagonalBall
public import PaperLib.Geometry.SpherePacking.PennyGraph

/-!
# Planarity Preliminaries, Harborth's Bound, and $K_5$ as a Toroidal Penny Graph

Formalizes Sections 2, 3, and 5.1 (Table 1) of Cédric Lorand,
*"$K_5$ and $K_{3,3}$ are Toroidal Penny Graphs"* (`arXiv:2410.10673`), together with shared flat
square torus metric helpers and the penny-to-geodesic embedding bridge on
`Dynamics.EuclideanTorus 2`.

## Main declarations

- **Flat torus distance helpers & geodesic bridge**: `Papers.arxiv_2410_10673.torusVec`,
  `Papers.arxiv_2410_10673.torusPt`,
  `Papers.arxiv_2410_10673.torusDist_le_norm`,
  `Papers.arxiv_2410_10673.torusDist_lt_of_norm_lt`,
  `Papers.arxiv_2410_10673.torusDist_eq_of_norm_lt_half`,
  `Papers.arxiv_2410_10673.le_torusDist_of_forall_int_sq`,
  `Papers.arxiv_2410_10673.isToroidalGeodesicEmbeddable_of_pennyEmbedding_lt_quarter`.
- **Sections 2–3 (Kuratowski planarity, planar penny graphs, and Harborth's bound)**:
  `Papers.arxiv_2410_10673.kuratowski_planarity_iff`,
  `Papers.arxiv_2410_10673.not_isTopologicallyPlanar_k5`,
  `Papers.arxiv_2410_10673.isPlanarPennyGraph_iff_unitCircle`,
  `Papers.arxiv_2410_10673.harborth_edge_bound`,
  `Papers.arxiv_2410_10673.harborth_hex_lattice_attainment`.
- **Section 5.1 ($K_5$ as a toroidal penny graph, Table 1)**:
  `Papers.arxiv_2410_10673.k5Diameter`, `Papers.arxiv_2410_10673.k5Radius`,
  `Papers.arxiv_2410_10673.k5Table1Coords`, `Papers.arxiv_2410_10673.k5Table1Points`,
  `Papers.arxiv_2410_10673.dist_k5Table1Points`,
  `Papers.arxiv_2410_10673.isPennyEmbedding_k5Table1`,
  `Papers.arxiv_2410_10673.isToroidalPennyGraph_k5`,
  `Papers.arxiv_2410_10673.isToroidalGeodesicEmbeddable_k5`,
  `Papers.arxiv_2410_10673.completeGraph_fin5_four_regular`,
  `Papers.arxiv_2410_10673.completeGraph_fin5_edgeSet_ncard`,
  `Papers.arxiv_2410_10673.not_isPlanarPennyGraph_k5`.

## Source correspondence

Corresponds to `k33penny.tex` (`arXiv:2410.10673`, Sections 2–3
and Section 5.1 / Table 1).

## Formalization Notes

None in Sections 2, 3, or 5.1 (Table 1).
-/

@[expose] public section

namespace Papers.arxiv_2410_10673

open Dynamics EuclideanGeometry Function Metric Set SimpleGraph
open scoped Real

/-! ### 1. Flat square torus coordinate helpers and penny-to-geodesic bridge -/

section TorusHelpers

/-- Planar Euclidean vector `![x, y]` in `EuclideanSpace ℝ (Fin 2)`. -/
def torusVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Definitional unfolding of `torusVec`. -/
theorem torusVec_def (x y : ℝ) : torusVec x y = WithLp.toLp 2 ![x, y] := rfl

/-- First coordinate evaluation of `torusVec`. -/
@[simp, grind =]
theorem torusVec_apply_zero (x y : ℝ) : (torusVec x y).ofLp 0 = x := rfl

/-- Second coordinate evaluation of `torusVec`. -/
@[simp, grind =]
theorem torusVec_apply_one (x y : ℝ) : (torusVec x y).ofLp 1 = y := rfl

/-- Squared Euclidean norm of `torusVec a b`. -/
theorem norm_sq_torusVec (a b : ℝ) : ‖torusVec a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Point on `Dynamics.EuclideanTorus 2` represented by `(x, y) ∈ ℝ²`. -/
def torusPt (x y : ℝ) : EuclideanTorus 2 :=
  euclideanTorusMk 2 (torusVec x y)

/-- Definitional unfolding of `torusPt`. -/
theorem torusPt_def (x y : ℝ) : torusPt x y = euclideanTorusMk 2 (torusVec x y) := rfl

private lemma euclideanTorusMk_sub_lattice (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ) :
    euclideanTorusMk 2 (x - euclideanIntCastHom 2 m) = euclideanTorusMk 2 x := by
  refine (euclideanTorusMk_eq_iff.mpr ?_).symm
  rw [sub_sub_cancel]
  exact euclideanIntCastHom_mem_euclideanIntLattice 2 m

/-- Any integer-lattice shift of `x - y` gives an upper bound on the torus distance between
`euclideanTorusMk 2 x` and `euclideanTorusMk 2 y`. -/
theorem torusDist_le_norm (x y : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℤ) :
    dist (euclideanTorusMk 2 x) (euclideanTorusMk 2 y) ≤
      ‖x - y - euclideanIntCastHom 2 m‖ := by
  rw [dist_eq_norm, ← map_sub, ← euclideanTorusMk_sub_lattice (x - y) m, euclideanTorusMk_apply]
  exact QuotientAddGroup.norm_mk_le_norm

/-- Strict upper bound on torus distance from an integer-lattice representative norm bound. -/
theorem torusDist_lt_of_norm_lt {x y : EuclideanSpace ℝ (Fin 2)} {m : Fin 2 → ℤ} {L : ℝ}
    (hlt : ‖x - y - euclideanIntCastHom 2 m‖ < L) :
    dist (euclideanTorusMk 2 x) (euclideanTorusMk 2 y) < L :=
  (torusDist_le_norm x y m).trans_lt hlt

/-- Exact torus distance when some integer-lattice shift `x - y - ι₂ m` has norm `< 1 / 2`. -/
theorem torusDist_eq_of_norm_lt_half {x y : EuclideanSpace ℝ (Fin 2)} {m : Fin 2 → ℤ}
    (hlt : ‖x - y - euclideanIntCastHom 2 m‖ < 1 / 2) :
    dist (euclideanTorusMk 2 x) (euclideanTorusMk 2 y) =
      ‖x - y - euclideanIntCastHom 2 m‖ := by
  let x' := x - euclideanIntCastHom 2 m
  have hx' : euclideanTorusMk 2 x' = euclideanTorusMk 2 x := euclideanTorusMk_sub_lattice x m
  let mid : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (x' + y)
  have hdiff : x' - y = x - y - euclideanIntCastHom 2 m := by simp only [x']; abel
  have hx'm : x' ∈ Metric.ball mid (1 / 4) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x' - mid = (1 / 2 : ℝ) • (x' - y) := by simp only [mid]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num), hdiff]
    linarith
  have hym : y ∈ Metric.ball mid (1 / 4) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : y - mid = (-(1 / 2 : ℝ)) • (x' - y) := by simp only [mid]; module
    rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by norm_num), hdiff]
    linarith
  rw [← hx', dist_euclideanTorusMk_eq_of_mem_ball le_rfl hx'm hym, dist_eq_norm, hdiff]

/-- Lower bound on torus distance from uniform squared-norm lower bounds over all `m : Fin 2 → ℤ`.
-/
theorem le_torusDist_of_forall_int_sq {x y : EuclideanSpace ℝ (Fin 2)} {L : ℝ}
    (hle : ∀ m : Fin 2 → ℤ, L ^ 2 ≤ ‖x - y - euclideanIntCastHom 2 m‖ ^ 2) :
    L ≤ dist (euclideanTorusMk 2 x) (euclideanTorusMk 2 y) := by
  by_contra! hlt
  rw [dist_eq_norm, ← map_sub, euclideanTorusMk_apply] at hlt
  obtain ⟨z, hz_eq, hz_lt⟩ := QuotientAddGroup.norm_lt_iff.mp hlt
  have hmk : euclideanTorusMk 2 z = euclideanTorusMk 2 (x - y) := by
    rw [euclideanTorusMk_apply, euclideanTorusMk_apply, hz_eq]
  obtain ⟨k, hk⟩ := mem_euclideanIntLattice_iff.mp (euclideanTorusMk_eq_iff.mp hmk)
  have hz_eq' : z = x - y - euclideanIntCastHom 2 (-k) := by
    rw [map_neg, sub_neg_eq_add, hk]
    abel
  have hsq_le := hle (-k)
  rw [← hz_eq'] at hsq_le
  have hsq_lt : ‖z‖ ^ 2 < L ^ 2 := by nlinarith [norm_nonneg z]
  linarith

private lemma dist_add_segment_eq_c {a b : ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t = 1) :
    dist a (s • a + t • b) + dist (s • a + t • b) b = dist a b := by
  have hs' : s = 1 - t := by linarith
  have ht' : t = 1 - s := by linarith
  have h1 : a - (s • a + t • b) = t • (a - b) := by
    rw [hs', sub_smul, one_smul]; simp only [Complex.real_smul]; ring
  have h2 : (s • a + t • b) - b = s • (a - b) := by
    rw [ht', sub_smul, one_smul]; simp only [Complex.real_smul]; ring
  rw [dist_eq_norm, dist_eq_norm, h1, h2, norm_smul, norm_smul,
    Real.norm_of_nonneg ht, Real.norm_of_nonneg hs, ← dist_eq_norm, ← add_mul, add_comm t s,
    hst, one_mul]

private lemma real_inner_eq_mul_norm_c {x y : ℂ} (h : ‖x + y‖ = ‖x‖ + ‖y‖) :
    inner ℝ x y = ‖x‖ * ‖y‖ := by
  have hsq := norm_add_sq_real x y
  rw [h] at hsq
  linarith

private lemma openSegment_disjoint_of_penny_c {a b c d : ℂ} {L : ℝ} (hL : 0 < L)
    (hab : dist a b = L) (hcd : dist c d = L)
    (hac : L ≤ dist a c) (had : L ≤ dist a d) (hbc : L ≤ dist b c) (hbd : L ≤ dist b d) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ c d) := by
  rw [Set.disjoint_left]
  rintro z ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩ ⟨s₂, t₂, hs₂, ht₂, hst₂, hz⟩
  have h1 : dist a (s₁ • a + t₁ • b) + dist (s₁ • a + t₁ • b) b = L := by
    rw [dist_add_segment_eq_c hs₁.le ht₁.le hst₁, hab]
  have h2 : dist c (s₂ • c + t₂ • d) + dist (s₂ • c + t₂ • d) d = L := by
    rw [dist_add_segment_eq_c hs₂.le ht₂.le hst₂, hcd]
  rw [← hz] at h1
  set p := s₂ • c + t₂ • d
  rw [_root_.dist_comm p b] at h1
  rw [_root_.dist_comm c p] at h2
  have htri1 := dist_triangle a p c
  have htri2 := dist_triangle a p d
  have htri3 := dist_triangle b p c
  have htri4 := dist_triangle b p d
  have heq_ac : dist a c = dist a p + dist p c := by linarith
  have heq_bc : dist b c = dist b p + dist p c := by linarith
  have hap_pos : 0 < ‖a - p‖ := by
    rw [← dist_eq_norm, hz]
    have hsub : a - (s₁ • a + t₁ • b) = t₁ • (a - b) := by
      have : s₁ = 1 - t₁ := by linarith
      rw [this, sub_smul, one_smul]; simp only [Complex.real_smul]; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₁.le, ← dist_eq_norm, hab]
    exact mul_pos ht₁ hL
  have hbp_pos : 0 < ‖b - p‖ := by
    rw [← dist_eq_norm, hz]
    have hsub : b - (s₁ • a + t₁ • b) = s₁ • (b - a) := by
      have : t₁ = 1 - s₁ := by linarith
      rw [this, sub_smul, one_smul]; simp only [Complex.real_smul]; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hs₁.le, ← dist_eq_norm,
      _root_.dist_comm b a, hab]
    exact mul_pos hs₁ hL
  have hpc_pos : 0 < ‖p - c‖ := by
    rw [← dist_eq_norm]
    have hsub : (s₂ • c + t₂ • d) - c = t₂ • (d - c) := by
      have : s₂ = 1 - t₂ := by linarith
      rw [this, sub_smul, one_smul]; simp only [Complex.real_smul]; ring
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₂.le, ← dist_eq_norm,
      _root_.dist_comm d c, hcd]
    exact mul_pos ht₂ hL
  have hinner1 : inner ℝ (a - p) (p - c) = ‖a - p‖ * ‖p - c‖ := by
    refine real_inner_eq_mul_norm_c ?_
    rw [show (a - p) + (p - c) = a - c by abel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
    exact heq_ac
  have hinner2 : inner ℝ (b - p) (p - c) = ‖b - p‖ * ‖p - c‖ := by
    refine real_inner_eq_mul_norm_c ?_
    rw [show (b - p) + (p - c) = b - c by abel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
    exact heq_bc
  have hopp : s₁ • (a - p) + t₁ • (b - p) = 0 := by
    rw [hz]
    have hs₁c : (s₁ : ℂ) = 1 - t₁ := by exact_mod_cast (by linarith : s₁ = 1 - t₁)
    simp only [Complex.real_smul]
    rw [hs₁c]
    ring
  have hdot : inner ℝ (s₁ • (a - p) + t₁ • (b - p)) (p - c) = 0 := by rw [hopp, inner_zero_left]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hinner1, hinner2] at hdot
  have hpos : 0 < (s₁ * ‖a - p‖ + t₁ * ‖b - p‖) * ‖p - c‖ := by positivity
  linarith

private lemma openSegment_disjoint_of_shared_c {a b d : ℂ} {L : ℝ} (hL : 0 < L)
    (hab : dist a b = L) (had : dist a d = L) (hbd : b ≠ d) :
    Disjoint (openSegment ℝ a b) (openSegment ℝ a d) := by
  rw [Set.disjoint_left]
  rintro z ⟨s₁, t₁, hs₁, ht₁, hst₁, rfl⟩ ⟨s₂, t₂, hs₂, ht₂, hst₂, hz⟩
  have hsub : t₁ • (b - a) = t₂ • (d - a) := by
    have h1 : (s₁ • a + t₁ • b) - a = t₁ • (b - a) := by
      have : s₁ = 1 - t₁ := by linarith
      rw [this, sub_smul, one_smul]; simp only [Complex.real_smul]; ring
    have h2 : (s₂ • a + t₂ • d) - a = t₂ • (d - a) := by
      have : s₂ = 1 - t₂ := by linarith
      rw [this, sub_smul, one_smul]; simp only [Complex.real_smul]; ring
    rw [← h1, ← h2, hz]
  have hnorm := congrArg norm hsub
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁.le, Real.norm_of_nonneg ht₂.le,
    ← dist_eq_norm, _root_.dist_comm b a, hab, ← dist_eq_norm, _root_.dist_comm d a, had] at hnorm
  have ht_eq : t₁ = t₂ := mul_right_cancel₀ hL.ne' hnorm
  rw [ht_eq] at hsub
  have hba_eq := smul_right_injective ℂ ht₂.ne' hsub
  exact hbd (by linear_combination hba_eq)

/-- Every toroidal penny embedding of radius `r < 1 / 4` (equivalently contact distance `< 1 / 2`)
induces a crossing-free geodesic drawing on `Dynamics.EuclideanTorus 2`. -/
theorem isToroidalGeodesicEmbeddable_of_pennyEmbedding_lt_quarter {V : Type*}
    {G : SimpleGraph V} {r : ℝ} {f : V → EuclideanTorus 2}
    (hf : IsPennyEmbedding G r f) (hr4 : r < 1 / 4) :
    IsToroidalGeodesicEmbeddable G := by
  classical
  let L : ℝ := 2 * r
  have hL_pos : 0 < L := by linarith [hf.pos]
  have hL_half : L < 1 / 2 := by linarith
  choose nuLift hnuLift using fun v : V ↦ surjective_euclideanTorusMk 2 (f v)
  have hvec_exists : ∀ ⦃u v : V⦄, G.Adj u v →
      ∃ w : EuclideanSpace ℝ (Fin 2),
        ‖w‖ = L ∧ euclideanTorusMk 2 (nuLift u) + euclideanTorusMk 2 w =
          euclideanTorusMk 2 (nuLift v) := by
    intro u v huv
    have hd : ‖f v - f u‖ = L := by
      rw [← dist_eq_norm, _root_.dist_comm]
      exact hf.dist_eq_of_adj huv
    have hlt : ‖f v - f u‖ < 1 / 2 := hd ▸ hL_half
    rw [← hnuLift v, ← hnuLift u, ← map_sub, euclideanTorusMk_apply] at hlt
    obtain ⟨w, hw_eq, hw_lt⟩ := QuotientAddGroup.norm_lt_iff.mp hlt
    have hmk_w : euclideanTorusMk 2 w = f v - f u := by
      rw [euclideanTorusMk_apply, hw_eq, ← euclideanTorusMk_apply, map_sub, hnuLift v, hnuLift u]
    have hnorm_w : ‖w‖ = L := by
      have heq := torusDist_eq_of_norm_lt_half (x := w) (y := 0) (m := 0)
        (by simpa using hw_lt)
      simp only [sub_zero, map_zero, _root_.dist_zero_right] at heq
      rw [← heq, hmk_w, hd]
    refine ⟨w, hnorm_w, ?_⟩
    rw [hnuLift u, hnuLift v, hmk_w]
    abel
  choose vec hvec_norm hvec_eq using hvec_exists
  have hvec_symm : ∀ ⦃u v : V⦄ (h : G.Adj u v), vec h.symm = -vec h := by
    intro u v h
    have hmem : vec h.symm - (-vec h) ∈ euclideanIntLattice 2 := by
      rw [euclideanTorusMk_eq_iff.symm, map_neg]
      have h1 := hvec_eq h.symm
      have h2 := hvec_eq h
      have hs1 : euclideanTorusMk 2 (vec h.symm) = f u - f v := by
        rw [← hnuLift u, ← hnuLift v]
        exact eq_sub_of_add_eq' h1
      have hs2 : euclideanTorusMk 2 (vec h) = f v - f u := by
        rw [← hnuLift u, ← hnuLift v]
        exact eq_sub_of_add_eq' h2
      rw [hs1, hs2]
      abel
    have hlt1 : ‖vec h.symm - (-vec h)‖ < 1 := by
      rw [sub_neg_eq_add]
      calc ‖vec h.symm + vec h‖ ≤ ‖vec h.symm‖ + ‖vec h‖ := norm_add_le _ _
        _ = L + L := by rw [hvec_norm h.symm, hvec_norm h]
        _ < 1 := by linarith
    by_contra hne
    have hge := one_le_norm_of_mem_euclideanIntLattice_ne_zero hmem (sub_ne_zero.mpr hne)
    linarith
  have hvec_ne : ∀ ⦃u v : V⦄ (h : G.Adj u v), vec h ≠ 0 := fun u v h h0 ↦ by
    have := hvec_norm h
    rw [h0, norm_zero] at this
    linarith
  have hinj : Injective (fun v ↦ euclideanTorusMk 2 (nuLift v)) := by
    intro u v huv
    change euclideanTorusMk 2 (nuLift u) = euclideanTorusMk 2 (nuLift v) at huv
    rw [hnuLift u, hnuLift v] at huv
    exact hf.injective huv
  have harc_inj : ∀ ⦃u v : V⦄ (h : G.Adj u v),
      Injective fun t : unitInterval ↦
        euclideanTorusMk 2 (nuLift u + (t : ℝ) • vec h) := by
    intro u v h t₁ t₂ htEq
    obtain ⟨m, hm⟩ := mem_euclideanIntLattice_iff.mp (euclideanTorusMk_eq_iff.mp htEq)
    have hdiff : euclideanIntCastHom 2 m = ((t₁ : ℝ) - (t₂ : ℝ)) • vec h := by
      rw [hm, sub_smul]
      abel
    have hlt1 : ‖((t₁ : ℝ) - (t₂ : ℝ)) • vec h‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, hvec_norm h]
      have h1 : |(t₁ : ℝ) - (t₂ : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [t₁.2.1, t₁.2.2, t₂.2.1, t₂.2.2]
      nlinarith
    have h0 : euclideanIntCastHom 2 m = 0 := by
      by_contra hne
      have hge := one_le_norm_of_mem_euclideanIntLattice_ne_zero ⟨m, rfl⟩ hne
      linarith [hdiff ▸ hlt1]
    rw [h0] at hdiff
    rcases smul_eq_zero.mp hdiff.symm with ht0 | hv0
    · exact Subtype.ext (sub_eq_zero.mp ht0)
    · exact absurd hv0 (hvec_ne h)
  have hdist_lift : ∀ x y : EuclideanSpace ℝ (Fin 2), ∀ u v : V,
      euclideanTorusMk 2 x = f u → euclideanTorusMk 2 y = f v → x ≠ y →
        L ≤ dist x y := by
    intro x y u v hx hy hxy
    by_cases huv : u = v
    · subst huv
      have hmem : x - y ∈ euclideanIntLattice 2 := euclideanTorusMk_eq_iff.mp (hx.trans hy.symm)
      have hge := one_le_norm_of_mem_euclideanIntLattice_ne_zero hmem (sub_ne_zero.mpr hxy)
      rw [dist_eq_norm]
      linarith
    · have hd : L ≤ dist (f u) (f v) := hf.two_mul_le_dist huv
      rw [← hx, ← hy, dist_eq_norm, ← map_sub, euclideanTorusMk_apply] at hd
      exact hd.trans (by rw [dist_eq_norm]; exact QuotientAddGroup.norm_mk_le_norm)
  have havoidV : ∀ ⦃u v : V⦄ (h : G.Adj u v) (x : V) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
      ∀ m : Fin 2 → ℤ,
        nuLift u + t • vec h ≠ nuLift x + euclideanIntCastHom 2 m := by
    intro u v h x t ht m hEq
    let w := nuLift x + euclideanIntCastHom 2 m
    have hw : euclideanTorusMk 2 w = f x := by
      simp only [w, map_add]
      rw [hnuLift x, show euclideanTorusMk 2 (euclideanIntCastHom 2 m) = 0 from
        euclideanTorusMk_eq_iff.mpr (by
          rw [sub_zero]; exact euclideanIntCastHom_mem_euclideanIntLattice 2 m),
        add_zero]
    have hdw_lt : dist (nuLift u) w < L := by
      dsimp only [w]
      rw [← hEq, dist_eq_norm]
      have hsub : nuLift u - (nuLift u + t • vec h) = (-t) • vec h := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht.1, hvec_norm h]
      nlinarith [ht.2]
    have hnu_eq : nuLift u = w := by
      by_contra hne
      linarith [hdist_lift (nuLift u) w u x (hnuLift u) hw hne]
    have hzero : t • vec h = 0 := by
      have : nuLift u + t • vec h = nuLift u := hEq.trans hnu_eq.symm
      exact add_eq_left.mp this
    rcases smul_eq_zero.mp hzero with ht0 | hv0
    · linarith [ht.1]
    · exact hvec_ne h hv0
  have hdisjE : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') → ∀ (t s : ℝ), t ∈ Ioo (0 : ℝ) 1 → s ∈ Ioo (0 : ℝ) 1 →
        ∀ m : Fin 2 → ℤ,
          nuLift u + t • vec h ≠ nuLift u' + s • vec h' + euclideanIntCastHom 2 m := by
    intro u v u' v' h h' hne t s ht hs m hEq
    let a := planeToComplexL2 (nuLift u)
    let b := planeToComplexL2 (nuLift u + vec h)
    let c := planeToComplexL2 (nuLift u' + euclideanIntCastHom 2 m)
    let d := planeToComplexL2 (nuLift u' + vec h' + euclideanIntCastHom 2 m)
    have ha : euclideanTorusMk 2 (nuLift u) = f u := hnuLift u
    have hb : euclideanTorusMk 2 (nuLift u + vec h) = f v := by
      rw [map_add, hvec_eq h, hnuLift v]
    have hc : euclideanTorusMk 2 (nuLift u' + euclideanIntCastHom 2 m) = f u' := by
      rw [map_add, show euclideanTorusMk 2 (euclideanIntCastHom 2 m) = 0 from
        euclideanTorusMk_eq_iff.mpr (by
          rw [sub_zero]; exact euclideanIntCastHom_mem_euclideanIntLattice 2 m),
        add_zero, hnuLift u']
    have hd : euclideanTorusMk 2 (nuLift u' + vec h' + euclideanIntCastHom 2 m) = f v' := by
      rw [map_add, show euclideanTorusMk 2 (euclideanIntCastHom 2 m) = 0 from
        euclideanTorusMk_eq_iff.mpr (by
          rw [sub_zero]; exact euclideanIntCastHom_mem_euclideanIntLattice 2 m),
        add_zero, map_add, hvec_eq h', hnuLift v']
    have hab : dist a b = L := by
      rw [planeToComplexL2.dist_map, dist_eq_norm]
      have : nuLift u - (nuLift u + vec h) = -vec h := by abel
      rw [this, norm_neg, hvec_norm h]
    have hcd : dist c d = L := by
      rw [planeToComplexL2.dist_map, dist_eq_norm]
      have : (nuLift u' + euclideanIntCastHom 2 m) -
          (nuLift u' + vec h' + euclideanIntCastHom 2 m) = -vec h' := by abel
      rw [this, norm_neg, hvec_norm h']
    have hmeet : planeToComplexL2 (nuLift u + t • vec h) ∈ openSegment ℝ a b ∩
        openSegment ℝ c d := by
      refine ⟨⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩,
        ⟨1 - s, s, sub_pos.mpr hs.2, hs.1, sub_add_cancel 1 s, ?_⟩⟩
      · simp only [a, b, ← map_smul, ← map_add]
        congr 1
        module
      · rw [hEq]
        simp only [c, d, ← map_smul, ← map_add]
        congr 1
        module
    have hnot_disj : ¬ Disjoint (openSegment ℝ a b) (openSegment ℝ c d) :=
      Set.not_disjoint_iff.mpr ⟨_, hmeet.1, hmeet.2⟩
    have hlift_ne : ∀ (x y : EuclideanSpace ℝ (Fin 2)) (p q : V),
        euclideanTorusMk 2 x = f p → euclideanTorusMk 2 y = f q →
          planeToComplexL2 x = planeToComplexL2 y → p = q := by
      intro x y p q hpx hqy hxy
      rw [planeToComplexL2.injective.eq_iff] at hxy
      exact hf.injective (hpx.symm.trans (congrArg _ hxy |>.trans hqy))
    by_cases h_ac : a = c
    · have huu' : u = u' := hlift_ne _ _ u u' ha hc h_ac
      have hvv' : v ≠ v' := fun hEqv ↦ hne (by rw [huu', hEqv])
      have hbd : b ≠ d := fun hEqbd ↦ hvv' (hlift_ne _ _ v v' hb hd hEqbd)
      rw [← h_ac] at hnot_disj hcd
      exact hnot_disj (openSegment_disjoint_of_shared_c hL_pos hab hcd hbd)
    · by_cases h_ad : a = d
      · have huv' : u = v' := hlift_ne _ _ u v' ha hd h_ad
        have hvu' : v ≠ u' := fun hEqu ↦ hne (by rw [huv', hEqu, Sym2.eq_swap])
        have hbc : b ≠ c := fun hEqbc ↦ hvu' (hlift_ne _ _ v u' hb hc hEqbc)
        rw [openSegment_symm (𝕜 := ℝ) c d, ← h_ad] at hnot_disj
        rw [← h_ad] at hcd
        exact hnot_disj (openSegment_disjoint_of_shared_c hL_pos hab
          (by rw [_root_.dist_comm]; exact hcd) hbc)
      · by_cases h_bc : b = c
        · have hvu' : v = u' := hlift_ne _ _ v u' hb hc h_bc
          have huv' : u ≠ v' := fun hEqv ↦ hne (by rw [hvu', hEqv, Sym2.eq_swap])
          have had : a ≠ d := fun hEqad ↦ huv' (hlift_ne _ _ u v' ha hd hEqad)
          rw [openSegment_symm (𝕜 := ℝ) a b, h_bc] at hnot_disj
          rw [h_bc] at hab
          exact hnot_disj (openSegment_disjoint_of_shared_c hL_pos
            (by rw [_root_.dist_comm]; exact hab) hcd had)
        · by_cases h_bd : b = d
          · have hvv' : v = v' := hlift_ne _ _ v v' hb hd h_bd
            have huu' : u ≠ u' := fun hEqu ↦ hne (by rw [hvv', hEqu])
            rw [openSegment_symm (𝕜 := ℝ) a b, openSegment_symm (𝕜 := ℝ) c d, h_bd] at hnot_disj
            rw [h_bd] at hab
            exact hnot_disj (openSegment_disjoint_of_shared_c hL_pos
              (by rw [_root_.dist_comm]; exact hab)
              (by rw [_root_.dist_comm]; exact hcd) h_ac)
          · refine hnot_disj (openSegment_disjoint_of_penny_c hL_pos hab hcd ?_ ?_ ?_ ?_)
            · rw [planeToComplexL2.dist_map]
              exact hdist_lift _ _ u u' ha hc (mt (congrArg planeToComplexL2) h_ac)
            · rw [planeToComplexL2.dist_map]
              exact hdist_lift _ _ u v' ha hd (mt (congrArg planeToComplexL2) h_ad)
            · rw [planeToComplexL2.dist_map]
              exact hdist_lift _ _ v u' hb hc (mt (congrArg planeToComplexL2) h_bc)
            · rw [planeToComplexL2.dist_map]
              exact hdist_lift _ _ v v' hb hd (mt (congrArg planeToComplexL2) h_bd)
  exact ⟨_, _, IsTorusGeodesicDrawing.isGeodesic_of_lifts G nuLift vec hinj hvec_ne
    (fun _ _ h ↦ hvec_eq h) hvec_symm harc_inj havoidV hdisjE⟩

end TorusHelpers

/-! ### 2. Kuratowski planarity, planar penny graphs, and Harborth's bound (Sections 2–3) -/

section PlanarityAndHarborth

/-- **Kuratowski's theorem** (Section 2): a finite simple graph is topologically planar in the
plane if and only if it contains no topological subdivision of `K₅` or `K₃,₃`. -/
theorem kuratowski_planarity_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsTopologicallyPlanar ↔ G.IsKuratowskiPlanar :=
  isTopologicallyPlanar_iff_isKuratowskiPlanar G

/-- **Non-planarity of `K₅`** (Section 2): `completeGraph (Fin 5)` is not topologically planar. -/
theorem not_isTopologicallyPlanar_k5 :
    ¬ (completeGraph (Fin 5)).IsTopologicallyPlanar :=
  not_isTopologicallyPlanar_completeGraph_fin5

/-- **Unit-circle formulation of planar penny graphs** (Section 3): a simple graph `G` is a planar
penny graph if and only if it admits a radius-`1` penny embedding (tangent unit circles) in `ℝ²`.
-/
theorem isPlanarPennyGraph_iff_unitCircle {V : Type*} (G : SimpleGraph V) :
    IsPlanarPennyGraph G ↔ ∃ f : V → EuclideanSpace ℝ (Fin 2), IsPennyEmbedding G 1 f := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := h.exists_unit_embedding
    refine ⟨fun v ↦ (2 : ℝ) • f v, ?_⟩
    have hsm := hf.map_smul (by norm_num : (0 : ℝ) < 2)
    rwa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hsm
  · rintro ⟨f, hf⟩
    exact ⟨1, f, hf⟩

/-- **Harborth's edge bound** (Section 3, Harborth 1974): every nonempty finite planar penny graph
`G` on `n ≥ 1` vertices has at most `⌊3n - √(12n - 3)⌋₊` edges. -/
theorem harborth_edge_bound {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (h : IsPlanarPennyGraph G) :
    G.edgeSet.ncard ≤
      ⌊3 * (Nat.card V : ℝ) - Real.sqrt (12 * (Nat.card V : ℝ) - 3)⌋₊ :=
  h.edgeSet_ncard_le_nat_floor

/-- **Harborth bound attainment on hexagonal-lattice balls** (Section 3): for every `k : ℕ`, the
radius-`k` hexagonal-ball subgraph `hexBallGraph k` is a planar penny graph attaining exact equality
in Harborth's bound. -/
theorem harborth_hex_lattice_attainment (k : ℕ) :
    IsPlanarPennyGraph (hexBallGraph k) ∧
      (hexBallGraph k).edgeSet.ncard =
        ⌊3 * (Nat.card (hexBallCoords k) : ℝ) -
          Real.sqrt (12 * (Nat.card (hexBallCoords k) : ℝ) - 3)⌋₊ :=
  ⟨isPlanarPennyGraph_hexBallGraph k, (harborth_attained_hexBallGraph k).2⟩

end PlanarityAndHarborth

/-! ### 3. $K_5$ as a toroidal penny graph (Section 5.1, Table 1) -/

section K5Toroidal

/-- Packing diameter `l = 1 / √5` for the Table 1 toroidal embedding of `K₅`. -/
noncomputable def k5Diameter : ℝ := 1 / Real.sqrt 5

/-- Definitional unfolding of `k5Diameter`. -/
theorem k5Diameter_def : k5Diameter = 1 / Real.sqrt 5 := rfl

/-- Packing radius `1 / (2 * √5)` for the Table 1 toroidal embedding of `K₅`. -/
noncomputable def k5Radius : ℝ := 1 / (2 * Real.sqrt 5)

/-- Definitional unfolding of `k5Radius`. -/
theorem k5Radius_def : k5Radius = 1 / (2 * Real.sqrt 5) := rfl

/-- Exact relation `2 * k5Radius = k5Diameter`. -/
theorem two_mul_k5Radius : 2 * k5Radius = k5Diameter := by
  rw [k5Radius_def, k5Diameter_def]
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h5]

/-- Positivity of `k5Radius`. -/
theorem k5Radius_pos : 0 < k5Radius := by
  rw [k5Radius_def]
  positivity

/-- Upper bound `k5Radius < 1 / 4`. -/
theorem k5Radius_lt_quarter : k5Radius < 1 / 4 := by
  rw [k5Radius_def, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have h5 : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- Explicit Euclidean lift coordinates from Table 1 (`arXiv:2410.10673`, Section 5.1) for `K₅`:
`(-2/5, 2/5)`, `(-1/5, 0)`, `(0, -2/5)`, `(2/5, -1/5)`, `(1/5, 1/5)`. -/
noncomputable def k5Table1Coords : Fin 5 → EuclideanSpace ℝ (Fin 2)
  | 0 => torusVec (-2 / 5) (2 / 5)
  | 1 => torusVec (-1 / 5) 0
  | 2 => torusVec 0 (-2 / 5)
  | 3 => torusVec (2 / 5) (-1 / 5)
  | 4 => torusVec (1 / 5) (1 / 5)

/-- Table 1 vertex placement of `K₅` on the unit flat square torus `Dynamics.EuclideanTorus 2`. -/
noncomputable def k5Table1Points : Fin 5 → EuclideanTorus 2 := fun i ↦
  euclideanTorusMk 2 (k5Table1Coords i)

private def k5Shift : Fin 5 → Fin 5 → Fin 2 → ℤ
  | 0, 1 => ![0, 0]
  | 0, 2 => ![0, 1]
  | 0, 3 => ![-1, 1]
  | 0, 4 => ![-1, 0]
  | 1, 2 => ![0, 0]
  | 1, 3 => ![-1, 0]
  | 1, 4 => ![0, 0]
  | 2, 3 => ![0, 0]
  | 2, 4 => ![0, -1]
  | 3, 4 => ![0, 0]
  | 1, 0 => ![0, 0]
  | 2, 0 => ![0, -1]
  | 3, 0 => ![1, -1]
  | 4, 0 => ![1, 0]
  | 2, 1 => ![0, 0]
  | 3, 1 => ![1, 0]
  | 4, 1 => ![0, 0]
  | 3, 2 => ![0, 0]
  | 4, 2 => ![0, 1]
  | 4, 3 => ![0, 0]
  | _, _ => ![0, 0]

private lemma norm_sq_k5Table1Coords_sub (i j : Fin 5) (hij : i ≠ j) :
    ‖k5Table1Coords i - k5Table1Coords j - euclideanIntCastHom 2 (k5Shift i j)‖ ^ 2 = 1 / 5 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | (simp only [k5Table1Coords, k5Shift, PiLp.sub_apply, euclideanIntCastHom_apply,
        torusVec_apply_zero, torusVec_apply_one, Real.norm_eq_abs, sq_abs]
       norm_num)

/-- Every pair of distinct vertices in Table 1 lies at torus distance `k5Diameter = 1 / √5`. -/
theorem dist_k5Table1Points {i j : Fin 5} (hij : i ≠ j) :
    dist (k5Table1Points i) (k5Table1Points j) = k5Diameter := by
  have hsq := norm_sq_k5Table1Coords_sub i j hij
  have hlt :
      ‖k5Table1Coords i - k5Table1Coords j - euclideanIntCastHom 2 (k5Shift i j)‖ < 1 / 2 := by
    nlinarith [norm_nonneg
      (k5Table1Coords i - k5Table1Coords j - euclideanIntCastHom 2 (k5Shift i j))]
  have heq := torusDist_eq_of_norm_lt_half hlt
  change dist (k5Table1Points i) (k5Table1Points j) =
      ‖k5Table1Coords i - k5Table1Coords j - euclideanIntCastHom 2 (k5Shift i j)‖ at heq
  rw [heq, k5Diameter_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq' : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by
    rw [div_pow, one_pow, h5]
  have hinv_nn : 0 ≤ 1 / Real.sqrt 5 := by positivity
  nlinarith [norm_nonneg
    (k5Table1Coords i - k5Table1Coords j - euclideanIntCastHom 2 (k5Shift i j))]

/-- The Table 1 coordinates define a radius-`1 / (2 * √5)` penny embedding of `K₅` on the flat
square torus. -/
theorem isPennyEmbedding_k5Table1 :
    IsPennyEmbedding (completeGraph (Fin 5)) k5Radius k5Table1Points := by
  refine ⟨k5Radius_pos, ?_, ?_, ?_⟩
  · intro i j hEq
    by_contra hij
    have hd := dist_k5Table1Points hij
    rw [hEq, _root_.dist_self, k5Diameter_def] at hd
    have : 0 < 1 / Real.sqrt 5 := by positivity
    linarith
  · intro i j hij
    rw [two_mul_k5Radius, dist_k5Table1Points hij]
  · intro i j
    simp only [completeGraph_eq_top, top_adj, ne_eq, two_mul_k5Radius]
    exact ⟨fun hij ↦ ⟨hij, dist_k5Table1Points hij⟩, fun h ↦ h.1⟩

/-- **`K₅` is a toroidal penny graph** (Section 5.1): `completeGraph (Fin 5)` admits a penny
embedding on `Dynamics.EuclideanTorus 2`. -/
theorem isToroidalPennyGraph_k5 :
    IsToroidalPennyGraph (completeGraph (Fin 5)) :=
  ⟨k5Radius, k5Table1Points, isPennyEmbedding_k5Table1⟩

/-- **`K₅` admits a crossing-free geodesic drawing on the flat torus** (Section 5.1). -/
theorem isToroidalGeodesicEmbeddable_k5 :
    IsToroidalGeodesicEmbeddable (completeGraph (Fin 5)) :=
  isToroidalGeodesicEmbeddable_of_pennyEmbedding_lt_quarter isPennyEmbedding_k5Table1
    k5Radius_lt_quarter

/-- `K₅` is a `4`-regular graph on `5` vertices. -/
theorem completeGraph_fin5_four_regular :
    (completeGraph (Fin 5)).IsRegularOfDegree 4 := fun v ↦ by
  rw [← (completeGraph (Fin 5)).card_neighborFinset_eq_degree]
  fin_cases v <;> decide

/-- `K₅` has `10` edges. -/
theorem completeGraph_fin5_edgeSet_ncard :
    (completeGraph (Fin 5)).edgeSet.ncard = 10 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  decide

/-- **`K₅` is not a planar penny graph** (Sections 2–5.1). -/
theorem not_isPlanarPennyGraph_k5 :
    ¬ IsPlanarPennyGraph (completeGraph (Fin 5)) :=
  not_isPlanarPennyGraph_completeGraph_fin5

end K5Toroidal

end Papers.arxiv_2410_10673

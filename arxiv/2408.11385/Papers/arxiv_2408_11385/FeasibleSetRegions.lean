module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariana Sarkociová Remešíková, Peter
   Sarkoci, Mária Trnovská, "Length-minimizing LED Trees", arXiv:2408.11385,
   https://arxiv.org/abs/2408.11385. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2408_11385.FeasibleSetExamples

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Whole-Plane and Quartic-Oval Feasible Set Regions

Section 6 (`secTheFeasibleSet`, Figure `FigConnectedness` and `eqDisconnectedness4`) of the paper:
the whole-plane `(s, t)`-region example and the path-connected, non-simply-connected quartic-oval
hole example on `treeFour`. The simply connected proper-subset example lives in
`FeasibleSetSimplyConnectedBounds` and `FeasibleSetSimplyConnected`.

## Main declarations

- `Papers.«arxiv-2408.11385».wholePlaneLeaves`,
  `Papers.«arxiv-2408.11385».wholePlane_admissible`,
  `Papers.«arxiv-2408.11385».feasibleSet_wholePlaneLeaves_surjective`: whole-plane `(s, t)`
  admissible region.
- `Papers.«arxiv-2408.11385».quarticOvalLeaves`,
  `Papers.«arxiv-2408.11385».quarticOvalAdmissible`,
  `Papers.«arxiv-2408.11385».exists_root_quarticOvalLeaves_iff`,
  `Papers.«arxiv-2408.11385».mem_quarticOvalAdmissible_iff`,
  `Papers.«arxiv-2408.11385».quarticOval_origin_not_admissible`,
  `Papers.«arxiv-2408.11385».quarticOval_circle_subset`,
  `Papers.«arxiv-2408.11385».isPathConnected_quarticOvalAdmissible`,
  `Papers.«arxiv-2408.11385».not_simplyConnectedSpace_quarticOvalAdmissible`,
  `Papers.«arxiv-2408.11385».not_isSimplyConnected_quarticOvalAdmissible`,
  `Papers.«arxiv-2408.11385».not_simplyConnectedSpace_feasibleSet_quarticOvalLeaves`,
  `Papers.«arxiv-2408.11385».not_isSimplyConnected_feasibleSet_quarticOvalLeaves`: quartic oval
  hole example with path-connected, non-simply-connected admissible region and feasible set.

## Source correspondence

- `secTheFeasibleSet`, `FigConnectedness` (`arXiv:2408.11385v1`,
  `Length-minimizing_LED_Trees_0824.tex`): `wholePlane_admissible`,
  `feasibleSet_wholePlaneLeaves_surjective`.
- `secTheFeasibleSet`, `eqDisconnectedness4`, `FigConnectedness` (`arXiv:2408.11385v1`,
  `Length-minimizing_LED_Trees_0824.tex`): `exists_root_quarticOvalLeaves_iff`,
  `mem_quarticOvalAdmissible_iff`, `quarticOval_origin_not_admissible`,
  `quarticOval_circle_subset`, `isPathConnected_quarticOvalAdmissible`,
  `not_simplyConnectedSpace_quarticOvalAdmissible`,
  `not_isSimplyConnected_quarticOvalAdmissible`,
  `not_simplyConnectedSpace_feasibleSet_quarticOvalLeaves`,
  `not_isSimplyConnected_feasibleSet_quarticOvalLeaves`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_11385

private lemma dist_fin2_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [Real.dist_eq, sq_abs]

private lemma dist_vec_sq_eq (u v x y z : ℝ) (h : (u - x) ^ 2 + (v - y) ^ 2 = z) :
    dist (!₂[u, v] : EuclideanSpace ℝ (Fin 2)) !₂[x, y] = √z := by
  rw [dist_fin2_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [h]

private lemma sq_sub_sqrt_le_iff {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    |√u - √v| ≤ √w ↔ u + v - w ≤ 2 * √(u * v) := by
  rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg w), sq_abs, Real.sq_sqrt hw]
  rw [show (√u - √v) ^ 2 = u + v - 2 * √(u * v) by
    rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_mul hu]; ring]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### 1. Whole-Plane `(s, t)`-Region -/

section WholePlane

/-- Leaf placement `(-a - d, 0)`, `(-a + d, 0)`, `(a - d, 0)`, `(a + d, 0)` on `treeFour`. -/
def wholePlaneLeaves (a d : ℝ) : LeafVertex treeFour → EuclideanSpace ℝ (Fin 2) :=
  leaves4 !₂[-a - d, 0] !₂[-a + d, 0] !₂[a - d, 0] !₂[a + d, 0]

/-- Every `(s, t) ∈ ℝ²` is admissible for `wholePlaneLeaves a d` when `0 < d < a`. -/
theorem wholePlane_admissible {a d : ℝ} (hd : 0 < d) (hda : d < a) (s t : ℝ) :
    ∃ r : EuclideanSpace ℝ (Fin 2),
      (fun | .root => r | .left .root => !₂[-a, s] | .right .root => !₂[a, t]) ∈
        feasibleSet (wholePlaneLeaves a d) := by
  simp_rw [show ∀ r : EuclideanSpace ℝ (Fin 2),
      (fun | .root => r | .left .root => !₂[-a, s] | .right .root => !₂[a, t]) =
        beta4 r !₂[-a, s] !₂[a, t] from fun r ↦ funext (treeFour_elim rfl rfl rfl)]
  rw [wholePlaneLeaves, exists_root_treeFour_iff,
    dist_vec_sq_eq (-a) s (-a - d) 0 (d ^ 2 + s ^ 2) (by ring),
    dist_vec_sq_eq (-a) s (-a + d) 0 (d ^ 2 + s ^ 2) (by ring),
    dist_vec_sq_eq a t (a - d) 0 (d ^ 2 + t ^ 2) (by ring),
    dist_vec_sq_eq a t (a + d) 0 (d ^ 2 + t ^ 2) (by ring),
    dist_vec_sq_eq (-a) s a t (4 * a ^ 2 + (t - s) ^ 2) (by ring)]
  have h1 : |√(d ^ 2 + t ^ 2) - √(d ^ 2 + s ^ 2)| ≤ √((t - s) ^ 2) := by
    rw [sq_sub_sqrt_le_iff (by positivity) (by positivity) (by positivity)]
    have hmul : d ^ 2 + s * t ≤ √((d ^ 2 + t ^ 2) * (d ^ 2 + s ^ 2)) := by
      by_cases hsign : 0 ≤ d ^ 2 + s * t
      · rw [← sq_le_sq₀ hsign (by positivity), Real.sq_sqrt (by positivity)]
        nlinarith [sq_nonneg (s - t), sq_nonneg d]
      · exact le_trans (lt_of_not_ge hsign).le (by positivity)
    linarith
  have ha : 0 < a := lt_trans hd hda
  exact ⟨rfl, rfl, le_trans h1 (Real.sqrt_le_sqrt (by nlinarith))⟩

/-- Surjectivity of `(β (.left .root) 1, β (.right .root) 1)` on
`feasibleSet (wholePlaneLeaves a d)` onto `ℝ × ℝ`. -/
theorem feasibleSet_wholePlaneLeaves_surjective {a d : ℝ} (hd : 0 < d) (hda : d < a)
    (p : ℝ × ℝ) :
    ∃ β ∈ feasibleSet (wholePlaneLeaves a d),
      β (.left .root) 1 = p.1 ∧ β (.right .root) 1 = p.2 := by
  obtain ⟨r, hr⟩ := wholePlane_admissible hd hda p.1 p.2
  exact ⟨_, hr, rfl, rfl⟩

end WholePlane

/-! ### 2. Quartic Oval Hole (`eqDisconnectedness4`) -/

section QuarticOval

/-- Leaf placement `A = (-a, 0)`, `B = (a, 0)`, `C = (0, -c)`, `D = (0, c)` on `treeFour`. -/
def quarticOvalLeaves (a c : ℝ) : LeafVertex treeFour → EuclideanSpace ℝ (Fin 2) :=
  leaves4 !₂[-a, 0] !₂[a, 0] !₂[0, -c] !₂[0, c]

/-- Admissible `(s, t)`-region `{ (s, t) | ∃ r, beta4 r !₂[0, s] !₂[t, 0] ∈ feasibleSet }` for
`quarticOvalLeaves a c`. -/
def quarticOvalAdmissible (a c : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ r : EuclideanSpace ℝ (Fin 2),
    beta4 r !₂[0, p.1] !₂[p.2, 0] ∈ feasibleSet (quarticOvalLeaves a c)}

/-- Admissibility equivalence for `quarticOvalLeaves a c`:
`s^2 * t^2 + c^2 * s^2 + a^2 * t^2 ≥ (a^2 - c^2)^2 / 4`. -/
theorem exists_root_quarticOvalLeaves_iff (a c s t : ℝ) :
    (∃ r : EuclideanSpace ℝ (Fin 2),
      (fun | .root => r | .left .root => !₂[0, s] | .right .root => !₂[t, 0]) ∈
        feasibleSet (quarticOvalLeaves a c)) ↔
      s ^ 2 * t ^ 2 + c ^ 2 * s ^ 2 + a ^ 2 * t ^ 2 ≥ (a ^ 2 - c ^ 2) ^ 2 / 4 := by
  simp_rw [show ∀ r : EuclideanSpace ℝ (Fin 2),
      (fun | .root => r | .left .root => !₂[0, s] | .right .root => !₂[t, 0]) =
        beta4 r !₂[0, s] !₂[t, 0] from fun r ↦ funext (treeFour_elim rfl rfl rfl)]
  rw [quarticOvalLeaves, exists_root_treeFour_iff,
    dist_vec_sq_eq 0 s (-a) 0 (a ^ 2 + s ^ 2) (by ring),
    dist_vec_sq_eq 0 s a 0 (a ^ 2 + s ^ 2) (by ring),
    dist_vec_sq_eq t 0 0 (-c) (c ^ 2 + t ^ 2) (by ring),
    dist_vec_sq_eq t 0 0 c (c ^ 2 + t ^ 2) (by ring),
    dist_vec_sq_eq 0 s t 0 (t ^ 2 + s ^ 2) (by ring)]
  simp only [true_and]
  rw [abs_sub_comm, sq_sub_sqrt_le_iff (by positivity) (by positivity) (by positivity),
    show a ^ 2 + s ^ 2 + (c ^ 2 + t ^ 2) - (t ^ 2 + s ^ 2) = a ^ 2 + c ^ 2 by ring,
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Membership characterization of `quarticOvalAdmissible a c`. -/
theorem mem_quarticOvalAdmissible_iff (a c s t : ℝ) :
    (s, t) ∈ quarticOvalAdmissible a c ↔
      s ^ 2 * t ^ 2 + c ^ 2 * s ^ 2 + a ^ 2 * t ^ 2 ≥ (a ^ 2 - c ^ 2) ^ 2 / 4 := by
  have h := exists_root_quarticOvalLeaves_iff a c s t
  simp_rw [show ∀ r : EuclideanSpace ℝ (Fin 2),
      (fun | .root => r | .left .root => !₂[0, s] | .right .root => !₂[t, 0]) =
        beta4 r !₂[0, s] !₂[t, 0] from fun r ↦ funext (treeFour_elim rfl rfl rfl)] at h
  simpa only [quarticOvalAdmissible, Set.mem_ofPred_eq] using h

/-- The origin `(0, 0)` is excluded from `quarticOvalAdmissible a c` when `a, c > 0` and
`c ≠ a`. -/
theorem quarticOval_origin_not_admissible {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hne : c ≠ a) :
    (0, 0) ∉ quarticOvalAdmissible a c := by
  rw [mem_quarticOvalAdmissible_iff]
  have hne2 : a ^ 2 - c ^ 2 ≠ 0 := by
    intro h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sub_eq_zero.1 h) with h1 | h1
    · exact hne h1.symm
    · linarith
  have hpos : 0 < (a ^ 2 - c ^ 2) ^ 2 / 4 := div_pos (sq_pos_of_ne_zero hne2) (by norm_num)
  linarith

private lemma quarticOval_exterior_subset {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ ∀ s t : ℝ, R ^ 2 ≤ s ^ 2 + t ^ 2 → (s, t) ∈ quarticOvalAdmissible a c := by
  set m := min a c
  have hm : 0 < m := lt_min ha hc
  set R := (a ^ 2 + c ^ 2) / (2 * m) + 1
  refine ⟨R, by positivity, fun s t hst ↦ ?_⟩
  rw [mem_quarticOvalAdmissible_iff]
  have hmR : (a ^ 2 + c ^ 2) / 2 ≤ m * R := by
    have : m * R = (a ^ 2 + c ^ 2) / 2 + m := by dsimp [R]; field_simp
    linarith
  have hm_sq : (a ^ 2 - c ^ 2) ^ 2 / 4 ≤ m ^ 2 * R ^ 2 := by
    have h1 : ((a ^ 2 + c ^ 2) / 2) ^ 2 ≤ (m * R) ^ 2 := pow_le_pow_left₀ (by positivity) hmR 2
    nlinarith [sq_nonneg a, sq_nonneg c]
  have hm2_le : m ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hm.le (min_le_right a c) 2
  have hm2_le' : m ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hm.le (min_le_left a c) 2
  have hst' : m ^ 2 * R ^ 2 ≤ m ^ 2 * (s ^ 2 + t ^ 2) := mul_le_mul_of_nonneg_left hst (sq_nonneg m)
  nlinarith [sq_nonneg s, sq_nonneg t]

/-- There exists `R > 0` such that the entire circle `s^2 + t^2 = R^2` (enclosing the excluded
origin `(0, 0)`) lies inside `quarticOvalAdmissible a c`. -/
theorem quarticOval_circle_subset {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ R : ℝ, 0 < R ∧ ∀ s t : ℝ, s ^ 2 + t ^ 2 = R ^ 2 → (s, t) ∈ quarticOvalAdmissible a c := by
  obtain ⟨R, hR, hsub⟩ := quarticOval_exterior_subset ha hc
  exact ⟨R, hR, fun s t hst ↦ hsub s t (le_of_eq hst.symm)⟩

/-- Path-connectedness of the quartic oval exterior `quarticOvalAdmissible a c`. -/
theorem isPathConnected_quarticOvalAdmissible {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hne : c ≠ a) : IsPathConnected (quarticOvalAdmissible a c) := by
  obtain ⟨R, hR, hsub⟩ := quarticOval_exterior_subset ha hc
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have hsph : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    isPathConnected_sphere hrank 0 hR.le
  let toPair : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (x 0, x 1)
  have hcont : Continuous toPair :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  have hcirc_pc : IsPathConnected {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = R ^ 2} := by
    have him : toPair '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R =
        {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = R ^ 2} := by
      ext p
      simp only [Set.mem_image, EuclideanSpace.sphere_zero_eq R hR.le, Fin.sum_univ_two,
        Set.mem_ofPred_eq, toPair]
      exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ hx,
        fun hp ↦ ⟨!₂[p.1, p.2], by simpa using hp, Prod.ext rfl rfl⟩⟩
    rw [← him]; exact hsph.image hcont
  have hcirc_sub : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = R ^ 2} ⊆ quarticOvalAdmissible a c :=
    fun p hp ↦ hsub p.1 p.2 (le_of_eq hp.symm)
  refine ⟨(R, 0), hcirc_sub (by simp), fun p hp ↦ ?_⟩
  have hp0 : p ≠ (0, 0) := fun heq ↦ quarticOval_origin_not_admissible ha hc hne (heq ▸ hp)
  have hsum_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
    by_contra hle; have hle' := le_of_not_gt hle
    exact hp0 (Prod.ext (by nlinarith [sq_nonneg p.2]) (by nlinarith [sq_nonneg p.1]))
  set r := √(p.1 ^ 2 + p.2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.2 hsum_pos
  have hr_sq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hsum_pos.le
  set lam := R / r
  set q : ℝ × ℝ := (lam * p.1, lam * p.2)
  have hq_circ : q ∈ {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 = R ^ 2} := by
    simp only [Set.mem_ofPred_eq, q]
    rw [show (lam * p.1) ^ 2 + (lam * p.2) ^ 2 = lam ^ 2 * (p.1 ^ 2 + p.2 ^ 2) by ring, ← hr_sq]
    dsimp [lam]; field_simp
  have hj1 : JoinedIn (quarticOvalAdmissible a c) (R, 0) q :=
    (hcirc_pc.joinedIn (R, 0) (by simp) q hq_circ).mono hcirc_sub
  have hj2 : JoinedIn (quarticOvalAdmissible a c) q p := by
    refine JoinedIn.ofLine (f := fun θ : ℝ ↦
        (((1 - θ) * lam + θ) * p.1, ((1 - θ) * lam + θ) * p.2))
      (by fun_prop) (by simp [q]) (by simp) ?_
    rintro _ ⟨θ, hθ, rfl⟩
    set k := (1 - θ) * lam + θ
    by_cases hle : r ≤ R
    · have hk1 : 1 ≤ k := by
        have := (one_le_div hr_pos).2 hle; dsimp [k]; nlinarith [hθ.1, hθ.2]
      rw [mem_quarticOvalAdmissible_iff] at hp ⊢
      have hp1 : p.1 ^ 2 ≤ (k * p.1) ^ 2 := by
        simpa [mul_pow] using mul_le_mul_of_nonneg_right (by nlinarith : (1 : ℝ) ≤ k ^ 2)
          (sq_nonneg p.1)
      have hp2 : p.2 ^ 2 ≤ (k * p.2) ^ 2 := by
        simpa [mul_pow] using mul_le_mul_of_nonneg_right (by nlinarith : (1 : ℝ) ≤ k ^ 2)
          (sq_nonneg p.2)
      nlinarith [mul_le_mul hp1 hp2 (sq_nonneg _) (sq_nonneg _), sq_nonneg a, sq_nonneg c]
    · have hkl : lam ≤ k := by
        have := (div_le_one hr_pos).2 (le_of_not_ge hle); dsimp [k]; nlinarith [hθ.1, hθ.2]
      refine hsub (k * p.1) (k * p.2) ?_
      rw [show (k * p.1) ^ 2 + (k * p.2) ^ 2 = (k * r) ^ 2 by
        rw [mul_pow, mul_pow, ← mul_add, ← hr_sq]; ring]
      have hRk : R ≤ k * r := by
        have h1 : lam * r = R := div_mul_cancel₀ R hr_pos.ne'
        nlinarith [mul_le_mul_of_nonneg_right hkl hr_pos.le]
      exact pow_le_pow_left₀ hR.le hRk 2
  exact hj1.trans hj2

private lemma not_simplyConnectedSpace_of_circle_retract {X : Type*} [TopologicalSpace X]
    (ι : C(Circle, X)) (ρ : C(X, Circle)) (hρι : ρ.comp ι = ContinuousMap.id Circle) :
    ¬ SimplyConnectedSpace X := by
  intro hX
  let γ : FundamentalGroup Circle 1 :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)
  have h1 : FundamentalGroup.mapOfEq ι rfl γ = 1 := Subsingleton.elim _ _
  have h2 := FundamentalGroup.mapOfEq_mapOfEq_of_comp_eq_id ρ ι rfl
    (DFunLike.congr_fun hρι 1) hρι γ
  rw [h1, map_one] at h2
  have h3 := congrArg (Circle.fundamentalGroupMulEquiv 1) h2
  rw [map_one, Circle.fundamentalGroupMulEquiv_expLoop] at h3
  exact one_ne_zero (congrArg Multiplicative.toAdd h3).symm

private lemma exists_circle_retract_quarticOvalAdmissible {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hne : c ≠ a) :
    ∃ (ι : C(Circle, ↥(quarticOvalAdmissible a c)))
      (ρ : C(↥(quarticOvalAdmissible a c), Circle)),
      ρ.comp ι = ContinuousMap.id Circle := by
  obtain ⟨R, hR, hcirc⟩ := quarticOval_circle_subset ha hc
  have hι_mem : ∀ z : Circle, (R * z.1.re, R * z.1.im) ∈ quarticOvalAdmissible a c := fun z ↦ by
    refine hcirc _ _ ?_
    have hz1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    have hns : z.1.re ^ 2 + z.1.im ^ 2 = 1 := by
      have h1 := Complex.normSq_eq_norm_sq z.1
      rw [Complex.normSq_apply, hz1] at h1
      nlinarith
    nlinarith
  let ι : C(Circle, ↥(quarticOvalAdmissible a c)) :=
    ⟨fun z ↦ ⟨(R * z.1.re, R * z.1.im), hι_mem z⟩,
      Continuous.subtype_mk
        ((continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val)).prodMk
          (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val))) _⟩
  let toComplex : ↥(quarticOvalAdmissible a c) → ℂ :=
    fun p ↦ (p.1.1 : ℂ) + (p.1.2 : ℂ) * Complex.I
  have htoC_cont : Continuous toComplex := by fun_prop
  have htoC_ne : ∀ p : ↥(quarticOvalAdmissible a c), toComplex p ≠ 0 := fun p hp0 ↦ by
    have h1 : p.1.1 = 0 := by simpa [toComplex] using congrArg Complex.re hp0
    have h2 : p.1.2 = 0 := by simpa [toComplex] using congrArg Complex.im hp0
    have hp00 : p.1 = (0, 0) := Prod.ext h1 h2
    exact quarticOval_origin_not_admissible ha hc hne (hp00 ▸ p.2)
  have hρ_mem : ∀ p : ↥(quarticOvalAdmissible a c),
      (‖toComplex p‖⁻¹ : ℝ) • toComplex p ∈ Metric.sphere (0 : ℂ) 1 := fun p ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (htoC_ne p))]
  let ρ : C(↥(quarticOvalAdmissible a c), Circle) :=
    ⟨fun p ↦ ⟨(‖toComplex p‖⁻¹ : ℝ) • toComplex p, hρ_mem p⟩,
      Continuous.subtype_mk
        (((continuous_norm.comp htoC_cont).inv₀
          (fun p ↦ norm_ne_zero_iff.2 (htoC_ne p))).smul htoC_cont) _⟩
  refine ⟨ι, ρ, ?_⟩
  ext z
  have hw : toComplex (ι z) = R • z.1 := by
    apply Complex.ext <;> simp [toComplex, ι] <;> rfl
  have hnorm : ‖toComplex (ι z)‖ = R := by
    rw [hw, norm_smul, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.1 z.2, mul_one]
  change ((‖toComplex (ι z)‖⁻¹ : ℝ) • toComplex (ι z) : ℂ) = z.1
  rw [hnorm, hw, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

/-- The admissible `(s, t)`-region `quarticOvalAdmissible a c` is not a simply connected space when
`a, c > 0` and `c ≠ a`. -/
theorem not_simplyConnectedSpace_quarticOvalAdmissible {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hne : c ≠ a) : ¬ SimplyConnectedSpace ↥(quarticOvalAdmissible a c) := by
  obtain ⟨ι, ρ, hρι⟩ := exists_circle_retract_quarticOvalAdmissible ha hc hne
  exact not_simplyConnectedSpace_of_circle_retract ι ρ hρι

/-- The admissible `(s, t)`-region `quarticOvalAdmissible a c` is not simply connected as a subset
of `ℝ × ℝ` when `a, c > 0` and `c ≠ a`. -/
theorem not_isSimplyConnected_quarticOvalAdmissible {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hne : c ≠ a) : ¬ IsSimplyConnected (quarticOvalAdmissible a c) :=
  fun h ↦ not_simplyConnectedSpace_quarticOvalAdmissible ha hc hne h.simplyConnectedSpace

private noncomputable def quarticOvalRoot (a c : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let L := √(p.1 ^ 2 + p.2 ^ 2)
  let d := √(c ^ 2 + p.2 ^ 2) - √(a ^ 2 + p.1 ^ 2)
  let θ := (L + d) / (2 * L)
  !₂[0, p.1] + θ • (!₂[p.2, 0] - !₂[0, p.1])

private noncomputable def quarticOvalLiftMap (a c : ℝ) (p : ℝ × ℝ) :
    InnerVertex treeFour → EuclideanSpace ℝ (Fin 2) :=
  beta4 (quarticOvalRoot a c p) !₂[0, p.1] !₂[p.2, 0]

private lemma quarticOval_sum_sq_pos {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hne : c ≠ a)
    {p : ℝ × ℝ} (hp : p ∈ quarticOvalAdmissible a c) : 0 < p.1 ^ 2 + p.2 ^ 2 := by
  have hp0 : p ≠ (0, 0) := fun h0 ↦ quarticOval_origin_not_admissible ha hc hne (h0 ▸ hp)
  by_contra hle; have hle' := le_of_not_gt hle
  exact hp0 (Prod.ext (by nlinarith [sq_nonneg p.2]) (by nlinarith [sq_nonneg p.1]))

private lemma quarticOvalLiftMap_mem {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hne : c ≠ a)
    {p : ℝ × ℝ} (hp : p ∈ quarticOvalAdmissible a c) :
    quarticOvalLiftMap a c p ∈ feasibleSet (quarticOvalLeaves a c) := by
  have hsum_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := quarticOval_sum_sq_pos ha hc hne hp
  rcases p with ⟨s, t⟩; dsimp only at hsum_pos
  set x : EuclideanSpace ℝ (Fin 2) := !₂[0, s]
  set y : EuclideanSpace ℝ (Fin 2) := !₂[t, 0]
  set L : ℝ := √(s ^ 2 + t ^ 2)
  have hL_pos : 0 < L := Real.sqrt_pos.2 hsum_pos
  have hxy : dist x y = L := dist_vec_sq_eq 0 s t 0 (s ^ 2 + t ^ 2) (by ring)
  set d : ℝ := √(c ^ 2 + t ^ 2) - √(a ^ 2 + s ^ 2)
  have hd_le : |d| ≤ L := by
    obtain ⟨r₀, hr₀⟩ := hp
    have htri := ((exists_root_treeFour_iff !₂[-a, 0] !₂[a, 0] !₂[0, -c] !₂[0, c] x y).1
      ⟨r₀, hr₀⟩).2.2
    rwa [dist_vec_sq_eq t 0 0 (-c) (c ^ 2 + t ^ 2) (by ring),
      dist_vec_sq_eq 0 s (-a) 0 (a ^ 2 + s ^ 2) (by ring), hxy] at htri
  obtain ⟨hd1, hd2⟩ := abs_le.1 hd_le
  set θ : ℝ := (L + d) / (2 * L)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by positivity)
  have hθ1 : θ ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hx : dist (x + θ • (y - x)) x = θ * L := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ0,
      norm_sub_rev, ← dist_eq_norm, hxy]
  have hy : dist (x + θ • (y - x)) y = (1 - θ) * L := by
    have hvec : x + θ • (y - x) - y = (θ - 1) • (y - x) := by module
    rw [dist_eq_norm, hvec, norm_smul, Real.norm_of_nonpos (sub_nonpos.2 hθ1), neg_sub,
      norm_sub_rev, ← dist_eq_norm, hxy]
  have hdiff : dist (x + θ • (y - x)) x - dist (x + θ • (y - x)) y = d := by
    rw [hx, hy]; dsimp [θ]; field_simp [hL_pos.ne']; ring
  rw [quarticOvalLiftMap, quarticOvalLeaves, mem_feasibleSet_treeFour_iff]
  simp only [beta4_root, beta4_left, beta4_right,
    dist_vec_sq_eq 0 s (-a) 0 (a ^ 2 + s ^ 2) (by ring),
    dist_vec_sq_eq 0 s a 0 (a ^ 2 + s ^ 2) (by ring),
    dist_vec_sq_eq t 0 0 (-c) (c ^ 2 + t ^ 2) (by ring),
    dist_vec_sq_eq t 0 0 c (c ^ 2 + t ^ 2) (by ring), true_and]
  change dist (x + θ • (y - x)) x + √(a ^ 2 + s ^ 2) =
    dist (x + θ • (y - x)) y + √(c ^ 2 + t ^ 2)
  linarith [hdiff]

private lemma continuous_quarticOvalLiftMap {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hne : c ≠ a) :
    Continuous (fun p : ↥(quarticOvalAdmissible a c) ↦ quarticOvalLiftMap a c p.1) := by
  let e1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e2 : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have he1 : ∀ u : ℝ, (!₂[u, 0] : EuclideanSpace ℝ (Fin 2)) = u • e1 := fun u ↦ by
    ext i; fin_cases i <;> simp [e1]
  have he2 : ∀ v : ℝ, (!₂[0, v] : EuclideanSpace ℝ (Fin 2)) = v • e2 := fun v ↦ by
    ext i; fin_cases i <;> simp [e2]
  let θFun : ↥(quarticOvalAdmissible a c) → ℝ := fun p ↦
    (√(p.1.1 ^ 2 + p.1.2 ^ 2) + (√(c ^ 2 + p.1.2 ^ 2) - √(a ^ 2 + p.1.1 ^ 2))) /
      (2 * √(p.1.1 ^ 2 + p.1.2 ^ 2))
  have hθ_cont : Continuous θFun := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
    have hpos : 0 < √(p.1.1 ^ 2 + p.1.2 ^ 2) :=
      Real.sqrt_pos.2 (quarticOval_sum_sq_pos ha hc hne p.2)
    positivity
  have hx_cont : Continuous (fun p : ↥(quarticOvalAdmissible a c) ↦ p.1.1 • e2) :=
    (continuous_fst.comp continuous_subtype_val).smul continuous_const
  have hy_cont : Continuous (fun p : ↥(quarticOvalAdmissible a c) ↦ p.1.2 • e1) :=
    (continuous_snd.comp continuous_subtype_val).smul continuous_const
  have hr_cont : Continuous (fun p : ↥(quarticOvalAdmissible a c) ↦
      p.1.1 • e2 + θFun p • (p.1.2 • e1 - p.1.1 • e2)) :=
    hx_cont.add (hθ_cont.smul (hy_cont.sub hx_cont))
  have hfn : (fun p : ↥(quarticOvalAdmissible a c) ↦ quarticOvalLiftMap a c p.1) =
      fun p ↦ beta4 (p.1.1 • e2 + θFun p • (p.1.2 • e1 - p.1.1 • e2))
        (p.1.1 • e2) (p.1.2 • e1) := by
    funext p; refine funext (treeFour_elim ?_ ?_ ?_) <;>
      simp [quarticOvalLiftMap, quarticOvalRoot, θFun, ← he1, ← he2]
  rw [hfn]
  exact continuous_pi (treeFour_elim hr_cont hx_cont hy_cont)

private lemma feasibleSet_quarticOvalLeaves_param {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    {β : InnerVertex treeFour → EuclideanSpace ℝ (Fin 2)}
    (hβ : β ∈ feasibleSet (quarticOvalLeaves a c)) :
    (β (.left .root) 1, β (.right .root) 0) ∈ quarticOvalAdmissible a c := by
  have hmem := (mem_feasibleSet_treeFour_iff _ _ _ _ β).1 hβ
  have hx0 : β (.left .root) 0 = 0 := bisector_vertical_eq_zero ha.ne' hmem.1
  have hy1 : β (.right .root) 1 = 0 := bisector_horizontal_eq_zero hc.ne' hmem.2.1
  have hX : β (.left .root) = !₂[0, β (.left .root) 1] := by
    ext i; fin_cases i <;> [exact hx0; rfl]
  have hY : β (.right .root) = !₂[β (.right .root) 0, 0] := by
    ext i; fin_cases i <;> [rfl; exact hy1]
  refine ⟨β .root, ?_⟩
  rwa [show beta4 (β .root) !₂[0, β (.left .root) 1] !₂[β (.right .root) 0, 0] = β from
    funext (treeFour_elim rfl hX.symm hY.symm)]

/-- The feasible set `feasibleSet (quarticOvalLeaves a c)` is not a simply connected space when
`a, c > 0` and `c ≠ a`. -/
theorem not_simplyConnectedSpace_feasibleSet_quarticOvalLeaves {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hne : c ≠ a) :
    ¬ SimplyConnectedSpace ↥(feasibleSet (quarticOvalLeaves a c)) := by
  obtain ⟨ι, ρ, hρι⟩ := exists_circle_retract_quarticOvalAdmissible ha hc hne
  let L : C(↥(quarticOvalAdmissible a c), ↥(feasibleSet (quarticOvalLeaves a c))) :=
    ⟨fun p ↦ ⟨quarticOvalLiftMap a c p.1, quarticOvalLiftMap_mem ha hc hne p.2⟩,
      Continuous.subtype_mk (continuous_quarticOvalLiftMap ha hc hne) _⟩
  let π : C(↥(feasibleSet (quarticOvalLeaves a c)), ↥(quarticOvalAdmissible a c)) :=
    ⟨fun β ↦ ⟨(β.1 (.left .root) 1, β.1 (.right .root) 0),
        feasibleSet_quarticOvalLeaves_param ha hc β.2⟩, by
      refine Continuous.subtype_mk ?_ _
      have hc1 : Continuous (fun β : InnerVertex treeFour → EuclideanSpace ℝ (Fin 2) ↦
          β (.left .root) 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
          (continuous_apply (.left .root : InnerVertex treeFour))
      have hc0 : Continuous (fun β : InnerVertex treeFour → EuclideanSpace ℝ (Fin 2) ↦
          β (.right .root) 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
          (continuous_apply (.right .root : InnerVertex treeFour))
      exact (hc1.comp continuous_subtype_val).prodMk (hc0.comp continuous_subtype_val)⟩
  have hπL : ∀ p : ↥(quarticOvalAdmissible a c), π (L p) = p := fun p ↦
    Subtype.ext (Prod.ext (by simp [π, L, quarticOvalLiftMap])
      (by simp [π, L, quarticOvalLiftMap]))
  refine not_simplyConnectedSpace_of_circle_retract (L.comp ι) (ρ.comp π)
    (ContinuousMap.ext fun z ↦ ?_)
  change ρ (π (L (ι z))) = (ContinuousMap.id Circle) z
  rw [hπL]
  exact DFunLike.congr_fun hρι z

/-- The feasible set `feasibleSet (quarticOvalLeaves a c)` is not simply connected when `a, c > 0`
and `c ≠ a`. -/
theorem not_isSimplyConnected_feasibleSet_quarticOvalLeaves {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hne : c ≠ a) : ¬ IsSimplyConnected (feasibleSet (quarticOvalLeaves a c)) :=
  fun h ↦ not_simplyConnectedSpace_feasibleSet_quarticOvalLeaves ha hc hne h.simplyConnectedSpace

end QuarticOval

end Papers.arxiv_2408_11385

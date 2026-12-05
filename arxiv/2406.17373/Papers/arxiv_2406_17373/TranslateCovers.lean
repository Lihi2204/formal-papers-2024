module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Raja, "Covering $B_X$ by finitely
   many convex sets", arXiv:2406.17373, https://arxiv.org/abs/2406.17373. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matias Raja,
"Covering $B_X$ by finitely many convex sets", arXiv:2406.17373,
https://arxiv.org/abs/2406.17373. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2406_17373/README.md.
-/

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2406_17373.Defs

import Mathlib.Analysis.Convex.Uniform
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Cofinite

/-!
# Covering the Unit Ball by Translates of a Convex Set

Formalization of Section 4 of Matias Raja, *Covering $B_X$ by finitely many convex sets*,
`arXiv:2406.17373` (`main.tex`, lines 249–335).

We prove an asymmetric Mazur-type finite-codimensional projection bound with respect to the
Minkowski functional (`gauge`) of a bounded convex neighborhood of the origin, deduce finite
difference-set coverings of finite-codimensional unit balls when finitely many translates of $A$
cover $B_X$, obtain finite-codimensional balls of every radius $r \in [0, 1/2)$ in balanced closed
convex sets covering $B_X$ up to a finite or compact set, and establish the Hilbert-space
perturbation theorem together with the planar regular-hexagon witness, the finite-dimensional
counterexample to the unguarded Hilbert statement, and the $\ell_2(\mathbb{N})$ ellipsoid-and-box
sharpness witness. All results are proved under standard Lean axioms.

## Main declarations

- **Asymmetric Mazur projection and finite translate covers** (`Papers.arxiv_2406_17373`):
  - `exists_finCodim_proj_gauge_le`, `exists_finCodim_subspace_ball_subset_sub_finset_add_ball`.
  - `hexagonNormal`, `hexagonSet`, `hexagonVertices`, `convex_hexagonSet`,
    `hexagonVertices_subset_hexagonSet`, `hexagonSet_subset_closedBall`,
    `closedBall_subset_hexagonSet_sub_vertices`.
- **Balanced convex corollaries and Hilbert-space compact perturbations**:
  - `containsFinCodimBall_of_closedBall_subset_add_finset`,
    `containsFinCodimBall_of_closedBall_subset_add_compact`.
  - `exists_finCodim_subspace_ball_subset_add_ball_of_hilbert`,
    `erratumProp45_finDim_counterexample`.
  - `hilbertEllipsoidSet`, `hilbertCompactBox`, `hilbertEllipsoidSet_subset_closedBall`,
    `convex_hilbertEllipsoidSet`, `isCompact_hilbertCompactBox`,
    `closedBall_subset_hilbertEllipsoidSet_add_hilbertCompactBox`,
    `not_exists_finCodim_subspaceUnitBall_subset_hilbertEllipsoidSet`.

## Source correspondence

- Section 4, Proposition 4.1 (`main.tex`, lines 253–264): `exists_finCodim_proj_gauge_le`.
- Section 4, Theorem 4.2 (`\label{teo_H}`, lines 268–291):
  `exists_finCodim_subspace_ball_subset_sub_finset_add_ball`, `hexagonSet`, `hexagonVertices`,
  `closedBall_subset_hexagonSet_sub_vertices`.
- Section 4, Corollaries 4.3–4.4 (`\label{coro_half}`, lines 293–308):
  `containsFinCodimBall_of_closedBall_subset_add_finset`,
  `containsFinCodimBall_of_closedBall_subset_add_compact`.
- Section 4, Proposition 4.5 and $\ell_2$ example (lines 314–335):
  `exists_finCodim_subspace_ball_subset_add_ball_of_hilbert`, `hilbertEllipsoidSet`,
  `hilbertCompactBox`, `not_exists_finCodim_subspaceUnitBall_subset_hilbertEllipsoidSet`.

## Formalization Notes

- In Proposition 4.5 (`main.tex`, lines 314–317), $X$ is stated only to be a Hilbert space without
  requiring $\dim X = \infty$; in finite dimensions the trivial subspace $Y = \{0\}$ has empty unit
  sphere $S_Y = \emptyset$ while $0 \in B_Y$, and the statement fails in $\mathbb{R}^1$ as shown by
  `erratumProp45_finDim_counterexample`.
-/

public section

open scoped Pointwise ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2406_17373

/-! ### Asymmetric Mazur-type finite-codimensional projections -/

section GaugeProjection

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma exists_dual_le_gauge_and_apply_eq_one {A : Set X} (hA_conv : Convex ℝ A)
    (hA_int : (0 : X) ∈ interior A) {u : X} (hu : gauge A u = 1) :
    ∃ f : StrongDual ℝ X, (∀ w : X, f w ≤ gauge A w) ∧ f u = 1 := by
  have hA_nhds : A ∈ nhds (0 : X) := mem_interior_iff_mem_nhds.mp hA_int
  have hu_notMem : u ∉ interior A := by
    intro hu_in
    have hlt := (gauge_lt_one_iff_mem_interior hA_conv hA_nhds).mpr hu_in
    linarith
  obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point hA_conv.interior isOpen_interior hu_notMem
  have hgu_pos : 0 < g u := by simpa using hg 0 hA_int
  let f : StrongDual ℝ X := (g u)⁻¹ • g
  have hfu : f u = 1 := by
    change (g u)⁻¹ * g u = 1
    exact inv_mul_cancel₀ hgu_pos.ne'
  refine ⟨f, fun w ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_, hfu⟩
  let c : ℝ := gauge A w + ε
  have hc_pos : 0 < c := add_pos_of_nonneg_of_pos (gauge_nonneg w) hε
  have hcw_gauge : gauge A (c⁻¹ • w) < 1 := by
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hc_pos.le), smul_eq_mul]
    calc
      c⁻¹ * gauge A w < c⁻¹ * c := mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hε)
        (inv_pos.mpr hc_pos)
      _ = 1 := inv_mul_cancel₀ hc_pos.ne'
  have hcw_int : c⁻¹ • w ∈ interior A :=
    (gauge_lt_one_iff_mem_interior hA_conv hA_nhds).mp hcw_gauge
  have hfcw_lt : f (c⁻¹ • w) < 1 := by
    calc
      f (c⁻¹ • w) = (g u)⁻¹ * g (c⁻¹ • w) := rfl
      _ < (g u)⁻¹ * g u := mul_lt_mul_of_pos_left (hg _ hcw_int) (inv_pos.mpr hgu_pos)
      _ = 1 := inv_mul_cancel₀ hgu_pos.ne'
  have hmul : c⁻¹ * f w < 1 := by simpa [map_smul, smul_eq_mul] using hfcw_lt
  simpa [c] using (inv_mul_lt_iff₀ hc_pos).mp hmul

private lemma exists_finCodim_gauge_le_mul_add {A : Set X} (hA_conv : Convex ℝ A)
    (hA_bdd : Bornology.IsBounded A) (hA_int : (0 : X) ∈ interior A) (F : Submodule ℝ X)
    [FiniteDimensional ℝ F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : Submodule ℝ X, FiniteDimensional ℝ (X ⧸ Y) ∧
      ∀ x ∈ F, ∀ y ∈ Y, gauge A x ≤ (1 + δ) * gauge A (x + y) := by
  classical
  have hA_nhds : A ∈ nhds (0 : X) := mem_interior_iff_mem_nhds.mp hA_int
  have hA_abs : Absorbent ℝ A := absorbent_nhds_zero hA_nhds
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hA_nhds
  obtain ⟨R, hR_pos, hA_sub_R⟩ := hA_bdd.subset_closedBall_lt 0 (0 : X)
  let S : Set F := {x : F | gauge A (x : X) = 1}
  have hS_closed : IsClosed S :=
    isClosed_eq ((continuous_gauge hA_conv hA_nhds).comp continuous_subtype_val) continuous_const
  have hS_sub_R : S ⊆ Metric.closedBall (0 : F) R := by
    intro x hx
    have hle := le_gauge_of_subset_closedBall hA_abs hR_pos.le hA_sub_R (x := (x : X))
    rw [hx, div_le_one hR_pos] at hle
    simpa [Metric.mem_closedBall, dist_zero_right] using hle
  have hS_comp : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hS_closed (Metric.isBounded_closedBall.subset hS_sub_R)
  have h1δ_pos : 0 < 1 + δ := by linarith
  let δ' : ℝ := 1 - (1 + δ)⁻¹
  have hδ'_pos : 0 < δ' := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  let η : ℝ := r * δ'
  have hη_pos : 0 < η := mul_pos hr_pos hδ'_pos
  obtain ⟨tFin, ht_cov⟩ := hS_comp.elim_finite_subcover
    (fun u : S ↦ Metric.ball u.1 η) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hη_pos⟩)
  have hdual : ∀ i : ↥tFin, ∃ f : StrongDual ℝ X,
      (∀ w : X, f w ≤ gauge A w) ∧ f (i.1.1 : X) = 1 := fun i ↦
    exists_dual_le_gauge_and_apply_eq_one hA_conv hA_int i.1.2
  let φ : ↥tFin → StrongDual ℝ X := fun i ↦ (hdual i).choose
  have hφ_le : ∀ (i : ↥tFin) (w : X), φ i w ≤ gauge A w := fun i ↦ (hdual i).choose_spec.1
  have hφ_one : ∀ i : ↥tFin, φ i (i.1.1 : X) = 1 := fun i ↦ (hdual i).choose_spec.2
  let Φ : X →ₗ[ℝ] (↥tFin → ℝ) := LinearMap.pi fun i ↦ (φ i).toLinearMap
  let Y : Submodule ℝ X := LinearMap.ker Φ
  refine ⟨Y, Submodule.CoFG.ker Φ, fun x hxF y hyY ↦ ?_⟩
  rcases eq_or_lt_of_le (gauge_nonneg (s := A) x) with hx0 | hx_pos
  · rw [← hx0]
    exact mul_nonneg h1δ_pos.le (gauge_nonneg (x + y))
  · let c : ℝ := (gauge A x)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hx_pos
    let x' : F := c • ⟨x, hxF⟩
    have hx'_coe : (x' : X) = c • x := rfl
    have hx'_mem : x' ∈ S := by
      change gauge A (c • x) = 1
      rw [gauge_smul_of_nonneg hc_pos.le, smul_eq_mul, inv_mul_cancel₀ hx_pos.ne']
    have hx'_cov := ht_cov hx'_mem
    rw [Set.mem_iUnion₂] at hx'_cov
    rcases hx'_cov with ⟨u, hut, hdist⟩
    let i : ↥tFin := ⟨u, hut⟩
    have hnorm_lt : ‖(i.1.1 : X) - (x' : X)‖ < r * δ' := by
      have hd : dist x' u.1 < η := Metric.mem_ball.mp hdist
      rwa [dist_comm, Subtype.dist_eq, dist_eq_norm] at hd
    have hgauge_diff : gauge A ((i.1.1 : X) - (x' : X)) < δ' :=
      lt_of_mul_lt_mul_left (mul_gauge_le_norm hball_sub |>.trans_lt hnorm_lt) hr_pos.le
    have hcy_mem : c • y ∈ Y := Y.smul_mem c hyY
    have hφ_cy : φ i (c • y) = 0 := congr_fun (LinearMap.mem_ker.mp hcy_mem) i
    have h1_le : 1 ≤ gauge A ((i.1.1 : X) + c • y) := by
      calc
        1 = φ i (i.1.1 : X) + φ i (c • y) := by rw [hφ_one i, hφ_cy, add_zero]
        _ = φ i ((i.1.1 : X) + c • y) := (map_add (φ i) _ _).symm
        _ ≤ gauge A ((i.1.1 : X) + c • y) := hφ_le i _
    have hsplit : (i.1.1 : X) + c • y = ((i.1.1 : X) - (x' : X)) + c • (x + y) := by
      rw [hx'_coe, smul_add]
      abel
    have hsubadd : gauge A ((i.1.1 : X) + c • y) ≤
        gauge A ((i.1.1 : X) - (x' : X)) + c * gauge A (x + y) := by
      rw [hsplit]
      exact (gauge_add_le hA_conv hA_abs _ _).trans_eq
        (by rw [gauge_smul_of_nonneg hc_pos.le, smul_eq_mul])
    have hinv_le : (1 + δ)⁻¹ ≤ c * gauge A (x + y) := by
      have : 1 - δ' ≤ c * gauge A (x + y) := by linarith
      simpa [δ'] using this
    have hmul_c : c * gauge A x ≤ c * ((1 + δ) * gauge A (x + y)) := by
      calc
        c * gauge A x = 1 := inv_mul_cancel₀ hx_pos.ne'
        _ = (1 + δ) * (1 + δ)⁻¹ := (mul_inv_cancel₀ h1δ_pos.ne').symm
        _ ≤ (1 + δ) * (c * gauge A (x + y)) := mul_le_mul_of_nonneg_left hinv_le h1δ_pos.le
        _ = c * ((1 + δ) * gauge A (x + y)) := by ring
    exact le_of_mul_le_mul_left hmul_c hc_pos

/-- Given a bounded convex subset $A \subseteq X$ containing the origin in its interior, a
finite-dimensional subspace $F \subseteq X$, and $\delta > 0$, there exist a finite-codimensional
subspace $Y \subseteq X$ and a linear projection $P : (F \sqcup Y) \to F$ with kernel $Y$ such that
$\mathrm{gauge}_A(P z) \le (1 + \delta)\,\mathrm{gauge}_A(z)$ for every $z \in F \sqcup Y$. -/
theorem exists_finCodim_proj_gauge_le {A : Set X} (hA_conv : Convex ℝ A)
    (hA_bdd : Bornology.IsBounded A) (hA_int : (0 : X) ∈ interior A) (F : Submodule ℝ X)
    [FiniteDimensional ℝ F] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Y : Submodule ℝ X) (P : ↥(F ⊔ Y) →ₗ[ℝ] F),
      FiniteDimensional ℝ (X ⧸ Y) ∧
      (∀ x : F, P ⟨x.1, Submodule.mem_sup_left x.2⟩ = x) ∧
      LinearMap.ker P = Y.comap (F ⊔ Y).subtype ∧
      ∀ z : ↥(F ⊔ Y), gauge A (P z : X) ≤ (1 + δ) * gauge A (z : X) := by
  obtain ⟨Y, hY_cofg, hgauge⟩ := exists_finCodim_gauge_le_mul_add hA_conv hA_bdd hA_int F hδ
  have hA_abs : Absorbent ℝ A := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hA_int)
  obtain ⟨R, hR_pos, hA_sub_R⟩ := hA_bdd.subset_closedBall_lt 0 (0 : X)
  have hdisj : Disjoint F Y := by
    rw [Submodule.disjoint_def]
    intro w hwF hwY
    have hg0 : gauge A w ≤ 0 := by
      have h := hgauge w hwF (-w) (Y.neg_mem hwY)
      simpa [add_neg_cancel, gauge_zero] using h
    have hle := le_gauge_of_subset_closedBall hA_abs hR_pos.le hA_sub_R (x := w)
    have hdiv : ‖w‖ / R ≤ 0 := hle.trans hg0
    have hnorm0 : ‖w‖ ≤ 0 := by simpa using (div_le_iff₀ hR_pos).mp hdiv
    exact norm_le_zero_iff.mp hnorm0
  let Z : Submodule ℝ X := F ⊔ Y
  let F' : Submodule ℝ Z := F.comap Z.subtype
  let Y' : Submodule ℝ Z := Y.comap Z.subtype
  have hCompl : IsCompl F' Y' := by
    refine ⟨?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro z hzF hzY
      ext
      exact Submodule.disjoint_def.mp hdisj z.1 hzF hzY
    · rw [codisjoint_iff_le_sup]
      intro z _
      rcases Submodule.mem_sup.mp z.2 with ⟨x, hxF, y, hyY, hxy⟩
      let zF : Z := ⟨x, Submodule.mem_sup_left hxF⟩
      let zY : Z := ⟨y, Submodule.mem_sup_right hyY⟩
      have hz_eq : z = zF + zY := by
        ext
        exact hxy.symm
      rw [hz_eq]
      exact Submodule.add_mem_sup hxF hyY
  let toF : F' →ₗ[ℝ] F :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let P : Z →ₗ[ℝ] F := toF ∘ₗ F'.projectionOnto Y' hCompl
  refine ⟨Y, P, hY_cofg, ?_, ?_, ?_⟩
  · intro x
    let x' : F' := ⟨⟨x.1, Submodule.mem_sup_left x.2⟩, x.2⟩
    have hproj : F'.projectionOnto Y' hCompl x'.1 = x' := by
      apply Subtype.ext
      exact Submodule.projection_apply_left hCompl x'
    change toF (F'.projectionOnto Y' hCompl x'.1) = x
    rw [hproj]
    rfl
  · ext z
    simp only [LinearMap.mem_ker, P, LinearMap.comp_apply]
    constructor
    · intro hz
      have h0 : F'.projectionOnto Y' hCompl z = 0 := by
        apply Subtype.ext
        apply Subtype.ext
        exact congr_arg (fun v : F ↦ (v : X)) hz
      have h0' : F'.projection Y' hCompl z = 0 := by
        rw [Submodule.projection_apply, h0, Submodule.coe_zero]
      exact (Submodule.projection_apply_eq_zero_iff hCompl).mp h0'
    · intro hz
      have h0' : F'.projection Y' hCompl z = 0 :=
        (Submodule.projection_apply_eq_zero_iff hCompl).mpr hz
      have h0 : F'.projectionOnto Y' hCompl z = 0 := by
        apply Subtype.ext
        exact (Submodule.projection_apply hCompl z).symm.trans h0'
      rw [h0, map_zero]
  · intro z
    let zF : F' := F'.projectionOnto Y' hCompl z
    let zY : Y' := Y'.projectionOnto F' hCompl.symm z
    have hz_sum : (zF : Z) + (zY : Z) = z := Submodule.projection_add_projection_eq_self hCompl z
    have hcoe_sum : (P z : X) + (zY.1 : X) = (z : X) :=
      congr_arg Subtype.val hz_sum
    rw [← hcoe_sum]
    exact hgauge (P z : X) (P z).2 (zY.1 : X) zY.2

end GaugeProjection

/-! ### Finite translate coverings and finite difference sets -/

section FiniteTranslateCover

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma interior_nonempty_of_closedBall_subset_add_finset {D : Set X}
    (hD_closed : IsClosed D) {O : Finset X}
    (hcov : Metric.closedBall (0 : X) 1 ⊆ D + (O : Set X)) :
    (interior D).Nonempty := by
  let B : X → Set X := fun o ↦ (Homeomorph.addRight o) '' D
  have hB_closed : ∀ o ∈ O, IsClosed (B o) := fun o _ ↦
    (Homeomorph.addRight o).isClosed_image.mpr hD_closed
  have hcov_union : Metric.closedBall (0 : X) 1 ⊆ ⋃ o ∈ O, B o := by
    intro z hz
    rcases hcov hz with ⟨d, hd, o, ho, rfl⟩
    exact Set.mem_biUnion ho ⟨d, hd, rfl⟩
  have hint_ball : (interior (Metric.closedBall (0 : X) 1)).Nonempty :=
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self zero_lt_one)⟩
  have hsub := convex_subset_biUnion_interior_nonempty (convex_closedBall (0 : X) 1) hint_ball
    hB_closed hcov_union
  have h0_mem := hsub (Metric.mem_closedBall_self zero_le_one)
  rw [Set.mem_iUnion₂] at h0_mem
  rcases h0_mem with ⟨o, _, h0_o⟩
  rw [Set.mem_iUnion] at h0_o
  rcases h0_o with ⟨hint_Bo, _⟩
  rw [← (Homeomorph.addRight o).image_interior D] at hint_Bo
  exact hint_Bo.of_image

private lemma exists_finCodim_ball_subset_sub_finset_add_ball_of_zero_mem_interior {D₀ : Set X}
    (hD_conv : Convex ℝ D₀) (hD_closed : IsClosed D₀) (hD_bdd : Bornology.IsBounded D₀)
    (h0_int : (0 : X) ∈ interior D₀) (F : Submodule ℝ X) [FiniteDimensional ℝ F]
    (hcov : Metric.closedBall (0 : X) 1 ⊆ D₀ + (F : Set X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Submodule ℝ X) (H₀ : Finset X),
      FiniteDimensional ℝ (X ⧸ Y) ∧
      (H₀ : Set X) ⊆ D₀ ∧
      subspaceUnitBall Y ⊆ (D₀ - (H₀ : Set X)) + ε • Metric.closedBall (0 : X) 1 := by
  classical
  obtain ⟨M, hM_pos, hD_sub_M⟩ := hD_bdd.subset_closedBall_lt 0 (0 : X)
  let δ : ℝ := ε / (2 * M)
  have hδ_pos : 0 < δ := div_pos hε (mul_pos zero_lt_two hM_pos)
  have h1δ_pos : 0 < 1 + δ := by linarith
  obtain ⟨Y, P, hY_cofg, hP_left, hP_ker, hP_gauge⟩ :=
    exists_finCodim_proj_gauge_le hD_conv hD_bdd h0_int F hδ_pos
  let C : Set F := {u : F | (u : X) ∈ D₀}
  have hC_closed : IsClosed C := hD_closed.preimage continuous_subtype_val
  have hC_sub_M : C ⊆ Metric.closedBall (0 : F) M := by
    intro u hu
    have h := hD_sub_M hu
    simpa [Metric.mem_closedBall, dist_zero_right] using h
  have hC_comp : IsCompact C :=
    Metric.isCompact_of_isClosed_isBounded hC_closed (Metric.isBounded_closedBall.subset hC_sub_M)
  obtain ⟨tFin, ht_cov⟩ := hC_comp.elim_finite_subcover
    (fun q : C ↦ Metric.ball q.1 (ε / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (half_pos hε)⟩)
  let H₀ : Finset X := tFin.image fun q : C ↦ (q.1 : X)
  have hH₀_sub : (H₀ : Set X) ⊆ D₀ := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨q, _, rfl⟩
    exact q.2
  refine ⟨Y, H₀, hY_cofg, hH₀_sub, fun y hy ↦ ?_⟩
  rcases mem_subspaceUnitBall_iff.mp hy with ⟨hy_norm, hyY⟩
  have hy_ball : y ∈ Metric.closedBall (0 : X) 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm
  rcases hcov hy_ball with ⟨x, hxD, v, hvF, hxv⟩
  change x + v = y at hxv
  let u : X := -v
  have huF : u ∈ F := F.neg_mem hvF
  have hx_eq : x = u + y := by
    dsimp only [u]
    rw [← hxv]
    abel
  let z_u : ↥(F ⊔ Y) := ⟨u, Submodule.mem_sup_left huF⟩
  let z_y : ↥(F ⊔ Y) := ⟨y, Submodule.mem_sup_right hyY⟩
  let z_x : ↥(F ⊔ Y) := z_u + z_y
  have hzx_coe : (z_x : X) = x := hx_eq.symm
  have hP_zu : P z_u = ⟨u, huF⟩ := hP_left ⟨u, huF⟩
  have hP_zy : P z_y = 0 := by
    rw [← LinearMap.mem_ker, hP_ker]
    exact hyY
  have hP_zx : (P z_x : X) = u := by
    have : P z_x = ⟨u, huF⟩ := by
      change P (z_u + z_y) = ⟨u, huF⟩
      rw [map_add, hP_zu, hP_zy, add_zero]
    exact congr_arg Subtype.val this
  have hgauge_u : gauge D₀ u ≤ 1 + δ := by
    have hgx : gauge D₀ x ≤ 1 := gauge_le_one_of_mem hxD
    have hp := hP_gauge z_x
    rw [hP_zx, hzx_coe] at hp
    exact hp.trans (by nlinarith)
  let w : X := (1 + δ)⁻¹ • u
  have hwF : w ∈ F := F.smul_mem _ huF
  have hw_gauge : gauge D₀ w ≤ 1 := by
    change gauge D₀ ((1 + δ)⁻¹ • u) ≤ 1
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr h1δ_pos.le), smul_eq_mul]
    calc
      (1 + δ)⁻¹ * gauge D₀ u ≤ (1 + δ)⁻¹ * (1 + δ) :=
        mul_le_mul_of_nonneg_left hgauge_u (inv_nonneg.mpr h1δ_pos.le)
      _ = 1 := inv_mul_cancel₀ h1δ_pos.ne'
  have hwD : w ∈ D₀ := by
    have hcl := (gauge_le_one_iff_mem_closure hD_conv
      (mem_interior_iff_mem_nhds.mp h0_int)).mp hw_gauge
    rwa [hD_closed.closure_eq] at hcl
  have hw_cov := ht_cov (show (⟨w, hwF⟩ : F) ∈ C from hwD)
  rw [Set.mem_iUnion₂] at hw_cov
  rcases hw_cov with ⟨q, hqt, hdist_q⟩
  let h₀ : X := (q.1 : X)
  have hh₀_mem : h₀ ∈ (H₀ : Set X) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hqt)
  have hwh₀_norm : ‖w - h₀‖ ≤ ε / 2 := by
    have hd : dist (⟨w, hwF⟩ : F) q.1 < ε / 2 := Metric.mem_ball.mp hdist_q
    rw [Subtype.dist_eq, dist_eq_norm] at hd
    exact hd.le
  have hu_eq : u = (1 + δ) • w := by
    dsimp only [w]
    rw [smul_inv_smul₀ h1δ_pos.ne']
  have huw_norm : ‖u - w‖ ≤ ε / 2 := by
    have hdiff : u - w = δ • w := by
      rw [hu_eq, add_smul, one_smul, add_sub_cancel_left]
    have hw_norm : ‖w‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hD_sub_M hwD
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
    calc
      δ * ‖w‖ ≤ (ε / (2 * M)) * M := mul_le_mul_of_nonneg_left hw_norm hδ_pos.le
      _ = ε / 2 := by
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hM_pos.ne']
  have herr_norm : ‖h₀ - u‖ ≤ ε := by
    rw [norm_sub_rev]
    calc
      ‖u - h₀‖ = ‖(u - w) + (w - h₀)‖ := by congr 1; abel
      _ ≤ ‖u - w‖ + ‖w - h₀‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add huw_norm hwh₀_norm
      _ = ε := add_halves ε
  have herr_ball : ε⁻¹ • (h₀ - u) ∈ Metric.closedBall (0 : X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hε)]
    exact (inv_mul_le_iff₀ hε).mpr (by linarith)
  refine ⟨x - h₀, ⟨x, hxD, h₀, hh₀_mem, rfl⟩, h₀ - u, ⟨ε⁻¹ • (h₀ - u), herr_ball, ?_⟩, ?_⟩
  · dsimp only
    exact smul_inv_smul₀ hε.ne' _
  · dsimp only
    rw [hx_eq]
    abel

/-- If finitely many translates $A + O$ of a convex subset $A \subseteq X$ cover the closed unit
ball $B_X$, then for every $\varepsilon > 0$ there exist a finite-codimensional subspace
$Y \subseteq X$ and a finite subset $H \subseteq A$ such that
$B_Y \subseteq (A - H) + \varepsilon B_X$. -/
theorem exists_finCodim_subspace_ball_subset_sub_finset_add_ball {A : Set X} (hA_conv : Convex ℝ A)
    {O : Finset X} (hcov : Metric.closedBall (0 : X) 1 ⊆ A + (O : Set X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Submodule ℝ X) (H : Finset X),
      FiniteDimensional ℝ (X ⧸ Y) ∧
      (H : Set X) ⊆ A ∧
      subspaceUnitBall Y ⊆ (A - (H : Set X)) + ε • Metric.closedBall (0 : X) 1 := by
  classical
  let M₀ : ℝ≥0 := O.sup fun o ↦ ‖o‖₊
  let R : ℝ := 1 + (M₀ : ℝ)
  let A₁ : Set X := A ∩ Metric.closedBall (0 : X) R
  let D : Set X := closure A₁
  have hD_conv : Convex ℝ D := (hA_conv.inter (convex_closedBall 0 R)).closure
  have hD_closed : IsClosed D := isClosed_closure
  have hD_sub_A : D ⊆ closure A := closure_mono Set.inter_subset_left
  have hD_sub_R : D ⊆ Metric.closedBall (0 : X) R :=
    Metric.isClosed_closedBall.closure_subset_iff.mpr Set.inter_subset_right
  have hcov_D : Metric.closedBall (0 : X) 1 ⊆ D + (O : Set X) := by
    intro z hz
    rcases hcov hz with ⟨a, ha, o, ho, rfl⟩
    change a + o ∈ Metric.closedBall (0 : X) 1 at hz
    have hz_norm : ‖a + o‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have ho_fin : o ∈ O := Finset.mem_coe.mp ho
    have ho_le : ‖o‖ ≤ (M₀ : ℝ) := by
      exact_mod_cast Finset.le_sup (f := fun w : X ↦ ‖w‖₊) ho_fin
    have ha_norm : ‖a‖ ≤ R := by
      have htri : ‖a‖ ≤ ‖a + o‖ + ‖o‖ := by
        calc
          ‖a‖ = ‖(a + o) - o‖ := by congr 1; abel
          _ ≤ ‖a + o‖ + ‖o‖ := norm_sub_le _ _
      dsimp only [R]
      linarith
    have ha_D : a ∈ D := subset_closure ⟨ha, by
      simpa [Metric.mem_closedBall, dist_zero_right] using ha_norm⟩
    exact ⟨a, ha_D, o, ho, rfl⟩
  obtain ⟨x₀, hx₀_int⟩ := interior_nonempty_of_closedBall_subset_add_finset hD_closed hcov_D
  let τ : X ≃ₜ X := Homeomorph.subRight x₀
  let D₀ : Set X := τ '' D
  have hD₀_conv : Convex ℝ D₀ := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hD_conv hx hy ha hb hab, ?_⟩
    dsimp only [τ, Homeomorph.subRight_apply]
    calc
      a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hD₀_closed : IsClosed D₀ := τ.isClosed_image.mpr hD_closed
  have hD₀_bdd : Bornology.IsBounded D₀ := by
    refine (Metric.isBounded_closedBall (x := (0 : X)) (r := R + ‖x₀‖)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hD_sub_R hx
    simp only [τ, Homeomorph.subRight_apply, Metric.mem_closedBall, dist_zero_right]
    exact (norm_sub_le x x₀).trans (by linarith)
  have h0_int : (0 : X) ∈ interior D₀ := by
    rw [← τ.image_interior D]
    exact ⟨x₀, hx₀_int, sub_self x₀⟩
  let S_fin : Finset X := insert x₀ O
  let F : Submodule ℝ X := Submodule.span ℝ (S_fin : Set X)
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ S_fin.finite_toSet
  have hcov_D₀ : Metric.closedBall (0 : X) 1 ⊆ D₀ + (F : Set X) := by
    intro z hz
    rcases hcov_D hz with ⟨d, hd, o, ho, rfl⟩
    have hx₀_F : x₀ ∈ F := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self x₀ O))
    have ho_F : o ∈ F := Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp ho)))
    refine ⟨d - x₀, ⟨d, hd, rfl⟩, x₀ + o, F.add_mem hx₀_F ho_F, ?_⟩
    abel_nf
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨Y, H₀, hY_cofg, hH₀_sub, hY_sub⟩ :=
    exists_finCodim_ball_subset_sub_finset_add_ball_of_zero_mem_interior hD₀_conv hD₀_closed
      hD₀_bdd h0_int F hcov_D₀ hε3
  have hH₀_approx : ∀ q : ↥H₀, ∃ a ∈ A, dist (q.1 + x₀) a < ε / 3 := by
    intro q
    rcases hH₀_sub q.2 with ⟨d, hd, hd_eq⟩
    change d - x₀ = q.1 at hd_eq
    have hq_eq : q.1 + x₀ = d := by rw [← hd_eq]; abel
    exact Metric.mem_closure_iff.mp (hq_eq ▸ hD_sub_A hd) (ε / 3) hε3
  let g : ↥H₀ → X := fun q ↦ (hH₀_approx q).choose
  have hg_mem : ∀ q : ↥H₀, g q ∈ A := fun q ↦ (hH₀_approx q).choose_spec.1
  have hg_dist : ∀ q : ↥H₀, dist (q.1 + x₀) (g q) < ε / 3 :=
    fun q ↦ (hH₀_approx q).choose_spec.2
  let H : Finset X := Finset.univ.image g
  have hH_sub : (H : Set X) ⊆ A := by
    intro h hh
    rcases Finset.mem_image.mp hh with ⟨q, _, rfl⟩
    exact hg_mem q
  refine ⟨Y, H, hY_cofg, hH_sub, fun y hy ↦ ?_⟩
  rcases hY_sub hy with ⟨_, ⟨_, ⟨d, hd, rfl⟩, h₀, hh₀, rfl⟩, _, ⟨u₁, hu₁, rfl⟩, hy_eq⟩
  change (d - x₀) - h₀ + (ε / 3) • u₁ = y at hy_eq
  obtain ⟨a, haA, hda_dist⟩ := Metric.mem_closure_iff.mp (hD_sub_A hd) (ε / 3) hε3
  let q : ↥H₀ := ⟨h₀, Finset.mem_coe.mp hh₀⟩
  let h : X := g q
  have hh_mem : h ∈ (H : Set X) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ q))
  have hh_dist : dist (h₀ + x₀) h < ε / 3 := hg_dist q
  have hu₁_norm : ‖u₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu₁
  let err : X := (d - a) - ((h₀ + x₀) - h) + (ε / 3) • u₁
  have herr_norm : ‖err‖ ≤ ε := by
    have h1 : ‖d - a‖ ≤ ε / 3 := (dist_eq_norm d a ▸ hda_dist).le
    have h2 : ‖(h₀ + x₀) - h‖ ≤ ε / 3 := (dist_eq_norm (h₀ + x₀) h ▸ hh_dist).le
    have h3 : ‖(ε / 3) • u₁‖ ≤ ε / 3 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε3]
      exact mul_le_of_le_one_right hε3.le hu₁_norm
    calc
      ‖err‖ ≤ ‖(d - a) - ((h₀ + x₀) - h)‖ + ‖(ε / 3) • u₁‖ := norm_add_le _ _
      _ ≤ ‖d - a‖ + ‖(h₀ + x₀) - h‖ + ‖(ε / 3) • u₁‖ := add_le_add_left (norm_sub_le _ _) _
      _ ≤ ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have herr_ball : ε⁻¹ • err ∈ Metric.closedBall (0 : X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hε)]
    exact (inv_mul_le_iff₀ hε).mpr (by linarith)
  refine ⟨a - h, ⟨a, haA, h, hh_mem, rfl⟩, err,
    ⟨ε⁻¹ • err, herr_ball, smul_inv_smul₀ hε.ne' err⟩, ?_⟩
  dsimp only [err]
  rw [← hy_eq]
  abel_nf

end FiniteTranslateCover

/-! ### Planar regular-hexagon sharpness witness -/

section HexagonWitness

/-- Unit normal vectors at angles $0$, $\pi / 3$, and $2 \pi / 3$ defining the three parallel
strips of a regular hexagon of circumradius $1 / \sqrt{3}$ in $\mathbb{R}^2$. -/
noncomputable def hexagonNormal : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2]
  | 2 => WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]

@[simp, grind =]
theorem hexagonNormal_zero :
    hexagonNormal 0 = WithLp.toLp 2 ![(1 : ℝ), 0] := by rfl

@[simp, grind =]
theorem hexagonNormal_one :
    hexagonNormal 1 = WithLp.toLp 2 ![(1 / 2 : ℝ), Real.sqrt 3 / 2] := by rfl

@[simp, grind =]
theorem hexagonNormal_two :
    hexagonNormal 2 = WithLp.toLp 2 ![(-1 / 2 : ℝ), Real.sqrt 3 / 2] := by rfl

/-- Regular hexagon of circumradius (and side length) $1 / \sqrt{3}$ in $\mathbb{R}^2$, defined as
the intersection of the three closed strips $|\langle u_m, x \rangle| \le 1 / 2$. -/
noncomputable def hexagonSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ m : Fin 3, |⟪hexagonNormal m, x⟫| ≤ 1 / 2}

theorem hexagonSet_def :
    hexagonSet = {x : EuclideanSpace ℝ (Fin 2) | ∀ m : Fin 3, |⟪hexagonNormal m, x⟫| ≤ 1 / 2} := by
  rfl

@[simp, grind =]
theorem mem_hexagonSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hexagonSet ↔ ∀ m : Fin 3, |⟪hexagonNormal m, x⟫| ≤ 1 / 2 := by
  simp [hexagonSet]

/-- The six vertices of `hexagonSet` in $\mathbb{R}^2$. -/
noncomputable def hexagonVertices : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 6],
   WithLp.toLp 2 ![0, Real.sqrt 3 / 3],
   WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 6],
   WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 6],
   WithLp.toLp 2 ![0, -Real.sqrt 3 / 3],
   WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 6]}

theorem hexagonVertices_def :
    hexagonVertices =
      ({WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 6],
        WithLp.toLp 2 ![0, Real.sqrt 3 / 3],
        WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 6],
        WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 6],
        WithLp.toLp 2 ![0, -Real.sqrt 3 / 3],
        WithLp.toLp 2 ![1 / 2, -Real.sqrt 3 / 6]} : Finset (EuclideanSpace ℝ (Fin 2))) := by
  rfl

private lemma mem_hexagonSet_coord_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ hexagonSet ↔
      |x 0| ≤ 1 / 2 ∧
      |(1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1| ≤ 1 / 2 ∧
      |-(1 / 2 : ℝ) * x 0 + (Real.sqrt 3 / 2) * x 1| ≤ 1 / 2 := by
  rw [mem_hexagonSet_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm, neg_div]

private lemma norm_sq_euclid_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp [sq]

/-- `hexagonSet` is convex in $\mathbb{R}^2$. -/
theorem convex_hexagonSet : Convex ℝ hexagonSet := by
  intro x hx y hy a b ha hb hab m
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc
    |a * ⟪hexagonNormal m, x⟫ + b * ⟪hexagonNormal m, y⟫|
      ≤ |a * ⟪hexagonNormal m, x⟫| + |b * ⟪hexagonNormal m, y⟫| := abs_add_le _ _
    _ = a * |⟪hexagonNormal m, x⟫| + b * |⟪hexagonNormal m, y⟫| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (1 / 2) + b * (1 / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx m) ha) (mul_le_mul_of_nonneg_left (hy m) hb)
    _ = 1 / 2 := by linarith

/-- Every vertex in `hexagonVertices` belongs to `hexagonSet`. -/
theorem hexagonVertices_subset_hexagonSet :
    (hexagonVertices : Set (EuclideanSpace ℝ (Fin 2))) ⊆ hexagonSet := by
  have h3_mul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  intro v hv
  simp only [hexagonVertices_def, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hv
  rw [mem_hexagonSet_coord_iff]
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by norm_num, abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- `hexagonSet` is contained in the closed ball of radius $1 / \sqrt{3}$ around the origin. -/
theorem hexagonSet_subset_closedBall :
    hexagonSet ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / Real.sqrt 3) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro x hx
  rcases (mem_hexagonSet_coord_iff x).mp hx with ⟨h0, h1, h2⟩
  rw [abs_le] at h0 h1 h2
  have ha_nonneg : 0 ≤ |x 0| := abs_nonneg _
  have hb_nonneg : 0 ≤ |x 1| := abs_nonneg _
  have ha_le : |x 0| ≤ 1 / 2 := abs_le.mpr h0
  have hab_le : (1 / 2 : ℝ) * |x 0| + (Real.sqrt 3 / 2) * |x 1| ≤ 1 / 2 := by
    rcases le_total 0 (x 0) with hx0 | hx0 <;> rcases le_total 0 (x 1) with hx1 | hx1
    · rw [abs_of_nonneg hx0, abs_of_nonneg hx1]; linarith
    · rw [abs_of_nonneg hx0, abs_of_nonpos hx1]; linarith
    · rw [abs_of_nonpos hx0, abs_of_nonneg hx1]; linarith
    · rw [abs_of_nonpos hx0, abs_of_nonpos hx1]; linarith
  have hnorm_sq : 3 * ‖x‖ ^ 2 ≤ 1 := by
    rw [norm_sq_euclid_two, ← sq_abs (x 0), ← sq_abs (x 1)]
    have hsqrt_b : Real.sqrt 3 * |x 1| ≤ 1 - |x 0| := by linarith
    have hsq_b : 3 * |x 1| ^ 2 ≤ (1 - |x 0|) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hsqrt_b 2
      nlinarith
    nlinarith
  rw [Metric.mem_closedBall, dist_zero_right]
  have hrad_pos : 0 ≤ 1 / Real.sqrt 3 := by positivity
  have hsq_le : ‖x‖ ^ 2 ≤ (1 / Real.sqrt 3) ^ 2 := by rw [div_pow, one_pow, hsq3]; linarith
  nlinarith [norm_nonneg x]

private lemma first_quadrant_hexagon_cover {z₀ z₁ : ℝ} (hz₀ : 0 ≤ z₀) (hz₁ : 0 ≤ z₁)
    (hnorm : z₀ ^ 2 + z₁ ^ 2 ≤ 1) :
    ∃ v ∈ hexagonVertices,
      WithLp.toLp 2 ![z₀, z₁] + v ∈ hexagonSet := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_mul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases le_total z₁ (Real.sqrt 3 * z₀) with hsec | hsec
  · refine ⟨WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 6], by simp [hexagonVertices_def], ?_⟩
    rw [mem_hexagonSet_coord_iff]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hz₀_le : z₀ ≤ 1 := by nlinarith
    have hrot1 : (1 / 2 : ℝ) * z₀ + (Real.sqrt 3 / 2) * z₁ ≤ 1 := by
      have hsq : ((1 / 2 : ℝ) * z₀ + (Real.sqrt 3 / 2) * z₁) ^ 2 +
          (-(Real.sqrt 3 / 2) * z₀ + (1 / 2 : ℝ) * z₁) ^ 2 = z₀ ^ 2 + z₁ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (-(Real.sqrt 3 / 2) * z₀ + (1 / 2 : ℝ) * z₁)]
    have hdiff_le : Real.sqrt 3 * z₁ - z₀ ≤ 1 := by
      have hsq : (Real.sqrt 3 * z₁ - z₀) ^ 2 =
          (z₀ ^ 2 + z₁ ^ 2) - 2 * z₁ * (Real.sqrt 3 * z₀ - z₁) := by nlinarith
      nlinarith
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  · refine ⟨WithLp.toLp 2 ![0, -Real.sqrt 3 / 3], by simp [hexagonVertices_def], ?_⟩
    rw [mem_hexagonSet_coord_iff]
    simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hz₀_le : z₀ ≤ 1 / 2 := by
      have := pow_le_pow_left₀ (by positivity) hsec 2
      nlinarith
    have hrot1 : (1 / 2 : ℝ) * z₀ + (Real.sqrt 3 / 2) * z₁ ≤ 1 := by
      have hsq : ((1 / 2 : ℝ) * z₀ + (Real.sqrt 3 / 2) * z₁) ^ 2 +
          (-(Real.sqrt 3 / 2) * z₀ + (1 / 2 : ℝ) * z₁) ^ 2 = z₀ ^ 2 + z₁ ^ 2 := by nlinarith
      nlinarith [sq_nonneg (-(Real.sqrt 3 / 2) * z₀ + (1 / 2 : ℝ) * z₁)]
    have hrot2 : -(1 / 2 : ℝ) * z₀ + (Real.sqrt 3 / 2) * z₁ ≤ 1 := by
      have hsq : (-(1 / 2 : ℝ) * z₀ + (Real.sqrt 3 / 2) * z₁) ^ 2 +
          ((Real.sqrt 3 / 2) * z₀ + (1 / 2 : ℝ) * z₁) ^ 2 = z₀ ^ 2 + z₁ ^ 2 := by nlinarith
      nlinarith [sq_nonneg ((Real.sqrt 3 / 2) * z₀ + (1 / 2 : ℝ) * z₁)]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩,
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-- The closed unit disk in $\mathbb{R}^2$ is covered by `hexagonSet - hexagonVertices`, even though
`hexagonSet` has circumradius $1 / \sqrt{3} < 1$. -/
theorem closedBall_subset_hexagonSet_sub_vertices :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      hexagonSet - (hexagonVertices : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro z hz
  have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hnorm_sq : |z 0| ^ 2 + |z 1| ^ 2 ≤ 1 := by
    rw [sq_abs, sq_abs, ← norm_sq_euclid_two]
    nlinarith [norm_nonneg z]
  obtain ⟨v, hv_mem, hv_hex⟩ :=
    first_quadrant_hexagon_cover (abs_nonneg (z 0)) (abs_nonneg (z 1)) hnorm_sq
  let s₀ : ℝ := if 0 ≤ z 0 then 1 else -1
  let s₁ : ℝ := if 0 ≤ z 1 then 1 else -1
  let flip : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ WithLp.toLp 2 ![s₀ * w 0, s₁ * w 1]
  have hs₀_abs : s₀ * |z 0| = z 0 := by
    dsimp only [s₀]
    split_ifs with h0
    · rw [abs_of_nonneg h0, one_mul]
    · push Not at h0; rw [abs_of_neg h0]; ring
  have hs₁_abs : s₁ * |z 1| = z 1 := by
    dsimp only [s₁]
    split_ifs with h1
    · rw [abs_of_nonneg h1, one_mul]
    · push Not at h1; rw [abs_of_neg h1]; ring
  have hflip_hex : ∀ w ∈ hexagonSet, flip w ∈ hexagonSet := by
    intro w hw
    rcases (mem_hexagonSet_coord_iff w).mp hw with ⟨hw0, hw1, hw2⟩
    rw [mem_hexagonSet_coord_iff]
    simp only [flip, Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp only [s₀, s₁]
    split_ifs <;>
    · rw [abs_le] at hw0 hw1 hw2
      exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have hflip_vert : flip v ∈ (hexagonVertices : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp only [hexagonVertices_def, Finset.mem_insert, Finset.mem_singleton] at hv_mem
    simp only [hexagonVertices_def, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases hv_mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · dsimp only [flip, s₀, s₁]
      split_ifs <;>
      · solve
        | (left; ext i; fin_cases i <;> simp <;> ring)
        | (right; left; ext i; fin_cases i <;> simp <;> ring)
        | (right; right; left; ext i; fin_cases i <;> simp <;> ring)
        | (right; right; right; left; ext i; fin_cases i <;> simp <;> ring)
        | (right; right; right; right; left; ext i; fin_cases i <;> simp <;> ring)
        | (right; right; right; right; right; ext i; fin_cases i <;> simp <;> ring)
  refine ⟨flip (WithLp.toLp 2 ![|z 0|, |z 1|] + v), hflip_hex _ hv_hex, flip v, hflip_vert, ?_⟩
  ext i
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [PiLp.sub_apply, PiLp.add_apply, flip, Matrix.cons_val_zero]
    linear_combination hs₀_abs
  · simp only [PiLp.sub_apply, PiLp.add_apply, flip, Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination hs₁_abs

end HexagonWitness

/-! ### Finite-codimensional balls of radius close to $1/2$ in balanced convex sets -/

section BalancedCorollaries

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma zero_mem_interior_of_balanced_convex {A : Set X} (hA_bal : Balanced ℝ A)
    (hA_conv : Convex ℝ A) (hA_int : (interior A).Nonempty) :
    (0 : X) ∈ interior A := by
  rcases hA_int with ⟨x₀, hx₀⟩
  have hneg_sub : (Homeomorph.neg X) '' A ⊆ A := by
    rintro _ ⟨a, ha, rfl⟩
    simpa using hA_bal (-1 : ℝ) (by norm_num) (Set.smul_mem_smul_set ha)
  have hneg_int : -x₀ ∈ interior A := by
    have hmem : -x₀ ∈ (Homeomorph.neg X) '' interior A := ⟨x₀, hx₀, rfl⟩
    rw [(Homeomorph.neg X).image_interior A] at hmem
    exact interior_mono hneg_sub hmem
  have hmid := hA_conv.interior hx₀ hneg_int (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  simpa [smul_neg] using hmid

/-- If a balanced, bounded, convex, closed subset $A \subseteq X$ satisfies $B_X \subseteq A + O$
for some finite subset $O \subseteq X$, then $A$ contains a finite-codimensional ball of radius $r$
for every $0 \le r < 1 / 2$. -/
theorem containsFinCodimBall_of_closedBall_subset_add_finset {A : Set X} (hA_bal : Balanced ℝ A)
    (hA_bdd : Bornology.IsBounded A) (hA_conv : Convex ℝ A) (hA_closed : IsClosed A)
    {O : Finset X} (hcov : Metric.closedBall (0 : X) 1 ⊆ A + (O : Set X))
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1 / 2) :
    ContainsFinCodimBall r A := by
  have h0A : (0 : X) ∈ A := by
    rcases hcov (Metric.mem_closedBall_self zero_le_one) with ⟨a, ha, _, _, _⟩
    simpa using hA_bal (0 : ℝ) (by norm_num) (Set.smul_mem_smul_set ha)
  rcases eq_or_lt_of_le hr₀ with rfl | hr_pos
  · rw [containsFinCodimBall_def]
    exact ⟨0, h0A, ⊤, Submodule.CoFG.top, fun y _ ↦ by simpa using h0A⟩
  · have hA_int : (interior A).Nonempty :=
      interior_nonempty_of_closedBall_subset_add_finset hA_closed hcov
    have h0_int : (0 : X) ∈ interior A :=
      zero_mem_interior_of_balanced_convex hA_bal hA_conv hA_int
    have h2r_pos : 0 < 2 * r := by positivity
    let η : ℝ := 1 / (2 * r) - 1
    have hη_pos : 0 < η := by dsimp only [η]; rw [sub_pos, one_lt_div h2r_pos]; linarith
    obtain ⟨δ, hδ_pos, hball_smul, _⟩ :=
      exists_add_ball_subset_smul_and_smul_subset_add_ball hA_conv hA_bdd h0_int hη_pos
    obtain ⟨Y, H, hY_cofg, hH_sub, hY_sub⟩ :=
      exists_finCodim_subspace_ball_subset_sub_finset_add_ball hA_conv hcov
        (mul_pos zero_lt_two hδ_pos)
    rw [containsFinCodimBall_def]
    refine ⟨0, h0A, Y, hY_cofg, fun y hy ↦ ?_⟩
    rw [zero_add]
    rcases hY_sub hy with ⟨_, ⟨a, ha, h, hh, rfl⟩, _, ⟨b, hb, rfl⟩, hy_eq⟩
    dsimp only at hy_eq
    have hnh_A : -h ∈ A := by
      simpa using hA_bal (-1 : ℝ) (by norm_num) (Set.smul_mem_smul_set (hH_sub hh))
    let m : X := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (-h)
    have hm_A : m ∈ A := hA_conv ha hnh_A (by norm_num) (by norm_num) (by norm_num)
    have hhalf_y : (1 / 2 : ℝ) • y = m + δ • b := by
      rw [← hy_eq, smul_add, smul_sub, smul_smul]
      dsimp only [m]
      rw [smul_neg, sub_eq_add_neg]
      congr 2
      ring
    have hmem_smul : (1 / 2 : ℝ) • y ∈ (1 + η) • A :=
      hhalf_y ▸ hball_smul ⟨m, hm_A, δ • b, ⟨b, hb, rfl⟩, rfl⟩
    rcases hmem_smul with ⟨w, hwA, hw_eq⟩
    dsimp only at hw_eq
    have h1η : 1 + η = 1 / (2 * r) := by dsimp only [η]; ring
    have hry_eq : r • y = w := by
      have hmul := congr_arg ((2 * r) • ·) hw_eq
      rw [h1η, smul_smul, smul_smul, mul_one_div_cancel h2r_pos.ne', one_smul] at hmul
      have h2r_half : (2 * r) * (1 / 2 : ℝ) = r := by ring
      rw [h2r_half] at hmul
      exact hmul.symm
    exact hry_eq ▸ hwA

/-- If a balanced, bounded, convex, closed subset $A \subseteq X$ with nonempty interior satisfies
$B_X \subseteq A + K$ for some compact subset $K \subseteq X$, then $A$ contains a
finite-codimensional ball of radius $r$ for every $0 \le r < 1 / 2$. -/
theorem containsFinCodimBall_of_closedBall_subset_add_compact {A K : Set X} (hA_bal : Balanced ℝ A)
    (hA_bdd : Bornology.IsBounded A) (hA_conv : Convex ℝ A) (hA_closed : IsClosed A)
    (hA_int : (interior A).Nonempty) (hK_comp : IsCompact K)
    (hcov : Metric.closedBall (0 : X) 1 ⊆ A + K)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1 / 2) :
    ContainsFinCodimBall r A := by
  have h0_int : (0 : X) ∈ interior A :=
    zero_mem_interior_of_balanced_convex hA_bal hA_conv hA_int
  have h0A : (0 : X) ∈ A := interior_subset h0_int
  rcases eq_or_lt_of_le hr₀ with rfl | hr_pos
  · rw [containsFinCodimBall_def]
    exact ⟨0, h0A, ⊤, Submodule.CoFG.top, fun y _ ↦ by simpa using h0A⟩
  · classical
    let r' : ℝ := (r + 1 / 2) / 2
    have hr'_lt : r' < 1 / 2 := by dsimp only [r']; linarith
    have hr_lt_r' : r < r' := by dsimp only [r']; linarith
    let η : ℝ := r' / r - 1
    have hη_pos : 0 < η := sub_pos.mpr ((one_lt_div hr_pos).mpr hr_lt_r')
    have h1η_pos : 0 < 1 + η := by linarith
    obtain ⟨δ, hδ_pos, hball_smul, _⟩ :=
      exists_add_ball_subset_smul_and_smul_subset_add_ball hA_conv hA_bdd h0_int hη_pos
    obtain ⟨tFin, ht_cov⟩ := hK_comp.elim_finite_subcover
      (fun q : K ↦ Metric.ball q.1 δ) (fun _ ↦ Metric.isOpen_ball)
      (fun k hk ↦ Set.mem_iUnion.mpr ⟨⟨k, hk⟩, Metric.mem_ball_self hδ_pos⟩)
    let O : Finset X := tFin.image Subtype.val
    have hcov_fin : Metric.closedBall (0 : X) 1 ⊆ (1 + η) • A + (O : Set X) := by
      intro z hz
      rcases hcov hz with ⟨a, ha, k, hk, rfl⟩
      have hk_cov := ht_cov hk
      rw [Set.mem_iUnion₂] at hk_cov
      rcases hk_cov with ⟨q, hqt, hdist⟩
      have hkq_norm : ‖k - q.1‖ ≤ δ := (dist_eq_norm k q.1 ▸ Metric.mem_ball.mp hdist).le
      have hkq_ball : δ⁻¹ • (k - q.1) ∈ Metric.closedBall (0 : X) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hδ_pos)]
        exact (inv_mul_le_iff₀ hδ_pos).mpr (by linarith)
      have had_mem : a + (k - q.1) ∈ (1 + η) • A :=
        hball_smul ⟨a, ha, k - q.1, ⟨δ⁻¹ • (k - q.1), hkq_ball, smul_inv_smul₀ hδ_pos.ne' _⟩, rfl⟩
      have hq_O : (q.1 : X) ∈ (O : Set X) := Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hqt)
      refine ⟨a + (k - q.1), had_mem, q.1, hq_O, ?_⟩
      abel_nf
    have h_res := containsFinCodimBall_of_closedBall_subset_add_finset
      (hA_bal.smul (1 + η)) (hA_bdd.smul₀ (1 + η)) (hA_conv.smul (1 + η))
      (hA_closed.smul_of_ne_zero h1η_pos.ne') hcov_fin (hr₀.trans hr_lt_r'.le) hr'_lt
    have hr'_eq : r' = (1 + η) * r := by
      dsimp only [η]
      rw [add_sub_cancel, div_mul_cancel₀ _ hr_pos.ne']
    rw [hr'_eq] at h_res
    exact (containsFinCodimBall_smul_iff h1η_pos).mp h_res

end BalancedCorollaries

/-! ### Compact perturbations in Hilbert spaces -/

section HilbertPerturbation

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- In an infinite-dimensional real inner product space, if a convex subset $A \subseteq B_X$ and a
compact subset $K \subseteq X$ satisfy $B_X \subseteq A + K$, then for every $\varepsilon > 0$ there
exists a finite-codimensional subspace $Y \subseteq X$ such that
$B_Y \subseteq A + \varepsilon B_X$. -/
theorem exists_finCodim_subspace_ball_subset_add_ball_of_hilbert
    (hX : ¬ FiniteDimensional ℝ X) {A K : Set X} (hA_conv : Convex ℝ A)
    (hA_sub : A ⊆ Metric.closedBall (0 : X) 1) (hK_comp : IsCompact K)
    (hcov : Metric.closedBall (0 : X) 1 ⊆ A + K) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : Submodule ℝ X, FiniteDimensional ℝ (X ⧸ Y) ∧
      subspaceUnitBall Y ⊆ A + ε • Metric.closedBall (0 : X) 1 := by
  classical
  obtain ⟨δ₀, hδ₀_pos, hUC⟩ := exists_forall_closed_ball_dist_add_le_two_sub (E := X) hε
  let δ : ℝ := δ₀ / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨tFin, ht_cov⟩ := hK_comp.elim_finite_subcover
    (fun q : K ↦ Metric.ball q.1 δ) (fun _ ↦ Metric.isOpen_ball)
    (fun k hk ↦ Set.mem_iUnion.mpr ⟨⟨k, hk⟩, Metric.mem_ball_self hδ_pos⟩)
  let S : Finset X := tFin.image Subtype.val
  let F : Submodule ℝ X := Submodule.span ℝ (S : Set X)
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  let Y : Submodule ℝ X := Fᗮ
  have hY_cofg : FiniteDimensional ℝ (X ⧸ Y) :=
    Submodule.FG.cofg_of_isCompl F.isCompl_orthogonal ⟨S, rfl⟩
  let P : X →L[ℝ] X := Y.starProjection
  have hP_K : ∀ k ∈ K, ‖P k‖ ≤ δ := by
    intro k hk
    have hk_cov := ht_cov hk
    rw [Set.mem_iUnion₂] at hk_cov
    rcases hk_cov with ⟨q, hqt, hdist⟩
    have hq_F : (q.1 : X) ∈ F :=
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hqt))
    have hPq : P q.1 = 0 := Submodule.starProjection_orthogonal_apply_eq_zero hq_F
    have hPk : P k = P (k - q.1) := by rw [map_sub, hPq, sub_zero]
    rw [hPk]
    exact (Y.norm_starProjection_apply_le (k - q.1)).trans
      (dist_eq_norm k q.1 ▸ Metric.mem_ball.mp hdist).le
  have hsphere : ∀ y ∈ Y, ‖y‖ = 1 → y ∈ A + ε • Metric.closedBall (0 : X) 1 := by
    intro y hyY hy_norm
    have hy_ball : y ∈ Metric.closedBall (0 : X) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm.le
    rcases hcov hy_ball with ⟨x, hxA, k, hkK, hxk⟩
    change x + k = y at hxk
    have hx_norm : ‖x‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hA_sub hxA
    have hPy : P y = y := Submodule.starProjection_eq_self_iff.mpr hyY
    let z : X := P x
    have hyz : y - z = P k := by
      calc
        y - z = P y - P x := by rw [hPy]
        _ = P (y - x) := (map_sub P y x).symm
        _ = P k := by congr 1; rw [← hxk]; abel
    have hyz_norm : ‖y - z‖ ≤ δ := by rw [hyz]; exact hP_K k hkK
    let m : X := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
    have hPm : y - P m = (1 / 2 : ℝ) • (y - z) := by
      have hy2 : y = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y := by
        rw [← add_smul]
        norm_num
      calc
        y - P m = ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • y) -
            ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • y) := by
          dsimp only [m, z]
          rw [map_add, map_smul, map_smul, hPy]
          exact congrArg (· - ((1 / 2 : ℝ) • P x + (1 / 2 : ℝ) • y)) hy2
        _ = (1 / 2 : ℝ) • y - (1 / 2 : ℝ) • z := add_sub_add_right_eq_sub _ _ _
        _ = (1 / 2 : ℝ) • (y - z) := (smul_sub (1 / 2 : ℝ) y z).symm
    have hPm_sub_norm : ‖y - P m‖ ≤ δ := by
      rw [hPm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [norm_nonneg (y - z)]
    have hPm_lower : 1 - δ ≤ ‖P m‖ := by
      have htri : ‖y‖ ≤ ‖P m‖ + ‖y - P m‖ := by
        calc
          ‖y‖ = ‖P m + (y - P m)‖ := by congr 1; abel
          _ ≤ ‖P m‖ + ‖y - P m‖ := norm_add_le _ _
      linarith
    have hm_lower : 1 - δ ≤ ‖m‖ := hPm_lower.trans (Y.norm_starProjection_apply_le m)
    have hsum_norm : 2 - δ₀ < ‖x + y‖ := by
      have hm_eq : ‖m‖ = (1 / 2 : ℝ) * ‖x + y‖ := by
        dsimp only [m]
        rw [← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      dsimp only [δ] at hm_lower
      linarith
    have hxy_lt : ‖x - y‖ < ε := by
      by_contra hge
      push Not at hge
      have hle := hUC hx_norm hy_norm.le hge
      linarith
    have hyx_norm : ‖y - x‖ ≤ ε := by rw [norm_sub_rev]; exact hxy_lt.le
    have herr_ball : ε⁻¹ • (y - x) ∈ Metric.closedBall (0 : X) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hε)]
      exact (inv_mul_le_iff₀ hε).mpr (by linarith)
    refine ⟨x, hxA, y - x, ⟨ε⁻¹ • (y - x), herr_ball, ?_⟩, ?_⟩
    · dsimp only
      exact smul_inv_smul₀ hε.ne' _
    · abel
  have hTarget_conv : Convex ℝ (A + ε • Metric.closedBall (0 : X) 1) :=
    hA_conv.add ((convex_closedBall (0 : X) 1).smul ε)
  have hY_ne_bot : Y ≠ ⊥ := by
    intro hbot
    have : FiniteDimensional ℝ Y := by
      rw [hbot]
      infer_instance
    exact hX (Module.Finite.of_submodule_quotient Y)
  obtain ⟨w₀, hw₀Y, hw₀_ne⟩ := (Submodule.ne_bot_iff Y).mp hY_ne_bot
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  let u₀ : X := ‖w₀‖⁻¹ • w₀
  have hu₀Y : u₀ ∈ Y := Y.smul_mem _ hw₀Y
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₀_pos),
      inv_mul_cancel₀ hw₀_pos.ne']
  refine ⟨Y, hY_cofg, fun y hy ↦ ?_⟩
  rcases mem_subspaceUnitBall_iff.mp hy with ⟨hy_norm, hyY⟩
  by_cases hy0 : y = 0
  · subst hy0
    have hu_pos := hsphere u₀ hu₀Y hu₀_norm
    have hu_neg := hsphere (-u₀) (Y.neg_mem hu₀Y) (by rw [norm_neg, hu₀_norm])
    have hmid := hTarget_conv hu_pos hu_neg (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      (by norm_num) (by norm_num) (by norm_num)
    simpa [smul_neg] using hmid
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let v : X := ‖y‖⁻¹ • y
    have hvY : v ∈ Y := Y.smul_mem _ hyY
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos),
        inv_mul_cancel₀ hy_pos.ne']
    have hv_pos := hsphere v hvY hv_norm
    have hv_neg := hsphere (-v) (Y.neg_mem hvY) (by rw [norm_neg, hv_norm])
    let a : ℝ := (1 + ‖y‖) / 2
    let b : ℝ := (1 - ‖y‖) / 2
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hb : 0 ≤ b := by dsimp only [b]; linarith
    have hab : a + b = 1 := by dsimp only [a, b]; ring
    have hcomb := hTarget_conv hv_pos hv_neg ha hb hab
    have hcomb_eq : a • v + b • (-v) = y := by
      rw [smul_neg, ← sub_eq_add_neg, ← sub_smul]
      dsimp only [a, b, v]
      rw [smul_smul]
      have hcoef : ((1 + ‖y‖) / 2 - (1 - ‖y‖) / 2) * ‖y‖⁻¹ = 1 := by
        have : (1 + ‖y‖) / 2 - (1 - ‖y‖) / 2 = ‖y‖ := by ring
        rw [this, mul_inv_cancel₀ hy_pos.ne']
      rw [hcoef, one_smul]
    exact hcomb_eq ▸ hcomb

end HilbertPerturbation

/-! ### Finite-dimensional counterexample and $\ell_2(\mathbb{N})$ sharpness witness -/

section HilbertSharpness

/-- In the $1$-dimensional Hilbert space $\mathbb{R}^1$, the singleton $A = \{e_0\} \subseteq B_X$
and compact interval $K = [-2 e_0, 0]$ satisfy $B_X \subseteq A + K$, yet no subspace $Y$ satisfies
$B_Y \subseteq A + (1 / 2) B_X$, showing that infinite-dimensionality is indispensable in
`exists_finCodim_subspace_ball_subset_add_ball_of_hilbert`. -/
theorem erratumProp45_finDim_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let A : Set (EuclideanSpace ℝ (Fin 1)) := {e₀}
    let K : Set (EuclideanSpace ℝ (Fin 1)) := Set.Icc ((-2 : ℝ) • e₀) 0
    Convex ℝ A ∧
      A ⊆ Metric.closedBall 0 1 ∧
      IsCompact K ∧
      Metric.closedBall 0 1 ⊆ A + K ∧
      ¬ ∃ Y : Submodule ℝ (EuclideanSpace ℝ (Fin 1)),
          FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin 1)) ⧸ Y) ∧
          subspaceUnitBall Y ⊆ A + (1 / 2 : ℝ) • Metric.closedBall 0 1 := by
  intro e₀ A K
  have he₀_apply : e₀ 0 = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hK_eq : K = (fun t : ℝ ↦ t • e₀) '' Set.Icc (-2 : ℝ) 0 := by
    ext x
    constructor
    · rintro ⟨hlo, hhi⟩
      have hlo0 : (-2 : ℝ) ≤ x 0 := by simpa [he₀_apply] using hlo 0
      have hhi0 : x 0 ≤ 0 := by simpa using hhi 0
      refine ⟨x 0, ⟨hlo0, hhi0⟩, ?_⟩
      ext i; fin_cases i; simp [he₀_apply]
    · rintro ⟨t, ⟨ht_lo, ht_hi⟩, rfl⟩
      exact ⟨fun i ↦ by fin_cases i; simpa [he₀_apply],
        fun i ↦ by fin_cases i; simpa [he₀_apply]⟩
  refine ⟨convex_singleton e₀, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx, Metric.mem_closedBall, dist_zero_right, he₀_norm]
  · rw [hK_eq]
    exact isCompact_Icc.image (continuous_id.smul continuous_const)
  · intro z hz
    have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hz0_abs : |z 0| ≤ 1 := by
      have : ‖z.ofLp 0‖ ≤ ‖z‖ := PiLp.norm_apply_le z 0
      simpa [Real.norm_eq_abs] using this.trans hz_norm
    rcases abs_le.mp hz0_abs with ⟨hz_lo, hz_hi⟩
    have hk_K : (z 0 - 1) • e₀ ∈ K :=
      hK_eq.symm ▸ ⟨z 0 - 1, ⟨by linarith, by linarith⟩, rfl⟩
    refine ⟨e₀, Set.mem_singleton e₀, (z 0 - 1) • e₀, hk_K, ?_⟩
    ext i; fin_cases i; simp [he₀_apply]
  · rintro ⟨Y, _, hsub⟩
    rcases hsub (zero_mem_subspaceUnitBall Y) with ⟨a, ha, _, ⟨b, hb, rfl⟩, hab⟩
    rw [Set.mem_singleton_iff.mp ha] at hab
    have hb_norm : ‖b‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
    have hb0_abs : |b 0| ≤ 1 := by
      have : ‖b.ofLp 0‖ ≤ ‖b‖ := PiLp.norm_apply_le b 0
      simpa [Real.norm_eq_abs] using this.trans hb_norm
    have hab0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hab
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, he₀_apply] at hab0
    linarith [(abs_le.mp hb0_abs).1]

/-- Closed convex ellipsoid in $\ell_2(\mathbb{N})$ given by
$\sum_{n=0}^{\infty} (1 - 2^{-(n+1)})^{-2} x_n^2 \le 1$. -/
noncomputable def hilbertEllipsoidSet : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | ∑' n : ℕ, ((1 - (2 : ℝ) ^ (-(n + 1 : ℤ)))⁻¹) ^ 2 * (x n) ^ 2 ≤ 1}

theorem hilbertEllipsoidSet_def :
    hilbertEllipsoidSet =
      {x : lp (fun _ : ℕ ↦ ℝ) 2 |
        ∑' n : ℕ, ((1 - (2 : ℝ) ^ (-(n + 1 : ℤ)))⁻¹) ^ 2 * (x n) ^ 2 ≤ 1} := by rfl

@[simp, grind =]
theorem mem_hilbertEllipsoidSet_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ hilbertEllipsoidSet ↔
      ∑' n : ℕ, ((1 - (2 : ℝ) ^ (-(n + 1 : ℤ)))⁻¹) ^ 2 * (x n) ^ 2 ≤ 1 := by
  simp [hilbertEllipsoidSet]

/-- Compact Hilbert-cube box in $\ell_2(\mathbb{N})$ given by $\|x\| \le 1$ and
$|x_n| \le 2^{-(n+1)}$ for all $n \in \mathbb{N}$. -/
noncomputable def hilbertCompactBox : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {x | ‖x‖ ≤ 1 ∧ ∀ n : ℕ, |x n| ≤ (2 : ℝ) ^ (-(n + 1 : ℤ))}

theorem hilbertCompactBox_def :
    hilbertCompactBox =
      {x : lp (fun _ : ℕ ↦ ℝ) 2 | ‖x‖ ≤ 1 ∧ ∀ n : ℕ, |x n| ≤ (2 : ℝ) ^ (-(n + 1 : ℤ))} := by
  rfl

@[simp, grind =]
theorem mem_hilbertCompactBox_iff {x : lp (fun _ : ℕ ↦ ℝ) 2} :
    x ∈ hilbertCompactBox ↔ ‖x‖ ≤ 1 ∧ ∀ n : ℕ, |x n| ≤ (2 : ℝ) ^ (-(n + 1 : ℤ)) := by
  simp [hilbertCompactBox]

private lemma zpow_two_neg_succ (n : ℕ) :
    (2 : ℝ) ^ (-(n + 1 : ℤ)) = (1 / 2 : ℝ) ^ (n + 1) := by
  have hexp : (-(n + 1 : ℤ)) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hexp, zpow_neg, zpow_natCast, ← inv_pow, one_div]

private lemma ellipsoidWeight_bounds (n : ℕ) :
    0 < (2 : ℝ) ^ (-(n + 1 : ℤ)) ∧
      (2 : ℝ) ^ (-(n + 1 : ℤ)) ≤ 1 / 2 ∧
      1 < ((1 - (2 : ℝ) ^ (-(n + 1 : ℤ)))⁻¹) ^ 2 ∧
      ((1 - (2 : ℝ) ^ (-(n + 1 : ℤ)))⁻¹) ^ 2 ≤ 4 := by
  rw [zpow_two_neg_succ]
  have hr_pos : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hr_le : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    rw [pow_succ']
    have hn : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hsub_pos : 0 < 1 - (1 / 2 : ℝ) ^ (n + 1) := by linarith
  have hinv_gt : 1 < (1 - (1 / 2 : ℝ) ^ (n + 1))⁻¹ := one_lt_inv₀ hsub_pos |>.mpr (by linarith)
  have hinv_le : (1 - (1 / 2 : ℝ) ^ (n + 1))⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀' hsub_pos]; linarith
  exact ⟨hr_pos, hr_le, by nlinarith, by nlinarith⟩

private lemma lp_two_summable_sq (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun n : ℕ ↦ (x n) ^ 2) := by
  have h := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  refine h.congr fun n ↦ ?_
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma lp_two_norm_sq_eq_tsum (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, (x n) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, Real.rpow_two] at h
  rw [h]
  exact tsum_congr fun n ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma summable_ellipsoid_series (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun n : ℕ ↦ ((1 - (2 : ℝ) ^ (-(n + 1 : ℤ)))⁻¹) ^ 2 * (x n) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((lp_two_summable_sq x).mul_left 4)
  exact mul_le_mul_of_nonneg_right (ellipsoidWeight_bounds n).2.2.2 (sq_nonneg _)

/-- `hilbertEllipsoidSet` is contained in the closed unit ball of $\ell_2(\mathbb{N})$. -/
theorem hilbertEllipsoidSet_subset_closedBall :
    hilbertEllipsoidSet ⊆ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
  intro x hx
  rw [mem_hilbertEllipsoidSet_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ 1 := by
    rw [lp_two_norm_sq_eq_tsum]
    refine ((lp_two_summable_sq x).tsum_le_tsum (fun n ↦ ?_)
      (summable_ellipsoid_series x)).trans hx
    nlinarith [(ellipsoidWeight_bounds n).2.2.1.le, sq_nonneg (x n)]
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg x]

/-- `hilbertEllipsoidSet` is convex in $\ell_2(\mathbb{N})$. -/
theorem convex_hilbertEllipsoidSet : Convex ℝ hilbertEllipsoidSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_hilbertEllipsoidSet_iff] at hx hy ⊢
  let w : ℕ → ℝ := fun n ↦ ((1 - (2 : ℝ) ^ (-(n + 1 : ℤ)))⁻¹) ^ 2
  have hsum_rhs : Summable (fun n : ℕ ↦ a * (w n * (x n) ^ 2) + b * (w n * (y n) ^ 2)) :=
    ((summable_ellipsoid_series x).mul_left a).add ((summable_ellipsoid_series y).mul_left b)
  have hterm : ∀ n : ℕ,
      w n * ((a • x + b • y) n) ^ 2 ≤ a * (w n * (x n) ^ 2) + b * (w n * (y n) ^ 2) := by
    intro n
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hconv_sq : (a * x n + b * y n) ^ 2 ≤ a * (x n) ^ 2 + b * (y n) ^ 2 := by
      have hdiff : a * (x n) ^ 2 + b * (y n) ^ 2 - (a * x n + b * y n) ^ 2 =
          a * b * (x n - y n) ^ 2 := by
        linear_combination -(a * (x n) ^ 2 + b * (y n) ^ 2) * hab
      have hnonneg : 0 ≤ a * b * (x n - y n) ^ 2 := by positivity
      linarith
    have hw_nonneg : 0 ≤ w n := by dsimp only [w]; positivity
    calc
      w n * (a * x n + b * y n) ^ 2 ≤ w n * (a * (x n) ^ 2 + b * (y n) ^ 2) :=
        mul_le_mul_of_nonneg_left hconv_sq hw_nonneg
      _ = a * (w n * (x n) ^ 2) + b * (w n * (y n) ^ 2) := by ring
  calc
    ∑' n : ℕ, w n * ((a • x + b • y) n) ^ 2
      ≤ ∑' n : ℕ, (a * (w n * (x n) ^ 2) + b * (w n * (y n) ^ 2)) :=
        (summable_ellipsoid_series (a • x + b • y)).tsum_le_tsum hterm hsum_rhs
    _ = a * (∑' n : ℕ, w n * (x n) ^ 2) + b * (∑' n : ℕ, w n * (y n) ^ 2) := by
        rw [((summable_ellipsoid_series x).mul_left a).tsum_add
          ((summable_ellipsoid_series y).mul_left b), tsum_mul_left, tsum_mul_left]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- `hilbertCompactBox` is compact in $\ell_2(\mathbb{N})$. -/
theorem isCompact_hilbertCompactBox : IsCompact hilbertCompactBox := by
  let r : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n + 1 : ℤ))
  let Q := ∀ n : ℕ, Set.Icc (-r n) (r n)
  have hgeom : Summable (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_sum : ∑' n : ℕ, (1 / 4 : ℝ) ^ n = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hr_sq : ∀ n : ℕ, (r n) ^ 2 = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
    intro n
    dsimp only [r]
    rw [zpow_two_neg_succ, ← pow_mul, show (n + 1) * 2 = 2 + 2 * n by ring, pow_add, pow_mul]
    norm_num
  have hmem_Q : ∀ u : Q, Memℓp (fun n : ℕ ↦ (u n : ℝ)) 2 := by
    intro u
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (hgeom.mul_left (1 / 4 : ℝ))
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← hr_sq n]
    have hu_abs : |(u n : ℝ)| ≤ r n := abs_le.mpr (u n).2
    exact sq_le_sq.mpr (by rwa [abs_of_pos (ellipsoidWeight_bounds n).1])
  let Φ : Q → lp (fun _ : ℕ ↦ ℝ) 2 := fun u ↦ ⟨fun n ↦ (u n : ℝ), hmem_Q u⟩
  have hrange : hilbertCompactBox = Set.range Φ := by
    ext x
    constructor
    · intro hx
      rcases mem_hilbertCompactBox_iff.mp hx with ⟨_, hcoord⟩
      exact ⟨fun n ↦ ⟨x n, abs_le.mp (hcoord n)⟩, by ext n; rfl⟩
    · rintro ⟨u, rfl⟩
      refine mem_hilbertCompactBox_iff.mpr ⟨?_, fun n ↦ abs_le.mpr (u n).2⟩
      have hsq : ‖Φ u‖ ^ 2 ≤ 1 := by
        rw [lp_two_norm_sq_eq_tsum]
        have hle := (lp_two_summable_sq (Φ u)).tsum_le_tsum
          (fun n ↦ by
            have hu_abs : |(u n : ℝ)| ≤ r n := abs_le.mpr (u n).2
            have h1 : (u n : ℝ) ^ 2 ≤ (r n) ^ 2 :=
              sq_le_sq.mpr (by rwa [abs_of_pos (ellipsoidWeight_bounds n).1])
            exact h1.trans_eq (hr_sq n))
          (hgeom.mul_left (1 / 4 : ℝ))
        rw [tsum_mul_left, hgeom_sum] at hle
        linarith
      nlinarith [norm_nonneg (Φ u)]
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro u
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 3 * ε ^ 2 / 8 by positivity)
      (by norm_num : (1 / 4 : ℝ) < 1)
    let η : ℝ := ε / (2 * (N + 1 : ℝ))
    have hη_pos : 0 < η := by positivity
    let U : Set Q := ⋂ n ∈ Finset.range N,
      (fun v : Q ↦ (v n : ℝ)) ⁻¹' Metric.ball (u n : ℝ) η
    have hU_open : IsOpen U := isOpen_biInter_finset fun n _ ↦
      Metric.isOpen_ball.preimage (continuous_subtype_val.comp (continuous_apply n))
    have hu_U : u ∈ U := Set.mem_iInter₂.mpr fun n _ ↦ Metric.mem_ball_self hη_pos
    refine Filter.mem_of_superset (hU_open.mem_nhds hu_U) fun v hv ↦ ?_
    change dist (Φ v) (Φ u) < ε
    rw [dist_eq_norm]
    have hsplit := (lp_two_summable_sq (Φ v - Φ u)).sum_add_tsum_nat_add N
    have hhead : ∑ n ∈ Finset.range N, ((Φ v - Φ u) n) ^ 2 ≤ ε ^ 2 / 4 := by
      have hterm : ∀ n ∈ Finset.range N, ((Φ v - Φ u) n) ^ 2 ≤ η ^ 2 := by
        intro n hn
        have hd : |(v n : ℝ) - (u n : ℝ)| < η := by
          simpa [Metric.mem_ball, Real.dist_eq] using Set.mem_iInter₂.mp hv n hn
        change ((v n : ℝ) - (u n : ℝ)) ^ 2 ≤ η ^ 2
        exact sq_le_sq.mpr (by rw [abs_of_pos hη_pos]; exact hd.le)
      calc
        ∑ n ∈ Finset.range N, ((Φ v - Φ u) n) ^ 2
          ≤ ∑ _n ∈ Finset.range N, η ^ 2 := Finset.sum_le_sum hterm
        _ = (N : ℝ) * η ^ 2 := by simp
        _ ≤ (N + 1 : ℝ) ^ 2 * η ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg η)
        _ = ε ^ 2 / 4 := by
            dsimp only [η]
            have : (N + 1 : ℝ) ≠ 0 := by positivity
            field_simp
            ring
    have htail : ∑' k : ℕ, ((Φ v - Φ u) (k + N)) ^ 2 < ε ^ 2 / 2 := by
      have htail_sum : Summable (fun k : ℕ ↦ ((Φ v - Φ u) (k + N)) ^ 2) :=
        (summable_nat_add_iff N).mpr (lp_two_summable_sq (Φ v - Φ u))
      have hgeom_shift : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + N)) :=
        (summable_nat_add_iff N).mpr hgeom
      have hle_tail : ∑' k : ℕ, ((Φ v - Φ u) (k + N)) ^ 2 ≤
          ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + N) := by
        refine htail_sum.tsum_le_tsum (fun k ↦ ?_) hgeom_shift
        change ((v (k + N) : ℝ) - (u (k + N) : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) ^ (k + N)
        have h1 : |(v (k + N) : ℝ) - (u (k + N) : ℝ)| ≤ 2 * r (k + N) := by
          rcases (v (k + N)).2 with ⟨hv1, hv2⟩
          rcases (u (k + N)).2 with ⟨hu1, hu2⟩
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hrp : 0 < 2 * r (k + N) := mul_pos zero_lt_two (ellipsoidWeight_bounds (k + N)).1
        have h2 : ((v (k + N) : ℝ) - (u (k + N) : ℝ)) ^ 2 ≤ 4 * (r (k + N)) ^ 2 := by
          calc
            ((v (k + N) : ℝ) - (u (k + N) : ℝ)) ^ 2
              ≤ (2 * r (k + N)) ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hrp]; exact h1)
            _ = 4 * (r (k + N)) ^ 2 := by ring
        rw [hr_sq (k + N)] at h2
        linarith
      have hshift_val : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + N) = (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ N := by
        have hfun : (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + N)) =
            fun k : ℕ ↦ (1 / 4 : ℝ) ^ N * (1 / 4 : ℝ) ^ k := by
          ext k; rw [pow_add, mul_comm]
        rw [hfun, tsum_mul_left, hgeom_sum]; ring
      linarith
    have hnorm_sq_lt : ‖Φ v - Φ u‖ ^ 2 < ε ^ 2 := by
      rw [lp_two_norm_sq_eq_tsum, ← hsplit]; linarith [sq_pos_of_pos hε]
    nlinarith [norm_nonneg (Φ v - Φ u)]
  rw [hrange]
  exact isCompact_range hΦ_cont

/-- The closed unit ball of $\ell_2(\mathbb{N})$ is covered by
`hilbertEllipsoidSet + hilbertCompactBox`. -/
theorem closedBall_subset_hilbertEllipsoidSet_add_hilbertCompactBox :
    Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ⊆
      hilbertEllipsoidSet + hilbertCompactBox := by
  intro z hz
  have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  let r : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (-(n + 1 : ℤ))
  have hx_mem : Memℓp (fun n : ℕ ↦ (1 - r n) * z n) 2 := by
    refine (lp.memℓp z).mono' fun n ↦ ?_
    rcases ellipsoidWeight_bounds n with ⟨hr_pos, hr_le, _, _⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by dsimp only [r]; linarith)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by dsimp only [r]; linarith)
  have hk_mem : Memℓp (fun n : ℕ ↦ r n * z n) 2 := by
    refine (lp.memℓp z).mono' fun n ↦ ?_
    rcases ellipsoidWeight_bounds n with ⟨hr_pos, hr_le, _, _⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ (1 - r n) * z n, hx_mem⟩
  let k : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ r n * z n, hk_mem⟩
  have hx_ell : x ∈ hilbertEllipsoidSet := by
    rw [mem_hilbertEllipsoidSet_iff]
    have hterm : (fun n : ℕ ↦ ((1 - r n)⁻¹) ^ 2 * (x n) ^ 2) = fun n : ℕ ↦ (z n) ^ 2 := by
      ext n
      rcases ellipsoidWeight_bounds n with ⟨_, hr_le, _, _⟩
      have hne : 1 - r n ≠ 0 := by dsimp only [r]; linarith
      change ((1 - r n)⁻¹) ^ 2 * ((1 - r n) * z n) ^ 2 = (z n) ^ 2
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hne, one_pow, one_mul]
    change ∑' n : ℕ, ((1 - r n)⁻¹) ^ 2 * (x n) ^ 2 ≤ 1
    rw [hterm, ← lp_two_norm_sq_eq_tsum]
    nlinarith [norm_nonneg z]
  have hk_box : k ∈ hilbertCompactBox := by
    rw [mem_hilbertCompactBox_iff]
    refine ⟨?_, fun n ↦ ?_⟩
    · have hk_le_z : ‖k‖ ≤ ‖z‖ := by
        refine lp.norm_mono (by norm_num) fun n ↦ ?_
        rcases ellipsoidWeight_bounds n with ⟨hr_pos, hr_le, _, _⟩
        change ‖r n * z n‖ ≤ ‖z n‖
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hr_pos]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      exact hk_le_z.trans hz_norm
    · rcases ellipsoidWeight_bounds n with ⟨hr_pos, _, _, _⟩
      have hzn : |z n| ≤ 1 := by
        have h1 : ‖z n‖ ≤ ‖z‖ := lp.norm_apply_le_norm (by norm_num) z n
        simpa [Real.norm_eq_abs] using h1.trans hz_norm
      change |r n * z n| ≤ r n
      rw [abs_mul, abs_of_pos hr_pos]
      exact mul_le_of_le_one_right hr_pos.le hzn
  refine ⟨x, hx_ell, k, hk_box, ?_⟩
  ext n
  change (1 - r n) * z n + r n * z n = z n
  ring

/-- No finite-codimensional subspace $Y \subseteq \ell_2(\mathbb{N})$ satisfies
$B_Y \subseteq \mathrm{hilbertEllipsoidSet}$, showing that the $\varepsilon B_X$ perturbation in
`exists_finCodim_subspace_ball_subset_add_ball_of_hilbert` cannot be omitted. -/
theorem not_exists_finCodim_subspaceUnitBall_subset_hilbertEllipsoidSet :
    ¬ ∃ Y : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2),
        FiniteDimensional ℝ ((lp (fun _ : ℕ ↦ ℝ) 2) ⧸ Y) ∧
        subspaceUnitBall Y ⊆ hilbertEllipsoidSet := by
  have hInfDim : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
    have hli : LinearIndependent ℝ (fun n : ℕ ↦ lp.single 2 n (1 : ℝ)) := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      have hval := congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (f : ∀ _ : ℕ, ℝ) i) hg
      simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Pi.zero_apply, Finset.sum_apply,
        Pi.smul_apply, lp.single_apply, smul_eq_mul] at hval
      simpa [Pi.single_apply, hi] using hval
    intro hfin
    have hlt := hli.lt_aleph0_of_finiteDimensional
    simp at hlt
  rintro ⟨Y, _, hsub⟩
  have hY_ne_bot : Y ≠ ⊥ := by
    intro hbot
    have : FiniteDimensional ℝ Y := by rw [hbot]; infer_instance
    exact hInfDim (Module.Finite.of_submodule_quotient Y)
  obtain ⟨v, hvY, hv_ne⟩ := (Submodule.ne_bot_iff Y).mp hY_ne_bot
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := ‖v‖⁻¹ • v
  have hyY : y ∈ Y := Y.smul_mem _ hvY
  have hy_norm : ‖y‖ = 1 := by
    dsimp only [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  have hy_ne : y ≠ 0 := fun h0 ↦ by simp [h0] at hy_norm
  have hy_ell := mem_hilbertEllipsoidSet_iff.mp
    (hsub (mem_subspaceUnitBall_iff.mpr ⟨hy_norm.le, hyY⟩))
  have hex_coord : ∃ n₀ : ℕ, y n₀ ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact hy_ne (lp.ext (funext h_all))
  rcases hex_coord with ⟨n₀, hn₀⟩
  let w : ℕ → ℝ := fun n ↦ ((1 - (2 : ℝ) ^ (-(n + 1 : ℤ)))⁻¹) ^ 2
  let f : ℕ → ℝ := fun n ↦ (w n - 1) * (y n) ^ 2
  have hf_eq : f = fun n ↦ w n * (y n) ^ 2 - (y n) ^ 2 := by ext n; dsimp only [f]; ring
  have hf_sum : Summable f :=
    hf_eq ▸ (summable_ellipsoid_series y).sub (lp_two_summable_sq y)
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦
    mul_nonneg (sub_nonneg.mpr (ellipsoidWeight_bounds n).2.2.1.le) (sq_nonneg _)
  have hf_pos : 0 < f n₀ :=
    mul_pos (sub_pos.mpr (ellipsoidWeight_bounds n₀).2.2.1) (sq_pos_of_ne_zero hn₀)
  have hle_tsum : f n₀ ≤ ∑' n : ℕ, f n := hf_sum.le_tsum n₀ fun j _ ↦ hf_nonneg j
  have htsum_eq : ∑' n : ℕ, f n = (∑' n : ℕ, w n * (y n) ^ 2) - 1 := by
    rw [hf_eq, (summable_ellipsoid_series y).tsum_sub (lp_two_summable_sq y),
      ← lp_two_norm_sq_eq_tsum, hy_norm, one_pow]
  change ∑' n : ℕ, w n * (y n) ^ 2 ≤ 1 at hy_ell
  linarith

end HilbertSharpness

end Papers.arxiv_2406_17373

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On boundedness of
   Hausdorff-type operators on Sobolev spaces", arXiv:2406.10668v1,
   https://arxiv.org/abs/2406.10668v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_10668.Defs
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

import Mathlib.Analysis.Normed.Affine.Isometry
import TauCeti.Analysis.Normed.Affine.Isometry.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Isometry Rigidity, Measure Preservation, and Sobolev Composition

Formalizes the geometric and operator-theoretic properties of surjective isometries `e : Ω ≃ᵢ Ω`
of a domain `Ω ⊆ ℝⁿ` in A. R. Mirotin's *On boundedness of Hausdorff-type operators on Sobolev
spaces* (`arXiv:2406.10668v1`):

- `Papers.arxiv_2406_10668.exists_affineIsometryEquiv_of_isometryEquiv`: every surjective
  isometry `e : Ω ≃ᵢ Ω` of a connected open subset `Ω ⊆ ℝⁿ` extends uniquely to a global affine
  isometry `g : Euclid n ≃ᵃⁱ[ℝ] Euclid n` satisfying `(Ω : Set (Euclid n)) = g ⁻¹' Ω`.
- `Papers.arxiv_2406_10668.measurePreserving_domainIsometry`: Lemma 3,
  showing every `e : Ω ≃ᵢ Ω` preserves Lebesgue measure on `Ω`.
- `Papers.arxiv_2406_10668.domainIsoCoordFn` and `abs_domainIsoJacobianEntry_le_one`: smooth
  coordinate representation `A(x) = (a_1(x), ..., a_n(x))` and the bound `|∂a_k/∂x_j| ≤ 1`.
- `Papers.arxiv_2406_10668.compIsoLp` and `compIsoComplexW1p`: bounded linear precomposition
  operators on `Lᵖ(Ω; ℂ)` (isometric, norm `≤ 1`) and `ComplexW1p Ω p` (norm `≤ n + 1`, and
  `≤ C * n + 1` when `|∂a_k/∂x_j| ≤ C`), with explicit partial derivative chain rule.

## Main declarations

- `Papers.arxiv_2406_10668.exists_affineIsometryEquiv_of_isometryEquiv`
- `Papers.arxiv_2406_10668.measurePreserving_domainIsometry`
- `Papers.arxiv_2406_10668.compIsoLp`
- `Papers.arxiv_2406_10668.compIsoComplexW1p`

## Source correspondence

Corresponds to `arXiv:2406.10668v1`, Section 2: Lemma 3, smooth coordinate representation `a_k`,
and precomposition estimates in Corollary 4 and Theorem 5.

## Implementation notes

Our proof of Lemma 3 derives Lebesgue measure preservation from global affine extension of
surjective isometries on Euclidean domains rather than citing Zelený's Dynkin-system theorem.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_10668

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Euclidean Isometry Rigidity on Connected Open Sets -/

private def stdBasisVec (n : ℕ) (i : Fin n) : Euclid n :=
  EuclideanSpace.single i 1

private theorem norm_stdBasisVec (n : ℕ) (i : Fin n) : ‖stdBasisVec n i‖ = 1 := by
  have hsq : ‖stdBasisVec n i‖ ^ 2 = 1 ^ 2 := by
    rw [stdBasisVec, PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  nlinarith [norm_nonneg (stdBasisVec n i)]

private theorem norm_stdBasisVec_sub_sq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ‖stdBasisVec n i - stdBasisVec n j‖ ^ 2 = 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ k : Fin n, ‖(stdBasisVec n i - stdBasisVec n j) k‖ ^ 2 =
      ‖(stdBasisVec n i - stdBasisVec n j) i‖ ^ 2 +
        ‖(stdBasisVec n i - stdBasisVec n j) j‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    rw [Finset.sum_eq_single j]
    · intro k hk hkj
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [stdBasisVec, hki, hkj]
    · intro hj
      exact (hj (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).elim
  rw [hsum]
  simp [stdBasisVec, hij, hij.symm]
  norm_num

private theorem eq_of_dist_eq_frame {n : ℕ} {a b : Euclid n} (z₀ : Euclid n) {ε : ℝ} (hε : 0 < ε)
    (h0 : dist a z₀ = dist b z₀)
    (hi : ∀ i : Fin n, dist a (z₀ + ε • stdBasisVec n i) = dist b (z₀ + ε • stdBasisVec n i)) :
    a = b := by
  have h0_sq : ‖a - z₀‖ ^ 2 = ‖b - z₀‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, h0]
  have hinner : ∀ i : Fin n, ⟪a - b, stdBasisVec n i⟫_ℝ = 0 := by
    intro i
    have h1 : dist a (z₀ + ε • stdBasisVec n i) ^ 2 =
        ‖(a - z₀) - ε • stdBasisVec n i‖ ^ 2 := by
      rw [dist_eq_norm, sub_add_eq_sub_sub]
    have h2 : dist b (z₀ + ε • stdBasisVec n i) ^ 2 =
        ‖(b - z₀) - ε • stdBasisVec n i‖ ^ 2 := by
      rw [dist_eq_norm, sub_add_eq_sub_sub]
    have heq : ‖(a - z₀) - ε • stdBasisVec n i‖ ^ 2 =
        ‖(b - z₀) - ε • stdBasisVec n i‖ ^ 2 := by
      rw [← h1, ← h2, hi i]
    rw [norm_sub_sq_real (a - z₀), norm_sub_sq_real (b - z₀),
      inner_smul_right, inner_smul_right] at heq
    have hsc : ε * ⟪a - z₀, stdBasisVec n i⟫_ℝ = ε * ⟪b - z₀, stdBasisVec n i⟫_ℝ := by
      linarith
    have hi_eq : ⟪a - z₀, stdBasisVec n i⟫_ℝ = ⟪b - z₀, stdBasisVec n i⟫_ℝ :=
      mul_left_cancel₀ hε.ne' hsc
    have hdiff : a - b = (a - z₀) - (b - z₀) := by abel
    rw [hdiff, inner_sub_left, hi_eq, sub_self]
  have hab : a - b = 0 := by
    ext i
    have hcoord : (a - b) i = ⟪a - b, stdBasisVec n i⟫_ℝ := by
      simp [stdBasisVec, EuclideanSpace.inner_single_right]
    rw [hcoord, hinner i]
    simp
  exact sub_eq_zero.mp hab

private theorem exists_local_affineIsometryEquiv {n : ℕ} {Ω : Opens (Euclid n)}
    (e : Ω ≃ᵢ Ω) {x₀ : Euclid n} (hx₀ : x₀ ∈ (Ω : Set (Euclid n)))
    {r : ℝ} (hr_pos : 0 < r) (hr_ball : Metric.ball x₀ r ⊆ (Ω : Set (Euclid n))) :
    ∃ g : Euclid n ≃ᵃⁱ[ℝ] Euclid n,
      ∀ y (hy : y ∈ Metric.ball x₀ r), g y = (e ⟨y, hr_ball hy⟩ : Euclid n) := by
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr_pos
  have hp_mem : ∀ i : Fin n, x₀ + r₀ • stdBasisVec n i ∈ (Ω : Set (Euclid n)) := by
    intro i
    apply hr_ball
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr₀_pos.le,
      norm_stdBasisVec, mul_one]
    dsimp [r₀]
    linarith
  let w : Fin n → Euclid n := fun i ↦
    (1 / r₀) • ((e ⟨x₀ + r₀ • stdBasisVec n i, hp_mem i⟩ : Euclid n) - (e ⟨x₀, hx₀⟩ : Euclid n))
  have hw_norm : ∀ i : Fin n, ‖w i‖ = 1 := by
    intro i
    have hdist : dist (e ⟨x₀ + r₀ • stdBasisVec n i, hp_mem i⟩) (e ⟨x₀, hx₀⟩) = r₀ := by
      rw [e.dist_eq]
      change dist (x₀ + r₀ • stdBasisVec n i) x₀ = r₀
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hr₀_pos.le, norm_stdBasisVec, mul_one]
    rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hr₀_pos.le), ← dist_eq_norm]
    change (1 / r₀) * dist (e ⟨x₀ + r₀ • stdBasisVec n i, hp_mem i⟩) (e ⟨x₀, hx₀⟩) = 1
    rw [hdist, one_div_mul_cancel hr₀_pos.ne']
  have hw_orth : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with hij
    · subst hij
      rw [real_inner_self_eq_norm_sq, hw_norm, one_pow]
    · have hsub_sq : ‖w i - w j‖ ^ 2 = 2 := by
        have hw_sub : w i - w j =
            (1 / r₀) • ((e ⟨x₀ + r₀ • stdBasisVec n i, hp_mem i⟩ : Euclid n) -
              (e ⟨x₀ + r₀ • stdBasisVec n j, hp_mem j⟩ : Euclid n)) := by
          simp only [w]
          module
        have hdist :
            dist (e ⟨x₀ + r₀ • stdBasisVec n i, hp_mem i⟩)
              (e ⟨x₀ + r₀ • stdBasisVec n j, hp_mem j⟩) =
              r₀ * ‖stdBasisVec n i - stdBasisVec n j‖ := by
          rw [e.dist_eq]
          change dist (x₀ + r₀ • stdBasisVec n i) (x₀ + r₀ • stdBasisVec n j) = _
          rw [dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hr₀_pos.le]
        rw [hw_sub, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hr₀_pos.le),
          ← dist_eq_norm]
        change ((1 / r₀) * dist (e ⟨x₀ + r₀ • stdBasisVec n i, hp_mem i⟩)
          (e ⟨x₀ + r₀ • stdBasisVec n j, hp_mem j⟩)) ^ 2 = 2
        rw [hdist, ← mul_assoc, one_div_mul_cancel hr₀_pos.ne', one_mul,
          norm_stdBasisVec_sub_sq hij]
      have hpol := norm_sub_sq_real (w i) (w j)
      rw [hw_norm i, hw_norm j, hsub_sq] at hpol
      linarith
  by_cases hn : n = 0
  · subst hn
    refine ⟨AffineIsometryEquiv.refl ℝ (Euclid 0), fun y hy ↦ Subsingleton.elim _ _⟩
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range w) := by
      have hcard : Fintype.card (Fin n) = Module.finrank ℝ (Euclid n) := by simp
      rw [top_le_iff, hw_orth.linearIndependent.span_eq_top_of_card_eq_finrank hcard]
    let b : OrthonormalBasis (Fin n) ℝ (Euclid n) := OrthonormalBasis.mk hw_orth hsp
    let L : Euclid n ≃ₗᵢ[ℝ] Euclid n := b.repr.symm
    have hL_basis : ∀ i : Fin n, L (stdBasisVec n i) = w i := by
      intro i
      simp [L, b, stdBasisVec, OrthonormalBasis.repr_symm_single, OrthonormalBasis.coe_mk]
    let g : Euclid n ≃ᵃⁱ[ℝ] Euclid n :=
      (AffineIsometryEquiv.vaddConst ℝ (-x₀)).trans
        (L.toAffineIsometryEquiv.trans
          (AffineIsometryEquiv.vaddConst ℝ (e ⟨x₀, hx₀⟩ : Euclid n)))
    have hg_apply : ∀ y : Euclid n, g y = L (y - x₀) + (e ⟨x₀, hx₀⟩ : Euclid n) := by
      intro y
      simp [g, sub_eq_add_neg, add_comm]
    have hg_x₀ : g x₀ = (e ⟨x₀, hx₀⟩ : Euclid n) := by
      simp [hg_apply]
    have hg_pi : ∀ i : Fin n,
        g (x₀ + r₀ • stdBasisVec n i) = (e ⟨x₀ + r₀ • stdBasisVec n i, hp_mem i⟩ : Euclid n) := by
      intro i
      rw [hg_apply, add_sub_cancel_left, map_smul, hL_basis]
      simp only [w, smul_smul, mul_one_div_cancel hr₀_pos.ne', one_smul, sub_add_cancel]
    refine ⟨g, fun y hy ↦ ?_⟩
    have hy' : g.symm (e ⟨y, hr_ball hy⟩ : Euclid n) = y := by
      refine eq_of_dist_eq_frame x₀ hr₀_pos ?_ ?_
      · have hx₀' : g.symm (e ⟨x₀, hx₀⟩ : Euclid n) = x₀ := g.symm_apply_eq.mpr hg_x₀.symm
        conv_lhs => rw [← hx₀']
        rw [g.symm.isometry.dist_eq]
        exact e.dist_eq ⟨y, hr_ball hy⟩ ⟨x₀, hx₀⟩
      · intro i
        have hpi' : g.symm (e ⟨x₀ + r₀ • stdBasisVec n i, hp_mem i⟩ : Euclid n) =
            x₀ + r₀ • stdBasisVec n i := g.symm_apply_eq.mpr (hg_pi i).symm
        conv_lhs => rw [← hpi']
        rw [g.symm.isometry.dist_eq]
        exact e.dist_eq ⟨y, hr_ball hy⟩ ⟨x₀ + r₀ • stdBasisVec n i, hp_mem i⟩
    exact (g.symm_apply_eq.mp hy').symm

private theorem isClosed_interior_eq_affineIsometryEquiv {n : ℕ} {Ω : Opens (Euclid n)}
    (e : Ω ≃ᵢ Ω) (g : Euclid n ≃ᵃⁱ[ℝ] Euclid n) :
    IsClosed (interior {x : Ω | g (x : Euclid n) = (e x : Euclid n)}) := by
  let S : Set Ω := {x : Ω | g (x : Euclid n) = (e x : Euclid n)}
  let W : Set Ω := interior S
  have hW_open : IsOpen W := isOpen_interior
  rw [← closure_subset_iff_isClosed]
  intro x₁ hx₁
  rcases Metric.isOpen_iff.mp Ω.isOpen (x₁ : Euclid n) x₁.2 with ⟨s, hs_pos, hs_ball⟩
  let U₁ : Set Ω := Metric.ball x₁ (s / 4)
  have hU₁_open : IsOpen U₁ := Metric.isOpen_ball
  have hx₁_U₁ : x₁ ∈ U₁ := Metric.mem_ball_self (by linarith)
  rcases mem_closure_iff.mp hx₁ U₁ hU₁_open hx₁_U₁ with ⟨z₀, hz₀_U₁, hz₀_W⟩
  rcases Metric.isOpen_iff.mp hW_open z₀ hz₀_W with ⟨δ, hδ_pos, hδ_sub⟩
  let ε : ℝ := min (δ / 2) (s / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by linarith)
  have hz₀_S : g (z₀ : Euclid n) = (e z₀ : Euclid n) := interior_subset hz₀_W
  have hzi_mem : ∀ i : Fin n,
      (z₀ : Euclid n) + ε • stdBasisVec n i ∈ (Ω : Set (Euclid n)) := by
    intro i
    apply hs_ball
    rw [Metric.mem_ball]
    have hd1 : dist ((z₀ : Euclid n) + ε • stdBasisVec n i) (z₀ : Euclid n) = ε := by
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hε_pos.le,
        norm_stdBasisVec, mul_one]
    have hd2 : dist (z₀ : Euclid n) (x₁ : Euclid n) < s / 4 := Metric.mem_ball.mp hz₀_U₁
    have hε_le : ε ≤ s / 4 := min_le_right _ _
    linarith [dist_triangle ((z₀ : Euclid n) + ε • stdBasisVec n i) (z₀ : Euclid n) (x₁ : Euclid n)]
  have hzi_S : ∀ i : Fin n,
      g ((z₀ : Euclid n) + ε • stdBasisVec n i) =
        (e ⟨(z₀ : Euclid n) + ε • stdBasisVec n i, hzi_mem i⟩ : Euclid n) := by
    intro i
    have hmem : (⟨(z₀ : Euclid n) + ε • stdBasisVec n i, hzi_mem i⟩ : Ω) ∈ W := by
      apply hδ_sub
      rw [Metric.mem_ball]
      change dist ((z₀ : Euclid n) + ε • stdBasisVec n i) (z₀ : Euclid n) < δ
      rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg hε_pos.le, norm_stdBasisVec, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    exact interior_subset hmem
  have hU₁_sub_S : U₁ ⊆ S := by
    intro y hy
    change g (y : Euclid n) = (e y : Euclid n)
    have hy' : g.symm (e y : Euclid n) = (y : Euclid n) := by
      refine eq_of_dist_eq_frame (z₀ : Euclid n) hε_pos ?_ ?_
      · have hz₀' : g.symm (e z₀ : Euclid n) = (z₀ : Euclid n) :=
          g.symm_apply_eq.mpr hz₀_S.symm
        conv_lhs => rw [← hz₀']
        rw [g.symm.isometry.dist_eq]
        exact e.dist_eq y z₀
      · intro i
        have hzi' : g.symm (e ⟨(z₀ : Euclid n) + ε • stdBasisVec n i, hzi_mem i⟩ : Euclid n) =
            (z₀ : Euclid n) + ε • stdBasisVec n i := g.symm_apply_eq.mpr (hzi_S i).symm
        conv_lhs => rw [← hzi']
        rw [g.symm.isometry.dist_eq]
        exact e.dist_eq y ⟨(z₀ : Euclid n) + ε • stdBasisVec n i, hzi_mem i⟩
    exact (g.symm_apply_eq.mp hy').symm
  exact mem_interior.mpr ⟨U₁, hU₁_sub_S, hU₁_open, hx₁_U₁⟩

/-- **Euclidean isometry rigidity on domains**: every surjective isometry `e : Ω ≃ᵢ Ω` of a
connected open subset `Ω ⊆ ℝⁿ` extends to a global affine isometry `g : Euclid n ≃ᵃⁱ[ℝ] Euclid n`
such that `(Ω : Set (Euclid n)) = g ⁻¹' Ω`. -/
theorem exists_affineIsometryEquiv_of_isometryEquiv {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) :
    ∃ g : Euclid n ≃ᵃⁱ[ℝ] Euclid n,
      (∀ x : Ω, g (x : Euclid n) = (e x : Euclid n)) ∧
        (Ω : Set (Euclid n)) = g ⁻¹' (Ω : Set (Euclid n)) := by
  rcases hΩ.1 with ⟨x₀, hx₀⟩
  rcases Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀ with ⟨r, hr_pos, hr_ball⟩
  rcases exists_local_affineIsometryEquiv e hx₀ hr_pos hr_ball with ⟨g, hball_eq⟩
  let S : Set Ω := {x : Ω | g (x : Euclid n) = (e x : Euclid n)}
  let W : Set Ω := interior S
  have hx₀_W : (⟨x₀, hx₀⟩ : Ω) ∈ W := by
    refine mem_interior.mpr ⟨Metric.ball (⟨x₀, hx₀⟩ : Ω) r, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hr_pos⟩
    intro x hx
    exact hball_eq x (Metric.mem_ball.mp hx)
  have hpre : PreconnectedSpace Ω := Subtype.preconnectedSpace hΩ.2
  have hW_univ : W = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_interior_eq_affineIsometryEquiv e g, isOpen_interior⟩
      ⟨⟨x₀, hx₀⟩, hx₀_W⟩
  have hge : ∀ x : Ω, g (x : Euclid n) = (e x : Euclid n) := by
    intro x
    have hxW : x ∈ W := by rw [hW_univ]; trivial
    exact interior_subset hxW
  refine ⟨g, hge, ?_⟩
  ext x
  simp only [Set.mem_preimage]
  constructor
  · intro hx
    rw [hge ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).2
  · intro hgx
    let y : Ω := e.symm ⟨g x, hgx⟩
    have hgy : g (y : Euclid n) = g x := by
      rw [hge y]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨g x, hgx⟩)
    rw [← g.injective hgy]
    exact y.2

/-! ### Smooth Coordinates, Measure Preservation (Lemma 3), and Jacobian Bounds -/

/-- The global affine isometry extending `e : Ω ≃ᵢ Ω`. -/
def extendAffineIsometry {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) : Euclid n ≃ᵃⁱ[ℝ] Euclid n :=
  Classical.choose (exists_affineIsometryEquiv_of_isometryEquiv hΩ e)

theorem extendAffineIsometry_apply {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) (x : Ω) :
    extendAffineIsometry hΩ e (x : Euclid n) = (e x : Euclid n) :=
  (Classical.choose_spec (exists_affineIsometryEquiv_of_isometryEquiv hΩ e)).1 x

theorem preimage_extendAffineIsometry {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) :
    (Ω : Set (Euclid n)) = extendAffineIsometry hΩ e ⁻¹' (Ω : Set (Euclid n)) :=
  (Classical.choose_spec (exists_affineIsometryEquiv_of_isometryEquiv hΩ e)).2

/-- **Lemma 3**: the affine extension of every surjective isometry `e : Ω ≃ᵢ Ω`
of a domain `Ω ⊆ ℝⁿ` preserves the restricted Lebesgue measure `volume.restrict Ω`. -/
theorem measurePreserving_extendAffineIsometry {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) :
    MeasurePreserving (extendAffineIsometry hΩ e) (volume.restrict (Ω : Set (Euclid n)))
      (volume.restrict (Ω : Set (Euclid n))) := by
  have hg_mp : MeasurePreserving (extendAffineIsometry hΩ e) volume volume :=
    (extendAffineIsometry hΩ e).measurePreserving
  have hres := hg_mp.restrict_preimage Ω.isOpen.measurableSet
  rwa [← preimage_extendAffineIsometry hΩ e] at hres

/-- **Lemma 3 (intrinsic subtype form)**: every surjective isometry `e : Ω ≃ᵢ Ω`
of a domain `Ω ⊆ ℝⁿ` preserves the induced Lebesgue measure `volume.comap Subtype.val` on `Ω`. -/
theorem measurePreserving_domainIsometry {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) :
    MeasurePreserving e (volume.comap (Subtype.val : Ω → Euclid n))
      (volume.comap (Subtype.val : Ω → Euclid n)) := by
  have hemb : MeasurableEmbedding (Subtype.val : Ω → Euclid n) :=
    MeasurableEmbedding.subtype_coe Ω.isOpen.measurableSet
  refine ⟨e.continuous.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.continuous.measurable hs,
    hemb.comap_apply, hemb.comap_apply]
  have himg : (Subtype.val : Ω → Euclid n) '' (e ⁻¹' s) =
      (extendAffineIsometry hΩ e) ⁻¹' ((Subtype.val : Ω → Euclid n) '' s) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, hx, (extendAffineIsometry_apply hΩ e x).symm⟩
    · rintro ⟨z, hz, hyz⟩
      have hgy : extendAffineIsometry hΩ e y ∈ (Ω : Set (Euclid n)) := hyz ▸ z.2
      have hyΩ : y ∈ (Ω : Set (Euclid n)) := by
        rw [preimage_extendAffineIsometry hΩ e]
        exact hgy
      refine ⟨⟨y, hyΩ⟩, ?_, rfl⟩
      have hez : (e ⟨y, hyΩ⟩ : Euclid n) = (z : Euclid n) :=
        (extendAffineIsometry_apply hΩ e ⟨y, hyΩ⟩).symm.trans hyz.symm
      exact Subtype.ext hez ▸ hz
  rw [himg]
  exact (extendAffineIsometry hΩ e).measurePreserving.measure_preimage
    (hemb.measurableSet_image.mpr hs).nullMeasurableSet

/-- The `k`-th coordinate function `a_k : ℝⁿ → ℝ` of the affine extension of `e : Ω ≃ᵢ Ω`. -/
def domainIsoCoordFn {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) (k : Fin n) (x : Euclid n) : ℝ :=
  extendAffineIsometry hΩ e x k

theorem contDiff_domainIsoCoordFn {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) (k : Fin n) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (domainIsoCoordFn hΩ e k) := by
  let g := extendAffineIsometry hΩ e
  have hg : (g : Euclid n → Euclid n) =
      fun y ↦ (g.linearIsometryEquiv : Euclid n →L[ℝ] Euclid n) y + g 0 :=
    funext fun y ↦ by simpa using g.map_vadd 0 y
  have hcont : ContDiff ℝ (⊤ : WithTop ℕ∞) (g : Euclid n → Euclid n) := by
    rw [hg]
    exact (g.linearIsometryEquiv : Euclid n →L[ℝ] Euclid n).contDiff.add contDiff_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).contDiff.comp hcont

/-- The `(k, j)` Jacobian entry `∂a_k/∂x_j` of `e : Ω ≃ᵢ Ω`, constant across `ℝⁿ`. -/
def domainIsoJacobianEntry {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) (k j : Fin n) : ℝ :=
  (extendAffineIsometry hΩ e).linearIsometryEquiv (stdBasisVec n j) k

@[simp]
theorem domainIsoJacobianEntry_apply {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) (k j : Fin n) :
    domainIsoJacobianEntry hΩ e k j =
      (extendAffineIsometry hΩ e).linearIsometryEquiv (EuclideanSpace.single j (1 : ℝ)) k := by
  simp [domainIsoJacobianEntry, stdBasisVec]

theorem fderiv_domainIsoCoordFn {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) (k j : Fin n) (x : Euclid n) :
    fderiv ℝ (domainIsoCoordFn hΩ e k) x (EuclideanSpace.single j 1) =
      domainIsoJacobianEntry hΩ e k j := by
  let g := extendAffineIsometry hΩ e
  have hg : ⇑g = fun y ↦ (g.linearIsometryEquiv : Euclid n →L[ℝ] Euclid n) y + g 0 :=
    funext fun y ↦ by simpa using g.map_vadd 0 y
  have hfg : HasFDerivAt g (g.linearIsometryEquiv : Euclid n →L[ℝ] Euclid n) x := by
    rw [hg]
    exact (g.linearIsometryEquiv : Euclid n →L[ℝ] Euclid n).hasFDerivAt.add_const (g 0)
  have hcomp : HasFDerivAt (domainIsoCoordFn hΩ e k)
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).comp
        (g.linearIsometryEquiv : Euclid n →L[ℝ] Euclid n)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) k).hasFDerivAt.comp x hfg
  rw [hcomp.fderiv]
  rfl

theorem abs_domainIsoJacobianEntry_le_one {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (e : Ω ≃ᵢ Ω) (k j : Fin n) :
    |domainIsoJacobianEntry hΩ e k j| ≤ 1 := by
  rw [domainIsoJacobianEntry, ← Real.norm_eq_abs]
  calc ‖(extendAffineIsometry hΩ e).linearIsometryEquiv (stdBasisVec n j) k‖
      ≤ ‖(extendAffineIsometry hΩ e).linearIsometryEquiv (stdBasisVec n j)‖ :=
        PiLp.norm_apply_le _ k
    _ = ‖stdBasisVec n j‖ := LinearIsometryEquiv.norm_map _ _
    _ = 1 := norm_stdBasisVec n j

/-! ### Composition Operators on `Lᵖ(Ω; ℂ)` and `ComplexW1p Ω p` -/

/-- Bounded `ℂ`-linear precomposition operator `f ↦ f ∘ e` on `Lᵖ(Ω; ℂ)` for `e : Ω ≃ᵢ Ω`. -/
def compIsoLp {n : ℕ} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω) :
    Lp ℂ p (volume.restrict (Ω : Set (Euclid n))) →L[ℂ]
      Lp ℂ p (volume.restrict (Ω : Set (Euclid n))) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (extendAffineIsometry hΩ e)
    (measurePreserving_extendAffineIsometry hΩ e)).toContinuousLinearMap

theorem compIsoLp_apply_ae {n : ℕ} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω)
    (f : Lp ℂ p (volume.restrict (Ω : Set (Euclid n)))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)),
      compIsoLp hΩ p e f x = f (extendAffineIsometry hΩ e x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_extendAffineIsometry hΩ e)

theorem norm_compIsoLp {n : ℕ} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω)
    (f : Lp ℂ p (volume.restrict (Ω : Set (Euclid n)))) :
    ‖compIsoLp hΩ p e f‖ = ‖f‖ :=
  (Lp.compMeasurePreservingₗᵢ ℂ (extendAffineIsometry hΩ e)
    (measurePreserving_extendAffineIsometry hΩ e)).norm_map f

theorem norm_compIsoLp_le {n : ℕ} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω) :
    ‖compIsoLp hΩ p e‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul, norm_compIsoLp]

private theorem linearIsometryEquiv_symm_apply_eq_sum {n : ℕ}
    (L : Euclid n ≃ₗᵢ[ℝ] Euclid n) (v : Euclid n) (j : Fin n) :
    (L.symm v) j = ∑ k : Fin n, v k * L (stdBasisVec n j) k := by
  have hcoord : ∀ w : Euclid n, w j = ⟪w, stdBasisVec n j⟫_ℝ := fun w ↦ by
    simp [stdBasisVec, EuclideanSpace.inner_single_right]
  rw [hcoord, ← L.inner_map_map, L.apply_symm_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

private theorem coeFn_finset_sum_lp_complex {n : ℕ} {Ω : Opens (Euclid n)} {p : ℝ≥0∞}
    (s : Finset (Fin n)) (f : Fin n → Lp ℂ p (volume.restrict (Ω : Set (Euclid n)))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)), (∑ k ∈ s, f k) x = ∑ k ∈ s, f k x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ p (volume.restrict (Ω : Set (Euclid n)))] with x hx
    rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ k ∈ s, f k), ih] with x hadd hsum
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hsum]

private def compIsoComplexW1pAux {n : ℕ} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω) (u : ComplexW1p Ω p) : ComplexW1p Ω p :=
  let g := extendAffineIsometry hΩ e
  let hΩg := preimage_extendAffineIsometry hΩ e
  let T : TauCeti.W1p (volume : Measure (Euclid n)) Ω p →L[ℝ]
      TauCeti.W1p (volume : Measure (Euclid n)) Ω p :=
    TauCeti.W1p.compAffineIsometryEquivL g hΩg
  ComplexW1p.ofPair (T u.re) (T u.im)

private theorem value_compIsoComplexW1pAux {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω) (u : ComplexW1p Ω p) :
    (compIsoComplexW1pAux hΩ p e u).value = compIsoLp hΩ p e u.value := by
  let g := extendAffineIsometry hΩ e
  let hΩg := preimage_extendAffineIsometry hΩ e
  apply Lp.ext
  filter_upwards [(compIsoComplexW1pAux hΩ p e u).value_apply_ae,
    compIsoLp_apply_ae hΩ p e u.value,
    (measurePreserving_extendAffineIsometry hΩ e).quasiMeasurePreserving.ae u.value_apply_ae,
    TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := p) g hΩg u.re,
    TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := p) g hΩg u.im]
    with x hv1 hlp hv2 hre_ae him_ae
  rw [hv1, hlp, hv2]
  change (TauCeti.W1p.value (TauCeti.W1p.compAffineIsometryEquivL g hΩg u.re) x : ℂ) +
      Complex.I * (TauCeti.W1p.value (TauCeti.W1p.compAffineIsometryEquivL g hΩg u.im) x : ℂ) =
    (TauCeti.W1p.value u.re (g x) : ℂ) + Complex.I * (TauCeti.W1p.value u.im (g x) : ℂ)
  rw [hre_ae, him_ae]

private theorem partialDeriv_compIsoComplexW1pAux {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω)
    (u : ComplexW1p Ω p) (j : Fin n) :
    (compIsoComplexW1pAux hΩ p e u).partialDeriv j =
      ∑ k : Fin n, ((domainIsoJacobianEntry hΩ e k j : ℝ) : ℂ) •
        compIsoLp hΩ p e (u.partialDeriv k) := by
  let g := extendAffineIsometry hΩ e
  let hΩg := preimage_extendAffineIsometry hΩ e
  apply Lp.ext
  have hsum_ae := coeFn_finset_sum_lp_complex (p := p) (Ω := Ω) Finset.univ
    (fun k : Fin n ↦ ((domainIsoJacobianEntry hΩ e k j : ℝ) : ℂ) •
      compIsoLp hΩ p e (u.partialDeriv k))
  have hall_k : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid n)), ∀ k : Fin n,
      (((domainIsoJacobianEntry hΩ e k j : ℝ) : ℂ) •
        compIsoLp hΩ p e (u.partialDeriv k)) x =
      ((domainIsoJacobianEntry hΩ e k j : ℝ) : ℂ) *
        ((TauCeti.W1p.gradient u.re (g x) k : ℂ) +
          Complex.I * (TauCeti.W1p.gradient u.im (g x) k : ℂ)) := by
    rw [eventually_all]
    intro k
    filter_upwards [Lp.coeFn_smul ((domainIsoJacobianEntry hΩ e k j : ℝ) : ℂ)
        (compIsoLp hΩ p e (u.partialDeriv k)),
      compIsoLp_apply_ae hΩ p e (u.partialDeriv k),
      (measurePreserving_extendAffineIsometry hΩ e).quasiMeasurePreserving.ae
        (u.partialDeriv_apply_ae k)] with x hsm hlp hpd
    rw [hsm, Pi.smul_apply, smul_eq_mul, hlp, hpd]
  filter_upwards [(compIsoComplexW1pAux hΩ p e u).partialDeriv_apply_ae j,
    TauCeti.W1p.gradient_compAffineIsometryEquivL_ae (p := p) g hΩg u.re,
    TauCeti.W1p.gradient_compAffineIsometryEquivL_ae (p := p) g hΩg u.im,
    hsum_ae, hall_k] with x hd hgre hgim hsum hk
  rw [hd, hsum]
  simp_rw [hk]
  change (TauCeti.W1p.gradient (TauCeti.W1p.compAffineIsometryEquivL g hΩg u.re) x j : ℂ) +
      Complex.I *
        (TauCeti.W1p.gradient (TauCeti.W1p.compAffineIsometryEquivL g hΩg u.im) x j : ℂ) = _
  rw [hgre, hgim, linearIsometryEquiv_symm_apply_eq_sum, linearIsometryEquiv_symm_apply_eq_sum]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [domainIsoJacobianEntry]
  ring

private theorem norm_compIsoComplexW1pAux_le_of_jacobian_bound {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k j : Fin n, |domainIsoJacobianEntry hΩ e k j| ≤ C)
    (u : ComplexW1p Ω p) :
    ‖compIsoComplexW1pAux hΩ p e u‖ ≤ (C * n + 1) * ‖u‖ := by
  have hv : ‖(compIsoComplexW1pAux hΩ p e u).value‖ = ‖u.value‖ := by
    rw [value_compIsoComplexW1pAux, norm_compIsoLp]
  have hp : ∀ j : Fin n,
      ‖(compIsoComplexW1pAux hΩ p e u).partialDeriv j‖ ≤
        C * ∑ k : Fin n, ‖u.partialDeriv k‖ := by
    intro j
    rw [partialDeriv_compIsoComplexW1pAux]
    calc ‖∑ k : Fin n, ((domainIsoJacobianEntry hΩ e k j : ℝ) : ℂ) •
          compIsoLp hΩ p e (u.partialDeriv k)‖
        ≤ ∑ k : Fin n, ‖((domainIsoJacobianEntry hΩ e k j : ℝ) : ℂ) •
            compIsoLp hΩ p e (u.partialDeriv k)‖ := norm_sum_le _ _
      _ = ∑ k : Fin n, |domainIsoJacobianEntry hΩ e k j| * ‖u.partialDeriv k‖ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_compIsoLp]
      _ ≤ ∑ k : Fin n, C * ‖u.partialDeriv k‖ := by
            gcongr with k _
            exact hC k j
      _ = C * ∑ k : Fin n, ‖u.partialDeriv k‖ := by rw [← Finset.mul_sum]
  have hsum : ∑ j : Fin n, ‖(compIsoComplexW1pAux hΩ p e u).partialDeriv j‖ ≤
      (n : ℝ) * (C * ∑ k : Fin n, ‖u.partialDeriv k‖) := by
    calc ∑ j : Fin n, ‖(compIsoComplexW1pAux hΩ p e u).partialDeriv j‖
        ≤ ∑ _ : Fin n, (C * ∑ k : Fin n, ‖u.partialDeriv k‖) :=
          Finset.sum_le_sum fun j _ ↦ hp j
      _ = (n : ℝ) * (C * ∑ k : Fin n, ‖u.partialDeriv k‖) := by simp
  have hS : 0 ≤ ∑ k : Fin n, ‖u.partialDeriv k‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have h0 : 0 ≤ C * (n : ℝ) * ‖u.value‖ := by positivity
  rw [ComplexW1p.norm_def, hv, ComplexW1p.norm_def]
  linarith [show (C * (n : ℝ) + 1) * (‖u.value‖ + ∑ k : Fin n, ‖u.partialDeriv k‖) =
    ‖u.value‖ + (n : ℝ) * (C * ∑ k : Fin n, ‖u.partialDeriv k‖) +
      C * (n : ℝ) * ‖u.value‖ + ∑ k : Fin n, ‖u.partialDeriv k‖ by ring]

/-- Bounded `ℂ`-linear precomposition operator `u ↦ u ∘ e` on `ComplexW1p Ω p` for `e : Ω ≃ᵢ Ω`. -/
def compIsoComplexW1p {n : ℕ} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω) :
    ComplexW1p Ω p →L[ℂ] ComplexW1p Ω p :=
  LinearMap.mkContinuous
    { toFun := compIsoComplexW1pAux hΩ p e
      map_add' := fun u v ↦ by
        apply ComplexW1p.ext <;> simp [compIsoComplexW1pAux, map_add]
      map_smul' := fun c u ↦ by
        apply ComplexW1p.ext <;> simp [compIsoComplexW1pAux, map_sub, map_add, map_smul] }
    (n + 1 : ℝ)
    (fun u ↦ by
      simpa using norm_compIsoComplexW1pAux_le_of_jacobian_bound hΩ p e zero_le_one
        (abs_domainIsoJacobianEntry_le_one hΩ e) u)

@[simp]
theorem value_compIsoComplexW1p {n : ℕ} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω) (u : ComplexW1p Ω p) :
    (compIsoComplexW1p hΩ p e u).value = compIsoLp hΩ p e u.value :=
  value_compIsoComplexW1pAux hΩ p e u

theorem partialDeriv_compIsoComplexW1p {n : ℕ} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω) (u : ComplexW1p Ω p) (j : Fin n) :
    (compIsoComplexW1p hΩ p e u).partialDeriv j =
      ∑ k : Fin n, ((domainIsoJacobianEntry hΩ e k j : ℝ) : ℂ) •
        compIsoLp hΩ p e (u.partialDeriv k) :=
  partialDeriv_compIsoComplexW1pAux hΩ p e u j

theorem norm_compIsoComplexW1p_le {n : ℕ} {Ω : Opens (Euclid n)} (hΩ : IsEuclideanDomain Ω)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω) (u : ComplexW1p Ω p) :
    ‖compIsoComplexW1p hΩ p e u‖ ≤ (n + 1 : ℝ) * ‖u‖ := by
  change ‖compIsoComplexW1pAux hΩ p e u‖ ≤ (n + 1 : ℝ) * ‖u‖
  simpa using norm_compIsoComplexW1pAux_le_of_jacobian_bound hΩ p e zero_le_one
    (abs_domainIsoJacobianEntry_le_one hΩ e) u

theorem norm_compIsoComplexW1p_le_of_jacobian_bound {n : ℕ} {Ω : Opens (Euclid n)}
    (hΩ : IsEuclideanDomain Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (e : Ω ≃ᵢ Ω)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k j : Fin n, |domainIsoJacobianEntry hΩ e k j| ≤ C)
    (u : ComplexW1p Ω p) :
    ‖compIsoComplexW1p hΩ p e u‖ ≤ (C * n + 1) * ‖u‖ :=
  norm_compIsoComplexW1pAux_le_of_jacobian_bound hΩ p e hC0 hC u

end Papers.arxiv_2406_10668

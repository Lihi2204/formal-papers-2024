module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng-Yi Liao, Lijun Ding, Yang Zheng,
   "Inexact Augmented Lagrangian Methods for Conic Programs: Quadratic Growth and Linear
   Convergence", arXiv:2410.22683v1, https://arxiv.org/abs/2410.22683v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import TauCeti.Analysis.Convex.Intrinsic

/-!
# Bounded Linear Regularity and Bauschke–Borwein–Li Corollary 3

This module formalizes **bounded linear regularity** (`def:blr`, Definition 5.6 of Bauschke–Borwein
1996) and proves the sufficient regularity criterion (`prop:blr-sufficient`, Bauschke–Borwein–Li
1999, Corollary 3) from Appendix A.4 of Liao–Ding–Zheng (`arXiv:2410.22683v1`):

1. **Definition (`IsBoundedlyLinearRegular`)**: for a family of sets `D : ι → Set E` with
   nonempty intersection, every bounded set `V` admits `κ > 0` such that
   `Metric.infDist x (⋂ i, D i) ≤ κ * ⨆ i, Metric.infDist x (D i)` for all `x ∈ V`, together with
   the binary form `IsBoundedlyLinearRegularPair` for two sets.
2. **Polyhedral affine-subspace and finite-intersection Hoffman bounds**: every affine subspace in
   a finite-dimensional real inner product space is a convex polyhedron, and any finite nonempty
   intersection of convex polyhedra is globally linearly regular via stacked Hoffman bounds.
3. **Bauschke–Borwein–Li Corollary 3 (`isBoundedlyLinearRegular_of_polyhedral_inter_relint`)**: if
   `D₁, ..., Dᵣ` are convex polyhedra and `D_{r+1}, ..., D_m` are closed convex sets such that
   `(⋂ i ≤ r, D_i) ∩ (⋂ i > r, intrinsicInterior ℝ (D_i))` is nonempty, then the collection is
   boundedly linear regular, together with the binary specialization `blr_polyhedron_inter_relint`
   used directly in the primal and dual quadratic growth proofs.
-/

@[expose] public section

open Metric Set
open scoped InnerProductSpace

namespace Papers.arxiv_2410_22683

/-! ### Bounded Linear Regularity Definition -/

section Definition

/-- A family of sets `D : ι → Set E` is **boundedly linear regular** (`def:blr`, Definition 5.6 of
Bauschke–Borwein 1996) if `⋂ i, D i` is nonempty and for every bounded set `V ⊆ E` there exists
`κ > 0` with `dist(x, ⋂ i, D i) ≤ κ * sup_i dist(x, D i)` for all `x ∈ V`. -/
def IsBoundedlyLinearRegular {E ι : Type*} [PseudoMetricSpace E] (D : ι → Set E) : Prop :=
  (⋂ i, D i).Nonempty ∧
    ∀ ⦃V : Set E⦄, Bornology.IsBounded V →
      ∃ κ > 0, ∀ x ∈ V, Metric.infDist x (⋂ i, D i) ≤ κ * ⨆ i, Metric.infDist x (D i)

/-- Binary specialization of bounded linear regularity for two sets `D₁, D₂ ⊆ E`. -/
def IsBoundedlyLinearRegularPair {E : Type*} [PseudoMetricSpace E] (D₁ D₂ : Set E) : Prop :=
  (D₁ ∩ D₂).Nonempty ∧
    ∀ ⦃V : Set E⦄, Bornology.IsBounded V →
      ∃ κ > 0, ∀ x ∈ V,
        Metric.infDist x (D₁ ∩ D₂) ≤ κ * max (Metric.infDist x D₁) (Metric.infDist x D₂)

private lemma infDist_le_iSup {E ι : Type*} [PseudoMetricSpace E] [Finite ι]
    (D : ι → Set E) (x : E) (i : ι) :
    Metric.infDist x (D i) ≤ ⨆ j, Metric.infDist x (D j) :=
  le_ciSup (Set.Finite.bddAbove (Set.finite_range fun j ↦ Metric.infDist x (D j))) i

/-- Equivalence between `IsBoundedlyLinearRegularPair D₁ D₂` and `IsBoundedlyLinearRegular` on
`Bool`. -/
theorem isBoundedlyLinearRegularPair_iff_bool {E : Type*} [PseudoMetricSpace E]
    (D₁ D₂ : Set E) :
    IsBoundedlyLinearRegularPair D₁ D₂ ↔
      IsBoundedlyLinearRegular (fun b : Bool ↦ if b then D₁ else D₂) := by
  have hinter : (⋂ b : Bool, if b then D₁ else D₂) = D₁ ∩ D₂ := by
    ext x; simp [Bool.forall_bool, and_comm]
  have hsup (x : E) : (⨆ b : Bool, Metric.infDist x (if b then D₁ else D₂)) =
      max (Metric.infDist x D₁) (Metric.infDist x D₂) := by
    refine le_antisymm (ciSup_le fun b ↦ by cases b <;> simp) ?_
    exact max_le
      (infDist_le_iSup (fun b : Bool ↦ if b then D₁ else D₂) x true)
      (infDist_le_iSup (fun b : Bool ↦ if b then D₁ else D₂) x false)
  rw [IsBoundedlyLinearRegular, IsBoundedlyLinearRegularPair, hinter]
  simp_rw [hsup]

end Definition

/-! ### Polyhedral Affine Subspaces and Global Polyhedral Linear Regularity -/

section PolyhedralHoffman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma hilbertProjection_congr {K₁ K₂ : Set E} (h : K₁ = K₂) (hne₁ : K₁.Nonempty)
    (hcomp₁ : IsComplete K₁) (hconv₁ : Convex ℝ K₁) (hne₂ : K₂.Nonempty)
    (hcomp₂ : IsComplete K₂) (hconv₂ : Convex ℝ K₂) (x : E) :
    GameTheory.hilbertProjection K₁ hne₁ hcomp₁ hconv₁ x =
      GameTheory.hilbertProjection K₂ hne₂ hcomp₂ hconv₂ x := by
  subst h; rfl

/-- Every affine subspace in a finite-dimensional real inner product space is a convex
polyhedron. -/
theorem isConvexPolyhedron_affineSubspace (L : AffineSubspace ℝ E) :
    TauCeti.IsConvexPolyhedron (L : Set E) := by
  rcases (L : Set E).eq_empty_or_nonempty with hL | ⟨x₀, hx₀⟩
  · rw [hL]; exact TauCeti.isConvexPolyhedron_empty
  · let e := stdOrthonormalBasis ℝ (L.direction)ᗮ
    let d := Module.finrank ℝ (L.direction)ᗮ
    let A : E →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.toContinuousLinearMap
        { toFun x := WithLp.toLp 2 fun k ↦ ⟪(e k : E), x⟫_ℝ
          map_add' x y := by ext k; simp [inner_add_right]
          map_smul' r x := by ext k; simp [inner_smul_right] }
    have hL_eq : (L : Set E) = {x ∈ (Set.univ : Set E) | A x = A x₀} := by
      ext x
      simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Set.mem_univ, true_and]
      have hsub : x ∈ L ↔ x - x₀ ∈ L.direction := by
        rw [← vsub_eq_sub, ← AffineSubspace.vadd_mem_iff_mem_direction _ hx₀, vsub_vadd]
      rw [hsub, ← Submodule.orthogonal_orthogonal L.direction, Submodule.mem_orthogonal']
      refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
      · ext k
        simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp]
        have horth : ⟪(e k : E), x - x₀⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact h (e k : E) (e k).2
        rw [inner_sub_right, sub_eq_zero] at horth
        exact horth
      · let y : (L.direction)ᗮ := ⟨u, hu⟩
        have hy_exp : y = ∑ k : Fin d, ⟪e k, y⟫_ℝ • e k := (e.sum_repr' y).symm
        have hu_exp : u = ∑ k : Fin d, ⟪e k, y⟫_ℝ • (e k : E) := by
          simpa only [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hy_exp
        rw [hu_exp, inner_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hAk : (A x).ofLp k = (A x₀).ofLp k := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦
          z.ofLp k) h
        simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          WithLp.ofLp_toLp] at hAk
        have hsub0 : ⟪x - x₀, (e k : E)⟫_ℝ = 0 := by
          rw [real_inner_comm, inner_sub_right, hAk, sub_self]
        rw [inner_smul_right, hsub0, mul_zero]
    have huniv : TauCeti.IsConvexPolyhedron (Set.univ : Set E) := by
      convert TauCeti.isConvexPolyhedron_halfspaceInter (fun _ : Empty ↦ (0 : E))
        (fun _ : Empty ↦ (0 : ℝ)) using 1
      ext x; simp
    rw [hL_eq]
    exact TauCeti.isConvexPolyhedron_inter_affine huniv A (A x₀)

/-- Every nonempty finite intersection of convex polyhedra is globally linearly regular. -/
theorem exists_global_linear_regularity_of_polyhedra {ι : Type*} [Finite ι] (P : ι → Set E)
    (hP : ∀ i, TauCeti.IsConvexPolyhedron (P i)) (hne : (⋂ i, P i).Nonempty) :
    ∃ κ > 0, ∀ x : E, Metric.infDist x (⋂ i, P i) ≤ κ * ⨆ i, Metric.infDist x (P i) := by
  classical
  let _ := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have huniv : (⋂ i, P i) = Set.univ := by ext y; simp
    rw [huniv, Metric.infDist_zero_of_mem (Set.mem_univ x), Real.iSup_of_isEmpty, mul_zero]
  · have hex (i : ι) : ∃ (m : ℕ) (a : Fin m → E) (b : Fin m → ℝ),
        P i = {x : E | ∀ j, ⟪a j, x⟫_ℝ ≤ b j} :=
      TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp (hP i)
    choose m a b hP_eq using hex
    let a' : (Σ i : ι, Fin (m i)) → E := fun idx ↦ a idx.1 idx.2
    let b' : (Σ i : ι, Fin (m i)) → ℝ := fun idx ↦ b idx.1 idx.2
    have hinter_eq : (⋂ i, P i) = {x : E | ∀ idx, ⟪a' idx, x⟫_ℝ ≤ b' idx} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Sigma.forall, a', b']
      exact forall_congr' fun i ↦ by rw [hP_eq i]; rfl
    have hne' : ({x : E | ∀ idx, ⟪a' idx, x⟫_ℝ ≤ b' idx}).Nonempty := by rwa [← hinter_eq]
    obtain ⟨c, hc_pos, hc⟩ := TauCeti.exists_hoffman_bound a' b' hne'
    let normSum : ℝ := ∑ idx : Σ i : ι, Fin (m i), ‖a' idx‖ ^ 2
    let κ : ℝ := max (c * Real.sqrt normSum) 1
    have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨κ, hκ_pos, fun x ↦ ?_⟩
    have hD_closed : IsClosed (⋂ i, P i) := isClosed_iInter fun i ↦ (hP i).isClosed
    have hD_conv : Convex ℝ (⋂ i, P i) := convex_iInter fun i ↦ (hP i).convex
    have hproj_dist : Metric.infDist x (⋂ i, P i) ≤
        c * Real.sqrt (∑ idx, (max 0 (⟪a' idx, x⟫_ℝ - b' idx)) ^ 2) := by
      have hD_eq := MonotoneEquation.infDist_eq_norm_sub_hilbertProjection hne
        hD_closed.isComplete hD_conv x
      rw [hD_eq, hilbertProjection_congr hinter_eq hne hD_closed.isComplete hD_conv hne'
        (TauCeti.isConvexPolyhedron_halfspaceInter a' b').isClosed.isComplete
        (TauCeti.isConvexPolyhedron_halfspaceInter a' b').convex x]
      exact hc x
    have hviol_le (i : ι) (j : Fin (m i)) :
        max 0 (⟪a i j, x⟫_ℝ - b i j) ≤ ‖a i j‖ * Metric.infDist x (P i) := by
      obtain ⟨x₀, hx₀⟩ := hne
      have hPi_ne : (P i).Nonempty := ⟨x₀, Set.mem_iInter.mp hx₀ i⟩
      have hPi_closed := (hP i).isClosed
      have hPi_conv := (hP i).convex
      let pi := GameTheory.hilbertProjection (P i) hPi_ne hPi_closed.isComplete hPi_conv x
      have hpi_mem : pi ∈ P i :=
        GameTheory.hilbertProjection_mem (P i) hPi_ne hPi_closed.isComplete hPi_conv x
      have hpi_dist : Metric.infDist x (P i) = ‖x - pi‖ :=
        MonotoneEquation.infDist_eq_norm_sub_hilbertProjection hPi_ne hPi_closed.isComplete
          hPi_conv x
      have hpi_le : ⟪a i j, pi⟫_ℝ ≤ b i j := by rw [hP_eq i] at hpi_mem; exact hpi_mem j
      have hsub : ⟪a i j, x⟫_ℝ - b i j ≤ ‖a i j‖ * Metric.infDist x (P i) := by
        rw [hpi_dist]
        calc ⟪a i j, x⟫_ℝ - b i j
            ≤ ⟪a i j, x⟫_ℝ - ⟪a i j, pi⟫_ℝ := sub_le_sub_left hpi_le _
          _ = ⟪a i j, x - pi⟫_ℝ := (inner_sub_right _ _ _).symm
          _ ≤ ‖a i j‖ * ‖x - pi‖ := real_inner_le_norm _ _
      exact max_le (mul_nonneg (norm_nonneg _) Metric.infDist_nonneg) hsub
    let M : ℝ := ⨆ i, Metric.infDist x (P i)
    have hM_nn : 0 ≤ M := by
      obtain ⟨i₀⟩ := hι
      exact le_trans Metric.infDist_nonneg (infDist_le_iSup P x i₀)
    have hsum_le : ∑ idx : Σ i : ι, Fin (m i), (max 0 (⟪a' idx, x⟫_ℝ - b' idx)) ^ 2 ≤
        normSum * M ^ 2 := by
      dsimp only [normSum]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      have h1 : max 0 (⟪a' idx, x⟫_ℝ - b' idx) ≤ ‖a' idx‖ * M :=
        (hviol_le idx.1 idx.2).trans (mul_le_mul_of_nonneg_left
          (infDist_le_iSup P x idx.1) (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (le_max_left _ _) h1 2
      rwa [mul_pow] at hsq
    have hsqrt_le : Real.sqrt (∑ idx, (max 0 (⟪a' idx, x⟫_ℝ - b' idx)) ^ 2) ≤
        Real.sqrt normSum * M := by
      calc Real.sqrt (∑ idx, (max 0 (⟪a' idx, x⟫_ℝ - b' idx)) ^ 2)
          ≤ Real.sqrt (normSum * M ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt normSum * Real.sqrt (M ^ 2) := Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦
            sq_nonneg _) _
        _ = Real.sqrt normSum * M := by rw [Real.sqrt_sq hM_nn]
    calc Metric.infDist x (⋂ i, P i)
        ≤ c * Real.sqrt (∑ idx, (max 0 (⟪a' idx, x⟫_ℝ - b' idx)) ^ 2) := hproj_dist
      _ ≤ c * (Real.sqrt normSum * M) := mul_le_mul_of_nonneg_left hsqrt_le hc_pos.le
      _ = (c * Real.sqrt normSum) * M := (mul_assoc _ _ _).symm
      _ ≤ κ * M := mul_le_mul_of_nonneg_right (le_max_left _ _) hM_nn

end PolyhedralHoffman

/-! ### Convex Pull-In Helper and Binary Bounded Linear Regularity -/

section BinaryBLR

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Core convex pull-in lemma: given a closed convex set `C`, an interior point
`x₀ ∈ intrinsicInterior ℝ C` with ball radius `ρ > 0` inside `affineSpan ℝ C ∩ C`, any point
`z ∈ affineSpan ℝ C`, and any bound `d ≥ Metric.infDist z C` (`0 ≤ d`), the convex combination
`p = (1 - t) • z + t • x₀` with `t = d / (ρ + d)` belongs to `C` and satisfies
`‖z - p‖ ≤ (‖z - x₀‖ / ρ) * d`. -/
private lemma convex_pull_in_mem {C : Set E} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    {x₀ z : E} {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) (hzd : Metric.infDist z C ≤ d)
    (hz_aff : z ∈ affineSpan ℝ C) (hx₀ : x₀ ∈ C)
    (hball : Metric.closedBall x₀ ρ ∩ (affineSpan ℝ C : Set E) ⊆ C) :
    let t : ℝ := d / (ρ + d)
    0 ≤ t ∧ t ≤ 1 ∧ ((1 - t) • z + t • x₀) ∈ C ∧
      ‖z - ((1 - t) • z + t • x₀)‖ ≤ (‖z - x₀‖ / ρ) * d := by
  have hden : 0 < ρ + d := by linarith
  let t : ℝ := d / (ρ + d)
  have ht0 : 0 ≤ t := div_nonneg hd hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
  have h1t : 1 - t = ρ / (ρ + d) := by dsimp [t]; field_simp; ring
  have hnorm_diff : ‖z - ((1 - t) • z + t • x₀)‖ = t * ‖z - x₀‖ := by
    have hdiff : z - ((1 - t) • z + t • x₀) = t • (z - x₀) := by module
    rw [hdiff, norm_smul, Real.norm_of_nonneg ht0]
  have hnorm_bound : ‖z - ((1 - t) • z + t • x₀)‖ ≤ (‖z - x₀‖ / ρ) * d := by
    rw [hnorm_diff]
    have hle : d / (ρ + d) ≤ d / ρ := by
      rcases eq_or_lt_of_le hd with rfl | hd_pos
      · simp
      · exact div_le_div_of_nonneg_left hd hρ (by linarith)
    calc t * ‖z - x₀‖ ≤ (d / ρ) * ‖z - x₀‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = (‖z - x₀‖ / ρ) * d := by ring
  refine ⟨ht0, ht1, ?_, hnorm_bound⟩
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp only [add_zero, zero_div, sub_zero, one_smul, zero_smul]
    have hinf0 : Metric.infDist z C = 0 := le_antisymm hzd Metric.infDist_nonneg
    have hC_ne : C.Nonempty := ⟨x₀, hx₀⟩
    let c := GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv z
    have hc_mem : c ∈ C :=
      GameTheory.hilbertProjection_mem C hC_ne hC_closed.isComplete hC_conv z
    have hzc : ‖z - c‖ = 0 := by
      rw [← MonotoneEquation.infDist_eq_norm_sub_hilbertProjection hC_ne hC_closed.isComplete
        hC_conv z, hinf0]
    rwa [sub_eq_zero.mp (norm_eq_zero.mp hzc)]
  · have ht_pos : 0 < t := div_pos hd_pos hden
    have hC_ne : C.Nonempty := ⟨x₀, hx₀⟩
    let c := GameTheory.hilbertProjection C hC_ne hC_closed.isComplete hC_conv z
    have hc_mem : c ∈ C :=
      GameTheory.hilbertProjection_mem C hC_ne hC_closed.isComplete hC_conv z
    have hzc : ‖z - c‖ = Metric.infDist z C :=
      (MonotoneEquation.infDist_eq_norm_sub_hilbertProjection hC_ne hC_closed.isComplete
        hC_conv z).symm
    let y : E := x₀ + (ρ / d) • (z - c)
    have hy_ball : y ∈ Metric.closedBall x₀ ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm, show y - x₀ = (ρ / d) • (z - c) by simp [y],
        norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hd_pos.le), hzc]
      calc (ρ / d) * Metric.infDist z C ≤ (ρ / d) * d :=
            mul_le_mul_of_nonneg_left hzd (div_nonneg hρ.le hd_pos.le)
        _ = ρ := div_mul_cancel₀ ρ hd_pos.ne'
    have hy_aff : y ∈ affineSpan ℝ C := by
      have hc_aff : c ∈ affineSpan ℝ C := subset_affineSpan ℝ C hc_mem
      have hx₀_aff : x₀ ∈ affineSpan ℝ C := subset_affineSpan ℝ C hx₀
      have hdir : z - c ∈ (affineSpan ℝ C).direction :=
        AffineSubspace.vsub_mem_direction hz_aff hc_aff
      have hsmul : (ρ / d) • (z - c) ∈ (affineSpan ℝ C).direction :=
        (affineSpan ℝ C).direction.smul_mem (ρ / d) hdir
      simpa only [y, vadd_eq_add, add_comm x₀] using
        AffineSubspace.vadd_mem_of_mem_direction hsmul hx₀_aff
    have hy_mem : y ∈ C := hball ⟨hy_ball, hy_aff⟩
    have hcomb : (1 - t) • z + t • x₀ = (1 - t) • c + t • y := by
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have htd : t * (ρ / d) = 1 - t := by
        rw [h1t]; dsimp [t]
        have hden_ne : ρ + d ≠ 0 := hden.ne'
        have hd_ne : d ≠ 0 := hd_pos.ne'
        field_simp
      calc (1 - t) • z + t • x₀
          = (1 - t) • c + ((1 - t) • (z - c) + t • x₀) := by module
        _ = (1 - t) • c + ((t * (ρ / d)) • (z - c) + t • x₀) := by rw [htd]
        _ = (1 - t) • c + t • (x₀ + (ρ / d) • (z - c)) := by module
        _ = (1 - t) • c + t • y := rfl
    rw [hcomb]
    exact hC_conv hc_mem hy_mem (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

omit [FiniteDimensional ℝ E] in
/-- Extract a closed ball inside `C ∩ affineSpan ℝ C` around an intrinsic interior point. -/
private lemma exists_closedBall_inter_affineSpan_subset {C : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ intrinsicInterior ℝ C) :
    ∃ ρ > 0, Metric.closedBall x₀ ρ ∩ (affineSpan ℝ C : Set E) ⊆ C := by
  have hev := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx₀).2
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r / 2, half_pos hr, fun y ⟨hy_ball, hy_aff⟩ ↦ ?_⟩
  exact hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hy_ball) (half_lt_self hr)) hy_aff

/-- Binary BLR for two closed convex sets whose intrinsic interiors intersect. -/
theorem blr_relint_inter_relint {A B : Set E} (hA_closed : IsClosed A) (hA_conv : Convex ℝ A)
    (hB_closed : IsClosed B) (hB_conv : Convex ℝ B)
    (hint : (intrinsicInterior ℝ A ∩ intrinsicInterior ℝ B).Nonempty) :
    IsBoundedlyLinearRegularPair A B := by
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hint
  have hx₀_A_mem : x₀ ∈ A := intrinsicInterior_subset hx₀A
  have hx₀_B_mem : x₀ ∈ B := intrinsicInterior_subset hx₀B
  refine ⟨⟨x₀, hx₀_A_mem, hx₀_B_mem⟩, fun V hV ↦ ?_⟩
  obtain ⟨ρA, hρA, hballA⟩ := exists_closedBall_inter_affineSpan_subset hx₀A
  obtain ⟨ρB, hρB, hballB⟩ := exists_closedBall_inter_affineSpan_subset hx₀B
  let ρ : ℝ := min ρA ρB
  have hρ : 0 < ρ := lt_min hρA hρB
  have hballA' : Metric.closedBall x₀ ρ ∩ (affineSpan ℝ A : Set E) ⊆ A :=
    fun y ⟨hy1, hy2⟩ ↦ hballA ⟨Metric.closedBall_subset_closedBall (min_le_left _ _) hy1, hy2⟩
  have hballB' : Metric.closedBall x₀ ρ ∩ (affineSpan ℝ B : Set E) ⊆ B :=
    fun y ⟨hy1, hy2⟩ ↦ hballB ⟨Metric.closedBall_subset_closedBall (min_le_right _ _) hy1, hy2⟩
  let L₁ : Set E := (affineSpan ℝ A : Set E)
  let L₂ : Set E := (affineSpan ℝ B : Set E)
  let L : Set E := L₁ ∩ L₂
  have hL_pair := exists_global_linear_regularity_of_polyhedra
    (fun b : Bool ↦ if b then L₁ else L₂)
    (fun b ↦ by cases b <;> exact isConvexPolyhedron_affineSubspace _)
    (by
      refine ⟨x₀, Set.mem_iInter.mpr fun b ↦ ?_⟩
      cases b
      · exact subset_affineSpan ℝ B hx₀_B_mem
      · exact subset_affineSpan ℝ A hx₀_A_mem)
  obtain ⟨cL, hcL_pos, hcL⟩ := hL_pair
  have hL_eq : (⋂ b : Bool, if b then L₁ else L₂) = L := by
    ext z; simp [Bool.forall_bool, and_comm, L]
  have hsupL (x : E) : (⨆ b : Bool, Metric.infDist x (if b then L₁ else L₂)) =
      max (Metric.infDist x L₁) (Metric.infDist x L₂) := by
    refine le_antisymm (ciSup_le fun b ↦ by cases b <;> simp) ?_
    exact max_le (infDist_le_iSup (fun b : Bool ↦ if b then L₁ else L₂) x true)
      (infDist_le_iSup (fun b : Bool ↦ if b then L₁ else L₂) x false)
  have hx₀_L : x₀ ∈ L := ⟨subset_affineSpan ℝ A hx₀_A_mem, subset_affineSpan ℝ B hx₀_B_mem⟩
  have hL_ne : L.Nonempty := ⟨x₀, hx₀_L⟩
  have hL_closed : IsClosed L :=
    (isConvexPolyhedron_affineSubspace (affineSpan ℝ A)).isClosed.inter
      (isConvexPolyhedron_affineSubspace (affineSpan ℝ B)).isClosed
  have hL_conv : Convex ℝ L :=
    (affineSpan ℝ A).convex.inter (affineSpan ℝ B).convex
  obtain ⟨R, hR⟩ := hV.subset_closedBall x₀
  let R' : ℝ := max R 0
  let κ : ℝ := cL + (R' / ρ) * (cL + 1)
  have hκ_pos : 0 < κ := by positivity
  refine ⟨κ, hκ_pos, fun x hxV ↦ ?_⟩
  let d : ℝ := max (Metric.infDist x A) (Metric.infDist x B)
  have hd_nn : 0 ≤ d := le_max_of_le_left Metric.infDist_nonneg
  let z := GameTheory.hilbertProjection L hL_ne hL_closed.isComplete hL_conv x
  have hz_L : z ∈ L := GameTheory.hilbertProjection_mem L hL_ne hL_closed.isComplete hL_conv x
  have hxz_eq : ‖x - z‖ = Metric.infDist x L :=
    (MonotoneEquation.infDist_eq_norm_sub_hilbertProjection
      hL_ne hL_closed.isComplete hL_conv x).symm
  have hL_le : Metric.infDist x L ≤ cL * d := by
    have h := hcL x
    rw [hL_eq, hsupL] at h
    have hA_sub : Metric.infDist x L₁ ≤ Metric.infDist x A :=
      Metric.infDist_le_infDist_of_subset (subset_affineSpan ℝ A) ⟨x₀, hx₀_A_mem⟩
    have hB_sub : Metric.infDist x L₂ ≤ Metric.infDist x B :=
      Metric.infDist_le_infDist_of_subset (subset_affineSpan ℝ B) ⟨x₀, hx₀_B_mem⟩
    exact h.trans (mul_le_mul_of_nonneg_left (max_le (hA_sub.trans (le_max_left _ _))
      (hB_sub.trans (le_max_right _ _))) hcL_pos.le)
  have hxz_le : ‖x - z‖ ≤ cL * d := by rwa [hxz_eq]
  have hzx₀_le : ‖z - x₀‖ ≤ R' := by
    have h1 := MonotoneEquation.norm_hilbertProjection_sub_le hL_ne hL_closed.isComplete hL_conv x
      hx₀_L
    have h2 : ‖x - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hxV
    exact h1.trans (h2.trans (le_max_left _ _))
  have hinfA_z : Metric.infDist z A ≤ (cL + 1) * d := by
    have htri : Metric.infDist z A ≤ Metric.infDist x A + dist z x :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_eq_norm, norm_sub_rev] at htri
    linarith [le_max_left (Metric.infDist x A) (Metric.infDist x B)]
  have hinfB_z : Metric.infDist z B ≤ (cL + 1) * d := by
    have htri : Metric.infDist z B ≤ Metric.infDist x B + dist z x :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_eq_norm, norm_sub_rev] at htri
    linarith [le_max_right (Metric.infDist x A) (Metric.infDist x B)]
  let d' : ℝ := (cL + 1) * d
  have hd'_nn : 0 ≤ d' := mul_nonneg (by linarith) hd_nn
  obtain ⟨_, _, hpA, hzpA⟩ := convex_pull_in_mem hA_closed hA_conv hρ hd'_nn hinfA_z hz_L.1
    hx₀_A_mem hballA'
  obtain ⟨_, _, hpB, _⟩ := convex_pull_in_mem hB_closed hB_conv hρ hd'_nn hinfB_z hz_L.2
    hx₀_B_mem hballB'
  let t : ℝ := d' / (ρ + d')
  let p : E := (1 - t) • z + t • x₀
  have hp_mem : p ∈ A ∩ B := ⟨hpA, hpB⟩
  have hzp_le : ‖z - p‖ ≤ (R' / ρ) * d' := by
    refine hzpA.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hzx₀_le hρ.le) hd'_nn)
  calc Metric.infDist x (A ∩ B)
      ≤ dist x p := Metric.infDist_le_dist_of_mem hp_mem
    _ = ‖x - p‖ := dist_eq_norm x p
    _ ≤ ‖x - z‖ + ‖z - p‖ := norm_sub_le_norm_sub_add_norm_sub x z p
    _ ≤ cL * d + (R' / ρ) * ((cL + 1) * d) := add_le_add hxz_le hzp_le
    _ = κ * d := by dsimp [κ]; ring

/-- Binary BLR for one convex polyhedron `P` and one closed convex set `C` with
`(P ∩ intrinsicInterior ℝ C).Nonempty`. -/
theorem blr_polyhedron_inter_relint {P C : Set E} (hP : TauCeti.IsConvexPolyhedron P)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hint : (P ∩ intrinsicInterior ℝ C).Nonempty) :
    IsBoundedlyLinearRegularPair P C := by
  obtain ⟨x₀, hx₀P, hx₀C⟩ := hint
  have hx₀C_mem : x₀ ∈ C := intrinsicInterior_subset hx₀C
  refine ⟨⟨x₀, hx₀P, hx₀C_mem⟩, fun V hV ↦ ?_⟩
  obtain ⟨ρ, hρ, hball⟩ := exists_closedBall_inter_affineSpan_subset hx₀C
  let L₂ : Set E := (affineSpan ℝ C : Set E)
  let L : Set E := P ∩ L₂
  have hL_pair := exists_global_linear_regularity_of_polyhedra
    (fun b : Bool ↦ if b then P else L₂)
    (fun b ↦ by
      cases b
      · exact isConvexPolyhedron_affineSubspace _
      · exact hP)
    (by
      refine ⟨x₀, Set.mem_iInter.mpr fun b ↦ ?_⟩
      cases b
      · exact subset_affineSpan ℝ C hx₀C_mem
      · exact hx₀P)
  obtain ⟨cL, hcL_pos, hcL⟩ := hL_pair
  have hL_eq : (⋂ b : Bool, if b then P else L₂) = L := by
    ext z; simp [Bool.forall_bool, and_comm, L]
  have hsupL (x : E) : (⨆ b : Bool, Metric.infDist x (if b then P else L₂)) =
      max (Metric.infDist x P) (Metric.infDist x L₂) := by
    refine le_antisymm (ciSup_le fun b ↦ by cases b <;> simp) ?_
    exact max_le (infDist_le_iSup (fun b : Bool ↦ if b then P else L₂) x true)
      (infDist_le_iSup (fun b : Bool ↦ if b then P else L₂) x false)
  have hx₀_L : x₀ ∈ L := ⟨hx₀P, subset_affineSpan ℝ C hx₀C_mem⟩
  have hL_ne : L.Nonempty := ⟨x₀, hx₀_L⟩
  have hL_closed : IsClosed L :=
    hP.isClosed.inter (isConvexPolyhedron_affineSubspace (affineSpan ℝ C)).isClosed
  have hL_conv : Convex ℝ L := hP.convex.inter (affineSpan ℝ C).convex
  obtain ⟨R, hR⟩ := hV.subset_closedBall x₀
  let R' : ℝ := max R 0
  let κ : ℝ := cL + (R' / ρ) * (cL + 1)
  have hκ_pos : 0 < κ := by positivity
  refine ⟨κ, hκ_pos, fun x hxV ↦ ?_⟩
  let d : ℝ := max (Metric.infDist x P) (Metric.infDist x C)
  have hd_nn : 0 ≤ d := le_max_of_le_left Metric.infDist_nonneg
  let z := GameTheory.hilbertProjection L hL_ne hL_closed.isComplete hL_conv x
  have hz_L : z ∈ L := GameTheory.hilbertProjection_mem L hL_ne hL_closed.isComplete hL_conv x
  have hxz_eq : ‖x - z‖ = Metric.infDist x L :=
    (MonotoneEquation.infDist_eq_norm_sub_hilbertProjection
      hL_ne hL_closed.isComplete hL_conv x).symm
  have hL_le : Metric.infDist x L ≤ cL * d := by
    have h := hcL x
    rw [hL_eq, hsupL] at h
    have hC_sub : Metric.infDist x L₂ ≤ Metric.infDist x C :=
      Metric.infDist_le_infDist_of_subset (subset_affineSpan ℝ C) ⟨x₀, hx₀C_mem⟩
    exact h.trans (mul_le_mul_of_nonneg_left (max_le (le_max_left _ _)
      (hC_sub.trans (le_max_right _ _))) hcL_pos.le)
  have hxz_le : ‖x - z‖ ≤ cL * d := by rwa [hxz_eq]
  have hzx₀_le : ‖z - x₀‖ ≤ R' := by
    have h1 := MonotoneEquation.norm_hilbertProjection_sub_le hL_ne hL_closed.isComplete hL_conv x
      hx₀_L
    have h2 : ‖x - x₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hxV
    exact h1.trans (h2.trans (le_max_left _ _))
  have hinfC_z : Metric.infDist z C ≤ (cL + 1) * d := by
    have htri : Metric.infDist z C ≤ Metric.infDist x C + dist z x :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_eq_norm, norm_sub_rev] at htri
    linarith [le_max_right (Metric.infDist x P) (Metric.infDist x C)]
  let d' : ℝ := (cL + 1) * d
  have hd'_nn : 0 ≤ d' := mul_nonneg (by linarith) hd_nn
  obtain ⟨ht0, ht1, hpC, hzpC⟩ := convex_pull_in_mem hC_closed hC_conv hρ hd'_nn hinfC_z hz_L.2
    hx₀C_mem hball
  let t : ℝ := d' / (ρ + d')
  let p : E := (1 - t) • z + t • x₀
  have hpP : p ∈ P := hP.convex hz_L.1 hx₀P (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  have hzp_le : ‖z - p‖ ≤ (R' / ρ) * d' :=
    hzpC.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hzx₀_le hρ.le) hd'_nn)
  calc Metric.infDist x (P ∩ C)
      ≤ dist x p := Metric.infDist_le_dist_of_mem ⟨hpP, hpC⟩
    _ = ‖x - p‖ := dist_eq_norm x p
    _ ≤ ‖x - z‖ + ‖z - p‖ := norm_sub_le_norm_sub_add_norm_sub x z p
    _ ≤ cL * d + (R' / ρ) * ((cL + 1) * d) := add_le_add hxz_le hzp_le
    _ = κ * d := by dsimp [κ]; ring

end BinaryBLR

/-! ### Bauschke–Borwein–Li Corollary 3 (`prop:blr-sufficient`) -/

section BauschkeBorweinLi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma isConvexPolyhedron_biInter {ι : Type*} (S : Finset ι) (D : ι → Set E)
    (hD : ∀ i ∈ S, TauCeti.IsConvexPolyhedron (D i)) :
    TauCeti.IsConvexPolyhedron (⋂ i ∈ S, D i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ]
      convert TauCeti.isConvexPolyhedron_halfspaceInter (fun _ : Empty ↦ (0 : E))
        (fun _ : Empty ↦ (0 : ℝ)) using 1
      ext x; simp
  | insert i S hi ih =>
      rw [Finset.set_biInter_insert]
      exact (hD i (Finset.mem_insert_self i S)).inter
        (ih fun j hj ↦ hD j (Finset.mem_insert_of_mem hj))

omit [FiniteDimensional ℝ E] in
private lemma mem_intrinsicInterior_biInter {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (D : ι → Set E) (hconv : ∀ i ∈ S, Convex ℝ (D i))
    {x₀ : E} (hx₀ : ∀ i ∈ S, x₀ ∈ intrinsicInterior ℝ (D i)) :
    x₀ ∈ intrinsicInterior ℝ (⋂ i ∈ S, D i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | insert i S hi ih =>
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · simpa using hx₀ i (Finset.mem_insert_self i ∅)
      · rw [Finset.set_biInter_insert]
        have hS_conv : Convex ℝ (⋂ j ∈ S, D j) :=
          convex_iInter₂ fun j hj ↦ hconv j (Finset.mem_insert_of_mem hj)
        have hx₀_S : x₀ ∈ intrinsicInterior ℝ (⋂ j ∈ S, D j) :=
          ih hSne (fun j hj ↦ hconv j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ hx₀ j (Finset.mem_insert_of_mem hj))
        have hx₀_i : x₀ ∈ intrinsicInterior ℝ (D i) := hx₀ i (Finset.mem_insert_self i S)
        rw [TauCeti.intrinsicInterior_inter (hconv i (Finset.mem_insert_self i S)) hS_conv
          ⟨x₀, hx₀_i, hx₀_S⟩]
        exact ⟨hx₀_i, hx₀_S⟩

private lemma blr_nonpolyhedral_finset {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (D : ι → Set E) (hclosed : ∀ i ∈ S, IsClosed (D i)) (hconv : ∀ i ∈ S, Convex ℝ (D i))
    {x₀ : E} (hx₀ : ∀ i ∈ S, x₀ ∈ intrinsicInterior ℝ (D i))
    {V : Set E} (hV : Bornology.IsBounded V) :
    ∃ κ > 0, ∀ x ∈ V,
      Metric.infDist x (⋂ i ∈ S, D i) ≤ κ * (Finset.sup' S hS fun i ↦ Metric.infDist x (D i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | insert i S hi ih =>
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · refine ⟨1, zero_lt_one, fun x _ ↦ ?_⟩
        simp
      · obtain ⟨κ₂, hκ₂, hih⟩ := ih hSne (fun j hj ↦ hclosed j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hconv j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hx₀ j (Finset.mem_insert_of_mem hj))
        have hS_closed : IsClosed (⋂ j ∈ S, D j) :=
          isClosed_biInter fun j hj ↦ hclosed j (Finset.mem_insert_of_mem hj)
        have hS_conv : Convex ℝ (⋂ j ∈ S, D j) :=
          convex_iInter₂ fun j hj ↦ hconv j (Finset.mem_insert_of_mem hj)
        have hx₀_S : x₀ ∈ intrinsicInterior ℝ (⋂ j ∈ S, D j) :=
          mem_intrinsicInterior_biInter S hSne D
            (fun j hj ↦ hconv j (Finset.mem_insert_of_mem hj))
            (fun j hj ↦ hx₀ j (Finset.mem_insert_of_mem hj))
        have hpair := blr_relint_inter_relint (hclosed i (Finset.mem_insert_self i S))
          (hconv i (Finset.mem_insert_self i S)) hS_closed hS_conv
          ⟨x₀, hx₀ i (Finset.mem_insert_self i S), hx₀_S⟩
        obtain ⟨κ₁, hκ₁, h1⟩ := hpair.2 hV
        refine ⟨κ₁ * max 1 κ₂, mul_pos hκ₁ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
          fun x hxV ↦ ?_⟩
        rw [Finset.set_biInter_insert]
        have hbound1 := h1 x hxV
        have hbound2 := hih x hxV
        have hsup_eq : (insert i S).sup' (Finset.insert_nonempty i S)
            (fun j ↦ Metric.infDist x (D j)) =
            max (Metric.infDist x (D i)) (S.sup' hSne fun j ↦ Metric.infDist x (D j)) :=
          Finset.sup'_insert hSne (fun j ↦ Metric.infDist x (D j))
        rw [hsup_eq]
        have hS_nn : 0 ≤ S.sup' hSne fun j ↦ Metric.infDist x (D j) := by
          obtain ⟨j₀, hj₀⟩ := hSne
          exact le_trans Metric.infDist_nonneg
            (Finset.le_sup' (fun j ↦ Metric.infDist x (D j)) hj₀)
        have hmax_le : max (Metric.infDist x (D i)) (Metric.infDist x (⋂ j ∈ S, D j)) ≤
            max 1 κ₂ * max (Metric.infDist x (D i))
              (S.sup' hSne fun j ↦ Metric.infDist x (D j)) := by
          refine max_le ?_ ?_
          · calc Metric.infDist x (D i)
                = 1 * Metric.infDist x (D i) := (one_mul _).symm
              _ ≤ max 1 κ₂ * max (Metric.infDist x (D i))
                    (S.sup' hSne fun j ↦ Metric.infDist x (D j)) :=
                  mul_le_mul (le_max_left _ _) (le_max_left _ _) Metric.infDist_nonneg
                    (le_trans zero_le_one (le_max_left _ _))
          · calc Metric.infDist x (⋂ j ∈ S, D j)
                ≤ κ₂ * S.sup' hSne (fun j ↦ Metric.infDist x (D j)) := hbound2
              _ ≤ max 1 κ₂ * max (Metric.infDist x (D i))
                    (S.sup' hSne fun j ↦ Metric.infDist x (D j)) :=
                  mul_le_mul (le_max_right _ _) (le_max_right _ _) hS_nn
                    (le_trans zero_le_one (le_max_left _ _))
        calc Metric.infDist x (D i ∩ ⋂ j ∈ S, D j)
            ≤ κ₁ * max (Metric.infDist x (D i)) (Metric.infDist x (⋂ j ∈ S, D j)) := hbound1
          _ ≤ κ₁ * (max 1 κ₂ * max (Metric.infDist x (D i))
                (S.sup' hSne fun j ↦ Metric.infDist x (D j))) :=
              mul_le_mul_of_nonneg_left hmax_le hκ₁.le
          _ = (κ₁ * max 1 κ₂) * max (Metric.infDist x (D i))
                (S.sup' hSne fun j ↦ Metric.infDist x (D j)) := (mul_assoc _ _ _).symm

/-- **Bauschke–Borwein–Li (1999), Corollary 3** (`prop:blr-sufficient`, finset partition form):
a finite collection `D : ι → Set E` of closed convex sets partitioned into polyhedral indices
`P_idx` and non-polyhedral indices `C_idx` is boundedly linear regular whenever
`(⋂ i ∈ P_idx, D i) ∩ (⋂ i ∈ C_idx, intrinsicInterior ℝ (D i))` is nonempty. -/
theorem isBoundedlyLinearRegular_of_polyhedral_inter_relint_finset {ι : Type*} [Finite ι]
    (D : ι → Set E) (hclosed : ∀ i, IsClosed (D i)) (hconv : ∀ i, Convex ℝ (D i))
    {P_idx C_idx : Finset ι} (hcover : ∀ i, i ∈ P_idx ∨ i ∈ C_idx)
    (hpoly : ∀ i ∈ P_idx, TauCeti.IsConvexPolyhedron (D i))
    (hreg : ((⋂ i ∈ P_idx, D i) ∩ (⋂ i ∈ C_idx, intrinsicInterior ℝ (D i))).Nonempty) :
    IsBoundedlyLinearRegular D := by
  classical
  obtain ⟨x₀, hx₀P, hx₀C⟩ := hreg
  have hx₀_all : x₀ ∈ ⋂ i, D i := by
    rw [Set.mem_iInter]; intro i
    rcases hcover i with hiP | hiC
    · exact Set.mem_iInter₂.mp hx₀P i hiP
    · exact intrinsicInterior_subset (Set.mem_iInter₂.mp hx₀C i hiC)
  have hinter_eq : (⋂ i, D i) = (⋂ i ∈ P_idx, D i) ∩ (⋂ i ∈ C_idx, D i) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_inter_iff]
    refine ⟨fun hx ↦ ⟨fun i _ ↦ hx i, fun i _ ↦ hx i⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
    rcases hcover i with hiP | hiC
    · exact h1 i hiP
    · exact h2 i hiC
  refine ⟨⟨x₀, hx₀_all⟩, fun V hV ↦ ?_⟩
  rcases C_idx.eq_empty_or_nonempty with rfl | hC_ne
  · have hP_cov : ∀ i, i ∈ P_idx := fun i ↦
      (hcover i).resolve_right (Finset.notMem_empty i)
    obtain ⟨κ, hκ, hbound⟩ := exists_global_linear_regularity_of_polyhedra D
      (fun i ↦ hpoly i (hP_cov i)) ⟨x₀, hx₀_all⟩
    exact ⟨κ, hκ, fun x _ ↦ hbound x⟩
  · obtain ⟨κC, hκC, hC_bound⟩ := blr_nonpolyhedral_finset C_idx hC_ne D (fun i _ ↦ hclosed i)
      (fun i _ ↦ hconv i) (fun i hi ↦ Set.mem_iInter₂.mp hx₀C i hi) hV
    let P_all : Set E := ⋂ i ∈ P_idx, D i
    let C_all : Set E := ⋂ i ∈ C_idx, D i
    have hP_poly : TauCeti.IsConvexPolyhedron P_all := isConvexPolyhedron_biInter P_idx D hpoly
    have hC_closed : IsClosed C_all := isClosed_biInter fun i _ ↦ hclosed i
    have hC_conv : Convex ℝ C_all := convex_iInter₂ fun i _ ↦ hconv i
    have hx₀_C_all : x₀ ∈ intrinsicInterior ℝ C_all :=
      mem_intrinsicInterior_biInter C_idx hC_ne D (fun i _ ↦ hconv i)
        (fun i hi ↦ Set.mem_iInter₂.mp hx₀C i hi)
    have hpair := blr_polyhedron_inter_relint hP_poly hC_closed hC_conv ⟨x₀, hx₀P, hx₀_C_all⟩
    obtain ⟨κ_pair, hκ_pair, hpair_bound⟩ := hpair.2 hV
    let κP_val : ∃ κP > 0, ∀ x : E, Metric.infDist x P_all ≤ κP * ⨆ i, Metric.infDist x (D i) := by
      rcases P_idx.eq_empty_or_nonempty with rfl | hP_ne
      · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
        have huniv : P_all = Set.univ := by simp [P_all]
        rw [huniv, Metric.infDist_zero_of_mem (Set.mem_univ x)]
        refine mul_nonneg zero_le_one ?_
        obtain ⟨j₀, _⟩ := hC_ne
        exact le_trans Metric.infDist_nonneg (infDist_le_iSup D x j₀)
      · have : Nonempty P_idx := ⟨⟨hP_ne.choose, hP_ne.choose_spec⟩⟩
        obtain ⟨κP, hκP, hP_glob⟩ := exists_global_linear_regularity_of_polyhedra
          (fun p : P_idx ↦ D p.1) (fun p ↦ hpoly p.1 p.2)
          ⟨x₀, Set.mem_iInter.mpr fun p ↦ Set.mem_iInter₂.mp hx₀P p.1 p.2⟩
        have hP_eq : (⋂ p : P_idx, D p.1) = P_all := by
          ext x; simp [P_all]
        refine ⟨κP, hκP, fun x ↦ ?_⟩
        have hb := hP_glob x
        rw [hP_eq] at hb
        have hsup_le : (⨆ p : P_idx, Metric.infDist x (D p.1)) ≤ ⨆ i, Metric.infDist x (D i) :=
          ciSup_le fun p ↦ infDist_le_iSup D x p.1
        exact hb.trans (mul_le_mul_of_nonneg_left hsup_le hκP.le)
    obtain ⟨κP, hκP, hP_bound⟩ := κP_val
    refine ⟨κ_pair * max κP κC, mul_pos hκ_pair (lt_max_of_lt_left hκP), fun x hxV ↦ ?_⟩
    rw [hinter_eq]
    have hsupC_le : (C_idx.sup' hC_ne fun i ↦ Metric.infDist x (D i)) ≤
        ⨆ i, Metric.infDist x (D i) := by
      rw [Finset.sup'_le_iff]
      intro i _
      exact infDist_le_iSup D x i
    have hC_step : Metric.infDist x C_all ≤ κC * ⨆ i, Metric.infDist x (D i) :=
      (hC_bound x hxV).trans (mul_le_mul_of_nonneg_left hsupC_le hκC.le)
    have hP_step := hP_bound x
    have hsup_nn : 0 ≤ ⨆ i, Metric.infDist x (D i) := by
      obtain ⟨j₀, _⟩ := hC_ne
      exact le_trans Metric.infDist_nonneg (infDist_le_iSup D x j₀)
    have hmax_step : max (Metric.infDist x P_all) (Metric.infDist x C_all) ≤
        max κP κC * ⨆ i, Metric.infDist x (D i) :=
      max_le (hP_step.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hsup_nn))
        (hC_step.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hsup_nn))
    calc Metric.infDist x (P_all ∩ C_all)
        ≤ κ_pair * max (Metric.infDist x P_all) (Metric.infDist x C_all) := hpair_bound x hxV
      _ ≤ κ_pair * (max κP κC * ⨆ i, Metric.infDist x (D i)) :=
          mul_le_mul_of_nonneg_left hmax_step hκ_pair.le
      _ = (κ_pair * max κP κC) * ⨆ i, Metric.infDist x (D i) := (mul_assoc _ _ _).symm

/-- **Bauschke–Borwein–Li (1999), Corollary 3** (`prop:blr-sufficient`):
a collection `{D_1, ..., D_m}` of closed convex sets in which `D_1, ..., D_r` are convex polyhedra
is boundedly linear regular if `(⋂_{i < r} D_i) ∩ (⋂_{i ≥ r} relint(D_i)) ≠ ∅`. -/
theorem isBoundedlyLinearRegular_of_polyhedral_inter_relint {m : ℕ} (r : ℕ)
    (D : Fin m → Set E) (hclosed : ∀ i, IsClosed (D i)) (hconv : ∀ i, Convex ℝ (D i))
    (hpoly : ∀ i : Fin m, i.1 < r → TauCeti.IsConvexPolyhedron (D i))
    (hreg : ((⋂ (i : Fin m) (_ : i.1 < r), D i) ∩
      (⋂ (i : Fin m) (_ : r ≤ i.1), intrinsicInterior ℝ (D i))).Nonempty) :
    IsBoundedlyLinearRegular D := by
  classical
  let P_idx : Finset (Fin m) := Finset.univ.filter fun i ↦ i.1 < r
  let C_idx : Finset (Fin m) := Finset.univ.filter fun i ↦ r ≤ i.1
  have hcover : ∀ i, i ∈ P_idx ∨ i ∈ C_idx := by
    intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P_idx, C_idx]
    exact lt_or_ge i.1 r
  have hpoly' : ∀ i ∈ P_idx, TauCeti.IsConvexPolyhedron (D i) := fun i hi ↦
    hpoly i (Finset.mem_filter.mp hi).2
  have hreg' : ((⋂ i ∈ P_idx, D i) ∩ (⋂ i ∈ C_idx, intrinsicInterior ℝ (D i))).Nonempty := by
    simpa [P_idx, C_idx] using hreg
  exact isBoundedlyLinearRegular_of_polyhedral_inter_relint_finset D hclosed hconv hcover hpoly'
    hreg'

end BauschkeBorweinLi

end Papers.arxiv_2410_22683

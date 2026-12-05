module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rossen Nenov, Daniel Haider, Peter Balazs,
   "(Almost) Smooth Sailing: Towards Numerical Stability of Neural Networks Through
   Differentiable Regularization of the Condition Number", arXiv:2410.00169 (v1),
   https://arxiv.org/abs/2410.00169. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00169.ConditionNumber
public import PaperLib.Analysis.Convex.BoundaryC1
public import PaperLib.Analysis.Matrix.UnitarilyInvariantCalculus
public import PaperLib.Analysis.Matrix.LowRankMeasure
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import TauCeti.Analysis.Convex.Caratheodory
public import TauCeti.MeasureTheory.Measure.Matrix
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import TauCeti.MeasureTheory.Constructions.Pi
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.Probability.Density
public import Mathlib.Probability.Independence.Basic

/-!
# Subdifferential, Gradient, and Almost-Everywhere Smoothness of `condRegularizer`

Formalization of Section 3 and Appendix C.2 of Nenov, Haider, and Balazs (`arXiv:2410.00169v1`),
under standard Lean axioms.
-/

open scoped Matrix Matrix.Norms.Frobenius Polynomial
open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology

public section
namespace Papers.arxiv_2410_00169

/-! ### 1. Matrix Limiting Subdifferential and SVD Outer Products -/

section SubdiffAndOuter
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Frobenius-represented Mordukhovich subdifferential of `F : Matrix m n ℝ → ℝ` at `S`. -/
def matrixLimitingSubdiff (F : Matrix m n ℝ → ℝ) (S : Matrix m n ℝ) : Set (Matrix m n ℝ) :=
  {G | (Matrix.frobeniusDualCLM G : Matrix m n ℝ →L[ℝ] ℝ) ∈
    VariationalAnalysis.limitingSubdiff (fun X ↦ (F X : EReal)) S}
@[simp] theorem mem_matrixLimitingSubdiff_iff {F : Matrix m n ℝ → ℝ} {S G : Matrix m n ℝ} :
    G ∈ matrixLimitingSubdiff F S ↔ (Matrix.frobeniusDualCLM G : Matrix m n ℝ →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun X ↦ (F X : EReal)) S := Iff.rfl

/-- Equivalence with `innerLimitingSubdiff` via `Matrix.toEuclideanFrobCLE m n`. -/
theorem mem_matrixLimitingSubdiff_iff_innerLimitingSubdiff {F : Matrix m n ℝ → ℝ}
    {S G : Matrix m n ℝ} :
    G ∈ matrixLimitingSubdiff F S ↔ Matrix.toEuclideanFrobCLE m n G ∈
      VariationalAnalysis.innerLimitingSubdiff
        (fun u ↦ (F ((Matrix.toEuclideanFrobCLE m n).symm u) : EReal))
        (Matrix.toEuclideanFrobCLE m n S) := by
  let e := Matrix.toEuclideanFrobCLE m n
  have hcomp : (innerSL ℝ (e G)).comp (e : Matrix m n ℝ →L[ℝ] EuclideanSpace ℝ (m × n)) =
      Matrix.frobeniusDualCLM G := by
    ext H; change ⟪e G, e H⟫_ℝ = ⟪G, H⟫_ℝ; exact Matrix.inner_toEuclideanFrobCLE G H
  have hpull := VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv
    (φ := fun u ↦ (F (e.symm u) : EReal)) e (x := S) (ξ := innerSL ℝ (e G))
  have hmem : (Matrix.frobeniusDualCLM G : Matrix m n ℝ →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (fun X ↦ (F X : EReal)) S ↔
      (innerSL ℝ (e G)).comp (e : Matrix m n ℝ →L[ℝ] EuclideanSpace ℝ (m × n)) ∈
        VariationalAnalysis.limitingSubdiff ((fun u ↦ (F (e.symm u) : EReal)) ∘ e) S := by
    rw [hcomp, show (fun u ↦ (F (e.symm u) : EReal)) ∘ e = fun X ↦ (F X : EReal) from
      funext fun X ↦ by simp [e]]
  exact (mem_matrixLimitingSubdiff_iff.trans (hmem.trans hpull)).trans
    VariationalAnalysis.mem_innerLimitingSubdiff_iff.symm

/-- Rank-1 outer product `uᵢ vᵢᵀ` of the `i`-th columns of `U` and `V`. -/
noncomputable def svdColOuter (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) : Matrix m n ℝ :=
  Matrix.vecMulVec (fun r ↦ U r ((Fintype.equivFin m).symm ⟨i.1, i.2.trans_le (min_le_left _ _)⟩))
    (fun c ↦ V c ((Fintype.equivFin n).symm ⟨i.1, i.2.trans_le (min_le_right _ _)⟩))
@[simp] theorem svdColOuter_apply (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) (r : m) (c : n) :
    svdColOuter U V i r c = U r ((Fintype.equivFin m).symm ⟨i.1, i.2.trans_le (min_le_left _ _)⟩) *
      V c ((Fintype.equivFin n).symm ⟨i.1, i.2.trans_le (min_le_right _ _)⟩) := by
  simp [svdColOuter, Matrix.vecMulVec_apply]
private noncomputable def svdDiagLM (U : Matrix m m ℝ) (V : Matrix n n ℝ) :
    EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n))) →ₗ[ℝ] Matrix m n ℝ :=
  { toFun := fun x ↦ U * Matrix.diagRect m n x * Vᵀ
    map_add' := fun x y ↦ by rw [Matrix.diagRect_add, Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c x ↦ by
      simp only [Matrix.diagRect_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

/-- Outer-product identity `U * diagRect m n (single i a) * Vᵀ = a • svdColOuter U V i`. -/
theorem mul_diagRect_single_mul_transpose (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) (a : ℝ) :
    U * Matrix.diagRect m n (EuclideanSpace.single i a) * Vᵀ = a • svdColOuter U V i := by
  classical
  let r₀ : m := (Fintype.equivFin m).symm ⟨i.1, i.2.trans_le (min_le_left _ _)⟩
  let c₀ : n := (Fintype.equivFin n).symm ⟨i.1, i.2.trans_le (min_le_right _ _)⟩
  ext r c; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    svdColOuter_apply, Matrix.diagRect_apply]
  rw [Finset.sum_eq_single c₀ _ fun hc ↦ absurd (Finset.mem_univ _) hc,
    Finset.sum_eq_single r₀ _ fun hr ↦ absurd (Finset.mem_univ _) hr]
  · have heq : (Fintype.equivFin m r₀ : ℕ) = (Fintype.equivFin n c₀ : ℕ) := by simp [r₀, c₀]
    simp only [heq, ↓reduceDIte]; simp [r₀, c₀]; ring
  · intro r' _ hr'
    have hne : (Fintype.equivFin m r' : ℕ) ≠ (Fintype.equivFin n c₀ : ℕ) := fun h ↦
      hr' <| (Fintype.equivFin m).injective <| Fin.ext <| by simpa [r₀, c₀] using h
    split_ifs with h <;> [exact absurd h hne; simp]
  · intro c' _ hc'; refine mul_eq_zero_of_left (Finset.sum_eq_zero fun r' _ ↦ ?_) _
    split_ifs with h <;> [simp [show (⟨(Fintype.equivFin m r' : ℕ), Nat.lt_min.2
        ⟨(Fintype.equivFin m r').2, h ▸ (Fintype.equivFin n c').2⟩⟩ :
        Fin (min (Fintype.card m) (Fintype.card n))) ≠ i from
      fun hi ↦ hc' <| (Fintype.equivFin n).injective <| Fin.ext <| by
        simpa [c₀, ← h] using congrArg Fin.val hi]; simp]

/-- Sum decomposition `U * diagRect m n μ * Vᵀ = ∑ i, μ i • svdColOuter U V i`. -/
theorem mul_diagRect_mul_transpose_eq_sum (U : Matrix m m ℝ) (V : Matrix n n ℝ)
    (μ : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))) :
    U * Matrix.diagRect m n μ * Vᵀ = ∑ i, μ i • svdColOuter U V i := by
  have hμ : μ = ∑ i, EuclideanSpace.single i (μ i) := by ext i; simp [Finset.sum_apply]
  change svdDiagLM U V μ = _; conv_lhs => rw [hμ, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_diagRect_single_mul_transpose U V i (μ i)
end SubdiffAndOuter

/-! ### 2. Spectral Decomposition and Subdifferential of `max_i (1/2) x_i^2` -/

section SpectralMaxHalfSq
/-- The symmetric convex function `x ↦ max_i (1/2) * x_i^2` on `EuclideanSpace ℝ (Fin q)`. -/
noncomputable def maxHalfSqFun (q : ℕ) (hq : 0 < q) (x : EuclideanSpace ℝ (Fin q)) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hq⟩⟩) fun i : Fin q ↦ (1 / 2 : ℝ) * x i ^ 2

/-- Active index set where `(1/2) * x_i^2` attains `maxHalfSqFun q hq x`. -/
noncomputable def activeHalfSqIdx (q : ℕ) (hq : 0 < q)
    (x : EuclideanSpace ℝ (Fin q)) : Finset (Fin q) :=
  Finset.univ.filter fun i : Fin q ↦ (1 / 2 : ℝ) * x i ^ 2 = maxHalfSqFun q hq x

/-- The active maximizing index set of `maxHalfSqFun q hq x` is always nonempty. -/
theorem activeHalfSqIdx_nonempty (q : ℕ) (hq : 0 < q) (x : EuclideanSpace ℝ (Fin q)) :
    (activeHalfSqIdx q hq x).Nonempty :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hq⟩⟩)
    (fun j : Fin q ↦ (1 / 2 : ℝ) * x j ^ 2)
  ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.symm⟩⟩

/-- `maxHalfSqFun q hq` is symmetric and sign-invariant. -/
theorem isAbsolutelySymmetric_maxHalfSqFun (q : ℕ) (hq : 0 < q) :
    Matrix.IsAbsolutelySymmetric (maxHalfSqFun q hq) := by
  have : NeZero q := ⟨hq.ne'⟩; exact Matrix.isAbsolutelySymmetric_sup'_half_sq

/-- `maxHalfSqFun q hq` is convex on `EuclideanSpace ℝ (Fin q)`. -/
theorem convexOn_maxHalfSqFun (q : ℕ) (hq : 0 < q) : ConvexOn ℝ Set.univ (maxHalfSqFun q hq) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ Finset.sup'_le _ _ fun i _ ↦ ?_⟩
  have hx : (1 / 2 : ℝ) * x i ^ 2 ≤ maxHalfSqFun q hq x :=
    Finset.le_sup' (fun j : Fin q ↦ (1 / 2 : ℝ) * x j ^ 2) (Finset.mem_univ i)
  have hy : (1 / 2 : ℝ) * y i ^ 2 ≤ maxHalfSqFun q hq y :=
    Finset.le_sup' (fun j : Fin q ↦ (1 / 2 : ℝ) * y j ^ 2) (Finset.mem_univ i)
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
  nlinarith [show 0 ≤ a * b * (x i - y i) ^ 2 by positivity, mul_le_mul_of_nonneg_left hx ha,
    mul_le_mul_of_nonneg_left hy hb, show (a + b) * (a * x i ^ 2 + b * y i ^ 2) -
      (a * x i + b * y i) ^ 2 = a * b * (x i - y i) ^ 2 by ring]
private lemma maxHalfSqFun_singularValuesVec {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (hν : 0 < min (Fintype.card m) (Fintype.card n)) (S : Matrix m n ℝ) :
    maxHalfSqFun (min (Fintype.card m) (Fintype.card n)) hν S.singularValuesVec =
      (1 / 2 : ℝ) * S.singularValuesVec ⟨0, hν⟩ ^ 2 :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by
    linarith [pow_le_pow_left₀ (Matrix.singularValuesVec_nonneg S i)
      (Matrix.singularValuesVec_antitone S (Fin.mk_le_mk.2 (Nat.zero_le i.1) : (⟨0, hν⟩ : Fin _) ≤
        i)) 2]) (Finset.le_sup' (fun i : Fin _ ↦ (1 / 2 : ℝ) * S.singularValuesVec i ^ 2)
      (Finset.mem_univ ⟨0, hν⟩))

/-- Spectral decomposition `r(S) = max_i (1/2) σ_i(S)^2 - (1 / (2ν)) ‖S‖_F^2`. -/
theorem condRegularizer_eq_maxHalfSqFun_sub {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) (S : Matrix m n ℝ) :
    condRegularizer S = maxHalfSqFun (min (Fintype.card m) (Fintype.card n)) hν S.singularValuesVec
      - (1 / (2 * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ))) * ‖S‖ ^ 2 := by
  have h2 := two_mul_condRegularizer_eq S hν
  rw [← frobenius_norm_sq_eq_sum_singularValuesVec_sq S] at h2
  rw [maxHalfSqFun_singularValuesVec hν S]
  have : ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hν.ne'
  field_simp at h2 ⊢; linarith

/-- Active indices for `S.singularValuesVec` coincide with `{i | σ_i(S) = σ_max(S)}`. -/
theorem mem_activeHalfSqIdx_singularValuesVec_iff {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (hν : 0 < min (Fintype.card m) (Fintype.card n)) (S : Matrix m n ℝ)
    (i : Fin (min (Fintype.card m) (Fintype.card n))) :
    i ∈ activeHalfSqIdx (min (Fintype.card m) (Fintype.card n)) hν S.singularValuesVec ↔
      S.singularValuesVec i = S.singularValuesVec ⟨0, hν⟩ := by
  simp only [activeHalfSqIdx, Finset.mem_filter, Finset.mem_univ, true_and,
    maxHalfSqFun_singularValuesVec hν S]
  exact ⟨fun h ↦ (sq_eq_sq₀ (Matrix.singularValuesVec_nonneg S i)
    (Matrix.singularValuesVec_nonneg S ⟨0, hν⟩)).1 (by linarith), fun h ↦ by rw [h]⟩

/-- Convex subdifferential `∂ (max_i (1/2) x_i^2)(x) = conv { x_i e_i | i ∈ activeHalfSqIdx }`. -/
theorem subdifferential_maxHalfSqFun (q : ℕ) (hq : 0 < q) (x : EuclideanSpace ℝ (Fin q)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin q)))
        (fun y ↦ (maxHalfSqFun q hq y : EReal)) x =
      convexHull ℝ ((fun i : Fin q ↦ x i • EuclideanSpace.single i (1 : ℝ)) ''
        (activeHalfSqIdx q hq x : Set (Fin q))) := by
  let S := (fun i : Fin q ↦ x i • EuclideanSpace.single i (1 : ℝ)) ''
    (activeHalfSqIdx q hq x : Set (Fin q))
  refine Set.Subset.antisymm (fun g hg ↦ by_contra fun hg_not ↦ ?_)
    (convexHull_min ?_ (TauCeti.convex_subdifferential _ _ _))
  · obtain ⟨φ, _, hφg, hφS⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ S)
      ((Set.Finite.image _ (Finset.finite_toSet _)).isCompact.convexHull.isClosed) hg_not
    let d : EuclideanSpace ℝ (Fin q) := -((InnerProductSpace.toDual ℝ _).symm φ)
    have hd (y) : ⟪y, d⟫_ℝ = -φ y := by
      rw [show d = -((InnerProductSpace.toDual ℝ _).symm φ) from rfl, inner_neg_right,
        real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have hev (i : Fin q) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        (1 / 2 : ℝ) * (x i + t * d i) ^ 2 < maxHalfSqFun q hq x + t * ⟪g, d⟫_ℝ := by
      by_cases hi : i ∈ activeHalfSqIdx q hq x
      · have hgd : x i * d i < ⟪g, d⟫_ℝ := by
          rw [show x i * d i = ⟪x i • EuclideanSpace.single i (1 : ℝ), d⟫_ℝ by
            simp [real_inner_smul_left, EuclideanSpace.inner_single_left], hd, hd]
          linarith [hφg.trans (hφS _ (subset_convexHull ℝ S ⟨i, hi, rfl⟩))]
        have hlim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * t * d i ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using ((by fun_prop : Continuous fun t : ℝ ↦
            (1 / 2 : ℝ) * t * d i ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, hlim.eventually_lt_const (sub_pos.2 hgd)]
          with t (ht0 : 0 < t) hb
        nlinarith [(Finset.mem_filter.1 hi).2, show (1 / 2 : ℝ) * (x i + t * d i) ^ 2 =
          (1 / 2 : ℝ) * x i ^ 2 + t * (x i * d i + (1 / 2 : ℝ) * t * d i ^ 2) by ring]
      · have hlt : (1 / 2 : ℝ) * x i ^ 2 < maxHalfSqFun q hq x := lt_of_le_of_ne
          (Finset.le_sup' (fun j : Fin q ↦ (1 / 2 : ℝ) * x j ^ 2) (Finset.mem_univ i))
          fun heq ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩)
        have hlim : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * (x i + t * d i) ^ 2 - t * ⟪g, d⟫_ℝ)
            (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * x i ^ 2)) := by
          simpa using ((by fun_prop : Continuous fun t : ℝ ↦
            (1 / 2 : ℝ) * (x i + t * d i) ^ 2 - t * ⟪g, d⟫_ℝ).tendsto 0).mono_left
              nhdsWithin_le_nhds
        exact (hlim.eventually_lt_const hlt).mono fun t ht ↦ by linarith
    obtain ⟨t, ht⟩ := (eventually_all.2 hev).exists
    have hsub :=
      (TauCeti.mem_subdifferential_coe_iff (innerₗ _) (maxHalfSqFun q hq)).1 hg (x + t • d)
    simp only [innerₗ_apply_apply, add_sub_cancel_left, inner_smul_left, conj_trivial] at hsub
    have hsup : maxHalfSqFun q hq (x + t • d) < maxHalfSqFun q hq x + t * ⟪d, g⟫_ℝ :=
      (Finset.sup'_lt_iff (Finset.univ_nonempty_iff.2 (⟨⟨0, hq⟩⟩ : Nonempty (Fin q)))).2
        fun i _ ↦ by simpa [real_inner_comm d g] using ht i
    linarith
  · rintro _ ⟨i, hi, rfl⟩; rw [TauCeti.mem_subdifferential_coe_iff]; intro y
    have hle : (1 / 2 : ℝ) * y i ^ 2 ≤ maxHalfSqFun q hq y :=
      Finset.le_sup' (fun j : Fin q ↦ (1 / 2 : ℝ) * y j ^ 2) (Finset.mem_univ i)
    simp only [innerₗ_apply_apply, inner_smul_right, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul, PiLp.sub_apply]
    nlinarith [hle, (Finset.mem_filter.1 hi).2, sq_nonneg (y i - x i), show x i * (y i - x i) =
      (1 / 2 : ℝ) * y i ^ 2 - (1 / 2 : ℝ) * x i ^ 2 - (1 / 2 : ℝ) * (y i - x i) ^ 2 by ring]

/-- If `activeHalfSqIdx q hq x ⊆ {i₀}`, `maxHalfSqFun q hq` has gradient `x i₀ • single i₀ 1`. -/
theorem hasGradientAt_maxHalfSqFun_of_active_subset_singleton (q : ℕ) (hq : 0 < q)
    {x : EuclideanSpace ℝ (Fin q)} {i₀ : Fin q} (hsub : activeHalfSqIdx q hq x ⊆ {i₀}) :
    HasGradientAt (maxHalfSqFun q hq) (x i₀ • EuclideanSpace.single i₀ (1 : ℝ)) x := by
  obtain ⟨j, hj⟩ := activeHalfSqIdx_nonempty q hq x
  let g₀ : EuclideanSpace ℝ (Fin q) := x i₀ • EuclideanSpace.single i₀ (1 : ℝ)
  have hsub_eq : TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin q)))
      (fun y ↦ (maxHalfSqFun q hq y : EReal)) x = {g₀} := by
    rw [subdifferential_maxHalfSqFun, show ((fun i : Fin q ↦ x i • EuclideanSpace.single i (1 : ℝ))
        '' (activeHalfSqIdx q hq x : Set (Fin q))) = {g₀} from Set.ext fun v ↦
      ⟨fun ⟨i, hi, hvi⟩ ↦ by simp [← hvi, Finset.mem_singleton.1 (hsub hi), g₀],
        fun hv ↦ ⟨i₀, (Finset.mem_singleton.1 (hsub hj)) ▸ hj, hv.symm⟩⟩, convexHull_singleton]
  refine (convexOn_maxHalfSqFun q hq).hasGradientAt_of_unique_subgradient isOpen_univ
    (Set.mem_univ x) (fun y _ ↦ (TauCeti.mem_subdifferential_coe_iff (innerₗ _)
      (maxHalfSqFun q hq)).1 (by rw [hsub_eq]; rfl) y) fun g hg ↦ ?_
  exact Set.mem_singleton_iff.1 <| hsub_eq ▸
    (TauCeti.mem_subdifferential_coe_iff (innerₗ _) (maxHalfSqFun q hq)).2
      fun y ↦ hg y (Set.mem_univ y)
end SpectralMaxHalfSq

/-! ### 3. Repaired Subdifferential, Smooth Gradient, and Fixed-SVD Counterexample -/

section RegularizerDerivativeThm
variable {m n : Type*} [Fintype m] [Fintype n]
private noncomputable def negFrobSqTerm (X : Matrix m n ℝ) : ℝ :=
  -(1 / (2 * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ))) * ‖X‖ ^ 2
private lemma hasFDerivAt_negFrobSqTerm (X : Matrix m n ℝ) :
    HasFDerivAt (negFrobSqTerm (m := m) (n := n))
      (Matrix.frobeniusDualCLM (-(((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ • X))) X := by
  let c : ℝ := -(1 / (2 * ((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)))
  have hsq : HasFDerivAt (fun u : EuclideanSpace ℝ (m × n) ↦ ‖u‖ ^ 2)
      ((fderivInnerCLM ℝ (Matrix.toEuclideanFrobCLE m n X, Matrix.toEuclideanFrobCLE m n X)).comp
        ((ContinuousLinearMap.id ℝ _).prod (.id ℝ _))) (Matrix.toEuclideanFrobCLE m n X) :=
    ((hasFDerivAt_id _).inner ℝ (hasFDerivAt_id _)).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ (real_inner_self_eq_norm_sq u).symm)
  have h := (hsq.const_mul c).comp X (Matrix.toEuclideanFrobCLE m n).hasFDerivAt
  rw [show (fun u : EuclideanSpace ℝ (m × n) ↦ c * ‖u‖ ^ 2) ∘ Matrix.toEuclideanFrobCLE m n =
      negFrobSqTerm from funext fun Z ↦ by
    simp only [Function.comp_apply, negFrobSqTerm, c, Matrix.norm_toEuclideanFrobCLE]] at h
  refine h.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change c * (⟪Matrix.toEuclideanFrobCLE m n X, Matrix.toEuclideanFrobCLE m n H⟫_ℝ +
      ⟪Matrix.toEuclideanFrobCLE m n H, Matrix.toEuclideanFrobCLE m n X⟫_ℝ) =
    ⟪-(((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ • X), H⟫_ℝ
  rw [Matrix.inner_toEuclideanFrobCLE, Matrix.inner_toEuclideanFrobCLE, real_inner_comm H X,
    inner_neg_left, Matrix.frobenius_inner_smul_left, conj_trivial, real_inner_comm X H]
  dsimp only [c]; ring

/-- Characterization of `matrixLimitingSubdiff condRegularizer S` across all orthogonal SVDs. -/
theorem mem_matrixLimitingSubdiff_condRegularizer_iff [DecidableEq m] [DecidableEq n]
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) (S G : Matrix m n ℝ) :
    G ∈ matrixLimitingSubdiff condRegularizer S ↔
      ∃ (U : Matrix.orthogonalGroup m ℝ) (V : Matrix.orthogonalGroup n ℝ)
        (μ : EuclideanSpace ℝ (Fin (min (Fintype.card m) (Fintype.card n)))),
        S = (U : Matrix m m ℝ) * Matrix.diagRect m n S.singularValuesVec * (V : Matrix n n ℝ)ᵀ ∧
        μ ∈ convexHull ℝ ((fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
            S.singularValuesVec i • EuclideanSpace.single i (1 : ℝ)) ''
            {i | S.singularValuesVec i = S.singularValuesVec ⟨0, hν⟩}) ∧
        G = (U : Matrix m m ℝ) * Matrix.diagRect m n μ * (V : Matrix n n ℝ)ᵀ -
          (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ • S) := by
  classical
  let q := min (Fintype.card m) (Fintype.card n); let νR : ℝ := (q : ℝ)
  let e := Matrix.toEuclideanFrobCLE m n; let f := maxHalfSqFun q hν
  let F : Matrix m n ℝ → ℝ := f ∘ Matrix.singularValuesVec; let Ftilde := F ∘ e.symm
  let c : ℝ := -(1 / (2 * νR)); let gtilde : EuclideanSpace ℝ (m × n) → ℝ := fun u ↦ c * ‖u‖ ^ 2
  have hdecomp : (fun u ↦ (condRegularizer (e.symm u) : EReal)) =
      fun u ↦ (Ftilde u : EReal) + (gtilde u : EReal) := funext fun u ↦ by
    rw [← EReal.coe_add]; congr 1
    have hcr := condRegularizer_eq_maxHalfSqFun_sub hν (e.symm u)
    rw [show ‖e.symm u‖ = ‖u‖ by simpa [e] using (Matrix.norm_toEuclideanFrobCLE (e.symm u)).symm]
      at hcr; dsimp only [Ftilde, F, f, gtilde, c, νR, q, Function.comp_apply]; linarith
  have hf_sym := isAbsolutelySymmetric_maxHalfSqFun q hν
  have hF_conv := Matrix.convexOn_comp_singularValuesVec hf_sym (convexOn_maxHalfSqFun q hν)
  have hFtilde_conv : Convex ℝ {p : EuclideanSpace ℝ (m × n) × ℝ |
      (Ftilde p.1 : EReal) ≤ (p.2 : EReal)} := by
    have hconv : ConvexOn ℝ Set.univ Ftilde := ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
      simpa only [Ftilde, F, f, Function.comp_apply, map_add, map_smul, smul_eq_mul] using
        hF_conv.2 (Set.mem_univ (e.symm u)) (Set.mem_univ (e.symm v)) ha hb hab⟩
    simpa [EReal.coe_le_coe_iff] using hconv.convex_epigraph
  have hadd := VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
    (φ := fun u ↦ (Ftilde u : EReal)) (g := gtilde) (x := e S) (ξ := innerSL ℝ (e G))
    (contDiff_const.mul (contDiff_norm_sq ℝ (n := 1))).contDiffAt
  rw [show innerSL ℝ (e G) - fderiv ℝ gtilde (e S) = innerSL ℝ (e (G + νR⁻¹ • S)) by
    rw [((hasStrictFDerivAt_norm_sq (e S)).hasFDerivAt.const_mul c).fderiv]
    ext v; simp [c, map_add, map_smul]; ring] at hadd
  conv_rhs at hadd =>
    rw [VariationalAnalysis.limitingSubdiff_eq_subdifferential_of_convex_epigraph hFtilde_conv]
  have hsub_equiv : innerSL ℝ (e (G + νR⁻¹ • S)) ∈
        TauCeti.subdifferential (VariationalAnalysis.evalPairing (EuclideanSpace ℝ (m × n)))
          (fun u ↦ (Ftilde u : EReal)) (e S) ↔
      G + νR⁻¹ • S ∈ TauCeti.subdifferential (Matrix.frobeniusInnerBilin m n)
          ((fun y ↦ (f y : EReal)) ∘ Matrix.singularValuesVec) S := by
    rw [TauCeti.mem_subdifferential_coe_iff, show ((fun y ↦ (f y : EReal)) ∘
        Matrix.singularValuesVec) = fun X : Matrix m n ℝ ↦ (F X : EReal) from rfl,
      TauCeti.mem_subdifferential_coe_iff]
    simp only [VariationalAnalysis.evalPairing_apply, innerSL_apply_apply,
      Matrix.frobeniusInnerBilin_apply]
    refine e.surjective.forall.trans (forall_congr' fun X ↦ ?_)
    simp only [Ftilde, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
      show ⟪e (G + νR⁻¹ • S), e X - e S⟫_ℝ = ⟪X - S, G + νR⁻¹ • S⟫_ℝ by
        rw [← map_sub, Matrix.inner_toEuclideanFrobCLE, real_inner_comm]]
  have hmem_svd := Matrix.mem_subdifferential_frobeniusInnerBilin_comp_singularValuesVec_iff
    (m := m) (n := n) (X := S) (Y := G + νR⁻¹ • S) (hf_sym.comp fun r : ℝ ↦ (r : EReal))
  have hact_eq : (activeHalfSqIdx q hν S.singularValuesVec : Set (Fin q)) =
      {i : Fin q | S.singularValuesVec i = S.singularValuesVec ⟨0, hν⟩} :=
    Set.ext fun i ↦ mem_activeHalfSqIdx_singularValuesVec_iff hν S i
  rw [show ((fun r : ℝ ↦ (r : EReal)) ∘ maxHalfSqFun q hν) = fun y ↦ (f y : EReal) from rfl,
    subdifferential_maxHalfSqFun q hν S.singularValuesVec, hact_eq] at hmem_svd
  have hequiv : G ∈ matrixLimitingSubdiff condRegularizer S ↔ innerSL ℝ (e G) ∈
      VariationalAnalysis.limitingSubdiff (fun u ↦ (Ftilde u : EReal) + (gtilde u : EReal))
        (e S) := by
    rw [mem_matrixLimitingSubdiff_iff_innerLimitingSubdiff,
      VariationalAnalysis.mem_innerLimitingSubdiff_iff]
    change innerSL ℝ (e G) ∈ VariationalAnalysis.limitingSubdiff
      (fun u ↦ (condRegularizer (e.symm u) : EReal)) (e S) ↔ _; rw [hdecomp]
  exact ((hequiv.trans (hadd.trans (hsub_equiv.trans hmem_svd))).trans
    (exists₃_congr fun U V μ ↦ ⟨fun ⟨hS, hG, hμ⟩ ↦ ⟨hS, hμ, eq_sub_of_add_eq hG⟩,
      fun ⟨hS, hμ, hG⟩ ↦ ⟨hS, by rw [hG]; exact sub_add_cancel _ _, hμ⟩⟩))

/-- Union-of-convex-hulls formula for `matrixLimitingSubdiff condRegularizer S`. -/
theorem matrixLimitingSubdiff_condRegularizer_eq_iUnion_convexHull
    [DecidableEq m] [DecidableEq n] (hν : 0 < min (Fintype.card m) (Fintype.card n))
    (S : Matrix m n ℝ) :
    matrixLimitingSubdiff condRegularizer S =
      (fun Y ↦ Y - (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ • S)) ''
        ⋃ (U : Matrix.orthogonalGroup m ℝ) (V : Matrix.orthogonalGroup n ℝ)
          (_ : S = (U : Matrix m m ℝ) * Matrix.diagRect m n S.singularValuesVec *
            (V : Matrix n n ℝ)ᵀ),
          convexHull ℝ ((fun i : Fin (min (Fintype.card m) (Fintype.card n)) ↦
              S.singularValuesVec i • svdColOuter (U : Matrix m m ℝ) (V : Matrix n n ℝ) i) ''
            {i | S.singularValuesVec i = S.singularValuesVec ⟨0, hν⟩}) := by
  ext G; rw [mem_matrixLimitingSubdiff_condRegularizer_iff hν]
  simp only [Set.mem_image, Set.mem_iUnion]
  have himg (U : Matrix.orthogonalGroup m ℝ) (V : Matrix.orthogonalGroup n ℝ) :
      svdDiagLM (U : Matrix m m ℝ) (V : Matrix n n ℝ) '' convexHull ℝ
        ((fun i ↦ S.singularValuesVec i • EuclideanSpace.single i (1 : ℝ)) ''
          {i | S.singularValuesVec i = S.singularValuesVec ⟨0, hν⟩}) =
      convexHull ℝ ((fun i ↦ S.singularValuesVec i • svdColOuter (U : Matrix m m ℝ)
        (V : Matrix n n ℝ) i) '' {i | S.singularValuesVec i = S.singularValuesVec ⟨0, hν⟩}) := by
    rw [(svdDiagLM _ _).image_convexHull, ← Set.image_comp]; congr 1
    exact Set.image_congr fun i _ ↦ by
      change (U : Matrix m m ℝ) * Matrix.diagRect m n (S.singularValuesVec i •
        EuclideanSpace.single i (1 : ℝ)) * (V : Matrix n n ℝ)ᵀ = _
      rw [Matrix.diagRect_smul, Matrix.mul_smul, Matrix.smul_mul, mul_diagRect_single_mul_transpose,
        one_smul]
  refine ⟨fun ⟨U, V, μ, hS, hμ, hG⟩ ↦ ⟨svdDiagLM _ _ μ, ⟨U, V, hS, himg U V ▸ ⟨μ, hμ, rfl⟩⟩,
    hG.symm⟩, fun ⟨Y, ⟨U, V, hS, hY⟩, hYG⟩ ↦ ?_⟩
  rw [← himg U V] at hY; rcases hY with ⟨μ, hμ, rfl⟩; exact ⟨U, V, μ, hS, hμ, hYG.symm⟩

/-- Smooth Fréchet derivative of `condRegularizer` when the top singular value is unique. -/
theorem hasFDerivAt_condRegularizer_of_unique_max [DecidableEq m] [DecidableEq n]
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) {S : Matrix m n ℝ}
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hS : S = (U : Matrix m m ℝ) * Matrix.diagRect m n S.singularValuesVec * (V : Matrix n n ℝ)ᵀ) :
    HasFDerivAt condRegularizer (Matrix.frobeniusDualCLM
      (S.singularValuesVec ⟨0, hν⟩ • svdColOuter (U : Matrix m m ℝ) (V : Matrix n n ℝ) ⟨0, hν⟩ -
        (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ • S))) S := by
  let q := min (Fintype.card m) (Fintype.card n)
  have hgrad_max := hasGradientAt_maxHalfSqFun_of_active_subset_singleton q hν fun i hi ↦
    Finset.mem_singleton.2 <| by_contra fun hne ↦
      (huniq i hne).ne ((mem_activeHalfSqIdx_singularValuesVec_iff hν S i).1 hi)
  have hfd_comp := Matrix.hasFDerivAt_comp_singularValuesVec
    (isAbsolutelySymmetric_maxHalfSqFun q hν) (convexOn_maxHalfSqFun q hν)
    hgrad_max.differentiableAt hS
  rw [hgrad_max.gradient, Matrix.diagRect_smul, Matrix.mul_smul, Matrix.smul_mul,
    mul_diagRect_single_mul_transpose, one_smul] at hfd_comp
  have hsum := hfd_comp.add (hasFDerivAt_negFrobSqTerm S)
  rw [show (maxHalfSqFun q hν ∘ Matrix.singularValuesVec + negFrobSqTerm :
      Matrix m n ℝ → ℝ) = condRegularizer from funext fun X ↦ by
    simpa [negFrobSqTerm, sub_eq_add_neg] using (condRegularizer_eq_maxHalfSqFun_sub hν X).symm]
    at hsum
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  change ⟪_, H⟫_ℝ + ⟪_, H⟫_ℝ = ⟪_, H⟫_ℝ; rw [← inner_add_left, sub_eq_add_neg]

/-- `condRegularizer` is differentiable at `S` whenever `σ_max(S) > σ_i(S)` for all `i > 0`. -/
theorem differentiableAt_condRegularizer_of_unique_max [DecidableEq n] {S : Matrix m n ℝ}
    (huniq : ∀ hν : 0 < min (Fintype.card m) (Fintype.card n),
      ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
        i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩) :
    DifferentiableAt ℝ condRegularizer S := by
  classical
  by_cases hν : 0 < min (Fintype.card m) (Fintype.card n)
  · obtain ⟨U, V, hS⟩ := Matrix.exists_svd_diagRect S
    exact (hasFDerivAt_condRegularizer_of_unique_max hν (huniq hν) hS).differentiableAt
  · have : Subsingleton (Matrix m n ℝ) := by
      rcases Nat.min_eq_zero_iff.1 (Nat.eq_zero_of_not_pos hν) with hm | hn <;>
        [have := Fintype.card_eq_zero_iff.1 hm; have := Fintype.card_eq_zero_iff.1 hn] <;>
        infer_instance
    rw [show condRegularizer = (fun _ : Matrix m n ℝ ↦ (0 : ℝ)) from funext fun X ↦ by
      rw [Subsingleton.elim X 0, condRegularizer_zero]]
    exact differentiableAt_const 0

/-- Smooth Frobenius gradient of `condRegularizer` when the top singular value is unique. -/
theorem hasGradientAt_condRegularizer_of_unique_max [DecidableEq m] [DecidableEq n]
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) {S : Matrix m n ℝ}
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hS : S = (U : Matrix m m ℝ) * Matrix.diagRect m n S.singularValuesVec * (V : Matrix n n ℝ)ᵀ) :
    HasGradientAt condRegularizer
      (S.singularValuesVec ⟨0, hν⟩ • svdColOuter (U : Matrix m m ℝ) (V : Matrix n n ℝ) ⟨0, hν⟩ -
        (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ • S)) S := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact @HasFDerivAt.of_isLittleO ℝ _ (Matrix m n ℝ) _
    Matrix.frobeniusInnerProductSpace.toNormedSpace ℝ _ _ condRegularizer (toDual ℝ _ _) S
    (hasFDerivAt_condRegularizer_of_unique_max hν huniq hS).isLittleO

/-- `∇ r(S) = σ_max(S) u_0 v_0ᵀ - ν⁻¹ S` for any orthogonal SVD `S = U diagRect(σ(S)) Vᵀ`. -/
theorem gradient_condRegularizer_of_unique_max [DecidableEq m] [DecidableEq n]
    (hν : 0 < min (Fintype.card m) (Fintype.card n)) {S : Matrix m n ℝ}
    (huniq : ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩)
    {U : Matrix.orthogonalGroup m ℝ} {V : Matrix.orthogonalGroup n ℝ}
    (hS : S = (U : Matrix m m ℝ) * Matrix.diagRect m n S.singularValuesVec * (V : Matrix n n ℝ)ᵀ) :
    gradient condRegularizer S =
      S.singularValuesVec ⟨0, hν⟩ • svdColOuter (U : Matrix m m ℝ) (V : Matrix n n ℝ) ⟨0, hν⟩ -
        (((min (Fintype.card m) (Fintype.card n) : ℕ) : ℝ)⁻¹ • S) :=
  (hasGradientAt_condRegularizer_of_unique_max hν huniq hS).gradient

/-- On `S = 1 : Matrix (Fin 2) (Fin 2) ℝ`, fixing `(U₀, V₀) = (1, 1)` omits `!![0, 1/2; 1/2, 0]`,
which belongs to `matrixLimitingSubdiff condRegularizer 1`. -/
theorem exists_mem_matrixLimitingSubdiff_not_mem_fixed_svd_subdiff :
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1; let U₀ : Matrix.orthogonalGroup (Fin 2) ℝ := 1
    let hν : 0 < min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) := by simp
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1 / 2; 1 / 2, 0]
    S = (U₀ : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagRect (Fin 2) (Fin 2) S.singularValuesVec *
      (U₀ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ ∧
    ¬ (∀ i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))),
        i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩) ∧
    G ∈ matrixLimitingSubdiff condRegularizer S ∧ G ∉ (fun Y ↦ Y - ((2 : ℝ)⁻¹ • S)) '' convexHull ℝ
      ((fun i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) ↦
        S.singularValuesVec i • svdColOuter (U₀ : Matrix (Fin 2) (Fin 2) ℝ)
          (U₀ : Matrix (Fin 2) (Fin 2) ℝ) i) ''
        {i | S.singularValuesVec i = S.singularValuesVec ⟨0, hν⟩}) := by
  dsimp only; let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let hν : 0 < min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) := by simp
  let ones : EuclideanSpace ℝ (Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)))) :=
    WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hdiag1 : S = Matrix.diagRect (Fin 2) (Fin 2) ones := by
    ext i j; simp only [S, ones, Matrix.one_apply, Matrix.diagRect_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show (Fintype.equivFin (Fin 2) i : ℕ) ≠ (Fintype.equivFin (Fin 2) j : ℕ) from
        fun h ↦ hij ((Fintype.equivFin (Fin 2)).injective (Fin.ext h))]
  have hσ : S.singularValuesVec = ones := hdiag1 ▸
    Matrix.singularValuesVec_diagRect_of_nonneg_antitone (fun _ ↦ zero_le_one) fun _ _ _ ↦ le_rfl
  let Umat : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • !![1, 1; 1, -1]
  have hU_orth : Umat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Umat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> norm_num
  let U : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨Umat, hU_orth⟩
  have hSVD_U : S = (U : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.diagRect (Fin 2) (Fin 2)
      S.singularValuesVec * (U : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [hσ, ← hdiag1, Matrix.mul_one]; exact ((Matrix.mem_orthogonalGroup_iff _ _).1 hU_orth).symm
  let i₀ : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))) := ⟨(Fintype.equivFin (Fin 2)
    0).1, lt_min (Fintype.equivFin (Fin 2) 0).2 (by simpa using (Fintype.equivFin (Fin 2) 0).2)⟩
  let μ := EuclideanSpace.single i₀ (1 : ℝ)
  have hμ : μ ∈ convexHull ℝ ((fun i ↦ S.singularValuesVec i • EuclideanSpace.single i (1 : ℝ)) ''
      {i | S.singularValuesVec i = S.singularValuesVec ⟨0, hν⟩}) := by
    refine subset_convexHull ℝ _ ⟨i₀, ?_, ?_⟩ <;> simp [hσ, ones, μ]
  have hG_eq : !![(0 : ℝ), 1 / 2; 1 / 2, 0] = (U : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.diagRect (Fin 2) (Fin 2) μ * (U : Matrix (Fin 2) (Fin 2) ℝ)ᵀ -
        (((min (Fintype.card (Fin 2)) (Fintype.card (Fin 2)) : ℕ) : ℝ)⁻¹ • S) := by
    rw [mul_diagRect_single_mul_transpose, one_smul]
    have hi0 : (Fintype.equivFin (Fin 2)).symm ⟨i₀.1, i₀.2.trans_le (min_le_left _ _)⟩ = 0 :=
      (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [S, U, Umat, svdColOuter_apply, hi0] <;> ring_nf <;> norm_num
  have hSVD1 : S = ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.diagRect (Fin 2) (Fin 2) S.singularValuesVec *
      ((1 : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [hσ, ← hdiag1]; simp
  have hnot_uniq : ¬ (∀ i : Fin (min (Fintype.card (Fin 2)) (Fintype.card (Fin 2))),
      i ≠ ⟨0, hν⟩ → S.singularValuesVec i < S.singularValuesVec ⟨0, hν⟩) := fun h ↦ by
    have h1 := h ⟨1, by decide⟩ (by decide)
    rw [hσ] at h1; exact lt_irrefl (1 : ℝ) h1
  refine ⟨hSVD1, hnot_uniq,
    (mem_matrixLimitingSubdiff_condRegularizer_iff hν _ _).2 ⟨U, U, μ, hSVD_U, hμ, hG_eq⟩,
    fun ⟨Y, hY, hY_eq⟩ ↦ ?_⟩
  have hdiag : Y ∈ {M : Matrix (Fin 2) (Fin 2) ℝ | M 0 1 = 0} := convexHull_min
    (by
      rintro M ⟨i, _, rfl⟩
      simp only [Set.mem_ofPred_eq, Matrix.smul_apply, smul_eq_mul, svdColOuter_apply]
      by_cases hk : (0 : Fin 2) =
          (Fintype.equivFin (Fin 2)).symm ⟨i.1, i.2.trans_le (min_le_left _ _)⟩
      · simp [hk, show (1 : Fin 2) ≠ (Fintype.equivFin (Fin 2)).symm ⟨i.1,
          i.2.trans_le (min_le_right _ _)⟩ from fun h ↦ absurd (hk.trans h.symm) (by decide)]
      · simp [hk])
    (fun M₁ hM₁ M₂ hM₂ a b _ _ _ ↦ by
      simp only [Set.mem_ofPred_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hM₁ hM₂ ⊢
      rw [hM₁, hM₂]; ring) hY
  have h01 := congrFun (congrFun hY_eq 0) 1
  change Y 0 1 - 2⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = (1 / 2 : ℝ) at h01
  rw [hdiag] at h01; norm_num at h01
end RegularizerDerivativeThm

/-! ### 4. Codimension-2 Nullity, a.e. Differentiability, and Random Initialization -/

section AlmostEverywhereAndRandom
/-- The set of `n × n` real symmetric matrices having at least one repeated eigenvalue. -/
def repeatedEigenvalueSet (n : ℕ) :
    Set (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) :=
  {C | ∃ i j : Fin n, i ≠ j ∧ (Matrix.isHermitian_iff_isSelfAdjoint.2 C.2).eigenvalues i =
    (Matrix.isHermitian_iff_isSelfAdjoint.2 C.2).eigenvalues j}
@[simp] theorem mem_repeatedEigenvalueSet_iff {n : ℕ}
    {C : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} :
    C ∈ repeatedEigenvalueSet n ↔ ∃ i j : Fin n, i ≠ j ∧
      (Matrix.isHermitian_iff_isSelfAdjoint.2 C.2).eigenvalues i =
        (Matrix.isHermitian_iff_isSelfAdjoint.2 C.2).eigenvalues j := Iff.rfl

/-- For `2 ≤ n`, every symmetric matrix with a repeated eigenvalue lies in
`{C | ∃ w ∈ ℝ ∙ I, (C + w).rank ≤ n - 2}`. -/
theorem repeatedEigenvalueSet_subset_rank_sub_two_add_span_one {n : ℕ} (hn : 2 ≤ n) :
    repeatedEigenvalueSet n ⊆ {C : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) |
      ∃ w ∈ Submodule.span ℝ {(⟨(1 : Matrix (Fin n) (Fin n) ℝ), IsSelfAdjoint.one _⟩ :
          selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))},
        ((C : Matrix (Fin n) (Fin n) ℝ) + (w : Matrix (Fin n) (Fin n) ℝ)).rank ≤ n - 2} := by
  rintro C ⟨i, j, hij, heig⟩
  let hC := Matrix.isHermitian_iff_isSelfAdjoint.2 C.2; let μ : ℝ := hC.eigenvalues i
  let oneSA : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) := ⟨1, IsSelfAdjoint.one _⟩
  refine ⟨(-μ) • oneSA, Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
  let A : Matrix (Fin n) (Fin n) ℝ := (C : Matrix (Fin n) (Fin n) ℝ) + ((-μ) • oneSA : Matrix _ _ ℝ)
  have hker_mem (k : Fin n) (hk : hC.eigenvalues k = μ) :
      (hC.eigenvectorBasis k : EuclideanSpace ℝ (Fin n)).ofLp ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hmul := hC.mulVec_eigenvectorBasis k; ext r
    simp only [A, oneSA, Submodule.coe_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hmul, hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  let g : Bool → Fin n := fun b ↦ if b then j else i
  have hf_ind : LinearIndependent ℝ
      ((fun k : Fin n ↦ (hC.eigenvectorBasis k : EuclideanSpace ℝ (Fin n)).ofLp) ∘ g) :=
    (hC.eigenvectorBasis.orthonormal.linearIndependent.map'
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).ker).comp g fun a b hab ↦ by
      cases a <;> cases b <;> simp [g, hij, hij.symm] at hab ⊢
  have hfin_ker : 2 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    have hcard := finrank_span_eq_card hf_ind; rw [Fintype.card_bool] at hcard
    exact hcard ▸ Submodule.finrank_mono (Submodule.span_le.2 (by
      rintro _ ⟨b, rfl⟩; cases b <;> [exact hker_mem i rfl; exact hker_mem j heig.symm]))
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤ n - 2; omega
private lemma addHaar_repeatedEigenvalueSet_eq_zero (n : ℕ)
    (ν : Measure (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))) [ν.IsAddHaarMeasure] :
    ν (repeatedEigenvalueSet n) = 0 := by
  by_cases hn : 2 ≤ n
  · refine measure_mono_null (repeatedEigenvalueSet_subset_rank_sub_two_add_span_one hn) ?_
    let oneSA : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) := ⟨1, IsSelfAdjoint.one _⟩
    refine Matrix.addHaar_symmRankLe_add_subspace_eq_zero ν (n - 2) (Submodule.span ℝ {oneSA}) ?_
    have hne : oneSA ≠ 0 := fun h ↦ by
      have h0 : (1 : Matrix (Fin n) (Fin n) ℝ) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 :=
        congrFun (congrFun (congrArg Subtype.val h) _) _; norm_num at h0
    rw [finrank_span_singleton hne, show n - (n - 2) = 2 by omega]; norm_num
  · rw [show repeatedEigenvalueSet n = ∅ from Set.eq_empty_of_forall_notMem fun C ⟨i, j, hij, _⟩ ↦
      by omega, measure_empty]

/-- Real symmetric matrices with repeated eigenvalues have Frobenius `volume` zero. -/
theorem volume_repeatedEigenvalueSet_eq_zero (n : ℕ) : volume (repeatedEigenvalueSet n) = 0 :=
  addHaar_repeatedEigenvalueSet_eq_zero n volume

/-- Real symmetric matrices with repeated eigenvalues have `TauCeti.symmetricLebesgue` nullity. -/
theorem symmetricLebesgue_repeatedEigenvalueSet_eq_zero (n : ℕ) :
    TauCeti.symmetricLebesgue n (repeatedEigenvalueSet n) = 0 :=
  addHaar_repeatedEigenvalueSet_eq_zero n (TauCeti.symmetricLebesgue n)

section GramPolynomial
variable {m n : Type*} [Fintype m] [Fintype n]
private lemma gram_charpoly_left [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    (A * Aᵀ).charpoly = ∏ i : Fin (Fintype.card m),
      (Polynomial.X - Polynomial.C (A.toEuclideanLin.singularValues i ^ 2)) := by
  have hT : A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin = (A * Aᵀ).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [show (A * Aᵀ).charpoly = (A.toEuclideanLin ∘ₗ LinearMap.adjoint A.toEuclideanLin).charpoly by
      rw [hT, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        ← LinearMap.charpoly_toMatrix _ (EuclideanSpace.basisFun m ℝ).toBasis,
        LinearMap.toMatrix_toLin],
    A.toEuclideanLin.isSymmetric_self_comp_adjoint.charpoly_eq
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := m))]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [← A.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := m)) i.2]; rfl
private lemma gram_charpoly_right [DecidableEq n] (A : Matrix m n ℝ) :
    (Aᵀ * A).charpoly = ∏ i : Fin (Fintype.card n),
      (Polynomial.X - Polynomial.C (A.toEuclideanLin.singularValues i ^ 2)) := by
  classical
  have hadj : Aᵀ.toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  simpa only [Matrix.transpose_transpose, hadj] using gram_charpoly_left Aᵀ
private lemma eval_gram_discr_det {σ ι : Type*} [Fintype ι] [DecidableEq ι] (p : σ → ℝ)
    (Gm : Matrix ι ι (MvPolynomial σ ℝ)) (Gr : Matrix ι ι ℝ)
    (hmap : Gm.map (MvPolynomial.eval p) = Gr) (d : Fin (Fintype.card ι) → ℝ)
    (hchar : Gr.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i))) :
    MvPolynomial.eval p (Gm.charpoly.discr * Gm.det) =
      (∏ i, ∏ j ∈ Finset.Ioi i, (d i - d j) ^ 2) * ∏ i, d i := by
  have hev := congrArg (Polynomial.eval (0 : ℝ)) hchar
  rw [Matrix.eval_charpoly, Matrix.scalar_apply, Matrix.diagonal_zero, zero_sub, Matrix.det_neg,
    Polynomial.eval_prod] at hev
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub,
    Finset.prod_neg, Finset.card_univ, Fintype.card_fin] at hev
  rw [map_mul, ← (Matrix.charpoly_monic Gm).discr_map (MvPolynomial.eval p), ← Matrix.charpoly_map,
    hmap, hchar, Polynomial.discr_prod_X_sub_C, show MvPolynomial.eval p Gm.det = Gr.det by
      rw [← hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det],
    mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hev]
private noncomputable def gramDiscrDetPoly [DecidableEq m] [DecidableEq n] :
    MvPolynomial (m × n) ℝ :=
  let Xm := Matrix.mvPolynomialX m n ℝ
  if Fintype.card m ≤ Fintype.card n then (Xm * Xmᵀ).charpoly.discr * (Xm * Xmᵀ).det
  else (Xmᵀ * Xm).charpoly.discr * (Xmᵀ * Xm).det
private lemma eval_gramDiscrDetPoly [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    MvPolynomial.eval (fun p : m × n ↦ A p.1 p.2) (gramDiscrDetPoly (m := m) (n := n)) =
      (∏ i : Fin (min (Fintype.card m) (Fintype.card n)),
        ∏ j ∈ Finset.Ioi i, (A.singularValuesVec i ^ 2 - A.singularValuesVec j ^ 2) ^ 2) *
      (∏ i : Fin (min (Fintype.card m) (Fintype.card n)), A.singularValuesVec i ^ 2) := by
  have hXmap : (Matrix.mvPolynomialX m n ℝ).map (MvPolynomial.eval fun p : m × n ↦ A p.1 p.2) = A :=
    Matrix.mvPolynomialX_map_eval₂ _ A
  have hre {k : ℕ} (hk : k = min (Fintype.card m) (Fintype.card n)) :
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
        (A.toEuclideanLin.singularValues i ^ 2 - A.toEuclideanLin.singularValues j ^ 2) ^ 2) *
      (∏ i : Fin k, A.toEuclideanLin.singularValues i ^ 2) =
      (∏ i : Fin (min (Fintype.card m) (Fintype.card n)),
        ∏ j ∈ Finset.Ioi i, (A.singularValuesVec i ^ 2 - A.singularValuesVec j ^ 2) ^ 2) *
      (∏ i : Fin (min (Fintype.card m) (Fintype.card n)), A.singularValuesVec i ^ 2) := by
    let e : Fin k ≃ Fin (min (Fintype.card m) (Fintype.card n)) := finCongr hk; congr 1
    · rw [← e.prod_comp]; exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_equiv e
        (fun j ↦ by simp only [Finset.mem_Ioi, e, Fin.lt_def]; rfl) fun _ _ ↦ rfl
    · rw [← e.prod_comp]; rfl
  by_cases hmn : Fintype.card m ≤ Fintype.card n <;> simp only [gramDiscrDetPoly, hmn, ↓reduceIte]
  · rw [eval_gram_discr_det _ _ (A * Aᵀ) (by rw [Matrix.map_mul, Matrix.transpose_map, hXmap]) _
      (gram_charpoly_left A)]; exact hre (min_eq_left hmn).symm
  · rw [eval_gram_discr_det _ _ (Aᵀ * A) (by rw [Matrix.map_mul, Matrix.transpose_map, hXmap]) _
      (gram_charpoly_right A)]; exact hre (min_eq_right (Nat.lt_of_not_ge hmn).le).symm
private lemma gramDiscrDetPoly_ne_zero [DecidableEq m] [DecidableEq n] :
    gramDiscrDetPoly (m := m) (n := n) ≠ 0 := by
  let q := min (Fintype.card m) (Fintype.card n)
  let x₀ : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 fun i : Fin q ↦ ((q - i.1 : ℕ) : ℝ)
  have hx₀_nn : ∀ i, 0 ≤ x₀ i := fun _ ↦ Nat.cast_nonneg _
  have hσ : (Matrix.diagRect m n x₀).singularValuesVec = x₀ :=
    Matrix.singularValuesVec_diagRect_of_nonneg_antitone hx₀_nn
      fun _ _ hij ↦ Nat.cast_le.2 (Nat.sub_le_sub_left hij q)
  intro hzero
  have hev := congrArg (MvPolynomial.eval (fun p : m × n ↦ Matrix.diagRect m n x₀ p.1 p.2)) hzero
  rw [map_zero, eval_gramDiscrDetPoly, hσ] at hev
  rcases mul_eq_zero.1 hev with hdiscr | hdet
  · rcases Finset.prod_eq_zero_iff.1 hdiscr with ⟨i, -, hi⟩
    rcases Finset.prod_eq_zero_iff.1 hi with ⟨j, hj, hij⟩
    have hgt : x₀ j < x₀ i := Nat.cast_lt.2 (by have := Finset.mem_Ioi.1 hj; omega)
    exact (by nlinarith [hx₀_nn i, hx₀_nn j] : x₀ i ^ 2 - x₀ j ^ 2 ≠ 0) (sq_eq_zero_iff.1 hij)
  · rcases Finset.prod_eq_zero_iff.1 hdet with ⟨i, -, hi⟩
    exact (pow_ne_zero 2 (Nat.cast_pos.2 (Nat.sub_pos_of_lt i.2)).ne') hi
end GramPolynomial

/-- For any measure `μ ≪ volume` on `Matrix m n ℝ`, `μ`-a.e. matrix has positive, strictly
decreasing singular values. -/
theorem ae_distinct_singularValues_of_ac {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {μ : Measure (Matrix m n ℝ)} (hμ : μ ≪ volume) :
    ∀ᵐ S ∂μ, (∀ i, 0 < S.singularValuesVec i) ∧ StrictAnti S.singularValuesVec := by
  classical
  let e : (m × n) ≃ (Σ _ : m, n) := (Equiv.sigmaEquivProd m n).symm
  let P : MvPolynomial (Σ _ : m, n) ℝ := MvPolynomial.rename e (gramDiscrDetPoly (m := m) (n := n))
  have hP : P ≠ 0 := fun h ↦ gramDiscrDetPoly_ne_zero (m := m) (n := n)
    (MvPolynomial.rename_injective e e.injective (by simpa only [map_zero] using h))
  have harr : ∀ᵐ A : m → n → ℝ ∂volume,
      MvPolynomial.eval (fun p : m × n ↦ A p.1 p.2) (gramDiscrDetPoly (m := m) (n := n)) ≠ 0 := by
    filter_upwards [(TauCeti.measurePreserving_piCurry (fun _ : m ↦ fun _ : n ↦
      (volume : Measure ℝ))).symm.quasiMeasurePreserving.ae
        (compl_mem_ae_iff.2 (P.volume_setOfPred_eval_eq_zero hP))] with A hA
    rwa [show (fun p : m × n ↦ A p.1 p.2) = ((MeasurableEquiv.piCurry fun _ _ ↦ ℝ).symm A) ∘ e
      from rfl, ← MvPolynomial.eval_rename]
  filter_upwards [hμ.ae_le ((Matrix.volume_preserving_ofMeasurableEquiv m n
    ℝ).symm.quasiMeasurePreserving.ae harr)] with S hS
  rw [show (fun p : m × n ↦ (Matrix.ofMeasurableEquiv m n ℝ).symm S p.1 p.2) =
    fun p : m × n ↦ S p.1 p.2 from rfl, eval_gramDiscrDetPoly] at hS
  obtain ⟨hdiscr, hdet⟩ := mul_ne_zero_iff.1 hS
  refine ⟨fun i ↦ lt_of_le_of_ne (Matrix.singularValuesVec_nonneg S i) fun h ↦
      Finset.prod_ne_zero_iff.1 hdet i (Finset.mem_univ i) (by rw [← h, zero_pow two_ne_zero]),
    fun i j hij ↦ lt_of_le_of_ne (Matrix.singularValuesVec_antitone S hij.le) fun heq ↦
      Finset.prod_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 hdiscr i (Finset.mem_univ i)) j
        (Finset.mem_Ioi.2 hij) (by rw [heq, sub_self, zero_pow two_ne_zero])⟩

/-- `condRegularizer` is differentiable at `volume`-almost every matrix `S : Matrix m n ℝ`. -/
theorem ae_differentiableAt_condRegularizer {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] :
    ∀ᵐ S : Matrix m n ℝ ∂volume, DifferentiableAt ℝ condRegularizer S := by
  filter_upwards [ae_distinct_singularValues_of_ac (m := m) (n := n)
    Measure.AbsolutelyContinuous.rfl] with S ⟨_, hstrict⟩
  exact differentiableAt_condRegularizer_of_unique_max fun hν i hi ↦
    hstrict (Fin.lt_def.2 (Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)))

/-- When `|n| ≤ |m|` and `μ ≪ volume` on `Matrix m n ℝ`, `μ`-almost every `S` has strictly
decreasing eigenvalues of `Sᵀ * S`. -/
theorem ae_distinct_eigenvalues_transpose_mul_of_ac {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (hnm : Fintype.card n ≤ Fintype.card m) {μ : Measure (Matrix m n ℝ)}
    (hμ : μ ≪ volume) :
    ∀ᵐ S ∂μ, StrictAnti (Matrix.isHermitian_conjTranspose_mul_self S).eigenvalues₀ ∧
      Function.Injective (Matrix.isHermitian_conjTranspose_mul_self S).eigenvalues := by
  classical
  filter_upwards [ae_distinct_singularValues_of_ac hμ] with S ⟨hpos, hstrict⟩
  let hG := Matrix.isHermitian_conjTranspose_mul_self S
  have heig_eq : hG.eigenvalues₀ = fun i : Fin (Fintype.card n) ↦
      S.singularValuesVec (Fin.cast (min_eq_right hnm).symm i) ^ 2 := by
    have hchar : (Sᴴ * S).charpoly =
        (LinearMap.adjoint S.toEuclideanLin ∘ₗ S.toEuclideanLin).charpoly := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, gram_charpoly_right S,
        S.toEuclideanLin.isSymmetric_adjoint_comp_self.charpoly_eq
          (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← S.toEuclideanLin.sq_singularValues_of_lt
          (finrank_euclideanSpace (𝕜 := ℝ) (ι := n)) i.2]; rfl
    have hlist : List.ofFn hG.eigenvalues₀ =
        List.ofFn (S.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues
          (finrank_euclideanSpace (𝕜 := ℝ) (ι := n))) := by
      rw [← hG.sort_roots_charpoly_eq_eigenvalues₀, hchar,
        S.toEuclideanLin.isSymmetric_adjoint_comp_self.sort_roots_charpoly_eq_eigenvalues]
    ext i; rw [congrFun (List.ofFn_inj.1 hlist) i,
      ← LinearMap.sq_singularValues_of_lt _ finrank_euclideanSpace i.2]; rfl
  have hanti : StrictAnti hG.eigenvalues₀ := fun i j hij ↦ by
    rw [heig_eq]; exact pow_lt_pow_left₀ (hstrict (show Fin.cast (min_eq_right hnm).symm i <
      Fin.cast (min_eq_right hnm).symm j from hij)) (hpos _).le two_ne_zero
  exact ⟨hanti, hanti.injective.comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.injective⟩

/-- If `S ω = Matrix.of fun i j ↦ X i j ω` has jointly independent entries (`iIndepFun`) with PDFs
(`HasPDF (X i j) P volume`), then `condRegularizer (S ω)` is differentiable almost surely. -/
theorem prob_differentiableAt_condRegularizer_of_iIndepFun_hasPDF {Ω m n : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype m] [Fintype n]
    [DecidableEq n] {X : m → n → Ω → ℝ} (hindep : iIndepFun (fun ij : m × n ↦ X ij.1 ij.2) P)
    (hpdf : ∀ i j, HasPDF (X i j) P volume) :
    P {ω | DifferentiableAt ℝ condRegularizer (Matrix.of fun i j ↦ X i j ω)} = 1 := by
  have hae_meas (ij : Σ _ : m, n) : AEMeasurable (X ij.1 ij.2) P := (hpdf ij.1 ij.2).aemeasurable
  have h_ac_sigma : P.map (fun ω (ij : Σ _ : m, n) ↦ X ij.1 ij.2 ω) ≪ volume := by
    rw [(hindep.precomp (Equiv.sigmaEquivProd m n).injective).map_fun_eq_pi_map hae_meas,
      MeasureTheory.volume_pi]
    have (ij : Σ _ : m, n) : SigmaFinite (P.map (X ij.1 ij.2)) := by
      have := (Measure.isProbabilityMeasure_map_iff (hae_meas ij)).2 inferInstance; infer_instance
    exact Measure.AbsolutelyContinuous.pi fun ij ↦ (hpdf ij.1 ij.2).absolutelyContinuous
  let fMat := (Matrix.ofMeasurableEquiv m n ℝ) ∘ (MeasurableEquiv.piCurry fun _ _ ↦ ℝ)
  have hmp : MeasurePreserving fMat volume volume :=
    (Matrix.volume_preserving_ofMeasurableEquiv m n ℝ).comp
      (TauCeti.measurePreserving_piCurry fun _ : m ↦ fun _ : n ↦ (volume : Measure ℝ))
  have hm_sigma : AEMeasurable (fun ω (ij : Σ _ : m, n) ↦ X ij.1 ij.2 ω) P :=
    aemeasurable_pi_iff.2 hae_meas
  have h_ac_mat : P.map (fun ω ↦ Matrix.of fun i j ↦ X i j ω) ≪ volume := by
    rw [show (fun ω ↦ Matrix.of fun i j ↦ X i j ω) =
        fMat ∘ (fun ω (ij : Σ _ : m, n) ↦ X ij.1 ij.2 ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hmp.measurable.aemeasurable hm_sigma, ← hmp.map_eq]
    exact h_ac_sigma.map hmp.measurable
  have hae_diff : ∀ᵐ ω ∂P, DifferentiableAt ℝ condRegularizer (Matrix.of fun i j ↦ X i j ω) :=
    ae_of_ae_map (hmp.measurable.aemeasurable.comp_aemeasurable hm_sigma)
      (h_ac_mat.ae_le ae_differentiableAt_condRegularizer)
  exact (mem_ae_iff_prob_eq_one₀ (NullMeasurableSet.compl_iff.1
    (NullMeasurableSet.of_null (ae_iff.1 hae_diff)))).1 hae_diff
end AlmostEverywhereAndRandom

end Papers.arxiv_2410_00169
end

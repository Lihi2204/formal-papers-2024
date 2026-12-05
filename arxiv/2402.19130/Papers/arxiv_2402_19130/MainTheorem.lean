module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roja Hosseinzadeh, Tatjana Petek, "Maps
   preserving ascent/descent of triple Jordan product", arXiv:2402.19130,
   https://arxiv.org/abs/2402.19130. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19130.Basic
public import Papers.arxiv_2402_19130.TriplePreserverReductions

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2402_19130.RankOneNilpotentPreserver

/-!
# Classification of Surjective Preservers of Triple Jordan Product Ascent or Descent

Complete formalization of Theorem 1.1 (`\label{th:1}`, `\eqref{eq:1000}`, `\eqref{eq:2000}`) of
Hosseinzadeh and Petek (`arXiv:2402.19130`): on a real or complex Banach space $\mathcal{X}$ with
$\dim \mathcal{X} \ge 3$, every surjective map
$\phi : \mathcal{B}(\mathcal{X}) \to \mathcal{B}(\mathcal{X})$ satisfying
$\alpha(ABA) = \alpha(\phi(A)\phi(B)\phi(A))$ for all $A, B \in \mathcal{B}(\mathcal{X})$, or
$\delta(ABA) = \delta(\phi(A)\phi(B)\phi(A))$ for all $A, B \in \mathcal{B}(\mathcal{X})$, is of
direct or dual (transpose in finite dimensions) linear/conjugate-linear/semilinear form up to a
nonvanishing operator-dependent scalar factor $\lambda : \mathcal{B}(\mathcal{X}) \to \mathbb{F}^*$,
with reflexivity of $\mathcal{X}$ forced in the infinite-dimensional dual case.

## Main declarations

- **Main theorem (Theorem 1.1)**: `theorem_1_infiniteDim` (infinite-dimensional
  Banach space case), `theorem_1_finDim` (finite-dimensional Banach space case),
  `theorem_1_matrix` ($n \times n$ matrix case for $n \ge 3$, `\eqref{eq:1000}` and
  `\eqref{eq:2000}`), and `theorem_1_banach` (unified Banach space statement).
- **Non-vacuity sanity checks**: `theorem_1_infiniteDim_id_nonvacuous`,
  `theorem_1_matrix_id_nonvacuous`.

## Source correspondence

Corresponds to `arXiv:2402.19130` (`main.tex`, compiled text only):
- Section 1, Theorem 1.1 (`\label{th:1}`, `\eqref{eq:1000}`, `\eqref{eq:2000}`):
  `theorem_1_infiniteDim`, `theorem_1_finDim`, `theorem_1_matrix`, `theorem_1_banach`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_19130

section MainTheorems

private lemma ringHomInvPairOfEquiv {R : Type*} [Field R] (τ : R ≃+* R) :
    RingHomInvPair τ.toRingHom τ.symm.toRingHom :=
  ⟨RingHom.ext fun x ↦ τ.symm_apply_apply x, RingHom.ext fun x ↦ τ.apply_symm_apply x⟩

private lemma ringHomInvPairSymmOfEquiv {R : Type*} [Field R] (τ : R ≃+* R) :
    RingHomInvPair τ.symm.toRingHom τ.toRingHom :=
  ⟨RingHom.ext fun x ↦ τ.apply_symm_apply x, RingHom.ext fun x ↦ τ.symm_apply_apply x⟩

attribute [local instance] ringHomInvPairOfEquiv ringHomInvPairSymmOfEquiv

private lemma operatorAscent_conjSemiCLE {𝕜 X Y : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {σ τ : 𝕜 →+* 𝕜} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : X ≃SL[σ] Y) (T : X →L[𝕜] X) :
    operatorAscent (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)) =
      operatorAscent T := by
  change Module.End.ascent
    (((e.toLinearEquiv.toLinearMap.comp (T : Module.End 𝕜 X)).comp
      e.toLinearEquiv.symm.toLinearMap) : Module.End 𝕜 Y) =
    Module.End.ascent (T : Module.End 𝕜 X)
  exact ascent_conjSemilinear e.toLinearEquiv (T : Module.End 𝕜 X)

private lemma operatorDescent_conjSemiCLE {𝕜 X Y : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {σ τ : 𝕜 →+* 𝕜} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : X ≃SL[σ] Y) (T : X →L[𝕜] X) :
    operatorDescent (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)) =
      operatorDescent T := by
  change Module.End.descent
    (((e.toLinearEquiv.toLinearMap.comp (T : Module.End 𝕜 X)).comp
      e.toLinearEquiv.symm.toLinearMap) : Module.End 𝕜 Y) =
    Module.End.descent (T : Module.End 𝕜 X)
  exact descent_conjSemilinear e.toLinearEquiv (T : Module.End 𝕜 X)

private lemma operatorAscent_conjSemiCLE_symm {𝕜 X Y : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {σ τ : 𝕜 →+* 𝕜} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : X ≃SL[σ] Y) (T : Y →L[𝕜] Y) :
    operatorAscent (e.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap)) =
      operatorAscent T := by
  have h1 := operatorAscent_conjSemiCLE e.symm T
  rwa [e.symm_symm] at h1

private lemma operatorDescent_conjSemiCLE_symm {𝕜 X Y : Type*} [NormedField 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
    [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    {σ τ : 𝕜 →+* 𝕜} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    (e : X ≃SL[σ] Y) (T : Y →L[𝕜] Y) :
    operatorDescent (e.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap)) =
      operatorDescent T := by
  have h1 := operatorDescent_conjSemiCLE e.symm T
  rwa [e.symm_symm] at h1

private lemma operatorAscent_eq_operatorDescent_of_finiteDimensional_range
    {𝕜 X : Type*} [DivisionRing 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] {S : X →L[𝕜] X}
    (hfin : FiniteDimensional 𝕜 (LinearMap.range (S : Module.End 𝕜 X))) :
    operatorAscent S = operatorDescent S := by
  let f : Module.End 𝕜 X := (S : Module.End 𝕜 X)
  let R := LinearMap.range f
  let g : Module.End 𝕜 R := f.restrict fun y _ ↦ ⟨y, rfl⟩
  have hpow_coe : ∀ (k : ℕ) (x : X),
      ((g ^ k) ⟨f x, ⟨x, rfl⟩⟩ : X) = (f ^ (k + 1)) x := by
    intro k x
    induction k with
    | zero => simp [f]
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change f ((g ^ k) ⟨f x, ⟨x, rfl⟩⟩ : X) = f ((f ^ (k + 1)) x)
      rw [ih]
  have ha_g : g.HasFiniteAscent := Module.End.hasFiniteAscent_of_isNoetherian g
  have hd_g : g.HasFiniteDescent := Module.End.hasFiniteDescent_of_isArtinian g
  have ha_f : f.HasFiniteAscent := by
    refine ⟨g.ascent.toNat + 1, ?_⟩
    rw [Module.End.hasAscentAt_iff]
    ext x; simp only [LinearMap.mem_ker]
    refine ⟨fun hx ↦ by rw [pow_succ', mul_apply_eq_comp, hx, map_zero], fun hx ↦ ?_⟩
    have hx' : (⟨f x, ⟨x, rfl⟩⟩ : R) ∈ LinearMap.ker (g ^ (g.ascent.toNat + 1)) := by
      rw [LinearMap.mem_ker]; apply Subtype.ext
      simpa only [ZeroMemClass.coe_zero, hpow_coe] using hx
    rw [ha_g.ker_pow_toNat_ascent_succ_eq, LinearMap.mem_ker] at hx'
    have h0 := congrArg Subtype.val hx'
    simpa only [ZeroMemClass.coe_zero, hpow_coe] using h0
  have hd_f : f.HasFiniteDescent := by
    refine ⟨g.descent.toNat + 1, ?_⟩
    rw [Module.End.hasDescentAt_iff]
    ext y; simp only [LinearMap.mem_range]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_,
      fun ⟨x, hx⟩ ↦ ⟨f x, by rw [← hx, pow_succ f (g.descent.toNat + 1), mul_apply_eq_comp]⟩⟩
    · have hy : (g ^ g.descent.toNat) ⟨f x, ⟨x, rfl⟩⟩ ∈ LinearMap.range (g ^ g.descent.toNat) :=
        ⟨_, rfl⟩
      rw [← hd_g.range_pow_toNat_descent_succ_eq, LinearMap.mem_range] at hy
      obtain ⟨⟨_, ⟨w, rfl⟩⟩, hzw⟩ := hy
      refine ⟨w, ?_⟩
      have h1 := congrArg Subtype.val hzw
      rw [hpow_coe, hpow_coe, hx] at h1
      exact h1
  exact Module.End.ascent_eq_descent ha_f hd_f

private lemma rank_map_semilinearEquiv_eq_one {𝕜 Y₁ Y₂ : Type*} [DivisionRing 𝕜]
    [AddCommGroup Y₁] [Module 𝕜 Y₁] [AddCommGroup Y₂] [Module 𝕜 Y₂]
    {σ : 𝕜 →+* 𝕜} [RingHomInvPair σ σ] (e : Y₁ ≃ₛₗ[σ] Y₂) (p : Submodule 𝕜 Y₁) :
    Module.rank 𝕜 (p.map e.toLinearMap) = 1 ↔ Module.rank 𝕜 p = 1 := by
  rw [rank_eq_one_iff, rank_eq_one_iff]
  refine ⟨fun ⟨v, hv0, hv⟩ ↦ ?_, fun ⟨u, hu0, hu⟩ ↦ ?_⟩
  · refine ⟨⟨e.symm v.1, ?_⟩, fun h0 ↦ hv0 (Subtype.ext ?_), fun ⟨u, hu_mem⟩ ↦ ?_⟩
    · rcases v.2 with ⟨u, hu_mem, hvu⟩
      have heq : e.symm v.1 = u := by rw [← hvu]; exact e.symm_apply_apply u
      rwa [heq]
    · have h1 := congrArg e (congrArg Subtype.val h0)
      simpa using h1
    · obtain ⟨c, hc⟩ := hv ⟨e u, Submodule.mem_map_of_mem hu_mem⟩
      refine ⟨σ c, Subtype.ext ?_⟩
      have h1 := congrArg (fun w : p.map e.toLinearMap ↦ e.symm w.1) hc
      simp only [Submodule.coe_smul_of_tower, map_smulₛₗ, e.symm_apply_apply] at h1
      exact h1
  · refine ⟨⟨e u.1, Submodule.mem_map_of_mem u.2⟩,
      fun h0 ↦ hu0 (Subtype.ext (e.injective ((congrArg Subtype.val h0).trans (map_zero e).symm))),
      fun ⟨v, hv⟩ ↦ ?_⟩
    obtain ⟨y, hy_mem, rfl⟩ := hv
    obtain ⟨c, hc⟩ := hu ⟨y, hy_mem⟩
    refine ⟨σ c, Subtype.ext ?_⟩
    have h1 := congrArg (fun w : p ↦ e w.1) hc
    simp only [Submodule.coe_smul_of_tower, map_smulₛₗ] at h1
    exact h1

private lemma triple_smul_triple {𝕜 E : Type*} [CommRing 𝕜] [Ring E] [Algebra 𝕜 E]
    (c v : 𝕜) (A B : E) :
    (c • A) * (v • B) * (c • A) = (c ^ 2 * v) • (A * B * A) := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  congr 1; ring

private lemma theorem_1_infiniteDim_direct_aux {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : 3 ≤ Module.rank 𝕜 X)
    {φ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ)
    (hzero : ∀ T : X →L[𝕜] X, φ T = 0 ↔ T = 0)
    (hrk1 : ∀ T : X →L[𝕜] X, IsRankOneOp (φ T) ↔ IsRankOneOp T)
    {σ : 𝕜 →+* 𝕜} [RingHomInvPair σ σ] (A : X ≃SL[σ] X) (lam₀ : (X →L[𝕜] X) → 𝕜)
    (hlam₀ : ∀ T ∈ rankOneNilpotents 𝕜 X, lam₀ T ≠ 0)
    (hψ : ∀ T ∈ rankOneNilpotents 𝕜 X,
      φ T = lam₀ T • (A.toContinuousLinearMap.comp (T.comp A.symm.toContinuousLinearMap))) :
    ∃ lam : (X →L[𝕜] X) → 𝕜, (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
      ∀ T : X →L[𝕜] X,
        φ T = lam T • (A.toContinuousLinearMap.comp (T.comp A.symm.toContinuousLinearMap)) := by
  let φ₁ : (X →L[𝕜] X) → (X →L[𝕜] X) := fun T ↦
    A.symm.toContinuousLinearMap.comp ((φ T).comp A.toContinuousLinearMap)
  have hφ₁_pres : PreservesTripleAscent φ₁ ∨ PreservesTripleDescent φ₁ := by
    rcases hpres with hasc | hdsc
    · left; intro T S
      have hcomp : φ₁ T * φ₁ S * φ₁ T =
          A.symm.toContinuousLinearMap.comp ((φ T * φ S * φ T).comp A.toContinuousLinearMap) := by
        ext x; simp [φ₁]
      rw [hcomp, operatorAscent_conjSemiCLE_symm A, hasc T S]
    · right; intro T S
      have hcomp : φ₁ T * φ₁ S * φ₁ T =
          A.symm.toContinuousLinearMap.comp ((φ T * φ S * φ T).comp A.toContinuousLinearMap) := by
        ext x; simp [φ₁]
      rw [hcomp, operatorDescent_conjSemiCLE_symm A, hdsc T S]
  have hφ₁_zero : ∀ T, φ₁ T = 0 ↔ T = 0 := fun T ↦ by
    rw [← hzero T]
    refine ⟨fun h0 ↦ ContinuousLinearMap.ext fun x ↦ ?_, fun h0 ↦ by simp [φ₁, h0]⟩
    have h1 := DFunLike.congr_fun h0 (A.symm x)
    change A.symm ((φ T) (A (A.symm x))) = 0 at h1
    rw [A.apply_symm_apply] at h1
    exact A.symm.injective (h1.trans (map_zero A.symm).symm)
  have hφ₁_rk1 : ∀ T, IsRankOneOp (φ₁ T) ↔ IsRankOneOp T := fun T ↦ by
    rw [← hrk1 T, isRankOneOp_def, isRankOneOp_def]
    have heq : LinearMap.range ((φ₁ T : X →L[𝕜] X) : Module.End 𝕜 X) =
        (LinearMap.range ((φ T : X →L[𝕜] X) : Module.End 𝕜 X)).map
          A.symm.toLinearEquiv.toLinearMap := by
      ext y; refine ⟨fun ⟨x, hx⟩ ↦ ⟨φ T (A x), ⟨A x, rfl⟩, hx⟩,
        fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨A.symm x, ?_⟩⟩
      change A.symm ((φ T) (A (A.symm x))) = y
      rw [A.apply_symm_apply]; exact hy
    rw [heq, rank_map_semilinearEquiv_eq_one]
  have hφ₁_ray : ∀ N ∈ rankOneNilpotents 𝕜 X, ∃ c : 𝕜, c ≠ 0 ∧ φ₁ N = c • N := by
    intro N hN
    refine ⟨σ (lam₀ N), (map_ne_zero_iff σ σ.injective).mpr (hlam₀ N hN),
      ContinuousLinearMap.ext fun x ↦ ?_⟩
    have h1 := DFunLike.congr_fun (hψ N hN) (A x)
    change (φ N) (A x) = lam₀ N • A (N (A.symm (A x))) at h1
    change A.symm ((φ N) (A x)) = σ (lam₀ N) • N x
    rw [h1, A.symm_apply_apply, map_smulₛₗ, A.symm_apply_apply]
  obtain ⟨lam, hlam, hφ₁⟩ := exists_smul_of_triple_and_rayFixing hX hφ₁_zero hφ₁_rk1
    (fun N T hN ↦ by
      obtain ⟨c, hc, hφN⟩ := hφ₁_ray N hN
      have hN_φ₁ : φ₁ N ∈ rankOneNilpotents 𝕜 X := hφN ▸ smul_rankOneNilp_mem hN hc
      rw [triple_rankOneNilp_mem_iff_of_preservesTriple hφ₁_pres hN hN_φ₁,
        hφN, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
      exact ⟨fun hm ↦ by
        have h1 := smul_rankOneNilp_mem hm (inv_ne_zero (mul_ne_zero hc hc))
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hc), one_smul] at h1,
        fun hm ↦ smul_rankOneNilp_mem hm (mul_ne_zero hc hc)⟩)
    (fun N T hN ↦ by
      obtain ⟨c, hc, hφN⟩ := hφ₁_ray N hN
      have hN_φ₁ : φ₁ N ∈ rankOneNilpotents 𝕜 X := hφN ▸ smul_rankOneNilp_mem hN hc
      rw [right_triple_rankOneNilp_mem_iff_of_preservesTriple hφ₁_pres hN hN_φ₁,
        hφN, mul_smul_comm, smul_mul_assoc]
      exact ⟨fun hm ↦ by
        have h1 := smul_rankOneNilp_mem hm (inv_ne_zero hc)
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1,
        fun hm ↦ smul_rankOneNilp_mem hm hc⟩)
    (fun N T B _ _ ⟨c, hc, hφN⟩ ⟨v, hv, hφT⟩ hsep ↦ by
      have hcomp1 : φ₁ N * φ₁ T * φ₁ N = (c ^ 2 * v) • (N * B * N) := by
        rw [hφN, hφT, triple_smul_triple]
      have hcomp2 : φ₁ T * φ₁ N * φ₁ T = (v ^ 2 * c) • (B * N * B) := by
        rw [hφN, hφT, triple_smul_triple]
      have hc2v : c ^ 2 * v ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) hv
      have hv2c : v ^ 2 * c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hv) hc
      rcases hφ₁_pres with hasc | hdsc
      · rcases hsep with ⟨ha1, _⟩ | ⟨ha2, _⟩
        · have h1 := hasc N T; rw [hcomp1, operatorAscent_smul hc2v] at h1; exact ha1 h1
        · have h1 := hasc T N; rw [hcomp2, operatorAscent_smul hv2c] at h1; exact ha2 h1
      · rcases hsep with ⟨_, hd1⟩ | ⟨_, hd2⟩
        · have h1 := hdsc N T; rw [hcomp1, operatorDescent_smul hc2v] at h1; exact hd1 h1
        · have h1 := hdsc T N; rw [hcomp2, operatorDescent_smul hv2c] at h1; exact hd2 h1)
  refine ⟨fun T ↦ σ (lam T), fun T ↦ (map_ne_zero_iff σ σ.injective).mpr (hlam T),
    fun T ↦ ContinuousLinearMap.ext fun x ↦ ?_⟩
  have h1 := congrArg A (DFunLike.congr_fun (hφ₁ T) (A.symm x))
  change A (A.symm ((φ T) (A (A.symm x)))) = A (lam T • T (A.symm x)) at h1
  rw [A.apply_symm_apply, A.apply_symm_apply, map_smulₛₗ] at h1
  exact h1

private lemma precomp_mem_rankOneNilpotents_iff {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (J : X ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X))
    (hJ : ∀ x f, J x f = f x)
    {σ : 𝕜 →+* 𝕜} [RingHomInvPair σ σ] [RingHomIsometric σ]
    (A : StrongDual 𝕜 X ≃SL[σ] X) (S : X →L[𝕜] X) :
    A.toContinuousLinearMap.comp ((S.precomp 𝕜).comp A.symm.toContinuousLinearMap) ∈
      rankOneNilpotents 𝕜 X ↔ S ∈ rankOneNilpotents 𝕜 X := by
  have hσ_cont : Continuous σ := (Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, RingHomIsometric.norm_map]).continuous
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · have hpre : S.precomp 𝕜 ∈ rankOneNilpotents 𝕜 (StrongDual 𝕜 X) := by
      obtain ⟨u, g, hu, hg, heq⟩ := (isRankOneOp_iff_exists_rankOneOp _).mp hm.1
      have hgu : g u = 0 := ((rankOneOp_mem_rankOneNilpotents_iff u g).mp (heq ▸ hm)).2.2
      let g' : StrongDual 𝕜 (StrongDual 𝕜 X) :=
        { toFun := fun f ↦ σ (g (A f))
          map_add' := fun f₁ f₂ ↦ by rw [map_add, map_add, map_add]
          map_smul' := fun c f ↦ by
            change σ (g (A (c • f))) = c * σ (g (A f))
            rw [map_smulₛₗ, map_smul, smul_eq_mul, map_mul, RingHomInvPair.comp_apply_eq]
          cont := hσ_cont.comp (g.continuous.comp A.continuous) }
      have heq' : S.precomp 𝕜 = rankOneOp (A.symm u) g' := by
        refine ContinuousLinearMap.ext fun f ↦ ?_
        have h1 := congrArg A.symm (DFunLike.congr_fun heq (A f))
        change A.symm (A ((S.precomp 𝕜) (A.symm (A f)))) = A.symm (g (A f) • u) at h1
        rw [A.symm_apply_apply, A.symm_apply_apply, map_smulₛₗ] at h1
        exact h1
      rw [heq', rankOneOp_mem_rankOneNilpotents_iff]
      refine ⟨(map_ne_zero_iff A.symm A.symm.injective).mpr hu,
        fun h0 ↦ hg (ContinuousLinearMap.ext fun y ↦ ?_), ?_⟩
      · have h1 := DFunLike.congr_fun h0 (A.symm y)
        change σ (g (A (A.symm y))) = 0 at h1
        rw [A.apply_symm_apply] at h1
        exact σ.injective (h1.trans (map_zero σ).symm)
      · change σ (g (A (A.symm u))) = 0
        rw [A.apply_symm_apply, hgu, map_zero]
    obtain ⟨f, Φ, hf, hΦ, hpr⟩ := (isRankOneOp_iff_exists_rankOneOp _).mp hpre.1
    have hΦf : Φ f = 0 := ((rankOneOp_mem_rankOneNilpotents_iff f Φ).mp (hpr ▸ hpre)).2.2
    obtain ⟨x, rfl⟩ := J.surjective Φ
    have hx : x ≠ 0 := fun hx0 ↦ hΦ (by simp [hx0])
    have hfx : f x = 0 := (hJ x f).symm.trans hΦf
    have hS : S = rankOneOp x f := by
      ext y; apply J.injective; ext g
      have h1 := DFunLike.congr_fun (DFunLike.congr_fun hpr g) y
      simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
        rankOneOp_apply, hJ, smul_apply, smul_eq_mul] at h1
      rw [hJ, rankOneOp_apply, map_smul, smul_apply, smul_eq_mul, h1, hJ, mul_comm]
    rw [hS, rankOneOp_mem_rankOneNilpotents_iff]
    exact ⟨hx, hf, hfx⟩
  · obtain ⟨x, f, hx, hf, heq⟩ := (isRankOneOp_iff_exists_rankOneOp _).mp hm.1
    have hfx : f x = 0 := ((rankOneOp_mem_rankOneNilpotents_iff x f).mp (heq ▸ hm)).2.2
    have hpr : S.precomp 𝕜 = rankOneOp f (J x) := by
      rw [heq]; ext g y; simp [rankOneOp_apply, hJ, mul_comm]
    let jx' : StrongDual 𝕜 X :=
      { toFun := fun y ↦ σ ((J x) (A.symm y))
        map_add' := fun y₁ y₂ ↦ by rw [map_add, map_add, map_add]
        map_smul' := fun c y ↦ by
          change σ ((J x) (A.symm (c • y))) = c * σ ((J x) (A.symm y))
          rw [map_smulₛₗ, map_smul, smul_eq_mul, map_mul, RingHomInvPair.comp_apply_eq]
        cont := hσ_cont.comp ((J x).continuous.comp A.symm.continuous) }
    have hconj_eq : A.toContinuousLinearMap.comp
        ((S.precomp 𝕜).comp A.symm.toContinuousLinearMap) = rankOneOp (A f) jx' := by
      ext y
      change A ((S.precomp 𝕜) (A.symm y)) = σ ((J x) (A.symm y)) • A f
      rw [hpr, rankOneOp_apply, map_smulₛₗ]
    rw [hconj_eq, rankOneOp_mem_rankOneNilpotents_iff]
    refine ⟨(map_ne_zero_iff A A.injective).mpr hf,
      fun h0 ↦ ((map_ne_zero_iff J J.injective).mpr hx) (ContinuousLinearMap.ext fun g ↦ ?_), ?_⟩
    · have h1 := DFunLike.congr_fun h0 (A g)
      change σ ((J x) (A.symm (A g))) = 0 at h1
      rw [A.symm_apply_apply] at h1
      exact σ.injective (h1.trans (map_zero σ).symm)
    · change σ ((J x) (A.symm (A f))) = 0
      rw [A.symm_apply_apply, hJ x f, hfx, map_zero]

private lemma theorem_1_infiniteDim_dual_aux {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hX : 3 ≤ Module.rank 𝕜 X)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {φ : (X →L[𝕜] X) → (X →L[𝕜] X)}
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ)
    (hzero : ∀ T : X →L[𝕜] X, φ T = 0 ↔ T = 0)
    (hrk1 : ∀ T : X →L[𝕜] X, IsRankOneOp (φ T) ↔ IsRankOneOp T)
    (hmaps : Set.MapsTo φ (rankOneNilpotents 𝕜 X) (rankOneNilpotents 𝕜 X))
    {σ : 𝕜 →+* 𝕜} [RingHomInvPair σ σ] [RingHomIsometric σ]
    (A : StrongDual 𝕜 X ≃SL[σ] X) (lam₀ : (X →L[𝕜] X) → 𝕜)
    (hlam₀ : ∀ T ∈ rankOneNilpotents 𝕜 X, lam₀ T ≠ 0)
    (hψ : ∀ T ∈ rankOneNilpotents 𝕜 X,
      φ T = lam₀ T • (A.toContinuousLinearMap.comp
        ((T.precomp 𝕜).comp A.symm.toContinuousLinearMap))) :
    ∃ lam : (X →L[𝕜] X) → 𝕜, (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
      ∀ T : X →L[𝕜] X,
        φ T = lam T • (A.toContinuousLinearMap.comp
          ((T.precomp 𝕜).comp A.symm.toContinuousLinearMap)) := by
  let J : X ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 X) :=
    (LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi 𝕜 (E := X))
      hrefl).toContinuousLinearEquiv
  have hJ : ∀ (x : X) (f : StrongDual 𝕜 X), J x f = f x := fun _ _ ↦ rfl
  let preadj : (StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) → (X →L[𝕜] X) := fun U ↦
    J.symm.toContinuousLinearMap.comp ((U.precomp 𝕜).comp J.toContinuousLinearMap)
  have hpreadj_precomp : ∀ T : X →L[𝕜] X, preadj (T.precomp 𝕜) = T := fun T ↦ by
    ext x; apply J.injective; ext f
    change J (preadj (T.precomp 𝕜) x) f = J (T x) f
    simp [preadj, hJ]
  have hprecomp_preadj : ∀ U : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X,
      (preadj U).precomp 𝕜 = U := fun U ↦ by
    ext f x
    change f (J.symm ((U.precomp 𝕜) (J x))) = U f x
    rw [← hJ (J.symm ((U.precomp 𝕜) (J x))) f, J.apply_symm_apply]
    exact hJ x (U f)
  let φ₁ : (X →L[𝕜] X) → (X →L[𝕜] X) := fun T ↦
    preadj (A.symm.toContinuousLinearMap.comp ((φ T).comp A.toContinuousLinearMap))
  have hφ₁_precomp : ∀ T : X →L[𝕜] X,
      (φ₁ T).precomp 𝕜 =
        A.symm.toContinuousLinearMap.comp ((φ T).comp A.toContinuousLinearMap) := fun T ↦
    hprecomp_preadj _
  have hφ₁_zero : ∀ T, φ₁ T = 0 ↔ T = 0 := fun T ↦ by
    rw [← hzero T]
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ by ext x; simp [φ₁, preadj, h0]⟩
    have h1 := hφ₁_precomp T
    have h0' : ((φ₁ T).precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) = 0 := by
      ext f y; simp [h0]
    rw [h0'] at h1
    ext x
    have h2 := DFunLike.congr_fun h1.symm (A.symm x)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      A.apply_symm_apply, zero_apply] at h2 ⊢
    exact A.symm.injective (h2.trans (map_zero A.symm).symm)
  have hfin_iff : ∀ S : X →L[𝕜] X,
      (Module.rank 𝕜 (LinearMap.range (S : Module.End 𝕜 X)) = 1) ↔
      (Module.rank 𝕜 (LinearMap.range ((S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) :
        Module.End 𝕜 (StrongDual 𝕜 X))) = 1) := by
    intro S
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · obtain ⟨x, f, hx, hf, rfl⟩ := (isRankOneOp_iff_exists_rankOneOp S).mp h1
      have hpr : (rankOneOp x f).precomp 𝕜 = rankOneOp f (J x) := by
        ext g y; simp [rankOneOp_apply, hJ, mul_comm]
      rw [hpr]
      exact (isRankOneOp_iff_exists_rankOneOp _).mpr
        ⟨f, J x, hf, (map_ne_zero_iff J J.injective).mpr hx, rfl⟩
    · obtain ⟨f, Φ, hf, hΦ, hpr⟩ := (isRankOneOp_iff_exists_rankOneOp
        (S.precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X)).mp (by rwa [isRankOneOp_def])
      obtain ⟨x, rfl⟩ := J.surjective Φ
      have hx : x ≠ 0 := fun hx0 ↦ hΦ (by simp [hx0])
      have hS : S = rankOneOp x f := by
        rw [← hpreadj_precomp S, hpr]
        ext y; apply J.injective; ext g
        simp [preadj, rankOneOp_apply, hJ, mul_comm]
      rw [hS]
      exact (isRankOneOp_iff_exists_rankOneOp _).mpr ⟨x, f, hx, hf, rfl⟩
  have hφ₁_rk1 : ∀ T, IsRankOneOp (φ₁ T) ↔ IsRankOneOp T := fun T ↦ by
    rw [← hrk1 T, isRankOneOp_def, isRankOneOp_def, hfin_iff (φ₁ T), hφ₁_precomp T]
    have heq : LinearMap.range ((A.symm.toContinuousLinearMap.comp
        ((φ T).comp A.toContinuousLinearMap) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) :
          Module.End 𝕜 (StrongDual 𝕜 X)) =
        (LinearMap.range ((φ T : X →L[𝕜] X) : Module.End 𝕜 X)).map
          A.symm.toLinearEquiv.toLinearMap := by
      ext y; refine ⟨fun ⟨f, hf⟩ ↦ ⟨φ T (A f), ⟨A f, rfl⟩, hf⟩,
        fun ⟨_, ⟨f, rfl⟩, hy⟩ ↦ ⟨A.symm f, by rw [← hy]; simp⟩⟩
    rw [heq, rank_map_semilinearEquiv_eq_one]
  have hmem_dual : ∀ (N T : X →L[𝕜] X), N ∈ rankOneNilpotents 𝕜 X →
      (N * T * N ∈ rankOneNilpotents 𝕜 X ↔ N * φ₁ T * N ∈ rankOneNilpotents 𝕜 X) := by
    intro N T hN
    let M : X →L[𝕜] X :=
      A.toContinuousLinearMap.comp ((N.precomp 𝕜).comp A.symm.toContinuousLinearMap)
    have hMTM : M * φ T * M =
        A.toContinuousLinearMap.comp
          (((N * φ₁ T * N).precomp 𝕜).comp A.symm.toContinuousLinearMap) := by
      ext x
      have hcomp : ((N * φ₁ T * N).precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
          N.precomp 𝕜 * (φ₁ T).precomp 𝕜 * N.precomp 𝕜 := by ext f y; rfl
      rw [hcomp, hφ₁_precomp T]
      simp [M, mul_apply_eq_comp]
    rw [triple_rankOneNilp_mem_iff_of_preservesTriple hpres hN (hmaps hN), hψ N hN,
      smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
    have hscale_iff : (lam₀ N * lam₀ N) • (M * φ T * M) ∈ rankOneNilpotents 𝕜 X ↔
        M * φ T * M ∈ rankOneNilpotents 𝕜 X :=
      ⟨fun hm ↦ by
        have h1 := smul_rankOneNilp_mem hm (inv_ne_zero (mul_ne_zero (hlam₀ N hN) (hlam₀ N hN)))
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (hlam₀ N hN) (hlam₀ N hN)), one_smul] at h1,
        fun hm ↦ smul_rankOneNilp_mem hm (mul_ne_zero (hlam₀ N hN) (hlam₀ N hN))⟩
    rw [hscale_iff, hMTM]
    exact precomp_mem_rankOneNilpotents_iff J hJ A (N * φ₁ T * N)
  have hmem_right_dual : ∀ (N T : X →L[𝕜] X), N ∈ rankOneNilpotents 𝕜 X →
      (T * N * T ∈ rankOneNilpotents 𝕜 X ↔ φ₁ T * N * φ₁ T ∈ rankOneNilpotents 𝕜 X) := by
    intro N T hN
    let M : X →L[𝕜] X :=
      A.toContinuousLinearMap.comp ((N.precomp 𝕜).comp A.symm.toContinuousLinearMap)
    have hTM : φ T * M * φ T =
        A.toContinuousLinearMap.comp
          (((φ₁ T * N * φ₁ T).precomp 𝕜).comp A.symm.toContinuousLinearMap) := by
      ext x
      have hcomp : ((φ₁ T * N * φ₁ T).precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
          (φ₁ T).precomp 𝕜 * N.precomp 𝕜 * (φ₁ T).precomp 𝕜 := by ext f y; rfl
      rw [hcomp, hφ₁_precomp T]
      simp [M, mul_apply_eq_comp]
    rw [right_triple_rankOneNilp_mem_iff_of_preservesTriple hpres hN (hmaps hN), hψ N hN,
      mul_smul_comm, smul_mul_assoc]
    have hscale_iff : lam₀ N • (φ T * M * φ T) ∈ rankOneNilpotents 𝕜 X ↔
        φ T * M * φ T ∈ rankOneNilpotents 𝕜 X :=
      ⟨fun hm ↦ by
        have h1 := smul_rankOneNilp_mem hm (inv_ne_zero (hlam₀ N hN))
        rwa [smul_smul, inv_mul_cancel₀ (hlam₀ N hN), one_smul] at h1,
        fun hm ↦ smul_rankOneNilp_mem hm (hlam₀ N hN)⟩
    rw [hscale_iff, hTM]
    exact precomp_mem_rankOneNilpotents_iff J hJ A (φ₁ T * N * φ₁ T)
  obtain ⟨lam, hlam, hφ₁⟩ := exists_smul_of_triple_and_rayFixing hX hφ₁_zero hφ₁_rk1
    hmem_dual hmem_right_dual
    (fun N T B _ _ ⟨c, hc, hφN⟩ ⟨v, hv, hφT⟩ hsep ↦ by
      have hφN_op : φ N = σ c •
          (A.toContinuousLinearMap.comp ((N.precomp 𝕜).comp A.symm.toContinuousLinearMap)) := by
        ext f; apply A.symm.injective; ext x
        have h1 := DFunLike.congr_fun (DFunLike.congr_fun (hφ₁_precomp N) (A.symm f)) x
        rw [hφN] at h1
        simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, A.apply_symm_apply, smul_apply, map_smulₛₗ,
          RingHomInvPair.comp_apply_eq, RingHom.id_apply, A.symm_apply_apply] at h1 ⊢
        exact h1.symm
      have hφT_op : φ T = σ v •
          (A.toContinuousLinearMap.comp ((B.precomp 𝕜).comp A.symm.toContinuousLinearMap)) := by
        ext f; apply A.symm.injective; ext x
        have h1 := DFunLike.congr_fun (DFunLike.congr_fun (hφ₁_precomp T) (A.symm f)) x
        rw [hφT] at h1
        simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, A.apply_symm_apply, smul_apply, map_smulₛₗ,
          RingHomInvPair.comp_apply_eq, RingHom.id_apply, A.symm_apply_apply] at h1 ⊢
        exact h1.symm
      have hcomp1 : φ N * φ T * φ N = (σ c ^ 2 * σ v) •
          (A.toContinuousLinearMap.comp
            (((N * B * N).precomp 𝕜).comp A.symm.toContinuousLinearMap)) := by
        rw [hφN_op, hφT_op, triple_smul_triple]
        have hpre3 : ((N * B * N).precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
            N.precomp 𝕜 * B.precomp 𝕜 * N.precomp 𝕜 := by ext g y; rfl
        rw [hpre3]; congr 1; ext y
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, A.symm_apply_apply]
      have hcomp2 : φ T * φ N * φ T = (σ v ^ 2 * σ c) •
          (A.toContinuousLinearMap.comp
            (((B * N * B).precomp 𝕜).comp A.symm.toContinuousLinearMap)) := by
        rw [hφN_op, hφT_op, triple_smul_triple]
        have hpre3 : ((B * N * B).precomp 𝕜 : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 X) =
            B.precomp 𝕜 * N.precomp 𝕜 * B.precomp 𝕜 := by ext g y; rfl
        rw [hpre3]; congr 1; ext y
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, A.symm_apply_apply]
      have hc2v : σ c ^ 2 * σ v ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 ((map_ne_zero_iff σ σ.injective).mpr hc))
          ((map_ne_zero_iff σ σ.injective).mpr hv)
      have hv2c : σ v ^ 2 * σ c ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 ((map_ne_zero_iff σ σ.injective).mpr hv))
          ((map_ne_zero_iff σ σ.injective).mpr hc)
      have hfin_NBN : FiniteDimensional 𝕜
          (LinearMap.range ((N * B * N : X →L[𝕜] X) : Module.End 𝕜 X)) := by
        have hle : LinearMap.range ((N * B * N : X →L[𝕜] X) : Module.End 𝕜 X) ≤
            LinearMap.range (N : Module.End 𝕜 X) := by
          rintro _ ⟨y, rfl⟩; exact ⟨B (N y), rfl⟩
        exact Submodule.finiteDimensional_of_le hle
      have hfin_BNB : FiniteDimensional 𝕜
          (LinearMap.range ((B * N * B : X →L[𝕜] X) : Module.End 𝕜 X)) := by
        have hle : LinearMap.range ((B * N * B : X →L[𝕜] X) : Module.End 𝕜 X) ≤
            Submodule.map (B : Module.End 𝕜 X) (LinearMap.range (N : Module.End 𝕜 X)) := by
          rintro _ ⟨y, rfl⟩; exact ⟨N (B y), ⟨B y, rfl⟩, rfl⟩
        exact Submodule.finiteDimensional_of_le hle
      rcases hpres with hasc | hdsc
      · rcases hsep with ⟨ha1, _⟩ | ⟨ha2, _⟩
        · have h1 := hasc N T
          rw [hcomp1, operatorAscent_smul hc2v, operatorAscent_conjSemiCLE A,
            operatorAscent_precomp_eq_operatorDescent hfin_NBN,
            ← operatorAscent_eq_operatorDescent_of_finiteDimensional_range hfin_NBN] at h1
          exact ha1 h1
        · have h1 := hasc T N
          rw [hcomp2, operatorAscent_smul hv2c, operatorAscent_conjSemiCLE A,
            operatorAscent_precomp_eq_operatorDescent hfin_BNB,
            ← operatorAscent_eq_operatorDescent_of_finiteDimensional_range hfin_BNB] at h1
          exact ha2 h1
      · rcases hsep with ⟨_, hd1⟩ | ⟨_, hd2⟩
        · have h1 := hdsc N T
          rw [hcomp1, operatorDescent_smul hc2v, operatorDescent_conjSemiCLE A,
            operatorDescent_precomp_eq_operatorAscent hrefl hfin_NBN,
            operatorAscent_eq_operatorDescent_of_finiteDimensional_range hfin_NBN] at h1
          exact hd1 h1
        · have h1 := hdsc T N
          rw [hcomp2, operatorDescent_smul hv2c, operatorDescent_conjSemiCLE A,
            operatorDescent_precomp_eq_operatorAscent hrefl hfin_BNB,
            operatorAscent_eq_operatorDescent_of_finiteDimensional_range hfin_BNB] at h1
          exact hd2 h1)
  refine ⟨fun T ↦ σ (lam T), fun T ↦ (map_ne_zero_iff σ σ.injective).mpr (hlam T),
    fun T ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  apply A.symm.injective; ext x
  have h1 := DFunLike.congr_fun (DFunLike.congr_fun (hφ₁_precomp T) (A.symm f)) x
  rw [hφ₁ T] at h1
  simp only [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, A.apply_symm_apply, smul_apply, map_smulₛₗ,
    RingHomInvPair.comp_apply_eq, RingHom.id_apply, A.symm_apply_apply] at h1 ⊢
  exact h1.symm

/-- **Theorem 1.1 (infinite-dimensional Banach space case)**:
Let $\mathcal{X}$ be an infinite-dimensional real or complex Banach space, and let
$\phi : \mathcal{B}(\mathcal{X}) \to \mathcal{B}(\mathcal{X})$ be a surjective map preserving
the ascent or descent of triple Jordan products $ABA$. Then either:
1. there exist an invertible bounded linear operator $A : \mathcal{X} \simeq \mathcal{X}$ and
   $\lambda : \mathcal{B}(\mathcal{X}) \to \mathbb{F}^*$ with $\phi(T) = \lambda(T) A T A^{-1}$;
2. there exist an invertible bounded conjugate-linear operator $A : \mathcal{X} \simeq \mathcal{X}$
   and $\lambda : \mathcal{B}(\mathcal{X}) \to \mathbb{F}^*$ with $\phi(T) = \lambda(T) A T A^{-1}$;
3. $\mathcal{X}$ is reflexive and there exist an invertible bounded linear or conjugate-linear
   operator $A : \mathcal{X}^* \simeq \mathcal{X}$ and
   $\lambda : \mathcal{B}(\mathcal{X}) \to \mathbb{F}^*$ with
   $\phi(T) = \lambda(T) A T' A^{-1}$. -/
theorem theorem_1_infiniteDim {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (hinf : ¬ FiniteDimensional 𝕜 X)
    (φ : (X →L[𝕜] X) → (X →L[𝕜] X))
    (hsurj : Function.Surjective φ)
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ) :
    (∃ (A : X ≃L[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
      (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
      ∀ T : X →L[𝕜] X,
        φ T = lam T • (A.toContinuousLinearMap.comp (T.comp A.symm.toContinuousLinearMap))) ∨
    (∃ (A : X ≃L⋆[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
      (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
      ∀ T : X →L[𝕜] X,
        φ T = lam T • (A.toContinuousLinearMap.comp (T.comp A.symm.toContinuousLinearMap))) ∨
    (Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) ∧
      ((∃ (A : StrongDual 𝕜 X ≃L[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
        (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
        ∀ T : X →L[𝕜] X,
          φ T = lam T • (A.toContinuousLinearMap.comp
            ((T.precomp 𝕜).comp A.symm.toContinuousLinearMap))) ∨
       (∃ (A : StrongDual 𝕜 X ≃L⋆[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
        (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
        ∀ T : X →L[𝕜] X,
          φ T = lam T • (A.toContinuousLinearMap.comp
            ((T.precomp 𝕜).comp A.symm.toContinuousLinearMap))))) := by
  have hX : 3 ≤ Module.rank 𝕜 X := three_le_rank_of_not_finiteDimensional hinf
  have hzero := map_eq_zero_iff_of_preservesTriple hX hsurj hpres
  have hrk1 := isRankOneOp_map_iff_of_preservesTriple hX hsurj hpres
  obtain ⟨hmaps, hsurjN⟩ := mapsTo_and_surjOn_rankOneNilpotents hX hsurj hpres
  have hmaps_ins : Set.MapsTo φ (insert 0 (rankOneNilpotents 𝕜 X))
      (insert 0 (rankOneNilpotents 𝕜 X)) := by
    rintro T (rfl | hT)
    · left; exact (hzero 0).mpr rfl
    · right; exact hmaps hT
  have hsurjN_ins : Set.SurjOn φ (insert 0 (rankOneNilpotents 𝕜 X))
      (insert 0 (rankOneNilpotents 𝕜 X)) := by
    rintro S (rfl | hS)
    · exact ⟨0, Set.mem_insert _ _, (hzero 0).mpr rfl⟩
    · obtain ⟨T, hT, hEq⟩ := hsurjN hS
      exact ⟨T, Set.mem_insert_of_mem 0 hT, hEq⟩
  rcases prop_DHB_infiniteDim hinf φ ((hzero 0).mpr rfl) hmaps_ins hsurjN_ins
    (fun M N hM hN ↦ (rankOneNilpotent_dep_and_adj_iff hX hsurj hpres hM hN).1)
    (fun M N hM hN ↦ (rankOneNilpotent_dep_and_adj_iff hX hsurj hpres hM hN).2) with
    ⟨A, lam₀, hlam₀, hψ⟩ | ⟨A, lam₀, hlam₀, hψ⟩ | ⟨hrefl, hdual⟩
  · obtain ⟨lam, hlam, hform⟩ :=
      theorem_1_infiniteDim_direct_aux hX hpres hzero hrk1 A lam₀ hlam₀ hψ
    exact Or.inl ⟨A, lam, hlam, hform⟩
  · obtain ⟨lam, hlam, hform⟩ :=
      theorem_1_infiniteDim_direct_aux hX hpres hzero hrk1 A lam₀ hlam₀ hψ
    exact Or.inr (Or.inl ⟨A, lam, hlam, hform⟩)
  · refine Or.inr (Or.inr ⟨hrefl, ?_⟩)
    rcases hdual with ⟨A, lam₀, hlam₀, hψ⟩ | ⟨A, lam₀, hlam₀, hψ⟩
    · obtain ⟨lam, hlam, hform⟩ :=
        theorem_1_infiniteDim_dual_aux hX hrefl hpres hzero hrk1 hmaps A lam₀ hlam₀ hψ
      exact Or.inl ⟨A, lam, hlam, hform⟩
    · obtain ⟨lam, hlam, hform⟩ :=
        theorem_1_infiniteDim_dual_aux hX hrefl hpres hzero hrk1 hmaps A lam₀ hlam₀ hψ
      exact Or.inr ⟨A, lam, hlam, hform⟩

private noncomputable def matCLMEquiv' (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[𝕜] ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) :=
  Matrix.toLin'.trans LinearMap.toContinuousLinearMap

private lemma matCLMEquiv'_mul {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) 𝕜) :
    matCLMEquiv' 𝕜 n (A * B) = matCLMEquiv' 𝕜 n A * matCLMEquiv' 𝕜 n B := by
  ext v; simp [matCLMEquiv', Matrix.toLin'_mul, mul_apply_eq_comp]

private lemma operatorAscent_matCLMEquiv' {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    operatorAscent (matCLMEquiv' 𝕜 n M) = matrixAscent M := rfl

private lemma operatorDescent_matCLMEquiv' {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜) :
    operatorDescent (matCLMEquiv' 𝕜 n M) = matrixDescent M := rfl

private lemma matrix_rank_map {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    (τ : 𝕜 ≃+* 𝕜) (K : Matrix (Fin n) (Fin n) 𝕜) : (K.map τ).rank = K.rank := by
  have : RingHomInvPair τ.toRingHom τ.symm.toRingHom := ringHomInvPairOfEquiv τ
  have : RingHomInvPair τ.symm.toRingHom τ.toRingHom := ringHomInvPairSymmOfEquiv τ
  let e_dom : (Fin n → 𝕜) ≃ₛₗ[τ.toRingHom] (Fin n → 𝕜) :=
    { toFun := fun v i ↦ τ (v i)
      invFun := fun v i ↦ τ.symm (v i)
      left_inv := fun v ↦ funext fun i ↦ τ.symm_apply_apply (v i)
      right_inv := fun v ↦ funext fun i ↦ τ.apply_symm_apply (v i)
      map_add' := fun u v ↦ funext fun i ↦ map_add τ (u i) (v i)
      map_smul' := fun c u ↦ funext fun i ↦ map_mul τ c (u i) }
  have hrange_eq : LinearMap.range (Matrix.toLin' (K.map τ)) =
      (LinearMap.range (Matrix.toLin' K)).map e_dom.toLinearMap := by
    ext w
    refine ⟨fun ⟨v, hv⟩ ↦ ⟨(Matrix.toLin' K) (e_dom.symm v), ⟨e_dom.symm v, rfl⟩, ?_⟩,
      fun ⟨_, ⟨v, rfl⟩, hw⟩ ↦ ⟨e_dom v, ?_⟩⟩
    · rw [← hv]; ext i
      change τ (∑ j, K i j * τ.symm (v j)) = ∑ j, τ (K i j) * v j
      simp only [map_sum, map_mul, τ.apply_symm_apply]
    · rw [← hw]; ext i
      change ∑ j, τ (K i j) * τ (v j) = τ (∑ j, K i j * v j)
      simp only [map_sum, map_mul]
  let p := LinearMap.range (Matrix.toLin' K)
  have h1 : (K.map τ).rank = Module.finrank 𝕜 (LinearMap.range (Matrix.toLin' (K.map τ))) := rfl
  have h2 : K.rank = Module.finrank 𝕜 p := rfl
  rw [h1, h2, hrange_eq]
  let b := Module.finBasis 𝕜 p
  let b' : Module.Basis (Fin (Module.finrank 𝕜 p)) 𝕜 (p.map e_dom.toLinearMap) :=
    Module.Basis.mk (v := fun i ↦ ⟨e_dom (b i).1, Submodule.mem_map_of_mem (b i).2⟩)
      (by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hc1 : e_dom (∑ i, τ.symm (c i) • (b i).1) = 0 := by
          rw [map_sum]
          have hsum := congrArg Subtype.val hc
          simp_rw [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at hsum
          simp_rw [map_smulₛₗ, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
            τ.apply_symm_apply]
          exact hsum
        have hsub : (∑ i, τ.symm (c i) • b i) = 0 := by
          apply Subtype.ext
          rw [Submodule.coe_sum]; simp only [SetLike.val_smul, ZeroMemClass.coe_zero]
          exact e_dom.injective (hc1.trans (map_zero e_dom).symm)
        have hli := Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ τ.symm (c i))
          hsub
        intro i; exact τ.symm.injective ((hli i).trans (map_zero τ.symm).symm))
      (by
        rintro ⟨w, ⟨y, hy, rfl⟩⟩ _
        have hrepr := b.sum_repr ⟨y, hy⟩
        have hy_eq : y = ∑ i, b.repr ⟨y, hy⟩ i • (b i).1 := by
          simpa only [Submodule.coe_sum, SetLike.val_smul] using (congrArg Subtype.val hrepr).symm
        have hw_eq : (⟨e_dom y, Submodule.mem_map_of_mem hy⟩ : p.map e_dom.toLinearMap) =
            ∑ i, τ (b.repr ⟨y, hy⟩ i) • ⟨e_dom (b i).1, Submodule.mem_map_of_mem (b i).2⟩ := by
          apply Subtype.ext
          change e_dom y = ↑(∑ i, τ (b.repr ⟨y, hy⟩ i) •
            (⟨e_dom (b i).1, Submodule.mem_map_of_mem (b i).2⟩ : p.map e_dom.toLinearMap))
          conv_lhs => rw [hy_eq]
          rw [map_sum, Submodule.coe_sum]
          simp only [SetLike.val_smul, map_smulₛₗ]; rfl
        have hmem : (⟨e_dom y, Submodule.mem_map_of_mem hy⟩ : p.map e_dom.toLinearMap) ∈
            Submodule.span 𝕜
              (Set.range fun i ↦ ⟨e_dom (b i).1, Submodule.mem_map_of_mem (b i).2⟩) := by
          rw [hw_eq]
          exact Submodule.sum_mem _ fun i _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        exact hmem)
  exact (Module.finrank_eq_card_basis b').trans (Fintype.card_fin _)

private lemma matrix_rank_conj {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A) (M : Matrix (Fin n) (Fin n) 𝕜) :
    (A⁻¹ * M * A).rank = M.rank := by
  have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hinv_r : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
  have hle1 : (A⁻¹ * M * A).rank ≤ M.rank :=
    (Matrix.rank_mul_le_left (A⁻¹ * M) A).trans (Matrix.rank_mul_le_right A⁻¹ M)
  have hM_eq : M = A * (A⁻¹ * M * A) * A⁻¹ := by
    calc M = (A * A⁻¹) * M * (A * A⁻¹) := by simp only [hinv_r, Matrix.one_mul, Matrix.mul_one]
      _ = A * (A⁻¹ * M * A) * A⁻¹ := by simp only [mul_assoc]
  have hle2 : M.rank ≤ (A⁻¹ * M * A).rank := by
    conv_lhs => rw [hM_eq]
    exact (Matrix.rank_mul_le_left (A * (A⁻¹ * M * A)) A⁻¹).trans
      (Matrix.rank_mul_le_right A (A⁻¹ * M * A))
  exact le_antisymm hle1 hle2

private lemma matrix_triple_conj {𝕜 : Type*} [Field 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : IsUnit A)
    (X Y Z : Matrix (Fin n) (Fin n) 𝕜) :
    (A⁻¹ * X * A) * (A⁻¹ * Y * A) * (A⁻¹ * Z * A) = A⁻¹ * (X * Y * Z) * A := by
  have hinv_r : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)
  calc (A⁻¹ * X * A) * (A⁻¹ * Y * A) * (A⁻¹ * Z * A)
      = A⁻¹ * X * (A * A⁻¹) * Y * (A * A⁻¹) * Z * A := by simp only [mul_assoc]
    _ = A⁻¹ * (X * Y * Z) * A := by simp only [hinv_r, Matrix.mul_one, mul_assoc]

/-- **Theorem 1.1 (finite-dimensional $n \times n$ matrix form, `\eqref{eq:1000}`,
`\eqref{eq:2000}`)**:
For $n \ge 3$ and $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, every surjective map
$\phi : M_n(\mathbb{F}) \to M_n(\mathbb{F})$ preserving the ascent or descent of triple Jordan
products $ABA$ has either the form $\phi(T) = \lambda(T) A \tau(T) A^{-1}$ or
$\phi(T) = \lambda(T) A \tau(T)^{\mathrm{tr}} A^{-1}$ for an invertible matrix
$A \in M_n(\mathbb{F})$, a field automorphism $\tau : \mathbb{F} \simeq+* \mathbb{F}$, and a map
$\lambda : M_n(\mathbb{F}) \to \mathbb{F}^*$. -/
theorem theorem_1_matrix {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (hn : 3 ≤ n)
    (φ : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜)
    (hsurj : Function.Surjective φ)
    (hpres : PreservesTripleMatAscent φ ∨ PreservesTripleMatDescent φ) :
    (∃ (A : Matrix (Fin n) (Fin n) 𝕜) (τ : 𝕜 ≃+* 𝕜)
      (lam : Matrix (Fin n) (Fin n) 𝕜 → 𝕜),
      IsUnit A ∧ (∀ T : Matrix (Fin n) (Fin n) 𝕜, lam T ≠ 0) ∧
      ∀ T : Matrix (Fin n) (Fin n) 𝕜, φ T = lam T • (A * T.map τ * A⁻¹)) ∨
    (∃ (A : Matrix (Fin n) (Fin n) 𝕜) (τ : 𝕜 ≃+* 𝕜)
      (lam : Matrix (Fin n) (Fin n) 𝕜 → 𝕜),
      IsUnit A ∧ (∀ T : Matrix (Fin n) (Fin n) 𝕜, lam T ≠ 0) ∧
      ∀ T : Matrix (Fin n) (Fin n) 𝕜, φ T = lam T • (A * (T.map τ).transpose * A⁻¹)) := by
  let E := matCLMEquiv' 𝕜 n
  let φ_op : ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) → ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) :=
    fun T ↦ E (φ (E.symm T))
  have hX : 3 ≤ Module.rank 𝕜 (Fin n → 𝕜) := by
    rw [rank_fun', Fintype.card_fin]; exact_mod_cast hn
  have hsurj_op : Function.Surjective φ_op := fun S ↦ by
    obtain ⟨M, hM⟩ := hsurj (E.symm S)
    exact ⟨E M, by simp [φ_op, hM]⟩
  have hpres_op : PreservesTripleAscent φ_op ∨ PreservesTripleDescent φ_op := by
    rcases hpres with hasc | hdsc
    · left; intro T S
      have h1 : T * S * T = E (E.symm T * E.symm S * E.symm T) := by
        rw [matCLMEquiv'_mul, matCLMEquiv'_mul, E.apply_symm_apply, E.apply_symm_apply]
      have h2 : φ_op T * φ_op S * φ_op T = E (φ (E.symm T) * φ (E.symm S) * φ (E.symm T)) := by
        dsimp only [φ_op]; rw [matCLMEquiv'_mul, matCLMEquiv'_mul]
      rw [h1, h2, operatorAscent_matCLMEquiv', operatorAscent_matCLMEquiv', hasc]
    · right; intro T S
      have h1 : T * S * T = E (E.symm T * E.symm S * E.symm T) := by
        rw [matCLMEquiv'_mul, matCLMEquiv'_mul, E.apply_symm_apply, E.apply_symm_apply]
      have h2 : φ_op T * φ_op S * φ_op T = E (φ (E.symm T) * φ (E.symm S) * φ (E.symm T)) := by
        dsimp only [φ_op]; rw [matCLMEquiv'_mul, matCLMEquiv'_mul]
      rw [h1, h2, operatorDescent_matCLMEquiv', operatorDescent_matCLMEquiv', hdsc]
  have hzero_op := map_eq_zero_iff_of_preservesTriple hX hsurj_op hpres_op
  have hrk1_op := isRankOneOp_map_iff_of_preservesTriple hX hsurj_op hpres_op
  obtain ⟨hmaps_op, hsurjN_op⟩ := mapsTo_and_surjOn_rankOneNilpotents hX hsurj_op hpres_op
  have hmem_mat : ∀ M : Matrix (Fin n) (Fin n) 𝕜,
      IsRankOneNilpMat M ↔ E M ∈ rankOneNilpotents 𝕜 (Fin n → 𝕜) := by
    intro M
    rw [isRankOneNilpMat_iff, mem_rankOneNilpotents_iff, isRankOneOp_def]
    have hpow : ∀ m : ℕ, (E M) ^ m = E (M ^ m) := fun m ↦ by
      induction m with
      | zero => ext v; simp [E, matCLMEquiv']
      | succ m ihm => rw [pow_succ, pow_succ, ihm, matCLMEquiv'_mul]
    refine and_congr ?_ ?_
    · have hlin : ((E M : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) : Module.End 𝕜 (Fin n → 𝕜)) =
          Matrix.toLin' M := rfl
      rw [hlin, ← Module.finrank_eq_rank, Nat.cast_eq_one (R := Cardinal)]; rfl
    · refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hpow, hk, map_zero]⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, E.injective (by rw [← hpow, hk, map_zero])⟩⟩
  have hψ0_mat : φ 0 = 0 := by
    have h1 : φ_op 0 = 0 := (hzero_op 0).mpr rfl
    have h2 : E (φ 0) = E 0 := by simpa [φ_op] using h1
    exact E.injective h2
  have hli_iff : ∀ M N : Matrix (Fin n) (Fin n) 𝕜,
      LinearIndependent 𝕜 ![M, N] ↔ LinearIndependent 𝕜 ![E M, E N] := fun M N ↦ by
    rw [show ![E M, E N] = E.toLinearMap ∘ ![M, N] by ext i; fin_cases i <;> rfl]
    exact (E.toLinearMap.linearIndependent_iff E.ker).symm
  have hrk_mat : ∀ M : Matrix (Fin n) (Fin n) 𝕜, IsRankOneOp (E M) ↔ M.rank = 1 := fun M ↦ by
    rw [isRankOneOp_def]
    have hlin : ((E M : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) : Module.End 𝕜 (Fin n → 𝕜)) =
        Matrix.toLin' M := rfl
    rw [hlin, ← Module.finrank_eq_rank, Nat.cast_eq_one (R := Cardinal)]; rfl
  rcases prop_DHB_matrix hn φ hψ0_mat
    (by
      rintro M (rfl | hM)
      · left; exact hψ0_mat
      · right; exact (hmem_mat (φ M)).mpr (by
          have h1 := hmaps_op ((hmem_mat M).mp hM)
          simpa [φ_op] using h1))
    (by
      rintro S (rfl | hS)
      · exact ⟨0, Set.mem_insert _ _, hψ0_mat⟩
      · obtain ⟨T, hT, hφT⟩ := hsurjN_op ((hmem_mat S).mp hS)
        refine ⟨E.symm T, Set.mem_insert_of_mem 0 ((hmem_mat _).mpr (by simpa using hT)), ?_⟩
        apply E.injective
        have h1 : φ_op T = E S := hφT
        simpa [φ_op] using h1)
    (fun M N hM hN ↦ by
      have h1 := (rankOneNilpotent_dep_and_adj_iff hX hsurj_op hpres_op
        ((hmem_mat M).mp hM) ((hmem_mat N).mp hN)).1
      rwa [← hli_iff, ← hli_iff, show E.symm (E M) = M from E.symm_apply_apply M,
        show E.symm (E N) = N from E.symm_apply_apply N] at h1)
    (fun M N hM hN ↦ by
      have h1 := (rankOneNilpotent_dep_and_adj_iff hX hsurj_op hpres_op
        ((hmem_mat M).mp hM) ((hmem_mat N).mp hN)).2
      dsimp only [φ_op] at h1
      rw [E.symm_apply_apply, E.symm_apply_apply] at h1
      simpa [E, matCLMEquiv'] using h1) with
    ⟨A, τ, lam₀, hA, hlam₀, hψ⟩ | ⟨A, τ, lam₀, hA, hlam₀, hψ⟩
  · let φ₁_mat : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜 := fun T ↦
      (A⁻¹ * φ T * A).map τ.symm
    let φ₁ : ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) → ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) := fun T ↦
      E (φ₁_mat (E.symm T))
    have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
    have hinv_l : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_det
    have hinv_r : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
    have hAinv : IsUnit A⁻¹ := isUnit_iff_exists_inv.mpr ⟨A, hinv_l⟩
    have hAinv2 : (A⁻¹)⁻¹ = A := Matrix.inv_eq_right_inv hinv_l
    have hφ₁_mat_pres : PreservesTripleMatAscent φ₁_mat ∨ PreservesTripleMatDescent φ₁_mat := by
      rcases hpres with hasc | hdsc
      · left; intro M K
        have hcomp : φ₁_mat M * φ₁_mat K * φ₁_mat M =
            (A⁻¹ * (φ M * φ K * φ M) * A).map τ.symm := by
          dsimp only [φ₁_mat]; rw [← Matrix.map_mul, ← Matrix.map_mul, matrix_triple_conj hA]
        have hconj := matrixAscent_conj hAinv (φ M * φ K * φ M)
        rw [hAinv2] at hconj
        rw [hcomp, matrixAscent_map, hconj, hasc]
      · right; intro M K
        have hcomp : φ₁_mat M * φ₁_mat K * φ₁_mat M =
            (A⁻¹ * (φ M * φ K * φ M) * A).map τ.symm := by
          dsimp only [φ₁_mat]; rw [← Matrix.map_mul, ← Matrix.map_mul, matrix_triple_conj hA]
        have hconj := matrixDescent_conj hAinv (φ M * φ K * φ M)
        rw [hAinv2] at hconj
        rw [hcomp, matrixDescent_map, hconj, hdsc]
    have hφ₁_pres : PreservesTripleAscent φ₁ ∨ PreservesTripleDescent φ₁ := by
      rcases hφ₁_mat_pres with hasc | hdsc
      · left; intro T S
        have h1 : T * S * T = E (E.symm T * E.symm S * E.symm T) := by
          rw [matCLMEquiv'_mul, matCLMEquiv'_mul, E.apply_symm_apply, E.apply_symm_apply]
        have h2 : φ₁ T * φ₁ S * φ₁ T =
            E (φ₁_mat (E.symm T) * φ₁_mat (E.symm S) * φ₁_mat (E.symm T)) := by
          dsimp only [φ₁]; rw [matCLMEquiv'_mul, matCLMEquiv'_mul]
        rw [h1, h2, operatorAscent_matCLMEquiv', operatorAscent_matCLMEquiv', hasc]
      · right; intro T S
        have h1 : T * S * T = E (E.symm T * E.symm S * E.symm T) := by
          rw [matCLMEquiv'_mul, matCLMEquiv'_mul, E.apply_symm_apply, E.apply_symm_apply]
        have h2 : φ₁ T * φ₁ S * φ₁ T =
            E (φ₁_mat (E.symm T) * φ₁_mat (E.symm S) * φ₁_mat (E.symm T)) := by
          dsimp only [φ₁]; rw [matCLMEquiv'_mul, matCLMEquiv'_mul]
        rw [h1, h2, operatorDescent_matCLMEquiv', operatorDescent_matCLMEquiv', hdsc]
    have hφ₁_mat_zero : ∀ M : Matrix (Fin n) (Fin n) 𝕜, φ₁_mat M = 0 ↔ M = 0 := fun M ↦ by
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [φ₁_mat, h0, hψ0_mat]⟩
      have h1 : A⁻¹ * φ M * A = 0 := by
        ext i j; have h2 := congrFun (congrFun h0 i) j
        simp only [φ₁_mat, Matrix.map_apply, Matrix.zero_apply] at h2
        exact τ.symm.injective (h2.trans (map_zero τ.symm).symm)
      have hφM : φ M = 0 := by
        calc φ M = (A * A⁻¹) * φ M * (A * A⁻¹) := by
              simp only [hinv_r, Matrix.one_mul, Matrix.mul_one]
          _ = A * (A⁻¹ * φ M * A) * A⁻¹ := by simp only [mul_assoc]
          _ = 0 := by rw [h1, mul_zero, zero_mul]
      have h3 : φ_op (E M) = 0 := by simp [φ_op, hφM]
      exact E.injective (((hzero_op (E M)).mp h3).trans (map_zero E).symm)
    have hφ₁_zero : ∀ T, φ₁ T = 0 ↔ T = 0 := fun T ↦ by
      refine ⟨fun h0 ↦ E.symm.injective
          ((hφ₁_mat_zero _).mp (E.injective (by simpa [φ₁] using h0))),
        fun h0 ↦ by simp [φ₁, h0, (hφ₁_mat_zero 0).mpr rfl]⟩
    have hφ₁_rk1 : ∀ T, IsRankOneOp (φ₁ T) ↔ IsRankOneOp T := fun T ↦ by
      rw [show φ₁ T = E (φ₁_mat (E.symm T)) from rfl, hrk_mat]
      conv_rhs => rw [← E.apply_symm_apply T, hrk_mat]
      have hφM_rk : (φ (E.symm T)).rank = 1 ↔ (E.symm T).rank = 1 := by
        have h1 : IsRankOneOp (E (φ (E.symm T))) ↔ IsRankOneOp (E (E.symm T)) := by
          convert hrk1_op T using 2; exact E.apply_symm_apply T
        rwa [hrk_mat, hrk_mat] at h1
      rw [← hφM_rk, show φ₁_mat (E.symm T) = (A⁻¹ * φ (E.symm T) * A).map τ.symm from rfl,
        matrix_rank_map, matrix_rank_conj hA]
    have hφ₁_ray : ∀ N ∈ rankOneNilpotents 𝕜 (Fin n → 𝕜), ∃ c : 𝕜, c ≠ 0 ∧ φ₁ N = c • N := by
      intro N hN
      have hM : IsRankOneNilpMat (E.symm N) := (hmem_mat _).mpr (by simpa using hN)
      refine ⟨τ.symm (lam₀ (E.symm N)),
        (map_ne_zero_iff τ.symm τ.symm.injective).mpr (hlam₀ _ hM), ?_⟩
      have h1 : φ₁_mat (E.symm N) = τ.symm (lam₀ (E.symm N)) • E.symm N := by
        calc φ₁_mat (E.symm N)
            = (lam₀ (E.symm N) • ((A⁻¹ * A) * (E.symm N).map τ * (A⁻¹ * A))).map τ.symm := by
              dsimp only [φ₁_mat]
              rw [hψ (E.symm N) hM]
              simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
          _ = (lam₀ (E.symm N) • (E.symm N).map τ).map τ.symm := by
              rw [hinv_l, Matrix.one_mul, Matrix.mul_one]
          _ = τ.symm (lam₀ (E.symm N)) • E.symm N := by ext i j; simp
      simp only [φ₁, h1, map_smul, E.apply_symm_apply]
    obtain ⟨lam, hlam, hφ₁⟩ := exists_smul_of_triple_and_rayFixing hX hφ₁_zero hφ₁_rk1
      (fun N T hN ↦ by
        obtain ⟨c, hc, hφN⟩ := hφ₁_ray N hN
        have hN_φ₁ : φ₁ N ∈ rankOneNilpotents 𝕜 (Fin n → 𝕜) := hφN ▸ smul_rankOneNilp_mem hN hc
        rw [triple_rankOneNilp_mem_iff_of_preservesTriple hφ₁_pres hN hN_φ₁,
          hφN, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
        exact ⟨fun hm ↦ by
          have h1 := smul_rankOneNilp_mem hm (inv_ne_zero (mul_ne_zero hc hc))
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hc), one_smul] at h1,
          fun hm ↦ smul_rankOneNilp_mem hm (mul_ne_zero hc hc)⟩)
      (fun N T hN ↦ by
        obtain ⟨c, hc, hφN⟩ := hφ₁_ray N hN
        have hN_φ₁ : φ₁ N ∈ rankOneNilpotents 𝕜 (Fin n → 𝕜) := hφN ▸ smul_rankOneNilp_mem hN hc
        rw [right_triple_rankOneNilp_mem_iff_of_preservesTriple hφ₁_pres hN hN_φ₁,
          hφN, mul_smul_comm, smul_mul_assoc]
        exact ⟨fun hm ↦ by
          have h1 := smul_rankOneNilp_mem hm (inv_ne_zero hc)
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1,
          fun hm ↦ smul_rankOneNilp_mem hm hc⟩)
      (fun N T B _ _ ⟨c, hc, hφN⟩ ⟨v, hv, hφT⟩ hsep ↦ by
        have hcomp1 : φ₁ N * φ₁ T * φ₁ N = (c ^ 2 * v) • (N * B * N) := by
          rw [hφN, hφT, triple_smul_triple]
        have hcomp2 : φ₁ T * φ₁ N * φ₁ T = (v ^ 2 * c) • (B * N * B) := by
          rw [hφN, hφT, triple_smul_triple]
        have hc2v : c ^ 2 * v ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) hv
        have hv2c : v ^ 2 * c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hv) hc
        rcases hφ₁_pres with hasc | hdsc
        · rcases hsep with ⟨ha1, _⟩ | ⟨ha2, _⟩
          · have h1 := hasc N T; rw [hcomp1, operatorAscent_smul hc2v] at h1; exact ha1 h1
          · have h1 := hasc T N; rw [hcomp2, operatorAscent_smul hv2c] at h1; exact ha2 h1
        · rcases hsep with ⟨_, hd1⟩ | ⟨_, hd2⟩
          · have h1 := hdsc N T; rw [hcomp1, operatorDescent_smul hc2v] at h1; exact hd1 h1
          · have h1 := hdsc T N; rw [hcomp2, operatorDescent_smul hv2c] at h1; exact hd2 h1)
    refine Or.inl ⟨A, τ, fun T ↦ τ (lam (E T)), hA,
      fun T ↦ (map_ne_zero_iff τ τ.injective).mpr (hlam (E T)), fun T ↦ ?_⟩
    have h1 := hφ₁ (E T)
    dsimp only [φ₁] at h1
    rw [E.symm_apply_apply, ← map_smul] at h1
    have h2 : (A⁻¹ * φ T * A).map τ.symm = lam (E T) • T := E.injective h1
    have h3 : A⁻¹ * φ T * A = τ (lam (E T)) • T.map τ := by
      ext i j; have h4 := congrArg τ (congrFun (congrFun h2 i) j)
      simp only [Matrix.map_apply, τ.apply_symm_apply, Matrix.smul_apply,
        smul_eq_mul, map_mul] at h4
      exact h4
    calc φ T = (A * A⁻¹) * φ T * (A * A⁻¹) := by
          simp only [hinv_r, Matrix.one_mul, Matrix.mul_one]
      _ = A * (A⁻¹ * φ T * A) * A⁻¹ := by simp only [mul_assoc]
      _ = A * (τ (lam (E T)) • T.map τ) * A⁻¹ := by rw [h3]
      _ = τ (lam (E T)) • (A * T.map τ * A⁻¹) := by rw [Matrix.mul_smul, Matrix.smul_mul]
  · let φ₁_mat : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜 := fun T ↦
      ((A⁻¹ * φ T * A).transpose).map τ.symm
    let φ₁ : ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) → ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜)) := fun T ↦
      E (φ₁_mat (E.symm T))
    have hA_det : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
    have hinv_l : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_det
    have hinv_r : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
    have hAinv : IsUnit A⁻¹ := isUnit_iff_exists_inv.mpr ⟨A, hinv_l⟩
    have hAinv2 : (A⁻¹)⁻¹ = A := Matrix.inv_eq_right_inv hinv_l
    have hφ₁_mat_pres : PreservesTripleMatAscent φ₁_mat ∨ PreservesTripleMatDescent φ₁_mat := by
      rcases hpres with hasc | hdsc
      · left; intro M K
        have hcomp : φ₁_mat M * φ₁_mat K * φ₁_mat M =
            ((A⁻¹ * (φ M * φ K * φ M) * A).transpose).map τ.symm := by
          dsimp only [φ₁_mat]
          rw [← Matrix.map_mul, ← Matrix.map_mul,
            mul_assoc (A⁻¹ * φ M * A).transpose,
            ← Matrix.transpose_mul, ← Matrix.transpose_mul, matrix_triple_conj hA]
        have hconj := matrixAscent_conj hAinv (φ M * φ K * φ M)
        rw [hAinv2] at hconj
        rw [hcomp, matrixAscent_map, matrixAscent_transpose, hconj, hasc]
      · right; intro M K
        have hcomp : φ₁_mat M * φ₁_mat K * φ₁_mat M =
            ((A⁻¹ * (φ M * φ K * φ M) * A).transpose).map τ.symm := by
          dsimp only [φ₁_mat]
          rw [← Matrix.map_mul, ← Matrix.map_mul,
            mul_assoc (A⁻¹ * φ M * A).transpose,
            ← Matrix.transpose_mul, ← Matrix.transpose_mul, matrix_triple_conj hA]
        have hconj := matrixDescent_conj hAinv (φ M * φ K * φ M)
        rw [hAinv2] at hconj
        rw [hcomp, matrixDescent_map, matrixDescent_transpose, hconj, hdsc]
    have hφ₁_pres : PreservesTripleAscent φ₁ ∨ PreservesTripleDescent φ₁ := by
      rcases hφ₁_mat_pres with hasc | hdsc
      · left; intro T S
        have h1 : T * S * T = E (E.symm T * E.symm S * E.symm T) := by
          rw [matCLMEquiv'_mul, matCLMEquiv'_mul, E.apply_symm_apply, E.apply_symm_apply]
        have h2 : φ₁ T * φ₁ S * φ₁ T =
            E (φ₁_mat (E.symm T) * φ₁_mat (E.symm S) * φ₁_mat (E.symm T)) := by
          dsimp only [φ₁]; rw [matCLMEquiv'_mul, matCLMEquiv'_mul]
        rw [h1, h2, operatorAscent_matCLMEquiv', operatorAscent_matCLMEquiv', hasc]
      · right; intro T S
        have h1 : T * S * T = E (E.symm T * E.symm S * E.symm T) := by
          rw [matCLMEquiv'_mul, matCLMEquiv'_mul, E.apply_symm_apply, E.apply_symm_apply]
        have h2 : φ₁ T * φ₁ S * φ₁ T =
            E (φ₁_mat (E.symm T) * φ₁_mat (E.symm S) * φ₁_mat (E.symm T)) := by
          dsimp only [φ₁]; rw [matCLMEquiv'_mul, matCLMEquiv'_mul]
        rw [h1, h2, operatorDescent_matCLMEquiv', operatorDescent_matCLMEquiv', hdsc]
    have hφ₁_mat_zero : ∀ M : Matrix (Fin n) (Fin n) 𝕜, φ₁_mat M = 0 ↔ M = 0 := fun M ↦ by
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [φ₁_mat, h0, hψ0_mat]⟩
      have h1 : A⁻¹ * φ M * A = 0 := by
        ext i j; have h2 := congrFun (congrFun h0 j) i
        simp only [φ₁_mat, Matrix.map_apply, Matrix.transpose_apply, Matrix.zero_apply] at h2
        exact τ.symm.injective (h2.trans (map_zero τ.symm).symm)
      have hφM : φ M = 0 := by
        calc φ M = (A * A⁻¹) * φ M * (A * A⁻¹) := by
              simp only [hinv_r, Matrix.one_mul, Matrix.mul_one]
          _ = A * (A⁻¹ * φ M * A) * A⁻¹ := by simp only [mul_assoc]
          _ = 0 := by rw [h1, mul_zero, zero_mul]
      have h3 : φ_op (E M) = 0 := by simp [φ_op, hφM]
      exact E.injective (((hzero_op (E M)).mp h3).trans (map_zero E).symm)
    have hφ₁_zero : ∀ T, φ₁ T = 0 ↔ T = 0 := fun T ↦ by
      refine ⟨fun h0 ↦ E.symm.injective
          ((hφ₁_mat_zero _).mp (E.injective (by simpa [φ₁] using h0))),
        fun h0 ↦ by simp [φ₁, h0, (hφ₁_mat_zero 0).mpr rfl]⟩
    have hφ₁_rk1 : ∀ T, IsRankOneOp (φ₁ T) ↔ IsRankOneOp T := fun T ↦ by
      rw [show φ₁ T = E (φ₁_mat (E.symm T)) from rfl, hrk_mat]
      conv_rhs => rw [← E.apply_symm_apply T, hrk_mat]
      have hφM_rk : (φ (E.symm T)).rank = 1 ↔ (E.symm T).rank = 1 := by
        have h1 : IsRankOneOp (E (φ (E.symm T))) ↔ IsRankOneOp (E (E.symm T)) := by
          convert hrk1_op T using 2; exact E.apply_symm_apply T
        rwa [hrk_mat, hrk_mat] at h1
      rw [← hφM_rk,
        show φ₁_mat (E.symm T) = ((A⁻¹ * φ (E.symm T) * A).transpose).map τ.symm from rfl,
        matrix_rank_map, Matrix.rank_transpose, matrix_rank_conj hA]
    have hφ₁_ray : ∀ N ∈ rankOneNilpotents 𝕜 (Fin n → 𝕜), ∃ c : 𝕜, c ≠ 0 ∧ φ₁ N = c • N := by
      intro N hN
      have hM : IsRankOneNilpMat (E.symm N) := (hmem_mat _).mpr (by simpa using hN)
      refine ⟨τ.symm (lam₀ (E.symm N)),
        (map_ne_zero_iff τ.symm τ.symm.injective).mpr (hlam₀ _ hM), ?_⟩
      have h1 : φ₁_mat (E.symm N) = τ.symm (lam₀ (E.symm N)) • E.symm N := by
        calc φ₁_mat (E.symm N)
            = ((lam₀ (E.symm N) •
                ((A⁻¹ * A) * ((E.symm N).map τ).transpose * (A⁻¹ * A))).transpose).map τ.symm := by
              dsimp only [φ₁_mat]
              rw [hψ (E.symm N) hM]
              simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
          _ = ((lam₀ (E.symm N) • ((E.symm N).map τ).transpose).transpose).map τ.symm := by
              rw [hinv_l, Matrix.one_mul, Matrix.mul_one]
          _ = τ.symm (lam₀ (E.symm N)) • E.symm N := by ext i j; simp
      simp only [φ₁, h1, map_smul, E.apply_symm_apply]
    obtain ⟨lam, hlam, hφ₁⟩ := exists_smul_of_triple_and_rayFixing hX hφ₁_zero hφ₁_rk1
      (fun N T hN ↦ by
        obtain ⟨c, hc, hφN⟩ := hφ₁_ray N hN
        have hN_φ₁ : φ₁ N ∈ rankOneNilpotents 𝕜 (Fin n → 𝕜) := hφN ▸ smul_rankOneNilp_mem hN hc
        rw [triple_rankOneNilp_mem_iff_of_preservesTriple hφ₁_pres hN hN_φ₁,
          hφN, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
        exact ⟨fun hm ↦ by
          have h1 := smul_rankOneNilp_mem hm (inv_ne_zero (mul_ne_zero hc hc))
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hc hc), one_smul] at h1,
          fun hm ↦ smul_rankOneNilp_mem hm (mul_ne_zero hc hc)⟩)
      (fun N T hN ↦ by
        obtain ⟨c, hc, hφN⟩ := hφ₁_ray N hN
        have hN_φ₁ : φ₁ N ∈ rankOneNilpotents 𝕜 (Fin n → 𝕜) := hφN ▸ smul_rankOneNilp_mem hN hc
        rw [right_triple_rankOneNilp_mem_iff_of_preservesTriple hφ₁_pres hN hN_φ₁,
          hφN, mul_smul_comm, smul_mul_assoc]
        exact ⟨fun hm ↦ by
          have h1 := smul_rankOneNilp_mem hm (inv_ne_zero hc)
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h1,
          fun hm ↦ smul_rankOneNilp_mem hm hc⟩)
      (fun N T B _ _ ⟨c, hc, hφN⟩ ⟨v, hv, hφT⟩ hsep ↦ by
        have hcomp1 : φ₁ N * φ₁ T * φ₁ N = (c ^ 2 * v) • (N * B * N) := by
          rw [hφN, hφT, triple_smul_triple]
        have hcomp2 : φ₁ T * φ₁ N * φ₁ T = (v ^ 2 * c) • (B * N * B) := by
          rw [hφN, hφT, triple_smul_triple]
        have hc2v : c ^ 2 * v ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc) hv
        have hv2c : v ^ 2 * c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hv) hc
        rcases hφ₁_pres with hasc | hdsc
        · rcases hsep with ⟨ha1, _⟩ | ⟨ha2, _⟩
          · have h1 := hasc N T; rw [hcomp1, operatorAscent_smul hc2v] at h1; exact ha1 h1
          · have h1 := hasc T N; rw [hcomp2, operatorAscent_smul hv2c] at h1; exact ha2 h1
        · rcases hsep with ⟨_, hd1⟩ | ⟨_, hd2⟩
          · have h1 := hdsc N T; rw [hcomp1, operatorDescent_smul hc2v] at h1; exact hd1 h1
          · have h1 := hdsc T N; rw [hcomp2, operatorDescent_smul hv2c] at h1; exact hd2 h1)
    refine Or.inr ⟨A, τ, fun T ↦ τ (lam (E T)), hA,
      fun T ↦ (map_ne_zero_iff τ τ.injective).mpr (hlam (E T)), fun T ↦ ?_⟩
    have h1 := hφ₁ (E T)
    dsimp only [φ₁] at h1
    rw [E.symm_apply_apply, ← map_smul] at h1
    have h2 : ((A⁻¹ * φ T * A).transpose).map τ.symm = lam (E T) • T := E.injective h1
    have h3 : A⁻¹ * φ T * A = τ (lam (E T)) • (T.map τ).transpose := by
      ext i j; have h4 := congrArg τ (congrFun (congrFun h2 j) i)
      simp only [Matrix.map_apply, Matrix.transpose_apply, τ.apply_symm_apply,
        Matrix.smul_apply, smul_eq_mul, map_mul] at h4
      exact h4
    calc φ T = (A * A⁻¹) * φ T * (A * A⁻¹) := by
          simp only [hinv_r, Matrix.one_mul, Matrix.mul_one]
      _ = A * (A⁻¹ * φ T * A) * A⁻¹ := by simp only [mul_assoc]
      _ = A * (τ (lam (E T)) • (T.map τ).transpose) * A⁻¹ := by rw [h3]
      _ = τ (lam (E T)) • (A * (T.map τ).transpose * A⁻¹) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]

/-- **Theorem 1.1 (finite-dimensional Banach space form)**:
On a finite-dimensional real or complex Banach space $\mathcal{X}$ with $\dim \mathcal{X} \ge 3$,
every surjective map $\phi : \mathcal{B}(\mathcal{X}) \to \mathcal{B}(\mathcal{X})$ preserving
the ascent or descent of triple Jordan products $ABA$ has either the direct semilinear form
$\phi(T)(A v) = \lambda(T) A(T v)$ or the dual semilinear form
$\phi(T)(A f) = \lambda(T) A(T' f)$ for a field automorphism
$\tau : \mathbb{F} \simeq+* \mathbb{F}$. -/
theorem theorem_1_finDim {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X] (hX : 3 ≤ Module.finrank 𝕜 X)
    (φ : (X →L[𝕜] X) → (X →L[𝕜] X))
    (hsurj : Function.Surjective φ)
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ) :
    (∃ (τ : 𝕜 ≃+* 𝕜) (_ : RingHomInvPair τ.toRingHom τ.symm.toRingHom)
      (_ : RingHomInvPair τ.symm.toRingHom τ.toRingHom)
      (A : X ≃ₛₗ[τ.toRingHom] X) (lam : (X →L[𝕜] X) → 𝕜),
      (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
      ∀ (T : X →L[𝕜] X) (v : X), (φ T) (A v) = lam T • A (T v)) ∨
    (∃ (τ : 𝕜 ≃+* 𝕜) (_ : RingHomInvPair τ.toRingHom τ.symm.toRingHom)
      (_ : RingHomInvPair τ.symm.toRingHom τ.toRingHom)
      (A : StrongDual 𝕜 X ≃ₛₗ[τ.toRingHom] X) (lam : (X →L[𝕜] X) → 𝕜),
      (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
      ∀ (T : X →L[𝕜] X) (f : StrongDual 𝕜 X), (φ T) (A f) = lam T • A ((T.precomp 𝕜) f)) := by
  let b : Module.Basis (Fin (Module.finrank 𝕜 X)) 𝕜 X := Module.finBasis 𝕜 X
  let e : X ≃L[𝕜] (Fin (Module.finrank 𝕜 X) → 𝕜) :=
    { toLinearEquiv := b.equivFun
      continuous_toFun := LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap
      continuous_invFun := LinearMap.continuous_of_finiteDimensional b.equivFun.symm.toLinearMap }
  let E := matCLMEquiv' 𝕜 (Module.finrank 𝕜 X)
  let φ_mat : Matrix (Fin (Module.finrank 𝕜 X)) (Fin (Module.finrank 𝕜 X)) 𝕜 →
      Matrix (Fin (Module.finrank 𝕜 X)) (Fin (Module.finrank 𝕜 X)) 𝕜 := fun M ↦
    E.symm (e.toContinuousLinearMap.comp
      ((φ (e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap))).comp
        e.symm.toContinuousLinearMap))
  have hsurj_mat : Function.Surjective φ_mat := fun N ↦ by
    obtain ⟨T, hT⟩ := hsurj (e.symm.toContinuousLinearMap.comp ((E N).comp e.toContinuousLinearMap))
    refine ⟨E.symm (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)), ?_⟩
    have hconj : e.symm.toContinuousLinearMap.comp
        ((E (E.symm (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap)))).comp
          e.toContinuousLinearMap) = T := by
      rw [E.apply_symm_apply]; ext x; simp
    simp only [φ_mat, hconj, hT]
    apply E.injective; rw [E.apply_symm_apply]; ext v; simp
  have hpres_mat : PreservesTripleMatAscent φ_mat ∨ PreservesTripleMatDescent φ_mat := by
    rcases hpres with hasc | hdsc
    · left; intro M K
      have h1 : E (M * K * M) = E M * E K * E M := by rw [matCLMEquiv'_mul, matCLMEquiv'_mul]
      have h2 : E (φ_mat M * φ_mat K * φ_mat M) = E (φ_mat M) * E (φ_mat K) * E (φ_mat M) := by
        rw [matCLMEquiv'_mul, matCLMEquiv'_mul]
      rw [← operatorAscent_matCLMEquiv', ← operatorAscent_matCLMEquiv', h1, h2]
      have hconj1 : operatorAscent (E M * E K * E M) =
          operatorAscent ((e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap)) *
            (e.symm.toContinuousLinearMap.comp ((E K).comp e.toContinuousLinearMap)) *
            (e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap))) := by
        have h3 : (e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap)) *
            (e.symm.toContinuousLinearMap.comp ((E K).comp e.toContinuousLinearMap)) *
            (e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap)) =
            e.symm.toContinuousLinearMap.comp ((E M * E K * E M).comp e.toContinuousLinearMap) := by
          ext x; simp
        rw [h3]
        exact (operatorAscent_conjCLE e.symm (E M * E K * E M)).symm
      have hconj2 : E (φ_mat M) * E (φ_mat K) * E (φ_mat M) =
          e.toContinuousLinearMap.comp
            ((φ (e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap)) *
              φ (e.symm.toContinuousLinearMap.comp ((E K).comp e.toContinuousLinearMap)) *
              φ (e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap))).comp
              e.symm.toContinuousLinearMap) := by
        simp only [φ_mat, E.apply_symm_apply]; ext v; simp
      rw [hconj1, hconj2, operatorAscent_conjCLE, hasc]
    · right; intro M K
      have h1 : E (M * K * M) = E M * E K * E M := by rw [matCLMEquiv'_mul, matCLMEquiv'_mul]
      have h2 : E (φ_mat M * φ_mat K * φ_mat M) = E (φ_mat M) * E (φ_mat K) * E (φ_mat M) := by
        rw [matCLMEquiv'_mul, matCLMEquiv'_mul]
      rw [← operatorDescent_matCLMEquiv', ← operatorDescent_matCLMEquiv', h1, h2]
      have hconj1 : operatorDescent (E M * E K * E M) =
          operatorDescent
            ((e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap)) *
              (e.symm.toContinuousLinearMap.comp ((E K).comp e.toContinuousLinearMap)) *
              (e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap))) := by
        have h3 : (e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap)) *
            (e.symm.toContinuousLinearMap.comp ((E K).comp e.toContinuousLinearMap)) *
            (e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap)) =
            e.symm.toContinuousLinearMap.comp ((E M * E K * E M).comp e.toContinuousLinearMap) := by
          ext x; simp
        rw [h3]
        exact (operatorDescent_conjCLE e.symm (E M * E K * E M)).symm
      have hconj2 : E (φ_mat M) * E (φ_mat K) * E (φ_mat M) =
          e.toContinuousLinearMap.comp
            ((φ (e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap)) *
              φ (e.symm.toContinuousLinearMap.comp ((E K).comp e.toContinuousLinearMap)) *
              φ (e.symm.toContinuousLinearMap.comp ((E M).comp e.toContinuousLinearMap))).comp
              e.symm.toContinuousLinearMap) := by
        simp only [φ_mat, E.apply_symm_apply]; ext v; simp
      rw [hconj1, hconj2, operatorDescent_conjCLE, hdsc]
  rcases theorem_1_matrix hX φ_mat hsurj_mat hpres_mat with
    ⟨M_A, τ, lam_m, hMA, hlam_m, hform⟩ | ⟨M_A, τ, lam_m, hMA, hlam_m, hform⟩
  · have := ringHomInvPairOfEquiv τ; have := ringHomInvPairSymmOfEquiv τ
    have hMA_det : IsUnit M_A.det := M_A.isUnit_iff_isUnit_det.mp hMA
    let A : X ≃ₛₗ[τ.toRingHom] X :=
      { toFun := fun x ↦ e.symm (M_A.mulVec (τ ∘ e x))
        invFun := fun y ↦ e.symm (τ.symm ∘ M_A⁻¹.mulVec (e y))
        left_inv := fun x ↦ by
          apply e.injective
          have h1 : M_A⁻¹.mulVec (M_A.mulVec (τ ∘ e x)) = τ ∘ e x := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_A hMA_det, Matrix.one_mulVec]
          simp only [e.apply_symm_apply, h1]
          ext i; simp
        right_inv := fun y ↦ by
          apply e.injective
          have h1 : τ ∘ (τ.symm ∘ M_A⁻¹.mulVec (e y)) = M_A⁻¹.mulVec (e y) := by
            ext i; simp
          simp only [e.apply_symm_apply, h1]
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_A hMA_det, Matrix.one_mulVec]
        map_add' := fun x y ↦ by
          apply e.injective; simp only [e.apply_symm_apply, map_add]
          ext i; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          apply e.injective; simp only [e.apply_symm_apply, map_smul]
          ext i
          dsimp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
            RingEquiv.toRingHom_eq_coe]
          simp only [map_mul, Finset.mul_sum, RingEquiv.coe_toRingHom]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
    let toMat : (X →L[𝕜] X) →
        Matrix (Fin (Module.finrank 𝕜 X)) (Fin (Module.finrank 𝕜 X)) 𝕜 := fun T ↦
      E.symm (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap))
    refine Or.inl ⟨τ, ringHomInvPairOfEquiv τ, ringHomInvPairSymmOfEquiv τ, A,
      fun T ↦ lam_m (toMat T), fun T ↦ hlam_m (toMat T), fun T v ↦ ?_⟩
    have hconjT : e.symm.toContinuousLinearMap.comp
        ((E (toMat T)).comp e.toContinuousLinearMap) = T := by
      simp only [toMat, E.apply_symm_apply]; ext x; simp
    have h1 := congrArg (fun M ↦ e.symm ((E M) (M_A.mulVec (τ ∘ e v)))) (hform (toMat T))
    simp only [φ_mat, hconjT, E.apply_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, map_smul, smul_apply] at h1
    change (φ T) (A v) = lam_m (toMat T) • e.symm ((E (M_A * (toMat T).map τ * M_A⁻¹))
      (M_A.mulVec (τ ∘ e v))) at h1
    rw [h1]; congr 1; apply e.injective
    change e (e.symm ((E (M_A * (toMat T).map τ * M_A⁻¹)) (M_A.mulVec (τ ∘ e v)))) =
      e (e.symm (M_A.mulVec (τ ∘ e (T v))))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    have hET2 : (E ((toMat T).map τ)) (τ ∘ e v) = ((toMat T).map τ).mulVec (τ ∘ e v) := rfl
    have hTv : (toMat T).mulVec (e v) = e (T v) := by
      have h2 := DFunLike.congr_fun (E.apply_symm_apply
        (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap))) (e v)
      change (toMat T).mulVec (e v) = _ at h2
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        e.symm_apply_apply] using h2
    have hmap_mul : ((toMat T).map τ).mulVec (τ ∘ e v) = τ ∘ e (T v) := by
      rw [← hTv]; ext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    change (E (M_A * (toMat T).map τ * M_A⁻¹)) (M_A.mulVec (τ ∘ e v)) = M_A.mulVec (τ ∘ e (T v))
    change (M_A * (toMat T).map τ * M_A⁻¹).mulVec (M_A.mulVec (τ ∘ e v)) = _
    rw [Matrix.mulVec_mulVec, mul_assoc (M_A * (toMat T).map τ),
      Matrix.nonsing_inv_mul M_A hMA_det, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    change M_A.mulVec ((E ((toMat T).map τ)) (τ ∘ e v)) = _
    rw [hET2, hmap_mul]
  · have := ringHomInvPairOfEquiv τ; have := ringHomInvPairSymmOfEquiv τ
    have hMA_det : IsUnit M_A.det := M_A.isUnit_iff_isUnit_det.mp hMA
    let eDual : (Fin (Module.finrank 𝕜 X) → 𝕜) ≃ₗ[𝕜] StrongDual 𝕜 X :=
      { toFun := fun w ↦ (∑ j, w j • b.coord j).toContinuousLinearMap
        invFun := fun f j ↦ f (b j)
        left_inv := fun w ↦ by ext j; simp [b, Finsupp.single_apply]
        right_inv := fun f ↦ by
          ext x; change (∑ j, f (b j) • b.coord j) x = f x
          conv_rhs => rw [← b.sum_repr x, map_sum]
          simp [b, Module.Basis.coord_apply, mul_comm]
        map_add' := fun u w ↦ by ext x; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c w ↦ by ext x; simp [mul_assoc, Finset.mul_sum] }
    let A : StrongDual 𝕜 X ≃ₛₗ[τ.toRingHom] X :=
      { toFun := fun f ↦ e.symm (M_A.mulVec (τ ∘ eDual.symm f))
        invFun := fun y ↦ eDual (τ.symm ∘ M_A⁻¹.mulVec (e y))
        left_inv := fun f ↦ by
          apply eDual.symm.injective
          have h1 : M_A⁻¹.mulVec (M_A.mulVec (τ ∘ eDual.symm f)) = τ ∘ eDual.symm f := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_A hMA_det, Matrix.one_mulVec]
          dsimp only
          rw [eDual.symm_apply_apply, e.apply_symm_apply, h1]
          ext i; exact τ.symm_apply_apply _
        right_inv := fun y ↦ by
          apply e.injective
          dsimp only
          rw [e.apply_symm_apply, eDual.symm_apply_apply]
          have h1 : τ ∘ (τ.symm ∘ M_A⁻¹.mulVec (e y)) = M_A⁻¹.mulVec (e y) := by
            ext i; exact τ.apply_symm_apply _
          rw [h1, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_A hMA_det, Matrix.one_mulVec]
        map_add' := fun f g ↦ by
          apply e.injective; simp only [e.apply_symm_apply, map_add]
          ext i
          simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.add_apply,
            map_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c f ↦ by
          apply e.injective; simp only [e.apply_symm_apply, map_smul]
          ext i
          dsimp only [Function.comp_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
            RingEquiv.toRingHom_eq_coe]
          simp only [map_mul, Finset.mul_sum, RingEquiv.coe_toRingHom]
          exact Finset.sum_congr rfl fun j _ ↦ by ring }
    let toMat : (X →L[𝕜] X) →
        Matrix (Fin (Module.finrank 𝕜 X)) (Fin (Module.finrank 𝕜 X)) 𝕜 := fun T ↦
      E.symm (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap))
    refine Or.inr ⟨τ, ringHomInvPairOfEquiv τ, ringHomInvPairSymmOfEquiv τ, A,
      fun T ↦ lam_m (toMat T), fun T ↦ hlam_m (toMat T), fun T f ↦ ?_⟩
    have hconjT : e.symm.toContinuousLinearMap.comp
        ((E (toMat T)).comp e.toContinuousLinearMap) = T := by
      simp only [toMat, E.apply_symm_apply]; ext x; simp
    have h1 := congrArg (fun M ↦ e.symm ((E M) (M_A.mulVec (τ ∘ eDual.symm f)))) (hform (toMat T))
    simp only [φ_mat, hconjT, E.apply_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, map_smul, smul_apply] at h1
    change (φ T) (A f) = lam_m (toMat T) •
      e.symm ((E (M_A * ((toMat T).map τ).transpose * M_A⁻¹))
        (M_A.mulVec (τ ∘ eDual.symm f))) at h1
    rw [h1]; congr 1; apply e.injective
    change e (e.symm ((E (M_A * ((toMat T).map τ).transpose * M_A⁻¹))
        (M_A.mulVec (τ ∘ eDual.symm f)))) =
      e (e.symm (M_A.mulVec (τ ∘ eDual.symm ((T.precomp 𝕜) f))))
    rw [e.apply_symm_apply, e.apply_symm_apply]
    have hET2 : (E (((toMat T).map τ).transpose)) (τ ∘ eDual.symm f) =
        (((toMat T).map τ).transpose).mulVec (τ ∘ eDual.symm f) := rfl
    have hmap_tr : (((toMat T).map τ).transpose).mulVec (τ ∘ eDual.symm f) =
        τ ∘ eDual.symm ((T.precomp 𝕜) f) := by
      ext j
      have hTbj : (toMat T).mulVec (e (b j)) = e (T (b j)) := by
        have h2 := DFunLike.congr_fun (E.apply_symm_apply
          (e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap))) (e (b j))
        change (toMat T).mulVec (e (b j)) = _ at h2
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          e.symm_apply_apply] using h2
      have hfj : eDual.symm ((T.precomp 𝕜) f) j = f (T (b j)) := rfl
      have hsum_f : f (T (b j)) = ∑ k, e (T (b j)) k * f (b k) := by
        conv_lhs => rw [← b.sum_repr (T (b j)), map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [e, b, mul_comm]
      dsimp only [Function.comp_apply]
      rw [hfj, hsum_f, ← hTbj]
      simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.map_apply, e, ContinuousLinearEquiv.coe_mk, Module.Basis.equivFun_self,
        mul_ite, mul_one, mul_zero, eDual, LinearEquiv.coe_symm_mk,
        map_sum, map_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change (M_A * ((toMat T).map τ).transpose * M_A⁻¹).mulVec (M_A.mulVec (τ ∘ eDual.symm f)) = _
    rw [Matrix.mulVec_mulVec, mul_assoc (M_A * ((toMat T).map τ).transpose),
      Matrix.nonsing_inv_mul M_A hMA_det, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    change M_A.mulVec ((E (((toMat T).map τ).transpose)) (τ ∘ eDual.symm f)) = _
    rw [hET2, hmap_tr]

/-- **Theorem 1.1 (unified Banach space statement)**:
Let $\mathcal{X}$ be a real or complex Banach space with $\dim \mathcal{X} \ge 3$, and let
$\phi : \mathcal{B}(\mathcal{X}) \to \mathcal{B}(\mathcal{X})$ be a surjective map preserving
the ascent or descent of triple Jordan products $ABA$. Then $\phi$ satisfies the
infinite-dimensional linear/conjugate-linear direct-or-dual classification
(`theorem_1_infiniteDim`) when $\mathcal{X}$ is infinite-dimensional, and the
finite-dimensional semilinear direct-or-dual classification (`theorem_1_finDim`) when
$\mathcal{X}$ is finite-dimensional. -/
theorem theorem_1_banach {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (hX : 3 ≤ Module.rank 𝕜 X)
    (φ : (X →L[𝕜] X) → (X →L[𝕜] X))
    (hsurj : Function.Surjective φ)
    (hpres : PreservesTripleAscent φ ∨ PreservesTripleDescent φ) :
    (¬ FiniteDimensional 𝕜 X →
      (∃ (A : X ≃L[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
        (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
        ∀ T : X →L[𝕜] X,
          φ T = lam T • (A.toContinuousLinearMap.comp (T.comp A.symm.toContinuousLinearMap))) ∨
      (∃ (A : X ≃L⋆[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
        (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
        ∀ T : X →L[𝕜] X,
          φ T = lam T • (A.toContinuousLinearMap.comp (T.comp A.symm.toContinuousLinearMap))) ∨
      (Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X) ∧
        ((∃ (A : StrongDual 𝕜 X ≃L[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
          (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
          ∀ T : X →L[𝕜] X,
            φ T = lam T • (A.toContinuousLinearMap.comp
              ((T.precomp 𝕜).comp A.symm.toContinuousLinearMap))) ∨
         (∃ (A : StrongDual 𝕜 X ≃L⋆[𝕜] X) (lam : (X →L[𝕜] X) → 𝕜),
          (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
          ∀ T : X →L[𝕜] X,
            φ T = lam T • (A.toContinuousLinearMap.comp
              ((T.precomp 𝕜).comp A.symm.toContinuousLinearMap)))))) ∧
    (FiniteDimensional 𝕜 X →
      (∃ (τ : 𝕜 ≃+* 𝕜) (_ : RingHomInvPair τ.toRingHom τ.symm.toRingHom)
        (_ : RingHomInvPair τ.symm.toRingHom τ.toRingHom)
        (A : X ≃ₛₗ[τ.toRingHom] X) (lam : (X →L[𝕜] X) → 𝕜),
        (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
        ∀ (T : X →L[𝕜] X) (v : X), (φ T) (A v) = lam T • A (T v)) ∨
      (∃ (τ : 𝕜 ≃+* 𝕜) (_ : RingHomInvPair τ.toRingHom τ.symm.toRingHom)
        (_ : RingHomInvPair τ.symm.toRingHom τ.toRingHom)
        (A : StrongDual 𝕜 X ≃ₛₗ[τ.toRingHom] X) (lam : (X →L[𝕜] X) → 𝕜),
        (∀ T : X →L[𝕜] X, lam T ≠ 0) ∧
        ∀ (T : X →L[𝕜] X) (f : StrongDual 𝕜 X), (φ T) (A f) = lam T • A ((T.precomp 𝕜) f))) := by
  refine ⟨fun hinf ↦ theorem_1_infiniteDim hinf φ hsurj hpres, fun hfin ↦ ?_⟩
  have hfin3 : 3 ≤ Module.finrank 𝕜 X := by
    rw [← Module.finrank_eq_rank] at hX
    exact_mod_cast hX
  exact theorem_1_finDim hfin3 φ hsurj hpres

/-! ### Non-Vacuity Sanity Checks on Intended Domain Spaces -/

section NonVacuity

universe u

/-- Non-vacuity check: the identity map on $\mathcal{B}(\ell^2(\mathbb{N}, \mathbb{K}))$
jointly satisfies all hypotheses of `theorem_1_infiniteDim`. -/
theorem theorem_1_infiniteDim_id_nonvacuous (𝕜 : Type u) [RCLike 𝕜] :
    ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace 𝕜 X) (_ : CompleteSpace X)
      (φ : (X →L[𝕜] X) → (X →L[𝕜] X)),
      ¬ FiniteDimensional 𝕜 X ∧ Function.Surjective φ ∧
      (PreservesTripleAscent φ ∨ PreservesTripleDescent φ) := by
  refine ⟨lp (fun _ : ℕ ↦ 𝕜) 2, inferInstance, inferInstance, inferInstance, id, ?_,
    Function.surjective_id, Or.inl fun _ _ ↦ rfl⟩
  intro hfin
  have hcard : Cardinal.aleph0 ≤ Module.rank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
    let basis_vec : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun k ↦ lp.single 2 k (1 : 𝕜)
    have hli : LinearIndependent 𝕜 basis_vec := by
      refine linearIndependent_iff'.mpr fun s g hg i hi ↦ ?_
      have h1 := congrArg (fun v : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ (v : ℕ → 𝕜) i) hg
      simp only [lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, lp.coeFn_zero, Pi.zero_apply, basis_vec,
        lp.coeFn_single, Pi.single_apply] at h1
      have hsum : ∑ j ∈ s, g j * (if i = j then (1 : 𝕜) else 0) = g i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hni; exact absurd hi hni
      rw [hsum] at h1; exact h1
    simpa [Cardinal.lift_aleph0] using hli.cardinal_lift_le_rank
  have hfin_lt : Module.rank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) < Cardinal.aleph0 :=
    Module.rank_lt_aleph0 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)
  exact not_lt_of_ge hcard hfin_lt

/-- Non-vacuity check: the identity map on $M_3(\mathbb{K})$ jointly satisfies all hypotheses
of `theorem_1_matrix`. -/
theorem theorem_1_matrix_id_nonvacuous (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (n : ℕ) (φ : Matrix (Fin n) (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜),
      3 ≤ n ∧ Function.Surjective φ ∧
      (PreservesTripleMatAscent φ ∨ PreservesTripleMatDescent φ) :=
  ⟨3, id, le_rfl, Function.surjective_id, Or.inl fun _ _ ↦ rfl⟩

end NonVacuity

end MainTheorems

end Papers.arxiv_2402_19130

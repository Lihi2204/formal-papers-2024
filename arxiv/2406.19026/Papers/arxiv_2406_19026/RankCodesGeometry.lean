module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19026.Defs

import all Papers.arxiv_2406_19026.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Rank-Metric Codes, Supports, and Associated Systems

Formalization of Subsections 2.3–2.4 of Paolo Santonastaso, *"Completely decomposable rank-metric
codes"* (`arXiv:2406.19026`, `mainnew2.tex` L391–484): rank weight/distance, Delsarte's
Singleton-like bound (`eq:boundgen`), basis-independent `rankSupport` and `codeSupport`,
nondegeneracy, `th:connection`, `eq:distancedesign`, `rk: changebasissystem`, and
`eq:relationweightdual`.

## Formalization Notes

* `th:connection` (`eq:relweight`, L443–452) and `eq:distancedesign` (L455–457) omit the
  nondegeneracy hypothesis `dim_F U = n`; unconditionally, `n` is replaced by `dim_F U`. Both
  the unconditional identity and the nondegenerate formula are proved below.
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Submodule TauCeti

/-! ### 1. Basic Properties of Rank Weight, Distance, and the Singleton-Like Bound -/

section RankWeightBasics

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- The range of `evalVec F v` coincides with the `F`-span of the coordinates of `v`. -/
theorem range_evalVec {n : ℕ} (v : Fin n → E) :
    LinearMap.range (evalVec F v) = span F (Set.range v) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; rw [evalVec_apply]
    exact sum_mem fun i _ ↦ smul_mem _ (x i) (subset_span (Set.mem_range_self i))
  · rw [span_le]; rintro _ ⟨i, rfl⟩
    classical exact ⟨Pi.single i (1 : F), by simp [evalVec_apply, Pi.single_apply]⟩

/-- The rank weight of the zero vector is `0`. -/
@[simp]
theorem rankWeight_zero (n : ℕ) : rankWeight F (0 : Fin n → E) = 0 := by
  rw [rankWeight_def, le_bot_iff.mp (span_le.mpr (by rintro _ ⟨_, rfl⟩; simp)), finrank_bot]

/-- A vector has rank weight `0` if and only if it is the zero vector. -/
theorem rankWeight_eq_zero_iff {n : ℕ} {v : Fin n → E} : rankWeight F v = 0 ↔ v = 0 := by
  rw [rankWeight_def, ← range_evalVec]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [range_evalVec, ← rankWeight_def, rankWeight_zero]⟩
  have hbot := finrank_eq_zero.mp h; rw [range_evalVec, span_eq_bot] at hbot
  exact funext fun i ↦ hbot (v i) (Set.mem_range_self i)

/-- Nonzero `E`-scalar multiplication preserves `rankWeight`. -/
theorem rankWeight_smul_of_ne_zero {n : ℕ} {α : E} (hα : α ≠ 0) (v : Fin n → E) :
    rankWeight F (α • v) = rankWeight F v := by
  rw [rankWeight_def, rankWeight_def, show span F (Set.range (α • v)) =
    (span F (Set.range v)).map (LinearMap.mulLeft F α) by
      rw [map_span]; congr 1; ext x; simp [Set.mem_range]]
  exact (equivMapOfInjective _ (mul_right_injective₀ hα) _).symm.finrank_eq

/-- The rank weight of a vector of length `n` is at most `n`. -/
theorem rankWeight_le_length {n : ℕ} (v : Fin n → E) : rankWeight F v ≤ n := by
  rw [rankWeight_def, ← range_evalVec]
  have h := LinearMap.finrank_range_add_finrank_ker (evalVec F v)
  rw [Module.finrank_fin_fun] at h; omega

/-- The rank weight of a vector over `E / F` is at most `[E : F]`. -/
theorem rankWeight_le_finrank [FiniteDimensional F E] {n : ℕ} (v : Fin n → E) :
    rankWeight F v ≤ Module.finrank F E := by rw [rankWeight_def]; exact finrank_le _

/-- For `c₁, c₂ ∈ C`, `rankDist F c₁ c₂ = rankWeight F (c₁ - c₂)` and `c₁ - c₂ ∈ C`. -/
theorem rankDist_eq_rankWeight_of_mem {n : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {c₁ c₂ : Fin n → E} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) :
    rankDist F c₁ c₂ = rankWeight F (c₁ - c₂) ∧ c₁ - c₂ ∈ C :=
  ⟨rankDist_def F c₁ c₂, sub_mem hc₁ hc₂⟩

/-- `rankMinDist F C` equals the infimum of rank weights of nonzero codewords in `C`. -/
theorem rankMinDist_eq_sInf_weight {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) :
    rankMinDist F C = sInf {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ rankWeight F c = d} := by
  rw [rankMinDist_def]; congr 1; ext d
  exact ⟨fun ⟨c₁, hc₁, c₂, hc₂, hne, h⟩ ↦
      ⟨c₁ - c₂, C.sub_mem hc₁ hc₂, sub_ne_zero.mpr hne, (rankDist_def F c₁ c₂).symm.trans h⟩,
    fun ⟨c, hc, hc0, h⟩ ↦ ⟨c, hc, 0, C.zero_mem, hc0, by rw [rankDist_def, sub_zero, h]⟩⟩

/-- Every nonzero codeword of `C` has rank weight at least `rankMinDist F C`. -/
theorem rankMinDist_le_rankWeight {n : ℕ} {C : TauCeti.LinearCode E (Fin n)} {c : Fin n → E}
    (hc : c ∈ C) (hc0 : c ≠ 0) : rankMinDist F C ≤ rankWeight F c := by
  rw [rankMinDist_eq_sInf_weight]; exact Nat.sInf_le ⟨c, hc, hc0, rfl⟩

/-- **Delsarte Singleton-like bound (`eq:boundgen`)**: for any `[n, k, d]_{E/F}` code `C` with
`k ≥ 1`, `1 ≤ d`, `d ≤ min n [E : F] + 1`, and
`[E : F] * k ≤ max [E : F] n * (min n [E : F] - d + 1)`. -/
theorem delsarte_singleton_bound [FiniteDimensional F E] {n k d : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} (hk : Module.finrank E C = k) (hk1 : 1 ≤ k)
    (hd : rankMinDist F C = d) :
    1 ≤ d ∧ d ≤ min n (Module.finrank F E) + 1 ∧
      Module.finrank F E * k ≤
        max (Module.finrank F E) n * (min n (Module.finrank F E) - d + 1) := by
  obtain ⟨c₀, hc₀, hc₀0⟩ := exists_mem_ne_zero_of_ne_bot (p := C)
    (fun h0 ↦ by rw [h0, finrank_bot] at hk; omega)
  obtain ⟨cm, _, hcm0, hcmw⟩ := Nat.sInf_mem
    (show {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ rankWeight F c = w}.Nonempty from ⟨_, c₀, hc₀, hc₀0, rfl⟩)
  rw [← rankMinDist_eq_sInf_weight, hd] at hcmw
  have hd1 : 1 ≤ d := by have := mt (rankWeight_eq_zero_iff F).mp hcm0; omega
  have hdn : d ≤ n := hcmw ▸ rankWeight_le_length F cm
  have hdm : d ≤ Module.finrank F E := hcmw ▸ rankWeight_le_finrank F cm
  refine ⟨hd1, by omega, ?_⟩
  set m := Module.finrank F E
  by_cases hnm : n ≤ m
  · rw [max_eq_left hnm, min_eq_left hnm]; refine Nat.mul_le_mul_left m ?_
    let proj : C →ₗ[E] (Fin (n - d + 1) → E) :=
      { toFun := fun c j ↦ c.1 ⟨j.1, by omega⟩, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    have hproj_inj : Function.Injective proj := (injective_iff_map_eq_zero _).mpr fun c hc ↦ by
      by_contra hc0; have hc1 : c.1 ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
      let tail : Fin (d - 1) → E := fun j ↦ c.1 ⟨n - d + 1 + j.1, by omega⟩
      have hspan : span F (Set.range c.1) ≤ span F (Set.range tail) :=
        span_le.mpr fun _ ⟨i, hi⟩ ↦ by
        subst hi; by_cases hi' : i.1 < n - d + 1
        · rw [show c.1 i = 0 from by simpa [proj] using congrFun hc ⟨i.1, hi'⟩]; exact zero_mem _
        · exact subset_span ⟨⟨i.1 - (n - d + 1), by omega⟩,
            congrArg c.1 (Fin.ext (by dsimp; omega))⟩
      have hw : rankWeight F c.1 ≤ d - 1 := by
        rw [rankWeight_def]; exact (finrank_mono hspan).trans
          ((rankWeight_def F tail).symm ▸ rankWeight_le_length F _)
      have hdw : d ≤ rankWeight F c.1 := hd ▸ rankMinDist_le_rankWeight F c.2 hc1; omega
    simpa [hk, Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hproj_inj
  · have hmn : m ≤ n := le_of_not_ge hnm; rw [max_eq_right hmn, min_eq_right hmn]
    let eE := (Module.finBasis F E).equivFun
    let ψ : E →ₗ[F] (Fin (m - d + 1) → F) :=
      { toFun := fun x j ↦ eE x ⟨j.1, by omega⟩, map_add' := fun _ _ ↦ funext fun _ ↦ by simp,
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
    have hψ_surj : Function.Surjective ψ := fun y ↦
      ⟨eE.symm fun i ↦ if h : i.1 < m - d + 1 then y ⟨i.1, h⟩ else 0,
        funext fun j ↦ by simp [ψ]; omega⟩
    have hker_dim : Module.finrank F (LinearMap.ker ψ) = d - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ψ
      rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_fin_fun] at hrn
      change (m - d + 1) + Module.finrank F (LinearMap.ker ψ) = m at hrn; omega
    let Φ : C →ₗ[F] (Fin n → Fin (m - d + 1) → F) :=
      { toFun := fun c i ↦ ψ (c.1 i), map_add' := fun _ _ ↦ funext fun _ ↦ map_add ψ _ _,
        map_smul' := fun r _ ↦ funext fun _ ↦ map_smul ψ r _ }
    have hΦ_inj : Function.Injective Φ := (injective_iff_map_eq_zero _).mpr fun c hc ↦ by
      by_contra hc0; have hc1 : c.1 ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
      have hw : rankWeight F c.1 ≤ d - 1 := by
        rw [rankWeight_def, ← hker_dim]
        exact finrank_mono (span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ congrFun hc i)
      have hdw : d ≤ rankWeight F c.1 := hd ▸ rankMinDist_le_rankWeight F c.2 hc1; omega
    have _ : FiniteDimensional F C := FiniteDimensional.trans F E C
    have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
    rw [show Module.finrank F C = m * k from hk ▸ (Module.finrank_mul_finrank F E C).symm,
      Module.finrank_pi_fintype] at hle; simpa using hle

end RankWeightBasics

/-! ### 2. Basis-Independent Rank Support, Code Support, and Nondegeneracy -/

section RankSupportAndCodeSupport

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

private lemma gl_vecMul_injective {K : Type*} [Field K] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) K) : Function.Injective (Matrix.vecMulLinear A.1) :=
  fun _ _ hxy ↦ by simpa [Matrix.vecMul_vecMul] using congrArg (· ᵥ* A⁻¹.1) hxy

private lemma gl_map_vecMul_injective {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) F) :
    Function.Injective (Matrix.vecMulLinear (A.1.map (algebraMap F E))) := fun _ _ hxy ↦ by
  have h := congrArg (· ᵥ* A⁻¹.1.map (algebraMap F E)) hxy
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← Matrix.map_mul] at h; simpa using h

/-- The `F`-dimension of `rankSupport F v` equals `rankWeight F v`. -/
theorem finrank_rankSupport_eq_rankWeight {n : ℕ} (v : Fin n → E) :
    Module.finrank F (rankSupport F v) = rankWeight F v := by
  rw [rankSupport_def, rankWeight_def, ← range_evalVec]
  have h1 := LinearMap.finrank_range_add_finrank_ker (evalVec F v)
  have h2 := Submodule.finrank_add_finrank_euclideanDual (LinearMap.ker (evalVec F v))
  rw [Module.finrank_fin_fun] at h1; rw [Fintype.card_fin] at h2; omega

/-- Basis independence of `rankSupport`: for any `F`-basis `Γ` of `E`, `rankSupport F v` equals
the column space of the basis-expansion matrix `Γ(v)`. -/
theorem rankSupport_eq_colsp {n : ℕ} {ι : Type*} (Γ : Module.Basis ι F E) (v : Fin n → E) :
    rankSupport F v = span F (Set.range (Matrix.of fun i j ↦ Γ.repr (v i) j).transpose) := by
  let M : Matrix (Fin n) ι F := Matrix.of fun i j ↦ Γ.repr (v i) j
  have hker : LinearMap.ker (evalVec F v) = (span F (Set.range M.transpose)).euclideanDual := by
    ext x; rw [LinearMap.mem_ker, mem_euclideanDual_span]; constructor
    · rintro hx _ ⟨j, rfl⟩
      have h0 : Γ.coord j (evalVec F v x) = 0 := by rw [hx, map_zero]
      rw [evalVec_apply, map_sum] at h0
      simpa [dotProduct, M, mul_comm, Module.Basis.coord_apply] using h0
    · intro hx; apply Γ.repr.injective; ext j
      rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply, evalVec_apply, map_sum]
      simpa [dotProduct, M, mul_comm, Module.Basis.coord_apply] using hx ⟨j, rfl⟩
  rw [rankSupport_def, hker, euclideanDual_euclideanDual]

private lemma evalVec_vecMul_map {n : ℕ} (v : Fin n → E) (A : Matrix (Fin n) (Fin n) F)
    (x : Fin n → F) : evalVec F (v ᵥ* A.map (algebraMap F E)) x = evalVec F v (A *ᵥ x) := by
  simp only [evalVec_apply, vecMul, dotProduct, mulVec, Matrix.map_apply,
    Algebra.smul_def, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Covariance of `rankSupport` under right multiplication by any `F`-matrix `A`
(`[Alf+22, Prop. 2.1]`). -/
theorem rankSupport_vecMul_map {n : ℕ} (v : Fin n → E) (A : Matrix (Fin n) (Fin n) F) :
    rankSupport F (v ᵥ* A.map (algebraMap F E)) =
      (rankSupport F v).map (Matrix.vecMulLinear A) := by
  have hdual : ((rankSupport F v).map (Matrix.vecMulLinear A)).euclideanDual =
      LinearMap.ker (evalVec F (v ᵥ* A.map (algebraMap F E))) := by
    ext x; rw [mem_euclideanDual, LinearMap.mem_ker, evalVec_vecMul_map]; constructor
    · intro hx
      have hmem : A *ᵥ x ∈ (rankSupport F v).euclideanDual := mem_euclideanDual.mpr fun s hs ↦ by
        have h := hx (s ᵥ* A) ⟨s, hs, rfl⟩; rwa [Matrix.dotProduct_mulVec]
      rwa [rankSupport_def, euclideanDual_euclideanDual, LinearMap.mem_ker] at hmem
    · rintro hx _ ⟨s, hs, rfl⟩
      rw [SetLike.mem_coe, rankSupport_def, mem_euclideanDual] at hs
      simpa [Matrix.dotProduct_mulVec, dotProduct_comm] using hs (A *ᵥ x) hx
  rw [rankSupport_def, ← hdual, euclideanDual_euclideanDual]

/-- `GL(n, F)`-invariance of `rankWeight`. -/
theorem rankWeight_vecMul_gl {n : ℕ} (v : Fin n → E) (A : Matrix.GeneralLinearGroup (Fin n) F) :
    rankWeight F (v ᵥ* A.1.map (algebraMap F E)) = rankWeight F v := by
  rw [← finrank_rankSupport_eq_rankWeight, rankSupport_vecMul_map,
    ← finrank_rankSupport_eq_rankWeight]
  exact (Submodule.equivMapOfInjective _ (gl_vecMul_injective A) _).symm.finrank_eq

/-- Scalar multiplication does not enlarge `rankSupport`. -/
theorem rankSupport_smul_le {n : ℕ} (α : E) (v : Fin n → E) :
    rankSupport F (α • v) ≤ rankSupport F v := by
  rw [rankSupport_def, rankSupport_def, euclideanDual_le_euclideanDual_iff]
  intro x hx; rw [LinearMap.mem_ker, evalVec_apply] at hx ⊢
  simp_rw [Pi.smul_apply, smul_comm (_ : F) α, ← Finset.smul_sum]; rw [hx, smul_zero]

/-- Nonzero scalar multiplication preserves `rankSupport`. -/
theorem rankSupport_smul_of_ne_zero {n : ℕ} {α : E} (hα : α ≠ 0) (v : Fin n → E) :
    rankSupport F (α • v) = rankSupport F v :=
  le_antisymm (rankSupport_smul_le F α v)
    (by have h := rankSupport_smul_le F α⁻¹ (α • v); rwa [inv_smul_smul₀ hα] at h)

/-- Subadditivity of `rankSupport`. -/
theorem rankSupport_add_le {n : ℕ} (u v : Fin n → E) :
    rankSupport F (u + v) ≤ rankSupport F u ⊔ rankSupport F v := by
  rw [rankSupport_def, rankSupport_def, rankSupport_def, ← euclideanDual_inf,
    euclideanDual_le_euclideanDual_iff]
  rintro x ⟨hu, hv⟩; rw [SetLike.mem_coe, LinearMap.mem_ker, evalVec_apply] at hu hv
  rw [LinearMap.mem_ker, evalVec_apply]
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hu, hv, add_zero]

private lemma codeSupport_eq_iSup_of_span {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {f : Fin k → Fin n → E} (hC : C = span E (Set.range f)) :
    codeSupport F C = ⨆ i : Fin k, rankSupport F (f i) := by
  rw [codeSupport_def]; refine le_antisymm (iSup₂_le fun c hc ↦ ?_) (iSup_le fun i ↦ ?_)
  · rw [hC] at hc
    refine span_induction (fun _ ⟨i, hi⟩ ↦ hi ▸ le_iSup (fun j ↦ rankSupport F (f j)) i)
      ?_ (fun _ _ _ _ hx hy ↦ (rankSupport_add_le F _ _).trans (sup_le hx hy))
      (fun a _ _ hx ↦ (rankSupport_smul_le F a _).trans hx) hc
    rw [show rankSupport F (0 : Fin n → E) = ⊥ from finrank_eq_zero.mp
      (by rw [finrank_rankSupport_eq_rankWeight, rankWeight_zero])]; exact bot_le
  · exact le_iSup₂_of_le (f i) (hC ▸ subset_span (Set.mem_range_self i)) le_rfl

/-- **`eq:supportcode` (`[Alf+22, Prop. 2.4]`)**: for any `E`-basis `b` of `C`, the code support
equals the sum of the rank supports of the basis codewords. -/
theorem codeSupport_eq_iSup_basis {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (b : Module.Basis (Fin k) E C) : codeSupport F C = ⨆ i : Fin k, rankSupport F (b i).1 :=
  codeSupport_eq_iSup_of_span F
    ((span_range_subtype_eq_top_iff C fun i ↦ (b i).2).mp b.span_eq).symm

/-- The support of a code generated by `G` equals the sum of the rank supports of its rows. -/
theorem codeSupport_generatedBy {n k : ℕ} (G : Matrix (Fin k) (Fin n) E) :
    codeSupport F G.generatedBy = ⨆ i : Fin k, rankSupport F (G.row i) :=
  codeSupport_eq_iSup_of_span F (Matrix.generatedBy_eq_span_rows G)

/-- Covariance of `codeSupport` under right multiplication by an `F`-matrix. -/
theorem codeSupport_codeMulMatrix {n : ℕ} (C : TauCeti.LinearCode E (Fin n))
    (A : Matrix (Fin n) (Fin n) F) :
    codeSupport F (codeMulMatrix F C A) = (codeSupport F C).map (Matrix.vecMulLinear A) := by
  rw [codeSupport_def, codeSupport_def, Submodule.map_iSup]; simp_rw [Submodule.map_iSup]
  refine le_antisymm (iSup₂_le fun _ hy ↦ ?_) (iSup₂_le fun c hc ↦ ?_)
  · obtain ⟨c, hc, rfl⟩ := (mem_codeMulMatrix_iff F).mp hy
    exact (rankSupport_vecMul_map F c A).symm ▸ le_iSup₂_of_le c hc le_rfl
  · exact (rankSupport_vecMul_map F c A).symm ▸
      le_iSup₂_of_le _ ((mem_codeMulMatrix_iff F).mpr ⟨c, hc, rfl⟩) le_rfl

/-- `AreRankCodeEquiv` is reflexive. -/
theorem areRankCodeEquiv_refl {n : ℕ} (C : TauCeti.LinearCode E (Fin n)) :
    AreRankCodeEquiv F C C := ⟨1, by ext x; simp [mem_codeMulMatrix_iff]⟩

/-- `AreRankCodeEquiv` is symmetric. -/
theorem areRankCodeEquiv_symm {n : ℕ} {C C' : TauCeti.LinearCode E (Fin n)}
    (h : AreRankCodeEquiv F C C') : AreRankCodeEquiv F C' C := by
  obtain ⟨A, rfl⟩ := h; refine ⟨A⁻¹, ?_⟩; ext x; simp only [mem_codeMulMatrix_iff]
  exact ⟨fun hx ↦ ⟨x ᵥ* A.1.map (algebraMap F E), ⟨x, hx, rfl⟩, by
      rw [Matrix.vecMul_vecMul, ← Matrix.map_mul]; simp⟩,
    fun ⟨_, ⟨c, hc, rfl⟩, hx⟩ ↦ by rw [Matrix.vecMul_vecMul, ← Matrix.map_mul] at hx; simpa [← hx]⟩

/-- `AreRankCodeEquiv` is transitive. -/
theorem areRankCodeEquiv_trans {n : ℕ} {C₁ C₂ C₃ : TauCeti.LinearCode E (Fin n)}
    (h₁₂ : AreRankCodeEquiv F C₁ C₂) (h₂₃ : AreRankCodeEquiv F C₂ C₃) :
    AreRankCodeEquiv F C₁ C₃ := by
  obtain ⟨A, rfl⟩ := h₁₂; obtain ⟨B, rfl⟩ := h₂₃; refine ⟨A * B, ?_⟩; ext x
  simp only [mem_codeMulMatrix_iff, Units.val_mul, Matrix.map_mul]
  exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, hx⟩ ↦ ⟨c, hc, (Matrix.vecMul_vecMul _ _ _).symm.trans hx⟩,
    fun ⟨c, hc, hx⟩ ↦ ⟨c ᵥ* A.1.map (algebraMap F E), ⟨c, hc, rfl⟩,
      (Matrix.vecMul_vecMul _ _ _).trans hx⟩⟩

/-- Equivalent rank-metric codes have the same `E`-dimension. -/
theorem finrank_eq_of_areRankCodeEquiv {n : ℕ} {C C' : TauCeti.LinearCode E (Fin n)}
    (h : AreRankCodeEquiv F C C') : Module.finrank E C' = Module.finrank E C := by
  obtain ⟨A, rfl⟩ := h; rw [codeMulMatrix_def]
  exact (equivMapOfInjective _ (gl_map_vecMul_injective F A) C).symm.finrank_eq

/-- Equivalent rank-metric codes have the same minimum rank distance. -/
theorem rankMinDist_eq_of_areRankCodeEquiv {n : ℕ} {C C' : TauCeti.LinearCode E (Fin n)}
    (h : AreRankCodeEquiv F C C') : rankMinDist F C' = rankMinDist F C := by
  obtain ⟨A, rfl⟩ := h; rw [rankMinDist_eq_sInf_weight, rankMinDist_eq_sInf_weight]
  congr 1; ext d
  exact ⟨fun ⟨_, hy, hy0, h⟩ ↦ by
      obtain ⟨c, hc, rfl⟩ := (mem_codeMulMatrix_iff F).mp hy
      exact ⟨c, hc, fun h0 ↦ hy0 (by simp [h0]), (rankWeight_vecMul_gl F c A).symm.trans h⟩,
    fun ⟨c, hc, hc0, h⟩ ↦ ⟨c ᵥ* A.1.map (algebraMap F E),
      (mem_codeMulMatrix_iff F).mpr ⟨c, hc, rfl⟩,
      fun h0 ↦ hc0 (gl_map_vecMul_injective F A (by simpa using h0)),
      (rankWeight_vecMul_gl F c A).trans h⟩⟩

/-- Nondegeneracy is preserved under `GL(n, F)`-equivalence. -/
theorem isNondegenerateCode_iff_of_areRankCodeEquiv {n : ℕ} {C C' : TauCeti.LinearCode E (Fin n)}
    (h : AreRankCodeEquiv F C C') : IsNondegenerateCode F C' ↔ IsNondegenerateCode F C := by
  obtain ⟨A, rfl⟩ := h
  have hdim := (equivMapOfInjective (Matrix.vecMulLinear A.1)
    (gl_vecMul_injective A) (codeSupport F C)).symm.finrank_eq
  change codeSupport F (codeMulMatrix F C A.1) = ⊤ ↔ codeSupport F C = ⊤
  rw [codeSupport_codeMulMatrix]
  exact ⟨fun htop ↦ eq_top_of_finrank_eq (by rw [← hdim, htop, finrank_top]),
    fun htop ↦ eq_top_of_finrank_eq (by rw [hdim, htop, finrank_top])⟩

private def colCombMap {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) :
    (Fin n → F) →ₗ[F] (Fin k → E) where
  toFun x i := evalVec F (G.row i) x
  map_add' x y := funext fun i ↦ map_add (evalVec F (G.row i)) x y
  map_smul' r x := funext fun i ↦ map_smul (evalVec F (G.row i)) r x

private lemma range_colCombMap {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) :
    LinearMap.range (colCombMap F G) = systemOfMatrix F G := by
  rw [systemOfMatrix_def]; refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [show colCombMap F G x = ∑ j : Fin n, x j • G.transpose j by
      ext i; simp [colCombMap, evalVec_apply, Finset.sum_apply, Matrix.row_apply']]
    exact sum_mem fun j _ ↦ smul_mem _ (x j) (subset_span (Set.mem_range_self j))
  · rw [span_le]; rintro _ ⟨j, rfl⟩
    classical exact ⟨Pi.single j (1 : F), funext fun i ↦ by
      simp [colCombMap, evalVec_apply, Pi.single_apply, Matrix.row_apply']⟩

private lemma finiteDimensional_systemOfMatrix {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) :
    FiniteDimensional F (systemOfMatrix F G) := by rw [← range_colCombMap F G]; infer_instance

private lemma ker_colCombMap {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) :
    LinearMap.ker (colCombMap F G) = (codeSupport F G.generatedBy).euclideanDual := by
  rw [codeSupport_generatedBy]; ext x; rw [LinearMap.mem_ker, mem_euclideanDual]
  refine ⟨fun hx y hy ↦ ?_, fun hx ↦ funext fun i ↦ ?_⟩
  · have hle : (⨆ i : Fin k, rankSupport F (G.row i)) ≤ (span F {x}).euclideanDual :=
      iSup_le fun i ↦ by
        rw [rankSupport_def, euclideanDual_le_euclideanDual_iff, span_le, Set.singleton_subset_iff]
        exact congrFun hx i
    simpa [dotProduct_comm] using (mem_euclideanDual_span.mp (hle hy)) (Set.mem_singleton x)
  · have hi : x ∈ (rankSupport F (G.row i)).euclideanDual := mem_euclideanDual.mpr fun y hy ↦
      hx y (le_iSup (fun j ↦ rankSupport F (G.row j)) i hy)
    rwa [rankSupport_def, euclideanDual_euclideanDual, LinearMap.mem_ker] at hi

/-- For every generator matrix `G` of `C`, `dim_F (systemOfMatrix F G) = dim_F (codeSupport F C)`.
-/
theorem finrank_systemOfMatrix_eq_finrank_codeSupport {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E} (hG : C.IsGeneratorMatrix G) :
    Module.finrank F (systemOfMatrix F G) = Module.finrank F (codeSupport F C) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (colCombMap F G)
  rw [range_colCombMap, ker_colCombMap, (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG,
    Module.finrank_fin_fun] at h1
  have h2 := finrank_add_finrank_euclideanDual (codeSupport F C); rw [Fintype.card_fin] at h2; omega

/-- A code `C` with generator matrix `G` is nondegenerate iff `dim_F (systemOfMatrix F G) = n`. -/
theorem isNondegenerateCode_iff_finrank_systemOfMatrix {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E} (hG : C.IsGeneratorMatrix G) :
    IsNondegenerateCode F C ↔ Module.finrank F (systemOfMatrix F G) = n := by
  change codeSupport F C = ⊤ ↔ Module.finrank F (systemOfMatrix F G) = n
  rw [finrank_systemOfMatrix_eq_finrank_codeSupport F hG]
  exact ⟨fun h ↦ by rw [h, finrank_top, Module.finrank_fin_fun],
    fun h ↦ eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun, h])⟩

/-- A `k`-dimensional code `C` of length `n` is nondegenerate iff every `k × n` generator matrix
of `C` has `F`-column span of dimension `n`. -/
theorem isNondegenerateCode_iff_forall_generatorMatrix {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} (hk : Module.finrank E C = k) :
    IsNondegenerateCode F C ↔
      ∀ G : Matrix (Fin k) (Fin n) E, C.IsGeneratorMatrix G →
        Module.finrank F (systemOfMatrix F G) = n := by
  refine ⟨fun hnd G hG ↦ (isNondegenerateCode_iff_finrank_systemOfMatrix F hG).mp hnd,
    fun hall ↦ ?_⟩
  obtain ⟨G0, hG0, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  let G : Matrix (Fin k) (Fin n) E := G0.submatrix (finCongr hk.symm) id
  have hG : C.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG0 ⊢
    rw [← hG0, Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows]
    congr 1; ext v; exact ⟨fun ⟨i, hi⟩ ↦ ⟨finCongr hk.symm i, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨finCongr hk i, hi ▸ funext fun j ↦ by simp [G]⟩⟩
  exact (isNondegenerateCode_iff_finrank_systemOfMatrix F hG).mpr (hall G hG)

end RankSupportAndCodeSupport

/-! ### 3. Geometry of Rank-Metric Codes (Systems, Weights, and Duals) -/

section RankSystemsGeometry

variable (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]

/-- A `k × n` generator matrix of a `k`-dimensional code has `E`-linearly independent rows. -/
theorem linearIndependent_row_of_isGeneratorMatrix {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) : LinearIndependent E G.row := by
  have hker : LinearMap.ker G.vecMulLinear = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker G.vecMulLinear
    rw [← Matrix.generatedBy_def, (TauCeti.LinearCode.isGeneratorMatrix_def _ G).mp hG, hk,
      Module.finrank_fin_fun] at hrn; exact finrank_eq_zero.mp (by omega)
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hgm : g ∈ LinearMap.ker G.vecMulLinear := funext fun j ↦ by
    simpa [vecMul, dotProduct, Finset.sum_apply] using congrFun hg j
  rw [hker, mem_bot] at hgm; exact congrFun hgm i

/-- The `F`-column span of a full-row-rank generator matrix of a nondegenerate `[n, k]` code is an
`[n, k]` system. -/
theorem isRankSystem_systemOfMatrix {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {G : Matrix (Fin k) (Fin n) E} (hk : Module.finrank E C = k)
    (hnd : IsNondegenerateCode F C) (hG : C.IsGeneratorMatrix G) :
    IsRankSystem F E n k (systemOfMatrix F G) := by
  refine ⟨(isNondegenerateCode_iff_finrank_systemOfMatrix F hG).mp hnd, ?_⟩
  rw [show span E (systemOfMatrix F G : Set (Fin k → E)) = span E (Set.range G.transpose.row) by
    rw [systemOfMatrix_def]
    exact le_antisymm (span_le.mpr fun _ hy ↦ span_le_restrictScalars F E _ hy)
      (span_mono subset_span)]
  apply eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun, ← Matrix.rank_eq_finrank_span_row, Matrix.rank_transpose,
    ← Matrix.finrank_generatedBy, (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG, hk]

/-- **Unconditional additive form of `th:connection`**: for any `G : Matrix (Fin k) (Fin n) E`
and `x : Fin k → E`, `w(x G) + dim_F (U ∩ x^⊥) = dim_F U`, where `U = systemOfMatrix F G`. -/
theorem rankWeight_vecMul_add_finrank_inf_vecOrth {n k : ℕ} (G : Matrix (Fin k) (Fin n) E)
    (x : Fin k → E) :
    rankWeight F (x ᵥ* G) +
        Module.finrank F ↥(systemOfMatrix F G ⊓ (vecOrth E x).restrictScalars F) =
      Module.finrank F (systemOfMatrix F G) := by
  let φ : systemOfMatrix F G →ₗ[F] E :=
    { toFun := fun u ↦ dotProduct x u.1, map_add' := fun u v ↦ dotProduct_add x u.1 v.1,
      map_smul' := fun r u ↦ by
        change dotProduct x (r • u.1) = r • dotProduct x u.1
        rw [← algebraMap_smul E r u.1, dotProduct_smul, algebraMap_smul] }
  have hcomp : ∀ lam, dotProduct x (colCombMap F G lam) = evalVec F (x ᵥ* G) lam := fun lam ↦ by
    simp only [dotProduct, colCombMap, LinearMap.coe_mk, AddHom.coe_mk, evalVec_apply, vecMul,
      Matrix.row_apply', Algebra.smul_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrange : LinearMap.range φ = LinearMap.range (evalVec F (x ᵥ* G)) := by
    ext y; exact ⟨fun ⟨⟨_, hu⟩, h⟩ ↦
        let ⟨lam, hlam⟩ := (range_colCombMap F G).symm ▸ hu
        ⟨lam, (hcomp lam).symm.trans (hlam.symm ▸ h)⟩,
      fun ⟨lam, h⟩ ↦ ⟨⟨colCombMap F G lam, range_colCombMap F G ▸ ⟨lam, rfl⟩⟩,
        (hcomp lam).trans h⟩⟩
  let eKer : LinearMap.ker φ ≃ₗ[F] ↥(systemOfMatrix F G ⊓ (vecOrth E x).restrictScalars F) :=
    { toFun := fun u ↦ ⟨u.1.1, u.1.2, (mem_vecOrth_iff E).mpr u.2⟩,
      invFun := fun u ↦ ⟨⟨u.1, u.2.1⟩, (mem_vecOrth_iff E).mp u.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have _ := finiteDimensional_systemOfMatrix F G
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rwa [hrange, range_evalVec, ← rankWeight_def, eKer.finrank_eq] at hrn

/-- **Unconditional weight identity (`th:connection`, exact form)**:
`rankWeight F (x ᵥ* G) = dim_F U - dim_F (U ∩ x^⊥)`. -/
theorem rankWeight_vecMul_eq_finrank_sub {n k : ℕ} (G : Matrix (Fin k) (Fin n) E)
    (x : Fin k → E) :
    rankWeight F (x ᵥ* G) =
      Module.finrank F (systemOfMatrix F G) -
        Module.finrank F ↥(systemOfMatrix F G ⊓ (vecOrth E x).restrictScalars F) := by
  have h := rankWeight_vecMul_add_finrank_inf_vecOrth F G x; omega

/-- **Nondegenerate weight identity (`th:connection`, `eq:relweight`)**: for a nondegenerate code
`C` with generator matrix `G`, `rankWeight F (x ᵥ* G) = n - dim_F (U ∩ x^⊥)`. -/
theorem rankWeight_vecMul_eq_length_sub_of_nondegenerate {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hnd : IsNondegenerateCode F C) (hG : C.IsGeneratorMatrix G) (x : Fin k → E) :
    rankWeight F (x ᵥ* G) =
      n - Module.finrank F ↥(systemOfMatrix F G ⊓ (vecOrth E x).restrictScalars F) := by
  rw [rankWeight_vecMul_eq_finrank_sub,
    (isNondegenerateCode_iff_finrank_systemOfMatrix F hG).mp hnd]

variable {F} (E)

/-- `vecOrth E x` of a nonzero `x : Fin k → E` has `E`-dimension `k - 1`. -/
theorem finrank_vecOrth_of_ne_zero {k : ℕ} {x : Fin k → E} (hx : x ≠ 0) :
    Module.finrank E (vecOrth E x) = k - 1 := by
  let f : (Fin k → E) →ₗ[E] E := LinearMap.dotProductBilinForm E k x
  have hrange : LinearMap.range f = ⊤ := by
    obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
      by_contra! hall; exact hx (LinearMap.separatingLeft_dotProductBilinForm E k x fun y ↦ hall y)
    exact eq_top_iff.mpr fun a _ ↦
      ⟨(a * (f y)⁻¹) • y, by rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy, mul_one]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self,
    show LinearMap.ker f = vecOrth E x by ext y; simp [f, mem_vecOrth_iff],
    Module.finrank_fin_fun] at hrn; omega

/-- Every `E`-hyperplane of `Fin k → E` (`k ≥ 1`) is `vecOrth E x` for some nonzero `x`. -/
theorem exists_ne_zero_vecOrth_eq_of_finrank_eq_sub_one {k : ℕ} (hk1 : 1 ≤ k)
    {H : Submodule E (Fin k → E)} (hH : Module.finrank E H = k - 1) :
    ∃ x : Fin k → E, x ≠ 0 ∧ vecOrth E x = H := by
  have hdual := Submodule.finrank_add_finrank_euclideanDual H; rw [hH, Fintype.card_fin] at hdual
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := H.euclideanDual)
    (fun h0 ↦ by rw [h0, finrank_bot] at hdual; omega)
  exact ⟨x, hx0, (eq_of_le_of_finrank_eq
    (fun y hy ↦ (mem_vecOrth_iff E).mpr (dotProduct_comm x y ▸ mem_euclideanDual.mp hx y hy))
    (by rw [hH, finrank_vecOrth_of_ne_zero E hx0])).symm⟩

variable (F) {E}

/-- **`eq:distancedesign`**: for a nondegenerate `[n, k]` code `C` (`k ≥ 1`) with generator matrix
`G` and associated system `U = systemOfMatrix F G`,
`rankMinDist F C = n - sSup { dim_F (U ∩ H) | H is an E-hyperplane of Fin k → E }`. -/
theorem rankMinDist_eq_length_sub_sSup_hyperplane {n k : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hk1 : 1 ≤ k) (hnd : IsNondegenerateCode F C)
    (hG : C.IsGeneratorMatrix G) :
    rankMinDist F C =
      n - sSup {r : ℕ | ∃ H : Submodule E (Fin k → E), Module.finrank E H = k - 1 ∧
        r = Module.finrank F ↥(systemOfMatrix F G ⊓ H.restrictScalars F)} := by
  let S : Set ℕ := {r : ℕ | ∃ H : Submodule E (Fin k → E), Module.finrank E H = k - 1 ∧
    r = Module.finrank F ↥(systemOfMatrix F G ⊓ H.restrictScalars F)}
  have _ := finiteDimensional_systemOfMatrix F G
  have hGeq := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hUdim := (isNondegenerateCode_iff_finrank_systemOfMatrix F hG).mp hnd
  have hli := linearIndependent_row_of_isGeneratorMatrix hk hG
  have hS_ne : S.Nonempty := by
    let x0 : Fin k → E := Pi.single ⟨0, by omega⟩ 1
    exact ⟨_, vecOrth E x0, finrank_vecOrth_of_ne_zero E
      (fun h ↦ by have h0 := congrFun h ⟨0, by omega⟩; simp [x0] at h0), rfl⟩
  have hS_bdd : BddAbove S := ⟨n, fun _ ⟨_, _, hr⟩ ↦ hr ▸ (finrank_mono inf_le_left).trans_eq hUdim⟩
  have hset : {d : ℕ | ∃ c ∈ C, c ≠ 0 ∧ rankWeight F c = d} = (fun r ↦ n - r) '' S := by
    ext d; constructor
    · rintro ⟨c, hc, hc0, rfl⟩; obtain ⟨x, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hGeq.symm ▸ hc)
      exact ⟨_, ⟨vecOrth E x, finrank_vecOrth_of_ne_zero E (fun h0 ↦ hc0 (by simp [h0])), rfl⟩,
        (rankWeight_vecMul_eq_length_sub_of_nondegenerate F hnd hG x).symm⟩
    · rintro ⟨_, ⟨H, hH, rfl⟩, rfl⟩
      obtain ⟨x, hx0, rfl⟩ := exists_ne_zero_vecOrth_eq_of_finrank_eq_sub_one E hk1 hH
      have hc0 : x ᵥ* G ≠ 0 := fun h0 ↦ hx0 <| funext fun i ↦ Fintype.linearIndependent_iff.mp hli x
        (funext fun j ↦ by simpa [vecMul, dotProduct, Finset.sum_apply] using congrFun h0 j) i
      exact ⟨x ᵥ* G, hGeq ▸ Matrix.mem_generatedBy_iff.mpr ⟨x, rfl⟩, hc0,
        rankWeight_vecMul_eq_length_sub_of_nondegenerate F hnd hG x⟩
  rw [rankMinDist_eq_sInf_weight, hset]
  exact le_antisymm (Nat.sInf_le ⟨sSup S, Nat.sSup_mem hS_ne hS_bdd, rfl⟩)
    (le_csInf (hS_ne.image _) fun _ ⟨r, hr, h⟩ ↦ h ▸ Nat.sub_le_sub_left (le_csSup hS_bdd hr) n)

/-- Right multiplication of a generator matrix by `A ∈ GL(n, F)` preserves `systemOfMatrix`. -/
theorem systemOfMatrix_mul_map_gl {n k : ℕ} (G : Matrix (Fin k) (Fin n) E)
    (A : Matrix.GeneralLinearGroup (Fin n) F) :
    systemOfMatrix F (G * A.1.map (algebraMap F E)) = systemOfMatrix F G := by
  have hle : ∀ (M : Matrix (Fin k) (Fin n) E) (P : Matrix (Fin n) (Fin n) F),
      systemOfMatrix F (M * P.map (algebraMap F E)) ≤ systemOfMatrix F M := fun M P ↦ by
    rw [systemOfMatrix_def, systemOfMatrix_def, span_le]; rintro _ ⟨j, rfl⟩
    rw [show (M * P.map (algebraMap F E)).transpose j = ∑ l : Fin n, P l j • M.transpose l by
      ext i; simp [Matrix.mul_apply, Algebra.smul_def, mul_comm, Finset.sum_apply]]
    exact sum_mem fun l _ ↦ smul_mem _ (P l j) (subset_span (Set.mem_range_self l))
  refine le_antisymm (hle G A.1) ?_
  have hinv := hle (G * A.1.map (algebraMap F E)) A⁻¹.1
  rw [Matrix.mul_assoc, ← Matrix.map_mul] at hinv; simpa using hinv

/-- Left multiplication of a generator matrix by `B ∈ GL(k, E)` multiplies `systemOfMatrix` on the
right by `Bᵀ`. -/
theorem systemOfMatrix_gl_mul {n k : ℕ} (B : Matrix.GeneralLinearGroup (Fin k) E)
    (G : Matrix (Fin k) (Fin n) E) :
    systemOfMatrix F (B.1 * G) = systemMulMatrix E (systemOfMatrix F G) B.1.transpose := by
  rw [systemOfMatrix_def, systemMulMatrix_def, systemOfMatrix_def, map_span]; congr 1; ext y
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨G.transpose j, ⟨j, rfl⟩, hj ▸ funext fun i ↦ by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]⟩,
    fun ⟨_, ⟨j, rfl⟩, hy⟩ ↦ ⟨j, hy ▸ funext fun i ↦ by
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]⟩⟩

private def glTranspose {K : Type*} [Field K] {k : ℕ} (B : Matrix.GeneralLinearGroup (Fin k) K) :
    Matrix.GeneralLinearGroup (Fin k) K :=
  ⟨B.1.transpose, B⁻¹.1.transpose, by rw [← Matrix.transpose_mul]; simp,
    by rw [← Matrix.transpose_mul]; simp⟩

/-- Right multiplication of a generator matrix corresponds to `codeMulMatrix`. -/
theorem generatedBy_mul_right {n k : ℕ} (G : Matrix (Fin k) (Fin n) E)
    (A : Matrix (Fin n) (Fin n) F) :
    (G * A.map (algebraMap F E)).generatedBy = codeMulMatrix F G.generatedBy A := by
  ext y; simp only [Matrix.mem_generatedBy_iff, mem_codeMulMatrix_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a ᵥ* G, ⟨a, rfl⟩, ha ▸ Matrix.vecMul_vecMul _ _ _⟩,
    fun ⟨_, ⟨a, rfl⟩, hy⟩ ↦ ⟨a, hy ▸ (Matrix.vecMul_vecMul _ _ _).symm⟩⟩

/-- Left multiplication of a generator matrix by `B ∈ GL(k, E)` preserves `generatedBy`. -/
theorem generatedBy_gl_mul {n k : ℕ} (B : Matrix.GeneralLinearGroup (Fin k) E)
    (G : Matrix (Fin k) (Fin n) E) : (B.1 * G).generatedBy = G.generatedBy := by
  ext y; simp only [Matrix.mem_generatedBy_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a ᵥ* B.1, ha ▸ Matrix.vecMul_vecMul a B.1 G⟩,
    fun ⟨a, ha⟩ ↦ ⟨a ᵥ* B⁻¹.1, by rw [Matrix.vecMul_vecMul]; simpa using ha⟩⟩

private noncomputable def linEquivToGL {K : Type*} [Field K] {n : ℕ}
    (T : (Fin n → K) ≃ₗ[K] (Fin n → K)) : Matrix.GeneralLinearGroup (Fin n) K := by
  classical
  let mat : ((Fin n → K) →ₗ[K] (Fin n → K)) → Matrix (Fin n) (Fin n) K :=
    fun U ↦ Matrix.of fun i j ↦ U (Pi.single j 1) i
  have hmul : ∀ U x, mat U *ᵥ x = U x := fun U x ↦ by
    conv_rhs => rw [show x = ∑ j : Fin n, x j • Pi.single j (1 : K) by
      ext i; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    ext i; simp [mat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hprod : ∀ U V : (Fin n → K) →ₗ[K] (Fin n → K), (∀ x, U (V x) = x) → mat U * mat V = 1 :=
    fun U V hUV ↦ by
      ext i j; have h : (mat U * mat V) *ᵥ Pi.single j 1 = Pi.single j 1 := by
        rw [← Matrix.mulVec_mulVec, hmul, hmul, hUV]
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using congrFun h i
  exact ⟨mat T.toLinearMap, mat T.symm.toLinearMap,
    hprod _ _ T.apply_symm_apply, hprod _ _ T.symm_apply_apply⟩

/-- **`rk: changebasissystem` (Part 1)**: `C'` is `GL(n, F)`-equivalent to `C` iff `C'` has a
generator matrix `B * G * A` with `B ∈ GL(k, E)` and `A ∈ GL(n, F)`. -/
theorem areRankCodeEquiv_iff_exists_generatorMatrix_mul {n k : ℕ}
    {C C' : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hG : C.IsGeneratorMatrix G) :
    AreRankCodeEquiv F C C' ↔
      ∃ (B : Matrix.GeneralLinearGroup (Fin k) E) (A : Matrix.GeneralLinearGroup (Fin n) F),
        C'.IsGeneratorMatrix (B.1 * G * A.1.map (algebraMap F E)) := by
  have hGeq := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  exact ⟨fun ⟨A, hA⟩ ↦ ⟨1, A, by
      rw [hA, TauCeti.LinearCode.isGeneratorMatrix_def, Units.val_one, Matrix.one_mul,
        generatedBy_mul_right, hGeq]⟩,
    fun ⟨B, A, hG'⟩ ↦ ⟨A, by
      rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C' _).mp hG', generatedBy_mul_right,
        generatedBy_gl_mul, hGeq]⟩⟩

/-- **`rk: changebasissystem` (Part 2)**: if `G` and `G'` are `k × n` generator matrices of
equivalent `k`-dimensional codes `C` and `C'`, then `G' = B * G * A` for some `B ∈ GL(k, E)` and
`A ∈ GL(n, F)`. -/
theorem exists_gl_mul_of_isGeneratorMatrix_of_areRankCodeEquiv {n k : ℕ}
    {C C' : TauCeti.LinearCode E (Fin n)} {G G' : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) (hG' : C'.IsGeneratorMatrix G')
    (heq : AreRankCodeEquiv F C C') :
    ∃ (B : Matrix.GeneralLinearGroup (Fin k) E) (A : Matrix.GeneralLinearGroup (Fin n) F),
      G' = B.1 * G * A.1.map (algebraMap F E) := by
  obtain ⟨A, rfl⟩ := heq
  let G₁ : Matrix (Fin k) (Fin n) E := G * A.1.map (algebraMap F E)
  have hG₁ : (codeMulMatrix F C A.1).IsGeneratorMatrix G₁ := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, generatedBy_mul_right,
      (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
  have hdim' := (finrank_eq_of_areRankCodeEquiv F ⟨A, rfl⟩).trans hk
  let e₁ := hG₁.encodingEquiv (linearIndependent_row_of_isGeneratorMatrix hdim' hG₁)
  let e' := hG'.encodingEquiv (linearIndependent_row_of_isGeneratorMatrix hdim' hG')
  let S : (Fin k → E) ≃ₗ[E] (Fin k → E) := e'.trans e₁.symm
  let B := glTranspose (linEquivToGL S)
  refine ⟨B, A, ?_⟩
  classical
  ext i j
  have hSi : (e₁ (S (Pi.single i 1))).1 j = (e' (Pi.single i 1)).1 j := by
    change (e₁ (e₁.symm (e' (Pi.single i 1)))).1 j = _; rw [e₁.apply_symm_apply]
  rw [TauCeti.LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply,
    TauCeti.LinearCode.IsGeneratorMatrix.coe_encodingEquiv_apply] at hSi
  rw [show (Pi.single i 1 ᵥ* G') j = G' i j by simp [vecMul, dotProduct, Pi.single_apply],
    show (S (Pi.single i 1) ᵥ* G₁) j = (B.1 * G * A.1.map (algebraMap F E)) i j by
      rw [Matrix.mul_assoc]; change (S (Pi.single i 1) ᵥ* G₁) j = (B.1 * G₁) i j
      simp [B, glTranspose, linEquivToGL, vecMul, dotProduct, Matrix.mul_apply]] at hSi
  exact hSi.symm

/-- **`rk: changebasissystem` (Part 3)**: two generator matrices with the same associated system
generate `GL(n, F)`-equivalent codes. -/
theorem areRankCodeEquiv_of_systemOfMatrix_eq {n k : ℕ} {G G' : Matrix (Fin k) (Fin n) E}
    (h : systemOfMatrix F G = systemOfMatrix F G') :
    AreRankCodeEquiv F G.generatedBy G'.generatedBy := by
  have _ := finiteDimensional_systemOfMatrix F G
  let f := (colCombMap F G).codRestrict (systemOfMatrix F G) fun x ↦
    range_colCombMap F G ▸ LinearMap.mem_range_self _ x
  let g := (colCombMap F G').codRestrict (systemOfMatrix F G) fun x ↦
    h ▸ range_colCombMap F G' ▸ LinearMap.mem_range_self _ x
  have hfs : Function.Surjective f := fun ⟨_, hu⟩ ↦
    let ⟨x, hx⟩ := (range_colCombMap F G).symm ▸ hu; ⟨x, Subtype.ext hx⟩
  have hgs : Function.Surjective g := fun ⟨_, hu⟩ ↦
    let ⟨x, hx⟩ := (h.trans (range_colCombMap F G').symm) ▸ hu; ⟨x, Subtype.ext hx⟩
  obtain ⟨Kf, hKf⟩ := Submodule.exists_isCompl (LinearMap.ker f)
  obtain ⟨Kg, hKg⟩ := Submodule.exists_isCompl (LinearMap.ker g)
  have hkd : Module.finrank F (LinearMap.ker g) = Module.finrank F (LinearMap.ker f) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr hfs] at h1; rw [LinearMap.range_eq_top.mpr hgs] at h2; omega
  have hbij : ∀ (hm : (Fin n → F) →ₗ[F] systemOfMatrix F G) (K : Submodule F (Fin n → F)),
      Function.Surjective hm → IsCompl (LinearMap.ker hm) K →
      Function.Bijective (hm.domRestrict K) := fun hm K hs hc ↦
    ⟨(injective_iff_map_eq_zero _).mpr fun ⟨_, hx⟩ h0 ↦
      Subtype.ext ((Submodule.mem_bot F).mp (hc.inf_eq_bot ▸ ⟨h0, hx⟩)), fun u ↦ by
      obtain ⟨x, rfl⟩ := hs u; have hx : x ∈ LinearMap.ker hm ⊔ K := hc.sup_eq_top ▸ trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
      exact ⟨⟨b, hb⟩, by rw [← hab, map_add, LinearMap.mem_ker.mp ha, zero_add]; rfl⟩⟩
  let efK := LinearEquiv.ofBijective (f.domRestrict Kf) (hbij f Kf hfs hKf)
  let egK := LinearEquiv.ofBijective (g.domRestrict Kg) (hbij g Kg hgs hKg)
  let eG := Submodule.prodEquivOfIsCompl _ _ hKg
  let T := eG.symm.trans (((LinearEquiv.ofFinrankEq _ _ hkd).prodCongr (egK.trans efK.symm)).trans
    (Submodule.prodEquivOfIsCompl _ _ hKf))
  have hfT : ∀ x, f (T x) = g x := fun x ↦ by
    obtain ⟨⟨a, b⟩, rfl⟩ := eG.surjective x
    have h0 : f (efK.symm (egK b)).1 = g b.1 := efK.apply_symm_apply (egK b)
    simpa [T, eG, Submodule.coe_prodEquivOfIsCompl', map_add, LinearMap.mem_ker.mp a.2,
      LinearMap.mem_ker.mp (LinearEquiv.ofFinrankEq _ _ hkd a).2] using h0
  refine ⟨linEquivToGL T, ?_⟩; rw [← generatedBy_mul_right]; congr 1
  classical
  ext i j
  have hij := congrFun (congrArg Subtype.val (hfT (Pi.single j 1))) i
  rw [show (f (T (Pi.single j 1))).1 i = (G * (linEquivToGL T).1.map (algebraMap F E)) i j by
      change evalVec F (G.row i) (T (Pi.single j 1)) = _
      simp [linEquivToGL, evalVec_apply, Matrix.mul_apply, Matrix.row_apply',
        Algebra.smul_def, mul_comm],
    show (g (Pi.single j 1)).1 i = G' i j by
      simp [g, colCombMap, evalVec_apply, Pi.single_apply, Matrix.row_apply']] at hij
  exact hij.symm

/-- **`rk: changebasissystem` (Part 4)**: equivalent codes have `GL(k, E)`-equivalent associated
systems. -/
theorem areSystemEquiv_of_areRankCodeEquiv {n k : ℕ}
    {C C' : TauCeti.LinearCode E (Fin n)} {G G' : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) (hG' : C'.IsGeneratorMatrix G')
    (heq : AreRankCodeEquiv F C C') :
    AreSystemEquiv E (systemOfMatrix F G) (systemOfMatrix F G') := by
  obtain ⟨B, A, rfl⟩ := exists_gl_mul_of_isGeneratorMatrix_of_areRankCodeEquiv F hk hG hG' heq
  exact ⟨glTranspose B, by rw [systemOfMatrix_mul_map_gl, systemOfMatrix_gl_mul]; rfl⟩

/-- Two `k`-dimensional codes are `GL(n, F)`-equivalent iff their associated systems are
`GL(k, E)`-equivalent. -/
theorem areRankCodeEquiv_iff_areSystemEquiv {n k : ℕ}
    {C C' : TauCeti.LinearCode E (Fin n)} {G G' : Matrix (Fin k) (Fin n) E}
    (hk : Module.finrank E C = k) (hG : C.IsGeneratorMatrix G) (hG' : C'.IsGeneratorMatrix G') :
    AreRankCodeEquiv F C C' ↔ AreSystemEquiv E (systemOfMatrix F G) (systemOfMatrix F G') := by
  refine ⟨areSystemEquiv_of_areRankCodeEquiv F hk hG hG', fun ⟨B, hU⟩ ↦ ?_⟩
  rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG,
    ← (TauCeti.LinearCode.isGeneratorMatrix_def C' G').mp hG', ← generatedBy_gl_mul (glTranspose B)]
  exact areRankCodeEquiv_of_systemOfMatrix_eq F
    (by rw [hU, systemOfMatrix_gl_mul]; simp [glTranspose])

/-- **Unconditional dual-weight identity**: for any finite extension `E / F` with nonzero trace,
any `G : Matrix (Fin k) (Fin n) E`, and any nonzero `x : Fin k → E`,
`dim_F (U^{⊥'} ∩ ⟨x⟩_E) + w(x G) = [E : F]`. -/
theorem finrank_traceDual_inf_span_add_rankWeight [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) {n k : ℕ} (G : Matrix (Fin k) (Fin n) E)
    {x : Fin k → E} (hx : x ≠ 0) :
    Module.finrank F ↥(traceDual F (systemOfMatrix F G) ⊓ (span E {x}).restrictScalars F) +
      rankWeight F (x ᵥ* G) = Module.finrank F E := by
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
    subst hk0; exact hx (funext fun i ↦ Fin.elim0 i)
  let B := LinearMap.dotProductBilinForm E k
  have horth : (vecOrth E x).orthogonalBilin B = span E {x} := by
    rw [show vecOrth E x = (span E {x}).orthogonalBilin B by
      ext y; simp [B, mem_orthogonalBilin_span, mem_vecOrth_iff]]
    exact LinearMap.BilinForm.orthogonal_orthogonal
      (LinearMap.nondegenerate_dotProductBilinForm E k)
      (LinearMap.isRefl_dotProductBilinForm E k) _
  have hpolv := LinearMap.finrank_inf_orthogonalBilin_traceComposeSesqForm_add
    (B := B) (ρF := RingHom.id F) (fun _ ↦ rfl) htr Function.surjective_id Function.surjective_id
    (LinearMap.nondegenerate_dotProductBilinForm E k) (vecOrth E x) (systemOfMatrix F G)
  rw [horth, ← traceDotBilin_def, ← traceDual_def, finrank_vecOrth_of_ne_zero E hx,
    Module.finrank_fin_fun] at hpolv
  have hconn := rankWeight_vecMul_add_finrank_inf_vecOrth F G x
  have hkm : (k - 1) * Module.finrank F E + Module.finrank F E = k * Module.finrank F E := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hk1]
  omega

/-- **`eq:relationweightdual` (L476–484)**: for a nondegenerate `[n, k]` code `C` with generator
matrix `G` and associated system `U = systemOfMatrix F G`, every nonzero `x : Fin k → E` and `i`
satisfy the three-way weight equivalence. -/
theorem rankWeight_eq_iff_inf_vecOrth_and_traceDual [FiniteDimensional F E]
    (htr : Algebra.trace F E ≠ 0) {n k : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    {G : Matrix (Fin k) (Fin n) E} (hnd : IsNondegenerateCode F C) (hG : C.IsGeneratorMatrix G)
    {x : Fin k → E} (hx : x ≠ 0) (i : ℕ) :
    (rankWeight F (x ᵥ* G) = i ↔
        Module.finrank F ↥(systemOfMatrix F G ⊓ (vecOrth E x).restrictScalars F) = n - i ∧ i ≤ n) ∧
      (rankWeight F (x ᵥ* G) = i ↔
        Module.finrank F ↥(traceDual F (systemOfMatrix F G) ⊓ (span E {x}).restrictScalars F) =
          Module.finrank F E - i ∧ i ≤ Module.finrank F E) := by
  have hconn := rankWeight_vecMul_add_finrank_inf_vecOrth F G x
  rw [(isNondegenerateCode_iff_finrank_systemOfMatrix F hG).mp hnd] at hconn
  have hdual := finrank_traceDual_inf_span_add_rankWeight F htr G hx
  constructor <;> constructor <;> intro h <;> omega

end RankSystemsGeometry

end Papers.arxiv_2406_19026

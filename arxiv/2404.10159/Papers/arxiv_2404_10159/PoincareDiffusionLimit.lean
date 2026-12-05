module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.DiffusionLimit

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# 1D Diffusion Equivalence, Poincaré Bound, and Erratum Witness

Formalizes the 1D equivalence, multi-dimensional Poincaré bound, Problem 3.1 remark, and
erratum/non-vacuity witnesses of Section 3.2--3.3 of `arXiv:2404.10159v1`
(`asymp.tex:197-212, 228-240`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **1D equivalence and multi-dimensional $\mathcal{O}(h)$ Poincaré bound**: `IsOneDimAlong`,
   constancy of the active derivative for $\mathbb{Q}_1$ functions constant in the transverse
   directions, equivalence of all three diffusion discretizations in 1D, and the mesh-explicit
   local Poincaré inequality `poincare_uniformCubePartition` on `uniformCubePartition M hM`
   giving `sum_partialDerivBroken_sub_cellAvgPartialDeriv_sq_le`.
2. **Erratum witness, Problem 3.1 remark, and joint non-vacuity**: explicit counterexample
   `literalCellAvg_identity_false` refuting `asymp.tex:197-200` without $|K|^{-1}$
   ($1/4 \ne 1/32$), heterogeneous $P_N$-DG diffusion limit `existsUnique_asympLimit_heter_one`,
   and non-degenerate nonzero-solution witness `exists_nondegenerate_diffusionLimit_witness`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal ContDiff Matrix Real RealInnerProductSpace Topology

namespace Papers.arxiv_2404_10159

local notation "T3" => UnitAddTorus (Fin 3)

/-! ### Section 3: 1D Equivalence and Multi-Dimensional Poincaré Bound (`asymp.tex:212`) -/

section OneDimAndPoincare

/-- Predicate asserting that a broken polynomial `v` varies only along coordinate axis `a`,
i.e., `partialDerivBroken i v = 0` for all `i ≠ a`. -/
def IsOneDimAlong (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (k : ℕ)
    (a : Fin 3) (v : BrokenPoly T kind k) : Prop :=
  ∀ i : Fin 3, i ≠ a → partialDerivBroken i v = 0

/-- Explicit definitional expansion of `IsOneDimAlong`. -/
lemma isOneDimAlong_def (T : PeriodicPolyhedralPartition) (kind : PolyElementKind) (k : ℕ)
    (a : Fin 3) (v : BrokenPoly T kind k) :
    IsOneDimAlong T kind k a v = (∀ i : Fin 3, i ≠ a → partialDerivBroken i v = 0) := by rfl

/-- Characterization equivalence for `IsOneDimAlong`. -/
lemma isOneDimAlong_iff {T : PeriodicPolyhedralPartition} {kind : PolyElementKind} {k : ℕ}
    {a : Fin 3} {v : BrokenPoly T kind k} :
    IsOneDimAlong T kind k a v ↔ ∀ i : Fin 3, i ≠ a → partialDerivBroken i v = 0 := by rfl

private lemma rect_one_affine_along_axis {p : E3 → ℝ} (hp : p ∈ localPolySpace .rectangular 1)
    (a : Fin 3) (x : E3) :
    ∃ c₀ c₁ : ℝ, ∀ t : ℝ, p (x + t • EuclideanSpace.single a (1 : ℝ)) = c₀ + c₁ * t := by
  rw [localPolySpace_rectangular, FiniteElement.coordPolySubmodule_def] at hp
  refine Submodule.span_induction ?_ ⟨0, 0, fun _ ↦ by simp⟩ ?_ ?_ hp
  · rintro _ ⟨α, hα, rfl⟩
    let e : E3 := EuclideanSpace.single a (1 : ℝ)
    let C : ℝ := ∏ j ∈ Finset.univ.erase a, (x j) ^ (α j)
    have hpow : α a = 0 ∨ α a = 1 := by have := hα a; omega
    have hrest (t : ℝ) : ∏ j ∈ Finset.univ.erase a, ((x + t • e) j) ^ (α j) = C :=
      Finset.prod_congr rfl fun j hj ↦ by simp [e, EuclideanSpace.single, Finset.ne_of_mem_erase hj]
    have hself (t : ℝ) : (x + t • e) a = x a + t := by simp [e, EuclideanSpace.single]
    rcases hpow with ha0 | ha1
    · refine ⟨C, 0, fun t ↦ ?_⟩
      rw [FiniteElement.monomialFun_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        hrest t, ha0, pow_zero, one_mul]; ring
    · refine ⟨C * x a, C, fun t ↦ ?_⟩
      rw [FiniteElement.monomialFun_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        hrest t, ha1, pow_one, hself t]; ring
  · rintro f₁ f₂ _ _ ⟨c₀, c₁, hc⟩ ⟨d₀, d₁, hd⟩
    exact ⟨c₀ + d₀, c₁ + d₁, fun t ↦ by simp only [Pi.add_apply, hc t, hd t]; ring⟩
  · rintro r f₁ _ ⟨c₀, c₁, hc⟩
    exact ⟨r * c₀, r * c₁, fun t ↦ by simp only [Pi.smul_apply, smul_eq_mul, hc t]; ring⟩

/-- Any $\mathbb{Q}_1$ polynomial whose partial derivatives vanish in the two directions
transverse to `a` has globally constant partial derivative $\partial_a p$. -/
theorem partialDeriv_const_of_rectangular_one_of_other_zero {p : E3 → ℝ}
    (hp : p ∈ localPolySpace .rectangular 1) {a : Fin 3}
    (hother : ∀ j : Fin 3, j ≠ a →
      ∀ x : E3, fderiv ℝ p x (EuclideanSpace.single j (1 : ℝ)) = 0) :
    ∃ c : ℝ, ∀ x : E3, fderiv ℝ p x (EuclideanSpace.single a (1 : ℝ)) = c := by
  let q : E3 → ℝ := fun x ↦ fderiv ℝ p x (EuclideanSpace.single a (1 : ℝ))
  have hp_cd : ContDiff ℝ (⊤ : ℕ∞) p := contDiff_of_mem_localPolySpace hp
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_of_mem_localPolySpace (partialDeriv_mem_localPolySpace hp a)
  have hq_deriv_a (x : E3) : fderiv ℝ q x (EuclideanSpace.single a (1 : ℝ)) = 0 := by
    obtain ⟨c₀, c₁, hc⟩ := rect_one_affine_along_axis hp a x
    have hd_val (t : ℝ) : q (x + t • EuclideanSpace.single a (1 : ℝ)) = c₁ := by
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • EuclideanSpace.single a (1 : ℝ))
          (EuclideanSpace.single a (1 : ℝ)) t := by
        simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single a (1 : ℝ))).const_add x
      have hf := (hp_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline
      change HasDerivAt (fun s : ℝ ↦ p (x + s • EuclideanSpace.single a (1 : ℝ))) _ t at hf
      rw [funext hc] at hf
      exact hf.unique (by simpa using ((hasDerivAt_id t).const_mul c₁).const_add c₀)
    have hline0 : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single a (1 : ℝ))
        (EuclideanSpace.single a (1 : ℝ)) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single a (1 : ℝ))).const_add x
    have hq0 :=
      (hq_cd.differentiable (by simp)
        (x + (0 : ℝ) • EuclideanSpace.single a 1)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline0
    change HasDerivAt (fun t : ℝ ↦ q (x + t • EuclideanSpace.single a (1 : ℝ))) _ (0 : ℝ) at hq0
    rw [funext hd_val] at hq0
    simpa using hq0.unique (hasDerivAt_const (0 : ℝ) c₁)
  have hfd_apply (x v w : E3) :
      fderiv ℝ (fun y ↦ fderiv ℝ p y v) x w = fderiv ℝ (fderiv ℝ p) x w v := by
    have hd : HasFDerivAt (fderiv ℝ p) (fderiv ℝ (fderiv ℝ p) x) x :=
      ((hp_cd.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x).hasFDerivAt
    have hclm := congrArg (fun L : E3 →L[ℝ] ℝ ↦ L w) (hd.clm_apply (hasFDerivAt_const v x)).fderiv
    simpa using hclm
  have hq_deriv_other (x : E3) {j : Fin 3} (hj : j ≠ a) :
      fderiv ℝ q x (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    have hp2 : ContDiffAt ℝ 2 p x := (hp_cd.of_le (by simp)).contDiffAt
    have hsymm := (hp2.isSymmSndFDerivAt (by simp))
      (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single a (1 : ℝ))
    have hzero : fderiv ℝ (fun y : E3 ↦ fderiv ℝ p y (EuclideanSpace.single j (1 : ℝ))) x
        (EuclideanSpace.single a (1 : ℝ)) = 0 := by
      rw [funext (hother j hj)]; simp
    rw [show q = fun y ↦ fderiv ℝ p y (EuclideanSpace.single a (1 : ℝ)) from rfl,
      hfd_apply, hsymm, ← hfd_apply, hzero]
  have hq_fderiv_zero (x : E3) : fderiv ℝ q x = 0 := by
    ext v
    have hv : v = ∑ j : Fin 3, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext m; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    rcases eq_or_ne j a with rfl | hj
    · rw [hq_deriv_a x, mul_zero]
    · rw [hq_deriv_other x hj, mul_zero]
  exact ⟨q 0, fun x ↦
    is_const_of_fderiv_eq_zero (hq_cd.differentiable (by simp)) hq_fderiv_zero x 0⟩

/-- On any 1D $\mathbb{Q}_1$ broken polynomial `IsOneDimAlong T .rectangular 1 a v`,
`cellAvgPartialDeriv T .rectangular 1 i v` agrees pointwise on every cell with
`partialDerivBroken i v`. -/
theorem cellAvgPartialDeriv_eq_partialDerivBroken_of_isOneDimAlong
    {T : PeriodicPolyhedralPartition} {a : Fin 3} {v : BrokenPoly T .rectangular 1}
    (hv : IsOneDimAlong T .rectangular 1 a v) (i : Fin 3) (K : T.Cell) (x : E3) :
    ((cellAvgPartialDeriv T .rectangular 1 i v).cellPoly K : E3 → ℝ) x =
      ((partialDerivBroken i v).cellPoly K : E3 → ℝ) x := by
  rw [cellPoly_cellAvgPartialDeriv_apply]
  rcases eq_or_ne i a with rfl | hi
  · have hother : ∀ j : Fin 3, j ≠ i → ∀ y : E3,
        fderiv ℝ (v.cellPoly K : E3 → ℝ) y (EuclideanSpace.single j (1 : ℝ)) = 0 := fun j hj y ↦ by
      simpa using congrArg (fun w : BrokenPoly T .rectangular 1 ↦ (w.cellPoly K : E3 → ℝ) y)
        (hv j hj)
    obtain ⟨c, hc⟩ := partialDeriv_const_of_rectangular_one_of_other_zero (v.cellPoly K).2 hother
    rw [cellAvgVal_eq_const _ K (fun y ↦ by simpa using hc y)]
    simpa using (hc x).symm
  · have hzero : ∀ y : E3, ((partialDerivBroken i v).cellPoly K : E3 → ℝ) y = 0 := fun y ↦ by
      simpa using congrArg (fun w : BrokenPoly T .rectangular 1 ↦ (w.cellPoly K : E3 → ℝ) y)
        (hv i hi)
    rw [cellAvgVal_eq_const _ K hzero, hzero x]

/-- Lifted equality `liftBrokenPoly (Nat.zero_le 1) (cellAvgPartialDeriv ...) = partialDerivBroken`
for 1D $\mathbb{Q}_1$ broken polynomials. -/
theorem liftBrokenPoly_cellAvgPartialDeriv_eq_of_isOneDimAlong
    {T : PeriodicPolyhedralPartition} {a : Fin 3} {v : BrokenPoly T .rectangular 1}
    (hv : IsOneDimAlong T .rectangular 1 a v) (i : Fin 3) :
    liftBrokenPoly (Nat.zero_le 1) (cellAvgPartialDeriv T .rectangular 1 i v) =
      partialDerivBroken i v := by
  ext K x; rw [cellPoly_liftBrokenPoly_apply]
  exact cellAvgPartialDeriv_eq_partialDerivBroken_of_isOneDimAlong hv i K x

/-- 1D equivalence (`asymp.tex:212`): on any $\mathbb{Q}_1$ solution varying along a single
coordinate axis `a`, `\eqref{eq:diff_fem}` is equivalent to `\eqref{eq:diff_fem_avg}`. -/
theorem isDiffusionCG1Solution_iff_isAvgDiffusionCG1Solution_of_isOneDimAlong
    {T : PeriodicPolyhedralPartition} {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    {a : Fin 3} {φ₀ : continuousPeriodicSubmodule T .rectangular 1}
    (h1d : IsOneDimAlong T .rectangular 1 a φ₀.1) :
    IsDiffusionCG1Solution T .rectangular σ_t_K σ_a_K f φ₀ ↔
      IsAvgDiffusionCG1Solution T .rectangular σ_t_K σ_a_K f φ₀ := by
  have heq (v₀ : continuousPeriodicSubmodule T .rectangular 1) (K : T.Cell) (i : Fin 3) :
      ∫ x in T.cellOpen K, ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
          ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x =
        ∫ x in T.cellOpen K, ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
          ((cellAvgPartialDeriv T .rectangular 1 i v₀.1).cellPoly K : E3 → ℝ) x := by
    have hphi (g : E3 → ℝ) :
        ∫ x in T.cellOpen K, ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x * g x =
          ∫ x in T.cellOpen K,
            ((cellAvgPartialDeriv T .rectangular 1 i φ₀.1).cellPoly K : E3 → ℝ) x * g x :=
      setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ congrArg (· * g x)
        (cellAvgPartialDeriv_eq_partialDerivBroken_of_isOneDimAlong h1d i K x).symm
    rw [hphi _, hphi _]
    exact setIntegral_cellOpen_const_mul_partialDerivBroken_eq T .rectangular 1
      (cellAvgPartialDeriv T .rectangular 1 i φ₀.1) v₀.1 K i
  rw [isDiffusionCG1Solution_iff, isAvgDiffusionCG1Solution_iff]
  refine forall_congr' fun v₀ ↦ Eq.congr (Finset.sum_congr rfl fun K _ ↦ ?_) rfl
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ heq v₀ K i

/-- 1D equivalence (`asymp.tex:212`): on any $\mathbb{Q}_1$ solution varying along a single
coordinate axis `a`, `\eqref{eq:diff_fem}` is equivalent to `\eqref{eq:diff_fem_avgnew}`. -/
theorem isDiffusionCG1Solution_iff_isSymmAvgDiffusionCG1Solution_of_isOneDimAlong
    {T : PeriodicPolyhedralPartition} {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    {a : Fin 3} {φ₀ : continuousPeriodicSubmodule T .rectangular 1}
    (h1d : IsOneDimAlong T .rectangular 1 a φ₀.1) :
    IsDiffusionCG1Solution T .rectangular σ_t_K σ_a_K f φ₀ ↔
      IsSymmAvgDiffusionCG1Solution T .rectangular σ_t_K σ_a_K f φ₀ :=
  (isDiffusionCG1Solution_iff_isAvgDiffusionCG1Solution_of_isOneDimAlong h1d).trans
    isSymmAvgDiffusionCG1Solution_iff_isAvgDiffusionCG1Solution.symm

/-- `periodicHatBrokenPoly k hk` is genuinely 1D along axis `0`. -/
theorem periodicHatBrokenPoly_isOneDimAlong {k : ℕ} (hk : 1 ≤ k) :
    IsOneDimAlong (uniformCubePartition 2 (by norm_num)) .rectangular k 0
      (periodicHatBrokenPoly k hk) := by
  intro i hi; ext K x
  simp only [cellPoly_partialDerivBroken_apply, cellPoly_zero, Submodule.coe_zero, Pi.zero_apply]
  have hfun : ((periodicHatBrokenPoly k hk).cellPoly K : E3 → ℝ) =
      if K 0 = 0 then (fun y : E3 ↦ 2 * y 0) else (fun y : E3 ↦ 2 - 2 * y 0) := by
    ext y; rw [periodicHatBrokenPoly_apply]; split_ifs <;> rfl
  have hp0 : HasFDerivAt (fun y : E3 ↦ 2 * y 0) ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.const_mul 2)
  have hp1 : HasFDerivAt (fun y : E3 ↦ 2 - 2 * y 0)
      (-((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0)) x :=
    ((hasFDerivAt_const (2 : ℝ) x).sub
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.const_mul 2)).congr_fderiv
      (by ext v; simp)
  rw [hfun]; split_ifs
  · rw [hp0.fderiv]; simp [EuclideanSpace.single, hi.symm]
  · rw [hp1.fderiv]; simp [EuclideanSpace.single, hi.symm]

private lemma integrable_sub_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f h : α → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hh : Integrable h μ) (hh2 : Integrable (fun x ↦ h x ^ 2) μ) :
    Integrable (fun x ↦ (f x - h x) ^ 2) μ := by
  have hcross : Integrable (fun x ↦ f x * h x) μ := by
    refine Integrable.mono' ((hf2.add hh2).div_const 2)
      (hf.aestronglyMeasurable.mul hh.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (f x), sq_abs (h x), sq_nonneg (|f x| - |h x|)]
  have heq : (fun x ↦ (f x - h x) ^ 2) = fun x ↦ f x ^ 2 - 2 * (f x * h x) + h x ^ 2 := by
    ext x; ring
  rw [heq]; exact (hf2.sub (hcross.const_mul 2)).add hh2

private lemma sq_integral_le_measure_mul_integral_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : 0 < μ.real Set.univ) (h : α → ℝ)
    (hh : Integrable h μ) (hh2 : Integrable (fun x ↦ h x ^ 2) μ) :
    (∫ x, h x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, h x ^ 2 ∂μ := by
  let c : ℝ := (μ.real Set.univ)⁻¹ * ∫ x, h x ∂μ
  have hnn : 0 ≤ ∫ x, (h x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : (fun x ↦ (h x - c) ^ 2) = fun x ↦ h x ^ 2 - (2 * c) * h x + c ^ 2 := by ext x; ring
  have hint12 : Integrable (fun x ↦ h x ^ 2 - (2 * c) * h x) μ := hh2.sub (hh.const_mul (2 * c))
  rw [heq, integral_add hint12 (integrable_const (c ^ 2)),
    integral_sub hh2 (hh.const_mul (2 * c)), integral_const_mul, integral_const, smul_eq_mul]
    at hnn
  have hc_sq : μ.real Set.univ * c ^ 2 = c * ∫ x, h x ∂μ := by
    dsimp [c]; field_simp [hμ.ne']
  rw [hc_sq] at hnn
  have hmul : (∫ x, h x ∂μ) ^ 2 * (μ.real Set.univ)⁻¹ ≤ ∫ x, h x ^ 2 ∂μ := by
    dsimp [c] at hnn
    linarith [show (2 * ((μ.real Set.univ)⁻¹ * (∫ x, h x ∂μ))) * (∫ x, h x ∂μ) -
      (μ.real Set.univ)⁻¹ * (∫ x, h x ∂μ) * (∫ x, h x ∂μ) =
      (∫ x, h x ∂μ) ^ 2 * (μ.real Set.univ)⁻¹ by ring]
  have hres := mul_le_mul_of_nonneg_left hmul hμ.le
  rwa [← mul_assoc, mul_comm (μ.real Set.univ) ((∫ x, h x ∂μ) ^ 2), mul_assoc,
    mul_inv_cancel₀ hμ.ne', mul_one] at hres

private lemma poincare_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : 0 < μ.real Set.univ) (hν : 0 < ν.real Set.univ) (g : α × β → ℝ)
    (hg : Integrable g (μ.prod ν)) (hg2 : Integrable (fun p ↦ g p ^ 2) (μ.prod ν)) :
    ∫ p, (g p - ⨍ q, g q ∂(μ.prod ν)) ^ 2 ∂(μ.prod ν) ≤
      ∫ y, (∫ x, (g (x, y) - ⨍ x', g (x', y) ∂μ) ^ 2 ∂μ) ∂ν +
      ∫ x, (∫ y, (g (x, y) - ⨍ y', g (x, y') ∂ν) ^ 2 ∂ν) ∂μ ∧
    Integrable (fun y ↦ ∫ x, (g (x, y) - ⨍ x', g (x', y) ∂μ) ^ 2 ∂μ) ν ∧
    Integrable (fun x ↦ ∫ y, (g (x, y) - ⨍ y', g (x, y') ∂ν) ^ 2 ∂ν) μ := by
  let gbar : ℝ := ⨍ q, g q ∂(μ.prod ν)
  let gX : β → ℝ := fun y ↦ ⨍ x, g (x, y) ∂μ
  let gY : α → ℝ := fun x ↦ ⨍ y, g (x, y) ∂ν
  have hμ_ne : μ.real Set.univ ≠ 0 := hμ.ne'
  have hν_ne : ν.real Set.univ ≠ 0 := hν.ne'
  have hprod_real : (μ.prod ν).real Set.univ = μ.real Set.univ * ν.real Set.univ := by
    simp only [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, ENNReal.toReal_mul]
  have hgbar_eq : gbar = (μ.real Set.univ * ν.real Set.univ)⁻¹ * ∫ q, g q ∂(μ.prod ν) := by
    simp [gbar, average_eq, smul_eq_mul, hprod_real]
  have hgX_eq (y : β) : gX y = (μ.real Set.univ)⁻¹ * ∫ x, g (x, y) ∂μ := by
    simp [gX, average_eq, smul_eq_mul]
  have hgY_eq (x : α) : gY x = (ν.real Set.univ)⁻¹ * ∫ y, g (x, y) ∂ν := by
    simp [gY, average_eq, smul_eq_mul]
  have hgX_int : Integrable gX ν := by
    change Integrable (fun y ↦ gX y) ν; simp_rw [hgX_eq]
    exact hg.integral_prod_right.const_mul _
  have hgY_int : Integrable gY μ := by
    change Integrable (fun x ↦ gY x) μ; simp_rw [hgY_eq]
    exact hg.integral_prod_left.const_mul _
  have hgX2_int : Integrable (fun y ↦ gX y ^ 2) ν := by
    refine Integrable.mono' ((hg2.integral_prod_right).const_mul (μ.real Set.univ)⁻¹)
      (hgX_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hg.prod_left_ae, hg2.prod_left_ae] with y hy1 hy2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hgX_eq y, mul_pow]
    have hcs := sq_integral_le_measure_mul_integral_sq μ hμ (fun x ↦ g (x, y)) hy1 hy2
    calc (μ.real Set.univ)⁻¹ ^ 2 * (∫ x, g (x, y) ∂μ) ^ 2
        ≤ (μ.real Set.univ)⁻¹ ^ 2 * (μ.real Set.univ * ∫ x, g (x, y) ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (μ.real Set.univ)⁻¹ * ∫ x, g (x, y) ^ 2 ∂μ := by field_simp [hμ_ne]
  have hgY2_int : Integrable (fun x ↦ gY x ^ 2) μ := by
    refine Integrable.mono' ((hg2.integral_prod_left).const_mul (ν.real Set.univ)⁻¹)
      (hgY_int.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hg.prod_right_ae, hg2.prod_right_ae] with x hx1 hx2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hgY_eq x, mul_pow]
    have hcs := sq_integral_le_measure_mul_integral_sq ν hν (fun y ↦ g (x, y)) hx1 hx2
    calc (ν.real Set.univ)⁻¹ ^ 2 * (∫ y, g (x, y) ∂ν) ^ 2
        ≤ (ν.real Set.univ)⁻¹ ^ 2 * (ν.real Set.univ * ∫ y, g (x, y) ^ 2 ∂ν) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (ν.real Set.univ)⁻¹ * ∫ y, g (x, y) ^ 2 ∂ν := by field_simp [hν_ne]
  have hsub2 : Integrable (fun p : α × β ↦ (g p - gbar) ^ 2) (μ.prod ν) :=
    integrable_sub_sq hg hg2 (integrable_const gbar) (integrable_const (gbar ^ 2))
  have hsubY2 : Integrable (fun p : α × β ↦ (g p - gY p.1) ^ 2) (μ.prod ν) :=
    integrable_sub_sq hg hg2 (hgY_int.comp_fst ν) (hgY2_int.comp_fst ν)
  have hpyth : ∀ᵐ y ∂ν,
      ∫ x, (g (x, y) - gbar) ^ 2 ∂μ =
        (∫ x, (g (x, y) - gX y) ^ 2 ∂μ) + μ.real Set.univ * (gX y - gbar) ^ 2 := by
    filter_upwards [hg.prod_left_ae, hg2.prod_left_ae] with y hy1 hy2
    have h0 : ∫ x, (g (x, y) - gX y) ∂μ = 0 := by
      rw [integral_sub hy1 (integrable_const _), integral_const, smul_eq_mul, hgX_eq y]
      field_simp [hμ_ne]; ring
    have heq : (fun x ↦ (g (x, y) - gbar) ^ 2) =
        fun x ↦ (g (x, y) - gX y) ^ 2 + 2 * (gX y - gbar) * (g (x, y) - gX y) +
          (gX y - gbar) ^ 2 := by ext x; ring
    have hintA := integrable_sub_sq hy1 hy2 (integrable_const (gX y)) (integrable_const (gX y ^ 2))
    have hintB : Integrable (fun x ↦ 2 * (gX y - gbar) * (g (x, y) - gX y)) μ :=
      (hy1.sub (integrable_const _)).const_mul _
    have hintAB : Integrable (fun x ↦ (g (x, y) - gX y) ^ 2 +
        2 * (gX y - gbar) * (g (x, y) - gX y)) μ := hintA.add hintB
    rw [funext (fun x ↦ congrFun heq x),
      integral_add hintAB (integrable_const _), integral_add hintA hintB,
      integral_const_mul, h0, mul_zero, add_zero, integral_const, smul_eq_mul]
  have hjensen_y : ∀ᵐ y ∂ν,
      μ.real Set.univ * (gX y - gbar) ^ 2 ≤ ∫ x, (g (x, y) - gY x) ^ 2 ∂μ := by
    have hmean_eq : ∫ x, gY x ∂μ = μ.real Set.univ * gbar := by
      simp_rw [hgY_eq, integral_const_mul, ← integral_prod _ hg, hgbar_eq]
      field_simp [hμ_ne, hν_ne]
    filter_upwards [hg.prod_left_ae, hg2.prod_left_ae] with y hy1 hy2
    have hdiff : gX y - gbar = (μ.real Set.univ)⁻¹ * ∫ x, (g (x, y) - gY x) ∂μ := by
      rw [integral_sub hy1 hgY_int, hmean_eq, mul_sub, hgX_eq y]; field_simp [hμ_ne]
    have hcs := sq_integral_le_measure_mul_integral_sq μ hμ (fun x ↦ g (x, y) - gY x)
      (hy1.sub hgY_int) (integrable_sub_sq hy1 hy2 hgY_int hgY2_int)
    rw [hdiff, mul_pow]
    calc μ.real Set.univ * ((μ.real Set.univ)⁻¹ ^ 2 * (∫ x, (g (x, y) - gY x) ∂μ) ^ 2)
        ≤ μ.real Set.univ * ((μ.real Set.univ)⁻¹ ^ 2 *
            (μ.real Set.univ * ∫ x, (g (x, y) - gY x) ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)) hμ.le
      _ = ∫ x, (g (x, y) - gY x) ^ 2 ∂μ := by field_simp [hμ_ne]
  have hbound_ae : ∀ᵐ y ∂ν,
      ∫ x, (g (x, y) - gbar) ^ 2 ∂μ ≤
        (∫ x, (g (x, y) - gX y) ^ 2 ∂μ) + ∫ x, (g (x, y) - gY x) ^ 2 ∂μ := by
    filter_upwards [hpyth, hjensen_y] with y hp hj; linarith
  have h1_int : Integrable (fun y ↦ ∫ x, (g (x, y) - gX y) ^ 2 ∂μ) ν := by
    have hfun : ∀ᵐ y ∂ν,
        ∫ x, (g (x, y) - gX y) ^ 2 ∂μ = (∫ x, g (x, y) ^ 2 ∂μ) - μ.real Set.univ * gX y ^ 2 := by
      filter_upwards [hg.prod_left_ae, hg2.prod_left_ae] with y hy1 hy2
      have heq : (fun x ↦ (g (x, y) - gX y) ^ 2) =
          fun x ↦ g (x, y) ^ 2 - (2 * gX y) * g (x, y) + gX y ^ 2 := by ext x; ring
      have hintsub : Integrable (fun x ↦ g (x, y) ^ 2 - (2 * gX y) * g (x, y)) μ :=
        hy2.sub (hy1.const_mul _)
      rw [funext (fun x ↦ congrFun heq x),
        integral_add hintsub (integrable_const _),
        integral_sub hy2 (hy1.const_mul _), integral_const_mul, integral_const, smul_eq_mul]
      have hmg : gX y * ∫ x, g (x, y) ∂μ = μ.real Set.univ * gX y ^ 2 := by
        rw [hgX_eq y]; field_simp [hμ_ne]
      linarith
    have hsub_int : Integrable (fun y ↦ (∫ x, g (x, y) ^ 2 ∂μ) - μ.real Set.univ * gX y ^ 2) ν :=
      (hg2.integral_prod_right).sub (hgX2_int.const_mul (μ.real Set.univ))
    exact hsub_int.congr (Eventually.mono hfun fun _ hy ↦ hy.symm)
  have h2_int : Integrable (fun y ↦ ∫ x, (g (x, y) - gY x) ^ 2 ∂μ) ν := hsubY2.integral_prod_right
  have hswap : ∫ y, (∫ x, (g (x, y) - gY x) ^ 2 ∂μ) ∂ν =
      ∫ x, (∫ y, (g (x, y) - gY x) ^ 2 ∂ν) ∂μ := by
    rw [← integral_prod_symm _ hsubY2, integral_prod _ hsubY2]
  refine ⟨?_, h1_int, hsubY2.integral_prod_left⟩
  calc ∫ p, (g p - gbar) ^ 2 ∂(μ.prod ν)
      = ∫ y, (∫ x, (g (x, y) - gbar) ^ 2 ∂μ) ∂ν := integral_prod_symm _ hsub2
    _ ≤ ∫ y, ((∫ x, (g (x, y) - gX y) ^ 2 ∂μ) + ∫ x, (g (x, y) - gY x) ^ 2 ∂μ) ∂ν :=
        integral_mono_ae hsub2.integral_prod_right (h1_int.add h2_int) hbound_ae
    _ = (∫ y, (∫ x, (g (x, y) - gX y) ^ 2 ∂μ) ∂ν) +
          ∫ x, (∫ y, (g (x, y) - gY x) ^ 2 ∂ν) ∂μ := by rw [integral_add h1_int h2_int, hswap]

private lemma poincare_1d_Ioo {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    ∫ x in Ioo a b, (f x - ⨍ y in Ioo a b, f y) ^ 2 ≤
      ((b - a) ^ 2 / 2) * ∫ t in Ioo a b, f' t ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
  have hIoo_vol : volume.real (Ioo a b) = b - a := by
    rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  have hIoo_meas : (volume.restrict (Ioo a b)).real Set.univ = b - a := by
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def, hIoo_vol]
  have hIoo_pos : 0 < (volume.restrict (Ioo a b)).real Set.univ := by
    rw [hIoo_meas]; exact sub_pos.mpr hab
  have _ : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hf_int : Integrable f (volume.restrict (Ioo a b)) :=
    (hfc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hdiff_sq (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      (f x - f y) ^ 2 ≤ |x - y| * ∫ t in Ioo a b, f' t ^ 2 := by
    have hftc : f x - f y = ∫ t in y..x, f' t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hf t)
        (hf'.intervalIntegrable y x)).symm
    have hsub_le : ∀ {u v : ℝ}, u ∈ Icc a b → v ∈ Icc a b → u ≤ v →
        (∫ t in u..v, f' t) ^ 2 ≤ (v - u) * ∫ t in Ioo a b, f' t ^ 2 := by
      intro u v hu hv huv
      have _ : IsFiniteMeasure (volume.restrict (Ioc u v)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      rcases eq_or_lt_of_le huv with rfl | huv_lt
      · simp
      · have hpos : 0 < (volume.restrict (Ioc u v)).real Set.univ := by
          rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_pos.mpr huv_lt).le]
          exact sub_pos.mpr huv_lt
        have hcs := sq_integral_le_measure_mul_integral_sq (volume.restrict (Ioc u v)) hpos f'
          ((hf'.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
          (((hf'.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self)
        rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_pos.mpr huv_lt).le] at hcs
        rw [intervalIntegral.integral_of_le huv]
        have hmono : ∫ t in Ioc u v, f' t ^ 2 ≤ ∫ t in Ioo a b, f' t ^ 2 := by
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc]
          exact setIntegral_mono_set
            (((hf'.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Ioc_subset_Icc_self)
            (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc hu.1 hv.2 hx)
        exact hcs.trans (mul_le_mul_of_nonneg_left hmono (sub_pos.mpr huv_lt).le)
    rw [hftc]
    rcases le_total y x with hyx | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hsub_le hy hx hyx
    · rw [intervalIntegral.integral_symm x y, neg_sq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      exact hsub_le hx hy hxy
  have hint_abs (x : ℝ) (hx : x ∈ Ioo a b) : ∫ y in Ioo a b, |x - y| ≤ (b - a) ^ 2 / 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := a) (b := x) (c := b) (f := fun y ↦ |x - y|)
      ((continuous_const.sub continuous_id).abs.intervalIntegrable (μ := volume) a x)
      ((continuous_const.sub continuous_id).abs.intervalIntegrable (μ := volume) x b)
    have hL : ∫ y in a..x, |x - y| = (x - a) ^ 2 / 2 := by
      have hcongr : ∫ y in a..x, |x - y| = ∫ y in a..x, (x - y) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hx.1.le] at hy; exact abs_of_nonneg (sub_nonneg.mpr hy.2)
      have hd : ∀ y, HasDerivAt (fun t : ℝ ↦ -((x - t) ^ 2 / 2)) (x - y) y := fun y ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ x - t) (-1) y := by
          simpa using (hasDerivAt_id y).const_sub x
        have h2 : HasDerivAt (fun t : ℝ ↦ -((x - t) ^ 2 / 2))
            (-((2 : ℕ) * (x - y) ^ (2 - 1) * (-1) / 2)) y :=
          ((h1.pow 2).div_const 2).neg
        exact h2.congr_deriv (by norm_num; ring)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
        ((continuous_const.sub continuous_id).intervalIntegrable a x)]; ring
    have hR : ∫ y in x..b, |x - y| = (b - x) ^ 2 / 2 := by
      have hcongr : ∫ y in x..b, |x - y| = ∫ y in x..b, (y - x) :=
        intervalIntegral.integral_congr fun y hy ↦ by
          rw [Set.uIcc_of_le hx.2.le] at hy; rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr hy.1)
      have hd : ∀ y, HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2 / 2) (y - x) y := fun y ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ t - x) 1 y := by
          simpa using (hasDerivAt_id y).sub_const x
        have h2 : HasDerivAt (fun t : ℝ ↦ (t - x) ^ 2 / 2)
            ((2 : ℕ) * (y - x) ^ (2 - 1) * 1 / 2) y := (h1.pow 2).div_const 2
        exact h2.congr_deriv (by norm_num)
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
        ((continuous_id.sub continuous_const).intervalIntegrable x b)]; ring
    rw [← hsplit, hL, hR]; nlinarith [hx.1, hx.2]
  have hpt (x : ℝ) (hx : x ∈ Ioo a b) :
      (f x - ⨍ y in Ioo a b, f y) ^ 2 ≤ ((b - a) / 2) * ∫ t in Ioo a b, f' t ^ 2 := by
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hdiff_eq : f x - ⨍ y in Ioo a b, f y = (b - a)⁻¹ * ∫ y in Ioo a b, (f x - f y) := by
      rw [integral_sub (integrable_const _) hf_int, integral_const, smul_eq_mul, hIoo_meas,
        setAverage_eq, smul_eq_mul, hIoo_vol]
      field_simp [hba_pos.ne']
    have hhi2 : Integrable (fun y ↦ (f x - f y) ^ 2) (volume.restrict (Ioo a b)) :=
      ((((continuous_const.sub hfc).pow 2).continuousOn).integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hcs := sq_integral_le_measure_mul_integral_sq (volume.restrict (Ioo a b)) hIoo_pos
      (fun y ↦ f x - f y) ((integrable_const _).sub hf_int) hhi2
    rw [hIoo_meas] at hcs
    have hmono_y : ∫ y in Ioo a b, (f x - f y) ^ 2 ≤
        (∫ y in Ioo a b, |x - y|) * ∫ t in Ioo a b, f' t ^ 2 := by
      rw [← integral_mul_const]
      have h_abs_int : IntegrableOn
          (fun y ↦ |x - y| * ∫ t in Ioo a b, f' t ^ 2) (Ioo a b) volume :=
        (((continuous_const.sub continuous_id).abs.mul
          continuous_const).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self
      exact setIntegral_mono_on hhi2 h_abs_int
        measurableSet_Ioo fun y hy ↦ hdiff_sq x y (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
    have hC_nn : 0 ≤ ∫ t in Ioo a b, f' t ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    calc (f x - ⨍ y in Ioo a b, f y) ^ 2
        = (b - a)⁻¹ ^ 2 * (∫ y in Ioo a b, (f x - f y)) ^ 2 := by rw [hdiff_eq, mul_pow]
      _ ≤ (b - a)⁻¹ ^ 2 * ((b - a) * ∫ y in Ioo a b, (f x - f y) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (b - a)⁻¹ * ∫ y in Ioo a b, (f x - f y) ^ 2 := by field_simp [hba_pos.ne']
      _ ≤ (b - a)⁻¹ * ((∫ y in Ioo a b, |x - y|) * ∫ t in Ioo a b, f' t ^ 2) :=
          mul_le_mul_of_nonneg_left hmono_y (inv_nonneg.mpr hba_pos.le)
      _ ≤ (b - a)⁻¹ * (((b - a) ^ 2 / 2) * ∫ t in Ioo a b, f' t ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hint_abs x hx) hC_nn)
            (inv_nonneg.mpr hba_pos.le)
      _ = ((b - a) / 2) * ∫ t in Ioo a b, f' t ^ 2 := by field_simp [hba_pos.ne']
  have hlhs_int : Integrable (fun x ↦ (f x - ⨍ y in Ioo a b, f y) ^ 2)
      (volume.restrict (Ioo a b)) :=
    (((hfc.sub continuous_const).pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  calc ∫ x in Ioo a b, (f x - ⨍ y in Ioo a b, f y) ^ 2
      ≤ ∫ _ in Ioo a b, ((b - a) / 2) * ∫ t in Ioo a b, f' t ^ 2 :=
        setIntegral_mono_on hlhs_int
          (integrable_const (((b - a) / 2) * ∫ t in Ioo a b, f' t ^ 2)) measurableSet_Ioo hpt
    _ = ((b - a) ^ 2 / 2) * ∫ t in Ioo a b, f' t ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, hIoo_vol]; ring

private lemma poincare_pi_box :
    ∀ (n : ℕ) (a b : Fin n → ℝ), (∀ i, a i < b i) → ∀ (L : ℝ), (∀ i, b i - a i ≤ L) →
      ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 1 f →
      let S : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Ioo (a i) (b i)
      ∫ x in S, (f x - ⨍ y in S, f y) ^ 2 ≤
        (L ^ 2 / 2) * ∑ i : Fin n, ∫ x in S, (fderiv ℝ f x (Pi.single i 1)) ^ 2
  | 0, a, b, _hab, L, _hL, f, _hf => by
    intro S
    have hvol : (volume : Measure (Fin 0 → ℝ)) S = 1 := by simp [S, Real.volume_pi_Ioo]
    have havg : ⨍ y in S, f y = f 0 := by
      have hconst : ∀ y ∈ S, f y = f 0 := fun y _ ↦ congrArg f (Subsingleton.elim y 0)
      rw [setAverage_eq, setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
        hconst, setIntegral_const, smul_eq_mul, Measure.real_def, hvol, ENNReal.toReal_one,
        inv_one, one_smul, one_mul]
    have h0 : ∫ x in S, (f x - ⨍ y in S, f y) ^ 2 = 0 := by
      rw [havg]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by
        rw [Subsingleton.elim x 0, sub_self, zero_pow (by norm_num)]
    simp [h0]
  | n + 1, a, b, hab, L, hL, f, hf => by
    intro S
    let X : Set ℝ := Ioo (a 0) (b 0)
    let a' : Fin n → ℝ := fun j ↦ a j.succ
    let b' : Fin n → ℝ := fun j ↦ b j.succ
    let Y : Set (Fin n → ℝ) := Set.univ.pi fun j ↦ Ioo (a' j) (b' j)
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have he_apply (x : Fin (n + 1) → ℝ) : e x = (x 0, fun j : Fin n ↦ x j.succ) := rfl
    have he_symm (p : ℝ × (Fin n → ℝ)) : e.symm p = Fin.cons p.1 p.2 :=
      funext fun j ↦ Fin.cases (by simp [e, MeasurableEquiv.piFinSuccAbove])
        (fun k ↦ by simp [e, MeasurableEquiv.piFinSuccAbove]) j
    have hX_meas : MeasurableSet X := measurableSet_Ioo
    have hY_meas : MeasurableSet Y := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    have hpre : e ⁻¹' (X ×ˢ Y) = S := by
      ext x; simp only [Set.mem_preimage, Set.mem_prod, he_apply, X, Y, S, Set.mem_pi,
        Set.mem_univ, true_implies, a', b']
      exact ⟨fun ⟨h0, htail⟩ ↦ Fin.cases h0 htail, fun h ↦ ⟨h 0, fun j ↦ h j.succ⟩⟩
    have hmp_e : MeasurePreserving e (volume.restrict S)
        ((volume.restrict X).prod (volume.restrict Y)) := by
      have hbase : MeasurePreserving e volume volume :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0
      rw [← hpre, Measure.prod_restrict]
      exact hbase.restrict_preimage (hX_meas.prod hY_meas)
    let μ := (volume : Measure ℝ).restrict X
    let ν := (volume : Measure (Fin n → ℝ)).restrict Y
    have _ : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have _ : IsFiniteMeasure ν :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_pi_Ioo]
          exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top⟩
    have hμ_pos : 0 < μ.real Set.univ := by
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_pos_iff]
      exact ⟨ENNReal.ofReal_pos.mpr (sub_pos.mpr (hab 0)), ENNReal.ofReal_lt_top⟩
    have hν_pos : 0 < ν.real Set.univ := by
      rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_pi_Ioo, ENNReal.toReal_prod]
      exact Finset.prod_pos fun j _ ↦ by
        rw [ENNReal.toReal_ofReal (sub_pos.mpr (hab j.succ)).le]
        exact sub_pos.mpr (hab j.succ)
    have hcomp_S : IsCompact (closure S) := by
      have hcl : closure S = Set.univ.pi fun i ↦ Icc (a i) (b i) := by
        rw [closure_pi_set]; exact Set.pi_congr rfl fun i _ ↦ closure_Ioo (hab i).ne
      rw [hcl]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hf_int_S : IntegrableOn f S volume :=
      (hf.continuous.continuousOn.integrableOn_compact hcomp_S).mono_set subset_closure
    have hf2_int_S : IntegrableOn (fun x ↦ f x ^ 2) S volume :=
      ((hf.continuous.pow 2).continuousOn.integrableOn_compact hcomp_S).mono_set subset_closure
    let g : ℝ × (Fin n → ℝ) → ℝ := f ∘ e.symm
    have hg_int : Integrable g (μ.prod ν) := by
      rw [← hmp_e.integrable_comp_emb e.measurableEmbedding]
      change Integrable (fun x ↦ f (e.symm (e x))) (volume.restrict S)
      simp_rw [e.symm_apply_apply]; exact hf_int_S
    have hg2_int : Integrable (fun p ↦ g p ^ 2) (μ.prod ν) := by
      rw [← hmp_e.integrable_comp_emb e.measurableEmbedding]
      change Integrable (fun x ↦ f (e.symm (e x)) ^ 2) (volume.restrict S)
      simp_rw [e.symm_apply_apply]; exact hf2_int_S
    have hprod_eq : ∫ x in S, (f x - ⨍ y in S, f y) ^ 2 =
        ∫ p, (g p - ⨍ q, g q ∂(μ.prod ν)) ^ 2 ∂(μ.prod ν) := by
      have havg_eq : ⨍ y in S, f y = ⨍ q, g q ∂(μ.prod ν) := by
        have hvol : (volume.restrict S).real Set.univ = (μ.prod ν).real Set.univ := by
          rw [Measure.real_def, Measure.real_def,
            ← hmp_e.measure_preimage MeasurableSet.univ.nullMeasurableSet, Set.preimage_univ]
        rw [average_eq, average_eq, hvol, ← hmp_e.integral_comp' g]
        simp [g]
      rw [havg_eq, ← hmp_e.integral_comp']; simp [g]
    obtain ⟨hprod_le, hIntX, hIntY⟩ := poincare_prod_le μ ν hμ_pos hν_pos g hg_int hg2_int
    have hslice_X (y : Fin n → ℝ) :
        ∫ t in X, (g (t, y) - ⨍ t' in X, g (t', y)) ^ 2 ≤
          (L ^ 2 / 2) * ∫ t in X, (fderiv ℝ f (Fin.cons t y) (Pi.single 0 1)) ^ 2 := by
      have hderiv (t : ℝ) :
          HasDerivAt (fun s : ℝ ↦ g (s, y)) (fderiv ℝ f (Fin.cons t y) (Pi.single 0 1)) t := by
        have hline : HasDerivAt (fun s : ℝ ↦ (Fin.cons s y : Fin (n + 1) → ℝ))
            (Pi.single (0 : Fin (n + 1)) (1 : ℝ)) t := by
          have hcons : (fun s : ℝ ↦ (Fin.cons s y : Fin (n + 1) → ℝ)) =
              fun s : ℝ ↦ (Fin.cons (0 : ℝ) y : Fin (n + 1) → ℝ) +
                s • Pi.single (0 : Fin (n + 1)) (1 : ℝ) := by
            ext s j; refine Fin.cases (by simp) (fun k ↦ by simp) j
          rw [hcons]
          simpa using
            ((hasDerivAt_id t).smul_const (Pi.single (0 : Fin (n + 1)) (1 : ℝ))).const_add
              (Fin.cons (0 : ℝ) y : Fin (n + 1) → ℝ)
        have hd := ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hline
        have hfg : (fun s : ℝ ↦ g (s, y)) = f ∘ fun s ↦ (Fin.cons s y : Fin (n + 1) → ℝ) :=
          funext fun s ↦ by simp [g, he_symm]
        rw [hfg]; convert hd
      have hcd_d : Continuous fun t : ℝ ↦ fderiv ℝ f (Fin.cons t y) (Pi.single 0 1) :=
        ((hf.continuous_fderiv (by simp)).comp
          (continuous_pi fun j ↦ Fin.cases continuous_id (fun _ ↦ continuous_const) j)).clm_apply
          continuous_const
      have h1d := poincare_1d_Ioo (hab 0) hderiv hcd_d
      have hlen_le : (b 0 - a 0) ^ 2 / 2 ≤ L ^ 2 / 2 := by
        have := sub_pos.mpr (hab 0); have := hL 0; nlinarith
      exact h1d.trans (mul_le_mul_of_nonneg_right hlen_le
        (setIntegral_nonneg hX_meas fun _ _ ↦ sq_nonneg _))
    have hslice_Y (t : ℝ) :
        ∫ y in Y, (g (t, y) - ⨍ y' in Y, g (t, y')) ^ 2 ≤
          (L ^ 2 / 2) * ∑ j : Fin n,
            ∫ y in Y, (fderiv ℝ f (Fin.cons t y) (Pi.single j.succ 1)) ^ 2 := by
      let Lmap : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
        { toFun := fun z ↦ Fin.cons (0 : ℝ) z
          map_add' := fun u v ↦ by ext k; cases k using Fin.cases <;> simp
          map_smul' := fun c u ↦ by ext k; cases k using Fin.cases <;> simp
          cont := continuous_pi fun k ↦ Fin.cases continuous_const (fun m ↦ continuous_apply m) k }
      have hcons_cd : ContDiff ℝ 1 (fun y : Fin n → ℝ ↦ g (t, y)) := by
        have hfg : (fun y : Fin n → ℝ ↦ g (t, y)) =
            f ∘ fun z ↦ (Fin.cons t z : Fin (n + 1) → ℝ) :=
          funext fun y ↦ by simp [g, he_symm]
        rw [hfg]
        refine hf.comp (contDiff_pi.mpr fun k ↦ ?_)
        cases k using Fin.cases with
        | zero => simpa using contDiff_const
        | succ m =>
          simpa using (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) m :
            ContDiff ℝ 1 fun x : Fin n → ℝ ↦ x m)
      have hIH := poincare_pi_box n a' b' (fun j ↦ hab j.succ) L (fun j ↦ hL j.succ)
        (fun y ↦ g (t, y)) hcons_cd
      refine hIH.trans_eq ?_; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine setIntegral_congr_fun hY_meas fun y _ ↦ ?_
      have hfn : (fun z : Fin n → ℝ ↦ (Fin.cons t z : Fin (n + 1) → ℝ)) =
          fun z ↦ Fin.cons t 0 + Lmap z := by
        ext z k; cases k using Fin.cases <;> simp [Lmap]
      have hA_d : HasFDerivAt (fun z : Fin n → ℝ ↦ (Fin.cons t z : Fin (n + 1) → ℝ)) Lmap y := by
        rw [hfn]; exact Lmap.hasFDerivAt.const_add _
      have hcomp := ((hf.differentiable (by simp) _).hasFDerivAt).comp y hA_d
      have hg_comp : (fun z : Fin n → ℝ ↦ g (t, z)) =
          f ∘ fun z ↦ (Fin.cons t z : Fin (n + 1) → ℝ) :=
        funext fun z ↦ by simp [g, he_symm]
      rw [hg_comp, hcomp.fderiv]
      have hsingle : Lmap (Pi.single j (1 : ℝ)) = Pi.single j.succ (1 : ℝ) := by
        ext k; cases k using Fin.cases <;> simp [Lmap, Pi.single_apply]
      simp [hsingle]
    have hderiv_int (i : Fin (n + 1)) :
        IntegrableOn (fun x ↦ (fderiv ℝ f x (Pi.single i 1)) ^ 2) S volume :=
      ((((hf.continuous_fderiv (by simp)).clm_apply continuous_const).pow
        2).continuousOn.integrableOn_compact hcomp_S).mono_set subset_closure
    have hderiv_prod (i : Fin (n + 1)) :
        Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          (fderiv ℝ f (Fin.cons p.1 p.2) (Pi.single i 1)) ^ 2) (μ.prod ν) := by
      rw [← hmp_e.integrable_comp_emb e.measurableEmbedding]
      have heq : (fun p : ℝ × (Fin n → ℝ) ↦
            (fderiv ℝ f (Fin.cons p.1 p.2) (Pi.single i 1)) ^ 2) ∘ ⇑e =
          fun x ↦ (fderiv ℝ f x (Pi.single i 1)) ^ 2 := by
        ext x; simp only [Function.comp_apply, ← he_symm, e.symm_apply_apply]
      rw [heq]; exact hderiv_int i
    have hterm1 :
        ∫ y, (∫ x, (g (x, y) - ⨍ x', g (x', y) ∂μ) ^ 2 ∂μ) ∂ν ≤
          (L ^ 2 / 2) * ∫ x in S, (fderiv ℝ f x (Pi.single 0 1)) ^ 2 := by
      calc ∫ y, (∫ x, (g (x, y) - ⨍ x', g (x', y) ∂μ) ^ 2 ∂μ) ∂ν
          ≤ ∫ y, (L ^ 2 / 2) * ∫ x, (fderiv ℝ f (Fin.cons x y) (Pi.single 0 1)) ^ 2 ∂μ ∂ν :=
            integral_mono hIntX ((hderiv_prod 0).integral_prod_right.const_mul _) hslice_X
        _ = (L ^ 2 / 2) * ∫ y, (∫ x, (fderiv ℝ f (Fin.cons x y) (Pi.single 0 1)) ^ 2 ∂μ) ∂ν :=
            integral_const_mul _ _
        _ = (L ^ 2 / 2) * ∫ p, (fderiv ℝ f (e.symm p) (Pi.single 0 1)) ^ 2 ∂(μ.prod ν) := by
            simp_rw [he_symm]; rw [← integral_prod_symm _ (hderiv_prod 0)]
        _ = (L ^ 2 / 2) * ∫ x in S, (fderiv ℝ f x (Pi.single 0 1)) ^ 2 := by
            rw [← hmp_e.integral_comp']; simp_rw [e.symm_apply_apply]
    have hterm2 :
        ∫ x, (∫ y, (g (x, y) - ⨍ y', g (x, y') ∂ν) ^ 2 ∂ν) ∂μ ≤
          (L ^ 2 / 2) * ∑ j : Fin n, ∫ x in S, (fderiv ℝ f x (Pi.single j.succ 1)) ^ 2 := by
      have hrhs_int : Integrable (fun x ↦ (L ^ 2 / 2) * ∑ j : Fin n,
          ∫ y, (fderiv ℝ f (Fin.cons x y) (Pi.single j.succ 1)) ^ 2 ∂ν) μ :=
        (integrable_finsetSum Finset.univ fun j _ ↦
          (hderiv_prod j.succ).integral_prod_left).const_mul _
      calc ∫ x, (∫ y, (g (x, y) - ⨍ y', g (x, y') ∂ν) ^ 2 ∂ν) ∂μ
          ≤ ∫ x, (L ^ 2 / 2) * ∑ j : Fin n,
              ∫ y, (fderiv ℝ f (Fin.cons x y) (Pi.single j.succ 1)) ^ 2 ∂ν ∂μ :=
            integral_mono hIntY hrhs_int hslice_Y
        _ = (L ^ 2 / 2) * ∑ j : Fin n,
              ∫ x, (∫ y, (fderiv ℝ f (Fin.cons x y) (Pi.single j.succ 1)) ^ 2 ∂ν) ∂μ := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦
              (hderiv_prod j.succ).integral_prod_left]
        _ = (L ^ 2 / 2) * ∑ j : Fin n, ∫ x in S, (fderiv ℝ f x (Pi.single j.succ 1)) ^ 2 := by
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h1 : ∫ x, (∫ y, (fderiv ℝ f (Fin.cons x y) (Pi.single j.succ 1)) ^ 2 ∂ν) ∂μ =
                ∫ p, (fderiv ℝ f (e.symm p) (Pi.single j.succ 1)) ^ 2 ∂(μ.prod ν) := by
              simp_rw [he_symm]; rw [← integral_prod _ (hderiv_prod j.succ)]
            rw [h1, ← hmp_e.integral_comp']; simp_rw [e.symm_apply_apply]
    calc ∫ x in S, (f x - ⨍ y in S, f y) ^ 2
        = ∫ p, (g p - ⨍ q, g q ∂(μ.prod ν)) ^ 2 ∂(μ.prod ν) := hprod_eq
      _ ≤ _ := hprod_le
      _ ≤ (L ^ 2 / 2) * (∫ x in S, (fderiv ℝ f x (Pi.single 0 1)) ^ 2) +
            (L ^ 2 / 2) * ∑ j : Fin n, ∫ x in S, (fderiv ℝ f x (Pi.single j.succ 1)) ^ 2 :=
          add_le_add hterm1 hterm2
      _ = (L ^ 2 / 2) * ∑ i : Fin (n + 1), ∫ x in S, (fderiv ℝ f x (Pi.single i 1)) ^ 2 := by
          rw [← mul_add, Fin.sum_univ_succ]

/-- Mesh-size-explicit local Poincaré--Wirtinger inequality on any 3D open hyperrectangle
`FiniteElement.openBox a b` with edge lengths bounded by `L`:
$\int_B (f - \bar{f}_B)^2 \le \frac{L^2}{2} \sum_{j=0}^2 \int_B (\partial_j f)^2$. -/
theorem poincare_openBox {a b : Fin 3 → ℝ} (hab : ∀ i, a i < b i) {L : ℝ}
    (hL : ∀ i, b i - a i ≤ L) {f : E3 → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ x in (FiniteElement.openBox a b : Set E3),
        (f x - ⨍ y in (FiniteElement.openBox a b : Set E3), f y) ^ 2 ≤
      (L ^ 2 / 2) * ∑ j : Fin 3,
        ∫ x in (FiniteElement.openBox a b : Set E3),
          (fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) ^ 2 := by
  let S : Set (Fin 3 → ℝ) := Set.univ.pi fun i ↦ Ioo (a i) (b i)
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  let e : E3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hpre : e ⁻¹' S = (FiniteElement.openBox a b : Set E3) := by
    ext x; simp [e, S, SetLike.mem_coe, FiniteElement.mem_openBox_iff]
  have hmp : MeasurePreserving e
      (volume.restrict (FiniteElement.openBox a b : Set E3)) (volume.restrict S) := by
    have he_fun : (e : E3 → (Fin 3 → ℝ)) = WithLp.ofLp := rfl
    have h := (PiLp.volume_preserving_ofLp (ι := Fin 3)).restrict_preimage hS_meas
    rwa [← he_fun, hpre] at h
  let L_toLp : (Fin 3 → ℝ) →L[ℝ] E3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  let g : (Fin 3 → ℝ) → ℝ := f ∘ L_toLp
  have hg_cd : ContDiff ℝ 1 g := hf.comp L_toLp.contDiff
  have hcomp_S : IsCompact (closure S) := by
    have hcl : closure S = Set.univ.pi fun i ↦ Icc (a i) (b i) := by
      rw [closure_pi_set]; exact Set.pi_congr rfl fun i _ ↦ closure_Ioo (hab i).ne
    rw [hcl]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hg_int : Integrable g (volume.restrict S) :=
    (hg_cd.continuous.continuousOn.integrableOn_compact hcomp_S).mono_set subset_closure
  have havg : ⨍ y in (FiniteElement.openBox a b : Set E3), f y = ⨍ y in S, g y := by
    have hvol : (volume.restrict (FiniteElement.openBox a b : Set E3)).real Set.univ =
        (volume.restrict S).real Set.univ := by
      rw [Measure.real_def, Measure.real_def, ← hmp.map_eq,
        Measure.map_apply e.measurable MeasurableSet.univ, Set.preimage_univ]
    simp only [Measure.real_def, Measure.restrict_apply_univ] at hvol
    rw [setAverage_eq, setAverage_eq, Measure.real_def, Measure.real_def, hvol]
    congr 1
    have hf_eq : ∀ x : E3, f x = g (e x) := fun _ ↦ rfl
    simp_rw [hf_eq]
    exact hmp.integral_comp' g
  have hLHS : ∫ x in (FiniteElement.openBox a b : Set E3),
      (f x - ⨍ y in (FiniteElement.openBox a b : Set E3), f y) ^ 2 =
      ∫ y in S, (g y - ⨍ z in S, g z) ^ 2 := by
    rw [havg]
    have heq : ∀ x : E3, (f x - ⨍ z in S, g z) ^ 2 = (g (e x) - ⨍ z in S, g z) ^ 2 := fun _ ↦ rfl
    simp_rw [heq]
    exact hmp.integral_comp' (fun y ↦ (g y - ⨍ z in S, g z) ^ 2)
  have hderiv (j : Fin 3) (x : E3) :
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) =
        fderiv ℝ g (e x) (Pi.single j (1 : ℝ)) := by
    have hc := ((hf.differentiable (by simp) _).hasFDerivAt).comp
      (e x) L_toLp.hasFDerivAt
    have hLx : L_toLp (e x) = x :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm_apply_apply x
    rw [hLx] at hc
    have hsin : L_toLp (Pi.single j (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [L_toLp, EuclideanSpace.single]
    have hfc : fderiv ℝ g (e x) = (fderiv ℝ f x).comp L_toLp := by
      simpa [g] using hc.fderiv
    rw [hfc, ContinuousLinearMap.comp_apply, hsin]
  have hRHS (j : Fin 3) :
      ∫ x in (FiniteElement.openBox a b : Set E3),
        (fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) ^ 2 =
      ∫ y in S, (fderiv ℝ g y (Pi.single j (1 : ℝ))) ^ 2 := by
    simp_rw [hderiv j]; exact hmp.integral_comp' (fun y ↦ (fderiv ℝ g y (Pi.single j (1 : ℝ))) ^ 2)
  rw [hLHS]; simp_rw [hRHS]
  exact poincare_pi_box 3 a b hab L hL g hg_cd

/-- Local Poincaré inequality on every cell of `uniformCubePartition M hM` (`asymp.tex:212`):
$\sum_K \|g - \bar{g}_K\|_{L^2(K)}^2 \le \frac{h^2}{2}
\sum_K \sum_j \|\partial_j g\|_{L^2(K)}^2$. -/
theorem poincare_uniformCubePartition {M : ℕ} (hM : 0 < M)
    (g : BrokenPoly (uniformCubePartition M hM) .rectangular 1) :
    ∑ K : (uniformCubePartition M hM).Cell,
        ∫ x in (uniformCubePartition M hM).cellOpen K,
          ((g.cellPoly K : E3 → ℝ) x - cellAvgVal (uniformCubePartition M hM) g K) ^ 2 ≤
      ((uniformCubePartition M hM).meshSize ^ 2 / 2) *
        ∑ K : (uniformCubePartition M hM).Cell, ∑ j : Fin 3,
          ∫ x in (uniformCubePartition M hM).cellOpen K,
            ((partialDerivBroken j g).cellPoly K : E3 → ℝ) x ^ 2 := by
  let T := uniformCubePartition M hM
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun K _ ↦ ?_
  let a : Fin 3 → ℝ := fun i ↦ (K i : ℝ) / M
  let b : Fin 3 → ℝ := fun i ↦ ((K i : ℝ) + 1) / M
  have hm : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hab : ∀ i, a i < b i := fun i ↦ div_lt_div_of_pos_right (by linarith) hm
  have hL : ∀ i, b i - a i ≤ T.meshSize := fun i ↦ by
    have hgap : b i - a i = 1 / (M : ℝ) := by dsimp [a, b]; ring
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    rw [hgap, show T.meshSize = Real.sqrt 3 / M from meshSize_uniformCubePartition_eq hM]
    exact div_le_div_of_nonneg_right hsqrt hm.le
  have hcell : T.cellOpen K = (FiniteElement.openBox a b : Set E3) :=
    cellOpen_uniformCubePartition_eq_openBox hM K
  have havg : cellAvgVal T g K = ⨍ y in T.cellOpen K, (g.cellPoly K : E3 → ℝ) y := by
    rw [cellAvgVal_def, setAverage_eq, smul_eq_mul]
  have hp := poincare_openBox hab hL
    ((contDiff_of_mem_localPolySpace (g.cellPoly K).2).of_le (by simp))
  simpa only [← hcell, ← havg, cellPoly_partialDerivBroken_apply] using hp

/-- Multi-dimensional $\mathcal{O}(h)$ gradient-averaging error bound (`asymp.tex:212`):
$\|\nabla \phi - \overline{\nabla \phi}\|_{L^2(\mathcal{T}^h)}^2 \le \frac{h^2}{2}
\sum_{K,i,j} \|\partial_j \partial_i \phi\|_{L^2(K)}^2$. -/
theorem sum_partialDerivBroken_sub_cellAvgPartialDeriv_sq_le {M : ℕ} (hM : 0 < M)
    (φ : BrokenPoly (uniformCubePartition M hM) .rectangular 1) :
    ∑ K : (uniformCubePartition M hM).Cell, ∑ i : Fin 3,
        ∫ x in (uniformCubePartition M hM).cellOpen K,
          (((partialDerivBroken i φ).cellPoly K : E3 → ℝ) x -
            ((cellAvgPartialDeriv (uniformCubePartition M hM) .rectangular 1 i φ).cellPoly
              K : E3 → ℝ) x) ^ 2 ≤
      ((uniformCubePartition M hM).meshSize ^ 2 / 2) *
        ∑ K : (uniformCubePartition M hM).Cell, ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x in (uniformCubePartition M hM).cellOpen K,
            ((partialDerivBroken j (partialDerivBroken i φ)).cellPoly K : E3 → ℝ) x ^ 2 := by
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    poincare_uniformCubePartition hM (partialDerivBroken i φ)
  rw [← Finset.mul_sum] at hsum
  simp_rw [cellPoly_cellAvgPartialDeriv_apply]
  rw [Finset.sum_comm]
  refine hsum.trans_eq ?_
  congr 1; exact Finset.sum_comm

end OneDimAndPoincare

/-! ### Section 4: Discrepancy Counterexample, Problem 3.1 Remark, and Joint Non-Vacuity -/

section DiscrepancyAndNonVacuity

/-- Literal (unnormalized) cell integral $\int_K v\,\mathrm{d}x$ corresponding to the missing
$|K|^{-1}$ factor in `asymp.tex:197`. -/
def literalCellAvgVal (T : PeriodicPolyhedralPartition) {kind : PolyElementKind} {k : ℕ}
    (v : BrokenPoly T kind k) (K : T.Cell) : ℝ :=
  ∫ x in T.cellOpen K, (v.cellPoly K : E3 → ℝ) x

/-- Literal (unnormalized) cell average partial derivative $(\partial_i v, 1)_K$ written in
`asymp.tex:197` without $|K|^{-1}$. -/
def literalCellAvgPartialDeriv (T : PeriodicPolyhedralPartition) (kind : PolyElementKind)
    (k : ℕ) (i : Fin 3) (v : BrokenPoly T kind k) : BrokenPoly T kind 0 where
  cellPoly K :=
    ⟨fun _ ↦ literalCellAvgVal T (partialDerivBroken i v) K, const_mem_localPolySpace kind 0 _⟩

/-- Pointwise evaluation of `literalCellAvgPartialDeriv`. -/
@[simp]
theorem cellPoly_literalCellAvgPartialDeriv_apply (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) (k : ℕ) (i : Fin 3) (v : BrokenPoly T kind k) (K : T.Cell)
    (x : E3) :
    ((literalCellAvgPartialDeriv T kind k i v).cellPoly K : E3 → ℝ) x =
      literalCellAvgVal T (partialDerivBroken i v) K := by rfl

/-- Refutation of the literal unnormalized identity `(\mathbf{J}, \nabla v_0)_K =
(\mathbf{J}, \overline{\nabla v_0}^{\mathrm{lit}})_K` (`asymp.tex:197-200`) on cell
`K₀ = (0,0,0)` of the $2 \times 2 \times 2$ uniform cube mesh:
$(\mathbf{J}, \nabla v_0)_{K_0} = 1/4 \ne 1/32 = (\mathbf{J}, (\nabla v_0, 1)_{K_0})_{K_0}$. -/
theorem literalCellAvg_identity_false :
    let T := uniformCubePartition 2 (by norm_num)
    let K₀ : T.Cell := fun _ ↦ 0
    let v₀ : BrokenPoly T .rectangular 1 := periodicHatBrokenPoly 1 le_rfl
    let J : Fin 3 → BrokenPoly T .rectangular 0 := fun i ↦
      if i = 0 then ⟨fun _ ↦ ⟨fun _ ↦ 1, const_mem_localPolySpace .rectangular 0 1⟩⟩ else 0
    (∑ i : Fin 3, ∫ x in T.cellOpen K₀, ((J i).cellPoly K₀ : E3 → ℝ) x *
        ((partialDerivBroken i v₀).cellPoly K₀ : E3 → ℝ) x) = 1 / 4 ∧
      (∑ i : Fin 3, ∫ x in T.cellOpen K₀, ((J i).cellPoly K₀ : E3 → ℝ) x *
        ((literalCellAvgPartialDeriv T .rectangular 1 i v₀).cellPoly K₀ : E3 → ℝ) x) =
        1 / 32 ∧
      (∑ i : Fin 3, ∫ x in T.cellOpen K₀, ((J i).cellPoly K₀ : E3 → ℝ) x *
        ((partialDerivBroken i v₀).cellPoly K₀ : E3 → ℝ) x) ≠
      (∑ i : Fin 3, ∫ x in T.cellOpen K₀, ((J i).cellPoly K₀ : E3 → ℝ) x *
        ((literalCellAvgPartialDeriv T .rectangular 1 i v₀).cellPoly K₀ : E3 → ℝ) x) := by
  dsimp only
  let T := uniformCubePartition 2 (by norm_num)
  let K₀ : T.Cell := fun _ ↦ 0
  let v₀ : BrokenPoly T .rectangular 1 := periodicHatBrokenPoly 1 le_rfl
  let J : Fin 3 → BrokenPoly T .rectangular 0 := fun i ↦
    if i = 0 then ⟨fun _ ↦ ⟨fun _ ↦ 1, const_mem_localPolySpace .rectangular 0 1⟩⟩ else 0
  have hvol : (volume : Measure E3).real (T.cellOpen K₀) = 1 / 8 := by
    rw [cellOpen_uniformCubePartition_eq_openBox (by norm_num) K₀, Measure.real_def,
      FiniteElement.volume_openBox]
    simp only [Fin.prod_univ_three, K₀, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.cast_zero, zero_add, zero_div, sub_zero, Nat.cast_ofNat]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hd0 : ∀ x : E3, ((partialDerivBroken 0 v₀).cellPoly K₀ : E3 → ℝ) x = 2 := fun x ↦ by
    rw [cellPoly_partialDerivBroken_apply]
    have hfun : (v₀.cellPoly K₀ : E3 → ℝ) = fun y : E3 ↦ 2 * y 0 := by
      ext y; rw [periodicHatBrokenPoly_apply]; simp [K₀]
    have hd : HasFDerivAt (fun y : E3 ↦ 2 * y 0) ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.const_mul 2
    rw [hfun, hd.fderiv]; simp [EuclideanSpace.single]
  have hJ0 : ∀ x : E3, ((J 0).cellPoly K₀ : E3 → ℝ) x = 1 := fun _ ↦ by
    have h0 : (J 0).cellPoly K₀ = ⟨fun _ ↦ 1, const_mem_localPolySpace .rectangular 0 1⟩ := by
      simp [J]
    rw [h0]
  have hlhs : (∑ i : Fin 3, ∫ x in T.cellOpen K₀, ((J i).cellPoly K₀ : E3 → ℝ) x *
      ((partialDerivBroken i v₀).cellPoly K₀ : E3 → ℝ) x) = 1 / 4 := by
    rw [Fin.sum_univ_three]
    have h1 : (∫ x in T.cellOpen K₀, ((J 1).cellPoly K₀ : E3 → ℝ) x *
        ((partialDerivBroken 1 v₀).cellPoly K₀ : E3 → ℝ) x) = 0 := by simp [J]
    have h2 : (∫ x in T.cellOpen K₀, ((J 2).cellPoly K₀ : E3 → ℝ) x *
        ((partialDerivBroken 2 v₀).cellPoly K₀ : E3 → ℝ) x) = 0 := by simp [J]
    have h0 : (∫ x in T.cellOpen K₀, ((J 0).cellPoly K₀ : E3 → ℝ) x *
        ((partialDerivBroken 0 v₀).cellPoly K₀ : E3 → ℝ) x) = 1 / 4 := by
      have hcongr :
          (∫ x in T.cellOpen K₀, ((J 0).cellPoly K₀ : E3 → ℝ) x *
              ((partialDerivBroken 0 v₀).cellPoly K₀ : E3 → ℝ) x) =
            ∫ _ in T.cellOpen K₀, (2 : ℝ) :=
        setIntegral_congr_fun (T.measurableSet_cellOpen K₀) fun x _ ↦ by
          rw [hJ0 x, hd0 x, one_mul]
      rw [hcongr, setIntegral_const, smul_eq_mul, hvol]; norm_num
    rw [h0, h1, h2]; norm_num
  have hrhs : (∑ i : Fin 3, ∫ x in T.cellOpen K₀, ((J i).cellPoly K₀ : E3 → ℝ) x *
      ((literalCellAvgPartialDeriv T .rectangular 1 i v₀).cellPoly K₀ : E3 → ℝ) x) = 1 / 32 := by
    rw [Fin.sum_univ_three]
    have hlit0 : literalCellAvgVal T (partialDerivBroken 0 v₀) K₀ = 1 / 4 := by
      rw [literalCellAvgVal, setIntegral_congr_fun (T.measurableSet_cellOpen K₀)
        fun x _ ↦ hd0 x, setIntegral_const, smul_eq_mul, hvol]; norm_num
    have h1 : (∫ x in T.cellOpen K₀, ((J 1).cellPoly K₀ : E3 → ℝ) x *
        ((literalCellAvgPartialDeriv T .rectangular 1 1 v₀).cellPoly K₀ : E3 → ℝ) x) = 0 := by
      simp [J]
    have h2 : (∫ x in T.cellOpen K₀, ((J 2).cellPoly K₀ : E3 → ℝ) x *
        ((literalCellAvgPartialDeriv T .rectangular 1 2 v₀).cellPoly K₀ : E3 → ℝ) x) = 0 := by
      simp [J]
    have h0 : (∫ x in T.cellOpen K₀, ((J 0).cellPoly K₀ : E3 → ℝ) x *
        ((literalCellAvgPartialDeriv T .rectangular 1 0 v₀).cellPoly K₀ : E3 → ℝ) x) =
        1 / 32 := by
      have hcongr :
          (∫ x in T.cellOpen K₀, ((J 0).cellPoly K₀ : E3 → ℝ) x *
              ((literalCellAvgPartialDeriv T .rectangular 1 0 v₀).cellPoly K₀ : E3 → ℝ) x) =
            ∫ _ in T.cellOpen K₀, (1 / 4 : ℝ) :=
        setIntegral_congr_fun (T.measurableSet_cellOpen K₀) fun x _ ↦ by
          rw [hJ0 x, cellPoly_literalCellAvgPartialDeriv_apply, hlit0, one_mul]
      rw [hcongr, setIntegral_const, smul_eq_mul, hvol]; norm_num
    rw [h0, h1, h2]; norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- Problem 3.1 (`asymp.tex:228-240`) diffusion limit theorem for heterogeneous polynomial spaces
`heterDeg 1` ($k_0 = 1$, $k_\ell = 0$ for $\ell \ge 1$): Problem 3.1 is uniquely solvable for
every $\varepsilon \in (0, \varepsilon_0]$, and as $\varepsilon \to 0^+$ its scalar flux and
current converge to the unique solution of `IsSymmAvgDiffusionCG1Solution` and
`IsAvgDiffusionCG1Solution` (and `IsDiffusionCG1Solution` on simplicial meshes). -/
theorem existsUnique_asympLimit_heter_one (T : PeriodicPolyhedralPartition)
    (kind : PolyElementKind) {N : ℕ} (hN : 1 ≤ N) {ε₀ : ℝ} {σ_t σ_a : T3 → ℝ}
    {σ_t_K σ_a_K : T.Cell → ℝ} {f : T3 → S2 → ℝ}
    (h₀ : RTEStandingAssumptions ε₀ σ_t σ_a f)
    (hσt_pos : ∀ K, 0 < σ_t_K K)
    (hσt_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_t (toUnitAddTorus x) = σ_t_K K)
    (hσa_eq : ∀ K, ∀ x ∈ T.cellOpen K, σ_a (toUnitAddTorus x) = σ_a_K K) :
    (∀ ε ∈ Set.Ioc 0 ε₀, ∃! u : BrokenPNPoly T kind N (heterDeg 1),
      ∀ v : BrokenPNPoly T kind N (heterDeg 1),
        dgBilinear T kind N (heterDeg 1) ε σ_t σ_a h₀.sigmaT_memLp_top
          h₀.sigmaA_memLp_top (absFluxMat N) u v =
          dgRhs T kind N (heterDeg 1) ε f h₀.source_memLp_two v) ∧
    (∃! p : continuousPeriodicSubmodule T kind 1 × (Fin 3 → BrokenPoly T kind 0),
      IsSymmAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f p.1 ∧
      IsAvgDiffusionCG1Solution T kind σ_t_K σ_a_K f p.1 ∧
      (∀ (i : Fin 3) (K : T.Cell),
        (p.2 i).cellPoly K =
          -(3 * σ_t_K K)⁻¹ • (cellAvgPartialDeriv T kind 1 i p.1.1).cellPoly K) ∧
      Tendsto (fun ε ↦ liftBrokenPoly (le_of_eq (heterDeg_apply 1 0)) (scalarFluxDG
        (dgSolutionEps T kind N (heterDeg 1) h₀ (absFluxMat N) (absFluxMat_posSemidef N) ε)))
        (𝓝[>] 0) (𝓝 p.1.1) ∧
      Tendsto (fun ε i ↦ liftBrokenPoly (le_of_eq (heterDeg_apply 1 1)) (currentVecDG hN ε
        (dgSolutionEps T kind N (heterDeg 1) h₀ (absFluxMat N) (absFluxMat_posSemidef N) ε) i))
        (𝓝[>] 0) (𝓝 p.2)) := by
  refine ⟨fun ε ⟨hε1, hε2⟩ ↦ existsUnique_SH_DG_heter T kind N 1 le_rfl (h₀.of_le hε1 hε2), ?_⟩
  obtain ⟨⟨φ_h, J_h⟩, ⟨hsol_h, ht_φ, ht_J⟩, _⟩ :=
    existsUnique_asympLimit T kind hN (heterDeg 1) h₀
  have hle0 : heterDeg 1 0 ≤ 1 := le_of_eq (heterDeg_apply 1 0)
  have hle0' : 1 ≤ heterDeg 1 0 := le_of_eq (heterDeg_apply 1 0).symm
  have hle1 : heterDeg 1 1 ≤ 0 := le_of_eq (by simp [heterDeg_apply])
  have hle1' : 0 ≤ heterDeg 1 1 := le_of_eq (by simp [heterDeg_apply])
  let φ₀ : continuousPeriodicSubmodule T kind 1 :=
    ⟨liftBrokenPoly hle0 φ_h.1, mem_continuousPeriodicSubmodule_iff.mpr
      ((isContinuousPeriodic_liftBrokenPoly_iff hle0 φ_h.1).mpr
        (mem_continuousPeriodicSubmodule_iff.mp φ_h.2))⟩
  let J₀ : Fin 3 → BrokenPoly T kind 0 := fun i ↦ liftBrokenPoly hle1 (J_h i)
  have hsol : IsDiffLimitSolution T kind 1 0 σ_t σ_a f φ₀ J₀ := by
    rw [isDiffLimitSolution_iff]; rw [isDiffLimitSolution_iff] at hsol_h
    refine ⟨fun v₀ ↦ ?_, fun v₁ ↦ ?_⟩
    · let v₀' : continuousPeriodicSubmodule T kind (heterDeg 1 0) :=
        ⟨liftBrokenPoly hle0' v₀.1, mem_continuousPeriodicSubmodule_iff.mpr
          ((isContinuousPeriodic_liftBrokenPoly_iff hle0' v₀.1).mpr
            (mem_continuousPeriodicSubmodule_iff.mp v₀.2))⟩
      have h1 := hsol_h.1 v₀'
      have hrhs :
          (4 * Real.pi * ∑ K : T.Cell, ∫ x in T.cellOpen K,
              angularAvg (f (toUnitAddTorus x)) * (v₀'.1.cellPoly K : E3 → ℝ) x) =
            4 * Real.pi * ∑ K : T.Cell, ∫ x in T.cellOpen K,
              angularAvg (f (toUnitAddTorus x)) * (v₀.1.cellPoly K : E3 → ℝ) x := by
        congr 1; refine Finset.sum_congr rfl fun K _ ↦
          setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ ?_
        rw [show (v₀'.1.cellPoly K : E3 → ℝ) x = (v₀.1.cellPoly K : E3 → ℝ) x from
          cellPoly_liftBrokenPoly_apply hle0' v₀.1 K x]
      refine Eq.trans ?_ (h1.trans hrhs)
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      have hsum :
          (∑ i : Fin 3, ∫ x in T.cellOpen K, ((J₀ i).cellPoly K : E3 → ℝ) x *
              ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x) =
            ∑ i : Fin 3, ∫ x in T.cellOpen K, ((J_h i).cellPoly K : E3 → ℝ) x *
              ((partialDerivBroken i v₀'.1).cellPoly K : E3 → ℝ) x := by
        refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (T.measurableSet_cellOpen K)
          fun x _ ↦ ?_
        have hJ_eq : ((J₀ i).cellPoly K : E3 → ℝ) x = ((J_h i).cellPoly K : E3 → ℝ) x :=
          cellPoly_liftBrokenPoly_apply hle1 (J_h i) K x
        have hdv : ((partialDerivBroken i v₀'.1).cellPoly K : E3 → ℝ) x =
            ((partialDerivBroken i v₀.1).cellPoly K : E3 → ℝ) x := by
          rw [show v₀'.1 = liftBrokenPoly hle0' v₀.1 from rfl,
            partialDerivBroken_liftBrokenPoly_apply hle0' i v₀.1 K x]
        rw [hJ_eq, hdv]
      have hφ_eq :
          (∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) * (φ₀.1.cellPoly K : E3 → ℝ) x *
              (v₀.1.cellPoly K : E3 → ℝ) x) =
            ∫ x in T.cellOpen K, σ_a (toUnitAddTorus x) * (φ_h.1.cellPoly K : E3 → ℝ) x *
              (v₀'.1.cellPoly K : E3 → ℝ) x :=
        setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ by
          rw [show (φ₀.1.cellPoly K : E3 → ℝ) x = (φ_h.1.cellPoly K : E3 → ℝ) x from
              cellPoly_liftBrokenPoly_apply hle0 φ_h.1 K x,
            show (v₀'.1.cellPoly K : E3 → ℝ) x = (v₀.1.cellPoly K : E3 → ℝ) x from
              cellPoly_liftBrokenPoly_apply hle0' v₀.1 K x]
      rw [hsum, hφ_eq]
    · let v₁' : Fin 3 → BrokenPoly T kind (heterDeg 1 1) := fun i ↦ liftBrokenPoly hle1' (v₁ i)
      have h2 := hsol_h.2 v₁'
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      have hsum1 :
          (∑ i : Fin 3, ∫ x in T.cellOpen K, ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x *
              ((v₁ i).cellPoly K : E3 → ℝ) x) =
            ∑ i : Fin 3, ∫ x in T.cellOpen K,
              ((partialDerivBroken i φ_h.1).cellPoly K : E3 → ℝ) x *
                ((v₁' i).cellPoly K : E3 → ℝ) x := by
        refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (T.measurableSet_cellOpen K)
          fun x _ ↦ ?_
        have hdφ : ((partialDerivBroken i φ₀.1).cellPoly K : E3 → ℝ) x =
            ((partialDerivBroken i φ_h.1).cellPoly K : E3 → ℝ) x := by
          rw [show φ₀.1 = liftBrokenPoly hle0 φ_h.1 from rfl,
            partialDerivBroken_liftBrokenPoly_apply hle0 i φ_h.1 K x]
        rw [hdφ, show (v₁' i).cellPoly K = (liftBrokenPoly hle1' (v₁ i)).cellPoly K from rfl,
          cellPoly_liftBrokenPoly_apply hle1' (v₁ i) K x]
      have hsum2 :
          (∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) *
              ∑ i : Fin 3, ((J₀ i).cellPoly K : E3 → ℝ) x * ((v₁ i).cellPoly K : E3 → ℝ) x) =
            ∫ x in T.cellOpen K, σ_t (toUnitAddTorus x) *
              ∑ i : Fin 3, ((J_h i).cellPoly K : E3 → ℝ) x * ((v₁' i).cellPoly K : E3 → ℝ) x :=
        setIntegral_congr_fun (T.measurableSet_cellOpen K) fun x _ ↦ by
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show ((J₀ i).cellPoly K : E3 → ℝ) x = ((J_h i).cellPoly K : E3 → ℝ) x from
              cellPoly_liftBrokenPoly_apply hle1 (J_h i) K x,
            show ((v₁' i).cellPoly K : E3 → ℝ) x = ((v₁ i).cellPoly K : E3 → ℝ) x from
              cellPoly_liftBrokenPoly_apply hle1' (v₁ i) K x]
      rw [hsum1, hsum2]
  have ht_φ' :
      Tendsto (fun ε ↦ liftBrokenPoly hle0 (scalarFluxDG
        (dgSolutionEps T kind N (heterDeg 1) h₀ (absFluxMat N) (absFluxMat_posSemidef N) ε)))
        (𝓝[>] 0) (𝓝 φ₀.1) :=
    ((liftBrokenPoly hle0).continuous_of_finiteDimensional.continuousAt.tendsto).comp ht_φ
  have ht_J' :
      Tendsto (fun ε i ↦ liftBrokenPoly hle1 (currentVecDG hN ε
        (dgSolutionEps T kind N (heterDeg 1) h₀ (absFluxMat N) (absFluxMat_posSemidef N) ε) i))
        (𝓝[>] 0) (𝓝 J₀) :=
    tendsto_pi_nhds.mpr fun i ↦
      ((liftBrokenPoly hle1).continuous_of_finiteDimensional.continuousAt.tendsto).comp
        ((tendsto_pi_nhds.mp ht_J) i)
  obtain ⟨hsym, hJ⟩ :=
    (isDiffLimitSolution_one_zero_iff_isSymmAvgDiffusionCG1Solution hσt_pos hσt_eq hσa_eq
      φ₀ J₀).mp hsol
  have havg := isSymmAvgDiffusionCG1Solution_iff_isAvgDiffusionCG1Solution.mp hsym
  refine ⟨⟨φ₀, J₀⟩, ⟨hsym, havg, hJ, ht_φ', ht_J'⟩, ?_⟩
  rintro ⟨φ', J'⟩ ⟨hsym', _, hJ', _, _⟩
  have hφ_eq : φ' = φ₀ := isSymmAvgDiffusionCG1Solution_unique hσt_pos
    (fun K ↦ by
      have _ : Nonempty T.Cell := T.cellNonempty
      obtain ⟨σa_min, ha_pos, ha_ae⟩ := h₀.sigmaA_pos_bound
      have ha_cell := ae_cellOpen_of_ae_torus K ha_ae
      have : (ae (volume.restrict (T.cellOpen K))).NeBot := ae_neBot.mpr (by
        rw [ne_eq, Measure.restrict_eq_zero]
        exact ((T.isOpen_cellOpen K).measure_pos volume (T.cellOpen_nonempty' K)).ne')
      obtain ⟨x, hxa, hxO⟩ := (ha_cell.and (eventually_mem_set.mpr
        (ae_restrict_mem (T.measurableSet_cellOpen K)))).exists
      have : σ_a (toUnitAddTorus x) = σ_a_K K := hσa_eq K x hxO
      linarith)
    hsym' hsym
  subst hφ_eq; refine Prod.ext rfl (funext fun i ↦ ?_)
  ext K x; rw [hJ' i K, hJ i K]

/-- Joint non-vacuity and non-degeneracy witness for the diffusion limit formulations: with
$\sigma_{\mathrm{t}} = 2$, $\sigma_{\mathrm{a}} = 1$, a non-constant periodic source $f$, and the
$2 \times 2 \times 2$ uniform cube mesh, both `IsDiffusionCG1Solution` (`\eqref{eq:diff_fem}`)
and `IsSymmAvgDiffusionCG1Solution` (`\eqref{eq:diff_fem_avgnew}`) admit unique nonzero
solutions. -/
theorem exists_nondegenerate_diffusionLimit_witness :
    ∃ (T : PeriodicPolyhedralPartition) (σ_t_K σ_a_K : T.Cell → ℝ) (f : T3 → S2 → ℝ),
      (∀ K, 0 < σ_t_K K) ∧
      (∀ K, 0 < σ_a_K K) ∧
      (¬ ∃ c : ℝ, ∀ (x : T3) (v : S2), f x v = c) ∧
      (1 < Fintype.card T.Cell ∧ 0 < T.meshSize ∧ T.meshSize < 1) ∧
      (∃! φ₀ : continuousPeriodicSubmodule T .rectangular 1,
        IsDiffusionCG1Solution T .rectangular σ_t_K σ_a_K f φ₀ ∧ φ₀ ≠ 0) ∧
      (∃! φ₀' : continuousPeriodicSubmodule T .rectangular 1,
        IsSymmAvgDiffusionCG1Solution T .rectangular σ_t_K σ_a_K f φ₀' ∧ φ₀' ≠ 0) := by
  let T := uniformCubePartition 2 (by norm_num)
  let σ_t_K : T.Cell → ℝ := fun _ ↦ 2
  let σ_a_K : T.Cell → ℝ := fun _ ↦ 1
  let k0 : Fin 3 → ℤ := Pi.single 0 1
  let φ : T3 → ℝ := fun x ↦ (UnitAddTorus.mFourier k0 x).re
  let f : T3 → S2 → ℝ := fun x _ ↦ 2 + φ x
  have hφ_cont : Continuous φ := Complex.continuous_re.comp (UnitAddTorus.mFourier k0).continuous
  have hφ_abs : ∀ x : T3, |φ x| ≤ 1 := fun x ↦ by
    have h1 := (Complex.abs_re_le_norm (UnitAddTorus.mFourier k0 x)).trans
      ((UnitAddTorus.mFourier k0).norm_coe_le_norm x)
    rwa [UnitAddTorus.mFourier_norm] at h1
  let x₀ : T3 := 0; let x₁ : T3 := toUnitAddTorus (WithLp.toLp 2 ![1 / 2, 0, 0])
  have hφ_x₀ : φ x₀ = 1 := by simp [φ, x₀, k0, UnitAddTorus.mFourier_single]
  have hφ_x₁ : φ x₁ = -1 := by
    dsimp [φ, k0]
    rw [UnitAddTorus.mFourier_single,
      show x₁ 0 = ((1 / 2 : ℝ) : UnitAddCircle) from by
        simp [x₁, MeasureTheory.toUnitAddTorus_apply], fourier_coe_apply,
      show (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / (1 : ℝ)) =
        Real.pi * Complex.I from by push_cast; ring, Complex.exp_pi_mul_I]
    simp
  have hf_nc : ¬ ∃ c : ℝ, ∀ (x : T3) (v : S2), f x v = c := by
    rintro ⟨c, hc⟩
    let ω₀ : S2 := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    have h0 := hc x₀ ω₀; have h1 := hc x₁ ω₀; dsimp [f] at h0 h1; linarith
  have _ : IsFiniteMeasure sphereMeas := isFiniteMeasure_sphereMeas
  have hf_cont : Continuous (Function.uncurry f) :=
    (continuous_const.add hφ_cont).comp continuous_fst
  have hf_lp : MemLp (Function.uncurry f) 2 (volume.prod sphereMeas) :=
    hf_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let oneV : continuousPeriodicSubmodule T .rectangular 1 :=
    ⟨⟨fun _ ↦ ⟨fun _ ↦ 1, const_mem_localPolySpace .rectangular 1 1⟩⟩,
      mem_continuousPeriodicSubmodule_iff.mpr ((isContinuousPeriodic_iff_facetJump_eq_zero _).mpr
        fun K i x hx ↦ by simp [facetJump_def, tracePlus_def, traceMinus_def])⟩
  have hrhs_pos : 0 < (4 * Real.pi) * ∑ K : T.Cell, ∫ x in T.cellOpen K,
      angularAvg (f (toUnitAddTorus x)) * (oneV.1.cellPoly K : E3 → ℝ) x := by
    have hcell (K : T.Cell) :
        volume.real (T.cellOpen K) ≤ ∫ x in T.cellOpen K,
          angularAvg (f (toUnitAddTorus x)) * (oneV.1.cellPoly K : E3 → ℝ) x := by
      have hge : ∀ x : E3, 1 ≤ angularAvg (f (toUnitAddTorus x)) *
          (oneV.1.cellPoly K : E3 → ℝ) x := fun x ↦ by
        have hx := (abs_le.mp (hφ_abs (toUnitAddTorus x))).1
        rw [show (oneV.1.cellPoly K : E3 → ℝ) x = 1 from rfl, mul_one,
          show f (toUnitAddTorus x) = fun _ ↦ 2 + φ (toUnitAddTorus x) from rfl, angularAvg_const]
        linarith
      have h_int : IntegrableOn (fun x : E3 ↦
          angularAvg (f (toUnitAddTorus x)) * (oneV.1.cellPoly K : E3 → ℝ) x)
          (T.cellOpen K) volume := integrableOn_angularAvg_mul_cellPoly K hf_lp _
      have hvol_int : IntegrableOn (fun _ : E3 ↦ (1 : ℝ)) (T.cellOpen K) volume :=
        integrableOn_const (hs := by
          have hlt := (measure_mono (T.cellOpen_subset' K)).trans_lt
            (by rw [volume_unitCubeOpen]; exact ENNReal.one_lt_top)
          exact hlt.ne)
      calc volume.real (T.cellOpen K)
          = ∫ _ in T.cellOpen K, (1 : ℝ) := by simp
        _ ≤ ∫ x in T.cellOpen K,
            angularAvg (f (toUnitAddTorus x)) * (oneV.1.cellPoly K : E3 → ℝ) x :=
          setIntegral_mono_on hvol_int h_int (T.measurableSet_cellOpen K) fun x _ ↦ hge x
    have hsum_pos : 0 < ∑ K : T.Cell, ∫ x in T.cellOpen K,
        angularAvg (f (toUnitAddTorus x)) * (oneV.1.cellPoly K : E3 → ℝ) x :=
      lt_of_lt_of_le (Finset.sum_pos (fun K _ ↦ volume_real_cellOpen_pos T K) Finset.univ_nonempty)
        (Finset.sum_le_sum fun K _ ↦ hcell K)
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) hsum_pos
  obtain ⟨φ₀, hφ₀, huniq₀⟩ :=
    existsUnique_isDiffusionCG1Solution T .rectangular (σ_t_K := σ_t_K) (σ_a_K := σ_a_K)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hf_lp
  obtain ⟨φ₀', hφ₀', huniq₀'⟩ :=
    existsUnique_isSymmAvgDiffusionCG1Solution T .rectangular (σ_t_K := σ_t_K) (σ_a_K := σ_a_K)
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hf_lp
  have hne₀ : φ₀ ≠ 0 := by
    rintro rfl
    have heq := (isDiffusionCG1Solution_iff.mp hφ₀) oneV
    simp only [Submodule.coe_zero, map_zero, cellPoly_zero, Pi.zero_apply,
      zero_mul, integral_zero, Finset.sum_const_zero, mul_zero, add_zero] at heq
    linarith
  have hne₀' : φ₀' ≠ 0 := by
    rintro rfl
    have heq := (isSymmAvgDiffusionCG1Solution_iff.mp hφ₀') oneV
    simp only [Submodule.coe_zero, map_zero, cellPoly_zero, cellPoly_cellAvgPartialDeriv_apply,
      cellAvgVal_def, Pi.zero_apply, zero_mul, integral_zero, Finset.sum_const_zero, mul_zero,
      add_zero] at heq
    linarith
  have hcard : 1 < Fintype.card T.Cell := by change 1 < Fintype.card (Fin 3 → Fin 2); simp
  have hmesh_lt : T.meshSize < 1 := by
    rw [meshSize_uniformCubePartition_eq (by norm_num)]
    have hsqrt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  exact ⟨T, σ_t_K, σ_a_K, f, fun _ ↦ by norm_num, fun _ ↦ by norm_num, hf_nc,
    ⟨hcard, meshSize_uniformCubePartition_pos (by norm_num), hmesh_lt⟩,
    ⟨φ₀, ⟨hφ₀, hne₀⟩, fun ψ ⟨hψ, _⟩ ↦ huniq₀ ψ hψ⟩,
    ⟨φ₀', ⟨hφ₀', hne₀'⟩, fun ψ ⟨hψ, _⟩ ↦ huniq₀' ψ hψ⟩⟩

end DiscrepancyAndNonVacuity

end Papers.arxiv_2404_10159

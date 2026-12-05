module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "On large submodules in
   Hilbert C⁎-modules", arXiv:2402.07288, https://arxiv.org/abs/2402.07288, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128781. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HilbertCStarModule.L2
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Papers.arxiv_2402_07288.Defs
public import Papers.arxiv_2402_07288.ExampleContinuous
public import Papers.arxiv_2402_07288.InnerProductExtension
public import TauCeti.Analysis.CStarAlgebra.Module.Self

/-!
# Section 8, Example 2: General `M₁` Criterion on `ℓ²(C(X, ℂ))`

This module formalizes the general sufficient criterion for membership in `M₁` from Section 8,
Example 2 of V. Manuilov, *On large submodules in Hilbert $C^*$-modules* (`arXiv:2402.07288`,
`main.tex:700`): for any compact Hausdorff space `X`, `A = C(X, ℂ)`, `M = ℓ²(A)`, and any nowhere
dense subset `F ⊆ X`, if a dual functional `f ∈ M'` has coefficient series
`∑' n, ‖f(e_n)(x)‖²` converging pointwise on `Fᶜ` to a continuous function on `Fᶜ`, then
`f ∈ M₁`.

All proofs use standard Lean axioms.
-/

public section

open MulOpposite Filter Topology
open scoped ComplexOrder

namespace Papers.arxiv_2402_07288

noncomputable section GeneralCXM1

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private lemma star_mul_self_cx (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private def evalAddCX (x : X) : C(X, ℂ) →+ ℂ where
  toFun g := g x
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma op_smul_single_one_CX (n : ℕ) (a : C(X, ℂ)) :
    op a • CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n (1 : C(X, ℂ)) =
      CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n a := by
  ext j x
  rw [CStarModule.L2.smul_op_apply, op_smul_eq_mul]
  by_cases hj : j = n
  · subst hj; simp [CStarModule.L2.single_apply_self]
  · simp [CStarModule.L2.single_apply_of_ne hj]

private lemma cstarInner_single_one_left_CX (n : ℕ)
    (m : CStarModule.L2 ℕ C(X, ℂ)ᵐᵒᵖ C(X, ℂ)) :
    cstarInner C(X, ℂ) (CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n (1 : C(X, ℂ))) m = m n := by
  rw [cstarInner_def, CStarModule.L2.inner_single_left,
    CStarModule.unop_inner_mulOpposite, star_one, one_mul]

/-- The sequence of continuous coefficient functions `f_n = f(e_n) ∈ C(X, ℂ)` of a dual functional
`f ∈ (ℓ²(C(X, ℂ)))'`. -/
def dualCoeffCX (f : DualModule C(X, ℂ) (CStarModule.L2 ℕ C(X, ℂ)ᵐᵒᵖ C(X, ℂ))) (n : ℕ) :
    C(X, ℂ) :=
  f (CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n (1 : C(X, ℂ)))

@[simp]
lemma dualCoeffCX_apply (f : DualModule C(X, ℂ) (CStarModule.L2 ℕ C(X, ℂ)ᵐᵒᵖ C(X, ℂ))) (n : ℕ) :
    dualCoeffCX f n = f (CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n (1 : C(X, ℂ))) := by rfl

private lemma dualCX_single_eq (f : DualModule C(X, ℂ) (CStarModule.L2 ℕ C(X, ℂ)ᵐᵒᵖ C(X, ℂ)))
    (n : ℕ) (a : C(X, ℂ)) :
    f (CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n a) = star a * dualCoeffCX f n := by
  rw [← op_smul_single_one_CX, f.map_op_smul, dualCoeffCX_apply]

/-- Uniform pointwise Bessel bound: for any `f ∈ (ℓ²(C(X, ℂ)))'`, finite `s`, and `x ∈ X`,
`∑ n ∈ s, ‖f(e_n)(x)‖² ≤ ‖f‖²`. -/
theorem sum_norm_sq_dualCoeffCX_le
    (f : DualModule C(X, ℂ) (CStarModule.L2 ℕ C(X, ℂ)ᵐᵒᵖ C(X, ℂ)))
    (s : Finset ℕ) (x : X) :
    ∑ n ∈ s, ‖dualCoeffCX f n x‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  set S : ℝ := ∑ n ∈ s, ‖dualCoeffCX f n x‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let v : CStarModule.L2 ℕ C(X, ℂ)ᵐᵒᵖ C(X, ℂ) :=
    ∑ n ∈ s, CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n (ContinuousMap.const X (dualCoeffCX f n x))
  have hv_apply : ∀ j : ℕ, v j =
      if j ∈ s then ContinuousMap.const X (dualCoeffCX f j x) else 0 := by
    intro j
    change (CStarModule.L2.evalCLM (I := ℕ) (A := C(X, ℂ)ᵐᵒᵖ) j v) = _
    rw [map_sum]
    simp only [CStarModule.L2.evalCLM_apply]
    by_cases hj : j ∈ s
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j]
      · exact CStarModule.L2.single_apply_self j _
      · intro k _ hkj; exact CStarModule.L2.single_apply_of_ne (Ne.symm hkj) _
      · intro h; exact absurd hj h
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro k hk
      have hne : j ≠ k := fun h ↦ hj (h ▸ hk)
      exact CStarModule.L2.single_apply_of_ne hne _
  have hinner_v : cstarInner C(X, ℂ) v v = ContinuousMap.const X (S : ℂ) := by
    ext y
    rw [cstarInner_def, CStarModule.L2.inner_eq_tsum]
    have htsum : unop (∑' j : ℕ, inner C(X, ℂ)ᵐᵒᵖ (v j) (v j)) =
        ∑' j : ℕ, star (v j) * v j := by
      have hsum : Summable (fun j : ℕ ↦ inner C(X, ℂ)ᵐᵒᵖ (v j) (v j)) := v.summable_inner
      have h1 := hsum.hasSum.map (MulOpposite.opAddEquiv (α := C(X, ℂ))).symm continuous_unop
      exact (h1.congr_fun fun j ↦ CStarModule.unop_inner_mulOpposite (v j) (v j)).tsum_eq.symm
    rw [htsum, tsum_eq_sum (s := s)]
    · change evalAddCX y (∑ j ∈ s, star (v j) * v j) = (S : ℂ)
      rw [map_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      change star (v j y) * v j y = _
      simp only [hv_apply j, hj, ↓reduceIte, ContinuousMap.const_apply, star_mul_self_cx]
    · intro j hj
      simp only [hv_apply j, hj, ↓reduceIte, star_zero, zero_mul]
  have hnorm_v_sq : ‖v‖ ^ 2 ≤ S := by
    rw [norm_sq_eq_norm_cstarInner (A := C(X, ℂ)), hinner_v]
    refine ContinuousMap.norm_le _ hS_nn |>.mpr fun y ↦ ?_
    rw [ContinuousMap.const_apply, Complex.norm_real, Real.norm_of_nonneg hS_nn]
  have hnorm_v : ‖v‖ ≤ Real.sqrt S := Real.le_sqrt_of_sq_le hnorm_v_sq
  have hfv_x : (f v) x = (S : ℂ) := by
    have hmap : f v = ∑ n ∈ s,
        f (CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n (ContinuousMap.const X (dualCoeffCX f n x))) :=
      map_sum f.toContinuousLinearMap.toAddMonoidHom _ s
    rw [hmap]
    change evalAddCX x _ = (S : ℂ)
    rw [map_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change f (CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n _) x = _
    rw [dualCX_single_eq]
    change star (dualCoeffCX f n x) * dualCoeffCX f n x = _
    exact star_mul_self_cx (dualCoeffCX f n x)
  have hS_le : S ≤ ‖f‖ * Real.sqrt S := by
    calc S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS_nn]
      _ = ‖(f v) x‖ := by rw [hfv_x]
      _ ≤ ‖f v‖ := ContinuousMap.norm_coe_le_norm (f v) x
      _ ≤ ‖f‖ * ‖v‖ := f.norm_apply_le v
      _ ≤ ‖f‖ * Real.sqrt S := mul_le_mul_of_nonneg_left hnorm_v (norm_nonneg f)
  by_cases hS0 : S = 0
  · rw [hS0]; exact sq_nonneg ‖f‖
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hsq : Real.sqrt S ≤ ‖f‖ := by
      have hpos_rt : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
      have h1 : Real.sqrt S * Real.sqrt S ≤ ‖f‖ * Real.sqrt S := by
        simpa [Real.mul_self_sqrt hS_nn] using hS_le
      exact le_of_mul_le_mul_right h1 hpos_rt
    calc S = (Real.sqrt S) ^ 2 := (Real.sq_sqrt hS_nn).symm
      _ ≤ ‖f‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg S) hsq 2

/-- Dini's theorem for a series of non-negative continuous functions on a compact space `X`:
pointwise convergence to a continuous function `g : X → ℝ` implies uniform convergence of partial
sums. -/
private lemma tendsto_finset_sum_uniform_of_hasSum_continuous (a : ℕ → C(X, ℂ))
    (g : C(X, ℝ)) (hsum : ∀ x : X, HasSum (fun n : ℕ ↦ ‖a n x‖ ^ 2) (g x)) :
    HasSum (fun n : ℕ ↦ star (a n) * a n)
      (⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩ : C(X, ℂ)) := by
  let gC : C(X, ℂ) := ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hle_sum : ∀ (N : ℕ) (x : X), ∑ n ∈ Finset.range N, ‖a n x‖ ^ 2 ≤ g x := fun N x ↦
    ((hsum x).summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)).trans_eq
      (hsum x).tsum_eq
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  let U : ℕ → Set X := fun N ↦ {x : X | g x - ∑ n ∈ Finset.range N, ‖a n x‖ ^ 2 < ε}
  have hUopen : ∀ N, IsOpen (U N) := fun N ↦ by
    have hcont : Continuous fun x : X ↦ g x - ∑ n ∈ Finset.range N, ‖a n x‖ ^ 2 := by
      have h1 : Continuous fun x : X ↦ ∑ n ∈ Finset.range N, ‖a n x‖ ^ 2 := by fun_prop
      exact g.continuous.sub h1
    exact isOpen_lt hcont continuous_const
  have hUmono : Monotone U := fun N₁ N₂ hle x hx ↦ by
    have hsum_le : ∑ n ∈ Finset.range N₁, ‖a n x‖ ^ 2 ≤ ∑ n ∈ Finset.range N₂, ‖a n x‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) (fun _ _ _ ↦ sq_nonneg _)
    change g x - ∑ n ∈ Finset.range N₂, ‖a n x‖ ^ 2 < ε
    linarith [show g x - ∑ n ∈ Finset.range N₁, ‖a n x‖ ^ 2 < ε from hx]
  have hUcov : Set.univ ⊆ ⋃ N : ℕ, U N := by
    intro x _
    have htend : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ‖a n x‖ ^ 2) atTop (𝓝 (g x)) :=
      (hsum x).tendsto_sum_nat
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    change g x - ∑ n ∈ Finset.range N, ‖a n x‖ ^ 2 < ε
    have h1 := hN N le_rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hle_sum N x))] at h1
    exact h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen hUcov
  let N₀ : ℕ := t.sup id
  refine ⟨Finset.range N₀, fun s hs ↦ ?_⟩
  rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
  intro x
  have hxU : x ∈ U N₀ := by
    have hx' : x ∈ ⋃ i ∈ t, U i := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion] at hx'
    obtain ⟨i, hit, hxi⟩ := hx'
    exact hUmono (Finset.le_sup (f := id) hit) hxi
  have hN₀_le : ∑ n ∈ Finset.range N₀, ‖a n x‖ ^ 2 ≤ ∑ n ∈ s, ‖a n x‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ sq_nonneg _)
  have hs_le : ∑ n ∈ s, ‖a n x‖ ^ 2 ≤ g x :=
    ((hsum x).summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)).trans_eq (hsum x).tsum_eq
  have hval : ((∑ n ∈ s, star (a n) * a n) - gC) x =
      (((∑ n ∈ s, ‖a n x‖ ^ 2) - g x : ℝ) : ℂ) := by
    change evalAddCX x (∑ n ∈ s, star (a n) * a n) - (g x : ℂ) = _
    rw [map_sum, Complex.ofReal_sub, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change star (a n x) * a n x = _
    exact star_mul_self_cx (a n x)
  rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hs_le)]
  linarith [show g x - ∑ n ∈ Finset.range N₀, ‖a n x‖ ^ 2 < ε from hxU]

/-- **Section 8, Example 2 (general `M₁` criterion, `main.tex:700`)**: Let `X` be a compact
Hausdorff space, `A = C(X, ℂ)`, `M = ℓ²(A)`, and `F ⊆ X` a nowhere dense subset
(`interior (closure F) = ∅`). If a functional `f ∈ M'` has coefficient series
`∑' n, ‖f(e_n)(x)‖²` converging pointwise on `Fᶜ` to a continuous function `S` on `Fᶜ`, then
`f ∈ M₁`. -/
theorem mem_M1_of_continuousOn_tsum_norm_sq [T2Space X]
    {F : Set X} (hF : interior (closure F) = ∅)
    (f : DualModule C(X, ℂ) (CStarModule.L2 ℕ C(X, ℂ)ᵐᵒᵖ C(X, ℂ)))
    {S : X → ℝ} (hScont : ContinuousOn S Fᶜ)
    (hSsum : ∀ x ∈ Fᶜ, HasSum (fun n : ℕ ↦ ‖dualCoeffCX f n x‖ ^ 2) (S x)) :
    f ∈ M1 C(X, ℂ) (CStarModule.L2 ℕ C(X, ℂ)ᵐᵒᵖ C(X, ℂ)) := by
  classical
  rw [mem_M1_iff]
  let J : RightIdeal C(X, ℂ) := vanishingIdeal (closure F)
  refine ⟨J, isClosed_vanishingIdeal (closure F),
    isEssential_vanishingIdeal_of_isClosed_interior_empty isClosed_closure hF, fun u hu ↦ ?_⟩
  rw [mem_vanishingIdeal] at hu
  let gFun : X → ℝ := fun x ↦ if x ∈ closure F then 0 else S x * ‖u x‖ ^ 2
  have hS_bound : ∀ x ∈ Fᶜ, 0 ≤ S x ∧ S x ≤ ‖f‖ ^ 2 := fun x hx ↦ by
    refine ⟨?_, ?_⟩
    · rw [← (hSsum x hx).tsum_eq]
      exact tsum_nonneg fun _ ↦ sq_nonneg _
    · exact le_of_tendsto (hSsum x hx).tendsto_sum_nat
        (Eventually.of_forall fun N ↦ sum_norm_sq_dualCoeffCX_le f (Finset.range N) x)
  have hgCont : Continuous gFun := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ closure F
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hu_cont : ContinuousAt (fun y : X ↦ ‖u y‖ ^ 2) x :=
        ((u.continuous.norm).pow 2).continuousAt
      have hux0 : ‖u x‖ ^ 2 = 0 := by simp [hu x hx]
      have hδpos : 0 < ε / (‖f‖ ^ 2 + 1) := div_pos hε (by positivity)
      have hnear : ∀ᶠ y in 𝓝 x, dist (‖u y‖ ^ 2) (‖u x‖ ^ 2) < ε / (‖f‖ ^ 2 + 1) :=
        Metric.tendsto_nhds.mp hu_cont.tendsto (ε / (‖f‖ ^ 2 + 1)) hδpos
      filter_upwards [hnear] with y hy
      have hgx : gFun x = 0 := by simp [gFun, hx]
      rw [hgx, Real.dist_eq, sub_zero]
      by_cases hyF : y ∈ closure F
      · simp [gFun, hyF, hε]
      · have hyFc : y ∈ Fᶜ := fun h ↦ hyF (subset_closure h)
        have hSbd := hS_bound y hyFc
        have hgnn : 0 ≤ S y * ‖u y‖ ^ 2 := mul_nonneg hSbd.1 (sq_nonneg _)
        have huy : ‖u y‖ ^ 2 < ε / (‖f‖ ^ 2 + 1) := by
          rw [hux0, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hy
          exact hy
        change |if y ∈ closure F then 0 else S y * ‖u y‖ ^ 2| < ε
        simp only [hyF, ↓reduceIte, abs_of_nonneg hgnn]
        calc S y * ‖u y‖ ^ 2 ≤ ‖f‖ ^ 2 * ‖u y‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hSbd.2 (sq_nonneg _)
          _ ≤ (‖f‖ ^ 2 + 1) * ‖u y‖ ^ 2 := by nlinarith [sq_nonneg ‖u y‖]
          _ < (‖f‖ ^ 2 + 1) * (ε / (‖f‖ ^ 2 + 1)) :=
              mul_lt_mul_of_pos_left huy (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
    · have hopen : IsOpen (closure F)ᶜ := isClosed_closure.isOpen_compl
      have hScont' : ContinuousOn S (closure F)ᶜ :=
        hScont.mono (Set.compl_subset_compl.mpr subset_closure)
      have hprod : ContinuousAt (fun y : X ↦ S y * ‖u y‖ ^ 2) x :=
        (hScont'.continuousAt (hopen.mem_nhds hx)).mul (((u.continuous.norm).pow 2).continuousAt)
      refine hprod.congr ?_
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hy' : y ∉ closure F := hy
      simp only [gFun, hy', ↓reduceIte]
  let g : C(X, ℝ) := ⟨gFun, hgCont⟩
  have hsum_u : ∀ x : X, HasSum (fun n : ℕ ↦ ‖(dualCoeffCX f n * u) x‖ ^ 2) (g x) := by
    intro x
    by_cases hx : x ∈ closure F
    · have hgx : g x = 0 := by change gFun x = 0; simp [gFun, hx]
      rw [hgx]
      have hzero : (fun n : ℕ ↦ ‖(dualCoeffCX f n * u) x‖ ^ 2) = fun _ ↦ 0 := by
        funext n
        change ‖dualCoeffCX f n x * u x‖ ^ 2 = 0
        rw [hu x hx, mul_zero, norm_zero, sq, zero_mul]
      rw [hzero]
      exact hasSum_zero
    · have hxFc : x ∈ Fᶜ := fun h ↦ hx (subset_closure h)
      have hgx : g x = S x * ‖u x‖ ^ 2 := by change gFun x = _; simp [gFun, hx]
      rw [hgx]
      have h1 := (hSsum x hxFc).mul_right (‖u x‖ ^ 2)
      refine h1.congr_fun fun n ↦ ?_
      change ‖dualCoeffCX f n x * u x‖ ^ 2 = ‖dualCoeffCX f n x‖ ^ 2 * ‖u x‖ ^ 2
      rw [norm_mul, mul_pow]
  have hsumC := tendsto_finset_sum_uniform_of_hasSum_continuous
    (fun n ↦ dualCoeffCX f n * u) g hsum_u
  have hsum_op :
      Summable (fun n : ℕ ↦ inner C(X, ℂ)ᵐᵒᵖ (dualCoeffCX f n * u) (dualCoeffCX f n * u)) := by
    have h1 := hsumC.map (MulOpposite.opAddEquiv (α := C(X, ℂ))) continuous_op
    exact (h1.congr_fun fun n ↦ (CStarModule.inner_mulOpposite _ _).symm).summable
  let m : CStarModule.L2 ℕ C(X, ℂ)ᵐᵒᵖ C(X, ℂ) := ⟨fun n ↦ dualCoeffCX f n * u, hsum_op⟩
  refine ⟨m, ?_⟩
  apply DualModule.ext
  intro z
  have h1 : HasSum (fun n : ℕ ↦ (op u • f) (CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n (z n)))
      ((op u • f) z) :=
    (CStarModule.L2.hasSum_single z).map (op u • f).toContinuousLinearMap.toAddMonoidHom
      (op u • f).continuous
  have h2 : HasSum (fun n : ℕ ↦ DualModule.embed (A := C(X, ℂ)) m
      (CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n (z n))) (DualModule.embed (A := C(X, ℂ)) m z) :=
    (CStarModule.L2.hasSum_single z).map
      (DualModule.embed (A := C(X, ℂ)) m).toContinuousLinearMap.toAddMonoidHom
      (DualModule.embed (A := C(X, ℂ)) m).continuous
  have hterm : ∀ n : ℕ, (op u • f) (CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n (z n)) =
      DualModule.embed (A := C(X, ℂ)) m (CStarModule.L2.single (A := C(X, ℂ)ᵐᵒᵖ) n (z n)) := by
    intro n
    rw [DualModule.op_smul_apply, dualCX_single_eq, DualModule.embed_apply,
      ← op_smul_single_one_CX, cstarInner_op_smul_left, cstarInner_single_one_left_CX]
    exact mul_assoc _ _ _
  exact h1.unique (h2.congr_fun fun n ↦ hterm n)

end GeneralCXM1

end Papers.arxiv_2402_07288

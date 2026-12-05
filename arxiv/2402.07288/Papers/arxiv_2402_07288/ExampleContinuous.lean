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
public import Papers.arxiv_2402_07288.InnerProductExtension
public import Papers.arxiv_2402_07288.SubmoduleHierarchy
public import TauCeti.Analysis.CStarAlgebra.Module.Self

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Section 8, Example 2: Essential Ideals in `C(X, ℂ)` and `M₀ = M̃ = j(M)` for `ℓ²(C([0, 1], ℂ))`

This file formalizes Section 8, Example 2 of V. Manuilov, *On large submodules in Hilbert
$C^*$-modules* (arXiv:2402.07288), together with a complete structural disproof (Erratum 2) of
the claim in Example 2 that the piecewise-linear tent functional `f = (f_i)` lies in `M̃`:

1. **Essential closed ideals in `C(X, ℂ)`**: For any compact Hausdorff space `X`, the vanishing
   ideal `vanishingIdeal F = {h ∈ C(X, ℂ) | h|_F = 0}` is closed, and is essential whenever `F` is
   closed with empty interior; conversely, the common zero set of any essential right ideal in
   `C(X, ℂ)` has empty interior.
2. **Collapse of `M₀` and `M̃` on `ℓ²(C([0, 1], ℂ))` (Erratum 2)**: For `A = C([0, 1], ℂ)` and
   `M = ℓ²(A)`, we prove `M0 C01 L2C01 = Set.range DualModule.embed` and
   `Mtilde C01 L2C01 = Set.range DualModule.embed`.
3. **Concrete tent functionals `ex2F` and `ex2G`**: We construct the piecewise-linear tent
   functions `tentFunc n` and functionals `ex2F = (f_n)` and `ex2G = (f_{2n})`, prove that both
   belong to `M1 C01 L2C01` (witnessed by `vanishingIdeal {0}`), that neither belongs to
   `Set.range DualModule.embed` nor to `Mtilde C01 L2C01` (confirming `g ∉ M̃` and refuting
   `f ∈ M̃`), and that `∑' k, ‖f_k(t)‖²` oscillates between `1` and `1 / 2` along sequences
   converging to `0`.

All proofs use standard Lean axioms.
-/

public section

open MulOpposite Filter Topology
open scoped ComplexOrder

namespace Papers.arxiv_2402_07288

/-! ### Part 1: Essential Closed Ideals in `C(X, ℂ)` -/

section EssentialIdealsCX

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The closed right ideal `{h ∈ C(X, ℂ) | ∀ x ∈ F, h x = 0}` of continuous functions vanishing
on `F ⊆ X`. -/
def vanishingIdeal (F : Set X) : RightIdeal C(X, ℂ) where
  toSubmodule :=
    { carrier := {h : C(X, ℂ) | ∀ x ∈ F, h x = 0}
      add_mem' := fun {h₁ h₂} hh₁ hh₂ x hx ↦ by
        change h₁ x + h₂ x = 0
        rw [hh₁ x hx, hh₂ x hx, add_zero]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c {h} hh x hx ↦ by
        change c * h x = 0
        rw [hh x hx, mul_zero] }
  mul_mem_right' := fun {h} hh a x hx ↦ by
    change h x * a x = 0
    rw [hh x hx, zero_mul]

@[simp]
lemma mem_vanishingIdeal {F : Set X} {h : C(X, ℂ)} :
    h ∈ vanishingIdeal F ↔ ∀ x ∈ F, h x = 0 := by rfl

/-- The vanishing ideal of any subset `F ⊆ X` is closed in `C(X, ℂ)`. -/
lemma isClosed_vanishingIdeal (F : Set X) :
    IsClosed ((vanishingIdeal F : RightIdeal C(X, ℂ)) : Set C(X, ℂ)) := by
  have hEq : ((vanishingIdeal F : RightIdeal C(X, ℂ)) : Set C(X, ℂ)) =
      ⋂ x ∈ F, {h : C(X, ℂ) | h x = 0} := by
    ext h
    simp [mem_vanishingIdeal]
  rw [hEq]
  exact isClosed_biInter fun x _ ↦ isClosed_eq (continuous_eval_const x) continuous_const

/-- If `F ⊆ X` is a closed nowhere dense subset of a compact Hausdorff space `X`, then
`vanishingIdeal F` is an essential right ideal of `C(X, ℂ)`. -/
theorem isEssential_vanishingIdeal_of_isClosed_interior_empty [T2Space X] {F : Set X}
    (hF : IsClosed F) (hint : interior F = ∅) :
    IsEssentialRightIdeal (vanishingIdeal F) := by
  rw [isEssentialRightIdeal_iff_prime, isEssentialRightIdeal'_def]
  intro a ha
  have hex₀ : ∃ x₀ : X, a x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha (DFunLike.ext _ _ hall)
  obtain ⟨x₀, hx₀⟩ := hex₀
  have hopen : IsOpen {x : X | a x ≠ 0} :=
    (isClosed_eq a.continuous continuous_const).isOpen_compl
  have hdense : Dense Fᶜ := by
    rw [dense_iff_closure_eq, closure_compl, hint, Set.compl_empty]
  obtain ⟨u, hau, huF⟩ := hdense.inter_open_nonempty {x : X | a x ≠ 0} hopen ⟨x₀, hx₀⟩
  have hdisj : Disjoint F ({u} : Set X) := Set.disjoint_singleton_right.mpr huF
  obtain ⟨f, hf0, hf1, _⟩ := exists_continuous_zero_one_of_isClosed hF isClosed_singleton hdisj
  let b : C(X, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  refine ⟨b, ?_, ?_⟩
  · rw [mem_vanishingIdeal]
    intro x hx
    change a x * (f x : ℂ) = 0
    rw [hf0 hx, Pi.zero_apply, Complex.ofReal_zero, mul_zero]
  · intro hab
    have hval : (a * b) u = 0 := congrArg (fun g : C(X, ℂ) ↦ g u) hab
    change a u * (f u : ℂ) = 0 at hval
    have hfu : f u = 1 := hf1 (Set.mem_singleton u)
    rw [hfu, Complex.ofReal_one, mul_one] at hval
    exact hau hval

/-- Conversely, the common zero set of any essential right ideal in `C(X, ℂ)` has empty interior. -/
theorem interior_zeroSet_eq_empty_of_isEssential [T2Space X] {J : RightIdeal C(X, ℂ)}
    (hJ : IsEssentialRightIdeal J) :
    interior {x : X | ∀ h ∈ J, h x = 0} = ∅ := by
  set Z : Set X := {x : X | ∀ h ∈ J, h x = 0}
  by_contra hne
  obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
  set V : Set X := interior Z
  have hVopen : IsOpen V := isOpen_interior
  have hdisj : Disjoint Vᶜ ({u} : Set X) := Set.disjoint_singleton_right.mpr (by simpa using hu)
  obtain ⟨f, hf0, hf1, _⟩ :=
    exists_continuous_zero_one_of_isClosed hVopen.isClosed_compl isClosed_singleton hdisj
  let a : C(X, ℂ) := ⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have ha0 : a ≠ 0 := by
    intro h0
    have hval : a u = 0 := congrArg (fun g : C(X, ℂ) ↦ g u) h0
    have hfu : f u = 1 := hf1 (Set.mem_singleton u)
    change (f u : ℂ) = 0 at hval
    rw [hfu, Complex.ofReal_one] at hval
    exact one_ne_zero hval
  have hthick := isThick_of_isEssential hJ
  rw [isThickRightIdeal_def] at hthick
  refine ha0 (hthick a fun h hh ↦ ?_)
  ext x
  change a x * h x = 0
  by_cases hxV : x ∈ V
  · have hxZ : x ∈ Z := interior_subset hxV
    rw [hxZ h hh, mul_zero]
  · have hfx : f x = 0 := hf0 hxV
    change (f x : ℂ) * h x = 0
    rw [hfx, Complex.ofReal_zero, zero_mul]

end EssentialIdealsCX

/-! ### Part 2: Collapse of `M₀` and `M̃` on `ℓ²(C([0, 1], ℂ))` (Erratum 2) -/

noncomputable section L2C01Collapse

private lemma star_mul_self_c (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private def evalAdd (t : I01) : C01 →+ ℂ where
  toFun g := g t
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma hasSum_cstarInner_L2 (x y : L2C01) :
    HasSum (fun n : ℕ ↦ star (x n) * y n) (cstarInner C01 x y) := by
  have h1 : HasSum (fun n : ℕ ↦ inner C01ᵐᵒᵖ (x n) (y n)) (inner C01ᵐᵒᵖ x y) := by
    rw [CStarModule.L2.inner_eq_tsum]
    exact (CStarModule.L2.summable_inner_cross x y).hasSum
  have h2 := h1.map (MulOpposite.opAddEquiv (α := C01)).symm continuous_unop
  rw [cstarInner_def]
  exact h2.congr_fun fun n ↦ CStarModule.unop_inner_mulOpposite (x n) (y n)

private lemma op_smul_single_one_C01 (n : ℕ) (a : C01) :
    op a • CStarModule.L2.single (A := C01ᵐᵒᵖ) n (1 : C01) =
      CStarModule.L2.single (A := C01ᵐᵒᵖ) n a := by
  ext j t
  rw [CStarModule.L2.smul_op_apply, op_smul_eq_mul]
  by_cases hj : j = n
  · subst hj; simp [CStarModule.L2.single_apply_self]
  · simp [CStarModule.L2.single_apply_of_ne hj]

private lemma cstarInner_single_one_left (n : ℕ) (m : L2C01) :
    cstarInner C01 (CStarModule.L2.single (A := C01ᵐᵒᵖ) n (1 : C01)) m = m n := by
  rw [cstarInner_def, CStarModule.L2.inner_single_left,
    CStarModule.unop_inner_mulOpposite, star_one, one_mul]

/-- The sequence of continuous coefficient functions `f_n = f(e_n)` associated to a dual
functional `f ∈ (ℓ²(C([0, 1], ℂ)))'`. -/
def dualCoeff (f : DualModule C01 L2C01) (n : ℕ) : C01 :=
  f (CStarModule.L2.single (A := C01ᵐᵒᵖ) n (1 : C01))

@[simp]
lemma dualCoeff_apply (f : DualModule C01 L2C01) (n : ℕ) :
    dualCoeff f n = f (CStarModule.L2.single (A := C01ᵐᵒᵖ) n (1 : C01)) := by rfl

private lemma dual_single_eq (f : DualModule C01 L2C01) (n : ℕ) (a : C01) :
    f (CStarModule.L2.single (A := C01ᵐᵒᵖ) n a) = star a * dualCoeff f n := by
  rw [← op_smul_single_one_C01, f.map_op_smul, dualCoeff_apply]

private lemma hasSum_dual_apply (f : DualModule C01 L2C01) (x : L2C01) :
    HasSum (fun n : ℕ ↦ star (x n) * dualCoeff f n) (f x) := by
  have h := (CStarModule.L2.hasSum_single x).map
    f.toContinuousLinearMap.toAddMonoidHom f.continuous
  exact h.congr_fun fun n ↦ (dual_single_eq f n (x n)).symm

private lemma liftElem_apply_eq (f : DualModule C01 L2C01) {J : RightIdeal C01}
    (hfJ : ∀ u ∈ J, ∃ m : L2C01, op u • f = DualModule.embed m) {u : C01} (hu : u ∈ J) (n : ℕ) :
    (liftElem f hfJ hu) n = dualCoeff f n * u := by
  have h1 := congrArg (fun g : DualModule C01 L2C01 ↦
    g (CStarModule.L2.single (A := C01ᵐᵒᵖ) n (1 : C01))) (embed_liftElem f hfJ hu)
  rw [DualModule.embed_apply, cstarInner_single_one_left, DualModule.op_smul_apply,
    ← dualCoeff_apply] at h1
  exact h1

/-- General builder producing a bounded functional `f ∈ (ℓ²(C([0, 1], ℂ)))'` from a sequence
`a : ℕ → C01` whose pointwise partial sums of squared norms are uniformly bounded by `C ≥ 0`. -/
private lemma norm_finset_sum_seq_sq_le (a : ℕ → C01) (C : ℝ)
    (hbd : ∀ (t : I01) (s : Finset ℕ), ∑ n ∈ s, ‖a n t‖ ^ 2 ≤ C)
    (x : L2C01) (s : Finset ℕ) (t : I01) :
    ‖(∑ n ∈ s, star (x n) * a n) t‖ ^ 2 ≤ C * ((∑ n ∈ s, star (x n) * x n) t).re := by
  have hsum_eval : ∀ g : ℕ → C01, (∑ n ∈ s, g n) t = ∑ n ∈ s, g n t :=
    fun g ↦ map_sum (evalAdd t) g s
  have hre : ((∑ n ∈ s, star (x n) * x n) t).re = ∑ n ∈ s, ‖x n t‖ ^ 2 := by
    rw [hsum_eval, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    change (star (x n t) * x n t).re = ‖x n t‖ ^ 2
    rw [star_mul_self_c, Complex.ofReal_re]
  rw [hre, hsum_eval]
  have hnorm_le : ‖∑ n ∈ s, (star (x n) * a n) t‖ ≤ ∑ n ∈ s, ‖x n t‖ * ‖a n t‖ := by
    calc ‖∑ n ∈ s, (star (x n) * a n) t‖
        ≤ ∑ n ∈ s, ‖(star (x n) * a n) t‖ := norm_sum_le _ _
      _ = ∑ n ∈ s, ‖x n t‖ * ‖a n t‖ := Finset.sum_congr rfl fun n _ ↦ by
          change ‖star (x n t) * a n t‖ = _
          rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun n ↦ ‖x n t‖) (fun n ↦ ‖a n t‖)
  calc ‖∑ n ∈ s, (star (x n) * a n) t‖ ^ 2
      ≤ (∑ n ∈ s, ‖x n t‖ * ‖a n t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ (∑ n ∈ s, ‖x n t‖ ^ 2) * (∑ n ∈ s, ‖a n t‖ ^ 2) := hcs
    _ ≤ (∑ n ∈ s, ‖x n t‖ ^ 2) * C :=
        mul_le_mul_of_nonneg_left (hbd t s) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = C * ∑ n ∈ s, ‖x n t‖ ^ 2 := mul_comm _ _

private lemma summable_seq_pair (a : ℕ → C01) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ (t : I01) (s : Finset ℕ), ∑ n ∈ s, ‖a n t‖ ^ 2 ≤ C) (x : L2C01) :
    Summable (fun n : ℕ ↦ star (x n) * a n) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hsum_inner := (hasSum_cstarInner_L2 x x).summable
  rw [summable_iff_vanishing_norm] at hsum_inner
  obtain ⟨s₀, hs₀⟩ := hsum_inner (ε ^ 2 / (C + 1)) (div_pos (sq_pos_of_pos hε) (by linarith))
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hle : ‖∑ n ∈ s, star (x n) * a n‖ ≤
      Real.sqrt (C * ‖∑ n ∈ s, star (x n) * x n‖) := by
    rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
    intro t
    refine Real.le_sqrt_of_sq_le (le_trans (norm_finset_sum_seq_sq_le a C hbd x s t) ?_)
    refine mul_le_mul_of_nonneg_left ?_ hC
    exact le_trans (Complex.re_le_norm _) (ContinuousMap.norm_coe_le_norm _ t)
  have hsq : ‖∑ n ∈ s, star (x n) * a n‖ ^ 2 ≤ C * ‖∑ n ∈ s, star (x n) * x n‖ := by
    calc ‖∑ n ∈ s, star (x n) * a n‖ ^ 2
        ≤ (Real.sqrt (C * ‖∑ n ∈ s, star (x n) * x n‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = C * ‖∑ n ∈ s, star (x n) * x n‖ :=
          Real.sq_sqrt (mul_nonneg hC (norm_nonneg _))
  have h2 := hs₀ s hs
  have hC1 : 0 < C + 1 := by linarith
  have h3 : (C + 1) * ‖∑ n ∈ s, star (x n) * x n‖ < ε ^ 2 := by
    have := (lt_div_iff₀ hC1).mp h2
    linarith
  have h4 : C * ‖∑ n ∈ s, star (x n) * x n‖ < ε ^ 2 := by
    nlinarith [norm_nonneg (∑ n ∈ s, star (x n) * x n)]
  nlinarith [norm_nonneg (∑ n ∈ s, star (x n) * a n)]

private lemma dualOfSeq_raw_norm_le (a : ℕ → C01) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ (t : I01) (s : Finset ℕ), ∑ n ∈ s, ‖a n t‖ ^ 2 ≤ C) (x : L2C01) :
    ‖∑' n : ℕ, star (x n) * a n‖ ≤ Real.sqrt C * ‖x‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x))]
  intro t
  have h1 : Tendsto (fun N : ℕ ↦ ‖(∑ n ∈ Finset.range N, star (x n) * a n) t‖ ^ 2)
      atTop (𝓝 (‖(∑' n : ℕ, star (x n) * a n) t‖ ^ 2)) :=
    ((continuous_norm.pow 2).continuousAt.tendsto).comp
      (((continuous_eval_const t).continuousAt.tendsto).comp
        (summable_seq_pair a C hC hbd x).hasSum.tendsto_sum_nat)
  have h2 : Tendsto (fun N : ℕ ↦ C * ((∑ n ∈ Finset.range N, star (x n) * x n) t).re)
      atTop (𝓝 (C * ((cstarInner C01 x x) t).re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      (((continuous_eval_const t).continuousAt.tendsto).comp
        (hasSum_cstarInner_L2 x x).tendsto_sum_nat)).const_mul C
  have hpt : ‖(∑' n : ℕ, star (x n) * a n) t‖ ^ 2 ≤ C * ((cstarInner C01 x x) t).re :=
    le_of_tendsto_of_tendsto h1 h2
      (Eventually.of_forall fun N ↦ norm_finset_sum_seq_sq_le a C hbd x (Finset.range N) t)
  have hre_le : ((cstarInner C01 x x) t).re ≤ ‖x‖ ^ 2 := by
    calc ((cstarInner C01 x x) t).re
        ≤ ‖(cstarInner C01 x x) t‖ := Complex.re_le_norm _
      _ ≤ ‖cstarInner C01 x x‖ := ContinuousMap.norm_coe_le_norm _ t
      _ = ‖x‖ ^ 2 := (norm_sq_eq_norm_cstarInner (A := C01) x).symm
  have hsq : ‖(∑' n : ℕ, star (x n) * a n) t‖ ^ 2 ≤ (Real.sqrt C * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
    exact le_trans hpt (mul_le_mul_of_nonneg_left hre_le hC)
  nlinarith [norm_nonneg ((∑' n : ℕ, star (x n) * a n) t),
    mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg x)]

private def dualOfSeq (a : ℕ → C01) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ (t : I01) (s : Finset ℕ), ∑ n ∈ s, ‖a n t‖ ^ 2 ≤ C) : DualModule C01 L2C01 where
  toContinuousLinearMap :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∑' n : ℕ, star (x n) * a n
        map_add' := fun x y ↦ by
          have hx := summable_seq_pair a C hC hbd x
          have hy := summable_seq_pair a C hC hbd y
          have hfun : (fun n : ℕ ↦ star ((x + y) n) * a n) =
              fun n ↦ star (x n) * a n + star (y n) * a n := by
            ext n t
            simp [CStarModule.L2.add_apply, add_mul]
          rw [hfun, hx.tsum_add hy]
        map_smul' := fun c x ↦ by
          have hx := summable_seq_pair a C hC hbd x
          have hfun : (fun n : ℕ ↦ star ((c • x) n) * a n) =
              fun n ↦ (starRingEnd ℂ c) • (star (x n) * a n) := by
            ext n t
            simp [CStarModule.L2.smul_complex_apply, star_smul]
          rw [hfun]
          exact ((hx.hasSum.const_smul (starRingEnd ℂ c)).tsum_eq) }
      (Real.sqrt C)
      (dualOfSeq_raw_norm_le a C hC hbd)
  map_op_smul' := fun b x ↦ by
    have hx := summable_seq_pair a C hC hbd x
    change ∑' n : ℕ, star ((op b • x) n) * a n = star b * ∑' n : ℕ, star (x n) * a n
    have hfun : (fun n : ℕ ↦ star ((op b • x) n) * a n) =
        fun n ↦ star b * (star (x n) * a n) := by
      ext n t
      simp [CStarModule.L2.smul_op_apply, star_mul, mul_assoc]
    rw [hfun]
    exact (hx.hasSum.mul_left (star b)).tsum_eq

private lemma dualOfSeq_apply (a : ℕ → C01) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ (t : I01) (s : Finset ℕ), ∑ n ∈ s, ‖a n t‖ ^ 2 ≤ C) (x : L2C01) :
    dualOfSeq a C hC hbd x = ∑' n : ℕ, star (x n) * a n := rfl

private lemma dualOfSeq_single_one (a : ℕ → C01) (C : ℝ) (hC : 0 ≤ C)
    (hbd : ∀ (t : I01) (s : Finset ℕ), ∑ n ∈ s, ‖a n t‖ ^ 2 ≤ C) (n : ℕ) :
    dualOfSeq a C hC hbd (CStarModule.L2.single (A := C01ᵐᵒᵖ) n (1 : C01)) = a n := by
  rw [dualOfSeq_apply, tsum_eq_single n]
  · simp [CStarModule.L2.single_apply_self]
  · intro j hj
    simp [CStarModule.L2.single_apply_of_ne hj]

private lemma hasSum_norm_sq_on_open (f : DualModule C01 L2C01) (hf : f ∈ M0 C01 L2C01)
    {J : RightIdeal C01} (hJcl : IsClosed (J : Set C01)) (hJ : IsEssentialRightIdeal J)
    (hfJ : ∀ u ∈ J, ∃ m : L2C01, op u • f = DualModule.embed m)
    {t : I01} (ht : ∃ u ∈ J, u t ≠ 0) :
    HasSum (fun n : ℕ ↦ ‖dualCoeff f n t‖ ^ 2) ((M0Inner ⟨f, hf⟩ ⟨f, hf⟩) t).re := by
  set c : C01 := M0Inner ⟨f, hf⟩ ⟨f, hf⟩
  obtain ⟨u, huJ, hut⟩ := ht
  set m : L2C01 := liftElem f hfJ huJ
  have hinner : star u * c * u = cstarInner C01 m m := by
    calc star u * c * u
        = iotaMap J c ⟨u, huJ⟩ u := (iotaMap_apply J c ⟨u, huJ⟩ u).symm
      _ = BForm f f J hfJ ⟨u, huJ⟩ u :=
          (BForm_eq_iotaMap_M0Inner ⟨f, hf⟩ ⟨f, hf⟩ J hJcl hJ hfJ ⟨u, huJ⟩ u).symm
      _ = (op u • f) m := by rw [BForm_apply, DualModule.op_smul_apply]
      _ = DualModule.embed m m := by rw [embed_liftElem]
      _ = cstarInner C01 m m := DualModule.embed_apply m m
  have hsum_C01 : HasSum (fun n : ℕ ↦ star (dualCoeff f n * u) * (dualCoeff f n * u))
      (star u * c * u) := by
    rw [hinner]
    exact (hasSum_cstarInner_L2 m m).congr_fun fun n ↦ by rw [liftElem_apply_eq f hfJ huJ n]
  have hsum_C := hsum_C01.map (evalAdd t) (continuous_eval_const t)
  have hsum_R := hsum_C.map Complex.reAddGroupHom Complex.continuous_re
  have hut_sq_pos : 0 < ‖u t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hut)
  have hsum_scaled : HasSum (fun n : ℕ ↦ ‖u t‖ ^ 2 * ‖dualCoeff f n t‖ ^ 2)
      (‖u t‖ ^ 2 * (c t).re) := by
    have hlim : Complex.reAddGroupHom (evalAdd t (star u * c * u)) = ‖u t‖ ^ 2 * (c t).re := by
      change (star (u t) * c t * u t).re = ‖u t‖ ^ 2 * (c t).re
      have hrew : star (u t) * c t * u t = ((‖u t‖ ^ 2 : ℝ) : ℂ) * c t := by
        calc star (u t) * c t * u t = (star (u t) * u t) * c t := by ring
          _ = ((‖u t‖ ^ 2 : ℝ) : ℂ) * c t := by rw [star_mul_self_c]
      rw [hrew, Complex.re_ofReal_mul]
    rw [← hlim]
    refine hsum_R.congr_fun fun n ↦ ?_
    change ‖u t‖ ^ 2 * ‖dualCoeff f n t‖ ^ 2 =
      (star (dualCoeff f n t * u t) * (dualCoeff f n t * u t)).re
    rw [star_mul_self_c, Complex.ofReal_re, norm_mul, mul_pow, mul_comm]
  have hdiv := hsum_scaled.mul_left (‖u t‖ ^ 2)⁻¹
  have hlim2 : (‖u t‖ ^ 2)⁻¹ * (‖u t‖ ^ 2 * (c t).re) = (c t).re := by
    rw [← mul_assoc, inv_mul_cancel₀ hut_sq_pos.ne', one_mul]
  rw [← hlim2]
  refine hdiv.congr_fun fun n ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ hut_sq_pos.ne', one_mul]

/-- Auxiliary sign-choice step for Case 2 of `M0_eq_range_embed_L2C01`. -/
private lemma exists_oscillation_step (f : DualModule C01 L2C01) (hf : f ∈ M0 C01 L2C01)
    {J : RightIdeal C01} (hJcl : IsClosed (J : Set C01)) (hJ : IsEssentialRightIdeal J)
    (hfJ : ∀ u ∈ J, ∃ m : L2C01, op u • f = DualModule.embed m)
    {U : Set I01} (hU_def : U = {t : I01 | ∃ u ∈ J, u t ≠ 0}) (hU_dense : Dense U)
    {x₀ : I01} {N₀ : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (htail0 : ∑' n : ℕ, ‖dualCoeff f (n + N₀) x₀‖ ^ 2 < δ / 100)
    (hsumm0 : Summable (fun n : ℕ ↦ ‖dualCoeff f n x₀‖ ^ 2))
    (k m : ℕ) (hm : N₀ ≤ m) :
    ∃ p : I01 × ℕ,
      p.1 ∈ U ∧
      dist p.1 x₀ < 1 / ((k : ℝ) + 1) ∧
      |((M0Inner ⟨f, hf⟩ ⟨f, hf⟩) p.1).re - ((M0Inner ⟨f, hf⟩ ⟨f, hf⟩) x₀).re| < δ / 100 ∧
      |∑ n ∈ Finset.range N₀, ‖dualCoeff f n p.1‖ ^ 2 -
        ∑ n ∈ Finset.range N₀, ‖dualCoeff f n x₀‖ ^ 2| < δ / 100 ∧
      ∑ n ∈ Finset.Ico N₀ m, ‖dualCoeff f n p.1‖ ^ 2 < δ / 50 ∧
      m < p.2 ∧
      ∑' n : ℕ, ‖dualCoeff f (n + p.2) p.1‖ ^ 2 < δ / 50 := by
  set c : C01 := M0Inner ⟨f, hf⟩ ⟨f, hf⟩
  set P : ℕ → I01 → ℝ := fun N t ↦ ∑ n ∈ Finset.range N, ‖dualCoeff f n t‖ ^ 2
  set Q : I01 → ℝ := fun t ↦ ∑ n ∈ Finset.Ico N₀ m, ‖dualCoeff f n t‖ ^ 2
  have hQ0 : Q x₀ < δ / 50 := by
    have hsplit : P N₀ x₀ + Q x₀ = P m x₀ := by
      simp only [P, Q]
      rw [← Finset.sum_range_add_sum_Ico _ hm]
    have hle_tsum : P m x₀ ≤ ∑' n : ℕ, ‖dualCoeff f n x₀‖ ^ 2 :=
      hsumm0.sum_le_tsum (Finset.range m) (fun _ _ ↦ sq_nonneg _)
    have htsum_eq : P N₀ x₀ + ∑' n : ℕ, ‖dualCoeff f (n + N₀) x₀‖ ^ 2 =
        ∑' n : ℕ, ‖dualCoeff f n x₀‖ ^ 2 :=
      hsumm0.sum_add_tsum_nat_add N₀
    linarith
  have hcont_c : Continuous (fun t : I01 ↦ (c t).re) := Complex.continuous_re.comp c.continuous
  have hcont_P : Continuous (P N₀) := by fun_prop
  have hcont_Q : Continuous Q := by fun_prop
  let W₁ : Set I01 := {t : I01 | dist t x₀ < 1 / ((k : ℝ) + 1)}
  let W₂ : Set I01 := {t : I01 | |(c t).re - (c x₀).re| < δ / 100}
  let W₃ : Set I01 := {t : I01 | |P N₀ t - P N₀ x₀| < δ / 100}
  let W₄ : Set I01 := {t : I01 | Q t < δ / 50}
  let W : Set I01 := W₁ ∩ (W₂ ∩ (W₃ ∩ W₄))
  have hW_open : IsOpen W := by
    refine (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter ?_
    refine (isOpen_lt ((hcont_c.sub continuous_const).abs) continuous_const).inter ?_
    refine (isOpen_lt ((hcont_P.sub continuous_const).abs) continuous_const).inter ?_
    exact isOpen_lt hcont_Q continuous_const
  have hx₀W : x₀ ∈ W := by
    refine ⟨?_, ?_, ?_, hQ0⟩
    · change dist x₀ x₀ < 1 / ((k : ℝ) + 1)
      rw [dist_self]
      positivity
    · change |(c x₀).re - (c x₀).re| < δ / 100
      rw [sub_self, abs_zero]
      linarith
    · change |P N₀ x₀ - P N₀ x₀| < δ / 100
      rw [sub_self, abs_zero]
      linarith
  obtain ⟨x, hxW, hxU⟩ := hU_dense.inter_open_nonempty W hW_open ⟨x₀, hx₀W⟩
  have hxU' : ∃ u ∈ J, u x ≠ 0 := by rwa [hU_def] at hxU
  have hsum_x : HasSum (fun n : ℕ ↦ ‖dualCoeff f n x‖ ^ 2) (c x).re :=
    hasSum_norm_sq_on_open f hf hJcl hJ hfJ hxU'
  have htend : Tendsto (fun M : ℕ ↦ (c x).re - P M x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ ↦ (c x).re - P M x) atTop (𝓝 ((c x).re - (c x).re)) :=
      tendsto_const_nhds.sub hsum_x.tendsto_sum_nat
    simpa using h1
  have hev : ∀ᶠ M : ℕ in atTop, (c x).re - P M x < δ / 50 :=
    htend.eventually (gt_mem_nhds (by linarith))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev
  let m' : ℕ := max M₁ (m + 1)
  have hm_lt : m < m' := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)
  have htail_x : ∑' n : ℕ, ‖dualCoeff f (n + m') x‖ ^ 2 < δ / 50 := by
    have hsplit := hsum_x.summable.sum_add_tsum_nat_add m'
    rw [hsum_x.tsum_eq] at hsplit
    have hlt := hM₁ m' (le_max_left _ _)
    change (c x).re - ∑ n ∈ Finset.range m', ‖dualCoeff f n x‖ ^ 2 < δ / 50 at hlt
    linarith
  exact ⟨(x, m'), hxU, hxW.1, hxW.2.1, hxW.2.2.1, hxW.2.2.2, hm_lt, htail_x⟩

/-- **Structural Erratum 2 Theorem (Part 1)**: For `A = C([0, 1], ℂ)` and `M = ℓ²(A)`, the
pre-Hilbert $C^*$-submodule `M₀` collapses to the canonical image `j(M)` of `M` in `M'`. -/
theorem M0_eq_range_embed_L2C01 :
    M0 C01 L2C01 = Set.range (DualModule.embed (A := C01) (N := L2C01)) := by
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨J, hJcl, hJ, hfJ⟩ := mem_M1_iff.mp (mem_M0_iff.mp hf).1
    set c : C01 := M0Inner ⟨f, hf⟩ ⟨f, hf⟩
    have hc_nonneg : 0 ≤ c := M0Inner_self_nonneg ⟨f, hf⟩
    have hc_im : ∀ t : I01, (c t).im = 0 := fun t ↦
      (Complex.le_def.mp ((ContinuousMap.le_def.mp hc_nonneg) t)).2.symm
    set U : Set I01 := {t : I01 | ∃ u ∈ J, u t ≠ 0}
    have hU_dense : Dense U := by
      rw [dense_iff_closure_eq]
      have hUc : Uᶜ = {t : I01 | ∀ u ∈ J, u t = 0} := by
        ext t
        simp [U]
      have hint : interior Uᶜ = ∅ := by
        rw [hUc]
        exact interior_zeroSet_eq_empty_of_isEssential hJ
      rw [← compl_compl (closure U), ← interior_compl, hint, Set.compl_empty]
    set P : ℕ → I01 → ℝ := fun N t ↦ ∑ n ∈ Finset.range N, ‖dualCoeff f n t‖ ^ 2
    have hhasSum_U : ∀ t ∈ U, HasSum (fun n : ℕ ↦ ‖dualCoeff f n t‖ ^ 2) (c t).re :=
      fun t ht ↦ hasSum_norm_sq_on_open f hf hJcl hJ hfJ ht
    have hP_le : ∀ (N : ℕ) (t : I01), P N t ≤ (c t).re := by
      intro N
      have hclosed : IsClosed {t : I01 | P N t ≤ (c t).re} :=
        isClosed_le (by fun_prop) (Complex.continuous_re.comp c.continuous)
      have hsub : U ⊆ {t : I01 | P N t ≤ (c t).re} := fun t ht ↦ by
        have hs := hhasSum_U t ht
        have h1 := hs.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
        rwa [hs.tsum_eq] at h1
      intro t
      exact (hclosed.closure_subset_iff.mpr hsub) (hU_dense t)
    have hsumm_all : ∀ t : I01, Summable (fun n : ℕ ↦ ‖dualCoeff f n t‖ ^ 2) := fun t ↦
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (fun N ↦ hP_le N t)
    have htsum_le : ∀ t : I01, ∑' n : ℕ, ‖dualCoeff f n t‖ ^ 2 ≤ (c t).re := fun t ↦
      (hsumm_all t).tsum_le_of_sum_range_le (fun N ↦ hP_le N t)
    by_cases hcase : ∀ t : I01, ∑' n : ℕ, ‖dualCoeff f n t‖ ^ 2 = (c t).re
    · -- Case 1: Pointwise convergence to the continuous function `(c t).re` implies uniform
      -- convergence by Dini's theorem, yielding `m ∈ L2C01` with `DualModule.embed m = f`.
      have hhasSum_C01 : HasSum (fun n : ℕ ↦ star (dualCoeff f n) * dualCoeff f n) c := by
        change Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, star (dualCoeff f n) * dualCoeff f n)
          atTop (𝓝 c)
        rw [Metric.tendsto_atTop]
        intro ε hε
        let V : ℕ → Set I01 := fun N ↦ {t : I01 | (c t).re - P N t < ε / 2}
        have hV_open : ∀ N : ℕ, IsOpen (V N) := fun N ↦
          isOpen_lt (by fun_prop) continuous_const
        have hV_mono : Monotone V := fun M N hMN t ht ↦ by
          change (c t).re - P N t < ε / 2
          have hP_le_MN : P M t ≤ P N t :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
              (fun _ _ _ ↦ sq_nonneg _)
          linarith [show (c t).re - P M t < ε / 2 from ht]
        have hcover : (Set.univ : Set I01) ⊆ ⋃ N : ℕ, V N := fun t _ ↦ by
          have htend : Tendsto (fun N : ℕ ↦ (c t).re - P N t) atTop (𝓝 0) := by
            have h1 : Tendsto (fun N : ℕ ↦ (c t).re - P N t) atTop
                (𝓝 ((c t).re - ∑' n : ℕ, ‖dualCoeff f n t‖ ^ 2)) :=
              tendsto_const_nhds.sub (hsumm_all t).hasSum.tendsto_sum_nat
            rwa [hcase t, sub_self] at h1
          obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
            (htend.eventually (gt_mem_nhds (half_pos hε)))
          exact Set.mem_iUnion.mpr ⟨N, hN N le_rfl⟩
        obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hV_open hcover
        let N₀ : ℕ := F.sup id
        have hN₀ : ∀ t : I01, (c t).re - P N₀ t < ε / 2 := fun t ↦ by
          obtain ⟨N, hNF, htN⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ t))
          exact hV_mono (Finset.le_sup (f := id) hNF) htN
        refine ⟨Finset.range N₀, fun s hs ↦ ?_⟩
        rw [dist_eq_norm]
        have hnorm_le : ‖(∑ n ∈ s, star (dualCoeff f n) * dualCoeff f n) - c‖ ≤ ε / 2 := by
          rw [ContinuousMap.norm_le _ (half_pos hε).le]
          intro t
          have hsum_t : (∑ n ∈ s, star (dualCoeff f n) * dualCoeff f n) t =
              ((∑ n ∈ s, ‖dualCoeff f n t‖ ^ 2 : ℝ) : ℂ) := by
            change evalAdd t (∑ n ∈ s, star (dualCoeff f n) * dualCoeff f n) =
              ((∑ n ∈ s, ‖dualCoeff f n t‖ ^ 2 : ℝ) : ℂ)
            rw [map_sum, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            exact star_mul_self_c (dualCoeff f n t)
          have hct_eq : c t = ((c t).re : ℂ) := Complex.ext rfl (by simp [hc_im t])
          have hlo : P N₀ t ≤ ∑ n ∈ s, ‖dualCoeff f n t‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ sq_nonneg _)
          have hhi : ∑ n ∈ s, ‖dualCoeff f n t‖ ^ 2 ≤ (c t).re := by
            rw [← hcase t]
            exact (hsumm_all t).sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
          change ‖(∑ n ∈ s, star (dualCoeff f n) * dualCoeff f n) t - c t‖ ≤ ε / 2
          rw [hsum_t, hct_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith)]
          linarith [hN₀ t]
        linarith
      have hsumm_inner : Summable (fun n : ℕ ↦ inner C01ᵐᵒᵖ (dualCoeff f n) (dualCoeff f n)) := by
        have h1 := hhasSum_C01.map (MulOpposite.opAddEquiv (α := C01)) continuous_op
        refine (h1.congr_fun fun n ↦ ?_).summable
        change inner C01ᵐᵒᵖ (dualCoeff f n) (dualCoeff f n) =
          op (star (dualCoeff f n) * dualCoeff f n)
        rw [← CStarModule.unop_inner_mulOpposite, op_unop]
      let m : L2C01 := ⟨dualCoeff f, hsumm_inner⟩
      refine ⟨m, ?_⟩
      apply DualModule.ext
      intro x
      rw [DualModule.embed_apply]
      exact (hasSum_cstarInner_L2 x m).unique (hasSum_dual_apply f x)
    · -- Case 2: A strict gap at some `x₀ ∈ [0, 1]` produces a sign-flipped functional
      -- `h ∈ M₁` whose `B^{f, h}` representation cannot be continuous at `x₀`.
      exfalso
      push Not at hcase
      obtain ⟨x₀, hx₀_ne⟩ := hcase
      have hx₀_lt : ∑' n : ℕ, ‖dualCoeff f n x₀‖ ^ 2 < (c x₀).re :=
        lt_of_le_of_ne (htsum_le x₀) hx₀_ne
      set S₀ : ℝ := ∑' n : ℕ, ‖dualCoeff f n x₀‖ ^ 2
      set δ : ℝ := (c x₀).re - S₀
      have hδ : 0 < δ := sub_pos.mpr hx₀_lt
      have htend0 : Tendsto (fun N : ℕ ↦ S₀ - P N x₀) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ S₀ - P N x₀) atTop (𝓝 (S₀ - S₀)) :=
          tendsto_const_nhds.sub (hsumm_all x₀).hasSum.tendsto_sum_nat
        simpa using h1
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        (htend0.eventually (gt_mem_nhds (show 0 < δ / 100 by linarith)))
      have htail0 : ∑' n : ℕ, ‖dualCoeff f (n + N₀) x₀‖ ^ 2 < δ / 100 := by
        have hsplit := (hsumm_all x₀).sum_add_tsum_nat_add N₀
        have hlt := hN₀ N₀ le_rfl
        change S₀ - P N₀ x₀ < δ / 100 at hlt
        linarith
      have hP0_lo : S₀ - δ / 100 < P N₀ x₀ := by
        have hlt := hN₀ N₀ le_rfl
        linarith
      have hP0_hi : P N₀ x₀ ≤ S₀ :=
        (hsumm_all x₀).sum_le_tsum (Finset.range N₀) (fun _ _ ↦ sq_nonneg _)
      let step : ℕ → ℕ → I01 × ℕ := fun k m ↦
        if hm : N₀ ≤ m then
          Classical.choose (exists_oscillation_step f hf hJcl hJ hfJ rfl hU_dense hδ htail0
            (hsumm_all x₀) k m hm)
        else (x₀, m + 1)
      let M : ℕ → ℕ := Nat.rec N₀ (fun k m ↦ (step k m).2)
      let x : ℕ → I01 := fun k ↦ (step k (M k)).1
      have hM_ge : ∀ k : ℕ, N₀ ≤ M k := by
        intro k
        induction k with
        | zero => exact le_rfl
        | succ k ih =>
          have hspec := Classical.choose_spec (exists_oscillation_step f hf hJcl hJ hfJ rfl
            hU_dense hδ htail0 (hsumm_all x₀) k (M k) ih)
          have hMk1 : M (k + 1) = (step k (M k)).2 := rfl
          rw [hMk1]
          dsimp only [step]
          rw [dite_eq_left_of_eq_true (eq_true ih)]
          exact le_trans ih (le_of_lt hspec.2.2.2.2.2.1)
      have hstep_spec : ∀ k : ℕ,
          x k ∈ U ∧
          dist (x k) x₀ < 1 / ((k : ℝ) + 1) ∧
          |(c (x k)).re - (c x₀).re| < δ / 100 ∧
          |P N₀ (x k) - P N₀ x₀| < δ / 100 ∧
          ∑ n ∈ Finset.Ico N₀ (M k), ‖dualCoeff f n (x k)‖ ^ 2 < δ / 50 ∧
          M k < M (k + 1) ∧
          ∑' n : ℕ, ‖dualCoeff f (n + M (k + 1)) (x k)‖ ^ 2 < δ / 50 := by
        intro k
        have hspec := Classical.choose_spec (exists_oscillation_step f hf hJcl hJ hfJ rfl
          hU_dense hδ htail0 (hsumm_all x₀) k (M k) (hM_ge k))
        have hx_eq : x k = (Classical.choose (exists_oscillation_step f hf hJcl hJ hfJ rfl
            hU_dense hδ htail0 (hsumm_all x₀) k (M k) (hM_ge k))).1 := by
          dsimp only [x, step]
          rw [dite_eq_left_of_eq_true (eq_true (hM_ge k))]
        have hM_eq : M (k + 1) = (Classical.choose (exists_oscillation_step f hf hJcl hJ hfJ rfl
            hU_dense hδ htail0 (hsumm_all x₀) k (M k) (hM_ge k))).2 := by
          change (step k (M k)).2 = _
          dsimp only [step]
          rw [dite_eq_left_of_eq_true (eq_true (hM_ge k))]
        rw [hx_eq, hM_eq]
        exact hspec
      have hM_strict : StrictMono M :=
        strictMono_nat_of_lt_succ fun k ↦ (hstep_spec k).2.2.2.2.2.1
      have hM_ex : ∀ n : ℕ, ∃ j : ℕ, n < M (j + 1) := fun n ↦
        ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hM_strict.id_le (n + 1))⟩
      classical
      let σ : ℕ → ℝ := fun n ↦
        if n < N₀ then 1 else (-1 : ℝ) ^ (Nat.find (hM_ex n))
      have hσ_abs : ∀ n : ℕ, |σ n| = 1 := fun n ↦ by
        simp only [σ]
        split_ifs
        · simp
        · rw [abs_pow, abs_neg, abs_one, one_pow]
      have hσ_sq : ∀ n : ℕ, σ n ^ 2 = 1 := fun n ↦ by
        rw [← sq_abs, hσ_abs n, one_pow]
      have hσ_lt : ∀ n : ℕ, n < N₀ → σ n = 1 := fun n hn ↦ by
        dsimp only [σ]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hn)]
      have hσ_block : ∀ (k n : ℕ), M k ≤ n → n < M (k + 1) → σ n = (-1 : ℝ) ^ k := by
        intro k n hlo hhi
        have hgeN : ¬ n < N₀ := not_lt.mpr (le_trans (hM_ge k) hlo)
        dsimp only [σ]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hgeN)]
        have hfind : Nat.find (hM_ex n) = k := by
          apply le_antisymm
          · exact Nat.find_min' (hM_ex n) hhi
          · by_contra hlt
            push Not at hlt
            have h1 : M (Nat.find (hM_ex n) + 1) ≤ M k :=
              hM_strict.monotone (Nat.succ_le_of_lt hlt)
            exact not_lt.mpr (le_trans h1 hlo) (Nat.find_spec (hM_ex n))
        rw [hfind]
      let hSeq : ℕ → C01 := fun n ↦ ((σ n : ℝ) : ℂ) • dualCoeff f n
      have hhSeq_norm : ∀ (n : ℕ) (t : I01), ‖hSeq n t‖ = ‖dualCoeff f n t‖ := fun n t ↦ by
        change ‖((σ n : ℝ) : ℂ) * dualCoeff f n t‖ = ‖dualCoeff f n t‖
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hσ_abs n, one_mul]
      have hhSeq_bd : ∀ (t : I01) (s : Finset ℕ), ∑ n ∈ s, ‖hSeq n t‖ ^ 2 ≤ ‖c‖ := fun t s ↦ by
        calc ∑ n ∈ s, ‖hSeq n t‖ ^ 2
            = ∑ n ∈ s, ‖dualCoeff f n t‖ ^ 2 := Finset.sum_congr rfl fun n _ ↦ by
                rw [hhSeq_norm]
          _ ≤ ∑' n : ℕ, ‖dualCoeff f n t‖ ^ 2 :=
              (hsumm_all t).sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
          _ ≤ (c t).re := htsum_le t
          _ ≤ ‖c t‖ := Complex.re_le_norm _
          _ ≤ ‖c‖ := ContinuousMap.norm_coe_le_norm c t
      let h : DualModule C01 L2C01 := dualOfSeq hSeq ‖c‖ (norm_nonneg c) hhSeq_bd
      have hhJ : ∀ u ∈ J, ∃ m : L2C01, op u • h = DualModule.embed m := by
        intro u huJ
        set mf : L2C01 := liftElem f hfJ huJ
        have hinner_eq : ∀ n : ℕ,
            inner C01ᵐᵒᵖ (hSeq n * u) (hSeq n * u) = inner C01ᵐᵒᵖ (mf n) (mf n) := fun n ↦ by
          apply MulOpposite.unop_injective
          rw [CStarModule.unop_inner_mulOpposite, CStarModule.unop_inner_mulOpposite,
            liftElem_apply_eq f hfJ huJ n]
          ext t
          change star (((σ n : ℝ) : ℂ) * dualCoeff f n t * u t) *
              (((σ n : ℝ) : ℂ) * dualCoeff f n t * u t) =
            star (dualCoeff f n t * u t) * (dualCoeff f n t * u t)
          have hσc : star (((σ n : ℝ) : ℂ)) * ((σ n : ℝ) : ℂ) = 1 := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq, hσ_sq n,
              Complex.ofReal_one]
          calc star (((σ n : ℝ) : ℂ) * dualCoeff f n t * u t) *
                (((σ n : ℝ) : ℂ) * dualCoeff f n t * u t)
              = (star (((σ n : ℝ) : ℂ)) * ((σ n : ℝ) : ℂ)) *
                  (star (dualCoeff f n t * u t) * (dualCoeff f n t * u t)) := by
                simp only [star_mul]; ring
            _ = star (dualCoeff f n t * u t) * (dualCoeff f n t * u t) := by rw [hσc, one_mul]
        have hsumm_h : Summable (fun n : ℕ ↦ inner C01ᵐᵒᵖ (hSeq n * u) (hSeq n * u)) := by
          simp_rw [hinner_eq]
          exact mf.summable_inner
        let mh : L2C01 := ⟨fun n ↦ hSeq n * u, hsumm_h⟩
        refine ⟨mh, ?_⟩
        apply DualModule.ext
        intro z
        rw [DualModule.op_smul_apply, DualModule.embed_apply, dualOfSeq_apply]
        have h1 : HasSum (fun n : ℕ ↦ star (z n) * (hSeq n * u))
            ((∑' n : ℕ, star (z n) * hSeq n) * u) :=
          ((summable_seq_pair hSeq ‖c‖ (norm_nonneg c) hhSeq_bd z).hasSum.mul_right u).congr_fun
            fun n ↦ (mul_assoc _ _ _).symm
        exact h1.unique (hasSum_cstarInner_L2 z mh)
      have hh_mem : h ∈ M1 C01 L2C01 := mem_M1_iff.mpr ⟨J, hJcl, hJ, hhJ⟩
      obtain ⟨b, hb⟩ := (mem_M0_iff.mp hf).2 h hh_mem J hJcl hJ hhJ
      have hb_eval : ∀ k : ℕ,
          HasSum (fun n : ℕ ↦ σ n * ‖dualCoeff f n (x k)‖ ^ 2) ((b (x k)).re) := by
        intro k
        obtain ⟨u, huJ, hut⟩ := (hstep_spec k).1
        set mh : L2C01 := liftElem h hhJ huJ
        have hmh_apply : ∀ n : ℕ, mh n = hSeq n * u := fun n ↦ by
          have h1 := liftElem_apply_eq h hhJ huJ n
          rw [h1, dualCoeff_apply, dualOfSeq_single_one]
        have hB : f mh * u = star u * b * u := by
          simpa [BForm_apply, iotaMap_apply] using hb ⟨u, huJ⟩ u
        have hsum_C01 : HasSum (fun n : ℕ ↦ star (hSeq n * u) * dualCoeff f n * u)
            (star u * b * u) := by
          rw [← hB]
          exact ((hasSum_dual_apply f mh).mul_right u).congr_fun fun n ↦ by rw [hmh_apply n]
        have hsum_R := (hsum_C01.map (evalAdd (x k)) (continuous_eval_const (x k))).map
          Complex.reAddGroupHom Complex.continuous_re
        have hut_sq_pos : 0 < ‖u (x k)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hut)
        have hsum_scaled : HasSum (fun n : ℕ ↦ ‖u (x k)‖ ^ 2 * (σ n * ‖dualCoeff f n (x k)‖ ^ 2))
            (‖u (x k)‖ ^ 2 * (b (x k)).re) := by
          have hlim : Complex.reAddGroupHom (evalAdd (x k) (star u * b * u)) =
              ‖u (x k)‖ ^ 2 * (b (x k)).re := by
            change (star (u (x k)) * b (x k) * u (x k)).re = ‖u (x k)‖ ^ 2 * (b (x k)).re
            have hrew : star (u (x k)) * b (x k) * u (x k) =
                ((‖u (x k)‖ ^ 2 : ℝ) : ℂ) * b (x k) := by
              calc star (u (x k)) * b (x k) * u (x k)
                  = (star (u (x k)) * u (x k)) * b (x k) := by ring
                _ = ((‖u (x k)‖ ^ 2 : ℝ) : ℂ) * b (x k) := by rw [star_mul_self_c]
            rw [hrew, Complex.re_ofReal_mul]
          rw [← hlim]
          refine hsum_R.congr_fun fun n ↦ ?_
          change ‖u (x k)‖ ^ 2 * (σ n * ‖dualCoeff f n (x k)‖ ^ 2) =
            (star (((σ n : ℝ) : ℂ) * dualCoeff f n (x k) * u (x k)) *
              dualCoeff f n (x k) * u (x k)).re
          have hconj : star (((σ n : ℝ) : ℂ)) = ((σ n : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          have hrew : star (((σ n : ℝ) : ℂ) * dualCoeff f n (x k) * u (x k)) *
              dualCoeff f n (x k) * u (x k) =
              ((‖u (x k)‖ ^ 2 * (σ n * ‖dualCoeff f n (x k)‖ ^ 2) : ℝ) : ℂ) := by
            calc star (((σ n : ℝ) : ℂ) * dualCoeff f n (x k) * u (x k)) *
                  dualCoeff f n (x k) * u (x k)
                = (star (u (x k)) * u (x k)) *
                    (star (((σ n : ℝ) : ℂ)) *
                      (star (dualCoeff f n (x k)) * dualCoeff f n (x k))) := by
                  simp only [star_mul]; ring
              _ = ((‖u (x k)‖ ^ 2 : ℝ) : ℂ) *
                    (((σ n : ℝ) : ℂ) * ((‖dualCoeff f n (x k)‖ ^ 2 : ℝ) : ℂ)) := by
                  rw [star_mul_self_c, star_mul_self_c, hconj]
              _ = ((‖u (x k)‖ ^ 2 * (σ n * ‖dualCoeff f n (x k)‖ ^ 2) : ℝ) : ℂ) := by
                  push_cast; ring
          rw [hrew, Complex.ofReal_re]
        have hdiv := hsum_scaled.mul_left (‖u (x k)‖ ^ 2)⁻¹
        have hlim2 : (‖u (x k)‖ ^ 2)⁻¹ * (‖u (x k)‖ ^ 2 * (b (x k)).re) = (b (x k)).re := by
          rw [← mul_assoc, inv_mul_cancel₀ hut_sq_pos.ne', one_mul]
        rw [← hlim2]
        refine hdiv.congr_fun fun n ↦ ?_
        rw [← mul_assoc, inv_mul_cancel₀ hut_sq_pos.ne', one_mul]
      have hdecomp : ∀ k : ℕ,
          let A := P N₀ (x k)
          let B := ∑ n ∈ Finset.Ico N₀ (M k), ‖dualCoeff f n (x k)‖ ^ 2
          let C := ∑ n ∈ Finset.Ico (M k) (M (k + 1)), ‖dualCoeff f n (x k)‖ ^ 2
          let D := ∑' n : ℕ, ‖dualCoeff f (n + M (k + 1)) (x k)‖ ^ 2
          (94 / 100 : ℝ) * δ < C ∧
          |(b (x k)).re - (A + (-1 : ℝ) ^ k * C)| ≤ B + D := by
        intro k
        have hspec := hstep_spec k
        have hs_pos := hhasSum_U (x k) hspec.1
        have hsplit_pos :
            P N₀ (x k) + ∑ n ∈ Finset.Ico N₀ (M k), ‖dualCoeff f n (x k)‖ ^ 2 +
              ∑ n ∈ Finset.Ico (M k) (M (k + 1)), ‖dualCoeff f n (x k)‖ ^ 2 +
              ∑' n : ℕ, ‖dualCoeff f (n + M (k + 1)) (x k)‖ ^ 2 = (c (x k)).re := by
          have h1 := hs_pos.summable.sum_add_tsum_nat_add (M (k + 1))
          rw [hs_pos.tsum_eq] at h1
          have h2 : ∑ n ∈ Finset.range (M (k + 1)), ‖dualCoeff f n (x k)‖ ^ 2 =
              P N₀ (x k) + ∑ n ∈ Finset.Ico N₀ (M k), ‖dualCoeff f n (x k)‖ ^ 2 +
                ∑ n ∈ Finset.Ico (M k) (M (k + 1)), ‖dualCoeff f n (x k)‖ ^ 2 := by
            rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt hspec.2.2.2.2.2.1),
              ← Finset.sum_range_add_sum_Ico _ (hM_ge k)]
          linarith
        have hC_gt : (94 / 100 : ℝ) * δ <
            ∑ n ∈ Finset.Ico (M k) (M (k + 1)), ‖dualCoeff f n (x k)‖ ^ 2 := by
          have hc_diff := abs_lt.mp hspec.2.2.1
          have hP_diff := abs_lt.mp hspec.2.2.2.1
          linarith [hspec.2.2.2.2.1, hspec.2.2.2.2.2.2]
        have hs_sig := hb_eval k
        have hsplit_sig :
            (b (x k)).re =
              P N₀ (x k) +
              (∑ n ∈ Finset.Ico N₀ (M k), σ n * ‖dualCoeff f n (x k)‖ ^ 2) +
              (-1 : ℝ) ^ k * (∑ n ∈ Finset.Ico (M k) (M (k + 1)), ‖dualCoeff f n (x k)‖ ^ 2) +
              ∑' n : ℕ, σ (n + M (k + 1)) * ‖dualCoeff f (n + M (k + 1)) (x k)‖ ^ 2 := by
          have h1 := hs_sig.summable.sum_add_tsum_nat_add (M (k + 1))
          rw [hs_sig.tsum_eq] at h1
          have h2 : ∑ n ∈ Finset.range (M (k + 1)), σ n * ‖dualCoeff f n (x k)‖ ^ 2 =
              (∑ n ∈ Finset.range N₀, σ n * ‖dualCoeff f n (x k)‖ ^ 2) +
              (∑ n ∈ Finset.Ico N₀ (M k), σ n * ‖dualCoeff f n (x k)‖ ^ 2) +
              (∑ n ∈ Finset.Ico (M k) (M (k + 1)), σ n * ‖dualCoeff f n (x k)‖ ^ 2) := by
            rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt hspec.2.2.2.2.2.1),
              ← Finset.sum_range_add_sum_Ico _ (hM_ge k)]
          have hpart1 : ∑ n ∈ Finset.range N₀, σ n * ‖dualCoeff f n (x k)‖ ^ 2 = P N₀ (x k) :=
            Finset.sum_congr rfl fun n hn ↦ by
              rw [hσ_lt n (Finset.mem_range.mp hn), one_mul]
          have hpart3 : ∑ n ∈ Finset.Ico (M k) (M (k + 1)), σ n * ‖dualCoeff f n (x k)‖ ^ 2 =
              (-1 : ℝ) ^ k * ∑ n ∈ Finset.Ico (M k) (M (k + 1)), ‖dualCoeff f n (x k)‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            rw [hσ_block k n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2]
          rw [← h1, h2, hpart1, hpart3]
        have hB_abs : |∑ n ∈ Finset.Ico N₀ (M k), σ n * ‖dualCoeff f n (x k)‖ ^ 2| ≤
            ∑ n ∈ Finset.Ico N₀ (M k), ‖dualCoeff f n (x k)‖ ^ 2 := by
          calc |∑ n ∈ Finset.Ico N₀ (M k), σ n * ‖dualCoeff f n (x k)‖ ^ 2|
              ≤ ∑ n ∈ Finset.Ico N₀ (M k), |σ n * ‖dualCoeff f n (x k)‖ ^ 2| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ n ∈ Finset.Ico N₀ (M k), ‖dualCoeff f n (x k)‖ ^ 2 :=
                Finset.sum_congr rfl fun n _ ↦ by
                  rw [abs_mul, hσ_abs n, one_mul, abs_of_nonneg (sq_nonneg _)]
        have hD_abs : |∑' n : ℕ, σ (n + M (k + 1)) * ‖dualCoeff f (n + M (k + 1)) (x k)‖ ^ 2| ≤
            ∑' n : ℕ, ‖dualCoeff f (n + M (k + 1)) (x k)‖ ^ 2 := by
          have hsumm_tail_sig :
              Summable (fun n : ℕ ↦ σ (n + M (k + 1)) * ‖dualCoeff f (n + M (k + 1)) (x k)‖ ^ 2) :=
            (hs_sig.summable.comp_injective (add_left_injective (M (k + 1))))
          have h1 := norm_tsum_le_tsum_norm (hsumm_tail_sig.norm)
          simpa only [Real.norm_eq_abs, abs_mul, hσ_abs, one_mul, abs_pow, abs_norm] using h1
        refine ⟨hC_gt, ?_⟩
        have hdiff_eq : (b (x k)).re -
            (P N₀ (x k) + (-1 : ℝ) ^ k *
              ∑ n ∈ Finset.Ico (M k) (M (k + 1)), ‖dualCoeff f n (x k)‖ ^ 2) =
            (∑ n ∈ Finset.Ico N₀ (M k), σ n * ‖dualCoeff f n (x k)‖ ^ 2) +
            ∑' n : ℕ, σ (n + M (k + 1)) * ‖dualCoeff f (n + M (k + 1)) (x k)‖ ^ 2 := by
          linarith [hsplit_sig]
        rw [hdiff_eq]
        exact le_trans (abs_add_le _ _) (add_le_add hB_abs hD_abs)
      have hx_tend : Tendsto x atTop (𝓝 x₀) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
        refine ⟨K, fun k hk ↦ ?_⟩
        have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
        exact lt_trans (lt_of_lt_of_le (hstep_spec k).2.1 hle) hK
      have hb_tend : Tendsto (fun k : ℕ ↦ (b (x k)).re) atTop (𝓝 (b x₀).re) :=
        ((Complex.continuous_re.comp b.continuous).continuousAt.tendsto).comp hx_tend
      have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
      have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
      have heven_tend : Tendsto (fun k : ℕ ↦ (b (x (2 * k))).re) atTop (𝓝 (b x₀).re) :=
        hb_tend.comp h2k
      have hodd_tend : Tendsto (fun k : ℕ ↦ (b (x (2 * k + 1))).re) atTop (𝓝 (b x₀).re) :=
        hb_tend.comp h2k1
      have heven_ge : P N₀ x₀ + (89 / 100 : ℝ) * δ ≤ (b x₀).re := by
        refine ge_of_tendsto heven_tend (Eventually.of_forall fun k ↦ ?_)
        have hdk := hdecomp (2 * k)
        have hsk := hstep_spec (2 * k)
        have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by simp [pow_mul]
        have hP_diff := abs_lt.mp hsk.2.2.2.1
        have hbd_diff := abs_le.mp hdk.2
        rw [hpow, one_mul] at hbd_diff
        linarith [hdk.1, hsk.2.2.2.2.1, hsk.2.2.2.2.2.2]
      have hodd_le : (b x₀).re ≤ P N₀ x₀ - (89 / 100 : ℝ) * δ := by
        refine le_of_tendsto hodd_tend (Eventually.of_forall fun k ↦ ?_)
        have hdk := hdecomp (2 * k + 1)
        have hsk := hstep_spec (2 * k + 1)
        have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by simp [pow_succ, pow_mul]
        have hP_diff := abs_lt.mp hsk.2.2.2.1
        have hbd_diff := abs_le.mp hdk.2
        rw [hpow] at hbd_diff
        linarith [hdk.1, hsk.2.2.2.2.1, hsk.2.2.2.2.2.2]
      linarith
  · rintro _ ⟨m, rfl⟩
    exact embed_mem_M0 m

/-- **Structural Erratum 2 Theorem (Part 2)**: Since `j(M)` is closed in `M'` (as `M = ℓ²(C01)`
is complete and `j` is isometric), `M̃ = closure M₀ = j(M)`. -/
theorem Mtilde_eq_range_embed_L2C01 :
    Mtilde C01 L2C01 = Set.range (DualModule.embed (A := C01) (N := L2C01)) := by
  rw [Mtilde_def, M0_eq_range_embed_L2C01]
  have hclosed : IsClosed (Set.range (DualModule.embed (A := C01) (N := L2C01))) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u f hu huf
    choose m hm using hu
    have hm_cauchy : CauchySeq m := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp huf.cauchySeq ε hε
      refine ⟨N, fun i hi j hj ↦ ?_⟩
      have hdist := (DualModule.isometry_embed (A := C01) (N := L2C01)).dist_eq (m i) (m j)
      rw [hm i, hm j] at hdist
      rw [← hdist]
      exact hN i hi j hj
    have hcomp := CStarModule.L2.instCompleteSpace (I := ℕ) (A := C01ᵐᵒᵖ) (E := C01)
    obtain ⟨m₀, hm₀⟩ := hcomp.complete hm_cauchy
    have hlim : Tendsto u atTop (𝓝 (DualModule.embed (A := C01) m₀)) := by
      have hcont := (DualModule.isometry_embed (A := C01) (N := L2C01)).continuous.tendsto m₀
      exact (hcont.comp hm₀).congr fun n ↦ hm n
    exact ⟨m₀, tendsto_nhds_unique hlim huf⟩
  exact hclosed.closure_eq

end L2C01Collapse

/-! ### Part 3: Concrete Piecewise-Linear Tent Functionals of Section 8, Example 2 -/

noncomputable section Example2Tents

/-- Piecewise-linear tent function on `ℝ` supported on `[1 / (n + 3), 1 / (n + 1)]` with peak `1`
at `1 / (n + 2)` (corresponding to `f_{n+2}` in Section 8, Example 2). -/
def tentReal (n : ℕ) (t : ℝ) : ℝ :=
  let m : ℝ := (n : ℝ) + 2
  max 0 (min ((t - 1 / (m + 1)) / (1 / m - 1 / (m + 1)))
    ((1 / (m - 1) - t) / (1 / (m - 1) - 1 / m)))

lemma continuous_tentReal (n : ℕ) : Continuous (tentReal n) := by
  unfold tentReal
  fun_prop

lemma tentReal_nonneg (n : ℕ) (t : ℝ) : 0 ≤ tentReal n t :=
  le_max_left _ _

lemma tentReal_le_one (n : ℕ) (t : ℝ) : tentReal n t ≤ 1 := by
  unfold tentReal
  dsimp only
  set m : ℝ := (n : ℝ) + 2
  have hm_pos : 0 < m := by positivity
  have hm1_pos : 0 < m - 1 := by simp only [m]; linarith
  have hmp1_pos : 0 < m + 1 := by positivity
  have hd1 : 0 < 1 / m - 1 / (m + 1) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hm_pos (by linarith))
  have hd2 : 0 < 1 / (m - 1) - 1 / m :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hm1_pos (by linarith))
  refine max_le zero_le_one ?_
  by_cases h : t ≤ 1 / m
  · refine le_trans (min_le_left _ _) ?_
    rw [div_le_one hd1]
    linarith
  · refine le_trans (min_le_right _ _) ?_
    rw [div_le_one hd2]
    linarith

lemma tentReal_peak (n : ℕ) : tentReal n (1 / ((n : ℝ) + 2)) = 1 := by
  unfold tentReal
  dsimp only
  set m : ℝ := (n : ℝ) + 2
  have hm_pos : 0 < m := by positivity
  have hm1_pos : 0 < m - 1 := by simp only [m]; linarith
  have hd1 : 1 / m - 1 / (m + 1) ≠ 0 :=
    (sub_pos.mpr (one_div_lt_one_div_of_lt hm_pos (by linarith))).ne'
  have hd2 : 1 / (m - 1) - 1 / m ≠ 0 :=
    (sub_pos.mpr (one_div_lt_one_div_of_lt hm1_pos (by linarith))).ne'
  rw [div_self hd1, div_self hd2, min_self, max_eq_right zero_le_one]

lemma tentReal_eq_zero_of_le (n : ℕ) {t : ℝ} (ht : t ≤ 1 / ((n : ℝ) + 3)) :
    tentReal n t = 0 := by
  unfold tentReal
  set m : ℝ := (n : ℝ) + 2
  have hm_pos : 0 < m := by positivity
  have hd1 : 0 < 1 / m - 1 / (m + 1) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hm_pos (by linarith))
  have hle : (t - 1 / (m + 1)) / (1 / m - 1 / (m + 1)) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ hd1.le
    have hmp1 : m + 1 = (n : ℝ) + 3 := by simp only [m]; ring
    rw [hmp1]
    linarith
  exact max_eq_left (le_trans (min_le_left _ _) hle)

lemma tentReal_eq_zero_of_ge (n : ℕ) {t : ℝ} (ht : 1 / ((n : ℝ) + 1) ≤ t) :
    tentReal n t = 0 := by
  unfold tentReal
  set m : ℝ := (n : ℝ) + 2
  have hm1_pos : 0 < m - 1 := by simp only [m]; linarith
  have hd2 : 0 < 1 / (m - 1) - 1 / m :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hm1_pos (by linarith))
  have hle : (1 / (m - 1) - t) / (1 / (m - 1) - 1 / m) ≤ 0 := by
    refine div_nonpos_of_nonpos_of_nonneg ?_ hd2.le
    have hmm1 : m - 1 = (n : ℝ) + 1 := by simp only [m]; ring
    rw [hmm1]
    linarith
  exact max_eq_left (le_trans (min_le_right _ _) hle)

lemma tentReal_ne_zero_bounds {n : ℕ} {t : ℝ} (h : tentReal n t ≠ 0) :
    1 / ((n : ℝ) + 3) < t ∧ t < 1 / ((n : ℝ) + 1) := by
  constructor
  · by_contra hle
    push Not at hle
    exact h (tentReal_eq_zero_of_le n hle)
  · by_contra hge
    push Not at hge
    exact h (tentReal_eq_zero_of_ge n hge)

/-- The `n`-th continuous tent function `tentFunc n ∈ C([0, 1], ℂ)`. -/
def tentFunc (n : ℕ) : C01 :=
  ⟨fun t ↦ (tentReal n (t : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((continuous_tentReal n).comp continuous_subtype_val)⟩

@[simp]
lemma tentFunc_apply (n : ℕ) (t : I01) : tentFunc n t = (tentReal n (t : ℝ) : ℂ) := by rfl

private lemma norm_tentFunc_apply (n : ℕ) (t : I01) :
    ‖tentFunc n t‖ = tentReal n (t : ℝ) := by
  rw [tentFunc_apply, Complex.norm_real, Real.norm_of_nonneg (tentReal_nonneg n (t : ℝ))]

private lemma sum_tentFunc_sq_le_two (t : I01) (s : Finset ℕ) :
    ∑ n ∈ s, ‖tentFunc n t‖ ^ 2 ≤ 2 := by
  classical
  set s' : Finset ℕ := s.filter (fun n ↦ tentReal n (t : ℝ) ≠ 0)
  have hsum_eq : ∑ n ∈ s, ‖tentFunc n t‖ ^ 2 = ∑ n ∈ s', ‖tentFunc n t‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h
      rw [norm_tentFunc_apply, h, zero_pow two_ne_zero]
  rw [hsum_eq]
  by_cases hemp : s'.Nonempty
  · let n₀ : ℕ := s'.min' hemp
    have hn₀_mem : n₀ ∈ s' := Finset.min'_mem s' hemp
    have hn₀_ne : tentReal n₀ (t : ℝ) ≠ 0 := (Finset.mem_filter.mp hn₀_mem).2
    have hn₀_bds := tentReal_ne_zero_bounds hn₀_ne
    have hsub : s' ⊆ ({n₀, n₀ + 1} : Finset ℕ) := by
      intro n hn
      have hn_ge : n₀ ≤ n := Finset.min'_le s' n hn
      have hn_bds := tentReal_ne_zero_bounds (Finset.mem_filter.mp hn).2
      have hn_lt : n < n₀ + 2 := by
        by_contra hge
        push Not at hge
        have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((n₀ : ℝ) + 3) :=
          one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast (show n₀ + 3 ≤ n + 1 by omega))
        linarith [hn₀_bds.1, hn_bds.2]
      have hor : n = n₀ ∨ n = n₀ + 1 := by omega
      rcases hor with rfl | rfl <;> simp
    have hcard : s'.card ≤ 2 := by
      calc s'.card ≤ ({n₀, n₀ + 1} : Finset ℕ).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    calc ∑ n ∈ s', ‖tentFunc n t‖ ^ 2
        ≤ ∑ _n ∈ s', (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
          rw [norm_tentFunc_apply]
          have h1 := tentReal_nonneg n (t : ℝ)
          have h2 := tentReal_le_one n (t : ℝ)
          nlinarith
      _ = (s'.card : ℝ) := by simp
      _ ≤ 2 := by exact_mod_cast hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty]
    norm_num

private lemma sum_tentFunc_even_sq_le_two (t : I01) (s : Finset ℕ) :
    ∑ n ∈ s, ‖tentFunc (2 * n) t‖ ^ 2 ≤ 2 := by
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun _ _ h ↦ by dsimp only at h; omega
  have h1 : ∑ n ∈ s, ‖tentFunc (2 * n) t‖ ^ 2 =
      ∑ m ∈ s.image (fun n ↦ 2 * n), ‖tentFunc m t‖ ^ 2 :=
    (Finset.sum_image (f := fun m ↦ ‖tentFunc m t‖ ^ 2) (fun _ _ _ _ h ↦ hinj h)).symm
  rw [h1]
  exact sum_tentFunc_sq_le_two t _

/-- The functional `f = (f_n)` of Section 8, Example 2. -/
def ex2F : DualModule C01 L2C01 :=
  dualOfSeq tentFunc 2 (by norm_num) sum_tentFunc_sq_le_two

/-- The functional `g = (f_{2n})` of Section 8, Example 2. -/
def ex2G : DualModule C01 L2C01 :=
  dualOfSeq (fun n ↦ tentFunc (2 * n)) 2 (by norm_num) sum_tentFunc_even_sq_le_two

@[simp]
lemma ex2F_apply (x : L2C01) : ex2F x = ∑' n : ℕ, star (x n) * tentFunc n := by rfl

@[simp]
lemma ex2G_apply (x : L2C01) : ex2G x = ∑' n : ℕ, star (x n) * tentFunc (2 * n) := by rfl

lemma ex2F_single_one (n : ℕ) :
    ex2F (CStarModule.L2.single (A := C01ᵐᵒᵖ) n (1 : C01)) = tentFunc n :=
  dualOfSeq_single_one tentFunc 2 (by norm_num) sum_tentFunc_sq_le_two n

lemma ex2G_single_one (n : ℕ) :
    ex2G (CStarModule.L2.single (A := C01ᵐᵒᵖ) n (1 : C01)) = tentFunc (2 * n) :=
  dualOfSeq_single_one (fun n ↦ tentFunc (2 * n)) 2 (by norm_num) sum_tentFunc_even_sq_le_two n

/-- The peak point `1 / (n + 2) ∈ [0, 1]` of `tentFunc n`. -/
def ex2PeakPt (n : ℕ) : I01 :=
  ⟨1 / ((n : ℝ) + 2), by
    constructor
    · positivity
    · exact div_le_one_of_le₀ (by linarith) (by positivity)⟩

@[simp]
lemma coe_ex2PeakPt (n : ℕ) : (ex2PeakPt n : ℝ) = 1 / ((n : ℝ) + 2) := by rfl

/-- The midpoint `(1 / (n + 3) + 1 / (n + 2)) / 2 ∈ [0, 1]` between adjacent peaks. -/
def ex2MidPt (n : ℕ) : I01 :=
  ⟨(1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 2)) / 2, by
    constructor
    · positivity
    · have h1 : (1 : ℝ) / ((n : ℝ) + 3) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith⟩

@[simp]
lemma coe_ex2MidPt (n : ℕ) :
    (ex2MidPt n : ℝ) = (1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 2)) / 2 := by rfl

private lemma norm_tentFunc_eq_one (n : ℕ) : ‖tentFunc n‖ = 1 := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ zero_le_one]
    intro t
    rw [norm_tentFunc_apply]
    exact tentReal_le_one n (t : ℝ)
  · calc (1 : ℝ) = tentReal n (ex2PeakPt n : ℝ) := (tentReal_peak n).symm
      _ = ‖tentFunc n (ex2PeakPt n)‖ := (norm_tentFunc_apply n (ex2PeakPt n)).symm
      _ ≤ ‖tentFunc n‖ := ContinuousMap.norm_coe_le_norm (tentFunc n) (ex2PeakPt n)

private lemma interior_singleton_zero_I01 :
    interior ({(⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : I01)} : Set I01) = ∅ := by
  set z₀ : I01 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy_eq : y = z₀ := Set.mem_singleton_iff.mp (interior_subset hy)
  subst hy_eq
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
  obtain ⟨r, hr, hball⟩ := hy
  let w : I01 := ⟨min (r / 2) 1, by
    constructor
    · exact le_min (half_pos hr).le zero_le_one
    · exact min_le_right _ _⟩
  have hw_ball : w ∈ Metric.ball z₀ r := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hw_val : (w : ℝ) = min (r / 2) 1 := rfl
    have hz_val : (z₀ : ℝ) = 0 := rfl
    rw [hw_val, hz_val, sub_zero, abs_of_nonneg (le_min (half_pos hr).le zero_le_one)]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
  have hw_eq : w = z₀ := Set.mem_singleton_iff.mp (hball hw_ball)
  have hval : min (r / 2) 1 = 0 := congrArg Subtype.val hw_eq
  have hpos : 0 < min (r / 2) 1 := lt_min (half_pos hr) zero_lt_one
  linarith

private lemma tentSubseq_mem_M1 (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hbd : ∀ (t : I01) (s : Finset ℕ), ∑ n ∈ s, ‖tentFunc (φ n) t‖ ^ 2 ≤ 2) :
    dualOfSeq (fun n ↦ tentFunc (φ n)) 2 (by norm_num) hbd ∈ M1 C01 L2C01 := by
  set z₀ : I01 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let J : RightIdeal C01 := vanishingIdeal ({z₀} : Set I01)
  refine mem_M1_iff.mpr ⟨J, isClosed_vanishingIdeal {z₀},
    isEssential_vanishingIdeal_of_isClosed_interior_empty isClosed_singleton
      interior_singleton_zero_I01,
    fun u huJ ↦ ?_⟩
  have hu0 : u z₀ = 0 := (mem_vanishingIdeal.mp huJ) z₀ (Set.mem_singleton z₀)
  have hsumm_C01 : Summable (fun n : ℕ ↦ star (tentFunc (φ n) * u) * (tentFunc (φ n) * u)) := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have hcont : ContinuousAt u z₀ := u.continuous.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδu⟩ := hcont (Real.sqrt (ε / 4)) (Real.sqrt_pos.mpr (by linarith))
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨Finset.range N, fun s hs ↦ ?_⟩
    have hle : ‖∑ n ∈ s, star (tentFunc (φ n) * u) * (tentFunc (φ n) * u)‖ ≤ ε / 2 := by
      rw [ContinuousMap.norm_le _ (half_pos hε).le]
      intro t
      have hsum_t : (∑ n ∈ s, star (tentFunc (φ n) * u) * (tentFunc (φ n) * u)) t =
          ((∑ n ∈ s, ‖tentFunc (φ n) t‖ ^ 2 * ‖u t‖ ^ 2 : ℝ) : ℂ) := by
        change evalAdd t (∑ n ∈ s, star (tentFunc (φ n) * u) * (tentFunc (φ n) * u)) =
          ((∑ n ∈ s, ‖tentFunc (φ n) t‖ ^ 2 * ‖u t‖ ^ 2 : ℝ) : ℂ)
        rw [map_sum, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        change star (tentFunc (φ n) t * u t) * (tentFunc (φ n) t * u t) =
          ((‖tentFunc (φ n) t‖ ^ 2 * ‖u t‖ ^ 2 : ℝ) : ℂ)
        rw [star_mul_self_c, norm_mul, mul_pow]
      rw [hsum_t, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      by_cases ht : (t : ℝ) < δ
      · have hdist : dist t z₀ < δ := by
          rw [Subtype.dist_eq, Real.dist_eq]
          change |(t : ℝ) - 0| < δ
          rw [sub_zero, abs_of_nonneg t.2.1]
          exact ht
        have hu_lt : ‖u t‖ < Real.sqrt (ε / 4) := by
          simpa [dist_eq_norm, hu0] using hδu hdist
        have hu_sq : ‖u t‖ ^ 2 ≤ ε / 4 := by
          calc ‖u t‖ ^ 2 ≤ (Real.sqrt (ε / 4)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hu_lt.le 2
            _ = ε / 4 := Real.sq_sqrt (by linarith)
        calc ∑ n ∈ s, ‖tentFunc (φ n) t‖ ^ 2 * ‖u t‖ ^ 2
            = (∑ n ∈ s, ‖tentFunc (φ n) t‖ ^ 2) * ‖u t‖ ^ 2 := (Finset.sum_mul _ _ _).symm
          _ ≤ 2 * (ε / 4) := mul_le_mul (hbd t s) hu_sq (sq_nonneg _) (by norm_num)
          _ = ε / 2 := by ring
      · push Not at ht
        have hzero : ∀ n ∈ s, ‖tentFunc (φ n) t‖ ^ 2 * ‖u t‖ ^ 2 = 0 := fun n hn ↦ by
          have hnN : N ≤ n := by
            by_contra hlt
            push Not at hlt
            exact Finset.disjoint_left.mp hs hn (Finset.mem_range.mpr hlt)
          have hφ_ge : N ≤ φ n := le_trans hnN (hφ.id_le n)
          have hge : (1 : ℝ) / ((φ n : ℝ) + 1) ≤ (t : ℝ) := by
            calc (1 : ℝ) / ((φ n : ℝ) + 1)
                ≤ 1 / ((N : ℝ) + 1) :=
                  one_div_le_one_div_of_le (by positivity)
                    (by exact_mod_cast Nat.add_le_add_right hφ_ge 1)
              _ ≤ δ := hN.le
              _ ≤ (t : ℝ) := ht
          rw [norm_tentFunc_apply, tentReal_eq_zero_of_ge (φ n) hge, zero_pow two_ne_zero,
            zero_mul]
        rw [Finset.sum_eq_zero hzero]
        linarith
    linarith
  have hsumm_inner :
      Summable (fun n : ℕ ↦ inner C01ᵐᵒᵖ (tentFunc (φ n) * u) (tentFunc (φ n) * u)) := by
    have h1 := hsumm_C01.hasSum.map (MulOpposite.opAddEquiv (α := C01)) continuous_op
    refine (h1.congr_fun fun n ↦ ?_).summable
    change inner C01ᵐᵒᵖ (tentFunc (φ n) * u) (tentFunc (φ n) * u) =
      op (star (tentFunc (φ n) * u) * (tentFunc (φ n) * u))
    rw [← CStarModule.unop_inner_mulOpposite, op_unop]
  let m : L2C01 := ⟨fun n ↦ tentFunc (φ n) * u, hsumm_inner⟩
  refine ⟨m, ?_⟩
  apply DualModule.ext
  intro x
  rw [DualModule.op_smul_apply, DualModule.embed_apply, dualOfSeq_apply]
  have h1 : HasSum (fun n : ℕ ↦ star (x n) * (tentFunc (φ n) * u))
      ((∑' n : ℕ, star (x n) * tentFunc (φ n)) * u) :=
    ((summable_seq_pair (fun n ↦ tentFunc (φ n)) 2 (by norm_num) hbd x).hasSum.mul_right u)
      |>.congr_fun fun n ↦ (mul_assoc _ _ _).symm
  exact h1.unique (hasSum_cstarInner_L2 x m)

private lemma notMem_range_embed_of_coeff_norm_one (f : DualModule C01 L2C01)
    (hnorm : ∀ n : ℕ, ‖f (CStarModule.L2.single (A := C01ᵐᵒᵖ) n (1 : C01))‖ = 1) :
    f ∉ Set.range (DualModule.embed (A := C01) (N := L2C01)) := by
  rintro ⟨m, hm⟩
  have htend : Tendsto (fun n : ℕ ↦ inner C01ᵐᵒᵖ (m n) (m n)) atTop (𝓝 0) :=
    m.summable_inner.tendsto_atTop_zero
  have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖inner C01ᵐᵒᵖ (m n) (m n)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using htend.norm
  have hconst : ∀ n : ℕ, ‖inner C01ᵐᵒᵖ (m n) (m n)‖ = 1 := fun n ↦ by
    have hmn : m n = f (CStarModule.L2.single (A := C01ᵐᵒᵖ) n (1 : C01)) := by
      have h1 := congrArg (fun g : DualModule C01 L2C01 ↦
        g (CStarModule.L2.single (A := C01ᵐᵒᵖ) n (1 : C01))) hm
      rw [DualModule.embed_apply, cstarInner_single_one_left] at h1
      exact h1
    rw [← MulOpposite.norm_unop, CStarModule.unop_inner_mulOpposite, CStarRing.norm_star_mul_self,
      hmn, hnorm n, mul_one]
  simp only [hconst] at hnorm_tend
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm_tend)

/-- The tent functional `ex2F` belongs to `M₁` (witnessed by `vanishingIdeal {0}`). -/
theorem ex2F_mem_M1 : ex2F ∈ M1 C01 L2C01 :=
  tentSubseq_mem_M1 id strictMono_id sum_tentFunc_sq_le_two

/-- The even-subsequence tent functional `ex2G` belongs to `M₁` (witnessed by
`vanishingIdeal {0}`). -/
theorem ex2G_mem_M1 : ex2G ∈ M1 C01 L2C01 :=
  tentSubseq_mem_M1 (fun n ↦ 2 * n) (fun _ _ h ↦ by dsimp only; omega)
    sum_tentFunc_even_sq_le_two

/-- `ex2F` does not lie in the canonical image `j(ℓ²(C01))`. -/
theorem ex2F_notMem_range_embed :
    ex2F ∉ Set.range (DualModule.embed (A := C01) (N := L2C01)) :=
  notMem_range_embed_of_coeff_norm_one ex2F fun n ↦ by
    rw [ex2F_single_one, norm_tentFunc_eq_one]

/-- `ex2G` does not lie in the canonical image `j(ℓ²(C01))`. -/
theorem ex2G_notMem_range_embed :
    ex2G ∉ Set.range (DualModule.embed (A := C01) (N := L2C01)) :=
  notMem_range_embed_of_coeff_norm_one ex2G fun n ↦ by
    rw [ex2G_single_one, norm_tentFunc_eq_one]

/-- Confirmation of the valid part of Section 8, Example 2: `g = (f_{2n}) ∉ M̃`. -/
theorem ex2G_notMem_Mtilde : ex2G ∉ Mtilde C01 L2C01 := by
  rw [Mtilde_eq_range_embed_L2C01]
  exact ex2G_notMem_range_embed

/-- **Erratum 2 Disproof**: Refutation of the claim `f ∈ M̃` in Section 8, Example 2 of
arXiv:2402.07288. -/
theorem ex2F_notMem_Mtilde : ex2F ∉ Mtilde C01 L2C01 := by
  rw [Mtilde_eq_range_embed_L2C01]
  exact ex2F_notMem_range_embed

private lemma tentReal_mid_left (n : ℕ) :
    tentReal n (ex2MidPt n : ℝ) = 1 / 2 := by
  unfold tentReal
  dsimp only
  set m : ℝ := (n : ℝ) + 2
  have hm_pos : 0 < m := by positivity
  have hm1_pos : 0 < m - 1 := by simp only [m]; linarith
  have hmp1 : m + 1 = (n : ℝ) + 3 := by simp only [m]; ring
  have hd1 : 0 < 1 / m - 1 / (m + 1) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hm_pos (by linarith))
  have hd2 : 0 < 1 / (m - 1) - 1 / m :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hm1_pos (by linarith))
  have hmid : (ex2MidPt n : ℝ) = (1 / (m + 1) + 1 / m) / 2 := by
    simp only [coe_ex2MidPt, m, hmp1]
  rw [hmid]
  have hleft : ((1 / (m + 1) + 1 / m) / 2 - 1 / (m + 1)) / (1 / m - 1 / (m + 1)) = 1 / 2 := by
    have hnum : (1 / (m + 1) + 1 / m) / 2 - 1 / (m + 1) = (1 / m - 1 / (m + 1)) / 2 := by ring
    rw [hnum, div_div, mul_comm, ← div_div, div_self hd1.ne']
  have hright : 1 ≤ (1 / (m - 1) - (1 / (m + 1) + 1 / m) / 2) / (1 / (m - 1) - 1 / m) := by
    rw [le_div_iff₀ hd2, one_mul]
    linarith
  rw [hleft, min_eq_left (by linarith), max_eq_right (by norm_num)]

private lemma tentReal_mid_right (n : ℕ) :
    tentReal (n + 1) (ex2MidPt n : ℝ) = 1 / 2 := by
  unfold tentReal
  dsimp only
  set m : ℝ := ((n + 1 : ℕ) : ℝ) + 2
  have hm_eq : m = (n : ℝ) + 3 := by push_cast [m]; ring
  have hmm1_eq : m - 1 = (n : ℝ) + 2 := by rw [hm_eq]; ring
  have hm_pos : 0 < m := by positivity
  have hm1_pos : 0 < m - 1 := by rw [hmm1_eq]; positivity
  have hd1 : 0 < 1 / m - 1 / (m + 1) :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hm_pos (by linarith))
  have hd2 : 0 < 1 / (m - 1) - 1 / m :=
    sub_pos.mpr (one_div_lt_one_div_of_lt hm1_pos (by linarith))
  have hmid : (ex2MidPt n : ℝ) = (1 / m + 1 / (m - 1)) / 2 := by
    rw [coe_ex2MidPt, hmm1_eq, hm_eq]
  rw [hmid]
  have hright : (1 / (m - 1) - (1 / m + 1 / (m - 1)) / 2) / (1 / (m - 1) - 1 / m) = 1 / 2 := by
    have hnum : 1 / (m - 1) - (1 / m + 1 / (m - 1)) / 2 = (1 / (m - 1) - 1 / m) / 2 := by ring
    rw [hnum, div_div, mul_comm, ← div_div, div_self hd2.ne']
  have hleft : 1 ≤ ((1 / m + 1 / (m - 1)) / 2 - 1 / (m + 1)) / (1 / m - 1 / (m + 1)) := by
    rw [le_div_iff₀ hd1, one_mul]
    linarith
  rw [hright, min_eq_right (by linarith), max_eq_right (by norm_num)]

/-- Direct illustration of the discontinuity of `∑' k, ‖f_k(t)‖²` at `0`: along `ex2PeakPt n → 0`
the sum equals `1`, whereas along `ex2MidPt n → 0` it equals `1 / 2`. -/
theorem ex2F_sq_sum_oscillates :
    (∀ n : ℕ, ∑' k : ℕ, ‖tentFunc k (ex2PeakPt n)‖ ^ 2 = 1) ∧
    (∀ n : ℕ, ∑' k : ℕ, ‖tentFunc k (ex2MidPt n)‖ ^ 2 = 1 / 2) ∧
    Tendsto ex2PeakPt atTop (𝓝 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) ∧
    Tendsto ex2MidPt atTop (𝓝 ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    rw [tsum_eq_single n]
    · rw [norm_tentFunc_apply, coe_ex2PeakPt, tentReal_peak, one_pow]
    · intro k hk
      rw [norm_tentFunc_apply, coe_ex2PeakPt]
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((k : ℝ) + 3) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show k + 3 ≤ n + 2 by omega))
        rw [tentReal_eq_zero_of_le k hle, zero_pow two_ne_zero]
      · have hge : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 2) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show n + 2 ≤ k + 1 by omega))
        rw [tentReal_eq_zero_of_ge k hge, zero_pow two_ne_zero]
  · intro n
    have hsupp : ∀ k : ℕ, k ∉ ({n, n + 1} : Finset ℕ) →
        ‖tentFunc k (ex2MidPt n)‖ ^ 2 = 0 := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [norm_tentFunc_apply, coe_ex2MidPt]
      have hmid_lt : (1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 2)) / 2 < 1 / ((n : ℝ) + 2) := by
        have hlt : (1 : ℝ) / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      have hmid_gt : 1 / ((n : ℝ) + 3) < (1 / ((n : ℝ) + 3) + 1 / ((n : ℝ) + 2)) / 2 := by
        have hlt : (1 : ℝ) / ((n : ℝ) + 3) < 1 / ((n : ℝ) + 2) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      by_cases hkn : k < n
      · have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((k : ℝ) + 3) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show k + 3 ≤ n + 2 by omega))
        rw [tentReal_eq_zero_of_le k (le_trans hmid_lt.le hle), zero_pow two_ne_zero]
      · have hk_ge : n + 2 ≤ k := by omega
        have hge : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((n : ℝ) + 3) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show n + 3 ≤ k + 1 by omega))
        rw [tentReal_eq_zero_of_ge k (le_trans hge hmid_gt.le), zero_pow two_ne_zero]
    rw [tsum_eq_sum hsupp, Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self n)),
      norm_tentFunc_apply, norm_tentFunc_apply, tentReal_mid_left n, tentReal_mid_right n]
    norm_num
  · rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, coe_ex2PeakPt, Nat.cast_add, Nat.cast_one]
      ring
  · rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 3)) atTop (𝓝 0) :=
      (h1.comp (tendsto_add_atTop_nat 2)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
        ring
    have h3 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
    simpa [coe_ex2MidPt] using (h2.add h3).div_const 2

end Example2Tents

end Papers.arxiv_2402_07288

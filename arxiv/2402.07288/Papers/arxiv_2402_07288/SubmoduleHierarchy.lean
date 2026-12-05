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
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Papers.arxiv_2402_07288.Defs
public import TauCeti.Analysis.CStarAlgebra.Module.Self

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Pairing

/-!
# Hierarchy and Non-Transitivity of Large Submodules in Hilbert $C^*$-Modules

This file formalizes Sections 4 and 5 of V. Manuilov, *On large submodules in Hilbert $C^*$-modules*
(`arXiv:2402.07288`) under standard Lean axioms:

1. **General implications (Section 4)**:
   - Colon right ideals `colonRightIdeal M n = {a ∈ A | n · a ∈ M}` and Lemma 4.2:
     essentiality of `M` implies essentiality of `colonRightIdeal M n`.
   - `(m1) ⇒ (m5)` (`isFunctionallyThick_of_isEssential`) and `(m5) ⇒ (m3)`
     (`isThick_of_isFunctionallyThick`).
2. **Separation `(m5) ⇏ (m1)` (Section 4, Claims 1 & 2)**:
   - For `A = C([0, 1], ℂ)` and `N = ℓ²(A)`, the closed submodule `vanishingSubmodule seq`
     of sequences `(a_i)` vanishing at a dense sequence `(t_i)` is functionally thick but not
     essential.
3. **Explicit Kaad–Skeide / Manuilov functional `ksFunc` on `ℓ²(C([0, 1], ℂ))`**:
   - Direct construction of `ksFunc : DualModule C01 L2C01` with `‖ksFunc‖ ≤ 1 / √2 < 1`,
     a unit witness `ksFunc m₀ = 1`, and the Kaad–Skeide property
     `op a • ksFunc = DualModule.embed m → a = 0`.
4. **Non-transitivity of thickness `(m3)` and separation `(m3) ⇏ (m5)` (Section 5 & Theorem 4.1)**:
   - The twisted direct sum `TwistedSum` (`N = M ⊕ A`) with inner product induced by `ksFunc`,
     its completeness (Lemma 5.3), thickness of `M` in `N`, thickness of `K = ker(ksFunc)` in `M`
     (Lemma 5.4), failure of functional thickness of `K` in `M` (completing Theorem 4.1), and
     failure of thickness of `K` in `N` (Theorem 5.2).
-/

public section

open MulOpposite Filter Topology
open scoped ComplexOrder

namespace Papers.arxiv_2402_07288

/-! ### Section 4 (Part 1): Colon Right Ideals and General Implications `(m1) ⇒ (m5) ⇒ (m3)` -/

section GeneralImplications

variable {A N : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N]

/-- The colon right ideal `J_n = {a ∈ A | n · a ∈ M}` associated to a submodule `M ⊆ N` and an
element `n ∈ N`. -/
def colonRightIdeal (M : CStarSubmodule A N) (n : N) : RightIdeal A where
  toSubmodule :=
    { carrier := {a : A | op a • n ∈ M}
      add_mem' := fun {a b} ha hb ↦ by
        change op (a + b) • n ∈ M
        rw [op_add, CStarModule.add_op_smul]
        exact M.add_mem ha hb
      zero_mem' := by
        change op (0 : A) • n ∈ M
        rw [op_zero, CStarModule.zero_op_smul]
        exact M.zero_mem
      smul_mem' := fun c {a} ha ↦ by
        change op (c • a) • n ∈ M
        rw [op_smul, CStarModule.complex_smul_op_smul]
        exact M.smul_mem c ha }
  mul_mem_right' := fun {a} ha b ↦ by
    change op (a * b) • n ∈ M
    rw [op_mul, CStarModule.mul_op_smul]
    exact M.op_smul_mem ha b

@[simp]
lemma mem_colonRightIdeal {M : CStarSubmodule A N} {n : N} {a : A} :
    a ∈ colonRightIdeal M n ↔ op a • n ∈ M := by rfl

private lemma norm_op_smul_le_aux (a : A) (n : N) : ‖op a • n‖ ≤ ‖a‖ * ‖n‖ := by
  have h1 : ‖op a • n‖ ^ 2 ≤ (‖a‖ * ‖n‖) ^ 2 := by
    rw [norm_sq_eq_norm_cstarInner (A := A), cstarInner_op_smul_left, cstarInner_op_smul_right]
    calc ‖star a * (cstarInner A n n * a)‖
        ≤ ‖star a‖ * ‖cstarInner A n n * a‖ := norm_mul_le _ _
      _ ≤ ‖star a‖ * (‖cstarInner A n n‖ * ‖a‖) :=
          mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖a‖ * (‖n‖ ^ 2 * ‖a‖) := by rw [norm_star, ← norm_sq_eq_norm_cstarInner (A := A)]
      _ = (‖a‖ * ‖n‖) ^ 2 := by ring
  nlinarith [norm_nonneg (op a • n), mul_nonneg (norm_nonneg a) (norm_nonneg n)]

/-- If `M ⊆ N` is closed, then the colon right ideal `colonRightIdeal M n` is closed in `A`. -/
lemma isClosed_colonRightIdeal {M : CStarSubmodule A N} (hM : IsClosed (M : Set N)) (n : N) :
    IsClosed ((colonRightIdeal M n : RightIdeal A) : Set A) := by
  have hcont : Continuous (fun a : A ↦ op a • n) := by
    refine continuous_iff_continuousAt.mpr fun a ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨ε / (‖n‖ + 1), div_pos hε (by positivity), fun b hb ↦ ?_⟩
    rw [dist_eq_norm] at hb ⊢
    have hneg : op (-a) • n = -(op a • n) := eq_neg_of_add_eq_zero_left <| by
      rw [← CStarModule.add_op_smul, ← op_add, neg_add_cancel, op_zero, CStarModule.zero_op_smul]
    have hsub : op b • n - op a • n = op (b - a) • n := by
      rw [sub_eq_add_neg, sub_eq_add_neg, op_add, CStarModule.add_op_smul, hneg]
    rw [hsub]
    calc ‖op (b - a) • n‖ ≤ ‖b - a‖ * ‖n‖ := norm_op_smul_le_aux (b - a) n
      _ ≤ ‖b - a‖ * (‖n‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (‖n‖ + 1)) * (‖n‖ + 1) := mul_lt_mul_of_pos_right hb (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  exact hM.preimage hcont

/-- If `M ⊆ N` is an essential submodule, then `colonRightIdeal M n` is an essential right ideal
in `A` for every `n ∈ N`. -/
theorem isEssentialRightIdeal_colonRightIdeal {M : CStarSubmodule A N}
    (hM : IsEssentialSubmodule M) (n : N) :
    IsEssentialRightIdeal (colonRightIdeal M n) := by
  rw [isEssentialRightIdeal_iff_prime, isEssentialRightIdeal'_def]
  rw [isEssentialSubmodule_iff_prime, isEssentialSubmodule'_def] at hM
  intro a ha
  by_cases hna : op a • n = 0
  · refine ⟨star a, ?_, ?_⟩
    · rw [mem_colonRightIdeal, op_mul, CStarModule.mul_op_smul, hna, CStarModule.op_smul_zero]
      exact M.zero_mem
    · intro h0
      have hnorm : ‖star a‖ * ‖star a‖ = 0 := by
        have := CStarRing.norm_star_mul_self (x := star a)
        rw [star_star, h0, norm_zero] at this
        exact this.symm
      exact ha (by simpa using norm_eq_zero.mp (mul_self_eq_zero.mp hnorm))
  · obtain ⟨b, hbM, hb0⟩ := hM (op a • n) hna
    refine ⟨b, ?_, fun hab ↦ hb0 ?_⟩
    · rw [mem_colonRightIdeal, op_mul, CStarModule.mul_op_smul]
      exact hbM
    · rw [← CStarModule.mul_op_smul, ← op_mul, hab, op_zero, CStarModule.zero_op_smul]

/-- Every essential submodule of a Hilbert $C^*$-module is functionally thick. -/
theorem isFunctionallyThick_of_isEssential [StarOrderedRing A] {M : CStarSubmodule A N}
    (hM : IsEssentialSubmodule M) :
    IsFunctionallyThickSubmodule M := by
  rw [isFunctionallyThickSubmodule_def]
  intro f hfM
  ext n
  simp only [DualModule.zero_apply]
  have hthick := isThick_of_isEssential (isEssentialRightIdeal_colonRightIdeal hM n)
  rw [isThickRightIdeal_def] at hthick
  have hstar : star (f n) = 0 := hthick (star (f n)) fun a ha ↦ by
    have h1 : star a * f n = 0 := by rw [← f.map_op_smul, hfM (op a • n) ha]
    simpa [star_mul] using congrArg star h1
  simpa using congrArg star hstar

/-- Every functionally thick submodule of a Hilbert $C^*$-module is thick. -/
theorem isThick_of_isFunctionallyThick [StarOrderedRing A] {M : CStarSubmodule A N}
    (hM : IsFunctionallyThickSubmodule M) :
    IsThickSubmodule M := by
  rw [isFunctionallyThickSubmodule_def] at hM
  rw [isThickSubmodule_iff]
  intro n hn
  have hf0 : DualModule.embed (A := A) n = 0 := hM (DualModule.embed (A := A) n) fun m hm ↦ by
    rw [DualModule.embed_apply, ← star_cstarInner, hn m hm, star_zero]
  have hnn : cstarInner A n n = 0 := by
    simpa using congrArg (fun g : DualModule A N ↦ g n) hf0
  exact (cstarInner_self_eq_zero n).mp hnn

end GeneralImplications

/-! ### Section 4 (Part 2): Separation `(m5) ⇏ (m1)` on `ℓ²(C([0, 1], ℂ))` -/

/-- The compact unit interval `[0, 1] ⊂ ℝ`. -/
abbrev I01 : Type := Set.Icc (0 : ℝ) 1

/-- The commutative unital $C^*$-algebra `C([0, 1], ℂ)`. -/
abbrev C01 : Type := C(I01, ℂ)

/-- The standard countably generated Hilbert $C^*$-module `ℓ²(C([0, 1], ℂ))`. -/
abbrev L2C01 : Type := CStarModule.L2 ℕ C01ᵐᵒᵖ C01

noncomputable section ConcreteConstructions

section C01Helpers

private lemma star_mul_self_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

private lemma mul_star_self_complex (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_complex]

private lemma norm_eq_re_of_nonneg_complex {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
  rw [Complex.le_def] at hz
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz.2.symm])
  calc ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm hz_eq
    _ = |z.re| := Complex.norm_real _
    _ = z.re := abs_of_nonneg hz.1

private lemma norm_le_norm_of_nonneg_le_C01 {f g : C01} (hf : 0 ≤ f) (hfg : f ≤ g) :
    ‖f‖ ≤ ‖g‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg g)]
  intro t
  have hft : (0 : ℂ) ≤ f t := (ContinuousMap.le_def.mp hf) t
  have hfgt : f t ≤ g t := (ContinuousMap.le_def.mp hfg) t
  have hgt : (0 : ℂ) ≤ g t := le_trans hft hfgt
  rw [norm_eq_re_of_nonneg_complex hft]
  calc (f t).re ≤ (g t).re := (Complex.le_def.mp hfgt).1
    _ = ‖g t‖ := (norm_eq_re_of_nonneg_complex hgt).symm
    _ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g t

private lemma nonneg_star_mul_self_C01 (a : C01) : (0 : C01) ≤ star a * a := by
  rw [ContinuousMap.le_def]
  intro t
  change (0 : ℂ) ≤ star (a t) * a t
  rw [star_mul_self_complex, Complex.le_def, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, rfl⟩

private lemma nonneg_smul_of_nonneg_C01 {r : ℝ} (hr : 0 ≤ r) {f : C01} (hf : 0 ≤ f) :
    (0 : C01) ≤ r • f := by
  rw [ContinuousMap.le_def]
  intro t
  have hft := Complex.le_def.mp ((ContinuousMap.le_def.mp hf) t)
  change (0 : ℂ) ≤ r • f t
  rw [Complex.le_def]
  simp [Complex.real_smul, mul_nonneg hr hft.1, hft.2.symm]

private def evalAddHom (t : I01) : C01 →+ ℂ where
  toFun f := f t
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma hasSum_cstarInner_L2C01 (x y : L2C01) :
    HasSum (fun i : ℕ ↦ star (x i) * y i) (cstarInner C01 x y) := by
  have h1 : HasSum (fun i : ℕ ↦ inner C01ᵐᵒᵖ (x i) (y i)) (inner C01ᵐᵒᵖ x y) := by
    rw [CStarModule.L2.inner_eq_tsum]
    exact (CStarModule.L2.summable_inner_cross x y).hasSum
  have h2 := h1.map (MulOpposite.opAddEquiv (α := C01)).symm continuous_unop
  rw [cstarInner_def]
  exact h2.congr_fun fun i ↦ CStarModule.unop_inner_mulOpposite (x i) (y i)

private lemma op_smul_single_one (i : ℕ) (a : C01) :
    op a • CStarModule.L2.single (A := C01ᵐᵒᵖ) i (1 : C01) =
      CStarModule.L2.single (A := C01ᵐᵒᵖ) i a := by
  ext j t
  rw [CStarModule.L2.smul_op_apply, op_smul_eq_mul]
  by_cases hj : j = i
  · subst hj; simp [CStarModule.L2.single_apply_self]
  · simp [CStarModule.L2.single_apply_of_ne hj]

end C01Helpers

/-! #### Explicit Dense Dyadic Sequence in `(0, 1)` -/

section DyadicSeq

/-- Explicit enumeration of dyadic rationals `(2r + 1) / 2^(m + 1)` strictly inside `(0, 1)`. -/
def dyadicRat (n : ℕ) : ℝ :=
  ((2 * (n.unpair.2 % 2 ^ n.unpair.1) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n.unpair.1 + 1)

lemma dyadicRat_pos (n : ℕ) : 0 < dyadicRat n := by
  unfold dyadicRat; positivity

lemma dyadicRat_lt_one (n : ℕ) : dyadicRat n < 1 := by
  unfold dyadicRat
  rw [div_lt_one (by positivity)]
  have hmod : n.unpair.2 % 2 ^ n.unpair.1 < 2 ^ n.unpair.1 := Nat.mod_lt _ (by positivity)
  have hnat : 2 * (n.unpair.2 % 2 ^ n.unpair.1) + 1 < 2 ^ (n.unpair.1 + 1) := by
    rw [pow_succ']; omega
  exact_mod_cast hnat

/-- The dyadic rationals viewed as a sequence in `I01 = [0, 1]`. -/
def dyadicI01 (n : ℕ) : I01 :=
  ⟨dyadicRat n, le_of_lt (dyadicRat_pos n), le_of_lt (dyadicRat_lt_one n)⟩

@[simp]
lemma coe_dyadicI01 (n : ℕ) : (dyadicI01 n : ℝ) = dyadicRat n := by rfl

/-- Between any `0 ≤ u < v ≤ 1`, there lies a term of `dyadicRat`. -/
theorem exists_dyadicRat_between {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ n : ℕ, u < dyadicRat n ∧ dyadicRat n < v := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (v - u) / 2 by linarith)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1 : (1 : ℝ) < (v - u) / 2 * (2 : ℝ) ^ m := by
    have hstep : 1 / (2 : ℝ) ^ m < (v - u) / 2 := by simpa [one_div, inv_pow] using hm
    simpa [one_div, inv_mul_cancel₀ (ne_of_gt hpow_pos)] using
      mul_lt_mul_of_pos_right hstep hpow_pos
  set x : ℝ := (u + v) / 2 with hx_def
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x < 1 := by linarith
  set r : ℕ := ⌊x * (2 : ℝ) ^ m⌋₊
  have hr_lt : r < 2 ^ m := by
    rw [Nat.floor_lt (mul_nonneg hx0 (le_of_lt hpow_pos))]
    simpa using mul_lt_mul_of_pos_right hx1 hpow_pos
  have hr_le : (r : ℝ) ≤ x * (2 : ℝ) ^ m := Nat.floor_le (mul_nonneg hx0 (le_of_lt hpow_pos))
  have hr_gt : x * (2 : ℝ) ^ m < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq : dyadicRat (Nat.pair m r) = ((r : ℝ) + 1 / 2) / (2 : ℝ) ^ m := by
    unfold dyadicRat
    rw [Nat.unpair_pair, Nat.mod_eq_of_lt hr_lt]
    push_cast; rw [pow_succ]; ring
  refine ⟨Nat.pair m r, ?_, ?_⟩
  · rw [hq, lt_div_iff₀ hpow_pos]; nlinarith
  · rw [hq, div_lt_iff₀ hpow_pos]; nlinarith

/-- The dyadic sequence `dyadicI01` is dense in `I01 = [0, 1]`. -/
theorem denseRange_dyadicI01 : DenseRange dyadicI01 := by
  rw [Metric.denseRange_iff]
  intro t r hr
  set u : ℝ := max 0 ((t : ℝ) - r / 2) with hu_def
  set v : ℝ := min 1 ((t : ℝ) + r / 2) with hv_def
  have huv : u < v := by
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rw [hu_def, hv_def, max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨n, hnu, hnv⟩ := exists_dyadicRat_between (le_max_left _ _) huv (min_le_left _ _)
  refine ⟨n, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, coe_dyadicI01, abs_lt]
  have h1 : (t : ℝ) - r / 2 ≤ max 0 ((t : ℝ) - r / 2) := le_max_right _ _
  have h2 : v ≤ (t : ℝ) + r / 2 := hv_def ▸ min_le_right _ _
  exact ⟨by linarith, by linarith⟩

end DyadicSeq

/-! #### Vanishing Submodule and Separation `(m5) ⇏ (m1)` -/

section VanishingSubmodule

/-- The closed submodule of `ℓ²(C([0, 1], ℂ))` consisting of sequences `(a_i)` vanishing at a
given sequence of points `seq : ℕ → I01`. -/
def vanishingSubmodule (seq : ℕ → I01) : CStarSubmodule C01 L2C01 where
  toSubmodule :=
    { carrier := {x : L2C01 | ∀ i : ℕ, x i (seq i) = 0}
      add_mem' := fun {x y} hx hy i ↦ by simp [CStarModule.L2.add_apply, hx i, hy i]
      zero_mem' := fun i ↦ by simp [CStarModule.L2.zero_apply]
      smul_mem' := fun c {x} hx i ↦ by simp [CStarModule.L2.smul_complex_apply, hx i] }
  op_smul_mem' := fun {x} hx a i ↦ by
    rw [CStarModule.L2.smul_op_apply, op_smul_eq_mul]
    simp [hx i]

@[simp]
lemma mem_vanishingSubmodule {seq : ℕ → I01} {x : L2C01} :
    x ∈ vanishingSubmodule seq ↔ ∀ i : ℕ, x i (seq i) = 0 := by rfl

/-- The vanishing submodule `vanishingSubmodule seq` is closed in `ℓ²(C([0, 1], ℂ))`. -/
lemma isClosed_vanishingSubmodule (seq : ℕ → I01) :
    IsClosed ((vanishingSubmodule seq : CStarSubmodule C01 L2C01) : Set L2C01) := by
  have hEq : ((vanishingSubmodule seq : CStarSubmodule C01 L2C01) : Set L2C01) =
      ⋂ i : ℕ, {x : L2C01 | (CStarModule.L2.evalCLM (I := ℕ) (A := C01ᵐᵒᵖ) (E := C01) i x)
        (seq i) = 0} := by
    ext x; simp [CStarModule.L2.evalCLM_apply]
  rw [hEq]
  refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
  exact (continuous_eval_const (seq i)).comp
    (CStarModule.L2.evalCLM (I := ℕ) (A := C01ᵐᵒᵖ) (E := C01) i).continuous

private def geomWitness : L2C01 where
  toFun i := ContinuousMap.const I01 ((2 : ℂ)⁻¹ ^ i)
  summable_inner := by
    apply Summable.of_norm
    refine (summable_geometric_of_lt_one (by positivity) (by norm_num : (4 : ℝ)⁻¹ < 1)).congr
      fun i ↦ ?_
    rw [CStarModule.inner_mulOpposite, MulOpposite.norm_op]
    have hnorm_const : ‖ContinuousMap.const I01 ((2 : ℂ)⁻¹ ^ i)‖ = (2 : ℝ)⁻¹ ^ i := by
      refine le_antisymm ?_ ?_
      · rw [ContinuousMap.norm_le _ (by positivity)]
        intro t; simp
      · simpa using ContinuousMap.norm_coe_le_norm
          (ContinuousMap.const I01 ((2 : ℂ)⁻¹ ^ i)) ⟨0, le_rfl, zero_le_one⟩
    calc (4 : ℝ)⁻¹ ^ i = ((2 : ℝ)⁻¹ ^ i) * ((2 : ℝ)⁻¹ ^ i) := by rw [← mul_pow]; norm_num
      _ = ‖ContinuousMap.const I01 ((2 : ℂ)⁻¹ ^ i)‖ *
          ‖ContinuousMap.const I01 ((2 : ℂ)⁻¹ ^ i)‖ := by rw [hnorm_const]
      _ = ‖star (ContinuousMap.const I01 ((2 : ℂ)⁻¹ ^ i)) *
          ContinuousMap.const I01 ((2 : ℂ)⁻¹ ^ i)‖ := CStarRing.norm_star_mul_self.symm

/-- For any dense sequence `seq : ℕ → I01`, `vanishingSubmodule seq` is not essential in
`ℓ²(C([0, 1], ℂ))`. -/
theorem not_isEssential_vanishingSubmodule {seq : ℕ → I01} (hdense : DenseRange seq) :
    ¬ IsEssentialSubmodule (vanishingSubmodule seq) := by
  rw [isEssentialSubmodule_iff_prime, isEssentialSubmodule'_def]
  push Not
  refine ⟨geomWitness, fun h0 ↦ ?_, fun a haM ↦ ?_⟩
  · have h1 := congrArg (fun x : L2C01 ↦ x 0 ⟨0, le_rfl, zero_le_one⟩) h0
    simp [geomWitness, CStarModule.L2.zero_apply] at h1
  · have ha_zero : a = 0 := by
      have hseq : ∀ i : ℕ, a (seq i) = 0 := fun i ↦ by
        have hi := haM i
        rw [CStarModule.L2.smul_op_apply, op_smul_eq_mul] at hi
        change (2 : ℂ)⁻¹ ^ i * a (seq i) = 0 at hi
        exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero i (inv_ne_zero (by norm_num)))
      ext t
      exact congrFun (hdense.equalizer a.continuous continuous_const (funext hseq)) t
    rw [ha_zero, op_zero, CStarModule.zero_op_smul]

/-- For every sequence `seq : ℕ → I01`, `vanishingSubmodule seq` is functionally thick in
`ℓ²(C([0, 1], ℂ))`. -/
theorem isFunctionallyThick_vanishingSubmodule (seq : ℕ → I01) :
    IsFunctionallyThickSubmodule (vanishingSubmodule seq) := by
  rw [isFunctionallyThickSubmodule_def]
  intro f hfM
  have hsingle_one : ∀ i : ℕ, f (CStarModule.L2.single (A := C01ᵐᵒᵖ) i (1 : C01)) = 0 := by
    intro i
    let g : C01 := ⟨fun t ↦ ((|(t : ℝ) - (seq i : ℝ)| : ℝ) : ℂ), by fun_prop⟩
    have hmem : CStarModule.L2.single (A := C01ᵐᵒᵖ) i g ∈ vanishingSubmodule seq := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [CStarModule.L2.single_apply_self, g]
      · simp [CStarModule.L2.single_apply_of_ne hj]
    have hf0 : star g * f (CStarModule.L2.single (A := C01ᵐᵒᵖ) i (1 : C01)) = 0 := by
      rw [← f.map_op_smul, op_smul_single_one]
      exact hfM _ hmem
    set fi : C01 := f (CStarModule.L2.single (A := C01ᵐᵒᵖ) i (1 : C01))
    have hne : ∀ t : I01, t ≠ seq i → fi t = 0 := fun t ht ↦ by
      have hval := congrArg (fun h : C01 ↦ h t) hf0
      simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.zero_apply]
        at hval
      have hgne : star (g t) ≠ 0 := by
        have hsub : |(t : ℝ) - (seq i : ℝ)| ≠ 0 :=
          abs_ne_zero.mpr (sub_ne_zero.mpr fun heq ↦ ht (Subtype.ext heq))
        simp [g, hsub]
      exact (mul_eq_zero.mp hval).resolve_left hgne
    ext t
    by_cases ht : t = seq i
    · subst ht
      by_contra hnz
      have hpos : 0 < ‖fi (seq i)‖ := norm_pos_iff.mpr hnz
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (fi.continuous.continuousAt (x := seq i))
        (‖fi (seq i)‖ / 2) (by linarith)
      obtain ⟨s, hsne, hdist⟩ : ∃ s : I01, s ≠ seq i ∧ dist s (seq i) < δ := by
        by_cases hlt : (seq i : ℝ) < 1
        · set sv : ℝ := ((seq i : ℝ) + min 1 ((seq i : ℝ) + δ)) / 2 with hsv_def
          have h1 : (seq i : ℝ) < sv := by
            have : (seq i : ℝ) < min 1 ((seq i : ℝ) + δ) := lt_min hlt (by linarith)
            linarith
          have h2 : sv ≤ 1 := by linarith [min_le_left (1 : ℝ) ((seq i : ℝ) + δ)]
          refine ⟨⟨sv, le_trans (seq i).2.1 (le_of_lt h1), h2⟩,
            fun heq ↦ ne_of_gt h1 (congrArg Subtype.val heq), ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr h1)]
          linarith [min_le_right (1 : ℝ) ((seq i : ℝ) + δ)]
        · have heq1 : (seq i : ℝ) = 1 := le_antisymm (seq i).2.2 (not_lt.mp hlt)
          set sv : ℝ := (max 0 (1 - δ) + 1) / 2 with hsv_def
          have h1 : sv < (seq i : ℝ) := by
            have : max 0 (1 - δ) < 1 := max_lt zero_lt_one (by linarith)
            linarith
          have h2 : 0 ≤ sv := by linarith [le_max_left (0 : ℝ) (1 - δ)]
          refine ⟨⟨sv, h2, le_trans (le_of_lt h1) (seq i).2.2⟩,
            fun heq ↦ ne_of_lt h1 (congrArg Subtype.val heq), ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr h1)]
          linarith [le_max_right (0 : ℝ) (1 - δ)]
      have hlt_norm := hclose hdist
      rw [hne s hsne, dist_zero_left] at hlt_norm
      linarith
    · exact hne t ht
  have hsingle : ∀ (i : ℕ) (b : C01),
      f (CStarModule.L2.single (A := C01ᵐᵒᵖ) i b) = 0 := fun i b ↦ by
    rw [← op_smul_single_one, f.map_op_smul, hsingle_one i, mul_zero]
  apply DualModule.ext
  intro x
  rw [DualModule.zero_apply]
  have hsum := (CStarModule.L2.hasSum_single x).map
    f.toContinuousLinearMap.toAddMonoidHom f.continuous
  have hzero : HasSum (fun _ : ℕ ↦ (0 : C01)) (f x) :=
    hsum.congr_fun fun i ↦ (hsingle i (x i)).symm
  exact (hasSum_zero.unique hzero).symm

end VanishingSubmodule

/-! ### Section 3: Explicit Kaad–Skeide / Manuilov Functional `ksFunc` on `ℓ²(C([0, 1], ℂ))` -/

section KaadSkeideFunctional

/-- Continuous piecewise-linear ramp `φ n k t = min 1 (max 0 (k * (t - q_n)))` increasing
pointwise to `1_{(q_n, 1]}(t)` as `k → ∞`. -/
def ksPhi (n k : ℕ) (t : I01) : ℝ :=
  min 1 (max 0 ((k : ℝ) * ((t : ℝ) - dyadicRat n)))

/-- Nonnegative telescoping increment `ψ n k t = φ n (k + 1) t - φ n k t`. -/
def ksPsi (n k : ℕ) (t : I01) : ℝ :=
  ksPhi n (k + 1) t - ksPhi n k t

private lemma ksPsi_nonneg (n k : ℕ) (t : I01) : 0 ≤ ksPsi n k t := by
  refine sub_nonneg.mpr ?_
  unfold ksPhi
  by_cases h : (t : ℝ) ≤ dyadicRat n
  · have h1 : (k : ℝ) * ((t : ℝ) - dyadicRat n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (by linarith)
    have h2 : ((k + 1 : ℕ) : ℝ) * ((t : ℝ) - dyadicRat n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)
    rw [max_eq_left h1, max_eq_left h2]
  · push Not at h
    exact min_le_min_left 1 (max_le_max_left 0
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by linarith)))

private lemma continuous_ksPsi (n k : ℕ) : Continuous (ksPsi n k) := by
  unfold ksPsi ksPhi; fun_prop

private lemma hasSum_ksPsi (n : ℕ) (t : I01) :
    HasSum (fun k : ℕ ↦ ksPsi n k t) (if dyadicRat n < (t : ℝ) then (1 : ℝ) else 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ ksPsi_nonneg n k t)]
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, ksPsi n k t = ksPhi n N t := fun N ↦ by
    induction N with
    | zero => simp [ksPhi]
    | succ N ih => rw [Finset.sum_range_succ, ih, ksPsi]; ring
  simp_rw [hsum]
  split_ifs with h
  · have hdiff : 0 < (t : ℝ) - dyadicRat n := sub_pos.mpr h
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ((t : ℝ) - dyadicRat n))
    refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk ↦ ?_
    have hge1 : 1 ≤ (k : ℝ) * ((t : ℝ) - dyadicRat n) := by
      have := (div_lt_iff₀ hdiff).mp (lt_of_lt_of_le hK (Nat.cast_le.mpr hk))
      linarith
    simp [ksPhi, max_eq_right (le_trans zero_le_one hge1), min_eq_left hge1]
  · push Not at h
    refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ ↦ ?_
    have hle0 : (k : ℝ) * ((t : ℝ) - dyadicRat n) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) (by linarith)
    simp [ksPhi, max_eq_left hle0]

/-- Real-valued coefficient sequence defining the Kaad–Skeide / Manuilov functional. -/
def ksCoeffReal : ℕ → I01 → ℝ
  | 0, _ => 1 / 2
  | j + 1, t =>
    (1 / 2 : ℝ) * (1 / Real.sqrt 2) ^ (j.unpair.1 + 1) *
      Real.sqrt (ksPsi j.unpair.1 j.unpair.2 t)

private lemma continuous_ksCoeffReal (i : ℕ) : Continuous (ksCoeffReal i) := by
  cases i with
  | zero => exact continuous_const
  | succ j => exact continuous_const.mul (continuous_ksPsi j.unpair.1 j.unpair.2).sqrt

/-- Sequence of continuous functions `ksCoeff : ℕ → C01` whose weighted `ℓ²` pairing defines the
Kaad–Skeide / Manuilov functional. -/
def ksCoeff (i : ℕ) : C01 :=
  ⟨fun t ↦ (ksCoeffReal i t : ℂ), Complex.continuous_ofReal.comp (continuous_ksCoeffReal i)⟩

@[simp]
lemma ksCoeff_zero_apply (t : I01) : ksCoeff 0 t = (1 / 2 : ℂ) := by
  simp [ksCoeff, ksCoeffReal]

private lemma norm_sq_ksCoeff_succ (j : ℕ) (t : I01) :
    ‖ksCoeff (j + 1) t‖ ^ 2 =
      (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j.unpair.1 + 1) * ksPsi j.unpair.1 j.unpair.2 t := by
  change ‖(ksCoeffReal (j + 1) t : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real, Real.norm_of_nonneg (by unfold ksCoeffReal; positivity)]
  unfold ksCoeffReal
  rw [mul_pow, mul_pow, Real.sq_sqrt (ksPsi_nonneg _ _ _)]
  have hsq : ((1 / Real.sqrt 2) ^ (j.unpair.1 + 1)) ^ 2 = (1 / 2 : ℝ) ^ (j.unpair.1 + 1) := by
    rw [← pow_mul, mul_comm, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsq]; ring

/-- The discontinuous pointwise weight `S(t) = ∑_i |ksCoeff i t|²` with jumps at every dyadic
rational in `(0, 1)`. -/
def ksWeight (t : I01) : ℝ :=
  1 / 4 + (1 / 4 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
    if dyadicRat n < (t : ℝ) then (1 : ℝ) else 0

private lemma summable_ksWeight_term (t : I01) :
    Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) *
      if dyadicRat n < (t : ℝ) then (1 : ℝ) else 0) := by
  have hdom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hdom
  split_ifs <;> simp

/-- Exact evaluation of `∑' i, ‖ksCoeff i t‖² = ksWeight t` for every `t ∈ [0, 1]`. -/
lemma hasSum_norm_sq_ksCoeff (t : I01) :
    HasSum (fun i : ℕ ↦ ‖ksCoeff i t‖ ^ 2) (ksWeight t) := by
  rw [← hasSum_nat_add_iff' 1]
  have h0 : ‖ksCoeff 0 t‖ ^ 2 = 1 / 4 := by simp [ksCoeff, ksCoeffReal]; norm_num
  simp only [Finset.sum_range_one, h0, ksWeight, add_sub_cancel_left]
  let f : ℕ × ℕ → ℝ := fun p ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (p.1 + 1) * ksPsi p.1 p.2 t
  have hinner : ∀ n : ℕ, ∑' k : ℕ, f (n, k) =
      (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) * if dyadicRat n < (t : ℝ) then (1 : ℝ) else 0) :=
    fun n ↦ by simp only [f, tsum_mul_left, (hasSum_ksPsi n t).tsum_eq, mul_assoc]
  have hsumm_outer : Summable (fun n : ℕ ↦ ∑' k : ℕ, f (n, k)) := by
    simp_rw [hinner]
    exact (summable_ksWeight_term t).mul_left (1 / 4 : ℝ)
  have hprod : Summable f :=
    (summable_prod_of_nonneg fun p ↦ mul_nonneg (by positivity) (ksPsi_nonneg _ _ _)).mpr
      ⟨fun n ↦ ((hasSum_ksPsi n t).mul_left ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1))).summable,
       hsumm_outer⟩
  have hsum_prod : HasSum f ((1 / 4 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
      if dyadicRat n < (t : ℝ) then (1 : ℝ) else 0) := by
    have htsum : ∑' p : ℕ × ℕ, f p = (1 / 4 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
        if dyadicRat n < (t : ℝ) then (1 : ℝ) else 0 := by
      rw [hprod.tsum_prod]
      simp_rw [hinner]
      rw [tsum_mul_left]
    rw [← htsum]; exact hprod.hasSum
  exact ((Nat.pairEquiv.symm.hasSum_iff).mpr hsum_prod).congr_fun fun j ↦ by
    change ‖ksCoeff (j + 1) t‖ ^ 2 = f (Nat.pairEquiv.symm j)
    rw [Nat.pairEquiv_symm_apply, norm_sq_ksCoeff_succ]

private lemma ksWeight_le_half (t : I01) : ksWeight t ≤ 1 / 2 := by
  unfold ksWeight
  have hgeom_sum : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
    have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
      funext fun n ↦ pow_succ' _ _
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hdom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective
      Nat.succ_injective
  have hle : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
      if dyadicRat n < (t : ℝ) then (1 : ℝ) else 0) ≤ 1 :=
    calc (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
          if dyadicRat n < (t : ℝ) then (1 : ℝ) else 0)
        ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
          (summable_ksWeight_term t).tsum_le_tsum (fun n ↦ by split_ifs <;> simp) hdom
      _ = 1 := hgeom_sum
  linarith

private lemma norm_finset_sum_ksCoeff_sq_le (x : L2C01) (s : Finset ℕ) (t : I01) :
    ‖(∑ i ∈ s, star (x i) * ksCoeff i) t‖ ^ 2 ≤
      (1 / 2 : ℝ) * ((∑ i ∈ s, star (x i) * x i) t).re := by
  have hsum_eval : ∀ g : ℕ → C01, (∑ i ∈ s, g i) t = ∑ i ∈ s, g i t :=
    fun g ↦ map_sum (evalAddHom t) g s
  have hre : ((∑ i ∈ s, star (x i) * x i) t).re = ∑ i ∈ s, ‖x i t‖ ^ 2 := by
    rw [hsum_eval, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (star (x i t) * x i t).re = ‖x i t‖ ^ 2
    rw [star_mul_self_complex, Complex.ofReal_re]
  rw [hre, hsum_eval]
  have hnorm_le : ‖∑ i ∈ s, (star (x i) * ksCoeff i) t‖ ≤
      ∑ i ∈ s, ‖x i t‖ * ‖ksCoeff i t‖ := by
    calc ‖∑ i ∈ s, (star (x i) * ksCoeff i) t‖
        ≤ ∑ i ∈ s, ‖(star (x i) * ksCoeff i) t‖ := norm_sum_le _ _
      _ = ∑ i ∈ s, ‖x i t‖ * ‖ksCoeff i t‖ := Finset.sum_congr rfl fun i _ ↦ by
          change ‖star (x i t) * ksCoeff i t‖ = _
          rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖x i t‖) (fun i ↦ ‖ksCoeff i t‖)
  have hks_le : ∑ i ∈ s, ‖ksCoeff i t‖ ^ 2 ≤ 1 / 2 := by
    have h1 := (hasSum_norm_sq_ksCoeff t).summable.sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
    rw [(hasSum_norm_sq_ksCoeff t).tsum_eq] at h1
    exact le_trans h1 (ksWeight_le_half t)
  calc ‖∑ i ∈ s, (star (x i) * ksCoeff i) t‖ ^ 2
      ≤ (∑ i ∈ s, ‖x i t‖ * ‖ksCoeff i t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ ≤ (∑ i ∈ s, ‖x i t‖ ^ 2) * (∑ i ∈ s, ‖ksCoeff i t‖ ^ 2) := hcs
    _ ≤ (∑ i ∈ s, ‖x i t‖ ^ 2) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hks_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = (1 / 2 : ℝ) * ∑ i ∈ s, ‖x i t‖ ^ 2 := mul_comm _ _

private lemma summable_ksCoeff_pair (x : L2C01) :
    Summable (fun i : ℕ ↦ star (x i) * ksCoeff i) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hsum_inner := (hasSum_cstarInner_L2C01 x x).summable
  rw [summable_iff_vanishing_norm] at hsum_inner
  obtain ⟨s₀, hs₀⟩ := hsum_inner (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hle : ‖∑ i ∈ s, star (x i) * ksCoeff i‖ ≤
      Real.sqrt ((1 / 2 : ℝ) * ‖∑ i ∈ s, star (x i) * x i‖) := by
    rw [ContinuousMap.norm_le _ (Real.sqrt_nonneg _)]
    intro t
    refine Real.le_sqrt_of_sq_le (le_trans (norm_finset_sum_ksCoeff_sq_le x s t) ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact le_trans (Complex.re_le_norm _) (ContinuousMap.norm_coe_le_norm _ t)
  have hsq : ‖∑ i ∈ s, star (x i) * ksCoeff i‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖∑ i ∈ s, star (x i) * x i‖ := by
    calc ‖∑ i ∈ s, star (x i) * ksCoeff i‖ ^ 2
        ≤ (Real.sqrt ((1 / 2 : ℝ) * ‖∑ i ∈ s, star (x i) * x i‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = (1 / 2 : ℝ) * ‖∑ i ∈ s, star (x i) * x i‖ :=
          Real.sq_sqrt (mul_nonneg (by norm_num) (norm_nonneg _))
  have h2 := hs₀ s hs
  nlinarith [norm_nonneg (∑ i ∈ s, star (x i) * ksCoeff i),
    norm_nonneg (∑ i ∈ s, star (x i) * x i)]

private lemma ksFunc_pointwise_sq_le (x : L2C01) (t : I01) :
    ‖(∑' i : ℕ, star (x i) * ksCoeff i) t‖ ^ 2 ≤ (1 / 2 : ℝ) * ((cstarInner C01 x x) t).re := by
  have h1 : Tendsto (fun N : ℕ ↦ ‖(∑ i ∈ Finset.range N, star (x i) * ksCoeff i) t‖ ^ 2)
      atTop (𝓝 (‖(∑' i : ℕ, star (x i) * ksCoeff i) t‖ ^ 2)) :=
    ((continuous_norm.pow 2).continuousAt.tendsto).comp
      (((continuous_eval_const t).continuousAt.tendsto).comp
        (summable_ksCoeff_pair x).hasSum.tendsto_sum_nat)
  have h2 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * ((∑ i ∈ Finset.range N, star (x i) * x i) t).re)
      atTop (𝓝 ((1 / 2 : ℝ) * ((cstarInner C01 x x) t).re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      (((continuous_eval_const t).continuousAt.tendsto).comp
        (hasSum_cstarInner_L2C01 x x).tendsto_sum_nat)).const_mul (1 / 2 : ℝ)
  exact le_of_tendsto_of_tendsto h1 h2
    (Eventually.of_forall fun N ↦ norm_finset_sum_ksCoeff_sq_le x (Finset.range N) t)

private lemma ksFunc_raw_norm_le (x : L2C01) :
    ‖∑' i : ℕ, star (x i) * ksCoeff i‖ ≤ (1 / Real.sqrt 2) * ‖x‖ := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro t
  have h1 := ksFunc_pointwise_sq_le x t
  have h2 : ((cstarInner C01 x x) t).re ≤ ‖x‖ ^ 2 := by
    calc ((cstarInner C01 x x) t).re
        ≤ ‖(cstarInner C01 x x) t‖ := Complex.re_le_norm _
      _ ≤ ‖cstarInner C01 x x‖ := ContinuousMap.norm_coe_le_norm _ t
      _ = ‖x‖ ^ 2 := (norm_sq_eq_norm_cstarInner (A := C01) x).symm
  have h3 : ‖(∑' i : ℕ, star (x i) * ksCoeff i) t‖ ^ 2 ≤ ((1 / Real.sqrt 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  nlinarith [norm_nonneg ((∑' i : ℕ, star (x i) * ksCoeff i) t),
    mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2) (norm_nonneg x)]

/-- Explicit Kaad–Skeide / Manuilov functional `ksFunc : DualModule C01 L2C01`, defined by
`ksFunc x = ∑' i, star (x i) * ksCoeff i`. -/
def ksFunc : DualModule C01 L2C01 where
  toContinuousLinearMap :=
    LinearMap.mkContinuous
      { toFun := fun x : L2C01 ↦ ∑' i : ℕ, star (x i) * ksCoeff i
        map_add' := fun x y ↦ by
          have hadd : (fun i : ℕ ↦ star ((x + y) i) * ksCoeff i) =
              fun i ↦ star (x i) * ksCoeff i + star (y i) * ksCoeff i := by
            ext i t; simp [CStarModule.L2.add_apply, add_mul]
          rw [hadd, (summable_ksCoeff_pair x).tsum_add (summable_ksCoeff_pair y)]
        map_smul' := fun c x ↦ by
          have hsmul : (fun i : ℕ ↦ star ((c • x) i) * ksCoeff i) =
              fun i ↦ star c • (star (x i) * ksCoeff i) := by
            ext i t; simp [CStarModule.L2.smul_complex_apply]
          rw [hsmul]
          exact ((summable_ksCoeff_pair x).hasSum.const_smul (star c)).tsum_eq }
      (1 / Real.sqrt 2) ksFunc_raw_norm_le
  map_op_smul' := fun a x ↦ by
    change (∑' i : ℕ, star ((op a • x) i) * ksCoeff i) =
      star a * ∑' i : ℕ, star (x i) * ksCoeff i
    have hmul : (fun i : ℕ ↦ star ((op a • x) i) * ksCoeff i) =
        fun i ↦ star a * (star (x i) * ksCoeff i) := by
      ext i t
      rw [CStarModule.L2.smul_op_apply, op_smul_eq_mul]
      simp [star_mul, mul_assoc]
    rw [hmul]
    exact ((summable_ksCoeff_pair x).hasSum.mul_left (star a)).tsum_eq

lemma ksFunc_apply (x : L2C01) : ksFunc x = ∑' i : ℕ, star (x i) * ksCoeff i := by rfl

/-- Cauchy–Schwarz bound in `C([0, 1], ℂ)`: `ksFunc m * star (ksFunc m) ≤ (1/2) • ⟨m, m⟩`. -/
theorem ksFunc_sq_le_cstarInner (m : L2C01) :
    ksFunc m * star (ksFunc m) ≤ (1 / 2 : ℝ) • cstarInner C01 m m := by
  rw [ContinuousMap.le_def]
  intro t
  have hpos : (0 : ℂ) ≤ cstarInner C01 m m t :=
    (ContinuousMap.le_def.mp (cstarInner_self_nonneg (A := C01) m)) t
  have him : ((cstarInner C01 m m) t).im = 0 := (Complex.le_def.mp hpos).2.symm
  change ksFunc m t * star (ksFunc m t) ≤ (1 / 2 : ℝ) • cstarInner C01 m m t
  rw [mul_star_self_complex, Complex.le_def, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by simpa [ksFunc_apply, Complex.real_smul] using ksFunc_pointwise_sq_le m t,
         by simp [Complex.real_smul, him]⟩

/-- Norm bound `‖ksFunc‖ ≤ 1 / √2`. -/
theorem ksFunc_norm_le : ‖ksFunc‖ ≤ 1 / Real.sqrt 2 :=
  (DualModule.norm_le_iff (by positivity)).mpr ksFunc_raw_norm_le

/-- Strict contraction property `‖ksFunc‖ < 1`. -/
theorem ksFunc_norm_lt_one : ‖ksFunc‖ < 1 := by
  refine lt_of_le_of_lt ksFunc_norm_le ?_
  rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num)), Real.lt_sqrt (by norm_num)]
  norm_num

/-- Explicit unit witness `ksFunc (single 0 2) = 1`. -/
theorem ksFunc_unit_witness :
    ksFunc (CStarModule.L2.single (A := C01ᵐᵒᵖ) 0 (ContinuousMap.const I01 (2 : ℂ))) = 1 := by
  rw [ksFunc_apply, tsum_eq_single 0 fun i hi ↦ by
    rw [CStarModule.L2.single_apply_of_ne hi, star_zero, zero_mul],
    CStarModule.L2.single_apply_self]
  ext t; simp

/-- The Kaad–Skeide property: if `op a • ksFunc = DualModule.embed m` for `a ∈ C([0, 1], ℂ)` and
`m ∈ ℓ²(C([0, 1], ℂ))`, then `a = 0`. -/
theorem ksFunc_eq_embed_imp_zero (a : C01) (m : L2C01)
    (h : op a • ksFunc = DualModule.embed m) : a = 0 := by
  have hmi : ∀ i : ℕ, m i = ksCoeff i * a := fun i ↦ by
    have hi := congrArg (fun f : DualModule C01 L2C01 ↦
      f (CStarModule.L2.single (A := C01ᵐᵒᵖ) i (1 : C01))) h
    have hlhs : (op a • ksFunc) (CStarModule.L2.single (A := C01ᵐᵒᵖ) i (1 : C01)) =
        ksCoeff i * a := by
      rw [DualModule.op_smul_apply, ksFunc_apply, tsum_eq_single i fun j hj ↦ by
        rw [CStarModule.L2.single_apply_of_ne hj, star_zero, zero_mul],
        CStarModule.L2.single_apply_self, star_one, one_mul]
    have hrhs : DualModule.embed m (CStarModule.L2.single (A := C01ᵐᵒᵖ) i (1 : C01)) = m i := by
      rw [DualModule.embed_apply, cstarInner_def, CStarModule.L2.inner_single_left,
        CStarModule.unop_inner_mulOpposite, star_one, one_mul]
    rw [hlhs, hrhs] at hi
    exact hi.symm
  set g : C01 := cstarInner C01 m m
  have hg_re : ∀ t : I01, (g t).re = ksWeight t * ‖a t‖ ^ 2 := fun t ↦ by
    have hsum1 : HasSum (fun i : ℕ ↦ ((star (m i) * m i) t).re) (g t).re :=
      ((hasSum_cstarInner_L2C01 m m).map (evalAddHom t) (continuous_eval_const t)).map
        Complex.reAddGroupHom Complex.continuous_re
    have hfun : (fun i : ℕ ↦ ((star (m i) * m i) t).re) =
        fun i ↦ ‖ksCoeff i t‖ ^ 2 * ‖a t‖ ^ 2 := funext fun i ↦ by
      rw [hmi i]
      change (star (ksCoeff i t * a t) * (ksCoeff i t * a t)).re = _
      rw [star_mul_self_complex, Complex.ofReal_re, norm_mul, mul_pow]
    rw [hfun] at hsum1
    exact hsum1.unique ((hasSum_norm_sq_ksCoeff t).mul_right (‖a t‖ ^ 2))
  by_contra ha0
  have hex : ∃ t₀ : I01, a t₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact ha0 (by ext t; exact hall t)
  obtain ⟨t₀, ht₀⟩ := hex
  have hpos_a : 0 < ‖a t₀‖ := norm_pos_iff.mpr ht₀
  obtain ⟨δ, hδ, hclose_a⟩ := Metric.continuousAt_iff.mp (a.continuous.continuousAt)
    (‖a t₀‖ / 2) (by linarith)
  set u : ℝ := max 0 ((t₀ : ℝ) - δ / 2) with hu_def
  set v : ℝ := min 1 ((t₀ : ℝ) + δ / 2) with hv_def
  have huv : u < v := by
    have ht0 : 0 ≤ (t₀ : ℝ) := t₀.2.1
    have ht1 : (t₀ : ℝ) ≤ 1 := t₀.2.2
    rw [hu_def, hv_def, max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨n, hnu, hnv⟩ := exists_dyadicRat_between (le_max_left _ _) huv (min_le_left _ _)
  set q : I01 := dyadicI01 n
  have ha_nz_on : ∀ t : I01, u < (t : ℝ) → (t : ℝ) < v → a t ≠ 0 := fun t htu htv hat0 ↦ by
    have hdist : dist t t₀ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) ((t₀ : ℝ) - δ / 2)],
             by linarith [min_le_right (1 : ℝ) ((t₀ : ℝ) + δ / 2)]⟩
    have hlt := hclose_a hdist
    rw [hat0, dist_zero_left] at hlt
    linarith
  have hcont_w : ContinuousAt ksWeight q := by
    have hcont_quot : ContinuousAt (fun t : I01 ↦ (g t).re / ‖a t‖ ^ 2) q :=
      (Complex.continuous_re.comp g.continuous).continuousAt.div
        ((continuous_norm.comp a.continuous).pow 2).continuousAt
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha_nz_on q hnu hnv)))
    refine hcont_quot.congr ?_
    have hopen : IsOpen {t : I01 | u < (t : ℝ) ∧ (t : ℝ) < v} :=
      (isOpen_lt continuous_const continuous_subtype_val).inter
        (isOpen_lt continuous_subtype_val continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hnu, hnv⟩] with t ht
    rw [hg_re t,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (ha_nz_on t ht.1 ht.2)))]
  set ε : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
  obtain ⟨η, hη, hclose_w⟩ := Metric.continuousAt_iff.mp hcont_w ε (by positivity)
  set t₁_val : ℝ := ((q : ℝ) + min 1 ((q : ℝ) + η)) / 2 with ht₁_def
  have hq_lt_t₁ : (q : ℝ) < t₁_val := by
    have : (q : ℝ) < min 1 ((q : ℝ) + η) := lt_min (dyadicRat_lt_one n) (by linarith)
    linarith
  set t₁ : I01 := ⟨t₁_val, le_trans q.2.1 (le_of_lt hq_lt_t₁),
    by linarith [min_le_left (1 : ℝ) ((q : ℝ) + η), dyadicRat_lt_one n]⟩
  have hdist_t₁ : dist t₁ q < η := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hq_lt_t₁)]
    linarith [min_le_right (1 : ℝ) ((q : ℝ) + η)]
  have hlt_ε : ksWeight t₁ - ksWeight q < ε :=
    lt_of_le_of_lt (le_abs_self _) (by simpa [Real.dist_eq] using hclose_w hdist_t₁)
  have hge_ε : ε ≤ ksWeight t₁ - ksWeight q := by
    have hdiff : ksWeight t₁ - ksWeight q = (1 / 4 : ℝ) * ∑' k : ℕ,
        ((1 / 2 : ℝ) ^ (k + 1) * (if dyadicRat k < (t₁ : ℝ) then (1 : ℝ) else 0) -
         (1 / 2 : ℝ) ^ (k + 1) * (if dyadicRat k < (q : ℝ) then (1 : ℝ) else 0)) := by
      unfold ksWeight
      have hfactor :
          (1 / 4 + (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
            if dyadicRat k < (t₁ : ℝ) then (1 : ℝ) else 0) -
          (1 / 4 + (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
            if dyadicRat k < (q : ℝ) then (1 : ℝ) else 0) =
          (1 / 4 : ℝ) * ((∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
            if dyadicRat k < (t₁ : ℝ) then (1 : ℝ) else 0) -
          (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) *
            if dyadicRat k < (q : ℝ) then (1 : ℝ) else 0)) := by ring
      rw [hfactor, ← (summable_ksWeight_term t₁).tsum_sub (summable_ksWeight_term q)]
    rw [hdiff]
    have hterm_nonneg : ∀ k : ℕ,
        0 ≤ (1 / 2 : ℝ) ^ (k + 1) * (if dyadicRat k < (t₁ : ℝ) then (1 : ℝ) else 0) -
            (1 / 2 : ℝ) ^ (k + 1) * (if dyadicRat k < (q : ℝ) then (1 : ℝ) else 0) := fun k ↦ by
      by_cases hq' : dyadicRat k < (q : ℝ)
      · have ht' : dyadicRat k < (t₁ : ℝ) := lt_trans hq' hq_lt_t₁
        simp [hq', ht']
      · by_cases ht' : dyadicRat k < (t₁ : ℝ)
        · simp [hq', ht']
        · simp [hq', ht']
    have hsingle := ((summable_ksWeight_term t₁).sub (summable_ksWeight_term q)).le_tsum n
      (fun k _ ↦ hterm_nonneg k)
    have hn_val :
        (1 / 2 : ℝ) ^ (n + 1) * (if dyadicRat n < (t₁ : ℝ) then (1 : ℝ) else 0) -
        (1 / 2 : ℝ) ^ (n + 1) * (if dyadicRat n < (q : ℝ) then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) ^ (n + 1) := by
      have h1 : dyadicRat n < (t₁ : ℝ) := hq_lt_t₁
      have h2 : ¬ dyadicRat n < (q : ℝ) := lt_irrefl _
      simp [h1, h2]
    rw [hn_val] at hsingle
    exact mul_le_mul_of_nonneg_left hsingle (by norm_num)
  linarith

end KaadSkeideFunctional

/-! ### Section 5: Twisted Direct Sum `TwistedSum`, Non-Transitivity of `(m3)`, and Theorem 4.1 -/

section TwistedDirectSum

/-- The twisted direct sum `N = ℓ²(C([0, 1], ℂ)) ⊕ C([0, 1], ℂ)` equipped with the $C([0, 1], ℂ)$-
valued inner product induced by `ksFunc`. -/
@[ext]
structure TwistedSum where
  /-- Component in `M = ℓ²(C([0, 1], ℂ))`. -/
  m : L2C01
  /-- Component in `A = C([0, 1], ℂ)`. -/
  a : C01

instance TwistedSum.instAddCommGroup : AddCommGroup TwistedSum where
  zero := ⟨0, 0⟩
  add x y := ⟨x.m + y.m, x.a + y.a⟩
  neg x := ⟨-x.m, -x.a⟩
  sub x y := ⟨x.m - y.m, x.a - y.a⟩
  nsmul n x := ⟨n • x.m, n • x.a⟩
  zsmul n x := ⟨n • x.m, n • x.a⟩
  add_assoc _ _ _ := TwistedSum.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := TwistedSum.ext (zero_add _) (zero_add _)
  add_zero _ := TwistedSum.ext (add_zero _) (add_zero _)
  nsmul_zero _ := TwistedSum.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := TwistedSum.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := TwistedSum.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := TwistedSum.ext (SubNegMonoid.zsmul_succ' n x.m)
    (SubNegMonoid.zsmul_succ' n x.a)
  zsmul_neg' n x := TwistedSum.ext (SubNegMonoid.zsmul_neg' n x.m)
    (SubNegMonoid.zsmul_neg' n x.a)
  neg_add_cancel _ := TwistedSum.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := TwistedSum.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := TwistedSum.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance TwistedSum.instModuleComplex : Module ℂ TwistedSum where
  smul c x := ⟨c • x.m, c • x.a⟩
  one_smul _ := TwistedSum.ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := TwistedSum.ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := TwistedSum.ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := TwistedSum.ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := TwistedSum.ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := TwistedSum.ext (zero_smul _ _) (zero_smul _ _)

instance TwistedSum.instSMulOp : SMul C01ᵐᵒᵖ TwistedSum where
  smul b x := ⟨b • x.m, x.a * unop b⟩

@[simp] lemma TwistedSum.zero_m : (0 : TwistedSum).m = 0 := by rfl
@[simp] lemma TwistedSum.zero_a : (0 : TwistedSum).a = 0 := by rfl
@[simp] lemma TwistedSum.add_m (x y : TwistedSum) : (x + y).m = x.m + y.m := by rfl
@[simp] lemma TwistedSum.add_a (x y : TwistedSum) : (x + y).a = x.a + y.a := by rfl
@[simp] lemma TwistedSum.neg_m (x : TwistedSum) : (-x).m = -x.m := by rfl
@[simp] lemma TwistedSum.neg_a (x : TwistedSum) : (-x).a = -x.a := by rfl
@[simp] lemma TwistedSum.sub_m (x y : TwistedSum) : (x - y).m = x.m - y.m := by rfl
@[simp] lemma TwistedSum.sub_a (x y : TwistedSum) : (x - y).a = x.a - y.a := by rfl
@[simp] lemma TwistedSum.smul_m (c : ℂ) (x : TwistedSum) : (c • x).m = c • x.m := by rfl
@[simp] lemma TwistedSum.smul_a (c : ℂ) (x : TwistedSum) : (c • x).a = c • x.a := by rfl
@[simp] lemma TwistedSum.op_smul_m (b : C01) (x : TwistedSum) :
    (op b • x).m = op b • x.m := by rfl
@[simp] lemma TwistedSum.op_smul_a (b : C01) (x : TwistedSum) :
    (op b • x).a = x.a * b := by rfl

/-- The $C([0, 1], ℂ)$-valued sesquilinear form on `TwistedSum`:
`⟨(m, a), (m', a')⟩_N = ⟨m, m'⟩ + a* f(m')* + f(m) a' + a* a'`. -/
def twistedInner (x y : TwistedSum) : C01 :=
  cstarInner C01 x.m y.m + star x.a * star (ksFunc y.m) + ksFunc x.m * y.a + star x.a * y.a

instance TwistedSum.instInner : Inner C01ᵐᵒᵖ TwistedSum where
  inner x y := op (twistedInner x y)

instance TwistedSum.instNorm : Norm TwistedSum where
  norm x := Real.sqrt ‖twistedInner x x‖

lemma twistedInner_eq_cstarInner (x y : TwistedSum) :
    twistedInner x y = unop (inner C01ᵐᵒᵖ x y) := by rfl

lemma twistedInner_add_right (x y z : TwistedSum) :
    twistedInner x (y + z) = twistedInner x y + twistedInner x z := by
  simp only [twistedInner, TwistedSum.add_m, TwistedSum.add_a, cstarInner_add_right,
    DualModule.map_add, star_add, mul_add]
  abel

lemma twistedInner_smul_right_complex (c : ℂ) (x y : TwistedSum) :
    twistedInner x (c • y) = c • twistedInner x y := by
  simp only [twistedInner, TwistedSum.smul_m, TwistedSum.smul_a, cstarInner_smul_right_complex,
    DualModule.map_smul_complex, star_smul, star_star, mul_smul_comm, smul_add]

lemma twistedInner_op_smul_right (b : C01) (x y : TwistedSum) :
    twistedInner x (op b • y) = twistedInner x y * b := by
  simp only [twistedInner, TwistedSum.op_smul_m, TwistedSum.op_smul_a, cstarInner_op_smul_right,
    DualModule.map_op_smul, star_mul, star_star, add_mul, mul_assoc]

lemma star_twistedInner (x y : TwistedSum) :
    star (twistedInner x y) = twistedInner y x := by
  simp only [twistedInner, star_add, star_cstarInner, star_mul, star_star]
  abel

private lemma twistedInner_self_decomp (x : TwistedSum) :
    twistedInner x x =
      (cstarInner C01 x.m x.m - ksFunc x.m * star (ksFunc x.m)) +
        star (x.a + star (ksFunc x.m)) * (x.a + star (ksFunc x.m)) := by
  simp only [twistedInner, star_add, star_star, mul_add, add_mul]
  abel

/-- First algebraic lower bound: `(1/2) • ⟨m, m⟩ ≤ ⟨(m, a), (m, a)⟩_N`. -/
theorem half_cstarInner_le_twistedInner (x : TwistedSum) :
    (1 / 2 : ℝ) • cstarInner C01 x.m x.m ≤ twistedInner x x := by
  rw [twistedInner_self_decomp]
  have h1 : (1 / 2 : ℝ) • cstarInner C01 x.m x.m ≤
      cstarInner C01 x.m x.m - ksFunc x.m * star (ksFunc x.m) := by
    rw [ContinuousMap.le_def]; intro t
    have hle := Complex.le_def.mp ((ContinuousMap.le_def.mp (ksFunc_sq_le_cstarInner x.m)) t)
    have hpos := Complex.le_def.mp
      ((ContinuousMap.le_def.mp (cstarInner_self_nonneg (A := C01) x.m)) t)
    change (1 / 2 : ℝ) • cstarInner C01 x.m x.m t ≤
      cstarInner C01 x.m x.m t - (ksFunc x.m * star (ksFunc x.m)) t
    rw [Complex.le_def]
    simp only [ContinuousMap.smul_apply, ContinuousMap.zero_apply, Complex.zero_re, Complex.zero_im,
      Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hle hpos ⊢
    exact ⟨by linarith, by linarith⟩
  have h2 := nonneg_star_mul_self_C01 (x.a + star (ksFunc x.m))
  have hadd := add_le_add h1 h2
  simpa using hadd

/-- Second algebraic lower bound: `(a + f(m)*)* (a + f(m)*) ≤ ⟨(m, a), (m, a)⟩_N`. -/
theorem shift_sq_le_twistedInner (x : TwistedSum) :
    star (x.a + star (ksFunc x.m)) * (x.a + star (ksFunc x.m)) ≤ twistedInner x x := by
  rw [twistedInner_self_decomp]
  have h1 : (0 : C01) ≤ cstarInner C01 x.m x.m - ksFunc x.m * star (ksFunc x.m) := by
    rw [ContinuousMap.le_def]; intro t
    have hle := Complex.le_def.mp ((ContinuousMap.le_def.mp (ksFunc_sq_le_cstarInner x.m)) t)
    have hpos := Complex.le_def.mp
      ((ContinuousMap.le_def.mp (cstarInner_self_nonneg (A := C01) x.m)) t)
    change (0 : ℂ) ≤ cstarInner C01 x.m x.m t - (ksFunc x.m * star (ksFunc x.m)) t
    rw [Complex.le_def]
    simp only [ContinuousMap.smul_apply, ContinuousMap.zero_apply, Complex.zero_re, Complex.zero_im,
      Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hle hpos ⊢
    exact ⟨by linarith, by linarith⟩
  have hadd := add_le_add_right h1 (star (x.a + star (ksFunc x.m)) * (x.a + star (ksFunc x.m)))
  simpa using hadd

lemma twistedInner_self_nonneg (x : TwistedSum) : 0 ≤ twistedInner x x :=
  le_trans (nonneg_smul_of_nonneg_C01 (by norm_num) (cstarInner_self_nonneg (A := C01) x.m))
    (half_cstarInner_le_twistedInner x)

lemma twistedInner_self_eq_zero (x : TwistedSum) : twistedInner x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hhalf0 : (1 / 2 : ℝ) • cstarInner C01 x.m x.m = 0 :=
      le_antisymm (h ▸ half_cstarInner_le_twistedInner x)
        (nonneg_smul_of_nonneg_C01 (by norm_num) (cstarInner_self_nonneg (A := C01) x.m))
    have hm_inner : cstarInner C01 x.m x.m = 0 := by
      simpa [smul_smul] using congrArg (fun f : C01 ↦ (2 : ℝ) • f) hhalf0
    have hm0 : x.m = 0 := (cstarInner_self_eq_zero x.m).mp hm_inner
    have ha_sq : star x.a * x.a = 0 := by
      have h2 := shift_sq_le_twistedInner x
      rw [h, hm0, DualModule.map_zero, star_zero, add_zero] at h2
      exact le_antisymm h2 (nonneg_star_mul_self_C01 x.a)
    have ha0 : x.a = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp <| by
      rw [← CStarRing.norm_star_mul_self, ha_sq, norm_zero])
    exact TwistedSum.ext (by rw [hm0, TwistedSum.zero_m]) (by rw [ha0, TwistedSum.zero_a])
  · rintro rfl; simp [twistedInner]

instance TwistedSum.instCStarModule : CStarModule C01ᵐᵒᵖ TwistedSum where
  inner_add_right := fun {x y z} ↦ congrArg op (twistedInner_add_right x y z)
  inner_self_nonneg := fun {x} ↦ MulOpposite.op_nonneg.mpr (twistedInner_self_nonneg x)
  inner_self := fun {x} ↦ by
    change op (twistedInner x x) = 0 ↔ x = 0
    rw [← op_zero, MulOpposite.op_inj, twistedInner_self_eq_zero]
  inner_op_smul_right := fun {b x y} ↦ by
    change op (twistedInner x (b • y)) = b * op (twistedInner x y)
    have hb : b = op (unop b) := rfl
    rw [hb, twistedInner_op_smul_right, op_mul]
  inner_smul_right_complex := fun {c x y} ↦ congrArg op (twistedInner_smul_right_complex c x y)
  star_inner x y := by
    change star (op (twistedInner x y)) = op (twistedInner y x)
    rw [← op_star, star_twistedInner]
  norm_eq_sqrt_norm_inner_self x := by
    change Real.sqrt ‖twistedInner x x‖ = Real.sqrt ‖op (twistedInner x x)‖
    rw [MulOpposite.norm_op]

instance TwistedSum.instNormedAddCommGroup : NormedAddCommGroup TwistedSum :=
  NormedAddCommGroup.ofCore (CStarModule.normedSpaceCore C01ᵐᵒᵖ)

instance TwistedSum.instNormedSpaceComplex : NormedSpace ℂ TwistedSum :=
  NormedSpace.ofCore (CStarModule.normedSpaceCore C01ᵐᵒᵖ)

lemma cstarInner_twistedSum (x y : TwistedSum) : cstarInner C01 x y = twistedInner x y := by
  rw [cstarInner_def, twistedInner_eq_cstarInner]

lemma TwistedSum.norm_m_le (x : TwistedSum) : ‖x.m‖ ≤ Real.sqrt 2 * ‖x‖ := by
  have h1 := norm_le_norm_of_nonneg_le_C01
    (nonneg_smul_of_nonneg_C01 (by norm_num) (cstarInner_self_nonneg (A := C01) x.m))
    (half_cstarInner_le_twistedInner x)
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← norm_sq_eq_norm_cstarInner (A := C01)] at h1
  have h2 : ‖x‖ ^ 2 = ‖twistedInner x x‖ := by
    rw [norm_sq_eq_norm_cstarInner (A := C01), cstarInner_twistedSum]
  have h3 : ‖x.m‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h2]; linarith
  nlinarith [norm_nonneg x.m, mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg x)]

lemma TwistedSum.norm_a_le (x : TwistedSum) : ‖x.a‖ ≤ 2 * ‖x‖ := by
  have h1 := norm_le_norm_of_nonneg_le_C01
    (nonneg_star_mul_self_C01 (x.a + star (ksFunc x.m))) (shift_sq_le_twistedInner x)
  rw [CStarRing.norm_star_mul_self, ← sq] at h1
  have h2 : ‖x‖ ^ 2 = ‖twistedInner x x‖ := by
    rw [norm_sq_eq_norm_cstarInner (A := C01), cstarInner_twistedSum]
  rw [← h2] at h1
  have hshift : ‖x.a + star (ksFunc x.m)‖ ≤ ‖x‖ := by
    nlinarith [norm_nonneg (x.a + star (ksFunc x.m)), norm_nonneg x]
  have hks : ‖star (ksFunc x.m)‖ ≤ ‖x‖ := by
    rw [norm_star]
    calc ‖ksFunc x.m‖ ≤ (1 / Real.sqrt 2) * ‖x.m‖ := ksFunc_raw_norm_le x.m
      _ ≤ (1 / Real.sqrt 2) * (Real.sqrt 2 * ‖x‖) :=
          mul_le_mul_of_nonneg_left (TwistedSum.norm_m_le x) (by positivity)
      _ = ‖x‖ := by
          have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
          field_simp [hne]
  calc ‖x.a‖ = ‖(x.a + star (ksFunc x.m)) - star (ksFunc x.m)‖ := by abel_nf
    _ ≤ ‖x.a + star (ksFunc x.m)‖ + ‖star (ksFunc x.m)‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖x‖ := add_le_add hshift hks
    _ = 2 * ‖x‖ := by ring

lemma TwistedSum.norm_le_add (x : TwistedSum) : ‖x‖ ≤ ‖x.m‖ + ‖x.a‖ := by
  have h2 : ‖x‖ ^ 2 = ‖twistedInner x x‖ := by
    rw [norm_sq_eq_norm_cstarInner (A := C01), cstarInner_twistedSum]
  have hks : ‖ksFunc x.m‖ ≤ ‖x.m‖ :=
    le_trans (ksFunc.norm_apply_le x.m)
      (mul_le_of_le_one_left (norm_nonneg _) (le_of_lt ksFunc_norm_lt_one))
  have h3 : ‖twistedInner x x‖ ≤ (‖x.m‖ + ‖x.a‖) ^ 2 := by
    unfold twistedInner
    have htri : ‖cstarInner C01 x.m x.m + star x.a * star (ksFunc x.m) +
        ksFunc x.m * x.a + star x.a * x.a‖ ≤
        ‖cstarInner C01 x.m x.m‖ + ‖star x.a * star (ksFunc x.m)‖ +
        ‖ksFunc x.m * x.a‖ + ‖star x.a * x.a‖ := by
      have h1 := norm_add_le (cstarInner C01 x.m x.m + star x.a * star (ksFunc x.m) +
        ksFunc x.m * x.a) (star x.a * x.a)
      have h2' := norm_add_le (cstarInner C01 x.m x.m + star x.a * star (ksFunc x.m))
        (ksFunc x.m * x.a)
      have h3' := norm_add_le (cstarInner C01 x.m x.m) (star x.a * star (ksFunc x.m))
      linarith
    have hm1 := norm_mul_le (star x.a) (star (ksFunc x.m))
    have hm2 := norm_mul_le (ksFunc x.m) x.a
    have hm3 := norm_mul_le (star x.a) x.a
    rw [norm_star, norm_star] at hm1
    rw [norm_star] at hm3
    rw [← norm_sq_eq_norm_cstarInner (A := C01)] at htri
    nlinarith [norm_nonneg x.a]
  nlinarith [norm_nonneg x, norm_nonneg x.m, norm_nonneg x.a]

/-- Completeness of `TwistedSum` with respect to the twisted Hilbert $C^*$-module norm. -/
instance TwistedSum.instCompleteSpace : CompleteSpace TwistedSum := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hum : CauchySeq (fun i ↦ (u i).m) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / (Real.sqrt 2 + 1)) (div_pos hε (by positivity))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    simp only [dist_eq_norm] at hN ⊢
    rw [← TwistedSum.sub_m]
    calc ‖(u i - u j).m‖ ≤ Real.sqrt 2 * ‖u i - u j‖ := TwistedSum.norm_m_le _
      _ ≤ (Real.sqrt 2 + 1) * ‖u i - u j‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (Real.sqrt 2 + 1) * (ε / (Real.sqrt 2 + 1)) :=
          mul_lt_mul_of_pos_left (hN i hi j hj) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hua : CauchySeq (fun i ↦ (u i).a) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / 2) (by positivity)
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    simp only [dist_eq_norm] at hN ⊢
    rw [← TwistedSum.sub_a]
    calc ‖(u i - u j).a‖ ≤ 2 * ‖u i - u j‖ := TwistedSum.norm_a_le _
      _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left (hN i hi j hj) (by norm_num)
      _ = ε := by ring
  obtain ⟨m₀, hm₀⟩ := cauchySeq_tendsto_of_complete hum
  obtain ⟨a₀, ha₀⟩ := cauchySeq_tendsto_of_complete hua
  refine ⟨⟨m₀, a₀⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hm₀ ha₀ ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hm₀ (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := ha₀ (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun i hi ↦ ?_⟩
  simp only [dist_eq_norm] at hN₁ hN₂ ⊢
  calc ‖u i - ⟨m₀, a₀⟩‖ ≤ ‖(u i - ⟨m₀, a₀⟩).m‖ + ‖(u i - ⟨m₀, a₀⟩).a‖ := TwistedSum.norm_le_add _
    _ = ‖(u i).m - m₀‖ + ‖(u i).a - a₀‖ := by rw [TwistedSum.sub_m, TwistedSum.sub_a]
    _ < ε / 2 + ε / 2 := add_lt_add (hN₁ i (le_of_max_le_left hi)) (hN₂ i (le_of_max_le_right hi))
    _ = ε := by ring

/-- The canonical copy `M = {(m, 0) | m ∈ ℓ²(C([0, 1], ℂ))}` inside `TwistedSum`. -/
def M_sub : CStarSubmodule C01 TwistedSum where
  toSubmodule :=
    { carrier := {x : TwistedSum | x.a = 0}
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢; simp [hx, hy]
      zero_mem' := by simp
      smul_mem' := fun c {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢; simp [hx] }
  op_smul_mem' := fun {x} hx b ↦ by
    change x.a = 0 at hx
    change (op b • x).a = 0
    rw [TwistedSum.op_smul_a, hx, zero_mul]

@[simp]
lemma mem_M_sub {x : TwistedSum} : x ∈ M_sub ↔ x.a = 0 := by rfl

/-- The kernel submodule `K_in_M = {m ∈ ℓ²(C([0, 1], ℂ)) | ksFunc m = 0}`. -/
def K_in_M : CStarSubmodule C01 L2C01 where
  toSubmodule :=
    { carrier := {m : L2C01 | ksFunc m = 0}
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢; simp [hx, hy]
      zero_mem' := by simp
      smul_mem' := fun c {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢; simp [hx] }
  op_smul_mem' := fun {x} hx a ↦ by
    change ksFunc x = 0 at hx
    change ksFunc (op a • x) = 0
    rw [ksFunc.map_op_smul, hx, mul_zero]

@[simp]
lemma mem_K_in_M {m : L2C01} : m ∈ K_in_M ↔ ksFunc m = 0 := by rfl

/-- The submodule `K_sub = {(m, 0) ∈ TwistedSum | ksFunc m = 0}` inside `M_sub ⊆ TwistedSum`. -/
def K_sub : CStarSubmodule C01 TwistedSum where
  toSubmodule :=
    { carrier := {x : TwistedSum | x.a = 0 ∧ ksFunc x.m = 0}
      add_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        exact ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      zero_mem' := ⟨by simp, by simp⟩
      smul_mem' := fun c {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        exact ⟨by simp [hx.1], by simp [hx.2]⟩ }
  op_smul_mem' := fun {x} hx b ↦ by
    change x.a = 0 ∧ ksFunc x.m = 0 at hx
    exact ⟨by rw [TwistedSum.op_smul_a, hx.1, zero_mul],
           by rw [TwistedSum.op_smul_m, ksFunc.map_op_smul, hx.2, mul_zero]⟩

@[simp]
lemma mem_K_sub {x : TwistedSum} : x ∈ K_sub ↔ x.a = 0 ∧ ksFunc x.m = 0 := by rfl

private lemma continuous_twistedSum_m : Continuous (fun x : TwistedSum ↦ x.m) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / (Real.sqrt 2 + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  rw [← TwistedSum.sub_m]
  calc ‖(y - x).m‖ ≤ Real.sqrt 2 * ‖y - x‖ := TwistedSum.norm_m_le (y - x)
    _ ≤ (Real.sqrt 2 + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (Real.sqrt 2 + 1) * (ε / (Real.sqrt 2 + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma continuous_twistedSum_a : Continuous (fun x : TwistedSum ↦ x.a) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / 2, by positivity, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  rw [← TwistedSum.sub_a]
  calc ‖(y - x).a‖ ≤ 2 * ‖y - x‖ := TwistedSum.norm_a_le (y - x)
    _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hy (by norm_num)
    _ = ε := by ring

lemma isClosed_M_sub : IsClosed ((M_sub : CStarSubmodule C01 TwistedSum) : Set TwistedSum) := by
  have hEq : ((M_sub : CStarSubmodule C01 TwistedSum) : Set TwistedSum) =
      {x : TwistedSum | x.a = 0} := by
    ext x; exact mem_M_sub
  rw [hEq]
  exact isClosed_eq continuous_twistedSum_a continuous_const

lemma isClosed_K_in_M : IsClosed ((K_in_M : CStarSubmodule C01 L2C01) : Set L2C01) := by
  have hEq : ((K_in_M : CStarSubmodule C01 L2C01) : Set L2C01) = {m : L2C01 | ksFunc m = 0} := by
    ext m; exact mem_K_in_M
  rw [hEq]
  exact isClosed_eq ksFunc.continuous continuous_const

lemma isClosed_K_sub : IsClosed ((K_sub : CStarSubmodule C01 TwistedSum) : Set TwistedSum) := by
  have hEq : ((K_sub : CStarSubmodule C01 TwistedSum) : Set TwistedSum) =
      ((M_sub : CStarSubmodule C01 TwistedSum) : Set TwistedSum) ∩
        {x : TwistedSum | ksFunc x.m = 0} := by
    ext x; simp [mem_K_sub, mem_M_sub]
  rw [hEq]
  exact isClosed_M_sub.inter (isClosed_eq (ksFunc.continuous.comp continuous_twistedSum_m)
    continuous_const)

/-- `M_sub` is thick in `TwistedSum`. -/
theorem isThick_M_in_N : IsThickSubmodule M_sub := by
  rw [isThickSubmodule_iff]
  intro x hx
  have hfunc : op x.a • ksFunc = DualModule.embed (-x.m) := by
    apply DualModule.ext
    intro m
    have h1 : cstarInner C01 ⟨m, 0⟩ x = 0 := by
      rw [← star_cstarInner, hx ⟨m, 0⟩ (mem_M_sub.mpr rfl), star_zero]
    have h2 : cstarInner C01 ⟨m, 0⟩ x = cstarInner C01 m x.m + ksFunc m * x.a := by
      rw [cstarInner_twistedSum]; simp [twistedInner]
    rw [h2] at h1
    rw [DualModule.op_smul_apply, DualModule.embed_apply, cstarInner_neg_right]
    exact eq_neg_of_add_eq_zero_right h1
  have ha0 : x.a = 0 := ksFunc_eq_embed_imp_zero x.a (-x.m) hfunc
  rw [ha0, DualModule.zero_op_smul] at hfunc
  have hm0 : -x.m = 0 := DualModule.embed_injective (hfunc.symm.trans DualModule.embed_zero.symm)
  exact TwistedSum.ext (by rw [neg_eq_zero.mp hm0, TwistedSum.zero_m])
    (by rw [ha0, TwistedSum.zero_a])

/-- `K_in_M = ker(ksFunc)` is thick in `ℓ²(C([0, 1], ℂ))`. -/
theorem isThick_K_in_M : IsThickSubmodule K_in_M := by
  rw [isThickSubmodule_iff]
  intro m hm
  set m₀ : L2C01 := CStarModule.L2.single (A := C01ᵐᵒᵖ) 0 (ContinuousMap.const I01 (2 : ℂ))
  have hm₀ : ksFunc m₀ = 1 := ksFunc_unit_witness
  set b : C01 := cstarInner C01 m₀ m
  have hfunc : op b • ksFunc = DualModule.embed m := by
    apply DualModule.ext
    intro x
    set c : C01 := star (ksFunc x)
    set k : L2C01 := x - op c • m₀
    have hk_mem : k ∈ K_in_M := by
      rw [mem_K_in_M]
      change ksFunc (x - op c • m₀) = 0
      rw [DualModule.map_sub, DualModule.map_op_smul, hm₀, mul_one, star_star, sub_self]
    have hkm : cstarInner C01 k m = 0 := by
      rw [← star_cstarInner, hm k hk_mem, star_zero]
    have hx_eq : x = op c • m₀ + k := by simp [k]
    rw [hx_eq, DualModule.op_smul_apply, DualModule.map_add, DualModule.map_op_smul, hm₀,
      mul_one, mem_K_in_M.mp hk_mem, add_zero, DualModule.embed_apply, cstarInner_add_left,
      cstarInner_op_smul_left, hkm, add_zero]
  have hb0 : b = 0 := ksFunc_eq_embed_imp_zero b m hfunc
  rw [hb0, DualModule.zero_op_smul] at hfunc
  exact DualModule.embed_injective (hfunc.symm.trans DualModule.embed_zero.symm)

/-- Viewed inside `M_sub`, the submodule `K_sub` is thick in `M_sub`. -/
theorem isThick_K_in_M_sub : IsThickSubmodule (CStarSubmodule.comapSubtype K_sub M_sub) := by
  rw [isThickSubmodule_iff]
  intro x hx
  have hm_orth : ∀ k ∈ K_in_M, cstarInner C01 x.1.m k = 0 := fun k hk ↦ by
    have hkm : (⟨k, 0⟩ : TwistedSum) ∈ M_sub := mem_M_sub.mpr rfl
    have hmem : (⟨⟨k, 0⟩, hkm⟩ : M_sub) ∈ CStarSubmodule.comapSubtype K_sub M_sub := by
      rw [CStarSubmodule.mem_comapSubtype, mem_K_sub]
      exact ⟨rfl, mem_K_in_M.mp hk⟩
    have h0 := hx ⟨⟨k, 0⟩, hkm⟩ hmem
    have hxa : x.1.a = 0 := mem_M_sub.mp x.2
    have hEq : cstarInner C01 x ⟨⟨k, 0⟩, hkm⟩ = cstarInner C01 x.1.m k := by
      rw [cstarInner_def, CStarSubmodule.inner_coe, ← cstarInner_def, cstarInner_twistedSum]
      simp [twistedInner, hxa, mem_K_in_M.mp hk]
    rwa [hEq] at h0
  have hm0 : x.1.m = 0 := (isThickSubmodule_iff K_in_M).mp isThick_K_in_M x.1.m hm_orth
  have ha0 : x.1.a = 0 := mem_M_sub.mp x.2
  apply Subtype.ext
  have h0 : ((0 : M_sub) : TwistedSum) = 0 := rfl
  rw [h0]
  exact TwistedSum.ext (by rw [hm0, TwistedSum.zero_m]) (by rw [ha0, TwistedSum.zero_a])

/-- `K_in_M = ker(ksFunc)` is not functionally thick in `ℓ²(C([0, 1], ℂ))`. -/
theorem not_isFunctionallyThick_K_in_M : ¬ IsFunctionallyThickSubmodule K_in_M := by
  rw [isFunctionallyThickSubmodule_def]
  intro h
  have h1 := congrArg (fun f : DualModule C01 L2C01 ↦
    f (CStarModule.L2.single (A := C01ᵐᵒᵖ) 0 (ContinuousMap.const I01 (2 : ℂ))))
    (h ksFunc fun _ hm ↦ mem_K_in_M.mp hm)
  rw [ksFunc_unit_witness, DualModule.zero_apply] at h1
  simpa using congrArg (fun a : C01 ↦ a ⟨0, le_rfl, zero_le_one⟩) h1

/-- `K_sub` is not thick in `TwistedSum` (witnessed by `(0, 1) ∈ TwistedSum`). -/
theorem not_isThick_K_in_N : ¬ IsThickSubmodule K_sub := by
  rw [isThickSubmodule_iff]
  intro h
  have h0 : (⟨0, 1⟩ : TwistedSum) = 0 := h ⟨0, 1⟩ fun k hk ↦ by
    rw [cstarInner_twistedSum]
    have hk' := mem_K_sub.mp hk
    simp [twistedInner, hk'.1, hk'.2]
  have h1 := congrArg (fun x : TwistedSum ↦ x.a ⟨0, le_rfl, zero_le_one⟩) h0
  simp [TwistedSum.zero_a] at h1

/-! #### Headline Theorems (Theorem 4.1 & Theorem 5.2) -/

/-- Complete hierarchy of submodule largeness properties: `(m1) ⇒ (m5) ⇒ (m3)`, and all three
properties are pairwise distinct even for closed submodules of `ℓ²(C([0, 1], ℂ))`. -/
theorem submodule_largeness_hierarchy.{u} :
    (∀ {A N : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N]
        (M : CStarSubmodule A N),
      IsEssentialSubmodule M → IsFunctionallyThickSubmodule M) ∧
    (∀ {A N : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
        [NormedAddCommGroup N] [NormedSpace ℂ N] [SMul Aᵐᵒᵖ N] [CStarModule Aᵐᵒᵖ N]
        (M : CStarSubmodule A N),
      IsFunctionallyThickSubmodule M → IsThickSubmodule M) ∧
    (∃ M : CStarSubmodule C01 L2C01,
      IsClosed (M : Set L2C01) ∧
      IsFunctionallyThickSubmodule M ∧ ¬ IsEssentialSubmodule M) ∧
    (∃ M : CStarSubmodule C01 L2C01,
      IsClosed (M : Set L2C01) ∧
      IsThickSubmodule M ∧ ¬ IsFunctionallyThickSubmodule M) :=
  ⟨fun _ hM ↦ isFunctionallyThick_of_isEssential hM,
   fun _ hM ↦ isThick_of_isFunctionallyThick hM,
   ⟨vanishingSubmodule dyadicI01, isClosed_vanishingSubmodule dyadicI01,
    isFunctionallyThick_vanishingSubmodule dyadicI01,
    not_isEssential_vanishingSubmodule denseRange_dyadicI01⟩,
   ⟨K_in_M, isClosed_K_in_M, isThick_K_in_M, not_isFunctionallyThick_K_in_M⟩⟩

/-- Non-transitivity of thickness `(m3)`: there exists a Hilbert $C^*$-module `N` over
`C([0, 1], ℂ)` and closed submodules `K ⊆ M ⊆ N` such that `K` is thick in `M` and `M` is thick
in `N`, yet `K` is not thick in `N`. -/
theorem exists_nontransitive_thick_submodules :
    ∃ (N : Type) (_ : NormedAddCommGroup N) (_ : NormedSpace ℂ N)
      (_ : SMul C01ᵐᵒᵖ N) (_ : CStarModule C01ᵐᵒᵖ N) (_ : CompleteSpace N)
      (K M : CStarSubmodule C01 N),
      IsClosed (K : Set N) ∧ IsClosed (M : Set N) ∧
      (∀ x, x ∈ K → x ∈ M) ∧
      IsThickSubmodule (CStarSubmodule.comapSubtype K M) ∧
      IsThickSubmodule M ∧
      ¬ IsThickSubmodule K :=
  ⟨TwistedSum, TwistedSum.instNormedAddCommGroup, TwistedSum.instNormedSpaceComplex,
   TwistedSum.instSMulOp, TwistedSum.instCStarModule, TwistedSum.instCompleteSpace,
   K_sub, M_sub, isClosed_K_sub, isClosed_M_sub, fun _ hx ↦ mem_M_sub.mpr (mem_K_sub.mp hx).1,
   isThick_K_in_M_sub, isThick_M_in_N, not_isThick_K_in_N⟩

end TwistedDirectSum

end ConcreteConstructions

end Papers.arxiv_2402_07288

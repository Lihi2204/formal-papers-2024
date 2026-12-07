module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v2), https://arxiv.org/abs/2403.01192v2. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2403_01192.AdditiveMultiplicativeStages
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Relation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# General Separability Detection, Recursive Grouping, Top-Level CSG, and Complexity

Formalization of Stage 3 (GSVD), Stage 4 (RGD and NVG), the Composite Separability Grouping (CSG)
pipeline, and complexity / golden-section bounds from Tian, Chen, Du, Tang, Jin, and Yen,
*"A Composite Decomposition Method for Large-Scale Global Optimization"* (`arXiv:2403.01192v2`,
Section III.A, III.C–D): `\label{algorithm_CSG}` (lines 502–563), `\label{algorithm_GSVD}`
(lines 577–603), `\label{algorithm_NVG}` (lines 694–731), `\label{algorithm_RGD}` (lines 735–781),
and Section III.D / `\label{com}` (lines 785–866). Source discrepancies documented via
`gsvdLeftProbe_lt_lb_of_min_eq_lb`, `nvgStepLiteral_drops_interacting`,
`gssMaxItersPrinted_stray_factor_zero`, and `gssContraction_vs_FE_witness`.
-/

public section

namespace Optimization.GoldenSection

open scoped goldenRatio

/-- Left golden-section interior probe `b - (b - a) / φ`. -/
@[expose] noncomputable def goldenLeft (a b : ℝ) : ℝ := b - (b - a) / φ

theorem goldenLeft_eq_sub_div (a b : ℝ) : goldenLeft a b = b - (b - a) / φ := by rfl

theorem goldenLeft_eq_add_div_sq (a b : ℝ) : goldenLeft a b = a + (b - a) / φ ^ 2 := by
  have hφ : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  rw [goldenLeft_eq_sub_div]
  generalize φ = r at hφ hsq ⊢
  field_simp [hφ]
  calc r * (b * r - (b - a)) = a * r ^ 2 + (b - a) + (b - a) * (r ^ 2 - r - 1) := by ring
    _ = a * r ^ 2 + (b - a) := by rw [hsq]; ring

/-- Right golden-section interior probe `a + (b - a) / φ`. -/
@[expose] noncomputable def goldenRight (a b : ℝ) : ℝ := a + (b - a) / φ

theorem goldenRight_eq_add_div (a b : ℝ) : goldenRight a b = a + (b - a) / φ := by rfl

/-- Search bracket `[left, right]` for golden-section search. -/
@[ext] structure Bracket where
  /-- Left endpoint of the bracket. -/
  left : ℝ
  /-- Right endpoint of the bracket. -/
  right : ℝ

namespace Bracket

/-- Width `I.right - I.left` of a bracket `I`. -/
@[expose] def width (I : Bracket) : ℝ := I.right - I.left

theorem width_def (I : Bracket) : I.width = I.right - I.left := by rfl

/-- Left golden probe of `I`. -/
@[expose] noncomputable def leftProbe (I : Bracket) : ℝ := goldenLeft I.left I.right

theorem leftProbe_def (I : Bracket) : I.leftProbe = goldenLeft I.left I.right := by rfl

/-- Right golden probe of `I`. -/
@[expose] noncomputable def rightProbe (I : Bracket) : ℝ := goldenRight I.left I.right

theorem rightProbe_def (I : Bracket) : I.rightProbe = goldenRight I.left I.right := by rfl

/-- One golden-section maximization step on `g`. -/
@[expose] noncomputable def stepMax (I : Bracket) (g : ℝ → ℝ) : Bracket :=
  if g I.rightProbe ≤ g I.leftProbe then ⟨I.left, I.rightProbe⟩ else ⟨I.leftProbe, I.right⟩

theorem stepMax_def (I : Bracket) (g : ℝ → ℝ) :
    I.stepMax g = if g I.rightProbe ≤ g I.leftProbe then ⟨I.left, I.rightProbe⟩
      else ⟨I.leftProbe, I.right⟩ := by rfl

/-- `n` iterations of golden-section maximization on `g`. -/
@[expose] noncomputable def iterMax (I : Bracket) (g : ℝ → ℝ) : ℕ → Bracket
  | 0 => I
  | n + 1 => (I.iterMax g n).stepMax g

theorem iterMax_succ (I : Bracket) (g : ℝ → ℝ) (n : ℕ) :
    I.iterMax g (n + 1) = (I.iterMax g n).stepMax g := by rfl

theorem width_stepMax (I : Bracket) (g : ℝ → ℝ) : (I.stepMax g).width = I.width / φ := by
  rw [stepMax_def]; split_ifs <;>
    simp [width_def, leftProbe_def, rightProbe_def, goldenLeft_eq_sub_div, goldenRight_eq_add_div]

theorem width_iterMax (I : Bracket) (g : ℝ → ℝ) (n : ℕ) :
    (I.iterMax g n).width = I.width / φ ^ n := by
  induction n with
  | zero => simp [iterMax]
  | succ n ih =>
    rw [iterMax_succ, width_stepMax, ih, pow_succ, div_div]

private lemma probes_ordered {I : Bracket} (h : I.left < I.right) :
    I.left < I.leftProbe ∧ I.leftProbe < I.rightProbe ∧ I.rightProbe < I.right := by
  have hφ : 0 < φ := Real.goldenRatio_pos
  have h1φ : 1 < φ := Real.one_lt_goldenRatio
  have hφ2 : φ < 2 := Real.goldenRatio_lt_two
  have hwid : 0 < I.right - I.left := sub_pos.mpr h
  have hdiv : (I.right - I.left) / φ < I.right - I.left := (div_lt_iff₀ hφ).mpr (by nlinarith)
  have h2div : I.right - I.left < 2 * ((I.right - I.left) / φ) := by
    rw [mul_div_assoc', lt_div_iff₀ hφ]; nlinarith
  rw [leftProbe_def, rightProbe_def, goldenLeft_eq_sub_div, goldenRight_eq_add_div]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem left_lt_right_iterMax (g : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) (n : ℕ) :
    (I.iterMax g n).left < (I.iterMax g n).right := by
  have hw := width_iterMax I g n
  rw [width_def, width_def] at hw
  have hpos : 0 < (I.right - I.left) / φ ^ n :=
    div_pos (sub_pos.mpr h) (pow_pos Real.goldenRatio_pos n)
  linarith

theorem Icc_iterMax_subset (g : ℝ → ℝ) {I : Bracket} (h : I.left < I.right) (n : ℕ) :
    Set.Icc (I.iterMax g n).left (I.iterMax g n).right ⊆ Set.Icc I.left I.right := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    have hlt := left_lt_right_iterMax g h n
    have ⟨h1, h2, h3⟩ := probes_ordered hlt
    refine Set.Subset.trans ?_ ih
    rw [iterMax_succ, stepMax_def]; split_ifs
    · exact Set.Icc_subset_Icc_right h3.le
    · exact Set.Icc_subset_Icc_left h1.le

end Bracket

/-- Strict unimodality of `f` on `[a, b]` with unique maximizer `xstar ∈ [a, b]`. -/
@[expose] def IsStrictlyUnimodalOn (f : ℝ → ℝ) (a b xstar : ℝ) : Prop :=
  xstar ∈ Set.Icc a b ∧ StrictMonoOn f (Set.Icc a xstar) ∧ StrictAntiOn f (Set.Icc xstar b)

theorem mem_Icc_iterMax_of_isStrictlyUnimodalOn {g : ℝ → ℝ} {I : Bracket} {xstar : ℝ}
    (h : I.left < I.right) (hUni : IsStrictlyUnimodalOn g I.left I.right xstar) (n : ℕ) :
    xstar ∈ Set.Icc (I.iterMax g n).left (I.iterMax g n).right := by
  have hinv : ∀ m, IsStrictlyUnimodalOn g (I.iterMax g m).left (I.iterMax g m).right xstar := by
    intro m; induction m with
    | zero => exact hUni
    | succ m ih =>
      have hlt := Bracket.left_lt_right_iterMax g h m
      have ⟨h1, h2, h3⟩ := Bracket.probes_ordered hlt
      rcases ih with ⟨hx, hmono, hanti⟩
      rw [Bracket.iterMax_succ, Bracket.stepMax_def]; split_ifs with hle
      · have hxr : xstar ≤ (I.iterMax g m).rightProbe := by
          by_contra hgt; push Not at hgt
          have hltg := hmono ⟨h1.le, h2.le.trans hgt.le⟩ ⟨(h1.trans h2).le, hgt.le⟩ h2
          exact hltg.not_ge hle
        exact ⟨⟨hx.1, hxr⟩, hmono, hanti.mono (Set.Icc_subset_Icc_right h3.le)⟩
      · push Not at hle
        have hlx : (I.iterMax g m).leftProbe ≤ xstar := by
          by_contra hlt'; push Not at hlt'
          have hltg := hanti ⟨hlt'.le, (h2.trans h3).le⟩ ⟨(hlt'.trans h2).le, h3.le⟩ h2
          exact hltg.not_gt hle
        exact ⟨⟨hlx, hx.2⟩, hmono.mono (Set.Icc_subset_Icc_left h1.le), hanti⟩
  exact (hinv n).1

theorem isStrictlyUnimodalOn_neg_sq_sub {a b m : ℝ} (hm : m ∈ Set.Icc a b) :
    IsStrictlyUnimodalOn (fun t ↦ -(t - m) ^ 2) a b m :=
  ⟨hm, fun _ hx _ hy hxy ↦ by dsimp only; nlinarith [hx.2, hy.2],
   fun _ hx _ hy hxy ↦ by dsimp only; nlinarith [hx.1, hy.1]⟩

end Optimization.GoldenSection

namespace Papers.arxiv_2403_01192
open Optimization

/-! ### 1. Generally Separable Variable Detection (GSVD) and Adaptive Perturbation -/
section Stage3GSVD
variable {D : ℕ}
/-- Two-sided strict local minimum test along `i` after splicing `ub` on `S \ {i}` over `cArc i`.
-/
def gsvdLocalMinTest (f : (Fin D → ℝ) → ℝ) (cArc : Fin D → Fin D → ℝ) (ub : Fin D → ℝ)
    (δ : ℝ) (i : Fin D) (S : Finset (Fin D)) : Prop :=
  let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
  f (coordReplace base i (base i - δ)) - f base > 0 ∧
    f (coordReplace base i (base i + δ)) - f base > 0
theorem gsvdLocalMinTest_def (f : (Fin D → ℝ) → ℝ) (cArc : Fin D → Fin D → ℝ) (ub : Fin D → ℝ)
    (δ : ℝ) (i : Fin D) (S : Finset (Fin D)) : gsvdLocalMinTest f cArc ub δ i S =
      (let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
      f (coordReplace base i (base i - δ)) - f base > 0 ∧
        f (coordReplace base i (base i + δ)) - f base > 0) := by rfl
@[simp, grind =] theorem gsvdLocalMinTest_iff {f : (Fin D → ℝ) → ℝ} {cArc : Fin D → Fin D → ℝ}
    {ub : Fin D → ℝ} {δ : ℝ} {i : Fin D} {S : Finset (Fin D)} :
    gsvdLocalMinTest f cArc ub δ i S ↔
      let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
      f (coordReplace base i (base i - δ)) - f base > 0 ∧
        f (coordReplace base i (base i + δ)) - f base > 0 := Iff.rfl
/-- Soundness of `gsvdLocalMinTest` for strict interior coordinate minima on `boxDomain lb ub`. -/
theorem gsvdLocalMinTest_of_strictCoordMin {f : (Fin D → ℝ) → ℝ} {lb ub : Fin D → ℝ}
    {cArc : Fin D → Fin D → ℝ} {δ : ℝ} {i : Fin D} {S : Finset (Fin D)}
    (hc : cArc i ∈ boxDomain lb ub) (hub : ub ∈ boxDomain lb ub) (hδ : 0 < δ)
    (hLeftIn : lb i ≤ cArc i i - δ) (hRightIn : cArc i i + δ ≤ ub i)
    (hStrictMin : ∀ z ∈ boxDomain lb ub, z i = cArc i i → ∀ t ∈ Set.Icc (lb i) (ub i),
      t ≠ cArc i i → f z < f (coordReplace z i t)) : gsvdLocalMinTest f cArc ub δ i S := by
  let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
  change f (coordReplace base i (base i - δ)) - f base > 0 ∧
    f (coordReplace base i (base i + δ)) - f base > 0
  have hMem := coordSplice_mem_boxDomain ((S.erase i : Finset (Fin D)) : Set (Fin D)) hc hub
  have hI : base i = cArc i i := by simp [base]
  have hci := (mem_boxDomain_iff.mp hc) i
  exact ⟨sub_pos.mpr (hI ▸ hStrictMin base hMem hI _ ⟨hLeftIn, by linarith⟩ (by linarith)),
    sub_pos.mpr (hI ▸ hStrictMin base hMem hI _ ⟨by linarith, hRightIn⟩ (by linarith))⟩
/-- Boundary-minimum behavior: when `cArc i i = lb i`, every `δ > 0` sends `x_l < lb i`. -/
theorem gsvdLeftProbe_lt_lb_of_min_eq_lb {lb ub : Fin D → ℝ} {cArc : Fin D → Fin D → ℝ}
    {δ : ℝ} {i : Fin D} {S : Finset (Fin D)} (hMinLb : cArc i i = lb i) (hδ : 0 < δ) :
    let base := coordSplice ((S.erase i : Finset (Fin D)) : Set (Fin D)) (cArc i) ub
    coordReplace base i (base i - δ) i < lb i := by
  intro base; have hI : base i = lb i := by simp [base, hMinLb]
  rw [coordReplace_same, hI]; linarith
/-- Geometric tenfold perturbation radius `δ * 10 ^ t` after `t` adaptive step-growth iterations. -/
def gsvdStepRadius (δ : ℝ) (t : ℕ) : ℝ := δ * (10 : ℝ) ^ t
theorem gsvdStepRadius_def (δ : ℝ) (t : ℕ) : gsvdStepRadius δ t = δ * (10 : ℝ) ^ t := by rfl
@[simp, grind =] theorem gsvdStepRadius_zero (δ : ℝ) : gsvdStepRadius δ 0 = δ := by
  simp [gsvdStepRadius_def]
@[simp, grind =] theorem gsvdStepRadius_succ (δ : ℝ) (t : ℕ) :
    gsvdStepRadius δ (t + 1) = gsvdStepRadius δ t * 10 := by
  rw [gsvdStepRadius_def, gsvdStepRadius_def, pow_succ, ← mul_assoc]
/-- Strict positivity of `gsvdStepRadius δ t` whenever `0 < δ`. -/
theorem gsvdStepRadius_pos {δ : ℝ} (hδ : 0 < δ) (t : ℕ) : 0 < gsvdStepRadius δ t := by
  rw [gsvdStepRadius_def]; exact mul_pos hδ (pow_pos (by norm_num) t)
private lemma nat_lt_ten_pow (n : ℕ) : (n : ℝ) < (10 : ℝ) ^ n := by
  induction n with | zero => norm_num | succ n ih =>
    rw [pow_succ, Nat.cast_succ]; linarith [show (1 : ℝ) ≤ 10 ^ n from one_le_pow₀ (by norm_num)]
/-- Finite termination of tenfold adaptive perturbation growth beyond `ub i - lb i`. -/
theorem exists_width_lt_gsvdStepRadius {lb ub : Fin D → ℝ} {δ : ℝ} (hδ : 0 < δ) {i : Fin D}
    (hlu : lb i ≤ ub i) :
    (Set.Icc (lb i) (ub i)).Nonempty ∧ ∃ T : ℕ, ub i - lb i < gsvdStepRadius δ T ∧
      ∀ v ∈ Set.Icc (lb i) (ub i),
        v - gsvdStepRadius δ T < lb i ∧ ub i < v + gsvdStepRadius δ T := by
  obtain ⟨T, hT⟩ := exists_nat_gt ((ub i - lb i) / δ)
  have hW : ub i - lb i < gsvdStepRadius δ T := by
    have hLt := hT.trans (nat_lt_ten_pow T); rwa [gsvdStepRadius_def, mul_comm, ← div_lt_iff₀ hδ]
  exact ⟨⟨lb i, le_rfl, hlu⟩, T, hW, fun v hv ↦ ⟨by linarith [hv.2], by linarith [hv.1]⟩⟩
end Stage3GSVD

/-! ### 2. Recursive Group Detection (RGD) and Non-Separable Variable Grouping (NVG) -/
section Stage4RGDAndNVG
/-- Minimum-shift interaction test between coordinate `i` and candidate group union `U`. -/
def rgdMinShiftInteracts {D : ℕ} (f : (Fin D → ℝ) → ℝ) (cArc : Fin D → Fin D → ℝ) (ub : Fin D → ℝ)
    (δ : ℝ) (i : Fin D) (U : Finset (Fin D)) : Prop :=
  let base := coordSplice (U : Set (Fin D)) (cArc i) ub
  f (coordReplace base i (base i - δ)) - f base < 0 ∨
    f (coordReplace base i (base i + δ)) - f base < 0
theorem rgdMinShiftInteracts_def {D : ℕ} (f : (Fin D → ℝ) → ℝ) (cArc : Fin D → Fin D → ℝ)
    (ub : Fin D → ℝ) (δ : ℝ) (i : Fin D) (U : Finset (Fin D)) :
    rgdMinShiftInteracts f cArc ub δ i U =
      (let base := coordSplice (U : Set (Fin D)) (cArc i) ub
      f (coordReplace base i (base i - δ)) - f base < 0 ∨
        f (coordReplace base i (base i + δ)) - f base < 0) := by rfl
@[simp, grind =] theorem rgdMinShiftInteracts_iff {D : ℕ} {f : (Fin D → ℝ) → ℝ}
    {cArc : Fin D → Fin D → ℝ} {ub : Fin D → ℝ} {δ : ℝ} {i : Fin D} {U : Finset (Fin D)} :
    rgdMinShiftInteracts f cArc ub δ i U ↔
      let base := coordSplice (U : Set (Fin D)) (cArc i) ub
      f (coordReplace base i (base i - δ)) - f base < 0 ∨
        f (coordReplace base i (base i + δ)) - f base < 0 := Iff.rfl
/-- Soundness of `rgdMinShiftInteracts`: a detected decrease refutes shift invariance. -/
theorem not_hasCoordMinShiftInvarianceOn_of_rgdMinShiftInteracts {D : ℕ}
    {f : (Fin D → ℝ) → ℝ} {lb ub : Fin D → ℝ} {cArc : Fin D → Fin D → ℝ}
    {δ : ℝ} {i : Fin D} {U : Finset (Fin D)}
    (hc : cArc i ∈ boxDomain lb ub) (hub : ub ∈ boxDomain lb ub) (hiU : i ∉ U)
    (hLeftIn : cArc i i - δ ∈ Set.Icc (lb i) (ub i))
    (hRightIn : cArc i i + δ ∈ Set.Icc (lb i) (ub i))
    (hMin : IsMinOn (fun y ↦ f (coordSplice {i} (cArc i) y)) (boxDomain lb ub) (cArc i))
    (hInt : rgdMinShiftInteracts f cArc ub δ i U) :
    ¬ HasCoordMinShiftInvarianceOn (boxDomain lb ub) i f := by
  rw [boxDomain_def] at hc hub hMin ⊢
  let base := coordSplice (U : Set (Fin D)) (cArc i) ub
  have hBaseMem := coordSplice_mem_pi hc hub (S := (U : Set (Fin D)))
  have hBaseI : base i = cArc i i := by simp [base, hiU]
  have hInt' : f (coordReplace base i (base i - δ)) - f base < 0 ∨
      f (coordReplace base i (base i + δ)) - f base < 0 := rgdMinShiftInteracts_iff.mp hInt
  rw [hBaseI] at hInt'
  obtain ⟨t, htIn, htNeg⟩ : ∃ t ∈ Set.Icc (lb i) (ub i), f (coordReplace base i t) - f base < 0 :=
    hInt'.elim (fun h ↦ ⟨_, hLeftIn, h⟩) (fun h ↦ ⟨_, hRightIn, h⟩)
  have hUpd : coordReplace base i t = Function.update base i t := by
    ext j; by_cases hji : j = i <;> simp [hji]
  exact not_hasCoordMinShiftInvarianceOn_of_lt_update hc hBaseMem hc htIn hMin
    (by rw [← hBaseI, Function.update_eq_self, ← hUpd]; exact sub_neg.mp htNeg)
/-- Disjoint-block non-interaction for `rgdMinShiftInteracts` across `(B, Bᶜ)`. -/
theorem not_rgdMinShiftInteracts_of_disjoint_block {D : ℕ}
    {f fB fBc : (Fin D → ℝ) → ℝ} {lb ub : Fin D → ℝ} {cArc : Fin D → Fin D → ℝ}
    {B : Set (Fin D)} {δ : ℝ} {i : Fin D} {U : Finset (Fin D)}
    (hf : ∀ x, f x = fB x + fBc x) (hfB : DependsOnlyOn B fB) (hfBc : DependsOnlyOn Bᶜ fBc)
    (hiB : i ∈ B) (hDisj : Disjoint (U : Set (Fin D)) B) (hc : cArc i ∈ boxDomain lb ub)
    (hLeftIn : cArc i i - δ ∈ Set.Icc (lb i) (ub i))
    (hRightIn : cArc i i + δ ∈ Set.Icc (lb i) (ub i))
    (hMin : IsMinOn (fun y ↦ f (coordSplice {i} (cArc i) y)) (boxDomain lb ub) (cArc i)) :
    ¬ rgdMinShiftInteracts f cArc ub δ i U := by
  rw [boxDomain_def] at hc hMin; rw [isMinOn_coordSplice_singleton_pi_iff hc] at hMin
  let base := coordSplice (U : Set (Fin D)) (cArc i) ub
  have hBaseI : base i = cArc i i := by simp [base, Set.disjoint_right.mp hDisj hiB]
  intro hInt
  have hInt' : f (coordReplace base i (base i - δ)) - f base < 0 ∨
      f (coordReplace base i (base i + δ)) - f base < 0 := rgdMinShiftInteracts_iff.mp hInt
  rw [hBaseI] at hInt'
  obtain ⟨t, htIn, htNeg⟩ : ∃ t ∈ Set.Icc (lb i) (ub i), f (coordReplace base i t) - f base < 0 :=
    hInt'.elim (fun h ↦ ⟨_, hLeftIn, h⟩) (fun h ↦ ⟨_, hRightIn, h⟩)
  have hB1 := dependsOnlyOn_iff.mp hfB (x := coordReplace base i t)
    (y := Function.update (cArc i) i t) fun j hjB ↦ by
      by_cases hji : j = i <;> simp [hji, base, Set.disjoint_right.mp hDisj hjB]
  have hB0 := dependsOnlyOn_iff.mp hfB (x := base) (y := cArc i) fun j hjB ↦ by
    simp [base, Set.disjoint_right.mp hDisj hjB]
  have hBc1 := dependsOnlyOn_iff.mp hfBc (x := coordReplace base i t) (y := base) fun j hjBc ↦ by
    simp [show j ≠ i from fun hEq ↦ hjBc (hEq ▸ hiB)]
  have hBcc := dependsOnlyOn_iff.mp hfBc (x := Function.update (cArc i) i t) (y := cArc i)
    fun j hjBc ↦ by simp [show j ≠ i from fun hEq ↦ hjBc (hEq ▸ hiB)]
  have hEq : f (coordReplace base i t) - f base =
      f (Function.update (cArc i) i t) - f (Function.update (cArc i) i (cArc i i)) := by
    rw [Function.update_eq_self, hf, hf, hf, hf, hB1, hB0, hBc1, hBcc]; ring
  exact (sub_nonneg.mpr (hMin htIn)).not_gt (hEq ▸ htNeg)
/-- Variable-to-set interaction test induced by a binary interaction predicate `adj`. -/
def nvgSetInteracts {α : Type*} (adj : α → α → Bool) (x : α) (U : Finset α) : Bool :=
  decide (∃ u ∈ U, adj x u = true)
theorem nvgSetInteracts_def {α : Type*} (adj : α → α → Bool) (x : α) (U : Finset α) :
    nvgSetInteracts adj x U = decide (∃ u ∈ U, adj x u = true) := by rfl
@[simp, grind =] theorem nvgSetInteracts_eq_true_iff {α : Type*} {adj : α → α → Bool} {x : α}
    {U : Finset α} : nvgSetInteracts adj x U = true ↔ ∃ u ∈ U, adj x u = true := by
  simp [nvgSetInteracts_def]
@[simp, grind =] theorem nvgSetInteracts_empty {α : Type*} (adj : α → α → Bool) (x : α) :
    nvgSetInteracts adj x ∅ = false := by simp [nvgSetInteracts_def]
/-- Direct-or-indirect interaction connectivity on a vertex set `S` under `adj`. -/
def nvgReachableOn {α : Type*} (adj : α → α → Bool) (S : Finset α) (u v : α) : Prop :=
  u ∈ S ∧ v ∈ S ∧ Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ adj a b = true) u v
theorem nvgReachableOn_def {α : Type*} (adj : α → α → Bool) (S : Finset α) (u v : α) :
    nvgReachableOn adj S u v =
      (u ∈ S ∧ v ∈ S ∧ Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ adj a b = true) u v) := by
  rfl
@[simp, grind =] theorem nvgReachableOn_iff {α : Type*} {adj : α → α → Bool} {S : Finset α}
    {u v : α} : nvgReachableOn adj S u v ↔
      u ∈ S ∧ v ∈ S ∧ Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ adj a b = true) u v :=
  Iff.rfl
private lemma nvgReachableOn_mono {α : Type*} {adj : α → α → Bool} {S S' : Finset α}
    (hSS' : S ⊆ S') {u v : α} (h : nvgReachableOn adj S u v) : nvgReachableOn adj S' u v := by
  rcases h with ⟨hu, hv, hrel⟩; refine ⟨hSS' hu, hSS' hv, ?_⟩; clear hu hv
  induction hrel with | refl => exact .refl | tail _ hbc ih =>
    exact ih.tail ⟨hSS' hbc.1, hSS' hbc.2.1, hbc.2.2⟩
private lemma nvgReachableOn_symm {α : Type*} {adj : α → α → Bool}
    (hSymm : ∀ a b, adj a b = adj b a) {S : Finset α} {u v : α} (h : nvgReachableOn adj S u v) :
    nvgReachableOn adj S v u := by
  rcases h with ⟨hu, hv, hrel⟩; refine ⟨hv, hu, ?_⟩; clear hu hv
  induction hrel with | refl => exact .refl | tail _ hbc ih =>
    exact .head ⟨hbc.2.1, hbc.1, hSymm _ _ ▸ hbc.2.2⟩ ih
private lemma pairwise_disjoint_eq {α : Type*} {groups : List (Finset α)}
    (hPair : groups.Pairwise Disjoint) {g₁ g₂ : Finset α} (hg₁ : g₁ ∈ groups) (hg₂ : g₂ ∈ groups)
    {u : α} (hu₁ : u ∈ g₁) (hu₂ : u ∈ g₂) : g₁ = g₂ := by
  induction groups with | nil => simp at hg₁ | cons hd tl ih =>
    obtain ⟨hHdTl, hTl⟩ := List.pairwise_cons.mp hPair
    rcases List.mem_cons.mp hg₁ with rfl | h1 <;> rcases List.mem_cons.mp hg₂ with rfl | h2
    exacts [rfl, False.elim (Finset.disjoint_left.mp (hHdTl g₂ h2) hu₁ hu₂),
      False.elim (Finset.disjoint_left.mp (hHdTl g₁ h1) hu₂ hu₁), ih hTl h1 h2]

section RGDAndNVG
variable {α : Type*} [DecidableEq α]
/-- Coordinate union `⋃ g ∈ gs, g` of a list of candidate non-separable variable groups. -/
def rgdGroupUnion (gs : List (Finset α)) : Finset α := gs.foldr (· ∪ ·) ∅
theorem rgdGroupUnion_def (gs : List (Finset α)) : rgdGroupUnion gs = gs.foldr (· ∪ ·) ∅ := by rfl
@[simp, grind =] theorem rgdGroupUnion_nil : rgdGroupUnion ([] : List (Finset α)) = ∅ := by rfl
@[simp, grind =] theorem rgdGroupUnion_cons (g : Finset α) (gs : List (Finset α)) :
    rgdGroupUnion (g :: gs) = g ∪ rgdGroupUnion gs := by rfl
/-- Union of concatenated group lists equals the union of their respective group unions. -/
theorem rgdGroupUnion_append (gs₁ gs₂ : List (Finset α)) :
    rgdGroupUnion (gs₁ ++ gs₂) = rgdGroupUnion gs₁ ∪ rgdGroupUnion gs₂ := by
  induction gs₁ with | nil => simp | cons g gs ih => simp [ih, Finset.union_assoc]
/-- Membership in `rgdGroupUnion gs` holds iff `u` belongs to at least one group in `gs`. -/
theorem mem_rgdGroupUnion {gs : List (Finset α)} {u : α} :
    u ∈ rgdGroupUnion gs ↔ ∃ g ∈ gs, u ∈ g := by
  induction gs with | nil => simp | cons g gs ih => simp [ih, or_and_right, exists_or]
/-- Recursive binary-splitting search returning all groups in `gs` that pass `test`. -/
def rgdFindGroups (test : Finset α → Bool) : List (Finset α) → List (Finset α)
  | [] => []
  | [g] => if test (rgdGroupUnion [g]) then [g] else []
  | g₁ :: g₂ :: rest => let gs := g₁ :: g₂ :: rest
    if test (rgdGroupUnion gs) then
      rgdFindGroups test (gs.take (gs.length / 2)) ++ rgdFindGroups test (gs.drop (gs.length / 2))
    else []
termination_by gs => gs.length
decreasing_by all_goals simp; omega
@[simp, grind =] theorem rgdFindGroups_nil (test : Finset α → Bool) :
    rgdFindGroups test [] = [] := by simp [rgdFindGroups]
theorem rgdFindGroups_singleton (test : Finset α → Bool) (g : Finset α) :
    rgdFindGroups test [g] = if test (rgdGroupUnion [g]) then [g] else [] := by
  rw [rgdFindGroups]
theorem rgdFindGroups_cons₂ (test : Finset α → Bool) (g₁ g₂ : Finset α)
    (rest : List (Finset α)) :
    let gs := g₁ :: g₂ :: rest
    rgdFindGroups test gs =
      if test (rgdGroupUnion gs) then
        rgdFindGroups test (gs.take (gs.length / 2)) ++
          rgdFindGroups test (gs.drop (gs.length / 2))
      else [] := by
  intro gs; rw [rgdFindGroups]
/-- Number of group-union interaction tests performed by `rgdFindGroups test gs`. -/
def rgdQueryCount (test : Finset α → Bool) : List (Finset α) → ℕ
  | [] => 0
  | [_] => 1
  | g₁ :: g₂ :: rest => let gs := g₁ :: g₂ :: rest; let mid := gs.length / 2
    if test (rgdGroupUnion gs) then
      1 + rgdQueryCount test (gs.take mid) + rgdQueryCount test (gs.drop mid) else 1
termination_by gs => gs.length
decreasing_by all_goals simp; omega
private lemma test_rgdGroupUnion_eq_any {test : Finset α → Bool} (hEmpty : test ∅ = false)
    (hUnion : ∀ U₁ U₂, test (U₁ ∪ U₂) = (test U₁ || test U₂)) (gs : List (Finset α)) :
    test (rgdGroupUnion gs) = gs.any test := by
  induction gs with
  | nil => simp [hEmpty]
  | cons g gs ih => rw [rgdGroupUnion_cons, hUnion, ih]; rfl
/-- Exactness of `rgdFindGroups` (`rgdFindGroups test gs = gs.filter test`). -/
theorem rgdFindGroups_eq_filter {test : Finset α → Bool} (hEmpty : test ∅ = false)
    (hUnion : ∀ U₁ U₂, test (U₁ ∪ U₂) = (test U₁ || test U₂)) (gs : List (Finset α)) :
    rgdFindGroups test gs = gs.filter (fun g ↦ test g) := by
  induction hn : gs.length using Nat.strong_induction_on generalizing gs with
  | ind n ih => subst hn; match gs with
    | [] => simp
    | [g] =>
      rw [rgdFindGroups, rgdGroupUnion_cons, rgdGroupUnion_nil, Finset.union_empty, List.filter]
      cases test g <;> rfl
    | g₁ :: g₂ :: rest =>
      let cur := g₁ :: g₂ :: rest
      have hrec₁ := ih _ (by simp [cur]; omega) (cur.take (cur.length / 2)) rfl
      have hrec₂ := ih _ (by simp [cur]; omega) (cur.drop (cur.length / 2)) rfl
      rw [rgdFindGroups]; change (if test (rgdGroupUnion cur) = true then
        rgdFindGroups test (cur.take (cur.length / 2)) ++
          rgdFindGroups test (cur.drop (cur.length / 2)) else []) = cur.filter (fun g ↦ test g)
      split_ifs with hAct
      · rw [hrec₁, hrec₂, ← List.filter_append, List.take_append_drop]
      · rw [test_rgdGroupUnion_eq_any hEmpty hUnion] at hAct; symm
        exact List.filter_eq_nil_iff.mpr fun g hg htg ↦ hAct (List.any_eq_true.mpr ⟨g, hg, htg⟩)
/-- Single-query termination of `rgdFindGroups` when no group in a nonempty list interacts. -/
theorem rgdQueryCount_eq_one_of_none {test : Finset α → Bool} (hEmpty : test ∅ = false)
    (hUnion : ∀ U₁ U₂, test (U₁ ∪ U₂) = (test U₁ || test U₂))
    {gs : List (Finset α)} (hNe : gs ≠ []) (hNone : ∀ g ∈ gs, test g = false) :
    rgdQueryCount test gs = 1 := by
  match gs with
  | [] => exact absurd rfl hNe
  | [_] => simp [rgdQueryCount]
  | g₁ :: g₂ :: rest =>
    have hF : test (rgdGroupUnion (g₁ :: g₂ :: rest)) = false := by
      rw [test_rgdGroupUnion_eq_any hEmpty hUnion, List.any_eq_false]; intro g hg; simp [hNone g hg]
    simp only [rgdGroupUnion_cons] at hF; simp [rgdQueryCount, hF]
private lemma clog_two_halves {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 (m / 2) + 1 ≤ Nat.clog 2 m ∧ Nat.clog 2 (m - m / 2) + 1 ≤ Nat.clog 2 m := by
  have hStep : Nat.clog 2 m = Nat.clog 2 (m - m / 2) + 1 := by
    rw [Nat.clog_of_one_lt (by decide) (by omega), show (m + 2 - 1) / 2 = m - m / 2 by omega]
  have hMono := Nat.clog_mono_right 2 (show m / 2 ≤ m - m / 2 by omega); omega
/-- Sharp `1 + 2 * k * ⌈log₂ |gs|⌉` query bound for `rgdFindGroups` (`k` interacting groups). -/
theorem rgdQueryCount_le {test : Finset α → Bool} (hEmpty : test ∅ = false)
    (hUnion : ∀ U₁ U₂, test (U₁ ∪ U₂) = (test U₁ || test U₂))
    (gs : List (Finset α)) (hNe : gs ≠ []) :
    rgdQueryCount test gs ≤ 1 + 2 * (gs.filter (fun g ↦ test g)).length * Nat.clog 2 gs.length := by
  induction hn : gs.length using Nat.strong_induction_on generalizing gs with
  | ind n ih => subst hn; match gs with
    | [] => exact absurd rfl hNe
    | [_] => simp [rgdQueryCount]
    | g₁ :: g₂ :: rest =>
      let cur := g₁ :: g₂ :: rest; let gsL := cur.take (cur.length / 2)
      let gsR := cur.drop (cur.length / 2)
      obtain ⟨hcL, hcR⟩ := clog_two_halves (show 2 ≤ cur.length by simp [cur])
      have hLenL : gsL.length = cur.length / 2 := List.length_take_of_le (by simp [cur]; omega)
      have hLenR : gsR.length = cur.length - cur.length / 2 := List.length_drop
      have ihL := ih _ (by simp [cur] at hLenL ⊢; omega) gsL
        (List.ne_nil_of_length_pos (by simp [cur] at hLenL; omega)) rfl
      have ihR := ih _ (by simp [cur] at hLenR ⊢; omega) gsR
        (List.ne_nil_of_length_pos (by simp [cur] at hLenR; omega)) rfl
      rw [rgdQueryCount]; change (if test (rgdGroupUnion cur) = true then
        1 + rgdQueryCount test gsL + rgdQueryCount test gsR else 1) ≤
        1 + 2 * (cur.filter (fun g ↦ test g)).length * Nat.clog 2 cur.length
      split_ifs with hAct
      · have hSplit : (cur.filter (fun g ↦ test g)).length =
            (gsL.filter (fun g ↦ test g)).length + (gsR.filter (fun g ↦ test g)).length := by
          conv_lhs => rw [← List.take_append_drop (cur.length / 2) cur, List.filter_append,
            List.length_append]
        obtain ⟨g, hg, htg⟩ := List.any_eq_true.mp
          (test_rgdGroupUnion_eq_any hEmpty hUnion cur ▸ hAct)
        have hPosK := List.length_pos_of_mem (List.mem_filter.mpr ⟨hg, htg⟩)
        rw [hLenL] at ihL; rw [hLenR] at ihR
        let kL := (gsL.filter (fun g ↦ test g)).length
        let kR := (gsR.filter (fun g ↦ test g)).length
        have hBL : rgdQueryCount test gsL ≤ 1 + 2 * kL * (Nat.clog 2 cur.length - 1) :=
          ihL.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * kL) (by omega)) 1)
        have hBR : rgdQueryCount test gsR ≤ 1 + 2 * kR * (Nat.clog 2 cur.length - 1) :=
          ihR.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * kR) (by omega)) 1)
        have hComb : 2 * kL * (Nat.clog 2 cur.length - 1) + 2 * kR * (Nat.clog 2 cur.length - 1) =
            2 * (kL + kR) * Nat.clog 2 cur.length - 2 * (kL + kR) := by
          rw [← Nat.add_mul, ← Nat.mul_add, Nat.mul_sub_left_distrib, Nat.mul_one]
        have hPosSum : 1 ≤ kL + kR := hSplit ▸ hPosK
        have hGe :=
          Nat.le_mul_of_pos_right (2 * (kL + kR)) (show 0 < Nat.clog 2 cur.length by omega)
        change 1 + rgdQueryCount test gsL + rgdQueryCount test gsR ≤
          1 + 2 * (cur.filter (fun g ↦ test g)).length * Nat.clog 2 cur.length
        rw [hSplit]; change 1 + rgdQueryCount test gsL + rgdQueryCount test gsR ≤
          1 + 2 * (kL + kR) * Nat.clog 2 cur.length; omega
      · omega
/-- Single-group interaction `O(log |gs|)` specialization of `rgdQueryCount_le`. -/
theorem rgdQueryCount_le_of_subsingleton {test : Finset α → Bool} (hEmpty : test ∅ = false)
    (hUnion : ∀ U₁ U₂, test (U₁ ∪ U₂) = (test U₁ || test U₂))
    {gs : List (Finset α)} (hNe : gs ≠ []) (hSub : (gs.filter (fun g ↦ test g)).length ≤ 1) :
    rgdQueryCount test gs ≤ 1 + 2 * Nat.clog 2 gs.length :=
  (rgdQueryCount_le hEmpty hUnion gs hNe).trans (by
    have hMul := Nat.mul_le_mul_right (Nat.clog 2 gs.length) (Nat.mul_le_mul_left 2 hSub); omega)
/-- Nested-conditional NVG step (`if |nStar| == 1` nested inside `if |nStar| == 0`). -/
def nvgStepLiteral (groups nStar : List (Finset α)) (x : α) : List (Finset α) :=
  if nStar.length == 0 then let groups1 := groups ++ [{x}]
    if nStar.length == 1 then (groups1.filter fun g ↦ g ∉ nStar) ++ [rgdGroupUnion nStar ∪ {x}]
    else (groups1.filter fun g ↦ g ∉ nStar) ++ [rgdGroupUnion nStar ∪ {x}]
  else groups
/-- Discrepancy witness: `nvgStepLiteral` drops `x` whenever `nStar ≠ []`. -/
theorem nvgStepLiteral_drops_interacting :
    (∀ (groups nStar : List (Finset α)) (x : α),
      nStar ≠ [] → nvgStepLiteral groups nStar x = groups) ∧
    (∀ g ∈ nvgStepLiteral [({0} : Finset (Fin 2))] [({0} : Finset (Fin 2))] (1 : Fin 2),
      (1 : Fin 2) ∉ g) :=
  ⟨fun _ _ _ hNe ↦ by
      simp [nvgStepLiteral, beq_eq_false_iff_ne.mpr (List.length_pos_iff.mpr hNe).ne'], by decide⟩
/-- Three-way NVG group-update step (`|nStar| = 0`, `= 1`, `> 1`). -/
def nvgStep (groups nStar : List (Finset α)) (x : α) : List (Finset α) :=
  match nStar with
  | [] => groups ++ [{x}]
  | [g₀] => (groups.filter fun g ↦ g != g₀) ++ [insert x g₀]
  | g₁ :: g₂ :: rest => let ns := g₁ :: g₂ :: rest
    (groups.filter fun g ↦ !ns.contains g) ++ [insert x (rgdGroupUnion ns)]
/-- Unified merge formula across all three branches of `nvgStep`. -/
theorem nvgStep_eq_merge (groups nStar : List (Finset α)) (x : α) :
    nvgStep groups nStar x =
      (groups.filter fun g ↦ !nStar.contains g) ++ [insert x (rgdGroupUnion nStar)] := by
  match nStar with
  | [] => simp [nvgStep]
  | [g₀] =>
    simp only [nvgStep, rgdGroupUnion_cons, rgdGroupUnion_nil, Finset.union_empty]
    congr 1; refine List.filter_congr fun g _ ↦ ?_; by_cases h : g = g₀ <;> simp [h]
  | g₁ :: g₂ :: rest => rfl
private lemma nvgSetInteracts_union (adj : α → α → Bool) (x : α) (U₁ U₂ : Finset α) :
    nvgSetInteracts adj x (U₁ ∪ U₂) = (nvgSetInteracts adj x U₁ || nvgSetInteracts adj x U₂) := by
  simp [nvgSetInteracts_def, or_and_right, exists_or]
/-- Sequential non-separable variable grouping (`NVG`) over a list of variables. -/
def nvgRun (adj : α → α → Bool) : List α → List (Finset α)
  | [] => []
  | v :: vs =>
    vs.foldl (fun groups x ↦ nvgStep groups (rgdFindGroups (nvgSetInteracts adj x) groups) x) [{v}]
@[simp, grind =] theorem nvgRun_nil (adj : α → α → Bool) : nvgRun adj [] = [] := by rfl
theorem nvgRun_cons (adj : α → α → Bool) (v : α) (vs : List α) :
    nvgRun adj (v :: vs) =
      vs.foldl (fun groups x ↦ nvgStep groups (rgdFindGroups (nvgSetInteracts adj x) groups) x)
        [{v}] := by rfl
private structure NvgInvariant (adj : α → α → Bool) (S : Finset α)
    (groups : List (Finset α)) : Prop where
  nonempty : ∀ g ∈ groups, g.Nonempty
  union_eq : rgdGroupUnion groups = S
  pairwise_disj : groups.Pairwise Disjoint
  same_group_iff : ∀ u v, (∃ g ∈ groups, u ∈ g ∧ v ∈ g) ↔ nvgReachableOn adj S u v
private lemma nvgStep_preserves_invariant {adj : α → α → Bool}
    (hSymm : ∀ a b, adj a b = adj b a) {S : Finset α} {groups : List (Finset α)} {x : α}
    (hxS : x ∉ S) (hInv : NvgInvariant adj S groups) :
    NvgInvariant adj (insert x S)
      (nvgStep groups (rgdFindGroups (nvgSetInteracts adj x) groups) x) := by
  let p : Finset α → Bool := nvgSetInteracts adj x
  have hRGDEq := rgdFindGroups_eq_filter (nvgSetInteracts_empty adj x)
    (nvgSetInteracts_union adj x) groups
  let nStar := groups.filter p; let kept := groups.filter (fun g ↦ !p g)
  let gNew := insert x (rgdGroupUnion nStar)
  rw [hRGDEq, nvgStep_eq_merge, show (groups.filter fun g ↦ !nStar.contains g) = kept from
    List.filter_congr fun g hg ↦ by simp [nStar, List.mem_filter, hg]]
  have hPart : rgdGroupUnion kept ∪ rgdGroupUnion nStar = rgdGroupUnion groups := by
    ext u; simp only [Finset.mem_union, mem_rgdGroupUnion, kept, nStar, List.mem_filter]
    refine ⟨by rintro (⟨g, ⟨hg, _⟩, hu⟩ | ⟨g, ⟨hg, _⟩, hu⟩) <;> exact ⟨g, hg, hu⟩, ?_⟩
    rintro ⟨g, hg, hu⟩; cases hpg : p g
    exacts [Or.inl ⟨g, ⟨hg, by simp [hpg]⟩, hu⟩, Or.inr ⟨g, ⟨hg, hpg⟩, hu⟩]
  have hUnion' : rgdGroupUnion (kept ++ [gNew]) = insert x S := by
    rw [rgdGroupUnion_append, rgdGroupUnion_cons, rgdGroupUnion_nil, Finset.union_empty]
    dsimp only [gNew]; rw [Finset.union_insert, hPart, hInv.union_eq]
  have hPair' : (kept ++ [gNew]).Pairwise Disjoint := by
    rw [List.pairwise_append]; refine ⟨hInv.pairwise_disj.filter _,
      List.pairwise_singleton Disjoint gNew, fun g hg g' hg' ↦ ?_⟩
    rw [List.mem_singleton.mp hg']; obtain ⟨hgG, hgNotP⟩ := List.mem_filter.mp hg
    refine Finset.disjoint_left.mpr fun u huG huNew ↦ (Finset.mem_insert.mp huNew).elim
      (fun hux ↦ hxS (hux ▸ hInv.union_eq ▸ mem_rgdGroupUnion.mpr ⟨g, hgG, huG⟩)) fun huNS ↦ ?_
    obtain ⟨h, hhNS, huH⟩ := mem_rgdGroupUnion.mp huNS
    obtain ⟨hhG, hhP⟩ := List.mem_filter.mp hhNS
    exact absurd (pairwise_disjoint_eq hInv.pairwise_disj hgG hhG huG huH ▸ hhP)
      (by simpa using hgNotP)
  have hAdjX {z : α} (hz : z ∈ insert x S) (hxz : adj x z = true) : z ∈ gNew := by
    rcases Finset.mem_insert.mp hz with rfl | hzS
    · exact Finset.mem_insert_self z _
    · obtain ⟨h, hh, hzH⟩ := mem_rgdGroupUnion.mp (hInv.union_eq.symm ▸ hzS)
      exact Finset.mem_insert_of_mem (mem_rgdGroupUnion.mpr
        ⟨h, List.mem_filter.mpr ⟨hh, by simpa [p] using ⟨z, hzH, hxz⟩⟩, hzH⟩)
  have hEdge {a b : α} (ha : a ∈ insert x S) (hb : b ∈ insert x S) (hab : adj a b = true) :
      ∃ h ∈ kept ++ [gNew], a ∈ h ∧ b ∈ h := by
    rcases Finset.mem_insert.mp ha with rfl | haS
    · exact ⟨gNew, by simp, Finset.mem_insert_self a _, hAdjX hb hab⟩
    · rcases Finset.mem_insert.mp hb with rfl | hbS
      · exact ⟨gNew, by simp, hAdjX ha (hSymm a b ▸ hab), Finset.mem_insert_self b _⟩
      · obtain ⟨h, hh, haH, hbH⟩ := (hInv.same_group_iff a b).mpr
          ⟨haS, hbS, .single ⟨haS, hbS, hab⟩⟩
        cases hph : p h
        · exact ⟨h, List.mem_append_left _ (List.mem_filter.mpr ⟨hh, by simp [hph]⟩), haH, hbH⟩
        · exact ⟨gNew, by simp, Finset.mem_insert_of_mem (mem_rgdGroupUnion.mpr
            ⟨h, List.mem_filter.mpr ⟨hh, hph⟩, haH⟩), Finset.mem_insert_of_mem
            (mem_rgdGroupUnion.mpr ⟨h, List.mem_filter.mpr ⟨hh, hph⟩, hbH⟩)⟩
  refine ⟨fun g hg ↦ (List.mem_append.mp hg).elim (fun h ↦ hInv.nonempty g (List.mem_filter.mp h).1)
    (fun h ↦ List.mem_singleton.mp h ▸ ⟨x, Finset.mem_insert_self x _⟩), hUnion', hPair',
    fun u v ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨g, hg, hu, hv⟩; rcases List.mem_append.mp hg with hgKept | hgSing
    · exact nvgReachableOn_mono (Finset.subset_insert x S)
        ((hInv.same_group_iff u v).mp ⟨g, (List.mem_filter.mp hgKept).1, hu, hv⟩)
    · rw [List.mem_singleton.mp hgSing] at hu hv
      have hToNew (z : α) (hz : z ∈ gNew) : nvgReachableOn adj (insert x S) x z := by
        rcases Finset.mem_insert.mp hz with rfl | hzNS
        · exact ⟨Finset.mem_insert_self z S, Finset.mem_insert_self z S, .refl⟩
        · obtain ⟨h, hhNS, hzH⟩ := mem_rgdGroupUnion.mp hzNS
          obtain ⟨hhG, hhP⟩ := List.mem_filter.mp hhNS
          obtain ⟨w, hwH, hxw⟩ : ∃ w ∈ h, adj x w = true := by simpa [p] using hhP
          have hwz := nvgReachableOn_mono (Finset.subset_insert x S)
            ((hInv.same_group_iff w z).mp ⟨h, hhG, hwH, hzH⟩)
          exact ⟨Finset.mem_insert_self x S, hwz.2.1,
            .head ⟨Finset.mem_insert_self x S, hwz.1, hxw⟩ hwz.2.2⟩
      have hux := nvgReachableOn_symm hSymm (hToNew u hu); have hxv := hToNew v hv
      exact ⟨hux.1, hxv.2.1, hux.2.2.trans hxv.2.2⟩
  · rintro ⟨huS', -, hPath⟩
    obtain ⟨g, hg, huG⟩ := mem_rgdGroupUnion.mp (hUnion'.symm ▸ huS')
    refine ⟨g, hg, huG, ?_⟩
    induction hPath with | refl => exact huG | tail _ hbc ih =>
      obtain ⟨h, hh, hbH, hcH⟩ := hEdge hbc.1 hbc.2.1 hbc.2.2
      exact pairwise_disjoint_eq hPair' hg hh ih hbH ▸ hcH
private lemma nvgFoldl_invariant {adj : α → α → Bool} (hSymm : ∀ a b, adj a b = adj b a) :
    ∀ (vs : List α) (S : Finset α) (groups : List (Finset α)),
      vs.Nodup → (∀ z ∈ vs, z ∉ S) → NvgInvariant adj S groups →
      NvgInvariant adj (S ∪ vs.toFinset)
        (vs.foldl (fun gs x ↦ nvgStep gs (rgdFindGroups (nvgSetInteracts adj x) gs) x) groups)
  | [], S, _, _, _, hInv => by simpa using hInv
  | x :: vs, S, groups, hNodup, hDisj, hInv => by
    obtain ⟨hxVs, hNodupVs⟩ := List.nodup_cons.mp hNodup
    have hDisjVs : ∀ z ∈ vs, z ∉ insert x S := fun z hz hzMem ↦
      (Finset.mem_insert.mp hzMem).elim (fun hzx ↦ hxVs (hzx ▸ hz))
        (hDisj z (List.mem_cons_of_mem x hz))
    have ih := nvgFoldl_invariant hSymm vs (insert x S) _ hNodupVs hDisjVs
      (nvgStep_preserves_invariant hSymm (hDisj x List.mem_cons_self) hInv)
    rwa [List.foldl_cons, ← show insert x S ∪ vs.toFinset = S ∪ (x :: vs).toFinset by ext z; simp]
/-- Connected-component decomposition theorem for `nvgRun` under symmetric `adj`. -/
theorem nvgRun_connected_components {adj : α → α → Bool} (hSymm : ∀ a b, adj a b = adj b a)
    {vs : List α} (hNodup : vs.Nodup) :
    (∀ g ∈ nvgRun adj vs, g.Nonempty) ∧ rgdGroupUnion (nvgRun adj vs) = vs.toFinset ∧
      (nvgRun adj vs).Pairwise Disjoint ∧
      ∀ u v, (∃ g ∈ nvgRun adj vs, u ∈ g ∧ v ∈ g) ↔ nvgReachableOn adj vs.toFinset u v := by
  match vs with
  | [] => exact ⟨by simp [nvgRun], by simp [nvgRun], List.Pairwise.nil, by simp [nvgRun]⟩
  | v :: rest =>
    obtain ⟨hvRest, hNodupRest⟩ := List.nodup_cons.mp hNodup
    have hBase : NvgInvariant adj {v} [{v}] :=
      ⟨fun g hg ↦ List.mem_singleton.mp hg ▸ ⟨v, Finset.mem_singleton_self v⟩, by simp,
        List.pairwise_singleton Disjoint {v}, fun a b ↦ by
          simp only [List.mem_singleton, exists_eq_left, Finset.mem_singleton, nvgReachableOn_iff]
          exact ⟨by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, .refl⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩⟩
    have hInv := nvgFoldl_invariant hSymm rest {v} [{v}] hNodupRest
      (fun z hz hzv ↦ hvRest (Finset.mem_singleton.mp hzv ▸ hz)) hBase
    rw [show ({v} : Finset α) ∪ rest.toFinset = (v :: rest).toFinset by ext z; simp] at hInv
    exact ⟨hInv.nonempty, hInv.union_eq, hInv.pairwise_disj, hInv.same_group_iff⟩
end RGDAndNVG
end Stage4RGDAndNVG

/-! ### 3. Top-Level CSG Pipeline and Coordinate Partition Theorem -/
section TopLevelCSG
/-- Complete decomposition output `(s1, s2, s3, groups)` produced by CSG. -/
@[ext] structure CsgOutput (D : ℕ) where
  /-- Additively separable coordinates identified by finite differences. -/
  s1 : Finset (Fin D)
  /-- Multiplicatively separable coordinates identified by MSVD. -/
  s2 : Finset (Fin D)
  /-- Non-additive, non-multiplicative generally separable coordinates identified by GSVD. -/
  s3 : Finset (Fin D)
  /-- Mutually exclusive groups of non-separable coordinates formed by NVG. -/
  groups : List (Finset (Fin D))
/-- Intermediate Stage 1–2 classification and context-archive state `(s1, s2, cv, cArc)`. -/
structure CsgArchiveState (D : ℕ) where
  /-- Additively separable coordinates collected so far. -/
  s1 : Finset (Fin D)
  /-- Multiplicatively separable coordinates collected so far. -/
  s2 : Finset (Fin D)
  /-- Running context vector updated at non-additive, non-multiplicative coordinates. -/
  cv : Fin D → ℝ
  /-- Archival matrix storing the running context vector for each coordinate. -/
  cArc : Fin D → Fin D → ℝ
variable {D : ℕ}
/-- Single-coordinate update step for the reverse-order Stage 1–2 scan and archival matrix. -/
noncomputable def csgArchiveStep (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (ε₁ ε₂ : ℝ)
    (gssMin : Fin D → (Fin D → ℝ) → ℝ) (st : CsgArchiveState D) (i : Fin D) : CsgArchiveState D :=
  if csgBeta1 f lb ub i < ε₁ then { st with s1 := insert i st.s1 }
  else if msvdBeta2 f lb ub i < ε₂ then { st with s2 := insert i st.s2 }
  else let cv' := coordReplace st.cv i (gssMin i st.cv)
    { st with cv := cv', cArc := Function.update st.cArc i cv' }
theorem csgArchiveStep_def (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (ε₁ ε₂ : ℝ)
    (gssMin : Fin D → (Fin D → ℝ) → ℝ) (st : CsgArchiveState D) (i : Fin D) :
    csgArchiveStep f lb ub ε₁ ε₂ gssMin st i =
      if csgBeta1 f lb ub i < ε₁ then { st with s1 := insert i st.s1 }
      else if msvdBeta2 f lb ub i < ε₂ then { st with s2 := insert i st.s2 }
      else let cv' := coordReplace st.cv i (gssMin i st.cv)
        { st with cv := cv', cArc := Function.update st.cArc i cv' } := by rfl
/-- Reverse-order Stage 1–2 separability scan and context-archive builder from `midpointContext`. -/
noncomputable def csgBuildArchive (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (ε₁ ε₂ : ℝ)
    (gssMin : Fin D → (Fin D → ℝ) → ℝ) : CsgArchiveState D :=
  ((List.finRange D).reverse).foldl (csgArchiveStep f lb ub ε₁ ε₂ gssMin)
    { s1 := ∅, s2 := ∅, cv := midpointContext lb ub, cArc := fun _ ↦ midpointContext lb ub }
theorem csgBuildArchive_def (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (ε₁ ε₂ : ℝ)
    (gssMin : Fin D → (Fin D → ℝ) → ℝ) : csgBuildArchive f lb ub ε₁ ε₂ gssMin =
      ((List.finRange D).reverse).foldl (csgArchiveStep f lb ub ε₁ ε₂ gssMin)
        { s1 := ∅, s2 := ∅, cv := midpointContext lb ub, cArc := fun _ ↦ midpointContext lb ub } :=
  by rfl
private lemma mem_csgArchiveStep (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (ε₁ ε₂ : ℝ)
    (gssMin : Fin D → (Fin D → ℝ) → ℝ) (st : CsgArchiveState D) (i j : Fin D) :
    (j ∈ (csgArchiveStep f lb ub ε₁ ε₂ gssMin st i).s1 ↔
      j ∈ st.s1 ∨ j = i ∧ csgBeta1 f lb ub j < ε₁) ∧
    (j ∈ (csgArchiveStep f lb ub ε₁ ε₂ gssMin st i).s2 ↔
      j ∈ st.s2 ∨ j = i ∧ ¬ csgBeta1 f lb ub j < ε₁ ∧ msvdBeta2 f lb ub j < ε₂) := by
  by_cases hji : j = i
  · subst hji; dsimp [csgArchiveStep]; split_ifs <;> simp_all
  · dsimp [csgArchiveStep]; split_ifs <;> simp [hji]
private lemma foldl_csgArchiveStep_mem (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (ε₁ ε₂ : ℝ)
    (gssMin : Fin D → (Fin D → ℝ) → ℝ) :
    ∀ (coords : List (Fin D)) (st : CsgArchiveState D) (j : Fin D),
      let st' := coords.foldl (csgArchiveStep f lb ub ε₁ ε₂ gssMin) st
      (j ∈ st'.s1 ↔ j ∈ st.s1 ∨ j ∈ coords ∧ csgBeta1 f lb ub j < ε₁) ∧
      (j ∈ st'.s2 ↔ j ∈ st.s2 ∨ j ∈ coords ∧ ¬ csgBeta1 f lb ub j < ε₁ ∧ msvdBeta2 f lb ub j < ε₂)
  | [], _, _ => by simp
  | i :: rest, st, j => by
    obtain ⟨ih1, ih2⟩ := foldl_csgArchiveStep_mem f lb ub ε₁ ε₂ gssMin rest
      (csgArchiveStep f lb ub ε₁ ε₂ gssMin st i) j
    obtain ⟨hs1, hs2⟩ := mem_csgArchiveStep f lb ub ε₁ ε₂ gssMin st i j
    simp only [List.foldl_cons, List.mem_cons, or_and_right]
    refine ⟨?_, ?_⟩
    · rw [ih1, hs1, or_assoc]
    · rw [ih2, hs2, or_assoc]
@[simp, grind =] theorem mem_s1_csgBuildArchive_iff {f : (Fin D → ℝ) → ℝ} {lb ub : Fin D → ℝ}
    {ε₁ ε₂ : ℝ} {gssMin : Fin D → (Fin D → ℝ) → ℝ} {j : Fin D} :
    j ∈ (csgBuildArchive f lb ub ε₁ ε₂ gssMin).s1 ↔ csgBeta1 f lb ub j < ε₁ := by
  simpa [csgBuildArchive_def, List.mem_reverse, List.mem_finRange] using
    (foldl_csgArchiveStep_mem f lb ub ε₁ ε₂ gssMin (List.finRange D).reverse
      { s1 := ∅, s2 := ∅, cv := midpointContext lb ub, cArc := fun _ ↦ midpointContext lb ub } j).1
@[simp, grind =] theorem mem_s2_csgBuildArchive_iff {f : (Fin D → ℝ) → ℝ} {lb ub : Fin D → ℝ}
    {ε₁ ε₂ : ℝ} {gssMin : Fin D → (Fin D → ℝ) → ℝ} {j : Fin D} :
    j ∈ (csgBuildArchive f lb ub ε₁ ε₂ gssMin).s2 ↔
      ¬ csgBeta1 f lb ub j < ε₁ ∧ msvdBeta2 f lb ub j < ε₂ := by
  simpa [csgBuildArchive_def, List.mem_reverse, List.mem_finRange] using
    (foldl_csgArchiveStep_mem f lb ub ε₁ ε₂ gssMin (List.finRange D).reverse
      { s1 := ∅, s2 := ∅, cv := midpointContext lb ub, cArc := fun _ ↦ midpointContext lb ub } j).2
/-- Disjointness of `s1` and `s2` produced by `csgBuildArchive`. -/
theorem csgBuildArchive_disjoint_s1_s2 (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (ε₁ ε₂ : ℝ) (gssMin : Fin D → (Fin D → ℝ) → ℝ) :
    Disjoint (csgBuildArchive f lb ub ε₁ ε₂ gssMin).s1
      (csgBuildArchive f lb ub ε₁ ε₂ gssMin).s2 :=
  Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
    (mem_s2_csgBuildArchive_iff.mp hj2).1 (mem_s1_csgBuildArchive_iff.mp hj1)
private lemma csgArchiveStep_midpoint (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (ε₁ ε₂ : ℝ)
    (gssMin : Fin D → (Fin D → ℝ) → ℝ) {j : Fin D}
    (hj : csgBeta1 f lb ub j < ε₁ ∨ msvdBeta2 f lb ub j < ε₂) (st : CsgArchiveState D) (i : Fin D)
    (hcv : st.cv j = midpointContext lb ub j) (hrow : st.cArc j = midpointContext lb ub)
    (hcol : ∀ k : Fin D, st.cArc k j = midpointContext lb ub j) :
    let st' := csgArchiveStep f lb ub ε₁ ε₂ gssMin st i
    st'.cv j = midpointContext lb ub j ∧ st'.cArc j = midpointContext lb ub ∧
      ∀ k : Fin D, st'.cArc k j = midpointContext lb ub j := by
  dsimp only [csgArchiveStep]; split_ifs with h1 h2
  exacts [⟨hcv, hrow, hcol⟩, ⟨hcv, hrow, hcol⟩, by
    have hji : j ≠ i := fun hEq ↦ hj.elim (fun h ↦ h1 (hEq ▸ h)) (fun h ↦ h2 (hEq ▸ h))
    refine ⟨by simpa [coordReplace_ne st.cv _ hji] using hcv,
      by simpa [Function.update_of_ne hji] using hrow, fun k ↦ ?_⟩
    by_cases hki : k = i
    · subst hki; simpa [coordReplace_ne st.cv _ hji] using hcv
    · simpa [Function.update_of_ne hki] using hcol k]
private lemma foldl_csgArchiveStep_midpoint (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ) (ε₁ ε₂ : ℝ)
    (gssMin : Fin D → (Fin D → ℝ) → ℝ) {j : Fin D}
    (hj : csgBeta1 f lb ub j < ε₁ ∨ msvdBeta2 f lb ub j < ε₂) :
    ∀ (coords : List (Fin D)) (st : CsgArchiveState D),
      st.cv j = midpointContext lb ub j → st.cArc j = midpointContext lb ub →
      (∀ k : Fin D, st.cArc k j = midpointContext lb ub j) →
      let st' := coords.foldl (csgArchiveStep f lb ub ε₁ ε₂ gssMin) st
      st'.cv j = midpointContext lb ub j ∧ st'.cArc j = midpointContext lb ub ∧
        ∀ k : Fin D, st'.cArc k j = midpointContext lb ub j
  | [], _, hcv, hrow, hcol => ⟨hcv, hrow, hcol⟩
  | i :: rest, st, hcv, hrow, hcol =>
    let ⟨c1, r1, l1⟩ := csgArchiveStep_midpoint f lb ub ε₁ ε₂ gssMin hj st i hcv hrow hcol
    foldl_csgArchiveStep_midpoint f lb ub ε₁ ε₂ gssMin hj rest _ c1 r1 l1
/-- Midpoint retention on `s1 ∪ s2` across `st.cv` and `st.cArc`. -/
theorem csgBuildArchive_midpoint_retention (f : (Fin D → ℝ) → ℝ) (lb ub : Fin D → ℝ)
    (ε₁ ε₂ : ℝ) (gssMin : Fin D → (Fin D → ℝ) → ℝ) {j : Fin D}
    (hj : j ∈ (csgBuildArchive f lb ub ε₁ ε₂ gssMin).s1 ∪
      (csgBuildArchive f lb ub ε₁ ε₂ gssMin).s2) :
    let st := csgBuildArchive f lb ub ε₁ ε₂ gssMin
    st.cv j = midpointContext lb ub j ∧ st.cArc j = midpointContext lb ub ∧
      ∀ k : Fin D, st.cArc k j = midpointContext lb ub j :=
  foldl_csgArchiveStep_midpoint f lb ub ε₁ ε₂ gssMin ((Finset.mem_union.mp hj).imp
    mem_s1_csgBuildArchive_iff.mp fun h2 ↦ (mem_s2_csgBuildArchive_iff.mp h2).2)
    (List.finRange D).reverse
    { s1 := ∅, s2 := ∅, cv := midpointContext lb ub, cArc := fun _ ↦ midpointContext lb ub }
    rfl rfl fun _ ↦ rfl
/-- Top-level CSG assembler filtering `Finset.univ \ (s1 ∪ s2)` into `s3` and `nvgRun adj`. -/
def csgDecompose (s1 s2 : Finset (Fin D)) (gsvdPred : Fin D → Bool)
    (adj : Fin D → Fin D → Bool) : CsgOutput D :=
  let rem12 := Finset.univ \ (s1 ∪ s2)
  { s1 := s1, s2 := s2, s3 := rem12.filter (fun i ↦ gsvdPred i),
    groups := nvgRun adj ((rem12.filter (fun i ↦ !gsvdPred i)).sort (· ≤ ·)) }
theorem csgDecompose_def (s1 s2 : Finset (Fin D)) (gsvdPred : Fin D → Bool)
    (adj : Fin D → Fin D → Bool) : csgDecompose s1 s2 gsvdPred adj =
      let rem12 := Finset.univ \ (s1 ∪ s2)
      { s1 := s1, s2 := s2, s3 := rem12.filter (fun i ↦ gsvdPred i),
        groups := nvgRun adj ((rem12.filter (fun i ↦ !gsvdPred i)).sort (· ≤ ·)) } := by rfl
@[simp, grind =] theorem csgDecompose_s1 (s1 s2 : Finset (Fin D)) (gsvdPred : Fin D → Bool)
    (adj : Fin D → Fin D → Bool) : (csgDecompose s1 s2 gsvdPred adj).s1 = s1 := by rfl
@[simp, grind =] theorem csgDecompose_s2 (s1 s2 : Finset (Fin D)) (gsvdPred : Fin D → Bool)
    (adj : Fin D → Fin D → Bool) : (csgDecompose s1 s2 gsvdPred adj).s2 = s2 := by rfl
@[simp, grind =] theorem csgDecompose_s3 (s1 s2 : Finset (Fin D)) (gsvdPred : Fin D → Bool)
    (adj : Fin D → Fin D → Bool) :
    (csgDecompose s1 s2 gsvdPred adj).s3 = (Finset.univ \ (s1 ∪ s2)).filter (fun i ↦ gsvdPred i) :=
  by rfl
@[simp, grind =] theorem csgDecompose_groups (s1 s2 : Finset (Fin D)) (gsvdPred : Fin D → Bool)
    (adj : Fin D → Fin D → Bool) : (csgDecompose s1 s2 gsvdPred adj).groups =
      nvgRun adj (((Finset.univ \ (s1 ∪ s2)).filter (fun i ↦ !gsvdPred i)).sort (· ≤ ·)) := by rfl
/-- Structural coordinate-partition theorem for `csgDecompose` under `Disjoint s1 s2` and
symmetric `adj`. -/
theorem csgDecompose_partitions_coords {s1 s2 : Finset (Fin D)} (hDisj12 : Disjoint s1 s2)
    (gsvdPred : Fin D → Bool) {adj : Fin D → Fin D → Bool} (hSymm : ∀ a b, adj a b = adj b a) :
    let out := csgDecompose s1 s2 gsvdPred adj
    let V := (Finset.univ \ (s1 ∪ s2)).filter (fun i ↦ !gsvdPred i)
    Disjoint out.s1 out.s2 ∧ Disjoint out.s1 out.s3 ∧ Disjoint out.s2 out.s3 ∧
      Disjoint out.s1 (rgdGroupUnion out.groups) ∧ Disjoint out.s2 (rgdGroupUnion out.groups) ∧
      Disjoint out.s3 (rgdGroupUnion out.groups) ∧ (∀ g ∈ out.groups, g.Nonempty) ∧
      out.groups.Pairwise Disjoint ∧ rgdGroupUnion out.groups = V ∧
      out.s1 ∪ out.s2 ∪ out.s3 ∪ rgdGroupUnion out.groups = Finset.univ ∧
      ∀ u v, (∃ g ∈ out.groups, u ∈ g ∧ v ∈ g) ↔ nvgReachableOn adj V u v := by
  intro out V; have hToFin : (V.sort (· ≤ ·)).toFinset = V := by ext x; simp
  obtain ⟨hNe, hUnionV, hPairDisj, hReach⟩ :=
    nvgRun_connected_components hSymm (Finset.sort_nodup V (· ≤ ·))
  rw [hToFin] at hUnionV hReach
  change Disjoint s1 s2 ∧ Disjoint s1 ((Finset.univ \ (s1 ∪ s2)).filter (fun i ↦ gsvdPred i)) ∧
    Disjoint s2 ((Finset.univ \ (s1 ∪ s2)).filter (fun i ↦ gsvdPred i)) ∧
    Disjoint s1 (rgdGroupUnion (nvgRun adj (V.sort (· ≤ ·)))) ∧
    Disjoint s2 (rgdGroupUnion (nvgRun adj (V.sort (· ≤ ·)))) ∧
    Disjoint ((Finset.univ \ (s1 ∪ s2)).filter (fun i ↦ gsvdPred i))
      (rgdGroupUnion (nvgRun adj (V.sort (· ≤ ·)))) ∧ _
  rw [hUnionV]
  refine ⟨hDisj12, Finset.disjoint_left.mpr fun i h1 h3 ↦ by simp [h1] at h3,
    Finset.disjoint_left.mpr fun i h2 h3 ↦ by simp [h2] at h3,
    Finset.disjoint_left.mpr fun i h1 hV ↦ by simp [V, h1] at hV,
    Finset.disjoint_left.mpr fun i h2 hV ↦ by simp [V, h2] at hV,
    Finset.disjoint_left.mpr fun i h3 hV ↦ by
      simp only [V, Finset.mem_filter] at h3 hV; simp [h3.2] at hV,
    hNe, hPairDisj, hUnionV, ?_, hReach⟩
  ext i; simp only [out, csgDecompose_def, Finset.mem_union, Finset.mem_filter,
    Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
  rw [hUnionV]
  simp only [V, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ,
    true_and, Bool.not_eq_true']
  by_cases h12 : i ∈ s1 ∨ i ∈ s2
  · exact Or.inl (Or.inl h12)
  · cases gsvdPred i <;> [exact Or.inr ⟨h12, rfl⟩; exact Or.inl (Or.inr ⟨h12, rfl⟩)]
end TopLevelCSG

/-! ### 4. Computational Complexity and Golden-Section Contraction Bounds -/
section ComplexityAndGSS
open scoped goldenRatio
/-- Stage-1 additive detection evaluation count `2n + 2`. -/
def csgStage1FEs (n : ℕ) : ℕ := 2 * n + 2
theorem csgStage1FEs_def (n : ℕ) : csgStage1FEs n = 2 * n + 2 := by rfl
/-- Unoptimized multiplicative detection evaluation count `8 * (n - p)` without fitness reuse. -/
def csgStage2NaiveFEs (n p : ℕ) : ℕ := 8 * (n - p)
theorem csgStage2NaiveFEs_def (n p : ℕ) : csgStage2NaiveFEs n p = 8 * (n - p) := by rfl
/-- Stage-2 MSVD evaluation count `4 * (n - p)` reusing four Stage-1 boundary evaluations. -/
def csgStage2FEs (n p : ℕ) : ℕ := 4 * (n - p)
theorem csgStage2FEs_def (n p : ℕ) : csgStage2FEs n p = 4 * (n - p) := by rfl
/-- Fitness reuse halves the Stage-2 MSVD evaluation count. -/
theorem csgStage2FEs_mul_two_eq_naive (n p : ℕ) : 2 * csgStage2FEs n p = csgStage2NaiveFEs n p := by
  rw [csgStage2FEs_def, csgStage2NaiveFEs_def]; omega
/-- Golden section search evaluation budget `k * (n - p - q)` across remaining variables. -/
def csgStage3GssFEs (n p q k : ℕ) : ℕ := k * (n - p - q)
theorem csgStage3GssFEs_def (n p q k : ℕ) : csgStage3GssFEs n p q k = k * (n - p - q) := by rfl
/-- Stage-3 GSVD evaluation count `3 * (n - p - q)` across remaining variables. -/
def csgStage3GsvdFEs (n p q : ℕ) : ℕ := 3 * (n - p - q)
theorem csgStage3GsvdFEs_def (n p q : ℕ) : csgStage3GsvdFEs n p q = 3 * (n - p - q) := by rfl
/-- Total evaluation count across all three separable-variable stages of CSG. -/
def csgSeparableStagesFEs (n p q k : ℕ) : ℕ :=
  csgStage1FEs n + csgStage2FEs n p + csgStage3GssFEs n p q k + csgStage3GsvdFEs n p q
theorem csgSeparableStagesFEs_def (n p q k : ℕ) : csgSeparableStagesFEs n p q k =
    csgStage1FEs n + csgStage2FEs n p + csgStage3GssFEs n p q k + csgStage3GsvdFEs n p q := by rfl
/-- Evaluation counts `9n + 2` (detection) and `(9 + k)n + 2` (with GSS) when `p = q = 0`. -/
theorem csgDetectionFEs_no_separable (n k : ℕ) :
    csgStage1FEs n + csgStage2FEs n 0 + csgStage3GsvdFEs n 0 0 = 9 * n + 2 ∧
      csgSeparableStagesFEs n 0 0 k = (9 + k) * n + 2 := by
  simp only [csgStage1FEs_def, csgStage2FEs_def, csgStage3GsvdFEs_def, csgStage3GssFEs_def,
    csgSeparableStagesFEs_def, Nat.sub_zero]; exact ⟨by ring, by ring⟩
/-- Evaluation count `4002` when `n = 1000`, `p = 500`, and `q = 500`. -/
theorem csgSeparableStagesFEs_bms_f1_f2 (k : ℕ) : csgSeparableStagesFEs 1000 500 500 k = 4002 := by
  simp [csgSeparableStagesFEs_def, csgStage1FEs_def, csgStage2FEs_def, csgStage3GssFEs_def,
    csgStage3GsvdFEs_def]
/-- Total number of `rgdFindGroups` interaction tests executed during `nvgRun adj vs`. -/
def nvgTotalQueries {α : Type*} [DecidableEq α] (adj : α → α → Bool) : List α → ℕ
  | [] => 0
  | v :: vs => (vs.foldl (fun (acc : List (Finset α) × ℕ) x ↦
      (nvgStep acc.1 (rgdFindGroups (nvgSetInteracts adj x) acc.1) x,
        acc.2 + rgdQueryCount (nvgSetInteracts adj x) acc.1)) ([{v}], 0)).2
private lemma nvgFoldl_queries_le {α : Type*} [DecidableEq α] (adj : α → α → Bool) (cap : ℕ)
    (hSymm : ∀ a b, adj a b = adj b a) :
    ∀ (vs : List α) (S : Finset α) (groups : List (Finset α)) (accQ : ℕ),
      vs.Nodup → (∀ z ∈ vs, z ∉ S) → NvgInvariant adj S groups →
      groups ≠ [] → groups.length + vs.length ≤ cap →
      (∀ a ∈ S ∪ vs.toFinset, ∀ b ∈ S ∪ vs.toFinset, ∀ c ∈ S ∪ vs.toFinset,
        adj a b = true → adj b c = true → adj a c = true) →
      (vs.foldl (fun (st : List (Finset α) × ℕ) x ↦
        (nvgStep st.1 (rgdFindGroups (nvgSetInteracts adj x) st.1) x,
          st.2 + rgdQueryCount (nvgSetInteracts adj x) st.1)) (groups, accQ)).2 ≤
        accQ + vs.length * (1 + 2 * Nat.clog 2 cap)
  | [], _, _, _, _, _, _, _, _, _ => by simp
  | x :: vs, S, groups, accQ, hNodup, hDisj, hInv, hNe, hCap, hTrans => by
    obtain ⟨hxVs, hNodupVs⟩ := List.nodup_cons.mp hNodup
    have hxS : x ∉ S := hDisj x List.mem_cons_self
    have hxDom : x ∈ S ∪ (x :: vs).toFinset := Finset.mem_union_right S (by simp)
    have hSub : (groups.filter (nvgSetInteracts adj x)).length ≤ 1 := by
      have hNodupG : groups.Nodup := List.pairwise_iff_forall_sublist.mpr fun {g₁ g₂} hsub ↦ by
        obtain ⟨u, hu⟩ := hInv.nonempty g₁ (hsub.subset List.mem_cons_self)
        exact fun hEq ↦ Finset.disjoint_left.mp
          (List.pairwise_iff_forall_sublist.mp hInv.pairwise_disj hsub) hu (hEq ▸ hu)
      have hSubF : (groups.filter (nvgSetInteracts adj x)).Nodup := hNodupG.filter _
      have hEqOf : ∀ g₁ ∈ groups.filter (nvgSetInteracts adj x),
          ∀ g₂ ∈ groups.filter (nvgSetInteracts adj x), g₁ = g₂ := by
        intro g₁ hg₁ g₂ hg₂
        obtain ⟨hg₁G, hp₁⟩ := List.mem_filter.mp hg₁
        obtain ⟨hg₂G, hp₂⟩ := List.mem_filter.mp hg₂
        obtain ⟨u₁, hu₁, hxu₁⟩ := (nvgSetInteracts_eq_true_iff).mp hp₁
        obtain ⟨u₂, hu₂, hxu₂⟩ := (nvgSetInteracts_eq_true_iff).mp hp₂
        have hu₁S : u₁ ∈ S := hInv.union_eq ▸ mem_rgdGroupUnion.mpr ⟨g₁, hg₁G, hu₁⟩
        have hu₂S : u₂ ∈ S := hInv.union_eq ▸ mem_rgdGroupUnion.mpr ⟨g₂, hg₂G, hu₂⟩
        have hu₁₂ : adj u₁ u₂ = true := hTrans u₁ (Finset.mem_union_left _ hu₁S)
          x hxDom u₂ (Finset.mem_union_left _ hu₂S) (hSymm x u₁ ▸ hxu₁) hxu₂
        obtain ⟨g', hg', hu₁g', hu₂g'⟩ :=
          (hInv.same_group_iff u₁ u₂).mpr ⟨hu₁S, hu₂S, .single ⟨hu₁S, hu₂S, hu₁₂⟩⟩
        exact (pairwise_disjoint_eq hInv.pairwise_disj hg₁G hg' hu₁ hu₁g').trans
          (pairwise_disjoint_eq hInv.pairwise_disj hg' hg₂G hu₂g' hu₂)
      match hfl : groups.filter (nvgSetInteracts adj x) with
      | [] => simp
      | [_] => simp
      | g₁ :: g₂ :: _ =>
        rw [hfl] at hSubF hEqOf
        exact absurd ((hEqOf g₁ List.mem_cons_self g₂
          (List.mem_cons_of_mem _ List.mem_cons_self)).symm ▸ List.mem_cons_self)
          (List.nodup_cons.mp hSubF).1
    have hLenGs : groups.length ≤ cap := by simp at hCap; omega
    have hQ := (rgdQueryCount_le_of_subsingleton (nvgSetInteracts_empty adj x)
      (nvgSetInteracts_union adj x) hNe hSub).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 hLenGs)) 1)
    let gs' := nvgStep groups (rgdFindGroups (nvgSetInteracts adj x) groups) x
    have hNe' : gs' ≠ [] := by dsimp only [gs']; rw [nvgStep_eq_merge]; simp
    have hLen' : gs'.length ≤ groups.length + 1 := by
      dsimp only [gs']; rw [nvgStep_eq_merge, List.length_append, List.length_singleton]
      exact Nat.add_le_add_right (List.length_filter_le _ groups) 1
    have hDisjVs : ∀ z ∈ vs, z ∉ insert x S := fun z hz hzMem ↦
      (Finset.mem_insert.mp hzMem).elim (fun hzx ↦ hxVs (hzx ▸ hz))
        (hDisj z (List.mem_cons_of_mem x hz))
    have hInv' : NvgInvariant adj (insert x S) gs' := nvgStep_preserves_invariant hSymm hxS hInv
    have hDomEq : insert x S ∪ vs.toFinset = S ∪ (x :: vs).toFinset := by
      ext z
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    have ih := nvgFoldl_queries_le adj cap hSymm vs (insert x S) gs'
      (accQ + rgdQueryCount (nvgSetInteracts adj x) groups) hNodupVs hDisjVs hInv' hNe'
      (by simp at hCap; omega) (by simpa only [hDomEq] using hTrans)
    have hMulEq : (x :: vs).length * (1 + 2 * Nat.clog 2 cap) =
        vs.length * (1 + 2 * Nat.clog 2 cap) + (1 + 2 * Nat.clog 2 cap) := by simp [Nat.add_mul]
    dsimp only [gs'] at ih; rw [List.foldl_cons]; dsimp only; rw [hMulEq]; omega
/-- `O(m log m)` query bound for `nvgTotalQueries` under symmetric, transitive interaction on a
duplicate-free coordinate list (matching absence of indirect interactions). -/
theorem nvgTotalQueries_le {α : Type*} [DecidableEq α] (adj : α → α → Bool)
    (hSymm : ∀ a b, adj a b = adj b a) {vs : List α} (hNodup : vs.Nodup)
    (hTrans : ∀ a ∈ vs, ∀ b ∈ vs, ∀ c ∈ vs,
      adj a b = true → adj b c = true → adj a c = true) :
    nvgTotalQueries adj vs ≤ (vs.length - 1) * (1 + 2 * Nat.clog 2 vs.length) := by
  match vs with
  | [] => simp [nvgTotalQueries]
  | v :: rest =>
    obtain ⟨hvRest, hNodupRest⟩ := List.nodup_cons.mp hNodup
    have hBase : NvgInvariant adj {v} [{v}] :=
      ⟨fun g hg ↦ List.mem_singleton.mp hg ▸ ⟨v, Finset.mem_singleton_self v⟩, by simp,
        List.pairwise_singleton Disjoint {v}, fun a b ↦ by
          simp only [List.mem_singleton, exists_eq_left, Finset.mem_singleton, nvgReachableOn_iff]
          exact ⟨by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl, .refl⟩, fun h ↦ ⟨h.1, h.2.1⟩⟩⟩
    have hDomEq : {v} ∪ rest.toFinset = (v :: rest).toFinset := by ext z; simp
    simpa [nvgTotalQueries] using nvgFoldl_queries_le adj (v :: rest).length hSymm rest {v}
      [{v}] 0 hNodupRest (fun z hz hzv ↦ hvRest (Finset.mem_singleton.mp hzv ▸ hz)) hBase
      (by simp) (by simp; omega)
      (fun a ha b hb c hc ↦ by
        rw [hDomEq, List.mem_toFinset] at ha hb hc; exact hTrans a ha b hb c hc)
/-- Golden-section interval contraction ratio `a = (√5 - 1) / 2`. -/
noncomputable def gssContractionRatio : ℝ := (√5 - 1) / 2
theorem gssContractionRatio_def : gssContractionRatio = (√5 - 1) / 2 := by rfl
/-- Exact identity `gssContractionRatio = φ⁻¹`. -/
theorem gssContractionRatio_eq_inv_goldenRatio : gssContractionRatio = φ⁻¹ := by
  rw [gssContractionRatio_def, Real.inv_goldenRatio, Real.goldenConj]; ring
/-- Strict bounds `0 < gssContractionRatio < 1` and `Real.log gssContractionRatio < 0`. -/
theorem gssContractionRatio_bounds :
    0 < gssContractionRatio ∧ gssContractionRatio < 1 ∧ Real.log gssContractionRatio < 0 := by
  rw [gssContractionRatio_eq_inv_goldenRatio]
  have hPos := inv_pos.mpr Real.goldenRatio_pos
  have hLt := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  exact ⟨hPos, hLt, Real.log_neg hPos hLt⟩
/-- Literal GSS iteration formula `⌈log_a ((ε / (ub - lb)) * x)⌉` with unbound factor `x`. -/
noncomputable def gssMaxItersPrinted (lb ub ε x : ℝ) : ℤ :=
  ⌈Real.log ((ε / (ub - lb)) * x) / Real.log gssContractionRatio⌉
theorem gssMaxItersPrinted_def (lb ub ε x : ℝ) : gssMaxItersPrinted lb ub ε x =
    ⌈Real.log ((ε / (ub - lb)) * x) / Real.log gssContractionRatio⌉ := by rfl
/-- Discrepancy witness for `gssMaxItersPrinted` at `x = (ub - lb) / ε > 0` when `ε < ub - lb`. -/
theorem gssMaxItersPrinted_stray_factor_zero {lb ub ε : ℝ} (h : lb < ub) (hε : 0 < ε)
    (hLt : ε < ub - lb) : 0 < (ub - lb) / ε ∧
      gssMaxItersPrinted lb ub ε ((ub - lb) / ε) = 0 ∧
      ε < (GoldenSection.Bracket.mk lb ub).width := by
  have hWid := sub_pos.mpr h
  refine ⟨div_pos hWid hε, ?_, by rwa [GoldenSection.Bracket.width_def]⟩
  rw [gssMaxItersPrinted_def, show (ε / (ub - lb)) * ((ub - lb) / ε) = 1 by
    field_simp [hWid.ne', hε.ne'], Real.log_one, zero_div, Int.ceil_zero]
/-- Nonnegative GSS bracket-contraction count `Int.toNat ⌈log_a (ε / (ub - lb))⌉`. -/
noncomputable def gssMaxItersCorrected (lb ub ε : ℝ) : ℕ :=
  Int.toNat ⌈Real.log (ε / (ub - lb)) / Real.log gssContractionRatio⌉
theorem gssMaxItersCorrected_def (lb ub ε : ℝ) : gssMaxItersCorrected lb ub ε =
    Int.toNat ⌈Real.log (ε / (ub - lb)) / Real.log gssContractionRatio⌉ := by rfl
/-- Positivity and non-clamping cast of `gssMaxItersCorrected` when `lb < ub` and `0 < ε < ub - lb`.
-/
theorem gssMaxItersCorrected_pos_and_cast_of_lt {lb ub ε : ℝ} (h : lb < ub) (hε : 0 < ε)
    (hLt : ε < ub - lb) : 1 ≤ gssMaxItersCorrected lb ub ε ∧
      (gssMaxItersCorrected lb ub ε : ℤ) =
        ⌈Real.log (ε / (ub - lb)) / Real.log gssContractionRatio⌉ := by
  have hWid := sub_pos.mpr h
  have hDivPos := div_pos_of_neg_of_neg (Real.log_neg (div_pos hε hWid) ((div_lt_one hWid).mpr hLt))
    gssContractionRatio_bounds.2.2
  have hCeilPos := Int.lt_iff_add_one_le.mp (Int.ceil_pos.mpr hDivPos)
  rw [gssMaxItersCorrected_def]; exact ⟨by omega, Int.toNat_of_nonneg (by omega)⟩
/-- Exact equivalence between `gssMaxItersCorrected lb ub ε ≤ m` and GSS bracket width `≤ ε`. -/
theorem gssMaxItersCorrected_le_iff_width_le (f : ℝ → ℝ) {lb ub ε : ℝ}
    (h : lb < ub) (hε : 0 < ε) (m : ℕ) : gssMaxItersCorrected lb ub ε ≤ m ↔
      ((GoldenSection.Bracket.mk lb ub).iterMax (-f) m).width ≤ ε := by
  obtain ⟨haPos, _, haLogNeg⟩ := gssContractionRatio_bounds; have hWidPos := sub_pos.mpr h
  rw [GoldenSection.Bracket.width_iterMax, GoldenSection.Bracket.width_def, div_eq_mul_inv,
    ← inv_pow, ← gssContractionRatio_eq_inv_goldenRatio, gssMaxItersCorrected_def, Int.toNat_le,
    Int.ceil_le, div_le_iff_of_neg haLogNeg, Int.cast_natCast, ← Real.log_pow,
    Real.log_le_log_iff (pow_pos haPos m) (div_pos hε hWidPos), le_div_iff₀ hWidPos, mul_comm]
/-- `gssMaxItersCorrected lb ub ε` contractions always achieve GSS bracket width `≤ ε`. -/
theorem width_iterMax_gssMaxItersCorrected_le (f : ℝ → ℝ) {lb ub ε : ℝ}
    (h : lb < ub) (hε : 0 < ε) :
    ((GoldenSection.Bracket.mk lb ub).iterMax (-f) (gssMaxItersCorrected lb ub ε)).width ≤ ε :=
  (gssMaxItersCorrected_le_iff_width_le f h hε _).mp le_rfl
/-- Distance between the two interior golden probes of a bracket `I`. -/
theorem gssProbeGap_eq (I : GoldenSection.Bracket) :
    I.rightProbe - I.leftProbe = I.width * (2 * gssContractionRatio - 1) := by
  rw [GoldenSection.Bracket.rightProbe_def, GoldenSection.Bracket.leftProbe_def,
    GoldenSection.goldenRight_eq_add_div, GoldenSection.goldenLeft_eq_sub_div,
    GoldenSection.Bracket.width_def, div_eq_mul_inv, ← gssContractionRatio_eq_inv_goldenRatio]; ring
/-- Number of interior probe evaluations consumed by `m` golden-section contraction steps. -/
def gssFEsForContractions (m : ℕ) : ℕ := if m = 0 then 0 else m + 1
theorem gssFEsForContractions_def (m : ℕ) :
    gssFEsForContractions m = if m = 0 then 0 else m + 1 := by rfl
/-- Contraction-count vs probe-evaluation-count witness on `[0, 1]` with `ε = 7 / 10`. -/
theorem gssContraction_vs_FE_witness :
    gssMaxItersCorrected 0 1 (7 / 10) = 1 ∧
      gssFEsForContractions (gssMaxItersCorrected 0 1 (7 / 10)) = 2 := by
  have haLt : gssContractionRatio < 7 / 10 := by
    rw [gssContractionRatio_def]
    linarith [show √5 < 12 / 5 by rw [Real.sqrt_lt' (by norm_num)]; norm_num]
  have hLe1 : gssMaxItersCorrected 0 1 (7 / 10) ≤ 1 := by
    rw [gssMaxItersCorrected_le_iff_width_le (fun _ ↦ 0) zero_lt_one (by norm_num) 1,
      GoldenSection.Bracket.width_iterMax, GoldenSection.Bracket.width_def, pow_one,
      div_eq_mul_inv, ← gssContractionRatio_eq_inv_goldenRatio]; linarith
  have hNot0 : ¬ gssMaxItersCorrected 0 1 (7 / 10) ≤ 0 := by
    rw [gssMaxItersCorrected_le_iff_width_le (fun _ ↦ 0) zero_lt_one (by norm_num) 0,
      GoldenSection.Bracket.width_iterMax, GoldenSection.Bracket.width_def]; norm_num
  have hEq1 : gssMaxItersCorrected 0 1 (7 / 10) = 1 := by omega
  exact ⟨hEq1, by simp [hEq1, gssFEsForContractions_def]⟩
end ComplexityAndGSS
end Papers.arxiv_2403_01192

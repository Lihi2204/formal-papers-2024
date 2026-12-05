module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2408_11256.Prelims

/-!
# Real-Parameter Fixed-Point Count and Real Mandelbrot Slice

Formalization of the real-parameter fixed-point analysis and real Mandelbrot slice in Section 5
(`BF_greens.tex` lines 643–665) of Broderius and Fletcher, *An analogue of Green's functions for
quasiregular maps* (`arXiv:2408.11256`), under standard Lean axioms.

Note on the left endpoint $c = (2K)^{-1} - \tfrac{1}{4}$: at this parameter, the unique
vertical-line solution $z = (2K)^{-1}$ has $\mathrm{Im}(z) = 0$ and coincides with one of the two
real-axis fixed points, so $H_{K,0,c}$ has $2$ fixed points at $c = (2K)^{-1} - \tfrac{1}{4}$ and
$3$ fixed points at the right endpoint $c = (4K^2)^{-1}$. Also establishes interval nonemptiness
(`nonempty_Ioo_realSlice_four_fixedPts`) for $K > 4$.
-/

public section

namespace Papers.arxiv_2408_11256

open Set

/-! ### 1. Fixed-Point Set and Zero-Phase Real-Parameter Characterization -/

/-- Fixed-point set $\mathrm{Fix}(f) = \{z \in \mathbb{C} : f(z) = z\}$. -/
@[expose] def fixedPtSet (f : ℂ → ℂ) : Set ℂ := {z : ℂ | f z = z}

lemma fixedPtSet_def (f : ℂ → ℂ) : fixedPtSet f = {z : ℂ | f z = z} := rfl

@[simp] lemma mem_fixedPtSet_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ fixedPtSet f ↔ f z = z := Iff.rfl

/-- Explicit real and imaginary parts of $H_{K,0,c}(z)$ for $c \in \mathbb{R}$
(`BF_greens.tex` line 644):
$H_{K,0,c}(x + iy) = (K^2 x^2 - y^2 + c) + i(2 K x y)$. -/
theorem qrQuad_zero_phase_real_eq (K c : ℝ) (z : ℂ) :
    qrQuad K 0 (c : ℂ) z =
      ((K ^ 2 * z.re ^ 2 - z.im ^ 2 + c : ℝ) : ℂ) +
        Complex.I * ((2 * K * z.re * z.im : ℝ) : ℂ) := by
  rw [qrQuad_apply, quadPoly_apply, stretchMap_zero_phase]
  apply Complex.ext <;> simp [sq] <;> ring

/-- Exact characterization of fixed points of $H_{K,0,c}$ for $K > 1$ and $c \in \mathbb{R}$
(`BF_greens.tex` lines 645–651): either $\mathrm{Im}(z) = 0$ and
$K^2 \mathrm{Re}(z)^2 - \mathrm{Re}(z) + c = 0$, or $\mathrm{Re}(z) = (2K)^{-1}$
and $\mathrm{Im}(z)^2 = \tfrac{1}{4} - (2K)^{-1} + c$. -/
theorem mem_fixedPtSet_qrQuad_zero_phase_real_iff {K : ℝ} (hK : 1 < K) (c : ℝ) (z : ℂ) :
    z ∈ fixedPtSet (qrQuad K 0 (c : ℂ)) ↔
      (z.im = 0 ∧ K ^ 2 * z.re ^ 2 - z.re + c = 0) ∨
        (z.re = (2 * K)⁻¹ ∧ z.im ^ 2 = 1 / 4 - (2 * K)⁻¹ + c) := by
  have hK0 : K ≠ 0 := by linarith
  rw [mem_fixedPtSet_iff, qrQuad_zero_phase_real_eq, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, sub_zero, add_zero, zero_add]
  have him : 2 * K * z.re * z.im = z.im ↔ z.im = 0 ∨ z.re = (2 * K)⁻¹ := by
    have hfac : 2 * K * z.re * z.im - z.im = z.im * (2 * K * z.re - 1) := by ring
    rw [← sub_eq_zero, hfac, mul_eq_zero]
    refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ by rw [h]; field_simp [hK0]; ring⟩
    have h2K : 2 * K ≠ 0 := mul_ne_zero two_ne_zero hK0
    exact eq_inv_of_mul_eq_one_right (by linear_combination h)
  rw [him]
  constructor
  · rintro ⟨hre, hym | hxm⟩
    · exact Or.inl ⟨hym, by rw [hym] at hre; linarith⟩
    · refine Or.inr ⟨hxm, ?_⟩
      rw [hxm] at hre
      have hsq : K ^ 2 * ((2 * K)⁻¹) ^ 2 = 1 / 4 := by field_simp [hK0]; ring
      linarith
  · rintro (⟨hym, hquad⟩ | ⟨hxm, hym⟩)
    · exact ⟨by rw [hym]; linarith, Or.inl hym⟩
    · have hsq : K ^ 2 * ((2 * K)⁻¹) ^ 2 = 1 / 4 := by field_simp [hK0]; ring
      exact ⟨by rw [hxm]; linarith, Or.inr hxm⟩

/-- For $K > 1$, $(2K)^{-1} - \tfrac{1}{4} < (4K^2)^{-1}$ (`BF_greens.tex` lines 651–653). -/
theorem inv_two_mul_sub_quarter_lt_inv_four_mul_sq {K : ℝ} (hK : 1 < K) :
    (2 * K)⁻¹ - 1 / 4 < (4 * K ^ 2)⁻¹ := by
  have hK0 : K ≠ 0 := by linarith
  have hdiff : (4 * K ^ 2)⁻¹ - ((2 * K)⁻¹ - 1 / 4) = (K - 1) ^ 2 / (4 * K ^ 2) := by
    field_simp [hK0]; ring
  have hpos : 0 < (K - 1) ^ 2 / (4 * K ^ 2) :=
    div_pos (sq_pos_of_pos (by linarith)) (by positivity)
  linarith

/-! ### 2. Fixed-Point Count for Real Parameters -/

private noncomputable def realBranchRootLo (K c : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * K ^ 2 * c)) / (2 * K ^ 2)

private noncomputable def realBranchRootHi (K c : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - 4 * K ^ 2 * c)) / (2 * K ^ 2)

private lemma realBranchQuad_iff_of_lt {K c : ℝ} (hK : 1 < K) (hc : c < (4 * K ^ 2)⁻¹) (x : ℝ) :
    K ^ 2 * x ^ 2 - x + c = 0 ↔ x = realBranchRootLo K c ∨ x = realBranchRootHi K c := by
  have hK0 : K ≠ 0 := by linarith
  have h4K : 0 < 4 * K ^ 2 := by positivity
  have hdisc : 0 < 1 - 4 * K ^ 2 * c := by
    have hmul := mul_lt_mul_of_pos_left hc h4K
    rw [mul_inv_cancel₀ h4K.ne'] at hmul; linarith
  have hssq : Real.sqrt (1 - 4 * K ^ 2 * c) * Real.sqrt (1 - 4 * K ^ 2 * c) = 1 - 4 * K ^ 2 * c :=
    Real.mul_self_sqrt hdisc.le
  have hfac : K ^ 2 * x ^ 2 - x + c =
      K ^ 2 * (x - realBranchRootLo K c) * (x - realBranchRootHi K c) := by
    calc K ^ 2 * x ^ 2 - x + c
        = ((2 * K ^ 2 * x - 1) ^ 2 - (1 - 4 * K ^ 2 * c)) / (4 * K ^ 2) := by
          field_simp [hK0]; ring
      _ = ((2 * K ^ 2 * x - 1) ^ 2 -
            Real.sqrt (1 - 4 * K ^ 2 * c) * Real.sqrt (1 - 4 * K ^ 2 * c)) / (4 * K ^ 2) := by
          rw [hssq]
      _ = K ^ 2 * (x - realBranchRootLo K c) * (x - realBranchRootHi K c) := by
          simp only [realBranchRootLo, realBranchRootHi]; field_simp [hK0]; ring
  rw [hfac, mul_assoc, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [hK0]

private lemma realBranchRootLo_ne_realBranchRootHi {K c : ℝ} (hK : 1 < K)
    (hc : c < (4 * K ^ 2)⁻¹) : realBranchRootLo K c ≠ realBranchRootHi K c := by
  have h4K : 0 < 4 * K ^ 2 := by positivity
  have hdisc : 0 < 1 - 4 * K ^ 2 * c := by
    have hmul := mul_lt_mul_of_pos_left hc h4K
    rw [mul_inv_cancel₀ h4K.ne'] at hmul; linarith
  have hs : 0 < Real.sqrt (1 - 4 * K ^ 2 * c) := Real.sqrt_pos.mpr hdisc
  simp only [realBranchRootLo, realBranchRootHi, ne_eq,
    div_left_inj₀ (by positivity : 2 * K ^ 2 ≠ 0)]
  linarith

private lemma realBranchQuad_iff_of_eq {K : ℝ} (hK : 1 < K) (x : ℝ) :
    K ^ 2 * x ^ 2 - x + (4 * K ^ 2)⁻¹ = 0 ↔ x = (2 * K ^ 2)⁻¹ := by
  have hK0 : K ≠ 0 := by linarith
  have hfac : K ^ 2 * x ^ 2 - x + (4 * K ^ 2)⁻¹ = K ^ 2 * (x - (2 * K ^ 2)⁻¹) ^ 2 := by
    field_simp [hK0]; ring
  rw [hfac, mul_eq_zero, sq_eq_zero_iff]
  simp [hK0, sub_eq_zero]

private lemma realBranchQuad_ne_zero_of_gt {K c : ℝ} (hK : 1 < K) (hc : (4 * K ^ 2)⁻¹ < c)
    (x : ℝ) : K ^ 2 * x ^ 2 - x + c ≠ 0 := by
  have h4K : 0 < 4 * K ^ 2 := by positivity
  have hdisc : 1 < 4 * K ^ 2 * c := by
    have hmul := mul_lt_mul_of_pos_left hc h4K
    rw [mul_inv_cancel₀ h4K.ne'] at hmul; linarith
  have hsq : 0 ≤ (2 * K ^ 2 * x - 1) ^ 2 := sq_nonneg _
  have hpos : 0 < 4 * K ^ 2 * (K ^ 2 * x ^ 2 - x + c) := by
    have hid : 4 * K ^ 2 * (K ^ 2 * x ^ 2 - x + c) =
        (2 * K ^ 2 * x - 1) ^ 2 + (4 * K ^ 2 * c - 1) := by ring
    linarith
  intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos

private lemma imagBranch_iff_of_gt {K c : ℝ} (hc : (2 * K)⁻¹ - 1 / 4 < c) (y : ℝ) :
    y ^ 2 = 1 / 4 - (2 * K)⁻¹ + c ↔
      y = Real.sqrt (1 / 4 - (2 * K)⁻¹ + c) ∨ y = -Real.sqrt (1 / 4 - (2 * K)⁻¹ + c) := by
  have hd : 0 < 1 / 4 - (2 * K)⁻¹ + c := by linarith
  have hssq : (Real.sqrt (1 / 4 - (2 * K)⁻¹ + c)) ^ 2 = 1 / 4 - (2 * K)⁻¹ + c :=
    Real.sq_sqrt hd.le
  nth_rw 1 [← hssq]
  rw [← sub_eq_zero, show y ^ 2 - (Real.sqrt (1 / 4 - (2 * K)⁻¹ + c)) ^ 2 =
    (y - Real.sqrt (1 / 4 - (2 * K)⁻¹ + c)) * (y + Real.sqrt (1 / 4 - (2 * K)⁻¹ + c)) by ring,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma eq_add_I_mul_iff (z : ℂ) (x y : ℝ) :
    z = (x : ℂ) + Complex.I * (y : ℂ) ↔ z.re = x ∧ z.im = y := by
  rw [Complex.ext_iff]; simp

private lemma eq_sub_I_mul_iff (z : ℂ) (x y : ℝ) :
    z = (x : ℂ) - Complex.I * (y : ℂ) ↔ z.re = x ∧ z.im = -y := by
  rw [Complex.ext_iff]; simp

private lemma ofReal_add_I_im (x y : ℝ) : ((x : ℂ) + Complex.I * (y : ℂ)).im = y := by simp

private lemma ofReal_sub_I_im (x y : ℝ) : ((x : ℂ) - Complex.I * (y : ℂ)).im = -y := by simp

/-- For $K > 1$ and $c \in ((2K)^{-1} - \tfrac{1}{4}, (4K^2)^{-1})$, $H_{K,0,c}$ has exactly
$4$ fixed points (`BF_greens.tex` lines 655–657). -/
theorem ncard_fixedPtSet_real_of_mem_Ioo {K c : ℝ} (hK : 1 < K)
    (hc : c ∈ Set.Ioo ((2 * K)⁻¹ - 1 / 4) ((4 * K ^ 2)⁻¹)) :
    (fixedPtSet (qrQuad K 0 (c : ℂ))).ncard = 4 := by
  rw [Set.ncard_eq_four]
  let r₁ := realBranchRootLo K c
  let r₂ := realBranchRootHi K c
  let s := Real.sqrt (1 / 4 - (2 * K)⁻¹ + c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith [hc.1])
  refine ⟨(r₁ : ℂ), (r₂ : ℂ), (((2 * K)⁻¹ : ℝ) : ℂ) + Complex.I * (s : ℂ),
    (((2 * K)⁻¹ : ℝ) : ℂ) - Complex.I * (s : ℂ), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast realBranchRootLo_ne_realBranchRootHi hK hc.2
  · intro h; have := congrArg Complex.im h
    rw [Complex.ofReal_im, ofReal_add_I_im] at this; linarith
  · intro h; have := congrArg Complex.im h
    rw [Complex.ofReal_im, ofReal_sub_I_im] at this; linarith
  · intro h; have := congrArg Complex.im h
    rw [Complex.ofReal_im, ofReal_add_I_im] at this; linarith
  · intro h; have := congrArg Complex.im h
    rw [Complex.ofReal_im, ofReal_sub_I_im] at this; linarith
  · intro h; have := congrArg Complex.im h; rw [ofReal_add_I_im, ofReal_sub_I_im] at this; linarith
  · ext z
    rw [mem_fixedPtSet_qrQuad_zero_phase_real_iff hK c z, realBranchQuad_iff_of_lt hK hc.2,
      imagBranch_iff_of_gt hc.1]
    simp only [mem_insert_iff, mem_singleton_iff, eq_add_I_mul_iff, eq_sub_I_mul_iff]
    constructor
    · rintro (⟨him, hre | hre⟩ | ⟨hre, him | him⟩)
      · exact Or.inl (Complex.ext hre him)
      · exact Or.inr (Or.inl (Complex.ext hre him))
      · exact Or.inr (Or.inr (Or.inl ⟨hre, him⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hre, him⟩))
    · rintro (rfl | rfl | ⟨hre, him⟩ | ⟨hre, him⟩)
      · exact Or.inl ⟨Complex.ofReal_im r₁, Or.inl (Complex.ofReal_re r₁)⟩
      · exact Or.inl ⟨Complex.ofReal_im r₂, Or.inr (Complex.ofReal_re r₂)⟩
      · exact Or.inr ⟨hre, Or.inl him⟩
      · exact Or.inr ⟨hre, Or.inr him⟩

/-- At the right endpoint $c = (4K^2)^{-1}$ (for $K > 1$), $H_{K,0,c}$ has exactly $3$ fixed
points (`BF_greens.tex` line 657). -/
theorem ncard_fixedPtSet_real_of_eq_right_endpoint {K : ℝ} (hK : 1 < K) :
    (fixedPtSet (qrQuad K 0 (((4 * K ^ 2)⁻¹ : ℝ) : ℂ))).ncard = 3 := by
  rw [Set.ncard_eq_three]
  let c := (4 * K ^ 2)⁻¹
  have hc_gt : (2 * K)⁻¹ - 1 / 4 < c := inv_two_mul_sub_quarter_lt_inv_four_mul_sq hK
  let s := Real.sqrt (1 / 4 - (2 * K)⁻¹ + c)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  refine ⟨(((2 * K ^ 2)⁻¹ : ℝ) : ℂ), (((2 * K)⁻¹ : ℝ) : ℂ) + Complex.I * (s : ℂ),
    (((2 * K)⁻¹ : ℝ) : ℂ) - Complex.I * (s : ℂ), ?_, ?_, ?_, ?_⟩
  · intro h; have := congrArg Complex.im h
    rw [Complex.ofReal_im, ofReal_add_I_im] at this; linarith
  · intro h; have := congrArg Complex.im h
    rw [Complex.ofReal_im, ofReal_sub_I_im] at this; linarith
  · intro h; have := congrArg Complex.im h; rw [ofReal_add_I_im, ofReal_sub_I_im] at this; linarith
  · ext z
    rw [mem_fixedPtSet_qrQuad_zero_phase_real_iff hK c z, realBranchQuad_iff_of_eq hK,
      imagBranch_iff_of_gt hc_gt]
    simp only [mem_insert_iff, mem_singleton_iff, eq_add_I_mul_iff, eq_sub_I_mul_iff]
    constructor
    · rintro (⟨him, hre⟩ | ⟨hre, him | him⟩)
      · exact Or.inl (Complex.ext hre him)
      · exact Or.inr (Or.inl ⟨hre, him⟩)
      · exact Or.inr (Or.inr ⟨hre, him⟩)
    · rintro (rfl | ⟨hre, him⟩ | ⟨hre, him⟩)
      · exact Or.inl ⟨Complex.ofReal_im _, Complex.ofReal_re _⟩
      · exact Or.inr ⟨hre, Or.inl him⟩
      · exact Or.inr ⟨hre, Or.inr him⟩

/-- For $K > 1$ and $c \notin ((2K)^{-1} - \tfrac{1}{4}, (4K^2)^{-1}]$ (including the left endpoint
$c = (2K)^{-1} - \tfrac{1}{4}$ where the vertical-line fixed point $(2K)^{-1}$ merges with a
real-axis fixed point), $H_{K,0,c}$ has exactly $2$ fixed points. -/
theorem ncard_fixedPtSet_real_of_notMem_Ioc {K c : ℝ} (hK : 1 < K)
    (hc : c ∉ Set.Ioc ((2 * K)⁻¹ - 1 / 4) ((4 * K ^ 2)⁻¹)) :
    (fixedPtSet (qrQuad K 0 (c : ℂ))).ncard = 2 := by
  have hK0 : K ≠ 0 := by linarith
  have hlt_end := inv_two_mul_sub_quarter_lt_inv_four_mul_sq hK
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hc
  rcases hc with hle | hgt
  · have hc_lt : c < (4 * K ^ 2)⁻¹ := hle.trans_lt hlt_end
    rw [Set.ncard_eq_two]
    refine ⟨(realBranchRootLo K c : ℂ), (realBranchRootHi K c : ℂ),
      by exact_mod_cast realBranchRootLo_ne_realBranchRootHi hK hc_lt, ?_⟩
    ext z
    rw [mem_fixedPtSet_qrQuad_zero_phase_real_iff hK c z, realBranchQuad_iff_of_lt hK hc_lt]
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (⟨him, hre | hre⟩ | ⟨hre, him⟩)
      · exact Or.inl (Complex.ext hre him)
      · exact Or.inr (Complex.ext hre him)
      · have hy0 : z.im = 0 := by
          have hle0 : z.im ^ 2 ≤ 0 := by linarith
          exact sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg z.im))
        have hc_eq : c = (2 * K)⁻¹ - 1 / 4 := by
          rw [hy0] at him; linarith [sq_nonneg (0 : ℝ)]
        have hquad : K ^ 2 * z.re ^ 2 - z.re + c = 0 := by
          rw [hre, hc_eq]; field_simp [hK0]; ring
        rcases (realBranchQuad_iff_of_lt hK hc_lt z.re).mp hquad with hr | hr
        · exact Or.inl (Complex.ext hr hy0)
        · exact Or.inr (Complex.ext hr hy0)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Complex.ofReal_im _, Or.inl (Complex.ofReal_re _)⟩
      · exact Or.inl ⟨Complex.ofReal_im _, Or.inr (Complex.ofReal_re _)⟩
  · have hc_gt : (2 * K)⁻¹ - 1 / 4 < c := hlt_end.trans hgt
    let s := Real.sqrt (1 / 4 - (2 * K)⁻¹ + c)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    rw [Set.ncard_eq_two]
    refine ⟨(((2 * K)⁻¹ : ℝ) : ℂ) + Complex.I * (s : ℂ),
      (((2 * K)⁻¹ : ℝ) : ℂ) - Complex.I * (s : ℂ), ?_, ?_⟩
    · intro h; have := congrArg Complex.im h
      rw [ofReal_add_I_im, ofReal_sub_I_im] at this; linarith
    · ext z
      rw [mem_fixedPtSet_qrQuad_zero_phase_real_iff hK c z, imagBranch_iff_of_gt hc_gt]
      simp only [mem_insert_iff, mem_singleton_iff, eq_add_I_mul_iff, eq_sub_I_mul_iff]
      constructor
      · rintro (⟨_, hquad⟩ | ⟨hre, him | him⟩)
        · exact False.elim (realBranchQuad_ne_zero_of_gt hK hgt z.re hquad)
        · exact Or.inl ⟨hre, him⟩
        · exact Or.inr ⟨hre, him⟩
      · rintro (⟨hre, him⟩ | ⟨hre, him⟩)
        · exact Or.inr ⟨hre, Or.inl him⟩
        · exact Or.inr ⟨hre, Or.inr him⟩

/-- At the left endpoint $c = (2K)^{-1} - \tfrac{1}{4}$ (for $K > 1$), $H_{K,0,c}$ has $2$ fixed
points. -/
theorem ncard_fixedPtSet_real_of_eq_left_endpoint {K : ℝ} (hK : 1 < K) :
    (fixedPtSet (qrQuad K 0 (((2 * K)⁻¹ - 1 / 4 : ℝ) : ℂ))).ncard = 2 :=
  ncard_fixedPtSet_real_of_notMem_Ioc hK (by simp)

/-- For $K > 1$ and $c \notin [(2K)^{-1} - \tfrac{1}{4}, (4K^2)^{-1}]$, $H_{K,0,c}$ has $2$ fixed
points (`BF_greens.tex` line 657). -/
theorem ncard_fixedPtSet_real_of_notMem_Icc {K c : ℝ} (hK : 1 < K)
    (hc : c ∉ Set.Icc ((2 * K)⁻¹ - 1 / 4) ((4 * K ^ 2)⁻¹)) :
    (fixedPtSet (qrQuad K 0 (c : ℂ))).ncard = 2 :=
  ncard_fixedPtSet_real_of_notMem_Ioc hK fun h ↦ hc ⟨h.1.le, h.2⟩

/-- Explicit counterexample at $K = 2$ to the left-endpoint $3$-fixed-point statement in
`BF_greens.tex` line 657: for $c = (2 \cdot 2)^{-1} - \tfrac{1}{4} = 0$, $H_{2,0,0}$ has $2$ fixed
points ($\{0, \tfrac{1}{4}\}$) rather than $3$. -/
theorem ncard_fixedPtSet_two_zero_left_endpoint :
    (fixedPtSet (qrQuad 2 0 (((2 * (2 : ℝ))⁻¹ - 1 / 4 : ℝ) : ℂ))).ncard = 2 :=
  ncard_fixedPtSet_real_of_eq_left_endpoint (by norm_num)

/-- For every $K > 1$ and every $m \in \{2, 3, 4\}$, there exists $c \in \mathbb{R}$ such that
$H_{K,0,c}$ has $m$ fixed points (`BF_greens.tex` lines 655–657). -/
theorem exists_real_params_ncard_fixedPtSet_eq {K : ℝ} (hK : 1 < K)
    {m : ℕ} (hm : m ∈ ({2, 3, 4} : Set ℕ)) :
    ∃ c : ℝ, (fixedPtSet (qrQuad K 0 (c : ℂ))).ncard = m := by
  have hlt := inv_two_mul_sub_quarter_lt_inv_four_mul_sq hK
  simp only [mem_insert_iff, mem_singleton_iff] at hm
  rcases hm with rfl | rfl | rfl
  · exact ⟨(2 * K)⁻¹ - 1 / 4, ncard_fixedPtSet_real_of_eq_left_endpoint hK⟩
  · exact ⟨(4 * K ^ 2)⁻¹, ncard_fixedPtSet_real_of_eq_right_endpoint hK⟩
  · exact ⟨((2 * K)⁻¹ - 1 / 4 + (4 * K ^ 2)⁻¹) / 2,
      ncard_fixedPtSet_real_of_mem_Ioo hK ⟨by linarith, by linarith⟩⟩

/-! ### 3. Real Mandelbrot Slice (`[FG10, Theorem 6.4]`) and Disconnectedness Example -/

private def realScaledQuad (K c x : ℝ) : ℝ := K ^ 2 * x ^ 2 + c

private def realQuad (a u : ℝ) : ℝ := u ^ 2 + a

private lemma qrQuad_zero_phase_real_iterate (K c x : ℝ) (n : ℕ) :
    (qrQuad K 0 (c : ℂ))^[n] (x : ℂ) = (((realScaledQuad K c)^[n] x : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, qrQuad_zero_phase_real_eq, Function.iterate_succ_apply']
    simp [realScaledQuad]

private lemma realScaledQuad_conj_iterate (K c x : ℝ) (n : ℕ) :
    K ^ 2 * (realScaledQuad K c)^[n] x = (realQuad (K ^ 2 * c))^[n] (K ^ 2 * x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp only [realScaledQuad, realQuad]; ring

private lemma realQuad_orbit_zero_le_half_of_mem_Icc {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4)
    (n : ℕ) : 0 ≤ (realQuad a)^[n] 0 ∧ (realQuad a)^[n] 0 ≤ 1 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', realQuad]
    obtain ⟨h0, h1⟩ := ih
    exact ⟨by nlinarith, by nlinarith⟩

private lemma realQuad_orbit_zero_mem_Icc_of_neg {a : ℝ} (ha2 : -2 ≤ a) (ha0 : a ≤ 0) (n : ℕ) :
    a ≤ (realQuad a)^[n] 0 ∧ (realQuad a)^[n] 0 ≤ -a := by
  induction n with
  | zero => simpa using ha0
  | succ n ih =>
    rw [Function.iterate_succ_apply', realQuad]
    obtain ⟨hlo, hhi⟩ := ih
    have hsq : ((realQuad a)^[n] 0) ^ 2 ≤ a ^ 2 := by nlinarith
    exact ⟨by nlinarith [sq_nonneg ((realQuad a)^[n] 0)], by nlinarith⟩

private lemma realQuad_orbit_zero_ge_of_gt (a : ℝ) (n : ℕ) :
    (n : ℝ) * (a - 1 / 4) ≤ (realQuad a)^[n] 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', realQuad, Nat.cast_succ]
    have hsq : 0 ≤ ((realQuad a)^[n] 0 - 1 / 2) ^ 2 := sq_nonneg _
    nlinarith

private lemma realQuad_orbit_zero_ge_of_lt {a : ℝ} (ha : a < -2) (k : ℕ) :
    2 + ((k : ℝ) + 1) * (-2 - a) ≤ (realQuad a)^[k + 2] 0 := by
  have hδ : 0 < -2 - a := by linarith
  induction k with
  | zero =>
    have h2 : (realQuad a)^[2] 0 = a ^ 2 + a := by
      simp [Function.iterate_succ_apply', realQuad]
    rw [h2]; simp only [Nat.cast_zero, zero_add, one_mul]
    nlinarith
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Function.iterate_succ_apply', realQuad,
      Nat.cast_succ]
    have hu2 : 2 + (-2 - a) ≤ (realQuad a)^[k + 2] 0 := by nlinarith
    have hid : ((realQuad a)^[k + 2] 0) ^ 2 + a =
        ((realQuad a)^[k + 2] 0 - 2) * ((realQuad a)^[k + 2] 0 + 2) + 4 + a := by ring
    have hmul : ((k : ℝ) + 1) * (-2 - a) * 4 ≤
        ((realQuad a)^[k + 2] 0 - 2) * ((realQuad a)^[k + 2] 0 + 2) := by
      have h1 : ((k : ℝ) + 1) * (-2 - a) ≤ (realQuad a)^[k + 2] 0 - 2 := by linarith
      have h2 : 4 ≤ (realQuad a)^[k + 2] 0 + 2 := by linarith
      have hk1 : 0 ≤ ((k : ℝ) + 1) * (-2 - a) := by positivity
      nlinarith
    nlinarith

private lemma realQuad_orbit_zero_bounded_iff (a : ℝ) :
    (∃ M > 0, ∀ n : ℕ, |(realQuad a)^[n] 0| ≤ M) ↔ -2 ≤ a ∧ a ≤ 1 / 4 := by
  constructor
  · rintro ⟨M, hM, hbound⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hδ : 0 < -2 - a := by linarith
      obtain ⟨k, hk⟩ := exists_nat_gt (M / (-2 - a))
      have h1 := realQuad_orbit_zero_ge_of_lt hlt k
      have h2 := le_abs_self ((realQuad a)^[k + 2] 0)
      have h3 := hbound (k + 2)
      have h4 : M < ((k : ℝ) + 1) * (-2 - a) := by
        have := (div_lt_iff₀ hδ).mp hk; linarith
      linarith
    · by_contra hgt; push Not at hgt
      have hδ : 0 < a - 1 / 4 := by linarith
      obtain ⟨n, hn⟩ := exists_nat_gt (M / (a - 1 / 4))
      have h1 := realQuad_orbit_zero_ge_of_gt a n
      have h2 := le_abs_self ((realQuad a)^[n] 0)
      have h3 := hbound n
      have h4 : M < (n : ℝ) * (a - 1 / 4) := (div_lt_iff₀ hδ).mp hn
      linarith
  · rintro ⟨ha2, ha1⟩
    refine ⟨2, by norm_num, fun n ↦ ?_⟩
    rcases le_total a 0 with ha0 | ha0
    · obtain ⟨hlo, hhi⟩ := realQuad_orbit_zero_mem_Icc_of_neg ha2 ha0 n
      rw [abs_le]; constructor <;> linarith
    · obtain ⟨h0, h1⟩ := realQuad_orbit_zero_le_half_of_mem_Icc ha0 ha1 n
      rw [abs_le]; constructor <;> linarith

/-- Real Mandelbrot slice (`[FG10, Theorem 6.4]`, `BF_greens.tex` line 660): for $K > 1$ and
$c \in \mathbb{R}$, $c \in \mathcal{M}_{K,0}$ if and only if $c \in [-2/K^2, (4K^2)^{-1}]$. -/
theorem real_mandelbrotQR_zero_phase_iff {K : ℝ} (hK : 1 < K) (c : ℝ) :
    (c : ℂ) ∈ mandelbrotQR K 0 ↔ c ∈ Set.Icc (-2 / K ^ 2) ((4 * K ^ 2)⁻¹) := by
  have hKsq : 0 < K ^ 2 := by positivity
  rw [mem_mandelbrotQR_iff, mem_boundedOrbitSet_iff]
  have hnorm : ∀ n : ℕ, ‖(qrQuad K 0 (c : ℂ))^[n] 0‖ =
      |(realQuad (K ^ 2 * c))^[n] 0| / K ^ 2 := by
    intro n
    have h0 : (0 : ℂ) = ((0 : ℝ) : ℂ) := by simp
    rw [h0, qrQuad_zero_phase_real_iterate, Complex.norm_real, Real.norm_eq_abs]
    have hconj := realScaledQuad_conj_iterate K c 0 n
    rw [mul_zero] at hconj
    rw [← hconj, abs_mul, abs_of_pos hKsq, mul_div_cancel_left₀ _ hKsq.ne']
  simp_rw [hnorm]
  have hbound_iff : (∃ M > 0, ∀ n : ℕ, |(realQuad (K ^ 2 * c))^[n] 0| / K ^ 2 ≤ M) ↔
      ∃ M > 0, ∀ n : ℕ, |(realQuad (K ^ 2 * c))^[n] 0| ≤ M := by
    refine ⟨fun ⟨M, hM, h⟩ ↦ ⟨M * K ^ 2, by positivity, fun n ↦ (div_le_iff₀ hKsq).mp (h n)⟩,
      fun ⟨M, hM, h⟩ ↦ ⟨M / K ^ 2, by positivity, fun n ↦ div_le_div_of_nonneg_right (h n) hKsq.le⟩⟩
  rw [hbound_iff, realQuad_orbit_zero_bounded_iff, Set.mem_Icc]
  have heq : (1 / 4) / K ^ 2 = (4 * K ^ 2)⁻¹ := by field_simp [hKsq.ne']
  constructor
  · rintro ⟨hlo, hhi⟩
    have hdiv : c ≤ (1 / 4) / K ^ 2 := (le_div_iff₀' hKsq).mpr hhi
    exact ⟨(div_le_iff₀' hKsq).mpr hlo, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    exact ⟨(div_le_iff₀' hKsq).mp hlo, (le_div_iff₀' hKsq).mp (by linarith)⟩

/-- For $K > 1$, the lower fixed-point threshold $(2K)^{-1} - \tfrac{1}{4}$ lies strictly to the
left of the real Mandelbrot slice $[-2/K^2, (4K^2)^{-1}]$ if and only if $K > 4$
(`BF_greens.tex` lines 661–663). -/
theorem inv_two_mul_sub_quarter_lt_neg_two_div_sq_iff {K : ℝ} (hK : 1 < K) :
    (2 * K)⁻¹ - 1 / 4 < -2 / K ^ 2 ↔ 4 < K := by
  have hK0 : K ≠ 0 := by linarith
  have h4K : 0 < 4 * K ^ 2 := by positivity
  have hid : 4 * K ^ 2 * (-2 / K ^ 2 - ((2 * K)⁻¹ - 1 / 4)) = (K - 4) * (K + 2) := by
    field_simp [hK0]; ring
  constructor
  · intro hlt
    have hpos : 0 < (K - 4) * (K + 2) := by
      rw [← hid]; exact mul_pos h4K (sub_pos.mpr hlt)
    nlinarith
  · intro h4
    have hpos : 0 < 4 * K ^ 2 * (-2 / K ^ 2 - ((2 * K)⁻¹ - 1 / 4)) := by
      rw [hid]; nlinarith
    have hsub : 0 < -2 / K ^ 2 - ((2 * K)⁻¹ - 1 / 4) := (mul_pos_iff_of_pos_left h4K).mp hpos
    linarith

/-- For $K > 4$, the parameter interval $((2K)^{-1} - \tfrac{1}{4}, -2/K^2)$ is nonempty
(`BF_greens.tex` lines 663–665). -/
theorem nonempty_Ioo_realSlice_four_fixedPts {K : ℝ} (hK : 4 < K) :
    (Set.Ioo ((2 * K)⁻¹ - 1 / 4) (-2 / K ^ 2)).Nonempty :=
  Set.nonempty_Ioo.mpr ((inv_two_mul_sub_quarter_lt_neg_two_div_sq_iff (by linarith)).mpr hK)

/-- For $K > 4$ and every $c \in ((2K)^{-1} - \tfrac{1}{4}, -2/K^2)$, we have
$c \notin \mathcal{M}_{K,0}$ and $H_{K,0,c}$ has $4$ fixed points
(`BF_greens.tex` lines 663–665). -/
theorem notMem_mandelbrotQR_and_ncard_fixedPtSet_eq_four {K : ℝ} (hK : 4 < K) {c : ℝ}
    (hc : c ∈ Set.Ioo ((2 * K)⁻¹ - 1 / 4) (-2 / K ^ 2)) :
    (c : ℂ) ∉ mandelbrotQR K 0 ∧ (fixedPtSet (qrQuad K 0 (c : ℂ))).ncard = 4 := by
  have hK1 : 1 < K := by linarith
  have hKsq : 0 < K ^ 2 := by positivity
  have hnotM : (c : ℂ) ∉ mandelbrotQR K 0 := by
    rw [real_mandelbrotQR_zero_phase_iff hK1 c, Set.mem_Icc, not_and_or]
    exact Or.inl (not_le.mpr hc.2)
  have hlt_right : -2 / K ^ 2 < (4 * K ^ 2)⁻¹ := by
    have hneg : -2 / K ^ 2 < 0 := div_neg_of_neg_of_pos (by norm_num) hKsq
    have hpos : 0 < (4 * K ^ 2)⁻¹ := by positivity
    linarith
  exact ⟨hnotM, ncard_fixedPtSet_real_of_mem_Ioo hK1 ⟨hc.1, hc.2.trans hlt_right⟩⟩

/-- Existence of real parameters $c \in ((2K)^{-1} - \tfrac{1}{4}, -2/K^2)$ outside
$\mathcal{M}_{K,0}$ for which $H_{K,0,c}$ has $4$ fixed points whenever $K > 4$
(`BF_greens.tex` lines 663–665). -/
theorem exists_four_fixedPts_notMem_mandelbrotQR {K : ℝ} (hK : 4 < K) :
    ∃ c : ℝ, c ∈ Set.Ioo ((2 * K)⁻¹ - 1 / 4) (-2 / K ^ 2) ∧
      (c : ℂ) ∉ mandelbrotQR K 0 ∧ (fixedPtSet (qrQuad K 0 (c : ℂ))).ncard = 4 := by
  obtain ⟨c, hc⟩ := nonempty_Ioo_realSlice_four_fixedPts hK
  exact ⟨c, hc, notMem_mandelbrotQR_and_ncard_fixedPtSet_eq_four hK hc⟩

end Papers.arxiv_2408_11256

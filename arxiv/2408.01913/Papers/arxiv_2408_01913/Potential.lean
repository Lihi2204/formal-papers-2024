module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Analytic Cosine-Type Potentials, Torus Norms, and Diophantine Frequencies

This module formalizes the real and complex torus norms, horizontal analyticity strips
$\mathbb{D}_R$, the analytic cosine-type potential classes $\mathscr{V}_R$ and $\mathscr{V}$,
concrete families of potentials in $\mathscr{V}$, the Diophantine frequency condition
$DC_{\tau,\gamma}$, and the distance symmetry of resonant sets on half-integer shifted lattices.

## Main declarations

* `torusRealNorm`: real torus norm $\|x\|_{\mathbb{T}} = \inf_{l \in \mathbb{Z}} |l-x|$.
* `torusComplexNorm`: complex torus norm
  $\|z\|_{\mathbb{T}} = \sqrt{\|\mathrm{Re}\, z\|_{\mathbb{T}}^2 + (\mathrm{Im}\, z)^2}$.
* `complexStrip`, `stripSupNorm`: strip $\mathbb{D}_R$ and norm $|v|_R$.
* `IsCosineTypePotentialOn`, `InPotentialClass`,
  `InPotentialClassUnion`: analytic cosine-type potential classes $\mathscr{V}_R$ and
  $\mathscr{V}$.
* `cos_two_pi_isCosineTypePotentialOn`, `cosPoly_inPotentialClassUnion`,
  `cosPerturb_inPotentialClassUnion`: $\cos(2\pi z)$, cosine polynomials, and small
  even $1$-periodic analytic perturbations in $\mathscr{V}$.
* `dotOmega`, `realDotOmega`, `IsDiophantine`,
  `dense_dotOmega_of_isDiophantine`: frequency pairings, $DC_{\tau,\gamma}$, and
  density modulo $1$.
* `shiftedLattice`, `resonantSet`, `exists_dist_le_Qtilde_symm`,
  `sInf_dist_Qtilde_symm`, `iInf_infEDist_Qtilde_symm`: distance symmetry
  between resonant sets on $\mathbb{Z}^d + L/2$.

## Source correspondence

Formalizes Section 1 (`\eqref{vdefn}`, `\eqref{dc}`, Remark `\label{v1}`), Section 2,
Section 4.2 (Remark `\label{dsq1}`), Section 4.3 (`\eqref{dqs1+}`), and the Appendix proofs
concerning Remarks `\label{v1}` and `\label{dsq1}` of Yunfeng Shi and Li Wen, *Green's function
estimates for quasi-periodic operators on $\mathbb{Z}^d$ with power-law long-range hopping*
(`arXiv:2408.01913v2`).
-/

public section

namespace Papers.arxiv_2408_01913

/-! ### Real and complex torus norms and horizontal strips -/

/-- Real torus norm `‖x‖_𝕋 = ⨅ l : ℤ, |(l : ℝ) - x|`, measuring distance from `x` to `ℤ`. -/
noncomputable def torusRealNorm (x : ℝ) : ℝ := ⨅ l : ℤ, |(l : ℝ) - x|
theorem torusRealNorm_def (x : ℝ) : torusRealNorm x = ⨅ l : ℤ, |(l : ℝ) - x| := by rfl

private lemma bddBelow_range_abs_sub_int (x : ℝ) :
    BddBelow (Set.range fun l : ℤ ↦ |(l : ℝ) - x|) := ⟨0, by rintro _ ⟨_, rfl⟩; exact abs_nonneg _⟩

/-- The real torus norm equals `|x - round x|`. -/
theorem torusRealNorm_eq_abs_sub_round (x : ℝ) : torusRealNorm x = |x - round x| :=
  le_antisymm
    (by rw [torusRealNorm_def, abs_sub_comm]; exact ciInf_le (bddBelow_range_abs_sub_int x) _)
    (le_ciInf fun l ↦ by rw [abs_sub_comm (l : ℝ) x]; exact round_le x l)

private lemma torusRealNorm_eq_addCircle_norm (x : ℝ) :
    torusRealNorm x = ‖(x : AddCircle (1 : ℝ))‖ := by
  rw [torusRealNorm_eq_abs_sub_round, AddCircle.norm_eq]; simp

theorem torusRealNorm_nonneg (x : ℝ) : 0 ≤ torusRealNorm x :=
  torusRealNorm_eq_abs_sub_round x ▸ abs_nonneg _
theorem torusRealNorm_le_half (x : ℝ) : torusRealNorm x ≤ 1 / 2 :=
  torusRealNorm_eq_abs_sub_round x ▸ abs_sub_round x
theorem torusRealNorm_le_abs_sub_int (x : ℝ) (l : ℤ) : torusRealNorm x ≤ |(l : ℝ) - x| :=
  ciInf_le (bddBelow_range_abs_sub_int x) l
theorem exists_int_abs_sub_eq_torusRealNorm (x : ℝ) : ∃ l : ℤ, |(l : ℝ) - x| = torusRealNorm x :=
  ⟨round x, by rw [torusRealNorm_eq_abs_sub_round, abs_sub_comm]⟩

@[simp, grind =] theorem torusRealNorm_zero : torusRealNorm 0 = 0 := by
  rw [torusRealNorm_eq_abs_sub_round]; simp
@[simp, grind =] theorem torusRealNorm_int (n : ℤ) : torusRealNorm (n : ℝ) = 0 :=
  le_antisymm (by simpa using torusRealNorm_le_abs_sub_int (n : ℝ) n) (torusRealNorm_nonneg _)
@[simp, grind =] theorem torusRealNorm_add_int (x : ℝ) (n : ℤ) :
    torusRealNorm (x + n) = torusRealNorm x := by
  rw [torusRealNorm_eq_abs_sub_round, torusRealNorm_eq_abs_sub_round, round_add_intCast]
  push_cast; ring_nf
@[simp, grind =] theorem torusRealNorm_int_add (n : ℤ) (x : ℝ) :
    torusRealNorm ((n : ℝ) + x) = torusRealNorm x := by rw [add_comm, torusRealNorm_add_int]
@[simp, grind =] theorem torusRealNorm_sub_int (x : ℝ) (n : ℤ) :
    torusRealNorm (x - n) = torusRealNorm x := by
  rw [sub_eq_add_neg, ← Int.cast_neg, torusRealNorm_add_int]
@[simp, grind =] theorem torusRealNorm_neg (x : ℝ) : torusRealNorm (-x) = torusRealNorm x := by
  rw [torusRealNorm_eq_addCircle_norm, torusRealNorm_eq_addCircle_norm,
    QuotientAddGroup.mk_neg, norm_neg]

theorem torusRealNorm_add_le (x y : ℝ) :
    torusRealNorm (x + y) ≤ torusRealNorm x + torusRealNorm y := by
  simp only [torusRealNorm_eq_addCircle_norm, QuotientAddGroup.mk_add]; exact norm_add_le _ _
theorem torusRealNorm_sub_le (x y : ℝ) :
    torusRealNorm (x - y) ≤ torusRealNorm x + torusRealNorm y := by
  rw [sub_eq_add_neg]; simpa using torusRealNorm_add_le x (-y)
theorem torusRealNorm_le_abs (x : ℝ) : torusRealNorm x ≤ |x| := by
  simpa using torusRealNorm_le_abs_sub_int x 0
theorem torusRealNorm_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : torusRealNorm x = |x| :=
  torusRealNorm_eq_addCircle_norm x ▸
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using hx)
theorem torusRealNorm_eq_zero_iff (x : ℝ) : torusRealNorm x = 0 ↔ ∃ l : ℤ, (l : ℝ) = x :=
  ⟨fun h ↦ ⟨round x, by
      rw [torusRealNorm_eq_abs_sub_round, abs_eq_zero, sub_eq_zero] at h; exact h.symm⟩,
    fun ⟨l, hl⟩ ↦ hl ▸ torusRealNorm_int l⟩
theorem continuous_torusRealNorm : Continuous torusRealNorm := by
  rw [show torusRealNorm = fun x : ℝ ↦ ‖(x : AddCircle (1 : ℝ))‖ from
    funext torusRealNorm_eq_addCircle_norm]
  exact continuous_norm.comp QuotientAddGroup.continuous_mk

/-- Halving identity `min (‖x / 2‖_𝕋) (‖x / 2 - 1 / 2‖_𝕋) = ‖x‖_𝕋 / 2`. -/
theorem torusRealNorm_half_mul (x : ℝ) :
    min (torusRealNorm (x / 2)) (torusRealNorm (x / 2 - 1 / 2)) = torusRealNorm x / 2 := by
  have hdiv2 : ∀ a : ℝ, |a| / 2 = |a / 2| := fun a ↦ by rw [abs_div, abs_two]
  refine le_antisymm ?_ (le_min ?_ ?_)
  · obtain ⟨l, hl⟩ := exists_int_abs_sub_eq_torusRealNorm x
    rcases Int.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact min_le_of_left_le <| (torusRealNorm_le_abs_sub_int _ k).trans_eq
        (by rw [← hl, hdiv2]; congr 1; push_cast; ring)
    · exact min_le_of_right_le <| (torusRealNorm_le_abs_sub_int _ k).trans_eq
        (by rw [← hl, hdiv2]; congr 1; push_cast; ring)
  · obtain ⟨k, hk⟩ := exists_int_abs_sub_eq_torusRealNorm (x / 2)
    rw [← hk, show |(k : ℝ) - x / 2| = |((2 * k : ℤ) : ℝ) - x| / 2 by
      rw [hdiv2]; congr 1; push_cast; ring]; gcongr; exact torusRealNorm_le_abs_sub_int x (2 * k)
  · obtain ⟨k, hk⟩ := exists_int_abs_sub_eq_torusRealNorm (x / 2 - 1 / 2)
    rw [← hk, show |(k : ℝ) - (x / 2 - 1 / 2)| = |((2 * k + 1 : ℤ) : ℝ) - x| / 2 by
      rw [hdiv2]; congr 1; push_cast; ring]
    gcongr; exact torusRealNorm_le_abs_sub_int x (2 * k + 1)

/-- Complex torus norm `‖z‖_𝕋 = √(‖Re z‖_𝕋² + (Im z)²)` for `z : ℂ`. -/
noncomputable def torusComplexNorm (z : ℂ) : ℝ := Real.sqrt (torusRealNorm z.re ^ 2 + z.im ^ 2)
theorem torusComplexNorm_def (z : ℂ) :
    torusComplexNorm z = Real.sqrt (torusRealNorm z.re ^ 2 + z.im ^ 2) := by rfl
theorem torusComplexNorm_nonneg (z : ℂ) : 0 ≤ torusComplexNorm z := Real.sqrt_nonneg _

@[simp, grind =] theorem torusComplexNorm_ofReal (x : ℝ) :
    torusComplexNorm (x : ℂ) = torusRealNorm x := by
  rw [torusComplexNorm_def]; simp [Real.sqrt_sq (torusRealNorm_nonneg x)]
@[simp, grind =] theorem torusComplexNorm_zero : torusComplexNorm 0 = 0 := by
  simpa using torusComplexNorm_ofReal 0
@[simp, grind =] theorem torusComplexNorm_int (n : ℤ) : torusComplexNorm (n : ℂ) = 0 := by
  rw [← Complex.ofReal_intCast, torusComplexNorm_ofReal, torusRealNorm_int]
@[simp, grind =] theorem torusComplexNorm_add_int (z : ℂ) (n : ℤ) :
    torusComplexNorm (z + n) = torusComplexNorm z := by
  rw [torusComplexNorm_def, torusComplexNorm_def]; simp
@[simp, grind =] theorem torusComplexNorm_sub_int (z : ℂ) (n : ℤ) :
    torusComplexNorm (z - n) = torusComplexNorm z := by
  rw [sub_eq_add_neg, ← Int.cast_neg, torusComplexNorm_add_int]
@[simp, grind =] theorem torusComplexNorm_neg (z : ℂ) :
    torusComplexNorm (-z) = torusComplexNorm z := by
  rw [torusComplexNorm_def, torusComplexNorm_def]; simp

theorem torusComplexNorm_le_norm_sub_int (z : ℂ) (l : ℤ) : torusComplexNorm z ≤ ‖z - (l : ℂ)‖ := by
  rw [torusComplexNorm_def, Complex.norm_def, Complex.normSq_apply]
  refine Real.sqrt_le_sqrt ?_
  have h1 : torusRealNorm z.re ≤ |z.re - (l : ℝ)| := by
    rw [abs_sub_comm]; exact torusRealNorm_le_abs_sub_int z.re l
  simp only [Complex.sub_re, Complex.intCast_re, Complex.sub_im, Complex.intCast_im, sub_zero]
  nlinarith [sq_abs (z.re - (l : ℝ)), torusRealNorm_nonneg z.re]

/-- There exists an integer `l` achieving `‖z - l‖ = torusComplexNorm z`. -/
theorem exists_int_sub_norm_eq_torusComplexNorm (z : ℂ) :
    ∃ l : ℤ, ‖z - (l : ℂ)‖ = torusComplexNorm z :=
  ⟨round z.re, by
    rw [torusComplexNorm_def, Complex.norm_def, Complex.normSq_apply,
      torusRealNorm_eq_abs_sub_round]; congr 1; simp [sq_abs]; ring⟩

theorem torusComplexNorm_add_le (z₁ z₂ : ℂ) :
    torusComplexNorm (z₁ + z₂) ≤ torusComplexNorm z₁ + torusComplexNorm z₂ := by
  obtain ⟨l₁, hl₁⟩ := exists_int_sub_norm_eq_torusComplexNorm z₁
  obtain ⟨l₂, hl₂⟩ := exists_int_sub_norm_eq_torusComplexNorm z₂
  calc
    torusComplexNorm (z₁ + z₂) ≤ ‖(z₁ + z₂) - ((l₁ + l₂ : ℤ) : ℂ)‖ :=
      torusComplexNorm_le_norm_sub_int _ _
    _ = ‖(z₁ - (l₁ : ℂ)) + (z₂ - (l₂ : ℂ))‖ := by push_cast; ring_nf
    _ ≤ ‖z₁ - (l₁ : ℂ)‖ + ‖z₂ - (l₂ : ℂ)‖ := norm_add_le _ _
    _ = torusComplexNorm z₁ + torusComplexNorm z₂ := by rw [hl₁, hl₂]

theorem torusComplexNorm_sub_le (z₁ z₂ : ℂ) :
    torusComplexNorm (z₁ - z₂) ≤ torusComplexNorm z₁ + torusComplexNorm z₂ := by
  rw [sub_eq_add_neg]; simpa using torusComplexNorm_add_le z₁ (-z₂)
theorem torusComplexNorm_le_norm (z : ℂ) : torusComplexNorm z ≤ ‖z‖ := by
  simpa using torusComplexNorm_le_norm_sub_int z 0
theorem torusComplexNorm_eq_norm_of_abs_re_le_half {z : ℂ} (hz : |z.re| ≤ 1 / 2) :
    torusComplexNorm z = ‖z‖ := by
  rw [torusComplexNorm_def, Complex.norm_def, Complex.normSq_apply,
    torusRealNorm_eq_abs_of_abs_le_half hz, sq_abs]; ring_nf
theorem torusRealNorm_re_le_torusComplexNorm (z : ℂ) : torusRealNorm z.re ≤ torusComplexNorm z :=
  torusComplexNorm_def z ▸
    (Real.sqrt_sq (torusRealNorm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
theorem abs_im_le_torusComplexNorm (z : ℂ) : |z.im| ≤ torusComplexNorm z := by
  rw [torusComplexNorm_def, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
theorem torusComplexNorm_eq_zero_iff (z : ℂ) : torusComplexNorm z = 0 ↔ ∃ l : ℤ, z = (l : ℂ) := by
  refine ⟨fun h ↦ ?_, fun ⟨l, hl⟩ ↦ hl ▸ torusComplexNorm_int l⟩
  obtain ⟨l, hl⟩ := exists_int_sub_norm_eq_torusComplexNorm z
  rw [h, norm_eq_zero, sub_eq_zero] at hl; exact ⟨l, hl⟩
theorem continuous_torusComplexNorm : Continuous torusComplexNorm := by
  rw [show torusComplexNorm = fun z : ℂ ↦ Real.sqrt (torusRealNorm z.re ^ 2 + z.im ^ 2) from
    funext torusComplexNorm_def]
  exact Real.continuous_sqrt.comp <|
    ((continuous_torusRealNorm.comp Complex.continuous_re).pow 2).add (Complex.continuous_im.pow 2)

/-- Halving identity `min (‖z / 2‖_𝕋) (‖z / 2 - 1 / 2‖_𝕋) = ‖z‖_𝕋 / 2` for `z : ℂ`. -/
theorem torusComplexNorm_half_mul (z : ℂ) :
    min (torusComplexNorm (z / 2)) (torusComplexNorm (z / 2 - 1 / 2)) =
      torusComplexNorm z / 2 := by
  have hmin : ∀ a c b : ℝ, 0 ≤ a → 0 ≤ c →
      min (Real.sqrt (a ^ 2 + b ^ 2)) (Real.sqrt (c ^ 2 + b ^ 2)) =
        Real.sqrt (min a c ^ 2 + b ^ 2) := fun a c b ha hc ↦ by
    rcases le_total a c with h | h
    · rw [min_eq_left h, min_eq_left (Real.sqrt_le_sqrt (by nlinarith))]
    · rw [min_eq_right h, min_eq_right (Real.sqrt_le_sqrt (by nlinarith))]
  simp only [torusComplexNorm_def, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, zero_div, sub_zero]
  rw [hmin _ _ _ (torusRealNorm_nonneg _) (torusRealNorm_nonneg _), torusRealNorm_half_mul z.re,
    show (torusRealNorm z.re / 2) ^ 2 + (z.im / 2) ^ 2 =
      (torusRealNorm z.re ^ 2 + z.im ^ 2) / (2 : ℝ) ^ 2 by ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- The closed horizontal strip `𝔻_R = {z ∈ ℂ | |Im z| ≤ R}` of half-width `R`. -/
def complexStrip (R : ℝ) : Set ℂ := {z : ℂ | |z.im| ≤ R}
theorem complexStrip_def (R : ℝ) : complexStrip R = {z : ℂ | |z.im| ≤ R} := by rfl
@[simp, grind =] theorem mem_complexStrip {R : ℝ} {z : ℂ} : z ∈ complexStrip R ↔ |z.im| ≤ R := by
  rfl
theorem complexStrip_mono {R₁ R₂ : ℝ} (h : R₁ ≤ R₂) : complexStrip R₁ ⊆ complexStrip R₂ :=
  fun _ hz ↦ le_trans hz h
theorem ofReal_mem_complexStrip {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : (x : ℂ) ∈ complexStrip R := by
  simpa using hR
theorem neg_mem_complexStrip {R : ℝ} {z : ℂ} (hz : z ∈ complexStrip R) : -z ∈ complexStrip R := by
  simpa using hz
theorem add_int_mem_complexStrip {R : ℝ} {z : ℂ} (hz : z ∈ complexStrip R) (n : ℤ) :
    z + n ∈ complexStrip R := by simpa using hz

/-- The supremum norm `|v|_R = sup_{z ∈ 𝔻_R} ‖v z‖` on the horizontal strip `𝔻_R`. -/
noncomputable def stripSupNorm (R : ℝ) (v : ℂ → ℂ) : ℝ :=
  sSup (Set.image (fun z ↦ ‖v z‖) (complexStrip R))
theorem stripSupNorm_def (R : ℝ) (v : ℂ → ℂ) :
    stripSupNorm R v = sSup (Set.image (fun z ↦ ‖v z‖) (complexStrip R)) := by rfl

private lemma periodic_add_int {v : ℂ → ℂ} (hper : ∀ z, v (z + 1) = v z) (z : ℂ) (n : ℤ) :
    v (z + (n : ℂ)) = v z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => simp only [Int.cast_add, Int.cast_one, ← add_assoc, hper, ih]
  | pred k ih =>
    have h1 := hper (z + (-(k : ℤ) - 1 : ℤ))
    rw [show z + (-(k : ℤ) - 1 : ℤ) + 1 = z + (-(k : ℤ) : ℤ) by push_cast; ring] at h1
    exact h1.symm.trans ih

/-- A `1`-periodic function continuous on `complexStrip R` is bounded on `complexStrip R`. -/
theorem bddAbove_norm_complexStrip {R : ℝ} {v : ℂ → ℂ} (hper : ∀ z, v (z + 1) = v z)
    (hcont : ContinuousOn v (complexStrip R)) :
    BddAbove (Set.image (fun z ↦ ‖v z‖) (complexStrip R)) := by
  by_cases hR : R < 0
  · exact ⟨0, fun _ ⟨z, hz, _⟩ ↦
      False.elim (not_lt.mpr ((abs_nonneg z.im).trans (mem_complexStrip.mp hz)) hR)⟩
  push Not at hR
  set K : Set ℂ := (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
    (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-R) R)
  have hK_sub : K ⊆ complexStrip R := fun _ ⟨⟨_, _⟩, ⟨_, hy⟩, h⟩ ↦ h ▸ by simp [abs_le, hy.1, hy.2]
  have hK_compact : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image <|
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  obtain ⟨M, hM⟩ := (hK_compact.image_of_continuousOn (hcont.mono hK_sub).norm).bddAbove
  refine ⟨M, fun _ ⟨z, hz, h⟩ ↦ h ▸ ?_⟩
  have hwK : z + ((-⌊z.re⌋ : ℤ) : ℂ) ∈ K := ⟨(z.re - ⌊z.re⌋, z.im),
    ⟨⟨sub_nonneg.mpr (Int.floor_le z.re), by linarith [Int.lt_floor_add_one z.re]⟩,
      abs_le.mp (mem_complexStrip.mp hz)⟩, by apply Complex.ext <;> simp [sub_eq_add_neg]⟩
  dsimp only; rw [(periodic_add_int hper z (-⌊z.re⌋)).symm]; exact hM ⟨_, hwK, rfl⟩

/-- Pointwise bound by `stripSupNorm R v` for a `1`-periodic function continuous on `𝔻_R`. -/
theorem norm_le_stripSupNorm {R : ℝ} {v : ℂ → ℂ} (hper : ∀ z, v (z + 1) = v z)
    (hcont : ContinuousOn v (complexStrip R)) {z : ℂ} (hz : z ∈ complexStrip R) :
    ‖v z‖ ≤ stripSupNorm R v := le_csSup (bddAbove_norm_complexStrip hper hcont) ⟨z, hz, rfl⟩
theorem stripSupNorm_nonneg (R : ℝ) (v : ℂ → ℂ) : 0 ≤ stripSupNorm R v :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

/-! ### Analytic cosine-type potentials `mathscr{V}_R` and `mathscr{V}` -/

/-- A potential `v : ℂ → ℂ` is an analytic cosine-type potential on `𝔻_R` with lower/upper
constants `κ₁, κ₂ > 0` if `R > 0`, `v` is `1`-periodic, analytic on a neighborhood of `𝔻_R`, and
satisfies `κ₁ ‖z₁ - z₂‖_𝕋 ‖z₁ + z₂‖_𝕋 ≤ ‖v z₁ - v z₂‖ ≤ κ₂ ‖z₁ - z₂‖_𝕋 ‖z₁ + z₂‖_𝕋` on `𝔻_R`. -/
def IsCosineTypePotentialOn (R κ₁ κ₂ : ℝ) (v : ℂ → ℂ) : Prop :=
  0 < R ∧ 0 < κ₁ ∧ 0 < κ₂ ∧ (∀ z, v (z + 1) = v z) ∧
    AnalyticOnNhd ℂ v (complexStrip R) ∧
    ∀ z₁ ∈ complexStrip R, ∀ z₂ ∈ complexStrip R,
      κ₁ * torusComplexNorm (z₁ - z₂) * torusComplexNorm (z₁ + z₂) ≤ ‖v z₁ - v z₂‖ ∧
      ‖v z₁ - v z₂‖ ≤ κ₂ * torusComplexNorm (z₁ - z₂) * torusComplexNorm (z₁ + z₂)

theorem isCosineTypePotentialOn_def (R κ₁ κ₂ : ℝ) (v : ℂ → ℂ) :
    IsCosineTypePotentialOn R κ₁ κ₂ v ↔
      0 < R ∧ 0 < κ₁ ∧ 0 < κ₂ ∧ (∀ z, v (z + 1) = v z) ∧
        AnalyticOnNhd ℂ v (complexStrip R) ∧
        ∀ z₁ ∈ complexStrip R, ∀ z₂ ∈ complexStrip R,
          κ₁ * torusComplexNorm (z₁ - z₂) * torusComplexNorm (z₁ + z₂) ≤ ‖v z₁ - v z₂‖ ∧
          ‖v z₁ - v z₂‖ ≤ κ₂ * torusComplexNorm (z₁ - z₂) * torusComplexNorm (z₁ + z₂) := by rfl

/-- The analytic cosine-type potential class `mathscr{V}_R` on `𝔻_R`. -/
def InPotentialClass (R : ℝ) (v : ℂ → ℂ) : Prop := ∃ κ₁ κ₂, IsCosineTypePotentialOn R κ₁ κ₂ v
theorem inPotentialClass_def (R : ℝ) (v : ℂ → ℂ) :
    InPotentialClass R v ↔ ∃ κ₁ κ₂, IsCosineTypePotentialOn R κ₁ κ₂ v := by rfl

/-- The union potential class `mathscr{V} = ⋃_{R > 0} mathscr{V}_R`. -/
def InPotentialClassUnion (v : ℂ → ℂ) : Prop := ∃ R, InPotentialClass R v
theorem inPotentialClassUnion_def (v : ℂ → ℂ) :
    InPotentialClassUnion v ↔ ∃ R, InPotentialClass R v := by rfl

/-- Restricting the strip width preserves `IsCosineTypePotentialOn`. -/
theorem IsCosineTypePotentialOn.mono {R₁ R₂ κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R₂ κ₁ κ₂ v) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) :
    IsCosineTypePotentialOn R₁ κ₁ κ₂ v := by
  rcases hv with ⟨_, hκ₁, hκ₂, hper, hanal, hbound⟩
  have hsub := complexStrip_mono hR
  exact ⟨hR₁, hκ₁, hκ₂, hper, hanal.mono hsub,
    fun z₁ hz₁ z₂ hz₂ ↦ hbound z₁ (hsub hz₁) z₂ (hsub hz₂)⟩

/-- Every cosine-type potential on `𝔻_R` is even on `𝔻_R`. -/
theorem IsCosineTypePotentialOn.even {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) {z : ℂ} (hz : z ∈ complexStrip R) : v (-z) = v z := by
  have h := (hv.2.2.2.2.2 (-z) (neg_mem_complexStrip hz) z hz).2
  simp only [neg_add_cancel, torusComplexNorm_zero, mul_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- Every cosine-type potential on `𝔻_R` is continuous on `𝔻_R`. -/
theorem IsCosineTypePotentialOn.continuousOn {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) : ContinuousOn v (complexStrip R) :=
  hv.2.2.2.2.1.continuousOn

/-- Every cosine-type potential on `𝔻_R` is Lipschitz with respect to `torusComplexNorm`. -/
theorem IsCosineTypePotentialOn.lipschitz_bound {R κ₁ κ₂ : ℝ} {v : ℂ → ℂ}
    (hv : IsCosineTypePotentialOn R κ₁ κ₂ v) :
    ∃ C > 0, ∀ z₁ ∈ complexStrip R, ∀ z₂ ∈ complexStrip R,
      ‖v z₁ - v z₂‖ ≤ C * torusComplexNorm (z₁ - z₂) := by
  rcases hv with ⟨hR, _, hκ₂, _, _, hbound⟩
  refine ⟨κ₂ * (1 / 2 + 2 * R), by positivity, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hupper := (hbound z₁ hz₁ z₂ hz₂).2
  rw [mem_complexStrip] at hz₁ hz₂
  have him : |(z₁ + z₂).im| ≤ 2 * R := by rw [Complex.add_im]; linarith [abs_add_le z₁.im z₂.im]
  have hsum_le : torusComplexNorm (z₁ + z₂) ≤ 1 / 2 + 2 * R := by
    rw [torusComplexNorm_def]
    have hre := torusRealNorm_le_half (z₁ + z₂).re
    have hre0 := torusRealNorm_nonneg (z₁ + z₂).re
    have him2 : (z₁ + z₂).im ^ 2 ≤ (2 * R) ^ 2 := by
      nlinarith [sq_abs (z₁ + z₂).im, abs_nonneg (z₁ + z₂).im]
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  exact hupper.trans <| (mul_le_mul_of_nonneg_left hsum_le
    (mul_nonneg hκ₂.le (torusComplexNorm_nonneg _))).trans_eq (by ring)

/-! ### Trigonometric estimates and the cosine potential -/

private lemma norm_sin_sq (w : ℂ) :
    ‖Complex.sin w‖ ^ 2 = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have hsin : Complex.sin w = ((Real.sin w.re * Real.cosh w.im : ℝ) : ℂ) +
      ((Real.cos w.re * Real.sinh w.im : ℝ) : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im w]
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp only [Complex.ofReal_sin, Complex.ofReal_cos, Complex.ofReal_cosh, Complex.ofReal_sinh,
      Complex.ofReal_mul]; ring
  rw [hsin, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add]
  nlinarith [Real.cosh_sq w.im, Real.sin_sq_add_cos_sq w.re]

private lemma abs_sin_pi_eq (x : ℝ) :
    |Real.sin (Real.pi * x)| = Real.sin (Real.pi * torusRealNorm x) := by
  obtain ⟨l, hl⟩ := exists_int_abs_sub_eq_torusRealNorm x
  rw [show Real.pi * x = Real.pi * (x - l) + l * Real.pi by ring, Real.sin_add_int_mul_pi,
    abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hle : |x - l| ≤ 1 / 2 := by rw [abs_sub_comm, hl]; exact torusRealNorm_le_half x
  have hsin_nn : 0 ≤ Real.sin (Real.pi * |x - l|) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (abs_nonneg _))
      (by nlinarith [Real.pi_pos])
  rw [show |Real.sin (Real.pi * (x - l))| = Real.sin (Real.pi * |x - l|) by
    rcases le_total 0 (x - l) with h | h
    · rw [abs_of_nonneg h] at hsin_nn ⊢; exact abs_of_nonneg hsin_nn
    · rw [abs_of_nonpos h] at hsin_nn ⊢
      have hle0 : Real.sin (Real.pi * (x - l)) ≤ 0 := by
        rw [mul_neg, Real.sin_neg] at hsin_nn; linarith
      rw [abs_of_nonpos hle0, mul_neg, Real.sin_neg], abs_sub_comm, hl]

private lemma abs_sinh_eq (t : ℝ) : |Real.sinh t| = Real.sinh |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)])]
  · rw [abs_of_nonpos h, Real.sinh_neg, abs_of_nonpos (by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show t ≤ -t by linarith)])]

private lemma self_le_sinh {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have ha : 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    simpa [Finset.sum_range_succ, Nat.factorial, div_eq_mul_inv] using
      Real.sum_le_exp_of_nonneg hu 3
  have ha0 : 0 < 1 + u + u ^ 2 / 2 := by nlinarith
  have hinv : Real.exp (-u) ≤ (1 + u + u ^ 2 / 2)⁻¹ := by rw [Real.exp_neg]; exact inv_anti₀ ha0 ha
  have hdiff : 2 * u ≤ (1 + u + u ^ 2 / 2) - (1 + u + u ^ 2 / 2)⁻¹ := by
    rw [← sub_nonneg, show 1 + u + u ^ 2 / 2 - (1 + u + u ^ 2 / 2)⁻¹ - 2 * u =
      (u ^ 4 / 4) / (1 + u + u ^ 2 / 2) by field_simp [ha0.ne']; ring]; positivity
  rw [Real.sinh_eq]; linarith

private lemma sinh_le_seven_sixths_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    Real.sinh u ≤ 7 / 6 * u := by
  have hneg : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hexp : Real.exp u ≤ (1 - u)⁻¹ :=
    (show Real.exp u = (Real.exp (-u))⁻¹ by rw [Real.exp_neg, inv_inv]) ▸ inv_anti₀ hpos hneg
  have halg : (1 - u)⁻¹ - (1 - u) ≤ 7 / 3 * u := by
    rw [← sub_nonneg, show 7 / 3 * u - ((1 - u)⁻¹ - (1 - u)) =
      u * (1 - 4 * u) / (3 * (1 - u)) by field_simp [hpos.ne']; ring]
    exact div_nonneg (mul_nonneg hu0 (by linarith)) (by linarith)
  rw [Real.sinh_eq]; linarith

private lemma two_mul_torusComplexNorm_le_norm_sin_pi (z : ℂ) :
    2 * torusComplexNorm z ≤ ‖Complex.sin (Real.pi * z)‖ := by
  have hsin_lb : 2 * torusRealNorm z.re ≤ |Real.sin (Real.pi * z.re)| := by
    rw [abs_sin_pi_eq]
    have hj := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (torusRealNorm_nonneg z.re))
      (by nlinarith [Real.pi_pos, torusRealNorm_le_half z.re])
    rwa [show 2 / Real.pi * (Real.pi * torusRealNorm z.re) = 2 * torusRealNorm z.re by
      field_simp [Real.pi_pos.ne']] at hj
  have hsinh_lb : 2 * |z.im| ≤ |Real.sinh (Real.pi * z.im)| := by
    rw [abs_sinh_eq, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [self_le_sinh (mul_nonneg Real.pi_pos.le (abs_nonneg z.im)),
      Real.pi_gt_three, abs_nonneg z.im]
  have hsq : (2 * torusComplexNorm z) ^ 2 ≤ ‖Complex.sin (Real.pi * z)‖ ^ 2 := by
    rw [norm_sin_sq, show (Real.pi * z).re = Real.pi * z.re by simp,
      show (Real.pi * z).im = Real.pi * z.im by simp, mul_pow, torusComplexNorm_def,
      Real.sq_sqrt (by positivity)]
    nlinarith [sq_abs (Real.sin (Real.pi * z.re)), sq_abs (Real.sinh (Real.pi * z.im)),
      sq_abs z.im, torusRealNorm_nonneg z.re, abs_nonneg z.im]
  nlinarith [norm_nonneg (Complex.sin (Real.pi * z)), torusComplexNorm_nonneg z]

private lemma norm_sin_pi_le_four_mul_torusComplexNorm {z : ℂ} (hz : |z.im| ≤ 1 / 16) :
    ‖Complex.sin (Real.pi * z)‖ ≤ 4 * torusComplexNorm z := by
  have hsin_ub : |Real.sin (Real.pi * z.re)| ≤ 4 * torusRealNorm z.re := by
    rw [abs_sin_pi_eq]
    nlinarith [Real.sin_le (mul_nonneg Real.pi_pos.le (torusRealNorm_nonneg z.re)),
      Real.pi_lt_four, torusRealNorm_nonneg z.re]
  have hsinh_ub : |Real.sinh (Real.pi * z.im)| ≤ 4 * |z.im| := by
    rw [abs_sinh_eq, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [sinh_le_seven_sixths_mul (mul_nonneg Real.pi_pos.le (abs_nonneg z.im))
      (by nlinarith [Real.pi_lt_four, abs_nonneg z.im]), Real.pi_lt_d2, abs_nonneg z.im]
  have hsq : ‖Complex.sin (Real.pi * z)‖ ^ 2 ≤ (4 * torusComplexNorm z) ^ 2 := by
    rw [norm_sin_sq, show (Real.pi * z).re = Real.pi * z.re by simp,
      show (Real.pi * z).im = Real.pi * z.im by simp, mul_pow, torusComplexNorm_def,
      Real.sq_sqrt (by positivity)]
    nlinarith [sq_abs (Real.sin (Real.pi * z.re)), sq_abs (Real.sinh (Real.pi * z.im)),
      sq_abs z.im, abs_nonneg (Real.sin (Real.pi * z.re)), abs_nonneg (Real.sinh (Real.pi * z.im))]
  nlinarith [norm_nonneg (Complex.sin (Real.pi * z)), torusComplexNorm_nonneg z]

private lemma norm_cos_two_pi_sub (z₁ z₂ : ℂ) :
    ‖Complex.cos (2 * Real.pi * z₁) - Complex.cos (2 * Real.pi * z₂)‖ =
      2 * ‖Complex.sin (Real.pi * (z₁ + z₂))‖ * ‖Complex.sin (Real.pi * (z₁ - z₂))‖ := by
  have h := Complex.cos_sub_cos (2 * Real.pi * z₁) (2 * Real.pi * z₂)
  rw [show (2 * (Real.pi : ℂ) * z₁ + 2 * (Real.pi : ℂ) * z₂) / 2 = (Real.pi : ℂ) * (z₁ + z₂)
      by ring,
    show (2 * (Real.pi : ℂ) * z₁ - 2 * (Real.pi : ℂ) * z₂) / 2 = (Real.pi : ℂ) * (z₁ - z₂)
      by ring] at h
  rw [h, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat]

/-- The cosine potential `z ↦ cos(2πz)` belongs to `mathscr{V}_R` with constants `κ₁ = 2` and
`κ₂ = 32` for every `0 < R ≤ 1 / 32`. -/
theorem cos_two_pi_isCosineTypePotentialOn {R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1 / 32) :
    IsCosineTypePotentialOn R 2 32 (fun z ↦ Complex.cos (2 * Real.pi * z)) := by
  refine ⟨hR0, by norm_num, by norm_num, fun z ↦ by
      dsimp only
      rw [show 2 * (Real.pi : ℂ) * (z + 1) = 2 * (Real.pi : ℂ) * z + 2 * Real.pi by ring,
        Complex.cos_add_two_pi],
    fun z _ ↦ (Complex.differentiable_cos.comp
      ((differentiable_const (2 * (Real.pi : ℂ))).mul differentiable_id)).analyticAt z,
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [mem_complexStrip] at hz₁ hz₂; rw [norm_cos_two_pi_sub]
  have hlb1 := two_mul_torusComplexNorm_le_norm_sin_pi (z₁ + z₂)
  have hlb2 := two_mul_torusComplexNorm_le_norm_sin_pi (z₁ - z₂)
  have hub1 := norm_sin_pi_le_four_mul_torusComplexNorm
    (z := z₁ + z₂) (by rw [Complex.add_im]; linarith [abs_add_le z₁.im z₂.im])
  have hub2 := norm_sin_pi_le_four_mul_torusComplexNorm
    (z := z₁ - z₂) (by rw [Complex.sub_im]; linarith [abs_sub z₁.im z₂.im])
  constructor <;> nlinarith [torusComplexNorm_nonneg (z₁ + z₂), torusComplexNorm_nonneg (z₁ - z₂),
    norm_nonneg (Complex.sin (Real.pi * (z₁ + z₂))),
    norm_nonneg (Complex.sin (Real.pi * (z₁ - z₂)))]

/-- The cosine potential `z ↦ cos(2πz)` belongs to `mathscr{V}`. -/
theorem cos_two_pi_inPotentialClassUnion :
    InPotentialClassUnion (fun z ↦ Complex.cos (2 * Real.pi * z)) :=
  ⟨1 / 32, 2, 32, cos_two_pi_isCosineTypePotentialOn (by norm_num) le_rfl⟩

/-! ### Examples in `mathscr{V}` (Remark `v1`) -/

private lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have h3 := norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))
  rw [Complex.norm_exp, Complex.norm_exp] at h3; simp only [Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, zero_sub, Complex.neg_re, Complex.neg_im, neg_neg] at h3
  linarith [Real.exp_le_exp.mpr (neg_le_abs w.im), Real.exp_le_exp.mpr (le_abs_self w.im)]

/-- **Example 1**: Any cosine polynomial
`v₁(z) = cos(2πz) + ∑_{k=2}^n λ_k cos^k(2πz)` with `∑_{k=2}^n k ‖λ_k‖ < 1` belongs to
`InPotentialClassUnion`. -/
theorem cosPoly_inPotentialClassUnion (n : ℕ) (lam : ℕ → ℂ)
    (hlam : ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * ‖lam k‖ < 1) :
    InPotentialClassUnion (fun z ↦ Complex.cos (2 * Real.pi * z) +
      ∑ k ∈ Finset.Icc 2 n, lam k * Complex.cos (2 * Real.pi * z) ^ k) := by
  set S : ℝ := ∑ k ∈ Finset.Icc 2 n, (k : ℝ) * ‖lam k‖
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
    (show Continuous (fun r : ℝ ↦ Real.exp (2 * Real.pi * r) ^ n * S) by fun_prop).continuousAt
    ((1 + S) / 2 - S) (by linarith)
  let R₁ : ℝ := min (1 / 32) (δ / 2)
  have hR₁0 : 0 < R₁ := lt_min (by norm_num) (half_pos hδpos)
  have hexp_bound : Real.exp (2 * Real.pi * R₁) ^ n * S ≤ (1 + S) / 2 := by
    have hval := hδ (show dist R₁ 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos hR₁0]; linarith [min_le_right (1 / 32 : ℝ) (δ / 2)])
    rw [Real.dist_eq, mul_zero, Real.exp_zero, one_pow, one_mul] at hval
    linarith [(abs_lt.mp hval).2]
  have hcos := cos_two_pi_isCosineTypePotentialOn hR₁0 (min_le_left _ _)
  refine ⟨R₁, 1 - S, 64, hR₁0, by linarith, by norm_num, fun z ↦ by simp only [hcos.2.2.2.1 z],
    hcos.2.2.2.2.1.add ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · have hsum_an : AnalyticOnNhd ℂ
        (∑ k ∈ Finset.Icc 2 n, fun z ↦ lam k * Complex.cos (2 * Real.pi * z) ^ k)
        (complexStrip R₁) := Finset.analyticOnNhd_sum (Finset.Icc 2 n) fun k _ ↦
      (analyticOnNhd_const (𝕜 := ℂ)).mul (hcos.2.2.2.2.1.pow k)
    convert hsum_an using 1; ext z; simp
  · rw [mem_complexStrip] at hz₁ hz₂
    set c₁ : ℂ := Complex.cos (2 * Real.pi * z₁); set c₂ : ℂ := Complex.cos (2 * Real.pi * z₂)
    set u : ℂ := ∑ k ∈ Finset.Icc 2 n, lam k * ∑ l ∈ Finset.range k, c₁ ^ l * c₂ ^ (k - 1 - l)
    have hfactor : (c₁ + ∑ k ∈ Finset.Icc 2 n, lam k * c₁ ^ k) -
        (c₂ + ∑ k ∈ Finset.Icc 2 n, lam k * c₂ ^ k) = (c₁ - c₂) * (1 + u) := by
      have hsum : (∑ k ∈ Finset.Icc 2 n, lam k * c₁ ^ k) -
          (∑ k ∈ Finset.Icc 2 n, lam k * c₂ ^ k) = (c₁ - c₂) * u := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by linear_combination lam k * -(geom_sum₂_mul c₁ c₂ k)
      linear_combination hsum
    have hcos_le : ∀ z : ℂ, |z.im| ≤ R₁ → ‖Complex.cos (2 * Real.pi * z)‖ ≤
        Real.exp (2 * Real.pi * R₁) := fun z hz ↦ (norm_cos_le_exp_abs_im _).trans <| by
      rw [show |(2 * (Real.pi : ℂ) * z).im| = 2 * Real.pi * |z.im| by
        simp [abs_mul, abs_of_pos Real.pi_pos]]
      exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hexp1 : 1 ≤ Real.exp (2 * Real.pi * R₁) := Real.one_le_exp (by positivity)
    have hu : ‖u‖ ≤ (1 + S) / 2 := by
      have hS_eq : ∑ k ∈ Finset.Icc 2 n, ‖lam k‖ * ((k : ℝ) * Real.exp (2 * Real.pi * R₁) ^ n) =
          Real.exp (2 * Real.pi * R₁) ^ n * S := by
        simp only [S, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      refine (norm_sum_le _ _).trans <|
        ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq hS_eq).trans hexp_bound
      rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hkn : k - 1 ≤ n := by have := (Finset.mem_Icc.mp hk).2; omega
      have hinner : ∀ l ∈ Finset.range k,
          ‖c₁ ^ l * c₂ ^ (k - 1 - l)‖ ≤ Real.exp (2 * Real.pi * R₁) ^ n := fun l hl ↦ by
        rw [norm_mul, norm_pow, norm_pow]
        have hlk : l + (k - 1 - l) = k - 1 := by have := Finset.mem_range.mp hl; omega
        exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hcos_le z₁ hz₁) l)
          (pow_le_pow_left₀ (norm_nonneg _) (hcos_le z₂ hz₂) _)
          (by positivity) (by positivity)).trans
          (by rw [← pow_add, hlk]; exact pow_le_pow_right₀ hexp1 hkn)
      exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum hinner).trans (by simp)
    have h1u_lb : (1 - S) / 2 ≤ ‖1 + u‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-u)
      simp only [norm_one, norm_neg, sub_neg_eq_add] at htri; linarith
    have h1u_ub : ‖1 + u‖ ≤ 2 := by
      have htri := norm_add_le (1 : ℂ) u; simp only [norm_one] at htri; linarith
    have hcb := hcos.2.2.2.2.2 z₁ hz₁ z₂ hz₂
    rw [hfactor, norm_mul]
    constructor <;> nlinarith [hcb.1, hcb.2, h1u_lb, h1u_ub, norm_nonneg (c₁ - c₂),
      norm_nonneg (1 + u), torusComplexNorm_nonneg (z₁ - z₂), torusComplexNorm_nonneg (z₁ + z₂)]

private lemma norm_sin_nat_mul_le (n : ℕ) (w : ℂ) :
    ‖Complex.sin ((n : ℂ) * w)‖ ≤ (n : ℝ) * Real.exp ((n : ℝ) * |w.im|) * ‖Complex.sin w‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℂ) * w = (k : ℂ) * w + w by push_cast; ring, Complex.sin_add]
    have hcos_k : ‖Complex.cos ((k : ℂ) * w)‖ ≤ Real.exp ((k : ℝ) * |w.im|) :=
      (norm_cos_le_exp_abs_im _).trans (by
        rw [show |((k : ℂ) * w).im| = (k : ℝ) * |w.im| by simp [abs_mul]])
    have hexp_add : Real.exp ((k : ℝ) * |w.im|) * Real.exp |w.im| =
        Real.exp (((k + 1 : ℕ) : ℝ) * |w.im|) := by rw [← Real.exp_add]; congr 1; push_cast; ring
    have hexp_le : Real.exp ((k : ℝ) * |w.im|) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * |w.im|) :=
      Real.exp_le_exp.mpr (by push_cast; nlinarith [abs_nonneg w.im])
    have h1 := norm_add_le (Complex.sin ((k : ℂ) * w) * Complex.cos w)
      (Complex.cos ((k : ℂ) * w) * Complex.sin w)
    rw [norm_mul, norm_mul] at h1
    have h2 := (mul_le_mul ih (norm_cos_le_exp_abs_im w) (norm_nonneg _) (by positivity)).trans_eq
      (show (k : ℝ) * Real.exp ((k : ℝ) * |w.im|) * ‖Complex.sin w‖ * Real.exp |w.im| =
        (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * |w.im|) * ‖Complex.sin w‖ by rw [← hexp_add]; ring)
    have h3 := mul_le_mul_of_nonneg_right (hcos_k.trans hexp_le) (norm_nonneg (Complex.sin w))
    have hsum : ((k + 1 : ℕ) : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * |w.im|) * ‖Complex.sin w‖ =
        (k : ℝ) * Real.exp (((k + 1 : ℕ) : ℝ) * |w.im|) * ‖Complex.sin w‖ +
          Real.exp (((k + 1 : ℕ) : ℝ) * |w.im|) * ‖Complex.sin w‖ := by push_cast; ring
    linarith

private lemma norm_cos_two_pi_nat_mul_sub_le {R₁ : ℝ} (n : ℕ) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ complexStrip R₁) (hz₂ : z₂ ∈ complexStrip R₁) :
    ‖Complex.cos (2 * Real.pi * (n : ℂ) * z₁) - Complex.cos (2 * Real.pi * (n : ℂ) * z₂)‖ ≤
      (n : ℝ) ^ 2 * Real.exp (2 * Real.pi * (n : ℝ) * R₁) *
        ‖Complex.cos (2 * Real.pi * z₁) - Complex.cos (2 * Real.pi * z₂)‖ := by
  rw [mem_complexStrip] at hz₁ hz₂
  set w₁ : ℂ := (Real.pi : ℂ) * (z₁ + z₂); set w₂ : ℂ := (Real.pi : ℂ) * (z₁ - z₂)
  rw [show 2 * (Real.pi : ℂ) * (n : ℂ) * z₁ = 2 * (Real.pi : ℂ) * ((n : ℂ) * z₁) by ring,
    show 2 * (Real.pi : ℂ) * (n : ℂ) * z₂ = 2 * (Real.pi : ℂ) * ((n : ℂ) * z₂) by ring,
    norm_cos_two_pi_sub, norm_cos_two_pi_sub,
    show (Real.pi : ℂ) * ((n : ℂ) * z₁ + (n : ℂ) * z₂) = (n : ℂ) * w₁ by simp only [w₁]; ring,
    show (Real.pi : ℂ) * ((n : ℂ) * z₁ - (n : ℂ) * z₂) = (n : ℂ) * w₂ by simp only [w₂]; ring]
  have him_sum : |w₁.im| + |w₂.im| ≤ 2 * Real.pi * R₁ := by
    rw [show |w₁.im| = Real.pi * |z₁.im + z₂.im| by simp [w₁, abs_mul, abs_of_pos Real.pi_pos],
      show |w₂.im| = Real.pi * |z₁.im - z₂.im| by simp [w₂, abs_mul, abs_of_pos Real.pi_pos]]
    have ⟨_, _⟩ := abs_le.mp hz₁; have ⟨_, _⟩ := abs_le.mp hz₂
    have hmax : |z₁.im + z₂.im| + |z₁.im - z₂.im| ≤ 2 * R₁ := by
      rcases le_total 0 (z₁.im + z₂.im) with h3 | h3 <;>
        rcases le_total 0 (z₁.im - z₂.im) with h4 | h4 <;>
        simp only [abs_of_nonneg, abs_of_nonpos, h3, h4] <;> linarith
    nlinarith [Real.pi_pos]
  have hexp_le : Real.exp ((n : ℝ) * |w₁.im|) * Real.exp ((n : ℝ) * |w₂.im|) ≤
      Real.exp (2 * Real.pi * (n : ℝ) * R₁) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hmul := mul_le_mul (norm_sin_nat_mul_le n w₁) (norm_sin_nat_mul_le n w₂)
    (norm_nonneg _) (by positivity)
  have h1 : 2 * ‖Complex.sin ((n : ℂ) * w₁)‖ * ‖Complex.sin ((n : ℂ) * w₂)‖ ≤
      (n : ℝ) ^ 2 * (Real.exp ((n : ℝ) * |w₁.im|) * Real.exp ((n : ℝ) * |w₂.im|)) *
        (2 * ‖Complex.sin w₁‖ * ‖Complex.sin w₂‖) := by nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)) (by positivity))

private noncomputable def fourierC (f : ℂ → ℂ) (k : ℤ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..1, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) * f x

private lemma fourierC_shift {R : ℝ} {f : ℂ → ℂ} (hper : ∀ z, f (z + 1) = f z)
    (hanal : AnalyticOnNhd ℂ f (complexStrip R)) (k : ℤ) {y : ℝ} (hy : |y| ≤ R) :
    fourierC f k = ∫ x : ℝ in (0 : ℝ)..1,
      Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I))) *
        f ((x : ℂ) + (y : ℂ) * Complex.I) := by
  let g : ℂ → ℂ := fun ζ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) * ζ)) * f ζ
  have hsub : Set.uIcc (0 : ℝ) 1 ×ℂ Set.uIcc (0 : ℝ) y ⊆ complexStrip R := by
    rintro ζ ⟨_, hζim⟩; simp only [mem_complexStrip, Set.mem_preimage] at hζim ⊢
    obtain ⟨hy1, hy2⟩ := abs_le.mp hy
    rcases le_total 0 y with hy0 | hy0
    · rw [Set.uIcc_of_le hy0] at hζim; exact abs_le.mpr ⟨by linarith [hζim.1], by linarith [hζim.2]⟩
    · rw [Set.uIcc_of_ge hy0] at hζim; exact abs_le.mpr ⟨by linarith [hζim.1], by linarith [hζim.2]⟩
  have hdiff : DifferentiableOn ℂ g (Set.uIcc (0 : ℝ) 1 ×ℂ Set.uIcc (0 : ℝ) y) :=
    (Complex.differentiable_exp.comp
      (((differentiable_const _).mul differentiable_id).neg)).differentiableOn.mul
      (hanal.differentiableOn.mono hsub)
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g 0
    (1 + (y : ℂ) * Complex.I) (by simpa using hdiff)
  have hg_per : ∀ t : ℝ, g (1 + (t : ℂ) * Complex.I) = g ((t : ℂ) * Complex.I) := fun t ↦ by
    dsimp only [g]
    rw [show (1 : ℂ) + (t : ℂ) * Complex.I = (t : ℂ) * Complex.I + 1 by ring, hper]
    congr 1
    rw [show -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t : ℂ) * Complex.I + 1)) =
        -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t : ℂ) * Complex.I)) +
          ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
    add_zero, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, Complex.ofReal_zero,
    zero_mul, Complex.ofReal_one] at hrect
  rw [intervalIntegral.integral_congr fun t _ ↦ hg_per t, add_sub_cancel_right] at hrect
  exact sub_eq_zero.mp hrect

private lemma fourierC_decay {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ} (hper : ∀ z, f (z + 1) = f z)
    (hanal : AnalyticOnNhd ℂ f (complexStrip R)) (n : ℕ) :
    ‖fourierC f (n : ℤ)‖ ≤ stripSupNorm R f * Real.exp (-(2 * Real.pi * (n : ℝ) * R)) := by
  rw [fourierC_shift hper hanal (n : ℤ) (y := -R) (by rw [abs_neg, abs_of_pos hR])]
  have hbd : ∀ x ∈ Set.uIoc (0 : ℝ) 1,
      ‖Complex.exp (-(2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) *
          ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))) *
        f ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)‖ ≤
      stripSupNorm R f * Real.exp (-(2 * Real.pi * (n : ℝ) * R)) := fun x _ ↦ by
    rw [norm_mul, Complex.norm_exp,
      show (-(2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) *
        ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I))).re = -(2 * Real.pi * (n : ℝ) * R) by simp]
    have hfn := norm_le_stripSupNorm hper hanal.continuousOn
      (show (x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I ∈ complexStrip R by simp [abs_of_pos hR])
    rw [mul_comm (stripSupNorm R f)]; exact mul_le_mul_of_nonneg_left hfn (Real.exp_pos _).le
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbd

private lemma fourierC_even {f : ℂ → ℂ} (hper : ∀ z, f (z + 1) = f z)
    (heven : ∀ z, f (-z) = f z) (k : ℤ) : fourierC f (-k) = fourierC f k := by
  dsimp only [fourierC]
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ))) * f x)
    (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_self, sub_zero] at hcomp; rw [← hcomp]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [show ((1 - x : ℝ) : ℂ) = -(x : ℂ) + 1 by push_cast; ring, hper, heven,
    show -(2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (-(x : ℂ) + 1)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ)) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma hasSum_int_to_nat_symm {g : ℤ → ℂ} {s : ℂ} (h : HasSum g s) :
    HasSum (fun m : ℕ ↦ g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ))) (s - g 0) := by
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g k =
      g 0 + ∑ m ∈ Finset.range n, (g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ))) := by
    intro n; induction n with
    | zero => simp
    | succ m ih =>
      have hdisj : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert ((m + 1 : ℕ) : ℤ)
            (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hdisj, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Finset.sum_range_succ]; ring
  have hsum_pair : Summable (fun m : ℕ ↦ g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ))) :=
    (h.summable.comp_injective fun _ _ hab ↦ by omega).add
      (h.summable.comp_injective fun _ _ hab ↦ by omega)
  have htend_icc : Filter.Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), g k)
      Filter.atTop (nhds s) := h.comp <| by
    rw [SummationFilter.unconditional_filter, Filter.tendsto_atTop_atTop]
    exact fun F ↦ ⟨F.sup Int.natAbs, fun n hn k hk ↦ by
      rw [Finset.mem_Icc]; have := (Finset.le_sup hk).trans hn; omega⟩
  have htend_range : Filter.Tendsto
      (fun n : ℕ ↦ ∑ m ∈ Finset.range n, (g ((m + 1 : ℕ) : ℤ) + g (-((m + 1 : ℕ) : ℤ))))
      Filter.atTop (nhds (s - g 0)) :=
    (htend_icc.sub tendsto_const_nhds).congr fun n ↦ by rw [hpart n]; ring
  rw [← tendsto_nhds_unique hsum_pair.hasSum.tendsto_sum_nat htend_range]; exact hsum_pair.hasSum

private lemma cos_term_eq (a w : ℂ) :
    a * Complex.exp (Complex.I * w) + a * Complex.exp (-(Complex.I * w)) =
      2 * a * Complex.cos w := by
  rw [Complex.cos, show w * Complex.I = Complex.I * w by ring,
    show -w * Complex.I = -(Complex.I * w) by ring]; ring

private lemma even_periodic_analytic_hasSum_cos {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hper : ∀ z, f (z + 1) = f z) (heven : ∀ z, f (-z) = f z)
    (hanal : AnalyticOnNhd ℂ f (complexStrip R)) {z : ℂ} (hz : |z.im| < R) :
    HasSum (fun m : ℕ ↦ 2 * fourierC f (m + 1 : ℕ) *
      Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * z)) (f z - fourierC f 0) := by
  have hT : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let fy : ℝ → ℂ := fun x ↦ f ((x : ℂ) + (z.im : ℂ) * Complex.I)
  have hfy_per : Function.Periodic fy 1 := fun x ↦ by
    dsimp only [fy]
    rw [show (((x + 1 : ℝ) : ℂ) + (z.im : ℂ) * Complex.I) =
      ((x : ℂ) + (z.im : ℂ) * Complex.I) + 1 by push_cast; ring, hper]
  have hfy_cont : Continuous fy := hanal.continuousOn.comp_continuous
    (Complex.continuous_ofReal.add continuous_const) fun x ↦ by simp [hz.le]
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨hfy_per.lift, hfy_cont.quotient_liftOn' _⟩
  have hcoeff : ∀ k : ℤ,
      fourierCoeff F k = Complex.exp (-(2 * Real.pi * (k : ℂ) * (z.im : ℂ))) * fourierC f k := by
    intro k; rw [fourierCoeff_eq_intervalIntegral F k 0]
    simp only [one_div, inv_one, one_smul, zero_add, smul_eq_mul]
    rw [fourierC_shift hper hanal k hz.le, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    change fourier (-k) (x : AddCircle (1 : ℝ)) * fy x = _
    rw [fourier_coe_apply]; simp only [Complex.ofReal_one, div_one, Int.cast_neg]
    dsimp only [fy]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring_nf; simp [Complex.I_sq]
  have hdecay_int : ∀ k : ℤ,
      ‖fourierC f k‖ ≤ stripSupNorm R f * Real.exp (-(2 * Real.pi * (k.natAbs : ℝ) * R)) := by
    intro k
    have heq : fourierC f k = fourierC f (k.natAbs : ℤ) := by
      rcases Int.natAbs_eq k with h | h
      · exact congrArg (fourierC f) h
      · exact (congrArg (fourierC f) h).trans (fourierC_even hper heven _)
    rw [heq]; exact fourierC_decay hR hper hanal k.natAbs
  have hsumm_coeff : Summable (fourierCoeff F) := by
    set r : ℝ := Real.exp (-(2 * Real.pi * (R - |z.im|)))
    have hgeom : Summable (fun n : ℕ ↦ stripSupNorm R f * r ^ n) :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))).mul_left _
    refine Summable.of_norm_bounded (Summable.of_nat_of_neg
      (f := fun k : ℤ ↦ stripSupNorm R f * r ^ k.natAbs) (by simpa using hgeom)
      (by simpa using hgeom)) fun k ↦ ?_
    rw [hcoeff k, norm_mul, Complex.norm_exp,
      show (-(2 * (Real.pi : ℂ) * (k : ℂ) * (z.im : ℂ))).re = -(2 * Real.pi * (k : ℝ) * z.im)
        by simp]
    have hkz : -(2 * Real.pi * (k : ℝ) * z.im) ≤ 2 * Real.pi * (k.natAbs : ℝ) * |z.im| := by
      have h1 : -((k : ℝ) * z.im) ≤ |(k : ℝ) * z.im| := neg_le_abs _
      rw [abs_mul, show |(k : ℝ)| = (k.natAbs : ℝ) by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]] at h1; nlinarith [Real.pi_pos]
    rw [show r ^ k.natAbs = Real.exp (-(2 * Real.pi * (k.natAbs : ℝ) * (R - |z.im|))) by
      rw [← Real.exp_nat_mul]; congr 1; ring]
    exact (mul_le_mul (Real.exp_le_exp.mpr hkz) (hdecay_int k) (norm_nonneg _)
      (Real.exp_pos _).le).trans_eq (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
  have hpt := has_pointwise_sum_fourier_series_of_summable hsumm_coeff (z.re : AddCircle (1 : ℝ))
  rw [show F (z.re : AddCircle (1 : ℝ)) = f z by change fy z.re = f z; simp [fy, Complex.re_add_im]]
    at hpt
  have hpt' : HasSum (fun k : ℤ ↦ fourierC f k * Complex.exp (2 * Real.pi * Complex.I * k * z))
      (f z) := hpt.congr_fun fun k ↦ by
    symm; rw [smul_eq_mul, hcoeff k, fourier_coe_apply]; simp only [Complex.ofReal_one, div_one]
    rw [mul_comm (Complex.exp _) (fourierC f k), mul_assoc, ← Complex.exp_add]
    congr 2; conv_rhs => rw [← Complex.re_add_im z]
    rw [mul_add, ← mul_assoc, mul_right_comm (2 * (Real.pi : ℂ)) Complex.I,
      show 2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I * (z.im : ℂ) * Complex.I =
        2 * (Real.pi : ℂ) * (k : ℂ) * (z.im : ℂ) * (Complex.I * Complex.I) by ring,
      Complex.I_mul_I]; ring
  clear hsumm_coeff hpt F hfy_cont hfy_per fy hcoeff hdecay_int hT
  have hsymm := hasSum_int_to_nat_symm hpt'
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at hsymm
  refine hsymm.congr_fun fun m ↦ ?_; symm
  rw [fourierC_even hper heven (m + 1 : ℕ), Int.cast_natCast, Int.cast_neg, Int.cast_natCast,
    show 2 * (Real.pi : ℂ) * Complex.I * ((m + 1 : ℕ) : ℂ) * z =
      Complex.I * (2 * (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) * z) by ring,
    show 2 * (Real.pi : ℂ) * Complex.I * -((m + 1 : ℕ) : ℂ) * z =
      -(Complex.I * (2 * (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) * z)) by ring]
  exact cos_term_eq (fourierC f (m + 1 : ℕ)) (2 * (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) * z)

private lemma cosine_mode_term_bound {R R₁ M D : ℝ} (hR : 0 < R) (hR₁ : R₁ ≤ R / 2)
    (hM0 : 0 ≤ M) (hD0 : 0 ≤ D) {a b : ℂ} (n : ℕ)
    (ha : ‖a‖ ≤ M * Real.exp (-(2 * Real.pi * (n : ℝ) * R)))
    (hb : ‖b‖ ≤ (n : ℝ) ^ 2 * Real.exp (2 * Real.pi * (n : ℝ) * R₁) * D) :
    ‖2 * a * b‖ ≤ (2 * M * (8 / (Real.pi * R) ^ 2 * Real.exp (-(Real.pi * R / 2)) ^ n)) * D := by
  rw [norm_mul, norm_mul, Complex.norm_ofNat]
  have hpiR : 0 < Real.pi * R := mul_pos Real.pi_pos hR
  have hquad : (n : ℝ) ^ 2 * Real.exp (-(Real.pi * R / 2 * (n : ℝ))) ≤ 8 / (Real.pi * R) ^ 2 := by
    have hsum : (Real.pi * R / 2 * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (Real.pi * R / 2 * (n : ℝ)) := by
      have h3 := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ Real.pi * R / 2 * (n : ℝ)) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial, pow_one, Nat.cast_one, div_one] at h3
      linarith [show 0 ≤ Real.pi * R / 2 * (n : ℝ) by positivity]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      show (n : ℝ) ^ 2 = (8 / (Real.pi * R) ^ 2) * ((Real.pi * R / 2 * (n : ℝ)) ^ 2 / 2) by
        field_simp [hpiR.ne']; ring]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hexp : Real.exp (-(2 * Real.pi * (n : ℝ) * R)) * Real.exp (2 * Real.pi * (n : ℝ) * R₁) ≤
      Real.exp (-(Real.pi * R / 2 * (n : ℝ))) * Real.exp (-(Real.pi * R / 2)) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
    exact Real.exp_le_exp.mpr <| by
      have : 0 ≤ Real.pi * (n : ℝ) := mul_nonneg Real.pi_pos.le (Nat.cast_nonneg n)
      nlinarith
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)) hb
    (norm_nonneg _) (by positivity)
  have h2 : 2 * (M * Real.exp (-(2 * Real.pi * (n : ℝ) * R))) *
      ((n : ℝ) ^ 2 * Real.exp (2 * Real.pi * (n : ℝ) * R₁) * D) ≤
      2 * M * ((n : ℝ) ^ 2 * Real.exp (-(Real.pi * R / 2 * (n : ℝ)))) *
        Real.exp (-(Real.pi * R / 2)) ^ n * D := by
    rw [show 2 * (M * Real.exp (-(2 * Real.pi * (n : ℝ) * R))) *
        ((n : ℝ) ^ 2 * Real.exp (2 * Real.pi * (n : ℝ) * R₁) * D) =
        2 * M * (n : ℝ) ^ 2 * D * (Real.exp (-(2 * Real.pi * (n : ℝ) * R)) *
          Real.exp (2 * Real.pi * (n : ℝ) * R₁)) by ring]
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)
  exact (h1.trans h2).trans <| (by gcongr : 2 * M * ((n : ℝ) ^ 2 *
      Real.exp (-(Real.pi * R / 2 * (n : ℝ)))) * Real.exp (-(Real.pi * R / 2)) ^ n * D ≤
    2 * M * (8 / (Real.pi * R) ^ 2) * Real.exp (-(Real.pi * R / 2)) ^ n * D).trans_eq (by ring)

private lemma even_periodic_analytic_lip_cos {R R₁ : ℝ} (hR : 0 < R) (hR₁_half : R₁ ≤ R / 2)
    {f : ℂ → ℂ} (hper : ∀ z, f (z + 1) = f z) (heven : ∀ z, f (-z) = f z)
    (hanal : AnalyticOnNhd ℂ f (complexStrip R)) :
    ∃ C ≥ 0, ∀ z₁ ∈ complexStrip R₁, ∀ z₂ ∈ complexStrip R₁,
      ‖f z₁ - f z₂‖ ≤ C * ‖Complex.cos (2 * Real.pi * z₁) - Complex.cos (2 * Real.pi * z₂)‖ := by
  have hR₁_lt : R₁ < R := by linarith
  let q : ℝ := Real.exp (-(Real.pi * R / 2))
  let K : ℝ := 2 * stripSupNorm R f * (8 / (Real.pi * R) ^ 2)
  have hK0 : 0 ≤ K :=
    mul_nonneg (mul_nonneg (by norm_num) (stripSupNorm_nonneg R f)) (by positivity)
  have hsumm_q : Summable (fun m : ℕ ↦ q ^ (m + 1)) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))).comp_injective Nat.succ_injective
  refine ⟨K * ∑' m : ℕ, q ^ (m + 1), mul_nonneg hK0 (tsum_nonneg fun _ ↦ by positivity),
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  let D : ℝ := ‖Complex.cos (2 * Real.pi * z₁) - Complex.cos (2 * Real.pi * z₂)‖
  let t : ℕ → ℂ := fun m ↦ 2 * fourierC f (m + 1 : ℕ) *
    (Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * z₁) -
      Complex.cos (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * z₂))
  have hdiff_sum : HasSum t (f z₁ - f z₂) := by
    have hsub := (even_periodic_analytic_hasSum_cos hR hper heven hanal
      (lt_of_le_of_lt (mem_complexStrip.mp hz₁) hR₁_lt)).sub
      (even_periodic_analytic_hasSum_cos hR hper heven hanal
        (lt_of_le_of_lt (mem_complexStrip.mp hz₂) hR₁_lt))
    rw [show (f z₁ - fourierC f 0) - (f z₂ - fourierC f 0) = f z₁ - f z₂ by ring] at hsub
    exact hsub.congr_fun fun m ↦ by dsimp only [t]; ring
  have hterm_le : ∀ m : ℕ, ‖t m‖ ≤ K * q ^ (m + 1) * D := fun m ↦
    (cosine_mode_term_bound hR hR₁_half (stripSupNorm_nonneg R f) (norm_nonneg _) (m + 1)
      (fourierC_decay hR hper hanal (m + 1))
      (norm_cos_two_pi_nat_mul_sub_le (m + 1) hz₁ hz₂)).trans_eq (by dsimp only [K, q, D]; ring)
  have hmaj : Summable (fun m : ℕ ↦ K * q ^ (m + 1) * D) := (hsumm_q.mul_left K).mul_right D
  have hnorm : Summable (fun m : ℕ ↦ ‖t m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hmaj
  rw [← hdiff_sum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm).trans <|
    (Summable.tsum_le_tsum hterm_le hnorm hmaj).trans_eq (by rw [tsum_mul_right, tsum_mul_left])

/-- **Example 2**: For any even, `1`-periodic function `f` analytic on a neighborhood of
`complexStrip R` (`R > 0`), there exists `ε₀ > 0` such that `z ↦ cos(2πz) + ε f(z)` belongs to
`InPotentialClassUnion` for all `ε : ℂ` with `‖ε‖ ≤ ε₀`. -/
theorem cosPerturb_inPotentialClassUnion {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hper : ∀ z, f (z + 1) = f z) (heven : ∀ z, f (-z) = f z)
    (hanal : AnalyticOnNhd ℂ f (complexStrip R)) :
    ∃ ε₀ > 0, ∀ ε : ℂ, ‖ε‖ ≤ ε₀ →
      InPotentialClassUnion (fun z ↦ Complex.cos (2 * Real.pi * z) + ε * f z) := by
  let R₁ : ℝ := min (R / 2) (1 / 32)
  have hR₁0 : 0 < R₁ := lt_min (half_pos hR) (by norm_num)
  have hR₁_lt : R₁ < R := by linarith [min_le_left (R / 2) (1 / 32 : ℝ)]
  obtain ⟨C, hC0, hlip⟩ := even_periodic_analytic_lip_cos hR (min_le_left _ _) hper heven hanal
  refine ⟨1 / (2 * (C + 1)), by positivity, fun ε hε ↦ ?_⟩
  have hεC : ‖ε‖ * C ≤ 1 / 2 :=
    (mul_le_mul hε (show C ≤ C + 1 by linarith) hC0 (by positivity)).trans_eq
      (by field_simp [show C + 1 ≠ 0 by linarith])
  have hcos := cos_two_pi_isCosineTypePotentialOn hR₁0 (min_le_right _ _)
  have hper_cos : ∀ z : ℂ, Complex.cos (2 * Real.pi * (z + 1)) = Complex.cos (2 * Real.pi * z) :=
    hcos.2.2.2.1
  refine ⟨R₁, 1, 48, hR₁0, by norm_num, by norm_num,
    fun z ↦ by dsimp only; rw [hper_cos z, hper z],
    hcos.2.2.2.2.1.add
      ((analyticOnNhd_const (𝕜 := ℂ)).mul (hanal.mono (complexStrip_mono hR₁_lt.le))),
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  set d₀ : ℂ := Complex.cos (2 * Real.pi * z₁) - Complex.cos (2 * Real.pi * z₂)
  have hpert : ‖ε * (f z₁ - f z₂)‖ ≤ (1 / 2) * ‖d₀‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hlip z₁ hz₁ z₂ hz₂) (norm_nonneg _)).trans <| by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hεC (norm_nonneg _)
  have hcb := hcos.2.2.2.2.2 z₁ hz₁ z₂ hz₂
  rw [show (Complex.cos (2 * Real.pi * z₁) + ε * f z₁) -
      (Complex.cos (2 * Real.pi * z₂) + ε * f z₂) = d₀ + ε * (f z₁ - f z₂) by ring]
  exact ⟨by have htri := norm_sub_norm_le d₀ (-(ε * (f z₁ - f z₂)))
            simp only [norm_neg, sub_neg_eq_add] at htri; linarith [hcb.1],
         by linarith [norm_add_le d₀ (ε * (f z₁ - f z₂)), hcb.2]⟩

/-! ### Diophantine condition `DC_{τ, γ}` and symmetry of resonant-set distances -/

/-- The integer-real inner product `n · ω = ∑ i, (n i : ℝ) * ω i`. -/
def dotOmega {d : ℕ} (n : Fin d → ℤ) (ω : Fin d → ℝ) : ℝ := ∑ i : Fin d, (n i : ℝ) * ω i
theorem dotOmega_def {d : ℕ} (n : Fin d → ℤ) (ω : Fin d → ℝ) :
    dotOmega n ω = ∑ i : Fin d, (n i : ℝ) * ω i := by rfl
@[simp, grind =] theorem dotOmega_zero {d : ℕ} (ω : Fin d → ℝ) : dotOmega 0 ω = 0 := by
  simp [dotOmega]
@[simp, grind =] theorem dotOmega_add {d : ℕ} (n m : Fin d → ℤ) (ω : Fin d → ℝ) :
    dotOmega (n + m) ω = dotOmega n ω + dotOmega m ω := by
  simp only [dotOmega, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
@[simp, grind =] theorem dotOmega_sub {d : ℕ} (n m : Fin d → ℤ) (ω : Fin d → ℝ) :
    dotOmega (n - m) ω = dotOmega n ω - dotOmega m ω := by
  simp only [dotOmega, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
@[simp, grind =] theorem dotOmega_neg {d : ℕ} (n : Fin d → ℤ) (ω : Fin d → ℝ) :
    dotOmega (-n) ω = -dotOmega n ω := by
  simp only [dotOmega, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]

/-- The real-real inner product `x · ω = ∑ i, x i * ω i`. -/
def realDotOmega {d : ℕ} (n ω : Fin d → ℝ) : ℝ := ∑ i : Fin d, n i * ω i
theorem realDotOmega_def {d : ℕ} (n ω : Fin d → ℝ) :
    realDotOmega n ω = ∑ i : Fin d, n i * ω i := by rfl
@[simp, grind =] theorem realDotOmega_zero {d : ℕ} (ω : Fin d → ℝ) : realDotOmega 0 ω = 0 := by
  simp [realDotOmega]
@[simp, grind =] theorem realDotOmega_add {d : ℕ} (x y ω : Fin d → ℝ) :
    realDotOmega (x + y) ω = realDotOmega x ω + realDotOmega y ω := by
  simp only [realDotOmega, Pi.add_apply, add_mul, Finset.sum_add_distrib]
@[simp, grind =] theorem realDotOmega_sub {d : ℕ} (x y ω : Fin d → ℝ) :
    realDotOmega (x - y) ω = realDotOmega x ω - realDotOmega y ω := by
  simp only [realDotOmega, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
@[simp, grind =] theorem realDotOmega_neg {d : ℕ} (x ω : Fin d → ℝ) :
    realDotOmega (-x) ω = -realDotOmega x ω := by
  simp only [realDotOmega, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
@[simp] theorem realDotOmega_intCast {d : ℕ} (n : Fin d → ℤ) (ω : Fin d → ℝ) :
    realDotOmega (fun i ↦ (n i : ℝ)) ω = dotOmega n ω := by rfl

/-- The Diophantine frequency condition `ω ∈ DC_{τ, γ}`: each coordinate `ω i ∈ [0, 1]` and
`γ / ‖n‖^τ ≤ ‖n · ω‖_𝕋` for all nonzero `n ∈ ℤ^d`. -/
def IsDiophantine {d : ℕ} (τ γ : ℝ) (ω : Fin d → ℝ) : Prop :=
  (∀ i, ω i ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ n : Fin d → ℤ, n ≠ 0 → γ / ‖n‖ ^ τ ≤ torusRealNorm (dotOmega n ω)
theorem isDiophantine_def {d : ℕ} (τ γ : ℝ) (ω : Fin d → ℝ) :
    IsDiophantine τ γ ω ↔
      (∀ i, ω i ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ n : Fin d → ℤ, n ≠ 0 → γ / ‖n‖ ^ τ ≤ torusRealNorm (dotOmega n ω) := by rfl

/-- For a Diophantine frequency vector `ω ∈ DC_{τ, γ}` with `d ≥ 1` and `γ > 0`, the set
`{k · ω mod 1 | k ∈ ℤ^d}` is dense in `ℝ / ℤ`. -/
theorem dense_dotOmega_of_isDiophantine {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : Fin d → ℤ, torusRealNorm (x + dotOmega k ω) < ε := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  have hirr : Irrational (ω i₀) := by
    rintro ⟨q, hq⟩
    let n : Fin d → ℤ := Pi.single i₀ (q.den : ℤ)
    have hn : n ≠ 0 := fun h0 ↦ q.den_nz <| by simpa [n] using congrFun h0 i₀
    have hdot : dotOmega n ω = (q.num : ℝ) := by
      rw [dotOmega_def, Finset.sum_eq_single i₀
        (fun j _ hji ↦ by simp [n, Pi.single_eq_of_ne hji])
        (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
      simp only [n, Pi.single_eq_same, Int.cast_natCast, ← hq, Rat.cast_def]
      field_simp [Nat.cast_ne_zero.mpr q.den_nz]
    have hdio := hω.2 n hn; rw [hdot, torusRealNorm_int] at hdio
    linarith [div_pos hγ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) τ)]
  have hdense : Dense (AddSubgroup.closure ({ω i₀, (1 : ℝ)} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hirr)
  obtain ⟨y, hy_ball, hy_mem⟩ := Metric.dense_iff.mp hdense (-x) ε hε
  rw [SetLike.mem_coe, Set.insert_eq, AddSubgroup.closure_union,
    ← AddSubgroup.zmultiples_eq_closure, ← AddSubgroup.zmultiples_eq_closure,
    AddSubgroup.mem_sup] at hy_mem
  rcases hy_mem with ⟨_, ⟨m, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
  refine ⟨Pi.single i₀ m, ?_⟩
  rw [show dotOmega (Pi.single i₀ m) ω = (m : ℝ) * ω i₀ by
    rw [dotOmega_def, Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]; simp]
  exact (torusRealNorm_le_abs_sub_int _ (-l)).trans_lt <| by
    have hlt := Metric.mem_ball.mp hy_ball; dsimp only at hlt
    rw [Real.dist_eq, zsmul_eq_mul, zsmul_eq_mul, mul_one, abs_sub_comm] at hlt
    convert hlt using 2; push_cast; ring

/-- The half-integer shifted lattice `P(L) = ℤ^d + L / 2 ⊂ ℝ^d` for `L : Fin d → ℤ`. -/
def shiftedLattice {d : ℕ} (L : Fin d → ℤ) : Set (Fin d → ℝ) :=
  {k | ∃ m : Fin d → ℤ, k = (fun i ↦ (m i : ℝ)) + (fun i ↦ (L i : ℝ) / 2)}
theorem shiftedLattice_def {d : ℕ} (L : Fin d → ℤ) : shiftedLattice L =
    {k | ∃ m : Fin d → ℤ, k = (fun i ↦ (m i : ℝ)) + (fun i ↦ (L i : ℝ) / 2)} := by rfl
@[simp, grind =] theorem mem_shiftedLattice {d : ℕ} {L : Fin d → ℤ} {k : Fin d → ℝ} :
    k ∈ shiftedLattice L ↔
      ∃ m : Fin d → ℤ, k = (fun i ↦ (m i : ℝ)) + (fun i ↦ (L i : ℝ) / 2) := by rfl

/-- Resonant set `{k ∈ ℤ^d + L / 2 | ‖θ + k · ω + θ₀‖_𝕋 < δ}` (`+θ₀` for `Q⁺`, `-θ₀` for `Q⁻`). -/
def resonantSet {d : ℕ} (L : Fin d → ℤ) (ω : Fin d → ℝ) (θ : ℝ) (θ₀ : ℂ) (δ : ℝ) :
    Set (Fin d → ℝ) :=
  {k ∈ shiftedLattice L | torusComplexNorm ((θ + realDotOmega k ω : ℝ) + θ₀) < δ}
theorem resonantSet_def {d : ℕ} (L : Fin d → ℤ) (ω : Fin d → ℝ) (θ : ℝ) (θ₀ : ℂ) (δ : ℝ) :
    resonantSet L ω θ θ₀ δ =
      {k ∈ shiftedLattice L | torusComplexNorm ((θ + realDotOmega k ω : ℝ) + θ₀) < δ} := by rfl
@[simp, grind =] theorem mem_resonantSet {d : ℕ} {L : Fin d → ℤ} {ω : Fin d → ℝ} {θ : ℝ} {θ₀ : ℂ}
    {δ : ℝ} {k : Fin d → ℝ} :
    k ∈ resonantSet L ω θ θ₀ δ ↔
      k ∈ shiftedLattice L ∧ torusComplexNorm ((θ + realDotOmega k ω : ℝ) + θ₀) < δ := by rfl

private lemma resonantSet_pair_transfer {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) (θ : ℝ) (θ₀ : ℂ) (δ δ' : ℝ) (L : Fin d → ℤ)
    {i j : Fin d → ℝ} (hi : i ∈ resonantSet L ω θ θ₀ δ) (hj : j ∈ resonantSet L ω θ (-θ₀) δ') :
    ∃ i' ∈ resonantSet L ω θ (-θ₀) δ, ∃ j' ∈ resonantSet L ω θ θ₀ δ', ‖i' - j'‖ = ‖i - j‖ := by
  obtain ⟨k, hk⟩ := dense_dotOmega_of_isDiophantine hd hγ hω (2 * θ)
    (lt_min (sub_pos.mpr hi.2) (sub_pos.mpr hj.2))
  have hshift : ∀ x ∈ shiftedLattice L, (fun a ↦ (k a : ℝ)) - x ∈ shiftedLattice L :=
    fun _ ⟨m, hm⟩ ↦ ⟨k - m - L, by
      rw [hm]; ext a; simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub]; ring⟩
  have hbound : ∀ (x : Fin d → ℝ) (z : ℂ) (t : ℝ),
      torusRealNorm (2 * θ + dotOmega k ω) <
        t - torusComplexNorm (((θ + realDotOmega x ω : ℝ) : ℂ) + z) →
      torusComplexNorm (((θ + realDotOmega ((fun a ↦ (k a : ℝ)) - x) ω : ℝ) : ℂ) + -z) < t := by
    intro x z t ht
    rw [show (((θ + realDotOmega ((fun a ↦ (k a : ℝ)) - x) ω : ℝ) : ℂ) + -z) =
        (((2 * θ + dotOmega k ω : ℝ) : ℂ)) - (((θ + realDotOmega x ω : ℝ) : ℂ) + z) by
      simp only [realDotOmega_sub, realDotOmega_intCast]; push_cast; ring]
    have htri := torusComplexNorm_sub_le ((2 * θ + dotOmega k ω : ℝ) : ℂ)
      (((θ + realDotOmega x ω : ℝ) : ℂ) + z)
    rw [torusComplexNorm_ofReal] at htri; linarith
  exact ⟨(fun a ↦ (k a : ℝ)) - i,
    ⟨hshift i hi.1, hbound i θ₀ δ (lt_of_lt_of_le hk (min_le_left _ _))⟩,
    (fun a ↦ (k a : ℝ)) - j,
    ⟨hshift j hj.1, by simpa using hbound j (-θ₀) δ' (lt_of_lt_of_le hk (min_le_right _ _))⟩,
    by rw [show ((fun a ↦ (k a : ℝ)) - i) - ((fun a ↦ (k a : ℝ)) - j) = -(i - j) by ext a; simp,
      norm_neg]⟩

/-- Exact distance-set symmetry between `(Q⁺, Q̃⁻)` and `(Q⁻, Q̃⁺)` on `shiftedLattice L`. -/
theorem exists_dist_eq_Qtilde_symm {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) (θ : ℝ) (θ₀ : ℂ) (δ δ' : ℝ) (L : Fin d → ℤ)
    (r : ℝ) :
    (∃ i ∈ resonantSet L ω θ θ₀ δ, ∃ j ∈ resonantSet L ω θ (-θ₀) δ', ‖i - j‖ = r) ↔
      (∃ i ∈ resonantSet L ω θ (-θ₀) δ, ∃ j ∈ resonantSet L ω θ θ₀ δ', ‖i - j‖ = r) := by
  refine ⟨fun ⟨i, hi, j, hj, h⟩ ↦ h ▸ resonantSet_pair_transfer hd hγ hω θ θ₀ δ δ' L hi hj,
    fun ⟨i, hi, j, hj, h⟩ ↦ ?_⟩
  subst h
  obtain ⟨i', hi', j', hj', hnorm⟩ := resonantSet_pair_transfer hd hγ hω θ (-θ₀) δ δ' L hi
    (by simpa using hj)
  exact ⟨i', by simpa using hi', j', hj', hnorm⟩

/-- **Remark `dsq1`**: Distance-bound symmetry between `(Q⁺, Q̃⁻)` and `(Q⁻, Q̃⁺)`. -/
theorem exists_dist_le_Qtilde_symm {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) (θ : ℝ) (θ₀ : ℂ) (δ δ' : ℝ) (L : Fin d → ℤ)
    (r : ℝ) :
    (∃ i ∈ resonantSet L ω θ θ₀ δ, ∃ j ∈ resonantSet L ω θ (-θ₀) δ', ‖i - j‖ ≤ r) ↔
      (∃ i ∈ resonantSet L ω θ (-θ₀) δ, ∃ j ∈ resonantSet L ω θ θ₀ δ', ‖i - j‖ ≤ r) := by
  refine ⟨fun ⟨i, hi, j, hj, hle⟩ ↦ ?_, fun ⟨i, hi, j, hj, hle⟩ ↦ ?_⟩
  · obtain ⟨i', hi', j', hj', heq⟩ := resonantSet_pair_transfer hd hγ hω θ θ₀ δ δ' L hi hj
    exact ⟨i', hi', j', hj', heq.le.trans hle⟩
  · obtain ⟨i', hi', j', hj', heq⟩ := resonantSet_pair_transfer hd hγ hω θ (-θ₀) δ δ' L hi
      (by simpa using hj)
    exact ⟨i', by simpa using hi', j', hj', heq.le.trans hle⟩

/-- **Remark `dsq1` (`sInf` form)**: `dist(Q⁺, Q̃⁻) = dist(Q⁻, Q̃⁺)` on `ℤ^d + L / 2`. -/
theorem sInf_dist_Qtilde_symm {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) (θ : ℝ) (θ₀ : ℂ) (δ δ' : ℝ) (L : Fin d → ℤ) :
    sInf {r : ℝ | ∃ i ∈ resonantSet L ω θ θ₀ δ, ∃ j ∈ resonantSet L ω θ (-θ₀) δ', ‖i - j‖ = r} =
      sInf {r : ℝ | ∃ i ∈ resonantSet L ω θ (-θ₀) δ, ∃ j ∈ resonantSet L ω θ θ₀ δ',
        ‖i - j‖ = r} := by
  congr 1; ext r; exact exists_dist_eq_Qtilde_symm hd hγ hω θ θ₀ δ δ' L r

/-- **Remark `dsq1` (`Metric.infEDist` form)**: extended infimum distance symmetry. -/
theorem iInf_infEDist_Qtilde_symm {d : ℕ} (hd : 1 ≤ d) {τ γ : ℝ} (hγ : 0 < γ)
    {ω : Fin d → ℝ} (hω : IsDiophantine τ γ ω) (θ : ℝ) (θ₀ : ℂ) (δ δ' : ℝ) (L : Fin d → ℤ) :
    (⨅ i ∈ resonantSet L ω θ θ₀ δ, Metric.infEDist i (resonantSet L ω θ (-θ₀) δ')) =
      ⨅ i ∈ resonantSet L ω θ (-θ₀) δ, Metric.infEDist i (resonantSet L ω θ θ₀ δ') := by
  have hle : ∀ z : ℂ,
      (⨅ i ∈ resonantSet L ω θ (-z) δ, Metric.infEDist i (resonantSet L ω θ z δ')) ≤
        ⨅ i ∈ resonantSet L ω θ z δ, Metric.infEDist i (resonantSet L ω θ (-z) δ') := fun z ↦
    le_iInf₂ fun i hi ↦ by
      rw [Metric.infEDist]; refine le_iInf₂ fun j hj ↦ ?_
      obtain ⟨i', hi', j', hj', hnorm⟩ := resonantSet_pair_transfer hd hγ hω θ z δ δ' L hi hj
      exact (biInf_le _ hi').trans <| (Metric.infEDist_le_edist_of_mem hj').trans_eq <| by
        rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, hnorm]
  exact le_antisymm (by simpa using hle (-θ₀)) (hle θ₀)

end Papers.arxiv_2408_01913

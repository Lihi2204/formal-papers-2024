module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20349.ComparisonTypeAPoly

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Comparing Type $A_n$ Rational and Trigonometric WDVV Solutions

Formalization of the type $A_n$ comparison theorem (Theorem 5.1) and its WDVV corollaries in
Section 5.1 of Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`), building on
`ComparisonTypeAPoly`:
* common open regular domain `anRat2TrigDomain` and open strip `anRat2TrigStrip` (witnessed
  nonempty by `anRat2TrigWitness`);
* comparison theorems `anRat_to_anTrig_eq_mod_quadPoly` (`\eqref{eqn.Anrat2trig.F2Frel}`) and
  `anRat_to_anTrig_eq_mod_quadPoly_of_strip`;
* third-derivative equality `thirdDerivMatrix_anRatLegendrePotential_eq`, parameter relations
  (`anRat2Trig_paramSum`, `anRat2Trig_cond1`, `anRat2Trig_cond2`, `anRat2Trig_wdvvPoly_eq_zero`),
  metric pullback `anRat2Trig_metric_pullback`, and unconditional WDVV satisfaction for
  `anRatLegendrePotential` (`satisfiesWDVVOn_anRatLegendrePotential`) and `anRatPotential`
  (`satisfiesWDVVOn_anRatPotential`).

## Main declarations

* `Papers.arxiv_2407_20349.anRat2TrigDomain`, `Papers.arxiv_2407_20349.isOpen_anRat2TrigDomain`,
  `Papers.arxiv_2407_20349.anRat2TrigStrip`, `Papers.arxiv_2407_20349.anRat2TrigWitness`,
  `Papers.arxiv_2407_20349.anRat2TrigDomain_nonempty`
* `Papers.arxiv_2407_20349.anRat_to_anTrig_eq_mod_quadPoly`,
  `Papers.arxiv_2407_20349.anRat_to_anTrig_eq_mod_quadPoly_of_strip`,
  `Papers.arxiv_2407_20349.thirdDerivMatrix_anRatLegendrePotential_eq`
* `Papers.arxiv_2407_20349.anRat2Trig_paramSum`, `Papers.arxiv_2407_20349.anRat2Trig_cond1`,
  `Papers.arxiv_2407_20349.anRat2Trig_cond2`,
  `Papers.arxiv_2407_20349.anRat2Trig_wdvvPoly_eq_zero`,
  `Papers.arxiv_2407_20349.anRat2Trig_metric_pullback`
* `Papers.arxiv_2407_20349.satisfiesWDVVOn_anRatLegendrePotential`,
  `Papers.arxiv_2407_20349.satisfiesWDVVOn_anRatPotential`

## Source correspondence

Corresponds to `main.tex` Section 5.1 (`\label{sn.Anr2t}`,
lines 982--1088): Theorem 5.1 (`\eqref{eqn.Anrat2trig.F2Frel}`) and parameter checks lines
1077--1086.

## Formalization notes

In `main.tex` line 1079, $b M + c$ prints $k_\gamma$ instead of
$-2 k_\gamma$; both are nonzero whenever $k_\gamma \neq 0$, and `anRat2Trig_cond1` records
$-2 k_\gamma$. See `SourceCounterexamples.lean` and `Papers/arxiv_2407_20349/README.md`
(`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2407_20349

open Filter Matrix Set
open scoped ContDiff Topology

/-! ### Common Regular Domain, Witnesses, and Comparison Theorem -/

section AnRat2TrigComparison

variable {n : ℕ}

/-- Common open regular domain where both `anRatLegendrePotential k γ` and
`anTrigPotential ... ∘ anRat2TrigCoord k γ` are analytic. -/
def anRat2TrigDomain (k : Fin n → ℂ) (γ : Fin n) : Set (Fin n → ℂ) :=
  anRatTargetDomain k γ ∩ {hx | anRat2TrigCoord k γ hx ∈ anTrigDomain n}

/-- Membership characterization of `anRat2TrigDomain`. -/
theorem anRat2TrigDomain_def (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) :
    hx ∈ anRat2TrigDomain k γ ↔
      hx ∈ anRatTargetDomain k γ ∧ anRat2TrigCoord k γ hx ∈ anTrigDomain n := by
  rfl

/-- `anRat2TrigDomain k γ` is open in `Fin n → ℂ`. -/
theorem isOpen_anRat2TrigDomain (k : Fin n → ℂ) (γ : Fin n) :
    IsOpen (anRat2TrigDomain k γ) := by
  have hcont : Continuous (anRat2TrigCoord k γ) := by
    refine continuous_pi fun α ↦ ?_
    by_cases hα : α = γ
    · simp only [anRat2TrigCoord_apply, hα, ↓reduceIte]
      exact continuous_const.mul (continuous_apply γ)
    · simp only [anRat2TrigCoord_apply, hα, ↓reduceIte]
      exact continuous_const.mul ((continuous_apply α).sub (continuous_apply γ))
  exact (isOpen_anRatTargetDomain k γ).inter ((isOpen_anTrigDomain n).preimage hcont)

/-- Open strip inside `anRat2TrigDomain k γ` where $0 < \mathrm{Im}(\frac{K+1}{2 k_\gamma}
\hat{x}^i) < \pi / 2$ for every $\gamma < i$. -/
def anRat2TrigStrip (k : Fin n → ℂ) (γ : Fin n) : Set (Fin n → ℂ) :=
  anRat2TrigDomain k γ ∩
    {hx | ∀ i : Fin n, γ < i →
      0 < (((anRatParamSum k + 1) / (2 * k γ)) * hx i).im ∧
        (((anRatParamSum k + 1) / (2 * k γ)) * hx i).im < Real.pi / 2}

/-- Membership characterization of `anRat2TrigStrip`. -/
theorem anRat2TrigStrip_def (k : Fin n → ℂ) (γ : Fin n) (hx : Fin n → ℂ) :
    hx ∈ anRat2TrigStrip k γ ↔
      hx ∈ anRat2TrigDomain k γ ∧
        ∀ i : Fin n, γ < i →
          0 < (((anRatParamSum k + 1) / (2 * k γ)) * hx i).im ∧
            (((anRatParamSum k + 1) / (2 * k γ)) * hx i).im < Real.pi / 2 := by
  rfl

/-- `anRat2TrigStrip k γ` is open in `Fin n → ℂ`. -/
theorem isOpen_anRat2TrigStrip (k : Fin n → ℂ) (γ : Fin n) :
    IsOpen (anRat2TrigStrip k γ) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ γ < i)
  have heq : {hx : Fin n → ℂ | ∀ i : Fin n, γ < i →
      0 < (((anRatParamSum k + 1) / (2 * k γ)) * hx i).im ∧
        (((anRatParamSum k + 1) / (2 * k γ)) * hx i).im < Real.pi / 2} =
      ⋂ i ∈ (S : Set (Fin n)),
        {hx : Fin n → ℂ | 0 < (((anRatParamSum k + 1) / (2 * k γ)) * hx i).im ∧
          (((anRatParamSum k + 1) / (2 * k γ)) * hx i).im < Real.pi / 2} := by
    ext hx; simp [S]
  rw [anRat2TrigStrip, heq]
  refine (isOpen_anRat2TrigDomain k γ).inter (S.finite_toSet.isOpen_biInter fun i _ ↦ ?_)
  have him : Continuous fun hx : Fin n → ℂ ↦
      (((anRatParamSum k + 1) / (2 * k γ)) * hx i).im :=
    Complex.continuous_im.comp (continuous_const.mul (continuous_apply i))
  exact (isOpen_lt continuous_const him).inter (isOpen_lt him continuous_const)

/-- Explicit witness point inside `anRat2TrigStrip k γ` (and hence `anRat2TrigDomain k γ`),
defined by $y_i = \frac{i \pi}{4(n+1)} \sqrt{-1}$ in trigonometric coordinates. -/
noncomputable def anRat2TrigWitness (k : Fin n → ℂ) (γ : Fin n) : Fin n → ℂ :=
  anRat2TrigCoordInv k γ
    (fun i : Fin n ↦ ((((i : ℕ) : ℝ) * (Real.pi / (4 * ((n : ℝ) + 1))) : ℝ) : ℂ) * Complex.I)

/-- Definitional unfolding of `anRat2TrigWitness`. -/
theorem anRat2TrigWitness_def (k : Fin n → ℂ) (γ : Fin n) :
    anRat2TrigWitness k γ = anRat2TrigCoordInv k γ
      (fun i : Fin n ↦
        ((((i : ℕ) : ℝ) * (Real.pi / (4 * ((n : ℝ) + 1))) : ℝ) : ℂ) * Complex.I) := by
  rfl

private lemma one_sub_exp_imag_slitPlane {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / 2) :
    1 - Complex.exp (2 * ((θ : ℂ) * Complex.I)) ∈ Complex.slitPlane ∧
      1 - Complex.exp (-2 * ((θ : ℂ) * Complex.I)) ∈ Complex.slitPlane := by
  have hsin : 0 < Real.sin (2 * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpyth := Real.sin_sq_add_cos_sq (2 * θ)
  have hcos : Real.cos (2 * θ) < 1 := by nlinarith
  refine ⟨Or.inl ?_, Or.inl ?_⟩
  · have he : 2 * ((θ : ℂ) * Complex.I) = (((2 * θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [he, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]; linarith
  · have he : -2 * ((θ : ℂ) * Complex.I) = (((-(2 * θ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [he, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; linarith

private lemma witness_angle_bounds {l m : Fin n} (hlm : l < m) :
    0 < (((m : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / (4 * ((n : ℝ) + 1))) ∧
      (((m : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / (4 * ((n : ℝ) + 1))) < Real.pi / 2 := by
  have hlt : ((l : ℕ) : ℝ) < ((m : ℕ) : ℝ) := Nat.cast_lt.mpr hlm
  have hm : ((m : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr m.isLt
  refine ⟨mul_pos (by linarith) (div_pos Real.pi_pos (by linarith)), ?_⟩
  have h1 : (((m : ℕ) : ℝ) - ((l : ℕ) : ℝ)) ≤ (n : ℝ) + 1 := by linarith
  calc (((m : ℕ) : ℝ) - ((l : ℕ) : ℝ)) * (Real.pi / (4 * ((n : ℝ) + 1)))
      ≤ ((n : ℝ) + 1) * (Real.pi / (4 * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg Real.pi_pos.le (by linarith))
    _ = Real.pi / 4 := by field_simp [show (n : ℝ) + 1 ≠ 0 by linarith]
    _ < Real.pi / 2 := by linarith [Real.pi_pos]

/-- `anRat2TrigWitness k γ` belongs to `anRat2TrigStrip k γ`. -/
theorem anRat2TrigWitness_mem_anRat2TrigStrip {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) :
    anRat2TrigWitness k γ ∈ anRat2TrigStrip k γ := by
  let y₀ : Fin n → ℂ :=
    fun i ↦ ((((i : ℕ) : ℝ) * (Real.pi / (4 * ((n : ℝ) + 1))) : ℝ) : ℂ) * Complex.I
  have hy_coord : anRat2TrigCoord k γ (anRat2TrigWitness k γ) = y₀ :=
    anRat2TrigCoord_anRat2TrigCoordInv hk hK y₀
  have hdiff_slit : ∀ i j : Fin n, i < j →
      1 - Complex.exp (-2 * (y₀ i - y₀ j)) ∈ Complex.slitPlane ∧
        1 - Complex.exp (2 * (y₀ i - y₀ j)) ∈ Complex.slitPlane := by
    intro i j hij
    obtain ⟨hθ0, hθ1⟩ := witness_angle_bounds hij
    let θ : ℝ := (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) * (Real.pi / (4 * ((n : ℝ) + 1)))
    have hdiff : y₀ i - y₀ j = -((θ : ℂ) * Complex.I) := by
      dsimp only [y₀, θ]; push_cast; ring
    have hsl := one_sub_exp_imag_slitPlane hθ0 hθ1
    rw [hdiff, show -2 * -((θ : ℂ) * Complex.I) = 2 * ((θ : ℂ) * Complex.I) by ring,
      show 2 * -((θ : ℂ) * Complex.I) = -2 * ((θ : ℂ) * Complex.I) by ring]
    exact hsl
  refine (anRat2TrigStrip_def k γ _).mpr ⟨(anRat2TrigDomain_def k γ _).mpr ⟨?_, ?_⟩, ?_⟩
  · refine (anRatTargetDomain_def k γ _).mpr ⟨fun i hi ↦ ?_, fun i j hij hi hj ↦ ?_⟩
    · have hc : -((anRatParamSum k + 1) / k γ) * anRat2TrigWitness k γ i =
          -2 * (anRat2TrigCoord k γ (anRat2TrigWitness k γ) i -
            anRat2TrigCoord k γ (anRat2TrigWitness k γ) γ) := by
        rw [anRat2TrigCoord_sub_gamma k hi]; ring
      rw [hc, hy_coord]
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · exact (hdiff_slit i γ hlt).1
      · rw [show -2 * (y₀ i - y₀ γ) = 2 * (y₀ γ - y₀ i) by ring]
        exact (hdiff_slit γ i hgt).2
    · have hc : -((anRatParamSum k + 1) / k γ) *
          (anRat2TrigWitness k γ i - anRat2TrigWitness k γ j) =
          -2 * (anRat2TrigCoord k γ (anRat2TrigWitness k γ) i -
            anRat2TrigCoord k γ (anRat2TrigWitness k γ) j) := by
        rw [anRat2TrigCoord_sub k hi hj]; ring
      rw [hc, hy_coord]; exact (hdiff_slit i j hij).1
  · rw [hy_coord, anTrigDomain_def]; exact fun i j hij ↦ (hdiff_slit i j hij).1
  · intro i hi
    have hc : ((anRatParamSum k + 1) / (2 * k γ)) * anRat2TrigWitness k γ i =
        anRat2TrigCoord k γ (anRat2TrigWitness k γ) i -
          anRat2TrigCoord k γ (anRat2TrigWitness k γ) γ :=
      (anRat2TrigCoord_sub_gamma k hi.ne' _).symm
    rw [hc, hy_coord]
    have him_eq : (y₀ i - y₀ γ).im =
        (((i : ℕ) : ℝ) - ((γ : ℕ) : ℝ)) * (Real.pi / (4 * ((n : ℝ) + 1))) := by
      dsimp only [y₀]; simp only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re, sub_mul]
    rw [him_eq]; exact witness_angle_bounds hi

/-- `anRat2TrigWitness k γ` belongs to `anRat2TrigDomain k γ`. -/
theorem anRat2TrigWitness_mem_anRat2TrigDomain {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) :
    anRat2TrigWitness k γ ∈ anRat2TrigDomain k γ :=
  (anRat2TrigWitness_mem_anRat2TrigStrip hk hK).1

/-- `anRat2TrigDomain k γ` is nonempty whenever `k γ ≠ 0` and `anRatParamSum k + 1 ≠ 0`. -/
theorem anRat2TrigDomain_nonempty {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) :
    (anRat2TrigDomain k γ).Nonempty :=
  ⟨anRat2TrigWitness k γ, anRat2TrigWitness_mem_anRat2TrigDomain hk hK⟩

private lemma isOpen_image_mul_proj {lam : ℂ} (hlam : lam ≠ 0) (i : Fin n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) :
    IsOpen ((fun hx : Fin n → ℂ ↦ lam * hx i) '' U) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨hx₀, hx₀U, rfl⟩
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hU hx₀ hx₀U
  refine ⟨‖lam‖ * ε, mul_pos (norm_pos_iff.mpr hlam) hε0, fun z hz ↦ ?_⟩
  refine ⟨Function.update hx₀ i (hx₀ i + lam⁻¹ * (z - lam * hx₀ i)), hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε0]
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_inv]
      rw [Metric.mem_ball, dist_eq_norm] at hz
      calc ‖lam‖⁻¹ * ‖z - lam * hx₀ j‖ < ‖lam‖⁻¹ * (‖lam‖ * ε) :=
            mul_lt_mul_of_pos_left hz (inv_pos.mpr (norm_pos_iff.mpr hlam))
        _ = ε := inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hlam) ε
    · simp [hj, hε0]
  · simp [mul_add, mul_inv_cancel_left₀ hlam]

private lemma quadPoly_diagonal (c0 : ℂ) (c1 a : Fin n → ℂ) (hx : Fin n → ℂ) :
    quadPoly c0 c1 (Matrix.diagonal a) hx =
      c0 + (∑ i : Fin n, c1 i * hx i) + ∑ i : Fin n, a i * hx i ^ 2 := by
  rw [quadPoly_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp only [Matrix.diagonal_apply, ↓reduceIte]; ring

/-- Comparison theorem on any open preconnected subset
$U \subseteq \mathrm{anRat2TrigDomain}(k, \gamma)$ (`\eqref{eqn.Anrat2trig.F2Frel}`):
$\frac{(K+1)^2}{8 k_\gamma^2}\widehat{F}(\hat{x})$ agrees with $\widetilde{F}(y)$ up to a
complex quadratic polynomial `quadPoly c0 c1 q2 hx`. -/
theorem anRat_to_anTrig_eq_mod_quadPoly {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) {U : Set (Fin n → ℂ)} (hU_open : IsOpen U)
    (hU_conn : IsPreconnected U) (hU_sub : U ⊆ anRat2TrigDomain k γ) :
    ∃ (c0 : ℂ) (c1 : Fin n → ℂ) (q2 : Matrix (Fin n) (Fin n) ℂ),
      ∀ hx ∈ U,
        ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) * anRatLegendrePotential k γ hx =
          anTrigPotential (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ)
            (anRat2TrigCoord k γ hx) + quadPoly c0 c1 q2 hx := by
  let lam : ℂ := (anRatParamSum k + 1) / (2 * k γ)
  have hlam : lam ≠ 0 := div_ne_zero hK (mul_ne_zero two_ne_zero (hk γ))
  have hquad_i : ∀ i : Fin n, γ < i → ∃ a b c : ℂ, ∀ hx ∈ U,
      Complex.cothPotential (lam * hx i) - Complex.cothPotential (-(lam * hx i)) =
        a * (lam * hx i) ^ 2 + b * (lam * hx i) + c := by
    intro i hi
    let L : (Fin n → ℂ) → ℂ := fun hx ↦ lam * hx i
    obtain ⟨a, b, c, habc⟩ := Complex.cothPotential_sub_cothPotential_neg_of_slit
      (isOpen_image_mul_proj hlam i hU_open)
      (hU_conn.image L (continuous_const.mul (continuous_apply i)).continuousOn)
      (by rintro _ ⟨hx, hxU, rfl⟩
          have h1 := ((anRatTargetDomain_def k γ hx).mp (hU_sub hxU).1).1 i hi.ne'
          have heq : -2 * L hx = -((anRatParamSum k + 1) / k γ) * hx i := by
            dsimp only [L, lam]; field_simp [hk γ]
          rwa [heq])
      (by rintro _ ⟨hx, hxU, rfl⟩
          have h1 := (anTrigDomain_def n _).mp (hU_sub hxU).2 γ i hi
          have heq : 2 * L hx = -2 * (anRat2TrigCoord k γ hx γ - anRat2TrigCoord k γ hx i) := by
            rw [anRat2TrigCoord_gamma_sub k hi.ne' hx]; dsimp only [L, lam]; ring
          rwa [heq])
    exact ⟨a, b, c, fun hx hxU ↦ habc (L hx) ⟨hx, hxU, rfl⟩⟩
  choose a b c habc using hquad_i
  let a' : Fin n → ℂ := fun i ↦ if hi : γ < i then k i * a i hi * lam ^ 2 else 0
  let b' : Fin n → ℂ := fun i ↦ if hi : γ < i then k i * b i hi * lam else 0
  let c' : Fin n → ℂ := fun i ↦ if hi : γ < i then k i * c i hi else 0
  refine ⟨∑ i : Fin n, c' i, b', Matrix.diagonal a', fun hx hxU ↦ ?_⟩
  have hdiff := anRat2Trig_diff_eq_sum_cothPotential_sub hk hK γ hx
  have hsum : (∑ i : Fin n, if γ < i then k i *
      (Complex.cothPotential (lam * hx i) - Complex.cothPotential (-(lam * hx i))) else 0) =
      quadPoly (∑ i : Fin n, c' i) b' (Matrix.diagonal a') hx := by
    rw [quadPoly_diagonal, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : γ < i
    · simp only [hi, ↓reduceDIte, ↓reduceIte, a', b', c']; rw [habc i hi hx hxU]; ring
    · simp [hi, a', b', c']
  dsimp only [lam] at hsum; linear_combination hdiff + hsum

/-- Explicit quadratic correction on the open strip `anRat2TrigStrip k γ`:
$\frac{(K+1)^2}{8 k_\gamma^2}\widehat{F}(\hat{x}) - \widetilde{F}(y) =
\sum_{\gamma < i} k_i \bigl(\frac{i\pi}{2} (\lambda\hat{x}^i)^2 +
\frac{\pi^2}{6}(\lambda\hat{x}^i)\bigr)$ with $\lambda = \frac{K+1}{2 k_\gamma}$. -/
theorem anRat_to_anTrig_eq_mod_quadPoly_of_strip {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {hx : Fin n → ℂ}
    (hx_strip : hx ∈ anRat2TrigStrip k γ) :
    let lam := (anRatParamSum k + 1) / (2 * k γ)
    let c1 : Fin n → ℂ := fun i ↦ if γ < i then k i * (Real.pi ^ 2 / 6 : ℂ) * lam else 0
    let q2 : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.diagonal fun i ↦ if γ < i then k i * (Real.pi * Complex.I / 2 : ℂ) * lam ^ 2 else 0
    ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) * anRatLegendrePotential k γ hx =
      anTrigPotential (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ)
        (anRat2TrigCoord k γ hx) + quadPoly 0 c1 q2 hx := by
  intro lam c1 q2
  have hdiff := anRat2Trig_diff_eq_sum_cothPotential_sub hk hK γ hx
  have hsum : (∑ i : Fin n, if γ < i then k i *
      (Complex.cothPotential (lam * hx i) - Complex.cothPotential (-(lam * hx i))) else 0) =
      quadPoly 0 c1 q2 hx := by
    rw [quadPoly_diagonal, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : γ < i
    · have him := ((anRat2TrigStrip_def k γ hx).mp hx_strip).2 i hi
      simp only [hi, ↓reduceIte, c1]
      rw [Complex.cothPotential_sub_cothPotential_neg_of_im_pos him.1 him.2]; ring
    · simp [hi, c1]
  dsimp only [lam] at hsum; linear_combination hdiff + hsum

/-- Third-order derivative matrix equality across all of `anRat2TrigDomain k γ`:
for every $r \in \mathrm{Fin}\,n$, the third partial derivative matrix of
$\frac{(K+1)^2}{8 k_\gamma^2}\widehat{F}$ at $\hat{x}$ agrees with that of
$z \mapsto \widetilde{F}(\mathrm{anRat2TrigCoord}(k, \gamma, z))$. -/
theorem thirdDerivMatrix_anRatLegendrePotential_eq {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) {γ : Fin n} {hx : Fin n → ℂ}
    (hhx : hx ∈ anRat2TrigDomain k γ) (r : Fin n) :
    thirdDerivMatrix
        (fun z ↦ ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) *
          anRatLegendrePotential k γ z) r hx =
      thirdDerivMatrix
        (fun z ↦ anTrigPotential (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ)
          (anRat2TrigM k γ) (anRat2TrigCoord k γ z)) r hx := by
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp (isOpen_anRat2TrigDomain k γ) hx hhx
  obtain ⟨c0, c1, q2, hquad⟩ := anRat_to_anTrig_eq_mod_quadPoly hk hK γ
    Metric.isOpen_ball (convex_ball hx ε).isPreconnected hball
  have hev : (fun z ↦ ((anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)) *
      anRatLegendrePotential k γ z) =ᶠ[𝓝 hx]
      fun z ↦ anTrigPotential (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ)
        (anRat2TrigCoord k γ z) + quadPoly c0 c1 q2 z :=
    Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε0)) hquad
  have htrig_cd : ContDiffAt ℂ 3
      (fun z ↦ anTrigPotential (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ)
        (anRat2TrigCoord k γ z)) hx := by
    have hlin : ContDiffAt ℂ 3 (anRat2TrigCoord k γ) hx := by
      have hc : ContDiffAt ℂ 3
          (fun z ↦ (anRat2TrigLinearEquiv (hk γ) hK).toContinuousLinearMap z) hx :=
        (anRat2TrigLinearEquiv (hk γ) hK).toContinuousLinearMap.contDiff.contDiffAt
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun z ↦
        (anRat2TrigLinearEquiv_apply (hk γ) hK z).symm)
    exact (contDiffAt_anTrigPotential ((anRat2TrigDomain_def k γ hx).mp hhx).2).comp hx hlin
  rw [eventuallyEq_thirdDerivMatrix_eq hev r, thirdDerivMatrix_add_quadPoly htrig_cd c0 c1 q2 r]

end AnRat2TrigComparison

/-! ### Parameter Compatibility, Metric Pullback, and Unconditional WDVV -/

section AnRat2TrigWDVV

variable {n : ℕ}

/-- Parameter sum $M = \sum_{\alpha=1}^n m_\alpha = K - k_\gamma + 1$. -/
theorem anRat2Trig_paramSum (k : Fin n → ℂ) (γ : Fin n) :
    anTrigParamSum (anRat2TrigM k γ) = anRatParamSum k - k γ + 1 := by
  rw [anTrigParamSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ γ),
    anRat2TrigM_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have h1 : (∑ i ∈ Finset.univ.erase γ, anRat2TrigM k γ i) = ∑ i ∈ Finset.univ.erase γ, k i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [anRat2TrigM_apply, (Finset.mem_erase.mp hi).1]
  have h2 : (∑ i ∈ Finset.univ.erase γ, k i) = anRatParamSum k - k γ := by
    rw [eq_sub_iff_add_eq, add_comm,
      Finset.add_sum_erase Finset.univ k (Finset.mem_univ γ), ← anRatParamSum_def]
  rw [h1, h2]; ring

/-- First non-degeneracy parameter relation $b M + c = -2 k_\gamma$
(`\eqref{eqn.Anrat2trig.params}`). -/
theorem anRat2Trig_cond1 (k : Fin n → ℂ) (γ : Fin n) :
    anRat2TrigB * anTrigParamSum (anRat2TrigM k γ) + anRat2TrigC k γ = -2 * k γ := by
  rw [anRat2TrigB_def, anRat2TrigC_def, anRat2Trig_paramSum]; ring

/-- Second non-degeneracy parameter relation $a M^2 + 3 b M + c = -\frac{2 k_\gamma^2}{K + 1}$
(`\eqref{eqn.Anrat2trig.params}`). -/
theorem anRat2Trig_cond2 {k : Fin n → ℂ} (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) :
    anRat2TrigA k * anTrigParamSum (anRat2TrigM k γ) ^ 2 +
      3 * anRat2TrigB * anTrigParamSum (anRat2TrigM k γ) + anRat2TrigC k γ =
      -2 * k γ ^ 2 / (anRatParamSum k + 1) := by
  rw [anRat2TrigA_def, anRat2TrigB_def, anRat2TrigC_def, anRat2Trig_paramSum]
  field_simp [hK]; ring

/-- Vanishing of the trigonometric WDVV compatibility polynomial `anTrigWdvvPoly` under the
parameter substitution `\eqref{eqn.Anrat2trig.params}`. -/
theorem anRat2Trig_wdvvPoly_eq_zero {k : Fin n → ℂ} (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) :
    anTrigWdvvPoly (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ)
      (anTrigParamSum (anRat2TrigM k γ)) = 0 := by
  rw [anTrigWdvvPoly_def, anRat2TrigA_def, anRat2TrigB_def, anRat2TrigC_def, anRat2Trig_paramSum]
  field_simp [hK]; ring

/-- Metric pullback identity: under the linear coordinate change `M := anRat2TrigLinearEquiv`,
$M^{\mathsf{T}} \eta_{\mathrm{trig}} M = -\frac{K + 1}{4 k_\gamma} \eta_{\mathrm{rat}}$. -/
theorem anRat2Trig_metric_pullback {k : Fin n → ℂ} {γ : Fin n} (hk : k γ ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) :
    let M : Matrix (Fin n) (Fin n) ℂ :=
      LinearMap.toMatrix' (anRat2TrigLinearEquiv hk hK : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
    Mᵀ * anTrigEta (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ) * M =
      -((anRatParamSum k + 1) / (4 * k γ)) • anRatMetric k := by
  intro M
  let K := anRatParamSum k
  let lam := (K + 1) / (2 * k γ)
  have hcol : ∀ (α : Fin n) (g : Fin n → ℂ),
      (∑ p : Fin n, M p α * g p) =
        if α = γ then -lam * ∑ p : Fin n, g p else lam * g α := fun α g ↦ by
    simpa [M, LinearMap.toMatrix'_apply, lam] using sum_anRat2TrigBasis hk hK α g
  have heta : ∀ p q : Fin n,
      anTrigEta (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ) p q =
        (1 / lam) * (if p = γ then 1 else k p) * (if q = γ then 1 else k q) +
          if p = q then -2 * k γ * (if p = γ then 1 else k p) else 0 := fun p q ↦ by
    rw [anTrigEta_apply, anRat2TrigA_def, anRat2TrigB_def, anRat2TrigC_def, anRat2Trig_paramSum,
      anRat2TrigM_apply, anRat2TrigM_apply]
    have h1 : -2 / (K + 1) * (K - k γ + 1) + 2 * 1 = 1 / lam := by
      dsimp only [K, lam]; field_simp [hk, hK]; ring
    have h2 : 1 * (K - k γ + 1) + -(K + k γ + 1) = -2 * k γ := by ring
    rw [h1, h2]
  have hs_sum : (∑ p : Fin n, if p = γ then (1 : ℂ) else k p) = K - k γ + 1 := by
    simpa [anTrigParamSum_def, anRat2TrigM_apply] using anRat2Trig_paramSum k γ
  have hcol_eta : ∀ (α q : Fin n),
      (∑ p : Fin n, M p α *
        anTrigEta (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ) p q) =
      if α = γ then
        -lam * ((K - k γ + 1) / lam - 2 * k γ) * (if q = γ then 1 else k q)
      else
        k α * (if q = γ then 1 else k q) + if α = q then -2 * k γ * lam * k α else 0 := by
    intro α q; rw [hcol]; simp_rw [heta]
    by_cases hα : α = γ
    · subst hα
      simp only [↓reduceIte, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_ite_eq', Finset.mem_univ, hs_sum]
      by_cases hq : q = α <;> simp only [hq, ↓reduceIte] <;> dsimp only [K, lam] <;>
        field_simp [hk, hK] <;> ring
    · simp only [hα, ↓reduceIte]
      by_cases hαq : α = q <;> by_cases hq : q = γ <;>
        simp only [hα, hαq, hq, ↓reduceIte] <;>
        dsimp only [K, lam] <;> field_simp [hk, hK] <;> ring
  ext α β
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    anRatMetric_apply]
  have hreord : (∑ q : Fin n, (∑ p : Fin n, M p α *
      anTrigEta (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ) p q) * M q β) =
      ∑ q : Fin n, M q β * ∑ p : Fin n, M p α *
        anTrigEta (anRat2TrigA k) anRat2TrigB (anRat2TrigC k γ) (anRat2TrigM k γ) p q :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hreord]; simp_rw [hcol_eta]; rw [hcol]
  by_cases hα : α = γ <;> by_cases hβ : β = γ
  · subst hα; subst hβ; simp only [↓reduceIte, ← Finset.mul_sum, hs_sum]
    dsimp only [K, lam]; field_simp [hk, hK]; ring
  · subst hα; simp only [hβ, Ne.symm hβ, ↓reduceIte]; dsimp only [K, lam]; field_simp [hk, hK]; ring
  · subst hβ; simp only [hα, ↓reduceIte, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, hs_sum]; dsimp only [K, lam]; field_simp [hk, hK]; ring
  · simp only [hα, hβ, ↓reduceIte]; by_cases hαβ : α = β <;> simp only [hαβ, ↓reduceIte] <;>
      dsimp only [K, lam] <;> field_simp [hk, hK] <;> ring

/-- **Unconditional WDVV for `anRatLegendrePotential`**: for every choice of nonzero parameters
$k_1, \dots, k_n$ with $K + 1 \neq 0$ and every $\gamma \in \mathrm{Fin}\,n$,
`anRatLegendrePotential k γ` satisfies the generalized WDVV equations on `anRat2TrigDomain k γ`.
-/
theorem satisfiesWDVVOn_anRatLegendrePotential {k : Fin n → ℂ} (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) (γ : Fin n) :
    SatisfiesWDVVOn (anRatLegendrePotential k γ) (anRatMetric k) (anRat2TrigDomain k γ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 γ
  · have hcond1 : anRat2TrigB * anTrigParamSum (anRat2TrigM k γ) + anRat2TrigC k γ ≠ 0 := by
      rw [anRat2Trig_cond1]; exact mul_ne_zero (by norm_num) (hk γ)
    have hcond2 : anRat2TrigA k * anTrigParamSum (anRat2TrigM k γ) ^ 2 +
        3 * anRat2TrigB * anTrigParamSum (anRat2TrigM k γ) + anRat2TrigC k γ ≠ 0 := by
      rw [anRat2Trig_cond2 hK]
      exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hk γ))) hK
    have htrig_wdvv := (anTrig_satisfiesWDVVOn hn (anRat2TrigM_ne_zero hk γ) hcond1 hcond2
      (anRat2Trig_wdvvPoly_eq_zero hK γ)).2.2
    let A := anRat2TrigLinearEquiv (hk γ) hK
    let c : ℂ := -((anRatParamSum k + 1) / (4 * k γ))
    have hc : c ≠ 0 := neg_ne_zero.mpr (div_ne_zero hK (mul_ne_zero (by norm_num) (hk γ)))
    have hpull := satisfiesWDVVOn_comp_linearEquiv (U := anRat2TrigDomain k γ) A 0
      (fun _ hy ↦ contDiffAt_anTrigPotential hy)
      (fun hx hhx ↦ by simpa [A] using ((anRat2TrigDomain_def k γ hx).mp hhx).2)
      hc htrig_wdvv
    have hmetric := anRat2Trig_metric_pullback (hk γ) hK
    dsimp only [A] at hpull; dsimp only at hmetric; rw [hmetric] at hpull
    have hpull_rat := (satisfiesWDVVOn_smul_metric hc).mp hpull
    let lam : ℂ := (anRatParamSum k + 1) ^ 2 / (8 * k γ ^ 2)
    have hlam : lam ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 hK) (mul_ne_zero (by norm_num) (pow_ne_zero 2 (hk γ)))
    rw [satisfiesWDVVOn_def]; intro hx hhx
    have hscaled : SatisfiesWDVVAt
        (fun z ↦ lam * anRatLegendrePotential k γ z) (anRatMetric k) hx := by
      have h1 := (satisfiesWDVVOn_def _ _ _).mp hpull_rat hx hhx
      rw [satisfiesWDVVAt_def] at h1 ⊢
      have heq_idx : ∀ r, thirdDerivMatrix (fun z ↦ lam * anRatLegendrePotential k γ z) r hx =
          thirdDerivMatrix (fun y ↦ anTrigPotential (anRat2TrigA k) anRat2TrigB
            (anRat2TrigC k γ) (anRat2TrigM k γ) (A y + 0)) r hx := fun r ↦ by
        simpa [lam, A] using thirdDerivMatrix_anRatLegendrePotential_eq hk hK hhx r
      exact ⟨h1.1, fun i j ↦ by rw [heq_idx i, heq_idx j]; exact h1.2 i j⟩
    exact (satisfiesWDVVAt_smul hlam).mp hscaled

/-- For the last coordinate $\gamma_{\mathrm{last}} = n - 1$, `anRat2TrigDomain` coincides with
`anRatTargetDomain`. -/
theorem anRat2TrigDomain_last_eq (k : Fin n → ℂ) (hn : 0 < n) :
    anRat2TrigDomain k ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      anRatTargetDomain k ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  let γ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  ext hx; simp only [anRat2TrigDomain_def, and_iff_left_iff_imp, anTrigDomain_def]
  intro htarg i j hij; rcases (anRatTargetDomain_def k γ hx).mp htarg with ⟨h1, h2⟩
  by_cases hiγ : i = γ
  · exfalso; subst hiγ; have hlt : n - 1 < (j : ℕ) := hij; have hj : (j : ℕ) < n := j.isLt; omega
  · by_cases hjγ : j = γ
    · subst hjγ
      rw [show -2 * (anRat2TrigCoord k γ hx i - anRat2TrigCoord k γ hx γ) =
          -((anRatParamSum k + 1) / k γ) * hx i by rw [anRat2TrigCoord_sub_gamma k hiγ hx]; ring]
      exact h1 i hiγ
    · rw [show -2 * (anRat2TrigCoord k γ hx i - anRat2TrigCoord k γ hx j) =
          -((anRatParamSum k + 1) / k γ) * (hx i - hx j) by
        rw [anRat2TrigCoord_sub k hiγ hjγ hx]; ring]
      exact h2 i j hij hiγ hjγ

/-- **Unconditional WDVV for `anRatPotential`**: for $n > 0$ and arbitrary nonzero parameters
$k_1, \dots, k_n$ with $K + 1 \neq 0$, the type $A_n$ rational prepotential `anRatPotential k`
satisfies the generalized WDVV equations on `anRatDomain ⟨n - 1, _⟩`. -/
theorem satisfiesWDVVOn_anRatPotential {k : Fin n → ℂ} (hn : 0 < n) (hk : ∀ i, k i ≠ 0)
    (hK : anRatParamSum k + 1 ≠ 0) :
    SatisfiesWDVVOn (anRatPotential k) (anRatMetric k)
      (anRatDomain ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  let γ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hLT := isLegendreTransformModQuadOn_anRat hk hK γ
  have hhat := satisfiesWDVVOn_anRatLegendrePotential hk hK γ
  rw [anRat2TrigDomain_last_eq k hn] at hhat
  rw [satisfiesWDVVOn_def]; intro x hx
  have hTx : anRatTransform k γ x ∈ anRatTargetDomain k γ := anRatTransform_mapsTo hk hK γ hx
  dsimp only [γ] at hTx
  rcases (satisfiesWDVVAt_def _ _ _).mp
    ((satisfiesWDVVOn_def _ _ _).mp hhat (anRatTransform k γ x) hTx) with ⟨hη, hwdvv_hat⟩
  rw [satisfiesWDVVAt_def]; refine ⟨hη, fun i j ↦ ?_⟩
  rw [thirdDerivMatrix_eq_sum_jacobian_smul_thirdDerivMatrix hLT hx i,
    thirdDerivMatrix_eq_sum_jacobian_smul_thirdDerivMatrix hLT hx j]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hwdvv_hat b a]; congr 1; ring

end AnRat2TrigWDVV

end Papers.arxiv_2407_20349

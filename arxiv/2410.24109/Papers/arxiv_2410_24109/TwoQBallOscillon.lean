module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls through renormalization",
   arXiv:2410.24109 (v1), https://arxiv.org/abs/2410.24109v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_24109.DressedOscillon
public import Papers.arxiv_2410_24109.SingleQBall
public import Papers.arxiv_2410_24109.TwoQBallAsymptotics
public import Papers.arxiv_2410_24109.TwoQBallPDE

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Dressed Two-$Q$-Ball Modulated Oscillons and Benchmarks

Formalization of the second main result of F. Blaschke, T. Romańczukiewicz, K. Sławińska, and
A. Wereszczyński, *Oscillons from $Q$-balls through renormalization* (`arXiv:2410.24109v1`):
unconditional $\mathcal{O}(\varepsilon^4)$ universal RG $Q$-ball PDE residuals for small-amplitude
two-$Q$-balls, $\mathcal{O}(\varepsilon^4)$ nonlinear wave PDE residuals for the dressed
two-$Q$-ball modulated oscillon in cubic-quartic and general $C^5$ scalar field theories, leading
$\mathcal{O}(\varepsilon^2)$ asymptotic behavior, single-$Q$-ball reduction at $\lambda_{1,2} = 0$,
exact beat-period modulation invariance, and the $\phi^3$ and double-well $\phi^4$ Figs. 2–3
benchmarks, under standard Lean axioms.

## Main declarations

* `csgResidual_twoQBall_eventually`, `rgResidual_twoQBall_isBigO`: unconditional small-amplitude
  complex sine-Gordon vanishing and $\mathcal{O}(\varepsilon^4)$ universal RG $Q$-ball residual
  for `twoQBall (ε * c₁) (ε * c₂)`.
* `dressedOscillon_twoQBall_pde_residual_isBigO`,
  `dressedOscillon_twoQBall_general_potential_residual_isBigO`: $\mathcal{O}(\varepsilon^4)$
  modulated oscillon PDE residual theorems for cubic-quartic and general $C^5$ potentials.
* `dressedOscillon_twoQBall_isBigO`, `dressedOscillon_twoQBall_leading_asymptotic`:
  $\mathcal{O}(\varepsilon)$ amplitude bound and leading sine-carrier expansion
  $2\sqrt{2/\beta}(c_1 + c_2)\varepsilon\sin t + \mathcal{O}(\varepsilon^2)$ for $c_1 \neq c_2$.
* `dressedOscillon_twoQBall_zero_right`, `dressedOscillon_twoQBall_zero_left`,
  `dressedOscillon_twoQBall_zero_right_eq`, `dressedOscillon_twoQBall_zero_right_timeShift`:
  reduction at $\lambda_{1,2} = 0$ to the single-$Q$-ball dressed oscillon rotated by $-\mathrm{i}$
  (equivalently, a quarter-cycle time shift).
* `dressedOscillon_twoQBall_normSq_modPeriod`, `dressedOscillon_twoQBall_zeroFreq_modPeriod`,
  `dressedOscillon_twoQBall_time_shift`: exact beat-period $2\pi / |\omega_1 - \omega_2|$
  periodicity of the zero-frequency amplitude-modulation envelope.
* `twoOscillon_phi3_residual_isBigO`, `twoOscillon_doubleWellPhi4_residual_isBigO`, and the six
  Figs. 2–3 ratio benchmarks (`twoOscillon_phi3_fig2_benchmark`,
  `twoOscillon_doubleWellPhi4_fig2_benchmark`, `twoOscillon_phi3_fig3_left_benchmark`,
  `twoOscillon_phi3_fig3_right_benchmark`, `twoOscillon_doubleWellPhi4_fig3_left_benchmark`,
  `twoOscillon_doubleWellPhi4_fig3_right_benchmark`).

## Source correspondence

* `RG_oscillon_short_v8.tex` Abstract, Section IV
  (`\label{sec:IV}`, lines 342, 366, 372–382), and Section V (`\label{sec:V}`,
  lines 384–405).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_24109

open Complex Filter Function Set Topology

/-! ### 1. Asymptotic Helpers -/

section Helpers

private lemma isBigO_re {α : Type*} {l : Filter α} {f : α → ℂ} {g : α → ℝ}
    (h : f =O[l] g) : (fun x ↦ (f x).re) =O[l] g :=
  (Asymptotics.isBigO_of_le l fun x ↦ by
    simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (f x)).trans h

private lemma isBigO_eps_to_one :
    (fun ε : ℝ ↦ ε) =O[𝓝 (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
  continuous_id.continuousAt.isBigO

private lemma isBigO_pow_ge {k n : ℕ} (hkn : n ≤ k) :
    (fun ε : ℝ ↦ ε ^ k) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction m with
  | zero => simpa using Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ n) (𝓝 (0 : ℝ))
  | succ m ih =>
    have h1 : (fun ε : ℝ ↦ ε ^ (n + m + 1)) =O[𝓝 (0 : ℝ)] fun ε : ℝ ↦ ε ^ (n + m) := by
      simpa [pow_succ] using
        (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ (n + m)) (𝓝 0)).mul isBigO_eps_to_one
    exact h1.trans ih

private lemma twoQBall_zero_zero (p : ℝ × ℝ) : twoQBall 0 0 p = 0 := by
  rw [twoQBall_eq_cleared, twoQBallClearedNum_def]
  simp

private lemma dressedOscillon_twoQBall_higher_isBigO (a₃ a₄ : ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂)
    (p : ℝ × ℝ) :
    (fun ε ↦
      2 * (-(2 * a₃ / (3 * betaCoeff a₃ a₄)) * (twoQBall (ε * c₁) (ε * c₂) p ^ 2).re +
        (2 * a₃ / betaCoeff a₃ a₄) * ‖twoQBall (ε * c₁) (ε * c₂) p‖ ^ 2) +
      2 * (alphaCoeff a₃ a₄ * Real.sqrt (2 / betaCoeff a₃ a₄) ^ 3) *
        (twoQBall (ε * c₁) (ε * c₂) p ^ 3).re) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 2 := by
  have hΨ := twoQBall_isBigO hc p
  have hΨ2 : (fun ε ↦ twoQBall (ε * c₁) (ε * c₂) p ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 2 := by
    simpa using hΨ.pow 2
  have hΨn2 : (fun ε ↦ ‖twoQBall (ε * c₁) (ε * c₂) p‖ ^ 2) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 2 := by
    simpa using hΨ.norm_left.pow 2
  have hΨ3 : (fun ε ↦ twoQBall (ε * c₁) (ε * c₂) p ^ 3) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 3 := by
    simpa using hΨ.pow 3
  have hquad := (((isBigO_re hΨ2).const_mul_left (-(2 * a₃ / (3 * betaCoeff a₃ a₄)))).add
    (hΨn2.const_mul_left (2 * a₃ / betaCoeff a₃ a₄))).const_mul_left 2
  have hcub := ((isBigO_re hΨ3).const_mul_left
    (2 * (alphaCoeff a₃ a₄ * Real.sqrt (2 / betaCoeff a₃ a₄) ^ 3))).trans
    (isBigO_pow_ge (show 2 ≤ 3 by norm_num))
  exact hquad.add hcub

end Helpers

/-! ### 2. Unconditional Small-Amplitude `rgResidual` Bound for `twoQBall` -/

section UniversalRGTwos

/-- For any distinct `c₁ ≠ c₂` and `p : ℝ × ℝ`, the complex sine-Gordon PDE residual of
`twoQBall (ε * c₁) (ε * c₂)` vanishes identically for all `ε` sufficiently close to `0`. -/
theorem csgResidual_twoQBall_eventually {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), csgResidual (twoQBall (ε * c₁) (ε * c₂)) p = 0 := by
  have hcont : Continuous fun ε : ℝ ↦ (ε * c₁) ^ 2 + (ε * c₂) ^ 2 := by fun_prop
  have ht : Tendsto (fun ε : ℝ ↦ (ε * c₁) ^ 2 + (ε * c₂) ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  filter_upwards [ht.eventually (Iio_mem_nhds one_pos)] with ε hsum
  by_cases h0 : ε = 0
  · subst h0
    rw [show twoQBall (0 * c₁) (0 * c₂) = fun _ ↦ (0 : ℂ) from funext fun q ↦ by
      simpa using twoQBall_zero_zero q]
    rw [csgResidual_def, kleinGordonOp_zero, minkowskiGradSq_def, partialFst_const,
      partialSnd_const]
    simp
  · have h₁ : |ε * c₁| < 1 := by
      simpa using sq_lt_sq.mp (by linarith [sq_nonneg (ε * c₂)] : (ε * c₁) ^ 2 < 1 ^ 2)
    have h₂ : |ε * c₂| < 1 := by
      simpa using sq_lt_sq.mp (by linarith [sq_nonneg (ε * c₁)] : (ε * c₂) ^ 2 < 1 ^ 2)
    have hne : ε * c₁ ≠ ε * c₂ := fun h ↦ hc (mul_left_cancel₀ h0 h)
    exact csgResidual_twoQBall h₁ h₂ hne (Or.inl hsum) p

/-- **Unconditional universal RG $Q$-ball residual bound for `twoQBall`**: for any distinct
`c₁ ≠ c₂` and `p : ℝ × ℝ`, `rgResidual (twoQBall (ε * c₁) (ε * c₂)) p = O(ε ^ 4)` as `ε → 0`. -/
theorem rgResidual_twoQBall_isBigO {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ rgResidual (twoQBall (ε * c₁) (ε * c₂)) p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 4 :=
  rgResidual_isBigO_of_csgResidual (twoQBall_isBigO hc p)
    (minkowskiGradSq_add_sq_twoQBall_isBigO hc p)
    (csgResidual_twoQBall_eventually hc p)

end UniversalRGTwos

/-! ### 3. Main Second Result: Dressed Two-$Q$-Ball Modulated Oscillon Theorems -/

section ModulatedOscillons

/-- **Dressed two-$Q$-ball oscillon theorem for cubic-quartic potentials**: for
`0 < betaCoeff a₃ a₄` and distinct `c₁ ≠ c₂`, `dressedOscillon a₃ a₄ (twoQBall (ε * c₁) (ε * c₂))`
solves the scalar nonlinear wave equation `∂^2 φ + φ - a₃ φ^2 - a₄ φ^3 = O(ε ^ 4)` as `ε → 0`. -/
theorem dressedOscillon_twoQBall_pde_residual_isBigO (a₃ a₄ : ℝ) (hβ : 0 < betaCoeff a₃ a₄)
    {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ waveOp (dressedOscillon a₃ a₄ (twoQBall (ε * c₁) (ε * c₂))) p +
      cubicQuadPotentialDeriv a₃ a₄
        (dressedOscillon a₃ a₄ (twoQBall (ε * c₁) (ε * c₂)) p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  refine dressedOscillon_pde_residual_isBigO a₃ a₄ hβ p (fun ε ↦ twoQBall (ε * c₁) (ε * c₂))
    (twoQBall_contDiffAt_eventually hc p) (twoQBall_isBigO hc p) ?_
    (minkowskiGradSq_add_sq_twoQBall_isBigO hc p)
    (minkowskiNormGradSq_sub_normSq_twoQBall_isBigO hc p)
  simpa only [rgResidual_def] using rgResidual_twoQBall_isBigO hc p

/-- **Dressed two-$Q$-ball oscillon theorem for general `C^5` potentials**: for
`0 < betaCoeff a₃ a₄`, distinct `c₁ ≠ c₂`, and any `C^5` potential `V` with `V'(0) = 0`,
`V''(0) = 1`, `V'''(0) = -2 * a₃`, `V''''(0) = -6 * a₄`,
`dressedOscillon a₃ a₄ (twoQBall (ε * c₁) (ε * c₂))` satisfies `∂^2 φ + V'(φ) = O(ε ^ 4)` as
`ε → 0`. -/
theorem dressedOscillon_twoQBall_general_potential_residual_isBigO (a₃ a₄ : ℝ)
    (hβ : 0 < betaCoeff a₃ a₄) {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) {V : ℝ → ℝ}
    (hV : ContDiffAt ℝ 5 V 0) (hV1 : deriv V 0 = 0) (hV2 : iteratedDeriv 2 V 0 = 1)
    (hV3 : iteratedDeriv 3 V 0 = -2 * a₃) (hV4 : iteratedDeriv 4 V 0 = -6 * a₄) :
    (fun ε ↦ waveOp (dressedOscillon a₃ a₄ (twoQBall (ε * c₁) (ε * c₂))) p +
      deriv V (dressedOscillon a₃ a₄ (twoQBall (ε * c₁) (ε * c₂)) p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  refine dressedOscillon_general_potential_residual_isBigO a₃ a₄ hβ p
    (fun ε ↦ twoQBall (ε * c₁) (ε * c₂)) (twoQBall_contDiffAt_eventually hc p)
    (twoQBall_isBigO hc p) ?_ (minkowskiGradSq_add_sq_twoQBall_isBigO hc p)
    (minkowskiNormGradSq_sub_normSq_twoQBall_isBigO hc p) hV hV1 hV2 hV3 hV4
  simpa only [rgResidual_def] using rgResidual_twoQBall_isBigO hc p

/-- Small-amplitude `O(ε)` amplitude bound for the dressed two-$Q$-ball modulated oscillon when
`c₁ ≠ c₂`. -/
theorem dressedOscillon_twoQBall_isBigO (a₃ a₄ : ℝ) {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ dressedOscillon a₃ a₄ (twoQBall (ε * c₁) (ε * c₂)) p) =O[𝓝 (0 : ℝ)] fun ε ↦ ε := by
  let s := Real.sqrt (2 / betaCoeff a₃ a₄)
  let α := alphaCoeff a₃ a₄
  let β := betaCoeff a₃ a₄
  rw [show (fun ε ↦ dressedOscillon a₃ a₄ (twoQBall (ε * c₁) (ε * c₂)) p) = fun ε ↦
      2 * s * (twoQBall (ε * c₁) (ε * c₂) p).re +
        (2 * (-(2 * a₃ / (3 * β)) * (twoQBall (ε * c₁) (ε * c₂) p ^ 2).re +
          (2 * a₃ / β) * ‖twoQBall (ε * c₁) (ε * c₂) p‖ ^ 2) +
        2 * (α * s ^ 3) * (twoQBall (ε * c₁) (ε * c₂) p ^ 3).re) from funext fun ε ↦ by
    simp only [dressedOscillon_apply, twoRe_def, Complex.add_re, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.ofReal_re, s, α, β]; ring]
  have h1 := (isBigO_re (twoQBall_isBigO hc p)).const_mul_left (2 * s)
  have h2 := (dressedOscillon_twoQBall_higher_isBigO a₃ a₄ hc p).trans
    (isBigO_pow_ge (show 1 ≤ 2 by norm_num))
  simp only [pow_one] at h2
  exact h1.add h2

/-- Leading small-amplitude asymptotic of the dressed two-$Q$-ball modulated oscillon for
`c₁ ≠ c₂`:
`dressedOscillon a₃ a₄ (twoQBall (ε * c₁) (ε * c₂)) p =`
`2 * √(2 / β) * (c₁ + c₂) * ε * sin p.1 + O(ε ^ 2)` as `ε → 0`. -/
theorem dressedOscillon_twoQBall_leading_asymptotic (a₃ a₄ : ℝ)
    {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ dressedOscillon a₃ a₄ (twoQBall (ε * c₁) (ε * c₂)) p -
      2 * Real.sqrt (2 / betaCoeff a₃ a₄) * (c₁ + c₂) * ε * Real.sin p.1) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 2 := by
  let s := Real.sqrt (2 / betaCoeff a₃ a₄)
  let L : ℝ → ℂ := fun ε ↦
    -Complex.I * ((c₁ + c₂ : ℝ) : ℂ) * (ε : ℂ) * Complex.exp (Complex.I * (p.1 : ℂ))
  have hLre : ∀ ε : ℝ, (L ε).re = (c₁ + c₂) * ε * Real.sin p.1 := by
    intro ε
    have hexp : (Complex.exp (Complex.I * (p.1 : ℂ))).im = Real.sin p.1 := by
      rw [mul_comm]
      exact Complex.exp_ofReal_mul_I_im p.1
    calc (L ε).re
        = ((((c₁ + c₂) * ε : ℝ) : ℂ) *
            (-Complex.I * Complex.exp (Complex.I * (p.1 : ℂ)))).re := by
          congr 1; simp only [L]; push_cast; ring
      _ = ((c₁ + c₂) * ε) * (-Complex.I * Complex.exp (Complex.I * (p.1 : ℂ))).re := by
          rw [Complex.re_ofReal_mul]
      _ = (c₁ + c₂) * ε * Real.sin p.1 := by
          simp [hexp]
  have hlin : (fun ε ↦ 2 * s * (twoQBall (ε * c₁) (ε * c₂) p).re -
      2 * s * (c₁ + c₂) * ε * Real.sin p.1) =O[𝓝 (0 : ℝ)] fun ε ↦ ε ^ 2 := by
    have hrem := ((isBigO_re (twoQBall_leading_asymptotic hc p)).const_mul_left (2 * s)).trans
      (isBigO_pow_ge (show 2 ≤ 3 by norm_num))
    refine hrem.congr_left fun ε ↦ ?_
    rw [Complex.sub_re, hLre ε]
    ring
  refine (hlin.add (dressedOscillon_twoQBall_higher_isBigO a₃ a₄ hc p)).congr_left fun ε ↦ ?_
  simp only [dressedOscillon_apply, twoRe_def, Complex.add_re, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.ofReal_re, s]
  ring

end ModulatedOscillons

/-! ### 4. Single-$Q$-Ball Specialization and Modulation Periodicity -/

section ModulationStructure

/-- At `lam₂ = 0` with `lam ≠ 0`, the dressed two-$Q$-ball oscillon reduces to `dressedOscillon`
applied to the single-$Q$-ball field rotated by `-Complex.I`. -/
theorem dressedOscillon_twoQBall_zero_right (a₃ a₄ : ℝ) {lam : ℝ} (h0 : lam ≠ 0) (p : ℝ × ℝ) :
    dressedOscillon a₃ a₄ (twoQBall lam 0) p =
      dressedOscillon a₃ a₄ (fun q ↦ -Complex.I * singleQBall lam q) p := by
  rw [show twoQBall lam 0 = fun q ↦ -Complex.I * singleQBall lam q from
    funext (twoQBall_zero_right h0)]

/-- At `lam₁ = 0` with `lam ≠ 0`, the dressed two-$Q$-ball oscillon reduces to `dressedOscillon`
applied to the single-$Q$-ball field rotated by `-Complex.I`. -/
theorem dressedOscillon_twoQBall_zero_left (a₃ a₄ : ℝ) {lam : ℝ} (h0 : lam ≠ 0) (p : ℝ × ℝ) :
    dressedOscillon a₃ a₄ (twoQBall 0 lam) p =
      dressedOscillon a₃ a₄ (fun q ↦ -Complex.I * singleQBall lam q) p := by
  rw [show twoQBall 0 lam = fun q ↦ -Complex.I * singleQBall lam q from
    funext (twoQBall_zero_left h0)]

/-- Explicit trigonometric expansion of `dressedOscillon a₃ a₄ (twoQBall lam 0) p` for `lam ≠ 0`. -/
theorem dressedOscillon_twoQBall_zero_right_eq (a₃ a₄ : ℝ) {lam : ℝ} (h0 : lam ≠ 0) (p : ℝ × ℝ) :
    let β := betaCoeff a₃ a₄
    let α := alphaCoeff a₃ a₄
    let s := Real.sqrt (2 / β)
    let amp := lam / Real.cosh (lam * p.2)
    let θ := qBallFreq lam * p.1
    dressedOscillon a₃ a₄ (twoQBall lam 0) p =
      2 * s * amp * Real.sin θ +
        (4 * a₃ / (3 * β)) * amp ^ 2 * Real.cos (2 * θ) +
        (4 * a₃ / β) * amp ^ 2 -
        2 * α * s ^ 3 * amp ^ 3 * Real.sin (3 * θ) := by
  dsimp only
  set β := betaCoeff a₃ a₄
  set α := alphaCoeff a₃ a₄
  set s := Real.sqrt (2 / β)
  set amp := lam / Real.cosh (lam * p.2)
  set θ := qBallFreq lam * p.1
  set E : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hΨ : twoQBall lam 0 p = -Complex.I * ((amp : ℂ) * E) := by
    rw [twoQBall_zero_right h0, singleQBall_apply]
  have hnorm : ‖twoQBall lam 0 p‖ ^ 2 = amp ^ 2 := by
    rw [twoQBall_zero_right h0, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_singleQBall_sq,
      div_pow]
  have hE1_re : (-Complex.I * E).re = Real.sin θ := by
    have him : E.im = Real.sin θ := by
      rw [show E = Complex.exp ((θ : ℂ) * Complex.I) by simp [E, mul_comm]]
      exact Complex.exp_ofReal_mul_I_im θ
    simp [him]
  have hE2_re : ((-Complex.I * E) ^ 2).re = -Real.cos (2 * θ) := by
    have hsq : (-Complex.I * E) ^ 2 = -(E ^ 2) := by
      calc (-Complex.I * E) ^ 2 = Complex.I ^ 2 * E ^ 2 := by ring
        _ = -(E ^ 2) := by rw [Complex.I_sq]; ring
    have hre2 : (E ^ 2).re = Real.cos (2 * θ) := by
      rw [← Complex.exp_nat_mul]
      rw [show (2 : ℕ) * (Complex.I * (θ : ℂ)) = ((2 * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.exp_ofReal_mul_I_re (2 * θ)
    rw [hsq, Complex.neg_re, hre2]
  have hE3_re : ((-Complex.I * E) ^ 3).re = -Real.sin (3 * θ) := by
    have hcub : (-Complex.I * E) ^ 3 = Complex.I * E ^ 3 := by
      calc (-Complex.I * E) ^ 3 = -(Complex.I ^ 2 * Complex.I) * E ^ 3 := by ring
        _ = Complex.I * E ^ 3 := by rw [Complex.I_sq]; ring
    have him3 : (E ^ 3).im = Real.sin (3 * θ) := by
      rw [← Complex.exp_nat_mul]
      rw [show (3 : ℕ) * (Complex.I * (θ : ℂ)) = ((3 * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact Complex.exp_ofReal_mul_I_im (3 * θ)
    rw [hcub, Complex.I_mul_re, him3]
  have hre1 : (twoQBall lam 0 p).re = amp * Real.sin θ := by
    rw [hΨ, show -Complex.I * ((amp : ℂ) * E) = (amp : ℂ) * (-Complex.I * E) by ring,
      Complex.re_ofReal_mul, hE1_re]
  have hre2 : (twoQBall lam 0 p ^ 2).re = -(amp ^ 2 * Real.cos (2 * θ)) := by
    rw [hΨ, show (-Complex.I * ((amp : ℂ) * E)) ^ 2 =
      ((amp ^ 2 : ℝ) : ℂ) * (-Complex.I * E) ^ 2 by push_cast; ring,
      Complex.re_ofReal_mul, hE2_re]
    ring
  have hre3 : (twoQBall lam 0 p ^ 3).re = -(amp ^ 3 * Real.sin (3 * θ)) := by
    rw [hΨ, show (-Complex.I * ((amp : ℂ) * E)) ^ 3 =
      ((amp ^ 3 : ℝ) : ℂ) * (-Complex.I * E) ^ 3 by push_cast; ring,
      Complex.re_ofReal_mul, hE3_re]
    ring
  rw [dressedOscillon_apply, twoRe_def]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hre1, hre2, hre3, hnorm]
  ring

/-- For `|lam| < 1` and `lam ≠ 0`, `dressedOscillon a₃ a₄ (twoQBall lam 0) p` equals the
single-$Q$-ball dressed oscillon evaluated at the quarter-cycle shifted time
`p.1 - π / (2 * qBallFreq lam)`. -/
theorem dressedOscillon_twoQBall_zero_right_timeShift {a₃ a₄ lam : ℝ} (h : |lam| < 1)
    (h0 : lam ≠ 0) (p : ℝ × ℝ) :
    dressedOscillon a₃ a₄ (twoQBall lam 0) p =
      dressedOscillon a₃ a₄ (singleQBall lam) (p.1 - Real.pi / (2 * qBallFreq lam), p.2) := by
  have hw : qBallFreq lam ≠ 0 := (qBallFreq_pos h).ne'
  have hshift : ∀ q : ℝ × ℝ,
      twoQBall lam 0 q = singleQBall lam (q.1 - Real.pi / (2 * qBallFreq lam), q.2) := by
    intro q
    rw [twoQBall_zero_right h0, singleQBall_apply, singleQBall_apply]
    dsimp only
    have hphase : Complex.I * ((qBallFreq lam * (q.1 - Real.pi / (2 * qBallFreq lam)) : ℝ) : ℂ) =
        Complex.I * ((qBallFreq lam * q.1 : ℝ) : ℂ) +
          (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      have hr : qBallFreq lam * (q.1 - Real.pi / (2 * qBallFreq lam)) =
          qBallFreq lam * q.1 - Real.pi / 2 := by field_simp [hw]
      rw [hr]; push_cast; ring
    have hexp_pi2 : Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [show -((Real.pi / 2 : ℝ) : ℂ) * Complex.I = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hphase, Complex.exp_add, hexp_pi2]
    ring
  rw [show twoQBall lam 0 = fun q ↦ singleQBall lam (q.1 - Real.pi / (2 * qBallFreq lam), q.2)
    from funext hshift]
  simp only [dressedOscillon_apply, twoRe_def]

/-- For `|lam| < 1` and `lam ≠ 0`, `dressedOscillon a₃ a₄ (twoQBall 0 lam) p` equals the
single-$Q$-ball dressed oscillon evaluated at the quarter-cycle shifted time
`p.1 - π / (2 * qBallFreq lam)`. -/
theorem dressedOscillon_twoQBall_zero_left_timeShift {a₃ a₄ lam : ℝ} (h : |lam| < 1)
    (h0 : lam ≠ 0) (p : ℝ × ℝ) :
    dressedOscillon a₃ a₄ (twoQBall 0 lam) p =
      dressedOscillon a₃ a₄ (singleQBall lam) (p.1 - Real.pi / (2 * qBallFreq lam), p.2) := by
  rw [show twoQBall 0 lam = twoQBall lam 0 from funext (twoQBall_swap lam 0)]
  exact dressedOscillon_twoQBall_zero_right_timeShift h h0 p

/-- Positivity of the beat modulation period `2 * π / |qBallFreq lam₁ - qBallFreq lam₂|`
whenever `qBallFreq lam₁ ≠ qBallFreq lam₂`. -/
theorem twoQBall_modPeriod_pos {lam₁ lam₂ : ℝ} (hw : qBallFreq lam₁ ≠ qBallFreq lam₂) :
    0 < 2 * Real.pi / |qBallFreq lam₁ - qBallFreq lam₂| :=
  div_pos (mul_pos two_pos Real.pi_pos) (abs_pos.mpr (sub_ne_zero.mpr hw))

/-- **Beat-period modulation invariance**: for `qBallFreq lam₁ ≠ qBallFreq lam₂`, the squared
modulus `‖twoQBall lam₁ lam₂ (t, x)‖ ^ 2` appearing in the zero-frequency term of
`dressedOscillon` is strictly periodic in `t` with period
`T = 2 * π / |qBallFreq lam₁ - qBallFreq lam₂|`. -/
theorem dressedOscillon_twoQBall_normSq_modPeriod {lam₁ lam₂ : ℝ}
    (hw : qBallFreq lam₁ ≠ qBallFreq lam₂) (p : ℝ × ℝ) :
    ‖twoQBall lam₁ lam₂ (p.1 + 2 * Real.pi / |qBallFreq lam₁ - qBallFreq lam₂|, p.2)‖ ^ 2 =
      ‖twoQBall lam₁ lam₂ p‖ ^ 2 := by
  rw [norm_twoQBall_modPeriod hw p]

/-- Beat-period invariance of the zero-frequency modulation term
`(4 * a₃ / betaCoeff a₃ a₄) * ‖twoQBall lam₁ lam₂ (t, x)‖ ^ 2` in `dressedOscillon`. -/
theorem dressedOscillon_twoQBall_zeroFreq_modPeriod (a₃ a₄ : ℝ) {lam₁ lam₂ : ℝ}
    (hw : qBallFreq lam₁ ≠ qBallFreq lam₂) (p : ℝ × ℝ) :
    (4 * a₃ / betaCoeff a₃ a₄) *
        ‖twoQBall lam₁ lam₂ (p.1 + 2 * Real.pi / |qBallFreq lam₁ - qBallFreq lam₂|, p.2)‖ ^ 2 =
      (4 * a₃ / betaCoeff a₃ a₄) * ‖twoQBall lam₁ lam₂ p‖ ^ 2 := by
  rw [dressedOscillon_twoQBall_normSq_modPeriod hw p]

/-- Exact beat-period invariance for sub-unit parameters with `lam₁ ^ 2 ≠ lam₂ ^ 2`. -/
theorem dressedOscillon_twoQBall_normSq_modPeriod_of_sq_ne {lam₁ lam₂ : ℝ}
    (h₁ : lam₁ ^ 2 ≤ 1) (h₂ : lam₂ ^ 2 ≤ 1) (hsq : lam₁ ^ 2 ≠ lam₂ ^ 2) (p : ℝ × ℝ) :
    ‖twoQBall lam₁ lam₂ (p.1 + 2 * Real.pi / |qBallFreq lam₁ - qBallFreq lam₂|, p.2)‖ ^ 2 =
      ‖twoQBall lam₁ lam₂ p‖ ^ 2 := by
  rw [norm_twoQBall_modPeriod_of_sq_ne h₁ h₂ hsq p]

/-- Under a beat-period shift `(qBallFreq lam₁ - qBallFreq lam₂) * T = 2 * π * k`,
`dressedOscillon a₃ a₄ (twoQBall lam₁ lam₂) (p.1 + T, p.2)` equals `dressedOscillon` evaluated on
the carrier-phase-rotated field `exp (I * qBallFreq lam₂ * T) * twoQBall lam₁ lam₂ p` (leaving the
zero-frequency `‖Ψ₁₂‖ ^ 2` envelope invariant while rotating the carrier harmonics). -/
theorem dressedOscillon_twoQBall_time_shift (a₃ a₄ : ℝ) {lam₁ lam₂ T : ℝ} {k : ℤ}
    (hT : (qBallFreq lam₁ - qBallFreq lam₂) * T = 2 * Real.pi * k) (p : ℝ × ℝ) :
    let E := Complex.exp (Complex.I * (qBallFreq lam₂ * T : ℂ))
    let Ψp := twoQBall lam₁ lam₂ p
    let s := Real.sqrt (2 / betaCoeff a₃ a₄)
    let α := alphaCoeff a₃ a₄
    let β := betaCoeff a₃ a₄
    dressedOscillon a₃ a₄ (twoQBall lam₁ lam₂) (p.1 + T, p.2) =
      2 * ((s : ℂ) * (E * Ψp) - ((2 * a₃ / (3 * β) : ℝ) : ℂ) * (E ^ 2 * Ψp ^ 2) +
        ((2 * a₃ / β : ℝ) : ℂ) * ((‖Ψp‖ ^ 2 : ℝ) : ℂ) +
        ((α * s ^ 3 : ℝ) : ℂ) * (E ^ 3 * Ψp ^ 3)).re := by
  dsimp only
  rw [dressedOscillon_apply, twoRe_def, twoQBall_time_shift hT p, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * (qBallFreq lam₂ * T : ℂ))‖ = 1 := by
    rw [show Complex.I * (qBallFreq lam₂ * T : ℂ) = ((qBallFreq lam₂ * T : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (qBallFreq lam₂ * T)
  rw [hunit, one_mul]
  congr 2
  ring

end ModulationStructure

/-! ### 5. Model Specializations ($\phi^3$, Double-Well $\phi^4$) and Figs. 2–3 Benchmarks -/

section ModelsAndBenchmarks

/-- Asymptotic `O(ε ^ 4)` PDE residual bound for the dressed two-$Q$-ball modulated oscillon in
the `φ³` theory (`a₃ = 1, a₄ = 0`) for distinct `c₁ ≠ c₂`. -/
theorem twoOscillon_phi3_residual_isBigO {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ waveOp (dressedOscillon 1 0 (twoQBall (ε * c₁) (ε * c₂))) p +
      deriv phi3Potential (dressedOscillon 1 0 (twoQBall (ε * c₁) (ε * c₂)) p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  have hβ : 0 < betaCoeff 1 0 := by rw [alpha_beta_phi3.2]; norm_num
  simpa only [deriv_phi3Potential] using
    dressedOscillon_twoQBall_pde_residual_isBigO 1 0 hβ hc p

/-- Asymptotic `O(ε ^ 4)` PDE residual bound for the dressed two-$Q$-ball modulated oscillon in
the double-well `φ⁴` theory (`a₃ = 3 / 2, a₄ = -1 / 2`) for distinct `c₁ ≠ c₂`. -/
theorem twoOscillon_doubleWellPhi4_residual_isBigO {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂) (p : ℝ × ℝ) :
    (fun ε ↦ waveOp (dressedOscillon (3 / 2) (-1 / 2) (twoQBall (ε * c₁) (ε * c₂))) p +
      deriv doubleWellPhi4Potential
        (dressedOscillon (3 / 2) (-1 / 2) (twoQBall (ε * c₁) (ε * c₂)) p)) =O[𝓝 (0 : ℝ)]
      fun ε ↦ ε ^ 4 := by
  have hβ : 0 < betaCoeff (3 / 2) (-1 / 2) := by
    rw [alpha_beta_doubleWellPhi4.2]
    norm_num
  simpa only [deriv_doubleWellPhi4Potential] using
    dressedOscillon_twoQBall_pde_residual_isBigO (3 / 2) (-1 / 2) hβ hc p

/-- $\phi^3$ modulation-comparison oscillon benchmark (`compar3a.pdf`, upper panel) for
`(c₁, c₂) = (6, -1)`, realizing `(λ₁, λ₂) = (0.3, -0.05)` at `ε = 0.05`: exact `O(ε ^ 4)` PDE
residual and global `csgResidual = 0` at `ε = 0.05`. -/
theorem twoOscillon_phi3_fig2_benchmark :
    ((0.05 : ℝ) * 6 = 0.3 ∧ (0.05 : ℝ) * (-1) = -0.05) ∧
      (∀ p : ℝ × ℝ,
        (fun ε ↦ waveOp (dressedOscillon 1 0 (twoQBall (ε * 6) (ε * (-1)))) p +
          deriv phi3Potential
            (dressedOscillon 1 0 (twoQBall (ε * 6) (ε * (-1))) p)) =O[𝓝 (0 : ℝ)]
          fun ε ↦ ε ^ 4) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall ((0.05 : ℝ) * 6) ((0.05 : ℝ) * (-1))) p = 0) := by
  have hlam : (0.05 : ℝ) * 6 = 0.3 ∧ (0.05 : ℝ) * (-1) = -0.05 := by norm_num
  refine ⟨hlam, fun p ↦ twoOscillon_phi3_residual_isBigO (by norm_num) p, fun p ↦ ?_⟩
  rw [hlam.1, hlam.2]
  exact twoQBall_phi3_mod_benchmark.2.1 p

/-- Double-well $\phi^4$ modulation-comparison oscillon benchmark (`compar3a.pdf`, lower panel)
for `(c₁, c₂) = (3, -1)`, realizing `(λ₁, λ₂) = (0.15, -0.05)` at `ε = 0.05`: exact `O(ε ^ 4)`
PDE residual and global `csgResidual = 0` at `ε = 0.05`. -/
theorem twoOscillon_doubleWellPhi4_fig2_benchmark :
    ((0.05 : ℝ) * 3 = 0.15 ∧ (0.05 : ℝ) * (-1) = -0.05) ∧
      (∀ p : ℝ × ℝ,
        (fun ε ↦ waveOp (dressedOscillon (3 / 2) (-1 / 2) (twoQBall (ε * 3) (ε * (-1)))) p +
          deriv doubleWellPhi4Potential
            (dressedOscillon (3 / 2) (-1 / 2) (twoQBall (ε * 3) (ε * (-1))) p)) =O[𝓝 (0 : ℝ)]
          fun ε ↦ ε ^ 4) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall ((0.05 : ℝ) * 3) ((0.05 : ℝ) * (-1))) p = 0) := by
  have hlam : (0.05 : ℝ) * 3 = 0.15 ∧ (0.05 : ℝ) * (-1) = -0.05 := by norm_num
  refine ⟨hlam, fun p ↦ twoOscillon_doubleWellPhi4_residual_isBigO (by norm_num) p, fun p ↦ ?_⟩
  rw [hlam.1, hlam.2]
  exact twoQBall_doubleWellPhi4_mod_benchmark.2.1 p

/-- $\phi^3$ spacetime-density oscillon benchmark (`compar4.pdf`, upper-left panel) for
`(c₁, c₂) = (6, -2)`, realizing `(λ₁, λ₂) = (0.3, -0.1)` at `ε = 0.05`: exact `O(ε ^ 4)` PDE
residual and global `csgResidual = 0` at `ε = 0.05`. -/
theorem twoOscillon_phi3_fig3_left_benchmark :
    ((0.05 : ℝ) * 6 = 0.3 ∧ (0.05 : ℝ) * (-2) = -0.1) ∧
      (∀ p : ℝ × ℝ,
        (fun ε ↦ waveOp (dressedOscillon 1 0 (twoQBall (ε * 6) (ε * (-2)))) p +
          deriv phi3Potential
            (dressedOscillon 1 0 (twoQBall (ε * 6) (ε * (-2))) p)) =O[𝓝 (0 : ℝ)]
          fun ε ↦ ε ^ 4) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall ((0.05 : ℝ) * 6) ((0.05 : ℝ) * (-2))) p = 0) := by
  have hlam : (0.05 : ℝ) * 6 = 0.3 ∧ (0.05 : ℝ) * (-2) = -0.1 := by norm_num
  refine ⟨hlam, fun p ↦ twoOscillon_phi3_residual_isBigO (by norm_num) p, fun p ↦ ?_⟩
  rw [hlam.1, hlam.2]
  exact twoQBall_phi3_wave_left_benchmark.2.1 p

/-- $\phi^3$ spacetime-density oscillon benchmark (`compar4.pdf`, upper-right panel) for
`(c₁, c₂) = (5, -3)`, realizing `(λ₁, λ₂) = (0.25, -0.15)` at `ε = 0.05`: exact `O(ε ^ 4)` PDE
residual and global `csgResidual = 0` at `ε = 0.05`. -/
theorem twoOscillon_phi3_fig3_right_benchmark :
    ((0.05 : ℝ) * 5 = 0.25 ∧ (0.05 : ℝ) * (-3) = -0.15) ∧
      (∀ p : ℝ × ℝ,
        (fun ε ↦ waveOp (dressedOscillon 1 0 (twoQBall (ε * 5) (ε * (-3)))) p +
          deriv phi3Potential
            (dressedOscillon 1 0 (twoQBall (ε * 5) (ε * (-3))) p)) =O[𝓝 (0 : ℝ)]
          fun ε ↦ ε ^ 4) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall ((0.05 : ℝ) * 5) ((0.05 : ℝ) * (-3))) p = 0) := by
  have hlam : (0.05 : ℝ) * 5 = 0.25 ∧ (0.05 : ℝ) * (-3) = -0.15 := by norm_num
  refine ⟨hlam, fun p ↦ twoOscillon_phi3_residual_isBigO (by norm_num) p, fun p ↦ ?_⟩
  rw [hlam.1, hlam.2]
  exact twoQBall_phi3_wave_right_benchmark.2.1 p

/-- Double-well $\phi^4$ spacetime-density oscillon benchmark (`compar4.pdf`, lower-left panel)
for `(c₁, c₂) = (1, -3)`, realizing `(λ₁, λ₂) = (0.05, -0.15)` at `ε = 0.05`: exact `O(ε ^ 4)`
PDE residual and global `csgResidual = 0` at `ε = 0.05`. -/
theorem twoOscillon_doubleWellPhi4_fig3_left_benchmark :
    ((0.05 : ℝ) * 1 = 0.05 ∧ (0.05 : ℝ) * (-3) = -0.15) ∧
      (∀ p : ℝ × ℝ,
        (fun ε ↦ waveOp (dressedOscillon (3 / 2) (-1 / 2) (twoQBall (ε * 1) (ε * (-3)))) p +
          deriv doubleWellPhi4Potential
            (dressedOscillon (3 / 2) (-1 / 2) (twoQBall (ε * 1) (ε * (-3))) p)) =O[𝓝 (0 : ℝ)]
          fun ε ↦ ε ^ 4) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall ((0.05 : ℝ) * 1) ((0.05 : ℝ) * (-3))) p = 0) := by
  have hlam : (0.05 : ℝ) * 1 = 0.05 ∧ (0.05 : ℝ) * (-3) = -0.15 := by norm_num
  refine ⟨hlam, fun p ↦ twoOscillon_doubleWellPhi4_residual_isBigO (by norm_num) p, fun p ↦ ?_⟩
  rw [hlam.1, hlam.2]
  exact twoQBall_doubleWellPhi4_wave_left_benchmark.2.1 p

/-- Double-well $\phi^4$ spacetime-density oscillon benchmark (`compar4.pdf`, lower-right panel)
for `(c₁, c₂) = (2, -3)`, realizing `(λ₁, λ₂) = (0.1, -0.15)` at `ε = 0.05`: exact `O(ε ^ 4)`
PDE residual and global `csgResidual = 0` at `ε = 0.05`. -/
theorem twoOscillon_doubleWellPhi4_fig3_right_benchmark :
    ((0.05 : ℝ) * 2 = 0.1 ∧ (0.05 : ℝ) * (-3) = -0.15) ∧
      (∀ p : ℝ × ℝ,
        (fun ε ↦ waveOp (dressedOscillon (3 / 2) (-1 / 2) (twoQBall (ε * 2) (ε * (-3)))) p +
          deriv doubleWellPhi4Potential
            (dressedOscillon (3 / 2) (-1 / 2) (twoQBall (ε * 2) (ε * (-3))) p)) =O[𝓝 (0 : ℝ)]
          fun ε ↦ ε ^ 4) ∧
      (∀ p : ℝ × ℝ, csgResidual (twoQBall ((0.05 : ℝ) * 2) ((0.05 : ℝ) * (-3))) p = 0) := by
  have hlam : (0.05 : ℝ) * 2 = 0.1 ∧ (0.05 : ℝ) * (-3) = -0.15 := by norm_num
  refine ⟨hlam, fun p ↦ twoOscillon_doubleWellPhi4_residual_isBigO (by norm_num) p, fun p ↦ ?_⟩
  rw [hlam.1, hlam.2]
  exact twoQBall_doubleWellPhi4_wave_right_benchmark.2.1 p

end ModelsAndBenchmarks

end Papers.arxiv_2410_24109

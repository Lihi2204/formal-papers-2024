module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Viktor Mirjanić and Challenger Mishra, "Symbolic Approximations to Ricci-flat Metrics Via Extrinsic
Symmetries of Calabi-Yau Hypersurfaces", arXiv:2412.19778 (v1), https://arxiv.org/abs/2412.19778.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_19778.DeterminantAndWirtinger
public import Papers.arxiv_2412_19778.EquimodularMetrics
public import Papers.arxiv_2412_19778.FermatHypersurfaces
public import Papers.arxiv_2412_19778.FubiniStudyPullback
public import Papers.arxiv_2412_19778.PseudoOriginMetrics

/-!
# Non-Exactness of Constant-Multiple `c s₂` Metric Ansatz on the Fermat Torus

Formalization of the analytical refutation supporting Section 5 (`body.tex:521`) of Viktor
Mirjanić and Challenger Mishra, *"Symbolic Approximations to Ricci-flat Metrics Via Extrinsic
Symmetries of Calabi-Yau Hypersurfaces"* (`arXiv:2412.19778v1`):

## Source correspondence (`arXiv:2412.19778v1`)

- `not_torus_const_mul_s2_flat`: on the Fermat torus (`d = 1`, `n = 2`, `Q₂ = Z₀³ + Z₁³ + Z₂³`),
  no real constant `c` and Monge–Ampère normalization `κ` make `ι* (g_FS^{(π)} + ∂∂̄ (c s₂))`
  satisfy `det g = κ / ‖∂Q₂/∂Z₂(1, z)‖²` everywhere on the chart `Z₀ = 1`. Combining evaluations
  at the pseudo-origin `(0, -1)` and an equimodular point forces `c = 3 / (13 π)` and
  `κ / 9 = 5 / (13 π)`, which yields a strict contradiction at the symmetric real point
  `(-2^{-1/3}, -2^{-1/3})`.

## Formalization notes

`not_torus_const_mul_s2_flat` rigorously establishes the heuristic observation at
`body.tex:521` that no constant multiple of `s₂` produces an exact flat torus metric.
-/

public section
noncomputable section

open Filter Finset Function Matrix MvPolynomial Projectivization Set Topology
open scoped ComplexConjugate ComplexOrder ContDiff LinearAlgebra.Projectivization Manifold

namespace Papers.arxiv_2412_19778

private def hessReal {n : ℕ} (g : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) (a b : Fin n) : ℝ :=
  realPartDeriv (fun x ↦ realPartDeriv g x a) y b

private lemma secondFDeriv_comp_clm_zero_at {m n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (T : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ)) (hg : ContDiffAt ℝ 2 g (T 0)) (u v : Fin m) :
    hessReal (g ∘ T) 0 u v =
      ∑ a : Fin n, ∑ b : Fin n,
        (T (Pi.single u 1) a) * (T (Pi.single v 1) b) * hessReal g (T 0) a b := by
  have hg_ev : ∀ᶠ y in nhds (T 0), ContDiffAt ℝ 2 g y :=
    hg.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)
  have hx_ev : ∀ᶠ x in nhds (0 : Fin m → ℝ), ContDiffAt ℝ 2 g (T x) :=
    T.continuous.continuousAt.eventually hg_ev
  have hfun : (fun x ↦ realPartDeriv (g ∘ T) x u) =ᶠ[nhds (0 : Fin m → ℝ)]
      fun x ↦ ∑ a : Fin n, (T (Pi.single u 1) a) * realPartDeriv g (T x) a := by
    filter_upwards [hx_ev] with x hgx
    have hgx1 : DifferentiableAt ℝ g (T x) := hgx.differentiableAt (by simp)
    rw [realPartDeriv_def, fderiv_comp x hgx1 T.differentiableAt,
      ContinuousLinearMap.comp_apply, T.hasFDerivAt.fderiv]
    have hdecomp :
        T (Pi.single u 1) = ∑ a : Fin n, (T (Pi.single u 1) a) • Pi.single a (1 : ℝ) := by
      ext k
      rw [Finset.sum_apply, Finset.sum_eq_single k]
      · simp
      · intro a _ hak; simp [Pi.single_eq_of_ne hak.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← realPartDeriv_def]
  have hg_part (a : Fin n) : DifferentiableAt ℝ (fun y ↦ realPartDeriv g y a) (T 0) :=
    (contDiffAt_realPartDeriv (k := 1) hg a).differentiableAt (by simp)
  have hterm_fderiv (a : Fin n) :
      HasFDerivAt (fun x ↦ (T (Pi.single u 1) a) * realPartDeriv g (T x) a)
        ((T (Pi.single u 1) a) • ((fderiv ℝ (fun y ↦ realPartDeriv g y a) (T 0)).comp T)) 0 :=
    ((hg_part a).hasFDerivAt.comp 0 T.hasFDerivAt).const_mul (T (Pi.single u 1) a)
  have hsum_fderiv := HasFDerivAt.sum fun a (_ : a ∈ Finset.univ) ↦ hterm_fderiv a
  have hsum_eq : (fun x ↦ ∑ a : Fin n, (T (Pi.single u 1) a) * realPartDeriv g (T x) a) =
      ∑ a : Fin n, fun x ↦ (T (Pi.single u 1) a) * realPartDeriv g (T x) a := by
    ext x; simp
  rw [hessReal, realPartDeriv_congr_of_eventuallyEq hfun v, realPartDeriv_def, hsum_eq,
    hsum_fderiv.fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, map_zero, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hdecomp_v :
      T (Pi.single v 1) = ∑ b : Fin n, (T (Pi.single v 1) b) • Pi.single b (1 : ℝ) := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [Pi.single_eq_of_ne hbk.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  conv_lhs => rw [hdecomp_v]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← realPartDeriv_def]
  dsimp only [hessReal]
  ring

private lemma hessReal_comp_proj0 {h h' : ℝ → ℝ} {h'' : ℝ}
    (hh : ∀ s, HasDerivAt h (h' s) s) (hh' : HasDerivAt h' h'' 0) :
    hessReal (fun x : Fin 1 → ℝ ↦ h (x 0)) 0 0 0 = h'' := by
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  have h1 (x : Fin 1 → ℝ) : realPartDeriv (fun y : Fin 1 → ℝ ↦ h (y 0)) x 0 = h' (x 0) := by
    have hfd := (hh (p0 x)).hasFDerivAt.comp x p0.hasFDerivAt
    rw [realPartDeriv_def]
    change fderiv ℝ (h ∘ p0) x (Pi.single 0 1) = h' (x 0)
    rw [hfd.fderiv]
    simp [p0]
  have hfun : (fun x : Fin 1 → ℝ ↦ realPartDeriv (fun y : Fin 1 → ℝ ↦ h (y 0)) x 0) =
      fun x ↦ h' (x 0) := funext h1
  rw [hessReal, hfun, realPartDeriv_def]
  have hfd2 := hh'.hasFDerivAt.comp (0 : Fin 1 → ℝ) p0.hasFDerivAt
  change fderiv ℝ (h' ∘ p0) 0 (Pi.single 0 1) = h''
  rw [hfd2.fderiv]
  simp [p0]

private lemma contDiff_norm_sq_coord_2 (i : Fin 2) :
    ContDiff ℝ ∞ (fun w : Fin 2 → ℂ ↦ ‖w i‖ ^ 2) := by
  have heq : (fun w : Fin 2 → ℂ ↦ ‖w i‖ ^ 2) =
      fun w ↦ (Complex.reCLM (w i)) ^ 2 + (Complex.imCLM (w i)) ^ 2 := by
    ext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [heq]
  have hp : ContDiff ℝ ∞ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i) :=
    ContinuousLinearMap.contDiff _
  exact ((Complex.reCLM.contDiff.comp hp).pow 2).add ((Complex.imCLM.contDiff.comp hp).pow 2)

private lemma hasFDerivAt_norm_sq_coord_2 (z : Fin 2 → ℂ) (i : Fin 2) :
    HasFDerivAt (fun w : Fin 2 → ℂ ↦ ‖w i‖ ^ 2)
      ((2 * (z i).re) • (Complex.reCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i)) +
        (2 * (z i).im) • (Complex.imCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i))) z := by
  have heq : (fun w : Fin 2 → ℂ ↦ ‖w i‖ ^ 2) =
      fun w ↦ (Complex.reCLM (w i)) ^ 2 + (Complex.imCLM (w i)) ^ 2 := by
    ext w
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.reCLM_apply, Complex.imCLM_apply]
    ring
  rw [heq]
  let p_i := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) i
  have hre : HasFDerivAt (fun w : Fin 2 → ℂ ↦ Complex.reCLM (w i)) (Complex.reCLM.comp p_i) z :=
    Complex.reCLM.hasFDerivAt.comp z p_i.hasFDerivAt
  have him : HasFDerivAt (fun w : Fin 2 → ℂ ↦ Complex.imCLM (w i)) (Complex.imCLM.comp p_i) z :=
    Complex.imCLM.hasFDerivAt.comp z p_i.hasFDerivAt
  convert (hre.pow 2).add (him.pow 2) using 1
  ext v
  dsimp only [p_i]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  ring

private lemma wirtDel_norm_sq_coord_2 (z : Fin 2 → ℂ) (i a : Fin 2) :
    TauCeti.wirtDel (fun w : Fin 2 → ℂ ↦ ((‖w i‖ ^ 2 : ℝ) : ℂ)) z a =
      if a = i then starRingEnd ℂ (z i) else 0 := by
  rw [TauCeti.wirtDel_def,
    TauCeti.fderiv_ofReal_apply (hasFDerivAt_norm_sq_coord_2 z i).differentiableAt,
    TauCeti.fderiv_ofReal_apply (hasFDerivAt_norm_sq_coord_2 z i).differentiableAt,
    (hasFDerivAt_norm_sq_coord_2 z i).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, smul_eq_mul]
  by_cases hai : a = i
  · subst hai
    simp only [↓reduceIte, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add]
    apply Complex.ext <;> simp [Complex.mul_im]
  · simp [hai, Ne.symm hai]

private lemma wirtDelBar_norm_sq_coord_2 (z : Fin 2 → ℂ) (i b : Fin 2) :
    TauCeti.wirtDelBar (fun w : Fin 2 → ℂ ↦ ((‖w i‖ ^ 2 : ℝ) : ℂ)) z b =
      if b = i then z i else 0 := by
  rw [TauCeti.wirtDelBar_def,
    TauCeti.fderiv_ofReal_apply (hasFDerivAt_norm_sq_coord_2 z i).differentiableAt,
    TauCeti.fderiv_ofReal_apply (hasFDerivAt_norm_sq_coord_2 z i).differentiableAt,
    (hasFDerivAt_norm_sq_coord_2 z i).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.reCLM_apply, Complex.imCLM_apply,
    TauCeti.stdReVec_apply, TauCeti.stdImVec_apply, smul_eq_mul]
  by_cases hbi : b = i
  · subst hbi
    simp only [↓reduceIte, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, zero_add]
    apply Complex.ext <;> simp [Complex.mul_im]
  · simp [hbi, Ne.symm hbi]

private lemma wirtHessian_norm_sq_coord_2 (z : Fin 2 → ℂ) (i a b : Fin 2) :
    TauCeti.wirtDelBar
        (fun w : Fin 2 → ℂ ↦ TauCeti.wirtDel (fun u ↦ ((‖u i‖ ^ 2 : ℝ) : ℂ)) w a) z b =
      if a = i ∧ b = i then 1 else 0 := by
  have hev : (fun w : Fin 2 → ℂ ↦ TauCeti.wirtDel (fun u ↦ ((‖u i‖ ^ 2 : ℝ) : ℂ)) w a) =
      fun w ↦ if a = i then starRingEnd ℂ (w i) else 0 :=
    funext fun w ↦ wirtDel_norm_sq_coord_2 w i a
  rw [hev]
  by_cases hai : a = i
  · subst hai
    simp only [↓reduceIte]
    have hd : HasFDerivAt (fun w : Fin 2 → ℂ ↦ starRingEnd ℂ (w a))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) a)) z :=
      Complex.conjCLE.hasFDerivAt.comp z
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) a).hasFDerivAt
    rw [TauCeti.wirtDelBar_def, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, ContinuousLinearMap.proj_apply,
      TauCeti.stdReVec_apply, TauCeti.stdImVec_apply]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte, map_one, Complex.conj_I, smul_eq_mul]
      ring_nf; norm_num [Complex.I_sq]
    · simp [hba, Ne.symm hba]
  · simp [hai]

private def s2Real2 (y : Fin 2 → ℝ) : ℝ :=
  (1 + y 0 ^ 2 + y 1 ^ 2) / (1 + y 0 + y 1) ^ 2

private lemma contDiffAt_s2Real2 {y : Fin 2 → ℝ} (hy : 0 < 1 + y 0 + y 1) :
    ContDiffAt ℝ 2 s2Real2 y := by
  have hU : IsOpen {x : Fin 2 → ℝ | 0 < 1 + x 0 + x 1} :=
    isOpen_lt continuous_const
      ((continuous_const.add (continuous_apply 0)).add (continuous_apply 1))
  have hcd : ContDiffOn ℝ 2 s2Real2 {x : Fin 2 → ℝ | 0 < 1 + x 0 + x 1} := by
    refine ContDiffOn.div ?_ ?_ (fun x hx ↦ pow_ne_zero 2 (Set.mem_ofPred_eq.mp hx).ne')
    · exact ((contDiff_const.add ((contDiff_apply ℝ (fun _ ↦ ℝ) 0).pow 2)).add
        ((contDiff_apply ℝ (fun _ ↦ ℝ) 1).pow 2)).contDiffOn
    · exact (((contDiff_const.add (contDiff_apply ℝ (fun _ ↦ ℝ) 0)).add
        (contDiff_apply ℝ (fun _ ↦ ℝ) 1)).pow 2).contDiffOn
  exact hcd.contDiffAt (hU.mem_nhds hy)

private lemma contDiffAt_affineS2_2 (z : Fin 2 → ℂ) : ContDiffAt ℝ 2 (@affineS2 2) z := by
  have heq : (@affineS2 2) = fun w ↦ s2Real2 (fun k ↦ ‖w k‖ ^ 2) := by
    ext w
    simp only [affineS2_def, s2Real2, Fin.sum_univ_two]
    ring
  rw [heq]
  have hy : 0 < 1 + ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 := by positivity
  have hf : ContDiffAt ℝ 2 (fun w : Fin 2 → ℂ ↦ fun k : Fin 2 ↦ ‖w k‖ ^ 2) z :=
    ((contDiff_pi.mpr contDiff_norm_sq_coord_2).of_le (by simp)).contDiffAt
  exact (contDiffAt_s2Real2 hy).comp z hf

private lemma realPartDeriv_s2Real2_sym (r : ℝ) (a : Fin 2) :
    let y₀ : Fin 2 → ℝ := fun _ ↦ r ^ 2
    let τ : ℝ := 1 + 2 * r ^ 2
    realPartDeriv s2Real2 y₀ a = (2 * r ^ 2 - 2) / τ ^ 3 := by
  intro y₀ τ
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hcd := contDiffAt_s2Real2 (y := y₀) (by dsimp only [y₀]; linarith)
  have hline : HasDerivAt (fun t : ℝ ↦ y₀ + t • Pi.single a (1 : ℝ)) (Pi.single a 1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) y₀).fun_add
      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ)))
  have hd_line : HasDerivAt (fun t : ℝ ↦ s2Real2 (y₀ + t • Pi.single a 1))
      (realPartDeriv s2Real2 y₀ a) 0 := by
    rw [realPartDeriv_def]
    have hfd := (hcd.differentiableAt (by simp)).hasFDerivAt
    have hy₀_eq : y₀ = y₀ + (0 : ℝ) • Pi.single a (1 : ℝ) := by simp
    rw [hy₀_eq] at hfd
    have hcomp := hfd.comp_hasDerivAt 0 hline
    rw [← hy₀_eq] at hcomp
    exact hcomp
  have hexplicit :
      HasDerivAt (fun t : ℝ ↦ s2Real2 (y₀ + t • Pi.single a 1))
        ((2 * r ^ 2 - 2) / τ ^ 3) 0 := by
    have heq : (fun t : ℝ ↦ s2Real2 (y₀ + t • Pi.single a 1)) =
        fun t : ℝ ↦ (1 + (r ^ 2 + t) ^ 2 + r ^ 4) / (τ + t) ^ 2 := by
      ext t
      by_cases ha : a = 0
      · subst ha
        have h0 : (y₀ + t • (Pi.single 0 1 : Fin 2 → ℝ)) 0 = r ^ 2 + t := by
          dsimp only [y₀]; simp
        have h1 : (y₀ + t • (Pi.single 0 1 : Fin 2 → ℝ)) 1 = r ^ 2 := by
          dsimp only [y₀]; simp
        dsimp only [s2Real2, τ]
        rw [h0, h1]
        ring
      · have ha1 : a = 1 :=
          Fin.ext (by have := a.isLt; have h0 : a.val ≠ 0 := fun h ↦ ha (Fin.ext h); omega)
        subst ha1
        have h0 : (y₀ + t • (Pi.single 1 1 : Fin 2 → ℝ)) 0 = r ^ 2 := by
          dsimp only [y₀]; simp
        have h1 : (y₀ + t • (Pi.single 1 1 : Fin 2 → ℝ)) 1 = r ^ 2 + t := by
          dsimp only [y₀]; simp
        dsimp only [s2Real2, τ]
        rw [h0, h1]
        ring
    rw [heq]
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 + (r ^ 2 + t) ^ 2 + r ^ 4) (2 * r ^ 2) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ r ^ 2 + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (r ^ 2)).fun_add (hasDerivAt_id 0)
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (h1.fun_pow 2)).fun_add
        (hasDerivAt_const (0 : ℝ) (r ^ 4))
    have hden : HasDerivAt (fun t : ℝ ↦ (τ + t) ^ 2) (2 * τ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ τ + t) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) τ).fun_add (hasDerivAt_id 0)
      simpa using h1.fun_pow 2
    have hq := hnum.div hden (by simp [hτ_pos.ne'])
    convert hq using 1
    dsimp only [τ]
    field_simp [hτ_pos.ne']
    ring
  exact hd_line.unique hexplicit

private lemma hessReal_s2Real2_diff (r : ℝ) :
    let y₀ : Fin 2 → ℝ := fun _ ↦ r ^ 2
    let τ : ℝ := 1 + 2 * r ^ 2
    hessReal s2Real2 y₀ 0 0 - hessReal s2Real2 y₀ 0 1 -
      hessReal s2Real2 y₀ 1 0 + hessReal s2Real2 y₀ 1 1 = 4 / τ ^ 2 := by
  intro y₀ τ
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  let p0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
  let vdir : Fin 2 → ℝ := ![1, -1]
  let T : (Fin 1 → ℝ) →L[ℝ] (Fin 2 → ℝ) := p0.smulRight vdir
  let Ladd : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun v ↦ y₀ + v
  let gShift : (Fin 2 → ℝ) → ℝ := fun v ↦ s2Real2 (y₀ + v)
  have hLadd_cd : ContDiff ℝ 2 Ladd := contDiff_const.add contDiff_id
  have hs2_cd : ContDiffAt ℝ 2 s2Real2 y₀ := contDiffAt_s2Real2 (by dsimp only [y₀]; positivity)
  have hgShift_cd : ContDiffAt ℝ 2 gShift (T 0) := by
    rw [map_zero]
    change ContDiffAt ℝ 2 (s2Real2 ∘ Ladd) 0
    exact (by simpa [Ladd] using hs2_cd : ContDiffAt ℝ 2 s2Real2 (Ladd 0)).comp 0
      hLadd_cd.contDiffAt
  have h2 := secondFDeriv_comp_clm_zero_at T hgShift_cd 0 0
  rw [map_zero] at h2
  have hg_comp : gShift ∘ T = fun x : Fin 1 → ℝ ↦ (1 + 2 * r ^ 4 + 2 * (x 0) ^ 2) / τ ^ 2 := by
    ext x
    have hTx0 : T x 0 = x 0 := by simp [T, p0, vdir]
    have hTx1 : T x 1 = -(x 0) := by simp [T, p0, vdir]
    dsimp only [Function.comp_apply, gShift, s2Real2, y₀, τ]
    simp only [Pi.add_apply]
    rw [hTx0, hTx1]
    ring
  let h : ℝ → ℝ := fun s ↦ (1 + 2 * r ^ 4 + 2 * s ^ 2) / τ ^ 2
  let h' : ℝ → ℝ := fun s ↦ 4 * s / τ ^ 2
  have hh (s : ℝ) : HasDerivAt h (h' s) s := by
    have hnum : HasDerivAt (fun t : ℝ ↦ 1 + 2 * r ^ 4 + 2 * t ^ 2) (4 * s) s := by
      have hsq := ((hasDerivAt_id' s).fun_pow 2).const_mul (2 : ℝ)
      have hadd := (hasDerivAt_const s (1 + 2 * r ^ 4)).fun_add hsq
      convert hadd using 1
      ring
    simpa [h, h'] using hnum.div_const (τ ^ 2)
  have hh' : HasDerivAt h' (4 / τ ^ 2) 0 := by
    dsimp only [h']
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (4 : ℝ)).div_const (τ ^ 2) using 1
    ring
  have hcomp_val : hessReal (gShift ∘ T) 0 0 0 = 4 / τ ^ 2 := by
    rw [hg_comp]
    exact hessReal_comp_proj0 hh hh'
  have hT_single : T (Pi.single 0 1) = vdir := by
    ext k; fin_cases k <;> simp [T, p0, vdir]
  rw [hcomp_val, hT_single, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at h2
  simp only [vdir, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have hU : IsOpen {v : Fin 2 → ℝ | 0 < 1 + (y₀ 0 + v 0) + (y₀ 1 + v 1)} :=
    isOpen_lt continuous_const
      ((continuous_const.add (continuous_const.add (continuous_apply 0))).add
        (continuous_const.add (continuous_apply 1)))
  have h0_mem : (0 : Fin 2 → ℝ) ∈ {v : Fin 2 → ℝ | 0 < 1 + (y₀ 0 + v 0) + (y₀ 1 + v 1)} := by
    change 0 < 1 + (y₀ 0 + 0) + (y₀ 1 + 0)
    dsimp only [y₀]
    positivity
  have hreal_eq (a : Fin 2) :
      (fun v ↦ realPartDeriv gShift v a) =ᶠ[nhds (0 : Fin 2 → ℝ)]
        fun v ↦ realPartDeriv s2Real2 (y₀ + v) a := by
    filter_upwards [hU.mem_nhds h0_mem] with v hv
    have hfd_s2 := ((contDiffAt_s2Real2 (y := y₀ + v) hv).differentiableAt (by simp)).hasFDerivAt
    have hfd_add : HasFDerivAt Ladd (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) v := by
      have h : HasFDerivAt Ladd (0 + ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) v :=
        (hasFDerivAt_const y₀ v).fun_add (hasFDerivAt_id v)
      rwa [zero_add] at h
    have hcomp := hfd_s2.comp v hfd_add
    rw [realPartDeriv_def, realPartDeriv_def]
    change fderiv ℝ (s2Real2 ∘ HAdd.hAdd y₀) v (Pi.single a 1) = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_id]
  have hhess_eq (a b : Fin 2) : hessReal gShift 0 a b = hessReal s2Real2 y₀ a b := by
    rw [hessReal, realPartDeriv_congr_of_eventuallyEq (hreal_eq a) b]
    have hfd_s2 := ((contDiffAt_realPartDeriv (k := 1) hs2_cd a).differentiableAt
      (by simp)).hasFDerivAt
    have hfd_add : HasFDerivAt Ladd (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) (0 : Fin 2 → ℝ) := by
      have h : HasFDerivAt Ladd (0 + ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) (0 : Fin 2 → ℝ) :=
        (hasFDerivAt_const y₀ (0 : Fin 2 → ℝ)).fun_add (hasFDerivAt_id (0 : Fin 2 → ℝ))
      rwa [zero_add] at h
    have hfd_s2' : HasFDerivAt (fun v ↦ realPartDeriv s2Real2 v a)
        (fderiv ℝ (fun v ↦ realPartDeriv s2Real2 v a) (Ladd 0)) (Ladd 0) := by
      simpa [Ladd] using hfd_s2
    have hcomp := hfd_s2'.comp (0 : Fin 2 → ℝ) hfd_add
    change fderiv ℝ ((fun v ↦ realPartDeriv s2Real2 v a) ∘ Ladd) 0 (Pi.single b 1) =
      hessReal s2Real2 y₀ a b
    rw [hcomp.fderiv, ContinuousLinearMap.comp_id, show Ladd 0 = y₀ by simp [Ladd]]
    rfl
  rw [hhess_eq 0 0, hhess_eq 0 1, hhess_eq 1 0, hhess_eq 1 1] at h2
  linarith

private lemma pderiv_fermatPoly_2 (j : Fin 3) :
    MvPolynomial.pderiv j (fermatPoly 2) =
      MvPolynomial.C (3 : ℂ) * MvPolynomial.X j ^ 2 := by
  classical
  rw [fermatPoly_def, map_sum, Finset.sum_eq_single j]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]
    rw [show MvPolynomial.C (3 : ℂ) = (3 : MvPolynomial (Fin 3) ℂ) from map_ofNat _ 3]
    simp
  · intro i _ hij
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_of_ne hij]; simp
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma det_pullback_two (M : Matrix (Fin 2) (Fin 2) ℂ) (J : Matrix (Fin 1) (Fin 2) ℂ)
    (hJ0 : J 0 0 = 1) (hJ1 : J 0 1 = -1) :
    (J * M * Jᴴ).det = M 0 0 - M 0 1 - M 1 0 + M 1 1 := by
  rw [Matrix.det_fin_one]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hJ0, hJ1,
    star_one, star_neg]
  ring

/-- Refutation of the heuristic potential `c s₂` on the Fermat torus (`d = 1`, `n = 2`): no real
constant `c : ℝ` and normalization `κ : ℝ` make `g = ι* (g_FS^{(π)} + ∂∂̄ (c s₂))` satisfy the
Monge–Ampère equation `det g = κ / ‖∂Q₂/∂Z₂(1, z)‖²` everywhere on the chart `Z₀ = 1`. -/
theorem not_torus_const_mul_s2_flat :
    ¬ ∃ c κ : ℝ, ∀ z : Fin 2 → ℂ,
      MvPolynomial.eval (Fin.cons 1 z) (fermatPoly 2) = 0 →
      MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv (Fin.last 1).succ (fermatPoly 2)) ≠ 0 →
      let grad := fun k : Fin 2 ↦
        MvPolynomial.eval (Fin.cons 1 z) (MvPolynomial.pderiv k.succ (fermatPoly 2))
      let J := hypersurfacePullbackJacobian grad
      let g := J * (normalizedFubiniStudyMatrix z +
        wirtHessian (fun u ↦ c * affineS2 u) z) * Jᴴ
      g.det.re = κ / ‖MvPolynomial.eval (Fin.cons 1 z)
        (MvPolynomial.pderiv (Fin.last 1).succ (fermatPoly 2))‖ ^ 2 := by
  rintro ⟨c, κ, hflat⟩
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  -- Evaluation 1: pseudo-origin z₀ = (0, -1)
  have eq1 : 1 / (2 * Real.pi) - c / 2 = κ / 9 := by
    let z0 := affinePseudoOriginVec 1 (-1)
    have hZ0 : MvPolynomial.eval (Fin.cons 1 z0) (fermatPoly 2) = 0 :=
      eval_cons_affinePseudoOriginVec_fermatPoly (d := 1) (by norm_num : (-1 : ℂ) ^ (1 + 2) = -1)
    have hgrad0 : MvPolynomial.eval (Fin.cons 1 z0)
        (MvPolynomial.pderiv (Fin.last 1).succ (fermatPoly 2)) ≠ 0 := by
      rw [pderiv_fermatPoly_2, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
        Fin.cons_succ]
      change (3 : ℂ) * (affinePseudoOriginVec 1 (-1) (Fin.last 1)) ^ 2 ≠ 0
      rw [affinePseudoOriginVec_last]
      norm_num
    have hma0 := hflat z0 hZ0 hgrad0
    have hfs0 := pullback_normalizedFubiniStudyMatrix_affinePseudoOriginVec (d := 1) (by omega)
      (by norm_num : (-1 : ℂ) ^ (1 + 2) = -1)
    have hs2_0 := pullback_wirtHessian_affineS2_pseudoOrigin (d := 1) (by omega)
      (by norm_num : (-1 : ℂ) ^ (1 + 2) = -1)
    have hden0 : ‖MvPolynomial.eval (Fin.cons 1 z0)
        (MvPolynomial.pderiv (Fin.last 1).succ (fermatPoly 2))‖ ^ 2 = 9 := by
      have h := pderiv_last_affinePseudoOriginVec_norm_sq (d := 1)
        (by norm_num : (-1 : ℂ) ^ (1 + 2) = -1)
      dsimp only [z0]
      rw [h]
      norm_num
    have hw_mul : wirtHessian (fun u ↦ c * affineS2 u) z0 = (c : ℂ) • wirtHessian affineS2 z0 :=
      wirtHessian_const_mul c (contDiffAt_affineS2_2 z0)
    set grad0 := fun k : Fin 2 ↦
      MvPolynomial.eval (Fin.cons 1 z0) (MvPolynomial.pderiv k.succ (fermatPoly 2))
    set J0 := hypersurfacePullbackJacobian grad0
    have hg0 : J0 * (normalizedFubiniStudyMatrix z0 + wirtHessian (fun u ↦ c * affineS2 u) z0) *
        J0ᴴ = ((1 / (2 * Real.pi) - c / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [hw_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      change J0 * normalizedFubiniStudyMatrix z0 * J0ᴴ +
          (c : ℂ) • (J0 * wirtHessian affineS2 z0 * J0ᴴ) = _
      rw [hfs0, hs2_0, smul_smul, ← add_smul]
      congr 1
      push_cast
      ring
    change (J0 * (normalizedFubiniStudyMatrix z0 + wirtHessian (fun u ↦ c * affineS2 u) z0) *
        J0ᴴ).det.re = κ / ‖MvPolynomial.eval (Fin.cons 1 z0)
      (MvPolynomial.pderiv (Fin.last 1).succ (fermatPoly 2))‖ ^ 2 at hma0
    rw [hg0, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one,
      Complex.ofReal_re, hden0] at hma0
    exact hma0
  -- Evaluation 2: equimodular point z_eq
  have eq2 : (1 + (2 / 3) * Real.pi * c) / (3 * Real.pi) = κ / 9 := by
    obtain ⟨hopen, hnorm⟩ :=
      equimodular_chart_norm_eq_one (equimodularPoint_isEquimodular 2 (by omega))
    let z_eq := Projectivization.affineChart (0 : Fin 3) (equimodularPoint 2)
    have hZ_eq : MvPolynomial.eval (Fin.cons 1 z_eq) (fermatPoly 2) = 0 := by
      have hmem := (equimodularPoint_isEquimodular 2 (by omega)).1
      rw [mem_fermatHypersurface_affineChart_zero_iff 2 hopen] at hmem
      rw [eval_fermatPoly, Fin.sum_univ_succ, Fin.cons_zero, one_pow]
      simpa only [Fin.cons_succ] using hmem
    have hden_eq : ‖MvPolynomial.eval (Fin.cons 1 z_eq)
        (MvPolynomial.pderiv (Fin.last 1).succ (fermatPoly 2))‖ ^ 2 = 9 := by
      rw [pderiv_fermatPoly_2, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
        Fin.cons_succ, norm_mul, norm_pow, hnorm (Fin.last 1), one_pow, mul_one]
      norm_num
    have hgrad_eq : MvPolynomial.eval (Fin.cons 1 z_eq)
        (MvPolynomial.pderiv (Fin.last 1).succ (fermatPoly 2)) ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at hden_eq
      norm_num at hden_eq
    have hma_eq := hflat z_eq hZ_eq hgrad_eq
    obtain ⟨_, hw_ps⟩ := wirtHessian_projPowerSum_equimodular (d := 1) (by omega)
    have hw_s2 : wirtHessian affineS2 z_eq = ((2 / 3 : ℝ) : ℂ) • rawFubiniStudyMatrix z_eq := by
      let φS : C^∞⟮𝓘(ℝ, Fin (1 + 1) → ℂ), ℙ ℂ (Fin (1 + 1 + 1) → ℂ); 𝓘(ℝ, ℝ), ℝ⟯ :=
        ⟨projPowerSum (1 + 1) (1 + 1), contMDiff_projPowerSum (1 + 1) (1 + 1)⟩
      have heq :
          (fun u : Fin 2 → ℂ ↦
            φS ((Projectivization.affineChart (0 : Fin (1 + 1 + 1))).symm u)) =
            affineS2 := by
        ext u
        change projPowerSum 2 2 ((Projectivization.affineChart (0 : Fin 3)).symm u) = affineS2 u
        rw [Projectivization.affineChart_symm_apply, projPowerSum_mk, affineS2_def,
          Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [Fin.insertNth_zero, cast_eq]
        have h0 : Fin.cons (α := fun _ ↦ ℂ) 1 u 0 = 1 := rfl
        have h1 : Fin.cons (α := fun _ ↦ ℂ) 1 u 1 = u 0 := rfl
        have h2 : Fin.cons (α := fun _ ↦ ℂ) 1 u 2 = u 1 := rfl
        simp_rw [h0, h1, h2, norm_one]
        ring
      have hw := hw_ps z_eq hnorm
      have hc₀_val :
          ((((1 + 1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) / ((1 + 1 + 1 : ℕ) : ℝ) ^ 1 : ℝ) : ℂ) =
            ((2 / 3 : ℝ) : ℂ) := by
        norm_num
      change wirtHessian (fun u : Fin 2 → ℂ ↦
        φS ((Projectivization.affineChart (0 : Fin (1 + 1 + 1))).symm u)) z_eq = _ at hw
      rw [heq, hc₀_val] at hw
      exact hw
    have hraw_eq :
        rawFubiniStudyMatrix z_eq = (Real.pi : ℂ) • normalizedFubiniStudyMatrix z_eq := by
      ext i j
      simp only [normalizedFubiniStudyMatrix_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [Complex.ofReal_ne_zero.mpr hpi_ne]
    have hw_mul : wirtHessian (fun u ↦ c * affineS2 u) z_eq =
        (c : ℂ) • wirtHessian affineS2 z_eq :=
      wirtHessian_const_mul c (contDiffAt_affineS2_2 z_eq)
    have hfs_det := equimodular_pullback_fs_det z_eq hnorm hZ_eq
    set grad_eq := fun k : Fin 2 ↦
      MvPolynomial.eval (Fin.cons 1 z_eq) (MvPolynomial.pderiv k.succ (fermatPoly 2))
    set J_eq := hypersurfacePullbackJacobian grad_eq
    have hg_eq : J_eq * (normalizedFubiniStudyMatrix z_eq +
        wirtHessian (fun u ↦ c * affineS2 u) z_eq) * J_eqᴴ =
        ((1 + (2 / 3) * Real.pi * c : ℝ) : ℂ) •
          (J_eq * normalizedFubiniStudyMatrix z_eq * J_eqᴴ) := by
      have hsum : normalizedFubiniStudyMatrix z_eq + wirtHessian (fun u ↦ c * affineS2 u) z_eq =
          ((1 + (2 / 3) * Real.pi * c : ℝ) : ℂ) • normalizedFubiniStudyMatrix z_eq := by
        rw [hw_mul, hw_s2, hraw_eq, smul_smul, smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [hsum, Matrix.mul_smul, Matrix.smul_mul]
    change (J_eq * (normalizedFubiniStudyMatrix z_eq +
        wirtHessian (fun u ↦ c * affineS2 u) z_eq) * J_eqᴴ).det.re =
      κ / ‖MvPolynomial.eval (Fin.cons 1 z_eq)
        (MvPolynomial.pderiv (Fin.last 1).succ (fermatPoly 2))‖ ^ 2 at hma_eq
    rw [hg_eq, Matrix.det_smul, Fintype.card_fin, pow_one, hfs_det, pow_one] at hma_eq
    have hcast :
        (((1 + (2 / 3) * Real.pi * c : ℝ) : ℂ) *
            ((((((1 + 1 + 1 : ℕ) : ℝ) * Real.pi) : ℂ)⁻¹))) =
          (((1 + (2 / 3) * Real.pi * c) / (3 * Real.pi) : ℝ) : ℂ) := by
      push_cast
      rw [div_eq_mul_inv]
      ring
    rw [hcast, Complex.ofReal_re, hden_eq] at hma_eq
    exact hma_eq
  -- Solve for c and κ / 9
  have hc_val : c = 3 / (13 * Real.pi) := by
    have h1 : 1 / (2 * Real.pi) - c / 2 = (1 + (2 / 3) * Real.pi * c) / (3 * Real.pi) :=
      eq1.trans eq2.symm
    field_simp [hpi_ne] at h1 ⊢
    linarith
  have hκ_val : κ / 9 = 5 / (13 * Real.pi) := by
    rw [hc_val] at eq1
    field_simp [hpi_ne] at eq1 ⊢
    linarith
  -- Evaluation 3: symmetric real point z_sym = (-r, -r) with r = 2^{-1/3}
  let r : ℝ := (1 / 2 : ℝ) ^ (1 / 3 : ℝ)
  have hr_pos : 0 < r := by positivity
  have hr_cube : r ^ 3 = 1 / 2 := by
    rw [← Real.rpow_natCast r 3]
    dsimp only [r]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  let z_sym : Fin 2 → ℂ := fun _ ↦ ((-r : ℝ) : ℂ)
  have hZ_sym : MvPolynomial.eval (Fin.cons 1 z_sym) (fermatPoly 2) = 0 := by
    rw [eval_fermatPoly, Fin.sum_univ_three]
    change (1 : ℂ) ^ 3 + (z_sym 0) ^ 3 + (z_sym 1) ^ 3 = 0
    have hpow : (-r) ^ 3 = -(1 / 2 : ℝ) := by rw [neg_pow, hr_cube]; norm_num
    have hre : (1 : ℝ) + (-r) ^ 3 + (-r) ^ 3 = 0 := by linarith
    calc (1 : ℂ) ^ 3 + (z_sym 0) ^ 3 + (z_sym 1) ^ 3
        = ((1 + (-r) ^ 3 + (-r) ^ 3 : ℝ) : ℂ) := by dsimp only [z_sym]; push_cast; ring
      _ = 0 := by rw [hre, Complex.ofReal_zero]
  have hgrad_sym_val (k : Fin 2) :
      MvPolynomial.eval (Fin.cons 1 z_sym) (MvPolynomial.pderiv k.succ (fermatPoly 2)) =
        ((3 * r ^ 2 : ℝ) : ℂ) := by
    rw [pderiv_fermatPoly_2, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X,
      Fin.cons_succ]
    dsimp only [z_sym]
    push_cast
    ring
  have hgrad_sym_ne : MvPolynomial.eval (Fin.cons 1 z_sym)
      (MvPolynomial.pderiv (Fin.last 1).succ (fermatPoly 2)) ≠ 0 := by
    rw [hgrad_sym_val]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hma_sym := hflat z_sym hZ_sym hgrad_sym_ne
  let τ : ℝ := 1 + 2 * r ^ 2
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  let grad_sym := fun k : Fin 2 ↦
    MvPolynomial.eval (Fin.cons 1 z_sym) (MvPolynomial.pderiv k.succ (fermatPoly 2))
  let J_sym := hypersurfacePullbackJacobian grad_sym
  have hJ0 : J_sym 0 0 = 1 := hypersurfacePullbackJacobian_apply_castSucc grad_sym 0 0
  have hJ1 : J_sym 0 1 = -1 := by
    change hypersurfacePullbackJacobian grad_sym 0 (Fin.last 1) = -1
    rw [hypersurfacePullbackJacobian_apply_last]
    have h01 : grad_sym (Fin.castSucc 0) = grad_sym (Fin.last 1) := by
      dsimp only [grad_sym]
      rw [hgrad_sym_val, hgrad_sym_val]
    have hne : grad_sym (Fin.last 1) ≠ 0 := hgrad_sym_ne
    rw [h01, neg_div, div_self hne]
  have hr2_sym : TauCeti.fsR2 z_sym = τ := by
    rw [TauCeti.fsR2_def, Fin.sum_univ_two]
    simp only [z_sym, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    dsimp only [τ]
    ring
  have hfs_pull :
      (J_sym * normalizedFubiniStudyMatrix z_sym * J_symᴴ).det =
        ((2 / (Real.pi * τ) : ℝ) : ℂ) := by
    rw [det_pullback_two _ J_sym hJ0 hJ1]
    have hzz (a b : Fin 2) : star (z_sym a) * z_sym b = ((r ^ 2 : ℝ) : ℂ) := by
      simp only [z_sym, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1; ring
    have hentry (a b : Fin 2) :
        normalizedFubiniStudyMatrix z_sym a b =
          ((((if a = b then 1 / τ else 0) - r ^ 2 / τ ^ 2) / Real.pi : ℝ) : ℂ) := by
      simp only [normalizedFubiniStudyMatrix_apply, rawFubiniStudyMatrix_apply, hr2_sym, hzz]
      split_ifs <;> push_cast <;> ring
    rw [hentry 0 0, hentry 0 1, hentry 1 0, hentry 1 1]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_add]
    congr 1
    dsimp only [τ]
    field_simp [hpi_ne, hτ_pos.ne']
    ring
  have hs2_pull :
      (J_sym * wirtHessian affineS2 z_sym * J_symᴴ).det =
        ((4 * (2 * r ^ 4 + 2 * r ^ 2 - 1) / τ ^ 3 : ℝ) : ℂ) := by
    rw [det_pullback_two _ J_sym hJ0 hJ1]
    have heq : (fun u : Fin 2 → ℂ ↦ (affineS2 u : ℂ)) =
        fun u ↦ (s2Real2 (fun k ↦ ‖u k‖ ^ 2) : ℂ) := by
      ext u
      simp only [affineS2_def, s2Real2, Fin.sum_univ_two, Complex.ofReal_inj]
      ring
    let y₀ : Fin 2 → ℝ := fun _ ↦ r ^ 2
    have hfz : (fun k : Fin 2 ↦ ‖z_sym k‖ ^ 2) = y₀ := by
      ext k; simp [z_sym, y₀]
    have hf_cd : ContDiffAt ℝ 2 (fun u : Fin 2 → ℂ ↦ fun k : Fin 2 ↦ ‖u k‖ ^ 2) z_sym :=
      ((contDiff_pi.mpr contDiff_norm_sq_coord_2).of_le (by simp)).contDiffAt
    have hg_cd : ContDiffAt ℝ 2 s2Real2 (fun k : Fin 2 ↦ ‖z_sym k‖ ^ 2) := by
      rw [hfz]
      exact contDiffAt_s2Real2 (by dsimp only [y₀]; positivity)
    have hmentry (a b : Fin 2) :
        wirtHessian affineS2 z_sym a b =
          (hessReal s2Real2 y₀ a b : ℂ) * ((r ^ 2 : ℝ) : ℂ) +
            (if a = b then (realPartDeriv s2Real2 y₀ a : ℂ) else 0) := by
      rw [wirtHessian_apply, heq, wirtDelBar_wirtDel_comp_ofReal hf_cd hg_cd a b, hfz]
      have hterm1 :
          (∑ k : Fin 2, ∑ l : Fin 2,
              (realPartDeriv (fun y ↦ realPartDeriv s2Real2 y k) y₀ l : ℂ) *
                TauCeti.wirtDel (fun w ↦ ((‖w k‖ ^ 2 : ℝ) : ℂ)) z_sym a *
                TauCeti.wirtDelBar (fun w ↦ ((‖w l‖ ^ 2 : ℝ) : ℂ)) z_sym b) =
            (hessReal s2Real2 y₀ a b : ℂ) * ((r ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · rw [wirtDel_norm_sq_coord_2, wirtDelBar_norm_sq_coord_2]
            simp only [↓reduceIte, z_sym, Complex.conj_ofReal, ← Complex.ofReal_mul]
            congr 1
            dsimp only [hessReal]
            ring
          · intro l _ hlb
            rw [wirtDelBar_norm_sq_coord_2, ite_eq_right hlb.symm, mul_zero]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro k _ hka
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [wirtDel_norm_sq_coord_2, ite_eq_right hka.symm, mul_zero, zero_mul]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hterm2 :
          (∑ k : Fin 2, (realPartDeriv s2Real2 y₀ k : ℂ) *
              TauCeti.wirtDelBar
                (fun w ↦ TauCeti.wirtDel (fun u ↦ ((‖u k‖ ^ 2 : ℝ) : ℂ)) w a) z_sym b) =
            (if a = b then (realPartDeriv s2Real2 y₀ a : ℂ) else 0) := by
        by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a]
          · rw [wirtHessian_norm_sq_coord_2]; simp
          · intro k _ hka
            rw [wirtHessian_norm_sq_coord_2]; simp [Ne.symm hka]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · simp only [hab, ↓reduceIte]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [wirtHessian_norm_sq_coord_2]
          split_ifs with hk
          · exact absurd (hk.1.trans hk.2.symm) hab
          · simp
      rw [hterm1, hterm2]
    rw [hmentry 0 0, hmentry 0 1, hmentry 1 0, hmentry 1 1]
    simp only [↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      add_zero]
    have hdiff := hessReal_s2Real2_diff r
    have hd0 := realPartDeriv_s2Real2_sym r 0
    have hd1 := realPartDeriv_s2Real2_sym r 1
    change hessReal s2Real2 y₀ 0 0 - hessReal s2Real2 y₀ 0 1 -
      hessReal s2Real2 y₀ 1 0 + hessReal s2Real2 y₀ 1 1 = 4 / τ ^ 2 at hdiff
    change realPartDeriv s2Real2 y₀ 0 = (2 * r ^ 2 - 2) / τ ^ 3 at hd0
    change realPartDeriv s2Real2 y₀ 1 = (2 * r ^ 2 - 2) / τ ^ 3 at hd1
    have hsum :
        (hessReal s2Real2 y₀ 0 0 - hessReal s2Real2 y₀ 0 1 -
            hessReal s2Real2 y₀ 1 0 + hessReal s2Real2 y₀ 1 1) * r ^ 2 +
          realPartDeriv s2Real2 y₀ 0 + realPartDeriv s2Real2 y₀ 1 =
          4 * (2 * r ^ 4 + 2 * r ^ 2 - 1) / τ ^ 3 := by
      rw [hdiff, hd0, hd1]
      dsimp only [τ]
      field_simp [hτ_pos.ne']
      ring
    rw [← hsum]
    push_cast
    ring
  have hw_mul : wirtHessian (fun u ↦ c * affineS2 u) z_sym =
      (c : ℂ) • wirtHessian affineS2 z_sym :=
    wirtHessian_const_mul c (contDiffAt_affineS2_2 z_sym)
  have hlhs_sym :
      (J_sym * (normalizedFubiniStudyMatrix z_sym + wirtHessian (fun u ↦ c * affineS2 u) z_sym) *
          J_symᴴ).det.re =
        2 / (Real.pi * τ) + c * (4 * (2 * r ^ 4 + 2 * r ^ 2 - 1) / τ ^ 3) := by
    rw [hw_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.det_fin_one]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re]
    rw [← Matrix.det_fin_one (J_sym * normalizedFubiniStudyMatrix z_sym * J_symᴴ),
      ← Matrix.det_fin_one (J_sym * wirtHessian affineS2 z_sym * J_symᴴ),
      hfs_pull, hs2_pull, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]
  have hrhs_sym :
      ‖MvPolynomial.eval (Fin.cons 1 z_sym)
          (MvPolynomial.pderiv (Fin.last 1).succ (fermatPoly 2))‖ ^ 2 = 9 * r ^ 4 := by
    rw [hgrad_sym_val, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    ring
  change (J_sym * (normalizedFubiniStudyMatrix z_sym +
      wirtHessian (fun u ↦ c * affineS2 u) z_sym) * J_symᴴ).det.re =
    κ / ‖MvPolynomial.eval (Fin.cons 1 z_sym)
      (MvPolynomial.pderiv (Fin.last 1).succ (fermatPoly 2))‖ ^ 2 at hma_sym
  rw [hlhs_sym, hrhs_sym] at hma_sym
  have hma_sym' : 2 / (Real.pi * τ) + c * (4 * (2 * r ^ 4 + 2 * r ^ 2 - 1) / τ ^ 3) =
      (κ / 9) / r ^ 4 := by
    rw [hma_sym]
    ring
  rw [hc_val, hκ_val] at hma_sym'
  have hr4_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr_pos.ne'
  field_simp [hpi_ne, hτ_pos.ne', hr4_ne] at hma_sym'
  have hr6 : r ^ 6 = 1 / 4 := by
    calc r ^ 6 = (r ^ 3) ^ 2 := by ring
      _ = (1 / 2 : ℝ) ^ 2 := by rw [hr_cube]
      _ = 1 / 4 := by norm_num
  have hr8 : r ^ 8 = r ^ 2 / 4 := by
    calc r ^ 8 = r ^ 6 * r ^ 2 := by ring
      _ = (1 / 4) * r ^ 2 := by rw [hr6]
      _ = r ^ 2 / 4 := by ring
  have hpoly : 17 + 2 * r ^ 2 - 46 * r ^ 4 = 0 := by
    have hτ2 : τ ^ 2 = 1 + 4 * r ^ 2 + 4 * r ^ 4 := by dsimp only [τ]; ring
    have hτ3 : τ ^ 3 = 1 + 6 * r ^ 2 + 12 * r ^ 4 + 8 * r ^ 6 := by dsimp only [τ]; ring
    rw [hτ2, hτ3] at hma_sym'
    have hlin : (26 * r ^ 4 * (1 + 4 * r ^ 2 + 4 * r ^ 4) +
        12 * r ^ 4 * (2 * r ^ 4 + 2 * r ^ 2 - 1)) -
        5 * (1 + 6 * r ^ 2 + 12 * r ^ 4 + 8 * r ^ 6) = 0 := by linarith
    have hred : 128 * r ^ 8 + 88 * r ^ 6 - 46 * r ^ 4 - 30 * r ^ 2 - 5 = 0 := by
      linear_combination hlin
    rw [hr6, hr8] at hred
    linarith
  have hbound_eq : 17 * r ^ 2 + 2 * r ^ 4 = 23 / 2 := by
    have h1 := congrArg (· * r ^ 2) hpoly
    simp only [zero_mul] at h1
    have h2 : 17 * r ^ 2 + 2 * r ^ 4 - 46 * r ^ 6 = 0 := by linarith
    rw [hr6] at h2
    linarith
  have ha_lt : (6299 / 10000 : ℝ) < r ^ 2 := by
    have hpow : (6299 / 10000 : ℝ) ^ 3 < (r ^ 2) ^ 3 := by
      have hr2_cube : (r ^ 2) ^ 3 = 1 / 4 := by rw [show (r ^ 2) ^ 3 = r ^ 6 by ring, hr6]
      rw [hr2_cube]
      norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hpow
  have h17_lt : (23 / 2 : ℝ) < 17 * r ^ 2 + 2 * r ^ 4 := by
    have hsq : (6299 / 10000 : ℝ) ^ 2 < r ^ 4 := by
      have : (6299 / 10000 : ℝ) ^ 2 < (r ^ 2) ^ 2 :=
        sq_lt_sq' (by linarith) ha_lt
      linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring]
    linarith [show (23 / 2 : ℝ) < 17 * (6299 / 10000 : ℝ) + 2 * (6299 / 10000 : ℝ) ^ 2 by norm_num]
  linarith

end Papers.arxiv_2412_19778

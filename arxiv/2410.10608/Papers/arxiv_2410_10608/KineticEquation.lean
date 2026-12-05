module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Angelani, Alessandro De Gregorio,
   Roberto Garra, "Generalized time-fractional kinetic-type equations with multiple parameters",
   arXiv:2410.10608 (v1), https://arxiv.org/abs/2410.10608. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10608.Defs
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

/-!
# Generalized Run-and-Tumble Kinetic Equations and Algebraic Telegraph Systems

Formalizes the algebraic and equal-exponent reduction parts of Section 2 of Angelani, De Gregorio,
and Garra (`arXiv:2410.10608v1`) under standard Lean axioms:

- Equivalence between the coupled right/left run-and-tumble equations (`eq_genR`, `eq_genL`) and
  the orientation-indexed form (`RT`) via the orientation-averaging projector `projOp`.
- Injectivity of $I_{0^+}^\alpha$ on continuous functions reducing `GFRT` at $\nu = \mu = \lambda$
  to the classical run-and-tumble model (`RT`).
- Algebraic derivation of the Laplace–Fourier Green function $\hat{\tilde{P}}(k, s)$ (`Pks`) and
  characterization of the exact hexagonal parameter region `exponentHexagon` as the image of
  $(\nu, \mu, \lambda) \in (0, 1)^3$.
- Equivalence with the generalized time-fractional telegraph equation (`tel`) across all four
  initial-condition regimes ($0 < \eta + \epsilon \le 4$) and with the coupled continuity–flux
  system.

Fractional-order limit continuity (`tendsto_riemannLiouvilleIntegral_nhdsGT_zero`) lives in
`Papers.«arxiv-2410.10608».RiemannLiouvilleLimit`, while the `GFRT` $\to$ `FRT` limit reduction
lives in `Papers.«arxiv-2410.10608».KineticEquationLimit`; analytic Laplace transforms of
fractional operators, spatial Fourier inversion, and the time-domain `GFRT` $\to$ Eq. `(12)`
derivation live in `Papers.«arxiv-2410.10608».LaplaceFourier`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10608

open Filter MeasureTheory Set
open scoped Real Topology

/-! ### Classical Run-and-Tumble System and Orientation Projector -/

/-- The orientation-averaging projector `projOp` leaves constant orientation profiles fixed. -/
theorem projOp_const {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : E) :
    projOp (fun _ : Bool ↦ c) = c := by
  change (1 / 2 : ℝ) • (c + c) = c
  rw [← two_smul ℝ c, smul_smul]
  norm_num

/-- Idempotence of the orientation-averaging projector $\mathbb{P}^2 = \mathbb{P}$. -/
theorem projOp_idem {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : Bool → E) :
    projOp (fun _ : Bool ↦ projOp f) = projOp f :=
  projOp_const (projOp f)

/-- Symmetry of `projOp` under orientation reversal $R \leftrightarrow L$. -/
theorem projOp_swap {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : Bool → E) :
    projOp (fun b : Bool ↦ f (!b)) = projOp f := by
  change (1 / 2 : ℝ) • (f false + f true) = (1 / 2 : ℝ) • (f true + f false)
  rw [add_comm]

/-- Right-oriented deviation $(\mathbb{P} - 1)P_{+1} = -\frac{1}{2}(P_R - P_L)$. -/
theorem projOp_sub_self_true {E : Type*} [AddCommGroup E] [Module ℝ E] (f : Bool → E) :
    projOp f - f true = -((1 / 2 : ℝ) • (f true - f false)) := by
  change (1 / 2 : ℝ) • (f true + f false) - f true = -((1 / 2 : ℝ) • (f true - f false))
  rw [smul_add, smul_sub, sub_eq_add_neg]
  conv_lhs =>
    arg 2
    rw [show f true = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f true by rw [← add_smul]; norm_num]
  abel

/-- Left-oriented deviation $(\mathbb{P} - 1)P_{-1} = \frac{1}{2}(P_R - P_L)$. -/
theorem projOp_sub_self_false {E : Type*} [AddCommGroup E] [Module ℝ E] (f : Bool → E) :
    projOp f - f false = (1 / 2 : ℝ) • (f true - f false) := by
  change (1 / 2 : ℝ) • (f true + f false) - f false = (1 / 2 : ℝ) • (f true - f false)
  rw [smul_add, smul_sub, sub_eq_add_neg]
  conv_lhs =>
    arg 2
    rw [show f false = (1 / 2 : ℝ) • f false + (1 / 2 : ℝ) • f false by rw [← add_smul]; norm_num]
  abel

/-- Exact equivalence between the orientation-indexed run-and-tumble equation (`RT`) and the
coupled system (`eq_genR`, `eq_genL`) for right-oriented ($+1 = \mathrm{true}$) and left-oriented
($-1 = \mathrm{false}$) states. -/
theorem rt_iff_coupled {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v α : ℝ) (dtP dxP P : Bool → E) :
    (∀ b : Bool, dtP b = -((v * rtSign b) • dxP b) + α • (projOp P - P b)) ↔
      (dtP true = -(v • dxP true) - (α / 2) • (P true - P false) ∧
       dtP false = v • dxP false + (α / 2) • (P true - P false)) := by
  rw [Bool.forall_bool]
  constructor
  · rintro ⟨hfalse, htrue⟩
    refine ⟨?_, ?_⟩
    · rw [htrue, rtSign_true, mul_one, projOp_sub_self_true, smul_neg, smul_smul,
        show α * (1 / 2 : ℝ) = α / 2 by ring, ← sub_eq_add_neg]
    · rw [hfalse, rtSign_false, mul_neg, mul_one, neg_smul, neg_neg, projOp_sub_self_false,
        smul_smul, show α * (1 / 2 : ℝ) = α / 2 by ring]
  · rintro ⟨htrue, hfalse⟩
    refine ⟨?_, ?_⟩
    · rw [hfalse, rtSign_false, mul_neg, mul_one, neg_smul, neg_neg, projOp_sub_self_false,
        smul_smul, show α * (1 / 2 : ℝ) = α / 2 by ring]
    · rw [htrue, rtSign_true, mul_one, projOp_sub_self_true, smul_neg, smul_smul,
        show α * (1 / 2 : ℝ) = α / 2 by ring, ← sub_eq_add_neg]

/-! ### Fractional Calculus Operators and Special-Case Reductions -/

/-- The Caputo fractional derivative of order $\nu$ anchored at $0$ equals the Riemann–Liouville
fractional integral of order $1 - \nu$ applied to the first derivative (`CD`). -/
private lemma caputoDeriv_eq_riemannLiouvilleIntegral_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ν : ℝ) (f : ℝ → E) (t : ℝ) :
    MeasureTheory.caputoDeriv ν 0 f t =
      MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (deriv f) t :=
  MeasureTheory.caputoDeriv_def ν 0 f t

/-- Effective telegraph and relaxation exponents for the `FRT` parameter triplet $(\nu, 1, 1)$. -/
theorem eta_eps_frt (ν : ℝ) : eta ν 1 1 = ν ∧ eps ν 1 = ν := by
  change (1 + ν + 1 - 2 * 1 = ν) ∧ (1 + ν - 1 = ν)
  constructor <;> ring

/-- Injectivity of the Riemann–Liouville fractional integral $I_{0^+}^\alpha$ ($0 < \alpha < 1$)
on functions continuous on $[0, T]$: if $(I_{0^+}^\alpha f)(t) = 0$ for all $t \in (0, T)$, then
$f(t) = 0$ for all $t \in (0, T)$. -/
theorem eqOn_zero_of_riemannLiouvilleIntegral_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α T : ℝ} {f : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1)
    (hf : ContinuousOn f (Icc 0 T))
    (hI : ∀ t ∈ Ioo 0 T, MeasureTheory.riemannLiouvilleIntegral α 0 f t = 0) :
    EqOn f 0 (Ioo 0 T) := by
  intro t ht
  have hinv := MeasureTheory.riemannLiouvilleDeriv_riemannLiouvilleIntegral hα0 hα1 hf ht
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
      (MeasureTheory.riemannLiouvilleIntegral α 0 f) =ᶠ[𝓝 t] fun _ ↦ (0 : E) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [riemannLiouvilleIntegral_def]
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    rw [hI τ ⟨hτ.1, hτ.2.trans hy.2⟩, smul_zero]
  have hderiv0 : MeasureTheory.riemannLiouvilleDeriv α 0
      (MeasureTheory.riemannLiouvilleIntegral α 0 f) t = 0 := by
    rw [riemannLiouvilleDeriv_def, hev.deriv_eq, deriv_const]
  rw [← hinv, hderiv0, Pi.zero_apply]

/-- Reduction of `GFRT` to the classical run-and-tumble equation (`RT`) when
$\nu = \mu = \lambda \in (0, 1)$: by linearity and injectivity of $I_{0^+}^{1 - \nu}$, the
fractional kinetic equation implies the standard `RT` equation pointwise on $(0, T)$. -/
theorem rt_of_gfrt_equal_exponents {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v α ν T : ℝ} {dtP dxP P : Bool → ℝ → E} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hdt : ∀ b : Bool, ContinuousOn (dtP b) (Icc 0 T))
    (hdx : ∀ b : Bool, ContinuousOn (dxP b) (Icc 0 T))
    (hP : ∀ b : Bool, ContinuousOn (P b) (Icc 0 T))
    (hgfrt : ∀ b : Bool, ∀ t ∈ Ioo 0 T,
      MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (dtP b) t =
        -((v * rtSign b) • MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (dxP b) t) +
          α • (projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (P c) t) -
            MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (P b) t)) :
    ∀ b : Bool, ∀ t ∈ Ioo 0 T,
      dtP b t = -((v * rtSign b) • dxP b t) + α • (projOp (fun c ↦ P c t) - P b t) := by
  have h1ν0 : 0 < 1 - ν := by linarith
  have h1ν1 : 1 - ν < 1 := by linarith
  intro b
  let R : ℝ → E := fun t ↦
    dtP b t - (-((v * rtSign b) • dxP b t) + α • (projOp (fun c ↦ P c t) - P b t))
  have hR_cont : ContinuousOn R (Icc 0 T) := by
    have hproj_cont : ContinuousOn (fun t ↦ projOp (fun c ↦ P c t)) (Icc 0 T) := by
      change ContinuousOn (fun t ↦ (1 / 2 : ℝ) • (P true t + P false t)) (Icc 0 T)
      exact ((hP true).add (hP false)).const_smul _
    exact (hdt b).sub ((((hdx b).const_smul _).neg).add ((hproj_cont.sub (hP b)).const_smul α))
  have hR_zero : EqOn R 0 (Ioo 0 T) := by
    refine eqOn_zero_of_riemannLiouvilleIntegral_eq_zero h1ν0 h1ν1 hR_cont fun t ht ↦ ?_
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
    have idt : RiemannLiouvilleIntegrable (1 - ν) 0 (dtP b) t :=
      ((hdt b).mono hsub).riemannLiouvilleIntegrable h1ν0
    have idx : RiemannLiouvilleIntegrable (1 - ν) 0 (dxP b) t :=
      ((hdx b).mono hsub).riemannLiouvilleIntegrable h1ν0
    have iPt : RiemannLiouvilleIntegrable (1 - ν) 0 (P true) t :=
      ((hP true).mono hsub).riemannLiouvilleIntegrable h1ν0
    have iPf : RiemannLiouvilleIntegrable (1 - ν) 0 (P false) t :=
      ((hP false).mono hsub).riemannLiouvilleIntegrable h1ν0
    have iPb : RiemannLiouvilleIntegrable (1 - ν) 0 (P b) t :=
      ((hP b).mono hsub).riemannLiouvilleIntegrable h1ν0
    have iPsum : RiemannLiouvilleIntegrable (1 - ν) 0 (P true + P false) t := iPt.add iPf
    have iproj : RiemannLiouvilleIntegrable (1 - ν) 0
        (fun τ ↦ projOp (fun c ↦ P c τ)) t :=
      iPsum.smul (1 / 2 : ℝ)
    have irhs : RiemannLiouvilleIntegrable (1 - ν) 0
        (fun τ ↦ -((v * rtSign b) • dxP b τ) +
          α • (projOp (fun c ↦ P c τ) - P b τ)) t :=
      (idx.smul _).neg.add ((iproj.sub iPb).smul α)
    have hlin : MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 R t =
        MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (dtP b) t -
          (-((v * rtSign b) • MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (dxP b) t) +
            α • (projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (P c) t) -
              MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (P b) t)) := by
      dsimp only [R]
      change MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0
          (dtP b - (fun τ ↦ -((v * rtSign b) • dxP b τ) +
            α • (projOp (fun c ↦ P c τ) - P b τ))) t = _
      rw [riemannLiouvilleIntegral_sub idt irhs]
      change MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (dtP b) t -
          MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0
            (-((v * rtSign b) • dxP b) + α • ((fun τ ↦ projOp (fun c ↦ P c τ)) - P b)) t = _
      rw [riemannLiouvilleIntegral_add (idx.smul _).neg ((iproj.sub iPb).smul α),
        riemannLiouvilleIntegral_neg, riemannLiouvilleIntegral_const_smul,
        riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_sub iproj iPb]
      congr 3
      change MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 ((1 / 2 : ℝ) • (P true + P false)) t -
          MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (P b) t =
        (1 / 2 : ℝ) • (MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (P true) t +
            MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (P false) t) -
          MeasureTheory.riemannLiouvilleIntegral (1 - ν) 0 (P b) t
      rw [riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_add iPt iPf]
    rw [hlin, hgfrt b t ht, sub_self]
  intro t ht
  exact sub_eq_zero.mp (hR_zero ht)

/-- Effective telegraph and relaxation exponents for the equal-exponent classical `RT` triplet
$(\nu, \nu, \nu)$. -/
theorem eta_eps_rt (ν : ℝ) : eta ν ν ν = 1 ∧ eps ν ν = 1 := by
  change (1 + ν + ν - 2 * ν = 1) ∧ (1 + ν - ν = 1)
  constructor <;> ring

/-! ### Laplace–Fourier Solution of the Generalized Fractional Kinetic Equation -/

/-- Explicit rational formula for the orientation average $P_0(k, s)$ of the resolvent symbol
$\big(s^\nu + \alpha s^{\lambda - 1} - i s^{\mu - 1} v k \mathbf{e}\big)^{-1}$. -/
theorem projOp_inv_complex_rt {v α ν μ lam k s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) :
    projOp (fun b : Bool ↦
      (((s ^ ν + α * s ^ (lam - 1) : ℝ) : ℂ) -
        Complex.I * ((s ^ (μ - 1) * v * k * rtSign b : ℝ) : ℂ))⁻¹) =
      (pZero v α ν μ lam k s : ℂ) := by
  let A : ℝ := s ^ ν + α * s ^ (lam - 1)
  let B : ℝ := s ^ (μ - 1) * v * k
  have hA_pos : 0 < A := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hs ν)
    (mul_nonneg hα (Real.rpow_pos_of_pos hs _).le)
  have hdenom_pos : 0 < A ^ 2 + B ^ 2 := by positivity
  have _hdenom_ne : ((A : ℂ) ^ 2 + (B : ℂ) ^ 2) ≠ 0 := by
    have h : ((A ^ 2 + B ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdenom_pos.ne'
    push_cast at h
    exact h
  have hz1 : (A : ℂ) - Complex.I * (B : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [hA_pos.ne'] at hre
  have hz2 : (A : ℂ) + Complex.I * (B : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [hA_pos.ne'] at hre
  have hBsq : B ^ 2 = s ^ (2 * μ - 2) * (v * k) ^ 2 := by
    dsimp only [B]
    calc (s ^ (μ - 1) * v * k) ^ 2
        = (s ^ (μ - 1) * s ^ (μ - 1)) * (v * k) ^ 2 := by ring
      _ = s ^ (2 * μ - 2) * (v * k) ^ 2 := by
          rw [← Real.rpow_add hs, show μ - 1 + (μ - 1) = 2 * μ - 2 by ring]
  have h1 : (((s ^ ν + α * s ^ (lam - 1) : ℝ) : ℂ) -
      Complex.I * ((s ^ (μ - 1) * v * k * 1 : ℝ) : ℂ)) = (A : ℂ) - Complex.I * (B : ℂ) := by
    simp [A, B]
  have h2 : (((s ^ ν + α * s ^ (lam - 1) : ℝ) : ℂ) -
      Complex.I * ((s ^ (μ - 1) * v * k * -1 : ℝ) : ℂ)) = (A : ℂ) + Complex.I * (B : ℂ) := by
    simp [A, B, sub_eq_add_neg]
  have hprod : ((A : ℂ) - Complex.I * (B : ℂ)) * ((A : ℂ) + Complex.I * (B : ℂ)) =
      (A : ℂ) ^ 2 + (B : ℂ) ^ 2 := by
    linear_combination -((B : ℂ) ^ 2) * Complex.I_sq
  have hsum : ((A : ℂ) - Complex.I * (B : ℂ))⁻¹ + ((A : ℂ) + Complex.I * (B : ℂ))⁻¹ =
      (2 * (A : ℂ)) / ((A : ℂ) ^ 2 + (B : ℂ) ^ 2) := by
    rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ hz1 hz2, hprod]
    congr 1; ring
  have hrhs : (pZero v α ν μ lam k s : ℂ) = (A : ℂ) / ((A : ℂ) ^ 2 + (B : ℂ) ^ 2) := by
    change ((A / (A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2) : ℝ) : ℂ) = _
    rw [← hBsq]
    push_cast
    rfl
  change (1 / 2 : ℝ) •
      ((((s ^ ν + α * s ^ (lam - 1) : ℝ) : ℂ) -
          Complex.I * ((s ^ (μ - 1) * v * k * rtSign true : ℝ) : ℂ))⁻¹ +
        (((s ^ ν + α * s ^ (lam - 1) : ℝ) : ℂ) -
          Complex.I * ((s ^ (μ - 1) * v * k * rtSign false : ℝ) : ℂ))⁻¹) =
    (pZero v α ν μ lam k s : ℂ)
  rw [rtSign_true, rtSign_false, Complex.real_smul, h1, h2, hsum, hrhs, ← mul_div_assoc]
  congr 1
  push_cast
  ring

/-- Intermediate Laplace–Fourier formula
$\hat{\tilde{P}}(k, s) = \frac{s^{\nu - 1} P_0(k, s)}{1 - \alpha s^{\lambda - 1} P_0(k, s)}$
obtained by applying $\mathbb{P}$ to the solved orientation-indexed system. -/
theorem solve_gfrt_laplace_fourier_intermediate {v α ν μ lam k s : ℝ}
    (hα : 0 ≤ α) (hs : 0 < s) (PhatTilde : Bool → ℂ)
    (heq : ∀ b : Bool,
      (((s ^ ν + α * s ^ (lam - 1) : ℝ) : ℂ) -
        Complex.I * ((s ^ (μ - 1) * v * k * rtSign b : ℝ) : ℂ)) * PhatTilde b =
        ((s ^ (ν - 1) : ℝ) : ℂ) + ((α * s ^ (lam - 1) : ℝ) : ℂ) * projOp PhatTilde) :
    projOp PhatTilde =
      ((s ^ (ν - 1) * pZero v α ν μ lam k s : ℝ) : ℂ) /
        (1 - ((α * s ^ (lam - 1) * pZero v α ν μ lam k s : ℝ) : ℂ)) := by
  let A : ℝ := s ^ ν + α * s ^ (lam - 1)
  have hA_pos : 0 < A := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hs ν)
    (mul_nonneg hα (Real.rpow_pos_of_pos hs _).le)
  let D : Bool → ℂ := fun b ↦
    ((A : ℂ) - Complex.I * ((s ^ (μ - 1) * v * k * rtSign b : ℝ) : ℂ))
  have hD_ne : ∀ b : Bool, D b ≠ 0 := by
    intro b hb
    have hre := congrArg Complex.re hb
    simp [D, hA_pos.ne'] at hre
  have hPb : ∀ b : Bool, PhatTilde b =
      (D b)⁻¹ * (((s ^ (ν - 1) : ℝ) : ℂ) + ((α * s ^ (lam - 1) : ℝ) : ℂ) * projOp PhatTilde) := by
    intro b
    have h1 := congrArg (fun z ↦ (D b)⁻¹ * z) (heq b)
    dsimp only [D] at h1
    rw [← mul_assoc, inv_mul_cancel₀ (hD_ne b), one_mul] at h1
    exact h1
  have hproj : projOp PhatTilde =
      (((s ^ (ν - 1) : ℝ) : ℂ) + ((α * s ^ (lam - 1) : ℝ) : ℂ) * projOp PhatTilde) *
        (pZero v α ν μ lam k s : ℂ) := by
    have h1 : projOp PhatTilde =
        (((s ^ (ν - 1) : ℝ) : ℂ) + ((α * s ^ (lam - 1) : ℝ) : ℂ) * projOp PhatTilde) *
          projOp (fun b : Bool ↦
            (((s ^ ν + α * s ^ (lam - 1) : ℝ) : ℂ) -
              Complex.I * ((s ^ (μ - 1) * v * k * rtSign b : ℝ) : ℂ))⁻¹) := by
      let g : Bool → ℂ := fun b ↦
        (((s ^ ν + α * s ^ (lam - 1) : ℝ) : ℂ) -
          Complex.I * ((s ^ (μ - 1) * v * k * rtSign b : ℝ) : ℂ))⁻¹
      change projOp PhatTilde =
        (((s ^ (ν - 1) : ℝ) : ℂ) + ((α * s ^ (lam - 1) : ℝ) : ℂ) * projOp PhatTilde) * projOp g
      have hL : projOp PhatTilde =
          (((s ^ (ν - 1) : ℝ) : ℂ) + ((α * s ^ (lam - 1) : ℝ) : ℂ) * projOp PhatTilde) *
            ((1 / 2 : ℝ) • (g true + g false)) := by
        change (1 / 2 : ℝ) • (PhatTilde true + PhatTilde false) = _
        rw [hPb true, hPb false, Complex.real_smul, Complex.real_smul]
        dsimp only [g, D, A]
        ring
      exact hL
    rwa [projOp_inv_complex_rt hα hs] at h1
  have hden_pos : 0 < 1 - α * s ^ (lam - 1) * pZero v α ν μ lam k s := by
    change 0 < 1 - α * s ^ (lam - 1) * (A / (A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2))
    have _hB_nn : 0 ≤ s ^ (2 * μ - 2) * (v * k) ^ 2 := by positivity
    have hden0 : 0 < A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2 := by positivity
    rw [← mul_div_assoc, one_sub_div hden0.ne']
    refine div_pos ?_ hden0
    have hA_sub : A - α * s ^ (lam - 1) = s ^ ν := by simp [A]
    have hnum : A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2 - α * s ^ (lam - 1) * A =
        A * s ^ ν + s ^ (2 * μ - 2) * (v * k) ^ 2 := by
      calc A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2 - α * s ^ (lam - 1) * A
          = A * (A - α * s ^ (lam - 1)) + s ^ (2 * μ - 2) * (v * k) ^ 2 := by ring
        _ = A * s ^ ν + s ^ (2 * μ - 2) * (v * k) ^ 2 := by rw [hA_sub]
    rw [hnum]
    have _hsν : 0 < s ^ ν := Real.rpow_pos_of_pos hs ν
    positivity
  have hden_ne : (1 - ((α * s ^ (lam - 1) * pZero v α ν μ lam k s : ℝ) : ℂ)) ≠ 0 := by
    have h : ((1 - α * s ^ (lam - 1) * pZero v α ν μ lam k s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden_pos.ne'
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using h
  apply eq_div_of_mul_eq hden_ne
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul]
  rw [Complex.ofReal_mul] at hproj
  linear_combination hproj

/-- **Laplace–Fourier solution of the generalized fractional kinetic equation (`Pks`)**:
eliminating the orientation variable $\mathbf{e} \in \{\pm 1\}$ yields
$$\hat{\tilde{P}}(k, s) =
\frac{s^{\eta - 1}(s^\epsilon + \alpha)}{s^\eta(s^\epsilon + \alpha) + v^2 k^2}$$
with $\eta = 1 + \nu + \lambda - 2\mu$ and $\epsilon = 1 + \nu - \lambda$. -/
theorem solve_gfrt_laplace_fourier {v α ν μ lam k s : ℝ}
    (hα : 0 ≤ α) (hs : 0 < s) (PhatTilde : Bool → ℂ)
    (heq : ∀ b : Bool,
      (((s ^ ν + α * s ^ (lam - 1) : ℝ) : ℂ) -
        Complex.I * ((s ^ (μ - 1) * v * k * rtSign b : ℝ) : ℂ)) * PhatTilde b =
        ((s ^ (ν - 1) : ℝ) : ℂ) + ((α * s ^ (lam - 1) : ℝ) : ℂ) * projOp PhatTilde) :
    projOp PhatTilde = (pHatTilde v α (eta ν μ lam) (eps ν lam) k s : ℂ) := by
  rw [solve_gfrt_laplace_fourier_intermediate hα hs PhatTilde heq]
  norm_cast
  let A : ℝ := s ^ ν + α * s ^ (lam - 1)
  have _hA_pos : 0 < A := add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hs ν)
    (mul_nonneg hα (Real.rpow_pos_of_pos hs _).le)
  have hs_pos : ∀ r : ℝ, 0 < s ^ r := fun r ↦ Real.rpow_pos_of_pos hs r
  have hden0 : 0 < A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2 := by positivity
  have hden1 : 0 < s ^ (1 + ν + lam - 2 * μ) * (s ^ (1 + ν - lam) + α) + v ^ 2 * k ^ 2 := by
    positivity
  have hnum_rel : s ^ (2 - 2 * μ) * (s ^ (ν - 1) * A) =
      s ^ (1 + ν + lam - 2 * μ - 1) * (s ^ (1 + ν - lam) + α) := by
    have hp1 : s ^ (2 - 2 * μ) * s ^ (ν - 1) * s ^ ν =
        s ^ (1 + ν + lam - 2 * μ - 1) * s ^ (1 + ν - lam) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1; ring
    have hp2 : s ^ (2 - 2 * μ) * s ^ (ν - 1) * s ^ (lam - 1) =
        s ^ (1 + ν + lam - 2 * μ - 1) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1; ring
    calc s ^ (2 - 2 * μ) * (s ^ (ν - 1) * A)
        = s ^ (2 - 2 * μ) * s ^ (ν - 1) * s ^ ν +
            α * (s ^ (2 - 2 * μ) * s ^ (ν - 1) * s ^ (lam - 1)) := by dsimp [A]; ring
      _ = s ^ (1 + ν + lam - 2 * μ - 1) * (s ^ (1 + ν - lam) + α) := by
          rw [hp1, hp2]; ring
  have hden_rel : s ^ (2 - 2 * μ) * (A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2 -
      α * s ^ (lam - 1) * A) =
      s ^ (1 + ν + lam - 2 * μ) * (s ^ (1 + ν - lam) + α) + v ^ 2 * k ^ 2 := by
    have hA_sub : A ^ 2 - α * s ^ (lam - 1) * A = A * s ^ ν := by
      have : A - α * s ^ (lam - 1) = s ^ ν := by simp [A]
      calc A ^ 2 - α * s ^ (lam - 1) * A = A * (A - α * s ^ (lam - 1)) := by ring
        _ = A * s ^ ν := by rw [this]
    have hp1 : s ^ (2 - 2 * μ) * s ^ ν * s ^ ν =
        s ^ (1 + ν + lam - 2 * μ) * s ^ (1 + ν - lam) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1; ring
    have hp2 : s ^ (2 - 2 * μ) * s ^ (lam - 1) * s ^ ν = s ^ (1 + ν + lam - 2 * μ) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      congr 1; ring
    have hp3 : s ^ (2 - 2 * μ) * s ^ (2 * μ - 2) = 1 := by
      rw [← Real.rpow_add hs, show 2 - 2 * μ + (2 * μ - 2) = 0 by ring, Real.rpow_zero]
    calc s ^ (2 - 2 * μ) * (A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2 - α * s ^ (lam - 1) * A)
        = s ^ (2 - 2 * μ) * (A ^ 2 - α * s ^ (lam - 1) * A) +
            (s ^ (2 - 2 * μ) * s ^ (2 * μ - 2)) * (v * k) ^ 2 := by ring
      _ = s ^ (2 - 2 * μ) * s ^ ν * s ^ ν +
            α * (s ^ (2 - 2 * μ) * s ^ (lam - 1) * s ^ ν) + (v * k) ^ 2 := by
          rw [hA_sub, hp3]; dsimp [A]; ring
      _ = s ^ (1 + ν + lam - 2 * μ) * (s ^ (1 + ν - lam) + α) + v ^ 2 * k ^ 2 := by
          rw [hp1, hp2]; ring
  have hden2_ne : (A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2 - α * s ^ (lam - 1) * A) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hden_rel
    linarith
  change (s ^ (ν - 1) * (A / (A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2))) /
      (1 - α * s ^ (lam - 1) * (A / (A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2))) =
    (s ^ (1 + ν + lam - 2 * μ - 1) * (s ^ (1 + ν - lam) + α)) /
      (s ^ (1 + ν + lam - 2 * μ) * (s ^ (1 + ν - lam) + α) + v ^ 2 * k ^ 2)
  rw [← mul_div_assoc, ← mul_div_assoc, one_sub_div hden0.ne', div_div_div_cancel_right₀ hden0.ne']
  rw [div_eq_div_iff hden2_ne hden1.ne']
  have hscale : s ^ (2 - 2 * μ) *
      ((s ^ (ν - 1) * A) * (s ^ (1 + ν + lam - 2 * μ) * (s ^ (1 + ν - lam) + α) + v ^ 2 * k ^ 2)) =
      s ^ (2 - 2 * μ) *
      ((s ^ (1 + ν + lam - 2 * μ - 1) * (s ^ (1 + ν - lam) + α)) *
        (A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2 - α * s ^ (lam - 1) * A)) := by
    calc s ^ (2 - 2 * μ) *
          ((s ^ (ν - 1) * A) *
            (s ^ (1 + ν + lam - 2 * μ) * (s ^ (1 + ν - lam) + α) + v ^ 2 * k ^ 2))
        = (s ^ (2 - 2 * μ) * (s ^ (ν - 1) * A)) *
            (s ^ (1 + ν + lam - 2 * μ) * (s ^ (1 + ν - lam) + α) + v ^ 2 * k ^ 2) := by ring
      _ = (s ^ (1 + ν + lam - 2 * μ - 1) * (s ^ (1 + ν - lam) + α)) *
            (s ^ (2 - 2 * μ) * (A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2 -
              α * s ^ (lam - 1) * A)) := by rw [hnum_rel, hden_rel]
      _ = s ^ (2 - 2 * μ) *
          ((s ^ (1 + ν + lam - 2 * μ - 1) * (s ^ (1 + ν - lam) + α)) *
            (A ^ 2 + s ^ (2 * μ - 2) * (v * k) ^ 2 - α * s ^ (lam - 1) * A)) := by ring
  exact mul_left_cancel₀ (hs_pos (2 - 2 * μ)).ne' hscale

/-! ### Exact Admissible Parameter Hexagon -/

/-- **Exact characterization of the admissible exponent hexagon**: a pair $(\eta_0, \epsilon_0)$
belongs to `exponentHexagon` ($\eta_0 \in (-1, 3)$, $\epsilon_0 \in (0, 2)$,
$0 < \eta_0 + \epsilon_0 < 4$, $-2 < \epsilon_0 - \eta_0 < 2$) if and only if it is realized by
some triplet $(\nu, \mu, \lambda) \in (0, 1)^3$ via $\eta(\nu, \mu, \lambda) = \eta_0$ and
$\epsilon(\nu, \lambda) = \epsilon_0$. -/
theorem mem_exponentHexagon_iff_exists_unit_cube (η₀ ε₀ : ℝ) :
    (η₀, ε₀) ∈ exponentHexagon ↔
      ∃ ν ∈ Ioo (0 : ℝ) 1, ∃ μ ∈ Ioo (0 : ℝ) 1, ∃ lam ∈ Ioo (0 : ℝ) 1,
        eta ν μ lam = η₀ ∧ eps ν lam = ε₀ := by
  rw [mem_exponentHexagon]
  constructor
  · rintro ⟨⟨_hη_lo, _hη_hi⟩, ⟨hε_lo, hε_hi⟩, ⟨hsum_lo, hsum_hi⟩, ⟨hdiff_lo, hdiff_hi⟩⟩
    let lo : ℝ := max 0 (max (ε₀ - 1) ((η₀ + ε₀) / 2 - 1))
    let hi : ℝ := min 1 (min ε₀ ((η₀ + ε₀) / 2))
    have hlo_lt_hi : lo < hi := by
      dsimp [lo, hi]
      refine max_lt (lt_min zero_lt_one (lt_min hε_lo (by linarith))) ?_
      refine max_lt (lt_min (by linarith) (lt_min (by linarith) (by linarith))) ?_
      exact lt_min (by linarith) (lt_min (by linarith) (by linarith))
    let ν : ℝ := (lo + hi) / 2
    have hν_gt_lo : lo < ν := by dsimp [ν]; linarith
    have hν_lt_hi : ν < hi := by dsimp [ν]; linarith
    have hν_mem : ν ∈ Ioo (0 : ℝ) 1 := by
      have h0 : 0 ≤ lo := le_max_left _ _
      have h1 : hi ≤ 1 := min_le_left _ _
      exact ⟨by linarith, by linarith⟩
    let lam : ℝ := 1 + ν - ε₀
    let μ : ℝ := 1 + ν - (η₀ + ε₀) / 2
    have hlam_mem : lam ∈ Ioo (0 : ℝ) 1 := by
      have hlo1 : ε₀ - 1 ≤ lo := (le_max_left _ _).trans (le_max_right _ _)
      have hhi1 : hi ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
      dsimp [lam]
      exact ⟨by linarith, by linarith⟩
    have hμ_mem : μ ∈ Ioo (0 : ℝ) 1 := by
      have hlo2 : (η₀ + ε₀) / 2 - 1 ≤ lo := (le_max_right _ _).trans (le_max_right _ _)
      have hhi2 : hi ≤ (η₀ + ε₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      dsimp [μ]
      exact ⟨by linarith, by linarith⟩
    refine ⟨ν, hν_mem, μ, hμ_mem, lam, hlam_mem, ?_, ?_⟩
    · change 1 + ν + lam - 2 * μ = η₀
      dsimp only [lam, μ]; ring
    · change 1 + ν - lam = ε₀
      dsimp only [lam]; ring
  · rintro ⟨ν, ⟨hν0, hν1⟩, μ, ⟨hμ0, hμ1⟩, lam, ⟨hlam0, hlam1⟩, rfl, rfl⟩
    change (1 + ν + lam - 2 * μ) ∈ Ioo (-1 : ℝ) 3 ∧ (1 + ν - lam) ∈ Ioo (0 : ℝ) 2 ∧
      ((1 + ν + lam - 2 * μ) + (1 + ν - lam)) ∈ Ioo (0 : ℝ) 4 ∧
      ((1 + ν - lam) - (1 + ν + lam - 2 * μ)) ∈ Ioo (-2 : ℝ) 2
    rw [mem_Ioo, mem_Ioo, mem_Ioo, mem_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Equivalence with the Generalized Time-Fractional Telegraph Equation -/

/-- Algebraic Laplace–Fourier identity corresponding to the generalized time-fractional telegraph
equation (`tel`):
$$s^{\eta + \epsilon} \hat{\tilde{P}} + \alpha s^\eta \hat{\tilde{P}} -
s^{\eta + \epsilon - 1} - \alpha s^{\eta - 1} = -v^2 k^2 \hat{\tilde{P}}.$$ -/
theorem pHatTilde_telegraph_laplace_identity {v α η ε k s : ℝ} (hα : 0 ≤ α) (hs : 0 < s) :
    s ^ (η + ε) * pHatTilde v α η ε k s + α * s ^ η * pHatTilde v α η ε k s -
      s ^ (η + ε - 1) - α * s ^ (η - 1) =
      -(v ^ 2 * k ^ 2) * pHatTilde v α η ε k s := by
  change s ^ (η + ε) * ((s ^ (η - 1) * (s ^ ε + α)) / (s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2)) +
      α * s ^ η * ((s ^ (η - 1) * (s ^ ε + α)) / (s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2)) -
      s ^ (η + ε - 1) - α * s ^ (η - 1) =
    -(v ^ 2 * k ^ 2) * ((s ^ (η - 1) * (s ^ ε + α)) / (s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2))
  have _hs_pos : ∀ r : ℝ, 0 < s ^ r := fun r ↦ Real.rpow_pos_of_pos hs r
  have hden : 0 < s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 := by positivity
  have hsum : (s ^ (η + ε) + α * s ^ η + v ^ 2 * k ^ 2) *
      ((s ^ (η - 1) * (s ^ ε + α)) / (s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2)) =
      s ^ (η + ε - 1) + α * s ^ (η - 1) := by
    have hcoeff : s ^ (η + ε) + α * s ^ η + v ^ 2 * k ^ 2 =
        s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 := by
      rw [Real.rpow_add hs]; ring
    have hrhs : s ^ (η - 1) * (s ^ ε + α) = s ^ (η + ε - 1) + α * s ^ (η - 1) := by
      have : η + ε - 1 = (η - 1) + ε := by ring
      rw [this, Real.rpow_add hs]; ring
    rw [hcoeff, mul_div_cancel₀ _ hden.ne', hrhs]
  linarith

/-- Initial-condition polynomial $\sum_{j=0}^{n-1} s^{\gamma - 1 - j} c_j$ arising in the Laplace
transform of a Caputo fractional derivative of order $\gamma \in (n - 1, n]$. -/
@[expose] def caputoInitPoly (n : ℕ) (γ s : ℝ) (init : ℕ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, ((s ^ (γ - 1 - (j : ℝ)) : ℝ) : ℂ) * init j

/-- Equivalence between `pHatTilde` and the Laplace–Fourier generalized telegraph equation (`tel`)
across all four initial-condition regimes ($0 < \eta + \epsilon \le 1$,
$1 < \eta + \epsilon \le 2$, $2 < \eta + \epsilon \le 3$, and $3 < \eta + \epsilon \le 4$) when
$P(x, 0) = \delta(x)$ ($\hat{P}(k, 0) = 1$) and higher initial time derivatives vanish. -/
theorem pHatTilde_iff_telegraph_laplace_regimes {v α η ε k s : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    (n : ℕ) (hn : 1 ≤ n) (init : ℕ → ℂ)
    (hinit0 : init 0 = 1) (hinit_higher : ∀ j ∈ Finset.Ico 1 n, init j = 0)
    (Phat : ℂ) :
    ((s ^ (η + ε) : ℝ) : ℂ) * Phat - caputoInitPoly n (η + ε) s init +
        ((α : ℂ) * ((s ^ η : ℝ) : ℂ) * Phat - ((α * s ^ (η - 1) : ℝ) : ℂ) * init 0) =
      -((v ^ 2 * k ^ 2 : ℝ) : ℂ) * Phat ↔
      Phat = (pHatTilde v α η ε k s : ℂ) := by
  have hpoly : caputoInitPoly n (η + ε) s init = ((s ^ (η + ε - 1) : ℝ) : ℂ) := by
    dsimp only [caputoInitPoly]
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < n)]
    have hrest : ∑ j ∈ Finset.Ico 1 n, ((s ^ (η + ε - 1 - (j : ℝ)) : ℝ) : ℂ) * init j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hinit_higher j hj, mul_zero]
    rw [hrest, add_zero, hinit0, mul_one]
    simp
  rw [hpoly, hinit0, mul_one]
  have _hs_pos : ∀ r : ℝ, 0 < s ^ r := fun r ↦ Real.rpow_pos_of_pos hs r
  have hden_pos : 0 < s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 := by positivity
  have hden_ne : (((s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hpow_sum : ((s ^ (η + ε) : ℝ) : ℂ) + (α : ℂ) * ((s ^ η : ℝ) : ℂ) +
      ((v ^ 2 * k ^ 2 : ℝ) : ℂ) =
      ((s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 : ℝ) : ℂ) := by
    norm_cast
    rw [Real.rpow_add hs]
    ring
  have hpow_rhs : ((s ^ (η + ε - 1) : ℝ) : ℂ) + ((α * s ^ (η - 1) : ℝ) : ℂ) =
      ((s ^ (η - 1) * (s ^ ε + α) : ℝ) : ℂ) := by
    norm_cast
    have : η + ε - 1 = (η - 1) + ε := by ring
    rw [this, Real.rpow_add hs]
    ring
  constructor
  · intro heq
    have hlin : (((s ^ (η + ε) : ℝ) : ℂ) + (α : ℂ) * ((s ^ η : ℝ) : ℂ) +
        ((v ^ 2 * k ^ 2 : ℝ) : ℂ)) * Phat =
        ((s ^ (η + ε - 1) : ℝ) : ℂ) + ((α * s ^ (η - 1) : ℝ) : ℂ) := by
      linear_combination heq
    rw [hpow_sum, hpow_rhs] at hlin
    change Phat =
      (((s ^ (η - 1) * (s ^ ε + α)) / (s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2) : ℝ) : ℂ)
    rw [Complex.ofReal_div]
    apply eq_div_of_mul_eq hden_ne
    rw [mul_comm]
    exact hlin
  · rintro rfl
    set Q : ℂ := ((s ^ (η - 1) * (s ^ ε + α) : ℝ) : ℂ) /
      ((s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 : ℝ) : ℂ)
    have hQ : (pHatTilde v α η ε k s : ℂ) = Q := Complex.ofReal_div _ _
    rw [hQ]
    have hmul : (((s ^ (η + ε) : ℝ) : ℂ) + (α : ℂ) * ((s ^ η : ℝ) : ℂ) +
        ((v ^ 2 * k ^ 2 : ℝ) : ℂ)) * Q =
        ((s ^ (η + ε - 1) : ℝ) : ℂ) + ((α * s ^ (η - 1) : ℝ) : ℂ) := by
      rw [hpow_sum, hpow_rhs]
      exact mul_div_cancel₀ _ hden_ne
    linear_combination hmul

/-- Equivalence with the coupled fractional continuity–flux system in Laplace–Fourier space:
$s^\eta \hat{\tilde{P}} - s^{\eta - 1} = i k \hat{\tilde{J}}$ and
$(s^\epsilon + \alpha)\hat{\tilde{J}} = i k v^2 \hat{\tilde{P}}$ hold if and only if
$\hat{\tilde{P}} = \hat{\tilde{P}}(k, s)$ and
$\hat{\tilde{J}} = \frac{i k v^2 s^{\eta - 1}}{s^\eta(s^\epsilon + \alpha) + v^2 k^2}$. -/
theorem pHatTilde_coupled_flux_equivalence {v α η ε k s : ℝ} (hα : 0 ≤ α) (hs : 0 < s)
    (PhatTilde JhatTilde : ℂ) :
    (((s ^ η : ℝ) : ℂ) * PhatTilde - ((s ^ (η - 1) : ℝ) : ℂ) =
        Complex.I * (k : ℂ) * JhatTilde ∧
      (((s ^ ε + α : ℝ) : ℂ) * JhatTilde =
        Complex.I * (k : ℂ) * ((v ^ 2 : ℝ) : ℂ) * PhatTilde)) ↔
      (PhatTilde = (pHatTilde v α η ε k s : ℂ) ∧
       JhatTilde = Complex.I * (k : ℂ) * ((v ^ 2 * s ^ (η - 1) : ℝ) : ℂ) /
         ((s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 : ℝ) : ℂ)) := by
  have _hs_pos : ∀ r : ℝ, 0 < s ^ r := fun r ↦ Real.rpow_pos_of_pos hs r
  have hrel_pos : 0 < s ^ ε + α := by positivity
  have _hrel_ne : ((s ^ ε + α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrel_pos.ne'
  have hden_pos : 0 < s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 := by positivity
  have hden_ne : ((s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hprod_den : ((s ^ ε + α : ℝ) : ℂ) * ((s ^ η : ℝ) : ℂ) -
      Complex.I * (k : ℂ) * (Complex.I * (k : ℂ) * ((v ^ 2 : ℝ) : ℂ)) =
      ((s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination -((k : ℂ) ^ 2 * (v : ℂ) ^ 2) * Complex.I_sq
  have hprod_num : ((s ^ ε + α : ℝ) : ℂ) * ((s ^ (η - 1) : ℝ) : ℂ) =
      ((s ^ (η - 1) * (s ^ ε + α) : ℝ) : ℂ) := by
    push_cast; ring
  constructor
  · rintro ⟨h1, h2⟩
    have hP : PhatTilde = (pHatTilde v α η ε k s : ℂ) := by
      change PhatTilde =
        (((s ^ (η - 1) * (s ^ ε + α)) / (s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2) : ℝ) : ℂ)
      rw [Complex.ofReal_div]
      apply eq_div_of_mul_eq hden_ne
      rw [mul_comm, ← hprod_den, ← hprod_num]
      linear_combination ((s ^ ε + α : ℝ) : ℂ) * h1 + (Complex.I * (k : ℂ)) * h2
    refine ⟨hP, ?_⟩
    apply eq_div_of_mul_eq hden_ne
    rw [mul_comm]
    have hJ1 : ((s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 : ℝ) : ℂ) * JhatTilde =
        (((s ^ η : ℝ) : ℂ) * (((s ^ ε + α : ℝ) : ℂ) * JhatTilde)) -
          Complex.I * (k : ℂ) * ((v ^ 2 : ℝ) : ℂ) * (Complex.I * (k : ℂ) * JhatTilde) := by
      rw [← hprod_den]; ring
    rw [hJ1, h2, ← h1]
    have hcancel : ((s ^ η : ℝ) : ℂ) * (Complex.I * (k : ℂ) * ((v ^ 2 : ℝ) : ℂ) * PhatTilde) -
        Complex.I * (k : ℂ) * ((v ^ 2 : ℝ) : ℂ) *
          (((s ^ η : ℝ) : ℂ) * PhatTilde - ((s ^ (η - 1) : ℝ) : ℂ)) =
        Complex.I * (k : ℂ) * ((v ^ 2 * s ^ (η - 1) : ℝ) : ℂ) := by
      push_cast; ring
    exact hcancel
  · rintro ⟨rfl, rfl⟩
    have hQ : (pHatTilde v α η ε k s : ℂ) = ((s ^ (η - 1) * (s ^ ε + α) : ℝ) : ℂ) /
        ((s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 : ℝ) : ℂ) :=
      Complex.ofReal_div _ _
    rw [hQ]
    refine ⟨?_, ?_⟩
    · apply eq_of_sub_eq_zero
      field_simp [hden_ne]
      have h1 : ((s ^ η : ℝ) : ℂ) * ((s ^ (η - 1) * (s ^ ε + α) : ℝ) : ℂ) -
          ((s ^ η * (s ^ ε + α) + v ^ 2 * k ^ 2 : ℝ) : ℂ) * ((s ^ (η - 1) : ℝ) : ℂ) =
          -((k : ℂ) ^ 2 * (v : ℂ) ^ 2 * ((s ^ (η - 1) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [h1]
      push_cast
      linear_combination -((k : ℂ) ^ 2 * (v : ℂ) ^ 2 * ((s ^ (η - 1) : ℝ) : ℂ)) * Complex.I_sq
    · field_simp [hden_ne]
      push_cast
      ring

end Papers.arxiv_2410_10608

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.SimplyActuated
public import Papers.arxiv_2410_08653.PhaseGeometry
public import Papers.arxiv_2410_08653.VirtualConstraints
public import Papers.arxiv_2410_08653.RegularVNHC
public import Papers.arxiv_2410_08653.ConstrainedDynamics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Counterexamples, Sharp Repairs, and Soundness Witnesses (`arXiv:2410.08653v1`)

Counterexamples and sharp repairs for the four verified discrepancies in
`main.tex`, together with Section 3.2 definition soundness
witnesses:
1. `main.tex:520-521` (`thm:vnhc-regularity`): pointwise $dh_{p_a} = 0$ on $\Gamma$ vs. open
   neighborhood `vnhc_regularity_iff` (`pointwiseZeroPaVNHC` on `unitEuclideanSystem`).
2. `main.tex:761-764`: $g(q_u, p_u)$ divides both terms by $m l^2$ (`acrobotGPaperDisplay` on
   `counterAcrobot`; sharp repair: `acrobotGTrue`).
3. `main.tex:969, 977`: endpoint $\delta = \pi / q_{\mathrm{des}} - 1$ yields `.extend` at
   $|q_u| = \pi$ (`oscillationSupervisor_at_pi`, `oscillationSupervisor_at_pi_iff_lt`).
4. `main.tex:1531`: $\cos(r\cos\theta - \cos r)$ breaks $T \circ T^{-1} = \mathrm{id}$
   (`oscPaperInvMomentum`; sharp repair: `oscTrueInvMomentum`).
5. Definition soundness witnesses (`main.tex`, Section 3.2):
   - `uncontrollableCoordVNHC` on `uncontrollableDriftSystem`: $C^\infty$ full-rank constraint
     that fails `IsVNHC` and `IsRegularVNHC` due to uncontrollable drift on $\Gamma$.
   - `nonC2ScalarVNHC` on `unitOneDSystem`: $C^1$ constraint with $dh_p = 0$ and invertible
     `lieDecouplingMatrix` at $(0, 0)$ that fails `HasVectorRelativeDegreeTwoOn` on `{(0, 0)}`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_08653

open Filter Function Set
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise Topology

local instance instErrTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Erratum 1 (`main.tex:520-521`, `thm:vnhc-regularity`) -/

/-- Unit-mass Euclidean mechanical system in $2$ DOFs with $1$ actuator: $D = I_2$, $P = 0$,
and $B = [0; 1]$. -/
noncomputable def unitEuclideanSystem : MechanicalLagrangian 2 1 (fun _ : Fin 2 ↦ false) where
  D _ := 1
  P _ := 0
  B := simplyActuatedInputMatrix (by decide : (1 : ℕ) ≤ 2)
  hk := by decide
  hD_smooth := contDiff_const
  hD_posDef _ := Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isSymm_one fun x hx ↦ by
    rw [show star x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 by
      simp [dotProduct, Fin.sum_univ_two, sq]]
    by_cases hx0 : x 0 = 0
    · rw [hx0, zero_pow two_ne_zero, zero_add]
      exact sq_pos_of_ne_zero fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx0) (sq_nonneg _)
  hP_smooth := contDiff_const
  hB_rank := by
    have hk : (1 : ℕ) ≤ 2 := by decide
    have hGram : (simplyActuatedInputMatrix hk)ᵀ * simplyActuatedInputMatrix hk = 1 := by
      rw [← actProjMatrix_def]; exact actProjMatrix_mul_simplyActuatedInputMatrix hk
    exact le_antisymm (by simpa using (simplyActuatedInputMatrix hk).rank_le_card_width) (by
      simpa [hGram] using Matrix.rank_mul_le_right (simplyActuatedInputMatrix hk)ᵀ
        (simplyActuatedInputMatrix hk))

@[simp] theorem unitEuclideanSystem_D (q : ConfigSpace (fun _ : Fin 2 ↦ false)) :
    unitEuclideanSystem.D q = 1 := by rfl
@[simp] theorem unitEuclideanSystem_P (q : ConfigSpace (fun _ : Fin 2 ↦ false)) :
    unitEuclideanSystem.P q = 0 := by rfl
@[simp] theorem unitEuclideanSystem_B :
    unitEuclideanSystem.B = simplyActuatedInputMatrix unitEuclideanSystem.hk := by rfl

/-- Constraint $h(q, p) = q_1 + p_1^2$: $dh_{p_a} = 0$ holds pointwise on
$\Gamma = \{q_1 = 0, p_1 = 0\}$, yet fails on every open neighborhood of $\Gamma$. -/
noncomputable def pointwiseZeroPaVNHC :
    ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ) → ConfigSpace (fun _ : Fin 1 ↦ false) :=
  fun z ↦ (configSpaceRealEquiv 1).symm (fun _ ↦ configSpaceRealEquiv 2 z.1 1 + z.2 1 ^ 2)

theorem pointwiseZeroPaVNHC_def : pointwiseZeroPaVNHC = fun z ↦
    (configSpaceRealEquiv 1).symm (fun _ ↦ configSpaceRealEquiv 2 z.1 1 + z.2 1 ^ 2) := by rfl
@[simp] theorem pointwiseZeroPaVNHC_apply
    (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)) : pointwiseZeroPaVNHC z =
    (configSpaceRealEquiv 1).symm (fun _ ↦ configSpaceRealEquiv 2 z.1 1 + z.2 1 ^ 2) := by rfl

theorem contMDiff_pointwiseZeroPaVNHC :
    ContMDiff (phaseModel (fun _ : Fin 2 ↦ false)) (configModel (fun _ : Fin 1 ↦ false)) ∞
      pointwiseZeroPaVNHC := by
  rw [← (isLocalDiffeomorph_phaseCover (fun _ : Fin 2 ↦ false)).contMDiff_comp_iff
    (phaseCover_surjective _) le_rfl, show (pointwiseZeroPaVNHC ∘ phaseCover
    (fun _ : Fin 2 ↦ false)) = configCover (fun _ : Fin 1 ↦ false) ∘ fun z : (Fin 2 → ℝ) ×
    (Fin 2 → ℝ) ↦ fun _ : Fin 1 ↦ z.1 1 + z.2 1 ^ 2 from funext fun z ↦
    (configSpaceRealEquiv 1).injective (funext fun _ ↦ by
      simp [phaseCover_apply, configCover_real_eq_symm])]
  have hq1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ))
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
    (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ))
  exact (contMDiff_configCover _).comp (contDiff_pi.mpr fun _ ↦ hq1.add (hp1.pow 2)).contMDiff

private lemma mfderiv_pointwiseZeroPaVNHC_apply
    (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ))
    (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 1) :
    mfderiv (phaseModel (fun _ : Fin 2 ↦ false)) (configModel (fun _ : Fin 1 ↦ false))
      pointwiseZeroPaVNHC z v i = v.1 1 + 2 * z.2 1 * v.2 1 := by
  let zLift : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (configSpaceRealEquiv 2 z.1, z.2)
  let prq1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let prp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  let L0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ := prq1 + (2 * zLift.2 1) • prp1
  have hfd0 := ((prq1.hasFDerivAt (x := zLift)).fun_add
    ((prp1.hasFDerivAt (x := zLift)).fun_mul (prp1.hasFDerivAt (x := zLift)))).congr_fderiv
      (g' := L0) (ContinuousLinearMap.ext fun u ↦ by simp [L0, prq1, prp1, zLift]; ring)
  have hmf : HasMFDerivAt 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
      (configModel (fun _ : Fin 1 ↦ false))
      (pointwiseZeroPaVNHC ∘ phaseCover (fun _ : Fin 2 ↦ false)) zLift
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ L0) := by
    refine TauCeti.hasMFDerivAt_pi fun j ↦ ?_
    have hfn : (fun w ↦ (pointwiseZeroPaVNHC ∘ phaseCover (fun _ : Fin 2 ↦ false)) w j) =
        fun w ↦ coordProj false (prq1 w + prp1 w * prp1 w) := funext fun w ↦ by
      rw [comp_apply, phaseCover_apply, pointwiseZeroPaVNHC_apply]; dsimp only
      rw [configSpaceRealEquiv_symm_apply, configSpaceRealEquiv_apply, configCover_apply,
        coordProj_false, coordProj_false]
      change w.1 1 + w.2 1 ^ 2 = prq1 w + prp1 w * prp1 w; dsimp [prq1, prp1]; ring
    exact hfn ▸ ((hasMFDerivAt_coordProj false _).comp zLift hfd0.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have heq := mfderiv_comp_phaseCover_apply pointwiseZeroPaVNHC zLift v
    ((contMDiff_pointwiseZeroPaVNHC _).mdifferentiableAt (by simp))
  rw [show phaseCover (fun _ : Fin 2 ↦ false) zLift = z by
    rw [phaseCover_apply, configCover_real_eq_symm,
      ContinuousLinearEquiv.symm_apply_apply]] at heq
  rw [heq, hmf.mfderiv]; change L0 v = _; simp [L0, prq1, prp1, zLift]

theorem dh_q_pointwiseZeroPaVNHC (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)) :
    dh_q pointwiseZeroPaVNHC z = Matrix.of ![![0, 1]] := by
  ext i r; fin_cases i; fin_cases r <;> simp [dh_q_apply, mfderiv_pointwiseZeroPaVNHC_apply]

theorem dh_p_pointwiseZeroPaVNHC (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)) :
    dh_p pointwiseZeroPaVNHC z = Matrix.of ![![0, 2 * z.2 1]] := by
  ext i r; fin_cases i; fin_cases r <;> simp [dh_p_apply, mfderiv_pointwiseZeroPaVNHC_apply]

theorem dh_pu_pointwiseZeroPaVNHC (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)) :
    dh_pu unitEuclideanSystem.hk pointwiseZeroPaVNHC z = 0 := by
  ext i l; obtain rfl := Subsingleton.elim i 0; have hl0 : l = 0 := Fin.ext (by omega); subst hl0
  rw [dh_pu_apply, dh_p_pointwiseZeroPaVNHC,
    (Fin.ext (by simp [unactIdx_apply]) : unactIdx unitEuclideanSystem.hk 0 = 0)]; simp

theorem dh_pa_pointwiseZeroPaVNHC (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)) :
    dh_pa unitEuclideanSystem.hk pointwiseZeroPaVNHC z = Matrix.of ![![2 * z.2 1]] := by
  ext i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
  rw [dh_pa_apply, dh_p_pointwiseZeroPaVNHC,
    (Fin.ext (by simp [actIdx_apply]) : actIdx unitEuclideanSystem.hk 0 = 1)]; simp

theorem rank_dh_pointwiseZeroPaVNHC (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ))
    (_ : pointwiseZeroPaVNHC z = 0) :
    (Matrix.fromCols (dh_q pointwiseZeroPaVNHC z) (dh_p pointwiseZeroPaVNHC z)).rank = 1 := by
  let M := Matrix.fromCols (dh_q pointwiseZeroPaVNHC z) (dh_p pointwiseZeroPaVNHC z)
  let col : Matrix (Fin 2 ⊕ Fin 2) (Fin 1) ℝ :=
    Matrix.of fun x _ ↦ if x = Sum.inl 1 then 1 else 0
  exact le_antisymm (by simpa using M.rank_le_card_height) (by
    simpa [show M * col = 1 by ext i j; fin_cases i; fin_cases j; simp [M, col,
      Matrix.mul_apply, dh_q_pointwiseZeroPaVNHC]] using Matrix.rank_mul_le_left M col)

theorem vnhcDriftDeriv_pointwiseZeroPaVNHC
    (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)) :
    vnhcDriftDeriv unitEuclideanSystem pointwiseZeroPaVNHC z = ![z.2 1] := by
  have hfg : mechForceGrad unitEuclideanSystem z.1 z.2 = 0 := by
    rw [← (by rw [configCover_real_eq_symm, ContinuousLinearEquiv.symm_apply_apply] :
      configCover (fun _ : Fin 2 ↦ false) (configSpaceRealEquiv 2 z.1) = z.1),
      mechForceGrad_configCover]
    ext i; rw [vecGrad_apply, show (fun q' : Fin 2 → ℝ ↦ mechHamiltonianLift unitEuclideanSystem
      (q', z.2)) = fun _ ↦ (1 / 2 : ℝ) * dotProduct z.2 z.2 from funext fun _ ↦ by
      simp [mechHamiltonianLift_apply, mechHamiltonian_apply, unitEuclideanSystem_D],
      fderiv_fun_const]; rfl
  rw [vnhcDriftDeriv_apply, unitEuclideanSystem_D, inv_one, Matrix.one_mulVec, hfg, neg_zero,
    Matrix.mulVec_zero, add_zero, dh_q_pointwiseZeroPaVNHC]
  ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem mem_vnhcManifold_pointwiseZeroPaVNHC_iff
    {z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)} :
    z ∈ vnhcManifold unitEuclideanSystem pointwiseZeroPaVNHC ↔
      configSpaceRealEquiv 2 z.1 1 = 0 ∧ z.2 1 = 0 := by
  rw [mem_vnhcManifold_iff, vnhcDriftDeriv_pointwiseZeroPaVNHC]; constructor
  · rintro ⟨hz, hd⟩; have hp1 : z.2 1 = 0 := congrFun hd 0
    have hz' := congrFun (congrArg (configSpaceRealEquiv 1) hz) 0
    simp only [pointwiseZeroPaVNHC_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero,
      Pi.zero_apply] at hz'
    rw [hp1, zero_pow two_ne_zero, add_zero] at hz'; exact ⟨hz', hp1⟩
  · rintro ⟨hq1, hp1⟩; refine ⟨(configSpaceRealEquiv 1).injective ?_, funext fun i ↦ ?_⟩
    · rw [pointwiseZeroPaVNHC_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero]
      ext i; simp [hq1, hp1]
    · obtain rfl := Subsingleton.elim i 0; simp [hp1]

theorem isVNHC_pointwiseZeroPaVNHC : IsVNHC unitEuclideanSystem pointwiseZeroPaVNHC := by
  rw [isVNHC_iff]
  have hm_zero : ∀ q' : Fin 2 → ℝ,
      matGrad (fun q'' ↦ (unitEuclideanSystem.D (configCover (fun _ : Fin 2 ↦ false) q''))⁻¹)
        q' = 0 := fun q' ↦ by
    ext ir c
    rw [matGrad_apply,
      show (fun q'' ↦
          (unitEuclideanSystem.D (configCover (fun _ : Fin 2 ↦ false) q''))⁻¹ ir.2 c) =
        fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) ir.2 c from
        funext fun _ ↦ by rw [unitEuclideanSystem_D, inv_one],
      fderiv_fun_const]
    rfl
  have hv_zero : ∀ q' : Fin 2 → ℝ,
      vecGrad (unitEuclideanSystem.P ∘ configCover (fun _ : Fin 2 ↦ false)) q' = 0 := fun q' ↦ by
    ext i
    rw [vecGrad_apply,
      show unitEuclideanSystem.P ∘ configCover (fun _ : Fin 2 ↦ false) = fun _ ↦ 0 from rfl,
      fderiv_fun_const]
    rfl
  refine ⟨contMDiff_pointwiseZeroPaVNHC.of_le (by simp), rank_dh_pointwiseZeroPaVNHC,
    fun _ ↦ 0, continuous_const, fun z₀ _ ↦ ?_,
    fun J hJ_open hJ_conn h0J q p hcurve h0 t htJ ↦ ?_⟩
  · refine ⟨1, one_pos,
      fun t ↦ (configSpaceRealEquiv 2).symm (configSpaceRealEquiv 2 z₀.1 + t • z₀.2),
      fun _ ↦ z₀.2, Prod.ext (by simp) rfl, ?_⟩
    rw [isMechHamiltonianCurveOn_iff_fullDynamics]
    intro t₀ _
    refine ⟨fun t ↦ configSpaceRealEquiv 2 z₀.1 + t • z₀.2,
      Filter.Eventually.of_forall fun t ↦ configCover_real_eq_symm _, ?_, ?_⟩
    · have hq : HasDerivAt (fun t ↦ configSpaceRealEquiv 2 z₀.1 + t • z₀.2) z₀.2 t₀ := by
        simpa using ((hasDerivAt_id t₀).smul_const z₀.2).const_add (configSpaceRealEquiv 2 z₀.1)
      simpa [unitEuclideanSystem_D] using hq
    · have hp : HasDerivAt (fun _ : ℝ ↦ z₀.2) 0 t₀ := hasDerivAt_const t₀ z₀.2
      rw [hm_zero, hv_zero]
      convert hp using 1
      ext i
      simp
  · have hp_d : ∀ t₀ ∈ J, HasDerivAt p 0 t₀ := fun t₀ ht₀ ↦ by
      obtain ⟨qLift, -, -, hpd⟩ :=
        (isMechHamiltonianCurveOn_iff_fullDynamics _ _ _ _ _).mp hcurve t₀ ht₀
      rw [hm_zero, hv_zero] at hpd
      convert hpd using 1
      ext i
      simp
    have hp_const : ∀ s ∈ J, p s = p 0 := fun s hs ↦
      hJ_open.is_const_of_deriv_eq_zero hJ_conn
        (fun r hr ↦ (hp_d r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hp_d r hr).deriv) hs h0J
    have hq_d : ∀ t₀ ∈ J,
        HasDerivAt (fun s ↦ configSpaceRealEquiv 2 (q s) 1) 0 t₀ := fun t₀ ht₀ ↦ by
      obtain ⟨qLift, hcov, hqd, -⟩ :=
        (isMechHamiltonianCurveOn_iff_fullDynamics _ _ _ _ _).mp hcurve t₀ ht₀
      have hev : (fun s ↦ qLift s 1) =ᶠ[𝓝 t₀] fun s ↦ configSpaceRealEquiv 2 (q s) 1 :=
        hcov.mono fun s hs ↦ congrFun (by
          simpa [configCover_real_eq_symm] using congrArg (configSpaceRealEquiv 2) hs) 1
      have hqd1 := (hasDerivAt_pi.mp hqd 1).congr_of_eventuallyEq hev.symm
      rwa [show ((unitEuclideanSystem.D (q t₀))⁻¹ *ᵥ p t₀) 1 = 0 by
        rw [unitEuclideanSystem_D, inv_one, Matrix.one_mulVec, hp_const t₀ ht₀]
        exact (mem_vnhcManifold_pointwiseZeroPaVNHC_iff.mp h0).2] at hqd1
    have hq_const : configSpaceRealEquiv 2 (q t) 1 = configSpaceRealEquiv 2 (q 0) 1 :=
      hJ_open.is_const_of_deriv_eq_zero hJ_conn
        (fun r hr ↦ (hq_d r hr).differentiableAt.differentiableWithinAt)
        (fun r hr ↦ (hq_d r hr).deriv) htJ h0J
    rw [mem_vnhcManifold_pointwiseZeroPaVNHC_iff] at h0 ⊢
    exact ⟨hq_const.trans h0.1, (congrFun (hp_const t htJ) 1).trans h0.2⟩

theorem dh_pa_pointwiseZeroPaVNHC_eq_zero_on_manifold
    {z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)}
    (hz : z ∈ vnhcManifold unitEuclideanSystem pointwiseZeroPaVNHC) :
    dh_pa unitEuclideanSystem.hk pointwiseZeroPaVNHC z = 0 := by
  ext i j; fin_cases i; fin_cases j
  rw [dh_pa_pointwiseZeroPaVNHC]; simp [(mem_vnhcManifold_pointwiseZeroPaVNHC_iff.mp hz).2]

theorem isUnit_decouplingMatrix_pointwiseZeroPaVNHC_on_manifold
    {z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)}
    (_ : z ∈ vnhcManifold unitEuclideanSystem pointwiseZeroPaVNHC) :
    IsUnit (decouplingMatrix unitEuclideanSystem pointwiseZeroPaVNHC z) := by
  rw [decouplingMatrix_apply, dh_pu_pointwiseZeroPaVNHC, Matrix.zero_mul, sub_zero, matA_apply,
    unitEuclideanSystem_D, inv_one, Matrix.mul_one, dh_q_pointwiseZeroPaVNHC,
    show Matrix.of ![![(0 : ℝ), 1]] * simplyActuatedInputMatrix unitEuclideanSystem.hk = 1 by
      ext i j; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim j 0
      rw [Matrix.mul_apply, Fin.sum_univ_two, simplyActuatedInputMatrix_eq_ite,
        simplyActuatedInputMatrix_eq_ite, (Fin.ext (by simp [actIdx_apply]) :
        actIdx unitEuclideanSystem.hk 0 = 1)]; simp]
  exact isUnit_one

/-- Sharp repair holds via `vnhc_regularity_iff` (`dh_{p_a} = 0` on an open `U ⊇ Γ`). -/
theorem not_isRegularVNHC_pointwiseZeroPaVNHC :
    ¬ IsRegularVNHC unitEuclideanSystem pointwiseZeroPaVNHC := by
  intro hreg
  rw [vnhc_regularity_iff unitEuclideanSystem rfl
    (contMDiff_pointwiseZeroPaVNHC.of_le (by simp)) rank_dh_pointwiseZeroPaVNHC] at hreg
  rcases hreg with ⟨⟨U, hU, hG_U, hpa⟩, -⟩
  let γ : ℝ → ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ) := fun ε ↦ (0, ![0, ε])
  have hγ_cont : Continuous γ := continuous_const.prodMk
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const; exact continuous_id])
  have hγ0 : γ 0 ∈ U := hG_U (mem_vnhcManifold_pointwiseZeroPaVNHC_iff.mpr
    ⟨by dsimp only [γ]; rw [map_zero]; rfl, by simp [γ]⟩)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ_cont) 0 hγ0
  have hzero := hpa (γ (δ / 2)) (hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith))
  rw [dh_pa_pointwiseZeroPaVNHC] at hzero
  have h2 : 2 * (δ / 2) = 0 := congrFun (congrFun hzero 0) 0; linarith

/-! ### 2. Erratum 2 (`main.tex:761-764`, display formula for $g(q_u, p_u)$) -/

/-- Literal display formula for $g(q_u, p_u)$ in `main.tex:761-764` (off by $1/(m l^2)$). -/
noncomputable def acrobotGPaperDisplay (P : Acrobot) (qBar I q_u p_u : ℝ) : ℝ :=
  let q_a := acrobotConstraintF qBar I p_u; let c_a := Real.cos q_a
  (1 + c_a) * p_u / (P.m * P.l ^ 2 * (3 + 2 * c_a)) - P.m * P.g * P.l * qBar * I *
    (2 - c_a ^ 2) * (2 * Real.sin q_u + Real.sin (q_u + q_a)) /
    ((3 + 2 * c_a) * (1 + I ^ 2 * p_u ^ 2))

theorem acrobotGPaperDisplay_def : acrobotGPaperDisplay = fun P qBar I q_u p_u ↦
    let q_a := acrobotConstraintF qBar I p_u; let c_a := Real.cos q_a
    (1 + c_a) * p_u / (P.m * P.l ^ 2 * (3 + 2 * c_a)) - P.m * P.g * P.l * qBar * I *
      (2 - c_a ^ 2) * (2 * Real.sin q_u + Real.sin (q_u + q_a)) /
      ((3 + 2 * c_a) * (1 + I ^ 2 * p_u ^ 2)) := by rfl
@[simp] theorem acrobotGPaperDisplay_apply (P : Acrobot) (qBar I q_u p_u : ℝ) :
    acrobotGPaperDisplay P qBar I q_u p_u =
      (let q_a := acrobotConstraintF qBar I p_u; let c_a := Real.cos q_a
      (1 + c_a) * p_u / (P.m * P.l ^ 2 * (3 + 2 * c_a)) - P.m * P.g * P.l * qBar * I *
        (2 - c_a ^ 2) * (2 * Real.sin q_u + Real.sin (q_u + q_a)) /
        ((3 + 2 * c_a) * (1 + I ^ 2 * p_u ^ 2))) := by rfl

theorem acrobotGPaperDisplay_eq_div_inertiaScale (P : Acrobot) (qBar I q_u p_u : ℝ) :
    acrobotGPaperDisplay P qBar I q_u p_u =
      (1 / (P.m * P.l ^ 2)) * acrobotGTrue P qBar I q_u p_u := by
  have hi : 1 + I ^ 2 * p_u ^ 2 ≠ 0 := by positivity
  have hc3 : 3 + 2 * Real.cos (acrobotConstraintF qBar I p_u) ≠ 0 := by
    linarith [Real.neg_one_le_cos (acrobotConstraintF qBar I p_u)]
  rw [acrobotGPaperDisplay_apply, acrobotGTrue_apply]; field_simp [P.hm.ne', P.hl.ne', hc3, hi]

theorem acrobotGTrue_drift_identity (P : Acrobot) (qBar I q_u p_u : ℝ) :
    let q_a := acrobotConstraintF qBar I p_u
    let q_cfg : AcrobotAngles :=
      ((q_u : AddCircle (2 * Real.pi)), (q_a : AddCircle (2 * Real.pi)))
    (acrobotInertiaInv P q_cfg *ᵥ ![p_u, acrobotGTrue P qBar I q_u p_u]) 1 =
      (qBar * I / (1 + I ^ 2 * p_u ^ 2)) *
        (acrobotConstrainedFieldLift P qBar I (q_u, p_u)).2 := by
  dsimp only; rw [acrobotInertiaInv_apply, Matrix.smul_mulVec, acrobotGTrue_apply,
    acrobotConstrainedFieldLift_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, angleCos_coe]
  have hi : 1 + I ^ 2 * p_u ^ 2 ≠ 0 := by positivity
  have hc3 : 3 + 2 * Real.cos (acrobotConstraintF qBar I p_u) ≠ 0 := by
    linarith [Real.neg_one_le_cos (acrobotConstraintF qBar I p_u)]
  have hd : 2 - Real.cos (acrobotConstraintF qBar I p_u) ^ 2 ≠ 0 := by
    linarith [Real.cos_sq_le_one (acrobotConstraintF qBar I p_u)]
  field_simp [P.hm.ne', P.hl.ne', hc3, hi, hd]; ring

/-- Concrete physical acrobot with $m = 1$, $l = 2$, $g = 1$ ($m l^2 = 4 \neq 1$). -/
def counterAcrobot : Acrobot :=
  { m := 1, l := 2, g := 1, hm := by norm_num, hl := by norm_num, hg := by norm_num }
@[simp] theorem counterAcrobot_m : counterAcrobot.m = 1 := by rfl
@[simp] theorem counterAcrobot_l : counterAcrobot.l = 2 := by rfl
@[simp] theorem counterAcrobot_g : counterAcrobot.g = 1 := by rfl

theorem acrobotGPaperDisplay_ne_acrobotGTrue :
    acrobotGPaperDisplay counterAcrobot 1 1 0 1 ≠ acrobotGTrue counterAcrobot 1 1 0 1 := by
  have hg_ne : acrobotGTrue counterAcrobot 1 1 0 1 ≠ 0 := by
    rw [acrobotGTrue_apply, acrobotConstraintF_apply]; dsimp only
    rw [show (1 : ℝ) * Real.arctan (1 * 1) = Real.pi / 4 by
        rw [one_mul, mul_one, Real.arctan_one],
      zero_add, Real.sin_zero, Real.cos_pi_div_four, Real.sin_pi_div_four,
      counterAcrobot_m, counterAcrobot_l, counterAcrobot_g]
    simp only [mul_zero, zero_add]; intro heq
    have hpos : 0 < 3 + 2 * (Real.sqrt 2 / 2) := by positivity
    have hmul := congrArg (· * (2 * (3 + 2 * (Real.sqrt 2 / 2)))) heq
    rw [zero_mul] at hmul; field_simp [hpos.ne'] at hmul
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  rw [acrobotGPaperDisplay_eq_div_inertiaScale, counterAcrobot_m, counterAcrobot_l]
  intro h; exact hg_ne (by linarith)

theorem acrobotGPaperDisplay_fullField_ne_constrainedField :
    (acrobotFullField counterAcrobot 0 (0, acrobotConstraintF 1 1 1)
      ![1, acrobotGPaperDisplay counterAcrobot 1 1 0 1]).1.1 ≠
      (acrobotConstrainedFieldLift counterAcrobot 1 1 (0, 1)).1 := by
  rw [← (acrobotConstrainedFieldLift_eq_fullField counterAcrobot 1 1 (0, 1)).1,
    acrobotFullField_apply, acrobotFullField_apply]; dsimp only
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]; intro heq
  have hc01 : acrobotInertiaInv counterAcrobot
      (((0 : ℝ) : AddCircle (2 * Real.pi)), (acrobotConstraintF 1 1 1 : AddCircle (2 * Real.pi)))
      0 1 ≠ 0 := by
    rw [acrobotInertiaInv_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hm := counterAcrobot.hm; have hl := counterAcrobot.hl
    have hd : 0 < 2 - angleCos (acrobotConstraintF 1 1 1 : AddCircle (2 * Real.pi)) ^ 2 := by
      linarith [one_le_two_sub_cos_sq (acrobotConstraintF 1 1 1 : AddCircle (2 * Real.pi))]
    have hc_pos : 0 < 1 + angleCos (acrobotConstraintF 1 1 1 : AddCircle (2 * Real.pi)) := by
      rw [angleCos_coe, acrobotConstraintF_apply, one_mul, mul_one, Real.arctan_one,
        Real.cos_pi_div_four]; positivity
    exact mul_ne_zero (by positivity) (neg_ne_zero.mpr hc_pos.ne')
  exact acrobotGPaperDisplay_ne_acrobotGTrue (mul_left_cancel₀ hc01 (by linarith))

theorem acrobotGPaperDisplay_violates_drift :
    let q_a := acrobotConstraintF 1 1 1
    let q_cfg : AcrobotAngles := ((0 : AddCircle (2 * Real.pi)), (q_a : AddCircle (2 * Real.pi)))
    (acrobotInertiaInv counterAcrobot q_cfg *ᵥ
      ![1, acrobotGPaperDisplay counterAcrobot 1 1 0 1]) 1 ≠
      (1 * 1 / (1 + 1 ^ 2 * 1 ^ 2)) *
        (acrobotConstrainedFieldLift counterAcrobot 1 1 (0, 1)).2 := by
  dsimp only; rw [← acrobotGTrue_drift_identity counterAcrobot 1 1 0 1]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]; intro heq
  rw [show ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0 from Real.Angle.coe_zero] at heq
  have hc11 : acrobotInertiaInv counterAcrobot
      (0, (acrobotConstraintF 1 1 1 : AddCircle (2 * Real.pi))) 1 1 ≠ 0 := by
    rw [acrobotInertiaInv_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hm := counterAcrobot.hm; have hl := counterAcrobot.hl
    have hc3 : 0 < 3 + 2 * angleCos (acrobotConstraintF 1 1 1 : AddCircle (2 * Real.pi)) := by
      rw [angleCos_coe]; linarith [Real.neg_one_le_cos (acrobotConstraintF 1 1 1)]
    have hd : 0 < 2 - angleCos (acrobotConstraintF 1 1 1 : AddCircle (2 * Real.pi)) ^ 2 := by
      linarith [one_le_two_sub_cos_sq (acrobotConstraintF 1 1 1 : AddCircle (2 * Real.pi))]
    exact mul_ne_zero (by positivity) hc3.ne'
  exact acrobotGPaperDisplay_ne_acrobotGTrue (mul_left_cancel₀ hc11 (by linarith))

/-! ### 3. Erratum 3 (`main.tex:969, 977`, oscillation supervisor endpoint) -/

theorem oscillationSupervisor_endpoint_eq_extend {qDes : ℝ} (hq_pos : 0 < qDes)
    (hq_le : qDes ≤ Real.pi) :
    oscillationSupervisor qDes (Real.pi / qDes - 1) Real.pi = .extend := by
  rw [oscillationSupervisor_eq_extend_iff, abs_of_pos Real.pi_pos]
  have hup : (1 + (Real.pi / qDes - 1)) * qDes = Real.pi := by field_simp [hq_pos.ne']; ring
  have hlo : (1 - (Real.pi / qDes - 1)) * qDes = 2 * qDes - Real.pi := by
    field_simp [hq_pos.ne']; ring
  exact ⟨by linarith, by linarith⟩

theorem oscillationSupervisor_pi_div_two_one_pi :
    oscillationSupervisor (Real.pi / 2) 1 Real.pi = .extend :=
  (show Real.pi / (Real.pi / 2) - 1 = 1 by field_simp [Real.pi_ne_zero]; ring) ▸
    oscillationSupervisor_endpoint_eq_extend (half_pos Real.pi_pos) (by linarith [Real.pi_pos])

theorem oscillationSupervisor_endpoint_witness :
    Real.pi / 2 ∈ Ioo 0 Real.pi ∧ Real.pi / (Real.pi / 2) - 1 = 1 ∧
      oscillationSupervisor (Real.pi / 2) 1 Real.pi = .extend ∧
      oscillationSupervisor (Real.pi / 2) 1 Real.pi ≠ .dissipate :=
  ⟨⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩,
    by field_simp [Real.pi_ne_zero]; ring, oscillationSupervisor_pi_div_two_one_pi,
    by rw [oscillationSupervisor_pi_div_two_one_pi]; decide⟩

theorem oscillationSupervisor_at_pi_iff_lt {qDes δ : ℝ} (hq_pos : 0 < qDes)
    (hδ_nonneg : 0 ≤ δ) :
    oscillationSupervisor qDes δ Real.pi = .dissipate ↔ δ < Real.pi / qDes - 1 := by
  refine ⟨fun h ↦ ?_, oscillationSupervisor_at_pi hq_pos hδ_nonneg⟩
  rw [oscillationSupervisor_apply, abs_of_pos Real.pi_pos] at h
  split_ifs at h with h1 h2; rw [lt_sub_iff_add_lt, lt_div_iff₀ hq_pos]; nlinarith

/-! ### 4. Erratum 4 (`main.tex:1531`, mis-parenthesized $T^{-1}$ momentum) -/

/-- Literal inverse momentum formula in `main.tex:1531` ($\cos(r \cos\theta - \cos r)$). -/
noncomputable def oscPaperInvMomentum (P : Acrobot) (r θ : ℝ) : ℝ :=
  -Real.sign (Real.sin θ) *
    Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3 * Real.cos (r * Real.cos θ - Real.cos r))

theorem oscPaperInvMomentum_def : oscPaperInvMomentum = fun P r θ ↦ -Real.sign (Real.sin θ) *
    Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3 * Real.cos (r * Real.cos θ - Real.cos r)) := by rfl
@[simp] theorem oscPaperInvMomentum_apply (P : Acrobot) (r θ : ℝ) :
    oscPaperInvMomentum P r θ = -Real.sign (Real.sin θ) *
      Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3 * Real.cos (r * Real.cos θ - Real.cos r)) := by rfl

/-- Corrected inverse momentum component of $T^{-1}(r, \theta)$ (`main.tex:1531`). -/
noncomputable def oscTrueInvMomentum (P : Acrobot) (r θ : ℝ) : ℝ :=
  -Real.sign (Real.sin θ) *
    Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3 * (Real.cos (r * Real.cos θ) - Real.cos r))

theorem oscTrueInvMomentum_def : oscTrueInvMomentum = fun P r θ ↦ -Real.sign (Real.sin θ) *
    Real.sqrt (30 * P.m ^ 2 * P.g * P.l ^ 3 * (Real.cos (r * Real.cos θ) - Real.cos r)) := by rfl
@[simp] theorem oscTrueInvMomentum_apply (P : Acrobot) (r θ : ℝ) :
    oscTrueInvMomentum P r θ = -Real.sign (Real.sin θ) * Real.sqrt
      (30 * P.m ^ 2 * P.g * P.l ^ 3 * (Real.cos (r * Real.cos θ) - Real.cos r)) := by rfl

/-- Forward radial coordinate $r(q_u, p_u)$ of $T$ (`eq:T1`, `main.tex:1517`). -/
noncomputable def oscForwardR (P : Acrobot) (q_u p_u : ℝ) : ℝ :=
  Real.arccos (Real.cos q_u - p_u ^ 2 / (30 * P.m ^ 2 * P.g * P.l ^ 3))

theorem oscForwardR_def : oscForwardR = fun P q_u p_u ↦
    Real.arccos (Real.cos q_u - p_u ^ 2 / (30 * P.m ^ 2 * P.g * P.l ^ 3)) := by rfl
@[simp] theorem oscForwardR_apply (P : Acrobot) (q_u p_u : ℝ) : oscForwardR P q_u p_u =
    Real.arccos (Real.cos q_u - p_u ^ 2 / (30 * P.m ^ 2 * P.g * P.l ^ 3)) := by rfl

private lemma cos_one_bounds : (1 / 2 : ℝ) < Real.cos 1 ∧ Real.cos 1 < 1 ∧
    (1 / 2 : ℝ) < Real.cos (Real.cos 1) ∧ Real.cos (Real.cos 1) ≤ 1 := by
  have hpi3 : (1 : ℝ) < Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hpi : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
  have h1 : (1 / 2 : ℝ) < Real.cos 1 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩ ⟨by linarith, hpi⟩ hpi3
  have h2 : Real.cos 1 < 1 := by
    calc Real.cos 1 < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨zero_le_one, by linarith⟩ zero_lt_one
      _ = 1 := Real.cos_zero
  have h3 : (1 / 2 : ℝ) < Real.cos (Real.cos 1) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hpi⟩ (by linarith)
  exact ⟨h1, h2, h3, Real.cos_le_one _⟩

theorem oscPaperInvMomentum_ne_true_formula :
    (1 : ℝ) ∈ Ioo 0 Real.pi ∧
      oscPaperInvMomentum unitAcrobot 1 (Real.pi / 2) ≠ -Real.sin (Real.pi / 2) * Real.sqrt
        (30 * unitAcrobot.m ^ 2 * unitAcrobot.g * unitAcrobot.l ^ 3 *
          (Real.cos (1 * Real.cos (Real.pi / 2)) - Real.cos 1)) := by
  refine ⟨⟨zero_lt_one, by linarith [Real.pi_gt_three]⟩, ?_⟩
  rw [oscPaperInvMomentum_apply, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sign_one,
    mul_zero, zero_sub, Real.cos_neg, Real.cos_zero]
  obtain ⟨h1, h2, h3, _⟩ := cos_one_bounds
  have hm := unitAcrobot.hm; have hg := unitAcrobot.hg; have hl := unitAcrobot.hl
  have hC : 0 < 30 * unitAcrobot.m ^ 2 * unitAcrobot.g * unitAcrobot.l ^ 3 := by positivity
  linarith [Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left (by linarith : 1 - Real.cos 1 < Real.cos (Real.cos 1)) hC)]

theorem oscForwardR_comp_oscPaperInvMomentum_ne :
    oscForwardR unitAcrobot (1 * Real.cos (Real.pi / 2))
      (oscPaperInvMomentum unitAcrobot 1 (Real.pi / 2)) ≠ 1 := by
  rw [oscForwardR_apply, oscPaperInvMomentum_apply, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.sign_one, mul_zero, zero_sub, Real.cos_neg, Real.cos_zero]
  obtain ⟨h1, h2, h3, h4⟩ := cos_one_bounds
  have hm := unitAcrobot.hm; have hg := unitAcrobot.hg; have hl := unitAcrobot.hl
  have hC : 0 < 30 * unitAcrobot.m ^ 2 * unitAcrobot.g * unitAcrobot.l ^ 3 := by positivity
  have hsq : (-1 * Real.sqrt (30 * unitAcrobot.m ^ 2 * unitAcrobot.g * unitAcrobot.l ^ 3 *
      Real.cos (Real.cos 1))) ^ 2 =
      30 * unitAcrobot.m ^ 2 * unitAcrobot.g * unitAcrobot.l ^ 3 * Real.cos (Real.cos 1) := by
    rw [neg_one_mul, neg_sq, Real.sq_sqrt (by positivity)]
  rw [hsq, mul_div_cancel_left₀ _ hC.ne']
  intro heq; have hcos_eq := congrArg Real.cos heq
  rw [Real.cos_arccos (by linarith) (by linarith)] at hcos_eq; linarith

theorem oscForwardR_comp_oscTrueInvMomentum (P : Acrobot) {r : ℝ} (hr0 : 0 ≤ r)
    (hrpi : r ≤ Real.pi) (θ : ℝ) :
    oscForwardR P (r * Real.cos θ) (oscTrueInvMomentum P r θ) = r := by
  have hm := P.hm; have hg := P.hg; have hl := P.hl
  have hC : 0 < 30 * P.m ^ 2 * P.g * P.l ^ 3 := by positivity
  have habs : |r * Real.cos θ| ≤ r := by
    rw [abs_mul, abs_of_nonneg hr0]; exact mul_le_of_le_one_right hr0 (Real.abs_cos_le_one θ)
  have hdiff_nonneg : 0 ≤ Real.cos (r * Real.cos θ) - Real.cos r := sub_nonneg.mpr <| by
    rw [← Real.cos_abs (r * Real.cos θ)]
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs.trans hrpi⟩ ⟨hr0, hrpi⟩ habs
  have hsq : (oscTrueInvMomentum P r θ) ^ 2 =
      30 * P.m ^ 2 * P.g * P.l ^ 3 * (Real.cos (r * Real.cos θ) - Real.cos r) := by
    rw [oscTrueInvMomentum_apply]
    by_cases hsin : Real.sin θ = 0
    · rcases (sq_eq_one_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq θ, hsin]) :
        Real.cos θ = 1 ∨ Real.cos θ = -1) with h | h <;> simp [h]
    · have hsign_sq : (Real.sign (Real.sin θ)) ^ 2 = 1 := by
        rcases lt_or_gt_of_ne hsin with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
      rw [mul_pow, neg_sq, hsign_sq, one_mul, Real.sq_sqrt (by positivity)]
  rw [oscForwardR_apply, hsq, mul_div_cancel_left₀ _ hC.ne', sub_sub_cancel]
  exact Real.arccos_cos hr0 hrpi

/-! ### 5. Definition Soundness Witnesses (Section 3.2) -/

/-- Unit-inertia 2-DOF system with unstable unactuated potential $P(q) = -q_0$ and
$B = [0; 1]$ (`D = I_2`, $k = 1$). -/
noncomputable def uncontrollableDriftSystem :
    MechanicalLagrangian 2 1 (fun _ : Fin 2 ↦ false) where
  D _ := 1
  P q := -configSpaceRealEquiv 2 q 0
  B := simplyActuatedInputMatrix (by decide : (1 : ℕ) ≤ 2)
  hk := by decide
  hD_smooth := contDiff_const
  hD_posDef _ := unitEuclideanSystem.hD_posDef 0
  hP_smooth := by
    have hP_eq : (fun q : ConfigSpace (fun _ : Fin 2 ↦ false) ↦ -configSpaceRealEquiv 2 q 0) ∘
        configCover (fun _ : Fin 2 ↦ false) = fun q : Fin 2 → ℝ ↦ -q 0 := funext fun q ↦ by
      simp
    rw [hP_eq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.neg
  hB_rank := unitEuclideanSystem.hB_rank

@[simp] theorem uncontrollableDriftSystem_D (q : ConfigSpace (fun _ : Fin 2 ↦ false)) :
    uncontrollableDriftSystem.D q = 1 := by rfl
@[simp] theorem uncontrollableDriftSystem_P (q : ConfigSpace (fun _ : Fin 2 ↦ false)) :
    uncontrollableDriftSystem.P q = -configSpaceRealEquiv 2 q 0 := by rfl
@[simp] theorem uncontrollableDriftSystem_B :
    uncontrollableDriftSystem.B = simplyActuatedInputMatrix uncontrollableDriftSystem.hk := by rfl

/-- Unactuated coordinate constraint $h(q, p) = q_0$ on
`ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)`. -/
noncomputable def uncontrollableCoordVNHC :
    ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ) → ConfigSpace (fun _ : Fin 1 ↦ false) :=
  fun z ↦ (configSpaceRealEquiv 1).symm (fun _ ↦ configSpaceRealEquiv 2 z.1 0)

theorem uncontrollableCoordVNHC_def : uncontrollableCoordVNHC = fun z ↦
    (configSpaceRealEquiv 1).symm (fun _ ↦ configSpaceRealEquiv 2 z.1 0) := by rfl
@[simp] theorem uncontrollableCoordVNHC_apply
    (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)) : uncontrollableCoordVNHC z =
    (configSpaceRealEquiv 1).symm (fun _ ↦ configSpaceRealEquiv 2 z.1 0) := by rfl

theorem contMDiff_uncontrollableCoordVNHC :
    ContMDiff (phaseModel (fun _ : Fin 2 ↦ false)) (configModel (fun _ : Fin 1 ↦ false)) ∞
      uncontrollableCoordVNHC := by
  rw [← (isLocalDiffeomorph_phaseCover (fun _ : Fin 2 ↦ false)).contMDiff_comp_iff
    (phaseCover_surjective _) le_rfl, show (uncontrollableCoordVNHC ∘ phaseCover
    (fun _ : Fin 2 ↦ false)) = configCover (fun _ : Fin 1 ↦ false) ∘ fun z : (Fin 2 → ℝ) ×
    (Fin 2 → ℝ) ↦ fun _ : Fin 1 ↦ z.1 0 from funext fun z ↦
    (configSpaceRealEquiv 1).injective (funext fun _ ↦ by
      simp [phaseCover_apply, configCover_real_eq_symm])]
  have hq0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : (Fin 2 → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ))
  exact (contMDiff_configCover _).comp (contDiff_pi.mpr fun _ ↦ hq0).contMDiff

private lemma mfderiv_uncontrollableCoordVNHC_apply
    (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ))
    (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 1) :
    mfderiv (phaseModel (fun _ : Fin 2 ↦ false)) (configModel (fun _ : Fin 1 ↦ false))
      uncontrollableCoordVNHC z v i = v.1 0 := by
  let zLift : (Fin 2 → ℝ) × (Fin 2 → ℝ) := (configSpaceRealEquiv 2 z.1, z.2)
  let prq0 : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))
  have hmf : HasMFDerivAt 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ))
      (configModel (fun _ : Fin 1 ↦ false))
      (uncontrollableCoordVNHC ∘ phaseCover (fun _ : Fin 2 ↦ false)) zLift
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ prq0) := by
    refine TauCeti.hasMFDerivAt_pi fun j ↦ ?_
    have hfn : (fun w ↦ (uncontrollableCoordVNHC ∘ phaseCover (fun _ : Fin 2 ↦ false)) w j) =
        fun w ↦ coordProj false (prq0 w) := funext fun w ↦ by
      rw [comp_apply, phaseCover_apply, uncontrollableCoordVNHC_apply]; dsimp only
      rw [configSpaceRealEquiv_symm_apply, configSpaceRealEquiv_apply, configCover_apply,
        coordProj_false, coordProj_false]; rfl
    exact hfn ▸ ((hasMFDerivAt_coordProj false _).comp zLift
      prq0.hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  have heq := mfderiv_comp_phaseCover_apply uncontrollableCoordVNHC zLift v
    ((contMDiff_uncontrollableCoordVNHC _).mdifferentiableAt (by simp))
  rw [show phaseCover (fun _ : Fin 2 ↦ false) zLift = z by
    rw [phaseCover_apply, configCover_real_eq_symm,
      ContinuousLinearEquiv.symm_apply_apply]] at heq
  rw [heq, hmf.mfderiv]; rfl

theorem dh_q_uncontrollableCoordVNHC (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)) :
    dh_q uncontrollableCoordVNHC z = Matrix.of ![![1, 0]] := by
  ext i r; fin_cases i; fin_cases r <;> simp [dh_q_apply, mfderiv_uncontrollableCoordVNHC_apply]

theorem dh_p_uncontrollableCoordVNHC (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)) :
    dh_p uncontrollableCoordVNHC z = 0 := by
  ext i r; fin_cases i; fin_cases r <;> simp [dh_p_apply, mfderiv_uncontrollableCoordVNHC_apply]

theorem vnhcDriftDeriv_uncontrollableCoordVNHC
    (z : ConfigSpace (fun _ : Fin 2 ↦ false) × (Fin 2 → ℝ)) :
    vnhcDriftDeriv uncontrollableDriftSystem uncontrollableCoordVNHC z = ![z.2 0] := by
  rw [vnhcDriftDeriv_apply, uncontrollableDriftSystem_D, inv_one, Matrix.one_mulVec,
    dh_p_uncontrollableCoordVNHC, Matrix.zero_mulVec, add_zero, dh_q_uncontrollableCoordVNHC]
  ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem zero_mem_vnhcManifold_uncontrollableCoordVNHC :
    ((0 : ConfigSpace (fun _ : Fin 2 ↦ false)), (0 : Fin 2 → ℝ)) ∈
      vnhcManifold uncontrollableDriftSystem uncontrollableCoordVNHC := by
  rw [mem_vnhcManifold_iff, vnhcDriftDeriv_uncontrollableCoordVNHC]
  refine ⟨(configSpaceRealEquiv 1).injective ?_, by
    ext i; obtain rfl := Subsingleton.elim i 0; simp⟩
  rw [uncontrollableCoordVNHC_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero]
  ext i; simp; rfl

theorem not_isVNHC_uncontrollableCoordVNHC :
    ¬ IsVNHC uncontrollableDriftSystem uncontrollableCoordVNHC := by
  intro hV
  rw [isVNHC_iff] at hV
  rcases hV with ⟨-, -, τ, -, hex, hinv⟩
  obtain ⟨δ, hδ, q, p, h0, hcurve⟩ :=
    hex (0, 0) zero_mem_vnhcManifold_uncontrollableCoordVNHC
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  obtain ⟨qLift, -, -, hpd⟩ :=
    (isMechHamiltonianCurveOn_iff_fullDynamics _ _ _ _ _).mp hcurve 0 h0_mem
  have hm_zero : matGrad (fun q' ↦ (uncontrollableDriftSystem.D
      (configCover (fun _ : Fin 2 ↦ false) q'))⁻¹) (qLift 0) = 0 := by
    ext ir c
    rw [matGrad_apply, show (fun q' ↦ (uncontrollableDriftSystem.D (configCover
        (fun _ : Fin 2 ↦ false) q'))⁻¹ ir.2 c) =
      fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) ir.2 c from
        funext fun _ ↦ by rw [uncontrollableDriftSystem_D, inv_one],
      fderiv_fun_const]
    rfl
  have hv_zero : vecGrad (uncontrollableDriftSystem.P ∘ configCover (fun _ : Fin 2 ↦ false))
      (qLift 0) 0 = -1 := by
    let pr0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
      -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
    have hP_eq : uncontrollableDriftSystem.P ∘ configCover (fun _ : Fin 2 ↦ false) = pr0 :=
      funext fun q' ↦ by simp [pr0, configCover_real_eq_symm]
    rw [vecGrad_apply, hP_eq, pr0.hasFDerivAt.fderiv]
    simp [pr0]
  have hB0 : (uncontrollableDriftSystem.B *ᵥ τ (q 0, p 0)) 0 = 0 := by
    rw [uncontrollableDriftSystem_B]
    have h0_unact : (0 : Fin 2) = unactIdx uncontrollableDriftSystem.hk 0 := by
      rw [unactIdx_apply]; rfl
    rw [h0_unact]
    exact simplyActuatedInputMatrix_mulVec_unactIdx _ _ 0
  have hp0_one : HasDerivAt (fun t ↦ p t 0) 1 0 := by
    have hpd0 := hasDerivAt_pi.mp hpd 0
    rw [hm_zero] at hpd0
    refine hpd0.congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.mul_zero, Matrix.zero_mulVec,
      Pi.zero_apply, smul_zero, zero_sub, hv_zero, hB0, neg_neg, add_zero]
  have hinv_Ioo : ∀ t ∈ Ioo (-δ) δ,
      (q t, p t) ∈ vnhcManifold uncontrollableDriftSystem uncontrollableCoordVNHC :=
    hinv (Ioo (-δ) δ) isOpen_Ioo isPreconnected_Ioo h0_mem q p hcurve
      (h0 ▸ zero_mem_vnhcManifold_uncontrollableCoordVNHC)
  have hev : (fun t ↦ p t 0) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with t ht
    have hdrift := (mem_vnhcManifold_iff.mp (hinv_Ioo t ht)).2
    rw [vnhcDriftDeriv_uncontrollableCoordVNHC] at hdrift
    exact congrFun hdrift 0
  have hp0_zero : HasDerivAt (fun t ↦ p t 0) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  exact one_ne_zero (hp0_one.unique hp0_zero)

theorem not_isRegularVNHC_uncontrollableCoordVNHC :
    ¬ IsRegularVNHC uncontrollableDriftSystem uncontrollableCoordVNHC :=
  fun hreg ↦ not_isVNHC_uncontrollableCoordVNHC ((isRegularVNHC_iff _ _).mp hreg).1

/-- Unit-mass 1-DOF fully actuated mechanical system (`D = I_1`, `P = 0`, `B = I_1`). -/
noncomputable def unitOneDSystem : MechanicalLagrangian 1 1 (fun _ : Fin 1 ↦ false) where
  D _ := 1
  P _ := 0
  B := simplyActuatedInputMatrix (by decide : (1 : ℕ) ≤ 1)
  hk := by decide
  hD_smooth := contDiff_const
  hD_posDef _ := Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isSymm_one fun x hx ↦ by
    rw [show star x ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) = x 0 ^ 2 by simp [dotProduct, sq]]
    exact sq_pos_of_ne_zero fun h0 ↦ hx (funext fun i ↦ by
      obtain rfl := Subsingleton.elim i 0; exact h0)
  hP_smooth := contDiff_const
  hB_rank := by
    have hk : (1 : ℕ) ≤ 1 := by decide
    have hGram : (simplyActuatedInputMatrix hk)ᵀ * simplyActuatedInputMatrix hk = 1 := by
      rw [← actProjMatrix_def]; exact actProjMatrix_mul_simplyActuatedInputMatrix hk
    exact le_antisymm (by simpa using (simplyActuatedInputMatrix hk).rank_le_card_width) (by
      simpa [hGram] using Matrix.rank_mul_le_right (simplyActuatedInputMatrix hk)ᵀ
        (simplyActuatedInputMatrix hk))

@[simp] theorem unitOneDSystem_D (q : ConfigSpace (fun _ : Fin 1 ↦ false)) :
    unitOneDSystem.D q = 1 := by rfl
@[simp] theorem unitOneDSystem_P (q : ConfigSpace (fun _ : Fin 1 ↦ false)) :
    unitOneDSystem.P q = 0 := by rfl
@[simp] theorem unitOneDSystem_B :
    unitOneDSystem.B = simplyActuatedInputMatrix unitOneDSystem.hk := by rfl

/-- $C^1$-but-not-$C^2$ constraint $h(q, p) = q_0 + q_0 |q_0|$ on
`ConfigSpace (fun _ : Fin 1 ↦ false) × (Fin 1 → ℝ)`. -/
noncomputable def nonC2ScalarVNHC :
    ConfigSpace (fun _ : Fin 1 ↦ false) × (Fin 1 → ℝ) → ConfigSpace (fun _ : Fin 1 ↦ false) :=
  fun z ↦ (configSpaceRealEquiv 1).symm
    (fun _ ↦ let x := configSpaceRealEquiv 1 z.1 0; x + x * |x|)

theorem nonC2ScalarVNHC_def : nonC2ScalarVNHC = fun z ↦ (configSpaceRealEquiv 1).symm
    (fun _ ↦ let x := configSpaceRealEquiv 1 z.1 0; x + x * |x|) := by rfl
@[simp] theorem nonC2ScalarVNHC_apply
    (z : ConfigSpace (fun _ : Fin 1 ↦ false) × (Fin 1 → ℝ)) : nonC2ScalarVNHC z =
    (configSpaceRealEquiv 1).symm
      (fun _ ↦ let x := configSpaceRealEquiv 1 z.1 0; x + x * |x|) := by rfl

private lemma hasDerivAt_id_add_mul_abs (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t + t * |t|) (1 + 2 * |x|) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun t : ℝ ↦ t + t * |t|) =ᶠ[𝓝 x] fun t ↦ t - t * t := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
      simp [abs_of_neg ht]; ring
    have hd : HasDerivAt (fun t : ℝ ↦ t - t * t) (1 - (1 * x + x * 1)) x :=
      (hasDerivAt_id x).sub ((hasDerivAt_id x).mul (hasDerivAt_id x))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_neg hx]; ring
  · have hmul : HasDerivAt (fun t : ℝ ↦ t * |t|) 0 0 := by
      rw [hasDerivAt_iff_tendsto]
      refine squeeze_zero (fun _ ↦ by positivity) (fun t ↦ ?_)
        (by simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto)
      by_cases ht : t = 0
      · subst ht; simp
      · simp only [sub_zero, smul_zero, mul_zero, abs_zero, Real.norm_eq_abs, abs_mul, abs_abs]
        rw [← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr ht).ne', one_mul]
    simpa using (hasDerivAt_id (0 : ℝ)).fun_add hmul
  · have hev : (fun t : ℝ ↦ t + t * |t|) =ᶠ[𝓝 x] fun t ↦ t + t * t := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      simp [abs_of_pos ht]
    have hd : HasDerivAt (fun t : ℝ ↦ t + t * t) (1 + (1 * x + x * 1)) x :=
      (hasDerivAt_id x).add ((hasDerivAt_id x).mul (hasDerivAt_id x))
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hx]; ring

private lemma mfderiv_nonC2ScalarVNHC_apply
    (z : ConfigSpace (fun _ : Fin 1 ↦ false) × (Fin 1 → ℝ))
    (v : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1) :
    mfderiv (phaseModel (fun _ : Fin 1 ↦ false)) (configModel (fun _ : Fin 1 ↦ false))
      nonC2ScalarVNHC z v i = (1 + 2 * |configSpaceRealEquiv 1 z.1 0|) * v.1 0 := by
  let zLift : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (configSpaceRealEquiv 1 z.1, z.2)
  let prq0 : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  let L0 : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] ℝ := (1 + 2 * |zLift.1 0|) • prq0
  have hfd0 : HasFDerivAt (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ prq0 w + prq0 w * |prq0 w|)
      L0 zLift := by
    have hcomp :=
      (hasDerivAt_id_add_mul_abs (prq0 zLift)).hasFDerivAt.comp zLift prq0.hasFDerivAt
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    simp [L0, prq0, zLift]; ring
  have hmf : HasMFDerivAt 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ))
      (configModel (fun _ : Fin 1 ↦ false))
      (nonC2ScalarVNHC ∘ phaseCover (fun _ : Fin 1 ↦ false)) zLift
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ L0) := by
    refine TauCeti.hasMFDerivAt_pi fun j ↦ ?_
    have hfn : (fun w ↦ (nonC2ScalarVNHC ∘ phaseCover (fun _ : Fin 1 ↦ false)) w j) =
        fun w ↦ coordProj false (prq0 w + prq0 w * |prq0 w|) := funext fun w ↦ by
      rw [comp_apply, phaseCover_apply, nonC2ScalarVNHC_apply]; dsimp only
      rw [configSpaceRealEquiv_symm_apply, configSpaceRealEquiv_apply, configCover_apply,
        coordProj_false, coordProj_false]; rfl
    exact hfn ▸ ((hasMFDerivAt_coordProj false _).comp zLift hfd0.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)
  have hcov_eq : phaseCover (fun _ : Fin 1 ↦ false) zLift = z := by
    rw [phaseCover_apply, configCover_real_eq_symm, ContinuousLinearEquiv.symm_apply_apply]
  have hmd : MDifferentiableAt (phaseModel (fun _ : Fin 1 ↦ false))
      (configModel (fun _ : Fin 1 ↦ false)) nonC2ScalarVNHC z :=
    hcov_eq ▸ ((isLocalDiffeomorph_phaseCover (fun _ : Fin 1 ↦ false)
      zLift).mdifferentiableAt_comp_iff (by simp)).mp hmf.mdifferentiableAt
  have heq := mfderiv_comp_phaseCover_apply nonC2ScalarVNHC zLift v (hcov_eq ▸ hmd)
  rw [hcov_eq] at heq
  rw [heq, hmf.mfderiv]; rfl

theorem dh_q_nonC2ScalarVNHC (z : ConfigSpace (fun _ : Fin 1 ↦ false) × (Fin 1 → ℝ)) :
    dh_q nonC2ScalarVNHC z = Matrix.of ![![1 + 2 * |configSpaceRealEquiv 1 z.1 0|]] := by
  ext i r; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim r 0
  simp [dh_q_apply, mfderiv_nonC2ScalarVNHC_apply]

theorem dh_p_nonC2ScalarVNHC_eq_zero (z : ConfigSpace (fun _ : Fin 1 ↦ false) × (Fin 1 → ℝ)) :
    dh_p nonC2ScalarVNHC z = 0 := by
  ext i r; obtain rfl := Subsingleton.elim i 0; obtain rfl := Subsingleton.elim r 0
  simp [dh_p_apply, mfderiv_nonC2ScalarVNHC_apply]

theorem vnhcDriftDeriv_nonC2ScalarVNHC
    (z : ConfigSpace (fun _ : Fin 1 ↦ false) × (Fin 1 → ℝ)) :
    vnhcDriftDeriv unitOneDSystem nonC2ScalarVNHC z =
      ![(1 + 2 * |configSpaceRealEquiv 1 z.1 0|) * z.2 0] := by
  rw [vnhcDriftDeriv_apply, unitOneDSystem_D, inv_one, Matrix.one_mulVec,
    dh_p_nonC2ScalarVNHC_eq_zero, Matrix.zero_mulVec, add_zero, dh_q_nonC2ScalarVNHC]
  ext i; obtain rfl := Subsingleton.elim i 0; simp [Matrix.mulVec, dotProduct]

theorem lieDecouplingMatrix_nonC2ScalarVNHC_zero :
    lieDecouplingMatrix unitOneDSystem nonC2ScalarVNHC
      ((0 : ConfigSpace (fun _ : Fin 1 ↦ false)), (0 : Fin 1 → ℝ)) = 1 := by
  let L : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)
  have hfd : HasFDerivAt
      (vnhcDriftDeriv unitOneDSystem nonC2ScalarVNHC ∘ phaseCover (fun _ : Fin 1 ↦ false))
      L (0, 0) := by
    rw [hasFDerivAt_iff_tendsto]
    have htend :
        Tendsto (fun w : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ (2 : ℝ) * ‖w‖) (𝓝 (0, 0)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
        (continuous_norm (E := (Fin 1 → ℝ) × (Fin 1 → ℝ)) |>.tendsto (0, 0))
    refine squeeze_zero (fun _ ↦ by positivity) (fun w ↦ ?_) htend
    have hrem : (vnhcDriftDeriv unitOneDSystem nonC2ScalarVNHC ∘
        phaseCover (fun _ : Fin 1 ↦ false)) w -
        (vnhcDriftDeriv unitOneDSystem nonC2ScalarVNHC ∘
          phaseCover (fun _ : Fin 1 ↦ false)) (0, 0) - L w =
        fun _ : Fin 1 ↦ 2 * |w.1 0| * w.2 0 := by
      ext i; obtain rfl := Subsingleton.elim i 0
      have hLw : L w = w.2 := rfl
      rw [hLw]
      simp only [comp_apply, phaseCover_apply, vnhcDriftDeriv_nonC2ScalarVNHC,
        configCover_real_eq_symm, ContinuousLinearEquiv.apply_symm_apply, map_zero, Pi.zero_apply,
        abs_zero, mul_zero, add_zero, sub_zero, Pi.sub_apply, Matrix.cons_val_zero]
      ring
    rw [show w - (0, 0) = w from sub_zero w, hrem]
    have hnorm_rem : ‖(fun _ : Fin 1 ↦ 2 * |w.1 0| * w.2 0 : Fin 1 → ℝ)‖ =
        2 * |w.1 0| * |w.2 0| := by
      rw [Pi.norm_def, show (Finset.univ : Finset (Fin 1)) = {0} from by decide,
        Finset.sup_singleton]
      simp [Real.norm_eq_abs]
    rw [hnorm_rem]
    by_cases hw : w = 0
    · subst hw; simp
    · have hwn : (0 : ℝ) < ‖w‖ := norm_pos_iff.mpr hw
      have h1 : |w.1 0| ≤ ‖w‖ := (norm_le_pi_norm w.1 0).trans (norm_fst_le w)
      have h2 : |w.2 0| ≤ ‖w‖ := (norm_le_pi_norm w.2 0).trans (norm_snd_le w)
      have hle : 2 * |w.1 0| * |w.2 0| ≤ 2 * ‖w‖ * ‖w‖ := by
        nlinarith [abs_nonneg (w.1 0), abs_nonneg (w.2 0)]
      calc ‖w‖⁻¹ * (2 * |w.1 0| * |w.2 0|)
          ≤ ‖w‖⁻¹ * (2 * ‖w‖ * ‖w‖) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = 2 * ‖w‖ := by field_simp [hwn.ne']
  have hcov0 : phaseCover (fun _ : Fin 1 ↦ false) (0, 0) = (0, 0) := by
    simp [phaseCover_apply]
  have hmd : MDifferentiableAt (phaseModel (fun _ : Fin 1 ↦ false)) 𝓘(ℝ, Fin 1 → ℝ)
      (vnhcDriftDeriv unitOneDSystem nonC2ScalarVNHC) (0, 0) :=
    hcov0 ▸ ((isLocalDiffeomorph_phaseCover (fun _ : Fin 1 ↦ false)
      (0, 0)).mdifferentiableAt_comp_iff (by simp)).mp hfd.hasMFDerivAt.mdifferentiableAt
  ext i j
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  rw [lieDecouplingMatrix_apply]
  have heq := mfderiv_comp_phaseCover_apply (vnhcDriftDeriv unitOneDSystem nonC2ScalarVNHC)
    (0, 0) (0, unitOneDSystem.B *ᵥ Pi.single 0 1) (hcov0 ▸ hmd)
  rw [hcov0] at heq
  rw [heq, hfd.hasMFDerivAt.mfderiv]
  have h0_act : (0 : Fin 1) = actIdx unitOneDSystem.hk 0 := by rw [actIdx_apply]; rfl
  change (unitOneDSystem.B *ᵥ Pi.single 0 1) 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
  rw [unitOneDSystem_B, Matrix.one_apply_eq]
  nth_rw 2 [h0_act]
  rw [simplyActuatedInputMatrix_mulVec_actIdx]
  simp

theorem not_hasVectorRelativeDegreeTwoOn_nonC2ScalarVNHC :
    ¬ HasVectorRelativeDegreeTwoOn unitOneDSystem nonC2ScalarVNHC
      {((0 : ConfigSpace (fun _ : Fin 1 ↦ false)), (0 : Fin 1 → ℝ))} := by
  intro hrel
  rw [hasVectorRelativeDegreeTwoOn_def] at hrel
  rcases hrel with ⟨U, hU, hmem, hcd_on, -⟩
  let γ : ℝ → ConfigSpace (fun _ : Fin 1 ↦ false) × (Fin 1 → ℝ) :=
    fun t ↦ ((configSpaceRealEquiv 1).symm (fun _ ↦ t), 0)
  have hγ0 : γ 0 ∈ U := hmem (by simp [γ]; rfl)
  have hγ_cd : ContMDiff 𝓘(ℝ) (phaseModel (fun _ : Fin 1 ↦ false)) 2 γ := by
    have hγ_eq : γ = phaseCover (fun _ : Fin 1 ↦ false) ∘
        fun t : ℝ ↦ ((fun _ : Fin 1 ↦ t), (0 : Fin 1 → ℝ)) := funext fun t ↦ by
      simp [γ, phaseCover_apply, configCover_real_eq_symm]
    rw [hγ_eq]
    exact (contMDiff_phaseCover (fun _ : Fin 1 ↦ false)).comp
      (((contDiff_pi.mpr fun _ ↦ contDiff_id).prodMk contDiff_const).contMDiff)
  have hcomp_md : ContMDiffAt 𝓘(ℝ) (configModel (fun _ : Fin 1 ↦ false)) 2
      (nonC2ScalarVNHC ∘ γ) 0 :=
    (hcd_on.contMDiffAt (hU.mem_nhds hγ0)).comp 0 (hγ_cd 0)
  have h0_md : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (fun t : ℝ ↦ (nonC2ScalarVNHC (γ t)) 0) 0 :=
    (contMDiffAt_pi_iff.mp hcomp_md) 0
  have h0_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t + t * |t|) 0 := by
    have hfn : (fun t : ℝ ↦ (nonC2ScalarVNHC (γ t)) 0) = fun t : ℝ ↦ t + t * |t| :=
      funext fun t ↦ by
        simp only [nonC2ScalarVNHC_apply, γ, ContinuousLinearEquiv.apply_symm_apply]; rfl
    rw [hfn] at h0_md
    exact contMDiffAt_iff_contDiffAt.mp h0_md
  have hderiv_diff : DifferentiableAt ℝ (deriv (fun t : ℝ ↦ t + t * |t|)) 0 :=
    (h0_cd.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hderiv_eq : deriv (fun t : ℝ ↦ t + t * |t|) = fun t : ℝ ↦ 1 + 2 * |t| :=
    funext fun t ↦ (hasDerivAt_id_add_mul_abs t).deriv
  rw [hderiv_eq] at hderiv_diff
  have habs_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have heq : (abs : ℝ → ℝ) = fun t : ℝ ↦ ((1 + 2 * |t|) - 1) * (1 / 2) :=
      funext fun t ↦ by ring
    rw [heq]
    exact (hderiv_diff.sub_const 1).mul_const (1 / 2 : ℝ)
  exact not_differentiableAt_abs_zero habs_diff

end Papers.arxiv_2410_08653

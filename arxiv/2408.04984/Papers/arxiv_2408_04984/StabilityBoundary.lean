module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thamer Hmidhi, Radhouane Fekih-Salem, and
   Jérôme Harmand, "Analysis of anaerobic digestion model with two serial interconnected
   chemostats", arXiv:2408.04984 (v1, HFH-24-08-09.tex), https://arxiv.org/abs/2408.04984v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_04984.BreakEven
public import Papers.arxiv_2408_04984.CurveOrdering
public import Papers.arxiv_2408_04984.Defs
public import Papers.arxiv_2408_04984.Dynamics
public import Papers.arxiv_2408_04984.Equilibria
public import Papers.arxiv_2408_04984.EquilibriaClassification
public import Papers.arxiv_2408_04984.EquilibriaExistence
public import Papers.arxiv_2408_04984.JacobianStability
public import Papers.arxiv_2408_04984.RootAnalysis
public import Papers.arxiv_2408_04984.SteadyStateClassification

/-!
# Stability and Instability of Washout and Always-Unstable Steady States

Formalizes the fold/saddle-node 1D slice nonlinear instability theorem (`instability_of_sub_neg`),
unconditional non-Hurwitz and nonlinear Lyapunov instability for all six always-unstable steady
state families (`\mathcal{E}_{00}^{02}`, `\mathcal{E}_{00}^{12}`, `\mathcal{E}_{10}^{12}`,
`\mathcal{E}_{02}^{01}`, `\mathcal{E}_{02}^{11}`, `\mathcal{E}_{12}^{11}` and their 8D lifts),
and exact stability/instability characterizations from `\label{TableCondStab}` for
`\mathcal{E}_{00}^{00}`, `\mathcal{E}_{00}^{01}`, `\mathcal{E}_{00}^{10}`, and
`\mathcal{E}_{00}^{11}` (`\label{propstab}`, `HFH-24-08-09.tex`, `arXiv:2408.04984v1`), under
standard Lean axioms.

## Formalization Notes

* In `\label{TableCondStab}` (`HFH-24-08-09.tex`, line 528), the stability condition for
  `\mathcal{E}_{00}^{00}` prints
  `S_2^{in} \notin [\min(\lambda_2^{11}, \lambda_2^{21}), \max(\lambda_2^{12}, \lambda_2^{22})]`,
  which becomes `False` when `r < 1/2`, `D_1^m < D \le D_2^m`, and `S_2^{in} > \lambda_2^{22}`
  (since `\lambda_2^{12} = \top` yields `max = \top`). `isHurwitzStable_jacobian4D_E00_00_iff`
  uses the exact condition `S_2^{in} \notin [\lambda_2^{11}, \lambda_2^{12}]` and
  `S_2^{in} \notin [\lambda_2^{21}, \lambda_2^{22}]`, and `e00_00_paper_cond_iff_of_le_peak` proves
  equivalence with the printed condition whenever `D \le D_1^m` and `D \le D_2^m`.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Filter Matrix Set

/-! ## 1. Stability Abbreviations and 1D Fold-Boundary Instability Helper -/

/-- Combined 4D reduced and 8D lifted local exponential and asymptotic stability predicate. -/
abbrev IsBranchLES (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (xStar : State4) : Prop :=
  IsLocallyExponentiallyStable (am2ReducedField_ext sc op μ₁ μ₂) xStar ∧
  ODE.IsLocallyAsymptoticallyStable (am2ReducedField_ext sc op μ₁ μ₂) xStar ∧
  IsLocallyExponentiallyStable (am2SerialField_ext sc op μ₁ μ₂) (liftToOmega sc op xStar) ∧
  ODE.IsLocallyAsymptoticallyStable (am2SerialField_ext sc op μ₁ μ₂) (liftToOmega sc op xStar)

/-- Combined 4D and 8D nonlinear Lyapunov instability predicate across `M`, `State4`, `Ω`,
`ℝ₊⁸`, and `State8`. -/
abbrev IsBranchUnstable (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (xStar : State4) : Prop :=
  ¬ ODE.IsLyapunovStableOn (am2ReducedField sc op μ₁ μ₂) (reducedDomainM sc op) xStar ∧
  ¬ ODE.IsLyapunovStable (am2ReducedField_ext sc op μ₁ μ₂) xStar ∧
  ¬ ODE.IsLyapunovStableOn (am2SerialField sc op μ₁ μ₂) (omegaSet sc op)
      (liftToOmega sc op xStar) ∧
  ¬ ODE.IsLyapunovStableOn (am2SerialField sc op μ₁ μ₂) (ODE.nonnegOrthant (Fin 8))
      (liftToOmega sc op xStar) ∧
  ¬ ODE.IsLyapunovStable (am2SerialField_ext sc op μ₁ μ₂) (liftToOmega sc op xStar)

/-- 1D scalar ODE slice along coordinate `i` with all other coordinates held at `xStar`. -/
noncomputable def sliceField4 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (xStar : State4) (i : Fin 4) (u : ℝ) : ℝ :=
  match i with
  | 0 => (c1ExtendIci μ₁ (op.s1In - sc.k₁ * u) - op.D₁) * u
  | 1 => (c1ExtendIci μ₂ (op.s2In + sc.k₂ * x11R xStar - sc.k₃ * u) - op.D₁) * u
  | 2 => op.D₂ * (x11R xStar - u) + c1ExtendIci μ₁ (op.s1In - sc.k₁ * u) * u
  | 3 => op.D₂ * (x21R xStar - u) +
      c1ExtendIci μ₂ (op.s2In + sc.k₂ * x12R xStar - sc.k₃ * u) * u

private lemma const_eq_of_sol_1D {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hlip : LocallyLipschitzOn univ ψ) {yStar : ℝ} (hψ0 : ψ yStar = 0)
    {y : ℝ → ℝ} (hy0 : y 0 = yStar)
    (hyd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (ψ (y t)) (Ici 0) t) :
    ∀ t ≥ (0 : ℝ), y t = yStar := by
  have _ := hψ
  exact fun t ht ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hlip
    ⟨hy0, fun _ _ ↦ mem_univ _, hyd⟩
    ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ by
      rw [hψ0]; exact hasDerivWithinAt_const s (Ici 0) yStar⟩ ht

private lemma exists_neg_not_stay_near_1D {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ)
    {yStar : ℝ} (hyStar_pos : 0 < yStar) (hψ_neg : ∀ u ∈ Ioo 0 yStar, ψ u < 0) :
    ∀ c ∈ Ioo (0 : ℝ) (yStar / 2), ∀ y : ℝ → ℝ,
      ContinuousOn y (Ici 0) → y 0 = yStar - c →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (ψ (y t)) (Ici 0) t) →
      ¬ (∀ t ≥ (0 : ℝ), |y t - yStar| < yStar / 2) := by
  intro c hc y hy_cont hy0 hyd hstay
  let a : ℝ := yStar / 2
  let b : ℝ := yStar - c
  have ha_pos : 0 < a := half_pos hyStar_pos
  have hab : a < b := by dsimp [a, b]; linarith [hc.2]
  have hb_lt : b < yStar := by dsimp [b]; linarith [hc.1]
  have hy_lt : ∀ t ≥ (0 : ℝ), y t < yStar := by
    intro T hT
    by_contra hge; push Not at hge
    let S : Set ℝ := {t ∈ Icc 0 T | yStar ≤ y t}
    have hS_closed : IsClosed S :=
      (hy_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let tstar : ℝ := sInf S
    have ht_mem : tstar ∈ S := hS_closed.csInf_mem ⟨T, ⟨hT, le_rfl⟩, hge⟩ ⟨0, fun _ h ↦ h.1.1⟩
    have ht_pos : 0 < tstar := lt_of_le_of_ne ht_mem.1.1 fun h0 ↦ by
      linarith [ht_mem.2, h0 ▸ hy0, hc.1]
    have hy_band : ∀ s ∈ Ico 0 tstar, y s ∈ Ioo 0 yStar := fun s hs ↦ by
      have hlt : y s < yStar := by
        by_contra hle; push Not at hle
        exact not_le_of_gt hs.2 (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
          ⟨⟨hs.1, hs.2.le.trans ht_mem.1.2⟩, hle⟩)
      have hpos : 0 < y s := by
        have habs := (abs_lt.mp (hstay s hs.1)).1
        linarith
      exact ⟨hpos, hlt⟩
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 tstar)
      (hy_cont.mono Icc_subset_Ici_self)
      (fun s hs ↦ (hyd s (interior_subset hs).1).mono
        (interior_subset.trans Icc_subset_Ici_self))
      fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hψ_neg (y s) (hy_band s ⟨hs.1.le, hs.2⟩)).le
    have hle := hanti ⟨le_rfl, ht_pos.le⟩ ⟨ht_pos.le, le_rfl⟩ ht_pos.le
    linarith [ht_mem.2, hy0, hc.1]
  have hy_gt : ∀ t ≥ (0 : ℝ), a < y t := fun t ht ↦ by
    have := (abs_lt.mp (hstay t ht)).1
    dsimp [a]; linarith
  have hy_anti : AntitoneOn y (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hy_cont
      (fun s hs ↦ (hyd s (interior_subset hs)).mono interior_subset)
      fun s hs ↦ by
        have hs0 : 0 ≤ s := interior_subset hs
        exact (hψ_neg (y s) ⟨ha_pos.trans (hy_gt s hs0), hy_lt s hs0⟩).le
  have hy_Icc : ∀ t ≥ (0 : ℝ), y t ∈ Icc a b := fun t ht ↦
    ⟨(hy_gt t ht).le, (hy_anti le_rfl ht ht).trans (by rw [hy0])⟩
  obtain ⟨u₀, hu₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab.le⟩
    hψ_cont.continuousOn
  have hneg_max : ψ u₀ < 0 := hψ_neg u₀ ⟨ha_pos.trans_le hu₀.1, hu₀.2.trans_lt hb_lt⟩
  let η : ℝ := -ψ u₀
  have hη : 0 < η := neg_pos.mpr hneg_max
  have hle_neg : ∀ t ≥ (0 : ℝ), ψ (y t) ≤ -η := fun t ht ↦ by
    simpa [η] using hmax (hy_Icc t ht)
  have hdrop : AntitoneOn (fun t ↦ y t + η * t) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonneg_of_nonpos_aux hy_cont hle_neg hyd
  have hT_big : ∃ T ≥ (0 : ℝ), y 0 - η * T < a := by
    refine ⟨(y 0 - a) / η + 1, ?_, ?_⟩
    · have : 0 ≤ y 0 - a := by rw [hy0]; exact sub_nonneg.mpr hab.le
      positivity
    · have heq : η * ((y 0 - a) / η + 1) = (y 0 - a) + η := by
        field_simp [hη.ne']
      linarith
  obtain ⟨T, hT0, hT_lt⟩ := hT_big
  have hle_T := hdrop le_rfl hT0 hT0
  simp only [mul_zero, add_zero] at hle_T
  linarith [hy_gt T hT0]
where
  antitoneOn_of_hasDerivWithinAt_nonneg_of_nonpos_aux {y ψ : ℝ → ℝ} {η : ℝ}
      (hy_cont : ContinuousOn y (Ici 0)) (hle : ∀ t ≥ (0 : ℝ), ψ (y t) ≤ -η)
      (hyd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (ψ (y t)) (Ici 0) t) :
      AntitoneOn (fun t ↦ y t + η * t) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (hy_cont.add (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ ((hyd s (interior_subset hs)).mono interior_subset).add
        ((hasDerivWithinAt_id s (interior (Ici 0))).const_mul η))
      fun s hs ↦ ?_
    have hs0 : 0 ≤ s := interior_subset hs
    simpa [mul_one] using show ψ (y s) + η ≤ 0 by linarith [hle s hs0]

private lemma coord_hd_of_sol4 {v : State4 → State4} {x₀ : State4} {x : ℝ → State4}
    (hx : ODE.IsGlobalForwardODESol v univ x₀ x) (i : Fin 4) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ (x s).ofLp i) ((v (x t)).ofLp i) (Ici 0) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)

private lemma x11R_hd4 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x₀ : State4} {x : ℝ → State4}
    (hx : ODE.IsGlobalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) univ x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ x11R (x s))
      ((c1ExtendIci μ₁ (op.s1In - sc.k₁ * x11R (x t)) - op.D₁) * x11R (x t)) (Ici 0) t := by
  have h := coord_hd_of_sol4 hx 0 ht
  change HasDerivWithinAt (fun s ↦ x11R (x s)) (x11R (am2ReducedField_ext sc op μ₁ μ₂ (x t)))
    (Ici 0) t at h
  rwa [am2ReducedField_ext_def, x11R_am2ReducedField] at h

private lemma x21R_hd4 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x₀ : State4} {x : ℝ → State4}
    (hx : ODE.IsGlobalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) univ x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ x21R (x s))
      ((c1ExtendIci μ₂ (op.s2In + sc.k₂ * x11R (x t) - sc.k₃ * x21R (x t)) - op.D₁) *
        x21R (x t)) (Ici 0) t := by
  have h := coord_hd_of_sol4 hx 1 ht
  change HasDerivWithinAt (fun s ↦ x21R (x s)) (x21R (am2ReducedField_ext sc op μ₁ μ₂ (x t)))
    (Ici 0) t at h
  rwa [am2ReducedField_ext_def, x21R_am2ReducedField] at h

private lemma x12R_hd4 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x₀ : State4} {x : ℝ → State4}
    (hx : ODE.IsGlobalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) univ x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ x12R (x s))
      (op.D₂ * (x11R (x t) - x12R (x t)) +
        c1ExtendIci μ₁ (op.s1In - sc.k₁ * x12R (x t)) * x12R (x t)) (Ici 0) t := by
  have h := coord_hd_of_sol4 hx 2 ht
  change HasDerivWithinAt (fun s ↦ x12R (x s)) (x12R (am2ReducedField_ext sc op μ₁ μ₂ (x t)))
    (Ici 0) t at h
  rwa [am2ReducedField_ext_def, x12R_am2ReducedField] at h

private lemma x22R_hd4 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {x₀ : State4} {x : ℝ → State4}
    (hx : ODE.IsGlobalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) univ x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ x22R (x s))
      (op.D₂ * (x21R (x t) - x22R (x t)) +
        c1ExtendIci μ₂ (op.s2In + sc.k₂ * x12R (x t) - sc.k₃ * x22R (x t)) * x22R (x t))
      (Ici 0) t := by
  have h := coord_hd_of_sol4 hx 3 ht
  change HasDerivWithinAt (fun s ↦ x22R (x s)) (x22R (am2ReducedField_ext sc op μ₁ μ₂ (x t)))
    (Ici 0) t at h
  rwa [am2ReducedField_ext_def, x22R_am2ReducedField] at h

/-- **1D sub-equilibrium nonlinear instability criterion**: for `i ∈ {1, 3}` with
`xStar.ofLp i > 0`, if `sliceField4 sc op μ₁ μ₂ xStar i u < 0` on `(0, xStar.ofLp i)`, then
`xStar` is nonlinearly Lyapunov unstable on `reducedDomainM`, `State4`, `omegaSet`, `ℝ₊⁸`, and
`State8` (covering fold and saddle-node boundaries where `jacobian4D` vanishes). -/
theorem instability_of_sub_neg (sc : StoichCoeffs) (op : SerialOpParams) {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {xStar : State4} (hx : IsReducedEq sc op μ₁ μ₂ xStar) {i : Fin 4} (hi : i = 1 ∨ i = 3)
    (hpos : 0 < xStar.ofLp i)
    (hneg : ∀ u ∈ Ioo 0 (xStar.ofLp i), sliceField4 sc op μ₁ μ₂ xStar i u < 0) :
    IsBranchUnstable sc op μ₁ μ₂ xStar := by
  have hM :
      ¬ ODE.IsLyapunovStableOn (am2ReducedField sc op μ₁ μ₂) (reducedDomainM sc op) xStar := by
    intro hstab
    obtain ⟨hnn, h11, h12, h21, h22⟩ := mem_reducedDomainM_iff.mp hx.1
    have hc1 := contDiff_c1ExtendIci h₁.contDiffOn
    have hc2 := contDiff_c1ExtendIci h₂.contDiffOn
    have hcd (j : Fin 4) : ContDiff ℝ 1 (sliceField4 sc op μ₁ μ₂ xStar j) := by
      fin_cases j
      · exact ((hc1.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).sub
          contDiff_const).mul contDiff_id
      · exact ((hc2.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).sub
          contDiff_const).mul contDiff_id
      · exact (contDiff_const.mul (contDiff_const.sub contDiff_id)).add
          ((hc1.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul contDiff_id)
      · exact (contDiff_const.mul (contDiff_const.sub contDiff_id)).add
          ((hc2.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul contDiff_id)
    have hlip (j : Fin 4) : LocallyLipschitzOn univ (sliceField4 sc op μ₁ μ₂ xStar j) :=
      fun z _ ↦ let ⟨K, s, hs, hK⟩ := ((hcd j).contDiffAt (x := z)).exists_lipschitzOnWith
        ⟨K, s, nhdsWithin_le_nhds hs, hK⟩
    have hψ0_0 : sliceField4 sc op μ₁ μ₂ xStar 0 (x11R xStar) = 0 := by
      have := congrArg x11R hx.2
      simpa [sliceField4, c1ExtendIci_of_nonneg _
        (sub_nonneg.mpr ((le_div_iff₀' sc.k₁_pos).mp h11))] using this
    have hψ0_1 : sliceField4 sc op μ₁ μ₂ xStar 1 (x21R xStar) = 0 := by
      have := congrArg x21R hx.2
      simpa [sliceField4, c1ExtendIci_of_nonneg _
        (sub_nonneg.mpr ((le_div_iff₀' sc.k₃_pos).mp h21))] using this
    have hψ0_2 : sliceField4 sc op μ₁ μ₂ xStar 2 (x12R xStar) = 0 := by
      have := congrArg x12R hx.2
      simpa [sliceField4, c1ExtendIci_of_nonneg _
        (sub_nonneg.mpr ((le_div_iff₀' sc.k₁_pos).mp h12))] using this
    let ε₀ : ℝ := xStar.ofLp i / 2
    have hε₀ : 0 < ε₀ := half_pos hpos
    obtain ⟨δ, hδ, hδ_stab⟩ := hstab ε₀ hε₀
    let c : ℝ := min (δ / 2) (xStar.ofLp i / 4)
    have hc_pos : 0 < c := lt_min (half_pos hδ) (by linarith)
    have hc_half : c < xStar.ofLp i / 2 := (min_le_right _ _).trans_lt (by linarith)
    have hc_del : c < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hc_lt : c < xStar.ofLp i := hc_half.trans (half_lt_self hpos)
    let x₀ : State4 := xStar - c • EuclideanSpace.single i 1
    have hx₀_apply (j : Fin 4) : x₀.ofLp j = xStar.ofLp j - if j = i then c else 0 := by
      simp [x₀, EuclideanSpace.single, PiLp.single_apply]
    have hx₀_self : x₀.ofLp i = xStar.ofLp i - c := by rw [hx₀_apply, ite_eq_left rfl]
    have hx₀_ne {j : Fin 4} (hji : j ≠ i) : x₀.ofLp j = xStar.ofLp j := by
      rw [hx₀_apply, ite_eq_right hji, sub_zero]
    have hx₀_dist : dist x₀ xStar < δ := by
      rw [dist_eq_norm, show x₀ - xStar = (-c) • EuclideanSpace.single i (1 : ℝ) by
        simp [x₀, neg_smul], norm_smul, Real.norm_of_nonpos (neg_nonpos.mpr hc_pos.le), neg_neg]
      dsimp only [EuclideanSpace.single]
      rw [PiLp.norm_single, norm_one, mul_one]
      exact hc_del
    have hx₀_M : x₀ ∈ reducedDomainM sc op := by
      rw [mem_reducedDomainM_iff]
      refine ⟨fun j ↦ ?_, ?_, ?_, ?_, ?_⟩
      · rw [hx₀_apply j]; split_ifs with hj
        · subst hj; linarith
        · linarith [hnn j]
      · have h0ne : (0 : Fin 4) ≠ i := by rcases hi with rfl | rfl <;> decide
        change x₀.ofLp 0 ≤ _; rw [hx₀_ne h0ne]; exact h11
      · have h2ne : (2 : Fin 4) ≠ i := by rcases hi with rfl | rfl <;> decide
        change x₀.ofLp 2 ≤ _; rw [hx₀_ne h2ne]; exact h12
      · change x₀.ofLp 1 ≤ (op.s2In + sc.k₂ * x₀.ofLp 0) / sc.k₃
        have h0ne : (0 : Fin 4) ≠ i := by rcases hi with rfl | rfl <;> decide
        rw [hx₀_ne h0ne]
        rcases hi with rfl | rfl
        · rw [hx₀_self, ← x11R_def, ← x21R_def]; linarith
        · rw [hx₀_ne (by decide : (1 : Fin 4) ≠ 3)]; exact h21
      · change x₀.ofLp 3 ≤ (op.s2In + sc.k₂ * x₀.ofLp 2) / sc.k₃
        have h2ne : (2 : Fin 4) ≠ i := by rcases hi with rfl | rfl <;> decide
        rw [hx₀_ne h2ne]
        rcases hi with rfl | rfl
        · rw [hx₀_ne (by decide : (3 : Fin 4) ≠ 1)]; exact h22
        · rw [hx₀_self, ← x12R_def, ← x22R_def]; linarith
    obtain ⟨x, hx_M, hx_ext, -, -⟩ :=
      existsUnique_globalForwardODESol_am2ReducedField sc op h₁ h₂ hx₀_M
    have hx_stay : ∀ t ≥ (0 : ℝ), |(x t).ofLp i - xStar.ofLp i| < ε₀ := fun t ht ↦ by
      have hd := hδ_stab x₀ hx₀_M hx₀_dist x hx_M t ht
      rw [dist_eq_norm] at hd
      have hcoord : |(x t - xStar).ofLp i| ≤ ‖x t - xStar‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ((x t - xStar).ofLp j)) (Finset.mem_univ i)
      exact hcoord.trans_lt hd
    have hy_cont : ContinuousOn (fun t ↦ (x t).ofLp i) (Ici 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hx_ext.continuousOn
    have hy0 : (x 0).ofLp i = xStar.ofLp i - c := by rw [hx_ext.apply_zero, hx₀_self]
    have h0_const : ∀ t ≥ (0 : ℝ), x11R (x t) = x11R xStar :=
      const_eq_of_sol_1D (hcd 0).continuous (hlip 0) hψ0_0
        (by rw [x11R_def, hx_ext.apply_zero,
          hx₀_ne (by rcases hi with rfl | rfl <;> decide), ← x11R_def])
        fun t ht ↦ x11R_hd4 hx_ext ht
    have hy_hd : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ (x s).ofLp i) (sliceField4 sc op μ₁ μ₂ xStar i ((x t).ofLp i))
          (Ici 0) t := by
      rcases hi with rfl | rfl
      · intro t ht; have h := x21R_hd4 hx_ext ht; rwa [h0_const t ht] at h
      · have h1t : ∀ t ≥ (0 : ℝ), x21R (x t) = x21R xStar :=
          const_eq_of_sol_1D (hcd 1).continuous (hlip 1) hψ0_1
            (by rw [x21R_def, hx_ext.apply_zero, hx₀_ne (by decide), ← x21R_def])
            fun t ht ↦ by have h := x21R_hd4 hx_ext ht; rwa [h0_const t ht] at h
        have h2t : ∀ t ≥ (0 : ℝ), x12R (x t) = x12R xStar :=
          const_eq_of_sol_1D (hcd 2).continuous (hlip 2) hψ0_2
            (by rw [x12R_def, hx_ext.apply_zero, hx₀_ne (by decide), ← x12R_def])
            fun t ht ↦ by have h := x12R_hd4 hx_ext ht; rwa [h0_const t ht] at h
        intro t ht; have h := x22R_hd4 hx_ext ht; rwa [h1t t ht, h2t t ht] at h
    exact exists_neg_not_stay_near_1D (hcd i).continuous hpos hneg c ⟨hc_pos, hc_half⟩
      (fun t ↦ (x t).ofLp i) hy_cont hy0 hy_hd hx_stay
  have h8 := instability_liftToOmega_of_restricted_M sc op μ₁ μ₂ xStar hM
  refine ⟨hM, fun h4 ↦ hM ?_, h8.1, h8.2.1, h8.2.2⟩
  rw [ODE.isLyapunovStableOn_iff]; intro ε hε
  obtain ⟨δ, hδ, hs⟩ := h4.norm_lt_of_global hε
  refine ⟨δ, hδ, fun x₀ _ h0 x hx_sol t ht ↦ ?_⟩
  have hsol := (((isGlobalForwardODESol_am2ReducedField_iff sc op μ₁ μ₂ _ _).mpr hx_sol).mono_domain
    (subset_univ _))
  simpa only [dist_eq_norm, hsol.apply_zero] using
    hs x (hsol.apply_zero.symm ▸ hsol) (by simpa [dist_eq_norm, hsol.apply_zero] using h0) t ht

/-! ## 2. Unconditional Instability of the Six Always-Unstable Families -/

section AlwaysUnstable

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

private lemma upperBranch_ge_s2m_unstable (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x) (hx21 : 0 < x21R x)
    (hs2m : s₂m ≤ op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) :
    ¬ (jacobian4D sc op μ₁ μ₂ x).IsHurwitzStable ∧
    ¬ (cascadeJacobian8D sc op μ₁ μ₂ x).IsHurwitzStable ∧
    IsBranchUnstable sc op μ₁ μ₂ x := by
  set s₂₁ := op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x
  have hμ_eq : μ₂ s₂₁ = op.D₁ := by
    have h := congrArg x21R hx.2
    simp only [x21R_am2ReducedField, x21R_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hx21.ne')
  have hder_nonpos : deriv μ₂ s₂₁ ≤ 0 := by
    rcases hs2m.eq_or_lt with heq | hlt
    · rw [← heq, h₂.deriv_peak_eq_zero]
    · exact (h₂.deriv_neg_of_gt hlt).le
  have hdiag_nn : 0 ≤ jacobian4D sc op μ₁ μ₂ x 1 1 := by
    rw [jacobian4D_one_one_of_isReducedEq_pos h₂ hx hx21]
    exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr sc.k₃_pos.le) hder_nonpos)
      hx21.le
  have hhur := not_isHurwitzStable_of_diag_nonneg sc op μ₁ μ₂ x ⟨1, hdiag_nn⟩
  refine ⟨hhur.1, hhur.2, instability_of_sub_neg sc op h₁ h₂ hx (Or.inl rfl) hx21 fun u hu ↦ ?_⟩
  change (c1ExtendIci μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * u) - op.D₁) * u < 0
  have hgt : s₂₁ < op.s2In + sc.k₂ * x11R x - sc.k₃ * u := by
    dsimp only [s₂₁]; rw [x21R_def]; nlinarith [sc.k₃_pos, hu.2]
  have hnn : 0 ≤ op.s2In + sc.k₂ * x11R x - sc.k₃ * u :=
    (h₂.s₂m_pos.le.trans (hs2m.trans hgt.le))
  rw [c1ExtendIci_of_nonneg _ hnn, ← hμ_eq]
  have hμ_lt := h₂.strictAntiOn_Ici hs2m (hs2m.trans hgt.le) hgt
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hμ_lt) hu.1

private lemma lowerBranch_x21_zero_ge_s2m_unstable (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x)
    (hx21 : x21R x = 0) (hx22 : 0 < x22R x)
    (hs2m : s₂m ≤ op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) :
    ¬ (jacobian4D sc op μ₁ μ₂ x).IsHurwitzStable ∧
    ¬ (cascadeJacobian8D sc op μ₁ μ₂ x).IsHurwitzStable ∧
    IsBranchUnstable sc op μ₁ μ₂ x := by
  set s₂₂ := op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x
  have hμ_eq : μ₂ s₂₂ = op.D₂ := by
    have h := congrArg x22R hx.2
    simp only [x22R_am2ReducedField, hx21, zero_sub, x22R_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hx22.ne')
  have hder_nonpos : deriv μ₂ s₂₂ ≤ 0 := by
    rcases hs2m.eq_or_lt with heq | hlt
    · rw [← heq, h₂.deriv_peak_eq_zero]
    · exact (h₂.deriv_neg_of_gt hlt).le
  have hdiag_nn : 0 ≤ jacobian4D sc op μ₁ μ₂ x 3 3 := by
    rw [jacobian4D_three_three_of_isReducedEq_pos h₁ h₂ hx hx22, hμ_eq, sub_self, zero_sub]
    exact neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos sc.k₃_pos.le hder_nonpos)
        hx22.le)
  have hhur := not_isHurwitzStable_of_diag_nonneg sc op μ₁ μ₂ x ⟨3, hdiag_nn⟩
  refine ⟨hhur.1, hhur.2, instability_of_sub_neg sc op h₁ h₂ hx (Or.inr rfl) hx22 fun u hu ↦ ?_⟩
  change op.D₂ * (x21R x - u) + c1ExtendIci μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * u) * u < 0
  have hgt : s₂₂ < op.s2In + sc.k₂ * x12R x - sc.k₃ * u := by
    dsimp only [s₂₂]; rw [x22R_def]; nlinarith [sc.k₃_pos, hu.2]
  have hnn : 0 ≤ op.s2In + sc.k₂ * x12R x - sc.k₃ * u :=
    (h₂.s₂m_pos.le.trans (hs2m.trans hgt.le))
  rw [hx21, zero_sub, c1ExtendIci_of_nonneg _ hnn, ← hμ_eq]
  have hμ_lt := h₂.strictAntiOn_Ici hs2m (hs2m.trans hgt.le) hgt
  nlinarith [hu.1]

private lemma ge_s2m_of_lambda22Two_lt {s₁₂ : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda22Two op μ₂ s₂m < (s₁₂ : WithTop ℝ)) :
    s₂m ≤ s₁₂ - sc.k₃ * ((s₁₂ - (lambda22Two op μ₂ s₂m).untopD 0) / sc.k₃) := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  obtain ⟨hs_ge, _⟩ := (lambda22_coe_eq_iff h₂).mp (lambda22Two_def op μ₂ s₂m ▸ hs.symm)
  rw [← hs, WithTop.untopD_coe, mul_div_cancel₀ _ sc.k₃_ne_zero]
  linarith [mem_Ici.mp hs_ge]

private lemma ge_s2m_of_lambda22One_lt {s₁₁ : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda22One op μ₂ s₂m < (s₁₁ : WithTop ℝ)) :
    s₂m ≤ s₁₁ - sc.k₃ * ((s₁₁ - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  obtain ⟨hs_ge, _⟩ := (lambda22_coe_eq_iff h₂).mp (lambda22One_def op μ₂ s₂m ▸ hs.symm)
  rw [← hs, WithTop.untopD_coe, mul_div_cancel₀ _ sc.k₃_ne_zero]
  linarith [mem_Ici.mp hs_ge]

/-- `\mathcal{E}_{00}^{02}` and `\mathcal{F}_{00}^{02}` are unconditionally unstable whenever
they exist. -/
theorem unstable_E00_02 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    ¬ (jacobian4D sc op μ₁ μ₂ (eqE00_02 sc op μ₂ s₂m)).IsHurwitzStable ∧
    ¬ (cascadeJacobian8D sc op μ₁ μ₂ (eqE00_02 sc op μ₂ s₂m)).IsHurwitzStable ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE00_02 sc op μ₂ s₂m) := by
  have hE := (isReducedEq_eqE00_02_iff (sc := sc) (op := op) h₁ h₂).mpr hlt
  exact lowerBranch_x21_zero_ge_s2m_unstable h₁ h₂ hE.1 rfl hE.2
    (by simpa [x12R_eqE00_02, x22R_eqE00_02] using ge_s2m_of_lambda22Two_lt (sc := sc) h₂ hlt)

/-- `\mathcal{E}_{00}^{12}` and `\mathcal{F}_{00}^{12}` are unconditionally unstable whenever
they exist. -/
theorem unstable_E00_12 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)) :
    ¬ (jacobian4D sc op μ₁ μ₂ (eqE00_12 sc op μ₁ μ₂ m₁ s₂m)).IsHurwitzStable ∧
    ¬ (cascadeJacobian8D sc op μ₁ μ₂ (eqE00_12 sc op μ₁ μ₂ m₁ s₂m)).IsHurwitzStable ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) := by
  have hE := (isReducedEq_eqE00_12_iff (sc := sc) (op := op) h₁ h₂).mpr hmax
  obtain ⟨hl1, hF⟩ := max_lt_iff.mp hmax
  rw [F22_def] at hF
  obtain ⟨hl1_ne, hl2_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ _).mp (ne_top_of_lt hF)
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl2_ne
  obtain ⟨hs₂_ge, _⟩ := (lambda22_coe_eq_iff h₂).mp (lambda22Two_def op μ₂ s₂m ▸ hs₂.symm)
  obtain ⟨l₁, hl₁⟩ := WithTop.ne_top_iff_exists.mp hl1_ne
  have hsub : op.s2In + sc.k₂ * x12R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) -
      sc.k₃ * x22R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) = s₂ := by
    simp only [x12R_eqE00_12, x22R_eqE00_12, F22_def, ← hl₁, ← hs₂, Fcurve_coe_coe,
      WithTop.untopD_coe]
    field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero, sc.k₃_ne_zero]; ring
  exact lowerBranch_x21_zero_ge_s2m_unstable h₁ h₂ hE.1 rfl hE.2.2 (hsub ▸ hs₂_ge)

/-- `\mathcal{E}_{10}^{12}` and `\mathcal{F}_{10}^{12}` are unconditionally unstable whenever
they exist. -/
theorem unstable_E10_12 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hphi : (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m) :
    ¬ (jacobian4D sc op μ₁ μ₂ (eqE10_12 sc op μ₁ μ₂ m₁ s₂m)).IsHurwitzStable ∧
    ¬ (cascadeJacobian8D sc op μ₁ μ₂ (eqE10_12 sc op μ₁ μ₂ m₁ s₂m)).IsHurwitzStable ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) := by
  have hE := (isReducedEq_eqE10_12_iff (sc := sc) (op := op) h₁ h₂).mpr ⟨hl1, hphi⟩
  have hlt := (zero_lt_phi2_iff sc op μ₁ μ₂ m₁ s₂m).mp hphi
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  obtain ⟨hs₂_ge, _⟩ := (lambda22_coe_eq_iff h₂).mp (lambda22Two_def op μ₂ s₂m ▸ hs₂.symm)
  have hsub : op.s2In + sc.k₂ * x12R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) -
      sc.k₃ * x22R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) = s₂ := by
    simp only [x12R_eqE10_12, x22R_eqE10_12, phi2_def, ← hs₂, phiAux_coe, phiVal_def,
      WithBot.unbotD_coe]
    field_simp [sc.k₃_ne_zero]; ring
  exact lowerBranch_x21_zero_ge_s2m_unstable h₁ h₂ hE.1 rfl hE.2.2.2 (hsub ▸ hs₂_ge)

/-- Every `\mathcal{E}_{02}^{01}` (and `\mathcal{F}_{02}^{01}`) branch is unconditionally
unstable whenever it exists. -/
theorem unstable_E02_01 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) {x22 : ℝ}
    (hE : IsReducedEq sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22) ∧
      0 < x21R (eqE02_01At sc op μ₂ s₂m x22) ∧ 0 < x22) :
    ¬ (jacobian4D sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22)).IsHurwitzStable ∧
    ¬ (cascadeJacobian8D sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22)).IsHurwitzStable ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22) := by
  have hlt := ((isReducedEq_eqE02_01At_iff (sc := sc) (op := op) h₁ h₂).mp hE).1
  exact upperBranch_ge_s2m_unstable h₁ h₂ hE.1 hE.2.1
    (by simpa [x11R_eqE02_01At, x21R_eqE02_01At] using ge_s2m_of_lambda22One_lt (sc := sc) h₂ hlt)

/-- Every `\mathcal{E}_{02}^{11}` (and `\mathcal{F}_{02}^{11}`) branch is unconditionally
unstable whenever it exists. -/
theorem unstable_E02_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) {x22 : ℝ}
    (hE : IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) :
    ¬ (jacobian4D sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22)).IsHurwitzStable ∧
    ¬ (cascadeJacobian8D sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22)).IsHurwitzStable ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) := by
  have hlt := ((isReducedEq_eqE02_11At_iff (sc := sc) (op := op) h₁ h₂).mp hE).2.1
  exact upperBranch_ge_s2m_unstable h₁ h₂ hE.1 hE.2.1
    (by simpa [x11R_eqE02_11At, x21R_eqE02_11At] using ge_s2m_of_lambda22One_lt (sc := sc) h₂ hlt)

/-- Every `\mathcal{E}_{12}^{11}` (and `\mathcal{F}_{12}^{11}`) branch is unconditionally
unstable whenever it exists. -/
theorem unstable_E12_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) {x22 : ℝ}
    (hE : IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22) :
    ¬ (jacobian4D sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22)).IsHurwitzStable ∧
    ¬ (cascadeJacobian8D sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22)).IsHurwitzStable ∧
    IsBranchUnstable sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) := by
  have hmax := ((isReducedEq_eqE12_11At_iff (sc := sc) (op := op) h₁ h₂).mp hE).1
  have hF := (max_lt_iff.mp hmax).2
  rw [F12_def] at hF
  obtain ⟨hl1_ne, hl2_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ _).mp (ne_top_of_lt hF)
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl2_ne
  obtain ⟨hs₂_ge, _⟩ := (lambda22_coe_eq_iff h₂).mp (lambda22One_def op μ₂ s₂m ▸ hs₂.symm)
  obtain ⟨l₁, hl₁⟩ := WithTop.ne_top_iff_exists.mp hl1_ne
  have hsub : op.s2In + sc.k₂ * x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) -
      sc.k₃ * x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) = s₂ := by
    simp only [x11R_eqE12_11At, x21R_eqE12_11At, F12_def, ← hl₁, ← hs₂, Fcurve_coe_coe,
      WithTop.untopD_coe]
    field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero, sc.k₃_ne_zero]; ring
  exact upperBranch_ge_s2m_unstable h₁ h₂ hE.1 hE.2.2.1 (hsub ▸ hs₂_ge)

end AlwaysUnstable

/-! ## 3. Stability of Boundary Families (`\mathcal{E}_{00}^{00}`, `\mathcal{E}_{00}^{01}`,
`\mathcal{E}_{00}^{10}`, `\mathcal{E}_{00}^{11}`) -/

section BoundaryStability

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

private lemma jacobian4D_zero_zero_at_zero_lt_iff (h₁ : IsMonoGrowth μ₁ m₁) {x : State4}
    (hx0 : x11R x = 0) :
    jacobian4D sc op μ₁ μ₂ x 0 0 < 0 ↔ (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁ := by
  rw [jacobian4D_zero_zero_of_eq_zero hx0, sub_neg, lambda1One_def]
  exact (lt_lambda1_iff_apply_lt h₁ op.s1In_nonneg op.D₁_pos).symm

private lemma jacobian4D_zero_zero_at_zero_pos_iff (h₁ : IsMonoGrowth μ₁ m₁) {x : State4}
    (hx0 : x11R x = 0) :
    0 < jacobian4D sc op μ₁ μ₂ x 0 0 ↔ lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) := by
  rw [jacobian4D_zero_zero_of_eq_zero hx0, sub_pos, lambda1One_def]
  exact (lambda1_lt_iff_apply_gt h₁ op.s1In_nonneg op.D₁_pos).symm

private lemma jacobian4D_two_two_at_zero_lt_iff (h₁ : IsMonoGrowth μ₁ m₁) {x : State4}
    (hx2 : x12R x = 0) :
    jacobian4D sc op μ₁ μ₂ x 2 2 < 0 ↔ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁ := by
  rw [jacobian4D_two_two_of_eq_zero hx2, sub_neg, lambda1Two_def]
  exact (lt_lambda1_iff_apply_lt h₁ op.s1In_nonneg op.D₂_pos).symm

private lemma jacobian4D_two_two_at_zero_pos_iff (h₁ : IsMonoGrowth μ₁ m₁) {x : State4}
    (hx2 : x12R x = 0) :
    0 < jacobian4D sc op μ₁ μ₂ x 2 2 ↔ lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) := by
  rw [jacobian4D_two_two_of_eq_zero hx2, sub_pos, lambda1Two_def]
  exact (lambda1_lt_iff_apply_gt h₁ op.s1In_nonneg op.D₂_pos).symm

private lemma jacobian4D_one_one_at_zero_lt_iff (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx1 : x21R x = 0) (hx0 : 0 ≤ x11R x) :
    jacobian4D sc op μ₁ μ₂ x 1 1 < 0 ↔
      ((op.s2In + sc.k₂ * x11R x : ℝ) : WithTop ℝ) ∉
        Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) := by
  rw [jacobian4D_one_one_of_eq_zero hx1 hx0, sub_neg, lambda21One_def, lambda22One_def]
  exact (notMem_Icc_lambda2_iff_apply_lt h₂
    (add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg hx0)) op.D₁_pos).symm

private lemma jacobian4D_one_one_at_zero_pos_iff (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx1 : x21R x = 0) (hx0 : 0 ≤ x11R x) :
    0 < jacobian4D sc op μ₁ μ₂ x 1 1 ↔
      lambda21One op μ₂ s₂m < ((op.s2In + sc.k₂ * x11R x : ℝ) : WithTop ℝ) ∧
        ((op.s2In + sc.k₂ * x11R x : ℝ) : WithTop ℝ) < lambda22One op μ₂ s₂m := by
  rw [jacobian4D_one_one_of_eq_zero hx1 hx0, sub_pos, lambda21One_def, lambda22One_def]
  exact lt_apply_iff_btwn_lambda2 h₂
    (add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg hx0)) op.D₁_pos

private lemma jacobian4D_one_one_pos_lt_iff (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx21 : 0 < x21R x)
    (hs2m : op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x ≤ s₂m) :
    jacobian4D sc op μ₁ μ₂ x 1 1 < 0 ↔ op.D < op.r₁ * μ₂ s₂m := by
  set s := op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x
  have hs_pos : 0 < s := s21_pos_of_isReducedEq_pos h₂ hx hx21
  have hμ : μ₂ s = op.D₁ := by
    have h := congrArg x21R hx.2
    simp only [x21R_am2ReducedField, x21R_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hx21.ne')
  rw [jacobian4D_one_one_of_isReducedEq_pos h₂ hx hx21]
  have hiff : -sc.k₃ * deriv μ₂ s * x21R x < 0 ↔ 0 < deriv μ₂ s := by
    rw [mul_assoc, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left sc.k₃_pos,
      mul_pos_iff_of_pos_right hx21]
  have hD_lt : op.D₁ < μ₂ s₂m ↔ op.D < op.r₁ * μ₂ s₂m := by
    rw [SerialOpParams.D₁_def, div_lt_iff₀ op.r₁_pos, mul_comm (μ₂ s₂m) op.r₁]
  rw [hiff, ← hD_lt]
  constructor
  · intro hder
    have hne : s ≠ s₂m := fun heq ↦ hder.ne' (heq ▸ h₂.deriv_peak_eq_zero)
    exact hμ ▸ h₂.lt_peak_of_ne hs_pos.le hne
  · intro hlt
    have hne : s ≠ s₂m := fun heq ↦ hlt.ne (hμ.symm.trans (congrArg μ₂ heq))
    exact h₂.deriv_pos_of_mem_Ioo ⟨hs_pos, lt_of_le_of_ne hs2m hne⟩

private lemma jacobian4D_three_three_x21_zero_pos_lt_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x)
    (hx21 : x21R x = 0) (hx22 : 0 < x22R x)
    (hs2m : op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x ≤ s₂m) :
    jacobian4D sc op μ₁ μ₂ x 3 3 < 0 ↔ op.D < op.r₂ * μ₂ s₂m := by
  set s := op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x
  have hs_pos : 0 < s := s22_pos_of_isReducedEq_pos h₁ h₂ hx hx22
  have hμ : μ₂ s = op.D₂ := by
    have h := congrArg x22R hx.2
    simp only [x22R_am2ReducedField, hx21, zero_sub, x22R_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hx22.ne')
  rw [jacobian4D_three_three_of_isReducedEq_pos h₁ h₂ hx hx22, hμ, sub_self, zero_sub]
  change -(sc.k₃ * deriv μ₂ s * x22R x) < 0 ↔ op.D < op.r₂ * μ₂ s₂m
  have hiff : -(sc.k₃ * deriv μ₂ s * x22R x) < 0 ↔ 0 < deriv μ₂ s := by
    rw [neg_lt_zero, mul_pos_iff_of_pos_right hx22, mul_pos_iff_of_pos_left sc.k₃_pos]
  have hD_lt : op.D₂ < μ₂ s₂m ↔ op.D < op.r₂ * μ₂ s₂m := by
    rw [SerialOpParams.D₂_def, div_lt_iff₀ op.r₂_pos, mul_comm (μ₂ s₂m) op.r₂]
  rw [hiff, ← hD_lt]
  constructor
  · intro hder
    have hne : s ≠ s₂m := fun heq ↦ hder.ne' (heq ▸ h₂.deriv_peak_eq_zero)
    exact hμ ▸ h₂.lt_peak_of_ne hs_pos.le hne
  · intro hlt
    have hne : s ≠ s₂m := fun heq ↦ hlt.ne (hμ.symm.trans (congrArg μ₂ heq))
    exact h₂.deriv_pos_of_mem_Ioo ⟨hs_pos, lt_of_le_of_ne hs2m hne⟩

/-- Exact Hurwitz equivalence for `\mathcal{E}_{00}^{00}` (`\label{TableCondStab}`, repaired
from `\min/\max` to disjoint intervals `S_2^{in} \notin [\lambda_2^{11}, \lambda_2^{12}]` and
`S_2^{in} \notin [\lambda_2^{21}, \lambda_2^{22}]`). -/
theorem isHurwitzStable_jacobian4D_E00_00_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    (jacobian4D sc op μ₁ μ₂ eqE00_00).IsHurwitzStable ↔
      (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) ∧
      (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
      (op.s2In : WithTop ℝ) ∉ Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m) := by
  rw [jacobian4D_isHurwitzStable_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  change (jacobian4D sc op μ₁ μ₂ eqE00_00 0 0 < 0 ∧
      jacobian4D sc op μ₁ μ₂ eqE00_00 1 1 < 0 ∧
      jacobian4D sc op μ₁ μ₂ eqE00_00 2 2 < 0 ∧
      jacobian4D sc op μ₁ μ₂ eqE00_00 3 3 < 0) ↔ _
  rw [jacobian4D_zero_zero_at_zero_lt_iff h₁ rfl, jacobian4D_two_two_at_zero_lt_iff h₁ rfl,
    jacobian4D_one_one_at_zero_lt_iff h₂ rfl (by simp)]
  have h33 : jacobian4D sc op μ₁ μ₂ eqE00_00 3 3 < 0 ↔
      (op.s2In : WithTop ℝ) ∉ Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m) := by
    rw [jacobian4D_three_three_of_eq_zero rfl (by simp), sub_neg, lambda21Two_def, lambda22Two_def]
    simpa only [x12R_eqE00_00, mul_zero, add_zero] using
      (notMem_Icc_lambda2_iff_apply_lt h₂ op.s2In_nonneg op.D₂_pos).symm
  rw [h33, lt_min_iff]; simp only [x11R_eqE00_00, mul_zero, add_zero]; tauto

/-- Local exponential and asymptotic stability of `\mathcal{E}_{00}^{00}` and
`\mathcal{F}_{00}^{00}`. -/
theorem isLES_E00_00_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hs1 : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁))
    (hs21 : (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m))
    (hs22 : (op.s2In : WithTop ℝ) ∉ Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m)) :
    IsBranchLES sc op μ₁ μ₂ eqE00_00 :=
  isLES_of_diag_neg sc op h₁ h₂ (isReducedEq_eqE00_00 sc op μ₁ μ₂)
    ((jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ _).mp
      ((isHurwitzStable_jacobian4D_E00_00_iff h₁ h₂).mpr ⟨hs1, hs21, hs22⟩))

/-- Nonlinear instability of `\mathcal{E}_{00}^{00}` and `\mathcal{F}_{00}^{00}` on the strict
complement. -/
theorem unstable_E00_00_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (h : min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) < (op.s1In : WithTop ℝ) ∨
      (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22One op μ₂ s₂m) ∨
      (lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22Two op μ₂ s₂m)) :
    IsBranchUnstable sc op μ₁ μ₂ eqE00_00 := by
  refine instability_of_diag_pos sc op h₁ h₂ (isReducedEq_eqE00_00 sc op μ₁ μ₂) ?_
  rcases h with hs1 | hs21 | hs22
  · rcases min_lt_iff.mp hs1 with h1 | h2
    · exact ⟨0, (jacobian4D_zero_zero_at_zero_pos_iff h₁ rfl).mpr h1⟩
    · exact ⟨2, (jacobian4D_two_two_at_zero_pos_iff h₁ rfl).mpr h2⟩
  · exact ⟨1, (jacobian4D_one_one_at_zero_pos_iff h₂ rfl (by simp)).mpr (by simpa using hs21)⟩
  · refine ⟨3, ?_⟩
    rw [jacobian4D_three_three_of_eq_zero rfl (by simp), sub_pos]
    rw [lambda21Two_def, lambda22Two_def] at hs22
    simpa only [x12R_eqE00_00, mul_zero, add_zero] using
      (lt_apply_iff_btwn_lambda2 h₂ op.s2In_nonneg op.D₂_pos).mpr hs22

/-- When both `D \le D_1^m` and `D \le D_2^m`, the repaired stability condition for
`\mathcal{E}_{00}^{00}` agrees with the printed `\min/\max` condition of `\label{TableCondStab}`. -/
theorem e00_00_paper_cond_iff_of_le_peak (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hD1 : op.D ≤ op.r₁ * μ₂ s₂m) (hD2 : op.D ≤ op.r₂ * μ₂ s₂m) :
    ((op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
      (op.s2In : WithTop ℝ) ∉ Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m)) ↔
      (op.s2In : WithTop ℝ) ∉
        Icc (min (lambda21One op μ₂ s₂m) (lambda21Two op μ₂ s₂m))
          (max (lambda22One op μ₂ s₂m) (lambda22Two op μ₂ s₂m)) := by
  rcases lt_trichotomy op.r (1 / 2) with hr | hr | hr
  · obtain ⟨h1, h2, h3⟩ := lambda2_chain_lt_half_le h₂ hr hD1
    have hmin : min (lambda21One op μ₂ s₂m) (lambda21Two op μ₂ s₂m) = lambda21Two op μ₂ s₂m :=
      min_eq_right h1.le
    have hmax : max (lambda22One op μ₂ s₂m) (lambda22Two op μ₂ s₂m) = lambda22Two op μ₂ s₂m :=
      max_eq_right h3.le
    rw [hmin, hmax]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun hm ↦ h ⟨h1.le.trans hm.1, hm.2.trans h3.le⟩, h⟩⟩
  · have heq1 := lambda21One_eq_lambda21Two μ₂ s₂m hr (op := op)
    have heq2 := lambda22One_eq_lambda22Two μ₂ s₂m hr (op := op)
    simp [heq1, heq2]
  · obtain ⟨h1, h2, h3⟩ := lambda2_chain_gt_half_le h₂ hr hD2
    have hmin : min (lambda21One op μ₂ s₂m) (lambda21Two op μ₂ s₂m) = lambda21One op μ₂ s₂m :=
      min_eq_left h1.le
    have hmax : max (lambda22One op μ₂ s₂m) (lambda22Two op μ₂ s₂m) = lambda22One op μ₂ s₂m :=
      max_eq_left h3.le
    rw [hmin, hmax]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun hm ↦ h ⟨h1.le.trans hm.1, hm.2.trans h3.le⟩⟩⟩

/-- Exact Hurwitz equivalence for `\mathcal{E}_{00}^{01}`. -/
theorem isHurwitzStable_jacobian4D_E00_01_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hlt : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    (jacobian4D sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m)).IsHurwitzStable ↔
      (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) ∧
      (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
      op.D < op.r₂ * μ₂ s₂m := by
  have hE := (isReducedEq_eqE00_01_iff (sc := sc) (op := op) h₁ h₂).mpr hlt
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  obtain ⟨⟨_, hs_le⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp (lambda21Two_def op μ₂ s₂m ▸ hs.symm)
  have hs2m : op.s2In + sc.k₂ * x12R (eqE00_01 sc op μ₂ s₂m) -
      sc.k₃ * x22R (eqE00_01 sc op μ₂ s₂m) ≤ s₂m := by
    simpa [x12R_eqE00_01, x22R_eqE00_01, ← hs, mul_div_cancel₀ _ sc.k₃_ne_zero] using hs_le
  rw [jacobian4D_isHurwitzStable_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  change (jacobian4D sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m) 0 0 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m) 1 1 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m) 2 2 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m) 3 3 < 0) ↔ _
  rw [jacobian4D_zero_zero_at_zero_lt_iff h₁ rfl, jacobian4D_two_two_at_zero_lt_iff h₁ rfl,
    jacobian4D_one_one_at_zero_lt_iff h₂ rfl le_rfl,
    jacobian4D_three_three_x21_zero_pos_lt_iff h₁ h₂ hE.1 rfl hE.2 hs2m, lt_min_iff]
  simp only [x11R_eqE00_01, mul_zero, add_zero]; tauto

/-- Local exponential and asymptotic stability of `\mathcal{E}_{00}^{01}` and
`\mathcal{F}_{00}^{01}`. -/
theorem isLES_E00_01_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) (hD : op.D < op.r₂ * μ₂ s₂m)
    (hs1 : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁))
    (hs21 : (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m)) :
    IsBranchLES sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m) :=
  isLES_of_diag_neg sc op h₁ h₂
    ((isReducedEq_eqE00_01_iff (sc := sc) (op := op) h₁ h₂).mpr hlt).1
    ((jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ _).mp
      ((isHurwitzStable_jacobian4D_E00_01_iff h₁ h₂ hlt).mpr ⟨hs1, hs21, hD⟩))

/-- Nonlinear instability of `\mathcal{E}_{00}^{01}` and `\mathcal{F}_{00}^{01}` on the strict
complement. -/
theorem unstable_E00_01_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (h : min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) < (op.s1In : WithTop ℝ) ∨
      (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22One op μ₂ s₂m)) :
    IsBranchUnstable sc op μ₁ μ₂ (eqE00_01 sc op μ₂ s₂m) := by
  have hE := (isReducedEq_eqE00_01_iff (sc := sc) (op := op) h₁ h₂).mpr hlt
  refine instability_of_diag_pos sc op h₁ h₂ hE.1 ?_
  rcases h with hs1 | hs21
  · rcases min_lt_iff.mp hs1 with h1 | h2
    · exact ⟨0, (jacobian4D_zero_zero_at_zero_pos_iff h₁ rfl).mpr h1⟩
    · exact ⟨2, (jacobian4D_two_two_at_zero_pos_iff h₁ rfl).mpr h2⟩
  · exact ⟨1, (jacobian4D_one_one_at_zero_pos_iff h₂ rfl le_rfl).mpr (by simpa using hs21)⟩

/-- Algebraic equivalence rewriting the lower-chemostat condition for `\mathcal{E}_{00}^{10}`
in terms of `F_{21}` and `F_{22}`. -/
theorem e00_10_lower_cond_iff (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) : ℝ) :
        WithTop ℝ) ∉ Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m) ↔
      op.r₂ * μ₂ s₂m < op.D ∨
        ((op.s1In : WithTop ℝ) < F21 sc op μ₁ μ₂ m₁ s₂m ∨
          F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ)) := by
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl12)
  have hnn : 0 ≤ op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) := by
    have hlt : s₁ < op.s1In := by rw [← WithTop.coe_lt_coe, hs₁]; exact hl12
    rw [← hs₁, WithTop.untopD_coe]
    have := div_pos sc.k₂_pos sc.k₁_pos
    nlinarith [op.s2In_nonneg]
  rw [lambda21Two_def, lambda22Two_def, notMem_Icc_lambda2_iff_apply_lt h₂ hnn op.D₂_pos]
  rw [apply_lt_iff_not_mem_lambda2 h₂ hnn op.D₂_pos, ← lambda21Two_def, ← lambda22Two_def]
  by_cases hD : op.r₂ * μ₂ s₂m < op.D
  · refine ⟨fun _ ↦ Or.inl hD, fun _ ↦ Or.inl ?_⟩
    rw [(lambda21Two_eq_top_iff op h₂).mpr hD]
    exact WithTop.coe_lt_top _
  · have hle : op.D ≤ op.r₂ * μ₂ s₂m := not_lt.mp hD
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ((lambda21Two_ne_top_iff op h₂).mpr hle)
    obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ((lambda22Two_ne_top_iff op h₂).mpr hle)
    rw [F21_def, F22_def, ← hs₁, ← ha, ← hb, Fcurve_coe_coe, Fcurve_coe_coe,
      WithTop.untopD_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe, WithTop.coe_lt_coe,
      WithTop.coe_lt_coe]
    have hk : 0 < sc.k₁ / sc.k₂ := div_pos sc.k₁_pos sc.k₂_pos
    have hiff1 : op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - s₁) < a ↔
        op.s1In < s₁ + (sc.k₁ / sc.k₂) * (a - op.s2In) := by
      rw [← sub_pos, ← mul_pos_iff_of_pos_left hk]
      have heq : (sc.k₁ / sc.k₂) * (a - (op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - s₁))) =
          s₁ + (sc.k₁ / sc.k₂) * (a - op.s2In) - op.s1In := by
        field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero]; ring
      rw [heq, sub_pos]
    have hiff2 : b < op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - s₁) ↔
        s₁ + (sc.k₁ / sc.k₂) * (b - op.s2In) < op.s1In := by
      rw [← sub_pos, ← mul_pos_iff_of_pos_left hk]
      have heq : (sc.k₁ / sc.k₂) * (op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - s₁) - b) =
          op.s1In - (s₁ + (sc.k₁ / sc.k₂) * (b - op.s2In)) := by
        field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero]; ring
      rw [heq, sub_pos]
    rw [hiff1, hiff2]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hD⟩

/-- Exact Hurwitz equivalence for `\mathcal{E}_{00}^{10}`. -/
theorem isHurwitzStable_jacobian4D_E00_10_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    (jacobian4D sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁)).IsHurwitzStable ↔
      (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁ ∧
      (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
      ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) : ℝ) :
        WithTop ℝ) ∉ Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m) := by
  have hE := (isReducedEq_eqE00_10_iff (sc := sc) (op := op) h₁ h₂).mpr hl12
  have hs12 := s12_pos_of_isReducedEq_pos h₁ hE.1 hE.2
  have ha33 : jacobian4D sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) 2 2 < 0 :=
    jacobian4D_two_two_neg_of_isReducedEq_pos h₁ hE.1 hE.2
  rw [jacobian4D_isHurwitzStable_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  change (jacobian4D sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) 0 0 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) 1 1 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) 2 2 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) 3 3 < 0) ↔ _
  rw [jacobian4D_zero_zero_at_zero_lt_iff h₁ rfl,
    jacobian4D_one_one_at_zero_lt_iff h₂ rfl le_rfl]
  have h33 : jacobian4D sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) 3 3 < 0 ↔
      ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) : ℝ) :
        WithTop ℝ) ∉ Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m) := by
    rw [jacobian4D_three_three_of_eq_zero rfl hE.2.le, sub_neg, lambda21Two_def, lambda22Two_def]
    have hnn : 0 ≤ op.s2In + sc.k₂ * x12R (eqE00_10 sc op μ₁ m₁) :=
      add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg hE.2.le)
    have heq : op.s2In + sc.k₂ * x12R (eqE00_10 sc op μ₁ m₁) =
        op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) := by
      rw [x12R_eqE00_10]; ring
    rw [heq] at hnn ⊢
    exact (notMem_Icc_lambda2_iff_apply_lt h₂ hnn op.D₂_pos).symm
  rw [h33]
  simp only [x11R_eqE00_10, mul_zero, add_zero]
  exact ⟨fun ⟨a, b, _, d⟩ ↦ ⟨a, b, d⟩, fun ⟨a, b, d⟩ ↦ ⟨a, b, ha33, d⟩⟩

/-- Local exponential and asymptotic stability of `\mathcal{E}_{00}^{10}` and
`\mathcal{F}_{00}^{10}`. -/
theorem isLES_E00_10_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hs1 : (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁)
    (hs21 : (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m))
    (hs22 : ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) : ℝ) :
      WithTop ℝ) ∉ Icc (lambda21Two op μ₂ s₂m) (lambda22Two op μ₂ s₂m)) :
    IsBranchLES sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) :=
  isLES_of_diag_neg sc op h₁ h₂
    ((isReducedEq_eqE00_10_iff (sc := sc) (op := op) h₁ h₂).mpr hl12).1
    ((jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ _).mp
      ((isHurwitzStable_jacobian4D_E00_10_iff h₁ h₂ hl12).mpr ⟨hs1, hs21, hs22⟩))

/-- Nonlinear instability of `\mathcal{E}_{00}^{10}` and `\mathcal{F}_{00}^{10}` on the strict
complement. -/
theorem unstable_E00_10_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (h : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∨
      (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22One op μ₂ s₂m) ∨
      (lambda21Two op μ₂ s₂m <
        ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) : ℝ) :
          WithTop ℝ) ∧
        ((op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) : ℝ) :
          WithTop ℝ) < lambda22Two op μ₂ s₂m)) :
    IsBranchUnstable sc op μ₁ μ₂ (eqE00_10 sc op μ₁ m₁) := by
  have hE := (isReducedEq_eqE00_10_iff (sc := sc) (op := op) h₁ h₂).mpr hl12
  refine instability_of_diag_pos sc op h₁ h₂ hE.1 ?_
  rcases h with hs1 | hs21 | hs22
  · exact ⟨0, (jacobian4D_zero_zero_at_zero_pos_iff h₁ rfl).mpr hs1⟩
  · exact ⟨1, (jacobian4D_one_one_at_zero_pos_iff h₂ rfl le_rfl).mpr (by simpa using hs21)⟩
  · refine ⟨3, ?_⟩
    rw [jacobian4D_three_three_of_eq_zero rfl hE.2.le, sub_pos]
    rw [lambda21Two_def, lambda22Two_def] at hs22
    have heq : op.s2In + sc.k₂ * x12R (eqE00_10 sc op μ₁ m₁) =
        op.s2In + (sc.k₂ / sc.k₁) * (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) := by
      rw [x12R_eqE00_10]; ring
    have hnn : 0 ≤ op.s2In + sc.k₂ * x12R (eqE00_10 sc op μ₁ m₁) :=
      add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg hE.2.le)
    exact (lt_apply_iff_btwn_lambda2 h₂ hnn op.D₂_pos).mpr (heq ▸ hs22)

/-- Exact Hurwitz equivalence for `\mathcal{E}_{00}^{11}`. -/
theorem isHurwitzStable_jacobian4D_E00_11_iff (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)) :
    (jacobian4D sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m)).IsHurwitzStable ↔
      (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁ ∧
      (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m) ∧
      op.D < op.r₂ * μ₂ s₂m := by
  have hE := (isReducedEq_eqE00_11_iff (sc := sc) (op := op) h₁ h₂).mpr hmax
  have ha33 : jacobian4D sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) 2 2 < 0 :=
    jacobian4D_two_two_neg_of_isReducedEq_pos h₁ hE.1 hE.2.1
  have hF := (max_lt_iff.mp hmax).2
  rw [F21_def] at hF
  obtain ⟨hl1_ne, hl2_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ _).mp (ne_top_of_lt hF)
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl2_ne
  obtain ⟨⟨_, hs₂_le⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp (lambda21Two_def op μ₂ s₂m ▸ hs₂.symm)
  obtain ⟨l₁, hl₁⟩ := WithTop.ne_top_iff_exists.mp hl1_ne
  have hs2m : op.s2In + sc.k₂ * x12R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) -
      sc.k₃ * x22R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ≤ s₂m := by
    have heq : op.s2In + sc.k₂ * x12R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) -
        sc.k₃ * x22R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) = s₂ := by
      simp only [x12R_eqE00_11, x22R_eqE00_11, F21_def, ← hl₁, ← hs₂, Fcurve_coe_coe,
        WithTop.untopD_coe]
      field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero, sc.k₃_ne_zero]; ring
    exact heq ▸ hs₂_le
  rw [jacobian4D_isHurwitzStable_iff, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  change (jacobian4D sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) 0 0 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) 1 1 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) 2 2 < 0 ∧
      jacobian4D sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) 3 3 < 0) ↔ _
  rw [jacobian4D_zero_zero_at_zero_lt_iff h₁ rfl,
    jacobian4D_one_one_at_zero_lt_iff h₂ rfl le_rfl,
    jacobian4D_three_three_x21_zero_pos_lt_iff h₁ h₂ hE.1 rfl hE.2.2 hs2m]
  simp only [x11R_eqE00_11, mul_zero, add_zero]
  exact ⟨fun ⟨a, b, _, d⟩ ↦ ⟨a, b, d⟩, fun ⟨a, b, d⟩ ↦ ⟨a, b, ha33, d⟩⟩

/-- Local exponential and asymptotic stability of `\mathcal{E}_{00}^{11}` and
`\mathcal{F}_{00}^{11}`. -/
theorem isLES_E00_11_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (hD : op.D < op.r₂ * μ₂ s₂m)
    (hs1 : (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁)
    (hs21 : (op.s2In : WithTop ℝ) ∉ Icc (lambda21One op μ₂ s₂m) (lambda22One op μ₂ s₂m)) :
    IsBranchLES sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) :=
  isLES_of_diag_neg sc op h₁ h₂
    ((isReducedEq_eqE00_11_iff (sc := sc) (op := op) h₁ h₂).mpr hmax).1
    ((jacobian4D_isHurwitzStable_iff sc op μ₁ μ₂ _).mp
      ((isHurwitzStable_jacobian4D_E00_11_iff h₁ h₂ hmax).mpr ⟨hs1, hs21, hD⟩))

/-- Nonlinear instability of `\mathcal{E}_{00}^{11}` and `\mathcal{F}_{00}^{11}` on the strict
complement. -/
theorem unstable_E00_11_of_cond (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (h : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∨
      (lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) ∧
        (op.s2In : WithTop ℝ) < lambda22One op μ₂ s₂m)) :
    IsBranchUnstable sc op μ₁ μ₂ (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) := by
  have hE := (isReducedEq_eqE00_11_iff (sc := sc) (op := op) h₁ h₂).mpr hmax
  refine instability_of_diag_pos sc op h₁ h₂ hE.1 ?_
  rcases h with hs1 | hs21
  · exact ⟨0, (jacobian4D_zero_zero_at_zero_pos_iff h₁ rfl).mpr hs1⟩
  · exact ⟨1, (jacobian4D_one_one_at_zero_pos_iff h₂ rfl le_rfl).mpr (by simpa using hs21)⟩

end BoundaryStability

end Papers.arxiv_2408_04984

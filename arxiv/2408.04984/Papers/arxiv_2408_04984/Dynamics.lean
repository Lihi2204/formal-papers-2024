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

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2408_04984.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Positivity, Boundedness, Attractor Invariance, and Cascade Reduction for the Serial AM2 Model

Formalizes `\label{prop}` and `\label{SecRedModel}` of `arXiv:2408.04984v1`:
`C^1` extensions, orthant invariance, `stateBound` trapping, global well-posedness, convergence
to `omegaSet sc op`, reduced 4D dynamics on `reducedDomainM`, `IsLocallyExponentiallyStable`, and
cascade stability/instability transfer (standard Lean axioms). Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Filter Function Metric Set Topology
open scoped NNReal

/-! ## 1. Smooth Extension and Local Lipschitzness -/
/-- Globally `C^1`-extended 8D serial AM2 vector field via `c1ExtendIci`. -/
noncomputable def am2SerialField_ext (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) :
    State8 → State8 := am2SerialField sc op (c1ExtendIci μ₁) (c1ExtendIci μ₂)
/-- Defining equality for `am2SerialField_ext`. -/
theorem am2SerialField_ext_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (ξ : State8) : am2SerialField_ext sc op μ₁ μ₂ ξ =
      am2SerialField sc op (c1ExtendIci μ₁) (c1ExtendIci μ₂) ξ := rfl
/-- Globally `C^1`-extended 4D reduced AM2 vector field via `c1ExtendIci`. -/
noncomputable def am2ReducedField_ext (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) :
    State4 → State4 := am2ReducedField sc op (c1ExtendIci μ₁) (c1ExtendIci μ₂)
/-- Defining equality for `am2ReducedField_ext`. -/
theorem am2ReducedField_ext_def (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (x : State4) : am2ReducedField_ext sc op μ₁ μ₂ x =
      am2ReducedField sc op (c1ExtendIci μ₁) (c1ExtendIci μ₂) x := rfl
private lemma cd8 (i : Fin 8) : ContDiff ℝ 1 (fun ξ : State8 ↦ ξ i) := contDiff_piLp_apply (p := 2)
private lemma cd4 (i : Fin 4) : ContDiff ℝ 1 (fun x : State4 ↦ x i) := contDiff_piLp_apply (p := 2)
/-- `am2SerialField_ext` is `C^1` on `State8` when `μ₁, μ₂` are `C^1` on `[0, ∞)`. -/
theorem contDiff_am2SerialField_ext (sc : StoichCoeffs) (op : SerialOpParams) {μ₁ μ₂ : ℝ → ℝ}
    (hμ₁ : ContDiffOn ℝ 1 μ₁ (Ici 0)) (hμ₂ : ContDiffOn ℝ 1 μ₂ (Ici 0)) :
    ContDiff ℝ 1 (am2SerialField_ext sc op μ₁ μ₂) := by
  have c1 := contDiff_c1ExtendIci hμ₁; have c2 := contDiff_c1ExtendIci hμ₂
  have m10 := c1.comp (cd8 0); have m22 := c2.comp (cd8 2)
  have m14 := c1.comp (cd8 4); have m26 := c2.comp (cd8 6)
  let K (c : ℝ) : ContDiff ℝ 1 (fun _ : State8 ↦ c) := contDiff_const
  refine contDiff_piLp' (p := 2) fun i ↦ ?_
  simp only [am2SerialField_ext_def, am2SerialField_def, mkState8_def, PiLp.toLp_apply,
    s11_def, x11_def, s21_def, x21_def, s12_def, x12_def, s22_def, x22_def]
  fin_cases i
  · exact ((K _).mul ((K _).sub (cd8 0))).sub (((K _).mul m10).mul (cd8 1))
  · exact (m10.sub (K _)).mul (cd8 1)
  · exact (((K _).mul ((K _).sub (cd8 2))).add (((K _).mul m10).mul (cd8 1))).sub
      (((K _).mul m22).mul (cd8 3))
  · exact (m22.sub (K _)).mul (cd8 3)
  · exact ((K _).mul ((cd8 0).sub (cd8 4))).sub (((K _).mul m14).mul (cd8 5))
  · exact ((K _).mul ((cd8 1).sub (cd8 5))).add (m14.mul (cd8 5))
  · exact (((K _).mul ((cd8 2).sub (cd8 6))).add (((K _).mul m14).mul (cd8 5))).sub
      (((K _).mul m26).mul (cd8 7))
  · exact ((K _).mul ((cd8 3).sub (cd8 7))).add (m26.mul (cd8 7))
/-- `am2SerialField_ext` is locally Lipschitz on `State8`. -/
theorem locallyLipschitz_am2SerialField_ext (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁ : ContDiffOn ℝ 1 μ₁ (Ici 0)) (hμ₂ : ContDiffOn ℝ 1 μ₂ (Ici 0)) :
    LocallyLipschitz (am2SerialField_ext sc op μ₁ μ₂) := fun x ↦
  (contDiff_am2SerialField_ext sc op hμ₁ hμ₂).contDiffAt (x := x) |>.exists_lipschitzOnWith
/-- `am2ReducedField_ext` is `C^1` on `State4` when `μ₁, μ₂` are `C^1` on `[0, ∞)`. -/
theorem contDiff_am2ReducedField_ext (sc : StoichCoeffs) (op : SerialOpParams) {μ₁ μ₂ : ℝ → ℝ}
    (hμ₁ : ContDiffOn ℝ 1 μ₁ (Ici 0)) (hμ₂ : ContDiffOn ℝ 1 μ₂ (Ici 0)) :
    ContDiff ℝ 1 (am2ReducedField_ext sc op μ₁ μ₂) := by
  have hm₁ := contDiff_c1ExtendIci hμ₁; have hm₂ := contDiff_c1ExtendIci hμ₂
  let K (c : ℝ) : ContDiff ℝ 1 (fun _ : State4 ↦ c) := contDiff_const
  refine contDiff_piLp' (p := 2) fun i ↦ ?_
  simp only [am2ReducedField_ext_def, am2ReducedField_def, mkState4_def, PiLp.toLp_apply,
    x11R_def, x21R_def, x12R_def, x22R_def]
  fin_cases i
  · exact ((hm₁.comp ((K _).sub ((K _).mul (cd4 0)))).sub (K _)).mul (cd4 0)
  · exact ((hm₂.comp (((K _).add ((K _).mul (cd4 0))).sub ((K _).mul (cd4 1)))).sub (K _)).mul
      (cd4 1)
  · exact ((K _).mul ((cd4 0).sub (cd4 2))).add
      ((hm₁.comp ((K _).sub ((K _).mul (cd4 2)))).mul (cd4 2))
  · exact ((K _).mul ((cd4 1).sub (cd4 3))).add
      ((hm₂.comp (((K _).add ((K _).mul (cd4 2))).sub ((K _).mul (cd4 3)))).mul (cd4 3))
/-- `am2ReducedField_ext` is locally Lipschitz on `State4`. -/
theorem locallyLipschitz_am2ReducedField_ext (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} (hμ₁ : ContDiffOn ℝ 1 μ₁ (Ici 0)) (hμ₂ : ContDiffOn ℝ 1 μ₂ (Ici 0)) :
    LocallyLipschitz (am2ReducedField_ext sc op μ₁ μ₂) := fun x ↦
  (contDiff_am2ReducedField_ext sc op hμ₁ hμ₂).contDiffAt (x := x) |>.exists_lipschitzOnWith
/-- `am2SerialField_ext` coincides with `am2SerialField` on `ODE.nonnegOrthant (Fin 8)`. -/
theorem am2SerialField_ext_eq_on_nonnegOrthant (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) : EqOn (am2SerialField_ext sc op μ₁ μ₂) (am2SerialField sc op μ₁ μ₂)
      (ODE.nonnegOrthant (Fin 8)) := fun ξ hξ ↦ by
  have hnn := ODE.mem_nonnegOrthant_iff.mp hξ
  have h1 : c1ExtendIci μ₁ (s11 ξ) = μ₁ (s11 ξ) := c1ExtendIci_of_nonneg μ₁ (hnn 0)
  have h2 : c1ExtendIci μ₂ (s21 ξ) = μ₂ (s21 ξ) := c1ExtendIci_of_nonneg μ₂ (hnn 2)
  have h3 : c1ExtendIci μ₁ (s12 ξ) = μ₁ (s12 ξ) := c1ExtendIci_of_nonneg μ₁ (hnn 4)
  have h4 : c1ExtendIci μ₂ (s22 ξ) = μ₂ (s22 ξ) := c1ExtendIci_of_nonneg μ₂ (hnn 6)
  simp only [am2SerialField_ext_def, am2SerialField_def, h1, h2, h3, h4]
/-- `am2ReducedField_ext` coincides with `am2ReducedField` on `reducedDomainM sc op`. -/
theorem am2ReducedField_ext_eq_on_reducedDomainM (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) : EqOn (am2ReducedField_ext sc op μ₁ μ₂) (am2ReducedField sc op μ₁ μ₂)
      (reducedDomainM sc op) := fun x hx ↦ by
  obtain ⟨-, h11, h12, h21, h22⟩ := mem_reducedDomainM_iff'.mp hx
  simp only [am2ReducedField_ext_def, am2ReducedField_def,
    c1ExtendIci_of_nonneg μ₁ (sub_nonneg.mpr h11), c1ExtendIci_of_nonneg μ₂ (sub_nonneg.mpr h21),
    c1ExtendIci_of_nonneg μ₁ (sub_nonneg.mpr h12), c1ExtendIci_of_nonneg μ₂ (sub_nonneg.mpr h22)]
private lemma sol_congr_loc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₁ v₂ : E → E} {Ω : Set E} (heq : EqOn v₁ v₂ Ω) {x₀ : E} {T : ℝ} {x : ℝ → E} :
    ODE.IsLocalForwardODESol v₁ Ω x₀ T x ↔ ODE.IsLocalForwardODESol v₂ Ω x₀ T x :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨hm, hd⟩ ↦ ⟨hm, fun t ht ↦ heq (hm t ht) ▸
    hd t ht⟩, fun ⟨hm, hd⟩ ↦ ⟨hm, fun t ht ↦ (heq (hm t ht)).symm ▸ hd t ht⟩⟩
private lemma sol_congr_glob {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v₁ v₂ : E → E} {Ω : Set E} (heq : EqOn v₁ v₂ Ω) {x₀ : E} {x : ℝ → E} :
    ODE.IsGlobalForwardODESol v₁ Ω x₀ x ↔ ODE.IsGlobalForwardODESol v₂ Ω x₀ x :=
  and_congr_right fun _ ↦ ⟨fun ⟨hm, hd⟩ ↦ ⟨hm, fun t ht ↦ heq (hm t ht) ▸ hd t ht⟩,
    fun ⟨hm, hd⟩ ↦ ⟨hm, fun t ht ↦ (heq (hm t ht)).symm ▸ hd t ht⟩⟩
/-- Local solutions of `am2SerialField_ext` and `am2SerialField` on `ℝ₊⁸` coincide. -/
theorem isLocalForwardODESol_am2SerialField_iff (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ₀ : State8) (T : ℝ) (ξ : ℝ → State8) :
    ODE.IsLocalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) (ODE.nonnegOrthant (Fin 8))
      ξ₀ T ξ ↔ ODE.IsLocalForwardODESol (am2SerialField sc op μ₁ μ₂)
        (ODE.nonnegOrthant (Fin 8)) ξ₀ T ξ :=
  sol_congr_loc (am2SerialField_ext_eq_on_nonnegOrthant sc op μ₁ μ₂)
/-- Global solutions of `am2SerialField_ext` and `am2SerialField` on `ℝ₊⁸` coincide. -/
theorem isGlobalForwardODESol_am2SerialField_iff (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (ξ₀ : State8) (ξ : ℝ → State8) :
    ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) (ODE.nonnegOrthant (Fin 8))
      ξ₀ ξ ↔ ODE.IsGlobalForwardODESol (am2SerialField sc op μ₁ μ₂)
        (ODE.nonnegOrthant (Fin 8)) ξ₀ ξ :=
  sol_congr_glob (am2SerialField_ext_eq_on_nonnegOrthant sc op μ₁ μ₂)
/-- Local solutions of `am2ReducedField_ext` and `am2ReducedField` on `M` coincide. -/
theorem isLocalForwardODESol_am2ReducedField_iff (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x₀ : State4) (T : ℝ) (x : ℝ → State4) :
    ODE.IsLocalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) (reducedDomainM sc op) x₀ T x ↔
    ODE.IsLocalForwardODESol (am2ReducedField sc op μ₁ μ₂) (reducedDomainM sc op) x₀ T x :=
  sol_congr_loc (am2ReducedField_ext_eq_on_reducedDomainM sc op μ₁ μ₂)
/-- Global solutions of `am2ReducedField_ext` and `am2ReducedField` on `M` coincide. -/
theorem isGlobalForwardODESol_am2ReducedField_iff (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x₀ : State4) (x : ℝ → State4) :
    ODE.IsGlobalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) (reducedDomainM sc op) x₀ x ↔
    ODE.IsGlobalForwardODESol (am2ReducedField sc op μ₁ μ₂) (reducedDomainM sc op) x₀ x :=
  sol_congr_glob (am2ReducedField_ext_eq_on_reducedDomainM sc op μ₁ μ₂)

/-! ## 2. Nonnegative Orthant Invariance, Boundedness, and Global Well-Posedness -/
/-- `am2SerialField_ext` points inward on every boundary face of `ODE.nonnegOrthant (Fin 8)`. -/
theorem am2SerialField_ext_inward (sc : StoichCoeffs) (op : SerialOpParams) {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (hμ₁ : IsMonoGrowth μ₁ m₁) (hμ₂ : IsInhibitedGrowth μ₂ s₂m)
    {ξ : State8} (hξ : ξ ∈ ODE.nonnegOrthant (Fin 8)) (i : Fin 8) (hi : ξ i = 0) :
    0 ≤ am2SerialField_ext sc op μ₁ μ₂ ξ i := by
  have hnn := ODE.mem_nonnegOrthant_iff.mp hξ
  have hs11 : 0 ≤ s11 ξ := hnn 0; have hx11 : 0 ≤ x11 ξ := hnn 1
  have hs21 : 0 ≤ s21 ξ := hnn 2; have hx21 : 0 ≤ x21 ξ := hnn 3
  have hs12 : 0 ≤ s12 ξ := hnn 4; have hx12 : 0 ≤ x12 ξ := hnn 5
  have hm11 : 0 ≤ c1ExtendIci μ₁ (s11 ξ) :=
    c1ExtendIci_of_nonneg μ₁ hs11 ▸ hμ₁.nonneg_of_nonneg hs11
  have hm12 : 0 ≤ c1ExtendIci μ₁ (s12 ξ) :=
    c1ExtendIci_of_nonneg μ₁ hs12 ▸ hμ₁.nonneg_of_nonneg hs12
  have h01 : c1ExtendIci μ₁ 0 = 0 := c1ExtendIci_of_nonneg μ₁ le_rfl ▸ hμ₁.apply_zero
  have h02 : c1ExtendIci μ₂ 0 = 0 := c1ExtendIci_of_nonneg μ₂ le_rfl ▸ hμ₂.apply_zero
  have hD₁ := op.D₁_pos.le; have hD₂ := op.D₂_pos.le
  have hs1 := op.s1In_nonneg; have hs2 := op.s2In_nonneg; have hk₂ := sc.k₂_nonneg
  rw [am2SerialField_ext_def]; fin_cases i <;> [
    (change 0 ≤ s11 _; rw [s11_am2SerialField, show s11 ξ = 0 from hi, h01]);
    (change 0 ≤ x11 _; rw [x11_am2SerialField, show x11 ξ = 0 from hi]);
    (change 0 ≤ s21 _; rw [s21_am2SerialField, show s21 ξ = 0 from hi, h02]);
    (change 0 ≤ x21 _; rw [x21_am2SerialField, show x21 ξ = 0 from hi]);
    (change 0 ≤ s12 _; rw [s12_am2SerialField, show s12 ξ = 0 from hi, h01]);
    (change 0 ≤ x12 _; rw [x12_am2SerialField, show x12 ξ = 0 from hi]);
    (change 0 ≤ s22 _; rw [s22_am2SerialField, show s22 ξ = 0 from hi, h02]);
    (change 0 ≤ x22 _; rw [x22_am2SerialField, show x22 ξ = 0 from hi])] <;>
    simp only [sub_zero, mul_zero, zero_mul, add_zero] <;> positivity
private lemma norm_le_boxCube8 {l u : ℝ} {y : State8} (hy : y ∈ ODE.boxCube (Fin 8) l u) :
    ‖y‖ ≤ Real.sqrt (8 : ℕ) * max |l| |u| := by
  rw [← sq_le_sq₀ (norm_nonneg y) (by positivity), EuclideanSpace.real_norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq <| by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [(ODE.mem_boxCube_iff.mp hy i).1, neg_le_abs l, le_max_left |l| |u|],
     (ODE.mem_boxCube_iff.mp hy i).2.trans ((le_abs_self u).trans (le_max_right _ _))⟩) 2
private lemma isCompact_boxCube8 (l u : ℝ) : IsCompact (ODE.boxCube (Fin 8) l u) :=
  Metric.isCompact_of_isClosed_isBounded (ODE.isClosed_boxCube (Fin 8) l u)
    (isBounded_iff_forall_norm_le.mpr ⟨_, fun _ hy ↦ norm_le_boxCube8 hy⟩)
/-- Every local forward ODE solution of `am2SerialField_ext` starting in `ODE.nonnegOrthant (Fin 8)`
remains in `ODE.nonnegOrthant (Fin 8)` throughout `[0, T]`. -/
theorem mem_nonnegOrthant_of_isLocalForwardODESol (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (hμ₁ : IsMonoGrowth μ₁ m₁) (hμ₂ : IsInhibitedGrowth μ₂ s₂m)
    {ξ₀ : State8} (hξ₀ : ξ₀ ∈ ODE.nonnegOrthant (Fin 8)) {T : ℝ} {ξ : ℝ → State8}
    (hξ : ODE.IsLocalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ T ξ) :
    ∀ t ∈ Icc 0 T, ξ t ∈ ODE.nonnegOrthant (Fin 8) := by
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_Icc.image_of_continuousOn hξ.continuousOn).isBounded.subset_closedBall (0 : State8)
  let R := max R₀ 0; have hR_nn : 0 ≤ R := le_max_right _ _; have hR_le : -R ≤ R := by linarith
  have hbox : ∀ t ∈ Icc 0 T, ξ t ∈ ODE.boxCube (Fin 8) (-R) R := fun t ht ↦
    ODE.mem_boxCube_iff.mpr fun i ↦ abs_le.mp <| (le_of_sq_le_sq (by simpa [sq_abs] using
      (EuclideanSpace.real_norm_sq_eq (ξ t) ▸ Finset.single_le_sum (fun j _ ↦
        sq_nonneg ((ξ t).ofLp j)) (Finset.mem_univ i) : (ξ t).ofLp i ^ 2 ≤ ‖ξ t‖ ^ 2))
      (norm_nonneg _)).trans <|
        (mem_closedBall_zero_iff.mp (hR₀ ⟨t, ht, rfl⟩)).trans (le_max_left _ _)
  obtain ⟨L, hL⟩ := ((locallyLipschitz_am2SerialField_ext sc op hμ₁.contDiffOn
    hμ₂.contDiffOn).locallyLipschitzOn (s := ODE.boxCube (Fin 8) (-R)
      R)).exists_lipschitzOnWith_of_compact (isCompact_boxCube8 (-R) R)
  refine ODE.mem_nonnegOrthant_of_inward (v := fun _ y ↦ am2SerialField_ext sc op μ₁ μ₂
    (ODE.clampCube hR_le y)) (L := (L : ℝ)) hξ.continuousOn (fun t ht ↦ (ODE.clampCube_eq_self
    hR_le (hbox t (Ioo_subset_Icc_self ht))).symm ▸ hξ.hasDerivAt ht) (hξ.apply_zero ▸ hξ₀)
    (fun _ _ y z ↦ ?_) fun _ _ y hy i hi ↦ ?_
  · have h1 :=
      hL.dist_le_mul _ (ODE.clampCube_mem_boxCube hR_le y) _ (ODE.clampCube_mem_boxCube hR_le z)
    have h2 := (ODE.lipschitzWith_one_clampCube hR_le (ι := Fin 8)).dist_le_mul y z
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
  · refine am2SerialField_ext_inward sc op hμ₁ hμ₂ (ODE.mem_nonnegOrthant_iff.mpr fun j ↦ ?_)
      i <| by rw [ODE.clampCube_apply, hi, Set.projIcc_of_mem hR_le ⟨by linarith, hR_nn⟩]
    rw [ODE.clampCube_apply]
    rcases le_total (y j) R with hle | hge
    · rw [Set.projIcc_of_mem hR_le ⟨by linarith [ODE.mem_nonnegOrthant_iff.mp hy j], hle⟩]
      exact ODE.mem_nonnegOrthant_iff.mp hy j
    · rw [Set.projIcc_of_right_le hR_le hge]; exact hR_nn
/-- First-chemostat cascade coordinate `Z₁¹ = S₁¹ + k₁ X₁¹`. -/
def z11 (sc : StoichCoeffs) (ξ : State8) : ℝ := s11 ξ + sc.k₁ * x11 ξ
/-- First-chemostat cascade coordinate `Z₂¹ = S₂¹ + k₃ X₂¹ - k₂ X₁¹`. -/
def z21 (sc : StoichCoeffs) (ξ : State8) : ℝ := s21 ξ + sc.k₃ * x21 ξ - sc.k₂ * x11 ξ
/-- Second-chemostat cascade coordinate `Z₁² = S₁² + k₁ X₁²`. -/
def z12 (sc : StoichCoeffs) (ξ : State8) : ℝ := s12 ξ + sc.k₁ * x12 ξ
/-- Second-chemostat cascade coordinate `Z₂² = S₂² + k₃ X₂² - k₂ X₁²`. -/
def z22 (sc : StoichCoeffs) (ξ : State8) : ℝ := s22 ξ + sc.k₃ * x22 ξ - sc.k₂ * x12 ξ
/-- Defining equality for `z11`. -/
theorem z11_def (sc : StoichCoeffs) (ξ : State8) : z11 sc ξ = s11 ξ + sc.k₁ * x11 ξ := rfl
/-- Defining equality for `z21`. -/
theorem z21_def (sc : StoichCoeffs) (ξ : State8) :
    z21 sc ξ = s21 ξ + sc.k₃ * x21 ξ - sc.k₂ * x11 ξ := rfl
/-- Defining equality for `z12`. -/
theorem z12_def (sc : StoichCoeffs) (ξ : State8) : z12 sc ξ = s12 ξ + sc.k₁ * x12 ξ := rfl
/-- Defining equality for `z22`. -/
theorem z22_def (sc : StoichCoeffs) (ξ : State8) :
    z22 sc ξ = s22 ξ + sc.k₃ * x22 ξ - sc.k₂ * x12 ξ := rfl
section CascadeHd
variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {ξ : ℝ → State8} {S : Set ℝ}
  {t : ℝ}
private lemma chd (h : HasDerivWithinAt ξ (am2SerialField_ext sc op μ₁ μ₂ (ξ t)) S t) (i : Fin 8) :
    HasDerivWithinAt (fun s ↦ (ξ s).ofLp i) ((am2SerialField_ext sc op μ₁ μ₂ (ξ t)).ofLp i) S t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t h
private lemma z11_hd (h : HasDerivWithinAt ξ (am2SerialField_ext sc op μ₁ μ₂ (ξ t)) S t) :
    HasDerivWithinAt (fun s ↦ z11 sc (ξ s) - op.s1In) (-op.D₁ * (z11 sc (ξ t) - op.s1In)) S t :=
  (((chd h 0).add ((chd h 1).const_mul sc.k₁)).sub_const op.s1In).congr_deriv <| by
    rw [← s11_def, ← x11_def, am2SerialField_ext_def, s11_am2SerialField,
      x11_am2SerialField, z11_def]; ring
private lemma z21_hd (h : HasDerivWithinAt ξ (am2SerialField_ext sc op μ₁ μ₂ (ξ t)) S t) :
    HasDerivWithinAt (fun s ↦ z21 sc (ξ s) - op.s2In) (-op.D₁ * (z21 sc (ξ t) - op.s2In)) S t :=
  ((((chd h 2).add ((chd h 3).const_mul sc.k₃)).sub ((chd h 1).const_mul sc.k₂)).sub_const
    op.s2In).congr_deriv <| by
    rw [← s21_def, ← x21_def, ← x11_def, am2SerialField_ext_def, s21_am2SerialField,
      x21_am2SerialField, x11_am2SerialField, z21_def]; ring
private lemma z12_hd (h : HasDerivWithinAt ξ (am2SerialField_ext sc op μ₁ μ₂ (ξ t)) S t) :
    HasDerivWithinAt (fun s ↦ z12 sc (ξ s) - op.s1In)
      (op.D₂ * ((z11 sc (ξ t) - op.s1In) - (z12 sc (ξ t) - op.s1In))) S t :=
  (((chd h 4).add ((chd h 5).const_mul sc.k₁)).sub_const op.s1In).congr_deriv <| by
    rw [← s12_def, ← x12_def, am2SerialField_ext_def, s12_am2SerialField, x12_am2SerialField,
      z11_def, z12_def]; ring
private lemma z22_hd (h : HasDerivWithinAt ξ (am2SerialField_ext sc op μ₁ μ₂ (ξ t)) S t) :
    HasDerivWithinAt (fun s ↦ z22 sc (ξ s) - op.s2In)
      (op.D₂ * ((z21 sc (ξ t) - op.s2In) - (z22 sc (ξ t) - op.s2In))) S t :=
  ((((chd h 6).add ((chd h 7).const_mul sc.k₃)).sub ((chd h 5).const_mul sc.k₂)).sub_const
    op.s2In).congr_deriv <| by
    rw [← s22_def, ← x22_def, ← x12_def, am2SerialField_ext_def, s22_am2SerialField,
      x22_am2SerialField, x12_am2SerialField, z21_def, z22_def]; ring
end CascadeHd
private lemma eq_mul_exp_on_Icc {c T : ℝ} {y : ℝ → ℝ} (hT : 0 ≤ T)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (c * y t) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, y t = y 0 * Real.exp (c * t) := fun t ht ↦ by
  let g := fun s ↦ y s * Real.exp (-c * s)
  have hgc : ContinuousOn g (Icc 0 T) := ContinuousOn.mul (fun s hs ↦ (hy s hs).continuousWithinAt)
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hgz : ∀ s ∈ interior (Icc 0 T), HasDerivWithinAt g 0 (interior (Icc 0 T)) s := fun s hs ↦
    (((hy s (interior_subset hs)).mul (((hasDerivAt_id' s).const_mul
      (-c)).exp.hasDerivWithinAt)).mono interior_subset).congr_deriv (by ring)
  have heq := le_antisymm
    ((antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hgc hgz
      fun _ _ ↦ le_rfl) ⟨le_rfl, hT⟩ ht ht.1)
    ((monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hgc hgz
      fun _ _ ↦ le_rfl) ⟨le_rfl, hT⟩ ht ht.1)
  have hexp : g t * Real.exp (c * t) = y t := by
    dsimp [g]; rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
  simpa [g] using hexp.symm.trans (congrArg (· * Real.exp (c * t)) heq)
private lemma barrier_cascade_Icc {w₁ w₂ : ℝ → ℝ} {T d : ℝ} (hT : 0 ≤ T) (hd : 0 < d)
    (hw₁ : ∀ t ∈ Icc 0 T, |w₁ t| ≤ |w₁ 0|)
    (hw₂ : ∀ t ∈ Icc 0 T, HasDerivWithinAt w₂ (d * (w₁ t - w₂ t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, |w₂ t| ≤ max |w₁ 0| |w₂ 0| := fun t ht ↦ by
  have hup : ∀ {u₁ u₂ : ℝ → ℝ}, (∀ s ∈ Icc 0 T, u₁ s ≤ |w₁ 0|) → u₂ 0 ≤ |w₂ 0| →
      (∀ s ∈ Icc 0 T, HasDerivWithinAt u₂ (d * (u₁ s - u₂ s)) (Icc 0 T) s) →
      u₂ t ≤ max |w₁ 0| |w₂ 0| := fun {u₁ u₂} hu₁ hu₂0 hu₂ ↦ by
    rcases hT.eq_or_lt with rfl | hT_pos
    · rw [le_antisymm ht.2 ht.1]; exact hu₂0.trans (le_max_right _ _)
    · have hIco := ODE.le_of_hasDerivWithinAt_nonpos_of_gt
        (fun s hs ↦ (hu₂ s (Ico_subset_Icc_self hs)).continuousWithinAt.mono Ico_subset_Icc_self)
        (fun s hs ↦ ((hu₂ s (Ico_subset_Icc_self hs)).mono
          (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin (mem_of_superset
            (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2)) fun _ hr ↦ ⟨hr.1, hr.2.le⟩))
        (hu₂0.trans (le_max_right _ _)) fun s hs _ ↦ mul_nonpos_of_nonneg_of_nonpos hd.le
          (by linarith [hu₁ s (Ico_subset_Icc_self hs), le_max_left |w₁ 0| |w₂ 0|])
      rcases ht.2.lt_or_eq with hlt | hEq
      · exact hIco t ⟨ht.1, hlt⟩
      · have hne : (𝓝[Ioo 0 T] T).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hT_pos]; infer_instance
        exact hEq ▸ le_of_tendsto ((hu₂ T ⟨hT_pos.le, le_rfl⟩).continuousWithinAt.mono_left
          (nhdsWithin_mono T Ioo_subset_Icc_self))
          (mem_of_superset self_mem_nhdsWithin fun s hs ↦ hIco s (Ioo_subset_Ico_self hs))
  have hneg := hup (u₁ := fun s ↦ -w₁ s) (u₂ := fun s ↦ -w₂ s)
    (fun s hs ↦ (neg_le_abs (w₁ s)).trans (hw₁ s hs)) (neg_le_abs (w₂ 0))
    fun s hs ↦ (hw₂ s hs).neg.congr_deriv (by ring)
  exact abs_le.mpr ⟨by linarith, hup (fun s hs ↦ (le_abs_self (w₁ s)).trans (hw₁ s hs))
    (le_abs_self (w₂ 0)) hw₂⟩
/-- Exact exponential formula `Z₁¹(ξ(t)) - S₁^{in} = (Z₁¹(ξ₀) - S₁^{in}) e^{-D₁ t}` on `[0, T]`. -/
theorem z11_sub_s1In_eq_on_Icc (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {T : ℝ} {ξ : ℝ → State8}
    (hξ : ODE.IsLocalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ T ξ) :
    ∀ t ∈ Icc 0 T, z11 sc (ξ t) - op.s1In = (z11 sc ξ₀ - op.s1In) * Real.exp (-op.D₁ * t) := by
  simpa only [hξ.apply_zero] using
    eq_mul_exp_on_Icc (c := -op.D₁) hξ.nonneg fun t ht ↦ z11_hd (hξ.hasDerivWithinAt ht)
/-- Exact exponential formula `Z₂¹(ξ(t)) - S₂^{in} = (Z₂¹(ξ₀) - S₂^{in}) e^{-D₁ t}` on `[0, T]`. -/
theorem z21_sub_s2In_eq_on_Icc (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {T : ℝ} {ξ : ℝ → State8}
    (hξ : ODE.IsLocalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ T ξ) :
    ∀ t ∈ Icc 0 T, z21 sc (ξ t) - op.s2In = (z21 sc ξ₀ - op.s2In) * Real.exp (-op.D₁ * t) := by
  simpa only [hξ.apply_zero] using
    eq_mul_exp_on_Icc (c := -op.D₁) hξ.nonneg fun t ht ↦ z21_hd (hξ.hasDerivWithinAt ht)
private lemma abs_exp_le_init {a c t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    |c * Real.exp (-a * t)| ≤ |c| :=
  (abs_mul _ _).trans_le <| (abs_of_pos (Real.exp_pos _)).symm ▸ mul_le_of_le_one_right
    (abs_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht))
/-- Barrier bound `|Z₁²(ξ(t)) - S₁^{in}| ≤ max |Z₁¹(ξ₀) - S₁^{in}| |Z₁²(ξ₀) - S₁^{in}|` on
`[0, T]`. -/
theorem abs_z12_sub_s1In_le_on_Icc (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {T : ℝ} {ξ : ℝ → State8}
    (hξ : ODE.IsLocalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ T ξ) :
    ∀ t ∈ Icc 0 T, |z12 sc (ξ t) - op.s1In| ≤ max |z11 sc ξ₀ - op.s1In| |z12 sc ξ₀ - op.s1In| := by
  simpa only [hξ.apply_zero] using barrier_cascade_Icc (w₁ := fun s ↦ z11 sc (ξ s) - op.s1In)
    (w₂ := fun s ↦ z12 sc (ξ s) - op.s1In) hξ.nonneg op.D₂_pos
    (fun t ht ↦ (z11_sub_s1In_eq_on_Icc sc op μ₁ μ₂ hξ t ht).symm ▸ by
      rw [hξ.apply_zero]; exact abs_exp_le_init op.D₁_pos.le ht.1)
    fun t ht ↦ z12_hd (hξ.hasDerivWithinAt ht)
/-- Barrier bound `|Z₂²(ξ(t)) - S₂^{in}| ≤ max |Z₂¹(ξ₀) - S₂^{in}| |Z₂²(ξ₀) - S₂^{in}|` on
`[0, T]`. -/
theorem abs_z22_sub_s2In_le_on_Icc (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {T : ℝ} {ξ : ℝ → State8}
    (hξ : ODE.IsLocalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ T ξ) :
    ∀ t ∈ Icc 0 T, |z22 sc (ξ t) - op.s2In| ≤ max |z21 sc ξ₀ - op.s2In| |z22 sc ξ₀ - op.s2In| := by
  simpa only [hξ.apply_zero] using barrier_cascade_Icc (w₁ := fun s ↦ z21 sc (ξ s) - op.s2In)
    (w₂ := fun s ↦ z22 sc (ξ s) - op.s2In) hξ.nonneg op.D₂_pos
    (fun t ht ↦ (z21_sub_s2In_eq_on_Icc sc op μ₁ μ₂ hξ t ht).symm ▸ by
      rw [hξ.apply_zero]; exact abs_exp_le_init op.D₁_pos.le ht.1)
    fun t ht ↦ z22_hd (hξ.hasDerivWithinAt ht)
/-- Uniform coordinatewise upper bound for trajectories starting at `ξ₀ ∈ ℝ₊⁸`. -/
noncomputable def stateBound (sc : StoichCoeffs) (op : SerialOpParams) (ξ₀ : State8) : ℝ :=
  let M₁ := op.s1In + max |z11 sc ξ₀ - op.s1In| |z12 sc ξ₀ - op.s1In|
  let M₂ := op.s2In + max |z21 sc ξ₀ - op.s2In| |z22 sc ξ₀ - op.s2In|
  let M₃ := M₂ + sc.k₂ * (M₁ / sc.k₁); max (max M₁ (M₁ / sc.k₁)) (max M₃ (M₃ / sc.k₃))
/-- Defining equality for `stateBound`. -/
theorem stateBound_def (sc : StoichCoeffs) (op : SerialOpParams) (ξ₀ : State8) :
    stateBound sc op ξ₀ =
      let M₁ := op.s1In + max |z11 sc ξ₀ - op.s1In| |z12 sc ξ₀ - op.s1In|
      let M₂ := op.s2In + max |z21 sc ξ₀ - op.s2In| |z22 sc ξ₀ - op.s2In|
      let M₃ := M₂ + sc.k₂ * (M₁ / sc.k₁); max (max M₁ (M₁ / sc.k₁)) (max M₃ (M₃ / sc.k₃)) := rfl
/-- `stateBound sc op ξ₀` is always nonnegative. -/
theorem stateBound_nonneg (sc : StoichCoeffs) (op : SerialOpParams) (ξ₀ : State8) :
    0 ≤ stateBound sc op ξ₀ :=
  le_max_of_le_left
    (le_max_of_le_left (add_nonneg op.s1In_nonneg (le_max_of_le_left (abs_nonneg _))))
private lemma mem_boxCube_stateBound_of_z {sc : StoichCoeffs} {op : SerialOpParams}
    {ξ₀ ξ : State8} (hξ : ξ ∈ ODE.nonnegOrthant (Fin 8))
    (hz11 : |z11 sc ξ - op.s1In| ≤ max |z11 sc ξ₀ - op.s1In| |z12 sc ξ₀ - op.s1In|)
    (hz12 : |z12 sc ξ - op.s1In| ≤ max |z11 sc ξ₀ - op.s1In| |z12 sc ξ₀ - op.s1In|)
    (hz21 : |z21 sc ξ - op.s2In| ≤ max |z21 sc ξ₀ - op.s2In| |z22 sc ξ₀ - op.s2In|)
    (hz22 : |z22 sc ξ - op.s2In| ≤ max |z21 sc ξ₀ - op.s2In| |z22 sc ξ₀ - op.s2In|) :
    ξ ∈ ODE.boxCube (Fin 8) 0 (stateBound sc op ξ₀) := by
  have comp : ∀ {s1 x1 s2 x2 B₁ B₂ : ℝ}, 0 ≤ s1 → 0 ≤ x1 → 0 ≤ s2 → 0 ≤ x2 →
      |s1 + sc.k₁ * x1 - op.s1In| ≤ B₁ → |s2 + sc.k₃ * x2 - sc.k₂ * x1 - op.s2In| ≤ B₂ →
      let M₁ := op.s1In + B₁; let M₃ := op.s2In + B₂ + sc.k₂ * (M₁ / sc.k₁)
      s1 ≤ M₁ ∧ x1 ≤ M₁ / sc.k₁ ∧ s2 ≤ M₃ ∧ x2 ≤ M₃ / sc.k₃ :=
    fun {s1 x1 s2 x2 B₁ B₂} hs1 hx1 hs2 hx2 hz1 hz2 ↦ by
      have hx1' : x1 ≤ (op.s1In + B₁) / sc.k₁ :=
        (le_div_iff₀' sc.k₁_pos).mpr (by linarith [le_abs_self (s1 + sc.k₁ * x1 - op.s1In)])
      have hk := mul_le_mul_of_nonneg_left hx1' sc.k₂_nonneg
      have h2 := le_abs_self (s2 + sc.k₃ * x2 - sc.k₂ * x1 - op.s2In) |>.trans hz2
      exact ⟨by linarith [le_abs_self (s1 + sc.k₁ * x1 - op.s1In), mul_nonneg sc.k₁_nonneg hx1],
        hx1', by linarith [mul_nonneg sc.k₃_nonneg hx2], (le_div_iff₀' sc.k₃_pos).mpr (by linarith)⟩
  have hnn := ODE.mem_nonnegOrthant_iff.mp hξ
  have c1 := comp (hnn 0) (hnn 1) (hnn 2) (hnn 3) hz11 hz21
  have c2 := comp (hnn 4) (hnn 5) (hnn 6) (hnn 7) hz12 hz22
  rw [ODE.mem_boxCube_iff]; intro i; refine ⟨hnn i, ?_⟩; rw [stateBound_def]; fin_cases i
  · exact c1.1.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact c1.2.1.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact c1.2.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact c1.2.2.2.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact c2.1.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact c2.2.1.trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact c2.2.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact c2.2.2.2.trans ((le_max_right _ _).trans (le_max_right _ _))
/-- Every local forward ODE solution of `am2SerialField_ext` starting in
`ODE.nonnegOrthant (Fin 8)` stays inside `ODE.boxCube (Fin 8) 0 (stateBound sc op ξ₀)`. -/
theorem mem_boxCube_stateBound_of_isLocalForwardODESol (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (hμ₁ : IsMonoGrowth μ₁ m₁) (hμ₂ : IsInhibitedGrowth μ₂ s₂m)
    {ξ₀ : State8} (hξ₀ : ξ₀ ∈ ODE.nonnegOrthant (Fin 8)) {T : ℝ} {ξ : ℝ → State8}
    (hξ : ODE.IsLocalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ T ξ) :
    ∀ t ∈ Icc 0 T, ξ t ∈ ODE.boxCube (Fin 8) 0 (stateBound sc op ξ₀) := fun t ht ↦
  mem_boxCube_stateBound_of_z
    (mem_nonnegOrthant_of_isLocalForwardODESol sc op hμ₁ hμ₂ hξ₀ hξ t ht)
    ((z11_sub_s1In_eq_on_Icc sc op μ₁ μ₂ hξ t ht ▸ abs_exp_le_init op.D₁_pos.le ht.1).trans
      (le_max_left _ _)) (abs_z12_sub_s1In_le_on_Icc sc op μ₁ μ₂ hξ t ht)
    ((z21_sub_s2In_eq_on_Icc sc op μ₁ μ₂ hξ t ht ▸ abs_exp_le_init op.D₁_pos.le ht.1).trans
      (le_max_left _ _)) (abs_z22_sub_s2In_le_on_Icc sc op μ₁ μ₂ hξ t ht)
/-- **Global well-posedness, orthant invariance, and boundedness (`\label{prop}` parts 1–2)**:
every `ξ₀ ∈ ODE.nonnegOrthant (Fin 8)` admits a unique global forward ODE solution `ξ` of
`am2SerialField` in `ℝ₊⁸` (and `am2SerialField_ext` on `univ`), bounded by `√8 * stateBound`. -/
theorem existsUnique_globalForwardODESol_am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (hμ₁ : IsMonoGrowth μ₁ m₁) (hμ₂ : IsInhibitedGrowth μ₂ s₂m)
    {ξ₀ : State8} (hξ₀ : ξ₀ ∈ ODE.nonnegOrthant (Fin 8)) :
    ∃ ξ : ℝ → State8,
      ODE.IsGlobalForwardODESol (am2SerialField sc op μ₁ μ₂) (ODE.nonnegOrthant (Fin 8)) ξ₀ ξ ∧
      ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ ξ ∧
      (∀ t ≥ 0, ξ t ∈ ODE.boxCube (Fin 8) 0 (stateBound sc op ξ₀) ∧
        ‖ξ t‖ ≤ Real.sqrt (8 : ℕ) * stateBound sc op ξ₀) ∧
      (∀ η, ODE.IsGlobalForwardODESol (am2SerialField sc op μ₁ μ₂) (ODE.nonnegOrthant (Fin 8))
        ξ₀ η → EqOn η ξ (Ici 0)) ∧
      (∀ η, ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ η →
        EqOn η ξ (Ici 0)) := by
  have hlip := (locallyLipschitz_am2SerialField_ext sc op hμ₁.contDiffOn
    hμ₂.contDiffOn).locallyLipschitzOn (s := univ)
  obtain ⟨ξ, hξ_ext, hξK, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ hlip (isCompact_boxCube8 0 (stateBound sc op ξ₀)) (subset_univ _)
    (mem_boxCube_stateBound_of_z hξ₀ (le_max_left _ _) (le_max_right _ _)
      (le_max_left _ _) (le_max_right _ _))
    fun T _ η hη t ht ↦ mem_boxCube_stateBound_of_isLocalForwardODESol sc op hμ₁ hμ₂ hξ₀ hη t ht
  have hξ_orig := (isGlobalForwardODESol_am2SerialField_iff sc op μ₁ μ₂ ξ₀ ξ).mp
    (ODE.isGlobalForwardODESol_iff.mpr ⟨hξ_ext.apply_zero, fun t ht ↦
      ODE.mem_nonnegOrthant_iff.mpr fun i ↦ (ODE.mem_boxCube_iff.mp (hξK t ht) i).1,
      fun t ht ↦ hξ_ext.hasDerivWithinAt ht⟩)
  refine ⟨ξ, hξ_orig, hξ_ext, fun t ht ↦ ⟨hξK t ht, ?_⟩, fun η hη ↦ huniq η
    (((isGlobalForwardODESol_am2SerialField_iff sc op μ₁ μ₂ ξ₀ η).mpr hη).mono_domain
      (subset_univ _)), huniq⟩
  simpa only [abs_zero, abs_of_nonneg (stateBound_nonneg sc op ξ₀),
    max_eq_right (stateBound_nonneg sc op ξ₀)] using norm_le_boxCube8 (hξK t ht)
/-- Any global forward solution of `am2SerialField_ext` starting in `ODE.nonnegOrthant (Fin 8)`
remains nonnegative and uniformly norm-bounded for all `t ≥ 0`. -/
theorem norm_le_of_isGlobalForwardODESol_am2SerialField (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (hμ₁ : IsMonoGrowth μ₁ m₁) (hμ₂ : IsInhibitedGrowth μ₂ s₂m)
    {ξ₀ : State8} (hξ₀ : ξ₀ ∈ ODE.nonnegOrthant (Fin 8)) {ξ : ℝ → State8}
    (hξ : ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ ξ) :
    ∀ t ≥ 0, ξ t ∈ ODE.nonnegOrthant (Fin 8) ∧
      ‖ξ t‖ ≤ Real.sqrt (8 : ℕ) * stateBound sc op ξ₀ := fun t ht ↦ by
  obtain ⟨η, hη_orig, -, hη_bd, -, huniq⟩ :=
    existsUnique_globalForwardODESol_am2SerialField sc op hμ₁ hμ₂ hξ₀
  rw [huniq ξ hξ ht]; exact ⟨hη_orig.mem_domain ht, (hη_bd t ht).2⟩

/-! ## 3. Positive Invariance and Global Attractivity of `Ω` -/
/-- Exact exponential identity `Z₁¹(ξ(t)) - S₁^{in} = (Z₁¹(ξ₀) - S₁^{in}) e^{-D₁ t}` on `[0, ∞)`. -/
theorem z11_sub_s1In_eq_on_Ici (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {ξ : ℝ → State8}
    (hξ : ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ ξ) :
    ∀ t ≥ 0, z11 sc (ξ t) - op.s1In = (z11 sc ξ₀ - op.s1In) * Real.exp (-op.D₁ * t) :=
  fun t ht ↦ z11_sub_s1In_eq_on_Icc sc op μ₁ μ₂ (hξ.restrict_Icc ht) t ⟨ht, le_rfl⟩
/-- Exact exponential identity `Z₂¹(ξ(t)) - S₂^{in} = (Z₂¹(ξ₀) - S₂^{in}) e^{-D₁ t}` on `[0, ∞)`. -/
theorem z21_sub_s2In_eq_on_Ici (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {ξ : ℝ → State8}
    (hξ : ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ ξ) :
    ∀ t ≥ 0, z21 sc (ξ t) - op.s2In = (z21 sc ξ₀ - op.s2In) * Real.exp (-op.D₁ * t) :=
  fun t ht ↦ z21_sub_s2In_eq_on_Icc sc op μ₁ μ₂ (hξ.restrict_Icc ht) t ⟨ht, le_rfl⟩
private lemma cascade_exp_decay_Ici {w₁ w₂ : ℝ → ℝ} {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hw₁ : ∀ t ≥ 0, w₁ t = w₁ 0 * Real.exp (-d₁ * t))
    (hw₂ : ∀ t ≥ 0, HasDerivWithinAt w₂ (d₂ * (w₁ t - w₂ t)) (Ici 0) t) :
    let α := min d₁ d₂ / 2
    ∀ t ≥ 0, |w₂ t| ≤ ((d₂ / (d₂ - α)) * |w₁ 0| + |w₂ 0|) * Real.exp (-α * t) := by
  intro α; have hd1a : 0 ≤ d₁ - α := by dsimp [α]; linarith [min_le_left d₁ d₂]
  have hd2a : 0 < d₂ - α := by dsimp [α]; linarith [min_le_right d₁ d₂]
  let M := (d₂ / (d₂ - α)) * |w₁ 0| + |w₂ 0|
  have hup : ∀ {u₁ u₂ : ℝ → ℝ}, (∀ t ≥ 0, u₁ t = u₁ 0 * Real.exp (-d₁ * t)) →
      (∀ t ≥ 0, HasDerivWithinAt u₂ (d₂ * (u₁ t - u₂ t)) (Ici 0) t) →
      |u₁ 0| = |w₁ 0| → u₂ 0 ≤ |w₂ 0| → ∀ t ≥ 0, Real.exp (α * t) * u₂ t ≤ M :=
    fun {u₁ u₂} hu₁ hu₂ h1eq h2le t ht ↦ ODE.le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun s ↦ Real.exp (α * s) * u₂ s)
      (y' := fun s ↦ -(d₂ - α) * (Real.exp (α * s) * u₂ s) + d₂ * (Real.exp (α * s) * u₁ s))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        fun s hs ↦ (hu₂ s hs).continuousWithinAt)
      (fun s hs ↦ ((((hasDerivAt_id' s).const_mul α).exp.hasDerivWithinAt).mul
        ((hu₂ s hs).mono (Ici_subset_Ici.mpr hs))).congr_deriv (by ring))
      (by rw [mul_zero, Real.exp_zero, one_mul]
          exact h2le.trans (le_add_of_nonneg_of_le (by positivity) le_rfl))
      (fun s hs hgt ↦ by
        have hexp : Real.exp (α * s) * u₁ s ≤ |w₁ 0| := by
          rw [hu₁ s hs, mul_left_comm, ← Real.exp_add, show α * s + -d₁ * s = -(d₁ - α) * s by ring]
          exact (le_abs_self _).trans <| by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), h1eq]
            exact mul_le_of_le_one_right (abs_nonneg _)
              (Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ s from hs]))
        have hM_eq : -(d₂ - α) * M + d₂ * |w₁ 0| = -(d₂ - α) * |w₂ 0| := by
          dsimp [M]; field_simp [hd2a.ne']; ring
        nlinarith [mul_nonneg hd2a.le (abs_nonneg (w₂ 0))]) t ht
  intro t ht
  have hp := hup hw₁ hw₂ rfl (le_abs_self _) t ht
  have hn := hup (u₁ := fun s ↦ -w₁ s) (u₂ := fun s ↦ -w₂ s)
    (fun s hs ↦ by simp [hw₁ s hs])
    (fun s hs ↦ (hw₂ s hs).neg.congr_deriv (by ring)) (abs_neg _) (neg_le_abs _) t ht
  have hmul := mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩ :
    |Real.exp (α * t) * w₂ t| ≤ M) (Real.exp_pos (-α * t)).le
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at hmul
  rwa [mul_assoc, mul_comm |w₂ t|, ← mul_assoc, ← Real.exp_add,
    show α * t + -α * t = 0 by ring, Real.exp_zero, one_mul] at hmul
/-- Exponential decay of `|Z₁²(ξ(t)) - S₁^{in}|` for any global solution of `am2SerialField_ext`. -/
theorem abs_z12_sub_s1In_exp_le (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {ξ : ℝ → State8}
    (hξ : ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ ξ) :
    let α := min op.D₁ op.D₂ / 2
    ∀ t ≥ 0, |z12 sc (ξ t) - op.s1In| ≤
      ((op.D₂ / (op.D₂ - α)) * |z11 sc ξ₀ - op.s1In| + |z12 sc ξ₀ - op.s1In|) *
        Real.exp (-α * t) := by
  simpa only [hξ.apply_zero] using cascade_exp_decay_Ici (w₁ := fun s ↦ z11 sc (ξ s) - op.s1In)
    (w₂ := fun s ↦ z12 sc (ξ s) - op.s1In) op.D₁_pos op.D₂_pos
    (fun t ht ↦ by simpa [hξ.apply_zero] using z11_sub_s1In_eq_on_Ici sc op μ₁ μ₂ hξ t ht)
    fun t ht ↦ z12_hd (hξ.hasDerivWithinAt ht)
/-- Exponential decay of `|Z₂²(ξ(t)) - S₂^{in}|` for any global solution of `am2SerialField_ext`. -/
theorem abs_z22_sub_s2In_exp_le (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {ξ : ℝ → State8}
    (hξ : ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ ξ) :
    let α := min op.D₁ op.D₂ / 2
    ∀ t ≥ 0, |z22 sc (ξ t) - op.s2In| ≤
      ((op.D₂ / (op.D₂ - α)) * |z21 sc ξ₀ - op.s2In| + |z22 sc ξ₀ - op.s2In|) *
        Real.exp (-α * t) := by
  simpa only [hξ.apply_zero] using cascade_exp_decay_Ici (w₁ := fun s ↦ z21 sc (ξ s) - op.s2In)
    (w₂ := fun s ↦ z22 sc (ξ s) - op.s2In) op.D₁_pos op.D₂_pos
    (fun t ht ↦ by simpa [hξ.apply_zero] using z21_sub_s2In_eq_on_Ici sc op μ₁ μ₂ hξ t ht)
    fun t ht ↦ z22_hd (hξ.hasDerivWithinAt ht)
private lemma tendsto_of_abs_sub_le_exp {f : ℝ → ℝ} {L C a : ℝ} (ha : 0 < a)
    (hle : ∀ t ≥ 0, |f t - L| ≤ C * Real.exp (-a * t)) : Tendsto f atTop (𝓝 L) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have h := (Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul C
  simp only [Function.comp_def, id_eq, mul_zero] at h
  exact squeeze_zero_norm' (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using hle t ht) h
/-- Global convergence `Z₁¹(ξ(t)) → S₁^{in}` as `t → +∞`. -/
theorem tendsto_z11_atTop (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {ξ : ℝ → State8}
    (hξ : ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ ξ) :
    Tendsto (fun t ↦ z11 sc (ξ t)) atTop (𝓝 op.s1In) :=
  tendsto_of_abs_sub_le_exp op.D₁_pos fun t ht ↦ by
    rw [z11_sub_s1In_eq_on_Ici sc op μ₁ μ₂ hξ t ht, abs_mul, abs_of_pos (Real.exp_pos _)]
/-- Global convergence `Z₂¹(ξ(t)) → S₂^{in}` as `t → +∞`. -/
theorem tendsto_z21_atTop (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {ξ : ℝ → State8}
    (hξ : ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ ξ) :
    Tendsto (fun t ↦ z21 sc (ξ t)) atTop (𝓝 op.s2In) :=
  tendsto_of_abs_sub_le_exp op.D₁_pos fun t ht ↦ by
    rw [z21_sub_s2In_eq_on_Ici sc op μ₁ μ₂ hξ t ht, abs_mul, abs_of_pos (Real.exp_pos _)]
/-- Global convergence `Z₁²(ξ(t)) → S₁^{in}` as `t → +∞`. -/
theorem tendsto_z12_atTop (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {ξ : ℝ → State8}
    (hξ : ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ ξ) :
    Tendsto (fun t ↦ z12 sc (ξ t)) atTop (𝓝 op.s1In) :=
  tendsto_of_abs_sub_le_exp (half_pos (lt_min op.D₁_pos op.D₂_pos))
    (abs_z12_sub_s1In_exp_le sc op μ₁ μ₂ hξ)
/-- Global convergence `Z₂²(ξ(t)) → S₂^{in}` as `t → +∞`. -/
theorem tendsto_z22_atTop (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {ξ : ℝ → State8}
    (hξ : ODE.IsGlobalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ ξ₀ ξ) :
    Tendsto (fun t ↦ z22 sc (ξ t)) atTop (𝓝 op.s2In) :=
  tendsto_of_abs_sub_le_exp (half_pos (lt_min op.D₁_pos op.D₂_pos))
    (abs_z22_sub_s2In_exp_le sc op μ₁ μ₂ hξ)
private lemma mem_omegaSet_iff_z {sc : StoichCoeffs} {op : SerialOpParams} {ξ : State8} :
    ξ ∈ omegaSet sc op ↔ ξ ∈ ODE.nonnegOrthant (Fin 8) ∧
      z11 sc ξ = op.s1In ∧ z21 sc ξ = op.s2In ∧ z12 sc ξ = op.s1In ∧ z22 sc ξ = op.s2In := by
  rw [mem_omegaSet_iff, ODE.mem_nonnegOrthant_iff, z11_def, z21_def, z12_def, z22_def]
/-- **Positive invariance of `Ω`**: `omegaSet sc op` is positively invariant for
`am2SerialField_ext` on `Set.univ`. -/
theorem isPositivelyInvariant_omegaSet_ext (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (hμ₁ : IsMonoGrowth μ₁ m₁) (hμ₂ : IsInhibitedGrowth μ₂ s₂m) :
    ODE.IsPositivelyInvariant (am2SerialField_ext sc op μ₁ μ₂) (omegaSet sc op) := by
  rw [ODE.isPositivelyInvariant_iff]; intro ξ hξ hξ₀ t ht
  have hξ₀_z := mem_omegaSet_iff_z.mp hξ₀; rw [mem_omegaSet_iff_z]
  have hz11 := z11_sub_s1In_eq_on_Ici sc op μ₁ μ₂ hξ t ht
  have hz21 := z21_sub_s2In_eq_on_Ici sc op μ₁ μ₂ hξ t ht
  have hz12 := abs_z12_sub_s1In_exp_le sc op μ₁ μ₂ hξ t ht
  have hz22 := abs_z22_sub_s2In_exp_le sc op μ₁ μ₂ hξ t ht
  simp only [hξ₀_z.2.1, hξ₀_z.2.2.1, hξ₀_z.2.2.2.1, hξ₀_z.2.2.2.2, sub_self,
    zero_mul, abs_zero, mul_zero, add_zero] at hz11 hz21 hz12 hz22
  exact ⟨(norm_le_of_isGlobalForwardODESol_am2SerialField sc op hμ₁ hμ₂ hξ₀_z.1 hξ t ht).1,
    sub_eq_zero.mp hz11, sub_eq_zero.mp hz21,
    sub_eq_zero.mp (abs_nonpos_iff.mp hz12), sub_eq_zero.mp (abs_nonpos_iff.mp hz22)⟩
/-- **Positive invariance of `Ω` on `ℝ₊⁸`**: every global forward ODE solution
of `am2SerialField` in `ODE.nonnegOrthant (Fin 8)` starting in `omegaSet sc op` stays in `Ω`. -/
theorem omegaSet_positivelyInvariant (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (hμ₁ : IsMonoGrowth μ₁ m₁) (hμ₂ : IsInhibitedGrowth μ₂ s₂m)
    {ξ₀ : State8} (hξ₀ : ξ₀ ∈ omegaSet sc op) {ξ : ℝ → State8}
    (hξ : ODE.IsGlobalForwardODESol (am2SerialField sc op μ₁ μ₂) (ODE.nonnegOrthant (Fin 8))
      ξ₀ ξ) : ∀ t ≥ 0, ξ t ∈ omegaSet sc op := fun t ht ↦ by
  have hξ_u := ((isGlobalForwardODESol_am2SerialField_iff sc op μ₁ μ₂ ξ₀ ξ).mpr hξ).mono_domain
    (subset_univ _)
  exact isPositivelyInvariant_omegaSet_ext sc op hμ₁ hμ₂ ξ
    (hξ_u.apply_zero.symm ▸ hξ_u) (hξ_u.apply_zero.symm ▸ hξ₀) t ht
private lemma clamp_pair_spec {s x M k : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hM : 0 ≤ M) (hk : 0 < k) :
    let x' := min x (M / k); let s' := M - k * x'; let e := |s + k * x - M|
    0 ≤ s' ∧ 0 ≤ x' ∧ |x' - x| ≤ e / k ∧ |s' - s| ≤ 2 * e := by
  dsimp only
  have hxe : |min x (M / k) - x| ≤ |s + k * x - M| / k := by
    rcases le_total x (M / k) with hle | hge
    · rw [min_eq_left hle, sub_self, abs_zero]; positivity
    · rw [min_eq_right hge, abs_of_nonpos (sub_nonpos.mpr hge), neg_sub, sub_le_iff_le_add,
        ← add_div, le_div_iff₀ hk]; linarith [le_abs_self (s + k * x - M)]
  have hse : |M - k * min x (M / k) - s| ≤ 2 * |s + k * x - M| := by
    rw [show M - k * min x (M / k) - s = (M - (s + k * x)) + k * (x - min x (M / k)) by ring]
    have h1 := abs_add_le (M - (s + k * x)) (k * (x - min x (M / k)))
    rw [abs_sub_comm M, abs_mul, abs_of_pos hk, abs_sub_comm x] at h1
    linarith [(le_div_iff₀' hk).mp hxe]
  exact ⟨sub_nonneg.mpr ((le_div_iff₀' hk).mp (min_le_right _ _)),
    le_min hx (div_nonneg hM hk.le), hxe, hse⟩
private lemma omega_comp_approx (sc : StoichCoeffs) (op : SerialOpParams) {s₁ x₁ s₂ x₂ : ℝ}
    (hs1 : 0 ≤ s₁) (hx1 : 0 ≤ x₁) (hs2 : 0 ≤ s₂) (hx2 : 0 ≤ x₂) :
    let x1' := min x₁ (op.s1In / sc.k₁); let s1' := op.s1In - sc.k₁ * x1'
    let x2' := min x₂ ((op.s2In + sc.k₂ * x1') / sc.k₃)
    let s2' := op.s2In + sc.k₂ * x1' - sc.k₃ * x2'
    let e₁ := |s₁ + sc.k₁ * x₁ - op.s1In|; let e₂ := |s₂ + sc.k₃ * x₂ - sc.k₂ * x₁ - op.s2In|
    0 ≤ s1' ∧ 0 ≤ x1' ∧ 0 ≤ s2' ∧ 0 ≤ x2' ∧
      |s1' - s₁| + |x1' - x₁| + |s2' - s₂| + |x2' - x₂| ≤
        2 * e₁ + e₁ / sc.k₁ + 2 * (e₂ + sc.k₂ * (e₁ / sc.k₁)) +
          (e₂ + sc.k₂ * (e₁ / sc.k₁)) / sc.k₃ := by
  have c1 := clamp_pair_spec hs1 hx1 op.s1In_nonneg sc.k₁_pos
  have c2 := clamp_pair_spec hs2 hx2
    (add_nonneg op.s2In_nonneg (mul_nonneg sc.k₂_nonneg c1.2.1)) sc.k₃_pos
  dsimp only at c1 c2 ⊢
  have hcomp : |s₂ + sc.k₃ * x₂ - (op.s2In + sc.k₂ * min x₁ (op.s1In / sc.k₁))| ≤
      |s₂ + sc.k₃ * x₂ - sc.k₂ * x₁ - op.s2In| + sc.k₂ * |min x₁ (op.s1In / sc.k₁) - x₁| := by
    rw [show s₂ + sc.k₃ * x₂ - (op.s2In + sc.k₂ * min x₁ (op.s1In / sc.k₁)) =
      (s₂ + sc.k₃ * x₂ - sc.k₂ * x₁ - op.s2In) +
        sc.k₂ * (x₁ - min x₁ (op.s1In / sc.k₁)) by ring]
    simpa only [abs_mul, abs_of_pos sc.k₂_pos, abs_sub_comm x₁] using abs_add_le
      (s₂ + sc.k₃ * x₂ - sc.k₂ * x₁ - op.s2In) (sc.k₂ * (x₁ - min x₁ (op.s1In / sc.k₁)))
  have hk := mul_le_mul_of_nonneg_left c1.2.2.1 sc.k₂_nonneg
  have hd := div_le_div_of_nonneg_right (hcomp.trans (add_le_add_right hk _)) sc.k₃_nonneg
  exact ⟨c1.1, c1.2.1, c2.1, c2.2.1, by linarith [c1.2.2.2, c1.2.2.1, c2.2.2.2, c2.2.2.1]⟩
/-- **Global attractivity of `Ω` (`\label{prop}` part 3)**: every global forward ODE solution
`ξ` of `am2SerialField` in `ODE.nonnegOrthant (Fin 8)` satisfies
`Metric.infDist (ξ t) (omegaSet sc op) → 0` as `t → +∞`. -/
theorem tendsto_infDist_omegaSet (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    {ξ₀ : State8} {ξ : ℝ → State8}
    (hξ : ODE.IsGlobalForwardODESol (am2SerialField sc op μ₁ μ₂) (ODE.nonnegOrthant (Fin 8))
      ξ₀ ξ) : Tendsto (fun t ↦ Metric.infDist (ξ t) (omegaSet sc op)) atTop (𝓝 0) := by
  have hξ_ext := ((isGlobalForwardODESol_am2SerialField_iff sc op μ₁ μ₂ ξ₀ ξ).mpr hξ).mono_domain
    (subset_univ _)
  let err := fun a b : ℝ ↦ 2 * a + a / sc.k₁ + 2 * (b + sc.k₂ * (a / sc.k₁)) +
    (b + sc.k₂ * (a / sc.k₁)) / sc.k₃
  have tz := fun {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) ↦ by
    simpa only [abs_zero] using (tendsto_sub_nhds_zero_iff.mpr hf).abs
  have herr : ∀ {f g : ℝ → ℝ}, Tendsto f atTop (𝓝 0) → Tendsto g atTop (𝓝 0) →
      Tendsto (fun t ↦ err (f t) (g t)) atTop (𝓝 0) := fun hf hg ↦ by
    simpa [err] using ((((hf.const_mul 2).add (hf.div_const sc.k₁)).add
      ((hg.add ((hf.div_const sc.k₁).const_mul sc.k₂)).const_mul 2)).add
      ((hg.add ((hf.div_const sc.k₁).const_mul sc.k₂)).div_const sc.k₃))
  have hb_lim : Tendsto (fun t ↦ err |z11 sc (ξ t) - op.s1In| |z21 sc (ξ t) - op.s2In| +
      err |z12 sc (ξ t) - op.s1In| |z22 sc (ξ t) - op.s2In|) atTop (𝓝 0) := by
    simpa only [add_zero] using (herr (tz (tendsto_z11_atTop sc op μ₁ μ₂ hξ_ext))
      (tz (tendsto_z21_atTop sc op μ₁ μ₂ hξ_ext))).add (herr (tz (tendsto_z12_atTop sc op μ₁ μ₂
      hξ_ext)) (tz (tendsto_z22_atTop sc op μ₁ μ₂ hξ_ext)))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg)
    (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ ?_) hb_lim
  have hnn := ODE.mem_nonnegOrthant_iff.mp (hξ.mem_domain ht)
  have a1 := omega_comp_approx sc op (hnn 0) (hnn 1) (hnn 2) (hnn 3)
  have a2 := omega_comp_approx sc op (hnn 4) (hnn 5) (hnn 6) (hnn 7)
  let x11' := min (x11 (ξ t)) (op.s1In / sc.k₁)
  let x21' := min (x21 (ξ t)) ((op.s2In + sc.k₂ * x11') / sc.k₃)
  let x12' := min (x12 (ξ t)) (op.s1In / sc.k₁)
  let x22' := min (x22 (ξ t)) ((op.s2In + sc.k₂ * x12') / sc.k₃)
  let p := mkState8 (op.s1In - sc.k₁ * x11') x11' (op.s2In + sc.k₂ * x11' - sc.k₃ * x21') x21'
    (op.s1In - sc.k₁ * x12') x12' (op.s2In + sc.k₂ * x12' - sc.k₃ * x22') x22'
  have hmem : p ∈ omegaSet sc op := by
    rw [mem_omegaSet_iff]; refine ⟨fun i ↦ ?_, by simp [p], by simp [p], by simp [p], by simp [p]⟩
    fin_cases i <;> [exact a1.1; exact a1.2.1; exact a1.2.2.1; exact a1.2.2.2.1;
      exact a2.1; exact a2.2.1; exact a2.2.2.1; exact a2.2.2.2.1]
  have hsum : ‖p - ξ t‖ ≤ ∑ i : Fin 8, |(p - ξ t).ofLp i| := by
    refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    calc ‖p - ξ t‖ ^ 2
        = ∑ i : Fin 8, |(p - ξ t).ofLp i| * |(p - ξ t).ofLp i| := by
            rw [EuclideanSpace.real_norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← sq_abs, sq]
      _ ≤ ∑ i : Fin 8, |(p - ξ t).ofLp i| * ∑ j : Fin 8, |(p - ξ t).ofLp j| :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (Finset.single_le_sum (f := fun j : Fin 8 ↦ |(p - ξ t).ofLp j|)
                (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
      _ = (∑ i : Fin 8, |(p - ξ t).ofLp i|) ^ 2 := by rw [← Finset.sum_mul, sq]
  calc Metric.infDist (ξ t) (omegaSet sc op) ≤ dist (ξ t) p := Metric.infDist_le_dist_of_mem hmem
    _ = ‖p - ξ t‖ := by rw [dist_comm, dist_eq_norm]
    _ ≤ ∑ i : Fin 8, |(p - ξ t).ofLp i| := hsum
    _ ≤ _ := by
      rw [Fin.sum_univ_eight]
      simp only [← s11_def, ← x11_def, ← s21_def, ← x21_def, ← s12_def, ← x12_def, ← s22_def,
        ← x22_def, s11_sub, x11_sub, s21_sub, x21_sub, s12_sub, x12_sub, s22_sub, x22_sub,
        p, s11_mkState8, x11_mkState8, s21_mkState8, x21_mkState8, s12_mkState8, x12_mkState8,
        s22_mkState8, x22_mkState8, z11_def, z21_def, z12_def, z22_def] at a1 a2 ⊢
      dsimp only [err]; linarith [a1.2.2.2.2, a2.2.2.2.2]

/-! ## 4. Reduced 4D Dynamics on `M` and Cascade Stability Reduction -/
private noncomputable def liftCLM (sc : StoichCoeffs) : State4 →L[ℝ] State8 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ mkState8 (-sc.k₁ * x11R x) (x11R x)
        (sc.k₂ * x11R x - sc.k₃ * x21R x) (x21R x) (-sc.k₁ * x12R x) (x12R x)
        (sc.k₂ * x12R x - sc.k₃ * x22R x) (x22R x)
      map_add' := fun _ _ ↦ by apply state8_ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by apply state8_ext <;> simp <;> ring }
private lemma liftToOmega_eq_add (sc : StoichCoeffs) (op : SerialOpParams) (x : State4) :
    liftToOmega sc op x = liftToOmega sc op 0 + liftCLM sc x := by
  apply state8_ext <;> simp [liftCLM] <;> ring
private lemma liftCLM_am2ReducedField (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (x : State4) : liftCLM sc (am2ReducedField sc op μ₁ μ₂ x) =
      am2SerialField sc op μ₁ μ₂ (liftToOmega sc op x) := by
  apply state8_ext <;> simp [liftCLM] <;> ring
private lemma projReduced_am2SerialField_liftToOmega (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (x : State4) : projReduced (am2SerialField sc op μ₁ μ₂
      (liftToOmega sc op x)) = am2ReducedField sc op μ₁ μ₂ x := by apply state4_ext <;> simp
private lemma norm_projReduced_le (ξ : State8) : ‖projReduced ξ‖ ≤ ‖ξ‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_eight]
  simp only [← x11R_def, ← x21R_def, ← x12R_def, ← x22R_def, x11R_projReduced, x21R_projReduced,
    x12R_projReduced, x22R_projReduced, ← s11_def, ← x11_def, ← s21_def, ← x21_def, ← s12_def,
    ← x12_def, ← s22_def, ← x22_def]
  nlinarith [sq_nonneg (s11 ξ), sq_nonneg (s21 ξ), sq_nonneg (s12 ξ), sq_nonneg (s22 ξ)]
/-- An equilibrium `xStar` of `am2ReducedField` lifts to an equilibrium `liftToOmega sc op xStar`
of `am2SerialField_ext` when `xStar ∈ reducedDomainM sc op`. -/
theorem am2SerialField_liftToOmega_eq_zero (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) {xStar : State4} (hx : xStar ∈ reducedDomainM sc op)
    (heq : am2ReducedField sc op μ₁ μ₂ xStar = 0) :
    am2SerialField_ext sc op μ₁ μ₂ (liftToOmega sc op xStar) = 0 := by
  rw [am2SerialField_ext_eq_on_nonnegOrthant sc op μ₁ μ₂
    ((liftToOmega_mem_omegaSet_iff sc op xStar).mpr hx).1,
    ← liftCLM_am2ReducedField sc op μ₁ μ₂ xStar, heq, map_zero]
/-- **Global existence and uniqueness on `M`**: every
`x₀ ∈ reducedDomainM sc op` admits a unique global forward ODE solution `x` of `am2ReducedField`
in `reducedDomainM sc op` (which also uniquely solves `am2ReducedField_ext` on `Set.univ`). -/
theorem existsUnique_globalForwardODESol_am2ReducedField (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (hμ₁ : IsMonoGrowth μ₁ m₁) (hμ₂ : IsInhibitedGrowth μ₂ s₂m)
    {x₀ : State4} (hx₀ : x₀ ∈ reducedDomainM sc op) :
    ∃ x : ℝ → State4,
      ODE.IsGlobalForwardODESol (am2ReducedField sc op μ₁ μ₂) (reducedDomainM sc op) x₀ x ∧
      ODE.IsGlobalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) univ x₀ x ∧
      (∀ y, ODE.IsGlobalForwardODESol (am2ReducedField sc op μ₁ μ₂) (reducedDomainM sc op)
        x₀ y → EqOn y x (Ici 0)) ∧
      (∀ y, ODE.IsGlobalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) univ x₀ y →
        EqOn y x (Ici 0)) := by
  have hω₀ := (liftToOmega_mem_omegaSet_iff sc op x₀).mpr hx₀
  obtain ⟨ξ, hξ, -, -, -, -⟩ := existsUnique_globalForwardODESol_am2SerialField sc op hμ₁ hμ₂ hω₀.1
  have hξ_ω := omegaSet_positivelyInvariant sc op hμ₁ hμ₂ hω₀ hξ
  let x : ℝ → State4 := fun t ↦ projReduced (ξ t)
  have hx_M := (liftToOmega_trajectory_iff sc op μ₁ μ₂ x₀ x).mp
    ((ODE.isGlobalForwardODESol_iff.mpr ⟨hξ.apply_zero, hξ_ω, fun t ht ↦ hξ.hasDerivWithinAt
      ht⟩).congr fun t ht ↦ liftToOmega_projReduced_of_mem_omegaSet (hξ_ω t ht))
  have hx_ext := ((isGlobalForwardODESol_am2ReducedField_iff sc op μ₁ μ₂ x₀ x).mpr
    hx_M).mono_domain (subset_univ _)
  have hlip := (locallyLipschitz_am2ReducedField_ext sc op hμ₁.contDiffOn
    hμ₂.contDiffOn).locallyLipschitzOn (s := univ)
  refine ⟨x, hx_M, hx_ext, fun y hy ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hlip
    (((isGlobalForwardODESol_am2ReducedField_iff sc op μ₁ μ₂ x₀ y).mpr hy).mono_domain
      (subset_univ _)) hx_ext, fun y hy ↦ ODE.eqOn_Ici_of_locallyLipschitzOn hlip hy hx_ext⟩
/-- Every local forward solution of `am2ReducedField_ext` starting in `reducedDomainM sc op`
remains in `reducedDomainM sc op` throughout `[0, T]`. -/
theorem mem_reducedDomainM_of_isLocalForwardODESol (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (hμ₁ : IsMonoGrowth μ₁ m₁) (hμ₂ : IsInhibitedGrowth μ₂ s₂m)
    {x₀ : State4} (hx₀ : x₀ ∈ reducedDomainM sc op) {T : ℝ} {y : ℝ → State4}
    (hy : ODE.IsLocalForwardODESol (am2ReducedField_ext sc op μ₁ μ₂) univ x₀ T y) :
    ∀ t ∈ Icc 0 T, y t ∈ reducedDomainM sc op := by
  obtain ⟨x, hx_M, hx_ext, -, -⟩ :=
    existsUnique_globalForwardODESol_am2ReducedField sc op hμ₁ hμ₂ hx₀
  have hlip := (locallyLipschitz_am2ReducedField_ext sc op hμ₁.contDiffOn
    hμ₂.contDiffOn).locallyLipschitzOn (s := univ)
  exact fun t ht ↦ ODE.eqOn_Icc_of_locallyLipschitzOn hlip hy
    (hx_ext.restrict_Icc hy.nonneg) ht ▸ hx_M.mem_domain ht.1
/-- **Positive invariance of `M`**: `reducedDomainM sc op` is positively invariant for
`am2ReducedField_ext` on `Set.univ`. -/
theorem reducedDomainM_positivelyInvariant (sc : StoichCoeffs) (op : SerialOpParams)
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (hμ₁ : IsMonoGrowth μ₁ m₁) (hμ₂ : IsInhibitedGrowth μ₂ s₂m) :
    ODE.IsPositivelyInvariant (am2ReducedField_ext sc op μ₁ μ₂) (reducedDomainM sc op) := by
  rw [ODE.isPositivelyInvariant_iff]
  exact fun y hy hy₀ t ht ↦
    mem_reducedDomainM_of_isLocalForwardODESol sc op hμ₁ hμ₂ hy₀ (hy.restrict_Icc ht) t ⟨ht, le_rfl⟩
/-- Local exponential stability of an equilibrium `x₀` of an autonomous vector field `v : E → E`. -/
def IsLocallyExponentiallyStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (x₀ : E) : Prop :=
  v x₀ = 0 ∧ ∃ δ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (v (x t)) (Ici 0) t) →
    ‖x 0 - x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖
/-- Defining equality for `IsLocallyExponentiallyStable`. -/
theorem isLocallyExponentiallyStable_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (x₀ : E) : IsLocallyExponentiallyStable v x₀ = (v x₀ = 0 ∧ ∃ δ > (0 : ℝ),
      ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (v (x t)) (Ici 0) t) →
        ‖x 0 - x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖) := rfl
/-- Equivalent characterization of `IsLocallyExponentiallyStable`. -/
theorem isLocallyExponentiallyStable_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {x₀ : E} : IsLocallyExponentiallyStable v x₀ ↔ v x₀ = 0 ∧ ∃ δ > (0 : ℝ),
      ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ), ∀ x : ℝ → E, ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (v (x t)) (Ici 0) t) →
        ‖x 0 - x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := Iff.rfl
/-- An equilibrium that is locally exponentially stable satisfies `v x₀ = 0`. -/
theorem IsLocallyExponentiallyStable.apply_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {x₀ : E} (h : IsLocallyExponentiallyStable v x₀) :
    v x₀ = 0 := h.1
private lemma exists_first_exit_Icc {φ : ℝ → ℝ} {T B : ℝ} (hφ : ContinuousOn φ (Icc 0 T))
    (h0 : φ 0 < B) {s : ℝ} (hs : s ∈ Icc 0 T) (hBs : B ≤ φ s) :
    ∃ tstar ∈ Ioc 0 T, φ tstar = B ∧ ∀ u ∈ Ico 0 tstar, φ u < B := by
  let S := {u ∈ Icc 0 T | B ≤ φ u}
  have hm : sInf S ∈ S := (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨s, hs, hBs⟩ ⟨0, fun _ hz ↦ hz.1.1⟩
  have hlt : 0 < sInf S := lt_of_le_of_ne hm.1.1 fun h ↦ by linarith [h ▸ hm.2]
  have hbef : ∀ u ∈ Ico 0 (sInf S), φ u < B := fun u hu ↦ by_contra fun hge ↦
    not_le_of_gt hu.2 (csInf_le ⟨0, fun _ hz ↦ hz.1.1⟩ ⟨⟨hu.1, hu.2.le.trans hm.1.2⟩,
      not_lt.mp hge⟩)
  have hne : (𝓝[Ioo 0 (sInf S)] (sInf S)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hlt]; infer_instance
  exact ⟨sInf S, ⟨hlt, hm.1.2⟩, le_antisymm (le_of_tendsto ((hφ (sInf S) hm.1).mono_left
    (nhdsWithin_mono _ (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hm.1.2))))
    (mem_of_superset self_mem_nhdsWithin fun u hu ↦ (hbef u (Ioo_subset_Ico_self hu)).le)) hm.2,
    hbef⟩
private lemma tendsto_of_exp_decay {E : Type*} [NormedAddCommGroup E] {x : ℝ → E} {x₀ : E}
    {K α : ℝ} (hα : 0 < α) (hdec : ∀ t ≥ 0, ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖) :
    Tendsto x atTop (𝓝 x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp := ((Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul K).mul_const ‖x 0 - x₀‖
  simp only [Function.comp_def, id_eq, mul_zero, zero_mul] at hexp
  exact squeeze_zero_norm' (Eventually.mono (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ by
    rw [norm_norm]; exact hdec t ht) hexp
/-- Under local Lipschitzness and local-to-global continuation near `x₀`, local exponential
stability implies `ODE.IsLocallyAsymptoticallyStable`. -/
theorem IsLocallyExponentiallyStable.isLocallyAsymptoticallyStable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E → E} {x₀ : E}
    (h : IsLocallyExponentiallyStable v x₀) {r : ℝ} (hr : 0 < r)
    (hlip : LocallyLipschitzOn (Metric.ball x₀ r) v)
    (hglob : ∀ y₀ ∈ Metric.ball x₀ r, ∃ x : ℝ → E, ODE.IsGlobalForwardODESol v univ y₀ x) :
    ODE.IsLocallyAsymptoticallyStable v x₀ := by
  obtain ⟨hv0, δ, hδ, K, hK, α, hα, hdec⟩ := h; have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  rw [ODE.isLocallyAsymptoticallyStable_iff, ODE.isLyapunovStable_iff]
  refine ⟨⟨hv0, fun ε hε ↦ ?_⟩, min r δ, lt_min hr hδ, fun y hy hy0 ↦ tendsto_of_exp_decay hα
    (hdec y hy.continuousOn (fun s hs ↦ hy.hasDerivWithinAt hs) (hy0.trans_le (min_le_right _ _)))⟩
  refine ⟨min (r / (2 * K)) (min δ (ε / K)), lt_min (div_pos hr (by positivity))
    (lt_min hδ (div_pos hε hK_pos)), fun T hT x hx hx0 t ht ↦ ?_⟩
  obtain ⟨y, hy⟩ := hglob (x 0) (Metric.mem_ball.mpr <| dist_eq_norm (x 0) x₀ ▸
    (hx0.trans_le (min_le_left _ _)).trans_le (div_le_self hr.le (by linarith)))
  have hy_exp : ∀ s ≥ 0, ‖y s - x₀‖ ≤ K * Real.exp (-α * s) * ‖x 0 - x₀‖ := fun s hs ↦ by
    simpa only [hy.apply_zero] using hdec y hy.continuousOn (fun τ hτ ↦ hy.hasDerivWithinAt hτ)
      (hy.apply_zero ▸ hx0.trans_le ((min_le_right _ _).trans (min_le_left _ _))) s hs
  have hy_half : ∀ s ≥ 0, ‖y s - x₀‖ < r / 2 := fun s hs ↦ by
    have h1 := (hy_exp s hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith)) hK_pos.le) (norm_nonneg _))
    have h2 : K * 1 * ‖x 0 - x₀‖ < K * 1 * (r / (2 * K)) := by
      gcongr; exact hx0.trans_le (min_le_left _ _)
    linarith [show K * 1 * (r / (2 * K)) = r / 2 by field_simp [hK_pos.ne']]
  have hy_loc : ∀ U ≥ (0 : ℝ), ODE.IsLocalForwardODESol v (Metric.ball x₀ r) (x 0) U y :=
    fun U hU ↦ ODE.isLocalForwardODESol_iff.mpr ⟨hU, hy.apply_zero, fun u hu ↦
      Metric.mem_ball.mpr (dist_eq_norm (y u) x₀ ▸ (hy_half u hu.1).trans (by linarith)),
      fun u hu ↦ (hy.hasDerivWithinAt hu.1).mono Icc_subset_Ici_self⟩
  have hx_ball : ∀ s ∈ Icc 0 T, x s ∈ Metric.ball x₀ r := fun s hs ↦ by
    by_contra hns; rw [Metric.mem_ball, dist_eq_norm, not_lt] at hns
    obtain ⟨tstar, ht_Ioc, hteq, hbef⟩ := exists_first_exit_Icc (φ := fun τ ↦ ‖x τ - x₀‖)
      (hx.continuousOn.sub continuousOn_const).norm (B := 3 * r / 4)
      (by have := hy_half 0 le_rfl; rw [hy.apply_zero] at this; linarith) hs (by linarith)
    have heq_t := ODE.eqOn_Icc_of_locallyLipschitzOn hlip (ODE.isLocalForwardODESol_iff.mpr
      ⟨ht_Ioc.1.le, hx.apply_zero, fun u hu ↦ Metric.mem_ball.mpr (dist_eq_norm (x u) x₀ ▸
        hu.2.lt_or_eq.elim (fun hlt ↦ (hbef u ⟨hu.1, hlt⟩).trans (by linarith))
          fun hEq ↦ by linarith [hEq ▸ hteq]), fun u hu ↦ (hx.hasDerivWithinAt
            ⟨hu.1, hu.2.trans ht_Ioc.2⟩).mono (Icc_subset_Icc_right ht_Ioc.2)⟩)
      (hy_loc tstar ht_Ioc.1.le)
    rw [heq_t ⟨ht_Ioc.1.le, le_rfl⟩] at hteq; linarith [hy_half tstar ht_Ioc.1.le]
  have heq := ODE.eqOn_Icc_of_locallyLipschitzOn hlip (ODE.isLocalForwardODESol_iff.mpr
    ⟨hT, hx.apply_zero, hx_ball, fun s hs ↦ hx.hasDerivWithinAt hs⟩) (hy_loc T hT)
  have h1 := (congrArg (‖· - x₀‖) (heq ht) ▸ hy_exp t ht.1).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])) hK_pos.le)
    (norm_nonneg _))
  have h2 : K * 1 * ‖x 0 - x₀‖ < K * 1 * (ε / K) := by
    gcongr; exact hx0.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  linarith [show K * 1 * (ε / K) = ε by field_simp [hK_pos.ne']]
/-- **Poincaré–Lyapunov `IsLocallyExponentiallyStable` criterion**: if `v : E → E` on a
finite-dimensional real normed space has `v x₀ = 0` and Hurwitz-stable Fréchet derivative `A` at
`x₀`, then `IsLocallyExponentiallyStable v x₀`. -/
theorem isLocallyExponentiallyStable_of_hasFDerivAt_isHurwitzStable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : E → E} {x₀ : E}
    {A : E →L[ℝ] E} (hv0 : v x₀ = 0) (hfderiv : HasFDerivAt v A x₀) (hA : A.IsHurwitzStable) :
    IsLocallyExponentiallyStable v x₀ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable one_pos hv0 hfderiv hA
  exact ⟨hv0, δ, hδ.1, K, hK, α, hα, fun x hc hd hx0 t ht ↦ (hdec x hc hd hx0 t ht).2⟩
private lemma lyapunovStable_of_hurwitz_ips {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {g : H → H} {y₀ : H} {B : H →L[ℝ] H}
    (hg0 : g y₀ = 0) (hfderiv : HasFDerivAt g B y₀) (hB : B.IsHurwitzStable) :
    ODE.IsLyapunovStable g y₀ := by
  refine ⟨hg0, fun ε hε ↦ ?_⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hquad⟩ := hB.exists_lyapunovQuadratic_bounds
  obtain ⟨c₃, _, hbilin⟩ := hB.exists_abs_lyapunovBilinForm_le
  let c := max c₂ c₃; have hc : 0 < c := lt_max_of_lt_left hc₂
  obtain ⟨ρ, hρ, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : 0 < 1 / (4 * c)))
  let r := min (ε / 2) (ρ / 2); have hr : 0 < r := lt_min (half_pos hε) (half_pos hρ)
  let B₀ := c₁ * r ^ 2; have hB₀ : 0 < B₀ := by positivity
  refine ⟨Real.sqrt (B₀ / c₂), Real.sqrt_pos.mpr (div_pos hB₀ hc₂), fun T _ x hx hx0 t ht ↦ ?_⟩
  let V : H → ℝ := fun z ↦ B.lyapunovQuadratic (z - y₀)
  have hV0 : V (x 0) < B₀ := by
    have hlt := sq_lt_sq' (by linarith [norm_nonneg (x 0 - y₀)]) hx0
    rw [Real.sq_sqrt (div_pos hB₀ hc₂).le] at hlt
    exact (hquad _).2.trans_lt
      ((mul_lt_mul_of_pos_left hlt hc₂).trans_eq (mul_div_cancel₀ B₀ hc₂.ne'))
  have hV_lt : ∀ s ∈ Icc 0 T, V (x s) < B₀ := fun s hs ↦ by
    by_contra hns
    have hVc : ContinuousOn (fun τ ↦ V (x τ)) (Icc 0 T) :=
      hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
    obtain ⟨tstar, ht_Ioc, hteq, hbef⟩ := exists_first_exit_Icc hVc hV0 hs (not_lt.mp hns)
    have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 tstar)
      (hVc.mono (Icc_subset_Icc_right ht_Ioc.2))
      (f' := fun u ↦ 2 * B.lyapunovBilinForm (x u - y₀) (g (x u))) (fun u hu ↦ by
        rw [interior_Icc] at hu
        exact hB.hasDerivWithinAt_lyapunovQuadratic_comp
          ((hx.hasDerivAt ⟨hu.1, hu.2.trans_le ht_Ioc.2⟩).sub_const y₀).hasDerivWithinAt)
      fun u hu ↦ by
        rw [interior_Icc] at hu
        have hu_n : ‖x u - y₀‖ < r := lt_of_pow_lt_pow_left₀ 2 hr.le <|
          lt_of_mul_lt_mul_left ((hquad (x u - y₀)).1.trans_lt
            (hbef u ⟨hu.1.le, hu.2⟩)) hc₁.le
        have hru : ‖g (x u) - B (x u - y₀)‖ ≤ (1 / (4 * c)) * ‖x u - y₀‖ := by
          simpa [hg0, sub_zero] using hrem ((dist_eq_norm (x u) y₀ ▸ hu_n).trans_le
            ((min_le_right _ _).trans (half_le_self hρ.le)))
        have hlin : 2 * B.lyapunovBilinForm (x u - y₀) (g (x u)) = -(‖x u - y₀‖ ^ 2) +
            2 * B.lyapunovBilinForm (x u - y₀) (g (x u) - B (x u - y₀)) := by
          conv_lhs =>
            rw [show g (x u) = B (x u - y₀) + (g (x u) - B (x u - y₀)) by abel,
              hB.lyapunovBilinForm_add_right, mul_add, hB.two_mul_lyapunovBilinForm_apply]
        have hbd : |B.lyapunovBilinForm (x u - y₀) (g (x u) - B (x u - y₀))| ≤
            c * ‖x u - y₀‖ * ((1 / (4 * c)) * ‖x u - y₀‖) :=
          (hbilin _ _).trans <| by
            calc c₃ * ‖x u - y₀‖ * ‖g (x u) - B (x u - y₀)‖
                ≤ c * ‖x u - y₀‖ * ‖g (x u) - B (x u - y₀)‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (le_max_right c₂ c₃) (norm_nonneg _))
                      (norm_nonneg _)
              _ ≤ c * ‖x u - y₀‖ * ((1 / (4 * c)) * ‖x u - y₀‖) :=
                    mul_le_mul_of_nonneg_left hru (mul_nonneg hc.le (norm_nonneg _))
        have h2 : c * ‖x u - y₀‖ * ((1 / (4 * c)) * ‖x u - y₀‖) =
            (1 / 4 : ℝ) * ‖x u - y₀‖ ^ 2 := by field_simp [hc.ne']
        linarith [(le_abs_self _).trans hbd, sq_nonneg ‖x u - y₀‖]
    linarith [hanti ⟨le_rfl, ht_Ioc.1.le⟩ ⟨ht_Ioc.1.le, le_rfl⟩ ht_Ioc.1.le, hV0, hteq]
  exact (lt_of_pow_lt_pow_left₀ 2 hr.le <|
    lt_of_mul_lt_mul_left ((hquad (x t - y₀)).1.trans_lt (hV_lt t ht)) hc₁.le).trans_le
    ((min_le_left _ _).trans (half_le_self hε.le))
/-- **Poincaré–Lyapunov `ODE.IsLocallyAsymptoticallyStable` criterion**: if `v : E → E` on a
finite-dimensional real normed space vanishes at `x₀` and has Hurwitz-stable Fréchet derivative `A`
at `x₀`, then `ODE.IsLocallyAsymptoticallyStable v x₀`. -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {v : E → E} {x₀ : E}
    {A : E →L[ℝ] E} (hv0 : v x₀ = 0) (hfderiv : HasFDerivAt v A x₀) (hA : A.IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable v x₀ := by
  obtain ⟨-, δ, hδ, K, -, α, hα, hdec⟩ :=
    isLocallyExponentiallyStable_of_hasFDerivAt_isHurwitzStable hv0 hfderiv hA
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
  have hg0 : e (v (e.symm (e x₀))) = 0 := by simp [hv0]
  have hf' : HasFDerivAt v A (e.symm (e x₀)) := by simpa using hfderiv
  exact ⟨(ODE.isLyapunovStable_conj_iff e v x₀).mp (lyapunovStable_of_hurwitz_ips hg0
    ((e : E →L[ℝ] H).hasFDerivAt.comp (e x₀)
      (hf'.comp (e x₀) (e.symm : H →L[ℝ] E).hasFDerivAt))
    ((ContinuousLinearMap.isHurwitzStable_conj_iff e A).mpr hA)), δ, hδ, fun x hx hx0 ↦
      tendsto_of_exp_decay hα (hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) hx0)⟩
private lemma lift_norm_lt {sc : StoichCoeffs} {op : SerialOpParams} {x y : State4} {δ₁ : ℝ}
    (h : ‖x - y‖ < δ₁ / (‖liftCLM sc‖ + 1)) : ‖liftToOmega sc op x - liftToOmega sc op y‖ < δ₁ := by
  let C := ‖liftCLM sc‖ + 1; have hC : 0 < C := by positivity
  rw [show liftToOmega sc op x - liftToOmega sc op y = liftCLM sc (x - y) by
    apply state8_ext <;> simp [liftCLM] <;> ring]
  calc ‖liftCLM sc (x - y)‖ ≤ ‖liftCLM sc‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm _ _
    _ < C * (δ₁ / C) := by
        have := le_add_of_nonneg_right zero_le_one (a := ‖liftCLM sc‖)
        nlinarith [norm_nonneg (x - y)]
    _ = δ₁ := mul_div_cancel₀ δ₁ hC.ne'
/-- **Cascade instability transfer (unrestricted)**: if `xStar` is not Lyapunov stable for
`am2ReducedField_ext`, then `liftToOmega sc op xStar` is not Lyapunov stable for
`am2SerialField_ext`. -/
theorem not_isLyapunovStable_liftToOmega_of_reduced (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (xStar : State4)
    (hunstab : ¬ ODE.IsLyapunovStable (am2ReducedField_ext sc op μ₁ μ₂) xStar) :
    ¬ ODE.IsLyapunovStable (am2SerialField_ext sc op μ₁ μ₂) (liftToOmega sc op xStar) := by
  intro hstab; apply hunstab; rw [ODE.isLyapunovStable_iff]; refine ⟨?_, fun ε hε ↦ ?_⟩
  · have hp := congrArg projReduced hstab.apply_eq_zero
    rw [am2SerialField_ext_def, projReduced_am2SerialField_liftToOmega,
      show projReduced 0 = 0 from state4_ext rfl rfl rfl rfl] at hp; exact hp
  · obtain ⟨δ₁, hδ₁, hδ₁s⟩ := hstab.2 ε hε
    refine ⟨δ₁ / (‖liftCLM sc‖ + 1), div_pos hδ₁ (by positivity), fun T hT x hx hx0 t ht ↦ ?_⟩
    let ξ : ℝ → State8 := fun s ↦ liftToOmega sc op (x s)
    have hξ : ODE.IsLocalForwardODESol (am2SerialField_ext sc op μ₁ μ₂) univ (ξ 0) T ξ :=
      ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ by
        have hcomp := ((liftCLM sc).hasFDerivAt.comp_hasDerivWithinAt s
          (hx.hasDerivWithinAt hs)).const_add (liftToOmega sc op 0)
        have hfn : (fun u ↦ liftToOmega sc op 0 + (liftCLM sc ∘ x) u) = ξ :=
          funext fun u ↦ (liftToOmega_eq_add sc op (x u)).symm
        rw [hfn, am2ReducedField_ext_def, liftCLM_am2ReducedField] at hcomp; exact hcomp⟩
    rw [show x t - xStar = projReduced (ξ t - liftToOmega sc op xStar) by
      apply state4_ext <;> simp [ξ]]
    exact (norm_projReduced_le _).trans_lt (hδ₁s T hT ξ hξ (lift_norm_lt hx0) t ht)
/-- **Cascade instability transfer from `M`**: if `xStar` is not Lyapunov stable on
`reducedDomainM sc op` for `am2ReducedField`, then `liftToOmega sc op xStar` is unstable on
`omegaSet sc op`, on `ODE.nonnegOrthant (Fin 8)`, and on all of `State8` (`am2SerialField_ext`). -/
theorem instability_liftToOmega_of_restricted_M (sc : StoichCoeffs) (op : SerialOpParams)
    (μ₁ μ₂ : ℝ → ℝ) (xStar : State4)
    (hunstab : ¬ ODE.IsLyapunovStableOn (am2ReducedField sc op μ₁ μ₂)
      (reducedDomainM sc op) xStar) :
    ¬ ODE.IsLyapunovStableOn (am2SerialField sc op μ₁ μ₂) (omegaSet sc op)
        (liftToOmega sc op xStar) ∧
    ¬ ODE.IsLyapunovStableOn (am2SerialField sc op μ₁ μ₂) (ODE.nonnegOrthant (Fin 8))
        (liftToOmega sc op xStar) ∧
    ¬ ODE.IsLyapunovStable (am2SerialField_ext sc op μ₁ μ₂) (liftToOmega sc op xStar) := by
  have hω : ¬ ODE.IsLyapunovStableOn (am2SerialField sc op μ₁ μ₂) (omegaSet sc op)
      (liftToOmega sc op xStar) := fun h ↦ hunstab <| by
    rw [ODE.isLyapunovStableOn_iff] at h ⊢; intro ε hε; obtain ⟨δ₁, hδ₁, hs⟩ := h ε hε
    refine ⟨δ₁ / (‖liftCLM sc‖ + 1), div_pos hδ₁ (by positivity), fun x₀ hx₀ h0 x hx t ht ↦ ?_⟩
    rw [dist_eq_norm] at h0 ⊢
    have hlt := hs _ ((liftToOmega_mem_omegaSet_iff sc op x₀).mpr hx₀)
      (by rw [dist_eq_norm]; exact lift_norm_lt h0) _
      ((liftToOmega_trajectory_iff sc op μ₁ μ₂ x₀ x).mpr hx) t ht
    rw [show x t - xStar = projReduced (liftToOmega sc op (x t) - liftToOmega sc op xStar) by
      apply state4_ext <;> simp]
    exact (norm_projReduced_le _).trans_lt (by simpa [dist_eq_norm] using hlt)
  refine ⟨hω, fun h ↦ hω ?_, fun h ↦ hω ?_⟩
  · rw [ODE.isLyapunovStableOn_iff] at h ⊢; intro ε hε; obtain ⟨δ, hδ, hs⟩ := h ε hε
    exact ⟨δ, hδ, fun ξ₀ hξ₀ h0 ξ hξ t ht ↦
      hs ξ₀ hξ₀.1 h0 ξ (hξ.mono_domain fun _ hmem ↦ hmem.1) t ht⟩
  · rw [ODE.isLyapunovStableOn_iff]; intro ε hε; obtain ⟨δ, hδ, hs⟩ := h.norm_lt_of_global hε
    exact ⟨δ, hδ, fun ξ₀ _ h0 ξ hξ t ht ↦ by
      have hsol := (((isGlobalForwardODESol_am2SerialField_iff sc op μ₁ μ₂ _ _).mpr
        (hξ.mono_domain fun _ hmem ↦ hmem.1)).mono_domain (subset_univ _))
      simpa only [dist_eq_norm, hsol.apply_zero] using hs ξ (hsol.apply_zero.symm ▸ hsol)
        (by simpa [dist_eq_norm, hsol.apply_zero] using h0) t ht⟩
/-- **Cascade Hurwitz stability for `am2SerialField_ext`**: if `xStar ∈ reducedDomainM sc op` is an
equilibrium of `am2ReducedField` whose lifted 8D Jacobian at `liftToOmega sc op xStar` is Hurwitz
stable, then `liftToOmega sc op xStar` is both locally exponentially stable and locally
asymptotically stable for `am2SerialField_ext`. -/
theorem isLocallyExponentiallyStable_am2SerialField_of_hurwitz (sc : StoichCoeffs)
    (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ) {xStar : State4}
    (hxStar : xStar ∈ reducedDomainM sc op) (heq : am2ReducedField sc op μ₁ μ₂ xStar = 0)
    {A : State8 →L[ℝ] State8}
    (hfderiv : HasFDerivAt (am2SerialField_ext sc op μ₁ μ₂) A (liftToOmega sc op xStar))
    (hA : A.IsHurwitzStable) :
    IsLocallyExponentiallyStable (am2SerialField_ext sc op μ₁ μ₂) (liftToOmega sc op xStar) ∧
    ODE.IsLocallyAsymptoticallyStable (am2SerialField_ext sc op μ₁ μ₂)
      (liftToOmega sc op xStar) :=
  let h0 := am2SerialField_liftToOmega_eq_zero sc op μ₁ μ₂ hxStar heq
  ⟨isLocallyExponentiallyStable_of_hasFDerivAt_isHurwitzStable h0 hfderiv hA,
    isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable h0 hfderiv hA⟩

end Papers.arxiv_2408_04984

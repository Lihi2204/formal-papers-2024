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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Set.Card
public import Mathlib.Order.WithBot
public import Papers.arxiv_2408_04984.BreakEven
public import Papers.arxiv_2408_04984.CurveOrdering
public import Papers.arxiv_2408_04984.Defs
public import Papers.arxiv_2408_04984.Equilibria
public import Papers.arxiv_2408_04984.EquilibriaClassification
public import Papers.arxiv_2408_04984.EquilibriaExistence
public import Papers.arxiv_2408_04984.JacobianStability
public import Papers.arxiv_2408_04984.RootAnalysis
public import Papers.arxiv_2408_04984.SimpleZeros
public import Papers.arxiv_2408_04984.SteadyStateClassification

/-!
# Steady-State Uniqueness and Generic Odd Multiplicity

Formalizes `\label{propmultip}` of `HFH-24-08-09.tex` (`arXiv:2408.04984v1`) for both the 4D
reduced model (`State4`) and the 8D serial model (`State8`), under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

section Helpers

/-- At any reduced steady state with `0 < x22R x`,
`a₄₄ = (f₃'(x22R x) - g₂'(x22R x)) * x22R x`. -/
theorem jacobian4D_three_three_eq_mul_sub_deriv {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x) (hx22 : 0 < x22R x) :
    jacobian4D sc op μ₁ μ₂ x 3 3 =
      (deriv (f3Fun sc op μ₂ (x12R x)) (x22R x) - deriv (g2Fun op (x21R x)) (x22R x)) *
        x22R x := by
  have hs := s22_pos_of_isReducedEq_pos h₁ h₂ hx hx22
  have he3 : op.D₂ * (x21R x - x22R x) +
      μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) * x22R x = 0 := by
    have := congrArg x22R hx.2
    simpa only [x22R_am2ReducedField, x22R_zero] using this
  have hμ_sub : μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) - op.D₂ =
      -op.D₂ * x21R x / x22R x := by
    have hmul : (μ₂ (op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x) - op.D₂) * x22R x =
        -op.D₂ * x21R x := by linarith
    field_simp [hx22.ne']; linarith
  have hdf := (hasDerivAt_f3Fun sc op h₂ (x12R x) hs).deriv
  have hdg := (hasDerivAt_g2Fun op (x21R x) hx22).deriv
  rw [jacobian4D_three_three_of_isReducedEq_pos h₁ h₂ hx hx22, hμ_sub, hdf, hdg]
  field_simp [hx22.ne']; ring

/-- At any reduced steady state with `x12R x = 0` and `0 < x22R x`,
`a₄₄ = (f₂'(x22R x) - g₂'(x22R x)) * x22R x`. -/
theorem jacobian4D_three_three_eq_mul_sub_deriv_f2 {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x) (hx12 : x12R x = 0) (hx22 : 0 < x22R x) :
    jacobian4D sc op μ₁ μ₂ x 3 3 =
      (deriv (f2Fun sc op μ₂) (x22R x) - deriv (g2Fun op (x21R x)) (x22R x)) * x22R x := by
  have hfn : f3Fun sc op μ₂ 0 = f2Fun sc op μ₂ := by
    ext y; simp [f3Fun_def, f2Fun_def]
  simpa only [hx12, hfn] using jacobian4D_three_three_eq_mul_sub_deriv h₁ h₂ hx hx22

/-- At any reduced steady state with `0 < x22R x`, `a₄₄ < 0 ↔ f₃'(x22R x) < g₂'(x22R x)`. -/
theorem jacobian4D_three_three_lt_zero_iff {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {x : State4} (hx : IsReducedEq sc op μ₁ μ₂ x) (hx22 : 0 < x22R x) :
    jacobian4D sc op μ₁ μ₂ x 3 3 < 0 ↔
      deriv (f3Fun sc op μ₂ (x12R x)) (x22R x) < deriv (g2Fun op (x21R x)) (x22R x) := by
  rw [jacobian4D_three_three_eq_mul_sub_deriv h₁ h₂ hx hx22]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

private lemma existsUnique_serial_of_reduced {sc : StoichCoeffs} {op : SerialOpParams}
    {μ₁ μ₂ : ℝ → ℝ} {Q : State4 → Prop}
    (h4 : ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧ Q x) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧ Q (projReduced ξ) := by
  obtain ⟨x₀, hx₀, huniq⟩ := h4
  refine ⟨liftToOmega sc op x₀,
    ⟨(isReducedEq_iff_isSerialEq_liftToOmega sc op μ₁ μ₂ x₀).mp hx₀.1,
      by simpa only [projReduced_liftToOmega] using hx₀.2⟩,
    fun ξ ⟨hser, hQ⟩ ↦ ?_⟩
  obtain ⟨_, hred, hlift⟩ := (isSerialEq_iff_mem_omegaSet_and_isReducedEq sc op μ₁ μ₂ ξ).mp hser
  rw [hlift, huniq (projReduced ξ) ⟨hred, hQ⟩]

private lemma eq_lambda21_of_le_s2m {μ₂ : ℝ → ℝ} {s₂m Di s : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hs0 : 0 < s) (hsm : s ≤ s₂m) (hμ : μ₂ s = Di) :
    (s : WithTop ℝ) = lambda21 μ₂ s₂m Di :=
  ((lambda21_coe_eq_iff h₂).mpr ⟨⟨hs0, hsm⟩, hμ⟩).symm

private lemma eq_lambda22_of_s2m_le {μ₂ : ℝ → ℝ} {s₂m Di s : ℝ} (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hsm : s₂m ≤ s) (hμ : μ₂ s = Di) :
    (s : WithTop ℝ) = lambda22 μ₂ s₂m Di :=
  ((lambda22_coe_eq_iff h₂).mpr ⟨hsm, hμ⟩).symm

private lemma eq_of_Fcurve_untopD {sc : StoichCoeffs} {op : SerialOpParams}
    {l₁ l₂ : WithTop ℝ} (hl1 : l₁ ≠ ⊤) (hl2 : l₂ ≠ ⊤) :
    let c := (op.s1In - l₁.untopD 0) / sc.k₁
    let d := (sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In - (Fcurve sc op.s2In l₁ l₂).untopD 0)
    op.s2In + sc.k₂ * c - sc.k₃ * d = l₂.untopD 0 := by
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hl1
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl2
  simp only [← hs₁, ← hs₂, Fcurve_coe_coe, WithTop.untopD_coe]
  field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero, sc.k₃_ne_zero]; ring

private lemma phiAux_val_eq {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ : ℝ → ℝ} {m₁ : ℝ}
    {l₂ : WithTop ℝ} (hl2 : l₂ ≠ ⊤) :
    ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ - l₂.untopD 0 : ℝ) : WithBot ℝ) =
      phiAux sc op μ₁ m₁ l₂ := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hl2
  simp only [← hs, WithTop.untopD_coe, phiAux_coe, phiVal_def]

private lemma odd_ncard_image_of_inj {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {A : Set α} {B : Set β} (him : f '' A = B) (hfin : A.Finite) (hodd : Odd A.ncard) :
    B.Finite ∧ Odd B.ncard := by
  rw [← him]
  exact ⟨hfin.image f, (Set.ncard_image_of_injective A hf).symm ▸ hodd⟩

end Helpers

/-! ## 1. Uniqueness of `\mathcal{E}_{00}^{kl}`, `\mathcal{E}_{10}^{1l}`, `\mathcal{E}_{01}^{01}` -/

section UniqueBranches

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

/-- Uniqueness of `\mathcal{E}_{00}^{00}`. -/
theorem existsUnique_isReducedEq_E00_00 :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      x11R x = 0 ∧ x21R x = 0 ∧ x12R x = 0 ∧ x22R x = 0 :=
  ⟨eqE00_00, ⟨isReducedEq_eqE00_00 sc op μ₁ μ₂, rfl, rfl, rfl, rfl⟩,
    fun _ ⟨_, h0, h1, h2, h3⟩ ↦ state4_ext h0 h1 h2 h3⟩

/-- Uniqueness of 8D `\mathcal{F}_{00}^{00}`. -/
theorem existsUnique_isSerialEq_F00_00 :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      x11 ξ = 0 ∧ x21 ξ = 0 ∧ x12 ξ = 0 ∧ x22 ξ = 0 :=
  existsUnique_serial_of_reduced (sc := sc) (op := op) (μ₁ := μ₁) (μ₂ := μ₂)
    existsUnique_isReducedEq_E00_00

/-- Uniqueness of `\mathcal{E}_{00}^{01}` on `S_2^{2*} ≤ S_2^m`. -/
theorem existsUnique_isReducedEq_E00_01 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      x11R x = 0 ∧ x21R x = 0 ∧ x12R x = 0 ∧ 0 < x22R x ∧
      op.s2In - sc.k₃ * x22R x ≤ s₂m := by
  have hE := (isReducedEq_eqE00_01_iff (sc := sc) (op := op) h₁ h₂).mpr hlt
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  obtain ⟨⟨_, hs_le⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp hs.symm
  have hs2_le : op.s2In - sc.k₃ * x22R (eqE00_01 sc op μ₂ s₂m) ≤ s₂m := by
    simpa [← hs, mul_div_cancel₀ _ sc.k₃_ne_zero] using hs_le
  refine ⟨eqE00_01 sc op μ₂ s₂m, ⟨hE.1, rfl, rfl, rfl, hE.2, hs2_le⟩,
    fun x ⟨hx, h0, h1, h2, hx22, hle⟩ ↦ ?_⟩
  have hs2_pos := s22_pos_of_isReducedEq_pos h₁ h₂ hx hx22
  have he3 : μ₂ (op.s2In - sc.k₃ * x22R x) = op.D₂ := by
    have h4 := congrArg x22R hx.2
    simp only [x22R_am2ReducedField, h1, h2, zero_sub, mul_zero, add_zero, x22R_zero] at h4
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hx22.ne')
  have hlam : ((op.s2In - sc.k₃ * x22R x : ℝ) : WithTop ℝ) = lambda21Two op μ₂ s₂m :=
    eq_lambda21_of_le_s2m h₂ (by simpa [h2] using hs2_pos) hle he3
  have hx22_eq : x22R x = (op.s2In - (lambda21Two op μ₂ s₂m).untopD 0) / sc.k₃ := by
    rw [← hlam, WithTop.untopD_coe]; field_simp [sc.k₃_ne_zero]; ring
  exact state4_ext h0 h1 h2 hx22_eq

/-- Uniqueness of 8D `\mathcal{F}_{00}^{01}`. -/
theorem existsUnique_isSerialEq_F00_01 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda21Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      x11 ξ = 0 ∧ x21 ξ = 0 ∧ x12 ξ = 0 ∧ 0 < x22 ξ ∧ op.s2In - sc.k₃ * x22 ξ ≤ s₂m :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E00_01 h₁ h₂ hlt)

/-- Uniqueness of `\mathcal{E}_{00}^{02}` on `S_2^m ≤ S_2^{2*}`. -/
theorem existsUnique_isReducedEq_E00_02 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      x11R x = 0 ∧ x21R x = 0 ∧ x12R x = 0 ∧ 0 < x22R x ∧
      s₂m ≤ op.s2In - sc.k₃ * x22R x := by
  have hE := (isReducedEq_eqE00_02_iff (sc := sc) (op := op) h₁ h₂).mpr hlt
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  obtain ⟨hs_ge, _⟩ := (lambda22_coe_eq_iff h₂).mp hs.symm
  have hs2_ge : s₂m ≤ op.s2In - sc.k₃ * x22R (eqE00_02 sc op μ₂ s₂m) := by
    simpa [← hs, mul_div_cancel₀ _ sc.k₃_ne_zero] using hs_ge
  refine ⟨eqE00_02 sc op μ₂ s₂m, ⟨hE.1, rfl, rfl, rfl, hE.2, hs2_ge⟩,
    fun x ⟨hx, h0, h1, h2, hx22, hge⟩ ↦ ?_⟩
  have he3 : μ₂ (op.s2In - sc.k₃ * x22R x) = op.D₂ := by
    have h4 := congrArg x22R hx.2
    simp only [x22R_am2ReducedField, h1, h2, zero_sub, mul_zero, add_zero, x22R_zero] at h4
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hx22.ne')
  have hlam : ((op.s2In - sc.k₃ * x22R x : ℝ) : WithTop ℝ) = lambda22Two op μ₂ s₂m :=
    eq_lambda22_of_s2m_le h₂ hge he3
  have hx22_eq : x22R x = (op.s2In - (lambda22Two op μ₂ s₂m).untopD 0) / sc.k₃ := by
    rw [← hlam, WithTop.untopD_coe]; field_simp [sc.k₃_ne_zero]; ring
  exact state4_ext h0 h1 h2 hx22_eq

/-- Uniqueness of 8D `\mathcal{F}_{00}^{02}`. -/
theorem existsUnique_isSerialEq_F00_02 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      x11 ξ = 0 ∧ x21 ξ = 0 ∧ x12 ξ = 0 ∧ 0 < x22 ξ ∧ s₂m ≤ op.s2In - sc.k₃ * x22 ξ :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E00_02 h₁ h₂ hlt)

/-- Uniqueness of `\mathcal{E}_{00}^{10}`. -/
theorem existsUnique_isReducedEq_E00_10 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      x11R x = 0 ∧ x21R x = 0 ∧ 0 < x12R x ∧ x22R x = 0 := by
  have hE := (isReducedEq_eqE00_10_iff (sc := sc) (op := op) h₁ h₂).mpr hlt
  refine ⟨eqE00_10 sc op μ₁ m₁, ⟨hE.1, rfl, rfl, hE.2, rfl⟩,
    fun x ⟨hx, h0, h1, hx12, h3⟩ ↦ ?_⟩
  have hs12 := s12_pos_of_isReducedEq_pos h₁ hx hx12
  have he2 : μ₁ (op.s1In - sc.k₁ * x12R x) = op.D₂ := by
    have h := congrArg x12R hx.2
    simp only [x12R_am2ReducedField, h0, zero_sub, x12R_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hx12.ne')
  have hlam : ((op.s1In - sc.k₁ * x12R x : ℝ) : WithTop ℝ) = lambda1Two op μ₁ m₁ :=
    (apply_eq_iff_eq_lambda1 h₁ hs12).mp he2
  have hx12_eq : x12R x = (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ := by
    rw [← hlam, WithTop.untopD_coe]; field_simp [sc.k₁_ne_zero]; ring
  exact state4_ext h0 h1 hx12_eq h3

/-- Uniqueness of 8D `\mathcal{F}_{00}^{10}`. -/
theorem existsUnique_isSerialEq_F00_10 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      x11 ξ = 0 ∧ x21 ξ = 0 ∧ 0 < x12 ξ ∧ x22 ξ = 0 :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E00_10 h₁ h₂ hlt)

/-- Uniqueness of `\mathcal{E}_{00}^{11}` on `S_2^{2*} ≤ S_2^m`. -/
theorem existsUnique_isReducedEq_E00_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      x11R x = 0 ∧ x21R x = 0 ∧ 0 < x12R x ∧ 0 < x22R x ∧
      op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x ≤ s₂m := by
  have hE := (isReducedEq_eqE00_11_iff (sc := sc) (op := op) h₁ h₂).mpr hmax
  obtain ⟨hl12_ne, hl21_ne⟩ := (Fcurve_ne_top_iff sc op.s2In
    (lambda1Two op μ₁ m₁) (lambda21Two op μ₂ s₂m)).mp
    (ne_top_of_lt (F21_def sc op μ₁ μ₂ m₁ s₂m ▸ (max_lt_iff.mp hmax).2))
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl21_ne
  obtain ⟨⟨_, hs2_le⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp (lambda21Two_def op μ₂ s₂m ▸ hs₂.symm)
  have hmem_s2m : op.s2In + sc.k₂ * x12R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) -
      sc.k₃ * x22R (eqE00_11 sc op μ₁ μ₂ m₁ s₂m) ≤ s₂m := by
    have heq := eq_of_Fcurve_untopD (sc := sc) (op := op) hl12_ne hl21_ne
    rw [← F21_def sc op μ₁ μ₂ m₁ s₂m, ← hs₂, WithTop.untopD_coe] at heq
    rw [x12R_eqE00_11, x22R_eqE00_11, heq]
    exact hs2_le
  refine ⟨eqE00_11 sc op μ₁ μ₂ m₁ s₂m, ⟨hE.1, rfl, rfl, hE.2.1, hE.2.2, hmem_s2m⟩,
    fun x ⟨hx, h0, h1, hx12, hx22, hle⟩ ↦ ?_⟩
  have hlo := ((isReducedEq_iff_isUpperEq_and_isLowerEq x).mp hx).2
  rw [h0, h1, isLowerEq_at_zero_zero_iff h₁ h₂] at hlo
  rcases hlo with ⟨hc0, _⟩ | ⟨_, hc0, _⟩ | ⟨_, hc0, _⟩ | ⟨_, _, hd0⟩ |
      ⟨_, hc, hd⟩ | ⟨hmax', hc, hd⟩
  · exact False.elim (hx12.ne' hc0)
  · exact False.elim (hx12.ne' hc0)
  · exact False.elim (hx12.ne' hc0)
  · exact False.elim (hx22.ne' hd0)
  · exact state4_ext h0 h1 hc hd
  · obtain ⟨hl12'_ne, hl22_ne⟩ := (Fcurve_ne_top_iff sc op.s2In
      (lambda1Two op μ₁ m₁) (lambda22Two op μ₂ s₂m)).mp
      (ne_top_of_lt (F22_def sc op μ₁ μ₂ m₁ s₂m ▸ (max_lt_iff.mp hmax').2))
    obtain ⟨t₂, ht₂⟩ := WithTop.ne_top_iff_exists.mp hl22_ne
    obtain ⟨ht2_ge, hμt⟩ := (lambda22_coe_eq_iff h₂).mp (lambda22Two_def op μ₂ s₂m ▸ ht₂.symm)
    have heq' := eq_of_Fcurve_untopD (sc := sc) (op := op) hl12'_ne hl22_ne
    rw [← F22_def, ← ht₂, WithTop.untopD_coe] at heq'
    have ht_eq : t₂ = s₂m := le_antisymm (by rwa [← heq', ← hc, ← hd]) ht2_ge
    have hD₂ : op.D₂ = μ₂ s₂m := ht_eq ▸ hμt.symm
    have hF_eq : F21 sc op μ₁ μ₂ m₁ s₂m = F22 sc op μ₁ μ₂ m₁ s₂m := by
      rw [F21_def, F22_def, lambda21Two_def, lambda22Two_def, hD₂, lambda21_eq_s2m h₂,
        lambda22_eq_s2m h₂]
    exact state4_ext h0 h1 hc (by rw [x22R_eqE00_11, hd, ← hF_eq])

/-- Uniqueness of 8D `\mathcal{F}_{00}^{11}`. -/
theorem existsUnique_isSerialEq_F00_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1Two op μ₁ m₁) (F21 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      x11 ξ = 0 ∧ x21 ξ = 0 ∧ 0 < x12 ξ ∧ 0 < x22 ξ ∧
      op.s2In + sc.k₂ * x12 ξ - sc.k₃ * x22 ξ ≤ s₂m :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E00_11 h₁ h₂ hmax)

/-- Uniqueness of `\mathcal{E}_{00}^{12}` on `S_2^m ≤ S_2^{2*}`. -/
theorem existsUnique_isReducedEq_E00_12 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      x11R x = 0 ∧ x21R x = 0 ∧ 0 < x12R x ∧ 0 < x22R x ∧
      s₂m ≤ op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x := by
  have hE := (isReducedEq_eqE00_12_iff (sc := sc) (op := op) h₁ h₂).mpr hmax
  obtain ⟨hl12_ne, hl22_ne⟩ := (Fcurve_ne_top_iff sc op.s2In
    (lambda1Two op μ₁ m₁) (lambda22Two op μ₂ s₂m)).mp
    (ne_top_of_lt (F22_def sc op μ₁ μ₂ m₁ s₂m ▸ (max_lt_iff.mp hmax).2))
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl22_ne
  obtain ⟨hs2_ge, _⟩ := (lambda22_coe_eq_iff h₂).mp (lambda22Two_def op μ₂ s₂m ▸ hs₂.symm)
  have hmem_s2m : s₂m ≤ op.s2In + sc.k₂ * x12R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) -
      sc.k₃ * x22R (eqE00_12 sc op μ₁ μ₂ m₁ s₂m) := by
    have heq := eq_of_Fcurve_untopD (sc := sc) (op := op) hl12_ne hl22_ne
    rw [← F22_def sc op μ₁ μ₂ m₁ s₂m, ← hs₂, WithTop.untopD_coe] at heq
    rw [x12R_eqE00_12, x22R_eqE00_12, heq]
    exact hs2_ge
  refine ⟨eqE00_12 sc op μ₁ μ₂ m₁ s₂m, ⟨hE.1, rfl, rfl, hE.2.1, hE.2.2, hmem_s2m⟩,
    fun x ⟨hx, h0, h1, hx12, hx22, hge⟩ ↦ ?_⟩
  have hlo := ((isReducedEq_iff_isUpperEq_and_isLowerEq x).mp hx).2
  rw [h0, h1, isLowerEq_at_zero_zero_iff h₁ h₂] at hlo
  rcases hlo with ⟨hc0, _⟩ | ⟨_, hc0, _⟩ | ⟨_, hc0, _⟩ | ⟨_, _, hd0⟩ |
      ⟨hmax', hc, hd⟩ | ⟨_, hc, hd⟩
  · exact False.elim (hx12.ne' hc0)
  · exact False.elim (hx12.ne' hc0)
  · exact False.elim (hx12.ne' hc0)
  · exact False.elim (hx22.ne' hd0)
  · obtain ⟨hl12'_ne, hl21_ne⟩ := (Fcurve_ne_top_iff sc op.s2In
      (lambda1Two op μ₁ m₁) (lambda21Two op μ₂ s₂m)).mp
      (ne_top_of_lt (F21_def sc op μ₁ μ₂ m₁ s₂m ▸ (max_lt_iff.mp hmax').2))
    obtain ⟨t₁, ht₁⟩ := WithTop.ne_top_iff_exists.mp hl21_ne
    obtain ⟨⟨_, ht1_le⟩, hμt⟩ := (lambda21_coe_eq_iff h₂).mp
      (lambda21Two_def op μ₂ s₂m ▸ ht₁.symm)
    have heq' := eq_of_Fcurve_untopD (sc := sc) (op := op) hl12'_ne hl21_ne
    rw [← F21_def, ← ht₁, WithTop.untopD_coe] at heq'
    have ht_eq : t₁ = s₂m := le_antisymm ht1_le (by rwa [← heq', ← hc, ← hd])
    have hD₂ : op.D₂ = μ₂ s₂m := ht_eq ▸ hμt.symm
    have hF_eq : F21 sc op μ₁ μ₂ m₁ s₂m = F22 sc op μ₁ μ₂ m₁ s₂m := by
      rw [F21_def, F22_def, lambda21Two_def, lambda22Two_def, hD₂, lambda21_eq_s2m h₂,
        lambda22_eq_s2m h₂]
    exact state4_ext h0 h1 hc (by rw [x22R_eqE00_12, hd, hF_eq])
  · exact state4_ext h0 h1 hc hd

/-- Uniqueness of 8D `\mathcal{F}_{00}^{12}`. -/
theorem existsUnique_isSerialEq_F00_12 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1Two op μ₁ m₁) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      x11 ξ = 0 ∧ x21 ξ = 0 ∧ 0 < x12 ξ ∧ 0 < x22 ξ ∧
      s₂m ≤ op.s2In + sc.k₂ * x12 ξ - sc.k₃ * x22 ξ :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E00_12 h₁ h₂ hmax)

private lemma upper_E10_coords {x : State4} (h₁ : IsMonoGrowth μ₁ m₁)
    (hup : IsUpperEq sc op μ₁ μ₂ (x11R x) (x21R x)) (hx11 : 0 < x11R x) :
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
      x11R x = (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ := by
  rw [isUpperEq_iff, mem_upperDomain_iff] at hup
  have hμ₁ := sub_eq_zero.mp ((mul_eq_zero.mp hup.2.1).resolve_right hx11.ne')
  have hs₁ : 0 < op.s1In - sc.k₁ * x11R x := lt_of_le_of_ne (sub_nonneg.mpr hup.1.2.2.1) fun h0 ↦ by
    rw [← h0, h₁.apply_zero] at hμ₁; exact op.D₁_pos.ne hμ₁
  have hl1 : ((op.s1In - sc.k₁ * x11R x : ℝ) : WithTop ℝ) = lambda1One op μ₁ m₁ :=
    (apply_eq_iff_eq_lambda1 h₁ hs₁).mp hμ₁
  exact ⟨by rw [← hl1, WithTop.coe_lt_coe]; nlinarith [sc.k₁_pos],
    by rw [← hl1, WithTop.untopD_coe]; field_simp [sc.k₁_ne_zero]; ring⟩

private lemma lower_E10_coords {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m) {x : State4}
    (hx : IsReducedEq sc op μ₁ μ₂ x) (hx11 : 0 < x11R x) (h1 : x21R x = 0) :
    x11R x = (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ ∧
      x12R x = x12SolE10 sc op μ₁ m₁ ∧
      (x22R x = 0 ∨
        (lambda21Two op μ₂ s₂m < ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) ∧
          x22R x = (op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ -
            (lambda21Two op μ₂ s₂m).untopD 0) / sc.k₃) ∨
        (lambda22Two op μ₂ s₂m < ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ : ℝ) : WithTop ℝ) ∧
          x22R x = (op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ -
            (lambda22Two op μ₂ s₂m).untopD 0) / sc.k₃)) := by
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq] at hx
  obtain ⟨hl1, hx11_eq⟩ := upper_E10_coords h₁ hx.1 hx11
  obtain ⟨hx11_pos, hx11_lt⟩ := x11_bounds_of_lambda1One (sc := sc) hl1
  have hlo := hx.2
  rw [hx11_eq, h1, isLowerEq_at_pos_zero_iff h₁ h₂ hx11_pos hx11_lt] at hlo
  rw [← x12SolE10_def] at hlo
  exact ⟨hx11_eq, hlo⟩

/-- Uniqueness of `\mathcal{E}_{10}^{10}`. -/
theorem existsUnique_isReducedEq_E10_10 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      0 < x11R x ∧ x21R x = 0 ∧ 0 < x12R x ∧ x22R x = 0 := by
  have hE := (isReducedEq_eqE10_10_iff (sc := sc) (op := op) h₁ h₂).mpr hlt
  refine ⟨eqE10_10 sc op μ₁ m₁, ⟨hE.1, hE.2.1, rfl, hE.2.2, rfl⟩,
    fun x ⟨hx, hx11, h1, _, h3⟩ ↦ ?_⟩
  obtain ⟨hx11_eq, hx12_eq, -⟩ := lower_E10_coords h₁ h₂ hx hx11 h1
  exact state4_ext hx11_eq h1 hx12_eq h3

/-- Uniqueness of 8D `\mathcal{F}_{10}^{10}`. -/
theorem existsUnique_isSerialEq_F10_10 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      0 < x11 ξ ∧ x21 ξ = 0 ∧ 0 < x12 ξ ∧ x22 ξ = 0 :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E10_10 h₁ h₂ hlt)

/-- Uniqueness of `\mathcal{E}_{10}^{11}` on `S_2^{2*} ≤ S_2^m`. -/
theorem existsUnique_isReducedEq_E10_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hphi : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      0 < x11R x ∧ x21R x = 0 ∧ 0 < x12R x ∧ 0 < x22R x ∧
      op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x ≤ s₂m := by
  have hE := (isReducedEq_eqE10_11_iff (sc := sc) (op := op) h₁ h₂).mpr ⟨hlt, hphi⟩
  have hl21_lt := (zero_lt_phi1_iff sc op μ₁ μ₂ m₁ s₂m).mp hphi
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl21_lt)
  obtain ⟨⟨_, hs2_le⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp hs₂.symm
  have hmem_s2m : op.s2In + sc.k₂ * x12R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) -
      sc.k₃ * x22R (eqE10_11 sc op μ₁ μ₂ m₁ s₂m) ≤ s₂m := by
    have hval := phiAux_val_eq (sc := sc) (op := op) (μ₁ := μ₁) (m₁ := m₁) (ne_top_of_lt hl21_lt)
    rw [← phi1_def] at hval
    have hu_p : (phi1 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 =
        op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ - s₂ := by
      rw [← hval, ← hs₂, WithTop.untopD_coe, WithBot.unbotD_coe]
    simpa [x12R_eqE10_11, x22R_eqE10_11, hu_p, mul_div_cancel₀ _ sc.k₃_ne_zero] using hs2_le
  refine ⟨eqE10_11 sc op μ₁ μ₂ m₁ s₂m, ⟨hE.1, hE.2.1, rfl, hE.2.2.1, hE.2.2.2, hmem_s2m⟩,
    fun x ⟨hx, hx11, h1, _, hx22, hle⟩ ↦ ?_⟩
  obtain ⟨hx11_eq, hx12_eq, hd⟩ := lower_E10_coords h₁ h₂ hx hx11 h1
  rcases hd with hd0 | ⟨hlt21, hd⟩ | ⟨hlt22, hd⟩
  · exact False.elim (hx22.ne' hd0)
  · have hval := phiAux_val_eq (sc := sc) (op := op) (μ₁ := μ₁) (m₁ := m₁) (ne_top_of_lt hlt21)
    rw [← phi1_def] at hval
    have hd' : x22R x = (phi1 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 / sc.k₃ := by
      rw [hd, ← hval, WithBot.unbotD_coe]
    exact state4_ext hx11_eq h1 hx12_eq hd'
  · obtain ⟨t₂, ht₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt22)
    obtain ⟨ht2_ge, hμt⟩ := (lambda22_coe_eq_iff h₂).mp ht₂.symm
    have hd_sub : op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x = t₂ := by
      rw [hd, hx12_eq, ← ht₂, WithTop.untopD_coe, mul_div_cancel₀ _ sc.k₃_ne_zero]; ring
    have ht_eq : t₂ = s₂m := le_antisymm (hd_sub ▸ hle) ht2_ge
    have hD₂ : op.D₂ = μ₂ s₂m := ht_eq ▸ hμt.symm
    have hl_eq : lambda21Two op μ₂ s₂m = lambda22Two op μ₂ s₂m := by
      rw [lambda21Two_def, lambda22Two_def, hD₂, lambda21_eq_s2m h₂, lambda22_eq_s2m h₂]
    have hphi_eq : phi1 sc op μ₁ μ₂ m₁ s₂m = phi2 sc op μ₁ μ₂ m₁ s₂m := by
      rw [phi1_def, phi2_def, hl_eq]
    have hval := phiAux_val_eq (sc := sc) (op := op) (μ₁ := μ₁) (m₁ := m₁) (ne_top_of_lt hlt22)
    rw [← phi2_def] at hval
    have hd' : x22R x = (phi1 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 / sc.k₃ := by
      rw [hd, hphi_eq, ← hval, WithBot.unbotD_coe]
    exact state4_ext hx11_eq h1 hx12_eq hd'

/-- Uniqueness of 8D `\mathcal{F}_{10}^{11}`. -/
theorem existsUnique_isSerialEq_F10_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hphi : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      0 < x11 ξ ∧ x21 ξ = 0 ∧ 0 < x12 ξ ∧ 0 < x22 ξ ∧
      op.s2In + sc.k₂ * x12 ξ - sc.k₃ * x22 ξ ≤ s₂m :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E10_11 h₁ h₂ hlt hphi)

/-- Uniqueness of `\mathcal{E}_{10}^{12}` on `S_2^m ≤ S_2^{2*}`. -/
theorem existsUnique_isReducedEq_E10_12 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hphi : (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      0 < x11R x ∧ x21R x = 0 ∧ 0 < x12R x ∧ 0 < x22R x ∧
      s₂m ≤ op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x := by
  have hE := (isReducedEq_eqE10_12_iff (sc := sc) (op := op) h₁ h₂).mpr ⟨hlt, hphi⟩
  have hl22_lt := (zero_lt_phi2_iff sc op μ₁ μ₂ m₁ s₂m).mp hphi
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl22_lt)
  obtain ⟨hs2_ge, _⟩ := (lambda22_coe_eq_iff h₂).mp hs₂.symm
  have hmem_s2m : s₂m ≤ op.s2In + sc.k₂ * x12R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) -
      sc.k₃ * x22R (eqE10_12 sc op μ₁ μ₂ m₁ s₂m) := by
    have hval := phiAux_val_eq (sc := sc) (op := op) (μ₁ := μ₁) (m₁ := m₁) (ne_top_of_lt hl22_lt)
    rw [← phi2_def] at hval
    have hu_p : (phi2 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 =
        op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁ - s₂ := by
      rw [← hval, ← hs₂, WithTop.untopD_coe, WithBot.unbotD_coe]
    simpa [x12R_eqE10_12, x22R_eqE10_12, hu_p, mul_div_cancel₀ _ sc.k₃_ne_zero] using hs2_ge
  refine ⟨eqE10_12 sc op μ₁ μ₂ m₁ s₂m, ⟨hE.1, hE.2.1, rfl, hE.2.2.1, hE.2.2.2, hmem_s2m⟩,
    fun x ⟨hx, hx11, h1, _, hx22, hge⟩ ↦ ?_⟩
  obtain ⟨hx11_eq, hx12_eq, hd⟩ := lower_E10_coords h₁ h₂ hx hx11 h1
  rcases hd with hd0 | ⟨hlt21, hd⟩ | ⟨hlt22, hd⟩
  · exact False.elim (hx22.ne' hd0)
  · obtain ⟨t₁, ht₁⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt21)
    obtain ⟨⟨_, ht1_le⟩, hμt⟩ := (lambda21_coe_eq_iff h₂).mp ht₁.symm
    have hd_sub : op.s2In + sc.k₂ * x12R x - sc.k₃ * x22R x = t₁ := by
      rw [hd, hx12_eq, ← ht₁, WithTop.untopD_coe, mul_div_cancel₀ _ sc.k₃_ne_zero]; ring
    have ht_eq : t₁ = s₂m := le_antisymm ht1_le (hd_sub ▸ hge)
    have hD₂ : op.D₂ = μ₂ s₂m := ht_eq ▸ hμt.symm
    have hl_eq : lambda21Two op μ₂ s₂m = lambda22Two op μ₂ s₂m := by
      rw [lambda21Two_def, lambda22Two_def, hD₂, lambda21_eq_s2m h₂, lambda22_eq_s2m h₂]
    have hphi_eq : phi1 sc op μ₁ μ₂ m₁ s₂m = phi2 sc op μ₁ μ₂ m₁ s₂m := by
      rw [phi1_def, phi2_def, hl_eq]
    have hval := phiAux_val_eq (sc := sc) (op := op) (μ₁ := μ₁) (m₁ := m₁) (ne_top_of_lt hlt21)
    rw [← phi1_def] at hval
    have hd' : x22R x = (phi2 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 / sc.k₃ := by
      rw [hd, ← hphi_eq, ← hval, WithBot.unbotD_coe]
    exact state4_ext hx11_eq h1 hx12_eq hd'
  · have hval := phiAux_val_eq (sc := sc) (op := op) (μ₁ := μ₁) (m₁ := m₁) (ne_top_of_lt hlt22)
    rw [← phi2_def] at hval
    have hd' : x22R x = (phi2 sc op μ₁ μ₂ m₁ s₂m).unbotD 0 / sc.k₃ := by
      rw [hd, ← hval, WithBot.unbotD_coe]
    exact state4_ext hx11_eq h1 hx12_eq hd'

/-- Uniqueness of 8D `\mathcal{F}_{10}^{12}`. -/
theorem existsUnique_isSerialEq_F10_12 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hphi : (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      0 < x11 ξ ∧ x21 ξ = 0 ∧ 0 < x12 ξ ∧ 0 < x22 ξ ∧
      s₂m ≤ op.s2In + sc.k₂ * x12 ξ - sc.k₃ * x22 ξ :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E10_12 h₁ h₂ hlt hphi)

/-- Uniqueness of `\mathcal{E}_{01}^{01}`. -/
theorem existsUnique_isReducedEq_E01_01 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      x11R x = 0 ∧ 0 < x21R x ∧ x12R x = 0 ∧ 0 < x22R x ∧
      op.s2In - sc.k₃ * x21R x ≤ s₂m := by
  have hE := (isReducedEq_eqE01_01_iff (sc := sc) (op := op) h₁ h₂).mpr hlt
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  obtain ⟨⟨_, hs_le⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp hs.symm
  have hs1_le : op.s2In - sc.k₃ * x21R (eqE01_01 sc op μ₂ s₂m) ≤ s₂m := by
    simpa [← hs, mul_div_cancel₀ _ sc.k₃_ne_zero] using hs_le
  refine ⟨eqE01_01 sc op μ₂ s₂m, ⟨hE.1, rfl, hE.2.1, rfl, hE.2.2, hs1_le⟩,
    fun x ⟨hx, h0, hx21, h2, _, hle⟩ ↦ ?_⟩
  rw [isReducedEq_iff_isUpperEq_and_isLowerEq] at hx
  have hup := hx.1
  rw [isUpperEq_iff, mem_upperDomain_iff] at hup
  simp only [h0, mul_zero, add_zero] at hup
  have hμ₁ : μ₂ (op.s2In - sc.k₃ * x21R x) = op.D₁ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hup.2.2).resolve_right hx21.ne')
  have hs21_pos : 0 < op.s2In - sc.k₃ * x21R x :=
    lt_of_le_of_ne (sub_nonneg.mpr hup.1.2.2.2) fun h0' ↦ by
      rw [← h0', h₂.apply_zero] at hμ₁; exact op.D₁_pos.ne hμ₁
  have hl21 : ((op.s2In - sc.k₃ * x21R x : ℝ) : WithTop ℝ) = lambda21One op μ₂ s₂m :=
    eq_lambda21_of_le_s2m h₂ hs21_pos hle hμ₁
  have hx21_eq : x21R x = (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ := by
    rw [← hl21, WithTop.untopD_coe]; field_simp [sc.k₃_ne_zero]; ring
  have hx21_lt : (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ < op.s2In / sc.k₃ := by
    rw [← hl21, WithTop.untopD_coe, div_lt_div_iff_of_pos_right sc.k₃_pos]
    linarith [sc.k₃_pos]
  have hlo := hx.2
  rw [h0, hx21_eq, isLowerEq_at_zero_pos_iff h₁ h₂ (hx21_eq ▸ hx21) hx21_lt] at hlo
  rcases hlo with ⟨-, hmem, hfg⟩ | ⟨hl12, hc, _⟩
  · exact state4_ext h0 hx21_eq h2 (x22E01_01_eq_of_mem_Ioo h₂ hlt hmem hfg).symm
  · exact False.elim ((x12_bounds_of_lambda1Two (sc := sc) hl12).1.ne (h2 ▸ hc))

/-- Uniqueness of 8D `\mathcal{F}_{01}^{01}`. -/
theorem existsUnique_isSerialEq_F01_01 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      x11 ξ = 0 ∧ 0 < x21 ξ ∧ x12 ξ = 0 ∧ 0 < x22 ξ ∧
      op.s2In - sc.k₃ * x21 ξ ≤ s₂m :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E01_01 h₁ h₂ hlt)

end UniqueBranches

/-! ## 2. Generic Odd Multiplicity for `\mathcal{E}_{02}^{01}` -/

section E02_01Multiplicity

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

private lemma e02_01_x21_bounds (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    let x21 := (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃
    0 < x21 ∧ x21 < op.s2In / sc.k₃ := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  obtain ⟨hsm, _⟩ := (lambda22_coe_eq_iff h₂).mp hs.symm
  have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hlt
  rw [← hs, WithTop.untopD_coe]
  exact ⟨div_pos (sub_pos.mpr hs_lt) sc.k₃_pos,
    div_lt_div_of_pos_right (sub_lt_self op.s2In (h₂.s₂m_pos.trans_le hsm)) sc.k₃_pos⟩

private lemma e02_01_state4_set_eq (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ)) :
    eqE02_01At sc op μ₂ s₂m '' {x22 : ℝ |
        IsReducedEq sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22) ∧
          0 < x21R (eqE02_01At sc op μ₂ s₂m x22) ∧ 0 < x22} =
      {x : State4 | IsReducedEq sc op μ₁ μ₂ x ∧ x11R x = 0 ∧ 0 < x21R x ∧ x12R x = 0 ∧
        0 < x22R x ∧ s₂m ≤ op.s2In - sc.k₃ * x21R x} := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
  obtain ⟨hsm, _⟩ := (lambda22_coe_eq_iff h₂).mp hs.symm
  ext x
  constructor
  · rintro ⟨x22, ⟨hx, hx21, hx22⟩, rfl⟩
    refine ⟨hx, rfl, hx21, rfl, hx22, ?_⟩
    simpa [← hs, mul_div_cancel₀ _ sc.k₃_ne_zero] using hsm
  · rintro ⟨hx, h0, hx21, h2, hx22, hge⟩
    have hup := ((isReducedEq_iff_isUpperEq_and_isLowerEq x).mp hx).1
    rw [isUpperEq_iff] at hup
    simp only [h0, mul_zero, add_zero] at hup
    have hμ : μ₂ (op.s2In - sc.k₃ * x21R x) = op.D₁ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hup.2.2).resolve_right hx21.ne')
    have hl22 : ((op.s2In - sc.k₃ * x21R x : ℝ) : WithTop ℝ) = lambda22One op μ₂ s₂m :=
      eq_lambda22_of_s2m_le h₂ hge hμ
    have hx21_eq : x21R x = (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ := by
      rw [← hl22, WithTop.untopD_coe]; field_simp [sc.k₃_ne_zero]; ring
    have hx_eq : x = eqE02_01At sc op μ₂ s₂m (x22R x) := state4_ext h0 hx21_eq h2 rfl
    exact ⟨x22R x, ⟨hx_eq ▸ hx, hx_eq ▸ hx21, hx22⟩, hx_eq.symm⟩

/-- **Existence and generic odd multiplicity for `\mathcal{E}_{02}^{01}`**:
when `S_2^{in} > \lambda_2^{12}` and all interior roots of `f_2 = g_2` are simple, the set of
reduced `\mathcal{E}_{02}^{01}` steady states is finite of odd cardinality, and at least one
branch satisfies `f_2'(X_2^{2*}) < g_2'(X_2^{2*})` (hence `a₄₄ < 0`). -/
theorem odd_ncard_isReducedEq_E02_01 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hsimple : ∀ x22 ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)
        (op.s2In / sc.k₃),
      f2Fun sc op μ₂ x22 = g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) x22 →
        deriv (f2Fun sc op μ₂) x22 ≠
          deriv (g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)) x22) :
    {x : State4 | IsReducedEq sc op μ₁ μ₂ x ∧ x11R x = 0 ∧ 0 < x21R x ∧ x12R x = 0 ∧
        0 < x22R x ∧ s₂m ≤ op.s2In - sc.k₃ * x21R x}.Finite ∧
      Odd {x : State4 | IsReducedEq sc op μ₁ μ₂ x ∧ x11R x = 0 ∧ 0 < x21R x ∧ x12R x = 0 ∧
        0 < x22R x ∧ s₂m ≤ op.s2In - sc.k₃ * x21R x}.ncard ∧
      ∃ x : State4, IsReducedEq sc op μ₁ μ₂ x ∧ x11R x = 0 ∧ 0 < x21R x ∧ x12R x = 0 ∧
        0 < x22R x ∧ s₂m ≤ op.s2In - sc.k₃ * x21R x ∧ jacobian4D sc op μ₁ μ₂ x 3 3 < 0 := by
  obtain ⟨hx21_pos, hx21_lt⟩ := e02_01_x21_bounds (sc := sc) h₂ hlt
  obtain ⟨hfin, hodd, x22, hmem, hfg, hder⟩ := lemH2_odd h₂ hx21_pos hx21_lt hsimple
  have hset : {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE02_01At sc op μ₂ s₂m x22) ∧
      0 < x21R (eqE02_01At sc op μ₂ s₂m x22) ∧ 0 < x22} =
      {x22 ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) (op.s2In / sc.k₃) |
        f2Fun sc op μ₂ x22 =
          g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) x22} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [isReducedEq_eqE02_01At_iff h₁ h₂]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hlt, h⟩⟩
  have him := e02_01_state4_set_eq (sc := sc) (μ₁ := μ₁) h₂ hlt
  have hinj : Function.Injective (eqE02_01At sc op μ₂ s₂m) := fun a b hab ↦ by
    simpa using congrArg x22R hab
  obtain ⟨hfin4, hodd4⟩ := odd_ncard_image_of_inj hinj him (hset ▸ hfin) (hset ▸ hodd)
  have hx := (isReducedEq_eqE02_01At_iff (sc := sc) h₁ h₂).mpr ⟨hlt, hmem, hfg⟩
  have hmem_img : eqE02_01At sc op μ₂ s₂m x22 ∈ {x : State4 | IsReducedEq sc op μ₁ μ₂ x ∧
      x11R x = 0 ∧ 0 < x21R x ∧ x12R x = 0 ∧ 0 < x22R x ∧ s₂m ≤ op.s2In - sc.k₃ * x21R x} :=
    him ▸ ⟨x22, hx, rfl⟩
  refine ⟨hfin4, hodd4, eqE02_01At sc op μ₂ s₂m x22, hmem_img.1, hmem_img.2.1, hmem_img.2.2.1,
    hmem_img.2.2.2.1, hmem_img.2.2.2.2.1, hmem_img.2.2.2.2.2, ?_⟩
  rw [jacobian4D_three_three_eq_mul_sub_deriv_f2 h₁ h₂ hx.1 rfl hx.2.2]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hder) hx.2.2

/-- **Existence and generic odd multiplicity for 8D `\mathcal{F}_{02}^{01}`**: exact 8D lifted
counterpart of `odd_ncard_isReducedEq_E02_01`. -/
theorem odd_ncard_isSerialEq_F02_01 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hlt : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hsimple : ∀ x22 ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)
        (op.s2In / sc.k₃),
      f2Fun sc op μ₂ x22 = g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) x22 →
        deriv (f2Fun sc op μ₂) x22 ≠
          deriv (g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)) x22) :
    {ξ : State8 | IsSerialEq sc op μ₁ μ₂ ξ ∧ x11 ξ = 0 ∧ 0 < x21 ξ ∧ x12 ξ = 0 ∧
        0 < x22 ξ ∧ s₂m ≤ op.s2In - sc.k₃ * x21 ξ}.Finite ∧
      Odd {ξ : State8 | IsSerialEq sc op μ₁ μ₂ ξ ∧ x11 ξ = 0 ∧ 0 < x21 ξ ∧ x12 ξ = 0 ∧
        0 < x22 ξ ∧ s₂m ≤ op.s2In - sc.k₃ * x21 ξ}.ncard := by
  obtain ⟨hfin4, hodd4, -⟩ := odd_ncard_isReducedEq_E02_01 (sc := sc) h₁ h₂ hlt hsimple
  refine odd_ncard_image_of_inj (Function.LeftInverse.injective (projReduced_liftToOmega sc op))
    ?_ hfin4 hodd4
  ext ξ
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(isReducedEq_iff_isSerialEq_liftToOmega sc op μ₁ μ₂ x).mp hx.1,
      by simpa only [x11_liftToOmega, x21_liftToOmega, x12_liftToOmega, x22_liftToOmega] using hx.2⟩
  · rintro ⟨hser, h0, h1, h2, h3, hge⟩
    obtain ⟨_, hred, hlift⟩ := (isSerialEq_iff_mem_omegaSet_and_isReducedEq sc op μ₁ μ₂ ξ).mp hser
    refine ⟨projReduced ξ, ⟨hred, ?_⟩, hlift.symm⟩
    simpa only [x11R_projReduced, x21R_projReduced, x12R_projReduced, x22R_projReduced] using
      ⟨h0, h1, h2, h3, hge⟩

end E02_01Multiplicity

/-! ## 3. Multiplicity of Coexistence Branches `\mathcal{E}_{0i}^{11}`, `\mathcal{E}_{1i}^{11}` -/

section CoexistenceMultiplicity

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}

private lemma E0i_11_state4_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {l₂ : WithTop ℝ} (h_coe : ∀ {s : ℝ}, l₂ = (s : WithTop ℝ) → 0 < s ∧ μ₂ s = op.D₁)
    (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ)) (hl2 : l₂ < (op.s2In : WithTop ℝ))
    (hbranch : ∀ s : ℝ, μ₂ s = op.D₁ → 0 < s →
      ((s : WithTop ℝ) = l₂ ↔ (l₂ = lambda21One op μ₂ s₂m → s ≤ s₂m) ∧
        (l₂ = lambda22One op μ₂ s₂m → s₂m ≤ s)))
    (x : State4) :
    (IsReducedEq sc op μ₁ μ₂ x ∧ x11R x = 0 ∧ 0 < x21R x ∧ 0 < x12R x ∧ 0 < x22R x ∧
        (l₂ = lambda21One op μ₂ s₂m → op.s2In - sc.k₃ * x21R x ≤ s₂m) ∧
        (l₂ = lambda22One op μ₂ s₂m → s₂m ≤ op.s2In - sc.k₃ * x21R x)) ↔
      ∃ x22 ∈ Ioo ((op.s2In - l₂.untopD 0) / sc.k₃)
          ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃),
        f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - l₂.untopD 0) / sc.k₃) x22 ∧
        x = mkState4 0 ((op.s2In - l₂.untopD 0) / sc.k₃)
          ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 := by
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl2)
  obtain ⟨hs₂_pos, hμ₂⟩ := h_coe hs₂.symm
  have hs₂_lt : s₂ < op.s2In := by rw [← WithTop.coe_lt_coe, hs₂]; exact hl2
  have hx21_pos : 0 < (op.s2In - l₂.untopD 0) / sc.k₃ := by
    rw [← hs₂, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs₂_lt) sc.k₃_pos
  have hx21_lt : (op.s2In - l₂.untopD 0) / sc.k₃ < op.s2In / sc.k₃ := by
    rw [← hs₂, WithTop.untopD_coe]
    exact div_lt_div_of_pos_right (sub_lt_self op.s2In hs₂_pos) sc.k₃_pos
  constructor
  · rintro ⟨hx, h0, hx21, hx12, hx22, hb1, hb2⟩
    rw [isReducedEq_iff_isUpperEq_and_isLowerEq] at hx
    have hup := hx.1
    rw [isUpperEq_iff, mem_upperDomain_iff] at hup
    simp only [h0, mul_zero, add_zero] at hup
    have hμs : μ₂ (op.s2In - sc.k₃ * x21R x) = op.D₁ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hup.2.2).resolve_right hx21.ne')
    have hs_pos : 0 < op.s2In - sc.k₃ * x21R x :=
      lt_of_le_of_ne (sub_nonneg.mpr hup.1.2.2.2) fun h0' ↦ by
        rw [← h0', h₂.apply_zero] at hμs; exact op.D₁_pos.ne hμs
    have hlam : ((op.s2In - sc.k₃ * x21R x : ℝ) : WithTop ℝ) = l₂ :=
      (hbranch _ hμs hs_pos).mpr ⟨hb1, hb2⟩
    have hx21_eq : x21R x = (op.s2In - l₂.untopD 0) / sc.k₃ := by
      rw [← hlam, WithTop.untopD_coe]; field_simp [sc.k₃_ne_zero]; ring
    have hlo := hx.2
    rw [h0, hx21_eq, isLowerEq_at_zero_pos_iff h₁ h₂ hx21_pos hx21_lt] at hlo
    rcases hlo with ⟨hx12_0, _⟩ | ⟨_, hx12_eq, hmem, hfg⟩
    · exact False.elim (hx12.ne' hx12_0)
    · rw [hx12_eq] at hmem hfg
      exact ⟨x22R x, hmem, hfg, state4_ext h0 hx21_eq hx12_eq rfl⟩
  · rintro ⟨x22, hmem, hfg, rfl⟩
    have hb := (hbranch s₂ hμ₂ hs₂_pos).mp hs₂
    have hup : IsUpperEq sc op μ₁ μ₂ 0 ((op.s2In - l₂.untopD 0) / sc.k₃) := by
      rw [isUpperEq_iff, mem_upperDomain_iff, ← hs₂, WithTop.untopD_coe]
      exact ⟨⟨le_rfl, (div_pos (sub_pos.mpr hs₂_lt) sc.k₃_pos).le, by simpa using op.s1In_nonneg,
        by rw [mul_div_cancel₀ _ sc.k₃_ne_zero]; linarith⟩, mul_zero _,
        by simp only [mul_zero, add_zero, mul_div_cancel₀ _ sc.k₃_ne_zero, sub_sub_cancel, hμ₂,
          sub_self, zero_mul]⟩
    have hlo := (isLowerEq_at_zero_pos_iff (sc := sc) (op := op) h₁ h₂ hx21_pos hx21_lt).mpr
      (Or.inr ⟨hl12, rfl, hmem, hfg⟩)
    refine ⟨(isReducedEq_iff_isUpperEq_and_isLowerEq _).mpr ⟨hup, hlo⟩,
      rfl, hx21_pos, (x12_bounds_of_lambda1Two hl12).1, hx21_pos.trans hmem.1, ?_, ?_⟩
    · simpa [← hs₂, mul_div_cancel₀ _ sc.k₃_ne_zero] using hb.1
    · simpa [← hs₂, mul_div_cancel₀ _ sc.k₃_ne_zero] using hb.2

private lemma E01_11_branch_cond (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    ∀ s : ℝ, μ₂ s = op.D₁ → 0 < s →
      ((s : WithTop ℝ) = lambda21One op μ₂ s₂m ↔
        (lambda21One op μ₂ s₂m = lambda21One op μ₂ s₂m → s ≤ s₂m) ∧
        (lambda21One op μ₂ s₂m = lambda22One op μ₂ s₂m → s₂m ≤ s)) := by
  intro s hμ hs0
  constructor
  · intro heq
    obtain ⟨⟨_, hle⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp heq.symm
    refine ⟨fun _ ↦ hle, fun h12 ↦ ?_⟩
    obtain ⟨hge, _⟩ := (lambda22_coe_eq_iff h₂).mp (heq.trans h12).symm
    exact hge
  · rintro ⟨hle, _⟩; exact eq_lambda21_of_le_s2m h₂ hs0 (hle rfl) hμ

private lemma E02_11_branch_cond (h₂ : IsInhibitedGrowth μ₂ s₂m) :
    ∀ s : ℝ, μ₂ s = op.D₁ → 0 < s →
      ((s : WithTop ℝ) = lambda22One op μ₂ s₂m ↔
        (lambda22One op μ₂ s₂m = lambda21One op μ₂ s₂m → s ≤ s₂m) ∧
        (lambda22One op μ₂ s₂m = lambda22One op μ₂ s₂m → s₂m ≤ s)) := by
  intro s hμ hs0
  constructor
  · intro heq
    obtain ⟨hge, _⟩ := (lambda22_coe_eq_iff h₂).mp heq.symm
    refine ⟨fun h21 ↦ ?_, fun _ ↦ hge⟩
    obtain ⟨⟨_, hle⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp (heq.trans h21).symm
    exact hle
  · rintro ⟨_, hge⟩; exact eq_lambda22_of_s2m_le h₂ (hge rfl) hμ

/-- Uniqueness of `\mathcal{E}_{01}^{11}` when `x_2^m ≤ X_2^{1*}`. -/
theorem existsUnique_isReducedEq_E01_11_of_x2m_le (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hxm : x2m sc op s₂m ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) ≤
      (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      x11R x = 0 ∧ 0 < x21R x ∧ 0 < x12R x ∧ 0 < x22R x ∧
      op.s2In - sc.k₃ * x21R x ≤ s₂m := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl21)
  obtain ⟨⟨hs_pos, _⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp hs.symm
  have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hl21
  have hx21_pos : 0 < (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ := by
    rw [← hs, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos
  have hx12_pos : 0 < (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ :=
    (x12_bounds_of_lambda1Two hl12).1
  have hx21_lt : (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ <
      (op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃ := by
    rw [← hs, WithTop.untopD_coe, div_lt_div_iff_of_pos_right sc.k₃_pos]
    linarith [hs_pos, mul_pos sc.k₂_pos hx12_pos]
  obtain ⟨x22, hx22, huniq⟩ := lemH3_unique h₂ hx21_pos hx21_lt hxm
  have hchar := fun (x : State4) ↦ E0i_11_state4_iff (sc := sc) (op := op)
    (l₂ := lambda21One op μ₂ s₂m) h₁ h₂
    (fun h ↦ let p := (lambda21_coe_eq_iff h₂).mp h; ⟨p.1.1, p.2⟩) hl12 hl21
    (E01_11_branch_cond (op := op) h₂) x
  refine ⟨eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22, ?_, fun x hx ↦ ?_⟩
  · have hpt := (hchar (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22)).mpr ⟨x22, hx22.1, hx22.2, rfl⟩
    exact ⟨hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2.1 rfl⟩
  · have hb2 : lambda21One op μ₂ s₂m = lambda22One op μ₂ s₂m →
        s₂m ≤ op.s2In - sc.k₃ * x21R x := by
      intro h12
      have h21_lt := (lambda21_ne_top_iff h₂).mp (ne_top_of_lt hl21)
      have hs1_le : lambda21One op μ₂ s₂m ≤ (s₂m : WithTop ℝ) :=
        lambda21_le_s2m h₂ op.D₁_pos h21_lt.2
      have hs1_ge : (s₂m : WithTop ℝ) ≤ lambda21One op μ₂ s₂m := by
        rw [h12, lambda22One_def]; exact s2m_le_lambda22 h₂ op.D₁_pos h21_lt.2
      have hs1 := le_antisymm hs1_le hs1_ge
      have hs_eq : s = s₂m := WithTop.coe_inj.mp (hs.trans hs1)
      have hpeak : op.D₁ = μ₂ s₂m := hs_eq ▸ ((lambda21_coe_eq_iff h₂).mp hs.symm).2.symm
      have hup := ((isReducedEq_iff_isUpperEq_and_isLowerEq x).mp hx.1).1
      rw [isUpperEq_iff] at hup
      simp only [hx.2.1, mul_zero, add_zero] at hup
      have hμs := sub_eq_zero.mp ((mul_eq_zero.mp hup.2.2).resolve_right hx.2.2.1.ne')
      have hs_nn : 0 ≤ op.s2In - sc.k₃ * x21R x := by
        have hdom := (mem_reducedDomainM_iff'.mp hx.1.1).2.2.2.1
        rw [hx.2.1, mul_zero, add_zero] at hdom
        exact sub_nonneg.mpr hdom
      by_contra hle
      have hne : op.s2In - sc.k₃ * x21R x ≠ s₂m := by linarith
      exact (h₂.lt_peak_of_ne hs_nn hne).ne (hμs.trans hpeak)
    obtain ⟨y, hy_mem, hy_fg, hy_eq⟩ := (hchar x).mp ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
      hx.2.2.2.2.1, fun _ ↦ hx.2.2.2.2.2, hb2⟩
    rw [hy_eq, huniq y ⟨hy_mem, hy_fg⟩]; rfl

/-- Uniqueness of 8D `\mathcal{F}_{01}^{11}` when `x_2^m ≤ X_2^{1*}`. -/
theorem existsUnique_isSerialEq_F01_11_of_x2m_le (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hxm : x2m sc op s₂m ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) ≤
      (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      x11 ξ = 0 ∧ 0 < x21 ξ ∧ 0 < x12 ξ ∧ 0 < x22 ξ ∧
      op.s2In - sc.k₃ * x21 ξ ≤ s₂m :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E01_11_of_x2m_le h₁ h₂ hl12 hl21 hxm)

/-- Generic odd multiplicity for `\mathcal{E}_{01}^{11}`. -/
theorem odd_ncard_isReducedEq_E01_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hsimple : ∀ x22 ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
        ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃),
      f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) x22 →
        deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22 ≠
          deriv (g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)) x22) :
    {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.Finite ∧
      Odd {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.ncard ∧
      ∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22 ∧
        jacobian4D sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) 3 3 < 0 := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl21)
  obtain ⟨⟨hs_pos, _⟩, _⟩ := (lambda21_coe_eq_iff h₂).mp hs.symm
  have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hl21
  have hx21_pos : 0 < (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ := by
    rw [← hs, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos
  have hx12_pos : 0 < (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ :=
    (x12_bounds_of_lambda1Two hl12).1
  have hx21_lt : (op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃ <
      (op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃ := by
    rw [← hs, WithTop.untopD_coe, div_lt_div_iff_of_pos_right sc.k₃_pos]
    linarith [hs_pos, mul_pos sc.k₂_pos hx12_pos]
  obtain ⟨hfin, hodd, x22, hmem, hfg, hder⟩ := lemH3_odd h₂ hx21_pos hx21_lt hsimple
  have hset : {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} =
      {x22 ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
        ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃) |
        f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) x22} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [isReducedEq_eqE01_11At_iff h₁ h₂]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hl12, hl21, h⟩⟩
  have hx := (isReducedEq_eqE01_11At_iff (sc := sc) h₁ h₂).mpr ⟨hl12, hl21, hmem, hfg⟩
  refine ⟨hset ▸ hfin, hset ▸ hodd, x22, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, ?_⟩
  rw [jacobian4D_three_three_lt_zero_iff h₁ h₂ hx.1 hx.2.2.2]
  exact hder

/-- Uniqueness of `\mathcal{E}_{02}^{11}` when `x_2^m ≤ X_2^{1*}`. -/
theorem existsUnique_isReducedEq_E02_11_of_x2m_le (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl22 : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hxm : x2m sc op s₂m ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) ≤
      (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      x11R x = 0 ∧ 0 < x21R x ∧ 0 < x12R x ∧ 0 < x22R x ∧
      s₂m ≤ op.s2In - sc.k₃ * x21R x := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl22)
  obtain ⟨hsm, _⟩ := (lambda22_coe_eq_iff h₂).mp hs.symm
  have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hl22
  have hx21_pos : 0 < (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ := by
    rw [← hs, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos
  have hx12_pos : 0 < (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ :=
    (x12_bounds_of_lambda1Two hl12).1
  have hx21_lt : (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ <
      (op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃ := by
    rw [← hs, WithTop.untopD_coe, div_lt_div_iff_of_pos_right sc.k₃_pos]
    linarith [h₂.s₂m_pos.trans_le hsm, mul_pos sc.k₂_pos hx12_pos]
  obtain ⟨x22, hx22, huniq⟩ := lemH3_unique h₂ hx21_pos hx21_lt hxm
  have hchar := fun (x : State4) ↦ E0i_11_state4_iff (sc := sc) (op := op)
    (l₂ := lambda22One op μ₂ s₂m) h₁ h₂
    (fun h ↦ let p := (lambda22_coe_eq_iff h₂).mp h; ⟨h₂.s₂m_pos.trans_le p.1, p.2⟩) hl12 hl22
    (E02_11_branch_cond (op := op) h₂) x
  refine ⟨eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22, ?_, fun x hx ↦ ?_⟩
  · have hpt := (hchar (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22)).mpr ⟨x22, hx22.1, hx22.2, rfl⟩
    exact ⟨hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2.2 rfl⟩
  · have hb1 : lambda22One op μ₂ s₂m = lambda21One op μ₂ s₂m →
        op.s2In - sc.k₃ * x21R x ≤ s₂m := by
      intro h21
      have h22_lt := (lambda22_ne_top_iff h₂).mp (ne_top_of_lt hl22)
      have hs1_le : lambda22One op μ₂ s₂m ≤ (s₂m : WithTop ℝ) := by
        rw [h21, lambda21One_def]; exact lambda21_le_s2m h₂ op.D₁_pos h22_lt.2
      have hs1_ge : (s₂m : WithTop ℝ) ≤ lambda22One op μ₂ s₂m :=
        s2m_le_lambda22 h₂ op.D₁_pos h22_lt.2
      have hs1 := le_antisymm hs1_le hs1_ge
      have hs_eq : s = s₂m := WithTop.coe_inj.mp (hs.trans hs1)
      have hpeak : op.D₁ = μ₂ s₂m := hs_eq ▸ ((lambda22_coe_eq_iff h₂).mp hs.symm).2.symm
      have hup := ((isReducedEq_iff_isUpperEq_and_isLowerEq x).mp hx.1).1
      rw [isUpperEq_iff] at hup
      simp only [hx.2.1, mul_zero, add_zero] at hup
      have hμs := sub_eq_zero.mp ((mul_eq_zero.mp hup.2.2).resolve_right hx.2.2.1.ne')
      have hs_nn : 0 ≤ op.s2In - sc.k₃ * x21R x := by
        have hdom := (mem_reducedDomainM_iff'.mp hx.1.1).2.2.2.1
        rw [hx.2.1, mul_zero, add_zero] at hdom
        exact sub_nonneg.mpr hdom
      by_contra hle
      have hne : op.s2In - sc.k₃ * x21R x ≠ s₂m := by linarith
      exact (h₂.lt_peak_of_ne hs_nn hne).ne (hμs.trans hpeak)
    obtain ⟨y, hy_mem, hy_fg, hy_eq⟩ := (hchar x).mp ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
      hx.2.2.2.2.1, hb1, fun _ ↦ hx.2.2.2.2.2⟩
    rw [hy_eq, huniq y ⟨hy_mem, hy_fg⟩]; rfl

/-- Uniqueness of 8D `\mathcal{F}_{02}^{11}` when `x_2^m ≤ X_2^{1*}`. -/
theorem existsUnique_isSerialEq_F02_11_of_x2m_le (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m) (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl22 : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hxm : x2m sc op s₂m ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) ≤
      (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      x11 ξ = 0 ∧ 0 < x21 ξ ∧ 0 < x12 ξ ∧ 0 < x22 ξ ∧
      s₂m ≤ op.s2In - sc.k₃ * x21 ξ :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E02_11_of_x2m_le h₁ h₂ hl12 hl22 hxm)

/-- Generic odd multiplicity for `\mathcal{E}_{02}^{11}`. -/
theorem odd_ncard_isReducedEq_E02_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl22 : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hsimple : ∀ x22 ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)
        ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃),
      f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) x22 →
        deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22 ≠
          deriv (g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)) x22) :
    {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.Finite ∧
      Odd {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.ncard ∧
      ∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22 ∧
        jacobian4D sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) 3 3 < 0 := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hl22)
  obtain ⟨hsm, _⟩ := (lambda22_coe_eq_iff h₂).mp hs.symm
  have hs_lt : s < op.s2In := by rw [← WithTop.coe_lt_coe, hs]; exact hl22
  have hx21_pos : 0 < (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ := by
    rw [← hs, WithTop.untopD_coe]; exact div_pos (sub_pos.mpr hs_lt) sc.k₃_pos
  have hx12_pos : 0 < (op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁ :=
    (x12_bounds_of_lambda1Two hl12).1
  have hx21_lt : (op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃ <
      (op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃ := by
    rw [← hs, WithTop.untopD_coe, div_lt_div_iff_of_pos_right sc.k₃_pos]
    linarith [h₂.s₂m_pos.trans_le hsm, mul_pos sc.k₂_pos hx12_pos]
  obtain ⟨hfin, hodd, x22, hmem, hfg, hder⟩ := lemH3_odd h₂ hx21_pos hx21_lt hsimple
  have hset : {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} =
      {x22 ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)
        ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃) |
        f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) x22} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [isReducedEq_eqE02_11At_iff h₁ h₂]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hl12, hl22, h⟩⟩
  have hx := (isReducedEq_eqE02_11At_iff (sc := sc) h₁ h₂).mpr ⟨hl12, hl22, hmem, hfg⟩
  refine ⟨hset ▸ hfin, hset ▸ hodd, x22, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, ?_⟩
  rw [jacobian4D_three_three_lt_zero_iff h₁ h₂ hx.1 hx.2.2.2]
  exact hder

private lemma E1i_x21_bounds (h₁ : IsMonoGrowth μ₁ m₁) {l₂ : WithTop ℝ}
    (hl2_pos : (0 : WithTop ℝ) < l₂) (hl1 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hF : Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂ < (op.s1In : WithTop ℝ)) :
    let x21 := (sc.k₂ / (sc.k₁ * sc.k₃)) *
      (op.s1In - (Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂).untopD 0)
    0 < x21 ∧ x21 < (op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃ := by
  obtain ⟨hl1_ne, hl2_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ l₂).mp (ne_top_of_lt hF)
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hl1_ne
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl2_ne
  have hs₂_pos : 0 < s₂ := WithTop.coe_lt_coe.mp (hs₂ ▸ hl2_pos)
  have hF_lt : s₁ + (sc.k₁ / sc.k₂) * (s₂ - op.s2In) < op.s1In := by
    rw [← WithTop.coe_lt_coe, ← Fcurve_coe_coe, hs₁, hs₂]; exact hF
  have huF : (Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂).untopD 0 =
      s₁ + (sc.k₁ / sc.k₂) * (s₂ - op.s2In) := by
    rw [← hs₁, ← hs₂, Fcurve_coe_coe, WithTop.untopD_coe]
  have hu1 : (lambda1One op μ₁ m₁).untopD 0 = s₁ := by rw [← hs₁, WithTop.untopD_coe]
  have h11_lt : (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁ < x12SolE10 sc op μ₁ m₁ :=
    (x12SolE10_mem_Ioo h₁ hl1).1
  have heq : (sc.k₂ / (sc.k₁ * sc.k₃)) *
      (op.s1In - (s₁ + (sc.k₁ / sc.k₂) * (s₂ - op.s2In))) =
      (op.s2In + sc.k₂ * ((op.s1In - s₁) / sc.k₁) - s₂) / sc.k₃ := by
    field_simp [sc.k₁_ne_zero, sc.k₂_ne_zero, sc.k₃_ne_zero]; ring
  rw [huF]
  refine ⟨mul_pos (div_pos sc.k₂_pos (mul_pos sc.k₁_pos sc.k₃_pos)) (sub_pos.mpr hF_lt), ?_⟩
  rw [heq, ← hu1, div_lt_div_iff_of_pos_right sc.k₃_pos]
  nlinarith [sc.k₂_pos]

private lemma E1i_11_state4_iff (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {l₂ : WithTop ℝ} (hl2_pos : (0 : WithTop ℝ) < l₂)
    (h_coe : ∀ {s : ℝ}, l₂ = (s : WithTop ℝ) → 0 < s ∧ μ₂ s = op.D₁)
    (hmax : max (lambda1One op μ₁ m₁) (Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂) <
      (op.s1In : WithTop ℝ))
    (hbranch : ∀ s : ℝ, μ₂ s = op.D₁ → 0 < s →
      ((s : WithTop ℝ) = l₂ ↔ (l₂ = lambda21One op μ₂ s₂m → s ≤ s₂m) ∧
        (l₂ = lambda22One op μ₂ s₂m → s₂m ≤ s)))
    (x : State4) :
    let x11Val := (op.s1In - (lambda1One op μ₁ m₁).untopD 0) / sc.k₁
    let x21Val := (sc.k₂ / (sc.k₁ * sc.k₃)) *
      (op.s1In - (Fcurve sc op.s2In (lambda1One op μ₁ m₁) l₂).untopD 0)
    (IsReducedEq sc op μ₁ μ₂ x ∧ 0 < x11R x ∧ 0 < x21R x ∧ 0 < x12R x ∧ 0 < x22R x ∧
        (l₂ = lambda21One op μ₂ s₂m → op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x ≤ s₂m) ∧
        (l₂ = lambda22One op μ₂ s₂m → s₂m ≤ op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x)) ↔
      ∃ x22 ∈ Ioo x21Val ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃),
        f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 = g2Fun op x21Val x22 ∧
        x = mkState4 x11Val x21Val (x12SolE10 sc op μ₁ m₁) x22 := by
  intro x11Val x21Val
  obtain ⟨hl1, hF⟩ := max_lt_iff.mp hmax
  obtain ⟨hl1_ne, hl2_ne⟩ := (Fcurve_ne_top_iff sc op.s2In _ l₂).mp (ne_top_of_lt hF)
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp hl2_ne
  obtain ⟨hs₂_pos, hμ₂⟩ := h_coe hs₂.symm
  obtain ⟨hx11_pos, hx11_lt⟩ := x11_bounds_of_lambda1One (sc := sc) hl1
  obtain ⟨hx21_pos, hx21_lt⟩ := E1i_x21_bounds (sc := sc) h₁ hl2_pos hl1 hF
  constructor
  · rintro ⟨hx, hx11, hx21, _, _, hb1, hb2⟩
    rw [isReducedEq_iff_isUpperEq_and_isLowerEq] at hx
    have hup := hx.1
    rw [isUpperEq_iff, mem_upperDomain_iff] at hup
    have hμ₁ := sub_eq_zero.mp ((mul_eq_zero.mp hup.2.1).resolve_right hx11.ne')
    have hs1_pos : 0 < op.s1In - sc.k₁ * x11R x :=
      lt_of_le_of_ne (sub_nonneg.mpr hup.1.2.2.1) fun h0 ↦ by
        rw [← h0, h₁.apply_zero] at hμ₁; exact op.D₁_pos.ne hμ₁
    have hl1_eq : ((op.s1In - sc.k₁ * x11R x : ℝ) : WithTop ℝ) = lambda1One op μ₁ m₁ :=
      (apply_eq_iff_eq_lambda1 h₁ hs1_pos).mp hμ₁
    have hx11_eq : x11R x = x11Val := by
      dsimp only [x11Val]; rw [← hl1_eq, WithTop.untopD_coe]; field_simp [sc.k₁_ne_zero]; ring
    have hμs : μ₂ (op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x) = op.D₁ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hup.2.2).resolve_right hx21.ne')
    have hs2_pos : 0 < op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x :=
      lt_of_le_of_ne (sub_nonneg.mpr hup.1.2.2.2) fun h0 ↦ by
        rw [← h0, h₂.apply_zero] at hμs; exact op.D₁_pos.ne hμs
    have hlam : ((op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x : ℝ) : WithTop ℝ) = l₂ :=
      (hbranch _ hμs hs2_pos).mpr ⟨hb1, hb2⟩
    have hx21_eq : x21R x = x21Val := by
      have hsub := eq_of_Fcurve_untopD (sc := sc) (op := op) hl1_ne hl2_ne
      change op.s2In + sc.k₂ * x11Val - sc.k₃ * x21Val = l₂.untopD 0 at hsub
      have : op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x = l₂.untopD 0 := by
        rw [← hlam, WithTop.untopD_coe]
      rw [hx11_eq] at this
      exact mul_left_cancel₀ sc.k₃_ne_zero (by linarith)
    have hlo := hx.2
    rw [hx11_eq, hx21_eq, isLowerEq_at_pos_pos_iff h₁ h₂ hx11_pos hx11_lt hx21_pos
      (by simpa only [x12SolE10_def] using hx21_lt)] at hlo
    rw [← x12SolE10_def] at hlo
    obtain ⟨hx12_eq, hmem, hfg⟩ := hlo
    rw [hx12_eq] at hmem hfg
    exact ⟨x22R x, hmem, hfg, state4_ext hx11_eq hx21_eq hx12_eq rfl⟩
  · rintro ⟨x22, hmem, hfg, rfl⟩
    have hsub := eq_of_Fcurve_untopD (sc := sc) (op := op) hl1_ne hl2_ne
    change op.s2In + sc.k₂ * x11Val - sc.k₃ * x21Val = l₂.untopD 0 at hsub
    have hsub' : op.s2In + sc.k₂ * x11Val - sc.k₃ * x21Val = s₂ := by
      rwa [← hs₂, WithTop.untopD_coe] at hsub
    have hb := (hbranch s₂ hμ₂ hs₂_pos).mp hs₂
    obtain ⟨hs1_pos, hμ₁⟩ := (lambda1_coe_eq_iff h₁).mp (WithTop.coe_untop _ hl1_ne).symm
    have hs1_eq : op.s1In - sc.k₁ * x11Val = (lambda1One op μ₁ m₁).untop hl1_ne := by
      obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp hl1_ne
      have hu : (lambda1One op μ₁ m₁).untop hl1_ne = s₁ :=
        WithTop.coe_inj.mp (by rw [WithTop.coe_untop, hs₁])
      dsimp only [x11Val]
      rw [hu, ← hs₁, WithTop.untopD_coe, mul_div_cancel₀ _ sc.k₁_ne_zero]
      ring
    have hup : IsUpperEq sc op μ₁ μ₂ x11Val x21Val := by
      rw [isUpperEq_iff, mem_upperDomain_iff]
      refine ⟨⟨hx11_pos.le, hx21_pos.le, by linarith [hs1_pos, hs1_eq], by linarith [hs₂_pos]⟩,
        ?_, ?_⟩
      · rw [hs1_eq, hμ₁, sub_self, zero_mul]
      · rw [hsub', hμ₂, sub_self, zero_mul]
    have hlo := (isLowerEq_at_pos_pos_iff (sc := sc) (op := op) h₁ h₂ hx11_pos hx11_lt hx21_pos
      (by simpa only [x12SolE10_def] using hx21_lt)).mpr ⟨rfl, hmem, hfg⟩
    refine ⟨(isReducedEq_iff_isUpperEq_and_isLowerEq _).mpr
        ⟨hup, by simpa [x12SolE10_def] using hlo⟩,
      hx11_pos, hx21_pos, x12SolE10_pos h₁ hl1, hx21_pos.trans hmem.1, ?_, ?_⟩
    · simpa [hsub'] using hb.1
    · simpa [hsub'] using hb.2

/-- Uniqueness of `\mathcal{E}_{11}^{11}` when `x_2^m ≤ X_2^{1*}`. -/
theorem existsUnique_isReducedEq_E11_11_of_x2m_le (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1One op μ₁ m₁) (F11 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (hxm : x2m sc op s₂m (x12SolE10 sc op μ₁ m₁) ≤
      x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0)) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      0 < x11R x ∧ 0 < x21R x ∧ 0 < x12R x ∧ 0 < x22R x ∧
      op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x ≤ s₂m := by
  obtain ⟨hl1, hF⟩ := max_lt_iff.mp hmax
  rw [F11_def] at hF
  obtain ⟨hx21_pos, hx21_lt⟩ := E1i_x21_bounds (sc := sc) h₁
    (by rw [lambda21One_def]; exact lambda21_pos μ₂ s₂m op.D₁) hl1 hF
  obtain ⟨x22, hx22, huniq⟩ := lemH3_unique h₂ hx21_pos hx21_lt
    (by simpa [x21R_eqE11_11At, F11_def] using hxm)
  have hchar := fun (x : State4) ↦ E1i_11_state4_iff (sc := sc) (op := op)
    (l₂ := lambda21One op μ₂ s₂m) h₁ h₂
    (by rw [lambda21One_def]; exact lambda21_pos μ₂ s₂m op.D₁)
    (fun h ↦ let p := (lambda21_coe_eq_iff h₂).mp h; ⟨p.1.1, p.2⟩)
    (max_lt hl1 hF) (E01_11_branch_cond (op := op) h₂) x
  refine ⟨eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22, ?_, fun x hx ↦ ?_⟩
  · have hpt := (hchar (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22)).mpr
      (by simpa [F11_def] using ⟨x22, hx22.1, hx22.2, rfl⟩)
    exact ⟨hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2.1 rfl⟩
  · have hb2 : lambda21One op μ₂ s₂m = lambda22One op μ₂ s₂m →
        s₂m ≤ op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x := by
      intro h12
      have h21_ne := ((Fcurve_ne_top_iff sc op.s2In _ _).mp (ne_top_of_lt hF)).2
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp h21_ne
      have h21_lt := (lambda21_ne_top_iff h₂).mp h21_ne
      have hs1_le : lambda21One op μ₂ s₂m ≤ (s₂m : WithTop ℝ) :=
        lambda21_le_s2m h₂ op.D₁_pos h21_lt.2
      have hs1_ge : (s₂m : WithTop ℝ) ≤ lambda21One op μ₂ s₂m := by
        rw [h12, lambda22One_def]; exact s2m_le_lambda22 h₂ op.D₁_pos h21_lt.2
      have hs1 := le_antisymm hs1_le hs1_ge
      have hs_eq : s = s₂m := WithTop.coe_inj.mp (hs.trans hs1)
      have hpeak : op.D₁ = μ₂ s₂m := hs_eq ▸ ((lambda21_coe_eq_iff h₂).mp hs.symm).2.symm
      have hup := ((isReducedEq_iff_isUpperEq_and_isLowerEq x).mp hx.1).1
      rw [isUpperEq_iff] at hup
      have hμs := sub_eq_zero.mp ((mul_eq_zero.mp hup.2.2).resolve_right hx.2.2.1.ne')
      have hs_nn : 0 ≤ op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x := sub_nonneg.mpr hup.1.2.2.2
      by_contra hle
      have hne : op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x ≠ s₂m := by linarith
      exact (h₂.lt_peak_of_ne hs_nn hne).ne (hμs.trans hpeak)
    obtain ⟨y, hy_mem, hy_fg, hy_eq⟩ := (hchar x).mp ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
      hx.2.2.2.2.1, fun _ ↦ hx.2.2.2.2.2, hb2⟩
    rw [hy_eq, huniq y ⟨by simpa [F11_def] using hy_mem, by simpa [F11_def] using hy_fg⟩]
    rfl

/-- Uniqueness of 8D `\mathcal{F}_{11}^{11}` when `x_2^m ≤ X_2^{1*}`. -/
theorem existsUnique_isSerialEq_F11_11_of_x2m_le (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1One op μ₁ m₁) (F11 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (hxm : x2m sc op s₂m (x12SolE10 sc op μ₁ m₁) ≤
      x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0)) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      0 < x11 ξ ∧ 0 < x21 ξ ∧ 0 < x12 ξ ∧ 0 < x22 ξ ∧
      op.s2In + sc.k₂ * x11 ξ - sc.k₃ * x21 ξ ≤ s₂m :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E11_11_of_x2m_le h₁ h₂ hmax hxm)

/-- Generic odd multiplicity for `\mathcal{E}_{11}^{11}`. -/
theorem odd_ncard_isReducedEq_E11_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1One op μ₁ m₁) (F11 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (hsimple : ∀ x22 ∈ Ioo (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))
        ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃),
      f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 =
          g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0)) x22 →
        deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22 ≠
          deriv (g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22) :
    {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.Finite ∧
      Odd {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.ncard ∧
      ∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22 ∧
        jacobian4D sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) 3 3 < 0 := by
  obtain ⟨hl1, hF⟩ := max_lt_iff.mp hmax
  rw [F11_def] at hF
  obtain ⟨hx21_pos, hx21_lt⟩ := E1i_x21_bounds (sc := sc) h₁
    (by rw [lambda21One_def]; exact lambda21_pos μ₂ s₂m op.D₁) hl1 hF
  obtain ⟨hfin, hodd, x22, hmem, hfg, hder⟩ := lemH3_odd h₂ hx21_pos hx21_lt
    (by simpa [x21R_eqE11_11At, F11_def] using hsimple)
  have hset : {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} =
      {x22 ∈ Ioo ((sc.k₂ / (sc.k₁ * sc.k₃)) *
          (op.s1In - (Fcurve sc op.s2In (lambda1One op μ₁ m₁) (lambda21One op μ₂ s₂m)).untopD 0))
          ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃) |
        f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 =
          g2Fun op ((sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In -
            (Fcurve sc op.s2In (lambda1One op μ₁ m₁) (lambda21One op μ₂ s₂m)).untopD 0)) x22} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [isReducedEq_eqE11_11At_iff h₁ h₂, x21R_eqE11_11At, F11_def]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(F11_def sc op μ₁ μ₂ m₁ s₂m ▸ hmax), h⟩⟩
  have hx := (isReducedEq_eqE11_11At_iff (sc := sc) h₁ h₂).mpr
    ⟨hmax, by simpa [F11_def] using hmem, by simpa [F11_def] using hfg⟩
  refine ⟨hset ▸ hfin, hset ▸ hodd, x22, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, ?_⟩
  rw [jacobian4D_three_three_lt_zero_iff h₁ h₂ hx.1 hx.2.2.2.2]
  simpa [F11_def] using hder

/-- Uniqueness of `\mathcal{E}_{12}^{11}` when `x_2^m ≤ X_2^{1*}`. -/
theorem existsUnique_isReducedEq_E12_11_of_x2m_le (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1One op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (hxm : x2m sc op s₂m (x12SolE10 sc op μ₁ m₁) ≤
      x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m 0)) :
    ∃! x : State4, IsReducedEq sc op μ₁ μ₂ x ∧
      0 < x11R x ∧ 0 < x21R x ∧ 0 < x12R x ∧ 0 < x22R x ∧
      s₂m ≤ op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x := by
  obtain ⟨hl1, hF⟩ := max_lt_iff.mp hmax
  rw [F12_def] at hF
  obtain ⟨hx21_pos, hx21_lt⟩ := E1i_x21_bounds (sc := sc) h₁
    (by rw [lambda22One_def]; exact lambda22_pos h₂ op.D₁) hl1 hF
  obtain ⟨x22, hx22, huniq⟩ := lemH3_unique h₂ hx21_pos hx21_lt
    (by simpa [x21R_eqE12_11At, F12_def] using hxm)
  have hchar := fun (x : State4) ↦ E1i_11_state4_iff (sc := sc) (op := op)
    (l₂ := lambda22One op μ₂ s₂m) h₁ h₂
    (by rw [lambda22One_def]; exact lambda22_pos h₂ op.D₁)
    (fun h ↦ let p := (lambda22_coe_eq_iff h₂).mp h; ⟨h₂.s₂m_pos.trans_le p.1, p.2⟩)
    (max_lt hl1 hF) (E02_11_branch_cond (op := op) h₂) x
  refine ⟨eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22, ?_, fun x hx ↦ ?_⟩
  · have hpt := (hchar (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22)).mpr
      (by simpa [F12_def] using ⟨x22, hx22.1, hx22.2, rfl⟩)
    exact ⟨hpt.1, hpt.2.1, hpt.2.2.1, hpt.2.2.2.1, hpt.2.2.2.2.1, hpt.2.2.2.2.2.2 rfl⟩
  · have hb1 : lambda22One op μ₂ s₂m = lambda21One op μ₂ s₂m →
        op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x ≤ s₂m := by
      intro h21
      have h22_ne := ((Fcurve_ne_top_iff sc op.s2In _ _).mp (ne_top_of_lt hF)).2
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp h22_ne
      have h22_lt := (lambda22_ne_top_iff h₂).mp h22_ne
      have hs1_le : lambda22One op μ₂ s₂m ≤ (s₂m : WithTop ℝ) := by
        rw [h21, lambda21One_def]; exact lambda21_le_s2m h₂ op.D₁_pos h22_lt.2
      have hs1_ge : (s₂m : WithTop ℝ) ≤ lambda22One op μ₂ s₂m :=
        s2m_le_lambda22 h₂ op.D₁_pos h22_lt.2
      have hs1 := le_antisymm hs1_le hs1_ge
      have hs_eq : s = s₂m := WithTop.coe_inj.mp (hs.trans hs1)
      have hpeak : op.D₁ = μ₂ s₂m := hs_eq ▸ ((lambda22_coe_eq_iff h₂).mp hs.symm).2.symm
      have hup := ((isReducedEq_iff_isUpperEq_and_isLowerEq x).mp hx.1).1
      rw [isUpperEq_iff] at hup
      have hμs := sub_eq_zero.mp ((mul_eq_zero.mp hup.2.2).resolve_right hx.2.2.1.ne')
      have hs_nn : 0 ≤ op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x := sub_nonneg.mpr hup.1.2.2.2
      by_contra hle
      have hne : op.s2In + sc.k₂ * x11R x - sc.k₃ * x21R x ≠ s₂m := by linarith
      exact (h₂.lt_peak_of_ne hs_nn hne).ne (hμs.trans hpeak)
    obtain ⟨y, hy_mem, hy_fg, hy_eq⟩ := (hchar x).mp ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1,
      hx.2.2.2.2.1, hb1, fun _ ↦ hx.2.2.2.2.2⟩
    rw [hy_eq, huniq y ⟨by simpa [F12_def] using hy_mem, by simpa [F12_def] using hy_fg⟩]
    rfl

/-- Uniqueness of 8D `\mathcal{F}_{12}^{11}` when `x_2^m ≤ X_2^{1*}`. -/
theorem existsUnique_isSerialEq_F12_11_of_x2m_le (h₁ : IsMonoGrowth μ₁ m₁)
    (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1One op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (hxm : x2m sc op s₂m (x12SolE10 sc op μ₁ m₁) ≤
      x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m 0)) :
    ∃! ξ : State8, IsSerialEq sc op μ₁ μ₂ ξ ∧
      0 < x11 ξ ∧ 0 < x21 ξ ∧ 0 < x12 ξ ∧ 0 < x22 ξ ∧
      s₂m ≤ op.s2In + sc.k₂ * x11 ξ - sc.k₃ * x21 ξ :=
  existsUnique_serial_of_reduced (existsUnique_isReducedEq_E12_11_of_x2m_le h₁ h₂ hmax hxm)

/-- Generic odd multiplicity for `\mathcal{E}_{12}^{11}`. -/
theorem odd_ncard_isReducedEq_E12_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1One op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (hsimple : ∀ x22 ∈ Ioo (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m 0))
        ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃),
      f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 =
          g2Fun op (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m 0)) x22 →
        deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22 ≠
          deriv (g2Fun op (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22) :
    {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.Finite ∧
      Odd {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.ncard ∧
      ∃ x22 : ℝ, IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22 ∧
        jacobian4D sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) 3 3 < 0 := by
  obtain ⟨hl1, hF⟩ := max_lt_iff.mp hmax
  rw [F12_def] at hF
  obtain ⟨hx21_pos, hx21_lt⟩ := E1i_x21_bounds (sc := sc) h₁
    (by rw [lambda22One_def]; exact lambda22_pos h₂ op.D₁) hl1 hF
  obtain ⟨hfin, hodd, x22, hmem, hfg, hder⟩ := lemH3_odd h₂ hx21_pos hx21_lt
    (by simpa [x21R_eqE12_11At, F12_def] using hsimple)
  have hset : {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} =
      {x22 ∈ Ioo ((sc.k₂ / (sc.k₁ * sc.k₃)) *
          (op.s1In - (Fcurve sc op.s2In (lambda1One op μ₁ m₁) (lambda22One op μ₂ s₂m)).untopD 0))
          ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃) |
        f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 =
          g2Fun op ((sc.k₂ / (sc.k₁ * sc.k₃)) * (op.s1In -
            (Fcurve sc op.s2In (lambda1One op μ₁ m₁) (lambda22One op μ₂ s₂m)).untopD 0)) x22} := by
    ext y
    simp only [mem_ofPred_eq]
    rw [isReducedEq_eqE12_11At_iff h₁ h₂, x21R_eqE12_11At, F12_def]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(F12_def sc op μ₁ μ₂ m₁ s₂m ▸ hmax), h⟩⟩
  have hx := (isReducedEq_eqE12_11At_iff (sc := sc) h₁ h₂).mpr
    ⟨hmax, by simpa [F12_def] using hmem, by simpa [F12_def] using hfg⟩
  refine ⟨hset ▸ hfin, hset ▸ hodd, x22, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, ?_⟩
  rw [jacobian4D_three_three_lt_zero_iff h₁ h₂ hx.1 hx.2.2.2.2]
  simpa [F12_def] using hder

/-- Generic odd multiplicity for 8D `\mathcal{F}_{01}^{11}`. -/
theorem odd_ncard_isSerialEq_F01_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hsimple : ∀ x22 ∈ Ioo ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)
        ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃),
      f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃) x22 →
        deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22 ≠
          deriv (g2Fun op ((op.s2In - (lambda21One op μ₂ s₂m).untopD 0) / sc.k₃)) x22) :
    {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.Finite ∧
      Odd {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.ncard := by
  have h4 := odd_ncard_isReducedEq_E01_11 (sc := sc) h₁ h₂ hl12 hl21 hsimple
  have hset : {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21 (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12 (eqF01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} =
      {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE01_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} := by
    ext x22
    simp only [mem_ofPred_eq, eqF01_11At_def, ← isReducedEq_iff_isSerialEq_liftToOmega,
      x21_liftToOmega, x12_liftToOmega]
  rw [hset]
  exact ⟨h4.1, h4.2.1⟩

/-- Generic odd multiplicity for 8D `\mathcal{F}_{02}^{11}`. -/
theorem odd_ncard_isSerialEq_F02_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hl12 : lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ))
    (hl22 : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ))
    (hsimple : ∀ x22 ∈ Ioo ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)
        ((op.s2In + sc.k₂ * ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) / sc.k₃),
      f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁) x22 =
          g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃) x22 →
        deriv (f3Fun sc op μ₂ ((op.s1In - (lambda1Two op μ₁ m₁).untopD 0) / sc.k₁)) x22 ≠
          deriv (g2Fun op ((op.s2In - (lambda22One op μ₂ s₂m).untopD 0) / sc.k₃)) x22) :
    {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.Finite ∧
      Odd {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.ncard := by
  have h4 := odd_ncard_isReducedEq_E02_11 (sc := sc) h₁ h₂ hl12 hl22 hsimple
  have hset : {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21 (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12 (eqF02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} =
      {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE02_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} := by
    ext x22
    simp only [mem_ofPred_eq, eqF02_11At_def, ← isReducedEq_iff_isSerialEq_liftToOmega,
      x21_liftToOmega, x12_liftToOmega]
  rw [hset]
  exact ⟨h4.1, h4.2.1⟩

/-- Generic odd multiplicity for 8D `\mathcal{F}_{11}^{11}`. -/
theorem odd_ncard_isSerialEq_F11_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1One op μ₁ m₁) (F11 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (hsimple : ∀ x22 ∈ Ioo (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))
        ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃),
      f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 =
          g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0)) x22 →
        deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22 ≠
          deriv (g2Fun op (x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22) :
    {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.Finite ∧
      Odd {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.ncard := by
  have h4 := odd_ncard_isReducedEq_E11_11 (sc := sc) h₁ h₂ hmax hsimple
  have hset : {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12 (eqF11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} =
      {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE11_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} := by
    ext x22
    simp only [mem_ofPred_eq, eqF11_11At_def, ← isReducedEq_iff_isSerialEq_liftToOmega,
      x11_liftToOmega, x21_liftToOmega, x12_liftToOmega]
  rw [hset]
  exact ⟨h4.1, h4.2.1⟩

/-- Generic odd multiplicity for 8D `\mathcal{F}_{12}^{11}`. -/
theorem odd_ncard_isSerialEq_F12_11 (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    (hmax : max (lambda1One op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ))
    (hsimple : ∀ x22 ∈ Ioo (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m 0))
        ((op.s2In + sc.k₂ * x12SolE10 sc op μ₁ m₁) / sc.k₃),
      f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁) x22 =
          g2Fun op (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m 0)) x22 →
        deriv (f3Fun sc op μ₂ (x12SolE10 sc op μ₁ m₁)) x22 ≠
          deriv (g2Fun op (x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m 0))) x22) :
    {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.Finite ∧
      Odd {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x11 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x21 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
        0 < x12 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22}.ncard := by
  have h4 := odd_ncard_isReducedEq_E12_11 (sc := sc) h₁ h₂ hmax hsimple
  have hset : {x22 : ℝ | IsSerialEq sc op μ₁ μ₂ (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12 (eqF12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} =
      {x22 : ℝ | IsReducedEq sc op μ₁ μ₂ (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x11R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x21R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧
      0 < x12R (eqE12_11At sc op μ₁ μ₂ m₁ s₂m x22) ∧ 0 < x22} := by
    ext x22
    simp only [mem_ofPred_eq, eqF12_11At_def, ← isReducedEq_iff_isSerialEq_liftToOmega,
      x11_liftToOmega, x21_liftToOmega, x12_liftToOmega]
  rw [hset]
  exact ⟨h4.1, h4.2.1⟩

end CoexistenceMultiplicity

end Papers.arxiv_2408_04984

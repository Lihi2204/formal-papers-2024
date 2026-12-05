module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/licenses/by/4.0/, provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Paper URL:
   https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.KatoProjection
public import Papers.arxiv_2401_14689.EntanglementCoeffs
public import Papers.arxiv_2401_14689.InstabilityCriteria

import Mathlib.Analysis.Analytic.Constructions
import Papers.arxiv_2401_14689.UnperturbedSpectrum

/-!
# Analytic Big-O Combinators, `sesqFormBL`, and Default Gap Radius

Supporting analytical infrastructure for Section 5 of Berti–Maspero–Ventura (`arXiv:2401.14689`,
`PD7.tex`): explicit spectral-gap and separating radius `r₀ = 1/8`
at `p = 2`, public real-bilinear sesquilinear form `sesqFormBL`, and Banach-valued
`IsAnalyticBigO1` and `IsAnalyticBigO` combinators.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter Metric Set Topology
open scoped Topology

/-! ### 1. Separating and spectral gap radii at `p = 2` -/

theorem IsSpectralGapRadius.isSeparatingRadius {p : ℕ} (hp : 2 ≤ p) {r₀ : ℝ}
    (hr₀ : IsSpectralGapRadius p r₀) : IsSeparatingRadius p r₀ := by
  have hr₀' := (isSpectralGapRadius_def p r₀).1 hr₀
  refine (isSeparatingRadius_def p r₀).2 ⟨hr₀'.1, fun j σ ↦ ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_⟩⟩
  · rcases h with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    · simpa [omegaVal_kIdx_neg hp] using hr₀'.1
    · simpa [omegaVal_kPrimeIdx_pos hp] using hr₀'.1
  · linarith [hr₀'.1, hr₀'.2 j σ h1 h2]

/-- Explicit default contour radius `r₀ = 1/8` for `p = 2`. -/
def r0Default : ℝ := 1 / 8
theorem r0Default_def : r0Default = 1 / 8 := by rfl

theorem isSeparatingRadius_r0Default : IsSeparatingRadius 2 r0Default := by
  rw [r0Default_def]
  exact isSeparatingRadius_two (by norm_num) (by norm_num)

theorem isSpectralGapRadius_r0Default : IsSpectralGapRadius 2 r0Default := by
  have hs := (isSeparatingRadius_def 2 (1 / 4)).1
    (isSeparatingRadius_two (by norm_num) (by norm_num))
  refine (isSpectralGapRadius_def 2 r0Default).2
    ⟨by rw [r0Default_def]; norm_num, fun j σ h1 h2 ↦ ?_⟩
  rw [r0Default_def]
  linarith [(hs.2 j σ).2 h1 h2]

/-! ### 2. Public real-bilinear sesquilinear form `sesqFormBL` -/

/-- The sesquilinear form `(f, g) ↦ sesqForm f g` packaged as an `ℝ`-bilinear continuous map. -/
def sesqFormBL : XSpace →L[ℝ] XSpace →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ sesqForm f g
          map_add' := fun _ _ ↦ sesqForm_add_right _ _ _
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply, ← Complex.coe_smul, sesqForm_smul_right,
              Complex.star_def, Complex.conj_ofReal, smul_eq_mul] }
      map_add' := fun _ _ ↦ by ext x; exact sesqForm_add_left _ _ _
      map_smul' := fun r f ↦ by
        ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          ← Complex.coe_smul, sesqForm_smul_left, smul_eq_mul, RingHom.id_apply] }
    1 fun f g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul, sesqForm_def]
      exact (norm_inner_le_norm g f).trans_eq (mul_comm _ _)

@[simp] theorem sesqFormBL_apply (f g : XSpace) : sesqFormBL f g = sesqForm f g := by rfl

/-! ### 3. Extended Banach-valued `IsAnalyticBigO1` combinators -/

section BigO1Ext

theorem IsAnalyticBigO1.clm_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (T : E₁ →L[ℝ] E₂) {R : ℝ → E₁} {m : ℕ}
    (h : IsAnalyticBigO1 R m) : IsAnalyticBigO1 (fun ε ↦ T (R ε)) m := by
  rcases (IsAnalyticBigO1_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine (IsAnalyticBigO1_def _ _).2 ⟨(T.analyticAt _).comp ha, (‖T‖ + 1) * C, by positivity, ?_⟩
  filter_upwards [hbd] with ε hε
  calc ‖T (R ε)‖ ≤ ‖T‖ * ‖R ε‖ := T.le_opNorm _
    _ ≤ (‖T‖ + 1) * (C * |ε| ^ m) := by
      gcongr; linarith [norm_nonneg T]
    _ = (‖T‖ + 1) * C * |ε| ^ m := by ring

theorem IsAnalyticBigO1.clm_applyC {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedSpace ℂ E₁] [IsScalarTower ℝ ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedSpace ℂ E₂] [IsScalarTower ℝ ℂ E₂] (T : E₁ →L[ℂ] E₂) {R : ℝ → E₁} {m : ℕ}
    (h : IsAnalyticBigO1 R m) : IsAnalyticBigO1 (fun ε ↦ T (R ε)) m :=
  h.clm_apply (T.restrictScalars ℝ)

theorem IsAnalyticBigO1.complex_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ) {R : ℝ → E} {m : ℕ}
    (h : IsAnalyticBigO1 R m) : IsAnalyticBigO1 (fun ε ↦ c • R ε) m := by
  simpa using h.clm_applyC (c • ContinuousLinearMap.id ℂ E)

theorem IsAnalyticBigO1.sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {R : ι → ℝ → E} {m : ℕ} (h : ∀ x ∈ S, IsAnalyticBigO1 (R x) m) :
    IsAnalyticBigO1 (fun ε ↦ ∑ x ∈ S, R x ε) m := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsAnalyticBigO1.zero (E := E) m
  | insert a S ha ih =>
    have ha1 := h a (Finset.mem_insert_self _ _)
    have ih1 := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    simpa [Finset.sum_insert ha] using ha1.add ih1

theorem IsAnalyticBigO1.pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (v : E) : IsAnalyticBigO1 (fun ε : ℝ ↦ (ε ^ m) • v) m := by
  refine (IsAnalyticBigO1_def _ _).2
    ⟨(analyticAt_id.pow m).smul analyticAt_const, ‖v‖ + 1, by positivity, .of_forall fun ε ↦ ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg v]) (pow_nonneg (abs_nonneg ε) m)

theorem IsAnalyticBigO1.of_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : AnalyticAt ℝ f 0) : IsAnalyticBigO1 f 0 := by
  refine (IsAnalyticBigO1_def _ _).2 ⟨hf, ‖f 0‖ + 1, by positivity, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hf.continuousAt.tendsto 1 one_pos] with ε hε
  rw [dist_eq_norm] at hε
  rw [pow_zero, mul_one]
  linarith [norm_sub_norm_le (f ε) (f 0)]

theorem IsAnalyticBigO1.bilinear {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {R₁ : ℝ → E₁} {R₂ : ℝ → E₂} {m₁ m₂ : ℕ}
    (h₁ : IsAnalyticBigO1 R₁ m₁) (h₂ : IsAnalyticBigO1 R₂ m₂) :
    IsAnalyticBigO1 (fun ε ↦ B (R₁ ε) (R₂ ε)) (m₁ + m₂) := by
  rcases (IsAnalyticBigO1_def _ _).1 h₁ with ⟨ha₁, C₁, hC₁, hb₁⟩
  rcases (IsAnalyticBigO1_def _ _).1 h₂ with ⟨ha₂, C₂, hC₂, hb₂⟩
  refine (IsAnalyticBigO1_def _ _).2
    ⟨(B.analyticAt_bilinear _).comp₂ ha₁ ha₂, (‖B‖ + 1) * C₁ * C₂, by positivity, ?_⟩
  filter_upwards [hb₁, hb₂] with ε h1 h2
  have hB0 : ‖B‖ ≤ ‖B‖ + 1 := by linarith
  calc ‖B (R₁ ε) (R₂ ε)‖ ≤ ‖B‖ * ‖R₁ ε‖ * ‖R₂ ε‖ := B.le_opNorm₂ _ _
    _ ≤ (‖B‖ + 1) * ‖R₁ ε‖ * ‖R₂ ε‖ := by gcongr
    _ ≤ (‖B‖ + 1) * (C₁ * |ε| ^ m₁) * (C₂ * |ε| ^ m₂) := by gcongr
    _ = (‖B‖ + 1) * C₁ * C₂ * |ε| ^ (m₁ + m₂) := by rw [pow_add]; ring

theorem IsAnalyticBigO1.bilinear_left {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : ℝ → E₁} {g : ℝ → E₂} {m : ℕ}
    (hf : AnalyticAt ℝ f 0) (hg : IsAnalyticBigO1 g m) :
    IsAnalyticBigO1 (fun ε ↦ B (f ε) (g ε)) m := by
  simpa only [zero_add] using IsAnalyticBigO1.bilinear B (IsAnalyticBigO1.of_analyticAt hf) hg

theorem IsAnalyticBigO1.bilinear_right {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : ℝ → E₁} {g : ℝ → E₂} {m : ℕ}
    (hf : IsAnalyticBigO1 f m) (hg : AnalyticAt ℝ g 0) :
    IsAnalyticBigO1 (fun ε ↦ B (f ε) (g ε)) m := by
  simpa only [add_zero] using IsAnalyticBigO1.bilinear B hf (IsAnalyticBigO1.of_analyticAt hg)

theorem IsAnalyticBigO1.of_analyticAt_sub_taylor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    IsAnalyticBigO1
      (fun ε ↦ f ε - ∑ i ∈ Finset.range n, (ε ^ i / i.factorial) • iteratedDeriv i f 0) n := by
  obtain ⟨F, hFa, hF⟩ := hf.exists_eventuallyEq_sum_add_pow_mul n
  have hpow : IsAnalyticBigO1 (fun ε ↦ ε ^ n • F ε) n := by
    have haF0 := IsAnalyticBigO1.of_analyticAt hFa
    rcases (IsAnalyticBigO1_def _ _).1 haF0 with ⟨_, C, hC, hbd⟩
    refine (IsAnalyticBigO1_def _ _).2 ⟨(analyticAt_id.pow n).smul hFa, C, hC, ?_⟩
    filter_upwards [hbd] with ε hε
    rw [pow_zero, mul_one] at hε
    rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm (|ε| ^ n)]
    exact mul_le_mul_of_nonneg_right hε (pow_nonneg (abs_nonneg ε) n)
  refine hpow.congr ?_
  filter_upwards [hF] with ε hε
  rw [hε]
  exact (add_sub_cancel_left _ _).symm

end BigO1Ext

/-! ### 4. Extended Banach-valued `IsAnalyticBigO` combinators -/

/-- Product list of monomial degree pairs for bilinear products of `IsAnalyticBigO` remainders. -/
def prodMonomials (M₁ M₂ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (M₁ ×ˢ M₂).map fun q ↦ (q.1.1 + q.2.1, q.1.2 + q.2.2)

theorem prodMonomials_def (M₁ M₂ : List (ℕ × ℕ)) :
    prodMonomials M₁ M₂ = (M₁ ×ˢ M₂).map fun q ↦ (q.1.1 + q.2.1, q.1.2 + q.2.2) := by rfl

section BigO2Ext

/-- Sum of monomial magnitudes over a list of degree pairs `(m, n)`. -/
def monoSum (M : List (ℕ × ℕ)) (p : ℝ × ℝ) : ℝ :=
  (M.map fun mn ↦ |p.1| ^ mn.1 * |p.2| ^ mn.2).sum

theorem monoSum_def (M : List (ℕ × ℕ)) (p : ℝ × ℝ) :
    monoSum M p = (M.map fun mn ↦ |p.1| ^ mn.1 * |p.2| ^ mn.2).sum := by rfl

theorem monoSum_nonneg (M : List (ℕ × ℕ)) (p : ℝ × ℝ) : 0 ≤ monoSum M p :=
  List.sum_nonneg fun _ hx ↦ by
    obtain ⟨mn, _, rfl⟩ := List.mem_map.1 hx
    positivity

private lemma monoSum_le_mono {M₁ M₂ : List (ℕ × ℕ)}
    (hM : ∀ mn ∈ M₁, ∃ mn' ∈ M₂, mn'.1 ≤ mn.1 ∧ mn'.2 ≤ mn.2)
    {p : ℝ × ℝ} (hp1 : |p.1| ≤ 1) (hp2 : |p.2| ≤ 1) :
    monoSum M₁ p ≤ (M₁.length : ℝ) * monoSum M₂ p := by
  have hmem : ∀ mn ∈ M₁, |p.1| ^ mn.1 * |p.2| ^ mn.2 ≤ monoSum M₂ p := by
    intro mn hmn
    obtain ⟨mn', hmn', h1, h2⟩ := hM mn hmn
    have hle : |p.1| ^ mn.1 * |p.2| ^ mn.2 ≤ |p.1| ^ mn'.1 * |p.2| ^ mn'.2 :=
      mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) hp1 h1)
        (pow_le_pow_of_le_one (abs_nonneg _) hp2 h2) (by positivity) (by positivity)
    exact hle.trans (List.single_le_sum (fun _ hx ↦ by
      obtain ⟨q, _, rfl⟩ := List.mem_map.1 hx; positivity) _ (List.mem_map.2 ⟨mn', hmn', rfl⟩))
  induction M₁ with
  | nil => simp [monoSum_def]
  | cons a L ih =>
    simp only [monoSum_def, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul] at ih ⊢
    simp only [← monoSum_def] at ih ⊢
    rw [add_comm ((L.length : ℝ) * monoSum M₂ p)]
    exact add_le_add (hmem a List.mem_cons_self)
      (ih (fun mn hmn ↦ hM mn (List.mem_cons_of_mem _ hmn))
        (fun mn hmn ↦ hmem mn (List.mem_cons_of_mem _ hmn)))

private lemma monoSum_prodMonomials (M₁ M₂ : List (ℕ × ℕ)) (p : ℝ × ℝ) :
    monoSum (prodMonomials M₁ M₂) p = monoSum M₁ p * monoSum M₂ p := by
  induction M₁ with
  | nil => simp [monoSum_def, prodMonomials, List.nil_product]
  | cons a L ih =>
    have hmap : prodMonomials (a :: L) M₂ =
        (M₂.map fun b ↦ (a.1 + b.1, a.2 + b.2)) ++ prodMonomials L M₂ := by
      simp [prodMonomials, List.product_cons]
    have hhead : monoSum (M₂.map fun b ↦ (a.1 + b.1, a.2 + b.2)) p =
        (|p.1| ^ a.1 * |p.2| ^ a.2) * monoSum M₂ p := by
      clear ih hmap
      induction M₂ with
      | nil => simp [monoSum_def]
      | cons b L₂ ih₂ =>
        simp only [monoSum_def, List.map_cons, List.sum_cons] at ih₂ ⊢
        rw [ih₂, pow_add, pow_add]; ring
    simp only [monoSum_def, hmap, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      at hhead ih ⊢
    rw [hhead, ih, add_mul]

theorem IsAnalyticBigO.zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : List (ℕ × ℕ)) : IsAnalyticBigO (fun _ : ℝ × ℝ ↦ (0 : E)) M := by
  refine (IsAnalyticBigO_def _ _).2 ⟨analyticAt_const, 1, one_pos, .of_forall fun p ↦ ?_⟩
  have h := monoSum_nonneg M p
  rw [monoSum_def] at h
  simpa using h

theorem IsAnalyticBigO.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ)
    {R : ℝ × ℝ → E} {M : List (ℕ × ℕ)} (h : IsAnalyticBigO R M) :
    IsAnalyticBigO (fun p ↦ c • R p) M := by
  rcases (IsAnalyticBigO_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine (IsAnalyticBigO_def _ _).2 ⟨analyticAt_const.smul ha, (|c| + 1) * C, by positivity, ?_⟩
  filter_upwards [hbd] with p hp
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (by linarith [abs_nonneg c]) hp (norm_nonneg _) (by positivity)

theorem IsAnalyticBigO.clm_apply {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (T : E₁ →L[ℝ] E₂) {R : ℝ × ℝ → E₁}
    {M : List (ℕ × ℕ)} (h : IsAnalyticBigO R M) : IsAnalyticBigO (fun p ↦ T (R p)) M := by
  rcases (IsAnalyticBigO_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine (IsAnalyticBigO_def _ _).2 ⟨(T.analyticAt _).comp ha, (‖T‖ + 1) * C, by positivity, ?_⟩
  filter_upwards [hbd] with p hp
  rw [← monoSum_def] at hp ⊢
  calc ‖T (R p)‖ ≤ ‖T‖ * ‖R p‖ := T.le_opNorm _
    _ ≤ (‖T‖ + 1) * (C * monoSum M p) := by
      gcongr; linarith [norm_nonneg T]
    _ = (‖T‖ + 1) * C * monoSum M p := by ring

theorem IsAnalyticBigO.clm_applyC {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedSpace ℂ E₁] [IsScalarTower ℝ ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedSpace ℂ E₂] [IsScalarTower ℝ ℂ E₂] (T : E₁ →L[ℂ] E₂) {R : ℝ × ℝ → E₁}
    {M : List (ℕ × ℕ)} (h : IsAnalyticBigO R M) : IsAnalyticBigO (fun p ↦ T (R p)) M :=
  h.clm_apply (T.restrictScalars ℝ)

theorem IsAnalyticBigO.complex_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] (c : ℂ) {R : ℝ × ℝ → E} {M : List (ℕ × ℕ)}
    (h : IsAnalyticBigO R M) : IsAnalyticBigO (fun p ↦ c • R p) M := by
  simpa using h.clm_applyC (c • ContinuousLinearMap.id ℂ E)

theorem IsAnalyticBigO.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ × ℝ → E}
    {M : List (ℕ × ℕ)} (h : IsAnalyticBigO R M) : IsAnalyticBigO (fun p ↦ -R p) M := by
  simpa only [neg_one_smul] using h.smul (-1)

theorem IsAnalyticBigO.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R₁ R₂ : ℝ × ℝ → E} {M : List (ℕ × ℕ)} (h₁ : IsAnalyticBigO R₁ M)
    (h₂ : IsAnalyticBigO R₂ M) : IsAnalyticBigO (fun p ↦ R₁ p - R₂ p) M := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsAnalyticBigO.sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {R : ι → ℝ × ℝ → E} {M : List (ℕ × ℕ)} (h : ∀ x ∈ S, IsAnalyticBigO (R x) M) :
    IsAnalyticBigO (fun p ↦ ∑ x ∈ S, R x p) M := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsAnalyticBigO.zero (E := E) M
  | insert a S ha ih =>
    have ha1 := h a (Finset.mem_insert_self _ _)
    have ih1 := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    simpa [Finset.sum_insert ha] using ha1.add ih1

theorem exists_antidiagonal_le_of_le_add {d m n : ℕ} (h : d ≤ m + n) :
    ∃ ij ∈ Finset.antidiagonal d, ij.1 ≤ m ∧ ij.2 ≤ n := by
  refine ⟨(min d m, d - min d m), Finset.mem_antidiagonal.2 (by omega), min_le_right _ _,
    by omega⟩

theorem IsAnalyticBigO.mono_monomial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ × ℝ → E} {M₁ M₂ : List (ℕ × ℕ)}
    (hM : ∀ mn ∈ M₁, ∃ mn' ∈ M₂, mn'.1 ≤ mn.1 ∧ mn'.2 ≤ mn.2) (h : IsAnalyticBigO R M₁) :
    IsAnalyticBigO R M₂ := by
  rcases (IsAnalyticBigO_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine (IsAnalyticBigO_def _ _).2 ⟨ha, C * ((M₁.length : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [hbd, Metric.ball_mem_nhds (0 : ℝ × ℝ) one_pos] with p hp hball
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hball
  have hp1 : |p.1| ≤ 1 := (le_max_left _ _).trans hball.le
  have hp2 : |p.2| ≤ 1 := (le_max_right _ _).trans hball.le
  have hsum := monoSum_le_mono hM hp1 hp2
  have hm2 : 0 ≤ monoSum M₂ p := monoSum_nonneg M₂ p
  rw [← monoSum_def] at hp ⊢
  calc ‖R p‖ ≤ C * monoSum M₁ p := hp
    _ ≤ C * ((M₁.length : ℝ) * monoSum M₂ p) := by gcongr
    _ ≤ C * (((M₁.length : ℝ) + 1) * monoSum M₂ p) := by gcongr; linarith
    _ = C * ((M₁.length : ℝ) + 1) * monoSum M₂ p := by ring

theorem IsAnalyticBigO.mono_deg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ × ℝ → E} {M : List (ℕ × ℕ)} {d : ℕ} (hM : ∀ mn ∈ M, d ≤ mn.1 + mn.2)
    (h : IsAnalyticBigO R M) : IsAnalyticBigO R (Finset.antidiagonal d).toList := by
  refine h.mono_monomial fun mn hmn ↦ ?_
  obtain ⟨ij, hij, h1, h2⟩ := exists_antidiagonal_le_of_le_add (hM mn hmn)
  exact ⟨ij, Finset.mem_toList.2 hij, h1, h2⟩

theorem IsAnalyticBigO.of_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : AnalyticAt ℝ f 0) : IsAnalyticBigO f [(0, 0)] := by
  refine (IsAnalyticBigO_def _ _).2 ⟨hf, ‖f 0‖ + 1, by positivity, ?_⟩
  filter_upwards [Metric.tendsto_nhds.1 hf.continuousAt.tendsto 1 one_pos] with p hp
  rw [dist_eq_norm] at hp
  simpa using show ‖f p‖ ≤ ‖f 0‖ + 1 by linarith [norm_sub_norm_le (f p) (f 0)]

theorem IsAnalyticBigO.monomial (m n : ℕ) :
    IsAnalyticBigO (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ n) [(m, n)] := by
  refine (IsAnalyticBigO_def _ _).2
    ⟨(analyticAt_fst.pow m).mul (analyticAt_snd.pow n), 1, one_pos, .of_forall fun p ↦ ?_⟩
  simp

theorem IsAnalyticBigO.monomial_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m n : ℕ) (v : E) : IsAnalyticBigO (fun p : ℝ × ℝ ↦ (p.1 ^ m * p.2 ^ n) • v) [(m, n)] := by
  refine (IsAnalyticBigO_def _ _).2 ⟨((analyticAt_fst.pow m).mul (analyticAt_snd.pow n)).smul
    analyticAt_const, ‖v‖ + 1, by positivity, .of_forall fun p ↦ ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_pow]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg v]) (by positivity)

theorem IsAnalyticBigO.bilinear {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {R₁ : ℝ × ℝ → E₁} {R₂ : ℝ × ℝ → E₂} {M₁ M₂ : List (ℕ × ℕ)}
    (h₁ : IsAnalyticBigO R₁ M₁) (h₂ : IsAnalyticBigO R₂ M₂) :
    IsAnalyticBigO (fun p ↦ B (R₁ p) (R₂ p)) (prodMonomials M₁ M₂) := by
  rcases (IsAnalyticBigO_def _ _).1 h₁ with ⟨ha₁, C₁, hC₁, hb₁⟩
  rcases (IsAnalyticBigO_def _ _).1 h₂ with ⟨ha₂, C₂, hC₂, hb₂⟩
  refine (IsAnalyticBigO_def _ _).2
    ⟨(B.analyticAt_bilinear _).comp₂ ha₁ ha₂, (‖B‖ + 1) * C₁ * C₂, by positivity, ?_⟩
  filter_upwards [hb₁, hb₂] with p h1 h2
  rw [← monoSum_def] at h1 h2 ⊢
  rw [monoSum_prodMonomials]
  have hB0 : ‖B‖ ≤ ‖B‖ + 1 := by linarith
  have hm1 : 0 ≤ monoSum M₁ p := monoSum_nonneg M₁ p
  have hm2 : 0 ≤ monoSum M₂ p := monoSum_nonneg M₂ p
  calc ‖B (R₁ p) (R₂ p)‖ ≤ ‖B‖ * ‖R₁ p‖ * ‖R₂ p‖ := B.le_opNorm₂ _ _
    _ ≤ (‖B‖ + 1) * ‖R₁ p‖ * ‖R₂ p‖ := by gcongr
    _ ≤ (‖B‖ + 1) * (C₁ * monoSum M₁ p) * (C₂ * monoSum M₂ p) := by gcongr
    _ = (‖B‖ + 1) * C₁ * C₂ * (monoSum M₁ p * monoSum M₂ p) := by ring

theorem IsAnalyticBigO.bilinear_left {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : ℝ × ℝ → E₁} {g : ℝ × ℝ → E₂}
    {M : List (ℕ × ℕ)} (hf : AnalyticAt ℝ f 0) (hg : IsAnalyticBigO g M) :
    IsAnalyticBigO (fun p ↦ B (f p) (g p)) M := by
  refine (IsAnalyticBigO.bilinear B (IsAnalyticBigO.of_analyticAt hf) hg).mono_monomial ?_
  intro mn hmn
  simp only [prodMonomials, List.mem_map, List.mem_product, List.mem_singleton, Prod.exists] at hmn
  rcases hmn with ⟨a, b, c, d, ⟨⟨rfl, rfl⟩, hcd⟩, rfl⟩
  exact ⟨(c, d), hcd, by omega, by omega⟩

theorem IsAnalyticBigO.bilinear_right {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃]
    [NormedSpace ℝ E₃] (B : E₁ →L[ℝ] E₂ →L[ℝ] E₃) {f : ℝ × ℝ → E₁} {g : ℝ × ℝ → E₂}
    {M : List (ℕ × ℕ)} (hf : IsAnalyticBigO f M) (hg : AnalyticAt ℝ g 0) :
    IsAnalyticBigO (fun p ↦ B (f p) (g p)) M := by
  refine (IsAnalyticBigO.bilinear B hf (IsAnalyticBigO.of_analyticAt hg)).mono_monomial ?_
  intro mn hmn
  simp only [prodMonomials, List.mem_map, List.mem_product, List.mem_singleton, Prod.exists] at hmn
  rcases hmn with ⟨a, b, c, d, ⟨hab, ⟨rfl, rfl⟩⟩, rfl⟩
  exact ⟨(a, b), hab, by omega, by omega⟩

private def compCBL (E₁ E₂ E₃ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [NormedSpace ℝ E₃]
    [IsScalarTower ℝ ℂ E₂] [IsScalarTower ℝ ℂ E₃] :
    (E₂ →L[ℂ] E₃) →L[ℝ] (E₁ →L[ℂ] E₂) →L[ℝ] (E₁ →L[ℂ] E₃) :=
  LinearMap.mkContinuous₂
    { toFun := fun F ↦
        { toFun := fun G ↦ F.comp G
          map_add' := fun _ _ ↦ ContinuousLinearMap.comp_add _ _ _
          map_smul' := fun r G ↦ ContinuousLinearMap.ext fun x ↦ by simp }
      map_add' := fun _ _ ↦ by ext x; simp
      map_smul' := fun r F ↦ by ext x; simp [RingHom.id_apply] }
    1 fun F G ↦ by simpa using ContinuousLinearMap.opNorm_comp_le F G

theorem IsAnalyticBigO.clm_comp {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [NormedSpace ℝ E₃]
    [IsScalarTower ℝ ℂ E₂] [IsScalarTower ℝ ℂ E₃] {F : ℝ × ℝ → E₂ →L[ℂ] E₃}
    {G : ℝ × ℝ → E₁ →L[ℂ] E₂} {M₁ M₂ : List (ℕ × ℕ)} (hF : IsAnalyticBigO F M₁)
    (hG : IsAnalyticBigO G M₂) :
    IsAnalyticBigO (fun p ↦ (F p).comp (G p)) (prodMonomials M₁ M₂) :=
  IsAnalyticBigO.bilinear (compCBL E₁ E₂ E₃) hF hG

theorem IsAnalyticBigO.clm_comp_left {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [NormedSpace ℝ E₃]
    [IsScalarTower ℝ ℂ E₂] [IsScalarTower ℝ ℂ E₃] {F : ℝ × ℝ → E₂ →L[ℂ] E₃}
    {G : ℝ × ℝ → E₁ →L[ℂ] E₂} {M : List (ℕ × ℕ)} (hF : AnalyticAt ℝ F 0)
    (hG : IsAnalyticBigO G M) : IsAnalyticBigO (fun p ↦ (F p).comp (G p)) M := by
  refine (IsAnalyticBigO.clm_comp (IsAnalyticBigO.of_analyticAt hF) hG).mono_monomial ?_
  intro mn hmn
  simp only [prodMonomials, List.mem_map, List.mem_product, List.mem_singleton, Prod.exists] at hmn
  rcases hmn with ⟨a, b, c, d, ⟨⟨rfl, rfl⟩, hcd⟩, rfl⟩
  exact ⟨(c, d), hcd, by omega, by omega⟩

theorem IsAnalyticBigO.clm_comp_right {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [NormedSpace ℝ E₃]
    [IsScalarTower ℝ ℂ E₂] [IsScalarTower ℝ ℂ E₃]
    {F : ℝ × ℝ → E₂ →L[ℂ] E₃} {G : ℝ × ℝ → E₁ →L[ℂ] E₂} {M : List (ℕ × ℕ)}
    (hF : IsAnalyticBigO F M) (hG : AnalyticAt ℝ G 0) :
    IsAnalyticBigO (fun p ↦ (F p).comp (G p)) M := by
  refine (IsAnalyticBigO.clm_comp hF (IsAnalyticBigO.of_analyticAt hG)).mono_monomial ?_
  intro mn hmn
  simp only [prodMonomials, List.mem_map, List.mem_product, List.mem_singleton, Prod.exists] at hmn
  rcases hmn with ⟨a, b, c, d, ⟨hab, ⟨rfl, rfl⟩⟩, rfl⟩
  exact ⟨(a, b), hab, by omega, by omega⟩

theorem IsAnalyticBigO.clm_apply_fun {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {F : ℝ × ℝ → E₁ →L[ℝ] E₂} {g : ℝ × ℝ → E₁}
    {M₁ M₂ : List (ℕ × ℕ)} (hF : IsAnalyticBigO F M₁) (hg : IsAnalyticBigO g M₂) :
    IsAnalyticBigO (fun p ↦ F p (g p)) (prodMonomials M₁ M₂) :=
  IsAnalyticBigO.bilinear (ContinuousLinearMap.id ℝ (E₁ →L[ℝ] E₂)) hF hg

theorem IsAnalyticBigO.clm_apply_left {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {F : ℝ × ℝ → E₁ →L[ℝ] E₂} {g : ℝ × ℝ → E₁}
    {M : List (ℕ × ℕ)} (hF : AnalyticAt ℝ F 0) (hg : IsAnalyticBigO g M) :
    IsAnalyticBigO (fun p ↦ F p (g p)) M :=
  IsAnalyticBigO.bilinear_left (ContinuousLinearMap.id ℝ (E₁ →L[ℝ] E₂)) hF hg

theorem IsAnalyticBigO.clm_apply_right {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {F : ℝ × ℝ → E₁ →L[ℝ] E₂} {g : ℝ × ℝ → E₁}
    {M : List (ℕ × ℕ)} (hF : IsAnalyticBigO F M) (hg : AnalyticAt ℝ g 0) :
    IsAnalyticBigO (fun p ↦ F p (g p)) M :=
  IsAnalyticBigO.bilinear_right (ContinuousLinearMap.id ℝ (E₁ →L[ℝ] E₂)) hF hg

theorem IsAnalyticBigO.sesqForm {f g : ℝ × ℝ → XSpace} {M₁ M₂ : List (ℕ × ℕ)}
    (hf : IsAnalyticBigO f M₁) (hg : IsAnalyticBigO g M₂) :
    IsAnalyticBigO (fun p ↦ Papers.arxiv_2401_14689.sesqForm (f p) (g p))
      (prodMonomials M₁ M₂) := by
  simpa using IsAnalyticBigO.bilinear sesqFormBL hf hg

theorem IsAnalyticBigO.sesqForm_left {f g : ℝ × ℝ → XSpace} {M : List (ℕ × ℕ)}
    (hf : IsAnalyticBigO f M) (hg : AnalyticAt ℝ g 0) :
    IsAnalyticBigO (fun p ↦ Papers.arxiv_2401_14689.sesqForm (f p) (g p)) M := by
  simpa using IsAnalyticBigO.bilinear_right sesqFormBL hf hg

theorem IsAnalyticBigO.sesqForm_right {f g : ℝ × ℝ → XSpace} {M : List (ℕ × ℕ)}
    (hf : AnalyticAt ℝ f 0) (hg : IsAnalyticBigO g M) :
    IsAnalyticBigO (fun p ↦ Papers.arxiv_2401_14689.sesqForm (f p) (g p)) M := by
  simpa using IsAnalyticBigO.bilinear_left sesqFormBL hf hg

theorem IsAnalyticBigO.re {R : ℝ × ℝ → ℂ} {M : List (ℕ × ℕ)} (h : IsAnalyticBigO R M) :
    IsAnalyticBigO (fun p ↦ (R p).re) M := by
  simpa using h.clm_apply Complex.reCLM

theorem IsAnalyticBigO.ofReal {R : ℝ × ℝ → ℝ} {M : List (ℕ × ℕ)} (h : IsAnalyticBigO R M) :
    IsAnalyticBigO (fun p ↦ (R p : ℂ)) M := by
  simpa using h.clm_apply Complex.ofRealCLM

theorem IsAnalyticBigO.mul_complex {R₁ R₂ : ℝ × ℝ → ℂ} {M₁ M₂ : List (ℕ × ℕ)}
    (h₁ : IsAnalyticBigO R₁ M₁) (h₂ : IsAnalyticBigO R₂ M₂) :
    IsAnalyticBigO (fun p ↦ R₁ p * R₂ p) (prodMonomials M₁ M₂) := by
  simpa using IsAnalyticBigO.bilinear ((ContinuousLinearMap.mul ℝ ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℂ) h₁ h₂

theorem IsAnalyticBigO.of_isAnalyticBigO1_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ → E} {m : ℕ} (h : IsAnalyticBigO1 R m) :
    IsAnalyticBigO (fun p : ℝ × ℝ ↦ R p.1) [(m, 0)] := by
  rcases (IsAnalyticBigO1_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine (IsAnalyticBigO_def _ _).2 ⟨ha.comp_of_eq analyticAt_fst rfl, C, hC, ?_⟩
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually hbd] with p hp
  simpa using hp

theorem IsAnalyticBigO.of_isAnalyticBigO1_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ → E} {m : ℕ} (h : IsAnalyticBigO1 R m) :
    IsAnalyticBigO (fun p : ℝ × ℝ ↦ R p.2) [(0, m)] := by
  rcases (IsAnalyticBigO1_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine (IsAnalyticBigO_def _ _).2 ⟨ha.comp_of_eq analyticAt_snd rfl, C, hC, ?_⟩
  filter_upwards [continuous_snd.continuousAt.tendsto.eventually hbd] with p hp
  simpa using hp

theorem IsAnalyticBigO.comp_fst_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ × ℝ → E} {M : List (ℕ × ℕ)} {m : ℕ} (h : IsAnalyticBigO R M)
    (hM : ∀ mn ∈ M, mn.2 = 0 → m ≤ mn.1) : IsAnalyticBigO1 (fun δ ↦ R (δ, 0)) m := by
  rcases (IsAnalyticBigO_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine (IsAnalyticBigO1_def _ _).2 ⟨ha.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,
    C * ((M.length : ℝ) + 1), by positivity, ?_⟩
  have ht : Tendsto (fun δ : ℝ ↦ (δ, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  filter_upwards [ht.eventually hbd, Metric.ball_mem_nhds (0 : ℝ) one_pos] with δ hδ hball
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
  have hterm : ∀ mn ∈ M, |δ| ^ mn.1 * |(0 : ℝ)| ^ mn.2 ≤ |δ| ^ m := by
    intro mn hmn
    rcases eq_or_ne mn.2 0 with hz | hnz
    · rw [hz, pow_zero, mul_one]
      exact pow_le_pow_of_le_one (abs_nonneg _) hball.le (hM mn hmn hz)
    · rw [abs_zero, zero_pow hnz, mul_zero]; positivity
  have hsum : monoSum M (δ, 0) ≤ ((M.length : ℝ) + 1) * |δ| ^ m := by
    have h1 : monoSum M (δ, 0) ≤ (M.length : ℝ) * |δ| ^ m := by
      clear hδ ha hbd h
      induction M with
      | nil => simp [monoSum_def]
      | cons a L ih =>
        simp only [monoSum_def, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
          Nat.cast_one, add_mul, one_mul] at ih ⊢
        rw [add_comm ((L.length : ℝ) * |δ| ^ m)]
        exact add_le_add (hterm a List.mem_cons_self)
          (ih (fun mn hmn hz ↦ hM mn (List.mem_cons_of_mem _ hmn) hz)
            (fun mn hmn ↦ hterm mn (List.mem_cons_of_mem _ hmn)))
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  change ‖R (δ, 0)‖ ≤ C * monoSum M (δ, 0) at hδ
  exact hδ.trans ((mul_le_mul_of_nonneg_left hsum hC.le).trans_eq (by ring))

end BigO2Ext

end Papers.arxiv_2401_14689

end

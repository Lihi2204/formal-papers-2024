module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, Julio D. Rossi, "Game
   theoretical asymptotic mean value properties for non-homogeneous p-Laplace problems",
   arXiv:2412.19410, https://arxiv.org/abs/2412.19410, DOI:
   https://doi.org/10.1007/s00526-025-03181-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import «Papers».arxiv_2412_19410.AsymptoticExpansion
public import «Papers».arxiv_2412_19410.DPPBarrier
public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.ViscosityComparison
public import PaperLib.Topology.Semicontinuity.HalfRelaxedLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # DPP Convergence to the Inhomogeneous `p`-Laplace Problem (`arXiv:2412.19410v1`)

Section 4.3 (`main.tex` L1528–1692) and Theorem 2.4 (`thm:DPPexsandconv`, `main.tex` L733–749) of
del Teso and Rossi (`arXiv:2412.19410v1`): monotonicity and constant-shift invariance of the DPP
scheme (`lem:prop-scheme`, Lemma 4.6), Barles–Souganidis half-relaxed semilimit sub- and
supersolution verification, and uniform convergence on $\overline{\Omega}$ as $\varepsilon \to 0^+$
for both $\overline{\mathcal{A}}_\varepsilon$ and $\underline{\mathcal{A}}_\varepsilon$ under
standard Lean axioms. -/

public section

noncomputable section

namespace Papers.arxiv_2412_19410

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE Viscosity
open scoped ContDiff Gradient InnerProductSpace Topology

local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "AvgFam " d:max => ℝ → (Euc d → ℝ) → (Euc d → ℝ) → Euc d → ℝ
local notation "bvol(" x ", " r ")" => volume.restrict (ball x r)
local notation "gball(" d ", " p ", " x ", " r ")" => ball x (gammaParam d p * r)
local notation "rPos(" p ", " ε ", " c ")" => ε ^ 2 * c ^ (1 - alphaParam p)
local notation "rTow(" p ", " ε ", " c ")" => ε * c ^ (-alphaParam p / 2)
local notation "posCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sSup (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x

private abbrev avgOpC (b : Bool) {d : ℕ} (p : ℝ) (m M : ℝ → ℝ) : AvgFam d :=
  fun ε ↦ Bool.rec (avgOpLower d p m M ε) (avgOpUpper d p m M ε) b

private def isPos (b : Bool) (s : ℝ) : Prop :=
  Bool.rec (0 < s) (0 ≤ s) b

private lemma avgOpC_eq_pos (b : Bool) {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ}
    {φ f : Euc d → ℝ} {x : Euc d} (hx : isPos b (f x)) :
    avgOpC b p m M ε φ f x = avgOpPos d p m M ε φ x := by
  cases b <;> dsimp only [avgOpC, isPos] at hx ⊢ <;>
    [rw [avgOpLower_def]; rw [avgOpUpper_def]] <;>
    exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma avgOpC_eq_neg (b : Bool) {d : ℕ} {p : ℝ} {m M : ℝ → ℝ} {ε : ℝ}
    {φ f : Euc d → ℝ} {x : Euc d} (hx : ¬ isPos b (f x)) :
    avgOpC b p m M ε φ f x = avgOpNeg d p m M ε φ x := by
  cases b <;> dsimp only [avgOpC, isPos] at hx ⊢ <;>
    [rw [avgOpLower_def]; rw [avgOpUpper_def]] <;>
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-! ### Section 1: DPP Scheme and Lemma 4.6 (`lem:prop-scheme`, `main.tex` L1533–1559) -/

/-- Dynamic programming scheme $S(\varepsilon, x, t, \varphi)$ (`main.tex` L1537–1545). -/
def dppScheme {d : ℕ} (A : AvgFam d) (p ε : ℝ) (Ω : Set (Euc d)) (f g : Euc d → ℝ)
    (x : Euc d) (t : ℝ) (φ : Euc d → ℝ) : ℝ :=
  by classical exact if x ∈ Ω then (t - A ε φ f x) / ε ^ 2 + signedPower p (f x) else t - g x

section Lemma4_6

variable {d : ℕ} {p ε R : ℝ} {m M : ℝ → ℝ} {Ω : Set (Euc d)} {f g : Euc d → ℝ}

theorem dppScheme_def (A : AvgFam d) (p ε : ℝ) (Ω : Set (Euc d)) (f g : Euc d → ℝ)
    (x : Euc d) (t : ℝ) (φ : Euc d → ℝ) :
    dppScheme A p ε Ω f g x t φ = by
      classical exact if x ∈ Ω then (t - A ε φ f x) / ε ^ 2 + signedPower p (f x) else t - g x :=
  by rfl

theorem dppScheme_of_mem {A : AvgFam d} {x : Euc d} (hx : x ∈ Ω) (t : ℝ) (φ : Euc d → ℝ) :
    dppScheme A p ε Ω f g x t φ = (t - A ε φ f x) / ε ^ 2 + signedPower p (f x) := by
  rw [dppScheme_def]; simp [hx]

theorem dppScheme_of_notMem {A : AvgFam d} {x : Euc d} (hx : x ∉ Ω) (t : ℝ) (φ : Euc d → ℝ) :
    dppScheme A p ε Ω f g x t φ = t - g x := by
  rw [dppScheme_def]; simp [hx]

/-- Equivalence between `dppScheme ... x (u x) u = 0` everywhere and `IsDPPSol`. -/
theorem dppScheme_eq_zero_iff_isDPPSol {A : AvgFam d} (hε : ε ≠ 0) (u : Euc d → ℝ) :
    (∀ x : Euc d, dppScheme A p ε Ω f g x (u x) u = 0) ↔ IsDPPSol (A ε) p ε Ω f g u := by
  rw [isDPPSol_def]; have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨h1, h2⟩ x ↦ ?_⟩
  · have h1 := h x; rw [dppScheme_of_mem hx, add_eq_zero_iff_eq_neg, div_eq_iff hε2] at h1
    linarith
  · have := h x; rw [dppScheme_of_notMem hx] at this; linarith
  · by_cases hx : x ∈ Ω
    · rw [dppScheme_of_mem hx, h1 x hx]; field_simp [hε2]; ring
    · rw [dppScheme_of_notMem hx, h2 x hx, sub_self]

private lemma dppScheme_mono_ball_choice (b : Bool) (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε)
    (hmM : m ε ≤ M ε) (hR₁ : rPos(p, ε, M ε) ≤ R) (hR₂ : gammaParam d p * rTow(p, ε, m ε) ≤ R)
    {x : Euc d} (hx : x ∈ Ω) (t : ℝ) {φ ψ : Euc d → ℝ}
    (hφm : AEStronglyMeasurable φ bvol(x, R)) (hψm : AEStronglyMeasurable ψ bvol(x, R))
    (hφb : ∃ B, ∀ y ∈ ball x R, |φ y| ≤ B) (hψb : ∃ B, ∀ y ∈ ball x R, |ψ y| ≤ B)
    (hφψ : ∀ y ∈ ball x R, φ y ≤ ψ y) :
    dppScheme (avgOpC b p m M) p ε Ω f g x t ψ ≤
      dppScheme (avgOpC b p m M) p ε Ω f g x t φ := by
  rw [dppScheme_of_mem hx, dppScheme_of_mem hx]
  have hmono : avgOpC b p m M ε φ f x ≤ avgOpC b p m M ε ψ f x := by
    cases b <;> [exact avgOpLower_mono hp hε hm hR₁ hR₂ hmM hφm hψm hφb hψb hφψ f;
      exact avgOpUpper_mono hp hε hm hR₁ hR₂ hmM hφm hψm hφb hψb hφψ f]
  exact add_le_add (div_le_div_of_nonneg_right (sub_le_sub_left hmono t) (sq_nonneg ε)) le_rfl

private lemma dppScheme_shift_add_ball_choice (b : Bool) (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) (hR₁ : rPos(p, ε, M ε) ≤ R)
    (hR₂ : gammaParam d p * rTow(p, ε, m ε) ≤ R) {x : Euc d} (hx : x ∈ Ω) (t : ℝ)
    {φ : Euc d → ℝ} (hφm : AEStronglyMeasurable φ bvol(x, R))
    (hφb : ∃ B, ∀ y ∈ ball x R, |φ y| ≤ B) (ξ η : ℝ) :
    dppScheme (avgOpC b p m M) p ε Ω f g x (t + ξ) (fun y ↦ φ y + ξ + η) =
      dppScheme (avgOpC b p m M) p ε Ω f g x t φ - η / ε ^ 2 := by
  rw [dppScheme_of_mem hx, dppScheme_of_mem hx]
  have hadd : avgOpC b p m M ε (fun y ↦ φ y + ξ + η) f x =
      avgOpC b p m M ε φ f x + (ξ + η) := by
    rw [show (fun y ↦ φ y + ξ + η) = fun y ↦ φ y + (ξ + η) from funext fun _ ↦ add_assoc _ _ _]
    cases b <;> [exact avgOpLower_add_const hp hε hm hR₁ hR₂ hmM hφm hφb f (ξ + η);
      exact avgOpUpper_add_const hp hε hm hR₁ hR₂ hmM hφm hφb f (ξ + η)]
  rw [hadd]; ring

private lemma dppScheme_mono_choice (b : Bool) (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε)
    (hmM : m ε ≤ M ε) (x : Euc d) (t : ℝ) {φ ψ : Euc d → ℝ} (hφ : IsBoundedBorel φ)
    (hψ : IsBoundedBorel ψ) (hφψ : ∀ y : Euc d, φ y ≤ ψ y) :
    dppScheme (avgOpC b p m M) p ε Ω f g x t ψ ≤
      dppScheme (avgOpC b p m M) p ε Ω f g x t φ := by
  by_cases hx : x ∈ Ω
  · exact dppScheme_mono_ball_choice b (R := max rPos(p, ε, M ε)
      (gammaParam d p * rTow(p, ε, m ε)) + 1) hp hε hm hmM
      (le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one)
      (le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one) hx t hφ.aestronglyMeasurable
      hψ.aestronglyMeasurable ⟨hφ.bdd.choose, fun y _ ↦ hφ.bdd.choose_spec y⟩
      ⟨hψ.bdd.choose, fun y _ ↦ hψ.bdd.choose_spec y⟩ fun y _ ↦ hφψ y
  · rw [dppScheme_of_notMem hx, dppScheme_of_notMem hx]

private lemma dppScheme_shift_add_choice (b : Bool) (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε)
    (hmM : m ε ≤ M ε) {x : Euc d} (hx : x ∈ Ω) (t : ℝ) {φ : Euc d → ℝ} (hφ : IsBoundedBorel φ)
    (ξ η : ℝ) :
    dppScheme (avgOpC b p m M) p ε Ω f g x (t + ξ) (fun y ↦ φ y + ξ + η) =
      dppScheme (avgOpC b p m M) p ε Ω f g x t φ - η / ε ^ 2 :=
  dppScheme_shift_add_ball_choice b (R := max rPos(p, ε, M ε)
    (gammaParam d p * rTow(p, ε, m ε)) + 1) hp hε hm hmM
    (le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one)
    (le_add_of_le_of_nonneg (le_max_right _ _) zero_le_one) hx t hφ.aestronglyMeasurable
    ⟨hφ.bdd.choose, fun y _ ↦ hφ.bdd.choose_spec y⟩ ξ η

/-- **Lemma 4.6(a) (Localized ball monotonicity, upper operator)** (`main.tex` L1548–1550). -/
theorem dppScheme_mono_ball_upper (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    (hR₁ : rPos(p, ε, M ε) ≤ R) (hR₂ : gammaParam d p * rTow(p, ε, m ε) ≤ R) {x : Euc d}
    (hx : x ∈ Ω) (t : ℝ) {φ ψ : Euc d → ℝ} (hφm : AEStronglyMeasurable φ bvol(x, R))
    (hψm : AEStronglyMeasurable ψ bvol(x, R)) (hφb : ∃ B, ∀ y ∈ ball x R, |φ y| ≤ B)
    (hψb : ∃ B, ∀ y ∈ ball x R, |ψ y| ≤ B) (hφψ : ∀ y ∈ ball x R, φ y ≤ ψ y) :
    dppScheme (avgOpUpper d p m M) p ε Ω f g x t ψ ≤
      dppScheme (avgOpUpper d p m M) p ε Ω f g x t φ :=
  dppScheme_mono_ball_choice true hp hε hm hmM hR₁ hR₂ hx t hφm hψm hφb hψb hφψ

/-- **Lemma 4.6(a) (Localized ball monotonicity, lower operator)** (`main.tex` L1548–1550). -/
theorem dppScheme_mono_ball_lower (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    (hR₁ : rPos(p, ε, M ε) ≤ R) (hR₂ : gammaParam d p * rTow(p, ε, m ε) ≤ R) {x : Euc d}
    (hx : x ∈ Ω) (t : ℝ) {φ ψ : Euc d → ℝ} (hφm : AEStronglyMeasurable φ bvol(x, R))
    (hψm : AEStronglyMeasurable ψ bvol(x, R)) (hφb : ∃ B, ∀ y ∈ ball x R, |φ y| ≤ B)
    (hψb : ∃ B, ∀ y ∈ ball x R, |ψ y| ≤ B) (hφψ : ∀ y ∈ ball x R, φ y ≤ ψ y) :
    dppScheme (avgOpLower d p m M) p ε Ω f g x t ψ ≤
      dppScheme (avgOpLower d p m M) p ε Ω f g x t φ :=
  dppScheme_mono_ball_choice false hp hε hm hmM hR₁ hR₂ hx t hφm hψm hφb hψb hφψ

/-- **Lemma 4.6(b) (Localized ball shift invariance, upper operator)** (`main.tex` L1551–1553). -/
theorem dppScheme_shift_add_ball_upper (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε)
    (hmM : m ε ≤ M ε) (hR₁ : rPos(p, ε, M ε) ≤ R)
    (hR₂ : gammaParam d p * rTow(p, ε, m ε) ≤ R) {x : Euc d} (hx : x ∈ Ω) (t : ℝ)
    {φ : Euc d → ℝ} (hφm : AEStronglyMeasurable φ bvol(x, R))
    (hφb : ∃ B, ∀ y ∈ ball x R, |φ y| ≤ B) (ξ η : ℝ) :
    dppScheme (avgOpUpper d p m M) p ε Ω f g x (t + ξ) (fun y ↦ φ y + ξ + η) =
      dppScheme (avgOpUpper d p m M) p ε Ω f g x t φ - η / ε ^ 2 :=
  dppScheme_shift_add_ball_choice true hp hε hm hmM hR₁ hR₂ hx t hφm hφb ξ η

/-- **Lemma 4.6(b) (Localized ball shift invariance, lower operator)** (`main.tex` L1551–1553). -/
theorem dppScheme_shift_add_ball_lower (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε)
    (hmM : m ε ≤ M ε) (hR₁ : rPos(p, ε, M ε) ≤ R)
    (hR₂ : gammaParam d p * rTow(p, ε, m ε) ≤ R) {x : Euc d} (hx : x ∈ Ω) (t : ℝ)
    {φ : Euc d → ℝ} (hφm : AEStronglyMeasurable φ bvol(x, R))
    (hφb : ∃ B, ∀ y ∈ ball x R, |φ y| ≤ B) (ξ η : ℝ) :
    dppScheme (avgOpLower d p m M) p ε Ω f g x (t + ξ) (fun y ↦ φ y + ξ + η) =
      dppScheme (avgOpLower d p m M) p ε Ω f g x t φ - η / ε ^ 2 :=
  dppScheme_shift_add_ball_choice false hp hε hm hmM hR₁ hR₂ hx t hφm hφb ξ η

/-- **Lemma 4.6(a) (Global bounded Borel monotonicity, upper operator)** (`main.tex` L1548). -/
theorem dppScheme_mono_upper (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    (x : Euc d) (t : ℝ) {φ ψ : Euc d → ℝ} (hφ : IsBoundedBorel φ) (hψ : IsBoundedBorel ψ)
    (hφψ : ∀ y : Euc d, φ y ≤ ψ y) : dppScheme (avgOpUpper d p m M) p ε Ω f g x t ψ ≤
      dppScheme (avgOpUpper d p m M) p ε Ω f g x t φ :=
  dppScheme_mono_choice true hp hε hm hmM x t hφ hψ hφψ

/-- **Lemma 4.6(a) (Global bounded Borel monotonicity, lower operator)** (`main.tex` L1548). -/
theorem dppScheme_mono_lower (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    (x : Euc d) (t : ℝ) {φ ψ : Euc d → ℝ} (hφ : IsBoundedBorel φ) (hψ : IsBoundedBorel ψ)
    (hφψ : ∀ y : Euc d, φ y ≤ ψ y) : dppScheme (avgOpLower d p m M) p ε Ω f g x t ψ ≤
      dppScheme (avgOpLower d p m M) p ε Ω f g x t φ :=
  dppScheme_mono_choice false hp hε hm hmM x t hφ hψ hφψ

/-- **Lemma 4.6(b) (Global shift invariance, upper operator)** (`main.tex` L1551). -/
theorem dppScheme_shift_add_upper (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    {x : Euc d} (hx : x ∈ Ω) (t : ℝ) {φ : Euc d → ℝ} (hφ : IsBoundedBorel φ) (ξ η : ℝ) :
    dppScheme (avgOpUpper d p m M) p ε Ω f g x (t + ξ) (fun y ↦ φ y + ξ + η) =
      dppScheme (avgOpUpper d p m M) p ε Ω f g x t φ - η / ε ^ 2 :=
  dppScheme_shift_add_choice true hp hε hm hmM hx t hφ ξ η

/-- **Lemma 4.6(b) (Global shift invariance, lower operator)** (`main.tex` L1551). -/
theorem dppScheme_shift_add_lower (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    {x : Euc d} (hx : x ∈ Ω) (t : ℝ) {φ : Euc d → ℝ} (hφ : IsBoundedBorel φ) (ξ η : ℝ) :
    dppScheme (avgOpLower d p m M) p ε Ω f g x (t + ξ) (fun y ↦ φ y + ξ + η) =
      dppScheme (avgOpLower d p m M) p ε Ω f g x t φ - η / ε ^ 2 :=
  dppScheme_shift_add_choice false hp hε hm hmM hx t hφ ξ η

end Lemma4_6

/-! ### Section 2: Quartic Perturbation, Boundedness, and Uniform Analytical Estimates -/

section Helpers

private lemma hasFDerivAt_norm_sub_sq {d : ℕ} (x₀ x : Euc d) :
    HasFDerivAt (fun y : Euc d ↦ ‖y - x₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
  have hsub : HasFDerivAt (fun y : Euc d ↦ y - x₀) (ContinuousLinearMap.id ℝ (Euc d)) x :=
    (hasFDerivAt_id x).sub_const x₀
  refine ((hsub.inner ℝ hsub).congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (real_inner_self_eq_norm_sq (y - x₀)).symm)
  ext v; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul]; rw [real_inner_comm v (x - x₀)]; ring

private lemma contDiff_quartic {d : ℕ} (x₀ : Euc d) :
    ContDiff ℝ ∞ (fun x : Euc d ↦ ‖x - x₀‖ ^ 4) := by
  have hsq : ContDiff ℝ ∞ (fun x : Euc d ↦ ‖x - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  simpa [show ∀ x : Euc d, (‖x - x₀‖ ^ 2) ^ 2 = ‖x - x₀‖ ^ 4 from fun _ ↦ by ring] using
    hsq.pow 2

private lemma fderiv_quartic_eq {d : ℕ} (x₀ x : Euc d) :
    fderiv ℝ (fun y : Euc d ↦ ‖y - x₀‖ ^ 4) x = (4 * ‖x - x₀‖ ^ 2) • innerSL ℝ (x - x₀) := by
  have h := ((hasFDerivAt_norm_sub_sq x₀ x).pow 2).congr_of_eventuallyEq (Eventually.of_forall
    fun y ↦ by ring : (fun y : Euc d ↦ ‖y - x₀‖ ^ 4) =ᶠ[𝓝 x] fun y ↦ (‖y - x₀‖ ^ 2) ^ 2)
  rw [h.fderiv]; ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring

private lemma fderiv2_quartic_at_center {d : ℕ} (x₀ : Euc d) :
    fderiv ℝ (fderiv ℝ (fun y : Euc d ↦ ‖y - x₀‖ ^ 4)) x₀ = 0 := by
  have hf : HasFDerivAt (fun y : Euc d ↦ 4 * ‖y - x₀‖ ^ 2) (0 : Euc d →L[ℝ] ℝ) x₀ := by
    simpa [sub_self, map_zero, smul_zero] using (hasFDerivAt_norm_sub_sq x₀ x₀).const_mul (4 : ℝ)
  have hg : HasFDerivAt (fun y : Euc d ↦ innerSL ℝ (y - x₀))
      (innerSL ℝ : Euc d →L[ℝ] (Euc d →L[ℝ] ℝ)) x₀ :=
    (innerSL ℝ : Euc d →L[ℝ] (Euc d →L[ℝ] ℝ)).hasFDerivAt.comp x₀
      ((hasFDerivAt_id x₀).sub_const x₀)
  rw [show fderiv ℝ (fun y : Euc d ↦ ‖y - x₀‖ ^ 4) =
      (fun y : Euc d ↦ 4 * ‖y - x₀‖ ^ 2) • fun y : Euc d ↦ innerSL ℝ (y - x₀) from
    funext (fderiv_quartic_eq x₀), (hf.smul hg).fderiv]; simp [sub_self]

private lemma gradient_add_quartic {d : ℕ} {φ : Euc d → ℝ} {x₀ : Euc d}
    (hφ : DifferentiableAt ℝ φ x₀) : ∇ (fun x ↦ φ x + ‖x - x₀‖ ^ 4) x₀ = ∇ φ x₀ := by
  rw [gradient, fderiv_fun_add hφ
    ((contDiff_quartic x₀).differentiable (by decide)).differentiableAt, fderiv_quartic_eq]
  simp [sub_self]; rfl

private lemma hessianOperator_add_quartic {d : ℕ} {φ : Euc d → ℝ} {x₀ : Euc d}
    (hφ : ContDiffAt ℝ 2 φ x₀) :
    hessianOperator (fun x ↦ φ x + ‖x - x₀‖ ^ 4) x₀ = hessianOperator φ x₀ := by
  have hφ_fd := (hφ.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hq_cd : ContDiffAt ℝ 2 (fun x ↦ ‖x - x₀‖ ^ 4) x₀ :=
    ((contDiff_quartic x₀).of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hq_fd := (hq_cd.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hev : fderiv ℝ (fun x ↦ φ x + ‖x - x₀‖ ^ 4) =ᶠ[𝓝 x₀]
      fun x ↦ fderiv ℝ φ x + fderiv ℝ (fun y ↦ ‖y - x₀‖ ^ 4) x := by
    filter_upwards [hφ.eventually (by decide)] with y hy
    exact fderiv_fun_add (hy.differentiableAt (by decide))
      ((contDiff_quartic x₀).differentiable (by decide)).differentiableAt
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [inner_hessianOperator_left, inner_hessianOperator_left, hev.fderiv_eq,
    fderiv_fun_add hφ_fd hq_fd, fderiv2_quartic_at_center x₀, add_zero]

private lemma classicalPLaplacian_add_quartic {d : ℕ} (p : ℝ) {φ : Euc d → ℝ} {x₀ : Euc d}
    (hφ : ContDiffAt ℝ 2 φ x₀) :
    classicalPLaplacian p (fun x ↦ φ x + ‖x - x₀‖ ^ 4) x₀ = classicalPLaplacian p φ x₀ := by
  rw [classicalPLaplacian_eq_trace_add, classicalPLaplacian_eq_trace_add, infinityLaplacian_def,
    infinityLaplacian_def, gradient_add_quartic (hφ.differentiableAt (by decide)),
    hessianOperator_add_quartic hφ]

private lemma grad_ne_zero_of_classicalPLaplacian_ne {d : ℕ} {p : ℝ} (hp : 2 < p)
    {φ : Euc d → ℝ} {x : Euc d} (hΔ : classicalPLaplacian p φ x ≠ 0) : ∇ φ x ≠ 0 := fun hg ↦ by
  simp [classicalPLaplacian_eq_trace_add, infinityLaplacian_def, hg,
    Real.zero_rpow (by linarith : p - 2 ≠ 0)] at hΔ

private lemma isLocallyBoundedAlong_of_uniform_bdd {d : ℕ} {ε₀ T : ℝ} (hε₀ : 0 < ε₀)
    {u : ℝ → Euc d → ℝ} (hbd : ∀ ε ∈ Ioo 0 ε₀, ∀ x : Euc d, |u ε x| ≤ T) :
    IsLocallyBoundedAlong (𝓝[>] 0) univ u :=
  fun _ _ ↦ ⟨univ, univ_mem, Ioo 0 ε₀, Ioo_mem_nhdsGT hε₀, T, fun ε hε y _ ↦ hbd ε hε y⟩

private lemma rTow_sq_eq {p ε c : ℝ} (hc : 0 < c) :
    rTow(p, ε, c) ^ 2 = ε ^ 2 * c ^ (-alphaParam p) := by
  rw [mul_pow, ← Real.rpow_natCast (c ^ _) 2, ← Real.rpow_mul hc.le]; ring_nf

private lemma rPos_mono {p ε c₁ c₂ : ℝ} (hp : 1 < p) (hc₁ : 0 < c₁) (h : c₁ ≤ c₂) :
    rPos(p, ε, c₁) ≤ rPos(p, ε, c₂) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc₁.le h (one_sub_alphaParam_pos hp).le)
    (sq_nonneg _)

private lemma rTow_anti {p ε c₁ c₂ : ℝ} (hp : 2 < p) (hε : 0 ≤ ε) (hc₁ : 0 < c₁) (h : c₁ ≤ c₂) :
    rTow(p, ε, c₂) ≤ rTow(p, ε, c₁) :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc₁ h
    (by linarith [alphaParam_pos hp])) hε

private lemma ball_subset_closedBall_two_mul {d : ℕ} {x₀ y : Euc d} {r : ℝ}
    (hy : y ∈ closedBall x₀ (r / 2)) : ball y r ⊆ closedBall x₀ (2 * r) := fun z hz ↦ by
  rw [mem_closedBall] at hy ⊢; rw [mem_ball] at hz
  linarith [dist_triangle z y x₀, (dist_nonneg : 0 ≤ dist z y)]

private lemma ball_meas_and_bound {d : ℕ} {U K : Set (Euc d)} {φ : Euc d → ℝ} {y : Euc d}
    {ρ B : ℝ} (hφ : ContinuousOn φ U) (hKU : K ⊆ U) (hB : ∀ z ∈ K, ‖φ z‖ ≤ B)
    (hsub : ball y ρ ⊆ K) : AEStronglyMeasurable φ bvol(y, ρ) ∧ ∀ z ∈ ball y ρ, |φ z| ≤ B :=
  ⟨(hφ.mono (hsub.trans hKU)).aestronglyMeasurable measurableSet_ball,
    fun z hz ↦ by simpa [Real.norm_eq_abs] using hB z (hsub hz)⟩

private lemma sSup_sub_le_of_grad_bound {d : ℕ} {φ : Euc d → ℝ} {y : Euc d} {r₁ Rmax B₁ B₂ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_le : r₁ ≤ Rmax) (hB₂ : 0 ≤ B₂) (hg : ‖∇ φ y‖ ≤ B₁)
    (herr : |sSup (φ '' ball y r₁) - φ y - r₁ * ‖∇ φ y‖| ≤ (1 / 2 : ℝ) * B₂ * r₁ ^ 2) :
    sSup (φ '' ball y r₁) - φ y ≤ r₁ * (B₁ + (1 / 2 : ℝ) * B₂ * Rmax) := by
  have h1 := (abs_le.mp herr).2; have h3 := mul_le_mul_of_nonneg_left hg hr₁_pos.le
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr₁_le (by positivity : 0 ≤ (1 / 2 : ℝ) * B₂)) hr₁_pos.le
  nlinarith [show r₁ ^ 2 = r₁ * r₁ by ring]

private lemma posCand_sub_le_weighted {d : ℕ} {p ε c A B : ℝ} (hp : 2 < p) (φ : Euc d → ℝ)
    (y : Euc d) (hsup : sSup (φ '' ball y rPos(p, ε, c)) - φ y ≤ rPos(p, ε, c) * A)
    (htow : tugOfWarMean d p rTow(p, ε, c) φ y - φ y ≤ ε ^ 2 * c ^ (-alphaParam p) * B) :
    posCand(d, p, ε, φ, y, c) - φ y ≤ ε ^ 2 * (alphaParam p * c ^ (1 - alphaParam p) * A +
      (1 - alphaParam p) * c ^ (-alphaParam p) * B) := by
  have ha1 := mul_le_mul_of_nonneg_left hsup (alphaParam_pos hp).le
  have ha2 := mul_le_mul_of_nonneg_left htow (one_sub_alphaParam_pos (p := p) (by linarith)).le
  linarith [show posCand(d, p, ε, φ, y, c) - φ y =
    alphaParam p * (sSup (φ '' ball y rPos(p, ε, c)) - φ y) +
      (1 - alphaParam p) * (tugOfWarMean d p rTow(p, ε, c) φ y - φ y) by ring,
    show alphaParam p * (rPos(p, ε, c) * A) +
      (1 - alphaParam p) * (ε ^ 2 * c ^ (-alphaParam p) * B) = ε ^ 2 *
      (alphaParam p * c ^ (1 - alphaParam p) * A +
        (1 - alphaParam p) * c ^ (-alphaParam p) * B) by ring]

private lemma bddBelow_posCand_ball {d : ℕ} {p ε R B : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hR₁ : rPos(p, ε, M ε) ≤ R) (hR₂ : gammaParam d p * rTow(p, ε, m ε) ≤ R)
    {φ : Euc d → ℝ} {x : Euc d} (hmeas : AEStronglyMeasurable φ bvol(x, R))
    (hB : ∀ y ∈ ball x R, |φ y| ≤ B) :
    BddBelow ((fun c ↦ posCand(d, p, ε, φ, x, c)) '' Icc (m ε) (M ε)) := by
  refine ⟨-B, fun _ ⟨c, hc, h⟩ ↦ h ▸ ?_⟩
  have hc_pos : 0 < c := hm.trans_le hc.1
  have hr1 : 0 < rPos(p, ε, c) := mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hc_pos _)
  have hr2 : 0 < rTow(p, ε, c) := mul_pos hε (Real.rpow_pos_of_pos hc_pos _)
  have hs1 : ball x rPos(p, ε, c) ⊆ ball x R :=
    ball_subset_ball ((rPos_mono (by linarith) hc_pos hc.2).trans hR₁)
  have hs2 : gball(d, p, x, rTow(p, ε, c)) ⊆ ball x R :=
    ball_subset_ball ((mul_le_mul_of_nonneg_left (rTow_anti hp hε.le hm hc.1)
      (gammaParam_nonneg d p)).trans hR₂)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x (hs1 (mem_ball_self hr1)))
  have hsup_ge : -B ≤ sSup (φ '' ball x rPos(p, ε, c)) :=
    (abs_le.mp (hB x (hs1 (mem_ball_self hr1)))).1.trans (le_csSup
      ⟨B, fun _ ⟨y, hy, h⟩ ↦ h ▸ (abs_le.mp (hB y (hs1 hy))).2⟩
      (mem_image_of_mem φ (mem_ball_self hr1)))
  have htow_ge : -B ≤ tugOfWarMean d p rTow(p, ε, c) φ x := by
    have hne2 := nonempty_ball (x := x).mpr (mul_pos (gammaParam_pos d hp.le) hr2)
    have hmono := tugOfWarMean_mono hp.le hr2 aestronglyMeasurable_const (hmeas.mono_set hs2)
      ⟨B, fun _ _ ↦ by rw [abs_neg, abs_of_nonneg hB0]⟩ ⟨B, fun y hy ↦ hB y (hs2 hy)⟩
      fun y hy ↦ (abs_le.mp (hB y (hs2 hy))).1
    have hc_eq : tugOfWarMean d p rTow(p, ε, c) (fun _ ↦ -B) x = -B := by
      rw [tugOfWarMean_def, hne2.image_const (-B), csSup_singleton, csInf_singleton,
        setAverage_const (volume_ball_ne_zero x (mul_pos (gammaParam_pos d hp.le) hr2))
          measure_ball_lt_top.ne (-B)]; ring
    exact hc_eq ▸ hmono
  nlinarith [alphaParam_pos hp, one_sub_alphaParam_pos (by linarith : 1 < p)]

private lemma avgOpPos_sub_div_sq_le_of_cand_bound {d : ℕ} {p ε R B_bd A B : ℝ} {m M : ℝ → ℝ}
    (hp : 2 < p) (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε) (hR₁ : rPos(p, ε, M ε) ≤ R)
    (hR₂ : gammaParam d p * rTow(p, ε, m ε) ≤ R) {φ : Euc d → ℝ} {x : Euc d}
    (hmeas : AEStronglyMeasurable φ bvol(x, R)) (hB_bd : ∀ y ∈ ball x R, |φ y| ≤ B_bd)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpt : ∀ c ∈ Icc (m ε) (M ε), posCand(d, p, ε, φ, x, c) - φ x ≤ ε ^ 2 *
      (alphaParam p * c ^ (1 - alphaParam p) * A + (1 - alphaParam p) * c ^ (-alphaParam p) * B)) :
    (avgOpPos d p m M ε φ x - φ x) / ε ^ 2 ≤ A ^ alphaParam p * B ^ (1 - alphaParam p) +
      alphaParam p * A * (m ε) ^ (1 - alphaParam p) +
      (1 - alphaParam p) * B * (M ε) ^ (-alphaParam p) := by
  set α := alphaParam p; have hα0 := alphaParam_pos hp
  have hα1 := alphaParam_lt_one (by linarith : 1 < p)
  have hbdd := bddBelow_posCand_ball hp hε hm hR₁ hR₂ hmeas hB_bd
  set F : ℝ → ℝ := fun c ↦ α * c ^ (1 - α) * A + (1 - α) * c ^ (-α) * B
  have hle_sInf : (avgOpPos d p m M ε φ x - φ x) / ε ^ 2 ≤ sInf (F '' Icc (m ε) (M ε)) := by
    refine le_csInf ((nonempty_Icc.mpr hmM).image _) fun _ ⟨c, hc, h⟩ ↦ ?_
    rw [← h, div_le_iff₀ (sq_pos_of_pos hε)]
    have hinf : avgOpPos d p m M ε φ x ≤ posCand(d, p, ε, φ, x, c) := by
      rw [avgOpPos_def]; exact csInf_le hbdd ⟨c, hc, rfl⟩
    linarith [hpt c hc]
  linarith [(abs_le.mp (abs_geom_mean_sub_csInf_Icc_le hA hB hα0 hα1 hm hmM)).1]

private lemma abs_tugOfWarMean_sub_le_second_order {d : ℕ} (_hd : 0 < d) {p R r : ℝ} (hp : 2 ≤ p)
    (hR : 0 < R) (hr : 0 < r) (hγr : gammaParam d p * r < R / 2) {y : Euc d} {φ : Euc d → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (ball y R)) :
    |tugOfWarMean d p r φ y - φ y| ≤
      (1 / 2 : ℝ) * supNormFDeriv 2 φ y (R / 2) * (gammaParam d p * r) ^ 2 := by
  set ρ : ℝ := gammaParam d p * r; have hρ : 0 < ρ := mul_pos (gammaParam_pos d hp) hr
  set B₂ := supNormFDeriv 2 φ y (R / 2)
  have hb := bddAbove_supNormFDeriv (half_pos hR) (half_lt_self hR) hφ
  have hsup := abs_le.mp (abs_sup_ball_sub_grad_le_of_contDiffOn_two hR y hφ ⟨hρ, hγr⟩)
  have hinf := abs_le.mp (abs_inf_ball_sub_grad_le_of_contDiffOn_two hR y hφ ⟨hρ, hγr⟩)
  have hmid : |(1 / 2 : ℝ) * sSup (φ '' ball y ρ) + (1 / 2 : ℝ) * sInf (φ '' ball y ρ) - φ y| ≤
      (1 / 2 : ℝ) * B₂ * ρ ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hmeas : AEStronglyMeasurable φ bvol(y, ρ) :=
    (hφ.continuousOn.mono (ball_subset_ball
      (hγr.le.trans (half_lt_self hR).le))).aestronglyMeasurable measurableSet_ball
  set P : Euc d → ℝ := fun z ↦ φ y + ⟪∇ φ y, z - y⟫_ℝ
  have hs : Continuous (fun z : Euc d ↦ z - y) := continuous_id.sub continuous_const
  have hP_cont : Continuous P := continuous_const.add ((innerSL ℝ (∇ φ y)).continuous.comp hs)
  have hP_avg : ⨍ z in ball y ρ, P z = φ y := by
    have hc2 : IntegrableOn (fun z : Euc d ↦ ⟪∇ φ y, z - y⟫_ℝ) (ball y ρ) :=
      integrableOn_ball_continuous ((innerSL ℝ (∇ φ y)).continuous.comp hs)
    dsimp [P]
    rw [setAverage_fun_add (f := fun _ ↦ φ y) (integrableOn_const measure_ball_lt_top.ne) hc2,
      setAverage_const (volume_ball_ne_zero y hρ) measure_ball_lt_top.ne,
      setAverage_ball_inner_sub_eq_zero, add_zero]
  have htay : ∀ z ∈ ball y ρ, |φ z - P z| ≤ (1 / 2 : ℝ) * B₂ * ρ ^ 2 := fun z hz ↦ by
    have ht := taylor_ball_bound 1 (half_pos hR) (half_lt_self hR) hφ (z := z - y)
      (mem_ball_zero_iff.mpr ((mem_ball_iff_norm.mp hz).trans hγr))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_one, inv_one, one_mul, add_sub_cancel, ← toDual_gradient,
      toDual_apply_apply] at ht
    rw [show ((1 + 1 : ℕ).factorial : ℝ)⁻¹ = 1 / 2 by norm_num,
      show (1 + 1 : ℕ) = 2 from rfl] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.mp hz).le 2) (by positivity [hb.2.1]))
  have hdiff_int : IntegrableOn (fun z ↦ φ z - P z) (ball y ρ) :=
    have : Fact (volume (ball y ρ) < ⊤) := ⟨measure_ball_lt_top⟩
    Integrable.of_bound (hmeas.sub hP_cont.aestronglyMeasurable) ((1 / 2 : ℝ) * B₂ * ρ ^ 2)
      (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ by simpa using htay z hz)
  have hP_int : IntegrableOn P (ball y ρ) := integrableOn_ball_continuous hP_cont
  have havg : |(⨍ z in ball y ρ, φ z) - φ y| ≤ (1 / 2 : ℝ) * B₂ * ρ ^ 2 := by
    rw [← hP_avg, ← setAverage_fun_sub ((hdiff_int.add hP_int).congr_fun
      (fun z _ ↦ sub_add_cancel (φ z) (P z)) measurableSet_ball) hP_int]
    exact abs_setAverage_ball_le hρ htay
  rw [show tugOfWarMean d p r φ y - φ y = betaParam d p * ((1 / 2 : ℝ) * sSup (φ '' ball y ρ) +
      (1 / 2 : ℝ) * sInf (φ '' ball y ρ) - φ y) + (1 - betaParam d p) *
      ((⨍ z in ball y ρ, φ z) - φ y) from by rw [tugOfWarMean_def]; dsimp [ρ]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (betaParam_nonneg d hp),
    abs_of_nonneg (one_sub_betaParam_pos d hp).le]
  nlinarith [hmid, havg, betaParam_nonneg d hp, one_sub_betaParam_pos d hp]

private lemma exists_uniform_bounds_grad_ne_zero {d : ℕ} (hd : 0 < d) {p R : ℝ} (hp : 2 < p)
    (hR : 0 < R) {x₀ : Euc d} {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ (ball x₀ R))
    (hg : ∇ φ x₀ ≠ 0) :
    ∃ δ > 0, ∃ B₁ B₂ r_unif C_tow : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 < r_unif ∧ 0 ≤ C_tow ∧
      closedBall x₀ δ ⊆ ball x₀ (R / 2) ∧
      (∀ y ∈ closedBall x₀ δ, ∇ φ y ≠ 0 ∧ ‖∇ φ y‖ ≤ B₁) ∧
      (∀ y ∈ closedBall x₀ δ, ∀ r ∈ Ioo 0 (R / 8),
        |sSup (φ '' ball y r) - φ y - r * ‖∇ φ y‖| ≤ (1 / 2 : ℝ) * B₂ * r ^ 2) ∧
      (∀ y ∈ closedBall x₀ δ, ∀ r ∈ Ioo 0 r_unif,
        |tugOfWarMean d p r φ y - φ y - r ^ 2 * normalizedPLaplacian p φ y| ≤ C_tow * r ^ 3) := by
  have hgn : 0 < ‖∇ φ x₀‖ := norm_pos_iff.mpr hg
  have hcont_g : ContinuousAt (fun y ↦ ‖∇ φ y‖) x₀ := by
    have h1 := ((ContinuousOn.continuousOn_iteratedFDeriv
      (hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)) isOpen_ball le_rfl).norm).continuousAt
      (ball_mem_nhds x₀ hR)
    simpa [norm_iteratedFDeriv_one, ← toDual_gradient, LinearIsometryEquiv.norm_map] using h1
  obtain ⟨r_g, hr_g, hrgp⟩ := Metric.eventually_nhds_iff.mp
    (hcont_g.eventually (Ioi_mem_nhds (half_lt_self hgn)))
  set δ : ℝ := min (R / 4) (r_g / 2); have hδ : 0 < δ := lt_min (by positivity) (half_pos hr_g)
  have hsub : closedBall x₀ δ ⊆ ball x₀ (R / 2) :=
    closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
  have hbuf : ∀ y ∈ closedBall x₀ δ, ball y (R / 4) ⊆ ball x₀ (R / 2) := fun y hy z hz ↦ by
    rw [mem_ball] at hz ⊢; rw [mem_closedBall] at hy
    linarith [dist_triangle z y x₀, min_le_left (R / 4) (r_g / 2)]
  have hbufR : ∀ y ∈ closedBall x₀ δ, ball y (R / 4) ⊆ ball x₀ R := fun y hy ↦
    (hbuf y hy).trans (ball_subset_ball (half_lt_self hR).le)
  have hb1 := bddAbove_supNormFDeriv (half_pos hR) (half_lt_self hR)
    (hφ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3))
  have hb2 := bddAbove_supNormFDeriv (half_pos hR) (half_lt_self hR)
    (hφ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3))
  have hb3 := bddAbove_supNormFDeriv (half_pos hR) (half_lt_self hR) hφ
  set B₁ := supNormFDeriv 1 φ x₀ (R / 2); set B₂ := supNormFDeriv 2 φ x₀ (R / 2)
  set B₃ := supNormFDeriv 3 φ x₀ (R / 2); set ρ := ‖∇ φ x₀‖ / 2; set γ := gammaParam d p
  set r_unif : ℝ := min ((R / 4) / (2 * γ)) (ρ / (2 * γ * (B₂ + 1)))
  set C_tow : ℝ := tugOfWarErrorConst d p * (B₃ + B₂ ^ 2 / ρ)
  have hγ : 0 < γ := gammaParam_pos d hp.le; have hρ : 0 < ρ := half_pos hgn
  have hr_unif : 0 < r_unif := lt_min (by positivity) (by positivity [hb2.2.1])
  have hC_tow : 0 ≤ C_tow :=
    mul_nonneg (tugOfWarErrorConst_pos d hp.le).le (by positivity [hb3.2.1])
  have hHess_le : ∀ z ∈ ball x₀ (R / 2), ‖hessianOperator φ z‖ ≤ B₂ := fun z hz ↦ by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_).trans (hb2.2.2 z hz)
    set w := hessianOperator φ z v
    rcases eq_or_ne w 0 with hw | hw
    · rw [hw, norm_zero]; positivity
    · have hsq : ‖w‖ ^ 2 = iteratedFDeriv ℝ 2 φ z ![v, w] := by
        rw [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero, ← inner_hessianOperator_left, real_inner_self_eq_norm_sq]
      have hle := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 φ z) ![v, w]
      simp only [Real.norm_eq_abs, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hle
      nlinarith [norm_pos_iff.mpr hw, le_abs_self (iteratedFDeriv ℝ 2 φ z ![v, w])]
  have hlo : ∀ y ∈ closedBall x₀ δ, ρ ≤ ‖∇ φ y‖ := fun y hy ↦ (hrgp ((mem_closedBall.mp
    hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_g)))).le
  refine ⟨δ, hδ, B₁, B₂, r_unif, C_tow, hb1.2.1, hb2.2.1, hr_unif, hC_tow, hsub, fun y hy ↦ ?_,
    fun y hy r hr ↦ ?_, fun y hy r hr ↦ ?_⟩
  · exact ⟨norm_pos_iff.mp (hρ.trans_le (hlo y hy)), by
      simpa [norm_iteratedFDeriv_one, ← toDual_gradient, LinearIsometryEquiv.norm_map] using
        hb1.2.2 y (hsub hy)⟩
  · have h1 := abs_sup_ball_sub_grad_le_of_contDiffOn_two (by positivity : 0 < R / 4) y
      ((hφ.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).mono (hbufR y hy)) ⟨hr.1, by linarith [hr.2]⟩
    have hsup2 : supNormFDeriv 2 φ y ((R / 4) / 2) ≤ B₂ := by
      rw [supNormFDeriv_def]
      exact csSup_le ((nonempty_ball.mpr (by positivity)).image _) fun _ ⟨z, hz, h⟩ ↦ h ▸
        hb2.2.2 z (hbuf y hy (ball_subset_ball (by linarith) hz))
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsup2 (by norm_num)) (sq_nonneg r))
  · have hgy : ∇ φ y ≠ 0 := norm_pos_iff.mp (hρ.trans_le (hlo y hy))
    have hRb_ge : r_unif ≤ tugOfWarRadius d p (R / 4) φ y := by
      rw [tugOfWarRadius_def]
      refine le_min (min_le_left _ _) ((min_le_right _ _).trans (div_le_div₀
        (hρ.le.trans (hlo y hy)) (hlo y hy) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith [hHess_le y (hsub hy)]) (by positivity))))
    have h1 := abs_tugOfWarMean_sub_le_of_le hd hp.le (by positivity : 0 < R / 4) y
      (hφ.mono (hbufR y hy)) hgy ⟨hr.1, hr.2.trans_le hRb_ge⟩
    have hγRb : γ * tugOfWarRadius d p (R / 4) φ y ≤ R / 8 := by
      rw [tugOfWarRadius_def]
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hγ.le).trans_eq
        (by have hgp : gammaParam d p ≠ 0 := hγ.ne'; dsimp [γ]; field_simp [hgp]; ring)
    have hsup3 : supNormFDeriv 3 φ y (γ * tugOfWarRadius d p (R / 4) φ y) ≤ B₃ := by
      rw [supNormFDeriv_def]
      exact csSup_le ((nonempty_ball.mpr (mul_pos hγ (hr_unif.trans_le hRb_ge))).image _)
        fun _ ⟨z, hz, h⟩ ↦ h ▸ hb3.2.2 z (hbuf y hy (ball_subset_ball (by linarith) hz))
    have hdiv : ‖hessianOperator φ y‖ ^ 2 / ‖∇ φ y‖ ≤ B₂ ^ 2 / ρ := div_le_div₀ (sq_nonneg B₂)
      (pow_le_pow_left₀ (norm_nonneg _) (hHess_le y (hsub hy)) 2) hρ (hlo y hy)
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hsup3 hdiv)
      (tugOfWarErrorConst_pos d hp.le).le) (pow_nonneg hr.1.le 3))

private lemma continuousAt_gradient_of_contDiffOn {d : ℕ} {R : ℝ} (hR : 0 < R)
    {x₀ : Euc d} {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ (ball x₀ R)) : ContinuousAt (∇ φ) x₀ :=
  (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.continuousAt.comp
    ((hφ.contDiffAt (ball_mem_nhds x₀ hR)).fderiv_right (m := 1) (by decide)).continuousAt

private lemma continuousAt_classicalPLaplacian {d : ℕ} {p R : ℝ} (hp : 2 < p) (hR : 0 < R)
    {x₀ : Euc d} {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ (ball x₀ R)) :
    ContinuousAt (classicalPLaplacian p φ) x₀ := by
  have hcont_g := continuousAt_gradient_of_contDiffOn hR hφ
  have hcont_H := ((hφ.contDiffAt (ball_mem_nhds x₀ hR)).contDiffAt_hessianOperator
    (m := 0) (by decide)).continuousAt
  rw [show classicalPLaplacian p φ = fun y ↦ pLaplaceJetEval p (∇ φ y) (hessianOperator φ y) from
    funext fun y ↦ classicalPLaplacian_eq_pLaplaceJetEval p φ y]
  exact (continuous_pLaplaceJetEval hp).continuousAt.comp (hcont_g.prodMk hcont_H)

private lemma continuousAt_normalizedPLaplacian {d : ℕ} {p R : ℝ} (hp : 2 < p) (hR : 0 < R)
    {x₀ : Euc d} {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 2 φ (ball x₀ R)) (hg : ∇ φ x₀ ≠ 0) :
    ContinuousAt (normalizedPLaplacian p φ) x₀ := by
  have hcont_g := continuousAt_gradient_of_contDiffOn hR hφ
  have hdiv : ContinuousAt (fun y ↦ classicalPLaplacian p φ y / ‖∇ φ y‖ ^ (p - 2)) x₀ :=
    (continuousAt_classicalPLaplacian hp hR hφ).div
      (hcont_g.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hg)))
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr hg) _).ne'
  refine hdiv.congr_of_eventuallyEq (hcont_g.eventually_ne hg |>.mono fun y hy ↦ ?_)
  dsimp only; rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p φ hy,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _).ne']

private lemma avgOpPos_sub_div_sq_le_neg_one_of_neg_pLaplacian {d : ℕ} (hd : 0 < d) {p R : ℝ}
    (hp : 2 < p) (hR : 0 < R) {m M : ℝ → ℝ} (hT : IsTruncationPair p m M) {x₀ : Euc d}
    {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ 3 φ (ball x₀ R)) (hΔ : classicalPLaplacian p φ x₀ < 0) :
    ∃ δ > 0, ∃ ε_bar > 0, closedBall x₀ δ ⊆ ball x₀ (R / 2) ∧
      ∀ y ∈ closedBall x₀ δ, ∀ ε ∈ Ioo 0 ε_bar, (avgOpPos d p m M ε φ y - φ y) / ε ^ 2 ≤ -1 := by
  have hg := grad_ne_zero_of_classicalPLaplacian_ne hp hΔ.ne
  obtain ⟨δ₀, hδ₀, B₁, B₂, r_unif, C_tow, _, hB₂, hr_unif, _, hsub₀, hg_bd, hgrad_err,
    htow_err⟩ := exists_uniform_bounds_grad_ne_zero hd hp hR hφ hg
  have hLn : normalizedPLaplacian p φ x₀ < 0 := by
    rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian p φ hg] at hΔ
    exact neg_of_mul_neg_right hΔ (Real.rpow_nonneg (norm_nonneg _) _)
  set L₀ : ℝ := -normalizedPLaplacian p φ x₀ / 2; have hL₀ : 0 < L₀ := by dsimp [L₀]; linarith
  obtain ⟨r_L, hr_L, hrLp⟩ := Metric.eventually_nhds_iff.mp
    ((continuousAt_normalizedPLaplacian hp hR (hφ.of_le (by norm_num)) hg).eventually
      (Iio_mem_nhds (by dsimp [L₀]; linarith : normalizedPLaplacian p φ x₀ < -L₀)))
  set δ : ℝ := min δ₀ (r_L / 2); have hδ : 0 < δ := lt_min hδ₀ (half_pos hr_L)
  have hsubδ₀ : closedBall x₀ δ ⊆ closedBall x₀ δ₀ := closedBall_subset_closedBall (min_le_left _ _)
  have hsub_R2 : closedBall x₀ δ ⊆ ball x₀ (R / 2) := hsubδ₀.trans hsub₀
  have hsub_3R4 : closedBall x₀ (3 * R / 4) ⊆ ball x₀ R := closedBall_subset_ball (by linarith)
  obtain ⟨B_bd, hB_bd⟩ := (isCompact_closedBall x₀ (3 * R / 4)).exists_bound_of_continuousOn
    (hφ.continuousOn.mono hsub_3R4)
  set α := alphaParam p; have hα0 := alphaParam_pos hp
  have hα1 := alphaParam_lt_one (by linarith : 1 < p)
  set B₁' : ℝ := B₁ + (1 / 2 : ℝ) * B₂ * (R / 8); have hB₁' : 0 ≤ B₁' := by positivity
  have hm_pow_inv : Tendsto (fun ε ↦ (m ε) ^ (-α)) (𝓝[>] 0) atTop := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ α) 0 := continuousAt_id.rpow_const (Or.inr hα0.le)
    rw [ContinuousAt, Real.zero_rpow hα0.ne'] at hc
    have hp0 : Tendsto (fun ε ↦ (m ε) ^ α) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨hc.comp hT.tendsto_m, eventually_nhdsWithin_of_forall fun _ hε ↦
        Real.rpow_pos_of_pos (hT.m_pos hε) _⟩
    exact (Tendsto.inv_tendsto_nhdsGT_zero hp0).congr'
      (eventually_nhdsWithin_of_forall fun _ hε ↦ (Real.rpow_neg (hT.m_pos hε).le α).symm)
  have hcoeff_pos : 0 < (1 - α) * (L₀ / 2) := by nlinarith
  have hstep_m (K : ℝ) : Tendsto (fun ε ↦ K * rTow(p, ε, m ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hT.tendsto_step_m.const_mul K
  have hm_B1 : Tendsto (fun ε ↦ α * B₁' * (m ε) ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hT.tendsto_m_rpow_one_sub_alpha hp).const_mul (α * B₁')
  have hev := hT.eventually_le.and ((hT.tendsto_step_M.eventually (Iio_mem_nhds
    (by positivity : 0 < R / 8))).and ((hT.tendsto_step_m.eventually (Iio_mem_nhds hr_unif)).and
    (((hstep_m (gammaParam d p)).eventually (Iio_mem_nhds (by positivity : 0 < R / 4))).and
    (((hstep_m C_tow).eventually (Iio_mem_nhds (half_pos hL₀))).and ((hm_B1.eventually
    (Iio_mem_nhds one_pos)).and (hm_pow_inv.eventually (eventually_gt_atTop (2 / ((1 - α) *
    (L₀ / 2))))))))))
  obtain ⟨ε_bar, hε_bar, hε_prop⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨δ, hδ, ε_bar, hε_bar, hsub_R2, fun y hy ε hε ↦ ?_⟩
  obtain ⟨hmM, hM_R8, hm_unif, hm_R4, hC_lt, ht1_lt, hbig⟩ := hε_prop
    (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2) hε.1
  have hm0 : 0 < m ε := hT.m_pos hε.1; have hy₀ : y ∈ closedBall x₀ δ₀ := hsubδ₀ hy
  have hyL : normalizedPLaplacian p φ y ≤ -L₀ :=
    (hrLp ((mem_closedBall.mp hy).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_L)))).le
  have hy_sub : ball y (R / 4) ⊆ closedBall x₀ (3 * R / 4) := fun z hz ↦
    mem_closedBall.mpr (le_trans (dist_triangle z y x₀)
      (by linarith [mem_ball.mp (hsub_R2 hy), mem_ball.mp hz]))
  obtain ⟨hmeas, hB_y⟩ := ball_meas_and_bound hφ.continuousOn hsub_3R4 hB_bd hy_sub
  have hbdd := bddBelow_posCand_ball hp hε.1 hm0 (R := R / 4)
    (hM_R8.le.trans (by linarith)) hm_R4.le hmeas hB_y
  have hr₁_pos : 0 < rPos(p, ε, m ε) := mul_pos (sq_pos_of_pos hε.1) (Real.rpow_pos_of_pos hm0 _)
  have hr₁_lt : rPos(p, ε, m ε) < R / 8 := (rPos_mono (by linarith) hm0 hmM).trans_lt hM_R8
  have hr₂_pos : 0 < rTow(p, ε, m ε) := mul_pos hε.1 (Real.rpow_pos_of_pos hm0 _)
  have hsup_le : sSup (φ '' ball y rPos(p, ε, m ε)) - φ y ≤ rPos(p, ε, m ε) * B₁' :=
    sSup_sub_le_of_grad_bound hr₁_pos hr₁_lt.le hB₂ (hg_bd y hy₀).2
      (hgrad_err y hy₀ _ ⟨hr₁_pos, hr₁_lt⟩)
  have htow_le : tugOfWarMean d p rTow(p, ε, m ε) φ y - φ y ≤
      ε ^ 2 * (m ε) ^ (-α) * (-L₀ / 2) := by
    have ht_err := (abs_le.mp (htow_err y hy₀ _ ⟨hr₂_pos, hm_unif⟩)).2
    rw [← rTow_sq_eq (p := p) (ε := ε) hm0]
    linarith [mul_le_mul_of_nonneg_left (show normalizedPLaplacian p φ y + C_tow *
      rTow(p, ε, m ε) ≤ -L₀ / 2 by linarith) (sq_nonneg rTow(p, ε, m ε)),
      show C_tow * rTow(p, ε, m ε) ^ 3 = rTow(p, ε, m ε) ^ 2 * (C_tow * rTow(p, ε, m ε)) by ring]
  have hcand_le : (posCand(d, p, ε, φ, y, m ε) - φ y) / ε ^ 2 ≤
      α * B₁' * (m ε) ^ (1 - α) + (1 - α) * (-L₀ / 2) * (m ε) ^ (-α) := by
    rw [div_le_iff₀ (sq_pos_of_pos hε.1)]
    linarith [posCand_sub_le_weighted hp φ y hsup_le htow_le,
      show ε ^ 2 * (α * (m ε) ^ (1 - α) * B₁' + (1 - α) * (m ε) ^ (-α) * (-L₀ / 2)) =
        (α * B₁' * (m ε) ^ (1 - α) + (1 - α) * (-L₀ / 2) * (m ε) ^ (-α)) * ε ^ 2 by ring]
  have hinf : avgOpPos d p m M ε φ y ≤ posCand(d, p, ε, φ, y, m ε) := by
    rw [avgOpPos_def]; exact csInf_le hbdd ⟨m ε, ⟨le_rfl, hmM⟩, rfl⟩
  have hdiv_le := div_le_div_of_nonneg_right (sub_le_sub_right hinf (φ y)) (sq_nonneg ε)
  linarith [show α * B₁' * (m ε) ^ (1 - α) < 1 from ht1_lt, (div_lt_iff₀ hcoeff_pos).mp hbig]

private lemma exists_approx_max_seq {d : ℕ} (b : Bool) {p : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {f g : Euc d → ℝ} {u : ℝ → Euc d → ℝ}
    (hu_loc : IsLocallyBoundedAlong (𝓝[>] 0) univ u)
    (hu_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧
      IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g (u ε))
    {x₀ : Euc d} (hx₀ : x₀ ∈ Ω) {R : ℝ} (hR : 0 < R)
    {φ : Euc d → ℝ} (hφ : ContDiffOn ℝ ∞ φ (ball x₀ R))
    (htouch : ∀ x ∈ (ball x₀ R \ {x₀}) ∩ Ω,
      φ x₀ - upperHalfRelaxedLimit (𝓝[>] 0) u x₀ ≤ φ x - upperHalfRelaxedLimit (𝓝[>] 0) u x) :
    ∃ r > 0, closedBall x₀ (2 * r) ⊆ Ω ∩ ball x₀ R ∧
      ∃ (εSeq : ℕ → ℝ) (ySeq : ℕ → Euc d),
        Tendsto εSeq atTop (𝓝[>] 0) ∧ Tendsto ySeq atTop (𝓝 x₀) ∧
        (∀ k : ℕ, 0 < εSeq k ∧ εSeq k < 1 ∧
          ySeq k ∈ closedBall x₀ (r / 2) ∧ ball (ySeq k) r ⊆ Ω ∩ ball x₀ R ∧
          truncLower p (εSeq k) ≤ truncUpper p (εSeq k) ∧
          rPos(p, εSeq k, truncUpper p (εSeq k)) < r / 2 ∧
          gammaParam d p * rTow(p, εSeq k, truncLower p (εSeq k)) < r / 2 ∧
          (let φt := fun x ↦ φ x + ‖x - x₀‖ ^ 4;
          -εSeq k ≤ (avgOpC b p (truncLower p) (truncUpper p) (εSeq k) φt f (ySeq k) -
            φt (ySeq k)) / (εSeq k) ^ 2 - signedPower p (f (ySeq k)))) := by
  classical
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨r₁, _, hr₁_sub⟩ :=
    Metric.isOpen_iff.mp (hΩ.inter isOpen_ball) x₀ ⟨hx₀, mem_ball_self hR⟩
  set r : ℝ := r₁ / 4; have hr : 0 < r := by positivity
  set K : Set (Euc d) := closedBall x₀ (2 * r)
  have hK_sub : K ⊆ Ω ∩ ball x₀ R := (closedBall_subset_ball (by dsimp [r]; linarith)).trans hr₁_sub
  have hK_ball : K ⊆ ball x₀ R := hK_sub.trans inter_subset_right
  set φt : Euc d → ℝ := fun x ↦ φ x + ‖x - x₀‖ ^ 4
  have hφt : ContDiffOn ℝ ∞ φt (ball x₀ R) := hφ.add (contDiff_quartic x₀).contDiffOn
  obtain ⟨Bφ, hBφ⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn
    (hφt.continuousOn.mono hK_ball)
  have hT := isTruncationPair_truncLower_truncUpper hp
  set u_bar := upperHalfRelaxedLimit (𝓝[>] 0) u
  have hφt0 : φt x₀ = φ x₀ := by simp [φt]
  have htouch_t : ∀ z ∈ K, u_bar z - φt z ≤ (u_bar x₀ - φt x₀) - ‖z - x₀‖ ^ 4 := fun z hz ↦ by
    rcases eq_or_ne z x₀ with rfl | hne
    · simp [φt]
    · have ht := htouch z ⟨⟨hK_ball hz, hne⟩, (hK_sub hz).1⟩; rw [hφt0]; dsimp [φt]; linarith
  obtain ⟨ε₀, x₀Seq, hε₀_lim, hx₀_lim, hu₀_lim⟩ :=
    exists_tendsto_of_upperHalfRelaxedLimit hu_loc (mem_univ x₀)
  have hε₀_nhds : Tendsto ε₀ atTop (𝓝 0) := hε₀_lim.mono_right nhdsWithin_le_nhds
  have hm_step : Tendsto (fun ε ↦ gammaParam d p * rTow(p, ε, truncLower p ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hT.tendsto_step_m.const_mul (gammaParam d p)
  have hev₀ := ((hε₀_lim.eventually eventually_mem_nhdsWithin).and
    (hε₀_nhds.eventually (Iio_mem_nhds one_pos))).and
    ((hx₀_lim.eventually (ball_mem_nhds x₀ (by positivity : 0 < 2 * r))).and
      ((hε₀_lim.eventually hu_sol).and ((hε₀_lim.eventually hT.eventually_le).and
        ((hε₀_lim.eventually (hT.tendsto_step_M.eventually (Iio_mem_nhds (half_pos hr)))).and
          (hε₀_lim.eventually (hm_step.eventually (Iio_mem_nhds (half_pos hr))))))))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev₀
  set ε₁ : ℕ → ℝ := fun k ↦ ε₀ (k + N₁); set x₁Seq : ℕ → Euc d := fun k ↦ x₀Seq (k + N₁)
  have hε₁_lim : Tendsto ε₁ atTop (𝓝[>] 0) := hε₀_lim.comp (tendsto_add_atTop_nat N₁)
  have hε₁_nhds : Tendsto ε₁ atTop (𝓝 0) := hε₀_nhds.comp (tendsto_add_atTop_nat N₁)
  have hx₁_lim : Tendsto x₁Seq atTop (𝓝 x₀) := hx₀_lim.comp (tendsto_add_atTop_nat N₁)
  have hu₁_lim : Tendsto (fun k ↦ u (ε₁ k) (x₁Seq k)) atTop (𝓝 (u_bar x₀)) :=
    hu₀_lim.comp (tendsto_add_atTop_nat N₁)
  have hprop₁ (k : ℕ) :=
    let h := hN₁ (k + N₁) (Nat.le_add_left N₁ k)
    And.intro h.1 (And.intro (ball_subset_closedBall h.2.1) h.2.2)
  have hstep : ∀ k : ℕ, ∃ y ∈ K,
      ∀ z ∈ K, u (ε₁ k) z - φt z ≤ u (ε₁ k) y - φt y + (ε₁ k) ^ 3 := fun k ↦ by
    obtain ⟨Bu, hBu⟩ := (hprop₁ k).2.2.1.1.bdd; set Fk : Euc d → ℝ := fun z ↦ u (ε₁ k) z - φt z
    have hbdd : BddAbove (Fk '' K) := ⟨Bu + Bφ, fun _ ⟨z, hz, h⟩ ↦ h ▸ by
      linarith [(abs_le.mp (hBu z)).2, abs_le.mp (by simpa [Real.norm_eq_abs] using hBφ z hz)]⟩
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_lt⟩ := exists_lt_of_lt_csSup
      ((nonempty_closedBall.mpr (by positivity)).image Fk)
      (sub_lt_self (sSup (Fk '' K)) (pow_pos (hprop₁ k).1.1 3))
    exact ⟨y, hy, fun z hz ↦ by
      have hle := le_csSup hbdd (mem_image_of_mem Fk hz); dsimp [Fk] at hle hy_lt; linarith⟩
  choose y₁ hy₁_mem hy₁_max using hstep
  have hy₁_lim : Tendsto y₁ atTop (𝓝 x₀) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    set Kδ : Set (Euc d) := K \ ball x₀ δ; set η : ℝ := δ ^ 4 / 2; have hη : 0 < η := by positivity
    have hpt : ∀ w : Kδ, ∃ U : Set (Euc d), IsOpen U ∧ (w : Euc d) ∈ U ∧
        ∃ A ∈ 𝓝[>] (0 : ℝ), ∀ ε ∈ A, ∀ z ∈ U, u ε z - φt z < (u_bar x₀ - φt x₀) - η := by
      intro ⟨w, hw⟩
      have hw_dist : δ ≤ ‖w - x₀‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hw.2
      have hpow4 : 2 * η ≤ ‖w - x₀‖ ^ 4 := by
        have := pow_le_pow_left₀ hδ.le hw_dist 4; dsimp [η]; linarith
      obtain ⟨A, hA, q, hq, hAq⟩ := Filter.eventually_prod_iff.mp
        (eventually_lt_of_upperHalfRelaxedLimit_lt hu_loc (mem_univ w)
          (b := u_bar x₀ - φt x₀ + φt w - 3 / 2 * η) (by linarith [htouch_t w hw.1]))
      have hq_φ : {z : Euc d | |φt z - φt w| < η / 2} ∈ 𝓝 w :=
        Metric.tendsto_nhds.mp (hφt.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (hK_ball hw.1))).tendsto (η / 2) (half_pos hη)
      obtain ⟨U, hU_sub, hU_open, hwU⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hq hq_φ)
      exact ⟨U, hU_open, hwU, {ε | A ε}, hA, fun ε hε z hz ↦ by
        have hφ_lt : |φt z - φt w| < η / 2 := (hU_sub hz).2
        linarith [hAq hε (hU_sub hz).1, (abs_lt.mp hφ_lt).1]⟩
    choose U hU_open hwU A hA hAU using hpt
    obtain ⟨t, ht_cov⟩ := ((isCompact_closedBall x₀ (2 * r)).diff isOpen_ball).elim_finite_subcover
      U hU_open (fun w hw ↦ mem_iUnion.mpr ⟨⟨w, hw⟩, hwU ⟨w, hw⟩⟩)
    have hx₁_val : Tendsto (fun k ↦ u (ε₁ k) (x₁Seq k) - φt (x₁Seq k) - (ε₁ k) ^ 3)
        atTop (𝓝 (u_bar x₀ - φt x₀)) := by
      simpa using (hu₁_lim.sub ((hφt.continuousOn.continuousAt
        (ball_mem_nhds x₀ hR)).tendsto.comp hx₁_lim)).sub (hε₁_nhds.pow 3)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hε₁_lim.eventually ((Filter.biInter_finset_mem t).mpr
      fun w _ ↦ hA w)).and (hx₁_val.eventually (Ioi_mem_nhds (a := u_bar x₀ - φt x₀ - η)
        (by linarith))))
    refine ⟨N, fun k hk ↦ by_contra fun hnot ↦ ?_⟩
    obtain ⟨w, hwt, hyU⟩ := mem_iUnion₂.mp (ht_cov ⟨hy₁_mem k, hnot⟩)
    linarith [hAU w (ε₁ k) (mem_iInter₂.mp (hN k hk).1 w hwt) (y₁ k) hyU, (hN k hk).2,
      hy₁_max k (x₁Seq k) (hprop₁ k).2.1]
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (hy₁_lim.eventually (closedBall_mem_nhds x₀ (half_pos hr)))
  set εSeq : ℕ → ℝ := fun k ↦ ε₁ (k + N₂); set ySeq : ℕ → Euc d := fun k ↦ y₁ (k + N₂)
  refine ⟨r, hr, hK_sub, εSeq, ySeq, hε₁_lim.comp (tendsto_add_atTop_nat N₂),
    hy₁_lim.comp (tendsto_add_atTop_nat N₂), fun k ↦ ?_⟩
  set j := k + N₂; have hj := hprop₁ j
  have hy_cb : y₁ j ∈ closedBall x₀ (r / 2) := hN₂ j (Nat.le_add_left N₂ k)
  have hy_ball : ball (y₁ j) r ⊆ Ω ∩ ball x₀ R :=
    (ball_subset_closedBall_two_mul hy_cb).trans hK_sub
  have hy_Ω : y₁ j ∈ Ω := (hy_ball (mem_ball_self hr)).1
  obtain ⟨hmeas, hBφ_y⟩ := ball_meas_and_bound hφt.continuousOn hK_ball hBφ
    (ball_subset_closedBall_two_mul hy_cb)
  set ξ : ℝ := u (ε₀ (j + N₁)) (y₁ j) - φt (y₁ j); set ηk : ℝ := (ε₀ (j + N₁)) ^ 3
  have hm0 : 0 < truncLower p (ε₀ (j + N₁)) := hT.m_pos hj.1.1
  have hR₁_le := hj.2.2.2.2.1.le.trans (half_lt_self hr).le
  have hR₂_le := hj.2.2.2.2.2.le.trans (half_lt_self hr).le
  have hmono := dppScheme_mono_ball_choice b (R := r) hp hj.1.1 hm0 hj.2.2.2.1 hR₁_le hR₂_le
    hy_Ω (φt (y₁ j) + ξ) hj.2.2.1.1.aestronglyMeasurable ((hmeas.add_const ξ).add_const ηk)
    ⟨hj.2.2.1.1.bdd.choose, fun y _ ↦ hj.2.2.1.1.bdd.choose_spec y⟩
    ⟨Bφ + |ξ| + ηk, fun z hz ↦ by
      have := abs_of_nonneg (pow_nonneg hj.1.1.le 3)
      linarith [hBφ_y z hz, abs_add_le (φt z + ξ) ηk, abs_add_le (φt z) ξ]⟩
    (fun z hz ↦ by linarith [hy₁_max j z (ball_subset_closedBall_two_mul hy_cb hz)])
    (f := f) (g := g)
  have hshift := dppScheme_shift_add_ball_choice b (R := r) hp hj.1.1 hm0 hj.2.2.2.1 hR₁_le hR₂_le
    hy_Ω (φt (y₁ j)) hmeas ⟨Bφ, hBφ_y⟩ ξ ηk (f := f) (g := g)
  rw [hshift, show φt (y₁ j) + ξ = u (ε₀ (j + N₁)) (y₁ j) by dsimp [ξ]; ring,
    (dppScheme_eq_zero_iff_isDPPSol hj.1.1.ne' (u (ε₀ (j + N₁)))).mpr hj.2.2.1.2 (y₁ j),
    dppScheme_of_mem hy_Ω, show ηk / (ε₀ (j + N₁)) ^ 2 = ε₀ (j + N₁) by
      dsimp [ηk]; field_simp [hj.1.1.ne']] at hmono
  have hgoal : -ε₀ (j + N₁) ≤
      (avgOpC b p (truncLower p) (truncUpper p) (ε₀ (j + N₁)) φt f (y₁ j) - φt (y₁ j)) /
        (ε₀ (j + N₁)) ^ 2 - signedPower p (f (y₁ j)) := by
    rw [sub_div] at hmono ⊢; linarith
  dsimp only [εSeq, ySeq, ε₁, j, φt] at hy_cb hy_ball hgoal ⊢
  exact ⟨hj.1.1, hj.1.2, hy_cb, hy_ball, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2, hgoal⟩

end Helpers

/-! ### Section 3: Barles–Souganidis Half-Relaxed Semilimit Sub- and Supersolutions
(`main.tex` L1561–1692) -/

section HalfRelaxedViscosity

private lemma tendsto_exp_err_zero {p : ℝ} (hp : 2 < p) {εSeq : ℕ → ℝ}
    (hε : Tendsto εSeq atTop (𝓝 0)) (C : ℝ) :
    Tendsto (fun k ↦ C * ((εSeq k) ^ (2 * (p - 2) / p) + (εSeq k) ^ (2 / (3 * p - 4))))
      atTop (𝓝 0) := by
  have rpow0 {q : ℝ} (hq : 0 < q) : Tendsto (fun k ↦ (εSeq k) ^ q) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ q) 0 := continuousAt_id.rpow_const (Or.inr hq.le)
    rw [ContinuousAt, Real.zero_rpow hq.ne'] at hc; exact hc.comp hε
  simpa using ((rpow0 (div_pos (by linarith) (by linarith))).add
    (rpow0 (div_pos two_pos (by linarith)))).const_mul C

private lemma div_sub_le_of_abs_sub_le {A φ ε J C E : ℝ} (hε : 0 < ε)
    (hbd : |A - φ - ε ^ 2 * J| ≤ ε ^ 2 * C * E) : (A - φ) / ε ^ 2 ≤ J + C * E := by
  rw [div_le_iff₀ (sq_pos_of_pos hε)]; nlinarith [(abs_le.mp hbd).2, sq_nonneg ε]

private lemma tendsto_avgOpPos_bound_zero {p : ℝ} (hp : 2 < p) {εSeq A B : ℕ → ℝ}
    (hε_lim : Tendsto εSeq atTop (𝓝[>] 0)) {A₀ B₀ : ℝ} (hAB : A₀ = 0 ∨ B₀ = 0)
    (hA_lim : Tendsto A atTop (𝓝 A₀)) (hB_lim : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun k ↦ (A k) ^ alphaParam p * (B k) ^ (1 - alphaParam p) +
      alphaParam p * A k * (truncLower p (εSeq k)) ^ (1 - alphaParam p) +
      (1 - alphaParam p) * B k * (truncUpper p (εSeq k)) ^ (-alphaParam p)) atTop (𝓝 0) := by
  have hT := isTruncationPair_truncLower_truncUpper hp
  have hα0 := alphaParam_pos hp; have h1α := one_sub_alphaParam_pos (by linarith : 1 < p)
  have hprod0 : A₀ ^ alphaParam p * B₀ ^ (1 - alphaParam p) = 0 := by
    rcases hAB with rfl | rfl <;> simp [Real.zero_rpow hα0.ne', Real.zero_rpow h1α.ne']
  simpa [hprod0] using (((hA_lim.rpow_const (Or.inr hα0.le)).mul
    (hB_lim.rpow_const (Or.inr h1α.le))).add ((hA_lim.const_mul (alphaParam p)).mul
      ((hT.tendsto_m_rpow_one_sub_alpha hp).comp hε_lim))).add
    ((hB_lim.const_mul (1 - alphaParam p)).mul ((hT.tendsto_M_rpow_neg_alpha hp).comp hε_lim))

private lemma le_of_avgOp_limit {d : ℕ} (isPosReg : Bool) (hd : 0 < d) {p R : ℝ} (hp : 2 < p)
    (hR : 0 < R) {x₀ : Euc d} {φt : Euc d → ℝ} (hφt : ContDiffOn ℝ 3 φt (ball x₀ R))
    (hg : ∇ φt x₀ ≠ 0) {εSeq : ℕ → ℝ} {ySeq : ℕ → Euc d}
    (hε_lim : Tendsto εSeq atTop (𝓝[>] 0)) (hy_lim : Tendsto ySeq atTop (𝓝 x₀))
    {f : Euc d → ℝ} (hf_lim : Tendsto (fun k ↦ f (ySeq k)) atTop (𝓝 (f x₀)))
    {Δ₀ : ℝ} (hΔ_lim : Tendsto (fun k ↦ classicalPLaplacian p φt (ySeq k)) atTop (𝓝 Δ₀))
    (hΔ_sgn : Bool.rec (Δ₀ < 0) (0 < Δ₀) isPosReg)
    (hstep : ∀ᶠ k in atTop, signedPower p (f (ySeq k)) - εSeq k ≤
      (Bool.rec (avgOpNeg d p (truncLower p) (truncUpper p) (εSeq k) φt (ySeq k))
        (avgOpPos d p (truncLower p) (truncUpper p) (εSeq k) φt (ySeq k)) isPosReg -
        φt (ySeq k)) / (εSeq k) ^ 2) : f x₀ ≤ Δ₀ := by
  obtain ⟨δ, hδ, ε_bar, hε_bar, C, _, _, hexp⟩ :=
    exists_uniform_expansion_closedBall hd hp hR hφt hg
  have hp_sub : (1 : ℝ) < p := by linarith
  have hε_nhds : Tendsto εSeq atTop (𝓝 0) := hε_lim.mono_right nhdsWithin_le_nhds
  have hΔ_ev : ∀ᶠ k in atTop, Bool.rec (classicalPLaplacian p φt (ySeq k) ≤ 0)
      (0 ≤ classicalPLaplacian p φt (ySeq k)) isPosReg := by
    cases isPosReg <;> [exact hΔ_lim.eventually (Iic_mem_nhds hΔ_sgn);
      exact hΔ_lim.eventually (Ici_mem_nhds hΔ_sgn)]
  have hle_seq : ∀ᶠ k in atTop, signedPower p (f (ySeq k)) - εSeq k ≤
      signedPower p (classicalPLaplacian p φt (ySeq k)) +
        C * ((εSeq k) ^ (2 * (p - 2) / p) + (εSeq k) ^ (2 / (3 * p - 4))) := by
    filter_upwards [hΔ_ev, hy_lim.eventually (closedBall_mem_nhds x₀ hδ),
      hε_lim.eventually (Ioo_mem_nhdsGT hε_bar), hstep] with k hΔ_k hy_k hε_k hsk
    refine hsk.trans ?_
    cases isPosReg <;>
      [exact div_sub_le_of_abs_sub_le hε_k.1 ((hexp (ySeq k) hy_k (εSeq k) hε_k).2.1 hΔ_k);
       exact div_sub_le_of_abs_sub_le hε_k.1 ((hexp (ySeq k) hy_k (εSeq k) hε_k).1 hΔ_k)]
  exact (strictMono_signedPower hp_sub).le_iff_le.mp <| le_of_tendsto_of_tendsto
    (by simpa using ((continuous_signedPower hp_sub).continuousAt.tendsto.comp hf_lim).sub hε_nhds)
    (by
      simpa using ((continuous_signedPower hp_sub).continuousAt.tendsto.comp hΔ_lim).add
        (tendsto_exp_err_zero hp hε_nhds C))
    hle_seq

private lemma contradict_case3_grad_zero {d : ℕ} (hd : 0 < d) {p R r : ℝ} (hp : 2 < p)
    (hR : 0 < R) (hr : 0 < r) {x₀ : Euc d} {φt f : Euc d → ℝ}
    (hφt : ContDiffOn ℝ ∞ φt (ball x₀ R)) (hK_ball : closedBall x₀ (2 * r) ⊆ ball x₀ R)
    (hg_t : ∇ φt x₀ = 0) (hf_pos : 0 < f x₀) {εSeq : ℕ → ℝ} {ySeq : ℕ → Euc d}
    (hε_lim : Tendsto εSeq atTop (𝓝[>] 0)) (hy_lim : Tendsto ySeq atTop (𝓝 x₀))
    (hf_lim : Tendsto (fun k ↦ f (ySeq k)) atTop (𝓝 (f x₀)))
    (hseq : ∀ k : ℕ, 0 < εSeq k ∧ ySeq k ∈ closedBall x₀ (r / 2) ∧
      truncLower p (εSeq k) ≤ truncUpper p (εSeq k) ∧
      rPos(p, εSeq k, truncUpper p (εSeq k)) < r / 2 ∧
      gammaParam d p * rTow(p, εSeq k, truncLower p (εSeq k)) < r / 2)
    (hpos_ev : ∀ᶠ k in atTop, signedPower p (f (ySeq k)) - εSeq k ≤
      (avgOpPos d p (truncLower p) (truncUpper p) (εSeq k) φt (ySeq k) - φt (ySeq k)) /
        (εSeq k) ^ 2) : False := by
  have hp_sub : (1 : ℝ) < p := by linarith
  have hT := isTruncationPair_truncLower_truncUpper hp
  obtain ⟨Bφ, hBφ⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn
    (hφt.continuousOn.mono hK_ball)
  have hφt_2r : ContDiffOn ℝ 2 φt (ball x₀ (2 * r)) :=
    (hφt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).mono (ball_subset_closedBall.trans hK_ball)
  have hb2 := bddAbove_supNormFDeriv hr (by linarith : r < 2 * r) hφt_2r
  set B₂ := supNormFDeriv 2 φt x₀ r; have hB₂ : 0 ≤ B₂ := hb2.2.1
  set B₀ : ℝ := (1 / 2 : ℝ) * B₂ * gammaParam d p ^ 2; have hB₀ : 0 ≤ B₀ := by positivity
  set A_seq : ℕ → ℝ := fun k ↦
    ‖∇ φt (ySeq k)‖ + (1 / 2 : ℝ) * B₂ * rPos(p, εSeq k, truncUpper p (εSeq k))
  have hm_step : Tendsto (fun ε ↦ gammaParam d p * rTow(p, ε, truncLower p ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hT.tendsto_step_m.const_mul (gammaParam d p)
  have hev3 := (hε_lim.eventually (hT.tendsto_step_M.eventually (Iio_mem_nhds
    (by positivity : 0 < r / 4)))).and ((hε_lim.eventually (hm_step.eventually (Iio_mem_nhds
    (by positivity : 0 < r / 4)))).and hpos_ev)
  have hle_seq : ∀ᶠ k in atTop, signedPower p (f (ySeq k)) - εSeq k ≤
      (A_seq k) ^ alphaParam p * B₀ ^ (1 - alphaParam p) +
        alphaParam p * (A_seq k) * (truncLower p (εSeq k)) ^ (1 - alphaParam p) +
        (1 - alphaParam p) * B₀ * (truncUpper p (εSeq k)) ^ (-alphaParam p) := by
    filter_upwards [hev3] with k ⟨hrM_lt, hrm_lt, hpos_k⟩
    obtain ⟨hε_k, hy_cb, hmM, hrM_r2, hrm_r2⟩ := hseq k
    have hm0 : 0 < truncLower p (εSeq k) := hT.m_pos hε_k
    have hy_r : ball (ySeq k) (r / 2) ⊆ ball x₀ r := fun z hz ↦ mem_ball.mpr
      (by linarith [dist_triangle z (ySeq k) x₀, mem_ball.mp hz, mem_closedBall.mp hy_cb])
    have hφt_yk := hφt_2r.mono (hy_r.trans (ball_subset_ball (by linarith)))
    have hsup2_k : supNormFDeriv 2 φt (ySeq k) ((r / 2) / 2) ≤ B₂ := by
      rw [supNormFDeriv_def]
      refine csSup_le ((nonempty_ball.mpr (by positivity)).image _) fun _ ⟨z, hz, h⟩ ↦ h ▸
        hb2.2.2 z (hy_r (ball_subset_ball (by linarith) hz))
    obtain ⟨hmeas, hBφ_y⟩ := ball_meas_and_bound hφt.continuousOn hK_ball hBφ
      (ball_subset_closedBall_two_mul hy_cb)
    have hA_nn : 0 ≤ A_seq k := add_nonneg (norm_nonneg _) (mul_nonneg (by positivity)
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hm0.trans_le hmM).le _)))
    have hpt : ∀ c ∈ Icc (truncLower p (εSeq k)) (truncUpper p (εSeq k)),
        posCand(d, p, εSeq k, φt, ySeq k, c) - φt (ySeq k) ≤ (εSeq k) ^ 2 *
          (alphaParam p * c ^ (1 - alphaParam p) * A_seq k +
            (1 - alphaParam p) * c ^ (-alphaParam p) * B₀) := fun c hc ↦ by
      have hc_pos : 0 < c := hm0.trans_le hc.1
      set r₁ := rPos(p, εSeq k, c); set r₂ := rTow(p, εSeq k, c)
      have hr₁_pos : 0 < r₁ := mul_pos (sq_pos_of_pos hε_k) (Real.rpow_pos_of_pos hc_pos _)
      have hr₁_le := rPos_mono (ε := εSeq k) (by linarith : 1 < p) hc_pos hc.2
      have hr₂_pos : 0 < r₂ := mul_pos hε_k (Real.rpow_pos_of_pos hc_pos _)
      have hγr₂ : gammaParam d p * r₂ < (r / 2) / 2 := (mul_le_mul_of_nonneg_left
        (rTow_anti hp hε_k.le hm0 hc.1) (gammaParam_nonneg d p)).trans_lt (by linarith)
      have hsup_le := sSup_sub_le_of_grad_bound hr₁_pos hr₁_le hB₂ le_rfl
        ((abs_sup_ball_sub_grad_le_of_contDiffOn_two (half_pos hr) (ySeq k) hφt_yk
          ⟨hr₁_pos, hr₁_le.trans_lt (by linarith)⟩).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsup2_k (by norm_num)) (sq_nonneg _)))
      have htow_le : tugOfWarMean d p r₂ φt (ySeq k) - φt (ySeq k) ≤
          (εSeq k) ^ 2 * c ^ (-alphaParam p) * B₀ := by
        refine ((abs_le.mp (abs_tugOfWarMean_sub_le_second_order hd hp.le (half_pos hr)
          hr₂_pos hγr₂ hφt_yk)).2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsup2_k (by norm_num)) (sq_nonneg _))).trans_eq ?_
        dsimp [r₂, B₀]; rw [mul_pow, rTow_sq_eq (p := p) (ε := εSeq k) hc_pos]; ring
      exact posCand_sub_le_weighted hp φt (ySeq k) hsup_le htow_le
    exact hpos_k.trans (avgOpPos_sub_div_sq_le_of_cand_bound (R := r) hp hε_k hm0 hmM
      (hrM_r2.le.trans (half_lt_self hr).le) (hrm_r2.le.trans (half_lt_self hr).le)
      hmeas hBφ_y hA_nn hB₀ hpt)
  have hgrad_lim : Tendsto (fun k ↦ ‖∇ φt (ySeq k)‖) atTop (𝓝 0) := by
    have hc := (continuousAt_gradient_of_contDiffOn hR
      (hφt.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞))).norm
    rw [ContinuousAt, hg_t, norm_zero] at hc
    exact hc.comp hy_lim
  have hA_lim : Tendsto A_seq atTop (𝓝 0) := by
    simpa [A_seq] using
      hgrad_lim.add ((hT.tendsto_step_M.comp hε_lim).const_mul ((1 / 2 : ℝ) * B₂))
  have hJle := le_of_tendsto_of_tendsto
    (by
      simpa using ((continuous_signedPower hp_sub).continuousAt.tendsto.comp hf_lim).sub
        (hε_lim.mono_right nhdsWithin_le_nhds))
    (tendsto_avgOpPos_bound_zero hp hε_lim (Or.inl rfl) hA_lim tendsto_const_nhds) hle_seq
  linarith [signedPower_zero hp_sub ▸ strictMono_signedPower hp_sub hf_pos]

private lemma contradict_case4_grad_ne_zero {d : ℕ} (hd : 0 < d) {p R r : ℝ} (hp : 2 < p)
    (hR : 0 < R) (hr : 0 < r) {x₀ : Euc d} {φt f : Euc d → ℝ}
    (hφt : ContDiffOn ℝ ∞ φt (ball x₀ R)) (hK_ball : closedBall x₀ (2 * r) ⊆ ball x₀ R)
    (hg_t : ∇ φt x₀ ≠ 0) (hf_pos : 0 < f x₀) {εSeq : ℕ → ℝ} {ySeq : ℕ → Euc d}
    (hε_lim : Tendsto εSeq atTop (𝓝[>] 0)) (hy_lim : Tendsto ySeq atTop (𝓝 x₀))
    (hf_lim : Tendsto (fun k ↦ f (ySeq k)) atTop (𝓝 (f x₀)))
    (hΔ_lim : Tendsto (fun k ↦ classicalPLaplacian p φt (ySeq k)) atTop (𝓝 0))
    (hseq : ∀ k : ℕ, 0 < εSeq k ∧ ySeq k ∈ closedBall x₀ (r / 2) ∧
      truncLower p (εSeq k) ≤ truncUpper p (εSeq k) ∧
      rPos(p, εSeq k, truncUpper p (εSeq k)) < r / 2 ∧
      gammaParam d p * rTow(p, εSeq k, truncLower p (εSeq k)) < r / 2)
    (hpos_ev : ∀ᶠ k in atTop, signedPower p (f (ySeq k)) - εSeq k ≤
      (avgOpPos d p (truncLower p) (truncUpper p) (εSeq k) φt (ySeq k) - φt (ySeq k)) /
        (εSeq k) ^ 2) : False := by
  have hp_sub : (1 : ℝ) < p := by linarith
  have hT := isTruncationPair_truncLower_truncUpper hp
  have hφt_cd3 : ContDiffOn ℝ 3 φt (ball x₀ R) := hφt.of_le (by norm_num : (3 : ℕ∞ω) ≤ ∞)
  obtain ⟨Bφ, hBφ⟩ := (isCompact_closedBall x₀ (2 * r)).exists_bound_of_continuousOn
    (hφt.continuousOn.mono hK_ball)
  obtain ⟨δ₁, hδ₁, ε_bar₁, hε_bar₁, C₁, _, _, hexp₁⟩ :=
    exists_uniform_expansion_closedBall hd hp hR hφt_cd3 hg_t
  obtain ⟨δ₂, hδ₂, B₁, B₂, r_unif, C_tow, _, hB₂, hr_unif, hC_tow, _, hg_bd, hgrad_err,
    htow_err⟩ := exists_uniform_bounds_grad_ne_zero hd hp hR hφt_cd3 hg_t
  set A_const : ℝ := B₁ + (1 / 2 : ℝ) * B₂ * (R / 8); have hA_const : 0 ≤ A_const := by positivity
  set B_seq : ℕ → ℝ := fun k ↦ C_tow * rTow(p, εSeq k, truncLower p (εSeq k))
  set U₁ : ℕ → ℝ := fun k ↦ signedPower p (classicalPLaplacian p φt (ySeq k)) +
    C₁ * ((εSeq k) ^ (2 * (p - 2) / p) + (εSeq k) ^ (2 / (3 * p - 4)))
  set U₂ : ℕ → ℝ := fun k ↦ A_const ^ alphaParam p * (B_seq k) ^ (1 - alphaParam p) +
    alphaParam p * A_const * (truncLower p (εSeq k)) ^ (1 - alphaParam p) +
    (1 - alphaParam p) * (B_seq k) * (truncUpper p (εSeq k)) ^ (-alphaParam p)
  have hev4 := (hy_lim.eventually (closedBall_mem_nhds x₀ hδ₁)).and
    ((hy_lim.eventually (closedBall_mem_nhds x₀ hδ₂)).and ((hε_lim.eventually
    (Ioo_mem_nhdsGT hε_bar₁)).and ((hε_lim.eventually (hT.tendsto_step_M.eventually
    (Iio_mem_nhds (by positivity : 0 < R / 8)))).and ((hε_lim.eventually
    (hT.tendsto_step_m.eventually (Iio_mem_nhds hr_unif))).and hpos_ev))))
  have hle_seq : ∀ᶠ k in atTop, signedPower p (f (ySeq k)) - εSeq k ≤ max (U₁ k) (U₂ k) := by
    filter_upwards [hev4] with k ⟨hy₁, hy₂, hε₁, hrM_R8, hrm_unif, hpos_k⟩
    obtain ⟨hε_k, hy_cb, hmM, hrM_r2, hrm_r2⟩ := hseq k
    rcases le_or_gt 0 (classicalPLaplacian p φt (ySeq k)) with hΔ_nn | hΔ_lt
    · exact (hpos_k.trans (div_sub_le_of_abs_sub_le hε_k
        ((hexp₁ (ySeq k) hy₁ (εSeq k) hε₁).1 hΔ_nn))).trans (le_max_left _ _)
    · have hm0 : 0 < truncLower p (εSeq k) := hT.m_pos hε_k
      have hB_nn : 0 ≤ B_seq k := mul_nonneg hC_tow (mul_nonneg hε_k.le (Real.rpow_nonneg hm0.le _))
      have hLn : normalizedPLaplacian p φt (ySeq k) ≤ 0 := by
        rw [classicalPLaplacian_eq_norm_rpow_mul_normalizedPLaplacian
          p φt (hg_bd (ySeq k) hy₂).1] at hΔ_lt
        exact (neg_of_mul_neg_right hΔ_lt (Real.rpow_nonneg (norm_nonneg _) _)).le
      obtain ⟨hmeas, hBφ_y⟩ := ball_meas_and_bound hφt.continuousOn hK_ball hBφ
        (ball_subset_closedBall_two_mul hy_cb)
      have hpt : ∀ c ∈ Icc (truncLower p (εSeq k)) (truncUpper p (εSeq k)),
          posCand(d, p, εSeq k, φt, ySeq k, c) - φt (ySeq k) ≤ (εSeq k) ^ 2 *
            (alphaParam p * c ^ (1 - alphaParam p) * A_const +
              (1 - alphaParam p) * c ^ (-alphaParam p) * B_seq k) := fun c hc ↦ by
        have hc_pos : 0 < c := hm0.trans_le hc.1
        set r₁ := rPos(p, εSeq k, c); set r₂ := rTow(p, εSeq k, c)
        have hr₁_pos : 0 < r₁ := mul_pos (sq_pos_of_pos hε_k) (Real.rpow_pos_of_pos hc_pos _)
        have hr₁_lt := (rPos_mono (ε := εSeq k) (by linarith) hc_pos hc.2).trans_lt hrM_R8
        have hr₂_pos : 0 < r₂ := mul_pos hε_k (Real.rpow_pos_of_pos hc_pos _)
        have hr₂_le := rTow_anti hp hε_k.le hm0 hc.1
        have hsup_le := sSup_sub_le_of_grad_bound hr₁_pos hr₁_lt.le hB₂ (hg_bd (ySeq k) hy₂).2
          (hgrad_err (ySeq k) hy₂ r₁ ⟨hr₁_pos, hr₁_lt⟩)
        have htow_le : tugOfWarMean d p r₂ φt (ySeq k) - φt (ySeq k) ≤
            (εSeq k) ^ 2 * c ^ (-alphaParam p) * B_seq k := by
          have ht_err :=
            (abs_le.mp (htow_err (ySeq k) hy₂ r₂ ⟨hr₂_pos, hr₂_le.trans_lt hrm_unif⟩)).2
          dsimp [B_seq]; rw [← rTow_sq_eq (p := p) (ε := εSeq k) hc_pos]
          linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r₂) hLn,
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₂_le hC_tow) (sq_nonneg r₂),
            show C_tow * r₂ ^ 3 = r₂ ^ 2 * (C_tow * r₂) by ring]
        exact posCand_sub_le_weighted hp φt (ySeq k) hsup_le htow_le
      exact (hpos_k.trans (avgOpPos_sub_div_sq_le_of_cand_bound (R := r) hp hε_k hm0 hmM
        (hrM_r2.le.trans (half_lt_self hr).le) (hrm_r2.le.trans (half_lt_self hr).le)
        hmeas hBφ_y hA_const hB_nn hpt)).trans (le_max_right _ _)
  have hε_nhds : Tendsto εSeq atTop (𝓝 0) := hε_lim.mono_right nhdsWithin_le_nhds
  have hU₁_lim : Tendsto U₁ atTop (𝓝 0) := by
    simpa [U₁, signedPower_zero hp_sub] using
      ((continuous_signedPower hp_sub).continuousAt.tendsto.comp hΔ_lim).add
        (tendsto_exp_err_zero hp hε_nhds C₁)
  have hU₂_lim := tendsto_avgOpPos_bound_zero hp hε_lim (Or.inr rfl)
    (tendsto_const_nhds (x := A_const))
    (by simpa [B_seq] using (hT.tendsto_step_m.comp hε_lim).const_mul C_tow)
  have hJle := le_of_tendsto_of_tendsto
    (by
      simpa using ((continuous_signedPower hp_sub).continuousAt.tendsto.comp hf_lim).sub hε_nhds)
    (by simpa using hU₁_lim.max hU₂_lim) hle_seq
  linarith [signedPower_zero hp_sub ▸ strictMono_signedPower hp_sub hf_pos]

private lemma isPLaplaceSubsolOn_upperHalfRelaxedLimit {d : ℕ} (b : Bool) (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) {u : ℝ → Euc d → ℝ}
    (hu_loc : IsLocallyBoundedAlong (𝓝[>] 0) univ u)
    (hu_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧
      IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g (u ε)) :
    IsPLaplaceSubsolOn p Ω f (upperHalfRelaxedLimit (𝓝[>] 0) u) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rw [isPLaplaceSubsolOn_iff_ball_smooth_ne_zero hd hp]; intro x₀ hx₀ R hR φ hφ htouch hf0
  obtain ⟨r, hr, hK_sub, εSeq, ySeq, hε_lim, hy_lim, hseq⟩ :=
    exists_approx_max_seq b hp hΩ hu_loc hu_sol hx₀ hR hφ htouch
  set φt : Euc d → ℝ := fun x ↦ φ x + ‖x - x₀‖ ^ 4
  have hφt : ContDiffOn ℝ ∞ φt (ball x₀ R) := hφ.add (contDiff_quartic x₀).contDiffOn
  have hφ_cd2 : ContDiffAt ℝ 2 φ x₀ := (hφ.of_le (by norm_num)).contDiffAt (ball_mem_nhds x₀ hR)
  have hφt_cd3 : ContDiffOn ℝ 3 φt (ball x₀ R) := hφt.of_le (by norm_num)
  have hgrad_eq := gradient_add_quartic (hφ_cd2.differentiableAt (by decide))
  have hΔ_eq := classicalPLaplacian_add_quartic p hφ_cd2
  have hf_lim : Tendsto (fun k ↦ f (ySeq k)) atTop (𝓝 (f x₀)) :=
    (hf_cont x₀ (subset_closure hx₀)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨hy_lim, Eventually.of_forall fun k ↦ subset_closure
        ((hK_sub (mem_closedBall.mpr (by linarith [mem_closedBall.mp (hseq k).2.2.1]))).1)⟩
  have hΔ_lim : Tendsto (fun k ↦ classicalPLaplacian p φt (ySeq k)) atTop
      (𝓝 (classicalPLaplacian p φ x₀)) := by
    rw [← hΔ_eq]
    exact (continuousAt_classicalPLaplacian hp hR (hφt.of_le (by norm_num))).tendsto.comp hy_lim
  have hp_sub : (1 : ℝ) < p := by linarith
  have hT := isTruncationPair_truncLower_truncUpper hp
  have hseq' (k : ℕ) := And.intro (hseq k).1 (And.intro (hseq k).2.2.1
    (And.intro (hseq k).2.2.2.2.1 (And.intro (hseq k).2.2.2.2.2.1 (hseq k).2.2.2.2.2.2.1)))
  have havg_pos_of {k : ℕ} (hk : isPos b (f (ySeq k))) : signedPower p (f (ySeq k)) - εSeq k ≤
      (avgOpPos d p (truncLower p) (truncUpper p) (εSeq k) φt (ySeq k) - φt (ySeq k)) /
        (εSeq k) ^ 2 := by
    have hsk := (hseq k).2.2.2.2.2.2.2; dsimp only at hsk; rw [avgOpC_eq_pos b hk] at hsk; linarith
  have havg_neg_of {k : ℕ} (hk : ¬ isPos b (f (ySeq k))) : signedPower p (f (ySeq k)) - εSeq k ≤
      (avgOpNeg d p (truncLower p) (truncUpper p) (εSeq k) φt (ySeq k) - φt (ySeq k)) /
        (εSeq k) ^ 2 := by
    have hsk := (hseq k).2.2.2.2.2.2.2; dsimp only at hsk; rw [avgOpC_eq_neg b hk] at hsk; linarith
  have hpos_of_gt {s : ℝ} (hs : 0 < s) : isPos b s := by cases b <;> [exact hs; exact hs.le]
  by_cases hf_ge : 0 ≤ f x₀
  · rcases lt_trichotomy 0 (classicalPLaplacian p φ x₀) with hΔ_pos | hΔ_zero | hΔ_neg
    · rcases hf_ge.eq_or_lt with _ | hf_pos; · linarith
      exact le_of_avgOp_limit true hd hp hR hφt_cd3 (by
          rw [hgrad_eq]; exact grad_ne_zero_of_classicalPLaplacian_ne hp hΔ_pos.ne')
        hε_lim hy_lim hf_lim hΔ_lim hΔ_pos
        ((hf_lim.eventually (Ioi_mem_nhds hf_pos)).mono fun _ hk ↦ havg_pos_of (hpos_of_gt hk))
    · rcases hf_ge.eq_or_lt with _ | hf_pos; · linarith
      have hpos_ev := (hf_lim.eventually (Ioi_mem_nhds hf_pos)).mono
        fun _ hk ↦ havg_pos_of (hpos_of_gt hk)
      by_cases hg : ∇ φ x₀ = 0
      · exact (contradict_case3_grad_zero hd hp hR hr hφt (hK_sub.trans inter_subset_right)
          (by rw [hgrad_eq, hg]) hf_pos hε_lim hy_lim hf_lim hseq' hpos_ev).elim
      · exact (contradict_case4_grad_ne_zero hd hp hR hr hφt (hK_sub.trans inter_subset_right)
          (by rwa [hgrad_eq]) hf_pos hε_lim hy_lim hf_lim (hΔ_zero ▸ hΔ_lim) hseq' hpos_ev).elim
    · exfalso
      obtain ⟨δ, hδ, ε_bar, hε_bar, _, hneg1⟩ :=
        avgOpPos_sub_div_sq_le_neg_one_of_neg_pLaplacian hd hp hR hT hφt_cd3 (by rwa [hΔ_eq])
      have hev_not_pos : ∀ᶠ k in atTop, ¬ isPos b (f (ySeq k)) := by
        filter_upwards [hy_lim.eventually (closedBall_mem_nhds x₀ hδ),
          hε_lim.eventually (Ioo_mem_nhdsGT hε_bar)] with k hy_k hε_k hpos_k
        have hpos_le : 0 ≤ f (ySeq k) := by cases b <;> [exact hpos_k.le; exact hpos_k]
        have hJ_nn : 0 ≤ signedPower p (f (ySeq k)) :=
          signedPower_zero hp_sub ▸ (strictMono_signedPower hp_sub).monotone hpos_le
        linarith [(hseq k).2.1, hneg1 (ySeq k) hy_k (εSeq k) hε_k, havg_pos_of hpos_k]
      have hle := le_of_avgOp_limit false hd hp hR hφt_cd3
        (by rw [hgrad_eq]; exact grad_ne_zero_of_classicalPLaplacian_ne hp hΔ_neg.ne)
        hε_lim hy_lim hf_lim hΔ_lim hΔ_neg (hev_not_pos.mono fun _ hk ↦ havg_neg_of hk)
      linarith
  · have hf_neg : f x₀ < 0 := lt_of_not_ge hf_ge
    rcases le_or_gt 0 (classicalPLaplacian p φ x₀) with hΔ_nn | hΔ_neg
    · linarith
    · exact le_of_avgOp_limit false hd hp hR hφt_cd3
        (by rw [hgrad_eq]; exact grad_ne_zero_of_classicalPLaplacian_ne hp hΔ_neg.ne)
        hε_lim hy_lim hf_lim hΔ_lim hΔ_neg ((hf_lim.eventually (Iio_mem_nhds hf_neg)).mono fun _
          hk ↦ havg_neg_of (by cases b <;> [exact hk.not_gt; exact hk.not_ge]))

private lemma isPLaplaceSupersolOn_lowerHalfRelaxedLimit {d : ℕ} (b : Bool) (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : IsOpen Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) {u : ℝ → Euc d → ℝ}
    (hu_loc : IsLocallyBoundedAlong (𝓝[>] 0) univ u)
    (hu_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧
      IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g (u ε)) :
    IsPLaplaceSupersolOn p Ω f (lowerHalfRelaxedLimit (𝓝[>] 0) u) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd; have : Nontrivial (Euc d) := inferInstance
  rw [isPLaplaceSupersolOn_iff_subsol_neg,
    show -lowerHalfRelaxedLimit (𝓝[>] 0) u = upperHalfRelaxedLimit (𝓝[>] 0) (fun ε x ↦ -u ε x) from
      funext fun x ↦ (upperHalfRelaxedLimit_neg hu_loc (mem_univ x)).symm]
  refine isPLaplaceSubsolOn_upperHalfRelaxedLimit (!b) hd hp hΩ (g := -g) hf_cont.neg hu_loc.neg
    (hu_sol.mono fun ε ⟨hbb, hsol⟩ ↦ ⟨hbb.neg, ?_⟩)
  cases b <;> [exact (isDPPSol_avgOpUpper_neg_iff (by linarith)).mpr hsol;
    exact (isDPPSol_avgOpLower_neg_iff (by linarith)).mpr hsol]

private lemma uniform_bdd_and_locallyBounded_of_dppSol {d : ℕ} (b : Bool) (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg)
    {u : ℝ → Euc d → ℝ} (hu_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧
      IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g (u ε)) :
    ∃ T > 0, IsLocallyBoundedAlong (𝓝[>] 0) univ u ∧
      (∀ x : Euc d, |upperHalfRelaxedLimit (𝓝[>] 0) u x| ≤ T) ∧
      (∀ x : Euc d, |lowerHalfRelaxedLimit (𝓝[>] 0) u x| ≤ T) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨_, hbddΩ, _, _, _⟩ := (hasUniformExteriorBall_def Ω).mp hΩ
  obtain ⟨Bf, hBf⟩ := hbddΩ.isCompact_closure.exists_bound_of_continuousOn hf_cont
  have hf_bdd : ∃ Bf' : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf' :=
    ⟨Bf, fun x hx ↦ by simpa [Real.norm_eq_abs] using hBf x (subset_closure hx)⟩
  have hT := isTruncationPair_truncLower_truncUpper hp
  obtain ⟨ε₀, hε₀, T, hTpos, hbd⟩ : ∃ ε₀ > 0, ∃ T > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ v : Euc d → ℝ,
      IsBoundedBorel v → IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g v →
      ∀ x : Euc d, |v x| ≤ T := by
    cases b <;> [exact dpp_uniform_bound_lower hd hp hT hbddΩ hf_bdd hg_bdd;
      exact dpp_uniform_bound_upper hd hp hT hbddΩ hf_bdd hg_bdd]
  obtain ⟨ε₁, hε₁, hu₁⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hu_sol)
  have hε₂ : 0 < min ε₀ ε₁ := lt_min hε₀ hε₁
  have hbd_u : ∀ ε ∈ Ioo 0 (min ε₀ ε₁), ∀ x : Euc d, |u ε x| ≤ T := fun ε hε x ↦
    let h := hu₁
      (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
        exact hε.2.trans_le (min_le_right _ _))
      hε.1
    hbd ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ (u ε) h.1 h.2 x
  have hu_loc := isLocallyBoundedAlong_of_uniform_bdd hε₂ hbd_u
  have hhi : ∀ x : Euc d, upperHalfRelaxedLimit (𝓝[>] 0) u x ≤ T := fun x ↦
    upperHalfRelaxedLimit_le_of_eventually_le hu_loc (mem_univ x)
      (mem_of_superset (Filter.prod_mem_prod (Ioo_mem_nhdsGT hε₂) univ_mem)
        fun q hq ↦ (le_abs_self _).trans (hbd_u q.1 hq.1 q.2))
  have hlo : ∀ x : Euc d, -T ≤ lowerHalfRelaxedLimit (𝓝[>] 0) u x := fun x ↦
    le_lowerHalfRelaxedLimit_of_eventually_le hu_loc (mem_univ x)
      (mem_of_superset (Filter.prod_mem_prod (Ioo_mem_nhdsGT hε₂) univ_mem)
        fun q hq ↦ (abs_le.mp (hbd_u q.1 hq.1 q.2)).1)
  refine ⟨T, hTpos, hu_loc, fun x ↦ abs_le.mpr ⟨?_, hhi x⟩, fun x ↦ abs_le.mpr ⟨hlo x, ?_⟩⟩ <;>
    linarith [hlo x, hhi x, lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit hu_loc (mem_univ x)]

private lemma isDirichletPLaplaceSubsol_upperHalfRelaxedLimit_choice {d : ℕ} (b : Bool)
    (hd : 0 < d) {p : ℝ} (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω)
    {f g : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧
      IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g (u ε)) :
    IsDirichletPLaplaceSubsol p Ω f g (upperHalfRelaxedLimit (𝓝[>] 0) u) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨hΩ_open, _, _, _, _⟩ := (hasUniformExteriorBall_def Ω).mp hΩ
  obtain ⟨T, _, hu_loc, hbd_bar, _⟩ :=
    uniform_bdd_and_locallyBounded_of_dppSol b hd hp hΩ hf_cont hg_bdd hu_sol
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨T, fun _ ⟨x, _, hx⟩ ↦
      by simpa [Real.norm_eq_abs, ← hx] using hbd_bar x⟩,
    (upperSemicontinuousOn_upperHalfRelaxedLimit isOpen_univ hu_loc).mono (subset_univ _),
    isPLaplaceSubsolOn_upperHalfRelaxedLimit b hd hp hΩ_open hf_cont hu_loc hu_sol, fun x₀ hx₀ ↦ ?_⟩
  have hT := isTruncationPair_truncLower_truncUpper hp; rw [upperHalfRelaxedLimit_apply]
  cases b <;> [exact dpp_boundary_limsup_le_lower hd hp hT hΩ hf_cont hg_cont hg_bdd hu_sol hx₀;
    exact dpp_boundary_limsup_le_upper hd hp hT hΩ hf_cont hg_cont hg_bdd hu_sol hx₀]

private lemma isDirichletPLaplaceSupersol_lowerHalfRelaxedLimit_choice {d : ℕ} (b : Bool)
    (hd : 0 < d) {p : ℝ} (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω)
    {f g : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧
      IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g (u ε)) :
    IsDirichletPLaplaceSupersol p Ω f g (lowerHalfRelaxedLimit (𝓝[>] 0) u) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨hΩ_open, _, _, _, _⟩ := (hasUniformExteriorBall_def Ω).mp hΩ
  obtain ⟨T, _, hu_loc, _, hbd_under⟩ :=
    uniform_bdd_and_locallyBounded_of_dppSol b hd hp hΩ hf_cont hg_bdd hu_sol
  refine ⟨isBounded_iff_forall_norm_le.mpr ⟨T, fun _ ⟨x, _, hx⟩ ↦
      by simpa [Real.norm_eq_abs, ← hx] using hbd_under x⟩,
    (lowerSemicontinuousOn_lowerHalfRelaxedLimit isOpen_univ hu_loc).mono (subset_univ _),
    isPLaplaceSupersolOn_lowerHalfRelaxedLimit b hd hp hΩ_open hf_cont hu_loc hu_sol,
    fun x₀ hx₀ ↦ ?_⟩
  have hT := isTruncationPair_truncLower_truncUpper hp; rw [lowerHalfRelaxedLimit_apply]
  cases b <;> [exact dpp_boundary_le_liminf_lower hd hp hT hΩ hf_cont hg_cont hg_bdd hu_sol hx₀;
    exact dpp_boundary_le_liminf_upper hd hp hT hΩ hf_cont hg_cont hg_bdd hu_sol hx₀]

/-- **Barles–Souganidis half-relaxed upper semilimit subsolution (upper operator)**
(`main.tex` L1561–1652, L1689). -/
theorem isDirichletPLaplaceSubsol_upperHalfRelaxedLimit_upper {d : ℕ} (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧
      IsDPPSol (avgOpUpper d p (truncLower p) (truncUpper p) ε) p ε Ω f g (u ε)) :
    IsDirichletPLaplaceSubsol p Ω f g (upperHalfRelaxedLimit (𝓝[>] 0) u) :=
  isDirichletPLaplaceSubsol_upperHalfRelaxedLimit_choice true hd hp hΩ hf_cont hg_cont hg_bdd hu_sol

/-- **Barles–Souganidis half-relaxed upper semilimit subsolution (lower operator)**
(`main.tex` L1561–1652, L1689). -/
theorem isDirichletPLaplaceSubsol_upperHalfRelaxedLimit_lower {d : ℕ} (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧
      IsDPPSol (avgOpLower d p (truncLower p) (truncUpper p) ε) p ε Ω f g (u ε)) :
    IsDirichletPLaplaceSubsol p Ω f g (upperHalfRelaxedLimit (𝓝[>] 0) u) :=
  isDirichletPLaplaceSubsol_upperHalfRelaxedLimit_choice false hd hp hΩ hf_cont hg_cont hg_bdd
    hu_sol

/-- **Barles–Souganidis half-relaxed lower semilimit supersolution (upper operator)**
(`main.tex` L1656–1691). -/
theorem isDirichletPLaplaceSupersol_lowerHalfRelaxedLimit_upper {d : ℕ} (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧
      IsDPPSol (avgOpUpper d p (truncLower p) (truncUpper p) ε) p ε Ω f g (u ε)) :
    IsDirichletPLaplaceSupersol p Ω f g (lowerHalfRelaxedLimit (𝓝[>] 0) u) :=
  isDirichletPLaplaceSupersol_lowerHalfRelaxedLimit_choice true hd hp hΩ hf_cont hg_cont hg_bdd
    hu_sol

/-- **Barles–Souganidis half-relaxed lower semilimit supersolution (lower operator)**
(`main.tex` L1656–1691). -/
theorem isDirichletPLaplaceSupersol_lowerHalfRelaxedLimit_lower {d : ℕ} (hd : 0 < d) {p : ℝ}
    (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {u : ℝ → Euc d → ℝ}
    (hu_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u ε) ∧
      IsDPPSol (avgOpLower d p (truncLower p) (truncUpper p) ε) p ε Ω f g (u ε)) :
    IsDirichletPLaplaceSupersol p Ω f g (lowerHalfRelaxedLimit (𝓝[>] 0) u) :=
  isDirichletPLaplaceSupersol_lowerHalfRelaxedLimit_choice false hd hp hΩ hf_cont hg_cont hg_bdd
    hu_sol

end HalfRelaxedViscosity

/-! ### Section 4: Uniform Convergence and Theorem 2.4 (`thm:DPPexsandconv`, `main.tex` L733–749) -/

section UniformConvergence

private lemma tendstoUniformlyOn_of_eq_halfRelaxedLimit {d : ℕ} {Ω : Set (Euc d)}
    (hbddΩ : Bornology.IsBounded Ω) {u : ℝ → Euc d → ℝ}
    (hu_loc : IsLocallyBoundedAlong (𝓝[>] 0) univ u) {w : Euc d → ℝ}
    (hw_cont : ContinuousOn w (closure Ω))
    (hlo : EqOn (lowerHalfRelaxedLimit (𝓝[>] 0) u) w (closure Ω))
    (hhi : EqOn (upperHalfRelaxedLimit (𝓝[>] 0) u) w (closure Ω)) :
    TendstoUniformlyOn u w (𝓝[>] 0) (closure Ω) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  have hpt : ∀ x : closure Ω, ∃ U : Set (Euc d), IsOpen U ∧ (x : Euc d) ∈ U ∧
      ∃ A ∈ 𝓝[>] (0 : ℝ), ∀ ε ∈ A, ∀ y ∈ U, y ∈ closure Ω → dist (w y) (u ε y) < η := by
    intro ⟨x, hxcl⟩
    obtain ⟨p₁, hp₁, q₁, hq₁, hpq₁⟩ := Filter.eventually_prod_iff.mp
      (eventually_lt_of_upperHalfRelaxedLimit_lt hu_loc (mem_univ x)
        (b := w x + η / 2) (by rw [hhi hxcl]; linarith))
    obtain ⟨p₂, hp₂, q₂, hq₂, hpq₂⟩ := Filter.eventually_prod_iff.mp
      (eventually_gt_of_lt_lowerHalfRelaxedLimit hu_loc (mem_univ x)
        (a := w x - η / 2) (by rw [hlo hxcl]; linarith))
    obtain ⟨δw, hδw, hδw_lt⟩ := Metric.continuousWithinAt_iff.mp
      (hw_cont.continuousWithinAt hxcl) (η / 2) (half_pos hη)
    obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hq₁ hq₂)
    refine ⟨U₀ ∩ ball x δw, hU₀_open.inter isOpen_ball, ⟨hxU₀, mem_ball_self hδw⟩,
      {ε | p₁ ε ∧ p₂ ε}, Filter.inter_mem hp₁ hp₂, fun ε hε y hyU hycl ↦ ?_⟩
    have h1 := hpq₁ hε.1 (hU₀_sub hyU.1).1; have h2 := hpq₂ hε.2 (hU₀_sub hyU.1).2
    have h3 := hδw_lt hycl hyU.2; rw [Real.dist_eq, abs_lt] at h3 ⊢; constructor <;> linarith
  choose U hU_open hxU A hA hAU using hpt
  obtain ⟨t, ht_cov⟩ := hbddΩ.isCompact_closure.elim_finite_subcover U hU_open
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  filter_upwards [(Filter.biInter_finset_mem t).mpr fun x _ ↦ hA x] with ε hε y hycl
  obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht_cov hycl)
  exact hAU x ε (mem_iInter₂.mp hε x hxt) y hyU hycl

private lemma dpp_convergence_choice {d : ℕ} (b : Bool) (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) {uFam : ℝ → Euc d → ℝ}
    (hu_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (uFam ε) ∧
      IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g (uFam ε)) :
    IsDirichletPLaplaceSol p Ω f g (upperHalfRelaxedLimit (𝓝[>] 0) uFam) ∧
      TendstoUniformlyOn uFam (upperHalfRelaxedLimit (𝓝[>] 0) uFam) (𝓝[>] 0) (closure Ω) := by
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd; have : Nontrivial (Euc d) := inferInstance
  obtain ⟨hΩ_open, hbddΩ, _, _, _⟩ := (hasUniformExteriorBall_def Ω).mp hΩ
  obtain ⟨_, _, hu_loc, _, _⟩ :=
    uniform_bdd_and_locallyBounded_of_dppSol b hd hp hΩ hf_cont hg_bdd hu_sol
  have hsub := isDirichletPLaplaceSubsol_upperHalfRelaxedLimit_choice
    b hd hp hΩ hf_cont hg_cont hg_bdd hu_sol
  have hsup := isDirichletPLaplaceSupersol_lowerHalfRelaxedLimit_choice
    b hd hp hΩ hf_cont hg_cont hg_bdd hu_sol
  set u_bar := upperHalfRelaxedLimit (𝓝[>] 0) uFam
  set u_under := lowerHalfRelaxedLimit (𝓝[>] 0) uFam
  have hcomp : ∀ x ∈ closure Ω, u_bar x ≤ u_under x :=
    Viscosity.pLaplace_comparison hp hΩ_open hbddΩ hf_cont hsub.uscOn hsup.lscOn
      hsub.bddOn.bddBelow hsup.bddOn.bddAbove hsub.subsolOn hsup.supersolOn
      fun x hx ↦ (hsub.le_on_frontier x hx).trans (hsup.ge_on_frontier x hx)
  have h_eq : EqOn u_under u_bar (closure Ω) := fun x hx ↦
    le_antisymm (lowerHalfRelaxedLimit_le_upperHalfRelaxedLimit hu_loc (mem_univ x)) (hcomp x hx)
  have hsup_bar : IsDirichletPLaplaceSupersol p Ω f g u_bar := by
    refine ⟨h_eq.image_eq ▸ hsup.bddOn, fun x hx a ha ↦ ?_, ?_,
      fun x hx ↦ (hsup.ge_on_frontier x hx).trans_eq (h_eq (frontier_subset_closure hx))⟩
    · change a < u_bar x at ha; rw [← h_eq hx] at ha
      filter_upwards [hsup.lscOn x hx a ha, self_mem_nhdsWithin] with y hy hycl; rwa [← h_eq hycl]
    · rw [isPLaplaceSupersolOn_iff_ball_smooth_ne_zero hd hp]; intro x₀ hx₀ R hR φ hφ hdiff hf0
      exact (isPLaplaceSupersolOn_iff_ball_smooth_ne_zero hd hp).mp hsup.supersolOn x₀ hx₀ R hR φ
        hφ (fun x hx ↦ by
          rw [h_eq (subset_closure hx.2), h_eq (subset_closure hx₀)]; exact hdiff x hx) hf0
  have hsol := isDirichletPLaplaceSol_iff.mpr ⟨hsub, hsup_bar⟩
  exact ⟨hsol, tendstoUniformlyOn_of_eq_halfRelaxedLimit hbddΩ hu_loc hsol.continuousOn h_eq
    (fun _ _ ↦ rfl)⟩

private lemma dpp_existsUnique_and_tendstoUniformlyOn_choice {d : ℕ} (b : Bool) (hd : 0 < d)
    {p : ℝ} (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    (∀ ε ∈ Ioc (0 : ℝ) 1, ∃! u_ε : Euc d → ℝ, IsBoundedBorel u_ε ∧
      IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g u_ε) ∧
    ∃ u : Euc d → ℝ, IsDirichletPLaplaceSol p Ω f g u ∧
      (∀ v : Euc d → ℝ, IsDirichletPLaplaceSol p Ω f g v → EqOn v u (closure Ω)) ∧
      ∀ uFam : ℝ → Euc d → ℝ,
        (∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (uFam ε) ∧
          IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g (uFam ε)) →
        TendstoUniformlyOn uFam u (𝓝[>] 0) (closure Ω) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd; have : Nontrivial (Euc d) := inferInstance
  obtain ⟨hΩ_open, hbddΩ, _, _, _⟩ := (hasUniformExteriorBall_def Ω).mp hΩ
  have hgm := measurable_indicator_of_continuousOn hΩ_open.measurableSet.compl hg_cont
  have huniq : ∀ ε ∈ Ioc (0 : ℝ) 1, ∃! u_ε : Euc d → ℝ, IsBoundedBorel u_ε ∧
      IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g u_ε := fun ε hε ↦ by
    cases b <;> [exact existsUnique_dppSol_trunc_lower hd hp hΩ_open hbddΩ hε hf_cont hgm hg_bdd;
      exact existsUnique_dppSol_trunc_upper hd hp hΩ_open hbddΩ hε hf_cont hgm hg_bdd]
  let u₀Fam : ℝ → Euc d → ℝ := fun ε ↦ if hε : ε ∈ Ioc (0 : ℝ) 1 then (huniq ε hε).choose else 0
  have hu₀_sol : ∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (u₀Fam ε) ∧
      IsDPPSol (avgOpC b p (truncLower p) (truncUpper p) ε) p ε Ω f g (u₀Fam ε) := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
    dsimp only [u₀Fam]; split_ifs with h <;>
      [exact (huniq ε h).choose_spec.1; exact absurd ⟨hε.1, hε.2.le⟩ h]
  obtain ⟨hsol, _⟩ := dpp_convergence_choice b hd hp hΩ hf_cont hg_cont hg_bdd hu₀_sol
  set u := upperHalfRelaxedLimit (𝓝[>] 0) u₀Fam
  have hv_uniq : ∀ v : Euc d → ℝ, IsDirichletPLaplaceSol p Ω f g v → EqOn v u (closure Ω) :=
    fun v hv ↦ Viscosity.pLaplace_dirichlet_unique hp hΩ_open hbddΩ hf_cont hv.continuousOn
      hsol.continuousOn hv.solOn hsol.solOn
      fun x hx ↦ by rw [hv.eq_on_frontier x hx, hsol.eq_on_frontier x hx]
  refine ⟨huniq, u, hsol, hv_uniq, fun uFam hu_sol ↦ ?_⟩
  obtain ⟨hsol_F, hunif_F⟩ := dpp_convergence_choice b hd hp hΩ hf_cont hg_cont hg_bdd hu_sol
  exact hunif_F.congr_right (hv_uniq _ hsol_F)

/-- **Theorem 2.4 (`thm:DPPexsandconv`, upper operator)** (`main.tex` L733–749):
unique bounded Borel DPP solutions $u_\varepsilon$ for $\overline{\mathcal{A}}_\varepsilon$
and uniform convergence on $\overline{\Omega}$ to the unique continuous viscosity solution $u$. -/
theorem dpp_existsUnique_and_tendstoUniformlyOn_upper {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    (∀ ε ∈ Ioc (0 : ℝ) 1, ∃! u_ε : Euc d → ℝ, IsBoundedBorel u_ε ∧
      IsDPPSol (avgOpUpper d p (truncLower p) (truncUpper p) ε) p ε Ω f g u_ε) ∧
    ∃ u : Euc d → ℝ, IsDirichletPLaplaceSol p Ω f g u ∧
      (∀ v : Euc d → ℝ, IsDirichletPLaplaceSol p Ω f g v → EqOn v u (closure Ω)) ∧
      ∀ uFam : ℝ → Euc d → ℝ,
        (∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (uFam ε) ∧
          IsDPPSol (avgOpUpper d p (truncLower p) (truncUpper p) ε) p ε Ω f g (uFam ε)) →
        TendstoUniformlyOn uFam u (𝓝[>] 0) (closure Ω) :=
  dpp_existsUnique_and_tendstoUniformlyOn_choice true hd hp hΩ hf_cont hg_cont hg_bdd

/-- **Theorem 2.4 (`thm:DPPexsandconv`, lower operator)** (`main.tex` L733–749):
unique bounded Borel DPP solutions $u_\varepsilon$ for $\underline{\mathcal{A}}_\varepsilon$
and uniform convergence on $\overline{\Omega}$ to the unique continuous viscosity solution $u$. -/
theorem dpp_existsUnique_and_tendstoUniformlyOn_lower {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    (∀ ε ∈ Ioc (0 : ℝ) 1, ∃! u_ε : Euc d → ℝ, IsBoundedBorel u_ε ∧
      IsDPPSol (avgOpLower d p (truncLower p) (truncUpper p) ε) p ε Ω f g u_ε) ∧
    ∃ u : Euc d → ℝ, IsDirichletPLaplaceSol p Ω f g u ∧
      (∀ v : Euc d → ℝ, IsDirichletPLaplaceSol p Ω f g v → EqOn v u (closure Ω)) ∧
      ∀ uFam : ℝ → Euc d → ℝ,
        (∀ᶠ ε in 𝓝[>] 0, IsBoundedBorel (uFam ε) ∧
          IsDPPSol (avgOpLower d p (truncLower p) (truncUpper p) ε) p ε Ω f g (uFam ε)) →
        TendstoUniformlyOn uFam u (𝓝[>] 0) (closure Ω) :=
  dpp_existsUnique_and_tendstoUniformlyOn_choice false hd hp hΩ hf_cont hg_cont hg_bdd

/-- Canonical unique bounded Borel DPP solution family for $\overline{\mathcal{A}}_\varepsilon$. -/
def dppSolUpper {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : ContinuousOn g Ωᶜ) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) (ε : ℝ) :
    Euc d → ℝ := by
  classical exact if hε : ε ∈ Ioc (0 : ℝ) 1 then
    ((dpp_existsUnique_and_tendstoUniformlyOn_upper hd hp hΩ hf_cont hg_cont hg_bdd).1 ε hε).choose
  else 0

theorem dppSolUpper_def {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : ContinuousOn g Ωᶜ) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) (ε : ℝ) :
    dppSolUpper hd hp hΩ hf_cont hg_cont hg_bdd ε = by
      classical exact if hε : ε ∈ Ioc (0 : ℝ) 1 then ((dpp_existsUnique_and_tendstoUniformlyOn_upper
        hd hp hΩ hf_cont hg_cont hg_bdd).1 ε hε).choose else 0 := by rfl

theorem dppSolUpper_spec {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : ContinuousOn g Ωᶜ) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    IsBoundedBorel (dppSolUpper hd hp hΩ hf_cont hg_cont hg_bdd ε) ∧
      IsDPPSol (avgOpUpper d p (truncLower p) (truncUpper p) ε) p ε Ω f g
        (dppSolUpper hd hp hΩ hf_cont hg_cont hg_bdd ε) := by
  classical rw [dppSolUpper_def]; split_ifs
  exact ((dpp_existsUnique_and_tendstoUniformlyOn_upper
    hd hp hΩ hf_cont hg_cont hg_bdd).1 ε hε).choose_spec.1

/-- Canonical unique bounded Borel DPP solution family for $\underline{\mathcal{A}}_\varepsilon$. -/
def dppSolLower {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : ContinuousOn g Ωᶜ) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) (ε : ℝ) :
    Euc d → ℝ := by
  classical exact if hε : ε ∈ Ioc (0 : ℝ) 1 then
    ((dpp_existsUnique_and_tendstoUniformlyOn_lower hd hp hΩ hf_cont hg_cont hg_bdd).1 ε hε).choose
  else 0

theorem dppSolLower_def {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : ContinuousOn g Ωᶜ) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) (ε : ℝ) :
    dppSolLower hd hp hΩ hf_cont hg_cont hg_bdd ε = by
      classical exact if hε : ε ∈ Ioc (0 : ℝ) 1 then ((dpp_existsUnique_and_tendstoUniformlyOn_lower
        hd hp hΩ hf_cont hg_cont hg_bdd).1 ε hε).choose else 0 := by rfl

theorem dppSolLower_spec {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p) {Ω : Set (Euc d)}
    (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ} (hf_cont : ContinuousOn f (closure Ω))
    (hg_cont : ContinuousOn g Ωᶜ) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg)
    {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    IsBoundedBorel (dppSolLower hd hp hΩ hf_cont hg_cont hg_bdd ε) ∧
      IsDPPSol (avgOpLower d p (truncLower p) (truncUpper p) ε) p ε Ω f g
        (dppSolLower hd hp hΩ hf_cont hg_cont hg_bdd ε) := by
  classical rw [dppSolLower_def]; split_ifs
  exact ((dpp_existsUnique_and_tendstoUniformlyOn_lower
    hd hp hΩ hf_cont hg_cont hg_bdd).1 ε hε).choose_spec.1

/-- **Theorem 2.4 (`thm:DPPexsandconv`, canonical `dppSolUpper` corollary)** (`main.tex` L733). -/
theorem thm_DPPexsandconv_upper {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃ u : Euc d → ℝ, IsDirichletPLaplaceSol p Ω f g u ∧
      (∀ v : Euc d → ℝ, IsDirichletPLaplaceSol p Ω f g v → EqOn v u (closure Ω)) ∧
      TendstoUniformlyOn (dppSolUpper hd hp hΩ hf_cont hg_cont hg_bdd) u (𝓝[>] 0) (closure Ω) := by
  obtain ⟨_, u, hsol, huniq, hconv⟩ :=
    dpp_existsUnique_and_tendstoUniformlyOn_upper hd hp hΩ hf_cont hg_cont hg_bdd
  exact ⟨u, hsol, huniq, hconv _ (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun ε hε ↦
    dppSolUpper_spec hd hp hΩ hf_cont hg_cont hg_bdd ⟨hε.1, hε.2.le⟩)⟩

/-- **Theorem 2.4 (`thm:DPPexsandconv`, canonical `dppSolLower` corollary)** (`main.tex` L733). -/
theorem thm_DPPexsandconv_lower {d : ℕ} (hd : 0 < d) {p : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} (hΩ : HasUniformExteriorBall Ω) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_cont : ContinuousOn g Ωᶜ)
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃ u : Euc d → ℝ, IsDirichletPLaplaceSol p Ω f g u ∧
      (∀ v : Euc d → ℝ, IsDirichletPLaplaceSol p Ω f g v → EqOn v u (closure Ω)) ∧
      TendstoUniformlyOn (dppSolLower hd hp hΩ hf_cont hg_cont hg_bdd) u (𝓝[>] 0) (closure Ω) := by
  obtain ⟨_, u, hsol, huniq, hconv⟩ :=
    dpp_existsUnique_and_tendstoUniformlyOn_lower hd hp hΩ hf_cont hg_cont hg_bdd
  exact ⟨u, hsol, huniq, hconv _ (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun ε hε ↦
    dppSolLower_spec hd hp hΩ hf_cont hg_cont hg_bdd ⟨hε.1, hε.2.le⟩)⟩

end UniformConvergence

end Papers.arxiv_2412_19410

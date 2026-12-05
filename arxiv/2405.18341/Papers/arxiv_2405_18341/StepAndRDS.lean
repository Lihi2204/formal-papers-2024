module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, Jacob Glidewell, "The
   Ross-Darboux-Stieltjes Integral", arXiv:2405.18341, https://arxiv.org/abs/2405.18341.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Cruz-Uribe, OFS and Jacob Glidewell,
"The Ross-Darboux-Stieltjes Integral", arXiv:2405.18341 (v1), https://arxiv.org/abs/2405.18341.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2405_18341/README.md.
-/

public import Papers.arxiv_2405_18341.StepIntegral

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# The Ross-Darboux-Stieltjes Integral and Jordan Decomposition Criterion

This module formalizes the lower and upper Ross-Darboux-Stieltjes integrals, monotone and
bounded-variation RDS integrability, the RDS criterion, bounded step brackets, best-fit step
characterization, decomposition invariance, nonnegative integrator linearity, and the canonical
`Pα, Nα` integrator decomposition, following Section 4 of David Cruz-Uribe, OFS and Jacob
Glidewell, *The Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.rdsLowerIntegral`, `Papers.arxiv_2405_18341.rdsUpperIntegral`,
  `Papers.arxiv_2405_18341.RDSIntegrableMono`, `Papers.arxiv_2405_18341.RDSIntegrableOn`,
  `Papers.arxiv_2405_18341.rdsIntegral`: lower/upper RDS integrals, integrability, and value.
* `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_exists_stepBracket`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_exists_bestFit`,
  `Papers.arxiv_2405_18341.RDSIntegrableOn.exists_stepBracket_bdd`: RDS criteria.
* `Papers.arxiv_2405_18341.rdsIntegral_eq_of_decomp`,
  `Papers.arxiv_2405_18341.rdsIntegrableOn_iff_posVariationFun_and_negVariationFun`,
  `Papers.arxiv_2405_18341.rdsIntegral_eq_posVariationFun_sub_negVariationFun`: decomposition
  invariance and canonical `Pα, Nα` reduction.

## Source correspondence

* Section 4, `\label{prop:stepagree}`:
  `rdsLowerIntegral`, `rdsUpperIntegral`, `RDSIntegrableMono`, `RDSIntegrableOn`, `rdsIntegral`,
  `rdsLowerIntegral_le_rdsUpperIntegral`, `rdsIntegrableOn_and_rdsStepIntegral_eq`.
* Section 4,
  `\label{cor:bestfitRDScrit}`: `rdsIntegrableMono_iff_exists_stepBracket`,
  `rdsIntegrableOn_iff_exists_stepBracket`, `rdsIntegrableOn_iff_exists_bestFit`,
  `RDSIntegrableOn.exists_stepBracket_bdd`.
* Section 4, `\label{thm:pnalpha}`: `rdsIntegrableOn_integrator_const`,
  `rdsIntegral_integrator_const`, `RDSIntegrableOn.linear_integrator_nonneg`,
  `rdsIntegral_linear_integrator_nonneg`, `rdsIntegral_add_const_integrator`,
  `rdsIntegral_eq_of_decomp`, `rdsIntegrableOn_of_linear_integrator_pos`,
  `rdsIntegrableOn_iff_posVariationFun_and_negVariationFun`,
  `rdsIntegral_eq_posVariationFun_sub_negVariationFun`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

private lemma boundedVariationOn_of_monotoneOn_Icc {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : BoundedVariationOn α (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hα.boundedVariationOn (C := max |α a| |α b|) fun x hx ↦ abs_le.mpr ⟨?_, ?_⟩
    · exact ((neg_le_neg (le_max_left |α a| |α b|)).trans (neg_abs_le (α a))).trans
        (hα (Set.left_mem_Icc.mpr hab) hx hx.1)
    · exact (hα hx (Set.right_mem_Icc.mpr hab) hx.2).trans
        ((le_abs_self (α b)).trans (le_max_right _ _))
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)
private lemma boundedVariationOn_const_Icc (a b c : ℝ) :
    BoundedVariationOn (fun _ : ℝ ↦ c) (Set.Icc a b) :=
  boundedVariationOn_of_monotoneOn_Icc monotoneOn_const
private lemma boundedVariationOn_const_mul_Icc {a b : ℝ} (r : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    BoundedVariationOn (fun x ↦ r * α x) (Set.Icc a b) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |r|) fun x y ↦ by
    simp [Real.dist_eq, ← mul_sub, abs_mul]).comp_boundedVariationOn hα
private lemma monotoneOn_linear_nonneg {s : Set ℝ} {α β : ℝ → ℝ} {r₁ r₂ : ℝ}
    (hα : MonotoneOn α s) (hβ : MonotoneOn β s) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    MonotoneOn (fun x ↦ r₁ * α x + r₂ * β x) s := fun _ hx _ hy hxy ↦
  add_le_add (mul_le_mul_of_nonneg_left (hα hx hy hxy) hr₁)
    (mul_le_mul_of_nonneg_left (hβ hx hy hxy) hr₂)
private lemma monotoneOn_add_const {s : Set ℝ} {α : ℝ → ℝ} (hα : MonotoneOn α s) (c : ℝ) :
    MonotoneOn (fun x ↦ α x + c) s := fun _ hx _ hy hxy ↦ add_le_add_left (hα hx hy hxy) c

/-! ### Section 4: General RDS integral, RDS criterion, and canonical Jordan decomposition -/

/-- The lower Ross-Darboux-Stieltjes integral `L_α(f, [a, b])` of `f` on `[a, b]`. -/
def rdsLowerIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  sSup ((fun v ↦ rdsStepIntegral a b v α) '' lowerStepSet a b f)
/-- The upper Ross-Darboux-Stieltjes integral `U_α(f, [a, b])` of `f` on `[a, b]`. -/
def rdsUpperIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  sInf ((fun u ↦ rdsStepIntegral a b u α) '' upperStepSet a b f)
theorem rdsLowerIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    rdsLowerIntegral a b f α = sSup ((fun v ↦ rdsStepIntegral a b v α) '' lowerStepSet a b f) := rfl
theorem rdsUpperIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    rdsUpperIntegral a b f α = sInf ((fun u ↦ rdsStepIntegral a b u α) '' upperStepSet a b f) := rfl
/-- Monotone-integrator Ross-Darboux-Stieltjes integrability of `f` on `[a, b]` (`a < b`). -/
def RDSIntegrableMono (f α : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ MonotoneOn α (Set.Icc a b) ∧
    rdsLowerIntegral a b f α = rdsUpperIntegral a b f α
theorem rdsIntegrableMono_def (f α : ℝ → ℝ) (a b : ℝ) :
    RDSIntegrableMono f α a b = (a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧
      MonotoneOn α (Set.Icc a b) ∧ rdsLowerIntegral a b f α = rdsUpperIntegral a b f α) := rfl
/-- Ross-Darboux-Stieltjes integrability `f ∈ RDS_α[a, b]` on `[a, b]` (`a < b`). -/
def RDSIntegrableOn (f α : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ BoundedVariationOn α (Set.Icc a b) ∧
    ∃ α₁ α₂ : ℝ → ℝ, MonotoneOn α₁ (Set.Icc a b) ∧ MonotoneOn α₂ (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, α x = α₁ x - α₂ x) ∧
      RDSIntegrableMono f α₁ a b ∧ RDSIntegrableMono f α₂ a b
theorem rdsIntegrableOn_def (f α : ℝ → ℝ) (a b : ℝ) :
    RDSIntegrableOn f α a b = (a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧
      BoundedVariationOn α (Set.Icc a b) ∧
      ∃ α₁ α₂ : ℝ → ℝ, MonotoneOn α₁ (Set.Icc a b) ∧ MonotoneOn α₂ (Set.Icc a b) ∧
        (∀ x ∈ Set.Icc a b, α x = α₁ x - α₂ x) ∧
        RDSIntegrableMono f α₁ a b ∧ RDSIntegrableMono f α₂ a b) := rfl
/-- Any `RDSIntegrableOn` witness forces `a < b`. -/
theorem RDSIntegrableOn.lt_endpoints {f α : ℝ → ℝ} {a b : ℝ} (h : RDSIntegrableOn f α a b) :
    a < b := h.1
/-- Any `RDSIntegrableOn` function is bounded on `[a, b]`. -/
theorem RDSIntegrableOn.isBounded_image {f α : ℝ → ℝ} {a b : ℝ} (h : RDSIntegrableOn f α a b) :
    Bornology.IsBounded (f '' Set.Icc a b) := h.2.1
/-- Any `RDSIntegrableOn` integrator has bounded variation on `[a, b]`. -/
theorem RDSIntegrableOn.boundedVariationOn {f α : ℝ → ℝ} {a b : ℝ} (h : RDSIntegrableOn f α a b) :
    BoundedVariationOn α (Set.Icc a b) := h.2.2.1
private lemma lowerStepSet_congr {a b : ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Icc a b)) :
    lowerStepSet a b f = lowerStepSet a b g := by
  ext v; simp only [mem_lowerStepSet]
  exact and_congr_right' (forall₂_congr fun x hx ↦ by rw [hfg hx])
private lemma upperStepSet_congr {a b : ℝ} {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Set.Icc a b)) :
    upperStepSet a b f = upperStepSet a b g := by
  ext u; simp only [mem_upperStepSet]
  exact and_congr_right' (forall₂_congr fun x hx ↦ by rw [hfg hx])
/-- Congruence of `rdsLowerIntegral` for integrands and integrators agreeing on `[a, b]`. -/
theorem rdsLowerIntegral_congr {a b : ℝ} {f g α β : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc a b)) (hαβ : Set.EqOn α β (Set.Icc a b)) :
    rdsLowerIntegral a b f α = rdsLowerIntegral a b g β := by
  rw [rdsLowerIntegral_def, rdsLowerIntegral_def, lowerStepSet_congr hfg]
  exact congrArg sSup (Set.image_congr fun v _ ↦ rdsStepIntegral_congr (Set.eqOn_refl v _) hαβ)
/-- Congruence of `rdsUpperIntegral` for integrands and integrators agreeing on `[a, b]`. -/
theorem rdsUpperIntegral_congr {a b : ℝ} {f g α β : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc a b)) (hαβ : Set.EqOn α β (Set.Icc a b)) :
    rdsUpperIntegral a b f α = rdsUpperIntegral a b g β := by
  rw [rdsUpperIntegral_def, rdsUpperIntegral_def, upperStepSet_congr hfg]
  exact congrArg sInf (Set.image_congr fun u _ ↦ rdsStepIntegral_congr (Set.eqOn_refl u _) hαβ)
/-- Congruence of `RDSIntegrableMono` for integrands and integrators agreeing on `[a, b]`. -/
theorem RDSIntegrableMono.congr {a b : ℝ} {f g α β : ℝ → ℝ} (h : RDSIntegrableMono f α a b)
    (hfg : Set.EqOn f g (Set.Icc a b)) (hαβ : Set.EqOn α β (Set.Icc a b)) :
    RDSIntegrableMono g β a b :=
  ⟨h.1, Set.image_congr hfg ▸ h.2.1, fun _ hx _ hy hxy ↦ hαβ hx ▸ hαβ hy ▸ h.2.2.1 hx hy hxy,
    (rdsLowerIntegral_congr hfg hαβ).symm.trans (h.2.2.2.trans (rdsUpperIntegral_congr hfg hαβ))⟩
/-- Congruence of `RDSIntegrableOn` for integrands and integrators agreeing on `[a, b]`. -/
theorem RDSIntegrableOn.congr {a b : ℝ} {f g α β : ℝ → ℝ} (h : RDSIntegrableOn f α a b)
    (hfg : Set.EqOn f g (Set.Icc a b)) (hαβ : Set.EqOn α β (Set.Icc a b)) :
    RDSIntegrableOn g β a b := by
  obtain ⟨hab, hf, hα, α₁, α₂, hα₁, hα₂, hdec, hi₁, hi₂⟩ := h
  exact ⟨hab, Set.image_congr hfg ▸ hf, hα.congr hαβ, α₁, α₂, hα₁, hα₂,
    fun x hx ↦ (hαβ hx).symm.trans (hdec x hx),
    hi₁.congr hfg (Set.eqOn_refl α₁ _), hi₂.congr hfg (Set.eqOn_refl α₂ _)⟩
/-- Nonemptiness of the set of lower step integrals when `a < b` and `f` is bounded on `[a, b]`. -/
theorem rdsStepIntegral_lowerStepSet_nonempty {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (α : ℝ → ℝ) :
    ((fun v ↦ rdsStepIntegral a b v α) '' lowerStepSet a b f).Nonempty :=
  (lowerStepSet_nonempty hab hf).image _
/-- Nonemptiness of the set of upper step integrals when `a < b` and `f` is bounded on `[a, b]`. -/
theorem rdsStepIntegral_upperStepSet_nonempty {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (α : ℝ → ℝ) :
    ((fun u ↦ rdsStepIntegral a b u α) '' upperStepSet a b f).Nonempty :=
  (upperStepSet_nonempty hab hf).image _
/-- For monotone `α` and bounded `f` on `[a, b]` (`a < b`), lower step integrals are bounded above.
-/
theorem bddAbove_rdsStepIntegral_lowerStepSet {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    BddAbove ((fun v ↦ rdsStepIntegral a b v α) '' lowerStepSet a b f) := by
  obtain ⟨u, hu⟩ := upperStepSet_nonempty hab hf
  refine ⟨rdsStepIntegral a b u α, ?_⟩; rintro _ ⟨v, hv, rfl⟩
  exact rdsStepIntegral_mono hα hu.1 hv.1 fun x hx ↦ (hv.2 x hx).trans (hu.2 x hx)
/-- For monotone `α` and bounded `f` on `[a, b]` (`a < b`), upper step integrals are bounded below.
-/
theorem bddBelow_rdsStepIntegral_upperStepSet {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    BddBelow ((fun u ↦ rdsStepIntegral a b u α) '' upperStepSet a b f) := by
  obtain ⟨v, hv⟩ := lowerStepSet_nonempty hab hf
  refine ⟨rdsStepIntegral a b v α, ?_⟩; rintro _ ⟨u, hu, rfl⟩
  exact rdsStepIntegral_mono hα hu.1 hv.1 fun x hx ↦ (hv.2 x hx).trans (hu.2 x hx)
/-- Any lower bracketing step function has step integral bounded above by `rdsLowerIntegral`. -/
theorem rdsStepIntegral_le_rdsLowerIntegral {a b : ℝ} {f v α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hv : v ∈ lowerStepSet a b f) : rdsStepIntegral a b v α ≤ rdsLowerIntegral a b f α :=
  le_csSup (bddAbove_rdsStepIntegral_lowerStepSet hv.1.lt_endpoints hα hf) ⟨v, hv, rfl⟩
/-- Any upper bracketing step function has step integral bounding `rdsUpperIntegral` from above. -/
theorem rdsUpperIntegral_le_rdsStepIntegral {a b : ℝ} {f u α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b))
    (hu : u ∈ upperStepSet a b f) : rdsUpperIntegral a b f α ≤ rdsStepIntegral a b u α :=
  csInf_le (bddBelow_rdsStepIntegral_upperStepSet hu.1.lt_endpoints hα hf) ⟨u, hu, rfl⟩
/-- Fundamental lower-upper RDS inequality `L_α(f, [a, b]) ≤ U_α(f, [a, b])`. -/
theorem rdsLowerIntegral_le_rdsUpperIntegral {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    rdsLowerIntegral a b f α ≤ rdsUpperIntegral a b f α := by
  refine csSup_le (rdsStepIntegral_lowerStepSet_nonempty hab hf α) ?_; rintro _ ⟨v, hv, rfl⟩
  refine le_csInf (rdsStepIntegral_upperStepSet_nonempty hab hf α) ?_; rintro _ ⟨u, hu, rfl⟩
  exact rdsStepIntegral_mono hα hu.1 hv.1 fun x hx ↦ (hv.2 x hx).trans (hu.2 x hx)
/-- The RDS integrability criterion for monotone integrators (`RDSIntegrableMono`). -/
theorem rdsIntegrableMono_iff_exists_stepBracket {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableMono f α a b ↔
      ∀ ε > 0, ∃ u v : ℝ → ℝ, IsStepBracket a b f u v ∧ rdsStepIntegral a b (u - v) α < ε := by
  have hbv := boundedVariationOn_of_monotoneOn_Icc hα
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ⟨hab, hf, hα, ?_⟩⟩
  · obtain ⟨_, ⟨v, hv, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup
      (rdsStepIntegral_lowerStepSet_nonempty hab hf α)
      (show rdsLowerIntegral a b f α - ε / 2 < rdsLowerIntegral a b f α by linarith)
    obtain ⟨_, ⟨u, hu, rfl⟩, hu_lt⟩ := exists_lt_of_csInf_lt
      (rdsStepIntegral_upperStepSet_nonempty hab hf α)
      (show rdsUpperIntegral a b f α < rdsUpperIntegral a b f α + ε / 2 by linarith)
    exact ⟨u, v, ⟨hu, hv⟩, by rw [rdsStepIntegral_sub hbv hu.1 hv.1]; linarith [h.2.2.2]⟩
  · refine le_antisymm (rdsLowerIntegral_le_rdsUpperIntegral hab hα hf)
      (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    obtain ⟨u, v, ⟨hu, hv⟩, huv⟩ := h ε hε; rw [rdsStepIntegral_sub hbv hu.1 hv.1] at huv
    linarith [rdsUpperIntegral_le_rdsStepIntegral hα hf hu,
      rdsStepIntegral_le_rdsLowerIntegral hα hf hv]

private lemma rdsIntegrableMono_and_lower_integrator_const {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (c : ℝ) :
    RDSIntegrableMono f (fun _ ↦ c) a b ∧ rdsLowerIntegral a b f (fun _ ↦ c) = 0 := by
  obtain ⟨v, hv⟩ := lowerStepSet_nonempty hab hf; obtain ⟨u, hu⟩ := upperStepSet_nonempty hab hf
  have h1 := (rdsStepIntegral_integrator_const a b v c).symm.trans_le
    (rdsStepIntegral_le_rdsLowerIntegral monotoneOn_const hf hv)
  have h2 := rdsLowerIntegral_le_rdsUpperIntegral hab (α := fun _ ↦ c) monotoneOn_const hf
  have h3 := (rdsUpperIntegral_le_rdsStepIntegral monotoneOn_const hf hu).trans_eq
    (rdsStepIntegral_integrator_const a b u c)
  exact ⟨⟨hab, hf, monotoneOn_const, le_antisymm h2 (h3.trans h1)⟩, le_antisymm (h2.trans h3) h1⟩
private lemma exists_pos_mul_le {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) : ∃ δ > 0, r * δ ≤ ε := by
  by_cases h0 : r = 0
  · exact ⟨1, zero_lt_one, by rw [h0, zero_mul]; exact hε.le⟩
  · exact ⟨ε / r, div_pos hε (hr.lt_of_ne' h0), (mul_div_cancel₀ ε h0).le⟩
private lemma rdsIntegrableMono_linear_integrator_nonneg {a b r₁ r₂ : ℝ} {f α β : ℝ → ℝ}
    (hα : RDSIntegrableMono f α a b) (hβ : RDSIntegrableMono f β a b)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    RDSIntegrableMono f (fun x ↦ r₁ * α x + r₂ * β x) a b ∧
      rdsLowerIntegral a b f (fun x ↦ r₁ * α x + r₂ * β x) =
        r₁ * rdsLowerIntegral a b f α + r₂ * rdsLowerIntegral a b f β := by
  have hab := hα.1; have hf := hα.2.1; have hmα := hα.2.2.1; have hmβ := hβ.2.2.1
  have hbvα := boundedVariationOn_of_monotoneOn_Icc hmα
  have hbvβ := boundedVariationOn_of_monotoneOn_Icc hmβ
  let γ : ℝ → ℝ := fun x ↦ r₁ * α x + r₂ * β x
  have hmγ := monotoneOn_linear_nonneg hmα hmβ hr₁ hr₂
  have hpair : ∀ ε > 0, ∃ u v : ℝ → ℝ, IsStepBracket a b f u v ∧
      rdsStepIntegral a b (u - v) γ < ε := fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁, hrδ₁⟩ := exists_pos_mul_le hr₁ (by linarith : 0 < ε / 4)
    obtain ⟨δ₂, hδ₂, hrδ₂⟩ := exists_pos_mul_le hr₂ (by linarith : 0 < ε / 4)
    obtain ⟨u₁, v₁, huv₁, hlt₁⟩ :=
      (rdsIntegrableMono_iff_exists_stepBracket hab hmα hf).mp hα δ₁ hδ₁
    obtain ⟨u₂, v₂, huv₂, hlt₂⟩ :=
      (rdsIntegrableMono_iff_exists_stepBracket hab hmβ hf).mp hβ δ₂ hδ₂
    let u : ℝ → ℝ := fun x ↦ min (u₁ x) (u₂ x); let v : ℝ → ℝ := fun x ↦ max (v₁ x) (v₂ x)
    have hu : u ∈ upperStepSet a b f :=
      ⟨huv₁.1.1.min huv₂.1.1, fun x hx ↦ le_min (huv₁.1.2 x hx) (huv₂.1.2 x hx)⟩
    have hv : v ∈ lowerStepSet a b f :=
      ⟨huv₁.2.1.max huv₂.2.1, fun x hx ↦ max_le (huv₁.2.2 x hx) (huv₂.2.2 x hx)⟩
    have hle₁ := rdsStepIntegral_mono hmα (huv₁.1.1.sub huv₁.2.1) (hu.1.sub hv.1) fun _ _ ↦
      sub_le_sub (min_le_left _ _) (le_max_left _ _)
    have hle₂ := rdsStepIntegral_mono hmβ (huv₂.1.1.sub huv₂.2.1) (hu.1.sub hv.1) fun _ _ ↦
      sub_le_sub (min_le_right _ _) (le_max_right _ _)
    refine ⟨u, v, ⟨hu, hv⟩, ?_⟩
    rw [rdsStepIntegral_linear_integrator hbvα hbvβ (hu.1.sub hv.1) r₁ r₂]
    linarith [mul_le_mul_of_nonneg_left (hle₁.trans hlt₁.le) hr₁,
      mul_le_mul_of_nonneg_left (hle₂.trans hlt₂.le) hr₂]
  have hiγ := (rdsIntegrableMono_iff_exists_stepBracket hab hmγ hf).mpr hpair
  refine ⟨hiγ, eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  obtain ⟨u, v, ⟨hu, hv⟩, huv⟩ := hpair ε hε
  have hsum_lo : rdsStepIntegral a b v γ ≤
      r₁ * rdsLowerIntegral a b f α + r₂ * rdsLowerIntegral a b f β := by
    rw [rdsStepIntegral_linear_integrator hbvα hbvβ hv.1 r₁ r₂]
    exact add_le_add (mul_le_mul_of_nonneg_left (rdsStepIntegral_le_rdsLowerIntegral hmα hf hv) hr₁)
      (mul_le_mul_of_nonneg_left (rdsStepIntegral_le_rdsLowerIntegral hmβ hf hv) hr₂)
  have hsum_hi : r₁ * rdsLowerIntegral a b f α + r₂ * rdsLowerIntegral a b f β ≤
      rdsStepIntegral a b u γ := by
    rw [rdsStepIntegral_linear_integrator hbvα hbvβ hu.1 r₁ r₂]
    exact add_le_add (mul_le_mul_of_nonneg_left
        (hα.2.2.2.trans_le (rdsUpperIntegral_le_rdsStepIntegral hmα hf hu)) hr₁)
      (mul_le_mul_of_nonneg_left
        (hβ.2.2.2.trans_le (rdsUpperIntegral_le_rdsStepIntegral hmβ hf hu)) hr₂)
  have hsub_γ := rdsStepIntegral_sub (boundedVariationOn_of_monotoneOn_Icc hmγ) hu.1 hv.1
  have hvγ := rdsStepIntegral_le_rdsLowerIntegral hmγ hf hv
  have huγ := hiγ.2.2.2.trans_le (rdsUpperIntegral_le_rdsStepIntegral hmγ hf hu)
  change dist (rdsLowerIntegral a b f γ)
    (r₁ * rdsLowerIntegral a b f α + r₂ * rdsLowerIntegral a b f β) ≤ ε
  rw [Real.dist_eq, abs_le]; constructor <;> linarith
private lemma rdsIntegrableMono_of_linear_integrator_pos_left {a b r₁ r₂ : ℝ} {f α β : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hβ : MonotoneOn β (Set.Icc a b)) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hγ : RDSIntegrableMono f (fun x ↦ r₁ * α x + r₂ * β x) a b) :
    RDSIntegrableMono f α a b := by
  refine (rdsIntegrableMono_iff_exists_stepBracket hγ.1 hα hγ.2.1).mpr fun ε hε ↦ ?_
  obtain ⟨u, v, huv, hlt⟩ :=
    (rdsIntegrableMono_iff_exists_stepBracket hγ.1 hγ.2.2.1 hγ.2.1).mp hγ (r₁ * ε) (mul_pos hr₁ hε)
  have hnn := mul_nonneg hr₂.le (rdsStepIntegral_nonneg hβ (huv.1.1.sub huv.2.1) fun x hx ↦
    sub_nonneg.mpr ((huv.2.2 x hx).trans (huv.1.2 x hx)))
  rw [rdsStepIntegral_linear_integrator (boundedVariationOn_of_monotoneOn_Icc hα)
    (boundedVariationOn_of_monotoneOn_Icc hβ) (huv.1.1.sub huv.2.1) r₁ r₂] at hlt
  exact ⟨u, v, huv, lt_of_mul_lt_mul_left (by linarith) hr₁.le⟩

/-- Jordan-decomposition independence of `rdsLowerIntegral`. -/
theorem rdsLowerIntegral_sub_eq_of_decomp {a b : ℝ} {f α₁ α₂ β₁ β₂ : ℝ → ℝ}
    (hα₁ : RDSIntegrableMono f α₁ a b) (hα₂ : RDSIntegrableMono f α₂ a b)
    (hβ₁ : RDSIntegrableMono f β₁ a b) (hβ₂ : RDSIntegrableMono f β₂ a b)
    (heq : ∀ x ∈ Set.Icc a b, α₁ x - α₂ x = β₁ x - β₂ x) :
    rdsLowerIntegral a b f α₁ - rdsLowerIntegral a b f α₂ =
      rdsLowerIntegral a b f β₁ - rdsLowerIntegral a b f β₂ := by
  have h1 := (rdsIntegrableMono_linear_integrator_nonneg hα₁ hβ₂ zero_le_one zero_le_one).2
  have h2 := (rdsIntegrableMono_linear_integrator_nonneg hβ₁ hα₂ zero_le_one zero_le_one).2
  have hcongr : rdsLowerIntegral a b f (fun x ↦ 1 * α₁ x + 1 * β₂ x) =
      rdsLowerIntegral a b f (fun x ↦ 1 * β₁ x + 1 * α₂ x) :=
    rdsLowerIntegral_congr (Set.eqOn_refl f _) fun x hx ↦ by linarith [heq x hx]
  linarith
/-- The Ross-Darboux-Stieltjes integral `(RDS) ∫_a^b f dα` on `[a, b]`, `0` if not integrable. -/
def rdsIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ := by
  classical
  exact if h : RDSIntegrableOn f α a b then
    rdsLowerIntegral a b f h.2.2.2.choose - rdsLowerIntegral a b f h.2.2.2.choose_spec.choose
  else 0
theorem rdsIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    rdsIntegral a b f α = dite (h := Classical.propDecidable _) (RDSIntegrableOn f α a b)
      (fun h ↦ rdsLowerIntegral a b f h.2.2.2.choose -
        rdsLowerIntegral a b f h.2.2.2.choose_spec.choose) (fun _ ↦ 0) := rfl
/-- Evaluation of `rdsIntegral` from any monotone decomposition `α = α₁ - α₂` on `[a, b]`. -/
theorem rdsIntegral_eq_of_decomp {a b : ℝ} {f α α₁ α₂ : ℝ → ℝ}
    (hdecomp : ∀ x ∈ Set.Icc a b, α x = α₁ x - α₂ x)
    (hi₁ : RDSIntegrableMono f α₁ a b) (hi₂ : RDSIntegrableMono f α₂ a b) :
    rdsIntegral a b f α = rdsLowerIntegral a b f α₁ - rdsLowerIntegral a b f α₂ := by
  classical
  have hα_bv := ((boundedVariationOn_of_monotoneOn_Icc hi₁.2.2.1).sub
    (boundedVariationOn_of_monotoneOn_Icc hi₂.2.2.1)).congr fun x hx ↦ (hdecomp x hx).symm
  have hint : RDSIntegrableOn f α a b :=
    ⟨hi₁.1, hi₁.2.1, hα_bv, α₁, α₂, hi₁.2.2.1, hi₂.2.2.1, hdecomp, hi₁, hi₂⟩
  rw [rdsIntegral_def]; split_ifs; have hspec := hint.2.2.2.choose_spec.choose_spec
  exact rdsLowerIntegral_sub_eq_of_decomp hspec.2.2.2.1 hspec.2.2.2.2 hi₁ hi₂
    fun x hx ↦ (hspec.2.2.1 x hx).symm.trans (hdecomp x hx)
/-- Congruence of `rdsIntegral` for integrands and integrators agreeing on `[a, b]`. -/
theorem rdsIntegral_congr {a b : ℝ} {f g α β : ℝ → ℝ}
    (hfg : Set.EqOn f g (Set.Icc a b)) (hαβ : Set.EqOn α β (Set.Icc a b)) :
    rdsIntegral a b f α = rdsIntegral a b g β := by
  classical
  by_cases hf : RDSIntegrableOn f α a b
  · obtain ⟨_, _, _, α₁, α₂, _, _, hdec, hi₁, hi₂⟩ := hf
    rw [rdsIntegral_eq_of_decomp hdec hi₁ hi₂,
      rdsIntegral_eq_of_decomp (fun x hx ↦ (hαβ hx).symm.trans (hdec x hx))
        (hi₁.congr hfg (Set.eqOn_refl α₁ _)) (hi₂.congr hfg (Set.eqOn_refl α₂ _)),
      rdsLowerIntegral_congr hfg (Set.eqOn_refl α₁ _),
      rdsLowerIntegral_congr hfg (Set.eqOn_refl α₂ _)]
  · have hg : ¬ RDSIntegrableOn g β a b := fun h ↦ hf (h.congr hfg.symm hαβ.symm)
    rw [rdsIntegral_def, rdsIntegral_def]; split_ifs; rfl
/-- For monotone `α` on `[a, b]`, `RDSIntegrableOn` is equivalent to `RDSIntegrableMono`. -/
theorem rdsIntegrableOn_iff_rdsIntegrableMono {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : RDSIntegrableOn f α a b ↔ RDSIntegrableMono f α a b := by
  refine ⟨fun h ↦ ?_, fun hi ↦ ?_⟩
  · obtain ⟨hab, hf, hbv, α₁, α₂, hα₁, hα₂, hdec, hi₁, _⟩ := h
    obtain ⟨β, hβ_mono, hβ₁, -⟩ := exists_monotoneOn_jordan_excess hab.le hbv hα₁ hα₂ hdec
    have hi_shift := (rdsIntegrableMono_linear_integrator_nonneg hi₁
      (rdsIntegrableMono_and_lower_integrator_const hab hf (-α₁ a)).1 zero_le_one zero_le_one).1
    have hcomb : RDSIntegrableMono f (fun x ↦ 1 * (α x - α a) + 1 * β x) a b :=
      hi_shift.congr (Set.eqOn_refl f _) fun x hx ↦ by
        linarith [posVariationFun_eq_sub_of_monotoneOn hα hx, hβ₁ x hx]
    have hi_sub := rdsIntegrableMono_of_linear_integrator_pos_left (monotoneOn_add_const hα (-α a))
      hβ_mono zero_lt_one zero_lt_one hcomb
    exact (rdsIntegrableMono_linear_integrator_nonneg hi_sub
      (rdsIntegrableMono_and_lower_integrator_const hab hf (α a)).1 zero_le_one zero_le_one).1.congr
      (Set.eqOn_refl f _) fun _ _ ↦ by ring
  · exact ⟨hi.1, hi.2.1, boundedVariationOn_of_monotoneOn_Icc hα, α, fun _ ↦ 0, hα,
      monotoneOn_const, fun x _ ↦ (sub_zero (α x)).symm, hi,
      (rdsIntegrableMono_and_lower_integrator_const hi.1 hi.2.1 0).1⟩
/-- For monotone `α` and `f ∈ RDS_α[a, b]`, `rdsIntegral` equals `rdsLowerIntegral`. -/
theorem rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : RDSIntegrableOn f α a b) :
    rdsIntegral a b f α = rdsLowerIntegral a b f α := by
  have hc := rdsIntegrableMono_and_lower_integrator_const hf.1 hf.2.1 0
  rw [rdsIntegral_eq_of_decomp (α₁ := α) (α₂ := fun _ ↦ 0) (fun x _ ↦ (sub_zero (α x)).symm)
    ((rdsIntegrableOn_iff_rdsIntegrableMono hα).mp hf) hc.1, hc.2, sub_zero]
/-- For monotone `α` and `f ∈ RDS_α[a, b]`, `rdsIntegral` equals `rdsUpperIntegral`. -/
theorem rdsIntegral_eq_rdsUpperIntegral_of_monotoneOn {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : RDSIntegrableOn f α a b) :
    rdsIntegral a b f α = rdsUpperIntegral a b f α :=
  (rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hα hf).trans
    ((rdsIntegrableOn_iff_rdsIntegrableMono hα).mp hf).2.2.2
/-- Sandwiching of `rdsIntegral` between bracketing step-function integrals for monotone `α`. -/
theorem rdsStepIntegral_le_rdsIntegral_le_rdsStepIntegral {a b : ℝ} {f u v α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : RDSIntegrableOn f α a b)
    (huv : IsStepBracket a b f u v) : rdsStepIntegral a b v α ≤ rdsIntegral a b f α ∧
      rdsIntegral a b f α ≤ rdsStepIntegral a b u α :=
  ⟨(rdsStepIntegral_le_rdsLowerIntegral hα hf.2.1 huv.2).trans_eq
      (rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hα hf).symm,
    (rdsIntegral_eq_rdsUpperIntegral_of_monotoneOn hα hf).trans_le
      (rdsUpperIntegral_le_rdsStepIntegral hα hf.2.1 huv.1)⟩
/-- The Ross-Darboux-Stieltjes integrability criterion (`RDSIntegrableOn`) for monotone `α`. -/
theorem rdsIntegrableOn_iff_exists_stepBracket {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableOn f α a b ↔
      ∀ ε > 0, ∃ u v : ℝ → ℝ, IsStepBracket a b f u v ∧ rdsStepIntegral a b (u - v) α < ε :=
  (rdsIntegrableOn_iff_rdsIntegrableMono hα).trans
    (rdsIntegrableMono_iff_exists_stepBracket hab hα hf)
/-- Best-fit partition form of the RDS criterion for monotone integrators. -/
theorem rdsIntegrableOn_iff_exists_bestFit {a b : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : Bornology.IsBounded (f '' Set.Icc a b)) :
    RDSIntegrableOn f α a b ↔ ∀ ε > 0, ∃ P : IntervalPartition a b,
        rdsStepIntegral a b (bestFitUpper P f - bestFitLower P f) α < ε := by
  rw [rdsIntegrableOn_iff_exists_stepBracket hab hα hf]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨u, v, huv, hlt⟩ := h ε hε; obtain ⟨P, huP, hvP⟩ := huv.exists_common_partition
    refine ⟨P, (rdsStepIntegral_mono hα (huv.1.1.sub huv.2.1)
      ((isStepFun_bestFitUpper P f).sub (isStepFun_bestFitLower P f)) fun x hx ↦ ?_).trans_lt hlt⟩
    have hc := bestFit_bracket_chain huP hvP huv hx; exact sub_le_sub hc.2.2.2 hc.1
  · obtain ⟨P, hP⟩ := h ε hε
    exact ⟨bestFitUpper P f, bestFitLower P f, isStepBracket_bestFit P hf, hP⟩
/-- Bounded refinement of the RDS criterion when `|f x| ≤ M` on `[a, b]`. -/
theorem RDSIntegrableOn.exists_stepBracket_bdd {a b M : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : RDSIntegrableOn f α a b)
    (hM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) : ∀ ε > 0, ∃ u v : ℝ → ℝ, IsStepFun a b u ∧
      IsStepFun a b v ∧ (∀ x ∈ Set.Icc a b, -M ≤ v x ∧ v x ≤ f x ∧ f x ≤ u x ∧ u x ≤ M) ∧
      rdsStepIntegral a b (u - v) α < ε := by
  intro ε hε
  obtain ⟨u₁, v₁, huv₁, hlt⟩ := (rdsIntegrableOn_iff_exists_stepBracket hf.1 hα hf.2.1).mp hf ε hε
  have hu : IsStepFun a b (fun x ↦ min (u₁ x) M) := huv₁.1.1.min (isStepFun_const hf.1 M)
  have hv : IsStepFun a b (fun x ↦ max (v₁ x) (-M)) := huv₁.2.1.max (isStepFun_const hf.1 (-M))
  refine ⟨_, _, hu, hv, fun x hx ↦ ?_, (rdsStepIntegral_mono hα (huv₁.1.1.sub huv₁.2.1) (hu.sub hv)
    fun _ _ ↦ sub_le_sub (min_le_left _ _) (le_max_left _ _)).trans_lt hlt⟩
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hM x hx)
  exact ⟨le_max_right _ _, max_le (huv₁.2.2 x hx) hlo, le_min (huv₁.1.2 x hx) hhi, min_le_right _ _⟩

/-- Every bounded function on `[a, b]` (`a < b`) is RDS-integrable for a constant integrator. -/
theorem rdsIntegrableOn_integrator_const {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (c : ℝ) : RDSIntegrableOn f (fun _ ↦ c) a b :=
  (rdsIntegrableOn_iff_rdsIntegrableMono monotoneOn_const).mpr
    (rdsIntegrableMono_and_lower_integrator_const hab hf c).1
@[simp] theorem rdsIntegral_integrator_const (a b : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    rdsIntegral a b f (fun _ ↦ c) = 0 := by
  classical rw [rdsIntegral_def]; split_ifs with hf
  · have hc := rdsIntegrableMono_and_lower_integrator_const hf.1 hf.2.1 c
    have h0 := rdsIntegrableMono_and_lower_integrator_const hf.1 hf.2.1 0
    have hspec := hf.2.2.2.choose_spec.choose_spec
    rw [rdsLowerIntegral_sub_eq_of_decomp hspec.2.2.2.1 hspec.2.2.2.2 hc.1 h0.1
      fun x hx ↦ (hspec.2.2.1 x hx).symm.trans (sub_zero c).symm, hc.2, h0.2, sub_self]
  · rfl
/-- Every bounded function on `[a, b]` (`a < b`) is RDS-integrable for `α` constant on `[a, b]`. -/
theorem rdsIntegrableOn_of_eqOn_const {a b c : ℝ} (hab : a < b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : ∀ x ∈ Set.Icc a b, α x = c) :
    RDSIntegrableOn f α a b :=
  (rdsIntegrableOn_integrator_const hab hf c).congr (Set.eqOn_refl f _) fun x hx ↦ (hα x hx).symm
/-- If `α` is constant on `[a, b]`, `rdsIntegral a b f α = 0`. -/
theorem rdsIntegral_eq_zero_of_eqOn_const {a b c : ℝ} {f α : ℝ → ℝ}
    (hα : ∀ x ∈ Set.Icc a b, α x = c) : rdsIntegral a b f α = 0 := by
  rw [rdsIntegral_congr (Set.eqOn_refl f _) (hα : Set.EqOn α (fun _ ↦ c) (Set.Icc a b)),
    rdsIntegral_integrator_const]
/-- Nonnegative linear combinations of monotone integrators preserve `RDSIntegrableOn`. -/
theorem RDSIntegrableOn.linear_integrator_nonneg {a b r₁ r₂ : ℝ} {f α β : ℝ → ℝ}
    (hα_mono : MonotoneOn α (Set.Icc a b)) (hβ_mono : MonotoneOn β (Set.Icc a b))
    (hα : RDSIntegrableOn f α a b) (hβ : RDSIntegrableOn f β a b) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    RDSIntegrableOn f (fun x ↦ r₁ * α x + r₂ * β x) a b :=
  (rdsIntegrableOn_iff_rdsIntegrableMono (monotoneOn_linear_nonneg hα_mono hβ_mono hr₁ hr₂)).mpr
    (rdsIntegrableMono_linear_integrator_nonneg
      ((rdsIntegrableOn_iff_rdsIntegrableMono hα_mono).mp hα)
      ((rdsIntegrableOn_iff_rdsIntegrableMono hβ_mono).mp hβ) hr₁ hr₂).1
/-- Linearity of `rdsIntegral` under nonnegative linear combinations of monotone integrators. -/
theorem rdsIntegral_linear_integrator_nonneg {a b r₁ r₂ : ℝ} {f α β : ℝ → ℝ}
    (hα_mono : MonotoneOn α (Set.Icc a b)) (hβ_mono : MonotoneOn β (Set.Icc a b))
    (hα : RDSIntegrableOn f α a b) (hβ : RDSIntegrableOn f β a b) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    rdsIntegral a b f (fun x ↦ r₁ * α x + r₂ * β x) =
      r₁ * rdsIntegral a b f α + r₂ * rdsIntegral a b f β := by
  rw [rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn
      (monotoneOn_linear_nonneg hα_mono hβ_mono hr₁ hr₂)
      (RDSIntegrableOn.linear_integrator_nonneg hα_mono hβ_mono hα hβ hr₁ hr₂),
    rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hα_mono hα,
    rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hβ_mono hβ]
  exact (rdsIntegrableMono_linear_integrator_nonneg
    ((rdsIntegrableOn_iff_rdsIntegrableMono hα_mono).mp hα)
    ((rdsIntegrableOn_iff_rdsIntegrableMono hβ_mono).mp hβ) hr₁ hr₂).2
/-- Adding a constant to the integrator preserves `RDSIntegrableOn`. -/
theorem RDSIntegrableOn.add_const_integrator {a b : ℝ} {f α : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) (c : ℝ) : RDSIntegrableOn f (fun x ↦ α x + c) a b := by
  obtain ⟨hab, hbdd, hα, α₁, α₂, hα₁, hα₂, hdec, hi₁, hi₂⟩ := hf
  exact ⟨hab, hbdd, hα.add (boundedVariationOn_const_Icc a b c), fun x ↦ α₁ x + c, α₂,
    monotoneOn_add_const hα₁ c, hα₂, fun x hx ↦ by linarith [hdec x hx],
    (rdsIntegrableMono_linear_integrator_nonneg hi₁
      (rdsIntegrableMono_and_lower_integrator_const hab hbdd c).1 zero_le_one zero_le_one).1.congr
      (Set.eqOn_refl f _) fun _ _ ↦ by ring, hi₂⟩
/-- Adding a constant to the integrator leaves `rdsIntegral` unchanged. -/
theorem rdsIntegral_add_const_integrator (a b : ℝ) (f α : ℝ → ℝ) (c : ℝ) :
    rdsIntegral a b f (fun x ↦ α x + c) = rdsIntegral a b f α := by
  by_cases hf : RDSIntegrableOn f α a b
  · obtain ⟨hab, hbdd, _, α₁, α₂, _, _, hdec, hi₁, hi₂⟩ := hf
    have hc := rdsIntegrableMono_and_lower_integrator_const hab hbdd c
    have hcomb := rdsIntegrableMono_linear_integrator_nonneg hi₁ hc.1 zero_le_one zero_le_one
    have hi₁c := hcomb.1.congr (Set.eqOn_refl f _) fun x _ ↦
      show 1 * α₁ x + 1 * c = α₁ x + c by ring
    have hlow : rdsLowerIntegral a b f (fun x ↦ α₁ x + c) = rdsLowerIntegral a b f α₁ := by
      rw [rdsLowerIntegral_congr (Set.eqOn_refl f _) (fun x _ ↦ show α₁ x + c = 1 * α₁ x + 1 * c
        by ring), hcomb.2, hc.2]; ring
    rw [rdsIntegral_eq_of_decomp hdec hi₁ hi₂,
      rdsIntegral_eq_of_decomp (fun x hx ↦ by linarith [hdec x hx]) hi₁c hi₂, hlow]
  · have hfc : ¬ RDSIntegrableOn f (fun x ↦ α x + c) a b := fun hc ↦
      hf ((hc.add_const_integrator (-c)).congr (Set.eqOn_refl f _) fun _ _ ↦ by ring)
    classical rw [rdsIntegral_def, rdsIntegral_def]; split_ifs; rfl
/-- Subtracting a constant from the integrator leaves `rdsIntegral` unchanged. -/
theorem rdsIntegral_sub_const_integrator (a b : ℝ) (f α : ℝ → ℝ) (c : ℝ) :
    rdsIntegral a b f (fun x ↦ α x - c) = rdsIntegral a b f α := by
  simpa [sub_eq_add_neg] using rdsIntegral_add_const_integrator a b f α (-c)
/-- Jordan-decomposition independence for `rdsIntegral`. -/
theorem rdsIntegral_sub_eq_of_decomp {a b : ℝ} {f α₁ α₂ β₁ β₂ : ℝ → ℝ}
    (hmα₁ : MonotoneOn α₁ (Set.Icc a b)) (hmα₂ : MonotoneOn α₂ (Set.Icc a b))
    (hmβ₁ : MonotoneOn β₁ (Set.Icc a b)) (hmβ₂ : MonotoneOn β₂ (Set.Icc a b))
    (hα₁ : RDSIntegrableOn f α₁ a b) (hα₂ : RDSIntegrableOn f α₂ a b)
    (hβ₁ : RDSIntegrableOn f β₁ a b) (hβ₂ : RDSIntegrableOn f β₂ a b)
    (heq : ∀ x ∈ Set.Icc a b, α₁ x - α₂ x = β₁ x - β₂ x) :
    rdsIntegral a b f α₁ - rdsIntegral a b f α₂ = rdsIntegral a b f β₁ - rdsIntegral a b f β₂ := by
  rw [rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hmα₁ hα₁,
    rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hmα₂ hα₂,
    rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hmβ₁ hβ₁,
    rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hmβ₂ hβ₂]
  exact rdsLowerIntegral_sub_eq_of_decomp
    ((rdsIntegrableOn_iff_rdsIntegrableMono hmα₁).mp hα₁)
    ((rdsIntegrableOn_iff_rdsIntegrableMono hmα₂).mp hα₂)
    ((rdsIntegrableOn_iff_rdsIntegrableMono hmβ₁).mp hβ₁)
    ((rdsIntegrableOn_iff_rdsIntegrableMono hmβ₂).mp hβ₂) heq

private lemma isStepFun_rdsIntegrableMono_and_eq {a b : ℝ} {f α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hf : IsStepFun a b f) :
    RDSIntegrableMono f α a b ∧ rdsLowerIntegral a b f α = rdsStepIntegral a b f α := by
  have h1 := rdsStepIntegral_le_rdsLowerIntegral hα hf.1 ⟨hf, fun _ _ ↦ le_rfl⟩
  have h2 := rdsLowerIntegral_le_rdsUpperIntegral hf.lt_endpoints hα hf.1
  have h3 := rdsUpperIntegral_le_rdsStepIntegral hα hf.1 ⟨hf, fun _ _ ↦ le_rfl⟩
  exact ⟨⟨hf.lt_endpoints, hf.1, hα, le_antisymm h2 (h3.trans h1)⟩, le_antisymm (h2.trans h3) h1⟩
/-- Every step function `f` on `[a, b]` belongs to `RDS_α[a, b]` for `α ∈ BV[a, b]` and its step
integral equals its RDS integral. -/
theorem rdsIntegrableOn_and_rdsStepIntegral_eq {a b : ℝ} {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hf : IsStepFun a b f) :
    RDSIntegrableOn f α a b ∧ rdsStepIntegral a b f α = rdsIntegral a b f α := by
  have hab := hf.lt_endpoints
  let α₁ : ℝ → ℝ := fun x ↦ posVariationFun a b α x + α a; let α₂ : ℝ → ℝ := negVariationFun a b α
  have hm₁ := monotoneOn_add_const (monotoneOn_posVariationFun hab.le hα) (α a)
  have hm₂ := monotoneOn_negVariationFun hab.le hα
  have hdec : ∀ x ∈ Set.Icc a b, α x = α₁ x - α₂ x := fun x _ ↦ by
    dsimp only [α₁, α₂]; linarith [jordan_decomposition_eq a b α x]
  obtain ⟨hi₁, hlow₁⟩ := isStepFun_rdsIntegrableMono_and_eq hm₁ hf
  obtain ⟨hi₂, hlow₂⟩ := isStepFun_rdsIntegrableMono_and_eq hm₂ hf
  refine ⟨⟨hab, hf.1, hα, α₁, α₂, hm₁, hm₂, hdec, hi₁, hi₂⟩, ?_⟩
  rw [rdsIntegral_eq_of_decomp hdec hi₁ hi₂, hlow₁, hlow₂,
    ← rdsStepIntegral_integrator_sub (boundedVariationOn_of_monotoneOn_Icc hm₁)
      (boundedVariationOn_of_monotoneOn_Icc hm₂) hf]
  exact rdsStepIntegral_congr (Set.eqOn_refl f _) hdec
/-- Every step function on `[a, b]` is RDS-integrable with respect to `α ∈ BV[a, b]`. -/
theorem IsStepFun.rdsIntegrableOn {a b : ℝ} {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hf : IsStepFun a b f) :
    RDSIntegrableOn f α a b := (rdsIntegrableOn_and_rdsStepIntegral_eq hα hf).1
/-- For any step function `f` on `[a, b]` and `α ∈ BV[a, b]`, `rdsStepIntegral = rdsIntegral`. -/
theorem rdsStepIntegral_eq_rdsIntegral {a b : ℝ} {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) (hf : IsStepFun a b f) :
    rdsStepIntegral a b f α = rdsIntegral a b f α :=
  (rdsIntegrableOn_and_rdsStepIntegral_eq hα hf).2
@[simp] theorem rdsIntegral_zero (a b : ℝ) (α : ℝ → ℝ) : rdsIntegral a b 0 α = 0 := by
  by_cases h : a < b ∧ BoundedVariationOn α (Set.Icc a b)
  · have h0 : IsStepFun a b 0 := isStepFun_const h.1 0
    rw [← rdsStepIntegral_eq_rdsIntegral h.2 h0, rdsStepIntegral_zero]
  · have hnot : ¬ RDSIntegrableOn 0 α a b := fun hi ↦ h ⟨hi.1, hi.2.2.1⟩
    classical rw [rdsIntegral_def]; split_ifs; rfl

/-- Converse integrator-linearity for monotone integrators with strictly positive weights. -/
theorem rdsIntegrableOn_of_linear_integrator_pos {a b r₁ r₂ : ℝ} {f α β : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hβ : MonotoneOn β (Set.Icc a b)) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hγ : RDSIntegrableOn f (fun x ↦ r₁ * α x + r₂ * β x) a b) :
    RDSIntegrableOn f α a b ∧ RDSIntegrableOn f β a b := by
  have hiγ := (rdsIntegrableOn_iff_rdsIntegrableMono
    (monotoneOn_linear_nonneg hα hβ hr₁.le hr₂.le)).mp hγ
  exact ⟨(rdsIntegrableOn_iff_rdsIntegrableMono hα).mpr
      (rdsIntegrableMono_of_linear_integrator_pos_left hα hβ hr₁ hr₂ hiγ),
    (rdsIntegrableOn_iff_rdsIntegrableMono hβ).mpr
      (rdsIntegrableMono_of_linear_integrator_pos_left hβ hα hr₂ hr₁
        (hiγ.congr (Set.eqOn_refl f _) fun _ _ ↦ add_comm _ _))⟩
/-- Canonical Jordan-decomposition characterization via `posVariationFun` and `negVariationFun`. -/
theorem rdsIntegrableOn_iff_posVariationFun_and_negVariationFun {a b : ℝ} {f α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) : RDSIntegrableOn f α a b ↔
      RDSIntegrableOn f (posVariationFun a b α) a b ∧
        RDSIntegrableOn f (negVariationFun a b α) a b := by
  refine ⟨fun hf ↦ ?_, fun ⟨hp, hn⟩ ↦ ?_⟩
  · obtain ⟨hab, _, _, α₁, α₂, hα₁, hα₂, hdec, hi₁, hi₂⟩ := hf
    obtain ⟨β, hβ, hβ₁, hβ₂⟩ := exists_monotoneOn_jordan_excess hab.le hα hα₁ hα₂ hdec
    have hc₁ : RDSIntegrableOn f (fun x ↦ 1 * posVariationFun a b α x + 1 * β x) a b :=
      (((rdsIntegrableOn_iff_rdsIntegrableMono hα₁).mpr hi₁).add_const_integrator (-α₁ a)).congr
        (Set.eqOn_refl f _) fun x hx ↦ by linarith [hβ₁ x hx]
    have hc₂ : RDSIntegrableOn f (fun x ↦ 1 * negVariationFun a b α x + 1 * β x) a b :=
      (((rdsIntegrableOn_iff_rdsIntegrableMono hα₂).mpr hi₂).add_const_integrator (-α₂ a)).congr
        (Set.eqOn_refl f _) fun x hx ↦ by linarith [hβ₂ x hx]
    exact ⟨(rdsIntegrableOn_of_linear_integrator_pos (monotoneOn_posVariationFun hab.le hα) hβ
        zero_lt_one zero_lt_one hc₁).1,
      (rdsIntegrableOn_of_linear_integrator_pos (monotoneOn_negVariationFun hab.le hα) hβ
        zero_lt_one zero_lt_one hc₂).1⟩
  · have hab := hp.1
    have hmPc := monotoneOn_add_const (monotoneOn_posVariationFun hab.le hα) (α a)
    have hmN := monotoneOn_negVariationFun hab.le hα
    exact ⟨hab, hp.2.1, hα, fun x ↦ posVariationFun a b α x + α a, negVariationFun a b α,
      hmPc, hmN, fun x _ ↦ by linarith [jordan_decomposition_eq a b α x],
      (rdsIntegrableOn_iff_rdsIntegrableMono hmPc).mp (hp.add_const_integrator (α a)),
      (rdsIntegrableOn_iff_rdsIntegrableMono hmN).mp hn⟩
/-- Canonical Jordan-decomposition formula `∫_a^b f dα = ∫_a^b f d(Pα) - ∫_a^b f d(Nα)`. -/
theorem rdsIntegral_eq_posVariationFun_sub_negVariationFun {a b : ℝ} {f α : ℝ → ℝ}
    (hf : RDSIntegrableOn f α a b) : rdsIntegral a b f α =
      rdsIntegral a b f (posVariationFun a b α) - rdsIntegral a b f (negVariationFun a b α) := by
  have hab := hf.1; have hα := hf.2.2.1
  obtain ⟨hp, hn⟩ := (rdsIntegrableOn_iff_posVariationFun_and_negVariationFun hα).mp hf
  have hmPc := monotoneOn_add_const (monotoneOn_posVariationFun hab.le hα) (α a)
  have hmN := monotoneOn_negVariationFun hab.le hα
  have hpc := hp.add_const_integrator (α a)
  rw [rdsIntegral_eq_of_decomp (α₁ := fun x ↦ posVariationFun a b α x + α a)
      (α₂ := negVariationFun a b α) (fun x _ ↦ by linarith [jordan_decomposition_eq a b α x])
      ((rdsIntegrableOn_iff_rdsIntegrableMono hmPc).mp hpc)
      ((rdsIntegrableOn_iff_rdsIntegrableMono hmN).mp hn),
    ← rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hmPc hpc,
    ← rdsIntegral_eq_rdsLowerIntegral_of_monotoneOn hmN hn, rdsIntegral_add_const_integrator]


end Papers.arxiv_2405_18341

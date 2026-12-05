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
public import «Papers».arxiv_2412_19410.Defs
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Dynamic Programming Principles: Measurability, Comparison, Barriers & Existence
Section 4.1 (`main.tex` L1186–1446) of del Teso and Rossi (`arXiv:2412.19410v1`): Borel
measurability of averaging operators, comparison (`lem:comparisonDPP`), exponential barriers
(`lem:barrier`), and existence, uniqueness, and uniform Picard convergence (`Lemma 4.4`). -/
public section
noncomputable section
namespace Papers.arxiv_2412_19410
open Filter MeasureTheory Metric Set
open scoped Pointwise Topology
local notation "Euc " d:max => EuclideanSpace ℝ (Fin d)
local notation "AvgOp " d:max => (Euc d → ℝ) → (Euc d → ℝ) → Euc d → ℝ
local notation "gball(" d ", " p ", " x ", " r ")" => ball x (gammaParam d p * r)
local notation "rPos(" p ", " ε ", " c ")" => ε ^ 2 * c ^ (1 - alphaParam p)
local notation "rTow(" p ", " ε ", " c ")" => ε * c ^ (-alphaParam p / 2)
local notation "posCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sSup (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x
local notation "negCand(" d ", " p ", " ε ", " φ ", " x ", " c ")" =>
  alphaParam p * sInf (Set.image φ (ball x rPos(p, ε, c))) +
    (1 - alphaParam p) * tugOfWarMean d p rTow(p, ε, c) φ x
/-! ### Section 1: Bounded Borel Predicates, DPP Definitions & Averaging-Operator Measurability -/
/-- Bounded Borel-measurable function $u \colon \mathbb{R}^d \to \mathbb{R}$. -/
def IsBoundedBorel {d : ℕ} (u : Euc d → ℝ) : Prop := Measurable u ∧ ∃ B : ℝ, ∀ x : Euc d, |u x| ≤ B
/-- Subsolution of `(DPP)` (`\eqref{eq:DPP}`, `main.tex` L1229–1231). -/
def IsDPPSubsol {d : ℕ} (A : AvgOp d) (p ε : ℝ) (Ω : Set (Euc d)) (f f₂ g₂ u : Euc d → ℝ) : Prop :=
  (∀ x ∈ Ω, u x ≤ A u f x - ε ^ 2 * signedPower p (f₂ x)) ∧ (∀ x ∈ Ωᶜ, u x ≤ g₂ x)
/-- Supersolution of `(DPP)` (`\eqref{eq:DPP}`, `main.tex` L1221–1223). -/
def IsDPPSupersol {d : ℕ} (A : AvgOp d) (p ε : ℝ) (Ω : Set (Euc d)) (f f₁ g₁ u : Euc d → ℝ) :
    Prop := (∀ x ∈ Ω, A u f x - ε ^ 2 * signedPower p (f₁ x) ≤ u x) ∧ (∀ x ∈ Ωᶜ, g₁ x ≤ u x)
/-- Solution of `(DPP)` (`\eqref{eq:DPP}`, `main.tex` L1190–1196). -/
def IsDPPSol {d : ℕ} (A : AvgOp d) (p ε : ℝ) (Ω : Set (Euc d)) (f g u : Euc d → ℝ) : Prop :=
  (∀ x ∈ Ω, u x = A u f x - ε ^ 2 * signedPower p (f x)) ∧ (∀ x ∈ Ωᶜ, u x = g x)
section BasicAPI
variable {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} {Ω : Set (Euc d)}
theorem isBoundedBorel_def (u : Euc d → ℝ) :
    IsBoundedBorel u ↔ Measurable u ∧ ∃ B : ℝ, ∀ x : Euc d, |u x| ≤ B := Iff.rfl
theorem IsBoundedBorel.measurable {u : Euc d → ℝ} (hu : IsBoundedBorel u) : Measurable u := hu.1
theorem IsBoundedBorel.aestronglyMeasurable {u : Euc d → ℝ} (hu : IsBoundedBorel u)
    {μ : Measure (Euc d)} : AEStronglyMeasurable u μ := hu.1.aestronglyMeasurable
theorem IsBoundedBorel.bdd {u : Euc d → ℝ} (hu : IsBoundedBorel u) :
    ∃ B : ℝ, ∀ x : Euc d, |u x| ≤ B := hu.2
theorem isBoundedBorel_const (c : ℝ) :
    IsBoundedBorel (fun _ : Euc d ↦ c) := ⟨measurable_const, |c|, fun _ ↦ le_rfl⟩
theorem IsBoundedBorel.neg {u : Euc d → ℝ} (hu : IsBoundedBorel u) :
    IsBoundedBorel (-u) := ⟨hu.1.neg, hu.2.imp fun _ h x ↦ by simpa using h x⟩
theorem IsBoundedBorel.add {u v : Euc d → ℝ} (hu : IsBoundedBorel u) (hv : IsBoundedBorel v) :
    IsBoundedBorel (u + v) := ⟨hu.1.add hv.1, hu.2.choose + hv.2.choose, fun x ↦
  (abs_add_le _ _).trans (add_le_add (hu.2.choose_spec x) (hv.2.choose_spec x))⟩
theorem IsBoundedBorel.sub {u v : Euc d → ℝ} (hu : IsBoundedBorel u) (hv : IsBoundedBorel v) :
    IsBoundedBorel (u - v) := by simpa [sub_eq_add_neg] using hu.add hv.neg
theorem IsBoundedBorel.add_const {u : Euc d → ℝ} (hu : IsBoundedBorel u) (c : ℝ) :
    IsBoundedBorel (fun x ↦ u x + c) := hu.add (isBoundedBorel_const c)
theorem IsBoundedBorel.sub_const {u : Euc d → ℝ} (hu : IsBoundedBorel u) (c : ℝ) :
    IsBoundedBorel (fun x ↦ u x - c) := hu.sub (isBoundedBorel_const c)
theorem IsBoundedBorel.ite {P : Euc d → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x})
    {u v : Euc d → ℝ} (hu : IsBoundedBorel u) (hv : IsBoundedBorel v) :
    IsBoundedBorel (fun x ↦ if P x then u x else v x) :=
  ⟨Measurable.ite hP hu.1 hv.1, max hu.2.choose hv.2.choose, fun x ↦ by dsimp; split_ifs; exacts
    [((hu.2.choose_spec x).trans (le_max_left _ _)),
     ((hv.2.choose_spec x).trans (le_max_right _ _))]⟩
theorem measurable_indicator_of_continuousOn {s : Set (Euc d)} (hs : MeasurableSet s)
    {g : Euc d → ℝ} (hg : ContinuousOn g s) : Measurable (s.indicator g) :=
  measurable_of_Iio fun t ↦ let ⟨U, hU, hUs⟩ := continuousOn_iff'.mp hg (Iio t) isOpen_Iio
    (show s.indicator g ⁻¹' Iio t = (U ∩ s) ∪ (if 0 < t then sᶜ else ∅) by
      ext x; by_cases hx : x ∈ s
      · simp [hx, show x ∈ U ∩ s ↔ g x < t by simpa [hx] using (Set.ext_iff.mp hUs x).symm]
      · by_cases ht : 0 < t <;> simp [hx, ht]) ▸
      (hU.measurableSet.inter hs).union (by split_ifs; exacts [hs.compl, .empty])
theorem isBoundedBorel_indicator_of_continuousOn {s : Set (Euc d)} (hs : MeasurableSet s)
    {g : Euc d → ℝ} (hg : ContinuousOn g s) (hb : ∃ B : ℝ, ∀ x ∈ s, |g x| ≤ B) :
    IsBoundedBorel (s.indicator g) := ⟨measurable_indicator_of_continuousOn hs hg, max hb.choose 0,
  fun x ↦ (em (x ∈ s)).elim (fun hx ↦ (indicator_of_mem hx g).symm ▸
    (hb.choose_spec x hx).trans (le_max_left _ _)) fun hx ↦ by simp [hx]⟩
theorem isDPPSubsol_def (A : AvgOp d) (f f₂ g₂ u : Euc d → ℝ) : IsDPPSubsol A p ε Ω f f₂ g₂ u ↔
    (∀ x ∈ Ω, u x ≤ A u f x - ε ^ 2 * signedPower p (f₂ x)) ∧ (∀ x ∈ Ωᶜ, u x ≤ g₂ x) := Iff.rfl
theorem isDPPSupersol_def (A : AvgOp d) (f f₁ g₁ u : Euc d → ℝ) : IsDPPSupersol A p ε Ω f f₁ g₁ u ↔
    (∀ x ∈ Ω, A u f x - ε ^ 2 * signedPower p (f₁ x) ≤ u x) ∧ (∀ x ∈ Ωᶜ, g₁ x ≤ u x) := Iff.rfl
theorem isDPPSol_def (A : AvgOp d) (f g u : Euc d → ℝ) : IsDPPSol A p ε Ω f g u ↔
    (∀ x ∈ Ω, u x = A u f x - ε ^ 2 * signedPower p (f x)) ∧ (∀ x ∈ Ωᶜ, u x = g x) := Iff.rfl
theorem isDPPSol_iff {A : AvgOp d} {f g u : Euc d → ℝ} : IsDPPSol A p ε Ω f g u ↔
    IsDPPSubsol A p ε Ω f f g u ∧ IsDPPSupersol A p ε Ω f f g u :=
  ⟨fun ⟨a, b⟩ ↦ ⟨⟨fun x h ↦ (a x h).le, fun x h ↦ (b x h).le⟩, fun x h ↦ (a x h).ge,
    fun x h ↦ (b x h).ge⟩, fun ⟨⟨a, b⟩, ⟨c, e⟩⟩ ↦
    ⟨fun x h ↦ le_antisymm (a x h) (c x h), fun x h ↦ le_antisymm (b x h) (e x h)⟩⟩
private lemma isDPPSubsol_neg_of {A B : AvgOp d} (hAB : ∀ u f x, A (-u) (-f) x = -B u f x)
    (hp : 1 < p) {f f₁ g₁ u : Euc d → ℝ} :
    IsDPPSubsol A p ε Ω (-f) (-f₁) (-g₁) (-u) ↔ IsDPPSupersol B p ε Ω f f₁ g₁ u := by
  simp only [isDPPSubsol_def, isDPPSupersol_def, hAB, Pi.neg_apply, signedPower_neg hp]
  exact and_congr (forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
    (forall₂_congr fun _ _ ↦ neg_le_neg_iff)
theorem isDPPSubsol_avgOpUpper_neg_iff (hp : 1 < p) {f f₁ g₁ u : Euc d → ℝ} :
    IsDPPSubsol (avgOpUpper d p m M ε) p ε Ω (-f) (-f₁) (-g₁) (-u) ↔
      IsDPPSupersol (avgOpLower d p m M ε) p ε Ω f f₁ g₁ u :=
  isDPPSubsol_neg_of (fun _ _ _ ↦ avgOpUpper_neg d p m M ε _ _ _) hp
theorem isDPPSubsol_avgOpLower_neg_iff (hp : 1 < p) {f f₁ g₁ u : Euc d → ℝ} :
    IsDPPSubsol (avgOpLower d p m M ε) p ε Ω (-f) (-f₁) (-g₁) (-u) ↔
      IsDPPSupersol (avgOpUpper d p m M ε) p ε Ω f f₁ g₁ u :=
  isDPPSubsol_neg_of (fun _ _ _ ↦ avgOpLower_neg d p m M ε _ _ _) hp
theorem isDPPSupersol_avgOpUpper_neg_iff (hp : 1 < p) {f f₂ g₂ u : Euc d → ℝ} :
    IsDPPSupersol (avgOpUpper d p m M ε) p ε Ω (-f) (-f₂) (-g₂) (-u) ↔
      IsDPPSubsol (avgOpLower d p m M ε) p ε Ω f f₂ g₂ u := by
  rw [← isDPPSubsol_avgOpLower_neg_iff hp, neg_neg, neg_neg, neg_neg, neg_neg]
theorem isDPPSupersol_avgOpLower_neg_iff (hp : 1 < p) {f f₂ g₂ u : Euc d → ℝ} :
    IsDPPSupersol (avgOpLower d p m M ε) p ε Ω (-f) (-f₂) (-g₂) (-u) ↔
      IsDPPSubsol (avgOpUpper d p m M ε) p ε Ω f f₂ g₂ u := by
  rw [← isDPPSubsol_avgOpUpper_neg_iff hp, neg_neg, neg_neg, neg_neg, neg_neg]
theorem isDPPSol_avgOpUpper_neg_iff (hp : 1 < p) {f g u : Euc d → ℝ} :
    IsDPPSol (avgOpUpper d p m M ε) p ε Ω (-f) (-g) (-u) ↔
      IsDPPSol (avgOpLower d p m M ε) p ε Ω f g u := by
  rw [isDPPSol_iff, isDPPSol_iff, isDPPSubsol_avgOpUpper_neg_iff hp,
    isDPPSupersol_avgOpUpper_neg_iff hp, and_comm]
theorem isDPPSol_avgOpLower_neg_iff (hp : 1 < p) {f g u : Euc d → ℝ} :
    IsDPPSol (avgOpLower d p m M ε) p ε Ω (-f) (-g) (-u) ↔
      IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u := by
  rw [← isDPPSol_avgOpUpper_neg_iff hp, neg_neg, neg_neg, neg_neg]
end BasicAPI
section Helpers
private lemma sSup_neg' {α} (f : α → ℝ) (s : Set α) : sSup ((-f) '' s) = -sInf (f '' s) := by
  rw [show (-f) '' s = -(f '' s) by ext; simp [Set.mem_neg, neg_eq_iff_eq_neg], Real.sSup_neg]
private lemma bddAbove_on {d} {B : ℝ} {φ : Euc d → ℝ} {s : Set (Euc d)} (hB : ∀ y ∈ s, |φ y| ≤ B) :
    BddAbove (φ '' s) := ⟨B, by rintro _ ⟨y, hy, rfl⟩; exact (le_abs_self _).trans (hB y hy)⟩
private lemma bddBelow_on {d} {B : ℝ} {φ : Euc d → ℝ} {s : Set (Euc d)} (hB : ∀ y ∈ s, |φ y| ≤ B) :
    BddBelow (φ '' s) := ⟨-B, fun _ ⟨y, hy, h⟩ ↦ by linarith [h, abs_le.mp (hB y hy)]⟩
private lemma vol_ball_pos {d : ℕ} (x : Euc d) {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (isOpen_ball.measure_ne_zero volume (nonempty_ball.mpr hr))
    measure_ball_lt_top.ne
private lemma vol_ball_eq {d : ℕ} (x : Euc d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : Euc d) 1) := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d)]; rfl
private lemma integrableOn_of_bdd {d : ℕ} {s : Set (Euc d)} (hs : MeasurableSet s)
    (hsb : Bornology.IsBounded s) {φ : Euc d → ℝ} (hm : AEStronglyMeasurable φ (volume.restrict s))
    {B : ℝ} (hB : ∀ y ∈ s, |φ y| ≤ B) : IntegrableOn φ s volume :=
  have : Fact (volume s < ⊤) := ⟨hsb.measure_lt_top⟩
  Integrable.of_bound hm B (ae_restrict_of_forall_mem hs fun y hy ↦ by simpa using hB y hy)
private lemma gball_rad_pos (d : ℕ) {p ε c : ℝ} (hp : 2 < p) (hε : 0 < ε) (hc : 0 < c) :
    0 < gammaParam d p * rTow(p, ε, c) :=
  mul_pos (gammaParam_pos d hp.le) (mul_pos hε (Real.rpow_pos_of_pos hc _))
private lemma gball_rad_anti (d : ℕ) {p ε a b : ℝ} (hp : 2 < p) (hε : 0 < ε) (ha : 0 < a)
    (hab : a ≤ b) : gammaParam d p * rTow(p, ε, b) ≤ gammaParam d p * rTow(p, ε, a) :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hab
    (by linarith [alphaParam_pos hp])) hε.le) (gammaParam_nonneg d p)
private lemma coord_sub_le_dist {d : ℕ} (y z : Euc d) (i : Fin d) :
    |y.ofLp i - z.ofLp i| ≤ dist y z := by
  simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) i
private lemma tugOfWarMean_le_bdd {d : ℕ} {p r B : ℝ} (hp : 2 ≤ p) (hr : 0 < r) {ψ : Euc d → ℝ}
    {x : Euc d} (hm : AEStronglyMeasurable ψ (volume.restrict (gball(d, p, x, r))))
    (hB : ∀ y ∈ gball(d, p, x, r), |ψ y| ≤ B) : tugOfWarMean d p r ψ x ≤ B := by
  have hne := nonempty_ball (x := x).mpr (mul_pos (gammaParam_pos d hp) hr)
  refine (tugOfWarMean_mono hp hr hm aestronglyMeasurable_const ⟨B, hB⟩ ⟨B, fun _ _ ↦ by
    rw [abs_of_nonneg ((abs_nonneg _).trans (hB x (mem_ball_self (mul_pos (gammaParam_pos d hp)
      hr))))]⟩ fun y hy ↦ (abs_le.mp (hB y hy)).2).trans_eq ?_
  rw [tugOfWarMean_def, hne.image_const, csSup_singleton, csInf_singleton,
    setAverage_const (isOpen_ball.measure_ne_zero volume hne) measure_ball_lt_top.ne]; ring
private lemma cand_bounds {d : ℕ} {p ε R c : ℝ} (hp : 2 < p) (hε : 0 < ε) (hc : 0 < c)
    (hR₁ : rPos(p, ε, c) ≤ R) (hR₂ : gammaParam d p * rTow(p, ε, c) ≤ R) {φ : Euc d → ℝ}
    {x : Euc d} (hm : AEStronglyMeasurable φ (volume.restrict (ball x R))) {B : ℝ}
    (hB : ∀ y ∈ ball x R, |φ y| ≤ B) :
    |posCand(d, p, ε, φ, x, c)| ≤ B ∧ |negCand(d, p, ε, φ, x, c)| ≤ B := by
  have hr1 : 0 < rPos(p, ε, c) := mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hc _)
  have hs1 := ball_subset_ball (x := x) hR₁; have hs2 := ball_subset_ball (x := x) hR₂
  have hle {ψ : Euc d → ℝ} (hmψ : AEStronglyMeasurable ψ (volume.restrict (ball x R)))
      (hb : ∀ y ∈ ball x R, |ψ y| ≤ B) : posCand(d, p, ε, ψ, x, c) ≤ B := by
    nlinarith [csSup_le ((nonempty_ball (x := x).mpr hr1).image ψ) fun _ ⟨y, hy, h⟩ ↦
        h ▸ (abs_le.mp (hb y (hs1 hy))).2, tugOfWarMean_le_bdd hp.le
        (mul_pos hε (Real.rpow_pos_of_pos hc _)) (hmψ.mono_set hs2) fun y hy ↦ hb y (hs2 hy),
      alphaParam_pos hp, one_sub_alphaParam_pos (by linarith : 1 < p)]
  have hpb := hle hm hB; have hpb' := hle hm.neg fun y hy ↦ by simpa using hB y hy
  rw [sSup_neg', tugOfWarMean_neg] at hpb'
  have hsi := (csInf_le (bddBelow_on fun y hy ↦ hB y (hs1 hy)) (mem_image_of_mem φ
    (mem_ball_self hr1))).trans (le_csSup (bddAbove_on fun y hy ↦ hB y (hs1 hy))
    (mem_image_of_mem φ (mem_ball_self hr1)))
  exact ⟨abs_le.mpr ⟨by nlinarith [alphaParam_pos hp], hpb⟩,
    abs_le.mpr ⟨by linarith [alphaParam_pos hp], by nlinarith [alphaParam_pos hp]⟩⟩
private lemma cand_bounds_bb {d : ℕ} {p ε c : ℝ} (hp : 2 < p) (hε : 0 < ε) (hc : 0 < c)
    {φ : Euc d → ℝ} (hφ : IsBoundedBorel φ) (x : Euc d) :
    |posCand(d, p, ε, φ, x, c)| ≤ hφ.2.choose ∧ |negCand(d, p, ε, φ, x, c)| ≤ hφ.2.choose :=
  cand_bounds hp hε hc (le_max_left _ _) (le_max_right _ _) hφ.aestronglyMeasurable
    fun y _ ↦ hφ.2.choose_spec y
private lemma lsc_const_mul {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ}
    (hf : LowerSemicontinuous f) {c : ℝ} (hc : 0 ≤ c) : LowerSemicontinuous (fun z ↦ c * f z) :=
  (continuous_const_mul c).comp_lowerSemicontinuous hf fun _ _ h ↦ mul_le_mul_of_nonneg_left h hc
private lemma lsc_sSup_ball {Z : Type*} [TopologicalSpace Z] {d : ℕ} {φ : Euc d → ℝ} {B : ℝ}
    (hB : ∀ y, |φ y| ≤ B) {x : Z → Euc d} (hx : Continuous x) {r : Z → ℝ} (hr : Continuous r)
    (hr_pos : ∀ z, 0 < r z) : LowerSemicontinuous (fun z ↦ sSup (φ '' ball (x z) (r z))) :=
  lowerSemicontinuous_iff_isOpen_preimage.mpr fun _ ↦ isOpen_iff_forall_mem_open.mpr fun z₀ hz₀ ↦
    let ⟨_, ⟨y, hy, rfl⟩, hty⟩ :=
      (lt_csSup_iff (bddAbove_on fun y _ ↦ hB y) ((nonempty_ball.mpr (hr_pos z₀)).image φ)).mp hz₀
    ⟨{z | dist y (x z) < r z}, fun _ hz ↦ hty.trans_le (le_csSup (bddAbove_on fun y _ ↦ hB y)
      (mem_image_of_mem φ hz)), isOpen_lt (continuous_const.dist hx) hr, hy⟩
private lemma usc_sInf_ball {Z : Type*} [TopologicalSpace Z] {d : ℕ} {φ : Euc d → ℝ} {B : ℝ}
    (hB : ∀ y, |φ y| ≤ B) {x : Z → Euc d} (hx : Continuous x) {r : Z → ℝ} (hr : Continuous r)
    (hr_pos : ∀ z, 0 < r z) : UpperSemicontinuous (fun z ↦ sInf (φ '' ball (x z) (r z))) :=
  (show (fun z ↦ sInf (φ '' ball (x z) (r z))) = -(fun z ↦ sSup ((-φ) '' ball (x z) (r z))) from
    funext fun z ↦ by rw [Pi.neg_apply, sSup_neg', neg_neg]) ▸
    (lsc_sSup_ball (φ := -φ) (fun y ↦ by simpa using hB y) hx hr hr_pos).neg
private lemma continuous_setAverage_ball {Z : Type*} [MetricSpace Z] {d : ℕ} (hd : 0 < d)
    {φ : Euc d → ℝ} (hφ : IsBoundedBorel φ) {x : Z → Euc d} (hx : Continuous x) {r : Z → ℝ}
    (hr : Continuous r) (hr_pos : ∀ z, 0 < r z) :
    Continuous (fun z ↦ ⨍ y in ball (x z) (r z), φ y) := by
  have := Fin.pos_iff_nonempty.mp hd; obtain ⟨B, hB⟩ := hφ.2
  have hvol : Continuous (fun z ↦ (volume.real (ball (x z) (r z)))⁻¹) := by
    simp_rw [fun z ↦ vol_ball_eq (x z) (hr_pos z)]
    exact ((hr.pow d).mul continuous_const).inv₀ fun z ↦
      (mul_pos (pow_pos (hr_pos z) d) (vol_ball_pos (0 : Euc d) one_pos)).ne'
  refine (hvol.mul (continuous_iff_continuousAt.mpr fun z₀ ↦ ?_)).congr fun z ↦ by
    rw [setAverage_eq, smul_eq_mul]; rfl
  rw [ContinuousAt]; simp_rw [← integral_indicator measurableSet_ball]; set Rb := r z₀ + 1
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ (ball (x z₀) Rb).indicator
    (fun _ ↦ B) y) (Eventually.of_forall fun _ ↦ (hφ.1.indicator
      measurableSet_ball).aestronglyMeasurable) ?_ ((integrable_indicator_iff
      measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)) <| (ae_iff.mpr (by
      rw [show {a : Euc d | ¬a ∉ sphere (x z₀) (r z₀)} = sphere (x z₀) (r z₀) by ext a; simp]
      exact Measure.addHaar_sphere volume (x z₀) (r z₀))).mono fun y hy ↦ ?_
  · filter_upwards [((hx.continuousAt.dist continuousAt_const).add hr.continuousAt).eventually
      (Iio_mem_nhds (by simp [Rb] : dist (x z₀) (x z₀) + r z₀ < Rb))] with z hz
    refine Eventually.of_forall fun y ↦ ?_; by_cases hy : y ∈ ball (x z) (r z)
    · have hy' : y ∈ ball (x z₀) Rb := mem_ball.mpr ((dist_triangle y (x z) (x z₀)).trans_lt
        (by linarith [mem_ball.mp hy]))
      simpa [hy, hy'] using hB y
    · by_cases hy2 : y ∈ ball (x z₀) Rb <;> simp [hy, hy2, (abs_nonneg _).trans (hB 0)]
  · have ht : ContinuousAt (fun z ↦ dist y (x z) - r z) z₀ :=
      (continuousAt_const.dist hx.continuousAt).sub hr.continuousAt
    rcases lt_or_gt_of_ne (mt mem_sphere.mpr hy) with hlt | hgt
    · exact (indicator_of_mem (mem_ball.mpr hlt) φ).symm ▸ tendsto_const_nhds.congr'
        ((ht.eventually (Iio_mem_nhds (sub_neg.mpr hlt))).mono fun z hz ↦
          (indicator_of_mem (mem_ball.mpr (sub_neg.mp hz)) φ).symm)
    · exact (indicator_of_notMem (mt mem_ball.mp hgt.not_gt) φ).symm ▸ tendsto_const_nhds.congr'
        ((ht.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))).mono fun z hz ↦
          (indicator_of_notMem (mt mem_ball.mp (sub_pos.mp hz).not_gt) φ).symm)
private lemma measurable_csInf_lsc_add_usc {C : Type*} [MetricSpace C] [CompactSpace C] [Nonempty C]
    {d : ℕ} {L U : C × Euc d → ℝ} (hL : LowerSemicontinuous L) (hU : UpperSemicontinuous U)
    (hbdd : ∀ x : Euc d, BddBelow (range fun c : C ↦ L (c, x) + U (c, x))) :
    Measurable (fun x : Euc d ↦ sInf (range fun c : C ↦ L (c, x) + U (c, x))) :=
  measurable_of_Iio fun t ↦ by
    have hK (q : ℚ) : ∃ K : ℕ → Set (C × Euc d),
        (∀ n, IsClosed (K n)) ∧ U ⁻¹' Iio (t - (q : ℝ)) = ⋃ n, K n := by
      by_cases hOu : U ⁻¹' Iio (t - (q : ℝ)) = univ
      · exact ⟨fun _ ↦ univ, fun _ ↦ isClosed_univ, by ext; simp [hOu]⟩
      refine ⟨fun n ↦ {z | ((n : ℝ) + 1)⁻¹ ≤ infDist z (U ⁻¹' Iio (t - (q : ℝ)))ᶜ},
        fun _ ↦ isClosed_le continuous_const (continuous_infDist_pt _), Set.ext fun z ↦ ?_⟩
      simp only [mem_iUnion, mem_ofPred]; rw [not_notMem.symm.trans
        ((hU.isOpen_preimage (t - (q : ℝ))).isClosed_compl.notMem_iff_infDist_pos
          (nonempty_compl.mpr hOu))]
      exact ⟨fun h ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt h; ⟨n, by simpa [one_div] using hn.le⟩,
        fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn⟩
    choose K hKc hKe using hK
    rw [show (fun x : Euc d ↦ sInf (range fun c : C ↦ L (c, x) + U (c, x))) ⁻¹' Iio t =
        ⋃ (q : ℚ) (n : ℕ), Prod.snd '' ((L ⁻¹' Iic (q : ℝ)) ∩ K q n) by
      ext x; rw [mem_preimage, mem_Iio, csInf_lt_iff (hbdd x) (range_nonempty _)]
      simp only [mem_range, exists_exists_eq_and, mem_iUnion, mem_image, Prod.exists, mem_inter_iff,
        mem_preimage, mem_Iic]
      refine ⟨fun ⟨c, hlt⟩ ↦ ?_, fun ⟨q, n, c, y, ⟨hLq, hKn⟩, hyx⟩ ↦ ?_⟩
      · obtain ⟨q, hLq, _⟩ := exists_rat_btwn (show L (c, x) < t - U (c, x) by linarith)
        obtain ⟨n, hn⟩ := mem_iUnion.mp ((hKe q).subset (show U (c, x) < t - q by linarith))
        exact ⟨q, n, c, x, ⟨hLq.le, hn⟩, rfl⟩
      · subst hyx; have hm : U (c, y) < t - q := (hKe q).symm.subset (mem_iUnion.mpr ⟨n, hKn⟩)
        exact ⟨c, by linarith⟩]
    exact MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun n ↦
      (isClosedMap_snd_of_compactSpace _ ((hL.isClosed_preimage (q : ℝ)).inter
        (hKc q n))).measurableSet
theorem measurable_tugOfWarMean {d : ℕ} {p r : ℝ} (hp : 2 ≤ p) (hr : 0 < r) {φ : Euc d → ℝ}
    (hφ : IsBoundedBorel φ) : Measurable (tugOfWarMean d p r φ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (Euc 0) := inferInstance
    exact (funext fun x ↦ congrArg _ (Subsingleton.elim x 0) :
      tugOfWarMean 0 p r φ = fun _ ↦ tugOfWarMean 0 p r φ 0) ▸ measurable_const
  · obtain ⟨B, hB⟩ := hφ.2; have hR : 0 < gammaParam d p * r := mul_pos (gammaParam_pos d hp) hr
    exact (funext fun x ↦ (tugOfWarMean_def d p φ x r).symm) ▸
      (((((lsc_sSup_ball hB continuous_id continuous_const fun _ ↦ hR).measurable.const_mul _).add
        ((usc_sInf_ball hB continuous_id continuous_const fun _ ↦ hR).measurable.const_mul
        _)).const_mul _).add ((continuous_setAverage_ball hd hφ continuous_id continuous_const
        fun _ ↦ hR).measurable.const_mul _))
theorem isBoundedBorel_tugOfWarMean {d : ℕ} {p r : ℝ} (hp : 2 ≤ p) (hr : 0 < r) {φ : Euc d → ℝ}
    (hφ : IsBoundedBorel φ) : IsBoundedBorel (tugOfWarMean d p r φ) :=
  ⟨measurable_tugOfWarMean hp hr hφ, hφ.2.choose, fun x ↦ abs_le.mpr ⟨by
    have h := tugOfWarMean_le_bdd hp hr hφ.1.neg.aestronglyMeasurable
      (fun y _ ↦ by simpa using hφ.2.choose_spec y) (x := x)
    rw [tugOfWarMean_neg] at h; linarith,
    tugOfWarMean_le_bdd hp hr hφ.aestronglyMeasurable fun y _ ↦ hφ.2.choose_spec y⟩⟩
/-- Borel measurability of $\mathcal{A}_\varepsilon^+[\varphi]$ for bounded Borel $\varphi$. -/
theorem measurable_avgOpPos {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {φ : Euc d → ℝ} (hφ : IsBoundedBorel φ) :
    Measurable (avgOpPos d p m M ε φ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (Euc 0) := inferInstance
    exact (funext fun x ↦ by rw [Subsingleton.elim x 0] :
      avgOpPos 0 p m M ε φ = fun _ ↦ avgOpPos 0 p m M ε φ 0) ▸ measurable_const
  · obtain ⟨B, hB⟩ := hφ.2; let I := Icc (m ε) (M ε)
    have : CompactSpace ↥I := isCompact_iff_compactSpace.mp isCompact_Icc
    have : Nonempty ↥I := ⟨⟨m ε, left_mem_Icc.mpr hmM⟩⟩
    have hcp (z : ↥I × Euc d) : 0 < (z.1 : ℝ) := hm.trans_le z.1.2.1
    have hcc : Continuous (fun z : ↥I × Euc d ↦ (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    let r₂ : ↥I × Euc d → ℝ := fun z ↦ gammaParam d p * rTow(p, ε, (z.1 : ℝ))
    have hrc : Continuous r₂ :=
      continuous_const.mul (continuous_const.mul (hcc.rpow_const fun z ↦ Or.inl (hcp z).ne'))
    let L : ↥I × Euc d → ℝ := fun z ↦ alphaParam p * sSup (φ '' ball z.2 rPos(p, ε, (z.1 : ℝ))) +
      ((1 - alphaParam p) * betaParam d p * (1 / 2)) * sSup (φ '' ball z.2 (r₂ z))
    let U : ↥I × Euc d → ℝ := fun z ↦
      ((1 - alphaParam p) * betaParam d p * (1 / 2)) * sInf (φ '' ball z.2 (r₂ z)) +
      ((1 - alphaParam p) * (1 - betaParam d p)) * (⨍ y in ball z.2 (r₂ z), φ y)
    have hα1 := (one_sub_alphaParam_pos (p := p) (by linarith)).le
    have hβ0 := betaParam_nonneg d hp.le; have hβ1 := (one_sub_betaParam_pos d hp.le).le
    have hL : LowerSemicontinuous L := (lsc_const_mul (lsc_sSup_ball hB continuous_snd
      (continuous_const.mul (hcc.rpow_const fun z ↦ Or.inl (hcp z).ne'))
      fun z ↦ mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos (hcp z) _))
      (alphaParam_pos hp).le).add (lsc_const_mul (lsc_sSup_ball hB continuous_snd hrc fun z ↦
      gball_rad_pos d hp hε (hcp z)) (by positivity))
    have hU : UpperSemicontinuous U := by
      have hu1 := (lsc_const_mul (usc_sInf_ball hB continuous_snd hrc
        fun z ↦ gball_rad_pos d hp hε (hcp z)).neg
        (by positivity : 0 ≤ (1 - alphaParam p) * betaParam d p * (1 / 2))).neg
      have hu2 := (lsc_const_mul (continuous_setAverage_ball hd hφ continuous_snd hrc
        fun z ↦ gball_rad_pos d hp hε (hcp z)).upperSemicontinuous.neg
        (by positivity : 0 ≤ (1 - alphaParam p) * (1 - betaParam d p))).neg
      simpa [U, Pi.neg_def, mul_neg] using hu1.add hu2
    have heq (c : ↥I) (x : Euc d) : L (c, x) + U (c, x) = posCand(d, p, ε, φ, x, c.1) := by
      rw [tugOfWarMean_def]; dsimp [L, U, r₂]; ring
    rw [show avgOpPos d p m M ε φ = fun x ↦ sInf (range fun c : ↥I ↦ L (c, x) + U (c, x)) by
      ext x; rw [avgOpPos_def]; congr 1; ext y; simp only [mem_image, mem_range]
      exact ⟨fun ⟨c, hc, hy⟩ ↦ ⟨⟨c, hc⟩, (heq ⟨c, hc⟩ x).trans hy⟩,
        fun ⟨c, hy⟩ ↦ ⟨c.1, c.2, (heq c x).symm.trans hy⟩⟩]
    refine measurable_csInf_lsc_add_usc hL hU fun x ↦ ⟨-hφ.2.choose, by
      rintro _ ⟨c, rfl⟩; dsimp only; rw [heq c x]
      exact (abs_le.mp (cand_bounds_bb hp hε (hcp (c, x)) hφ x).1).1⟩
theorem isBoundedBorel_avgOpPos {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {φ : Euc d → ℝ} (hφ : IsBoundedBorel φ) :
    IsBoundedBorel (avgOpPos d p m M ε φ) := by
  refine ⟨measurable_avgOpPos hp hε hm hmM hφ, hφ.2.choose, fun x ↦ ?_⟩
  rw [avgOpPos_def]; have hlo : ∀ y ∈ (fun c ↦ posCand(d, p, ε, φ, x, c)) '' Icc (m ε) (M ε),
      -hφ.2.choose ≤ y := fun _ ⟨c, hc, h⟩ ↦ h ▸ (abs_le.mp (cand_bounds_bb hp hε
    (hm.trans_le hc.1) hφ x).1).1
  exact abs_le.mpr ⟨le_csInf ((nonempty_Icc.mpr hmM).image _) hlo,
    (csInf_le ⟨-hφ.2.choose, hlo⟩ (mem_image_of_mem _ (left_mem_Icc.mpr hmM))).trans
      (abs_le.mp (cand_bounds_bb hp hε hm hφ x).1).2⟩
private lemma avgOpNeg_eq_neg_pos {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} {φ : Euc d → ℝ} :
    avgOpNeg d p m M ε φ = -avgOpPos d p m M ε (-φ) :=
  funext fun x ↦ by have h := avgOpNeg_neg d p m M ε (-φ) x; rwa [neg_neg] at h
/-- Borel measurability of $\mathcal{A}_\varepsilon^-[\varphi]$ for bounded Borel $\varphi$. -/
theorem measurable_avgOpNeg {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {φ : Euc d → ℝ} (hφ : IsBoundedBorel φ) :
    Measurable (avgOpNeg d p m M ε φ) :=
  avgOpNeg_eq_neg_pos ▸ (measurable_avgOpPos hp hε hm hmM hφ.neg).neg
theorem isBoundedBorel_avgOpNeg {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {φ : Euc d → ℝ} (hφ : IsBoundedBorel φ) :
    IsBoundedBorel (avgOpNeg d p m M ε φ) :=
  avgOpNeg_eq_neg_pos ▸ (isBoundedBorel_avgOpPos hp hε hm hmM hφ.neg).neg
theorem isBoundedBorel_avgOpUpper {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {φ f : Euc d → ℝ} (hφ : IsBoundedBorel φ)
    (hf : Measurable f) : IsBoundedBorel (avgOpUpper d p m M ε φ f) :=
  (funext (avgOpUpper_def d p m M ε φ f)) ▸ (isBoundedBorel_avgOpPos hp hε hm hmM hφ).ite
    (hf measurableSet_Ici) (isBoundedBorel_avgOpNeg hp hε hm hmM hφ)
/-- Borel measurability of $\overline{\mathcal{A}}_\varepsilon[\varphi; f]$. -/
theorem measurable_avgOpUpper {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {φ f : Euc d → ℝ} (hφ : IsBoundedBorel φ)
    (hf : Measurable f) : Measurable (avgOpUpper d p m M ε φ f) :=
  (isBoundedBorel_avgOpUpper hp hε hm hmM hφ hf).1
theorem isBoundedBorel_avgOpLower {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {φ f : Euc d → ℝ} (hφ : IsBoundedBorel φ)
    (hf : Measurable f) : IsBoundedBorel (avgOpLower d p m M ε φ f) :=
  (funext (avgOpLower_def d p m M ε φ f)) ▸ (isBoundedBorel_avgOpPos hp hε hm hmM hφ).ite
    (hf measurableSet_Ioi) (isBoundedBorel_avgOpNeg hp hε hm hmM hφ)
/-- Borel measurability of $\underline{\mathcal{A}}_\varepsilon[\varphi; f]$. -/
theorem measurable_avgOpLower {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {φ f : Euc d → ℝ} (hφ : IsBoundedBorel φ)
    (hf : Measurable f) : Measurable (avgOpLower d p m M ε φ f) :=
  (isBoundedBorel_avgOpLower hp hε hm hmM hφ hf).1
end Helpers
/-! ### Section 2: Comparison Principle and Uniqueness (`\label{lem:comparisonDPP}`) -/
section Comparison
private lemma avgOpPos_sub_le_of_bounds {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p)
    (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε) {u v : Euc d → ℝ} (hu : IsBoundedBorel u)
    (hv : IsBoundedBorel v) (x : Euc d) {Dsup Davg : ℝ} (hsup : ∀ y, u y ≤ v y + Dsup)
    (havg : ∀ c ∈ Icc (m ε) (M ε), (⨍ y in gball(d, p, x, rTow(p, ε, c)), u y) -
      (⨍ y in gball(d, p, x, rTow(p, ε, c)), v y) ≤ Davg) :
    avgOpPos d p m M ε u x - avgOpPos d p m M ε v x ≤ (alphaParam p + (1 - alphaParam p) *
      betaParam d p) * Dsup + (1 - alphaParam p) * (1 - betaParam d p) * Davg := by
  have hs {s : Set (Euc d)} (h : s.Nonempty) : sSup (u '' s) ≤ sSup (v '' s) + Dsup :=
    csSup_le (h.image _) fun _ ⟨y, hy, e⟩ ↦
      by linarith [e, hsup y, le_csSup (bddAbove_on fun z _ ↦ hv.2.choose_spec z) ⟨y, hy, rfl⟩]
  have hi {s : Set (Euc d)} (h : s.Nonempty) : sInf (u '' s) ≤ sInf (v '' s) + Dsup :=
    sub_le_iff_le_add.mp <| le_csInf (h.image _) fun _ ⟨y, hy, e⟩ ↦
      by linarith [e, hsup y, csInf_le (bddBelow_on fun z _ ↦ hu.2.choose_spec z) ⟨y, hy, rfl⟩]
  rw [avgOpPos_def, avgOpPos_def, sub_le_comm]; refine le_csInf ((nonempty_Icc.mpr hmM).image _) ?_
  rintro _ ⟨c, hc, rfl⟩; have hcp := hm.trans_le hc.1
  have hs1 := hs (s := ball x rPos(p, ε, c))
    (nonempty_ball.mpr (mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hcp _)))
  have hne2 := nonempty_ball (x := x).mpr (gball_rad_pos d hp hε hcp)
  have htow : tugOfWarMean d p rTow(p, ε, c) u x ≤ tugOfWarMean d p rTow(p, ε, c) v x +
      betaParam d p * Dsup + (1 - betaParam d p) * Davg := by
    rw [tugOfWarMean_def, tugOfWarMean_def]
    nlinarith [hs hne2, hi hne2, havg c hc, betaParam_nonneg d hp.le, one_sub_betaParam_pos d hp.le]
  have hinf := csInf_le (⟨-hu.2.choose, fun _ ⟨c', hc', h'⟩ ↦ h' ▸ (abs_le.mp (cand_bounds_bb hp hε
    (hm.trans_le hc'.1) hu x).1).1⟩ :
      BddBelow ((fun c ↦ posCand(d, p, ε, u, x, c)) '' Icc (m ε) (M ε))) ⟨c, hc, rfl⟩
  nlinarith [alphaParam_pos hp, one_sub_alphaParam_pos (by linarith : 1 < p)]
private lemma avgOpPos_step_drop {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {a b : Euc d → ℝ} (ha : IsBoundedBorel a)
    (hb : IsBoundedBorel b) (hab : ∀ y, a y ≤ b y) {x : Euc d} {G : Set (Euc d)}
    (hGm : MeasurableSet G) (hG_sub : G ⊆ gball(d, p, x, rTow(p, ε, M ε))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hG_drop : ∀ y ∈ G, a y - b y ≤ -δ) : avgOpPos d p m M ε a x - avgOpPos d p m M ε b x ≤
      -(1 - alphaParam p) * (1 - betaParam d p) * (volume.real G /
        volume.real (ball (0 : Euc d) (gammaParam d p * rTow(p, ε, m ε)))) * δ := by
  refine (avgOpPos_sub_le_of_bounds hp hε hm hmM ha hb x (Dsup := 0) (Davg := -(volume.real G /
    volume.real (ball (0 : Euc d) (gammaParam d p * rTow(p, ε, m ε)))) * δ)
    (fun y ↦ by simpa using hab y) fun c hc ↦ ?_).trans_eq (by ring)
  have hcp := hm.trans_le hc.1; set Rc := gammaParam d p * rTow(p, ε, c)
  have hRc := gball_rad_pos d hp hε hcp
  have hia := integrableOn_of_bdd measurableSet_ball isBounded_ball ha.aestronglyMeasurable
    (fun y _ ↦ ha.2.choose_spec y) (s := ball x Rc)
  have hib := integrableOn_of_bdd measurableSet_ball isBounded_ball hb.aestronglyMeasurable
    (fun y _ ↦ hb.2.choose_spec y) (s := ball x Rc)
  have hint : ∫ y in ball x Rc, (a y - b y) ≤ -δ * volume.real G := by
    have h1 := setIntegral_mono_on (hia.sub hib) ((integrableOn_const measure_ball_lt_top.ne :
        IntegrableOn (fun _ ↦ -δ) (ball x Rc) volume).indicator hGm) measurableSet_ball fun y _ ↦
      (em (y ∈ G)).elim (fun hy ↦ (indicator_of_mem hy (fun _ ↦ -δ)).symm ▸ hG_drop y hy)
        fun hy ↦ (indicator_of_notMem hy (fun _ ↦ -δ)).symm ▸ sub_nonpos.mpr (hab y)
    rwa [setIntegral_indicator hGm, inter_eq_self_of_subset_right
      (hG_sub.trans (ball_subset_ball (gball_rad_anti d hp hε hcp hc.2))),
      setIntegral_const, smul_eq_mul, mul_comm] at h1
  have hvc := vol_ball_pos x hRc
  have hvle : volume.real (ball x Rc) ≤ volume.real gball(d, p, (0 : Euc d), rTow(p, ε, m ε)) :=
    (vol_ball_eq x hRc).trans (vol_ball_eq 0 hRc).symm ▸ ENNReal.toReal_mono measure_ball_lt_top.ne
      (measure_mono (ball_subset_ball (gball_rad_anti d hp hε hm hc.1)))
  have hsa := setAverage_sub hia hib; simp only [Pi.sub_apply] at hsa
  rw [← hsa, setAverage_eq, smul_eq_mul]
  have hm1 : (volume.real (ball x Rc))⁻¹ * ∫ y in ball x Rc, (a y - b y) ≤
      -(δ * volume.real G / volume.real (ball x Rc)) := by
    rw [div_eq_inv_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hvc.le)
  exact (hm1.trans (neg_le_neg (div_le_div_of_nonneg_left (mul_nonneg hδ ENNReal.toReal_nonneg)
    hvc hvle))).trans_eq (by simp only [Measure.real]; ring)
private lemma avgOpUpper_step_drop {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {u v : Euc d → ℝ} (hu : IsBoundedBorel u)
    (hv : IsBoundedBorel v) (huv : ∀ y, u y ≤ v y) {x : Euc d} {G : Set (Euc d)}
    (hGm : MeasurableSet G) (hG_sub : G ⊆ gball(d, p, x, rTow(p, ε, M ε))) {δ : ℝ} (hδ : 0 ≤ δ)
    (hG_drop : ∀ y ∈ G, u y - v y ≤ -δ) (f : Euc d → ℝ) :
    avgOpUpper d p m M ε u f x - avgOpUpper d p m M ε v f x ≤ -(1 - alphaParam p) *
      (1 - betaParam d p) * (volume.real G /
        volume.real (ball (0 : Euc d) (gammaParam d p * rTow(p, ε, m ε)))) * δ := by
  rw [avgOpUpper_def, avgOpUpper_def]; split_ifs
  · exact avgOpPos_step_drop hp hε hm hmM hu hv huv hGm hG_sub hδ hG_drop
  · have h := avgOpPos_step_drop hp hε hm hmM hv.neg hu.neg (fun y ↦ neg_le_neg (huv y)) hGm hG_sub
      hδ fun y hy ↦ by simp only [Pi.neg_apply]; linarith [hG_drop y hy]
    rw [avgOpPos_neg, avgOpPos_neg] at h; linarith
variable {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) {Ω : Set (Euc d)}
  (hbddΩ : Bornology.IsBounded Ω) {m M : ℝ → ℝ} (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
include hd hp hbddΩ hε hm hmM
/-- **Lemma 4.1 (Comparison Principle, upper operator)** (`\label{lem:comparisonDPP}`). -/
theorem dpp_comparison_upper {f f₁ f₂ g₁ g₂ u_bar u_under : Euc d → ℝ}
    (hu_bar : IsBoundedBorel u_bar) (hu_under : IsBoundedBorel u_under)
    (h_super : IsDPPSupersol (avgOpUpper d p m M ε) p ε Ω f f₁ g₁ u_bar)
    (h_sub : IsDPPSubsol (avgOpUpper d p m M ε) p ε Ω f f₂ g₂ u_under)
    (hf₁₂ : ∀ x ∈ Ω, f₁ x ≤ f₂ x) (hg₂₁ : ∀ x ∈ Ωᶜ, g₂ x ≤ g₁ x) :
    ∀ x : Euc d, u_under x ≤ u_bar x := by
  set w : Euc d → ℝ := fun x ↦ u_under x - u_bar x; set S := sSup (range w)
  have hwS (y) : w y ≤ S := le_csSup ⟨(hu_under.sub hu_bar).2.choose, fun _ ⟨x, h⟩ ↦
    h ▸ (le_abs_self _).trans ((hu_under.sub hu_bar).2.choose_spec x)⟩ ⟨y, rfl⟩
  have hwc (y) (hy : y ∉ Ω) : w y ≤ 0 :=
    sub_nonpos.mpr ((h_sub.2 y hy).trans ((hg₂₁ y hy).trans (h_super.2 y hy)))
  by_contra! hlt; obtain ⟨x₀, hx₀⟩ := hlt; have hS : 0 < S := (sub_pos.mpr hx₀).trans_le (hwS x₀)
  let i₀ : Fin d := ⟨0, hd⟩; let e₀ : Euc d := EuclideanSpace.single i₀ 1
  set rmin := gammaParam d p * rTow(p, ε, M ε); set rmax := gammaParam d p * rTow(p, ε, m ε)
  have hrm : 0 < rmin := gball_rad_pos d hp hε (hm.trans_le hmM)
  have hvq := vol_ball_pos (0 : Euc d) (show 0 < rmin / 4 by linarith)
  have hvm := vol_ball_pos (0 : Euc d) (hrm.trans_le (gball_rad_anti d hp hε hm hmM))
  set θ := (1 - alphaParam p) * (1 - betaParam d p) *
    (volume.real (ball (0 : Euc d) (rmin / 4)) / volume.real (ball (0 : Euc d) rmax))
  have hθ0 : 0 < θ := mul_pos (mul_pos (one_sub_alphaParam_pos (by linarith))
    (one_sub_betaParam_pos d hp.le)) (div_pos hvq hvm)
  have hθ1 : θ < 1 := by
    have ha1 := one_sub_alphaParam_pos (by linarith : 1 < p)
    have : (1 - alphaParam p) * (1 - betaParam d p) < 1 := by
      nlinarith [alphaParam_pos hp, betaParam_pos d hp, one_sub_betaParam_pos d hp.le]
    have hvle : volume.real (ball (0 : Euc d) (rmin / 4)) /
        volume.real (ball (0 : Euc d) rmax) ≤ 1 := (div_le_one hvm).mpr
      (ENNReal.toReal_mono measure_ball_lt_top.ne
        (measure_mono (ball_subset_ball (by linarith [gball_rad_anti d hp hε hm hmM]))))
    nlinarith [div_pos hvq hvm]
  obtain ⟨R₀, hR₀⟩ := hbddΩ.subset_ball 0; set b := max R₀ 1
  have hΩc (x) (hx : x ∈ Ω) : -b < x.ofLp i₀ ∧ x.ofLp i₀ < b := abs_lt.mp <|
    (by simpa [dist_zero_right] using coord_sub_le_dist x 0 i₀ : |x.ofLp i₀| ≤ dist x 0).trans_lt
      ((mem_ball.mp (hR₀ hx)).trans_le (le_max_left _ _))
  have hind (j : ℕ) : ∀ x : Euc d, b - (j : ℝ) * (rmin / 2) ≤ x.ofLp i₀ → w x ≤ S - θ ^ j * S := by
    induction j with
    | zero =>
      intro x hx; have := hwc x (fun h ↦ (hΩc x h).2.not_ge (by simpa using hx)); simp; linarith
    | succ j ih =>
      intro x hx; by_cases hxΩ : x ∈ Ω
      · set cx := x + ((3 / 4 : ℝ) * rmin) • e₀
        have hGx : ball cx (rmin / 4) ⊆ ball x rmin := fun y hy ↦ by
          have hd1 : dist cx x = (3 / 4 : ℝ) * rmin := by
            rw [dist_eq_norm, show cx - x = ((3 / 4 : ℝ) * rmin) • e₀ by dsimp [cx]; abel,
              norm_smul, Real.norm_of_nonneg (by positivity),
              show ‖e₀‖ = 1 by simp [e₀, EuclideanSpace.single, PiLp.norm_single], mul_one]
          exact mem_ball.mpr ((dist_triangle y cx x).trans_lt (by linarith [mem_ball.mp hy]))
        have hstep := avgOpUpper_step_drop hp hε hm hmM (hu_under.add_const (-S)) hu_bar
          (fun y ↦ by linarith [hwS y]) measurableSet_ball hGx
          (mul_nonneg (pow_nonneg hθ0.le j) hS.le) (fun y hy ↦ by
            have hcy : cx.ofLp i₀ = x.ofLp i₀ + (3 / 4 : ℝ) * rmin := by
              simp [cx, e₀, EuclideanSpace.single]
            have := (abs_lt.mp ((coord_sub_le_dist y cx i₀).trans_lt (mem_ball.mp hy))).1
            push_cast at hx; linarith [ih y (by linarith)]) f
        rw [(vol_ball_eq cx (by linarith)).trans (vol_ball_eq 0 (by linarith)).symm] at hstep
        have hshift := avgOpUpper_add_const (d := d) (m := m) (M := M) (x := x) hp hε hm
          (le_add_of_le_of_nonneg (le_max_left _ rmax) zero_le_one)
          (le_add_of_le_of_nonneg (le_max_right rPos(p, ε, M ε) _) zero_le_one) hmM
          hu_under.aestronglyMeasurable ⟨_, fun y _ ↦ hu_under.2.choose_spec y⟩ f (-S)
        have hmp := mul_le_mul_of_nonneg_left
          ((strictMono_signedPower (by linarith : 1 < p)).monotone (hf₁₂ x hxΩ)) (sq_nonneg ε)
        rw [show -(1 - alphaParam p) * (1 - betaParam d p) * (volume.real (ball (0 : Euc d)
            (rmin / 4)) / volume.real (ball (0 : Euc d) rmax)) * (θ ^ j * S) =
          -(θ ^ (j + 1) * S) by dsimp [θ]; ring] at hstep
        dsimp [w]; linarith [h_sub.1 x hxΩ, h_super.1 x hxΩ]
      · nlinarith [hwc x hxΩ, pow_le_one₀ hθ0.le hθ1.le (n := j + 1)]
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * b / (rmin / 2))
  have hbN : b - (N : ℝ) * (rmin / 2) ≤ -b :=
    by have := (div_le_iff₀ (show 0 < rmin / 2 by linarith)).mp hN; linarith
  have hSle : S ≤ S - θ ^ N * S := csSup_le ⟨w 0, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ hx ▸
    (em (x ∈ Ω)).elim (fun hxΩ ↦ hind N x (hbN.trans (hΩc x hxΩ).1.le))
      fun hxΩ ↦ by nlinarith [hwc x hxΩ, pow_le_one₀ hθ0.le hθ1.le (n := N)]
  linarith [mul_pos (pow_pos hθ0 N) hS]
/-- **Lemma 4.1 (Comparison Principle, lower operator)** (`\label{lem:comparisonDPP}`). -/
theorem dpp_comparison_lower {f f₁ f₂ g₁ g₂ u_bar u_under : Euc d → ℝ}
    (hu_bar : IsBoundedBorel u_bar) (hu_under : IsBoundedBorel u_under)
    (h_super : IsDPPSupersol (avgOpLower d p m M ε) p ε Ω f f₁ g₁ u_bar)
    (h_sub : IsDPPSubsol (avgOpLower d p m M ε) p ε Ω f f₂ g₂ u_under)
    (hf₁₂ : ∀ x ∈ Ω, f₁ x ≤ f₂ x) (hg₂₁ : ∀ x ∈ Ωᶜ, g₂ x ≤ g₁ x) :
    ∀ x : Euc d, u_under x ≤ u_bar x := fun x ↦ by
  have h := dpp_comparison_upper hd hp hbddΩ hε hm hmM hu_under.neg hu_bar.neg
    ((isDPPSupersol_avgOpUpper_neg_iff (by linarith)).mpr h_sub)
    ((isDPPSubsol_avgOpUpper_neg_iff (by linarith)).mpr h_super)
    (fun y hy ↦ neg_le_neg (hf₁₂ y hy)) (fun y hy ↦ neg_le_neg (hg₂₁ y hy)) x
  simp only [Pi.neg_apply] at h; linarith
omit hd hp hbddΩ hε hm hmM in
private lemma dpp_unique_of_comp {A : AvgOp d} {f g : Euc d → ℝ}
    (hc : ∀ {u_bar u_under : Euc d → ℝ}, IsBoundedBorel u_bar → IsBoundedBorel u_under →
      IsDPPSupersol A p ε Ω f f g u_bar → IsDPPSubsol A p ε Ω f f g u_under →
      (∀ x ∈ Ω, f x ≤ f x) → (∀ x ∈ Ωᶜ, g x ≤ g x) → ∀ x, u_under x ≤ u_bar x)
    {u₁ u₂ : Euc d → ℝ} (hu₁ : IsBoundedBorel u₁) (hu₂ : IsBoundedBorel u₂)
    (hs₁ : IsDPPSol A p ε Ω f g u₁) (hs₂ : IsDPPSol A p ε Ω f g u₂) : u₁ = u₂ := funext fun x ↦
  le_antisymm (hc hu₂ hu₁ (isDPPSol_iff.mp hs₂).2 (isDPPSol_iff.mp hs₁).1 (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ le_rfl) x)
    (hc hu₁ hu₂ (isDPPSol_iff.mp hs₁).2 (isDPPSol_iff.mp hs₂).1 (fun _ _ ↦ le_rfl)
      (fun _ _ ↦ le_rfl) x)
/-- Uniqueness of bounded Borel solutions of `(DPP)` for `avgOpUpper` (`main.tex` L1233). -/
theorem dpp_unique_upper {f g u₁ u₂ : Euc d → ℝ} (hu₁ : IsBoundedBorel u₁)
    (hu₂ : IsBoundedBorel u₂) (hs₁ : IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u₁)
    (hs₂ : IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u₂) : u₁ = u₂ :=
  dpp_unique_of_comp (fun {_ _} a b c d e f ↦
    dpp_comparison_upper hd hp hbddΩ hε hm hmM a b c d e f) hu₁ hu₂ hs₁ hs₂
/-- Uniqueness of bounded Borel solutions of `(DPP)` for `avgOpLower` (`main.tex` L1205, L1233). -/
theorem dpp_unique_lower {f g u₁ u₂ : Euc d → ℝ} (hu₁ : IsBoundedBorel u₁)
    (hu₂ : IsBoundedBorel u₂) (hs₁ : IsDPPSol (avgOpLower d p m M ε) p ε Ω f g u₁)
    (hs₂ : IsDPPSol (avgOpLower d p m M ε) p ε Ω f g u₂) : u₁ = u₂ :=
  dpp_unique_of_comp (fun {_ _} a b c d e f ↦
    dpp_comparison_lower hd hp hbddΩ hε hm hmM a b c d e f) hu₁ hu₂ hs₁ hs₂
end Comparison
/-! ### Section 3: Exponential Sub- and Supersolution Barriers (`\label{lem:barrier}`) -/
section Barriers
private lemma two_add_half_sq_le_exp_add_exp_neg (t : ℝ) :
    2 + t ^ 2 / 2 ≤ Real.exp t + Real.exp (-t) := by
  have h {u : ℝ} (hu : 0 ≤ u) : 2 + u ^ 2 / 2 ≤ Real.exp u + Real.exp (-u) := by
    have h3 := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, zero_add, div_one] at h3
    norm_num at h3; linarith [Real.add_one_le_exp (-u)]
  rcases le_total 0 t with ht | ht; · exact h ht
  · have h' := h (neg_nonneg.mpr ht); rw [neg_sq, neg_neg] at h'; linarith
private def vExp {d : ℕ} (hd : 0 < d) (L R : ℝ) (y : Euc d) : ℝ :=
  Real.exp (L * (y.ofLp ⟨0, hd⟩ + R))
private lemma vExp_cont {d : ℕ} (hd : 0 < d) (L R : ℝ) : Continuous (vExp hd L R) :=
  Real.continuous_exp.comp (continuous_const.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨0, hd⟩).add continuous_const))
private lemma vExp_add {d : ℕ} (hd : 0 < d) (L R : ℝ) (x z : Euc d) :
    vExp hd L R (x + z) = vExp hd L R x * Real.exp (L * z.ofLp ⟨0, hd⟩) := by
  simp only [vExp, PiLp.add_apply, ← Real.exp_add]; congr 1; ring
private lemma vExp_bdd {d : ℕ} (hd : 0 < d) (L R : ℝ) (x : Euc d) (r : ℝ) :
    ∃ Bv, ∀ y ∈ ball x r, |vExp hd L R y| ≤ Bv :=
  ⟨Real.exp (|L| * (|x.ofLp ⟨0, hd⟩| + |r| + |R|)), fun y hy ↦ (abs_of_pos
    (Real.exp_pos _)).trans_le <| Real.exp_le_exp.mpr ((le_abs_self _).trans <| by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
        (by linarith [abs_sub_abs_le_abs_sub (y.ofLp ⟨0, hd⟩) (x.ofLp ⟨0, hd⟩),
          (coord_sub_le_dist y x ⟨0, hd⟩).trans ((mem_ball.mp hy).le.trans (le_abs_self r))])
        le_rfl)) (abs_nonneg L))⟩
private lemma vExp_inf_sup {d : ℕ} (hd : 0 < d) {L R : ℝ} (hL : 0 ≤ L) (x : Euc d) {r : ℝ}
    (hr : 0 < r) : vExp hd L R x * Real.exp (-(L * r)) ≤ sInf (vExp hd L R '' ball x r) ∧
      vExp hd L R x * Real.exp (L * r) ≤ sSup (vExp hd L R '' ball x r) ∧
      sInf (vExp hd L R '' ball x r) ≤ sSup (vExp hd L R '' ball x r) := by
  let i₀ : Fin d := ⟨0, hd⟩; let e₀ : Euc d := EuclideanSpace.single i₀ 1
  obtain ⟨_, hBv⟩ := vExp_bdd hd L R x r; have h_ub := bddAbove_on hBv
  have h_lb : BddBelow (vExp hd L R '' ball x r) := ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ (Real.exp_pos _).le⟩
  refine ⟨le_csInf ((nonempty_ball.mpr hr).image _) fun _ ⟨y, hy, h⟩ ↦ h ▸ ?_, ?_,
    (csInf_le h_lb (mem_image_of_mem _ (mem_ball_self hr))).trans
      (le_csSup h_ub (mem_image_of_mem _ (mem_ball_self hr)))⟩
  · dsimp [vExp]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr
      (by nlinarith [(abs_le.mp ((coord_sub_le_dist y x i₀).trans (mem_ball.mp hy).le)).1])
  · have htend : Tendsto (fun t : ℝ ↦ vExp hd L R x * Real.exp (L * t)) (𝓝[<] r)
        (𝓝 (vExp hd L R x * Real.exp (L * r))) := (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto htend ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr), self_mem_nhdsWithin] with t ht0 htr
    exact (by rw [vExp_add]; dsimp [e₀, i₀]; simp :
      vExp hd L R (x + t • e₀) = vExp hd L R x * Real.exp (L * t)) ▸ le_csSup h_ub
      (mem_image_of_mem _ (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (mem_Ioi.mp ht0).le, show ‖e₀‖ = 1 by
          simp [e₀, EuclideanSpace.single, PiLp.norm_single], mul_one]; exact htr))
private lemma vExp_avg_sub {d : ℕ} (hd : 0 < d) (L R : ℝ) (x : Euc d) {r : ℝ} (hr : 0 < r) :
    ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ d) * L ^ 2 * r ^ 2 * vExp hd L R x ≤
      (⨍ y in ball x r, vExp hd L R y) - vExp hd L R x := by
  let i₀ : Fin d := ⟨0, hd⟩; let e₀ : Euc d := EuclideanSpace.single i₀ 1
  obtain ⟨Bvr, hBvr⟩ := vExp_bdd hd L R x r
  let φ : Euc d → ℝ := fun z ↦ vExp hd L R (x + z)
  let ψ : Euc d → ℝ := fun z ↦ vExp hd L R (x - z)
  have hint_p : IntegrableOn φ (ball 0 r) volume :=
    integrableOn_of_bdd measurableSet_ball isBounded_ball ((vExp_cont hd L R).comp
      (continuous_const.add continuous_id)).aestronglyMeasurable
      fun z hz ↦ hBvr _ (by simpa [mem_ball, dist_eq_norm] using hz)
  have hint_n : IntegrableOn ψ (ball 0 r) volume :=
    integrableOn_of_bdd measurableSet_ball isBounded_ball ((vExp_cont hd L R).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      fun z hz ↦ hBvr _ (by simpa [mem_ball, dist_eq_norm, sub_eq_add_neg] using hz)
  have hshift : ∫ y in ball x r, vExp hd L R y = ∫ z in ball (0 : Euc d) r, φ z := by
    rw [← integral_indicator measurableSet_ball, ← integral_add_left_eq_self _ x,
      ← integral_indicator measurableSet_ball]; congr 1; ext z
    have hm : x + z ∈ ball x r ↔ z ∈ ball (0 : Euc d) r := by simp [mem_ball, dist_eq_norm]
    by_cases hz : z ∈ ball (0 : Euc d) r <;> simp [φ, hz, hm.mpr, mt hm.mp]
  have hneg : ∫ z in ball (0 : Euc d) r, ψ z = ∫ z in ball (0 : Euc d) r, φ z := by
    let g₀ : Euc d → ℝ := (ball 0 r).indicator φ
    rw [← integral_indicator measurableSet_ball, show (ball (0 : Euc d) r).indicator ψ =
        fun z ↦ g₀ (-z) by
      ext z; have hm : -z ∈ ball (0 : Euc d) r ↔ z ∈ ball (0 : Euc d) r := by simp [mem_ball]
      by_cases hz : z ∈ ball (0 : Euc d) r <;> simp [g₀, φ, ψ, hz, hm, sub_eq_add_neg],
      integral_neg_eq_self g₀ volume, integral_indicator measurableSet_ball]
  have hc_int : IntegrableOn (fun _ : Euc d ↦ 2 * vExp hd L R x) (ball 0 r) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hsym : 2 * ((∫ y in ball x r, vExp hd L R y) -
      vExp hd L R x * volume.real (ball (0 : Euc d) r)) =
      ∫ z in ball (0 : Euc d) r, (φ z + ψ z - 2 * vExp hd L R x) := by
    have h1 := integral_sub (hint_p.add hint_n) hc_int; have h2 := integral_add hint_p hint_n
    simp only [Pi.add_apply, setIntegral_const, smul_eq_mul] at h1 h2; linarith
  set Gp := ball ((r / 2) • e₀) (r / 4)
  have hGp_sub : Gp ⊆ ball (0 : Euc d) r := fun z hz ↦ by
    have hd2 : dist ((r / 2) • e₀) 0 = r / 2 := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        show ‖e₀‖ = 1 by simp [e₀, EuclideanSpace.single, PiLp.norm_single], mul_one]
    exact mem_ball.mpr ((dist_triangle z ((r / 2) • e₀) 0).trans_lt (by linarith [mem_ball.mp hz]))
  have hint_fn (z : Euc d) :
      vExp hd L R x * ((L * z.ofLp i₀) ^ 2 / 2) ≤ φ z + ψ z - 2 * vExp hd L R x := by
    have h1 := vExp_add hd L R x z
    have h2 : ψ z = vExp hd L R x * Real.exp (-(L * z.ofLp i₀)) := by
      simpa [ψ, sub_eq_add_neg] using vExp_add hd L R x (-z)
    have h3 : vExp hd L R x * (2 + (L * z.ofLp i₀) ^ 2 / 2) ≤
        vExp hd L R x * (Real.exp (L * z.ofLp i₀) + Real.exp (-(L * z.ofLp i₀))) :=
      mul_le_mul_of_nonneg_left (two_add_half_sq_le_exp_add_exp_neg (L * z.ofLp i₀))
        (Real.exp_pos _).le
    dsimp [φ, i₀] at h1 h2 h3 ⊢; linarith
  have hint_gp := setIntegral_mono_on ((integrableOn_const measure_ball_lt_top.ne : IntegrableOn
      (fun _ : Euc d ↦ vExp hd L R x * (L ^ 2 * (r / 4) ^ 2 / 2)) (ball 0 r) volume).indicator
    measurableSet_ball) ((hint_p.add hint_n).sub hc_int) measurableSet_ball fun z _ ↦ by
    by_cases hzG : z ∈ Gp
    · rw [indicator_of_mem hzG]
      have hc0 : ((r / 2) • e₀).ofLp i₀ = r / 2 := by simp [e₀, EuclideanSpace.single]
      have hcz : r / 4 ≤ z.ofLp i₀ := by linarith [(abs_lt.mp
        ((coord_sub_le_dist z ((r / 2) • e₀) i₀).trans_lt (mem_ball.mp hzG))).1]
      have hsq : L ^ 2 * (r / 4) ^ 2 / 2 ≤ (L * z.ofLp i₀) ^ 2 / 2 := by
        rw [mul_pow]; exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg L)) zero_le_two
      exact (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le).trans (hint_fn z)
    · rw [indicator_of_notMem hzG]
      exact (mul_nonneg (Real.exp_pos _).le (by positivity)).trans (hint_fn z)
  rw [setIntegral_indicator measurableSet_ball, inter_eq_self_of_subset_right hGp_sub,
    setIntegral_const, smul_eq_mul, mul_comm, show volume.real Gp = (1 / 4 : ℝ) ^ d *
      volume.real (ball (0 : Euc d) r) by rw [vol_ball_eq _ (by positivity : 0 < r / 4),
      vol_ball_eq 0 hr, show r / 4 = (1 / 4 : ℝ) * r by ring, mul_pow]; ring] at hint_gp
  have hv0 := vol_ball_pos (0 : Euc d) hr
  have hint_fn' : ∫ z in ball (0 : Euc d) r, ((φ + ψ - fun _ ↦ 2 * vExp hd L R x) : Euc d → ℝ) z =
      ∫ z in ball (0 : Euc d) r, (φ z + ψ z - 2 * vExp hd L R x) := rfl
  rw [hint_fn', ← hsym] at hint_gp
  rw [setAverage_eq, smul_eq_mul, (vol_ball_eq x hr).trans (vol_ball_eq 0 hr).symm]
  have hmul := mul_le_mul_of_nonneg_right (show ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ d) * L ^ 2 * r ^ 2 *
      vExp hd L R x * volume.real (ball (0 : Euc d) r) ≤ (∫ y in ball x r, vExp hd L R y) -
      vExp hd L R x * volume.real (ball (0 : Euc d) r) by
    linarith [show vExp hd L R x * (L ^ 2 * (r / 4) ^ 2 / 2) * ((1 / 4 : ℝ) ^ d *
      volume.real (ball (0 : Euc d) r)) = 2 * (((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ d) * L ^ 2 *
        r ^ 2 * vExp hd L R x * volume.real (ball (0 : Euc d) r)) by ring])
    (inv_nonneg.mpr hv0.le)
  rwa [mul_assoc _ (volume.real _), mul_inv_cancel₀ hv0.ne', mul_one, sub_mul,
    mul_assoc (vExp _ _ _ _), mul_inv_cancel₀ hv0.ne', mul_one,
    mul_comm _ (volume.real _)⁻¹] at hmul
private def barrierA₂ (d : ℕ) (p Mε : ℝ) : ℝ := (1 - alphaParam p) * Mε ^ (-alphaParam p) *
  ((1 - betaParam d p) * ((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ d) * gammaParam d p ^ 2)
private def barrierA₁ (p Mε : ℝ) : ℝ := alphaParam p * Mε ^ (1 - alphaParam p)
private lemma vExp_cand_ge {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {m M : ℝ → ℝ} (hm : 0 < m ε) {L R fx : ℝ} (hL : 0 < L) (x : Euc d)
    (hxR : 0 ≤ x.ofLp ⟨0, hd⟩ + R)
    (hquad : signedPower p fx ≤ barrierA₂ d p (M ε) * L ^ 2 - barrierA₁ p (M ε) * L)
    (hnn : 0 ≤ barrierA₂ d p (M ε) * L ^ 2 - barrierA₁ p (M ε) * L)
    {c : ℝ} (hc : c ∈ Icc (m ε) (M ε)) :
    vExp hd L R x + ε ^ 2 * signedPower p fx ≤ negCand(d, p, ε, vExp hd L R, x, c) ∧
    negCand(d, p, ε, vExp hd L R, x, c) ≤ posCand(d, p, ε, vExp hd L R, x, c) := by
  set Kd : ℝ := (1 / 64 : ℝ) * (1 / 4 : ℝ) ^ d
  set Kt := (1 - betaParam d p) * Kd * gammaParam d p ^ 2
  have hKt : 0 < Kt := mul_pos (mul_pos (one_sub_betaParam_pos d hp.le) (by positivity))
    (sq_pos_of_pos (gammaParam_pos d hp.le))
  have hc_pos := hm.trans_le hc.1; set Rc := gammaParam d p * rTow(p, ε, c)
  have hr1 : 0 < rPos(p, ε, c) := mul_pos (sq_pos_of_pos hε) (Real.rpow_pos_of_pos hc_pos _)
  have hRc := gball_rad_pos d hp hε hc_pos; have hv_pos : 0 < vExp hd L R x := Real.exp_pos _
  have hinf1 : -rPos(p, ε, c) * L * vExp hd L R x ≤
      sInf (vExp hd L R '' ball x rPos(p, ε, c)) - vExp hd L R x := by
    have := (vExp_inf_sup hd (R := R) hL.le x hr1).1
    linarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(L * rPos(p, ε, c)))) hv_pos.le]
  have hmid2 : vExp hd L R x ≤
      (1 / 2) * sSup (vExp hd L R '' ball x Rc) + (1 / 2) * sInf (vExp hd L R '' ball x Rc) := by
    obtain ⟨hi, hs, _⟩ := vExp_inf_sup hd (R := R) hL.le x hRc
    have h2 : (2 : ℝ) ≤ Real.exp (L * Rc) + Real.exp (-(L * Rc)) := by
      linarith [two_add_half_sq_le_exp_add_exp_neg (L * Rc), sq_nonneg (L * Rc)]
    linarith [mul_le_mul_of_nonneg_left h2 hv_pos.le]
  have hRc_sq : Rc ^ 2 = gammaParam d p ^ 2 * ε ^ 2 * c ^ (-alphaParam p) := by
    dsimp [Rc]; rw [mul_pow, mul_pow, ← Real.rpow_natCast (c ^ _) 2,
      ← Real.rpow_mul hc_pos.le]; push_cast; ring_nf
  have htow : ε ^ 2 * c ^ (-alphaParam p) * Kt * L ^ 2 * vExp hd L R x ≤
      tugOfWarMean d p rTow(p, ε, c) (vExp hd L R) x - vExp hd L R x := by
    have hb1 := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hmid2) (betaParam_nonneg d hp.le)
    have hb2 := mul_le_mul_of_nonneg_left (vExp_avg_sub hd L R x hRc)
      (one_sub_betaParam_pos d hp.le).le
    have h_eq : ε ^ 2 * c ^ (-alphaParam p) * Kt * L ^ 2 * vExp hd L R x =
        (1 - betaParam d p) * (((1 / 64 : ℝ) * (1 / 4 : ℝ) ^ d) * L ^ 2 * Rc ^ 2 *
          vExp hd L R x) := by
      rw [hRc_sq]; dsimp [Kt, Kd]; ring
    rw [tugOfWarMean_def]; linarith
  have hα0 := (alphaParam_pos hp).le; have hα1 := (one_sub_alphaParam_pos (by linarith : 1 < p)).le
  have ha_inf := mul_le_mul_of_nonneg_left hinf1 hα0
  have ha_tow := mul_le_mul_of_nonneg_left htow hα1
  have h1 := mul_le_mul_of_nonneg_left (hquad.trans (le_mul_of_one_le_left hnn
    (Real.one_le_exp (mul_nonneg hL.le hxR) : 1 ≤ vExp hd L R x))) (sq_nonneg ε)
  have h_prod : ε ^ 2 * signedPower p fx ≤ (1 - alphaParam p) * (ε ^ 2 * c ^ (-alphaParam p) *
      Kt * L ^ 2 * vExp hd L R x) - alphaParam p * (rPos(p, ε, c) * L * vExp hd L R x) := by
    have hα0' := alphaParam_pos hp; have hα1' := one_sub_alphaParam_pos (by linarith : 1 < p)
    have h1' : ε ^ 2 * signedPower p fx ≤
        ((1 - alphaParam p) * ε ^ 2 * Kt * L ^ 2 * vExp hd L R x) * M ε ^ (-alphaParam p) -
        (alphaParam p * ε ^ 2 * L * vExp hd L R x) * M ε ^ (1 - alphaParam p) :=
      h1.trans_eq (by dsimp [barrierA₁, barrierA₂, Kt, Kd, vExp]; ring)
    exact h1'.trans ((sub_le_sub
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc_pos hc.2 (neg_nonpos.mpr hα0))
        (by positivity))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hc_pos.le hc.2 hα1) (by positivity))).trans_eq
      (by ring))
  exact ⟨by linarith,
    by linarith [mul_le_mul_of_nonneg_left (vExp_inf_sup hd (R := R) hL.le x hr1).2.2 hα0]⟩
private lemma exists_dpp_subsol_both {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hbddΩ : Bornology.IsBounded Ω) {m M : ℝ → ℝ}
    (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε) {f g : Euc d → ℝ}
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf) (hg_meas : Measurable (Ωᶜ.indicator g))
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃ u_under : Euc d → ℝ, IsBoundedBorel u_under ∧
      IsDPPSubsol (avgOpUpper d p m M ε) p ε Ω f f g u_under ∧
      IsDPPSubsol (avgOpLower d p m M ε) p ε Ω f f g u_under ∧ ∀ x ∈ Ωᶜ, u_under x = g x := by
  classical
  obtain ⟨R₀, hR₀⟩ := hbddΩ.subset_ball 0; set R := max R₀ 1
  have hΩ_ball (x) (hx : x ∈ Ω) : x ∈ ball (0 : Euc d) R :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp (hR₀ hx)).trans_le (le_max_left _ _))
  obtain ⟨Bf, hBf⟩ := hf_bdd; obtain ⟨Bg, hBg⟩ := hg_bdd; set Fb := (max Bf 0) ^ (1 / (p - 1))
  have hF_le (x) (hx : x ∈ Ω) : signedPower p (f x) ≤ Fb := (le_abs_self _).trans <|
    (abs_signedPower (by linarith) (f x)).trans_le <| Real.rpow_le_rpow (abs_nonneg _)
      ((hBf x hx).trans (le_max_left _ _)) (div_nonneg zero_le_one (by linarith))
  have hA₂ : 0 < barrierA₂ d p (M ε) := mul_pos (mul_pos (one_sub_alphaParam_pos (by linarith))
    (Real.rpow_pos_of_pos (hm.trans_le hmM) _)) (mul_pos (mul_pos (one_sub_betaParam_pos d hp.le)
      (by positivity)) (sq_pos_of_pos (gammaParam_pos d hp.le)))
  set L : ℝ := max 1 ((barrierA₁ p (M ε) + Fb + 1) / barrierA₂ d p (M ε))
  have hL_pos : 0 < L := one_pos.trans_le (le_max_left _ _)
  have hL_quad : Fb ≤ barrierA₂ d p (M ε) * L ^ 2 - barrierA₁ p (M ε) * L := by
    have hF0 : 0 ≤ Fb := Real.rpow_nonneg (le_max_right Bf 0) _
    have h1 := (div_le_iff₀ hA₂).mp (le_max_right 1 ((barrierA₁ p (M ε) + Fb + 1) /
      barrierA₂ d p (M ε)))
    have h2 : 1 ≤ L := le_max_left _ _; nlinarith [mul_le_mul_of_nonneg_left h1 hL_pos.le]
  let vL := vExp hd L R; set Rs := max rPos(p, ε, M ε) (gammaParam d p * rTow(p, ε, m ε)) + 1
  have hR₁ : rPos(p, ε, M ε) ≤ Rs := (le_max_left _ _).trans (by linarith)
  have hR₂ : gammaParam d p * rTow(p, ε, m ε) ≤ Rs := (le_max_right _ _).trans (by linarith)
  set T := max 0 Bg + Real.exp (L * (R + Rs + R))
  let u_under : Euc d → ℝ := fun y ↦ if y ∈ Ω then vL y - T else g y
  have hy_coord {y : Euc d} {r : ℝ} (hy : y ∈ ball (0 : Euc d) r) : y.ofLp ⟨0, hd⟩ ≤ r := by
    have h0 := (coord_sub_le_dist y (0 : Euc d) ⟨0, hd⟩).trans (mem_ball.mp hy).le
    simpa [dist_zero_right] using (le_abs_self _).trans h0
  have hu_bb : IsBoundedBorel u_under := by
    refine ⟨(show u_under = fun y ↦ if y ∈ Ω then vL y - T else Ωᶜ.indicator g y from
      funext fun y ↦ by by_cases hy : y ∈ Ω <;> simp [u_under, hy]) ▸
      Measurable.ite hΩ.measurableSet ((vExp_cont hd L R).measurable.sub measurable_const) hg_meas,
      max (Real.exp (L * (2 * R)) + |T|) (max Bg 0), fun y ↦ ?_⟩
    dsimp only [u_under]; split_ifs with hy
    · have := hy_coord (hΩ_ball y hy)
      exact ((abs_sub _ _).trans (add_le_add ((abs_of_pos (Real.exp_pos _ : 0 < vL y)).trans_le
        (Real.exp_le_exp.mpr (by nlinarith))) le_rfl)).trans (le_max_left _ _)
    · exact ((hBg y hy).trans (le_max_left _ _)).trans (le_max_right _ _)
  have h_sub_ineq (x) (hxΩ : x ∈ Ω) :
      u_under x ≤ avgOpPos d p m M ε u_under x - ε ^ 2 * signedPower p (f x) ∧
      u_under x ≤ avgOpNeg d p m M ε u_under x - ε ^ 2 * signedPower p (f x) := by
    obtain ⟨Bv, hBv⟩ := vExp_bdd hd L R x Rs
    have hdom : ∀ y ∈ ball x Rs, vL y + (-T) ≤ u_under y := fun y hy ↦ by
      dsimp only [u_under]; split_ifs with hyΩ; · linarith
      · have hyc := hy_coord (mem_ball_zero_iff.mpr <| by
          simpa [add_comm R Rs] using (dist_triangle y x 0).trans_lt
            (add_lt_add (mem_ball.mp hy) (mem_ball.mp (hΩ_ball x hxΩ))))
        have hv_le : vL y ≤ Real.exp (L * (R + Rs + R)) := Real.exp_le_exp.mpr (by nlinarith)
        have hT_eq : T = max 0 Bg + Real.exp (L * (R + Rs + R)) := rfl
        linarith [(abs_le.mp (hBg y hyΩ)).1, le_max_right 0 Bg]
    have hb_vT : ∃ B', ∀ y ∈ ball x Rs, |vL y + (-T)| ≤ B' :=
      ⟨Bv + |T|, fun y hy ↦ (abs_add_le _ _).trans (add_le_add (hBv y hy) (by rw [abs_neg]))⟩
    have hvTc : AEStronglyMeasurable (fun y ↦ vL y + (-T)) (volume.restrict (ball x Rs)) :=
      ((vExp_cont hd L R).add continuous_const).aestronglyMeasurable
    have hm_pos := (avgOpPos_add_const (d := d) (m := m) (M := M) (x := x) hp hε hm hR₁ hR₂ hmM
      (vExp_cont hd L R).aestronglyMeasurable ⟨Bv, hBv⟩ (-T)).symm.trans_le (avgOpPos_mono (d := d)
      (m := m) (M := M) (x := x) hp hε hm hR₁ hR₂ hmM hvTc hu_bb.aestronglyMeasurable hb_vT
      ⟨_, fun y _ ↦ hu_bb.2.choose_spec y⟩ hdom)
    have hm_neg := (avgOpNeg_add_const (d := d) (m := m) (M := M) (x := x) hp hε hm hR₁ hR₂ hmM
      (vExp_cont hd L R).aestronglyMeasurable ⟨Bv, hBv⟩ (-T)).symm.trans_le (avgOpNeg_mono (d := d)
      (m := m) (M := M) (x := x) hp hε hm hR₁ hR₂ hmM hvTc hu_bb.aestronglyMeasurable hb_vT
      ⟨_, fun y _ ↦ hu_bb.2.choose_spec y⟩ hdom)
    have hxR : 0 ≤ x.ofLp ⟨0, hd⟩ + R := by linarith [(abs_lt.mp <| by
      simpa [dist_zero_right] using (coord_sub_le_dist x 0 ⟨0, hd⟩).trans_lt
        (mem_ball.mp (hΩ_ball x hxΩ))).1]
    have hcand (c) (hc : c ∈ Icc (m ε) (M ε)) := vExp_cand_ge hd hp hε hm hL_pos x hxR
      ((hF_le x hxΩ).trans hL_quad) ((Real.rpow_nonneg (le_max_right Bf 0) _).trans hL_quad) hc
    have hpos_vL : vL x + ε ^ 2 * signedPower p (f x) ≤ avgOpPos d p m M ε vL x :=
      (avgOpPos_def d p m M ε vL x).symm ▸ le_csInf ((nonempty_Icc.mpr hmM).image _)
        fun _ ⟨c, hc, h⟩ ↦ h ▸ (hcand c hc).1.trans (hcand c hc).2
    have hneg_vL : vL x + ε ^ 2 * signedPower p (f x) ≤ avgOpNeg d p m M ε vL x := by
      rw [avgOpNeg_def]; refine (hcand (m ε) ⟨le_rfl, hmM⟩).1.trans
        (le_csSup ⟨Bv, fun _ ⟨c, hc, h⟩ ↦ h ▸ (abs_le.mp (cand_bounds hp hε (hm.trans_le hc.1)
          ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hm.trans_le hc.1).le hc.2
            (one_sub_alphaParam_pos (by linarith)).le) (sq_nonneg ε)).trans hR₁)
          ((gball_rad_anti d hp hε hm hc.1).trans hR₂)
          (vExp_cont hd L R).aestronglyMeasurable hBv).2).2⟩ ⟨m ε, ⟨le_rfl, hmM⟩, rfl⟩)
    have hux : u_under x = vL x - T := by dsimp only [u_under]; split_ifs; rfl
    exact ⟨by linarith, by linarith⟩
  have huc : ∀ x ∈ Ωᶜ, u_under x = g x :=
    fun x hx ↦ by dsimp only [u_under]; split_ifs with h; exacts [(hx h).elim, rfl]
  refine ⟨u_under, hu_bb, ⟨fun x hx ↦ ?_, fun x hx ↦ (huc x hx).le⟩,
    ⟨fun x hx ↦ ?_, fun x hx ↦ (huc x hx).le⟩, huc⟩
  · rw [avgOpUpper_def]; split_ifs; exacts [(h_sub_ineq x hx).1, (h_sub_ineq x hx).2]
  · rw [avgOpLower_def]; split_ifs; exacts [(h_sub_ineq x hx).1, (h_sub_ineq x hx).2]
variable {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
  (hbddΩ : Bornology.IsBounded Ω) {m M : ℝ → ℝ} (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
include hd hp hΩ hbddΩ hε hm hmM
/-- Simultaneous exponential sub- and supersolution barriers (`\label{lem:barrier}`). -/
theorem exists_dpp_barriers_of_measurable_indicator {f g : Euc d → ℝ}
    (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf) (hg_meas : Measurable (Ωᶜ.indicator g))
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃ u_under u_bar : Euc d → ℝ, IsBoundedBorel u_under ∧ IsBoundedBorel u_bar ∧
      IsDPPSubsol (avgOpUpper d p m M ε) p ε Ω f f g u_under ∧
      IsDPPSupersol (avgOpUpper d p m M ε) p ε Ω f f g u_bar ∧
      IsDPPSubsol (avgOpLower d p m M ε) p ε Ω f f g u_under ∧
      IsDPPSupersol (avgOpLower d p m M ε) p ε Ω f f g u_bar ∧
      ∀ x ∈ Ωᶜ, u_under x = g x ∧ u_bar x = g x := by
  obtain ⟨Bf, hBf⟩ := hf_bdd; obtain ⟨Bg, hBg⟩ := hg_bdd
  obtain ⟨u_under, hu_bb, hsub_up, hsub_lo, heq_u⟩ :=
    exists_dpp_subsol_both hd hp hΩ hbddΩ hε hm hmM ⟨Bf, hBf⟩ hg_meas ⟨Bg, hBg⟩
  obtain ⟨v_under, hv_bb, hv_up, hv_lo, heq_v⟩ :=
    exists_dpp_subsol_both hd hp hΩ hbddΩ hε hm hmM (f := -f) (g := -g)
      ⟨Bf, fun x hx ↦ by simpa using hBf x hx⟩ (Ωᶜ.indicator_neg g ▸ hg_meas.neg)
      ⟨Bg, fun x hx ↦ by simpa using hBg x hx⟩
  rw [← neg_neg v_under] at hv_lo hv_up
  refine ⟨u_under, -v_under, hu_bb, hv_bb.neg, hsub_up,
    (isDPPSubsol_avgOpLower_neg_iff (by linarith)).mp hv_lo, hsub_lo,
    (isDPPSubsol_avgOpUpper_neg_iff (by linarith)).mp hv_up, fun x hx ↦ ⟨heq_u x hx, ?_⟩⟩
  have := heq_v x hx; simp only [Pi.neg_apply] at this ⊢; linarith
/-- **Lemma 4.3 (Exponential Barriers for `(DPP)`, upper operator)** (`\label{lem:barrier}`). -/
theorem exists_dpp_barriers_upper {f g : Euc d → ℝ} (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf)
    (hg_meas : Measurable g) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃ u_under u_bar : Euc d → ℝ, IsBoundedBorel u_under ∧ IsBoundedBorel u_bar ∧
      IsDPPSubsol (avgOpUpper d p m M ε) p ε Ω f f g u_under ∧
      IsDPPSupersol (avgOpUpper d p m M ε) p ε Ω f f g u_bar ∧
      ∀ x ∈ Ωᶜ, u_under x = g x ∧ u_bar x = g x :=
  let ⟨u₁, u₂, hb₁, hb₂, hs₁, hs₂, _, _, heq⟩ := exists_dpp_barriers_of_measurable_indicator hd
    hp hΩ hbddΩ hε hm hmM hf_bdd (hg_meas.indicator hΩ.measurableSet.compl) hg_bdd
  ⟨u₁, u₂, hb₁, hb₂, hs₁, hs₂, heq⟩
/-- **Lemma 4.3 (Exponential Barriers for `(DPP)`, lower operator)** (`\label{lem:barrier}`). -/
theorem exists_dpp_barriers_lower {f g : Euc d → ℝ} (hf_bdd : ∃ Bf : ℝ, ∀ x ∈ Ω, |f x| ≤ Bf)
    (hg_meas : Measurable g) (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃ u_under u_bar : Euc d → ℝ, IsBoundedBorel u_under ∧ IsBoundedBorel u_bar ∧
      IsDPPSubsol (avgOpLower d p m M ε) p ε Ω f f g u_under ∧
      IsDPPSupersol (avgOpLower d p m M ε) p ε Ω f f g u_bar ∧
      ∀ x ∈ Ωᶜ, u_under x = g x ∧ u_bar x = g x :=
  let ⟨u₁, u₂, hb₁, hb₂, _, _, hs₁, hs₂, heq⟩ := exists_dpp_barriers_of_measurable_indicator hd
    hp hΩ hbddΩ hε hm hmM hf_bdd (hg_meas.indicator hΩ.measurableSet.compl) hg_bdd
  ⟨u₁, u₂, hb₁, hb₂, hs₁, hs₂, heq⟩
end Barriers
/-! ### Section 4: Monotone Iteration, Existence, Uniqueness & Uniform Convergence (`Lemma 4.4`) -/
/-- One-step dynamic programming operator $\mathcal{T}_\varepsilon[u]$ (`main.tex` L1372). -/
def dppStep {d : ℕ} (A : AvgOp d) (p ε : ℝ) (Ω : Set (Euc d)) (f g u : Euc d → ℝ)
    (x : Euc d) : ℝ :=
  by classical exact if x ∈ Ω then A u f x - ε ^ 2 * signedPower p (f x) else g x
/-- Monotone Picard sequence $u_{k+1} = \mathcal{T}_\varepsilon[u_k]$ (`main.tex` L1371–1375). -/
def dppIter {d : ℕ} (A : AvgOp d) (p ε : ℝ) (Ω : Set (Euc d)) (f g u₀ : Euc d → ℝ) :
    ℕ → Euc d → ℝ
  | 0 => u₀
  | k + 1 => dppStep A p ε Ω f g (dppIter A p ε Ω f g u₀ k)
section Existence
theorem dppStep_def {d : ℕ} (A : AvgOp d) (p ε : ℝ) (Ω : Set (Euc d)) (f g u : Euc d → ℝ)
    (x : Euc d) : dppStep A p ε Ω f g u x =
    by classical exact if x ∈ Ω then A u f x - ε ^ 2 * signedPower p (f x) else g x := by rfl
@[simp] theorem dppIter_zero {d : ℕ} (A : AvgOp d) (p ε : ℝ) (Ω : Set (Euc d))
    (f g u₀ : Euc d → ℝ) : dppIter A p ε Ω f g u₀ 0 = u₀ := by rfl
@[simp] theorem dppIter_succ {d : ℕ} (A : AvgOp d) (p ε : ℝ) (Ω : Set (Euc d))
    (f g u₀ : Euc d → ℝ) (k : ℕ) :
    dppIter A p ε Ω f g u₀ (k + 1) = dppStep A p ε Ω f g (dppIter A p ε Ω f g u₀ k) := by rfl
private abbrev avgOpC (b : Bool) {d : ℕ} (p : ℝ) (m M : ℝ → ℝ) (ε : ℝ) : AvgOp d :=
  if b then avgOpUpper d p m M ε else avgOpLower d p m M ε
private lemma avgOpPos_sub_le_l1 {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p) (hε : 0 < ε)
    (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {u v : Euc d → ℝ} (hu : IsBoundedBorel u)
    (hv : IsBoundedBorel v) (huv : ∀ y, v y ≤ u y) (hc : ∀ y ∈ Ωᶜ, u y = v y) {D : ℝ}
    (hD : ∀ y, u y - v y ≤ D) (x : Euc d) : avgOpPos d p m M ε u x - avgOpPos d p m M ε v x ≤
      (alphaParam p + (1 - alphaParam p) * betaParam d p) * D + (1 - alphaParam p) *
        (1 - betaParam d p) * ((volume.real gball(d, p, (0 : Euc d), rTow(p, ε, M ε)))⁻¹ *
          ∫ y in Ω, (u y - v y)) := by
  have hind : (fun y ↦ u y - v y) = Ω.indicator (fun y ↦ u y - v y) :=
    funext fun y ↦ by by_cases hy : y ∈ Ω <;> simp [hy, fun h ↦ hc y h]
  refine avgOpPos_sub_le_of_bounds hp hε hm hmM hu hv x (fun y ↦ by linarith [hD y]) fun c hcc ↦ ?_
  have hcp := hm.trans_le hcc.1; set Rc := gammaParam d p * rTow(p, ε, c)
  have hRc := gball_rad_pos d hp hε hcp
  have hsub := setAverage_sub (integrableOn_of_bdd measurableSet_ball isBounded_ball
    hu.aestronglyMeasurable fun y _ ↦ hu.2.choose_spec y) (integrableOn_of_bdd measurableSet_ball
      isBounded_ball hv.aestronglyMeasurable fun y _ ↦ hv.2.choose_spec y) (s := ball x Rc)
  simp only [Pi.sub_apply] at hsub; rw [← hsub, setAverage_eq, smul_eq_mul]
  have hint : ∫ y in ball x Rc, (u y - v y) ≤ ∫ y in Ω, (u y - v y) := (setIntegral_le_integral
    (hind ▸ (integrable_indicator_iff hΩ.measurableSet).mpr (integrableOn_of_bdd hΩ.measurableSet
      hbddΩ (hu.sub hv).aestronglyMeasurable fun y _ ↦ (hu.sub hv).2.choose_spec y))
    (Eventually.of_forall fun y ↦ sub_nonneg.mpr (huv y))).trans_eq
    (by rw [← integral_indicator hΩ.measurableSet, ← hind])
  have hvle : volume.real gball(d, p, (0 : Euc d), rTow(p, ε, M ε)) ≤ volume.real (ball x Rc) :=
    (vol_ball_eq x hRc).trans (vol_ball_eq (0 : Euc d) hRc).symm ▸ ENNReal.toReal_mono
      measure_ball_lt_top.ne (measure_mono (ball_subset_ball (gball_rad_anti d hp hε hcp hcc.2)))
  exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans
    (mul_le_mul_of_nonneg_right (inv_anti₀ (vol_ball_pos (0 : Euc d)
      (gball_rad_pos d hp hε (hm.trans_le hmM))) hvle)
      (setIntegral_nonneg hΩ.measurableSet fun y _ ↦ sub_nonneg.mpr (huv y)))
private lemma avgOp_sub_le_l1 (b : Bool) {d : ℕ} {p ε : ℝ} {m M : ℝ → ℝ} (hp : 2 < p)
    (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
    (hbddΩ : Bornology.IsBounded Ω) {u v : Euc d → ℝ} (hu : IsBoundedBorel u)
    (hv : IsBoundedBorel v) (huv : ∀ y, v y ≤ u y) (hc : ∀ y ∈ Ωᶜ, u y = v y) {D : ℝ}
    (hD : ∀ y, u y - v y ≤ D) (f : Euc d → ℝ) (x : Euc d) :
    avgOpC b p m M ε u f x - avgOpC b p m M ε v f x ≤
      (alphaParam p + (1 - alphaParam p) * betaParam d p) * D + (1 - alphaParam p) *
        (1 - betaParam d p) * ((volume.real gball(d, p, (0 : Euc d), rTow(p, ε, M ε)))⁻¹ *
          ∫ y in Ω, (u y - v y)) := by
  have hpos := avgOpPos_sub_le_l1 hp hε hm hmM hΩ hbddΩ hu hv huv hc hD x
  have hneg : avgOpNeg d p m M ε u x - avgOpNeg d p m M ε v x ≤
      (alphaParam p + (1 - alphaParam p) * betaParam d p) * D + (1 - alphaParam p) *
        (1 - betaParam d p) * ((volume.real gball(d, p, (0 : Euc d), rTow(p, ε, M ε)))⁻¹ *
          ∫ y in Ω, (u y - v y)) := by
    have hn := avgOpPos_sub_le_l1 hp hε hm hmM hΩ hbddΩ hv.neg hu.neg (fun y ↦ neg_le_neg (huv y))
      (fun y hy ↦ by simp [hc y hy])
      (fun y ↦ by simp only [Pi.neg_apply]; linarith [hD y]) (D := D) x
    rw [show ∫ y in Ω, ((-v) y - (-u) y) = ∫ y in Ω, (u y - v y) by congr 1; ext y; simp; ring,
      avgOpPos_neg, avgOpPos_neg] at hn; linarith
  cases b <;> simp only [avgOpC, avgOpUpper_def, avgOpLower_def, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> assumption
private lemma dppIter_converges_choice (b : Bool) {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hbddΩ : Bornology.IsBounded Ω) {m M : ℝ → ℝ}
    (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε) {f g u₀ u_bar : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_meas : Measurable (Ωᶜ.indicator g))
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) (hu₀ : IsBoundedBorel u₀)
    (hu_bar : IsBoundedBorel u_bar) (hsub₀ : IsDPPSubsol (avgOpC b p m M ε) p ε Ω f f g u₀)
    (hsup : IsDPPSupersol (avgOpC b p m M ε) p ε Ω f f g u_bar) :
    ∃ u : Euc d → ℝ, IsBoundedBorel u ∧ IsDPPSol (avgOpC b p m M ε) p ε Ω f g u ∧
      Monotone (dppIter (avgOpC b p m M ε) p ε Ω f g u₀) ∧
      TendstoUniformly (dppIter (avgOpC b p m M ε) p ε Ω f g u₀) u atTop := by
  classical
  let A : AvgOp d := avgOpC b p m M ε; let uk := dppIter A p ε Ω f g u₀
  have hp1 : 1 < p := by linarith
  obtain ⟨Bf, hBf⟩ := hbddΩ.isCompact_closure.exists_bound_of_continuousOn hf_cont
  let f_ext := (closure Ω).indicator f
  have hfm := measurable_indicator_of_continuousOn isClosed_closure.measurableSet hf_cont
  have hsrc : IsBoundedBorel (fun x ↦ ε ^ 2 * signedPower p (f_ext x)) :=
    ⟨((continuous_signedPower hp1).measurable.comp hfm).const_mul _,
      ε ^ 2 * (max Bf 0) ^ (1 / (p - 1)), fun x ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg ε), abs_signedPower hp1]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity))
          (sq_nonneg ε)
        by_cases hx : x ∈ closure Ω
        · change |(closure Ω).indicator f x| ≤ max Bf 0
          rw [indicator_of_mem hx, le_max_iff]; exact Or.inl (by simpa using hBf x hx)
        · simp [f_ext, hx]⟩
  set Rs := max rPos(p, ε, M ε) (gammaParam d p * rTow(p, ε, m ε)) + 1
  have hR₁ : rPos(p, ε, M ε) ≤ Rs := (le_max_left _ _).trans (by linarith)
  have hR₂ : gammaParam d p * rTow(p, ε, m ε) ≤ Rs := (le_max_right _ _).trans (by linarith)
  have hA_mono {φ ψ} (hφ : IsBoundedBorel φ) (hψ : IsBoundedBorel ψ) (hle : ∀ y, φ y ≤ ψ y) (x) :
      A φ f x ≤ A ψ f x := by
    cases b <;> [refine avgOpLower_mono hp hε hm hR₁ hR₂ hmM ?_ ?_ ?_ ?_ (fun y _ ↦ hle y) f;
      refine avgOpUpper_mono hp hε hm hR₁ hR₂ hmM ?_ ?_ ?_ ?_ (fun y _ ↦ hle y) f] <;>
      first | exact hφ.aestronglyMeasurable | exact hψ.aestronglyMeasurable |
        exact ⟨_, fun y _ ↦ hφ.2.choose_spec y⟩ | exact ⟨_, fun y _ ↦ hψ.2.choose_spec y⟩
  have huk_bb (k) : IsBoundedBorel (uk k) := by
    induction k with | zero => exact hu₀ | succ k ih =>
      have hA : IsBoundedBorel (A (uk k) f_ext) := by
        cases b
        exacts [isBoundedBorel_avgOpLower hp hε hm hmM ih hfm,
          isBoundedBorel_avgOpUpper hp hε hm hmM ih hfm]
      rw [show uk (k + 1) = fun x ↦ if x ∈ Ω then (A (uk k) f_ext - fun y ↦ ε ^ 2 *
          signedPower p (f_ext y)) x else Ωᶜ.indicator g x from funext fun x ↦ by
        change dppStep A p ε Ω f g (uk k) x = _; rw [dppStep_def]; split_ifs with hx
        · have hfx : f_ext x = f x := indicator_of_mem (subset_closure hx) f
          cases b <;> simp [A, avgOpC, avgOpUpper_def, avgOpLower_def, hfx]
        · exact (indicator_of_mem hx g).symm]
      exact (hA.sub hsrc).ite hΩ.measurableSet ⟨hg_meas, max hg_bdd.choose 0, fun x ↦ (em
        (x ∈ Ωᶜ)).elim (fun hx ↦ (indicator_of_mem hx g).symm ▸ (hg_bdd.choose_spec x hx).trans
        (le_max_left _ _)) fun hx ↦ by simp [hx]⟩
  have huk_step (k x) : uk k x ≤ uk (k + 1) x := by
    induction k generalizing x with
    | zero => change u₀ x ≤ dppStep A p ε Ω f g u₀ x; rw [dppStep_def]
              split_ifs with hx; exacts [hsub₀.1 x hx, hsub₀.2 x hx]
    | succ k ih => change dppStep A p ε Ω f g (uk k) x ≤ dppStep A p ε Ω f g (uk (k + 1)) x
                   rw [dppStep_def, dppStep_def]; split_ifs
                   exacts [sub_le_sub_right (hA_mono (huk_bb k) (huk_bb (k + 1)) ih x) _, le_rfl]
  have huk_mono : Monotone uk := monotone_nat_of_le_succ huk_step
  have huk_sub (k) : IsDPPSubsol A p ε Ω f f g (uk k) := by
    cases k; · exact hsub₀
    · rename_i k; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
        [change dppStep A p ε Ω f g (uk k) x ≤ _; change dppStep A p ε Ω f g (uk k) x ≤ g x] <;>
        rw [dppStep_def]
      · split_ifs; linarith [hA_mono (huk_bb k) (huk_bb (k + 1)) (huk_step k) x]
      · split_ifs with h; exacts [(hx h).elim, le_rfl]
  have huk_le_bar (k x) : uk k x ≤ u_bar x := by
    cases b
    · exact dpp_comparison_lower hd hp hbddΩ hε hm hmM hu_bar (huk_bb k) hsup (huk_sub k)
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) x
    · exact dpp_comparison_upper hd hp hbddΩ hε hm hmM hu_bar (huk_bb k) hsup (huk_sub k)
        (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) x
  let u : Euc d → ℝ := fun x ↦ ⨆ k, uk k x
  have hu_tend (x) : Tendsto (fun k ↦ uk k x) atTop (𝓝 (u x)) := tendsto_atTop_ciSup
    (fun _ _ hjk ↦ huk_mono hjk x) ⟨u_bar x, fun _ ⟨k, h⟩ ↦ h ▸ huk_le_bar k x⟩
  have hu_ge (k x) : uk k x ≤ u x := le_ciSup ⟨u_bar x, fun _ ⟨j, h⟩ ↦ h ▸ huk_le_bar j x⟩ k
  have hu_bb : IsBoundedBorel u := by
    refine ⟨measurable_of_tendsto_metrizable (fun k ↦ (huk_bb k).1) (tendsto_pi_nhds.mpr hu_tend),
      max hu₀.2.choose hu_bar.2.choose, fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · have h0 : uk 0 x = u₀ x := rfl
      linarith [hu_ge 0 x, (abs_le.mp (hu₀.2.choose_spec x)).1,
        le_max_left hu₀.2.choose hu_bar.2.choose]
    · linarith [ciSup_le fun k ↦ huk_le_bar k x, (abs_le.mp (hu_bar.2.choose_spec x)).2,
        le_max_right hu₀.2.choose hu_bar.2.choose]
  obtain ⟨Bu_d, hBu_d⟩ := (hu_bb.sub hu₀).2
  have hAn_bdd (n) : BddAbove (range fun x ↦ u x - uk n x) := ⟨Bu_d, fun _ ⟨x, h⟩ ↦ h ▸
    (sub_le_sub_left (huk_mono (Nat.zero_le n) x) _).trans ((le_abs_self _).trans (hBu_d x))⟩
  let An : ℕ → ℝ := fun n ↦ sSup (range fun x ↦ u x - uk n x)
  have hAn_nn (n) : 0 ≤ An n := (sub_nonneg.mpr (hu_ge n 0)).trans (le_csSup (hAn_bdd n) ⟨0, rfl⟩)
  have hAn_lim : Tendsto An atTop (𝓝 (⨅ n, An n)) := tendsto_atTop_ciInf (fun j k hjk ↦
    csSup_le ⟨_, 0, rfl⟩ fun _ ⟨x, h⟩ ↦ h ▸ (sub_le_sub_left (huk_mono hjk x) _).trans
      (le_csSup (hAn_bdd j) ⟨x, rfl⟩)) ⟨0, by rintro _ ⟨n, rfl⟩; exact hAn_nn n⟩
  set η := alphaParam p + (1 - alphaParam p) * betaParam d p
  set Cv := (1 - alphaParam p) * (1 - betaParam d p) *
    (volume.real gball(d, p, (0 : Euc d), rTow(p, ε, M ε)))⁻¹
  have hCv : 0 ≤ Cv := by positivity [one_sub_alphaParam_pos hp1, one_sub_betaParam_pos d hp.le]
  have h_rec (n) : An (n + 2) ≤ η * An (n + 1) + Cv * ∫ y in Ω, (u y - uk (n + 1) y) := by
    refine csSup_le ⟨_, 0, rfl⟩ fun _ ⟨x, hx⟩ ↦ hx ▸ le_of_tendsto (f := fun k ↦ uk (k + 1) x -
      uk (n + 2) x) (((hu_tend x).comp (tendsto_add_atTop_nat 1)).sub_const (uk (n + 2) x))
      ((eventually_ge_atTop (n + 1)).mono fun k hk_ge ↦ ?_)
    change dppStep A p ε Ω f g (uk k) x - dppStep A p ε Ω f g (uk (n + 1)) x ≤ _
    rw [dppStep_def, dppStep_def]; split_ifs with hxΩ
    · have hc : ∀ y ∈ Ωᶜ, uk k y = uk (n + 1) y := fun y hy ↦ by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
        simp [uk, add_comm 1 k', dppStep_def, show y ∉ Ω from hy]
      have hd := avgOp_sub_le_l1 b hp hε hm hmM hΩ hbddΩ (huk_bb k) (huk_bb (n + 1))
        (huk_mono hk_ge) hc (fun y ↦ (sub_le_sub_right (hu_ge k y) _).trans
          (le_csSup (hAn_bdd (n + 1)) ⟨y, rfl⟩)) f x
      have hm_i := setIntegral_mono_on (integrableOn_of_bdd hΩ.measurableSet hbddΩ
        ((huk_bb k).sub (huk_bb (n + 1))).aestronglyMeasurable fun y _ ↦
          ((huk_bb k).sub (huk_bb (n + 1))).2.choose_spec y) (integrableOn_of_bdd hΩ.measurableSet
        hbddΩ (hu_bb.sub (huk_bb (n + 1))).aestronglyMeasurable fun y _ ↦
          (hu_bb.sub (huk_bb (n + 1))).2.choose_spec y) hΩ.measurableSet fun y _ ↦
        sub_le_sub_right (hu_ge k y) _
      simp only [Pi.sub_apply] at hm_i; linarith [mul_le_mul_of_nonneg_left hm_i hCv]
    · rw [sub_self]; exact add_nonneg (mul_nonneg (add_nonneg (alphaParam_pos hp).le (mul_nonneg
        (one_sub_alphaParam_pos hp1).le (betaParam_nonneg d hp.le))) (hAn_nn _)) (mul_nonneg hCv
        (setIntegral_nonneg hΩ.measurableSet fun y _ ↦ sub_nonneg.mpr (hu_ge (n + 1) y)))
  have hint_zero : Tendsto (fun n ↦ ∫ y in Ω, (u y - uk (n + 1) y)) atTop (𝓝 0) := by
    have hdct := tendsto_integral_of_dominated_convergence (μ := volume.restrict Ω) (fun _ ↦ Bu_d)
      (fun n ↦ (hu_bb.sub (huk_bb (n + 1))).aestronglyMeasurable)
      (integrableOn_const hbddΩ.measure_lt_top.ne : IntegrableOn (fun _ ↦ Bu_d) Ω volume)
      (fun n ↦ Eventually.of_forall fun y ↦ by
        change |u y - uk (n + 1) y| ≤ Bu_d; rw [abs_of_nonneg (sub_nonneg.mpr (hu_ge (n + 1) y))]
        exact (sub_le_sub_left (huk_mono (Nat.zero_le _) y) _).trans
          ((le_abs_self _).trans (hBu_d y)))
      (Eventually.of_forall fun y ↦ by
        simpa using tendsto_const_nhds.sub ((hu_tend y).comp (tendsto_add_atTop_nat 1)))
    simp only [sub_self, integral_zero] at hdct; exact hdct
  have hL_zero : ⨅ n, An n = 0 := by
    have hL := le_of_tendsto_of_tendsto (hAn_lim.comp (tendsto_add_atTop_nat 2))
      (((hAn_lim.comp (tendsto_add_atTop_nat 1)).const_mul η).add (hint_zero.const_mul Cv))
      (Eventually.of_forall h_rec)
    nlinarith [le_ciInf hAn_nn, alphaParam_add_one_sub_mul_betaParam_lt_one hd hp]
  rw [hL_zero] at hAn_lim
  refine ⟨u, hu_bb, ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, huk_mono, Metric.tendstoUniformly_iff.mpr
    fun δ hδ ↦ (hAn_lim.eventually (Iio_mem_nhds hδ)).mono fun n hn x ↦ by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu_ge n x))]
      exact (le_csSup (hAn_bdd n) ⟨x, rfl⟩).trans_lt hn⟩
  · refine tendsto_nhds_unique ((hu_tend x).comp (tendsto_add_atTop_nat 1))
      (((Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_).sub_const _).congr' (Eventually.of_forall fun n ↦
        by change _ = dppStep A p ε Ω f g (uk n) x; rw [dppStep_def]; split_ifs; rfl))
    obtain ⟨N, hN⟩ := (hAn_lim.eventually (Iio_mem_nhds hδ)).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hA_mono (huk_bb n) hu_bb (hu_ge n) x
    have h2 := hA_mono hu_bb ((huk_bb n).add_const (An n))
      (fun y ↦ by linarith [le_csSup (hAn_bdd n) ⟨y, rfl⟩]) x
    have hshift : A (fun y ↦ uk n y + An n) f x = A (uk n) f x + An n := by
      cases b
      exacts [avgOpLower_add_const hp hε hm hR₁ hR₂ hmM (huk_bb n).aestronglyMeasurable
        ⟨_, fun y _ ↦ (huk_bb n).2.choose_spec y⟩ f (An n), avgOpUpper_add_const hp hε hm hR₁ hR₂
        hmM (huk_bb n).aestronglyMeasurable ⟨_, fun y _ ↦ (huk_bb n).2.choose_spec y⟩ f (An n)]
    rw [Real.dist_eq]; exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt (hN n hn)
  · exact tendsto_nhds_unique ((hu_tend x).comp (tendsto_add_atTop_nat 1))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ by
        change g x = dppStep A p ε Ω f g (uk n) x
        rw [dppStep_def]; split_ifs with h; exacts [(hx h).elim, rfl]))
private lemma existsUnique_dppSol_choice (b : Bool) {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p)
    {Ω : Set (Euc d)} (hΩ : IsOpen Ω) (hbddΩ : Bornology.IsBounded Ω) {m M : ℝ → ℝ}
    (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε) {f g : Euc d → ℝ}
    (hf_cont : ContinuousOn f (closure Ω)) (hg_meas : Measurable (Ωᶜ.indicator g))
    (hg_bdd : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃! u : Euc d → ℝ, IsBoundedBorel u ∧ IsDPPSol (avgOpC b p m M ε) p ε Ω f g u := by
  obtain ⟨Bf, hBf⟩ := hbddΩ.isCompact_closure.exists_bound_of_continuousOn hf_cont
  obtain ⟨u₀, u_bar, hu₀, hu_bar, hs_u, hs_u', hs_l, hs_l', _⟩ :=
    exists_dpp_barriers_of_measurable_indicator hd hp hΩ hbddΩ hε hm hmM
      ⟨Bf, fun x hx ↦ by simpa [Real.norm_eq_abs] using hBf x (subset_closure hx)⟩ hg_meas hg_bdd
  cases b
  · obtain ⟨u, hb, hs, _, _⟩ := dppIter_converges_choice false hd hp hΩ hbddΩ hε hm hmM hf_cont
      hg_meas hg_bdd hu₀ hu_bar hs_l hs_l'
    exact ⟨u, ⟨hb, hs⟩, fun v ⟨vb, vs⟩ ↦ dpp_unique_lower hd hp hbddΩ hε hm hmM vb hb vs hs⟩
  · obtain ⟨u, hb, hs, _, _⟩ := dppIter_converges_choice true hd hp hΩ hbddΩ hε hm hmM hf_cont
      hg_meas hg_bdd hu₀ hu_bar hs_u hs_u'
    exact ⟨u, ⟨hb, hs⟩, fun v ⟨vb, vs⟩ ↦ dpp_unique_upper hd hp hbddΩ hε hm hmM vb hb vs hs⟩
section PublicExistence
variable {d : ℕ} (hd : 0 < d) {p ε : ℝ} (hp : 2 < p) {Ω : Set (Euc d)} (hΩ : IsOpen Ω)
  (hbddΩ : Bornology.IsBounded Ω) {m M : ℝ → ℝ}
include hd hp hΩ hbddΩ
/-- **Lemma 4.4 Steps 1–5 (Picard convergence, upper operator)** (`main.tex` L1363–1446). -/
theorem dppIter_converges_upper (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    {f g u₀ u_bar : Euc d → ℝ} (hf : ContinuousOn f (closure Ω))
    (hgm : Measurable (Ωᶜ.indicator g)) (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg)
    (hu₀ : IsBoundedBorel u₀) (hub : IsBoundedBorel u_bar)
    (hs : IsDPPSubsol (avgOpUpper d p m M ε) p ε Ω f f g u₀)
    (hp' : IsDPPSupersol (avgOpUpper d p m M ε) p ε Ω f f g u_bar) :
    ∃ u : Euc d → ℝ, IsBoundedBorel u ∧ IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u ∧
      Monotone (dppIter (avgOpUpper d p m M ε) p ε Ω f g u₀) ∧
      TendstoUniformly (dppIter (avgOpUpper d p m M ε) p ε Ω f g u₀) u atTop :=
  dppIter_converges_choice true hd hp hΩ hbddΩ hε hm hmM hf hgm hgb hu₀ hub hs hp'
/-- **Lemma 4.4 Steps 1–5 (Picard convergence, lower operator)** (`main.tex` L1363–1446). -/
theorem dppIter_converges_lower (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    {f g u₀ u_bar : Euc d → ℝ} (hf : ContinuousOn f (closure Ω))
    (hgm : Measurable (Ωᶜ.indicator g)) (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg)
    (hu₀ : IsBoundedBorel u₀) (hub : IsBoundedBorel u_bar)
    (hs : IsDPPSubsol (avgOpLower d p m M ε) p ε Ω f f g u₀)
    (hp' : IsDPPSupersol (avgOpLower d p m M ε) p ε Ω f f g u_bar) :
    ∃ u : Euc d → ℝ, IsBoundedBorel u ∧ IsDPPSol (avgOpLower d p m M ε) p ε Ω f g u ∧
      Monotone (dppIter (avgOpLower d p m M ε) p ε Ω f g u₀) ∧
      TendstoUniformly (dppIter (avgOpLower d p m M ε) p ε Ω f g u₀) u atTop :=
  dppIter_converges_choice false hd hp hΩ hbddΩ hε hm hmM hf hgm hgb hu₀ hub hs hp'
/-- **Lemma 4.4 (Existence & Uniqueness, upper operator, indicator-measurable `g`)**. -/
theorem existsUnique_dppSol_upper_of_measurable_indicator (hε : 0 < ε) (hm : 0 < m ε)
    (hmM : m ε ≤ M ε) {f g : Euc d → ℝ} (hf : ContinuousOn f (closure Ω))
    (hgm : Measurable (Ωᶜ.indicator g)) (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃! u : Euc d → ℝ, IsBoundedBorel u ∧ IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u :=
  existsUnique_dppSol_choice true hd hp hΩ hbddΩ hε hm hmM hf hgm hgb
/-- **Lemma 4.4 (Existence & Uniqueness, lower operator, indicator-measurable `g`)**. -/
theorem existsUnique_dppSol_lower_of_measurable_indicator (hε : 0 < ε) (hm : 0 < m ε)
    (hmM : m ε ≤ M ε) {f g : Euc d → ℝ} (hf : ContinuousOn f (closure Ω))
    (hgm : Measurable (Ωᶜ.indicator g)) (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃! u : Euc d → ℝ, IsBoundedBorel u ∧ IsDPPSol (avgOpLower d p m M ε) p ε Ω f g u :=
  existsUnique_dppSol_choice false hd hp hΩ hbddΩ hε hm hmM hf hgm hgb
/-- **Lemma 4.4 (Existence & Uniqueness for `(DPP)`, upper operator)** (`main.tex` L1359–1361). -/
theorem existsUnique_dppSol_upper (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε) {f g : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : Measurable g) (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃! u : Euc d → ℝ, IsBoundedBorel u ∧ IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u :=
  existsUnique_dppSol_upper_of_measurable_indicator hd hp hΩ hbddΩ hε hm hmM hf
    (hg.indicator hΩ.measurableSet.compl) hgb
/-- **Lemma 4.4 (Existence & Uniqueness for `(DPP)`, lower operator)** (`main.tex` L1205, L1359). -/
theorem existsUnique_dppSol_lower (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε) {f g : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hg : Measurable g) (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃! u : Euc d → ℝ, IsBoundedBorel u ∧ IsDPPSol (avgOpLower d p m M ε) p ε Ω f g u :=
  existsUnique_dppSol_lower_of_measurable_indicator hd hp hΩ hbddΩ hε hm hmM hf
    (hg.indicator hΩ.measurableSet.compl) hgb
/-- **Lemma 4.4 (`C_b(ℝ^d \ Ω)` boundary data, upper operator)** (`main.tex` L1359–1361). -/
theorem existsUnique_dppSol_upper_of_continuousOn (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    {f g : Euc d → ℝ} (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g Ωᶜ)
    (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃! u : Euc d → ℝ, IsBoundedBorel u ∧ IsDPPSol (avgOpUpper d p m M ε) p ε Ω f g u :=
  existsUnique_dppSol_upper_of_measurable_indicator hd hp hΩ hbddΩ hε hm hmM hf
    (measurable_indicator_of_continuousOn hΩ.measurableSet.compl hg) hgb
/-- **Lemma 4.4 (`C_b(ℝ^d \ Ω)` boundary data, lower operator)** (`main.tex` L1205, L1359). -/
theorem existsUnique_dppSol_lower_of_continuousOn (hε : 0 < ε) (hm : 0 < m ε) (hmM : m ε ≤ M ε)
    {f g : Euc d → ℝ} (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g Ωᶜ)
    (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) :
    ∃! u : Euc d → ℝ, IsBoundedBorel u ∧ IsDPPSol (avgOpLower d p m M ε) p ε Ω f g u :=
  existsUnique_dppSol_lower_of_measurable_indicator hd hp hΩ hbddΩ hε hm hmM hf
    (measurable_indicator_of_continuousOn hΩ.measurableSet.compl hg) hgb
/-- Explicit `(M-m)` truncation specialization on $\varepsilon \in (0, 1]$ (upper operator). -/
theorem existsUnique_dppSol_trunc_upper (hε : ε ∈ Ioc (0 : ℝ) 1) {f g : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hgm : Measurable (Ωᶜ.indicator g))
    (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) : ∃! u : Euc d → ℝ, IsBoundedBorel u ∧
      IsDPPSol (avgOpUpper d p (truncLower p) (truncUpper p) ε) p ε Ω f g u :=
  existsUnique_dppSol_upper_of_measurable_indicator hd hp hΩ hbddΩ hε.1 (truncLower_pos p hε.1)
    (truncLower_le_truncUpper hp hε.1 hε.2) hf hgm hgb
/-- Explicit `(M-m)` truncation specialization on $\varepsilon \in (0, 1]$ (lower operator). -/
theorem existsUnique_dppSol_trunc_lower (hε : ε ∈ Ioc (0 : ℝ) 1) {f g : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hgm : Measurable (Ωᶜ.indicator g))
    (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) : ∃! u : Euc d → ℝ, IsBoundedBorel u ∧
      IsDPPSol (avgOpLower d p (truncLower p) (truncUpper p) ε) p ε Ω f g u :=
  existsUnique_dppSol_lower_of_measurable_indicator hd hp hΩ hbddΩ hε.1 (truncLower_pos p hε.1)
    (truncLower_le_truncUpper hp hε.1 hε.2) hf hgm hgb
/-- Explicit `(M-m)` truncation specialization on $\varepsilon \in (0, 1)$ (upper operator). -/
theorem existsUnique_dppSol_trunc_Ioo_upper (hε : ε ∈ Ioo (0 : ℝ) 1) {f g : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hgm : Measurable (Ωᶜ.indicator g))
    (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) : ∃! u : Euc d → ℝ, IsBoundedBorel u ∧
      IsDPPSol (avgOpUpper d p (truncLower p) (truncUpper p) ε) p ε Ω f g u :=
  existsUnique_dppSol_trunc_upper hd hp hΩ hbddΩ ⟨hε.1, hε.2.le⟩ hf hgm hgb
/-- Explicit `(M-m)` truncation specialization on $\varepsilon \in (0, 1)$ (lower operator). -/
theorem existsUnique_dppSol_trunc_Ioo_lower (hε : ε ∈ Ioo (0 : ℝ) 1) {f g : Euc d → ℝ}
    (hf : ContinuousOn f (closure Ω)) (hgm : Measurable (Ωᶜ.indicator g))
    (hgb : ∃ Bg : ℝ, ∀ x ∈ Ωᶜ, |g x| ≤ Bg) : ∃! u : Euc d → ℝ, IsBoundedBorel u ∧
      IsDPPSol (avgOpLower d p (truncLower p) (truncUpper p) ε) p ε Ω f g u :=
  existsUnique_dppSol_trunc_lower hd hp hΩ hbddΩ ⟨hε.1, hε.2.le⟩ hf hgm hgb
end PublicExistence
end Existence
end Papers.arxiv_2412_19410

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuxiao Liu, Xiao Zhang, "Spherically
   symmetric Einstein-scalar-field equations for slowly particle-like decaying null infinity",
   arXiv:2404.19493 (v1), https://arxiv.org/abs/2404.19493. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.19493/README.md.
-/

public import Papers.arxiv_2404_19493.BondiGeodesicBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Clamped Bondi–Sachs Geodesic Construction and Bootstrap

Constructs clamped global Peano geodesics and proves the open-closed bootstrap lemma together
with radial outgoing null geodesic completeness, inside `Papers.«arxiv-2404.19493»`.

## Main declarations

- `clampCoord`, `clampCoord_def`, `clampBondiVel`, `clampBondiVel_def`
- `exists_clamped_bondi_system`, `geo_K0_pos_of_futureCausal`, `radial_outgoing_null_geodesic`,
  `geo_r_min_le_init`, `geo_sin_min_le_init`, `geodesic_clamped_bootstrap`

## Source correspondence

Supports Section 1 (`\eqref{me}`) and Section 3 (lines 856–861, future causal geodesic
completeness in Theorem `\ref{M}`) of Chuxiao Liu and Xiao Zhang, *Spherically symmetric
Einstein-scalar-field equations for slowly particle-like decaying null infinity*,
`sesf-lz241221-final.tex` (`arXiv:2404.19493v1`, `CC0 1.0`).
All results hold under standard Lean axioms.

-/

public section

namespace Papers.arxiv_2404_19493

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Matrix NNReal

/-! ### Clamped Bondi–Sachs geodesic construction via global Peano ODE existence -/

/-- Real clamping function `max a (min b x)`. -/
noncomputable def clampCoord (a b x : ℝ) : ℝ := max a (min b x)

/-- Unconditional defining equation for `clampCoord`. -/
theorem clampCoord_def (a b x : ℝ) : clampCoord a b x = max a (min b x) := by rw [clampCoord]

/-- Clamped 4-velocity vector field used to construct regularized Bondi–Sachs geodesics. -/
noncomputable def clampBondiVel (V_max : ℝ) (mode : Fin 3) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![clampCoord (-V_max) V_max (v 0), clampCoord (-V_max) V_max (v 1),
    if mode = 0 then 0 else clampCoord (-V_max) V_max (v 2),
    if mode = 2 then clampCoord (-V_max) V_max (v 3) else 0]

/-- Unconditional defining equation for `clampBondiVel`. -/
theorem clampBondiVel_def (V_max : ℝ) (mode : Fin 3) (v : Fin 4 → ℝ) :
    clampBondiVel V_max mode v =
      ![clampCoord (-V_max) V_max (v 0), clampCoord (-V_max) V_max (v 1),
        if mode = 0 then 0 else clampCoord (-V_max) V_max (v 2),
        if mode = 2 then clampCoord (-V_max) V_max (v 3) else 0] := by rw [clampBondiVel]

private noncomputable def clampedInvMetric (g q : ℝ → ℝ → ℝ) (δ_r δ_sin : ℝ) (mode : Fin 3)
    (u r s_th : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -(g u r)⁻¹, 0, 0; -(g u r)⁻¹, q u r / g u r, 0, 0;
     0, 0, if mode = 0 then 0 else (max (r ^ 2) (δ_r ^ 2))⁻¹, 0;
     0, 0, 0, if mode = 2 then (max (r ^ 2) (δ_r ^ 2) * max (s_th ^ 2) (δ_sin ^ 2))⁻¹ else 0]

private noncomputable def clampedPartialMetric (g q : ℝ → ℝ → ℝ) (u r s_th c_th : ℝ)
    (mu : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let gu := derivWithin (fun u' ↦ g u' r) (Ici 0) u
  let gr := derivWithin (g u) (Ici 0) r
  let qu := derivWithin (fun u' ↦ q u' r) (Ici 0) u
  let qr := derivWithin (q u) (Ici 0) r
  match mu with
  | 0 => !![-(gu * q u r + g u r * qu), -gu, 0, 0; -gu, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | 1 => !![-(gr * q u r + g u r * qr), -gr, 0, 0; -gr, 0, 0, 0;
            0, 0, 2 * r, 0; 0, 0, 0, 2 * r * s_th ^ 2]
  | 2 => !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 2 * r ^ 2 * s_th * c_th]
  | 3 => 0

private noncomputable def clampedBondiAcc (g q : ℝ → ℝ → ℝ) (δ_r δ_sin : ℝ) (mode : Fin 3)
    (u r s_th c_th : ℝ) (v : Fin 4 → ℝ) (lam : Fin 4) : ℝ :=
  -((1 / 2) * ∑ mu : Fin 4, ∑ nu : Fin 4, (∑ kap : Fin 4,
    clampedInvMetric g q δ_r δ_sin mode u r s_th lam kap *
      (clampedPartialMetric g q u r s_th c_th mu nu kap +
        clampedPartialMetric g q u r s_th c_th nu mu kap -
        clampedPartialMetric g q u r s_th c_th kap mu nu)) * v mu * v nu)

private lemma continuousOn_clampedInvMetric {g q : ℝ → ℝ → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (Ici 0 ×ˢ Ici 0))
    (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry q) (Ici 0 ×ˢ Ici 0))
    (hg_ne : ∀ u ≥ 0, ∀ r ≥ 0, g u r ≠ 0) {δ_r δ_sin : ℝ} (hδr : 0 < δ_r) (hδs : 0 < δ_sin)
    (mode : Fin 3) (lam kap : Fin 4) :
    ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦
        clampedInvMetric g q δ_r δ_sin mode w.1.1 w.1.2 w.2.1.1 lam kap)
      ((Ici 0 ×ˢ Ici 0) ×ˢ (univ ×ˢ univ) ×ˢ univ) := by
  let S_dom : Set ((ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ)) :=
    (Ici 0 ×ˢ Ici 0) ×ˢ (univ ×ˢ univ) ×ˢ univ
  have hc_ur : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦ w.1) S_dom :=
    continuous_fst.continuousOn
  have hc_g : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦ g w.1.1 w.1.2) S_dom :=
    hg_c1.continuousOn.comp hc_ur fun w hw ↦ hw.1
  have hc_q : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦ q w.1.1 w.1.2) S_dom :=
    hq_c1.continuousOn.comp hc_ur fun w hw ↦ hw.1
  have hc_mr : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦
      max (w.1.2 ^ 2) (δ_r ^ 2)) S_dom :=
    ((continuous_snd.comp continuous_fst).pow 2).max continuous_const |>.continuousOn
  have hc_ms : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦
      max (w.2.1.1 ^ 2) (δ_sin ^ 2)) S_dom :=
    ((continuous_fst.comp (continuous_fst.comp continuous_snd)).pow 2).max
      continuous_const |>.continuousOn
  have hmr_ne : ∀ w ∈ S_dom, max (w.1.2 ^ 2) (δ_r ^ 2) ≠ 0 :=
    fun _ _ ↦ ((sq_pos_of_pos hδr).trans_le (le_max_right _ _)).ne'
  have hms_ne : ∀ w ∈ S_dom, max (w.2.1.1 ^ 2) (δ_sin ^ 2) ≠ 0 :=
    fun _ _ ↦ ((sq_pos_of_pos hδs).trans_le (le_max_right _ _)).ne'
  fin_cases lam <;> fin_cases kap <;>
    simp only [clampedInvMetric, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  all_goals
    try exact continuousOn_const
    try exact (hc_g.inv₀ fun w hw ↦ hg_ne w.1.1 hw.1.1 w.1.2 hw.1.2).neg
    try exact hc_q.div hc_g fun w hw ↦ hg_ne w.1.1 hw.1.1 w.1.2 hw.1.2
  · by_cases hm : mode = 0 <;> simp only [hm, ↓reduceIte]
    · exact continuousOn_const
    · exact hc_mr.inv₀ hmr_ne
  · by_cases hm : mode = 2 <;> simp only [hm, ↓reduceIte]
    · exact (hc_mr.mul hc_ms).inv₀ fun w hw ↦ mul_ne_zero (hmr_ne w hw) (hms_ne w hw)
    · exact continuousOn_const

private lemma continuousOn_clampedPartialMetric {g q : ℝ → ℝ → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (Ici 0 ×ˢ Ici 0))
    (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry q) (Ici 0 ×ˢ Ici 0))
    (mu a b : Fin 4) :
    ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦
        clampedPartialMetric g q w.1.1 w.1.2 w.2.1.1 w.2.1.2 mu a b)
      ((Ici 0 ×ˢ Ici 0) ×ˢ (univ ×ˢ univ) ×ˢ univ) := by
  let S_dom : Set ((ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ)) :=
    (Ici 0 ×ˢ Ici 0) ×ˢ (univ ×ˢ univ) ×ˢ univ
  have hpg := partialUR_hasDerivWithinAt_and_continuousOn hg_c1
  have hpq := partialUR_hasDerivWithinAt_and_continuousOn hq_c1
  have hc_ur : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦ w.1) S_dom :=
    continuous_fst.continuousOn
  have hc_g : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦ g w.1.1 w.1.2) S_dom :=
    hg_c1.continuousOn.comp hc_ur fun w hw ↦ hw.1
  have hc_q : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦ q w.1.1 w.1.2) S_dom :=
    hq_c1.continuousOn.comp hc_ur fun w hw ↦ hw.1
  have hc_gu := hpg.2.1.comp hc_ur fun w hw ↦ hw.1
  have hc_gr := hpg.2.2.comp hc_ur fun w hw ↦ hw.1
  have hc_qu := hpq.2.1.comp hc_ur fun w hw ↦ hw.1
  have hc_qr := hpq.2.2.comp hc_ur fun w hw ↦ hw.1
  have hc_r : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦ w.1.2) S_dom :=
    (continuous_snd.comp continuous_fst).continuousOn
  have hc_s : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦ w.2.1.1) S_dom :=
    (continuous_fst.comp (continuous_fst.comp continuous_snd)).continuousOn
  have hc_c : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) ↦ w.2.1.2) S_dom :=
    (continuous_snd.comp (continuous_fst.comp continuous_snd)).continuousOn
  fin_cases mu
  · dsimp only [clampedPartialMetric]
    fin_cases a <;> fin_cases b
    all_goals first
      | exact ((hc_gu.mul hc_q).add (hc_g.mul hc_qu)).neg
      | exact hc_gu.neg | exact continuousOn_const
  · dsimp only [clampedPartialMetric]
    fin_cases a <;> fin_cases b
    all_goals first
      | exact ((hc_gr.mul hc_q).add (hc_g.mul hc_qr)).neg
      | exact hc_gr.neg | exact continuousOn_const.mul hc_r
      | exact (continuousOn_const.mul hc_r).mul (hc_s.pow 2) | exact continuousOn_const
  · dsimp only [clampedPartialMetric]
    fin_cases a <;> fin_cases b
    all_goals first
      | exact ((continuousOn_const.mul (hc_r.pow 2)).mul hc_s).mul hc_c | exact continuousOn_const
  · dsimp only [clampedPartialMetric]; exact continuousOn_const

private lemma clampedPartialMetric_eq_bondiPartialMetric (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)
    (mu a b : Fin 4) :
    clampedPartialMetric g q (x 0) (x 1) (Real.sin (x 2)) (Real.cos (x 2)) mu a b =
      bondiPartialMetric g q x mu a b := by
  rw [bondiPartialMetric_def]
  fin_cases mu <;> rfl

private lemma bondiPartialMetric_two_comb_zero (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)
    {mu nu : Fin 4} (hmu2 : mu ≠ 2) (hmu3 : mu ≠ 3) (hnu2 : nu ≠ 2) (hnu3 : nu ≠ 3) :
    bondiPartialMetric g q x mu nu 2 + bondiPartialMetric g q x nu mu 2 -
      bondiPartialMetric g q x 2 mu nu = 0 := by
  rw [bondiPartialMetric_def]
  fin_cases mu <;> fin_cases nu <;> try contradiction
  all_goals simp [bondiPartialMetric_def]

private lemma bondiPartialMetric_three_comb_zero (g q : ℝ → ℝ → ℝ) (x : Fin 4 → ℝ)
    {mu nu : Fin 4} (hmu3 : mu ≠ 3) (hnu3 : nu ≠ 3) :
    bondiPartialMetric g q x mu nu 3 + bondiPartialMetric g q x nu mu 3 -
      bondiPartialMetric g q x 3 mu nu = 0 := by
  rw [bondiPartialMetric_def]
  fin_cases mu <;> fin_cases nu <;> try contradiction
  all_goals simp [bondiPartialMetric_def]

private lemma clampedInvMetric_mode0_eq (g q : ℝ → ℝ → ℝ) (δ_r δ_sin : ℝ)
    (x : Fin 4 → ℝ) (lam : Fin 4) {kap : Fin 4} (hkap2 : kap ≠ 2) (hkap3 : kap ≠ 3) :
    clampedInvMetric g q δ_r δ_sin 0 (x 0) (x 1) (Real.sin (x 2)) lam kap =
      bondiInvMetric g q x lam kap := by
  rw [bondiInvMetric_def]
  fin_cases kap <;> try contradiction
  all_goals fin_cases lam <;> simp [clampedInvMetric]

private lemma clampedInvMetric_mode1_eq (g q : ℝ → ℝ → ℝ) {δ_r δ_sin : ℝ}
    {x : Fin 4 → ℝ} (hmr : max ((x 1) ^ 2) (δ_r ^ 2) = (x 1) ^ 2)
    (lam : Fin 4) {kap : Fin 4} (hkap : kap ≠ 3) :
    clampedInvMetric g q δ_r δ_sin 1 (x 0) (x 1) (Real.sin (x 2)) lam kap =
      bondiInvMetric g q x lam kap := by
  rw [bondiInvMetric_def]
  fin_cases kap <;> try contradiction
  all_goals fin_cases lam <;> simp [clampedInvMetric, hmr]

private lemma clampedInvMetric_mode2_eq (g q : ℝ → ℝ → ℝ) {δ_r δ_sin : ℝ}
    {x : Fin 4 → ℝ} (hmr : max ((x 1) ^ 2) (δ_r ^ 2) = (x 1) ^ 2)
    (hms : max (Real.sin (x 2) ^ 2) (δ_sin ^ 2) = Real.sin (x 2) ^ 2)
    (lam kap : Fin 4) :
    clampedInvMetric g q δ_r δ_sin 2 (x 0) (x 1) (Real.sin (x 2)) lam kap =
      bondiInvMetric g q x lam kap := by
  rw [bondiInvMetric_def]
  fin_cases lam <;> fin_cases kap <;> simp [clampedInvMetric, hmr, hms]

private lemma exists_clamped_bondi_curve {g q : ℝ → ℝ → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (Ici 0 ×ˢ Ici 0))
    (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry q) (Ici 0 ×ˢ Ici 0))
    (hg_ne : ∀ u ≥ 0, ∀ r ≥ 0, g u r ≠ 0)
    (x₀ v₀ : Fin 4 → ℝ) (hx₀_u : 0 ≤ x₀ 0) (hx₀_r : 0 ≤ x₀ 1)
    {V_max δ_r δ_sin : ℝ} (hV_pos : 0 < V_max) (hδr : 0 < δ_r) (hδs : 0 < δ_sin)
    (mode : Fin 3) :
    let R_max (t : ℝ) := (x₀ 0 + x₀ 1 + 1) + 2 * V_max * (|t| + 2)
    ∃ γ V : ℝ → Fin 4 → ℝ, γ 0 = x₀ ∧ V 0 = v₀ ∧
      (∀ s ∈ Ioi (-1 : ℝ), HasDerivAt γ (clampBondiVel V_max mode (V s)) s ∧
        HasDerivAt V (clampedBondiAcc g q δ_r δ_sin mode (clampCoord 0 (R_max s) (γ s 0))
          (clampCoord 0 (R_max s) (γ s 1)) (Real.sin (γ s 2)) (Real.cos (γ s 2))
          (clampBondiVel V_max mode (V s))) s) ∧
      (∀ s ≥ 0, γ s 0 ≤ R_max s ∧ γ s 1 ≤ R_max s) ∧
      (mode = 0 → v₀ 2 = 0 → v₀ 3 = 0 → ∀ s ∈ Ioi (-1 : ℝ),
        γ s 2 = x₀ 2 ∧ γ s 3 = x₀ 3 ∧ V s 2 = 0 ∧ V s 3 = 0) ∧
      (mode = 1 → v₀ 3 = 0 → ∀ s ∈ Ioi (-1 : ℝ), γ s 3 = x₀ 3 ∧ V s 3 = 0) ∧
      ∀ J : Set ℝ, (∀ s ∈ J, 0 ≤ s) →
        (∀ s ∈ J, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧ (∀ i, |V s i| < V_max) ∧
          (mode = 0 → v₀ 2 = 0 ∧ v₀ 3 = 0) ∧
          (mode = 1 → v₀ 3 = 0 ∧ δ_r ≤ γ s 1) ∧
          (mode = 2 → δ_r ≤ γ s 1 ∧ δ_sin ≤ |Real.sin (γ s 2)|)) →
        IsBondiGeodesicOn g q γ J ∧ ∀ s ∈ J, deriv γ s = V s := by
  intro R_max
  let S_dom : Set ((ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ)) :=
    (Ici 0 ×ˢ Ici 0) ×ˢ (univ ×ˢ univ) ×ˢ univ
  let G : (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) := fun w ↦
    (w.2.2, clampedBondiAcc g q δ_r δ_sin mode w.1.1 w.1.2 w.2.1.1 w.2.1.2 w.2.2)
  have hc_inv := continuousOn_clampedInvMetric hg_c1 hq_c1 hg_ne hδr hδs mode
  have hc_pm := continuousOn_clampedPartialMetric hg_c1 hq_c1
  have hc_G : ContinuousOn G S_dom := by
    have hc_sum (F : Fin 4 → (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) → ℝ)
        (hF : ∀ i, ContinuousOn (F i) S_dom) :
        ContinuousOn (fun w ↦ ∑ i : Fin 4, F i w) S_dom := by
      simp only [Fin.sum_univ_four]; exact (((hF 0).add (hF 1)).add (hF 2)).add (hF 3)
    refine (continuous_snd.comp continuous_snd).continuousOn.prodMk
      (continuousOn_pi.mpr fun lam ↦ ?_)
    exact (continuousOn_const.mul (hc_sum _ fun mu ↦ hc_sum _ fun nu ↦
      ((hc_sum _ fun kap ↦ (hc_inv lam kap).mul
        (((hc_pm mu nu kap).add (hc_pm nu mu kap)).sub (hc_pm kap mu nu))).mul
        ((continuous_apply mu).comp (continuous_snd.comp continuous_snd)).continuousOn).mul
        ((continuous_apply nu).comp (continuous_snd.comp continuous_snd)).continuousOn)).neg
  let proj : ℝ × ((Fin 4 → ℝ) × (Fin 4 → ℝ)) → (ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ) := fun tz ↦
    ((clampCoord 0 (R_max tz.1) (tz.2.1 0), clampCoord 0 (R_max tz.1) (tz.2.1 1)),
      (Real.sin (tz.2.1 2), Real.cos (tz.2.1 2)), clampBondiVel V_max mode tz.2.2)
  have hc_Rmax : Continuous R_max :=
    continuous_const.add (continuous_const.mul (continuous_abs.add continuous_const))
  have hc_vel : Continuous (clampBondiVel V_max mode) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i <;> simp only [clampBondiVel, clampCoord, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact continuous_const.max (continuous_const.min (continuous_apply 0))
    · exact continuous_const.max (continuous_const.min (continuous_apply 1))
    · by_cases hm : mode = 0 <;> simp only [hm, ↓reduceIte]
      · exact continuous_const
      · exact continuous_const.max (continuous_const.min (continuous_apply 2))
    · by_cases hm : mode = 2 <;> simp only [hm, ↓reduceIte]
      · exact continuous_const.max (continuous_const.min (continuous_apply 3))
      · exact continuous_const
  have hc_proj : Continuous proj :=
    (((continuous_const.max ((hc_Rmax.comp continuous_fst).min
        ((continuous_apply 0).comp (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_const.max ((hc_Rmax.comp continuous_fst).min
        ((continuous_apply 1).comp (continuous_fst.comp continuous_snd))))).prodMk
      (((Real.continuous_sin.comp
          ((continuous_apply 2).comp (continuous_fst.comp continuous_snd))).prodMk
        (Real.continuous_cos.comp
          ((continuous_apply 2).comp (continuous_fst.comp continuous_snd)))).prodMk
        (hc_vel.comp (continuous_snd.comp continuous_snd))))
  let f : ℝ → (Fin 4 → ℝ) × (Fin 4 → ℝ) → (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
    fun t z ↦ G (proj (t, z))
  have hf_cont : Continuous (Function.uncurry f) := hc_G.comp_continuous hc_proj
    fun _ ↦ ⟨⟨le_max_left _ _, le_max_left _ _⟩, ⟨trivial, trivial⟩, trivial⟩
  have hvel_bd : ∀ v i, |clampBondiVel V_max mode v i| ≤ V_max := fun v i ↦ by
    have hcl : ∀ y, |clampCoord (-V_max) V_max y| ≤ V_max := fun y ↦
      abs_le.mpr ⟨(by linarith : -V_max ≤ -V_max).trans (le_max_left _ _),
        max_le (by linarith) (min_le_left _ _)⟩
    fin_cases i <;> simp only [clampBondiVel, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact hcl _
    · exact hcl _
    · split_ifs
      · simp [hV_pos.le]
      · exact hcl _
    · split_ifs
      · exact hcl _
      · simp [hV_pos.le]
  have hf_bd : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ z, ‖f t z‖ ≤ L := fun a b ↦ by
    let R_top := (x₀ 0 + x₀ 1 + 1) + 2 * V_max * (max |a| |b| + 2)
    let K_box : Set ((ℝ × ℝ) × (ℝ × ℝ) × (Fin 4 → ℝ)) :=
      (Icc 0 R_top ×ˢ Icc 0 R_top) ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1) ×ˢ
        Metric.closedBall (0 : Fin 4 → ℝ) V_max
    have hK_comp : IsCompact K_box := (isCompact_Icc.prod isCompact_Icc).prod
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall 0 V_max))
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
      (hc_G.mono fun w hw ↦ ⟨⟨hw.1.1.1, hw.1.2.1⟩, ⟨trivial, trivial⟩, trivial⟩)
    refine ⟨max M 0, le_max_right _ _, fun t ht z ↦ ?_⟩
    have ht_abs : |t| ≤ max |a| |b| := abs_le.mpr
      ⟨by linarith [ht.1, neg_abs_le a, le_max_left |a| |b|],
       by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
    have hRt : 0 ≤ R_max t ∧ R_max t ≤ R_top :=
      ⟨by dsimp only [R_max]; positivity, by dsimp only [R_max, R_top]; nlinarith [hV_pos, ht_abs]⟩
    have hin_K : proj (t, z) ∈ K_box := by
      have h0R : 0 ≤ R_top := hRt.1.trans hRt.2
      refine ⟨⟨⟨le_max_left _ _, max_le h0R ((min_le_left _ _).trans hRt.2)⟩,
        ⟨le_max_left _ _, max_le h0R ((min_le_left _ _).trans hRt.2)⟩⟩,
        ⟨⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩⟩,
        ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hV_pos.le).mpr fun i ↦ by
        rw [Real.norm_eq_abs]; exact hvel_bd z.2 i
    exact (hM (proj (t, z)) hin_K).trans (le_max_left _ _)
  obtain ⟨z, hz0, hzd⟩ := exists_global_peano_on_Ioi hf_cont hf_bd (x₀, v₀)
  let γ := fun s ↦ (z s).1; let V := fun s ↦ (z s).2
  have hγ0 : γ 0 = x₀ := congrArg Prod.fst hz0; have hV0 : V 0 = v₀ := congrArg Prod.snd hz0
  have hγV_d : ∀ s ∈ Ioi (-1 : ℝ), HasDerivAt γ (clampBondiVel V_max mode (V s)) s ∧
      HasDerivAt V (clampedBondiAcc g q δ_r δ_sin mode (clampCoord 0 (R_max s) (γ s 0))
        (clampCoord 0 (R_max s) (γ s 1)) (Real.sin (γ s 2)) (Real.cos (γ s 2))
        (clampBondiVel V_max mode (V s))) s := fun s hs ↦ ⟨(hzd s hs).fst, (hzd s hs).snd⟩
  have hR_le : ∀ s ≥ 0, γ s 0 ≤ R_max s ∧ γ s 1 ≤ R_max s := fun s hs ↦ by
    have hbd_idx : ∀ idx : Fin 4, γ s idx - x₀ idx ≤ V_max * s := fun idx ↦ by
      let φ : ℝ → ℝ := fun t ↦ γ t idx - x₀ idx - V_max * t
      have hφ_cont : ContinuousOn φ (Icc 0 s) := fun t ht ↦
        ((((hasDerivAt_pi.mp (hγV_d t (lt_of_lt_of_le (by norm_num) ht.1)).1)
          idx).sub_const _).sub ((hasDerivAt_id t).const_mul _)).continuousAt.continuousWithinAt
      have hφ_diff : DifferentiableOn ℝ φ (interior (Icc 0 s)) := fun t ht ↦ by
        rw [interior_Icc] at ht
        exact ((((hasDerivAt_pi.mp (hγV_d t (lt_trans (by norm_num) ht.1)).1)
          idx).sub_const _).sub
          ((hasDerivAt_id t).const_mul _)).differentiableAt.differentiableWithinAt
      have hφ_anti : AntitoneOn φ (Icc 0 s) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hφ_cont hφ_diff fun t ht ↦ by
          rw [interior_Icc] at ht
          have hd : HasDerivAt φ (clampBondiVel V_max mode (V t) idx - V_max) t := by
            have h1 := ((hasDerivAt_pi.mp (hγV_d t (lt_trans (by norm_num) ht.1)).1)
              idx).sub_const (x₀ idx)
            have h2 := ((hasDerivAt_id t).const_mul V_max).congr_deriv (mul_one V_max)
            exact h1.sub h2
          rw [hd.deriv, sub_nonpos]
          exact (le_abs_self _).trans (hvel_bd (V t) idx)
      have hle := hφ_anti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
      dsimp only [φ] at hle
      rw [hγ0, sub_self, mul_zero, sub_zero] at hle
      linarith
    exact ⟨by dsimp only [R_max]; nlinarith [hbd_idx 0, abs_of_nonneg hs, hV_pos, hx₀_r],
      by dsimp only [R_max]; nlinarith [hbd_idx 1, abs_of_nonneg hs, hV_pos, hx₀_u]⟩
  have hmode0 : mode = 0 → v₀ 2 = 0 → v₀ 3 = 0 → ∀ s ∈ Ioi (-1 : ℝ),
      γ s 2 = x₀ 2 ∧ γ s 3 = x₀ 3 ∧ V s 2 = 0 ∧ V s 3 = 0 := fun hm hv2 hv3 s hs ↦ by
    have hV2 : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt (fun τ ↦ V τ 2) 0 t := fun t ht ↦
      ((hasDerivAt_pi.mp (hγV_d t ht).2) 2).congr_deriv (by
        simp [clampedBondiAcc, clampedInvMetric, hm, Fin.sum_univ_four])
    have hV3 : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt (fun τ ↦ V τ 3) 0 t := fun t ht ↦
      ((hasDerivAt_pi.mp (hγV_d t ht).2) 3).congr_deriv (by
        simp [clampedBondiAcc, clampedInvMetric, hm, Fin.sum_univ_four])
    have hγ2 : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt (fun τ ↦ γ τ 2) 0 t := fun t ht ↦
      ((hasDerivAt_pi.mp (hγV_d t ht).1) 2).congr_deriv (by simp [clampBondiVel, hm])
    have hγ3 : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt (fun τ ↦ γ τ 3) 0 t := fun t ht ↦
      ((hasDerivAt_pi.mp (hγV_d t ht).1) 3).congr_deriv (by simp [clampBondiVel, hm])
    refine ⟨(isConst_of_hasDerivAt_zero_interior (convex_Ioi (-1))
        (fun t ht ↦ (hγ2 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hγ2 t (interior_subset ht)) hs (by norm_num : (0 : ℝ) ∈ Ioi (-1))).trans
        (by rw [hγ0]),
      (isConst_of_hasDerivAt_zero_interior (convex_Ioi (-1))
        (fun t ht ↦ (hγ3 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hγ3 t (interior_subset ht)) hs (by norm_num : (0 : ℝ) ∈ Ioi (-1))).trans
        (by rw [hγ0]),
      (isConst_of_hasDerivAt_zero_interior (convex_Ioi (-1))
        (fun t ht ↦ (hV2 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hV2 t (interior_subset ht)) hs (by norm_num : (0 : ℝ) ∈ Ioi (-1))).trans
        (by rw [hV0, hv2]),
      (isConst_of_hasDerivAt_zero_interior (convex_Ioi (-1))
        (fun t ht ↦ (hV3 t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hV3 t (interior_subset ht)) hs (by norm_num : (0 : ℝ) ∈ Ioi (-1))).trans
        (by rw [hV0, hv3])⟩
  have hmode1 : mode = 1 → v₀ 3 = 0 → ∀ s ∈ Ioi (-1 : ℝ), γ s 3 = x₀ 3 ∧ V s 3 = 0 :=
    fun hm hv3 s hs ↦ by
      have hV3 : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt (fun τ ↦ V τ 3) 0 t := fun t ht ↦
        ((hasDerivAt_pi.mp (hγV_d t ht).2) 3).congr_deriv (by
          simp [clampedBondiAcc, clampedInvMetric, hm, Fin.sum_univ_four])
      have hγ3 : ∀ t ∈ Ioi (-1 : ℝ), HasDerivAt (fun τ ↦ γ τ 3) 0 t := fun t ht ↦
        ((hasDerivAt_pi.mp (hγV_d t ht).1) 3).congr_deriv (by simp [clampBondiVel, hm])
      exact ⟨(isConst_of_hasDerivAt_zero_interior (convex_Ioi (-1))
          (fun t ht ↦ (hγ3 t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ hγ3 t (interior_subset ht)) hs (by norm_num : (0 : ℝ) ∈ Ioi (-1))).trans
          (by rw [hγ0]),
        (isConst_of_hasDerivAt_zero_interior (convex_Ioi (-1))
          (fun t ht ↦ (hV3 t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ hV3 t (interior_subset ht)) hs (by norm_num : (0 : ℝ) ∈ Ioi (-1))).trans
          (by rw [hV0, hv3])⟩
  refine ⟨γ, V, hγ0, hV0, hγV_d, hR_le, hmode0, hmode1, fun J hJ_nn hJ_good ↦ ?_⟩
  have hvel_eq_nhds : ∀ s ∈ J, deriv γ =ᶠ[𝓝 s] V ∧ HasDerivAt γ (V s) s := fun s hs ↦ by
    have hs_gt : -1 < s := lt_of_lt_of_le (by norm_num) (hJ_nn s hs)
    have hV_cont : ∀ i, ContinuousAt (fun t ↦ V t i) s := fun i ↦
      ((hasDerivAt_pi.mp (hγV_d s hs_gt).2) i).continuousAt
    have hev_lt : ∀ᶠ t in 𝓝 s, ∀ i, |V t i| < V_max :=
      eventually_all.mpr fun i ↦ (hV_cont i).abs.eventually (gt_mem_nhds ((hJ_good s hs).2.2.1 i))
    have hev_eq : ∀ᶠ t in 𝓝 s, clampBondiVel V_max mode (V t) = V t := by
      filter_upwards [Ioi_mem_nhds hs_gt, hev_lt] with t ht hlt
      ext i
      have hcl : clampCoord (-V_max) V_max (V t i) = V t i := by
        have := abs_lt.mp (hlt i)
        simp [clampCoord, min_eq_right this.2.le, max_eq_right this.1.le]
      fin_cases i
      · exact hcl
      · exact hcl
      · dsimp only [clampBondiVel, Matrix.cons_val]
        by_cases hm : mode = 0
        · obtain ⟨hv2, hv3⟩ := (hJ_good s hs).2.2.2.1 hm
          simp [hm, (hmode0 hm hv2 hv3 t ht).2.2.1]
        · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hm]; exact hcl
      · dsimp only [clampBondiVel, Matrix.cons_val]
        by_cases hm0 : mode = 0
        · obtain ⟨hv2, hv3⟩ := (hJ_good s hs).2.2.2.1 hm0
          simp [hm0, (hmode0 hm0 hv2 hv3 t ht).2.2.2]
        · by_cases hm1 : mode = 1
          · obtain ⟨hv3, _⟩ := (hJ_good s hs).2.2.2.2.1 hm1
            simp [hm1, (hmode1 hm1 hv3 t ht).2]
          · have hm2 : mode = 2 := by fin_cases mode <;> simp_all
            rw [ite_eq_left_iff.mpr fun hne ↦ absurd hm2 hne]; exact hcl
    have hev_hd : ∀ᶠ t in 𝓝 s, HasDerivAt γ (V t) t := by
      filter_upwards [Ioi_mem_nhds hs_gt, hev_eq] with t ht heq
      exact heq ▸ (hγV_d t ht).1
    exact ⟨hev_hd.mono fun _ ht ↦ ht.deriv, hev_hd.self_of_nhds⟩
  refine ⟨(isBondiGeodesicOn_iff g q γ J).mpr ⟨fun s hs ↦ (hJ_good s hs).2.1.ne',
    fun s hs hsin0 ↦ ?_, fun s hs ↦ ?_, fun s hs lam ↦ ?_⟩,
    fun s hs ↦ (hvel_eq_nhds s hs).1.self_of_nhds⟩
  · rw [(hvel_eq_nhds s hs).1.self_of_nhds]
    by_cases hm0 : mode = 0
    · obtain ⟨hv2, hv3⟩ := (hJ_good s hs).2.2.2.1 hm0
      exact (hmode0 hm0 hv2 hv3 s (lt_of_lt_of_le (by norm_num) (hJ_nn s hs))).2.2.2
    · by_cases hm1 : mode = 1
      · exact (hmode1 hm1 ((hJ_good s hs).2.2.2.2.1 hm1).1 s
          (lt_of_lt_of_le (by norm_num) (hJ_nn s hs))).2
      · have hm2 : mode = 2 := by fin_cases mode <;> simp_all
        have hds := ((hJ_good s hs).2.2.2.2.2 hm2).2
        rw [hsin0, abs_zero] at hds; linarith
  · have hs_gt : -1 < s := lt_of_lt_of_le (by norm_num) (hJ_nn s hs)
    exact ⟨(hvel_eq_nhds s hs).2.differentiableAt,
      (((hγV_d s hs_gt).2.congr_of_eventuallyEq (hvel_eq_nhds s hs).1)).differentiableAt⟩
  · have hs_gt : -1 < s := lt_of_lt_of_le (by norm_num) (hJ_nn s hs)
    have hd_v := (hγV_d s hs_gt).2.congr_of_eventuallyEq (hvel_eq_nhds s hs).1
    have hv_eq : deriv γ s = V s := (hvel_eq_nhds s hs).1.self_of_nhds
    have hvc_eq : clampBondiVel V_max mode (V s) = V s :=
      ((hvel_eq_nhds s hs).2.unique (hγV_d s hs_gt).1).symm
    have huc : clampCoord 0 (R_max s) (γ s 0) = γ s 0 := by
      simp [clampCoord, min_eq_right (hR_le s (hJ_nn s hs)).1, max_eq_right (hJ_good s hs).1]
    have hrc : clampCoord 0 (R_max s) (γ s 1) = γ s 1 := by
      simp [clampCoord, min_eq_right (hR_le s (hJ_nn s hs)).2,
        max_eq_right (hJ_good s hs).2.1.le]
    rw [hd_v.deriv, hv_eq, hvc_eq, huc, hrc]
    have hpm_eq : ∀ mu a b,
        clampedPartialMetric g q (γ s 0) (γ s 1) (Real.sin (γ s 2)) (Real.cos (γ s 2)) mu a b =
          bondiPartialMetric g q (γ s) mu a b :=
      clampedPartialMetric_eq_bondiPartialMetric g q (γ s)
    have hsum_inv_eq :
        (∀ mu nu kap : Fin 4, V s mu ≠ 0 → V s nu ≠ 0 →
          clampedInvMetric g q δ_r δ_sin mode (γ s 0) (γ s 1) (Real.sin (γ s 2)) lam kap *
            (bondiPartialMetric g q (γ s) mu nu kap +
              bondiPartialMetric g q (γ s) nu mu kap -
              bondiPartialMetric g q (γ s) kap mu nu) =
          bondiInvMetric g q (γ s) lam kap *
            (bondiPartialMetric g q (γ s) mu nu kap +
              bondiPartialMetric g q (γ s) nu mu kap -
              bondiPartialMetric g q (γ s) kap mu nu)) →
        clampedBondiAcc g q δ_r δ_sin mode (γ s 0) (γ s 1) (Real.sin (γ s 2)) (Real.cos (γ s 2))
            (V s) lam +
          ∑ mu : Fin 4, ∑ nu : Fin 4, bondiChristoffel g q (γ s) lam mu nu * V s mu * V s nu =
          0 := fun hmatch ↦ by
      rw [clampedBondiAcc]
      have hs_eq : (∑ mu : Fin 4, ∑ nu : Fin 4, (∑ kap : Fin 4,
            clampedInvMetric g q δ_r δ_sin mode (γ s 0) (γ s 1) (Real.sin (γ s 2)) lam kap *
              (clampedPartialMetric g q (γ s 0) (γ s 1) (Real.sin (γ s 2)) (Real.cos (γ s 2))
                  mu nu kap +
                clampedPartialMetric g q (γ s 0) (γ s 1) (Real.sin (γ s 2)) (Real.cos (γ s 2))
                  nu mu kap -
                clampedPartialMetric g q (γ s 0) (γ s 1) (Real.sin (γ s 2)) (Real.cos (γ s 2))
                  kap mu nu)) * V s mu * V s nu) =
          ∑ mu : Fin 4, ∑ nu : Fin 4, (∑ kap : Fin 4,
            bondiInvMetric g q (γ s) lam kap *
              (bondiPartialMetric g q (γ s) mu nu kap +
                bondiPartialMetric g q (γ s) nu mu kap -
                bondiPartialMetric g q (γ s) kap mu nu)) * V s mu * V s nu := by
        refine Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun nu _ ↦ ?_
        by_cases hVmu : V s mu = 0
        · simp [hVmu]
        · by_cases hVnu : V s nu = 0
          · simp [hVnu]
          · congr 2; exact Finset.sum_congr rfl fun kap _ ↦ by
              simp only [hpm_eq]; exact hmatch mu nu kap hVmu hVnu
      rw [hs_eq]
      have hch : ∑ mu : Fin 4, ∑ nu : Fin 4,
          bondiChristoffel g q (γ s) lam mu nu * V s mu * V s nu =
          (1 / 2) * ∑ mu : Fin 4, ∑ nu : Fin 4, (∑ kap : Fin 4,
            bondiInvMetric g q (γ s) lam kap *
              (bondiPartialMetric g q (γ s) mu nu kap +
                bondiPartialMetric g q (γ s) nu mu kap -
                bondiPartialMetric g q (γ s) kap mu nu)) * V s mu * V s nu := by
        simp only [bondiChristoffel_def]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun mu _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun nu _ ↦ by ring
      rw [hch]; ring
    by_cases hm0 : mode = 0
    · obtain ⟨hv2, hv3⟩ := (hJ_good s hs).2.2.2.1 hm0
      obtain ⟨_, _, hVs2, hVs3⟩ := hmode0 hm0 hv2 hv3 s hs_gt
      refine hsum_inv_eq fun mu nu kap hVmu hVnu ↦ ?_
      have hmu2 : mu ≠ 2 := fun h2 ↦ hVmu (h2 ▸ hVs2)
      have hmu3 : mu ≠ 3 := fun h3 ↦ hVmu (h3 ▸ hVs3)
      have hnu2 : nu ≠ 2 := fun h2 ↦ hVnu (h2 ▸ hVs2)
      have hnu3 : nu ≠ 3 := fun h3 ↦ hVnu (h3 ▸ hVs3)
      by_cases hkap2 : kap = 2
      · subst hkap2
        rw [bondiPartialMetric_two_comb_zero g q (γ s) hmu2 hmu3 hnu2 hnu3, mul_zero, mul_zero]
      · by_cases hkap3 : kap = 3
        · subst hkap3
          rw [bondiPartialMetric_three_comb_zero g q (γ s) hmu3 hnu3, mul_zero, mul_zero]
        · subst hm0
          rw [clampedInvMetric_mode0_eq g q δ_r δ_sin (γ s) lam hkap2 hkap3]
    · by_cases hm1 : mode = 1
      · have hVs3 := (hmode1 hm1 ((hJ_good s hs).2.2.2.2.1 hm1).1 s hs_gt).2
        have hmr : max ((γ s 1) ^ 2) (δ_r ^ 2) = (γ s 1) ^ 2 :=
          max_eq_left (pow_le_pow_left₀ hδr.le ((hJ_good s hs).2.2.2.2.1 hm1).2 2)
        refine hsum_inv_eq fun mu nu kap hVmu hVnu ↦ ?_
        have hmu3 : mu ≠ 3 := fun h3 ↦ hVmu (h3 ▸ hVs3)
        have hnu3 : nu ≠ 3 := fun h3 ↦ hVnu (h3 ▸ hVs3)
        by_cases hkap3 : kap = 3
        · subst hkap3
          rw [bondiPartialMetric_three_comb_zero g q (γ s) hmu3 hnu3, mul_zero, mul_zero]
        · subst hm1
          rw [clampedInvMetric_mode1_eq g q hmr lam hkap3]
      · have hm2 : mode = 2 := by fin_cases mode <;> simp_all
        obtain ⟨hdr_s, hds_s⟩ := (hJ_good s hs).2.2.2.2.2 hm2
        have hmr : max ((γ s 1) ^ 2) (δ_r ^ 2) = (γ s 1) ^ 2 :=
          max_eq_left (pow_le_pow_left₀ hδr.le hdr_s 2)
        have hms : max (Real.sin (γ s 2) ^ 2) (δ_sin ^ 2) = Real.sin (γ s 2) ^ 2 := by
          rw [← sq_abs (Real.sin (γ s 2))]; exact max_eq_left (pow_le_pow_left₀ hδs.le hds_s 2)
        refine hsum_inv_eq fun _ _ kap _ _ ↦ ?_
        subst hm2
        rw [clampedInvMetric_mode2_eq g q hmr hms lam kap]

/-- Existence of a global clamped Bondi–Sachs ODE curve `(γ, V)` on `Ioi (-1)` starting at
`x₀` (`0 ≤ x₀ 0`, `0 ≤ x₀ 1`) and `v₀`, solving `IsBondiGeodesicOn` on any `J ⊆ [0, ∞)` inside
the unclamped domain. -/
theorem exists_clamped_bondi_system {g q : ℝ → ℝ → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (Ici 0 ×ˢ Ici 0))
    (hq_c1 : ContDiffOn ℝ 1 (Function.uncurry q) (Ici 0 ×ˢ Ici 0))
    (hg_ne : ∀ u ≥ 0, ∀ r ≥ 0, g u r ≠ 0)
    (x₀ v₀ : Fin 4 → ℝ) (hx₀_u : 0 ≤ x₀ 0) (hx₀_r : 0 ≤ x₀ 1)
    {V_max δ_r δ_sin : ℝ} (hV_pos : 0 < V_max) (hδr : 0 < δ_r) (hδs : 0 < δ_sin)
    (mode : Fin 3) :
    ∃ γ V : ℝ → Fin 4 → ℝ, γ 0 = x₀ ∧ V 0 = v₀ ∧
      (∀ s ∈ Ioi (-1 : ℝ), HasDerivAt γ (clampBondiVel V_max mode (V s)) s ∧
        DifferentiableAt ℝ V s) ∧
      (mode = 0 → v₀ 2 = 0 → v₀ 3 = 0 → ∀ s ∈ Ioi (-1 : ℝ),
        γ s 2 = x₀ 2 ∧ γ s 3 = x₀ 3 ∧ V s 2 = 0 ∧ V s 3 = 0) ∧
      (mode = 1 → v₀ 3 = 0 → ∀ s ∈ Ioi (-1 : ℝ), γ s 3 = x₀ 3 ∧ V s 3 = 0) ∧
      ∀ J : Set ℝ, (∀ s ∈ J, 0 ≤ s) →
        (∀ s ∈ J, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧ (∀ i, |V s i| < V_max) ∧
          (mode = 0 → v₀ 2 = 0 ∧ v₀ 3 = 0) ∧
          (mode = 1 → v₀ 3 = 0 ∧ δ_r ≤ γ s 1) ∧
          (mode = 2 → δ_r ≤ γ s 1 ∧ δ_sin ≤ |Real.sin (γ s 2)|)) →
        IsBondiGeodesicOn g q γ J ∧ ∀ s ∈ J, deriv γ s = V s := by
  obtain ⟨γ, V, hγ0, hV0, hγV_d, _, hm0, hm1, hode⟩ :=
    exists_clamped_bondi_curve hg_c1 hq_c1 hg_ne x₀ v₀ hx₀_u hx₀_r hV_pos hδr hδs mode
  exact ⟨γ, V, hγ0, hV0, fun s hs ↦ ⟨(hγV_d s hs).1, (hγV_d s hs).2.differentiableAt⟩,
    hm0, hm1, hode⟩

/-! ### Future causal geodesic completeness (`Theorem 1.1` / Section 3 lines 856–861) -/

/-- Strict positivity of the initial radial null quantity `K₀` for future causal vectors. -/
theorem geo_K0_pos_of_futureCausal {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {x₀ v₀ : Fin 4 → ℝ}
    (hx₀_u : 0 ≤ x₀ 0) (hx₀_r : 0 < x₀ 1)
    (hfc0 : IsFutureCausalBondiVec (metricG h) (metricQ h) x₀ v₀)
    (hpole : Real.sin (x₀ 2) = 0 → v₀ 3 = 0) :
    0 < metricG h (x₀ 0) (x₀ 1) * (metricQ h (x₀ 0) (x₀ 1) * v₀ 0 + v₀ 1) := by
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  obtain ⟨hE0, hv0_nn, _, hv0_ne⟩ := (isFutureCausalBondiVec_iff g q x₀ v₀).mp hfc0
  have hbd0 := metricG_and_metricQ_bounds hε₀ hε₁ hh hx₀_u hx₀_r.le
  have hg0_pos : 0 < g (x₀ 0) (x₀ 1) := hk_pos.trans_le hbd0.1
  have hq0_pos : 0 < q (x₀ 0) (x₀ 1) := hk_pos.trans_le hbd0.2.2.1
  by_contra hle; push Not at hle
  have hsum_le : q (x₀ 0) (x₀ 1) * v₀ 0 + (q (x₀ 0) (x₀ 1) * v₀ 0 + 2 * v₀ 1) ≤ 0 := by
    by_contra hgt; push Not at hgt
    have : 0 < 2 * (g (x₀ 0) (x₀ 1) * (q (x₀ 0) (x₀ 1) * v₀ 0 + v₀ 1)) := by
      rw [show 2 * (g (x₀ 0) (x₀ 1) * (q (x₀ 0) (x₀ 1) * v₀ 0 + v₀ 1)) =
        g (x₀ 0) (x₀ 1) * (q (x₀ 0) (x₀ 1) * v₀ 0 +
          (q (x₀ 0) (x₀ 1) * v₀ 0 + 2 * v₀ 1)) from by ring]
      exact mul_pos hg0_pos hgt
    linarith
  have hX0_nn : 0 ≤ q (x₀ 0) (x₀ 1) * v₀ 0 := mul_nonneg hq0_pos.le hv0_nn
  have hv0_0 : v₀ 0 = 0 :=
    (mul_eq_zero.mp (by linarith : q (x₀ 0) (x₀ 1) * v₀ 0 = 0)).resolve_left hq0_pos.ne'
  have hv0_1 : v₀ 1 = 0 := by linarith
  rw [bondiQuadraticForm_apply, hv0_0, hv0_1] at hE0
  have hsq2 : (x₀ 1) ^ 2 * (v₀ 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x₀ 1 * v₀ 2), sq_nonneg (x₀ 1 * Real.sin (x₀ 2) * v₀ 3)]
  have hsq3 : (x₀ 1) ^ 2 * Real.sin (x₀ 2) ^ 2 * (v₀ 3) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x₀ 1 * v₀ 2), sq_nonneg (x₀ 1 * Real.sin (x₀ 2) * v₀ 3)]
  have hv0_2 : v₀ 2 = 0 := by
    rcases mul_eq_zero.mp hsq2 with h1 | h2
    · exact absurd (sq_eq_zero_iff.mp h1) hx₀_r.ne'
    · exact sq_eq_zero_iff.mp h2
  have hv0_3 : v₀ 3 = 0 := by
    by_cases hsin : Real.sin (x₀ 2) = 0
    · exact hpole hsin
    · rcases mul_eq_zero.mp hsq3 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact absurd (sq_eq_zero_iff.mp h1) hx₀_r.ne'
        · exact absurd (sq_eq_zero_iff.mp h2) hsin
      · exact sq_eq_zero_iff.mp h3
  exact hv0_ne (by ext i; fin_cases i <;> assumption)

/-- Global future completeness of radial outgoing null Bondi–Sachs geodesics (`v₀ 0 = 0`). -/
theorem radial_outgoing_null_geodesic {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {x₀ v₀ : Fin 4 → ℝ} (hx₀_u : 0 ≤ x₀ 0) (hx₀_r : 0 < x₀ 1)
    (hfc0 : IsFutureCausalBondiVec (metricG h) (metricQ h) x₀ v₀)
    (hv0 : v₀ 0 = 0) (hv2 : v₀ 2 = 0) (hv3 : v₀ 3 = 0) :
    ∃ γ : ℝ → Fin 4 → ℝ, γ 0 = x₀ ∧ deriv γ 0 = v₀ ∧
      IsBondiGeodesicOn (metricG h) (metricQ h) γ (Ici 0) ∧
      ∀ s ≥ 0, 0 ≤ γ s 0 ∧ 0 < γ s 1 ∧
        IsFutureCausalBondiVec (metricG h) (metricQ h) (γ s) (deriv γ s) := by
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  obtain ⟨hg_c1, _, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  obtain ⟨_, _, hY0_nn, hv0_ne⟩ := (isFutureCausalBondiVec_iff g q x₀ v₀).mp hfc0
  have hv1_pos : 0 < v₀ 1 := by
    rw [hv0, mul_zero, zero_add] at hY0_nn
    refine lt_of_le_of_ne (by linarith) fun h1 ↦ hv0_ne ?_
    ext i; fin_cases i <;> simp [hv0, ← h1, hv2, hv3]
  let c₀ := g (x₀ 0) (x₀ 1) * v₀ 1
  have hc₀_pos : 0 < c₀ :=
    mul_pos (hk_pos.trans_le (metricG_and_metricQ_bounds hε₀ hε₁ hh hx₀_u hx₀_r.le).1) hv1_pos
  let f : ℝ → ℝ → ℝ := fun _ r ↦ c₀ / g (x₀ 0) (max (x₀ 1 / 2) r)
  have hf_cont : Continuous (Function.uncurry f) :=
    continuous_const.div (hg_c1.continuousOn.comp_continuous
      (continuous_const.prodMk (continuous_const.max continuous_snd))
      fun _ ↦ ⟨hx₀_u, (by positivity : (0 : ℝ) ≤ x₀ 1 / 2).trans (le_max_left _ _)⟩)
      fun _ ↦ (metricG_pos h _ _).ne'
  have hf_bd : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b, ∀ r, ‖f t r‖ ≤ L := fun _ _ ↦ by
    refine ⟨c₀ / k, by positivity, fun _ _ r ↦ ?_⟩
    have hg_lb : k ≤ g (x₀ 0) (max (x₀ 1 / 2) r) :=
      (metricG_and_metricQ_bounds hε₀ hε₁ hh hx₀_u
        ((by positivity : (0 : ℝ) ≤ x₀ 1 / 2).trans (le_max_left _ _))).1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hc₀_pos, abs_of_pos (hk_pos.trans_le hg_lb)]
    exact div_le_div_of_nonneg_left hc₀_pos.le hk_pos hg_lb
  obtain ⟨r, hr0, hrd⟩ := exists_global_peano_on_Ioi hf_cont hf_bd (x₀ 1)
  have hr_mono : MonotoneOn r (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hrd t (lt_of_lt_of_le (by norm_num) (mem_Ici.mp ht))
        ).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hrd t (by
        rw [interior_Ici] at ht
        exact lt_trans (by norm_num) (mem_Ioi.mp ht))).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        rw [(hrd t (lt_trans (by norm_num) (mem_Ioi.mp ht))).deriv]
        exact div_nonneg hc₀_pos.le (metricG_pos h _ _).le
  have hr_ge : ∀ s ≥ 0, x₀ 1 ≤ r s := fun s hs ↦
    hr0 ▸ hr_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  let γ : ℝ → Fin 4 → ℝ := fun s ↦ ![x₀ 0, r s, x₀ 2, x₀ 3]
  have hγ0 : γ 0 = x₀ := by ext i; fin_cases i <;> simp [γ, hr0]
  have hγd : ∀ s ∈ Ioi (-1 : ℝ), HasDerivAt γ ![0, f s (r s), 0, 0] s := fun s hs ↦ by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hasDerivAt_const s (x₀ 0)
    · exact hrd s hs
    · exact hasDerivAt_const s (x₀ 2)
    · exact hasDerivAt_const s (x₀ 3)
  have hnhds_r : ∀ s ≥ 0, ∀ᶠ t in 𝓝 s, x₀ 1 / 2 < r t := fun s hs ↦
    (hrd s (lt_of_lt_of_le (by norm_num) hs)).continuousAt.eventually
      (lt_mem_nhds (by linarith [hr_ge s hs, hx₀_r] : x₀ 1 / 2 < r s))
  have hr_deriv_nhds : ∀ s ≥ 0, ∀ᶠ t in 𝓝 s, HasDerivAt r (c₀ / g (x₀ 0) (r t)) t :=
    fun s hs ↦ by
      filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le (by norm_num) hs : -1 < s),
        hnhds_r s hs] with t ht hlt
      simpa [f, max_eq_right hlt.le] using hrd t ht
  have hr_deriv2 : ∀ s ≥ 0, HasDerivAt (fun t ↦ c₀ / g (x₀ 0) (r t))
      (-c₀ * (derivWithin (g (x₀ 0)) (Ici 0) (r s) * (c₀ / g (x₀ 0) (r s))) /
        g (x₀ 0) (r s) ^ 2) s := fun s hs ↦ by
    have hmem : ∀ᶠ t in 𝓝 s, x₀ 0 ∈ Ici (0 : ℝ) ∧ r t ∈ Ici (0 : ℝ) := by
      filter_upwards [hnhds_r s hs] with t ht
      exact ⟨hx₀_u, (half_pos hx₀_r).le.trans ht.le⟩
    have hdg := hasDerivAt_comp_uncurry_Ici hg_c1 (hasDerivAt_const s (x₀ 0))
      ((hr_deriv_nhds s hs).self_of_nhds) hmem
    have hdg' : HasDerivAt (fun t ↦ g (x₀ 0) (r t))
        (derivWithin (g (x₀ 0)) (Ici 0) (r s) * (c₀ / g (x₀ 0) (r s))) s :=
      hdg.congr_deriv (by rw [mul_zero, zero_add])
    refine ((hdg'.inv (metricG_pos h _ _).ne').const_mul c₀).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm) |>.congr_deriv ?_
    ring
  have hderiv_γ_ge : ∀ s ≥ 0, deriv γ s = ![0, c₀ / g (x₀ 0) (r s), 0, 0] := fun s hs ↦ by
    have hfx : f s (r s) = c₀ / g (x₀ 0) (r s) := by
      dsimp only [f]; rw [max_eq_right (by linarith [hr_ge s hs, hx₀_r] : x₀ 1 / 2 ≤ r s)]
    rw [(hγd s (lt_of_lt_of_le (by norm_num) hs)).deriv, hfx]
  have hderiv0 : deriv γ 0 = v₀ := by
    rw [hderiv_γ_ge 0 le_rfl]; ext i; fin_cases i
    · simp [hv0]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hr0, c₀]
      rw [mul_div_cancel_left₀ _ (metricG_pos h (x₀ 0) (x₀ 1)).ne']
    · simp [hv2]
    · simp [hv3]
  refine ⟨γ, hγ0, hderiv0, (isBondiGeodesicOn_iff g q γ (Ici 0)).mpr
    ⟨fun s hs ↦ (by linarith [hr_ge s (mem_Ici.mp hs)] : 0 < r s).ne',
      fun s hs _ ↦ by rw [hderiv_γ_ge s (mem_Ici.mp hs)]; rfl,
      fun s hs ↦ ?_, fun s hs lam ↦ ?_⟩, fun s hs ↦ ?_⟩
  · have hs0 : 0 ≤ s := mem_Ici.mp hs
    refine ⟨(hγd s (lt_of_lt_of_le (by norm_num) hs0)).differentiableAt, ?_⟩
    have h_ev : deriv γ =ᶠ[𝓝 s] fun t ↦ ![0, c₀ / g (x₀ 0) (r t), 0, 0] := by
      filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le (by norm_num) hs0 : -1 < s),
        hnhds_r s hs0] with t ht hlt
      rw [(hγd t ht).deriv]
      dsimp only [f]; rw [max_eq_right hlt.le]
    have h_hd : HasDerivAt (fun t ↦ ![0, c₀ / g (x₀ 0) (r t), 0, 0])
        ![0, -c₀ * (derivWithin (g (x₀ 0)) (Ici 0) (r s) * (c₀ / g (x₀ 0) (r s))) /
          g (x₀ 0) (r s) ^ 2, 0, 0] s := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i <;> [exact hasDerivAt_const s 0; exact hr_deriv2 s hs0;
        exact hasDerivAt_const s 0; exact hasDerivAt_const s 0]
    exact (h_hd.congr_of_eventuallyEq h_ev).differentiableAt
  · have hs0 : 0 ≤ s := mem_Ici.mp hs
    have h_ev : deriv γ =ᶠ[𝓝 s] fun t ↦ ![0, c₀ / g (x₀ 0) (r t), 0, 0] := by
      filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le (by norm_num) hs0 : -1 < s),
        hnhds_r s hs0] with t ht hlt
      rw [(hγd t ht).deriv]
      dsimp only [f]; rw [max_eq_right hlt.le]
    have h_hd : HasDerivAt (fun t ↦ ![0, c₀ / g (x₀ 0) (r t), 0, 0])
        ![0, -c₀ * (derivWithin (g (x₀ 0)) (Ici 0) (r s) * (c₀ / g (x₀ 0) (r s))) /
          g (x₀ 0) (r s) ^ 2, 0, 0] s := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i <;> [exact hasDerivAt_const s 0; exact hr_deriv2 s hs0;
        exact hasDerivAt_const s 0; exact hasDerivAt_const s 0]
    rw [(h_hd.congr_of_eventuallyEq h_ev).deriv, hderiv_γ_ge s hs0]
    have hg_ne : g (x₀ 0) (r s) ≠ 0 := (metricG_pos h _ _).ne'
    fin_cases lam <;> simp [γ, Fin.sum_univ_four, bondiChristoffel_def, bondiInvMetric_def,
      bondiPartialMetric_def]
    field_simp [hg_ne]; ring
  · have hr_s_pos : 0 < r s := by linarith [hr_ge s hs]
    refine ⟨hx₀_u, hr_s_pos, (isFutureCausalBondiVec_iff g q (γ s) (deriv γ s)).mpr ?_⟩
    rw [hderiv_γ_ge s hs]
    have hr1_pos : 0 < c₀ / g (x₀ 0) (r s) := div_pos hc₀_pos (metricG_pos h _ _)
    refine ⟨?_, le_rfl, ?_, fun h0 ↦ ?_⟩
    · rw [bondiQuadraticForm_apply]; simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add]; linarith
    · have h1 := congrFun h0 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
      exact hr1_pos.ne' h1

/-- Initial radius dominates the angular-momentum centrifugal barrier `r_min`. -/
theorem geo_r_min_le_init {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) {x₀ v₀ : Fin 4 → ℝ}
    (hx₀_u : 0 ≤ x₀ 0) (hx₀_r : 0 < x₀ 1)
    (hfc0 : IsFutureCausalBondiVec (metricG h) (metricQ h) x₀ v₀)
    (hpole : Real.sin (x₀ 2) = 0 → v₀ 3 = 0) :
    let K₀ := metricG h (x₀ 0) (x₀ 1) * (metricQ h (x₀ 0) (x₀ 1) * v₀ 0 + v₀ 1)
    let K_top := K₀ * Real.exp (geoCK ε h / (2 * ε))
    0 < K₀ ∧ K₀ ≤ K_top ∧
      Real.sqrt (bondiAngularMomentumSq x₀ v₀) * metricLowerBound ε h / (2 * K_top) ≤ x₀ 1 := by
  intro K₀ K_top
  set g := metricG h; set q := metricQ h; set k := metricLowerBound ε h
  have hk_pos : 0 < k := metricLowerBound_pos ε h
  have h1e : 0 < 1 - ε := sub_pos.mpr hε₁; have hx0 : 0 ≤ xNorm ε h := xNorm_nonneg ε h
  have hCK_nn : 0 ≤ geoCK ε h := by rw [geoCK_def, geoCgu_def, geoCΔ_def]; positivity
  have hK0_pos := geo_K0_pos_of_futureCausal hε₀ hε₁ hh hx₀_u hx₀_r hfc0 hpole
  have hK0_le : K₀ ≤ K_top :=
    le_mul_of_one_le_right hK0_pos.le (Real.one_le_exp (div_nonneg hCK_nn (by positivity)))
  have hK_top_pos : 0 < K_top := hK0_pos.trans_le hK0_le
  refine ⟨hK0_pos, hK0_le, ?_⟩
  obtain ⟨hE0, hv0_nn, hY0_nn, _⟩ := (isFutureCausalBondiVec_iff g q x₀ v₀).mp hfc0
  have hbd := metricG_and_metricQ_bounds hε₀ hε₁ hh hx₀_u hx₀_r.le
  have hg_pos : 0 < g (x₀ 0) (x₀ 1) := hk_pos.trans_le hbd.1
  have hq_pos : 0 < q (x₀ 0) (x₀ 1) := hk_pos.trans_le hbd.2.2.1
  rw [bondiQuadraticForm_apply] at hE0
  have hL_div : bondiAngularMomentumSq x₀ v₀ / (x₀ 1) ^ 2 ≤
      g (x₀ 0) (x₀ 1) * v₀ 0 * (q (x₀ 0) (x₀ 1) * v₀ 0 + 2 * v₀ 1) := by
    have hdiv : bondiAngularMomentumSq x₀ v₀ / (x₀ 1) ^ 2 =
        (x₀ 1) ^ 2 * (v₀ 2) ^ 2 + (x₀ 1) ^ 2 * Real.sin (x₀ 2) ^ 2 * (v₀ 3) ^ 2 := by
      rw [bondiAngularMomentumSq_apply]; field_simp [hx₀_r.ne']
    rw [hdiv]; linarith
  have h2K : g (x₀ 0) (x₀ 1) * v₀ 0 * (q (x₀ 0) (x₀ 1) * v₀ 0 + 2 * v₀ 1) ≤ 2 * v₀ 0 * K₀ := by
    have : 2 * v₀ 0 * K₀ - g (x₀ 0) (x₀ 1) * v₀ 0 * (q (x₀ 0) (x₀ 1) * v₀ 0 + 2 * v₀ 1) =
        g (x₀ 0) (x₀ 1) * q (x₀ 0) (x₀ 1) * (v₀ 0) ^ 2 := by dsimp only [K₀]; ring
    nlinarith [mul_nonneg hg_pos.le hq_pos.le, sq_nonneg (v₀ 0)]
  have hv0_le : v₀ 0 ≤ 2 * K₀ / k ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hk_pos)]
    have h1 : k ^ 2 ≤ g (x₀ 0) (x₀ 1) * q (x₀ 0) (x₀ 1) := by
      nlinarith [hbd.1, hbd.2.2.1, hk_pos]
    have h2 : g (x₀ 0) (x₀ 1) * q (x₀ 0) (x₀ 1) * v₀ 0 ≤ 2 * K₀ := by
      have : 2 * K₀ - g (x₀ 0) (x₀ 1) * q (x₀ 0) (x₀ 1) * v₀ 0 =
          g (x₀ 0) (x₀ 1) * (q (x₀ 0) (x₀ 1) * v₀ 0 + 2 * v₀ 1) := by dsimp only [K₀]; ring
      nlinarith [mul_nonneg hg_pos.le hY0_nn]
    exact (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_right h1 hv0_nn).trans h2)
  have hsq_le : bondiAngularMomentumSq x₀ v₀ ≤ (2 * K_top / k * x₀ 1) ^ 2 := by
    have h1 : 2 * v₀ 0 * K₀ ≤ (2 * K_top / k) ^ 2 := by
      have h1a : 2 * v₀ 0 * K₀ ≤ (2 * K₀ / k) ^ 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv0_le zero_le_two)
          hK0_pos.le).trans_eq (by dsimp only [K₀]; field_simp [hk_pos.ne'])
      exact h1a.trans (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK0_le zero_le_two) hk_pos.le) 2)
    calc bondiAngularMomentumSq x₀ v₀
        = (bondiAngularMomentumSq x₀ v₀ / (x₀ 1) ^ 2) * (x₀ 1) ^ 2 := by
          field_simp [hx₀_r.ne']
      _ ≤ (2 * K_top / k) ^ 2 * (x₀ 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (hL_div.trans (h2K.trans h1)) (sq_nonneg _)
      _ = (2 * K_top / k * x₀ 1) ^ 2 := by ring
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (by positivity)] at hsqrt
  rw [div_le_iff₀ (mul_pos two_pos hK_top_pos)]
  exact (mul_le_mul_of_nonneg_right hsqrt hk_pos.le).trans_eq (by field_simp [hk_pos.ne'])

/-- Initial `|sin θ₀|` dominates the azimuthal centrifugal barrier `sin_min`. -/
theorem geo_sin_min_le_init (x₀ v₀ : Fin 4 → ℝ) (hL_pos : 0 < bondiAngularMomentumSq x₀ v₀) :
    |(x₀ 1) ^ 2 * Real.sin (x₀ 2) ^ 2 * v₀ 3| / Real.sqrt (bondiAngularMomentumSq x₀ v₀) ≤
      |Real.sin (x₀ 2)| := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hL_pos)]
  have hsq : ((x₀ 1) ^ 2 * Real.sin (x₀ 2) ^ 2 * v₀ 3) ^ 2 ≤
      bondiAngularMomentumSq x₀ v₀ * Real.sin (x₀ 2) ^ 2 := by
    rw [bondiAngularMomentumSq_apply]
    nlinarith [sq_nonneg ((x₀ 1) ^ 2 * Real.sin (x₀ 2) * v₀ 2)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hL_pos.le, Real.sqrt_sq_eq_abs] at hsqrt
  exact hsqrt.trans_eq (mul_comm _ _)

/-- Bootstrap continuation lemma yielding un-clamped Bondi–Sachs geodesics on `[0, s]`. -/
theorem geodesic_clamped_bootstrap {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    {h : ℝ → ℝ → ℝ} (hh : InSpaceX ε h) (hsol : IsReducedESFSolution h)
    {x₀ v₀ : Fin 4 → ℝ} (hx₀_u : 0 ≤ x₀ 0) (hx₀_r : 0 < x₀ 1)
    {V_max δ_r δ_sin : ℝ} (hV_pos : 0 < V_max) (hδr : 0 < δ_r) (hδs : 0 < δ_sin)
    (hV0 : ∀ i, |v₀ i| ≤ V_max / 2) (mode : Fin 3)
    (hmode_init : (mode = 0 → v₀ 2 = 0 ∧ v₀ 3 = 0) ∧
      (mode = 1 → v₀ 3 = 0 ∧ 2 * δ_r ≤ x₀ 1) ∧
      (mode = 2 → 2 * δ_r ≤ x₀ 1 ∧ 2 * δ_sin ≤ |Real.sin (x₀ 2)|))
    (hV_bound : ∀ s ≥ 0, ∃ δ_u > 0, (∀ (J : Set ℝ) (γ : ℝ → Fin 4 → ℝ),
      Convex ℝ J → (0 : ℝ) ∈ J → (∀ t ∈ J, t ∈ Icc 0 s) →
      IsBondiGeodesicOn (metricG h) (metricQ h) γ J → γ 0 = x₀ → deriv γ 0 = v₀ →
      (∀ t ∈ J, 0 ≤ γ t 0 ∧ 0 < γ t 1) →
      ∀ t ∈ J, (∀ i, |deriv γ t i| ≤ V_max / 2) ∧ 2 * δ_u ≤ deriv γ t 0 ∧
        (mode = 1 → 2 * δ_r ≤ γ t 1) ∧
        (mode = 2 → 2 * δ_r ≤ γ t 1 ∧ 2 * δ_sin ≤ |Real.sin (γ t 2)|))) :
    ∃ γ V : ℝ → Fin 4 → ℝ, γ 0 = x₀ ∧ V 0 = v₀ ∧
      (∀ s ∈ Ioi (-1 : ℝ), HasDerivAt γ (clampBondiVel V_max mode (V s)) s ∧
        DifferentiableAt ℝ V s) ∧
      (∀ s ≥ 0, (∀ t ∈ Icc 0 s, 0 < γ t 1) →
        0 ≤ γ s 0 ∧
        IsBondiGeodesicOn (metricG h) (metricQ h) γ (Icc 0 s) ∧
        (∀ t ∈ Icc 0 s, deriv γ t = V t ∧ |V t 0| < V_max ∧ |V t 1| < V_max ∧
          |V t 2| < V_max ∧ |V t 3| < V_max) ∧
        (mode = 0 → ∀ t ∈ Icc 0 s, γ t 2 = x₀ 2 ∧ γ t 3 = x₀ 3 ∧ V t 2 = 0 ∧ V t 3 = 0) ∧
        (mode = 1 → ∀ t ∈ Icc 0 s, γ t 3 = x₀ 3 ∧ V t 3 = 0 ∧ δ_r ≤ γ t 1) ∧
        (mode = 2 → ∀ t ∈ Icc 0 s, δ_r ≤ γ t 1 ∧ δ_sin ≤ |Real.sin (γ t 2)|)) := by
  set g := metricG h; set q := metricQ h
  obtain ⟨hg_c1, hq_c1, _, _⟩ := contDiffOn_metricG_and_metricQ hε₀ hε₁ hh hsol
  have hg_ne : ∀ u ≥ 0, ∀ r ≥ 0, g u r ≠ 0 := fun u _ r _ ↦ (metricG_pos h u r).ne'
  obtain ⟨γ, V, hγ0, hV_init, hγV_d, _, hmode0, hmode1, hode⟩ :=
    exists_clamped_bondi_curve hg_c1 hq_c1 hg_ne x₀ v₀ hx₀_u hx₀_r.le hV_pos hδr hδs mode
  have hboot : ∀ s ≥ 0, (∀ t ∈ Icc 0 s, 0 < γ t 1) →
      ∀ t ∈ Icc 0 s, 0 ≤ γ t 0 ∧ 0 ≤ V t 0 ∧ (∀ i, |V t i| < V_max) ∧
        (mode = 1 → δ_r ≤ γ t 1) ∧ (mode = 2 → δ_r ≤ γ t 1 ∧ δ_sin ≤ |Real.sin (γ t 2)|) := by
    intro s hs hr_pos
    obtain ⟨δ_u, hδu_pos, hV_s⟩ := hV_bound s hs
    let P : ℝ → Prop := fun t ↦ t ∈ Icc 0 s ∧ 0 ≤ γ t 0 ∧ δ_u ≤ V t 0 ∧
      (∀ i, |V t i| < V_max) ∧ (mode = 1 → δ_r ≤ γ t 1) ∧
      (mode = 2 → δ_r ≤ γ t 1 ∧ δ_sin ≤ |Real.sin (γ t 2)|)
    have hV0_lt : ∀ i, |v₀ i| < V_max := fun i ↦ (hV0 i).trans_lt (half_lt_self hV_pos)
    have hδu0 : δ_u ≤ v₀ 0 := by
      have hsub : IsBondiGeodesicOn g q γ (Icc 0 0) :=
        (hode (Icc 0 0) (fun t ht ↦ ht.1) fun t ht ↦ by
          have ht0 : t = 0 := le_antisymm ht.2 ht.1
          subst ht0; rw [hγ0, hV_init]
          exact ⟨hx₀_u, hx₀_r, hV0_lt, hmode_init.1,
            fun hm1 ↦ ⟨(hmode_init.2.1 hm1).1, by linarith [(hmode_init.2.1 hm1).2]⟩,
            fun hm2 ↦ ⟨by linarith [(hmode_init.2.2 hm2).1],
              by linarith [(hmode_init.2.2 hm2).2]⟩⟩).1
      have hres0 := (hode (Icc 0 0) (fun t ht ↦ ht.1) fun t ht ↦ by
        have ht0 : t = 0 := le_antisymm ht.2 ht.1
        subst ht0; rw [hγ0, hV_init]
        exact ⟨hx₀_u, hx₀_r, hV0_lt, hmode_init.1,
          fun hm1 ↦ ⟨(hmode_init.2.1 hm1).1, by linarith [(hmode_init.2.1 hm1).2]⟩,
          fun hm2 ↦ ⟨by linarith [(hmode_init.2.2 hm2).1],
            by linarith [(hmode_init.2.2 hm2).2]⟩⟩).2 0 ⟨le_rfl, le_rfl⟩
      have hb0 := (hV_s (Icc 0 0) γ (convex_Icc 0 0) ⟨le_rfl, le_rfl⟩
        (fun t ht ↦ ⟨ht.1, ht.2.trans hs⟩) hsub hγ0 (hres0.trans hV_init)
        (fun t ht ↦ by
          have ht0 : t = 0 := le_antisymm ht.2 ht.1
          subst ht0; rw [hγ0]; exact ⟨hx₀_u, hx₀_r⟩)
        0 ⟨le_rfl, le_rfl⟩).2.1
      rw [hres0, hV_init] at hb0; linarith
    have hP0 : P 0 :=
      ⟨⟨le_rfl, hs⟩, hγ0 ▸ hx₀_u, hV_init ▸ hδu0, fun i ↦ hV_init ▸ hV0_lt i,
        fun hm1 ↦ hγ0 ▸ by linarith [(hmode_init.2.1 hm1).2],
        fun hm2 ↦ hγ0 ▸ ⟨by linarith [(hmode_init.2.2 hm2).1],
          by linarith [(hmode_init.2.2 hm2).2]⟩⟩
    have h_all : ∀ t ∈ Icc 0 s, P t := by
      by_contra hnot; push Not at hnot
      obtain ⟨t_bad, ht_bad, hnP⟩ := hnot
      let B := {t ∈ Icc 0 s | ¬P t}
      have hB_ne : B.Nonempty := ⟨t_bad, ht_bad, hnP⟩
      have hB_bdd : BddBelow B := ⟨0, fun t ht ↦ ht.1.1⟩
      let t_star := sInf B
      have ht_le : t_star ≤ t_bad := csInf_le hB_bdd ⟨ht_bad, hnP⟩
      have ht_mem : t_star ∈ Icc 0 s :=
        ⟨le_csInf hB_ne fun t ht ↦ ht.1.1, ht_le.trans ht_bad.2⟩
      have h_before : ∀ t ∈ Ico 0 t_star, P t := fun t ht ↦ by
        by_contra hn
        exact not_lt_of_ge (csInf_le hB_bdd ⟨⟨ht.1, ht.2.le.trans ht_mem.2⟩, hn⟩) ht.2
      have hP_star : P t_star := by
        rcases eq_or_lt_of_le ht_mem.1 with h0 | hpos
        · simpa [← h0] using hP0
        · have hres_co := hode (Ico 0 t_star) (fun t ht ↦ ht.1) fun t ht ↦
            ⟨(h_before t ht).2.1, hr_pos t ⟨ht.1, ht.2.le.trans ht_mem.2⟩,
              (h_before t ht).2.2.2.1, fun hm0 ↦ hmode_init.1 hm0,
              fun hm1 ↦ ⟨(hmode_init.2.1 hm1).1, (h_before t ht).2.2.2.2.1 hm1⟩,
              fun hm2 ↦ (h_before t ht).2.2.2.2.2 hm2⟩
          have hu_co : ∀ t ∈ Ico 0 t_star, 0 ≤ γ t 0 := fun t ht ↦ (h_before t ht).2.1
          have hd0_eq : deriv γ 0 = v₀ := (hres_co.2 0 ⟨le_rfl, hpos⟩).trans hV_init
          have h_good_co : ∀ t ∈ Ico 0 t_star, (∀ i, |V t i| ≤ V_max / 2) ∧ 2 * δ_u ≤ V t 0 ∧
              (mode = 1 → 2 * δ_r ≤ γ t 1) ∧
              (mode = 2 → 2 * δ_r ≤ γ t 1 ∧ 2 * δ_sin ≤ |Real.sin (γ t 2)|) :=
            fun t ht ↦ by
              have hb := hV_s (Ico 0 t_star) γ (convex_Ico 0 t_star) ⟨le_rfl, hpos⟩
                (fun τ hτ ↦ ⟨hτ.1, hτ.2.le.trans ht_mem.2⟩) hres_co.1 hγ0 hd0_eq
                (fun τ hτ ↦ ⟨hu_co τ hτ, hr_pos τ ⟨hτ.1, hτ.2.le.trans ht_mem.2⟩⟩) t ht
              rw [hres_co.2 t ht] at hb; exact hb
          have hcγ := (hγV_d t_star (lt_of_lt_of_le (by norm_num) ht_mem.1)).1.continuousAt
          have hcV := (hγV_d t_star (lt_of_lt_of_le (by norm_num) ht_mem.1)).2.continuousAt
          have hcγi := continuousAt_pi.mp hcγ
          have hcVi := continuousAt_pi.mp hcV
          have hu_star : 0 ≤ γ t_star 0 := ge_of_tendsto
            ((hcγi 0).mono_left nhdsWithin_le_nhds)
            (eventually_of_mem (Ico_mem_nhdsLT hpos) fun t ht ↦ hu_co t ht)
          have hv0_star : δ_u ≤ V t_star 0 := by
            have hle := ge_of_tendsto ((hcVi 0).mono_left nhdsWithin_le_nhds)
              (eventually_of_mem (Ico_mem_nhdsLT hpos) fun t ht ↦ (h_good_co t ht).2.1)
            linarith
          have hV_star : ∀ i, |V t_star i| < V_max := fun i ↦
            (le_of_tendsto ((hcVi i).abs.mono_left nhdsWithin_le_nhds)
              (eventually_of_mem (Ico_mem_nhdsLT hpos) fun t ht ↦
                (h_good_co t ht).1 i)).trans_lt (half_lt_self hV_pos)
          have h_r_star : mode = 1 → δ_r ≤ γ t_star 1 := fun hm1 ↦ by
            have hle := ge_of_tendsto ((hcγi 1).mono_left nhdsWithin_le_nhds)
              (eventually_of_mem (Ico_mem_nhdsLT hpos) fun t ht ↦ (h_good_co t ht).2.2.1 hm1)
            linarith
          have h_rs_star : mode = 2 → δ_r ≤ γ t_star 1 ∧ δ_sin ≤ |Real.sin (γ t_star 2)| :=
            fun hm2 ↦ by
              have hle1 := ge_of_tendsto ((hcγi 1).mono_left nhdsWithin_le_nhds)
                (eventually_of_mem (Ico_mem_nhdsLT hpos) fun t ht ↦
                  ((h_good_co t ht).2.2.2 hm2).1)
              have hle2 := ge_of_tendsto
                ((Real.continuous_sin.continuousAt.comp (hcγi 2)).abs.mono_left
                  nhdsWithin_le_nhds) (eventually_of_mem (Ico_mem_nhdsLT hpos) fun t ht ↦
                    ((h_good_co t ht).2.2.2 hm2).2)
              dsimp only [Function.comp_def] at hle1 hle2
              exact ⟨by linarith, by linarith⟩
          exact ⟨ht_mem, hu_star, hv0_star, hV_star, h_r_star, h_rs_star⟩
      rcases eq_or_lt_of_le ht_mem.2 with ht_eq_s | ht_lt_s
      · rw [ht_eq_s] at hP_star
        have h_all_before : ∀ t ∈ Icc 0 s, P t := fun t ht ↦ by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · exact hP_star
          · exact h_before t ⟨ht.1, ht_eq_s ▸ hlt⟩
        exact absurd (h_all_before t_bad ht_bad) hnP
      · have h_all_le_star : ∀ t ∈ Icc 0 t_star, P t := fun t ht ↦ by
          rcases eq_or_lt_of_le ht.2 with rfl | hlt
          · exact hP_star
          · exact h_before t ⟨ht.1, hlt⟩
        have hres_cc := hode (Icc 0 t_star) (fun t ht ↦ ht.1) fun t ht ↦
          ⟨(h_all_le_star t ht).2.1, hr_pos t ⟨ht.1, ht.2.trans ht_mem.2⟩,
            (h_all_le_star t ht).2.2.2.1, fun hm0 ↦ hmode_init.1 hm0,
            fun hm1 ↦ ⟨(hmode_init.2.1 hm1).1, (h_all_le_star t ht).2.2.2.2.1 hm1⟩,
            fun hm2 ↦ (h_all_le_star t ht).2.2.2.2.2 hm2⟩
        have hu_cc : ∀ t ∈ Icc 0 t_star, 0 ≤ γ t 0 := fun t ht ↦ (h_all_le_star t ht).2.1
        have hd0_eq : deriv γ 0 = v₀ := (hres_cc.2 0 ⟨le_rfl, ht_mem.1⟩).trans hV_init
        have h_strict_star := hV_s (Icc 0 t_star) γ (convex_Icc 0 t_star) ⟨le_rfl, ht_mem.1⟩
          (fun t ht ↦ ⟨ht.1, ht.2.trans ht_mem.2⟩) hres_cc.1 hγ0 hd0_eq
          (fun t ht ↦ ⟨hu_cc t ht, hr_pos t ⟨ht.1, ht.2.trans ht_mem.2⟩⟩)
          t_star ⟨ht_mem.1, le_rfl⟩
        rw [hres_cc.2 t_star ⟨ht_mem.1, le_rfl⟩] at h_strict_star
        have hcγ := (hγV_d t_star (lt_of_lt_of_le (by norm_num) ht_mem.1)).1.continuousAt
        have hcV := (hγV_d t_star (lt_of_lt_of_le (by norm_num) ht_mem.1)).2.continuousAt
        have hcγi := continuousAt_pi.mp hcγ
        have hcVi := continuousAt_pi.mp hcV
        have hV_ev : ∀ᶠ t in 𝓝 t_star, ∀ i, |V t i| < V_max := eventually_all.mpr fun i ↦
          (hcVi i).abs.eventually (gt_mem_nhds ((h_strict_star.1 i).trans_lt (half_lt_self hV_pos)))
        have hv0_ev : ∀ᶠ t in 𝓝 t_star, δ_u ≤ V t 0 :=
          ((hcVi 0).eventually (lt_mem_nhds (by linarith [h_strict_star.2.1]))).mono
            fun _ h ↦ h.le
        have hr_ev : ∀ᶠ t in 𝓝 t_star, mode = 1 → δ_r < γ t 1 := by
          by_cases hm1 : mode = 1
          · exact ((hcγi 1).eventually (lt_mem_nhds
              (by linarith [h_strict_star.2.2.1 hm1]))).mono fun _ h _ ↦ h
          · exact Eventually.of_forall fun _ h ↦ absurd h hm1
        have hrs_ev : ∀ᶠ t in 𝓝 t_star,
            mode = 2 → δ_r < γ t 1 ∧ δ_sin < |Real.sin (γ t 2)| := by
          by_cases hm2 : mode = 2
          · exact (((hcγi 1).eventually (lt_mem_nhds
                (by linarith [(h_strict_star.2.2.2 hm2).1]))).and
              ((Real.continuous_sin.continuousAt.comp (hcγi 2)).abs.eventually
                (lt_mem_nhds (by
                  dsimp only [Function.comp_def]
                  linarith [(h_strict_star.2.2.2 hm2).2])))).mono fun _ h _ ↦ h
          · exact Eventually.of_forall fun _ h ↦ absurd h hm2
        have hV0_ev_pos : ∀ᶠ t in 𝓝 t_star, 0 < clampBondiVel V_max mode (V t) 0 := by
          filter_upwards [hv0_ev, hV_ev] with t hv0 hvabs
          have hlt := abs_lt.mp (hvabs 0)
          simp only [clampBondiVel, clampCoord, Matrix.cons_val_zero]
          rw [min_eq_right hlt.2.le, max_eq_right hlt.1.le]
          exact hδu_pos.trans_le hv0
        have hlt_ev : ∀ᶠ t in 𝓝 t_star, t < s := Iio_mem_nhds ht_lt_s
        have hcomb := hlt_ev.and (hV_ev.and (hv0_ev.and (hr_ev.and (hrs_ev.and hV0_ev_pos))))
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hcomb
        have h_nonneg_deriv : ∀ t ∈ Icc t_star (t_star + δ / 2), 0 ≤ deriv (fun τ ↦ γ τ 0) t :=
          fun t ht ↦ by
            have hmem : t ∈ Metric.ball t_star δ := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
              linarith [ht.2]
            have hgt : -1 < t := lt_of_lt_of_le (by norm_num) (ht_mem.1.trans ht.1)
            have hd0 := (hasDerivAt_pi.mp (hγV_d t hgt).1) 0
            rw [hd0.deriv]; exact (hδ_sub hmem).2.2.2.2.2.le
        have hγ0_mono : MonotoneOn (fun τ ↦ γ τ 0) (Icc t_star (t_star + δ / 2)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc _ _)
            (fun t ht ↦ ((hasDerivAt_pi.mp (hγV_d t
              (lt_of_lt_of_le (by norm_num) (ht_mem.1.trans ht.1))).1)
              0).continuousAt.continuousWithinAt)
            (fun t ht ↦ ((hasDerivAt_pi.mp (hγV_d t
              (lt_of_lt_of_le (by norm_num) (ht_mem.1.trans (interior_subset ht).1))).1)
              0).differentiableAt.differentiableWithinAt)
            fun t ht ↦ h_nonneg_deriv t (interior_subset ht)
        have h_all_right : ∀ t ∈ Ico t_star (t_star + δ / 2), P t := fun t ht ↦ by
          have hmem : t ∈ Metric.ball t_star δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
            linarith [ht.2]
          have hprop := hδ_sub hmem
          have ht_in_s : t ∈ Icc 0 s := ⟨ht_mem.1.trans ht.1, hprop.1.le⟩
          have hu_t : 0 ≤ γ t 0 := hP_star.2.1.trans
            (hγ0_mono ⟨le_rfl, by linarith⟩ ⟨ht.1, ht.2.le⟩ ht.1)
          exact ⟨ht_in_s, hu_t, hprop.2.2.1, hprop.2.1,
            fun hm1 ↦ (hprop.2.2.2.1 hm1).le,
            fun hm2 ↦ ⟨(hprop.2.2.2.2.1 hm2).1.le, (hprop.2.2.2.2.1 hm2).2.le⟩⟩
        have h_le_sInf : t_star + δ / 2 ≤ t_star := by
          refine le_csInf hB_ne fun t ht ↦ ?_
          by_contra hlt; push Not at hlt
          have hge : t_star ≤ t := csInf_le hB_bdd ht
          exact ht.2 (h_all_right t ⟨hge, hlt⟩)
        linarith
    exact fun t ht ↦ ⟨(h_all t ht).2.1, hδu_pos.le.trans (h_all t ht).2.2.1,
      (h_all t ht).2.2.2.1, (h_all t ht).2.2.2.2.1, (h_all t ht).2.2.2.2.2⟩
  refine ⟨γ, V, hγ0, hV_init, fun s hs ↦ ⟨(hγV_d s hs).1, (hγV_d s hs).2.differentiableAt⟩,
    fun s hs hr_pos ↦ ?_⟩
  have hbt := hboot s hs hr_pos
  have hres := hode (Icc 0 s) (fun t ht ↦ ht.1) fun t ht ↦
    ⟨(hbt t ht).1, hr_pos t ht, (hbt t ht).2.2.1, hmode_init.1,
      fun hm1 ↦ ⟨(hmode_init.2.1 hm1).1, (hbt t ht).2.2.2.1 hm1⟩, (hbt t ht).2.2.2.2⟩
  refine ⟨(hbt s ⟨hs, le_rfl⟩).1, hres.1, fun t ht ↦ ⟨hres.2 t ht, ?_⟩,
    fun hm0 t ht ↦ hmode0 hm0 (hmode_init.1 hm0).1 (hmode_init.1 hm0).2 t
      (lt_of_lt_of_le (by norm_num) ht.1),
    fun hm1 t ht ↦ ⟨(hmode1 hm1 (hmode_init.2.1 hm1).1 t
        (lt_of_lt_of_le (by norm_num) ht.1)).1,
      (hmode1 hm1 (hmode_init.2.1 hm1).1 t (lt_of_lt_of_le (by norm_num) ht.1)).2,
      (hbt t ht).2.2.2.1 hm1⟩,
    fun hm2 t ht ↦ (hbt t ht).2.2.2.2 hm2⟩
  exact ⟨(hbt t ht).2.2.1 0, (hbt t ht).2.2.1 1, (hbt t ht).2.2.1 2, (hbt t ht).2.2.1 3⟩


end Papers.arxiv_2404_19493

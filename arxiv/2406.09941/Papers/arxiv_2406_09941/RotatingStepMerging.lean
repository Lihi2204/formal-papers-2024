module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Schild, Mario Räth, Klaus Hallatschek,
   Katharina Kormann, "Convergence of Splitting Methods on Rotating Grids for the Magnetized
   Vlasov Equation", arXiv:2406.09941, https://arxiv.org/abs/2406.09941, DOI:
   https://doi.org/10.1137/24m1659327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09941.RotatingSubflows

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Rotating-Frame Trajectory Bounds, FSAL Merging, and Backtracing (`arXiv:2406.09941`)

Establishes interior Grönwall trajectory and integral-expansion bounds on `[t₀, t₀ + h]`, proves
commutativity of 1-D rotating-frame spatial and velocity axis subflows together with FSAL
18-to-15 two-step and `(6N + 9)` multi-step merging, and formalizes the disproof and repair of the
double-negated backtracing integral limits on lines 978–985.

## Main declarations

- `rotTrajBound`, `norm_rotVlasovFlow_sub_self_le`,
  `norm_rotVlasovFlow_fst_sub_posIntegral_le`, `norm_rotStrangMidPos_sub_posIntegral_le`.
- `rotPosAxisSubflow`, `rotPosAxisSubflow_comm`, `rotVelAxisSubflow`, `rotVelAxisSubflow_comm`,
  `rotVelAxisSubflow_comp`, `rotStrang1DStep`, `rotStrang1DStep_eq_rotStrangFlow`,
  `rotStrang1D_two_steps_eq_merged15`, `rotStrang1DIterate`, `rotStrang1DMergedRollout`,
  `rotStrang1DIterate_eq_merged`.
- `paperLiteralRotBacktracePos`, `paperLiteralRotBacktraceVel`,
  `erratum_rotBacktrace_double_neg_disproof`, `repairedRotBacktracePos`,
  `repairedRotBacktraceVel`, `repaired_rotBacktrace_inverts_subflows`.

## Source correspondence

- `Paper.tex` (`arXiv:2406.09941`): Section 3.3
  (`\label{num:equ:VlasovEquationCharacteristicsRotatingFrameIntegralSolutionX}`,
  `\label{num:equ:VlasovEquationCharacteristicsRotatingFrameIntegralSolutionV}`,
  `\label{num:equ:BacktracingRotatingGridX}`, `\label{num:equ:BacktracingRotatingGridVx}`,
  lines 864–875 and 928–985).

## Formalization notes

- Section 3.3, `\label{num:equ:BacktracingRotatingGridX}` and
  `\label{num:equ:BacktracingRotatingGridVx}` (lines 978–985) combine a minus sign with reversed
  integration limits `∫_{t₀+h}^{t₀}`, double-negating to a forward step
  (`erratum_rotBacktrace_double_neg_disproof`); repaired in `repairedRotBacktracePos`,
  `repairedRotBacktraceVel`, and `repaired_rotBacktrace_inverts_subflows`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_09941

/-! ### 3. Local $O(|h|^3)$ residual bounds and global $O(h^2)$ convergence -/

private lemma abs_sub_le_of_mem_uIcc {t₀ h s : ℝ} (hs : s ∈ uIcc t₀ (t₀ + h)) :
    |s - t₀| ≤ |h| := by
  rcases le_total t₀ (t₀ + h) with hle | hge
  · rw [uIcc_of_le hle] at hs
    have h0 : 0 ≤ h := by linarith
    have hs0 : 0 ≤ s - t₀ := by linarith [hs.1]
    rw [abs_of_nonneg hs0, abs_of_nonneg h0]; linarith [hs.2]
  · rw [uIcc_of_ge hge] at hs
    have h0 : h ≤ 0 := by linarith
    have hs0 : s - t₀ ≤ 0 := by linarith [hs.2]
    rw [abs_of_nonpos hs0, abs_of_nonpos h0]; linarith [hs.1]

private lemma half_mem_uIcc {t₀ h : ℝ} : t₀ + h / 2 ∈ uIcc t₀ (t₀ + h) := by
  rcases le_total 0 h with hh | hh
  · rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
  · rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith, by linarith⟩

private lemma uIcc_half_subset {t₀ h : ℝ} : uIcc t₀ (t₀ + h / 2) ⊆ uIcc t₀ (t₀ + h) :=
  uIcc_subset_uIcc left_mem_uIcc half_mem_uIcc

private lemma uIcc_second_half_subset {t₀ h : ℝ} : uIcc (t₀ + h / 2) (t₀ + h) ⊆ uIcc t₀ (t₀ + h) :=
  uIcc_subset_uIcc half_mem_uIcc right_mem_uIcc

private lemma mem_uIcc_of_mem_uIoc {a b s : ℝ} (hs : s ∈ uIoc a b) : s ∈ uIcc a b :=
  uIoc_subset_uIcc hs

private lemma uIcc_sub_subset {t₀ h s : ℝ} (hs : s ∈ uIcc t₀ (t₀ + h)) :
    uIcc t₀ s ⊆ uIcc t₀ (t₀ + h) :=
  uIcc_subset_uIcc left_mem_uIcc hs

private lemma norm_taylor_remainder_fderiv_le
    {E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {K₂ : ℝ≥0} (hEdiff : Differentiable ℝ E) (hEf : LipschitzWith K₂ (fderiv ℝ E))
    (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖E y - E x - fderiv ℝ E x (y - x)‖ ≤ (K₂ : ℝ) * ‖y - x‖ ^ 2 := by
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ E z - E x - fderiv ℝ E x (z - x)
  have hg_deriv : ∀ z ∈ convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))),
      HasFDerivWithinAt g (fderiv ℝ E z - fderiv ℝ E x)
        (convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3)))) z := fun z _ ↦ by
    have h1 := (hEdiff z).hasFDerivAt
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ E x + fderiv ℝ E x (w - x))
        (fderiv ℝ E x) z := by
      have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ w - x)
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) z :=
        (hasFDerivAt_id z).sub_const x
      have hlin := (fderiv ℝ E x).hasFDerivAt.comp z hsub
      have hlin' : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ E x + fderiv ℝ E x (w - x))
          ((fderiv ℝ E x).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) z :=
        hlin.const_add (E x)
      simpa only [ContinuousLinearMap.comp_id] using hlin'
    have heq : g = fun w ↦ E w - (E x + fderiv ℝ E x (w - x)) := by
      funext w; dsimp [g]; abel
    rw [heq]; exact (h1.sub h2).hasFDerivWithinAt
  have hbound : ∀ z ∈ convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))),
      ‖fderiv ℝ E z - fderiv ℝ E x‖ ≤ (K₂ : ℝ) * ‖y - x‖ := fun z hz ↦ by
    have hseg : convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))) = segment ℝ x y :=
      convexHull_pair x y
    rw [hseg, segment_eq_image] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    have hdiff : ‖((1 - θ) • x + θ • y) - x‖ = |θ| * ‖y - x‖ := by
      have hvec : (1 - θ) • x + θ • y - x = θ • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hvec, norm_smul, Real.norm_eq_abs]
    have hlip : ‖fderiv ℝ E ((1 - θ) • x + θ • y) - fderiv ℝ E x‖ ≤
        (K₂ : ℝ) * ‖((1 - θ) • x + θ • y) - x‖ := by
      simpa only [dist_eq_norm] using hEf.dist_le_mul ((1 - θ) • x + θ • y) x
    calc ‖fderiv ℝ E ((1 - θ) • x + θ • y) - fderiv ℝ E x‖
        ≤ (K₂ : ℝ) * (|θ| * ‖y - x‖) := by rwa [hdiff] at hlip
      _ ≤ (K₂ : ℝ) * (1 * ‖y - x‖) := by
          have hθ1 : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hθ1 (norm_nonneg _)) K₂.coe_nonneg
      _ = (K₂ : ℝ) * ‖y - x‖ := by rw [one_mul]
  have hx_mem : x ∈ convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))) :=
    subset_convexHull ℝ {x, y} (Set.mem_insert x {y})
  have hy_mem : y ∈ convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))) :=
    subset_convexHull ℝ {x, y} (Set.mem_insert_of_mem x (Set.mem_singleton y))
  have hmvt := (convex_convexHull ℝ ({x, y} : Set (EuclideanSpace ℝ (Fin 3))))
    |>.norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hbound hx_mem hy_mem
  have hg_x : g x = 0 := by simp [g]
  change ‖g y‖ ≤ (K₂ : ℝ) * ‖y - x‖ ^ 2
  rw [← sub_zero (g y), ← hg_x]
  calc ‖g y - g x‖ ≤ (K₂ : ℝ) * ‖y - x‖ * ‖y - x‖ := hmvt
    _ = (K₂ : ℝ) * ‖y - x‖ ^ 2 := by ring

/-- Explicit uniform trajectory envelope `(‖v‖ + |qm| * (‖E x‖ + KE * M_X) * |h|)` controlling
`(X(s), V(s))` on `uIcc t₀ (t₀ + h)` via Grönwall / trajectory bounds. -/
noncomputable def rotTrajBound (qm : ℝ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (KE : ℝ≥0) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) : ℝ :=
  (‖z.2‖ + |qm| * ‖E z.1‖ * |h|) * Real.exp (max 1 (|qm| * (KE : ℝ)) * |h|)

theorem rotTrajBound_def (qm : ℝ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (KE : ℝ≥0) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    rotTrajBound qm E KE z h =
      (‖z.2‖ + |qm| * ‖E z.1‖ * |h|) * Real.exp (max 1 (|qm| * (KE : ℝ)) * |h|) := rfl

/-- Nonnegativity of `rotTrajBound qm E KE z h`. -/
theorem rotTrajBound_nonneg (qm : ℝ) (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (KE : ℝ≥0) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    0 ≤ rotTrajBound qm E KE z h := by
  rw [rotTrajBound_def]; positivity

/-- Quantitative trajectory increment bounds along `rotVlasovFlow` on `s ∈ uIcc t₀ (t₀ + h)`:
`‖X(s) - x‖ ≤ B * |s - t₀|` and `‖V(s) - v‖ ≤ |qm| * (‖E x‖ + KE * B * |h|) * |s - t₀|`. -/
theorem norm_rotVlasovFlow_sub_self_le (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    {s : ℝ} (hs : s ∈ uIcc t₀ (t₀ + h)) :
    ‖(rotVlasovFlow qm ω E hE s t₀ z).1 - z.1‖ ≤
      rotTrajBound qm E KE z h * |s - t₀| ∧
    ‖(rotVlasovFlow qm ω E hE s t₀ z).2 - z.2‖ ≤
      |qm| * (‖E z.1‖ + (KE : ℝ) * rotTrajBound qm E KE z h * |h|) * |s - t₀| := by
  let a := min t₀ (t₀ + h)
  let b := max t₀ (t₀ + h)
  have ht₀_mem : t₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun r ↦
    ((rotVlasovFlow qm ω E hE r t₀ z).1 - z.1,
     (rotVlasovFlow qm ω E hE r t₀ z).2)
  have hX_cont := continuous_rotVlasovFlow_fst qm ω E hE t₀ z
  have hV_cont := continuous_rotVlasovFlow_snd qm ω E hE t₀ z
  have hu_cont : Continuous u := (hX_cont.sub continuous_const).prodMk hV_cont
  have hu_deriv : ∀ r, HasDerivAt u
      ((cyclotronRotEquiv ω r).symm (rotVlasovFlow qm ω E hE r t₀ z).2,
        cyclotronRotEquiv ω r (qm • E (rotVlasovFlow qm ω E hE r t₀ z).1)) r := fun r ↦ by
    have hd := hasDerivAt_rotVlasovFlow qm ω E hE r t₀ z
    have hf := ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt r hd).sub_const z.1
    have hsnd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).hasFDerivAt.comp_hasDerivAt r hd
    exact hf.prodMk hsnd
  let L : ℝ := max 1 (|qm| * (KE : ℝ))
  let C₀ : ℝ := |qm| * ‖E z.1‖
  have hL_nn : 0 ≤ L := le_trans zero_le_one (le_max_left _ _)
  have hC₀_nn : 0 ≤ C₀ := mul_nonneg (abs_nonneg qm) (norm_nonneg _)
  have hgron_raw := TauCeti.norm_le_gronwallBound_of_norm_deriv_le
    (f := u) (f' := fun r ↦ ((cyclotronRotEquiv ω r).symm (rotVlasovFlow qm ω E hE r t₀ z).2,
      cyclotronRotEquiv ω r (qm • E (rotVlasovFlow qm ω E hE r t₀ z).1)))
    (a := a) (b := b) (t₀ := t₀) (δ := ‖z.2‖) (K := L) (ε := C₀)
    ht₀_mem hu_cont.continuousOn (fun r _ ↦ hu_deriv r)
    (by simp [u, rotVlasovFlow_self, Prod.norm_def])
    (fun r _ ↦ by
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [LinearIsometryEquiv.norm_map]
        calc ‖(rotVlasovFlow qm ω E hE r t₀ z).2‖
            ≤ 1 * ‖u r‖ := by rw [one_mul]; exact le_max_right _ _
          _ ≤ L * ‖u r‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          _ ≤ L * ‖u r‖ + C₀ := le_add_of_nonneg_right hC₀_nn
      · rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
        have hE_split : E (rotVlasovFlow qm ω E hE r t₀ z).1 =
            (E (rotVlasovFlow qm ω E hE r t₀ z).1 - E z.1) + E z.1 := (sub_add_cancel _ _).symm
        have hElip : ‖E (rotVlasovFlow qm ω E hE r t₀ z).1 - E z.1‖ ≤
            (KE : ℝ) * ‖(u r).1‖ := by
          simpa only [dist_eq_norm] using hE.dist_le_mul (rotVlasovFlow qm ω E hE r t₀ z).1 z.1
        calc |qm| * ‖E (rotVlasovFlow qm ω E hE r t₀ z).1‖
            ≤ |qm| * (‖E (rotVlasovFlow qm ω E hE r t₀ z).1 - E z.1‖ + ‖E z.1‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg qm)
              nth_rw 1 [hE_split]; exact norm_add_le _ _
          _ ≤ |qm| * ((KE : ℝ) * ‖(u r).1‖ + ‖E z.1‖) := by gcongr
          _ = (|qm| * (KE : ℝ)) * ‖(u r).1‖ + C₀ := by ring
          _ ≤ L * ‖u r‖ + C₀ := by
              have h1 : (|qm| * (KE : ℝ)) * ‖(u r).1‖ ≤ L * ‖u r‖ :=
                mul_le_mul (le_max_right (1 : ℝ) (|qm| * (KE : ℝ)))
                  (le_max_left ‖(u r).1‖ ‖(u r).2‖) (norm_nonneg _) hL_nn
              linarith)
  have hu_bound : ∀ r ∈ uIcc t₀ (t₀ + h), ‖(rotVlasovFlow qm ω E hE r t₀ z).2‖ ≤
      rotTrajBound qm E KE z h := fun r hr ↦ by
    have hr_ab : r ∈ Icc a b := by simpa [a, b, uIcc] using hr
    have hgr := hgron_raw r hr_ab
    have hgb : gronwallBound ‖z.2‖ L C₀ |r - t₀| ≤ rotTrajBound qm E KE z h := by
      have hdecomp : gronwallBound ‖z.2‖ L C₀ |r - t₀| =
          ‖z.2‖ * Real.exp (L * |r - t₀|) + gronwallBound 0 L C₀ |r - t₀| := by
        have hL_ne : L ≠ 0 := by linarith [le_max_left (1 : ℝ) (|qm| * (KE : ℝ))]
        rw [gronwallBound_of_K_ne_0 hL_ne, gronwallBound_of_K_ne_0 hL_ne]
        ring
      have h0le := TauCeti.gronwallBound_zero_le_mul_exp (K := L) (ε := C₀) (x := |r - t₀|)
        hL_nn hC₀_nn
      have hr_h : |r - t₀| ≤ |h| := abs_sub_le_of_mem_uIcc hr
      have hexp : Real.exp (L * |r - t₀|) ≤ Real.exp (L * |h|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_h hL_nn)
      have h1 : ‖z.2‖ * Real.exp (L * |r - t₀|) + gronwallBound 0 L C₀ |r - t₀| ≤
          (‖z.2‖ + C₀ * |r - t₀|) * Real.exp (L * |r - t₀|) := by
        linarith
      have h2 : ‖z.2‖ + C₀ * |r - t₀| ≤ ‖z.2‖ + C₀ * |h| := by
        have hcr : C₀ * |r - t₀| ≤ C₀ * |h| := mul_le_mul_of_nonneg_left hr_h hC₀_nn
        linarith
      exact hdecomp.symm ▸ h1.trans (mul_le_mul h2 hexp (Real.exp_pos _).le (by positivity))
    exact le_trans (le_max_right ‖(u r).1‖ ‖(u r).2‖) (hgr.trans hgb)
  have hX_bd : ∀ r ∈ uIcc t₀ (t₀ + h),
      ‖(rotVlasovFlow qm ω E hE r t₀ z).1 - z.1‖ ≤ rotTrajBound qm E KE z h * |r - t₀| := by
    intro r hr
    rw [rotVlasovFlow_fst_eq_add_integral, add_sub_cancel_left]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
    rw [LinearIsometryEquiv.norm_map]
    exact hu_bound τ (uIcc_sub_subset hr (mem_uIcc_of_mem_uIoc hτ))
  refine ⟨hX_bd s hs, ?_⟩
  rw [rotVlasovFlow_snd_eq_add_integral, add_sub_cancel_left]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
  rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
  have hτ_mem := uIcc_sub_subset hs (mem_uIcc_of_mem_uIoc hτ)
  have hElip : ‖E (rotVlasovFlow qm ω E hE τ t₀ z).1 - E z.1‖ ≤
      (KE : ℝ) * ‖(rotVlasovFlow qm ω E hE τ t₀ z).1 - z.1‖ := by
    simpa only [dist_eq_norm] using hE.dist_le_mul (rotVlasovFlow qm ω E hE τ t₀ z).1 z.1
  have hE_split : E (rotVlasovFlow qm ω E hE τ t₀ z).1 =
      (E (rotVlasovFlow qm ω E hE τ t₀ z).1 - E z.1) + E z.1 := (sub_add_cancel _ _).symm
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg qm)
  calc ‖E (rotVlasovFlow qm ω E hE τ t₀ z).1‖
      ≤ ‖E (rotVlasovFlow qm ω E hE τ t₀ z).1 - E z.1‖ + ‖E z.1‖ := by
        nth_rw 1 [hE_split]; exact norm_add_le _ _
    _ ≤ (KE : ℝ) * (rotTrajBound qm E KE z h * |τ - t₀|) + ‖E z.1‖ := by
        have h1 : ‖E (rotVlasovFlow qm ω E hE τ t₀ z).1 - E z.1‖ ≤
            (KE : ℝ) * (rotTrajBound qm E KE z h * |τ - t₀|) :=
          hElip.trans (mul_le_mul_of_nonneg_left (hX_bd τ hτ_mem) KE.coe_nonneg)
        linarith
    _ ≤ ‖E z.1‖ + (KE : ℝ) * rotTrajBound qm E KE z h * |h| := by
        have hτh := abs_sub_le_of_mem_uIcc hτ_mem
        have hKB : 0 ≤ (KE : ℝ) * rotTrajBound qm E KE z h :=
          mul_nonneg KE.coe_nonneg (rotTrajBound_nonneg _ _ _ _ _)
        nlinarith

private lemma norm_integral_le_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {a b C : ℝ} (hf : ContinuousOn f (uIcc a b))
    (hbd : ∀ r ∈ uIcc a b, ‖f r‖ ≤ C * |r - a|) :
    ‖∫ r in a..b, f r‖ ≤ (C / 2) * |b - a| ^ 2 := by
  have hint_norm : IntervalIntegrable (fun r ↦ C * |r - a|) volume a b :=
    (continuous_const.mul ((continuous_id.sub continuous_const).abs)).intervalIntegrable a b
  have hsc : ∫ r in a..b, |r - a| = (b - a) * |b - a| / 2 := by
    have hshift := intervalIntegral.integral_comp_sub_right (fun y : ℝ ↦ |y|) a (a := a) (b := b)
    simp only [sub_self] at hshift
    rw [hshift]
    rcases le_total 0 (b - a) with h0 | h0
    · have hc : ∫ y in (0 : ℝ)..(b - a), |y| = ∫ y in (0 : ℝ)..(b - a), y := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_le h0] at hy; exact abs_of_nonneg hy.1
      rw [hc, integral_id, abs_of_nonneg h0]; ring
    · have hc : ∫ y in (0 : ℝ)..(b - a), |y| = ∫ y in (0 : ℝ)..(b - a), (-y) := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [uIcc_of_ge h0] at hy; exact abs_of_nonpos hy.2
      rw [hc, intervalIntegral.integral_neg, integral_id, abs_of_nonpos h0]; ring
  rcases le_total a b with hab | hba
  · have hn : ‖∫ r in a..b, f r‖ ≤ ∫ r in a..b, ‖f r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hnorm_ab : IntervalIntegrable (fun r ↦ ‖f r‖) volume a b :=
      (hf.norm).intervalIntegrable (a := a) (b := b)
    have hmono := intervalIntegral.integral_mono_on hab hnorm_ab hint_norm
      (fun r hr ↦ hbd r (by rwa [uIcc_of_le hab]))
    rw [intervalIntegral.integral_const_mul, hsc, abs_of_nonneg (sub_nonneg.mpr hab)] at hmono
    calc ‖∫ r in a..b, f r‖
        ≤ ∫ r in a..b, ‖f r‖ := hn
      _ ≤ C * ((b - a) * (b - a) / 2) := hmono
      _ = (C / 2) * |b - a| ^ 2 := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring
  · have hsymm_f : ∫ r in a..b, f r = -(∫ r in b..a, f r) := by
      rw [intervalIntegral.integral_symm b a]
    rw [hsymm_f, norm_neg]
    have hn : ‖∫ r in b..a, f r‖ ≤ ∫ r in b..a, ‖f r‖ :=
      intervalIntegral.norm_integral_le_integral_norm hba
    have hnorm_ba : IntervalIntegrable (fun r ↦ ‖f r‖) volume b a :=
      ((hf.norm).intervalIntegrable (a := a) (b := b)).symm
    have hint_ba : IntervalIntegrable (fun r ↦ C * |r - a|) volume b a := hint_norm.symm
    have hmono := intervalIntegral.integral_mono_on hba hnorm_ba
      hint_ba (fun r hr ↦ hbd r (by rwa [uIcc_of_ge hba]))
    rw [intervalIntegral.integral_const_mul] at hmono
    have hsymm_g : ∫ r in b..a, |r - a| = -(∫ r in a..b, |r - a|) := by
      rw [intervalIntegral.integral_symm a b]
    rw [hsymm_g, hsc, abs_of_nonpos (sub_nonpos.mpr hba)] at hmono
    calc ‖∫ r in b..a, f r‖
        ≤ ∫ r in b..a, ‖f r‖ := hn
      _ ≤ C * (-((b - a) * -(b - a) / 2)) := hmono
      _ = (C / 2) * |b - a| ^ 2 := by rw [abs_of_nonpos (sub_nonpos.mpr hba)]; ring

/-- First-order approximation of the rotating-frame position `X(s)`:
`‖(X(s) - x) - ∫_{t₀}^s D_ω(s')⁻¹ v ds'‖ ≤ (|qm|/2) * (‖E x‖ + KE * B * |h|) * |h|^2`. -/
theorem norm_rotVlasovFlow_fst_sub_posIntegral_le (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {KE : ℝ≥0}
    (hE : LipschitzWith KE E) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    {s : ℝ} (hs : s ∈ uIcc t₀ (t₀ + h)) :
    ‖((rotVlasovFlow qm ω E hE s t₀ z).1 - z.1) -
        ∫ s' in t₀..s, (cyclotronRotEquiv ω s').symm z.2‖ ≤
      (|qm| * (‖E z.1‖ + (KE : ℝ) * rotTrajBound qm E KE z h * |h|) / 2) * |h| ^ 2 := by
  rw [rotVlasovFlow_fst_eq_add_integral, add_sub_cancel_left]
  have hV_cont := continuous_rotVlasovFlow_snd qm ω E hE t₀ z
  rw [← intervalIntegral.integral_sub
    ((continuous_rot_symm_curve ω hV_cont).intervalIntegrable t₀ s)
    ((continuous_rot_symm_apply ω z.2).intervalIntegrable t₀ s)]
  let M : ℝ := |qm| * (‖E z.1‖ + (KE : ℝ) * rotTrajBound qm E KE z h * |h|)
  have hcont : Continuous
      (fun r ↦ (cyclotronRotEquiv ω r).symm (rotVlasovFlow qm ω E hE r t₀ z).2 -
        (cyclotronRotEquiv ω r).symm z.2) :=
    (continuous_rot_symm_curve ω hV_cont).sub (continuous_rot_symm_apply ω z.2)
  have hbd := norm_integral_le_linear (C := M) hcont.continuousOn fun r hr ↦ by
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact (norm_rotVlasovFlow_sub_self_le qm ω E hE t₀ h z (uIcc_sub_subset hs hr)).2
  have hs_h : |s - t₀| ≤ |h| := abs_sub_le_of_mem_uIcc hs
  have hsq : |s - t₀| ^ 2 ≤ |h| ^ 2 := by
    nlinarith [abs_nonneg (s - t₀), abs_nonneg h]
  have hM_nn : 0 ≤ M / 2 := by
    have hB := rotTrajBound_nonneg qm E KE z h
    dsimp only [M]; positivity
  exact hbd.trans (mul_le_mul_of_nonneg_left hsq hM_nn)

/-- First-order approximation of the Strang intermediate position `x̄`:
`‖(x̄ - x) - ∫_{t₀}^{t₀+h} D_ω(s')⁻¹ v ds'‖ ≤ (|qm| * ‖E x‖ / 2) * |h|^2`. -/
theorem norm_rotStrangMidPos_sub_posIntegral_le (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ‖(rotStrangMidPos qm ω E t₀ h z - z.1) -
        ∫ s' in t₀..(t₀ + h), (cyclotronRotEquiv ω s').symm z.2‖ ≤
      (|qm| * ‖E z.1‖ / 2) * |h| ^ 2 := by
  rw [rotStrangMidPos_def, add_sub_cancel_left]
  let dv : EuclideanSpace ℝ (Fin 3) :=
    ∫ s' in t₀..(t₀ + h / 2), cyclotronRotEquiv ω s' (qm • E z.1)
  have hdv_bd : ‖dv‖ ≤ |qm| * ‖E z.1‖ * (|h| / 2) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + h / 2)
      (C := |qm| * ‖E z.1‖) (f := fun s' ↦ cyclotronRotEquiv ω s' (qm • E z.1)) fun _ _ ↦ by
        rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
    simpa [dv, abs_div] using hbd
  rw [← intervalIntegral.integral_sub
    ((continuous_rot_symm_apply ω (rotStrangMidVel qm ω E t₀ h z)).intervalIntegrable _ _)
    ((continuous_rot_symm_apply ω z.2).intervalIntegrable _ _)]
  have hdiff_eq : (fun s' ↦ (cyclotronRotEquiv ω s').symm (rotStrangMidVel qm ω E t₀ h z) -
      (cyclotronRotEquiv ω s').symm z.2) = fun s' ↦ (cyclotronRotEquiv ω s').symm dv := by
    funext s'; rw [← map_sub, rotStrangMidVel_def, add_sub_cancel_left]
  rw [hdiff_eq]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + h)
    (C := |qm| * ‖E z.1‖ * (|h| / 2)) (f := fun s' ↦ (cyclotronRotEquiv ω s').symm dv)
    fun _ _ ↦ by rw [LinearIsometryEquiv.norm_map]; exact hdv_bd
  simpa only [add_sub_cancel_left] using hbd.trans_eq (by ring_nf)

/-! ### 4. 1-D axis commutativity, FSAL merging, and backtracing erratum -/

/-- 1-D spatial advection subflow along coordinate axis `i : Fin 3` in the rotating frame. -/
noncomputable def rotPosAxisSubflow (ω : ℝ) (i : Fin 3) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1 + ((∫ s in t₀..t₁, (cyclotronRotEquiv ω s).symm z.2) i) •
      PiLp.single 2 i (1 : ℝ), z.2)

theorem rotPosAxisSubflow_def (ω : ℝ) (i : Fin 3) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotPosAxisSubflow ω i t₁ t₀ z =
      (z.1 + ((∫ s in t₀..t₁, (cyclotronRotEquiv ω s).symm z.2) i) •
        PiLp.single 2 i (1 : ℝ), z.2) := rfl

@[simp, grind =] theorem rotPosAxisSubflow_snd (ω : ℝ) (i : Fin 3) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotPosAxisSubflow ω i t₁ t₀ z).2 = z.2 := rfl

/-- All pairs of 1-D spatial axis subflows commute in the rotating velocity frame. -/
theorem rotPosAxisSubflow_comm (ω : ℝ) (i j : Fin 3) (t₁ t₀ s₁ s₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotPosAxisSubflow ω i t₁ t₀ (rotPosAxisSubflow ω j s₁ s₀ z) =
      rotPosAxisSubflow ω j s₁ s₀ (rotPosAxisSubflow ω i t₁ t₀ z) := by
  ext k <;> simp [rotPosAxisSubflow_def, add_right_comm]

/-- Composing the three 1-D spatial axis subflows over `[t₀, t₁]` recovers `rotPosSubflow`. -/
theorem rotPosAxisSubflow_comp_axes_zyx (ω t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotPosAxisSubflow ω 2 t₁ t₀
        (rotPosAxisSubflow ω 1 t₁ t₀ (rotPosAxisSubflow ω 0 t₁ t₀ z)) =
      rotPosSubflow ω t₁ t₀ z := by
  refine Prod.ext ?_ rfl
  ext k; fin_cases k <;> simp [rotPosAxisSubflow_def, rotPosSubflow_fst, add_assoc]

/-- 1-D velocity advection subflow along coordinate axis `i : Fin 3` in the rotating frame. -/
noncomputable def rotVelAxisSubflow (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (z.1, z.2 + ((∫ s in t₀..t₁, cyclotronRotEquiv ω s (qm • E z.1)) i) •
      PiLp.single 2 i (1 : ℝ))

theorem rotVelAxisSubflow_def (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVelAxisSubflow qm ω E i t₁ t₀ z =
      (z.1, z.2 + ((∫ s in t₀..t₁, cyclotronRotEquiv ω s (qm • E z.1)) i) •
        PiLp.single 2 i (1 : ℝ)) := rfl

@[simp, grind =] theorem rotVelAxisSubflow_fst (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    (rotVelAxisSubflow qm ω E i t₁ t₀ z).1 = z.1 := rfl

/-- All pairs of 1-D velocity axis subflows commute in the rotating velocity frame (in contrast
to the physical frame where `v × B₀` couples `v_x` and `v_y`). -/
theorem rotVelAxisSubflow_comm (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i j : Fin 3)
    (t₁ t₀ s₁ s₀ : ℝ) (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVelAxisSubflow qm ω E i t₁ t₀ (rotVelAxisSubflow qm ω E j s₁ s₀ z) =
      rotVelAxisSubflow qm ω E j s₁ s₀ (rotVelAxisSubflow qm ω E i t₁ t₀ z) := by
  ext k <;> simp [rotVelAxisSubflow_def, add_right_comm]

/-- Adjacent-interval FSAL composition law for 1-D rotating-frame velocity subflows on the same
axis `i`. -/
theorem rotVelAxisSubflow_comp (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (t₂ t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVelAxisSubflow qm ω E i t₂ t₁ (rotVelAxisSubflow qm ω E i t₁ t₀ z) =
      rotVelAxisSubflow qm ω E i t₂ t₀ z := by
  have hc := continuous_rot_apply ω (qm • E z.1)
  refine Prod.ext rfl ?_
  simp only [rotVelAxisSubflow_def, add_assoc, ← add_smul]
  congr 2; rw [← PiLp.add_apply, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable t₀ t₁) (hc.intervalIntegrable t₁ t₂)]

/-- Composing the three 1-D velocity axis subflows over `[t₀, t₁]` recovers `rotVelSubflow`. -/
theorem rotVelAxisSubflow_comp_axes_zyx (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVelAxisSubflow qm ω E 2 t₁ t₀
        (rotVelAxisSubflow qm ω E 1 t₁ t₀ (rotVelAxisSubflow qm ω E 0 t₁ t₀ z)) =
      rotVelSubflow qm ω E t₁ t₀ z := by
  refine Prod.ext rfl ?_
  ext k; fin_cases k <;> simp [rotVelAxisSubflow_def, rotVelSubflow_snd, add_assoc]

/-- Reversed-order 3-axis velocity composition also recovers `rotVelSubflow` by commutativity. -/
theorem rotVelAxisSubflow_comp_axes_xyz (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₁ t₀ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotVelAxisSubflow qm ω E 0 t₁ t₀
        (rotVelAxisSubflow qm ω E 1 t₁ t₀ (rotVelAxisSubflow qm ω E 2 t₁ t₀ z)) =
      rotVelSubflow qm ω E t₁ t₀ z := by
  rw [rotVelAxisSubflow_comm qm ω E 1 2, rotVelAxisSubflow_comm qm ω E 0 2,
    rotVelAxisSubflow_comm qm ω E 0 1]
  exact rotVelAxisSubflow_comp_axes_zyx qm ω E t₁ t₀ z

/-- Full 9-operator 1-D factorized rotating-frame Strang step `rotStrang1DStep` (with `v` axes
applied in `xyz` order on entry and `zyx` order on exit). -/
noncomputable def rotStrang1DStep (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  let z1 := rotVelAxisSubflow qm ω E 0 (t₀ + h / 2) t₀
    (rotVelAxisSubflow qm ω E 1 (t₀ + h / 2) t₀
      (rotVelAxisSubflow qm ω E 2 (t₀ + h / 2) t₀ z))
  let z2 := rotPosAxisSubflow ω 2 (t₀ + h) t₀
    (rotPosAxisSubflow ω 1 (t₀ + h) t₀ (rotPosAxisSubflow ω 0 (t₀ + h) t₀ z1))
  rotVelAxisSubflow qm ω E 2 (t₀ + h) (t₀ + h / 2)
    (rotVelAxisSubflow qm ω E 1 (t₀ + h) (t₀ + h / 2)
      (rotVelAxisSubflow qm ω E 0 (t₀ + h) (t₀ + h / 2) z2))

/-- Equivalence between the 9-stage 1-D directional rotating-frame Strang step `rotStrang1DStep`
and the 3-D Strang subflow composition `rotStrangFlow`. -/
theorem rotStrang1DStep_eq_rotStrangFlow (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrang1DStep qm ω E t₀ h z = rotStrangFlow qm ω E t₀ h z := by
  dsimp only [rotStrang1DStep]
  rw [rotVelAxisSubflow_comp_axes_xyz, rotPosAxisSubflow_comp_axes_zyx,
    rotVelAxisSubflow_comp_axes_zyx, rotStrangFlow_def]

/-- **Exact 2-step 15-operator FSAL identity (lines 945–950)**: two successive 9-operator 1-D
rotating-frame Strang steps collapse identically into 15 1-D axis operations by velocity-axis
commutativity and adjacent-interval merging. -/
theorem rotStrang1D_two_steps_eq_merged15 (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrang1DStep qm ω E (t₀ + h) h (rotStrang1DStep qm ω E t₀ h z) =
      let a1 := rotVelAxisSubflow qm ω E 0 (t₀ + h / 2) t₀
        (rotVelAxisSubflow qm ω E 1 (t₀ + h / 2) t₀
          (rotVelAxisSubflow qm ω E 2 (t₀ + h / 2) t₀ z))
      let a2 := rotPosAxisSubflow ω 2 (t₀ + h) t₀
        (rotPosAxisSubflow ω 1 (t₀ + h) t₀ (rotPosAxisSubflow ω 0 (t₀ + h) t₀ a1))
      let a3 := rotVelAxisSubflow qm ω E 2 (t₀ + 3 * h / 2) (t₀ + h / 2)
        (rotVelAxisSubflow qm ω E 1 (t₀ + 3 * h / 2) (t₀ + h / 2)
          (rotVelAxisSubflow qm ω E 0 (t₀ + 3 * h / 2) (t₀ + h / 2) a2))
      let a4 := rotPosAxisSubflow ω 2 (t₀ + 2 * h) (t₀ + h)
        (rotPosAxisSubflow ω 1 (t₀ + 2 * h) (t₀ + h)
          (rotPosAxisSubflow ω 0 (t₀ + 2 * h) (t₀ + h) a3))
      rotVelAxisSubflow qm ω E 2 (t₀ + 2 * h) (t₀ + 3 * h / 2)
        (rotVelAxisSubflow qm ω E 1 (t₀ + 2 * h) (t₀ + 3 * h / 2)
          (rotVelAxisSubflow qm ω E 0 (t₀ + 2 * h) (t₀ + 3 * h / 2) a4)) := by
  simp only [rotStrang1DStep_eq_rotStrangFlow, rotVelAxisSubflow_comp_axes_xyz,
    rotPosAxisSubflow_comp_axes_zyx, rotVelAxisSubflow_comp_axes_zyx, rotStrangFlow_def]
  have heq1 : t₀ + h + h / 2 = t₀ + 3 * h / 2 := by ring
  have heq2 : t₀ + h + h = t₀ + 2 * h := by ring
  rw [heq1, heq2, rotVelSubflow_comp]

/-- `n`-step unmerged 1-D rollout of `rotStrang1DStep` (`9 * n` axis operations). -/
noncomputable def rotStrang1DIterate (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ) :
    ℕ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  | 0, z => z
  | n + 1, z => rotStrang1DStep qm ω E (t₀ + n * h) h (rotStrang1DIterate qm ω E t₀ h n z)

/-- Internal `(N + 1)`-step FSAL-merged advection core preceding the final velocity half-step. -/
noncomputable def rotStrang1DMergedBody (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ) :
    ℕ → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)
  | 0, z =>
      rotPosAxisSubflow ω 2 (t₀ + h) t₀
        (rotPosAxisSubflow ω 1 (t₀ + h) t₀
          (rotPosAxisSubflow ω 0 (t₀ + h) t₀
            (rotVelAxisSubflow qm ω E 0 (t₀ + h / 2) t₀
              (rotVelAxisSubflow qm ω E 1 (t₀ + h / 2) t₀
                (rotVelAxisSubflow qm ω E 2 (t₀ + h / 2) t₀ z)))))
  | k + 1, z =>
      let prev := rotStrang1DMergedBody qm ω E t₀ h k z
      let midV := rotVelAxisSubflow qm ω E 2 (t₀ + (k + 1 : ℕ) * h + h / 2)
        (t₀ + k * h + h / 2)
        (rotVelAxisSubflow qm ω E 1 (t₀ + (k + 1 : ℕ) * h + h / 2) (t₀ + k * h + h / 2)
          (rotVelAxisSubflow qm ω E 0 (t₀ + (k + 1 : ℕ) * h + h / 2) (t₀ + k * h + h / 2) prev))
      rotPosAxisSubflow ω 2 (t₀ + (k + 2 : ℕ) * h) (t₀ + (k + 1 : ℕ) * h)
        (rotPosAxisSubflow ω 1 (t₀ + (k + 2 : ℕ) * h) (t₀ + (k + 1 : ℕ) * h)
          (rotPosAxisSubflow ω 0 (t₀ + (k + 2 : ℕ) * h) (t₀ + (k + 1 : ℕ) * h) midV))

/-- `(N + 1)`-step FSAL-merged rollout reducing `9 * (N + 1)` 1-D operations to `6 * N + 9`. -/
noncomputable def rotStrang1DMergedRollout (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ) (N : ℕ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  let body := rotStrang1DMergedBody qm ω E t₀ h N z
  rotVelAxisSubflow qm ω E 2 (t₀ + (N + 1 : ℕ) * h) (t₀ + N * h + h / 2)
    (rotVelAxisSubflow qm ω E 1 (t₀ + (N + 1 : ℕ) * h) (t₀ + N * h + h / 2)
      (rotVelAxisSubflow qm ω E 0 (t₀ + (N + 1 : ℕ) * h) (t₀ + N * h + h / 2) body))

/-- Exact `(N + 1)`-step FSAL merging equivalence: `rotStrang1DIterate` (`9 * (N + 1)` 1-D
operations) equals `rotStrang1DMergedRollout` (`6 * N + 9` 1-D operations). -/
theorem rotStrang1DIterate_eq_merged (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ) (N : ℕ)
    (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    rotStrang1DIterate qm ω E t₀ h (N + 1) z =
      rotStrang1DMergedRollout qm ω E t₀ h N z := by
  induction N with
  | zero =>
    simp [rotStrang1DIterate, rotStrang1DMergedRollout, rotStrang1DMergedBody,
      rotStrang1DStep_eq_rotStrangFlow, rotVelAxisSubflow_comp_axes_xyz,
      rotPosAxisSubflow_comp_axes_zyx, rotVelAxisSubflow_comp_axes_zyx, rotStrangFlow_def]
  | succ k ih =>
    change rotStrang1DStep qm ω E (t₀ + (k + 1 : ℕ) * h) h
        (rotStrang1DIterate qm ω E t₀ h (k + 1) z) = _
    rw [ih]
    simp only [rotStrang1DMergedRollout, rotStrang1DMergedBody,
      rotStrang1DStep_eq_rotStrangFlow, rotPosAxisSubflow_comp_axes_zyx,
      rotVelAxisSubflow_comp_axes_zyx, rotStrangFlow_def]
    rw [rotVelSubflow_comp]
    have h1 : t₀ + (k + 1 : ℕ) * h + h = t₀ + (k + 2 : ℕ) * h := by push_cast; ring
    rw [h1]

/-- Candidate rotating-grid position backtracing map `x - ∫_{t₀ + h}^{t₀} D_ω(t)⁻¹ v dt` with
both a leading minus sign and reversed integration limits. -/
noncomputable def paperLiteralRotBacktracePos (ω t₀ h : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x - ∫ t in (t₀ + h)..t₀, (cyclotronRotEquiv ω t).symm v

/-- Candidate rotating-grid velocity backtracing map `v - ∫_{t₀ + h}^{t₀} D_ω(t) (qm • E(x)) dt`
with both a leading minus sign and reversed integration limits. -/
noncomputable def paperLiteralRotBacktraceVel (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v - ∫ t in (t₀ + h)..t₀, cyclotronRotEquiv ω t (qm • E x)

/-- Repaired exact backtracing position formula `x + ∫_{t₀+h}^{t₀} D_ω(t)⁻¹ v dt`. -/
noncomputable def repairedRotBacktracePos (ω t₀ h : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x + ∫ t in (t₀ + h)..t₀, (cyclotronRotEquiv ω t).symm v

/-- Repaired exact backtracing velocity formula `v + ∫_{t₀+h}^{t₀} D_ω(t) (qm • E(x)) dt`. -/
noncomputable def repairedRotBacktraceVel (qm ω : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t₀ h : ℝ)
    (x v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  v + ∫ t in (t₀ + h)..t₀, cyclotronRotEquiv ω t (qm • E x)

/-- Double-negated integration limits in `paperLiteralRotBacktracePos` and
`paperLiteralRotBacktraceVel` advance forward rather than backward and fail to invert
`rotPosSubflow` and `rotVelSubflow` at the magnetized parameters `qm = 1, ω = 1, t₀ = 0, h = π/2`
(giving coordinate `2 ≠ 0` along the $x$- and $v_x$-axes). -/
theorem erratum_rotBacktrace_double_neg_disproof :
    let v := euclidVec3 1 0 0
    let E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun _ ↦ euclidVec3 1 0 0
    rotPosSubflow 1 (Real.pi / 2) 0 (paperLiteralRotBacktracePos 1 0 (Real.pi / 2) 0 v, v) ≠
      (0, v) ∧
    rotVelSubflow 1 1 E (Real.pi / 2) 0
      (0, paperLiteralRotBacktraceVel 1 1 E 0 (Real.pi / 2) 0 0) ≠ (0, 0) := by
  intro v E
  have hcos_int : ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t = 1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ Real.hasDerivAt_sin t) (Real.continuous_cos.intervalIntegrable 0 (Real.pi / 2))
    rw [hftc, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have hcoord : ∀ (f : ℝ → EuclideanSpace ℝ (Fin 3)) (i : Fin 3),
      Continuous f → (∫ t in (0 : ℝ)..(Real.pi / 2), f t) i =
        ∫ t in (0 : ℝ)..(Real.pi / 2), f t i := fun f i hf ↦ by
    let p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
    exact (p.intervalIntegral_comp_comm (hf.intervalIntegrable 0 (Real.pi / 2))).symm
  constructor
  · intro hEq
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.1 0) hEq
    simp only [rotPosSubflow_fst, paperLiteralRotBacktracePos, zero_add] at h1
    rw [intervalIntegral.integral_symm 0 (Real.pi / 2), sub_neg_eq_add, zero_add,
      PiLp.add_apply] at h1
    have hcont : Continuous (fun t : ℝ ↦ (cyclotronRotEquiv 1 t).symm v) :=
      continuous_rot_symm_apply 1 v
    rw [hcoord _ 0 hcont] at h1
    have hfun : (fun t : ℝ ↦ ((cyclotronRotEquiv 1 t).symm v) 0) = Real.cos := by
      funext t; simp [cyclotronRotEquiv_symm, v]
    rw [hfun, hcos_int] at h1
    norm_num at h1
  · intro hEq
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ p.2 0) hEq
    simp only [rotVelSubflow_snd, paperLiteralRotBacktraceVel, zero_add] at h1
    rw [intervalIntegral.integral_symm 0 (Real.pi / 2), sub_neg_eq_add, zero_add,
      PiLp.add_apply] at h1
    have hcont : Continuous (fun t : ℝ ↦ cyclotronRotEquiv 1 t ((1 : ℝ) • E 0)) :=
      continuous_rot_apply 1 ((1 : ℝ) • E 0)
    rw [hcoord _ 0 hcont] at h1
    have hfun : (fun t : ℝ ↦ (cyclotronRotEquiv 1 t ((1 : ℝ) • E 0)) 0) = Real.cos := by
      funext t; simp [E]
    rw [hfun, hcos_int] at h1
    norm_num at h1

/-- The backward-characteristic maps `repairedRotBacktracePos` and `repairedRotBacktraceVel`
invert `rotPosSubflow` and `rotVelSubflow` identically over `[t₀, t₀ + h]`. -/
theorem repaired_rotBacktrace_inverts_subflows (qm ω t₀ h : ℝ)
    (E : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x v : EuclideanSpace ℝ (Fin 3)) :
    rotPosSubflow ω (t₀ + h) t₀ (repairedRotBacktracePos ω t₀ h x v, v) = (x, v) ∧
    rotVelSubflow qm ω E (t₀ + h) t₀ (x, repairedRotBacktraceVel qm ω E t₀ h x v) = (x, v) := by
  refine ⟨Prod.ext ?_ rfl, Prod.ext rfl ?_⟩
  · simp only [rotPosSubflow_fst, repairedRotBacktracePos, add_assoc]
    rw [intervalIntegral.integral_symm t₀ (t₀ + h), neg_add_cancel, add_zero]
  · simp only [rotVelSubflow_snd, repairedRotBacktraceVel, add_assoc]
    rw [intervalIntegral.integral_symm t₀ (t₀ + h), neg_add_cancel, add_zero]

end Papers.arxiv_2406_09941

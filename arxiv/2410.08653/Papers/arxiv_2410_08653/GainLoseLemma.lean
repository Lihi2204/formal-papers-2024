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

public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.ConstrainedDynamics
public import Papers.arxiv_2410_08653.ParametricODEExpansion
public import Papers.arxiv_2410_08653.CylinderTransform
public import Papers.arxiv_2410_08653.LevelBandGeometry

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Energy Gain and Loss Lemma

Main declarations: `gain_lose_lemma` (`main.tex:1383–1499`, `arXiv:2410.08653v1`).
Standard axioms; source discrepancies: None.
-/

public section
namespace Papers.arxiv_2410_08653

open Filter Function Metric Set
open Real (two_pi_pos)
open scoped ContDiff Manifold Topology

local instance instGLTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local notation "π" => Real.pi

private lemma mvt_time_bounds {J : Set ℝ} {r θ : ℝ → ℝ} {f_r f_θ : ℝ → ℝ → ℝ → ℝ} {I ε₁ M_r M_θ : ℝ}
    (hrd : ∀ t ∈ J, HasDerivAt r (f_r (r t) (θ t) I) t) (hθd : ∀ t ∈ J, HasDerivAt θ (f_θ (r t)
    (θ t) I) t) (hbd : ∀ t ∈ J, ε₁ ≤ f_θ (r t) (θ t) I ∧ |f_θ (r t) (θ t) I| ≤ M_θ ∧ |f_r (r t) (θ
    t) I| ≤ M_r * |I|) {a b : ℝ} (hab : a ≤ b) (hs : Icc a b ⊆ J) : ε₁ * (b - a) ≤ θ b - θ a ∧
    |θ b - θ a| ≤ M_θ * (b - a) ∧ |r b - r a| ≤ M_r * |I| * (b - a) :=
  let hn (f f' : ℝ → ℝ) C (hd : ∀ u ∈ Icc a b, HasDerivAt f (f' u) u) (hb : ∀ u ∈ Icc a b,
      |f' u| ≤ C) : |f b - f a| ≤ C * (b - a) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
      Convex.norm_image_sub_le_of_norm_deriv_le (fun u hu ↦ (hd u hu).differentiableAt) (fun u hu
        ↦ (hd u hu).deriv ▸ Real.norm_eq_abs _ ▸ hb u hu) (convex_Icc a b) ⟨le_rfl, hab⟩
        ⟨hab, le_rfl⟩
  ⟨(convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (fun u hu ↦ (hθd u
    (hs hu)).continuousAt.continuousWithinAt) (fun u hu ↦ (hθd u (hs (interior_subset
    hu))).differentiableAt.differentiableWithinAt) (fun u hu ↦ (hθd u (hs (interior_subset
    hu))).deriv ▸ (hbd u (hs (interior_subset hu))).1) a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab,
    hn θ _ M_θ (fun u hu ↦ hθd u (hs hu)) (fun u hu ↦ (hbd u (hs hu)).2.1),
    hn r _ (M_r * |I|) (fun u hu ↦ hrd u (hs hu)) (fun u hu ↦ (hbd u (hs hu)).2.2)⟩

private lemma reparam_inv_ode {J : Set ℝ} (hJo : IsOpen J) (hJd : J.OrdConnected) {r θ : ℝ → ℝ}
    {f_r f_θ g : ℝ → ℝ → ℝ → ℝ} {I : ℝ} (hg : ∀ t ∈ J, g (r t) (θ t) I = f_r (r t) (θ t) I /
    f_θ (r t) (θ t) I) (hrd : ∀ t ∈ J, HasDerivAt r (f_r (r t) (θ t) I) t) (hθd : ∀ t ∈ J,
    HasDerivAt θ (f_θ (r t) (θ t) I) t) (hθp : ∀ t ∈ J, 0 < f_θ (r t) (θ t) I) : StrictMonoOn θ J ∧
    (∀ t ∈ J, invFunOn θ J (θ t) = t) ∧ ∀ {t₀ t₁ : ℝ}, t₀ ∈ J → t₁ ∈ J → t₀ ≤ t₁ →
    let rH := r ∘ invFunOn θ J
    rH (θ t₀) = r t₀ ∧ rH (θ t₁) = r t₁ ∧ (∀ y ∈ Icc (θ t₀) (θ t₁), invFunOn θ J y ∈ Icc t₀ t₁) ∧
    (∀ y ∈ Icc (θ t₀) (θ t₁), HasDerivWithinAt rH (g (rH y) y I) (Icc (θ t₀) (θ t₁)) y) := by
  have hθm : StrictMonoOn θ J := strictMonoOn_of_deriv_pos hJd.convex (fun t ht ↦ (hθd t
    ht).continuousAt.continuousWithinAt) fun t ht ↦ (hθd t (interior_subset ht)).deriv ▸ hθp t
    (interior_subset ht)
  set τ : ℝ → ℝ := invFunOn θ J
  have hτ_θ t (ht : t ∈ J) : τ (θ t) = t :=
    hθm.injOn (invFunOn_mem ⟨t, ht, rfl⟩) ht (invFunOn_eq ⟨t, ht, rfl⟩)
  refine ⟨hθm, hτ_θ, fun {t₀ t₁} ht₀ ht₁ ht₀₁ ↦ ?_⟩
  have hIJ := hJd.out ht₀ ht₁
  have him y (hy : y ∈ Icc (θ t₀) (θ t₁)) := intermediate_value_Icc ht₀₁
    (fun t ht ↦ (hθd t (hIJ ht)).continuousAt.continuousWithinAt) hy
  have hτ_hd y (hy : y ∈ θ '' J) : HasDerivAt (r ∘ τ) (g (r (τ y)) y I) y := by
    set t := τ y
    have htJ := invFunOn_mem hy
    have hθt := invFunOn_eq hy
    obtain ⟨δ, hδ, hball⟩ := isOpen_iff.mp hJo t htJ
    have hloc δ' (hδ' : 0 < δ') (_ : δ' ≤ δ / 2) : Ioo (θ (t - δ')) (θ (t + δ')) ∈ 𝓝 y ∧ ∀ y' ∈
        Ioo (θ (t - δ')) (θ (t + δ')), τ y' ∈ Ioo (t - δ') (t + δ') ∧ θ (τ y') = y' := by
      have hs : Icc (t - δ') (t + δ') ⊆ J := fun s h ↦ hball <| by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [h.1, h.2]
      refine ⟨Ioo_mem_nhds ((hθm (hs ⟨by linarith, by linarith⟩) htJ (by linarith)).trans_eq hθt)
        (hθt ▸ hθm htJ (hs ⟨by linarith, by linarith⟩) (by linarith)), fun y' hy' ↦ ?_⟩
      obtain ⟨s, h, rfl⟩ := intermediate_value_Ioo (by linarith : t - δ' ≤ t + δ')
        (fun s h ↦ (hθd s (hs h)).continuousAt.continuousWithinAt) hy'
      rw [hτ_θ s (hs (Ioo_subset_Icc_self h))]; exact ⟨h, rfl⟩
    have hτ_c : ContinuousAt τ y := continuousAt_iff.mpr fun ε hε ↦ by
      obtain ⟨hn, hm⟩ := hloc (min (δ / 2) (ε / 2)) (by positivity) (min_le_left _ _)
      obtain ⟨η, hη, hηs⟩ := Metric.mem_nhds_iff.mp hn
      refine ⟨η, hη, fun {y'} hy' ↦ Real.dist_eq _ _ ▸ abs_lt.mpr ⟨?_, ?_⟩⟩ <;>
        linarith [(hm y' (hηs hy')).1.1, (hm y' (hηs hy')).1.2, min_le_right (δ / 2) (ε / 2)]
    have hτ_d := (hloc (δ / 2) (half_pos hδ) le_rfl).elim fun hn hm ↦
      HasDerivAt.of_local_left_inverse hτ_c (hθd t htJ) (hθp t htJ).ne'
        (eventually_of_mem hn fun y' hy' ↦ (hm y' hy').2)
    exact ((hrd t htJ).comp y hτ_d).congr_deriv (by rw [← hθt, hg t htJ, div_eq_mul_inv])
  exact ⟨congrArg r (hτ_θ t₀ ht₀), congrArg r (hτ_θ t₁ ht₁), fun y hy ↦ (him y hy).elim
    fun t ⟨ht, he⟩ ↦ he ▸ (hτ_θ t (hIJ ht)).symm ▸ ht, fun y hy ↦ (him y hy).elim
    fun t ⟨ht, he⟩ ↦ (hτ_hd y ⟨t, hIJ ht, he⟩).hasDerivWithinAt⟩

private lemma exit_time_of_trap {J : Set ℝ} (hJd : J.OrdConnected) (h0J : 0 ∈ J) {r : ℝ → ℝ}
    (hrc : ∀ t ∈ J, ContinuousAt r t) {a b : ℝ} (h0i : r 0 ∈ Icc a b) (hno : ¬ (∀ t ∈ J ∩ Ici 0,
    r t ∈ Icc a b)) : ∃ tB : ℝ, 0 ≤ tB ∧ Icc 0 tB ⊆ J ∧ (∀ t ∈ Icc 0 tB, r t ∈ Icc a b) ∧
    (r tB = a ∨ r tB = b) := by
  by_cases h0 : r 0 = a ∨ r 0 = b
  · exact ⟨0, le_rfl, fun _ ht ↦ (le_antisymm ht.2 ht.1).symm ▸ h0J, fun _ ht ↦
      (le_antisymm ht.2 ht.1).symm ▸ h0i, h0⟩
  obtain ⟨te, hte, ho⟩ : ∃ te ∈ J ∩ Ici 0, r te ≤ a ∨ b ≤ r te := by
    by_contra h; push Not at h; exact hno fun t ht ↦ ⟨(h t ht).1.le, (h t ht).2.le⟩
  have hIe : Icc 0 te ⊆ J := hJd.out h0J hte.1
  let S := {t ∈ Icc 0 te | r t ≤ a ∨ b ≤ r t}
  have hm' : sInf S ∈ S := (ContinuousOn.preimage_isClosed_of_isClosed (fun t ht ↦ (hrc t
    (hIe ht)).continuousWithinAt) isClosed_Icc (isClosed_Iic.union isClosed_Ici)).csInf_mem
    ⟨te, ⟨hte.2, le_rfl⟩, ho⟩ ⟨0, fun _ hx ↦ hx.1.1⟩
  set tB := sInf S
  have hp : 0 < tB := lt_of_le_of_ne hm'.1.1 fun h0' ↦ hm'.2.elim (fun hL ↦ h0 <| Or.inl
    (le_antisymm (h0' ▸ hL) h0i.1)) (fun hR ↦ h0 <| Or.inr (le_antisymm h0i.2 (h0' ▸ hR)))
  have hIJ : Icc 0 tB ⊆ J := fun t ht ↦ hIe ⟨ht.1, ht.2.trans hm'.1.2⟩
  have hIco t (ht : t ∈ Ico 0 tB) : r t ∈ Ioo a b := by
    by_contra hn; simp only [mem_Ioo, not_and, not_lt] at hn
    exact (not_le_of_gt ht.2) (csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨⟨ht.1, ht.2.le.trans hm'.1.2⟩,
      (le_or_gt (r t) a).elim Or.inl fun h ↦ Or.inr (hn h)⟩)
  have hm : r tB ∈ Icc a b := isClosed_Icc.mem_of_tendsto ((hrc tB (hIJ ⟨hp.le,
    le_rfl⟩)).tendsto.mono_left nhdsWithin_le_nhds) (eventually_of_mem (Ioo_mem_nhdsLT hp)
    fun s hs ↦ Ioo_subset_Icc_self (hIco s ⟨hs.1.le, hs.2⟩))
  exact ⟨tB, hp.le, hIJ, fun t ht ↦ ht.2.lt_or_eq.elim (fun hlt ↦ Ioo_subset_Icc_self (hIco t
    ⟨ht.1, hlt⟩)) (fun heq ↦ heq ▸ hm), hm'.2.elim (fun hL ↦ Or.inl (le_antisymm hL hm.1))
    (fun hR ↦ Or.inr (le_antisymm hm.2 hR))⟩

section
variable {P : Acrobot} {qBar : ℝ} {U : TopologicalSpace.Opens TorsoPhase} {rLow rHigh : EReal}
  {n : ℕ∞ω} {T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh}
  {f_r f_θ : ℝ → ℝ → ℝ → ℝ}

private lemma exists_cyl_sec {R₁ R₂ : ℝ} (hR₁₂ : R₁ < R₂) (hn1 : 1 ≤ n) {r₁ r₂ δ₀ : ℝ}
    (hr₁₂ : r₁ < r₂) (hδ₀ : 0 < δ₀) (hER₁₂ : radialEnergy P T r₁ < radialEnergy P T r₂) (hab_sub :
    Icc (r₁ - 2 * δ₀) (r₂ + 2 * δ₀) ⊆ openRadialInterval rLow rHigh) (hEp : ∀ r ∈ Ioo (r₁ - 2 * δ₀)
    (r₂ + 2 * δ₀), 0 < radialEnergy P T r ∧ (R₂ < Rbar P → radialEnergy P T r < Rbar P) ∧ (Rbar P <
    R₁ → Rbar P < radialEnergy P T r)) (hT_dyn : TransformsConstrainedDynamics P qBar U rLow rHigh
    T f_r f_θ) (hf_r0 : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, f_r r θ 0 = 0) (hf_θp : ∀ r ∈
    openRadialInterval rLow rHigh, ∀ θ : ℝ, 0 < f_θ r θ 0) : ∃ C_ω ≥ 0, ∀ Psec, (R₂ < Rbar P ∧
    Psec = poincareOsc P) ∨ (Rbar P < R₁ ∧ Psec = poincareRot P) → StrictMonoOn (radialEnergy P T)
    (Icc (r₁ - 2 * δ₀) (r₂ + 2 * δ₀)) ∧ ∃ θTilde ω_ext : ℝ → ℝ, (∀ r', HasDerivAt θTilde (ω_ext r')
    r') ∧ (∀ r' ∈ Icc (r₁ - δ₀) (r₂ + δ₀), |ω_ext r'| ≤ C_ω) ∧ (∀ r ∈ Icc (r₁ - δ₀ / 2) (r₂ + δ₀ /
    2), ∀ hr : r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, (T.symm ⟨(r, (θ : AddCircle (2 * π))),
    mem_cylinderSet_iff.mpr hr⟩).1 ∈ Psec ↔ ∃ k : ℤ, θ - θTilde r = k * (2 * π)) := by classical
  let E := radialEnergy P T
  let Io := Ioo (r₁ - 2 * δ₀) (r₂ + 2 * δ₀)
  have hEc := contDiffOn_radialEnergy (P := P) hn1 T
  have ho : Io ⊆ _ := hab_sub.trans' Ioo_subset_Icc_self
  have hEa {r} (h : r ∈ Io) := hEc.contDiffAt ((isOpen_openRadialInterval _ _).mem_nhds (ho h))
  have hE_symm {r} (hr : r ∈ openRadialInterval rLow rHigh) :=
    nominalEnergy_symm_eq_radialEnergy hn1 hT_dyn hf_r0 hf_θp hr
  let pt {r} (hr : r ∈ openRadialInterval rLow rHigh) (Θ : AddCircle (2 * π)) :=
    (T.symm ⟨(r, Θ), mem_cylinderSet_iff.mpr hr⟩).1
  have mk_mono (hne : ∀ r ∈ Io, E r ≠ Rbar P) := strictMonoOn_of_contDiffOn_deriv_ne_zero
    (hEc.mono hab_sub) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hr₁₂ hER₁₂ (fun r hr
      ↦ deriv_radialEnergy_ne_zero hn1 hT_dyn hf_r0 hf_θp (ho hr) (hEp r hr).1.ne' (hne r hr))
    ((((hEc.continuousOn_fderiv_of_isOpen (isOpen_openRadialInterval _ _) le_rfl).clm_apply
      continuousOn_const).mono ho).congr fun r _ ↦ by
        dsimp only; rw [fderiv_eq_smul_deriv, smul_eq_mul, one_mul])
  have mk_br (Psec : Set TorsoPhase) (ξ : ℝ → ℝ × ℝ) (S : ℝ → Set TorsoPhase)
      (hEm : StrictMonoOn E (Icc (r₁ - 2 * δ₀) (r₂ + 2 * δ₀))) (hξ : ContDiffOn ℝ 1 ξ Io)
      (hS : ∀ r (hr : r ∈ Io), IsConnected (S r) ∧ S r ⊆ energyLevel P (E r) ∧ (∀ Θ, pt (ho hr)
      Θ ∈ S r) ∧ liftToTorsoPhase (ξ r) ∈ S r ∧ (∀ x ∈ S r, x ∈ Psec ↔ x = liftToTorsoPhase (ξ r)))
      : ∃ C_ω ≥ 0, ∃ θTilde ω_ext : ℝ → ℝ, (∀ r', HasDerivAt θTilde (ω_ext r') r') ∧ (∀ r' ∈ Icc
      (r₁ - δ₀) (r₂ + δ₀), |ω_ext r'| ≤ C_ω) ∧ (∀ r ∈ Icc (r₁ - δ₀ / 2) (r₂ + δ₀ / 2), ∀ hr : r ∈
      openRadialInterval rLow rHigh, ∀ θ : ℝ, pt hr (θ : AddCircle (2 * π)) ∈ Psec ↔ ∃ k : ℤ, θ -
      θTilde r = k * (2 * π)) := by
    obtain ⟨θT, ω_ext, hωc, hθTd, hiff⟩ := exists_lifted_section_angle hn1 T
      (by linarith : r₁ - 2 * δ₀ < r₁ - 3 * δ₀ / 2) (by linarith) (by linarith : r₁ < r₂ + 3 * δ₀ /
      2) (by linarith : r₂ + 3 * δ₀ / 2 < r₂ + 2 * δ₀) hab_sub hξ fun r hr ↦ by
        obtain ⟨hc, hl, hCs, _, _⟩ := hS r hr
        rwa [circleImage_eq_of_isConnected hn1 hT_dyn hf_r0 hf_θp isOpen_Ioo ho
          (hEm.injOn.mono Ioo_subset_Icc_self) hr hc hl (image_subset_iff.mpr fun Θ _ ↦ hCs Θ)]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hωc.continuousOn (s := _))
    exact ⟨max C 0, le_max_right _ _, θT, ω_ext, hθTd, fun r' hr' ↦ (hC r' hr').trans
      (le_max_left _ _), fun r hr _ θ ↦ let hro : r ∈ Io := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      ((hS r hro).2.2.2.2 _ ((hS r hro).2.2.1 _)).trans
        (hiff r ⟨by linarith [hr.1], by linarith [hr.2]⟩ θ)⟩
  by_cases hOsc : R₂ < Rbar P
  · have hEm := mk_mono fun r hr ↦ ((hEp r hr).2.1 hOsc).ne
    have h3 : 0 < 3 * P.m * P.g * P.l := mul_pos (mul_pos (mul_pos (by norm_num) P.hm) P.hg) P.hl
    obtain ⟨C, hC, hres⟩ := mk_br (poincareOsc P) (fun r ↦ (Real.arccos (1 - E r /
        (3 * P.m * P.g * P.l)), 0)) (fun r ↦ energyLevel P (E r)) hEm (fun r hr ↦ by
      have hlt2 : E r / (3 * P.m * P.g * P.l) < 2 :=
        (div_lt_iff₀ h3).mpr (by linarith [(hEp r hr).2.1 hOsc, Rbar_apply P])
      exact (((Real.contDiffAt_arccos (by linarith) (by linarith [div_pos (hEp r hr).1 h3])).comp r
        (contDiffAt_const.sub ((hEa hr).div_const _))).prodMk contDiffAt_const).contDiffWithinAt)
      (fun r hr ↦ by
        obtain ⟨hc, hm', he⟩ := isConnected_energyLevel_osc P (hEp r hr).1 ((hEp r hr).2.1 hOsc)
        exact ⟨hc, Subset.rfl, fun Θ ↦ mem_energyLevel_iff.mpr (hE_symm (ho hr) Θ), hm'.1, he⟩)
    exact ⟨C, hC, fun _ hP ↦ hP.elim (fun ⟨_, he⟩ ↦ ⟨hEm, he ▸ hres⟩) fun ⟨h, _⟩ ↦ by linarith⟩
  · by_cases hRot : Rbar P < R₁
    · have hEm := mk_mono fun r hr ↦ ((hEp r hr).2.2 hRot).ne'
      have hr₁_o : r₁ ∈ Io := ⟨by linarith, by linarith⟩
      have hnep r (hr : r ∈ Io) Θ : (pt (ho hr) Θ).2 ≠ 0 := fun hp0 ↦ by
        have hE := hE_symm (ho hr) Θ
        rw [nominalEnergy_apply, hp0, zero_pow two_ne_zero, zero_div, zero_add] at hE
        nlinarith [mul_pos (mul_pos P.hm P.hg) P.hl, (abs_le.mp (abs_angleCos_le_one
          (pt (ho hr) Θ).1)).1, Rbar_apply P, (hEp r hr).2.2 hRot]
      set σ : ℝ := if 0 < (pt (ho hr₁_o) 0).2 then 1 else -1
      have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
      have hσ_all r (hr : r ∈ Io) Θ : 0 < σ * (pt (ho hr) Θ).2 :=
        (univ_prod_univ ▸ (Subtype.preconnectedSpace isPreconnected_Ioo).isPreconnected_univ.prod
          isConnected_addCircle.isPreconnected).lt_of_ne (by fun_prop) (fun p _ ↦ mul_ne_zero
            (fun h ↦ by simp [h] at hσ_sq) (hnep p.1.1 p.1.2 p.2)) ⟨(⟨r₁, hr₁_o⟩, 0), trivial,
          by rcases lt_or_gt_of_ne (hnep r₁ hr₁_o 0) with h | h <;> dsimp [σ] <;> split_ifs <;>
            nlinarith⟩ (x := (⟨r, hr⟩, Θ)) trivial
      obtain ⟨C, hC, hres⟩ := mk_br (poincareRot P) (fun r ↦ (0, σ * √(10 * P.m * P.l ^ 2 * E r)))
        (fun r ↦ {x | x ∈ energyLevel P (E r) ∧ 0 < σ * x.2}) hEm (fun r hr ↦
          (contDiffAt_const.prodMk (contDiffAt_const.mul (((contDiffAt_const (c := 10 * P.m *
            P.l ^ 2)).mul (hEa hr)).sqrt (mul_pos (mul_pos (mul_pos (by norm_num) P.hm)
              (sq_pos_of_pos P.hl)) (hEp r hr).1).ne'))).contDiffWithinAt) (fun r hr ↦ by
        obtain ⟨hc, hm', he⟩ := isConnected_energyLevel_rot_sign P ((hEp r hr).2.2 hRot) hσ_sq
        exact ⟨hc, fun _ hx ↦ hx.1, fun Θ ↦ ⟨mem_energyLevel_iff.mpr (hE_symm (ho hr) Θ),
          hσ_all r hr Θ⟩, hm'.1, he⟩)
      exact ⟨C, hC, fun _ hP ↦ hP.elim (fun ⟨h, _⟩ ↦ absurd h hOsc) fun ⟨_, he⟩ ↦ ⟨hEm, he ▸ hres⟩⟩
    · exact ⟨0, le_rfl, fun _ hP ↦ hP.elim (fun h ↦ absurd h.1 hOsc) fun h ↦ absurd h.1 hRot⟩

private lemma exists_cyl_setup {R₁ R₂ : ℝ} (hR₁_p : 0 < R₁) (hn : 3 ≤ n) {r₁ r₂ : ℝ}
    (hr₁₂ : r₁ < r₂) (hr₁_m : r₁ ∈ openRadialInterval rLow rHigh) (hr₂_m : r₂ ∈ openRadialInterval
    rLow rHigh) (hER_b : ∀ r ∈ Icc r₁ r₂, radialEnergy P T r ∈ Icc R₁ R₂) (hT_dyn :
    TransformsConstrainedDynamics P qBar U rLow rHigh T f_r f_θ) (hf_r0 : ∀ r ∈ openRadialInterval
    rLow rHigh, ∀ θ : ℝ, f_r r θ 0 = 0) (hf_θp : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, 0 <
    f_θ r θ 0) (hDrift_p : ∀ r ∈ Icc r₁ r₂, 0 < ∫ θ in (0 : ℝ)..(2 * π), deriv (fun I' ↦ f_r r θ
    I' / f_θ r θ I') 0) : ∃ (δ₀ I₀ ε₁ ε₂ M_r M_θ : ℝ) (g : ℝ → ℝ → ℝ → ℝ), 0 < δ₀ ∧ 0 < I₀ ∧ 0 < ε₁
    ∧ 0 < ε₂ ∧ 0 ≤ M_r ∧ Icc (r₁ - 2 * δ₀) (r₂ + 2 * δ₀) ⊆ openRadialInterval rLow rHigh ∧ (∀ r ∈
    openRadialInterval rLow rHigh, ∀ θ I', g r θ I' = f_r r θ I' / f_θ r θ I') ∧ ContDiffOn ℝ 2
    (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2) (Ioo (r₁ - 2 * δ₀) (r₂ + 2 * δ₀) ×ˢ univ ×ˢ Ioo (-I₀)
    I₀) ∧ (∀ r θ I, g r (θ + 2 * π) I = g r θ I) ∧ (∀ r ∈ Ioo (r₁ - 2 * δ₀) (r₂ + 2 * δ₀), ∀ θ, g r
    θ 0 = 0) ∧ (∀ r ∈ Icc (r₁ - δ₀) (r₂ + δ₀), ∀ θ : ℝ, ∀ I ∈ Icc (-I₀) I₀, ε₁ ≤ f_θ r θ I ∧ |f_θ r
    θ I| ≤ M_θ ∧ |f_r r θ I| ≤ M_r * |I|) ∧ (∀ r ∈ Icc (r₁ - δ₀) (r₂ + δ₀), ε₂ ≤ poincareDrift g r)
    ∧ (∀ r ∈ Ioo (r₁ - 2 * δ₀) (r₂ + 2 * δ₀), 0 < radialEnergy P T r ∧ (R₂ < Rbar P → radialEnergy P
    T r < Rbar P) ∧ (Rbar P < R₁ → Rbar P < radialEnergy P T r)) := by classical
  let rI := openRadialInterval rLow rHigh
  obtain ⟨e₁, he₁, hb₁⟩ := isOpen_iff.mp (isOpen_openRadialInterval _ _) r₁ hr₁_m
  obtain ⟨e₂, he₂, hb₂⟩ := isOpen_iff.mp (isOpen_openRadialInterval _ _) r₂ hr₂_m
  set d₀ : ℝ := min e₁ e₂ / 4
  have hd₀ : 0 < d₀ := by positivity
  let Kd := Icc (r₁ - d₀) (r₂ + d₀)
  have hd₀s : Icc (r₁ - 2 * d₀) (r₂ + 2 * d₀) ⊆ rI := (ordConnected_openRadialInterval _ _).out
    (hb₁ <| by rw [mem_ball, Real.dist_eq, abs_lt]; dsimp [d₀]; constructor <;>
      linarith [lt_min he₁ he₂, min_le_left e₁ e₂])
    (hb₂ <| by rw [mem_ball, Real.dist_eq, abs_lt]; dsimp [d₀]; constructor <;>
      linarith [lt_min he₁ he₂, min_le_right e₁ e₂])
  have hd₀_sub : Kd ⊆ rI := hd₀s.trans' (Icc_subset_Icc (by linarith) (by linarith))
  let S_op : Set (ℝ × ℝ × ℝ) := rI ×ˢ univ ×ˢ univ
  have hSo : IsOpen S_op := (isOpen_openRadialInterval _ _).prod (isOpen_univ.prod isOpen_univ)
  let Fr (z : ℝ × ℝ × ℝ) := f_r z.1 z.2.1 z.2.2
  let Fθ (z : ℝ × ℝ × ℝ) := f_θ z.1 z.2.1 z.2.2
  have hFc := contDiffOn_transformedField hn hT_dyn
  have hFr : ContDiffOn ℝ 2 Fr S_op := contDiff_fst.comp_contDiffOn hFc
  have hFθ : ContDiffOn ℝ 2 Fθ S_op := contDiff_snd.comp_contDiffOn hFc
  have hbx {s : Set ℝ} : Kd ×ˢ Icc 0 (2 * π) ×ˢ s ⊆ S_op := fun _ h ↦ ⟨hd₀_sub h.1, ⟨⟩, ⟨⟩⟩
  have hKc {s : Set ℝ} (hs : IsCompact s) : IsCompact (Kd ×ˢ Icc 0 (2 * π) ×ˢ s) :=
    isCompact_Icc.prod (isCompact_Icc.prod hs)
  obtain ⟨pm, hpm_m, hpm⟩ := (hKc isCompact_singleton).exists_isMinOn ⟨(r₁, 0, 0),
    ⟨by linarith, by linarith⟩, ⟨le_rfl, two_pi_pos.le⟩, rfl⟩ (hFθ.continuousOn.mono hbx)
  set ε₁ : ℝ := Fθ pm / 2
  have hε₁ : 0 < ε₁ := by
    dsimp [ε₁, Fθ]; rw [hpm_m.2.2]; exact half_pos (hf_θp pm.1 (hbx hpm_m).1 _)
  obtain ⟨I₀', hI₀', htθ⟩ := (hKc isCompact_singleton).exists_thickening_subset_open
    (hFθ.continuousOn.isOpen_inter_preimage hSo isOpen_Ioi) fun z hz ↦ ⟨hbx hz, by
      change ε₁ < Fθ z; dsimp [ε₁] at hε₁ ⊢; linarith [show Fθ pm ≤ Fθ z from hpm hz]⟩
  have hwrap {r} (hr : r ∈ rI) (θ : ℝ) : ∃ θ' ∈ Ico (0 : ℝ) (2 * π),
      ∀ I', f_r r θ' I' = f_r r θ I' ∧ f_θ r θ' I' = f_θ r θ I' := by
    obtain ⟨θ', hθ', hc⟩ := Periodic.exists_mem_Ico₀ (f := fun x : ℝ ↦ (x : AddCircle (2 * π)))
      (fun _ ↦ by simp) two_pi_pos θ
    have hv := transformsConstrainedDynamics_iff.mp hT_dyn (T.symm ⟨(r, θ),
      mem_cylinderSet_iff.mpr hr⟩)
    refine ⟨θ', hθ', fun I' ↦ Prod.mk.inj ?_⟩
    have h := (hv θ' I' (by rw [T.apply_symm_apply]; exact hc.symm)).symm.trans
      (hv θ I' (by rw [T.apply_symm_apply])); rwa [T.apply_symm_apply] at h
  obtain ⟨Cr, hCr⟩ := (hKc isCompact_Icc).exists_bound_of_continuousOn
    (((hFr.continuousOn_fderiv_of_isOpen hSo (by norm_num)).clm_apply
      (continuousOn_const (c := ((0, 0, 1) : ℝ × ℝ × ℝ)))).mono hbx)
  obtain ⟨Cθ, hCθ⟩ := (hKc isCompact_Icc).exists_bound_of_continuousOn (hFθ.continuousOn.mono hbx)
  set M_r : ℝ := max Cr 0
  set M_θ : ℝ := max Cθ 0
  set I₀ : ℝ := min (1 / 2) (I₀' / 2)
  have hI₀ : 0 < I₀ := lt_min (by norm_num) (half_pos hI₀')
  have hbox r (hr : r ∈ Kd) (θ : ℝ) I (hI : I ∈ Icc (-I₀) I₀) :
      ε₁ ≤ f_θ r θ I ∧ |f_θ r θ I| ≤ M_θ ∧ |f_r r θ I| ≤ M_r * |I| := by
    have hri := hd₀_sub hr
    have hI1 : I ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hI.1, min_le_left (1 / 2) (I₀' / 2)],
      by linarith [hI.2, min_le_left (1 / 2) (I₀' / 2)]⟩
    obtain ⟨θ', hθ', hsame⟩ := hwrap hri θ
    have hFr_d s : HasDerivAt (fun I' ↦ Fr (r, θ', I')) (fderiv ℝ Fr (r, θ', s) (0, 0, 1)) s :=
      ((hFr.contDiffAt (hSo.mem_nhds ⟨hri, ⟨⟩, ⟨⟩⟩)).differentiableAt (by norm_num)).hasFDerivAt
        |>.comp_hasDerivAt s ((hasDerivAt_const s r).prodMk ((hasDerivAt_const s θ').prodMk
        (hasDerivAt_id' s)))
    have hθ_lo := (@htθ (r, θ', I) (mem_thickening_iff.mpr ⟨(r, θ', 0), ⟨hr, ⟨hθ'.1, hθ'.2.le⟩,
      rfl⟩, by simpa [Prod.dist_eq, Real.dist_eq, max_eq_right (abs_nonneg I)] using (abs_le.mpr
        hI).trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hI₀'))⟩)).2
    exact ⟨le_of_lt (by simpa [Fθ, (hsame I).2] using hθ_lo), (hsame I).2 ▸ Real.norm_eq_abs _ ▸
      (hCθ (r, θ', I) ⟨hr, ⟨hθ'.1, hθ'.2.le⟩, hI1⟩).trans (le_max_left _ _), by
      simpa only [Real.norm_eq_abs, Fr, (hsame I).1, (hsame 0).1, hf_r0 r hri θ, sub_zero] using
        Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (-1 : ℝ) 1) (x := 0) (y := I)
          (fun s _ ↦ (hFr_d s).differentiableAt) (fun s hs ↦ (hFr_d s).deriv ▸ (hCr (r, θ', s)
            ⟨hr, ⟨hθ'.1, hθ'.2.le⟩, hs⟩).trans (le_max_left _ _)) (convex_Icc _ _)
          ⟨by norm_num, by norm_num⟩ hI1⟩
  let g : ℝ → ℝ → ℝ → ℝ := fun r θ I ↦ if r ∈ rI then f_r r θ I / f_θ r θ I else 0
  have hgI {r} (hr : r ∈ rI) θ I : g r θ I = f_r r θ I / f_θ r θ I := by simp [g, hr]
  let U₀ := Ioo (r₁ - d₀) (r₂ + d₀) ×ˢ (univ : Set ℝ) ×ˢ Ioo (-I₀) I₀
  have hU₀ : U₀ ⊆ S_op := fun _ hz ↦ ⟨hd₀_sub (Ioo_subset_Icc_self hz.1), ⟨⟩, ⟨⟩⟩
  have hgc : ContDiffOn ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ g z.1 z.2.1 z.2.2) U₀ := ((hFr.mono hU₀).div
    (hFθ.mono hU₀) fun z hz ↦ (lt_of_lt_of_le hε₁ (hbox z.1 ⟨hz.1.1.le, hz.1.2.le⟩ z.2.1 z.2.2
      ⟨hz.2.2.1.le, hz.2.2.2.le⟩).1).ne').congr fun z hz ↦ hgI (hU₀ hz).1 z.2.1 z.2.2
  have hgp r θ I : g r (θ + 2 * π) I = g r θ I := if hr : r ∈ rI then by
    have hp := transformsConstrainedDynamics_periodic hT_dyn hr θ I
    rw [hgI hr, hgI hr, hp.1, hp.2] else by simp [g, hr]
  have hgz r (hr : r ∈ Ioo (r₁ - d₀) (r₂ + d₀)) θ : g r θ 0 = 0 := by
    have hi := hd₀_sub (Ioo_subset_Icc_self hr); rw [hgI hi, hf_r0 r hi θ, zero_div]
  have hdc := poincareDrift_continuousOn (rMin := r₁ - d₀) (rMax := r₂ + d₀) (I₀ := I₀)
    (rA := r₁ - d₀ / 2) (rB := r₂ + d₀ / 2) (δ₀ := d₀ / 4) (by positivity) (by linarith)
    (by linarith) hI₀ hgc hgp hgz
  obtain ⟨r_m, hr_m, hrm_min⟩ := isCompact_Icc.exists_isMinOn ⟨r₁, le_rfl, hr₁₂.le⟩
    (hdc.mono (Icc_subset_Icc (by linarith [hd₀]) (by linarith [hd₀])))
  have hdp : 0 < poincareDrift g r_m := by
    have hrm_i : r_m ∈ rI := hd₀_sub ⟨by linarith [hr_m.1, hd₀], by linarith [hr_m.2, hd₀]⟩
    simpa only [poincareDrift_apply, poincareCoeff_apply, hgI hrm_i] using hDrift_p r_m hr_m
  have hEc' : ContinuousOn (radialEnergy P T) (Ioo (r₁ - d₀ / 2) (r₂ + d₀ / 2)) :=
    (contDiffOn_radialEnergy (P := P) (le_trans (by norm_num) hn) T).continuousOn.mono
      fun r hr ↦ hd₀_sub ⟨by linarith [hr.1, hd₀], by linarith [hr.2, hd₀]⟩
  let B : Set ℝ := Ioi 0 ∩ (if R₂ < Rbar P then Iio (Rbar P) else univ) ∩
    (if Rbar P < R₁ then Ioi (Rbar P) else univ)
  have hB : IsOpen B := (isOpen_Ioi.inter (by split_ifs <;> simp [isOpen_Iio])).inter
    (by split_ifs <;> simp [isOpen_Ioi])
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc (a := r₁) (b := r₂)).exists_thickening_subset_open
    (((hdc.mono Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo (isOpen_Ioi (a :=
      poincareDrift g r_m / 2))).inter (hEc'.isOpen_inter_preimage isOpen_Ioo hB)) fun r hr ↦
    ⟨⟨⟨by linarith [hr.1, hd₀], by linarith [hr.2, hd₀]⟩,
      (half_lt_self hdp).trans_le (hrm_min hr)⟩, ⟨by linarith [hr.1, hd₀],
      by linarith [hr.2, hd₀]⟩, ⟨⟨lt_of_lt_of_le hR₁_p (hER_b r hr).1, by
        split_ifs with h <;> [exact (hER_b r hr).2.trans_lt h; exact ⟨⟩]⟩, by
        split_ifs with h <;> [exact h.trans_le (hER_b r hr).1; exact ⟨⟩]⟩⟩
  set δ₀ : ℝ := min (d₀ / 4) (δ / 4)
  have hδ₀_d₀ : 2 * δ₀ ≤ d₀ := by dsimp [δ₀]; linarith [min_le_left (d₀ / 4) (δ / 4), hd₀]
  have hnear {r} (hr : r ∈ Icc (r₁ - 2 * δ₀) (r₂ + 2 * δ₀)) := hthick <| mem_thickening_iff.mpr
    ⟨min r₂ (max r₁ r), ⟨le_min hr₁₂.le (le_max_left _ _), min_le_left _ _⟩, by
      dsimp [δ₀] at hr ⊢; rw [Real.dist_eq, abs_lt, min_def, max_def]
      split_ifs <;> constructor <;> linarith [hr.1, hr.2, hr₁₂, min_le_right (d₀ / 4) (δ / 4)]⟩
  have hδ₀ : 0 < δ₀ := by positivity
  exact ⟨δ₀, I₀, ε₁, poincareDrift g r_m / 2, M_r, M_θ, g, hδ₀, hI₀, hε₁, half_pos hdp,
    le_max_right _ _, fun r hr ↦ hd₀s ⟨by linarith [hr.1, hδ₀_d₀], by linarith [hr.2, hδ₀_d₀]⟩,
    fun _ hr ↦ hgI hr, hgc.mono (prod_mono (Ioo_subset_Ioo (by linarith) (by linarith))
      Subset.rfl), hgp, fun r hr ↦ hgz r ⟨by linarith [hr.1, hδ₀_d₀], by linarith [hr.2, hδ₀_d₀]⟩,
    fun r hr ↦ hbox r ⟨by linarith [hr.1, hδ₀_d₀], by linarith [hr.2, hδ₀_d₀]⟩,
    fun r hr ↦ (hnear ⟨by linarith [hr.1], by linarith [hr.2]⟩).1.2.le, fun r hr ↦ by
      have hn' := hnear (Ioo_subset_Icc_self hr)
      exact ⟨hn'.2.2.1.1, fun h ↦ by have h2 := hn'.2.2.1.2; split_ifs at h2; exact h2,
        fun h ↦ by have h2 := hn'.2.2.2; split_ifs at h2; exact h2⟩⟩

private lemma cyl_traj_exit (hn : 3 ≤ n) {g : ℝ → ℝ → ℝ → ℝ} (hT_dyn : TransformsConstrainedDynamics
    P qBar U rLow rHigh T f_r f_θ) {r₁ r₂ δ₀ ε₁ ε₂ M_r M_θ κ I : ℝ} (hr₁₂ : r₁ < r₂) (hδ₀ : 0 < δ₀)
    (hε₁ : 0 < ε₁) (hM_r : 0 ≤ M_r) (hκ : 0 < κ) (hI_ne : I ≠ 0) (hIκ : |I| < ε₂ / κ) (hIdr :
    (2 * π * M_r / ε₁) * |I| < δ₀ / 4) (hsub : Icc (r₁ - 2 * δ₀) (r₂ + 2 * δ₀) ⊆ openRadialInterval
    rLow rHigh) (hg : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ I', g r θ I' = f_r r θ I' / f_θ r θ
    I') (hfb : ∀ r ∈ Icc (r₁ - δ₀) (r₂ + δ₀), ∀ θ : ℝ, ε₁ ≤ f_θ r θ I ∧ |f_θ r θ I| ≤ M_θ ∧ |f_r r
    θ I| ≤ M_r * |I|) (hdr : ∀ r ∈ Icc (r₁ - δ₀) (r₂ + δ₀), ε₂ ≤ poincareDrift g r) (hκb : ∀ r₀ ∈
    Icc (r₁ - δ₀ / 2) (r₂ + δ₀ / 2), ∀ θ₀, ∀ rH : ℝ → ℝ, rH θ₀ = r₀ → (∀ θ ∈ Icc θ₀ (θ₀ + 2 * π),
    rH θ ∈ Icc (r₁ - δ₀) (r₂ + δ₀)) → (∀ θ ∈ Icc θ₀ (θ₀ + 2 * π), HasDerivWithinAt rH (g (rH θ) θ
    I) (Icc θ₀ (θ₀ + 2 * π)) θ) → |rH (θ₀ + 2 * π) - r₀ - I * poincareDrift g r₀| ≤ κ * I ^ 2) {x₀
    : U} (hr₀ : (T x₀).1.1 ∈ Icc r₁ r₂) : ∃ (J : Set ℝ) (r θ : ℝ → ℝ) (tBar : ℝ), IsOpen J ∧
    J.OrdConnected ∧ 0 ∈ J ∧ 0 ≤ tBar ∧ Icc 0 tBar ⊆ J ∧ r 0 = (T x₀).1.1 ∧ θ 0 = angleToReal (T
    x₀).1.2 ∧ (∀ t ∈ J, r t ∈ Ioo (r₁ - δ₀) (r₂ + δ₀) ∧ HasDerivAt r (f_r (r t) (θ t) I) t ∧
    HasDerivAt θ (f_θ (r t) (θ t) I) t) ∧ (∀ t ∈ Icc 0 tBar, r t ∈ Icc (r₁ - δ₀ / 2) (r₂ + δ₀ / 2))
    ∧ (0 < I → r tBar = r₂) ∧ (I < 0 → r tBar = r₁) := by
  obtain ⟨J, γ, hJo, hJd, h0J, hγ0, hγ_sol, _, _, hesc⟩ := ODE.exists_maximalSolutionOn_open
    ((isOpen_Ioo (a := r₁ - δ₀) (b := r₂ + δ₀)).prod isOpen_univ) (((contDiffOn_transformedField hn
      hT_dyn).comp (contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_const (c := I)))).contDiffOn
      fun y hy ↦ ⟨hsub ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, ⟨⟩, ⟨⟩⟩).of_le (by norm_num))
    ⟨⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩, ⟨⟩⟩ (x₀ := ((T x₀).1.1, angleToReal (T x₀).1.2))
  let r (t : ℝ) := (γ t).1
  let θ (t : ℝ) := (γ t).2
  let Kb := Icc (r₁ - δ₀ / 2) (r₂ + δ₀ / 2)
  have hri t (ht : t ∈ J) := (hγ_sol t ht).1.1
  have hrd t (ht : t ∈ J) : HasDerivAt r (f_r (r t) (θ t) I) t := (hγ_sol t ht).2.fst
  have hθd t (ht : t ∈ J) : HasDerivAt θ (f_θ (r t) (θ t) I) t := (hγ_sol t ht).2.snd
  have hr0 : r 0 = (T x₀).1.1 := congrArg Prod.fst hγ0
  have hfJ t (ht : t ∈ J) := hfb (r t) (Ioo_subset_Icc_self (hri t ht)) (θ t)
  have hIci (hstay : ∀ t ∈ J ∩ Ici 0, r t ∈ Kb) : Ici 0 ⊆ J := fun t ht ↦ by
    have hunb : ¬ BddAbove J := fun hbdd ↦ by
      have hlub := isLUB_csSup ⟨0, h0J⟩ hbdd
      obtain ⟨ε, hε, hball⟩ := isOpen_iff.mp hJo 0 h0J
      have hbp : 0 < sSup J := lt_of_lt_of_le (half_pos hε) (hlub.1 <| hball <| by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε)
      have hIJ {u} (hu : u ∈ Ico 0 (sSup J)) : u ∈ J :=
        let ⟨_, hs, hus, _⟩ := hlub.exists_between hu.2; hJd.out h0J hs ⟨hu.1, hus.le⟩
      obtain ⟨u, hu, huK⟩ := (Eventually.and (Ioo_mem_nhdsLT hbp) (hesc hbdd (Kb ×ˢ Icc (θ 0 -
        M_θ * sSup J) (θ 0 + M_θ * sSup J)) (isCompact_Icc.prod isCompact_Icc) fun z hz ↦
        ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨⟩⟩)).exists
      have hθl := abs_le.mp (mvt_time_bounds hrd hθd hfJ hu.1.le
        fun v hv ↦ hIJ ⟨hv.1, hv.2.trans_lt hu.2⟩).2.1
      have hM0 : 0 ≤ M_θ := (abs_nonneg _).trans (hfJ 0 h0J).2.1
      exact huK ⟨hstay u ⟨hIJ ⟨hu.1.le, hu.2⟩, hu.1.le⟩, ⟨by nlinarith [hu.2], by nlinarith [hu.2]⟩⟩
    obtain ⟨s, hs, hts⟩ := not_bddAbove_iff.mp hunb t; exact hJd.out h0J hs ⟨ht, hts.le⟩
  obtain ⟨hθm, hτ_θ, hrp⟩ := reparam_inv_ode hJo hJd (fun t ht ↦ hg (r t) (hsub
    ⟨by linarith [(hri t ht).1], by linarith [(hri t ht).2]⟩) (θ t) I) hrd hθd
    fun t ht ↦ lt_of_lt_of_le hε₁ (hfJ t ht).1
  set γ_s : ℝ := |I| * ε₂ - κ * I ^ 2
  have hγ_pos : 0 < γ_s := (mul_pos (abs_pos.mpr hI_ne) (sub_pos.mpr ((lt_div_iff₀'
    hκ).mp hIκ))).trans_eq (by dsimp [γ_s]; rw [← sq_abs I]; ring)
  have hstep {tM : ℝ} (htM : 0 ≤ tM) (hIJ : Icc 0 tM ⊆ J) (hstay : ∀ t ∈ Icc 0 tM, r t ∈ Kb) :
      (Nat.floor ((θ tM - θ 0) / (2 * π)) : ℝ) * γ_s ≤ r₂ - r₁ + δ₀ / 2 ∧
      (0 < I → r₁ - δ₀ / 4 < r tM) ∧ (I < 0 → r tM < r₂ + δ₀ / 4) := by
    set m : ℕ := Nat.floor ((θ tM - θ 0) / (2 * π))
    have hfl_le : (m : ℝ) * (2 * π) ≤ θ tM - θ 0 := (le_div_iff₀ two_pi_pos).mp (Nat.floor_le
      (div_nonneg (sub_nonneg.mpr (hθm.monotoneOn h0J (hIJ ⟨htM, le_rfl⟩) htM)) two_pi_pos.le))
    let sk : ℕ → ℝ := fun k ↦ invFunOn θ J (θ 0 + k * (2 * π))
    have hsp k (hk : k ≤ m) : sk k ∈ Icc 0 tM ∧ θ (sk k) = θ 0 + k * (2 * π) := by
      obtain ⟨t, ht, hθt⟩ := intermediate_value_Icc htM
        (fun t ht ↦ (hθd t (hIJ ht)).continuousAt.continuousWithinAt) (⟨le_add_of_nonneg_right
          (by positivity), by nlinarith [Nat.cast_le (α := ℝ).mpr hk, two_pi_pos]⟩ :
          θ 0 + (k : ℝ) * (2 * π) ∈ Icc (θ 0) (θ tM))
      have hsk : sk k = t := by dsimp only [sk]; rw [← hθt, hτ_θ t (hIJ ht)]
      exact ⟨hsk ▸ ht, hsk ▸ hθt⟩
    have hind k (hk : k ≤ m) :
        (0 < I → r₁ + (k : ℝ) * γ_s ≤ r (sk k)) ∧ (I < 0 → r (sk k) ≤ r₂ - (k : ℝ) * γ_s) := by
      induction k with
      | zero => simpa [sk, hτ_θ 0 h0J] using ⟨fun _ ↦ hr0 ▸ hr₀.1, fun _ ↦ hr0 ▸ hr₀.2⟩
      | succ k ih =>
        obtain ⟨hsk, hθsk⟩ := hsp k (Nat.le_of_succ_le hk)
        obtain ⟨hsk1, hθsk1⟩ := hsp (k + 1) hk
        have hlt : sk k < sk (k + 1) := (hθm.lt_iff_lt (hIJ hsk) (hIJ hsk1)).mp (by
          rw [hθsk, hθsk1]; push_cast; linarith [two_pi_pos])
        obtain ⟨hr0', hr1', hτs, hOf⟩ := hrp (hIJ hsk) (hIJ hsk1) hlt.le
        have hθ_eq : θ (sk (k + 1)) = θ (sk k) + 2 * π := by rw [hθsk, hθsk1]; push_cast; ring
        have hpt : |r (sk (k + 1)) - r (sk k) - I * poincareDrift g (r (sk k))| ≤ κ * I ^ 2 := by
          simpa only [← hθ_eq, hr1'] using hκb (r (sk k)) (hstay _ hsk) (θ (sk k))
            (r ∘ invFunOn θ J) hr0' (fun y hy ↦ let h := hstay _ ⟨hsk.1.trans (hτs y (hθ_eq ▸
              hy)).1, (hτs y (hθ_eq ▸ hy)).2.trans hsk1.2⟩; show r (invFunOn θ J y) ∈ _ from
              ⟨by linarith [h.1, hδ₀], by linarith [h.2, hδ₀]⟩) (hθ_eq ▸ hOf)
        have hB := hdr (r (sk k)) (Ioo_subset_Icc_self (hri (sk k) (hIJ hsk)))
        have hih := ih (Nat.le_of_succ_le hk); dsimp only [γ_s] at hih ⊢
        exact ⟨fun hp ↦ by rw [abs_of_pos hp] at hih ⊢; push_cast; linarith
            [(poincare_advance_step hκ hB hpt ⟨hp, (abs_of_pos hp).ge⟩ hIκ).1, hih.1 hp],
          fun hn ↦ by push_cast; linarith [(poincare_advance_step_neg hκ hB hpt
            ⟨by rw [abs_of_neg hn]; linarith, hn⟩ hIκ).1, hih.2 hn]⟩
    obtain ⟨hsm, hθsm⟩ := hsp m le_rfl
    obtain ⟨hmvt_θ, _, hmvt_r⟩ := mvt_time_bounds hrd hθd hfJ ((hθm.le_iff_le (hIJ hsm)
      (hIJ ⟨htM, le_rfl⟩)).mp (by rw [hθsm]; linarith)) fun u hu ↦ hIJ ⟨hsm.1.trans hu.1, hu.2⟩
    have ht_le : tM - sk m ≤ 2 * π / ε₁ := (le_div_iff₀' hε₁).mpr <| by
      linarith [hmvt_θ, hθsm, (div_lt_iff₀ two_pi_pos).mp (Nat.lt_floor_add_one
        ((θ tM - θ 0) / (2 * π)))]
    have hrt_bd : |r tM - r (sk m)| < δ₀ / 4 := lt_of_le_of_lt
      ((hmvt_r.trans (mul_le_mul_of_nonneg_left ht_le (by positivity))).trans_eq (by ring)) hIdr
    have hm_nn : 0 ≤ (m : ℝ) * γ_s := mul_nonneg (Nat.cast_nonneg m) hγ_pos.le
    exact ⟨(lt_or_gt_of_ne hI_ne).elim (fun h ↦ by linarith [(hind m le_rfl).2 h, (hstay (sk m)
      hsm).1]) (fun h ↦ by linarith [(hind m le_rfl).1 h, (hstay (sk m) hsm).2]), fun h ↦ by
        linarith [(hind m le_rfl).1 h, (abs_lt.mp hrt_bd).1, hm_nn], fun h ↦ by
        linarith [(hind m le_rfl).2 h, (abs_lt.mp hrt_bd).2, hm_nn]⟩
  have hno_trap {a b : ℝ} (ha : r₁ - δ₀ / 2 ≤ a) (hb : b ≤ r₂ + δ₀ / 2) :
      ¬ (∀ t ∈ J ∩ Ici 0, r t ∈ Icc a b) := fun hall ↦ by
    have hIci' := hIci fun t ht ↦ ⟨ha.trans (hall t ht).1, (hall t ht).2.trans hb⟩
    set T_b : ℝ := 2 * π * ((r₂ - r₁ + δ₀ / 2) / γ_s + 2) / ε₁
    have hT_nn : 0 ≤ T_b := by positivity
    have hmvt := (mvt_time_bounds hrd hθd hfJ hT_nn fun t ht ↦ hIci' ht.1).1
    have hεT : ε₁ * T_b = 2 * π * ((r₂ - r₁ + δ₀ / 2) / γ_s + 2) := by
      dsimp [T_b]; field_simp [hε₁.ne']
    have hlt : (r₂ - r₁ + δ₀ / 2) / γ_s + 1 < (Nat.floor ((θ T_b - θ 0) / (2 * π)) : ℝ) + 1 :=
      lt_of_le_of_lt (by linarith [(le_div_iff₀' two_pi_pos).mpr (by linarith : 2 * π * ((r₂ - r₁ +
        δ₀ / 2) / γ_s + 2) ≤ θ T_b - θ 0)]) (Nat.lt_floor_add_one _)
    have h1 := (hstep hT_nn (fun t ht ↦ hIci' ht.1) fun t ht ↦ ⟨ha.trans (hall t
      ⟨hIci' ht.1, ht.1⟩).1, (hall t ⟨hIci' ht.1, ht.1⟩).2.trans hb⟩).1
    nlinarith [div_mul_cancel₀ (r₂ - r₁ + δ₀ / 2) hγ_pos.ne']
  let a := if 0 < I then r₁ - δ₀ / 2 else r₁
  let b := if 0 < I then r₂ else r₂ + δ₀ / 2
  have ha : r₁ - δ₀ / 2 ≤ a := by dsimp [a]; split_ifs <;> linarith
  have hb : b ≤ r₂ + δ₀ / 2 := by dsimp [b]; split_ifs <;> linarith
  obtain ⟨tB, htB, hIB, hSB, hbd⟩ := exit_time_of_trap (a := a) (b := b) hJd h0J
    (fun t ht ↦ (hrd t ht).continuousAt) ⟨by dsimp [a]; split_ifs <;> linarith [hr0 ▸ hr₀.1],
    by dsimp [b]; split_ifs <;> linarith [hr0 ▸ hr₀.2]⟩ (hno_trap ha hb)
  have hSK t (ht : t ∈ Icc 0 tB) : r t ∈ Kb := ⟨ha.trans (hSB t ht).1, (hSB t ht).2.trans hb⟩
  exact ⟨J, r, θ, tB, hJo, hJd, h0J, htB, hIB, hr0, congrArg Prod.snd hγ0,
    fun t ht ↦ ⟨hri t ht, hrd t ht, hθd t ht⟩, hSK,
    fun hp ↦ by rcases hbd with h | h <;> dsimp [a, b] at h <;> split_ifs at h <;>
      linarith [(hstep htB hIB hSK).2.1 hp],
    fun hn ↦ by rcases hbd with h | h <;> dsimp [a, b] at h <;> split_ifs at h <;>
      linarith [(hstep htB hIB hSK).2.2 hn]⟩

end

private lemma cyl_crossings_energy {J : Set ℝ} {xs : ℝ → TorsoPhase} {Psec : Set TorsoPhase}
    {r θ θT ω_fn : ℝ → ℝ} {f_r f_θ g : ℝ → ℝ → ℝ → ℝ} {r₁ r₂ δ₀ ε₁ ε₂ M_r M_θ M₁ κ C_ω I tBar : ℝ}
    (hJo : IsOpen J) (hJd : J.OrdConnected) (hIJ : Icc 0 tBar ⊆ J) (hδ₀ : 0 < δ₀) (hε₁ : 0 < ε₁)
    (hM_r : 0 ≤ M_r) (hC_ω : 0 ≤ C_ω) (hM₁ : 0 < M₁) (hκ : 0 < κ) (hIω : C_ω * M_r * |I| ≤ ε₁ / 2)
    (hκt : |I| < ε₂ / (κ + M₁ * (4 * π * C_ω * M_r / ε₁))) (hg : ∀ t ∈ J, g (r t) (θ t) I = f_r
    (r t) (θ t) I / f_θ (r t) (θ t) I) (ho : ∀ t ∈ J, r t ∈ Ioo (r₁ - δ₀) (r₂ + δ₀) ∧ HasDerivAt r
    (f_r (r t) (θ t) I) t ∧ HasDerivAt θ (f_θ (r t) (θ t) I) t) (hfb : ∀ t ∈ J, ε₁ ≤ f_θ (r t) (θ
    t) I ∧ |f_θ (r t) (θ t) I| ≤ M_θ ∧ |f_r (r t) (θ t) I| ≤ M_r * |I|) (hs : ∀ t ∈ Icc 0 tBar, r
    t ∈ Icc (r₁ - δ₀ / 2) (r₂ + δ₀ / 2)) (hdr : ∀ r' ∈ Icc (r₁ - δ₀) (r₂ + δ₀), ε₂ ≤ poincareDrift g
    r') (hTd : ∀ r', HasDerivAt θT (ω_fn r') r') (hω : ∀ r' ∈ Icc (r₁ - δ₀) (r₂ + δ₀), |ω_fn r'| ≤
    C_ω) (hc : ∀ t ∈ Icc 0 tBar, xs t ∈ Psec ↔ ∃ k : ℤ, θ t - θT (r t) = k * (2 * π)) (hnr : ∀ t₁ ∈
    Icc 0 tBar, ∀ t₂ ∈ Icc 0 tBar, xs t₁ ∈ Psec → xs t₂ ∈ Psec → r t₁ < r t₂ → stateNorm (xs t₁)
    < stateNorm (xs t₂)) (hsb : ∀ {r₀ θ₀ θ₁ C_θ : ℝ} {rOf : ℝ → ℝ}, r₀ ∈ Icc (r₁ - δ₀ / 2) (r₂ + δ₀
    / 2) → θ₀ < θ₁ → rOf θ₀ = r₀ → |θ₁ - (θ₀ + 2 * π)| ≤ C_θ * |I| → (∀ y ∈ Icc θ₀ θ₁, rOf y ∈ Icc
    (r₁ - δ₀ / 2 - δ₀ / 2) (r₂ + δ₀ / 2 + δ₀ / 2)) → (∀ y ∈ Icc θ₀ θ₁, HasDerivWithinAt rOf (g (rOf
    y) y I) (Icc θ₀ θ₁) y) → |rOf θ₁ - r₀ - I * poincareDrift g r₀| ≤ (κ + M₁ * C_θ) * I ^ 2) :
    (0 < I → CrossingsGainEnergy Psec xs tBar) ∧ (I < 0 → CrossingsLoseEnergy Psec xs tBar) := by
  obtain ⟨hθm, _, hrp⟩ := reparam_inv_ode hJo hJd hg (fun t ht ↦ (ho t ht).2.1)
    (fun t ht ↦ (ho t ht).2.2) fun t ht ↦ lt_of_lt_of_le hε₁ (hfb t ht).1
  set C_θ : ℝ := 4 * π * C_ω * M_r / ε₁
  have hκ_tot : 0 < κ + M₁ * C_θ := by positivity
  let ψ := fun t ↦ θ t - θT (r t)
  have hψd t (ht : t ∈ Icc 0 tBar) : HasDerivAt ψ (f_θ (r t) (θ t) I - ω_fn (r t) * f_r (r t)
      (θ t) I) t := (ho t (hIJ ht)).2.2.sub ((hTd (r t)).comp t (ho t (hIJ ht)).2.1)
  have hψg t (ht : t ∈ Icc 0 tBar) :
      ε₁ / 2 ≤ f_θ (r t) (θ t) I - ω_fn (r t) * f_r (r t) (θ t) I := by
    have h1 : |ω_fn (r t) * f_r (r t) (θ t) I| ≤ ε₁ / 2 := by
      rw [abs_mul]; exact ((mul_le_mul (hω _ ⟨by linarith [(hs t ht).1],
        by linarith [(hs t ht).2]⟩) (hfb t (hIJ ht)).2.2 (abs_nonneg _) hC_ω).trans_eq
          (mul_assoc _ _ _).symm).trans hIω
    linarith [(hfb t (hIJ ht)).1, (abs_le.mp h1).2]
  have hψc : ContinuousOn ψ (Icc 0 tBar) := fun t ht ↦ (hψd t ht).continuousAt.continuousWithinAt
  obtain ⟨N, ts, hts_m, hts_mem, hts_r, hts_d⟩ := discrete_crossings_of_lifted_phase (Psec := Psec)
    (x := xs) hψc (strictMonoOn_of_deriv_pos (convex_Icc 0 tBar) hψc fun t ht ↦ (hψd t
      (interior_subset ht)).deriv ▸ lt_of_lt_of_le (half_pos hε₁) (hψg t (interior_subset ht))) hc
  have hsp i (hi : i + 1 < N) : |r (ts ⟨i + 1, hi⟩) - r (ts ⟨i, Nat.lt_of_succ_lt hi⟩) - I *
      poincareDrift g (r (ts ⟨i, Nat.lt_of_succ_lt hi⟩))| ≤ (κ + M₁ * C_θ) * I ^ 2 := by
    set t₀ := ts ⟨i, Nat.lt_of_succ_lt hi⟩
    set t₁ := ts ⟨i + 1, hi⟩
    have ht₀ := hts_mem ⟨i, Nat.lt_of_succ_lt hi⟩
    have ht₁ := hts_mem ⟨i + 1, hi⟩
    have ht₀₁ : t₀ < t₁ := hts_m (by change i < i + 1; omega)
    have hsub : Icc t₀ t₁ ⊆ Icc 0 tBar := Icc_subset_Icc ht₀.1 ht₁.2
    have hmψ := (convex_Icc t₀ t₁).mul_sub_le_image_sub_of_le_deriv (hψc.mono hsub) (fun u hu ↦
      (hψd u (hsub (interior_subset hu))).differentiableAt.differentiableWithinAt) (fun u hu ↦
      (hψd u (hsub (interior_subset hu))).deriv ▸ hψg u (hsub (interior_subset hu))) t₀
      ⟨le_rfl, ht₀₁.le⟩ t₁ ⟨ht₀₁.le, le_rfl⟩ ht₀₁.le
    have ht₁₀ : t₁ - t₀ ≤ 4 * π / ε₁ := (le_div_iff₀' hε₁).mpr (by linarith [hmψ, hts_d i hi])
    have hrd : |r t₁ - r t₀| ≤ M_r * |I| * (4 * π / ε₁) := (mvt_time_bounds (fun t ht ↦
      (ho t ht).2.1) (fun t ht ↦ (ho t ht).2.2) hfb ht₀₁.le fun u hu ↦ hIJ (hsub hu)).2.2.trans
      (mul_le_mul_of_nonneg_left ht₁₀ (by positivity))
    have hTm := Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (r₁ - δ₀) (r₂ + δ₀)) (f := θT)
      (C := C_ω) (x := r t₀) (y := r t₁) (fun r' _ ↦ (hTd r').differentiableAt) (fun r' hr' ↦ by
      rw [(hTd r').deriv, Real.norm_eq_abs]; exact hω r' hr') (convex_Icc _ _)
      ⟨by linarith [(hs t₀ ht₀).1], by linarith [(hs t₀ ht₀).2]⟩
      ⟨by linarith [(hs t₁ ht₁).1], by linarith [(hs t₁ ht₁).2]⟩
    obtain ⟨hrOf0, hrOf1, hτs, hOfd⟩ := hrp (hIJ ht₀) (hIJ ht₁) ht₀₁.le
    have herr : |θ t₁ - (θ t₀ + 2 * π)| ≤ C_θ * |I| := by
      rw [show θ t₁ - (θ t₀ + 2 * π) = θT (r t₁) - θT (r t₀) by
        have := hts_d i hi; dsimp [ψ] at this; linarith]
      exact (hTm.trans (mul_le_mul_of_nonneg_left hrd hC_ω)).trans_eq (by dsimp [C_θ]; ring)
    exact hrOf1 ▸ hsb (hs _ ht₀) (hθm (hIJ ht₀) (hIJ ht₁) ht₀₁) hrOf0 herr (fun y hy ↦
      let h := hs _ (hsub (hτs y hy))
      show r (invFunOn θ J y) ∈ _ from ⟨by linarith [h.1, hδ₀], by linarith [h.2, hδ₀]⟩) hOfd
  have hEm (i j : Fin N) (hij : r (ts i) < r (ts j)) := hnr _ (hts_mem i) _ (hts_mem j)
    (hts_r ▸ mem_range_self i).2 (hts_r ▸ mem_range_self j).2 hij
  have hBk k (hk : k + 1 < N) :=
    hdr _ (Ioo_subset_Icc_self (ho _ (hIJ (hts_mem ⟨k, Nat.lt_of_succ_lt hk⟩))).1)
  exact ⟨fun hp ↦ (crossingsGainEnergy_iff_of_enum hts_m hts_mem hts_r).mpr fun i j hij ↦ hEm i j
      (strictMono_fin_of_lt_succ (f := fun i ↦ r (ts i)) (fun k hk ↦ by linarith
        [(poincare_advance_step hκ_tot (hBk k hk) (hsp k hk) ⟨hp, le_abs_self I⟩ hκt).2.2]) hij),
    fun hn ↦ (crossingsLoseEnergy_iff_of_enum hts_m hts_mem hts_r).mpr fun i j hij ↦ hEm j i
      (strictAnti_fin_of_gt_succ (f := fun i ↦ r (ts i)) (fun k hk ↦ by linarith
        [(poincare_advance_step_neg hκ_tot (hBk k hk) (hsp k hk) ⟨neg_abs_le I, hn⟩ hκt).2.2]) hij)⟩

/-- Cylindrical-coordinate gain/lose theorem: small `I > 0` drives
`energyBand P R₁ R₂` to `energyLevel P R₂` (gaining); `I < 0` to `energyLevel P R₁` (losing). -/
theorem gain_lose_lemma (P : Acrobot) (qBar R₁ R₂ : ℝ) (hR₁_pos : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (U : TopologicalSpace.Opens TorsoPhase) (rLow rHigh : EReal) {n : ℕ∞ω} (hn : 3 ≤ n)
    (T : U ≃ₘ^n⟮𝓘(ℝ).prod 𝓘(ℝ), 𝓘(ℝ).prod 𝓘(ℝ)⟯ cylinderSet rLow rHigh) {s : ℝ → ℝ}
    (hs_mem : ∀ R ∈ Icc R₁ R₂, s R ∈ openRadialInterval rLow rHigh) (hs_mono : MonotoneOn s
    (Icc R₁ R₂)) (hT_level : ∀ R ∈ Icc R₁ R₂, Subtype.val '' (T '' {u : U | (u : TorsoPhase) ∈
    energyLevel P R}) = {v : ℝ × AddCircle (2 * Real.pi) | v ∈ (cylinderSet rLow rHigh : Set _) ∧
    v.1 = s R}) {f_r f_θ : ℝ → ℝ → ℝ → ℝ} (hT_dyn : TransformsConstrainedDynamics P qBar U rLow
    rHigh T f_r f_θ) (hf_r_zero : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, f_r r θ 0 = 0)
    (hf_θ_pos : ∀ r ∈ openRadialInterval rLow rHigh, ∀ θ : ℝ, 0 < f_θ r θ 0) (hDrift_pos : ∀ r ∈
    Icc (s R₁) (s R₂), 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun I' ↦ f_r r θ I' / f_θ r θ
    I') 0) : ∃ IStar > 0, (∀ I ∈ Ioc 0 IStar, ∀ x₀ : U, (x₀ : TorsoPhase) ∈ energyBand P R₁ R₂ → ∃
    tBar ≥ 0, acrobotSol P qBar I x₀.1 tBar ∈ energyLevel P R₂ ∧ (R₂ < Rbar P →
    OscillationGainsEnergy P (acrobotSol P qBar I x₀.1) tBar) ∧ (Rbar P < R₁ →
    RotationGainsEnergy P (acrobotSol P qBar I x₀.1) tBar)) ∧ (∀ I ∈ Ico (-IStar) 0, ∀ x₀ : U,
    (x₀ : TorsoPhase) ∈ energyBand P R₁ R₂ → ∃ tBar ≥ 0, acrobotSol P qBar I x₀.1 tBar ∈
    energyLevel P R₁ ∧ (R₂ < Rbar P → OscillationLosesEnergy P (acrobotSol P qBar I x₀.1) tBar) ∧
    (Rbar P < R₁ → RotationLosesEnergy P (acrobotSol P qBar I x₀.1) tBar)) := by
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  obtain ⟨hrad_s, _, _, hr₁₂, hband, hrad_band⟩ :=
    level_band_properties hR₁₂ hn1 hs_mem hs_mono hT_level hT_dyn hf_r_zero hf_θ_pos
  set r₁ := s R₁
  set r₂ := s R₂
  obtain ⟨δ₀, I₀, ε₁, ε₂, M_r, M_θ, g, hδ₀, hI₀, hε₁, hε₂, hM_r, hsub_int, hg_int, hg_cd, hg_per,
      hg_zero, hf_bd, hdrift_ge, hEp⟩ := exists_cyl_setup hR₁_pos hn hr₁₂
    (hs_mem R₁ ⟨le_rfl, hR₁₂.le⟩) (hs_mem R₂ ⟨hR₁₂.le, le_rfl⟩) (fun r hr ↦ (hrad_band r hr).1)
    hT_dyn hf_r_zero hf_θ_pos hDrift_pos
  obtain ⟨C_ω, hC_ω_nn, hSec⟩ := exists_cyl_sec hR₁₂ hn1 hr₁₂ hδ₀
    (by rw [hrad_s R₁ ⟨le_rfl, hR₁₂.le⟩, hrad_s R₂ ⟨hR₁₂.le, le_rfl⟩]; exact hR₁₂) hsub_int hEp
    hT_dyn hf_r_zero hf_θ_pos
  obtain ⟨I₁, hI₁, hsol⟩ := existsUnique_poincareODE_sol (rMin := r₁ - 2 * δ₀)
    (rMax := r₂ + 2 * δ₀) (rA := r₁ - δ₀ / 2) (rB := r₂ + δ₀ / 2) (δ₀ := δ₀ / 2) (by linarith)
    (half_pos hδ₀) (by linarith) (by linarith) hI₀ hg_cd hg_per hg_zero
  obtain ⟨M₁, hM₁, _, _, κ, hκ, hpert⟩ := poincareODE_taylor_bound_perturbed (rA := r₁ - δ₀ / 2)
    (rB := r₂ + δ₀ / 2) (δ₀ := δ₀ / 2) (by linarith) (half_pos hδ₀) (by linarith) (by linarith)
    hI₀ hI₁ hg_cd hg_per hg_zero
  set C_θ : ℝ := 4 * π * C_ω * M_r / ε₁
  have hκ_tot : 0 < κ + M₁ * C_θ := by positivity
  set IStar : ℝ := min I₁ (min (ε₂ / (2 * (κ + M₁ * C_θ)))
    (min (ε₁ / (2 * (C_ω * M_r + 1))) (δ₀ / (8 * (2 * π * M_r / ε₁ + 1)))))
  have hIS_pos : 0 < IStar := lt_min hI₁.1 (lt_min (div_pos hε₂ (by positivity))
    (lt_min (div_pos hε₁ (by positivity)) (div_pos hδ₀ (by positivity))))
  have hIS_I₁ : IStar ≤ I₁ := min_le_left _ _
  have hκt : IStar < ε₂ / (κ + M₁ * C_θ) := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (div_lt_div_of_pos_left hε₂ hκ_tot (by linarith))
  have hIκ : IStar < ε₂ / κ := hκt.trans_le
    (div_le_div_of_nonneg_left hε₂.le hκ (le_add_of_nonneg_right (by positivity)))
  have hIdr : (2 * π * M_r / ε₁) * IStar < δ₀ / 4 := by
    have h1 : IStar ≤ δ₀ / (8 * (2 * π * M_r / ε₁ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith [div_nonneg (by positivity) hε₁.le]
  have hIω : C_ω * M_r * IStar ≤ ε₁ / 2 := by
    have h1 : IStar ≤ ε₁ / (2 * (C_ω * M_r + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1; nlinarith [hIS_pos]
  have hrun I (hIm : I ∈ Icc (-IStar) IStar) (hIne : I ≠ 0) (x₀ : U)
      (hx₀ : (x₀ : TorsoPhase) ∈ energyBand P R₁ R₂) : ∃ tBar ≥ 0,
      (0 < I → acrobotSol P qBar I x₀.1 tBar ∈ energyLevel P R₂ ∧
        (R₂ < Rbar P → OscillationGainsEnergy P (acrobotSol P qBar I x₀.1) tBar) ∧
        (Rbar P < R₁ → RotationGainsEnergy P (acrobotSol P qBar I x₀.1) tBar)) ∧
      (I < 0 → acrobotSol P qBar I x₀.1 tBar ∈ energyLevel P R₁ ∧
        (R₂ < Rbar P → OscillationLosesEnergy P (acrobotSol P qBar I x₀.1) tBar) ∧
        (Rbar P < R₁ → RotationLosesEnergy P (acrobotSol P qBar I x₀.1) tBar)) := by
    let xs := acrobotSol P qBar I x₀.1
    have hI₁' : I ∈ Icc (-I₁) I₁ := ⟨by linarith [hIm.1, hIS_I₁], by linarith [hIm.2, hIS_I₁]⟩
    have hI₀' : I ∈ Ioo (-I₀) I₀ := ⟨by linarith [hI₁'.1, hI₁.2], by linarith [hI₁'.2, hI₁.2]⟩
    obtain ⟨J, r, θ, tBar, hJo, hJd, h0J, htBar, hIJ, hr0, hθ0, hode, hstay, hExp, hExn⟩ :=
      cyl_traj_exit hn hT_dyn hr₁₂ hδ₀ hε₁ hM_r hκ hIne ((abs_le.mpr hIm).trans_lt hIκ)
        ((mul_le_mul_of_nonneg_left (abs_le.mpr hIm) (by positivity)).trans_lt hIdr) hsub_int hg_int
        (fun r hr θ ↦ hf_bd r hr θ I (Ioo_subset_Icc_self hI₀')) hdrift_ge (fun r₀ hr₀ θ₀ rH h0 hs
          hd ↦ (hpert r₀ hr₀ θ₀ I hI₁' rH h0 (fun y hy ↦ ⟨by linarith [(hs y hy).1],
          by linarith [(hs y hy).2]⟩) hd).2.1) (hband x₀ hx₀)
    have hr_int {t} (ht : t ∈ J) : r t ∈ openRadialInterval rLow rHigh :=
      hsub_int ⟨by linarith [(hode t ht).1.1], by linarith [(hode t ht).1.2]⟩
    have hx₀_eq : (T.symm ⟨(r 0, (θ 0 : AddCircle (2 * π))),
        mem_cylinderSet_iff.mpr (hr_int h0J)⟩).1 = x₀.1 := congrArg Subtype.val
      (T.symm_apply_eq.mpr (Subtype.ext (Prod.ext hr0 (by rw [hθ0, coe_angleToReal]; rfl))))
    have hx_sol := acrobotSol_eq_of_transformed_sol hn1 hT_dyn hJo htBar hIJ (fun _ ht ↦ hr_int ht)
      (fun t ht ↦ (hode t ht).2.1) (fun t ht ↦ (hode t ht).2.2) hx₀_eq
    have hx_E t (ht : t ∈ Icc 0 tBar) : nominalEnergy P (xs t) = radialEnergy P T (r t) := by
      dsimp only [xs]; rw [hx_sol t ht]
      exact nominalEnergy_symm_eq_radialEnergy hn1 hT_dyn hf_r_zero hf_θ_pos (hr_int (hIJ ht)) _
    have hsb {r₀ θ₀ θ₁ C : ℝ} {rOf : ℝ → ℝ} (hr₀' : r₀ ∈ Icc (r₁ - δ₀ / 2) (r₂ + δ₀ / 2))
        (hθ₀₁ : θ₀ < θ₁) (hrOf0 : rOf θ₀ = r₀) (herr : |θ₁ - (θ₀ + 2 * π)| ≤ C * |I|)
        (hOfs : ∀ y ∈ Icc θ₀ θ₁, rOf y ∈ Icc (r₁ - δ₀ / 2 - δ₀ / 2) (r₂ + δ₀ / 2 + δ₀ / 2))
        (hOfd : ∀ y ∈ Icc θ₀ θ₁, HasDerivWithinAt rOf (g (rOf y) y I) (Icc θ₀ θ₁) y) :
        |rOf θ₁ - r₀ - I * poincareDrift g r₀| ≤ (κ + M₁ * C) * I ^ 2 := by
      by_cases hcmp : θ₁ ≤ θ₀ + 2 * π
      · obtain ⟨rH₀, ⟨hrH0, _, hrHs, hrHd⟩, _⟩ := hsol r₀ hr₀' θ₀ I hI₁'
        have hs1 := Icc_subset_Icc (le_rfl (a := θ₀)) hcmp
        have hu := uIcc_subset_Icc ⟨by linarith [two_pi_pos], le_rfl⟩ ⟨hθ₀₁.le, hcmp⟩
        rw [poincareODE_sol_unique (rA := r₁ - δ₀ / 2) (rB := r₂ + δ₀ / 2) (δ₀ := δ₀ / 2)
          (by linarith) (half_pos hδ₀) (by linarith) (by linarith) hI₀ hI₀' hθ₀₁.le hg_cd hg_per
          hg_zero (hrOf0.trans hrH0.symm) hOfs hOfd (fun y hy ↦ hrHs y (hs1 hy))
          (fun y hy ↦ (hrHd y (hs1 hy)).mono hs1) ⟨hθ₀₁.le, le_rfl⟩]
        exact ((hpert r₀ hr₀' θ₀ I hI₁' rH₀ hrH0 hrHs hrHd).2.2 C θ₁ herr
          (fun y hy ↦ hrHs y (hu hy)) (fun y hy ↦ (hrHd y (hu hy)).mono hu)).2
      · have hs1 := Icc_subset_Icc (le_rfl (a := θ₀)) (le_of_not_ge hcmp)
        have hu := uIcc_subset_Icc ⟨by linarith [two_pi_pos], le_of_not_ge hcmp⟩ ⟨hθ₀₁.le, le_rfl⟩
        exact ((hpert r₀ hr₀' θ₀ I hI₁' rOf hrOf0 (fun y hy ↦ hOfs y (hs1 hy)) (fun y hy ↦
          (hOfd y (hs1 hy)).mono hs1)).2.2 C θ₁ herr (fun y hy ↦ hOfs y (hu hy))
          (fun y hy ↦ (hOfd y (hu hy)).mono hu)).2
    have hsec_fn Psec (hP : (R₂ < Rbar P ∧ Psec = poincareOsc P) ∨ (Rbar P < R₁ ∧
        Psec = poincareRot P)) (hnlt : ∀ {x y : TorsoPhase}, x ∈ Psec → y ∈ Psec →
        (stateNorm x < stateNorm y ↔ nominalEnergy P x < nominalEnergy P y)) : (0 < I →
        CrossingsGainEnergy Psec xs tBar) ∧ (I < 0 → CrossingsLoseEnergy Psec xs tBar) := by
      obtain ⟨hEm, θT, ω_ext, hTd, hω, hiff⟩ := hSec Psec hP
      exact cyl_crossings_energy hJo hJd hIJ hδ₀ hε₁ hM_r hC_ω_nn hM₁ hκ
        ((mul_le_mul_of_nonneg_left (abs_le.mpr hIm) (by positivity)).trans hIω)
        ((abs_le.mpr hIm).trans_lt hκt) (fun t ht ↦ hg_int _ (hr_int ht) _ I) hode
        (fun t ht ↦ hf_bd _ (Ioo_subset_Icc_self (hode t ht).1) _ I (Ioo_subset_Icc_self hI₀'))
        hstay hdrift_ge hTd hω (fun t ht ↦ by
          dsimp only [xs]; rw [hx_sol t ht]; exact hiff _ (hstay t ht) (hr_int (hIJ ht)) _)
        (fun t₁ ht₁ t₂ ht₂ h1 h2 hlt ↦ by
          rw [hnlt h1 h2, hx_E t₁ ht₁, hx_E t₂ ht₂]
          exact hEm ⟨by linarith [(hstay t₁ ht₁).1], by linarith [(hstay t₁ ht₁).2]⟩
            ⟨by linarith [(hstay t₂ ht₂).1], by linarith [(hstay t₂ ht₂).2]⟩ hlt) hsb
    exact ⟨tBar, htBar, fun hp ↦ ⟨by
        rw [mem_energyLevel_iff, hx_E tBar ⟨htBar, le_rfl⟩, hExp hp, hrad_s R₂ ⟨hR₁₂.le, le_rfl⟩],
      fun hO ↦ (oscillationGainsEnergy_def _ _ _).mpr ((hsec_fn _ (Or.inl ⟨hO, rfl⟩)
        (@stateNorm_lt_iff_nominalEnergy_lt_of_poincareOsc P)).1 hp),
      fun hR ↦ (rotationGainsEnergy_def _ _ _).mpr ((hsec_fn _ (Or.inr ⟨hR, rfl⟩)
        (@stateNorm_lt_iff_nominalEnergy_lt_of_poincareRot P)).1 hp)⟩, fun hn ↦ ⟨by
        rw [mem_energyLevel_iff, hx_E tBar ⟨htBar, le_rfl⟩, hExn hn, hrad_s R₁ ⟨le_rfl, hR₁₂.le⟩],
      fun hO ↦ (oscillationLosesEnergy_def _ _ _).mpr ((hsec_fn _ (Or.inl ⟨hO, rfl⟩)
        (@stateNorm_lt_iff_nominalEnergy_lt_of_poincareOsc P)).2 hn),
      fun hR ↦ (rotationLosesEnergy_def _ _ _).mpr ((hsec_fn _ (Or.inr ⟨hR, rfl⟩)
        (@stateNorm_lt_iff_nominalEnergy_lt_of_poincareRot P)).2 hn)⟩⟩
  exact ⟨IStar, hIS_pos, fun I hI x₀ hx₀ ↦ (hrun I ⟨by linarith [hI.1], hI.2⟩ hI.1.ne' x₀
      hx₀).imp fun _ h ↦ ⟨h.1, h.2.1 hI.1⟩, fun I hI x₀ hx₀ ↦ (hrun I ⟨hI.1, hI.2.le.trans
      hIS_pos.le⟩ hI.2.ne x₀ hx₀).imp fun _ h ↦ ⟨h.1, h.2.2 hI.2⟩⟩

end Papers.arxiv_2410_08653

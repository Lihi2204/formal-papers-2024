module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Smoothness Bootstrap for One-Dimensional Contractive Functional Equations

Proves $C^1$, arbitrary-$C^m$ ($m \in \mathbb{N}$), and $C^\infty$ regularity of fixed-point curves
satisfying one-dimensional contractive functional equations $f(s) = \Psi(s, f(g(s)))$ with
$|g(s)| \le |s|$, $|g'(s)| \le 1$, and $|\partial_w \Psi(s, w)| \le 1/4$, supporting $C^\infty$
smoothness of the local stable curve in `ExampleStableManifold.lean` (`\label{thm:examples}` (c)
of Broderius and Fletcher, `arXiv:2408.11256`).
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric
open scoped NNReal ContDiff

/-! ### 1. Linear Contraction Equations on Symmetric Intervals -/

private lemma linear_contraction_hasFixedPt {r : ℝ} (hr : 0 < r) {g A B : ℝ → ℝ}
    (hg_maps : ∀ s ∈ Set.Icc (-r) r, g s ∈ Set.Icc (-r) r)
    (hg_cont : ContinuousOn g (Set.Icc (-r) r))
    (hA_cont : ContinuousOn A (Set.Icc (-r) r))
    (hB_cont : ContinuousOn B (Set.Icc (-r) r))
    (hB_bnd : ∀ s ∈ Set.Icc (-r) r, |B s| ≤ 1 / 4) :
    ∃ h : ℝ → ℝ, Continuous h ∧ ∀ s ∈ Set.Icc (-r) r, h s = A s + B s * h (g s) := by
  let I := Set.Icc (-r) r
  have hle : -r ≤ r := by linarith
  let gSub : I → I := fun x ↦ ⟨g x.1, hg_maps x.1 x.2⟩
  have hgSub_cont : Continuous gSub :=
    (continuousOn_iff_continuous_domRestrict.mp hg_cont).subtype_mk _
  have hA_c : Continuous fun x : I ↦ A x.1 := continuousOn_iff_continuous_domRestrict.mp hA_cont
  have hB_c : Continuous fun x : I ↦ B x.1 := continuousOn_iff_continuous_domRestrict.mp hB_cont
  have hI_comp : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let Tfun : BoundedContinuousFunction I ℝ → I → ℝ := fun h x ↦ A x.1 + B x.1 * h (gSub x)
  have hT_cont : ∀ h : BoundedContinuousFunction I ℝ, Continuous (Tfun h) := fun h ↦
    hA_c.add (hB_c.mul (h.continuous.comp hgSub_cont))
  let T : BoundedContinuousFunction I ℝ → BoundedContinuousFunction I ℝ := fun h ↦
    BoundedContinuousFunction.mkOfCompact ⟨Tfun h, hT_cont h⟩
  have hcontr : ContractingWith (1 / 4 : ℝ≥0) T := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun h₁ h₂ ↦ ?_⟩
    rw [dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    change |Tfun h₁ x - Tfun h₂ x| ≤ (1 / 4 : ℝ) * dist h₁ h₂
    have hdiff : Tfun h₁ x - Tfun h₂ x = B x.1 * (h₁ (gSub x) - h₂ (gSub x)) := by
      dsimp [Tfun]; ring
    have h_dist : |h₁ (gSub x) - h₂ (gSub x)| ≤ dist h₁ h₂ := by
      simpa [Real.dist_eq] using
        BoundedContinuousFunction.dist_coe_le_dist (f := h₁) (g := h₂) (gSub x)
    rw [hdiff, abs_mul]
    exact (mul_le_mul (hB_bnd x.1 x.2) h_dist (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  let h₀ := hcontr.fixedPoint T
  have hh₀ : T h₀ = h₀ := hcontr.fixedPoint_isFixedPt
  let h : ℝ → ℝ := fun s ↦ h₀ (Set.projIcc (-r) r hle s)
  refine ⟨h, h₀.continuous.comp continuous_projIcc, fun s hs ↦ ?_⟩
  have hproj : Set.projIcc (-r) r hle s = ⟨s, hs⟩ := Set.projIcc_of_mem hle hs
  have hproj' : Set.projIcc (-r) r hle (g s) = gSub ⟨s, hs⟩ :=
    Set.projIcc_of_mem hle (hg_maps s hs)
  have heval := congrArg (fun (φ : BoundedContinuousFunction I ℝ) ↦ φ ⟨s, hs⟩) hh₀
  change Tfun h₀ ⟨s, hs⟩ = h₀ ⟨s, hs⟩ at heval
  dsimp [h]
  rw [hproj, hproj']
  exact heval.symm

/-! ### 2. Derivative Existence for One-Dimensional Contractions -/

private lemma dist_segment_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q z : E} (hz : z ∈ segment ℝ p q) : dist z p ≤ dist q p := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  have ha1 : a = 1 - b := by linarith
  have hsub : (1 - b) • p + b • q - p = b • (q - p) := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [dist_eq_norm, dist_eq_norm, ha1, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

private lemma contraction_hasDerivAt_on_compact {r₀ : ℝ} (hr₀ : 0 < r₀) {V : Set ℝ}
    (hV_conv : Convex ℝ V) {g g' f : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (-r₀) r₀))
    (hf_V : ∀ s ∈ Set.Icc (-r₀) r₀, f s ∈ V)
    (hg_norm : ∀ s ∈ Set.Icc (-r₀) r₀, |g s| ≤ |s|)
    (hg_deriv : ∀ s ∈ Set.Icc (-r₀) r₀, HasDerivAt g (g' s) s)
    (hg'_cont : ContinuousOn g' (Set.Icc (-r₀) r₀))
    (hg'_bnd : ∀ s ∈ Set.Icc (-r₀) r₀, |g' s| ≤ 1)
    (hΨ_fd : ∀ s ∈ Set.Icc (-r₀) r₀, ∀ w ∈ V,
      HasFDerivAt (fun q : ℝ × ℝ ↦ Ψ q.1 q.2)
        (Ψ₁ s w • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Ψ₂ s w • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, w))
    (hΨ₁_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Ψ₁ q.1 q.2) (Set.Icc (-r₀) r₀ ×ˢ V))
    (hΨ₂_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Ψ₂ q.1 q.2) (Set.Icc (-r₀) r₀ ×ˢ V))
    (hΨ₂_bnd : ∀ s ∈ Set.Icc (-r₀) r₀, ∀ w ∈ V, |Ψ₂ s w| ≤ 1 / 4)
    (hf_eq : ∀ s ∈ Set.Icc (-r₀) r₀, f s = Ψ s (f (g s))) :
    ∃ h : ℝ → ℝ, Continuous h ∧
      (∀ s ∈ Set.Ioo (-r₀) r₀, HasDerivAt f (h s) s) ∧
      (∀ s ∈ Set.Icc (-r₀) r₀,
        h s = Ψ₁ s (f (g s)) + Ψ₂ s (f (g s)) * g' s * h (g s)) := by
  let K₀ := Set.Icc (-r₀) r₀
  have hK₀_comp : IsCompact K₀ := isCompact_Icc
  have hK₀_conv : Convex ℝ K₀ := convex_Icc (-r₀) r₀
  have hK₀_ne : K₀.Nonempty := ⟨0, by simp [K₀, hr₀.le]⟩
  have hg_maps : ∀ s ∈ K₀, g s ∈ K₀ := fun s hs ↦
    abs_le.mp ((hg_norm s hs).trans (abs_le.mpr hs))
  have hg_cont : ContinuousOn g K₀ := fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
  let A : ℝ → ℝ := fun s ↦ Ψ₁ s (f (g s))
  let B : ℝ → ℝ := fun s ↦ Ψ₂ s (f (g s)) * g' s
  have hfg_maps : Set.MapsTo (fun s ↦ (s, f (g s))) K₀ (K₀ ×ˢ V) := fun s hs ↦
    ⟨hs, hf_V (g s) (hg_maps s hs)⟩
  have hfg_cont : ContinuousOn (fun s ↦ (s, f (g s))) K₀ :=
    continuousOn_id.prodMk (hf_cont.comp hg_cont hg_maps)
  have hA_cont : ContinuousOn A K₀ := hΨ₁_cont.comp hfg_cont hfg_maps
  have hB_cont : ContinuousOn B K₀ := (hΨ₂_cont.comp hfg_cont hfg_maps).mul hg'_cont
  have hB_bnd : ∀ s ∈ K₀, |B s| ≤ 1 / 4 := fun s hs ↦ by
    dsimp [B]; rw [abs_mul]
    exact (mul_le_mul (hΨ₂_bnd s hs _ (hf_V _ (hg_maps s hs))) (hg'_bnd s hs)
      (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
  obtain ⟨h, hh_cont, hh_eq⟩ :=
    linear_contraction_hasFixedPt hr₀ hg_maps hg_cont hA_cont hB_cont hB_bnd
  refine ⟨h, hh_cont, fun s₀ hs₀ ↦ ?_, fun s hs ↦ by simpa [A, B, mul_assoc] using hh_eq s hs⟩
  have hg_lip : ∀ s₁ s₂, s₁ ∈ K₀ → s₂ ∈ K₀ → |g s₁ - g s₂| ≤ |s₁ - s₂| := fun s₁ s₂ hs₁ hs₂ ↦ by
    have h1 := hK₀_conv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hg_deriv x hx).hasDerivWithinAt) (fun x hx ↦ hg'_bnd x hx) hs₂ hs₁
    simpa [Real.norm_eq_abs] using h1
  obtain ⟨sf, hsf_K, hsf_max⟩ :=
    hK₀_comp.exists_isMaxOn hK₀_ne (continuous_abs.comp_continuousOn hf_cont)
  obtain ⟨sh, hsh_K, hsh_max⟩ :=
    hK₀_comp.exists_isMaxOn hK₀_ne (continuous_abs.comp hh_cont).continuousOn
  let Mf : ℝ := |f sf|
  let Mh : ℝ := |h sh|
  have hMf : ∀ s ∈ K₀, |f s| ≤ Mf := fun s hs ↦ hsf_max hs
  have hMh : ∀ s ∈ K₀, |h s| ≤ Mh := fun s hs ↦ hsh_max hs
  have hMf0 : 0 ≤ Mf := abs_nonneg _
  have hMh0 : 0 ≤ Mh := abs_nonneg _
  let a₀ : ℝ := sInf (f '' K₀)
  let b₀ : ℝ := sSup (f '' K₀)
  have hfK_comp : IsCompact (f '' K₀) := hK₀_comp.image_of_continuousOn hf_cont
  have hfK_ne : (f '' K₀).Nonempty := hK₀_ne.image f
  have ha₀_mem : a₀ ∈ f '' K₀ := hfK_comp.sInf_mem hfK_ne
  have hb₀_mem : b₀ ∈ f '' K₀ := hfK_comp.sSup_mem hfK_ne
  have ha₀_V : a₀ ∈ V := by obtain ⟨s, hs, hseq⟩ := ha₀_mem; rw [← hseq]; exact hf_V s hs
  have hb₀_V : b₀ ∈ V := by obtain ⟨s, hs, hseq⟩ := hb₀_mem; rw [← hseq]; exact hf_V s hs
  let J₀ : Set ℝ := Set.Icc a₀ b₀
  have hJ₀_sub : J₀ ⊆ V := fun w hw ↦ hV_conv.ordConnected.out ha₀_V hb₀_V hw
  have hf_J₀ : ∀ s ∈ K₀, f s ∈ J₀ := fun s hs ↦
    ⟨csInf_le hfK_comp.bddBelow ⟨s, hs, rfl⟩, le_csSup hfK_comp.bddAbove ⟨s, hs, rfl⟩⟩
  let C : Set (ℝ × ℝ) := K₀ ×ˢ J₀
  have hC_comp : IsCompact C := hK₀_comp.prod isCompact_Icc
  have hC_conv : Convex ℝ C := hK₀_conv.prod (convex_Icc a₀ b₀)
  have hC_sub : C ⊆ K₀ ×ˢ V := Set.prod_mono Subset.rfl hJ₀_sub
  let Ψp : ℝ × ℝ → ℝ := fun q ↦ Ψ q.1 q.2
  let DΨ : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun q ↦
    Ψ₁ q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + Ψ₂ q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hDΨ_cont : ContinuousOn DΨ C :=
    ((hΨ₁_cont.mono hC_sub).smul continuousOn_const).add
      ((hΨ₂_cont.mono hC_sub).smul continuousOn_const)
  have hDΨ_uc : UniformContinuousOn DΨ C := hC_comp.uniformContinuousOn_of_continuous hDΨ_cont
  have hg'_uc : UniformContinuousOn g' K₀ := hK₀_comp.uniformContinuousOn_of_continuous hg'_cont
  have hf_uc : UniformContinuousOn f K₀ := hK₀_comp.uniformContinuousOn_of_continuous hf_cont
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
  intro δ hδ
  let C₀ : ℝ := 1 + (5 / 4) * Mh
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  let ε : ℝ := min (1 / 8) (δ / (4 * C₀))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le : ε ≤ 1 / 8 := min_le_left _ _
  have hε_δ : 2 * C₀ * ε < δ := by
    have h1 : ε ≤ δ / (4 * C₀) := min_le_right _ _
    have h2 : 2 * C₀ * ε ≤ δ / 2 := by
      calc 2 * C₀ * ε ≤ 2 * C₀ * (δ / (4 * C₀)) := by gcongr
        _ = δ / 2 := by field_simp [hC₀_pos.ne']; ring
    linarith
  obtain ⟨η_Ψ, hηΨ_pos, hηΨ⟩ := Metric.uniformContinuousOn_iff.mp hDΨ_uc ε hε_pos
  obtain ⟨η_g, hηg_pos, hηg⟩ := Metric.uniformContinuousOn_iff.mp hg'_uc ε hε_pos
  obtain ⟨η_f, hηf_pos, hηf⟩ := Metric.uniformContinuousOn_iff.mp hf_uc η_Ψ hηΨ_pos
  let η₁ : ℝ := min (min η_Ψ η_g) η_f
  let η : ℝ := min η₁ (min (r₀ - s₀) (s₀ + r₀))
  have hη_pos : 0 < η :=
    lt_min (lt_min (lt_min hηΨ_pos hηg_pos) hηf_pos) (lt_min (by linarith [hs₀.2])
      (by linarith [hs₀.1]))
  have hE_step : ∀ s t : ℝ, s ∈ K₀ → s + t ∈ K₀ → |t| < η₁ →
      |f (s + t) - f s - h s * t| ≤
        C₀ * ε * |t| + (1 / 2) * |f (g (s + t)) - f (g s) - h (g s) * (g (s + t) - g s)| := by
    intro s t hs hst ht_lt
    have ht_Ψ : |t| < η_Ψ := lt_of_lt_of_le ht_lt ((min_le_left _ _).trans (min_le_left _ _))
    have ht_g : |t| < η_g := lt_of_lt_of_le ht_lt ((min_le_left _ _).trans (min_le_right _ _))
    have ht_f : |t| < η_f := lt_of_lt_of_le ht_lt (min_le_right _ _)
    let s' := g s
    let t' := g (s + t) - g s
    have hs'_K : s' ∈ K₀ := hg_maps s hs
    have hst'_K : s' + t' ∈ K₀ := by
      have : s' + t' = g (s + t) := by dsimp [s', t']; ring
      rw [this]; exact hg_maps (s + t) hst
    have ht'_le : |t'| ≤ |t| := hg_lip (s + t) s hst hs |>.trans_eq (by simp)
    let p : ℝ × ℝ := (s, f s')
    let q : ℝ × ℝ := (s + t, f (g (s + t)))
    have hp_C : p ∈ C := ⟨hs, hf_J₀ s' hs'_K⟩
    have hq_C : q ∈ C := ⟨hst, hf_J₀ _ (hg_maps (s + t) hst)⟩
    have hfg_dist : dist (f (g (s + t))) (f s') < η_Ψ :=
      hηf (g (s + t)) (by simpa [s', t'] using hst'_K) s' hs'_K
        (by rw [Real.dist_eq]; exact ht'_le.trans_lt ht_f)
    have hpq_dist : dist q p < η_Ψ := by
      rw [Prod.dist_eq, Real.dist_eq, show s + t - s = t by ring]
      exact max_lt ht_Ψ hfg_dist
    have hDΨ_seg : ∀ z ∈ segment ℝ p q, ‖DΨ z - DΨ p‖ ≤ ε := fun z hz ↦ by
      have hz_C : z ∈ C := hC_conv.segment_subset hp_C hq_C hz
      rw [← dist_eq_norm]
      exact (hηΨ z hz_C p hp_C ((dist_segment_le hz).trans_lt hpq_dist)).le
    have hΨ_mvt : ‖Ψp q - Ψp p - DΨ p (q - p)‖ ≤ ε * ‖q - p‖ :=
      (convex_segment p q).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z hz ↦ by
          have hz_sub : z ∈ K₀ ×ˢ V := hC_sub (hC_conv.segment_subset hp_C hq_C hz)
          exact (hΨ_fd z.1 hz_sub.1 z.2 hz_sub.2).hasFDerivWithinAt)
        hDΨ_seg (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
    have hqp_norm : ‖q - p‖ ≤ |t| + |f (g (s + t)) - f s'| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, show (q - p).1 = t by simp [p, q],
        show (q - p).2 = f (g (s + t)) - f s' by simp [p, q]]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    have hΨ_err : |Ψ (s + t) (f (g (s + t))) - Ψ s (f s') -
        (Ψ₁ s (f s') * t + Ψ₂ s (f s') * (f (g (s + t)) - f s'))| ≤
        ε * (|t| + |f (g (s + t)) - f s'|) := by
      have h1 : Ψp q - Ψp p - DΨ p (q - p) =
          Ψ (s + t) (f (g (s + t))) - Ψ s (f s') -
            (Ψ₁ s (f s') * t + Ψ₂ s (f s') * (f (g (s + t)) - f s')) := by
        simp [Ψp, DΨ, p, q, smul_eq_mul]
      rw [← Real.norm_eq_abs, ← h1]
      exact hΨ_mvt.trans (mul_le_mul_of_nonneg_left hqp_norm hε_pos.le)
    let Dg : ℝ → (ℝ →L[ℝ] ℝ) := fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (g' x)
    have hg_seg : ∀ z ∈ segment ℝ s (s + t), ‖Dg z - Dg s‖ ≤ ε := fun z hz ↦ by
      have hz_K : z ∈ K₀ := hK₀_conv.segment_subset hs hst hz
      have hdist_z : dist z s < η_g := (dist_segment_le hz).trans_lt (by
        rw [Real.dist_eq, add_sub_cancel_left]; exact ht_g)
      have hgp := (hηg z hz_K s hs hdist_z).le
      rw [Real.dist_eq] at hgp
      refine ContinuousLinearMap.opNorm_le_bound _ hε_pos.le fun dx ↦ ?_
      simp only [Dg, sub_apply, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        smul_eq_mul, Real.norm_eq_abs]
      rw [← mul_sub, abs_mul, mul_comm |dx|]
      exact mul_le_mul_of_nonneg_right hgp (abs_nonneg dx)
    have hg_mvt : |g (s + t) - g s - g' s * t| ≤ ε * |t| := by
      have h1 := (convex_segment s (s + t)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z hz ↦ (hg_deriv z (hK₀_conv.segment_subset hs hst hz)).hasFDerivAt.hasFDerivWithinAt)
        hg_seg (left_mem_segment ℝ s (s + t)) (right_mem_segment ℝ s (s + t))
      simpa [Dg, Real.norm_eq_abs, smul_eq_mul, mul_comm] using h1
    set E' := f (g (s + t)) - f s' - h s' * t'
    have hf_split : f (g (s + t)) - f s' = E' + h s' * t' := by dsimp [E']; ring
    have hhs_eq : h s = Ψ₁ s (f s') + Ψ₂ s (f s') * g' s * h s' := by
      simpa [A, B, s', mul_assoc] using hh_eq s hs
    have hE_id : f (s + t) - f s - h s * t =
        (Ψ (s + t) (f (g (s + t))) - Ψ s (f s') -
          (Ψ₁ s (f s') * t + Ψ₂ s (f s') * (f (g (s + t)) - f s'))) +
        Ψ₂ s (f s') * E' +
        Ψ₂ s (f s') * h s' * (g (s + t) - g s - g' s * t) := by
      rw [hf_eq (s + t) hst, hf_eq s hs, hhs_eq]
      dsimp [s', t', E']; ring
    have hΨ₂_le : |Ψ₂ s (f s')| ≤ 1 / 4 := hΨ₂_bnd s hs _ (hf_V s' hs'_K)
    have hhs'_le : |h s'| ≤ Mh := hMh s' hs'_K
    have hfg_abs : |f (g (s + t)) - f s'| ≤ |E'| + Mh * |t| := by
      rw [hf_split]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]
      exact mul_le_mul hhs'_le ht'_le (abs_nonneg _) hMh0
    have ht1 : |Ψ₂ s (f s') * E'| ≤ (1 / 4) * |E'| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hΨ₂_le (abs_nonneg _)
    have ht2 : |Ψ₂ s (f s') * h s' * (g (s + t) - g s - g' s * t)| ≤
        (1 / 4) * Mh * (ε * |t|) := by
      rw [abs_mul, abs_mul]
      refine mul_le_mul ?_ hg_mvt (abs_nonneg _) (by positivity)
      exact mul_le_mul hΨ₂_le hhs'_le (abs_nonneg _) (by norm_num)
    have hcomb : |f (s + t) - f s - h s * t| ≤
        ε * (|t| + (|E'| + Mh * |t|)) + (1 / 4) * |E'| + (1 / 4) * Mh * (ε * |t|) := by
      rw [hE_id]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ht1)) ht2)
      exact hΨ_err.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfg_abs) hε_pos.le)
    have h_factor : ε * (|t| + (|E'| + Mh * |t|)) + (1 / 4) * |E'| + (1 / 4) * Mh * (ε * |t|) =
        C₀ * ε * |t| + (1 / 4 + ε) * |E'| := by dsimp [C₀]; ring
    rw [h_factor] at hcomb
    have hhalf : (1 / 4 + ε) * |E'| ≤ (1 / 2) * |E'| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hE_iter : ∀ (m : ℕ) (s t : ℝ), s ∈ K₀ → s + t ∈ K₀ → |t| < η₁ →
      |f (s + t) - f s - h s * t| ≤
        (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) * (C₀ * ε * |t|) +
          (1 / 2 : ℝ) ^ m * (2 * Mf + Mh * |t|) := by
    intro m
    induction m with
    | zero =>
      intro s t hs hst _
      simp only [Finset.range_zero, Finset.sum_empty, zero_mul, zero_add, pow_zero, one_mul]
      have h1 : |f (s + t) - f s| ≤ 2 * Mf := by
        calc |f (s + t) - f s| ≤ |f (s + t)| + |f s| := abs_sub _ _
          _ ≤ Mf + Mf := add_le_add (hMf _ hst) (hMf _ hs)
          _ = 2 * Mf := by ring
      have h2 : |h s * t| ≤ Mh * |t| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hMh s hs) (abs_nonneg _)
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    | succ m ih =>
      intro s t hs hst ht_lt
      have hs'_K : g s ∈ K₀ := hg_maps s hs
      have hst'_K : g s + (g (s + t) - g s) ∈ K₀ := by
        rw [add_sub_cancel]; exact hg_maps (s + t) hst
      have ht'_le : |g (s + t) - g s| ≤ |t| :=
        (hg_lip (s + t) s hst hs).trans_eq (by simp)
      have hih : |f (g (s + t)) - f (g s) - h (g s) * (g (s + t) - g s)| ≤
          (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) * (C₀ * ε * |g (s + t) - g s|) +
            (1 / 2 : ℝ) ^ m * (2 * Mf + Mh * |g (s + t) - g s|) := by
        simpa only [add_sub_cancel] using
          ih (g s) (g (s + t) - g s) hs'_K hst'_K (lt_of_le_of_lt ht'_le ht_lt)
      have hstep := hE_step s t hs hst ht_lt
      have h1 : (1 / 2 : ℝ) * |f (g (s + t)) - f (g s) - h (g s) * (g (s + t) - g s)| ≤
          (1 / 2) * ((∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) * (C₀ * ε * |g (s + t) - g s|) +
            (1 / 2 : ℝ) ^ m * (2 * Mf + Mh * |g (s + t) - g s|)) :=
        mul_le_mul_of_nonneg_left hih (by norm_num)
      have h2 : C₀ * ε * |g (s + t) - g s| ≤ C₀ * ε * |t| :=
        mul_le_mul_of_nonneg_left ht'_le (by positivity)
      have h3 : 2 * Mf + Mh * |g (s + t) - g s| ≤ 2 * Mf + Mh * |t| :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ht'_le hMh0)
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
      have hsum_id : ∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j =
          1 + (1 / 2) * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, pow_succ', Finset.mul_sum]
        ring
      have h123 : (1 / 2 : ℝ) * |f (g (s + t)) - f (g s) - h (g s) * (g (s + t) - g s)| ≤
          (1 / 2) * ((∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) * (C₀ * ε * |t|) +
            (1 / 2 : ℝ) ^ m * (2 * Mf + Mh * |t|)) :=
        h1.trans (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left h2 hsum_nonneg)
            (mul_le_mul_of_nonneg_left h3 hpow_nonneg)) (by norm_num))
      rw [hsum_id, pow_succ]
      calc |f (s + t) - f s - h s * t|
          ≤ C₀ * ε * |t| + (1 / 2) *
              |f (g (s + t)) - f (g s) - h (g s) * (g (s + t) - g s)| := hstep
        _ ≤ C₀ * ε * |t| + (1 / 2) *
              ((∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) * (C₀ * ε * |t|) +
                (1 / 2 : ℝ) ^ m * (2 * Mf + Mh * |t|)) := add_le_add le_rfl h123
        _ = (1 + (1 / 2) * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) * (C₀ * ε * |t|) +
              ((1 / 2) ^ m * (1 / 2)) * (2 * Mf + Mh * |t|) := by ring
  have hE_bound : ∀ t : ℝ, s₀ + t ∈ K₀ → |t| < η₁ →
      |f (s₀ + t) - f s₀ - h s₀ * t| ≤ 2 * C₀ * ε * |t| := by
    intro t ht_K ht_lt
    have hs₀_K : s₀ ∈ K₀ := ⟨hs₀.1.le, hs₀.2.le⟩
    have hsum_val : ∀ m : ℕ, ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ]; ring
    have hpow_zero : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
    have hgeom' : Tendsto (fun m : ℕ ↦ ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) atTop (𝓝 2) := by
      simp_rw [hsum_val]
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hpow_zero)
    have hp : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * (2 * Mf + Mh * |t|)) atTop (𝓝 0) := by
      simpa using hpow_zero.mul_const (2 * Mf + Mh * |t|)
    have hlim : Tendsto (fun m : ℕ ↦
        (∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j) * (C₀ * ε * |t|) +
          (1 / 2 : ℝ) ^ m * (2 * Mf + Mh * |t|)) atTop (𝓝 (2 * C₀ * ε * |t|)) := by
      simpa only [add_zero, mul_assoc] using (hgeom'.mul_const (C₀ * ε * |t|)).add hp
    exact ge_of_tendsto hlim (Eventually.of_forall fun m ↦ hE_iter m s₀ t hs₀_K ht_K ht_lt)
  refine ⟨η, hη_pos, fun x hx ↦ ?_⟩
  rw [Real.dist_eq] at hx
  have hx_K : x ∈ K₀ := by
    have h1 : |x - s₀| < r₀ - s₀ := lt_of_lt_of_le hx
      ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : |x - s₀| < s₀ + r₀ := lt_of_lt_of_le hx
      ((min_le_right _ _).trans (min_le_right _ _))
    exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h1).2]⟩
  have hx_lt : |x - s₀| < η₁ :=
    lt_of_lt_of_le hx (min_le_left _ _)
  have hEb := hE_bound (x - s₀) (by simpa only [add_sub_cancel] using hx_K) hx_lt
  rw [add_sub_cancel] at hEb
  have hnorm : ‖x - s₀‖⁻¹ * ‖f x - f s₀ - (x - s₀) • h s₀‖ =
      |x - s₀|⁻¹ * |f x - f s₀ - h s₀ * (x - s₀)| := by
    simp only [Real.norm_eq_abs, smul_eq_mul, mul_comm (h s₀)]
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _)), hnorm]
  by_cases hxs : x = s₀
  · simpa [hxs] using hδ
  · have hpos : 0 < |x - s₀| := abs_pos.mpr (sub_ne_zero.mpr hxs)
    calc |x - s₀|⁻¹ * |f x - f s₀ - h s₀ * (x - s₀)|
        ≤ |x - s₀|⁻¹ * (2 * C₀ * ε * |x - s₀|) :=
          mul_le_mul_of_nonneg_left hEb (inv_nonneg.mpr hpos.le)
      _ = 2 * C₀ * ε := by field_simp [hpos.ne']
      _ < δ := hε_δ

theorem contraction_hasDerivAt_of_fixedPt {r : ℝ} (hr : 0 < r) {V : Set ℝ}
    (hV_conv : Convex ℝ V) {g g' f : ℝ → ℝ} {Ψ Ψ₁ Ψ₂ : ℝ → ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioo (-r) r))
    (hf_V : ∀ s ∈ Set.Ioo (-r) r, f s ∈ V)
    (hg_norm : ∀ s ∈ Set.Ioo (-r) r, |g s| ≤ |s|)
    (hg_deriv : ∀ s ∈ Set.Ioo (-r) r, HasDerivAt g (g' s) s)
    (hg'_cont : ContinuousOn g' (Set.Ioo (-r) r))
    (hg'_bnd : ∀ s ∈ Set.Ioo (-r) r, |g' s| ≤ 1)
    (hΨ_fd : ∀ s ∈ Set.Ioo (-r) r, ∀ w ∈ V,
      HasFDerivAt (fun q : ℝ × ℝ ↦ Ψ q.1 q.2)
        (Ψ₁ s w • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Ψ₂ s w • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, w))
    (hΨ₁_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Ψ₁ q.1 q.2) (Set.Ioo (-r) r ×ˢ V))
    (hΨ₂_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Ψ₂ q.1 q.2) (Set.Ioo (-r) r ×ˢ V))
    (hΨ₂_bnd : ∀ s ∈ Set.Ioo (-r) r, ∀ w ∈ V, |Ψ₂ s w| ≤ 1 / 4)
    (hf_eq : ∀ s ∈ Set.Ioo (-r) r, f s = Ψ s (f (g s))) :
    (∀ s ∈ Set.Ioo (-r) r, HasDerivAt f (deriv f s) s) ∧
    ContinuousOn (deriv f) (Set.Ioo (-r) r) ∧
    (∀ s ∈ Set.Ioo (-r) r,
      deriv f s = Ψ₁ s (f (g s)) + Ψ₂ s (f (g s)) * g' s * deriv f (g s)) := by
  have hlocal : ∀ s₀ ∈ Set.Ioo (-r) r, ∃ (r₀ : ℝ) (h : ℝ → ℝ),
      |s₀| < r₀ ∧ r₀ < r ∧ Continuous h ∧
      (∀ s ∈ Set.Ioo (-r₀) r₀, HasDerivAt f (h s) s) ∧
      (∀ s ∈ Set.Icc (-r₀) r₀,
        h s = Ψ₁ s (f (g s)) + Ψ₂ s (f (g s)) * g' s * h (g s)) := by
    intro s₀ hs₀
    let r₀ : ℝ := (|s₀| + r) / 2
    have hsr : |s₀| < r := abs_lt.mpr hs₀
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [abs_nonneg s₀]
    have hr₀_gt : |s₀| < r₀ := by dsimp [r₀]; linarith
    have hr₀_lt : r₀ < r := by dsimp [r₀]; linarith
    have hsub : Set.Icc (-r₀) r₀ ⊆ Set.Ioo (-r) r := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨h, hh_cont, hh_deriv, hh_eq⟩ := contraction_hasDerivAt_on_compact hr₀_pos hV_conv
      (hf_cont.mono hsub) (fun s hs ↦ hf_V s (hsub hs)) (fun s hs ↦ hg_norm s (hsub hs))
      (fun s hs ↦ hg_deriv s (hsub hs)) (hg'_cont.mono hsub) (fun s hs ↦ hg'_bnd s (hsub hs))
      (fun s hs w hw ↦ hΨ_fd s (hsub hs) w hw)
      (hΨ₁_cont.mono (Set.prod_mono hsub Subset.rfl))
      (hΨ₂_cont.mono (Set.prod_mono hsub Subset.rfl))
      (fun s hs w hw ↦ hΨ₂_bnd s (hsub hs) w hw) (fun s hs ↦ hf_eq s (hsub hs))
    exact ⟨r₀, h, hr₀_gt, hr₀_lt, hh_cont, hh_deriv, hh_eq⟩
  have hderiv : ∀ s ∈ Set.Ioo (-r) r, HasDerivAt f (deriv f s) s := fun s hs ↦ by
    obtain ⟨r₀, h, hr₀_gt, _, _, hh_deriv, _⟩ := hlocal s hs
    have hs_in : s ∈ Set.Ioo (-r₀) r₀ := abs_lt.mp hr₀_gt
    have hd := hh_deriv s hs_in
    rw [hd.deriv]
    exact hd
  have hcont : ContinuousOn (deriv f) (Set.Ioo (-r) r) := fun s hs ↦ by
    obtain ⟨r₀, h, hr₀_gt, _, hh_cont, hh_deriv, _⟩ := hlocal s hs
    have hs_in : s ∈ Set.Ioo (-r₀) r₀ := abs_lt.mp hr₀_gt
    have heq : deriv f =ᶠ[𝓝 s] h := by
      filter_upwards [isOpen_Ioo.mem_nhds hs_in] with t ht
      exact (hh_deriv t ht).deriv
    exact (hh_cont.continuousAt.congr heq.symm).continuousWithinAt
  have heq : ∀ s ∈ Set.Ioo (-r) r,
      deriv f s = Ψ₁ s (f (g s)) + Ψ₂ s (f (g s)) * g' s * deriv f (g s) := fun s hs ↦ by
    obtain ⟨r₀, h, hr₀_gt, _, _, hh_deriv, hh_eq⟩ := hlocal s hs
    have hs_in : s ∈ Set.Ioo (-r₀) r₀ := abs_lt.mp hr₀_gt
    have hgs_in : g s ∈ Set.Ioo (-r₀) r₀ := abs_lt.mp ((hg_norm s hs).trans_lt hr₀_gt)
    have h1 := hh_eq s ⟨hs_in.1.le, hs_in.2.le⟩
    rw [(hh_deriv s hs_in).deriv, (hh_deriv (g s) hgs_in).deriv]
    exact h1
  exact ⟨hderiv, hcont, heq⟩

/-! ### 3. Arbitrary-$C^m$ Regularity for Linear Contraction Equations -/

theorem linear_contraction_contDiffOn :
    ∀ (m : ℕ) {r : ℝ}, 0 < r → ∀ {A B g f : ℝ → ℝ},
      ContDiffOn ℝ m A (Set.Ioo (-r) r) →
      ContDiffOn ℝ m B (Set.Ioo (-r) r) →
      ContDiffOn ℝ m g (Set.Ioo (-r) r) →
      (∀ s ∈ Set.Ioo (-r) r, |g s| ≤ |s|) →
      (1 ≤ m → ∀ s ∈ Set.Ioo (-r) r, |deriv g s| ≤ 1) →
      (∀ s ∈ Set.Ioo (-r) r, |B s| ≤ 1 / 4) →
      ContinuousOn f (Set.Ioo (-r) r) →
      (∀ s ∈ Set.Ioo (-r) r, f s = A s + B s * f (g s)) →
      ContDiffOn ℝ m f (Set.Ioo (-r) r) := by
  intro m
  induction m with
  | zero =>
    intro r _ A B g f _ _ _ _ _ _ hf_cont _
    exact contDiffOn_zero.mpr hf_cont
  | succ k ih =>
    intro r hr A B g f hA hB hg hg_norm hg'_bnd hB_bnd hf_cont hf_eq
    have hA_k : ContDiffOn ℝ k A (Set.Ioo (-r) r) := hA.of_le (by exact_mod_cast Nat.le_succ k)
    have hB_k : ContDiffOn ℝ k B (Set.Ioo (-r) r) := hB.of_le (by exact_mod_cast Nat.le_succ k)
    have hg_k : ContDiffOn ℝ k g (Set.Ioo (-r) r) := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hg'_bnd_k : 1 ≤ k → ∀ s ∈ Set.Ioo (-r) r, |deriv g s| ≤ 1 := fun _ s hs ↦
      hg'_bnd (Nat.succ_pos k) s hs
    have hf_k : ContDiffOn ℝ k f (Set.Ioo (-r) r) :=
      ih hr hA_k hB_k hg_k hg_norm hg'_bnd_k hB_bnd hf_cont hf_eq
    have hA_s : ContDiffOn ℝ ((k : ℕ∞ω) + 1) A (Set.Ioo (-r) r) := by
      simpa [Nat.cast_add, Nat.cast_one] using hA
    have hB_s : ContDiffOn ℝ ((k : ℕ∞ω) + 1) B (Set.Ioo (-r) r) := by
      simpa [Nat.cast_add, Nat.cast_one] using hB
    have hg_s : ContDiffOn ℝ ((k : ℕ∞ω) + 1) g (Set.Ioo (-r) r) := by
      simpa [Nat.cast_add, Nat.cast_one] using hg
    have hA_succ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hA_s
    have hB_succ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hB_s
    have hg_succ := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hg_s
    have hdA_k : ContDiffOn ℝ k (deriv A) (Set.Ioo (-r) r) := hA_succ.2.2
    have hdB_k : ContDiffOn ℝ k (deriv B) (Set.Ioo (-r) r) := hB_succ.2.2
    have hdg_k : ContDiffOn ℝ k (deriv g) (Set.Ioo (-r) r) := hg_succ.2.2
    have hΨ_fd : ∀ s ∈ Set.Ioo (-r) r, ∀ w ∈ (Set.univ : Set ℝ),
        HasFDerivAt (fun q : ℝ × ℝ ↦ A q.1 + B q.1 * q.2)
          ((deriv A s + deriv B s * w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            B s • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, w) := by
      intro s hs w _
      have hAs : HasDerivAt A (deriv A s) s :=
        (hA_succ.1.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
      have hBs : HasDerivAt B (deriv B s) s :=
        (hB_succ.1.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt
      have hA1 : HasFDerivAt (fun q : ℝ × ℝ ↦ A q.1)
          (deriv A s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, w) :=
        hAs.comp_hasFDerivAt (s, w) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hB1 : HasFDerivAt (fun q : ℝ × ℝ ↦ B q.1)
          (deriv B s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, w) :=
        hBs.comp_hasFDerivAt (s, w) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2)
          (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, w) :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      have hmul := hB1.mul h2
      have hmul' : (B s • ContinuousLinearMap.snd ℝ ℝ ℝ +
          w • (deriv B s • ContinuousLinearMap.fst ℝ ℝ ℝ)) =
          ((deriv B s * w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            B s • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
        simp [smul_eq_mul]; ring
      rw [hmul'] at hmul
      have hadd := hA1.add hmul
      have hlin : (deriv A s • ContinuousLinearMap.fst ℝ ℝ ℝ +
          ((deriv B s * w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            B s • ContinuousLinearMap.snd ℝ ℝ ℝ)) =
          ((deriv A s + deriv B s * w) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            B s • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
        apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
        simp [smul_eq_mul]; ring
      rwa [hlin] at hadd
    have hfst_maps : Set.MapsTo Prod.fst (Set.Ioo (-r) r ×ˢ (Set.univ : Set ℝ))
        (Set.Ioo (-r) r) := fun _ hq ↦ hq.1
    have hΨ₁_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv A q.1 + deriv B q.1 * q.2)
        (Set.Ioo (-r) r ×ˢ Set.univ) :=
      (hdA_k.continuousOn.comp continuousOn_fst hfst_maps).add
        ((hdB_k.continuousOn.comp continuousOn_fst hfst_maps).mul continuousOn_snd)
    have hΨ₂_cont : ContinuousOn (fun q : ℝ × ℝ ↦ B q.1) (Set.Ioo (-r) r ×ˢ Set.univ) :=
      hB_k.continuousOn.comp continuousOn_fst hfst_maps
    obtain ⟨hf_deriv, hderiv_cont, hderiv_eq⟩ := contraction_hasDerivAt_of_fixedPt
      (Ψ := fun s w ↦ A s + B s * w) (Ψ₁ := fun s w ↦ deriv A s + deriv B s * w)
      (Ψ₂ := fun s _ ↦ B s) hr convex_univ hf_cont (fun _ _ ↦ trivial) hg_norm
      (fun s hs ↦ (hg_succ.1.differentiableAt (isOpen_Ioo.mem_nhds hs)).hasDerivAt)
      hdg_k.continuousOn (fun s hs ↦ hg'_bnd (Nat.succ_pos k) s hs) hΨ_fd hΨ₁_cont hΨ₂_cont
      (fun s hs _ _ ↦ hB_bnd s hs) hf_eq
    have hg_maps : Set.MapsTo g (Set.Ioo (-r) r) (Set.Ioo (-r) r) := fun s hs ↦
      abs_lt.mp ((hg_norm s hs).trans_lt (abs_lt.mpr hs))
    let A₁ : ℝ → ℝ := fun s ↦ deriv A s + deriv B s * f (g s)
    let B₁ : ℝ → ℝ := fun s ↦ B s * deriv g s
    have hA₁_k : ContDiffOn ℝ k A₁ (Set.Ioo (-r) r) :=
      hdA_k.add (hdB_k.mul (hf_k.comp hg_k hg_maps))
    have hB₁_k : ContDiffOn ℝ k B₁ (Set.Ioo (-r) r) := hB_k.mul hdg_k
    have hB₁_bnd : ∀ s ∈ Set.Ioo (-r) r, |B₁ s| ≤ 1 / 4 := fun s hs ↦ by
      dsimp [B₁]; rw [abs_mul]
      exact (mul_le_mul (hB_bnd s hs) (hg'_bnd (Nat.succ_pos k) s hs) (abs_nonneg _)
        (by norm_num)).trans_eq (mul_one _)
    have hderiv_k : ContDiffOn ℝ k (deriv f) (Set.Ioo (-r) r) :=
      ih hr hA₁_k hB₁_k hg_k hg_norm hg'_bnd_k hB₁_bnd hderiv_cont hderiv_eq
    rw [Nat.cast_add, Nat.cast_one]
    refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr ⟨?_, fun h ↦ by simp at h, ?_⟩
    · exact fun s hs ↦ (hf_deriv s hs).differentiableAt.differentiableWithinAt
    · exact hderiv_k

/-! ### 4. $C^1$ and $C^\infty$ Regularity for the Quadratic Stable Graph -/

private lemma exists_stable_slope_of_bounds {μS μU : ℝ}
    (hμu_lo : 4.31 < μU) (hμu_hi : μU < 4.32) (hμs_lo : 0.862 < μS) (hμs_hi : μS < 0.864)
    {τ : ℝ → ℝ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 500)
    (hbound_τ : ∀ s : ℝ, |τ s| ≤ |s| / 4)
    (hlip : ∀ s₁ s₂ : ℝ, |τ s₁ - τ s₂| ≤ (1 / 4) * |s₁ - s₂|) :
    ∃ κ : ℝ → ℝ, Continuous κ ∧ (∀ s ∈ Set.Icc (-r) r, |κ s| ≤ 1 / 4) ∧
      ∀ s ∈ Set.Icc (-r) r,
        (μU + 50 * τ s) * κ s =
          2 * s + κ (μS * s + 10 * s * τ s) * (μS + 10 * τ s + 10 * s * κ s) := by
  let I := Set.Icc (-r) r
  let s' : ℝ → ℝ := fun s ↦ μS * s + 10 * s * τ s
  have hs'_abs : ∀ s ∈ I, |s' s| ≤ (87 / 100) * |s| := fun s hs ↦ by
    have hs_le : |s| ≤ 1 / 500 := (abs_le.mpr hs).trans hr
    have hτ_le : -(1 / 2000 : ℝ) ≤ τ s ∧ τ s ≤ 1 / 2000 :=
      abs_le.mp ((hbound_τ s).trans (by linarith))
    have hm : |μS + 10 * τ s| ≤ 87 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |s' s| = |s| * |μS + 10 * τ s| := by
          rw [← abs_mul]; congr 1; simp [s']; ring
      _ ≤ |s| * (87 / 100) := mul_le_mul_of_nonneg_left hm (abs_nonneg s)
      _ = (87 / 100) * |s| := mul_comm _ _
  have hs'_mem : ∀ s ∈ I, s' s ∈ I := fun s hs ↦
    abs_le.mp ((hs'_abs s hs).trans (by nlinarith [abs_le.mpr hs]))
  have hτ_cont : Continuous τ := Metric.continuous_iff.mpr fun t ε hε ↦
    ⟨4 * ε, by positivity, fun u hu ↦ by rw [Real.dist_eq] at hu ⊢; linarith [hlip u t]⟩
  have hs'_cont : Continuous s' :=
    (continuous_const.mul continuous_id).add ((continuous_const.mul continuous_id).mul hτ_cont)
  let s'Sub : I → I := fun x ↦ ⟨s' x.1, hs'_mem x.1 x.2⟩
  have hs'_sub_cont : Continuous s'Sub := (hs'_cont.comp continuous_subtype_val).subtype_mk _
  let B : Set (BoundedContinuousFunction I ℝ) := {κ | ‖κ‖ ≤ 1 / 4}
  have hB_closed : IsClosed B := isClosed_le continuous_norm continuous_const
  have : CompleteSpace B := hB_closed.completeSpace_coe
  have : Nonempty B := ⟨⟨0, by simp [B]⟩⟩
  have hden_ge : ∀ (κ : B) (x : I),
      4 ≤ μU + 50 * τ x.1 - 10 * x.1 * κ.1 (s'Sub x) ∧
      μU + 50 * τ x.1 - 10 * x.1 * κ.1 (s'Sub x) ≤ 4.35 := fun κ x ↦ by
    have hx_le := abs_le.mp ((abs_le.mpr x.2).trans hr)
    have hτ_le : -(1 / 2000 : ℝ) ≤ τ x.1 ∧ τ x.1 ≤ 1 / 2000 :=
      abs_le.mp ((hbound_τ x.1).trans (by linarith [abs_le.mpr x.2]))
    have hk_le : |κ.1 (s'Sub x)| ≤ 1 / 4 := (κ.1.norm_coe_le_norm (s'Sub x)).trans κ.2
    have hk_abs := abs_le.mp hk_le
    constructor <;> nlinarith
  let Tfun : B → I → ℝ := fun κ x ↦
    (2 * x.1 + κ.1 (s'Sub x) * (μS + 10 * τ x.1)) /
      (μU + 50 * τ x.1 - 10 * x.1 * κ.1 (s'Sub x))
  have hT_cont : ∀ κ : B, Continuous (Tfun κ) := fun κ ↦ by
    have hcomp : Continuous (fun x : I ↦ κ.1 (s'Sub x)) := κ.1.continuous.comp hs'_sub_cont
    have hnum : Continuous (fun x : I ↦ 2 * x.1 + κ.1 (s'Sub x) * (μS + 10 * τ x.1)) :=
      (continuous_const.mul continuous_subtype_val).add
        (hcomp.mul (continuous_const.add (continuous_const.mul
          (hτ_cont.comp continuous_subtype_val))))
    have hden : Continuous (fun x : I ↦ μU + 50 * τ x.1 - 10 * x.1 * κ.1 (s'Sub x)) :=
      (continuous_const.add (continuous_const.mul (hτ_cont.comp continuous_subtype_val))).sub
        ((continuous_const.mul continuous_subtype_val).mul hcomp)
    exact hnum.div hden fun x ↦ by linarith [(hden_ge κ x).1]
  have hT_bnd : ∀ (κ : B) (x : I), ‖Tfun κ x‖ ≤ 1 / 4 := fun κ x ↦ by
    have hx_le := abs_le.mp ((abs_le.mpr x.2).trans hr)
    have hτ_le : -(1 / 2000 : ℝ) ≤ τ x.1 ∧ τ x.1 ≤ 1 / 2000 :=
      abs_le.mp ((hbound_τ x.1).trans (by linarith [abs_le.mpr x.2]))
    have hk_abs := abs_le.mp ((κ.1.norm_coe_le_norm (s'Sub x)).trans κ.2)
    have hden : 4 ≤ μU + 50 * τ x.1 - 10 * x.1 * κ.1 (s'Sub x) := (hden_ge κ x).1
    have hm_abs : |μS + 10 * τ x.1| ≤ 87 / 100 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hprod_le : |κ.1 (s'Sub x) * (μS + 10 * τ x.1)| ≤ 1 / 4 * (87 / 100) := by
      rw [abs_mul]
      exact mul_le_mul ((κ.1.norm_coe_le_norm (s'Sub x)).trans κ.2) hm_abs (abs_nonneg _)
        (by norm_num)
    have hnum_le : |2 * x.1 + κ.1 (s'Sub x) * (μS + 10 * τ x.1)| ≤ 1 :=
      (abs_add_le _ _).trans (by
        have h2x : |2 * x.1| ≤ 1 / 250 := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith)
    dsimp [Tfun]
    rw [abs_div, abs_of_pos (by linarith : 0 < μU + 50 * τ x.1 - 10 * x.1 * κ.1 (s'Sub x)),
      div_le_iff₀ (by linarith)]
    linarith
  let T : B → B := fun κ ↦
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (Tfun κ) (hT_cont κ) (1 / 4) (hT_bnd κ),
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by norm_num) (hT_bnd κ)⟩
  have hcontr : ContractingWith (1 / 4 : ℝ≥0) T := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun κ₁ κ₂ ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro x
    change |Tfun κ₁ x - Tfun κ₂ x| ≤ (1 / 4 : ℝ) * dist κ₁ κ₂
    set k₁ := κ₁.1 (s'Sub x); set k₂ := κ₂.1 (s'Sub x)
    set d₁ := μU + 50 * τ x.1 - 10 * x.1 * k₁
    set d₂ := μU + 50 * τ x.1 - 10 * x.1 * k₂
    have hd₁ : 4 ≤ d₁ := (hden_ge κ₁ x).1
    have hd₂ : 4 ≤ d₂ := (hden_ge κ₂ x).1
    have hdiff : Tfun κ₁ x - Tfun κ₂ x =
        ((2 * x.1 * (10 * x.1) + (μS + 10 * τ x.1) * (μU + 50 * τ x.1)) * (k₁ - k₂)) /
          (d₁ * d₂) := by
      have hd₁_eq : Tfun κ₁ x = (2 * x.1 + k₁ * (μS + 10 * τ x.1)) / d₁ := rfl
      have hd₂_eq : Tfun κ₂ x = (2 * x.1 + k₂ * (μS + 10 * τ x.1)) / d₂ := rfl
      rw [hd₁_eq, hd₂_eq]
      have h10 : d₁ ≠ 0 := by linarith
      have h20 : d₂ ≠ 0 := by linarith
      field_simp [h10, h20]
      dsimp [d₁, d₂]
      ring
    have hx_le := abs_le.mp ((abs_le.mpr x.2).trans hr)
    have hτ_le : -(1 / 2000 : ℝ) ≤ τ x.1 ∧ τ x.1 ≤ 1 / 2000 :=
      abs_le.mp ((hbound_τ x.1).trans (by linarith [abs_le.mpr x.2]))
    have hnum_bnd :
        |2 * x.1 * (10 * x.1) + (μS + 10 * τ x.1) * (μU + 50 * τ x.1)| ≤ 4 := by
      have h1 : |2 * x.1 * (10 * x.1)| ≤ 1 / 1000 :=
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have h2 : |μS + 10 * τ x.1| ≤ 87 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h3 : |μU + 50 * τ x.1| ≤ 44 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h23 : |(μS + 10 * τ x.1) * (μU + 50 * τ x.1)| ≤ (87 / 100) * (44 / 10) := by
        rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
      exact (abs_add_le _ _).trans (by linarith)
    have hk_dist : |k₁ - k₂| ≤ dist κ₁ κ₂ :=
      by simpa [Real.dist_eq, Subtype.dist_eq] using
        BoundedContinuousFunction.dist_coe_le_dist (f := κ₁.1) (g := κ₂.1) (s'Sub x)
    rw [hdiff, abs_div, abs_mul, abs_of_pos (by positivity : 0 < d₁ * d₂),
      div_le_iff₀ (by positivity)]
    calc |2 * x.1 * (10 * x.1) + (μS + 10 * τ x.1) * (μU + 50 * τ x.1)| * |k₁ - k₂|
        ≤ 4 * |k₁ - k₂| := mul_le_mul_of_nonneg_right hnum_bnd (abs_nonneg _)
      _ ≤ 4 * dist κ₁ κ₂ := by gcongr
      _ = (1 / 4 : ℝ) * dist κ₁ κ₂ * 16 := by ring
      _ ≤ (1 / 4 : ℝ) * dist κ₁ κ₂ * (d₁ * d₂) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  let κ₀ := hcontr.fixedPoint T
  have hκ₀ : T κ₀ = κ₀ := hcontr.fixedPoint_isFixedPt
  have hle : -r ≤ r := by linarith
  let κ : ℝ → ℝ := fun s ↦ κ₀.1 (Set.projIcc (-r) r hle s)
  refine ⟨κ, κ₀.1.continuous.comp continuous_projIcc, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hproj : Set.projIcc (-r) r hle s = ⟨s, hs⟩ := Set.projIcc_of_mem hle hs
    dsimp [κ]; rw [hproj]; exact (κ₀.1.norm_coe_le_norm ⟨s, hs⟩).trans κ₀.2
  · have hproj : Set.projIcc (-r) r hle s = ⟨s, hs⟩ := Set.projIcc_of_mem hle hs
    have hproj' : Set.projIcc (-r) r hle (s' s) = s'Sub ⟨s, hs⟩ :=
      Set.projIcc_of_mem hle (hs'_mem s hs)
    have heval := congrArg (fun (f : B) ↦ f.1 ⟨s, hs⟩) hκ₀
    change Tfun κ₀ ⟨s, hs⟩ = κ₀.1 ⟨s, hs⟩ at heval
    have hκs : κ s = κ₀.1 ⟨s, hs⟩ := by dsimp [κ]; rw [hproj]
    have hκs' : κ (s' s) = κ₀.1 (s'Sub ⟨s, hs⟩) := by dsimp [κ]; rw [hproj']
    have hden_pos : 0 < μU + 50 * τ s - 10 * s * κ (s' s) := by
      have := (hden_ge κ₀ ⟨s, hs⟩).1; rw [← hκs'] at this; linarith
    dsimp [Tfun] at heval
    rw [← hκs, ← hκs'] at heval
    rw [div_eq_iff hden_pos.ne'] at heval
    change (μU + 50 * τ s) * κ s =
      2 * s + κ (s' s) * (μS + 10 * τ s + 10 * s * κ s)
    linarith

private lemma stable_graph_c1 {μS μU r R : ℝ}
    (hμu_lo : 4.31 < μU) (hμu_hi : μU < 4.32) (hμs_lo : 0.862 < μS) (hμs_hi : μS < 0.864)
    (hr0 : 0 < r) (hr : r ≤ 1 / 500) (hR0 : 0 < R) (hRr : R < r)
    {τ : ℝ → ℝ} (hbound_τ : ∀ s : ℝ, |τ s| ≤ |s| / 4)
    (hlip : ∀ s₁ s₂ : ℝ, |τ s₁ - τ s₂| ≤ (1 / 4) * |s₁ - s₂|)
    (hinv_r : ∀ s : ℝ, |s| ≤ r →
      μU * τ s + 25 * (τ s) ^ 2 - s ^ 2 = τ (μS * s + 10 * s * τ s)) :
    ∃ κ : ℝ → ℝ, Continuous κ ∧
      (∀ s ∈ Set.Icc (-r) r, |κ s| ≤ 1 / 4) ∧
      (∀ s ∈ Set.Icc (-r) r,
        (μU + 50 * τ s) * κ s =
          2 * s + κ (μS * s + 10 * s * τ s) * (μS + 10 * τ s + 10 * s * κ s)) ∧
      (∀ s ∈ Set.Ioo (-R) R, HasDerivAt τ (κ s) s) ∧
      ContDiffOn ℝ 1 τ (Set.Ioo (-R) R) := by
  obtain ⟨κ, hκ_cont, hκ_bnd, hκ_eq⟩ :=
    exists_stable_slope_of_bounds hμu_lo hμu_hi hμs_lo hμs_hi hr0 hr hbound_τ hlip
  let I := Set.Icc (-r) r
  let s' : ℝ → ℝ := fun s ↦ μS * s + 10 * s * τ s
  have hs'_mem : ∀ s ∈ I, s' s ∈ I := fun s hs ↦ by
    have hs_le : |s| ≤ 1 / 500 := (abs_le.mpr hs).trans hr
    have hτ_le : -(1 / 2000 : ℝ) ≤ τ s ∧ τ s ≤ 1 / 2000 :=
      abs_le.mp ((hbound_τ s).trans (by linarith))
    have hm : |μS + 10 * τ s| ≤ 87 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
    have habs : |s' s| ≤ (87 / 100) * |s| := by
      calc |s' s| = |s| * |μS + 10 * τ s| := by rw [← abs_mul]; congr 1; simp [s']; ring
        _ ≤ |s| * (87 / 100) := mul_le_mul_of_nonneg_left hm (abs_nonneg s)
        _ = (87 / 100) * |s| := mul_comm _ _
    exact abs_le.mp (habs.trans (by nlinarith [abs_le.mpr hs]))
  have hstep : ∀ s h : ℝ, s ∈ I → s + h ∈ I →
      let s₀' := s' s
      let δ' := s' (s + h) - s' s
      s₀' ∈ I ∧ s₀' + δ' ∈ I ∧ |δ'| ≤ (88 / 100) * |h| ∧
        4 * |τ (s + h) - τ s - κ s * h| ≤ |τ (s₀' + δ') - τ s₀' - κ s₀' * δ'| + 4 * h ^ 2 := by
    intro s h hs hsh s₀' δ'
    have hs'_sh : s₀' + δ' = s' (s + h) := by dsimp [s₀', δ']; ring
    have hs₀'_mem : s₀' ∈ I := hs'_mem s hs
    have hs₁'_mem : s₀' + δ' ∈ I := hs'_sh ▸ hs'_mem (s + h) hsh
    have hδ'_eq : δ' = (μS + 10 * τ s) * h + 10 * (s + h) * (τ (s + h) - τ s) := by
      dsimp [s₀', δ', s']; ring
    have hs_le : |s| ≤ 1 / 500 := (abs_le.mpr hs).trans hr
    have hsh_le : |s + h| ≤ 1 / 500 := (abs_le.mpr hsh).trans hr
    have hτ_le : -(1 / 2000 : ℝ) ≤ τ s ∧ τ s ≤ 1 / 2000 :=
      abs_le.mp ((hbound_τ s).trans (by linarith))
    have hδ'_bnd : |δ'| ≤ (88 / 100) * |h| := by
      have h1 : |μS + 10 * τ s| ≤ 87 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |10 * (s + h)| ≤ 1 / 50 := abs_le.mpr ⟨by linarith [(abs_le.mp hsh_le).1],
        by linarith [(abs_le.mp hsh_le).2]⟩
      calc |δ'| ≤ |(μS + 10 * τ s) * h| + |10 * (s + h) * (τ (s + h) - τ s)| := by
            rw [hδ'_eq]; exact abs_add_le _ _
        _ = |μS + 10 * τ s| * |h| + |10 * (s + h)| * |τ (s + h) - τ s| := by
            rw [abs_mul, abs_mul]
        _ ≤ (87 / 100) * |h| + (1 / 50) * ((1 / 4) * |h|) := by
            gcongr; exact by simpa only [add_sub_cancel_left] using hlip (s + h) s
        _ ≤ (88 / 100) * |h| := by linarith [abs_nonneg h]
    refine ⟨hs₀'_mem, hs₁'_mem, hδ'_bnd, ?_⟩
    have hτ0' : τ s₀' = μU * τ s + 25 * (τ s) ^ 2 - s ^ 2 :=
      (hinv_r s (abs_le.mpr hs)).symm
    have hτ1' : τ (s₀' + δ') = μU * τ (s + h) + 25 * (τ (s + h)) ^ 2 - (s + h) ^ 2 := by
      rw [hs'_sh]; exact (hinv_r (s + h) (abs_le.mpr hsh)).symm
    have hκs : (μU + 50 * τ s) * κ s =
        2 * s + κ s₀' * (μS + 10 * τ s + 10 * s * κ s) := hκ_eq s hs
    set E := τ (s + h) - τ s - κ s * h
    set E' := τ (s₀' + δ') - τ s₀' - κ s₀' * δ'
    set CE := μU + 50 * τ s - 10 * κ s₀' * (s + h)
    have hk_s : |κ s| ≤ 1 / 4 := hκ_bnd s hs
    have hk_s0' : |κ s₀'| ≤ 1 / 4 := hκ_bnd s₀' hs₀'_mem
    have hCE : 4 ≤ CE := by
      have hk0_abs := abs_le.mp hk_s0'
      have hsh_abs := abs_le.mp hsh_le
      nlinarith
    have hid : CE * E =
        E' - 25 * (τ (s + h) - τ s) ^ 2 + (1 + 10 * κ s₀' * κ s) * h ^ 2 := by
      have hdelta_expand : δ' = (μS + 10 * τ s + 10 * s * κ s) * h +
          10 * κ s * h ^ 2 + 10 * (s + h) * E := by
        dsimp [E]; rw [hδ'_eq]; ring
      dsimp [CE, E, E']
      rw [hs'_sh]
      have hδ_expand' : s' (s + h) - s' s = (μS + 10 * τ s + 10 * s * κ s) * h +
          10 * κ s * h ^ 2 + 10 * (s + h) * (τ (s + h) - τ s - κ s * h) := by
        simpa only [E, s₀', δ'] using hdelta_expand
      have hτ1'' := hτ1'
      rw [hs'_sh] at hτ1''
      dsimp only [s₀'] at hκs hτ0'
      change _ = τ (s' (s + h)) - τ (s' s) - κ (s' s) * (s' (s + h) - s' s) -
        25 * (τ (s + h) - τ s) ^ 2 + (1 + 10 * κ (s' s) * κ s) * h ^ 2
      linear_combination -hκs * h - hτ1'' + hτ0' + κ (s' s) * hδ_expand'
    have hrem : |-25 * (τ (s + h) - τ s) ^ 2 + (1 + 10 * κ s₀' * κ s) * h ^ 2| ≤ 4 * h ^ 2 := by
      have hΔτ : (τ (s + h) - τ s) ^ 2 ≤ (1 / 16 : ℝ) * h ^ 2 := by
        calc (τ (s + h) - τ s) ^ 2 = |τ (s + h) - τ s| ^ 2 := (sq_abs _).symm
          _ ≤ ((1 / 4) * |h|) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _)
                (by simpa only [add_sub_cancel_left] using hlip (s + h) s) 2
          _ = (1 / 16 : ℝ) * h ^ 2 := by rw [mul_pow, sq_abs]; ring
      have hk_prod : |κ s₀' * κ s| ≤ 1 / 16 := by
        rw [abs_mul]
        exact (mul_le_mul hk_s0' hk_s (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hterm1 : |-25 * (τ (s + h) - τ s) ^ 2| ≤ (25 / 16 : ℝ) * h ^ 2 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 25),
          abs_of_nonneg (sq_nonneg (τ (s + h) - τ s))]
        linarith
      have hterm2 : |(1 + 10 * κ s₀' * κ s) * h ^ 2| ≤ (26 / 16 : ℝ) * h ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
        have h1_abs : |1 + 10 * κ s₀' * κ s| ≤ 26 / 16 := by
          have := abs_le.mp hk_prod
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact mul_le_mul_of_nonneg_right h1_abs (sq_nonneg _)
      exact (abs_add_le _ _).trans (by linarith [sq_nonneg h])
    calc 4 * |E| ≤ CE * |E| := mul_le_mul_of_nonneg_right hCE (abs_nonneg _)
      _ = |CE * E| := by rw [abs_mul, abs_of_pos (by linarith : 0 < CE)]
      _ = |E' + (-25 * (τ (s + h) - τ s) ^ 2 + (1 + 10 * κ s₀' * κ s) * h ^ 2)| := by
          rw [hid]; ring_nf
      _ ≤ |E'| + |-25 * (τ (s + h) - τ s) ^ 2 + (1 + 10 * κ s₀' * κ s) * h ^ 2| := abs_add_le _ _
      _ ≤ |E'| + 4 * h ^ 2 := add_le_add le_rfl hrem
  have hind : ∀ n : ℕ, ∀ s h : ℝ, s ∈ I → s + h ∈ I →
      |τ (s + h) - τ s - κ s * h| ≤ (1 / 4 : ℝ) ^ n * |h| + 2 * h ^ 2 := fun n ↦ by
    induction n with
    | zero =>
      intro s h hs _
      calc |τ (s + h) - τ s - κ s * h|
          ≤ |τ (s + h) - τ s| + |κ s * h| := abs_sub _ _
        _ = |τ (s + h) - τ s| + |κ s| * |h| := by rw [abs_mul]
        _ ≤ (1 / 4) * |h| + (1 / 4) * |h| := by
            gcongr
            · exact by simpa only [add_sub_cancel_left] using hlip (s + h) s
            · exact hκ_bnd s hs
        _ ≤ (1 / 4 : ℝ) ^ 0 * |h| + 2 * h ^ 2 := by
            norm_num; linarith [abs_nonneg h, sq_nonneg h]
    | succ n ih =>
      intro s h hs hsh
      obtain ⟨hs₀', hs₁', hδ'_bnd, h4E⟩ := hstep s h hs hsh
      have hih := ih (s' s) (s' (s + h) - s' s) hs₀' hs₁'
      have hδsq : (s' (s + h) - s' s) ^ 2 ≤ (88 / 100 : ℝ) ^ 2 * h ^ 2 := by
        calc (s' (s + h) - s' s) ^ 2 = |s' (s + h) - s' s| ^ 2 := (sq_abs _).symm
          _ ≤ ((88 / 100) * |h|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ'_bnd 2
          _ = (88 / 100 : ℝ) ^ 2 * h ^ 2 := by rw [mul_pow, sq_abs]
      have hp : 0 ≤ (1 / 4 : ℝ) ^ n := by positivity
      have h1 : (1 / 4 : ℝ) ^ n * |s' (s + h) - s' s| ≤ (1 / 4 : ℝ) ^ n * ((88 / 100) * |h|) :=
        mul_le_mul_of_nonneg_left hδ'_bnd hp
      have hpow : (1 / 4 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by ring
      rw [hpow]
      nlinarith [abs_nonneg h, sq_nonneg h]
  have hquad : ∀ s h : ℝ, s ∈ I → s + h ∈ I → |τ (s + h) - τ s - κ s * h| ≤ 2 * h ^ 2 := by
    intro s h hs hsh
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) ^ n * |h| + 2 * h ^ 2) atTop
        (𝓝 (0 * |h| + 2 * h ^ 2)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_const |h|).add tendsto_const_nhds
    rw [zero_mul, zero_add] at hlim
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hind n s h hs hsh)
  have hderiv : ∀ s ∈ Set.Ioo (-R) R, HasDerivAt τ (κ s) s := fun s hs ↦ by
    rw [hasDerivAt_iff_tendsto]
    have hs_I : s ∈ I := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    let δ : ℝ := min (r - s) (s + r)
    have hδ_pos : 0 < δ := lt_min (by linarith [hs.2]) (by linarith [hs.1])
    have hnonneg : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᶠ[𝓝 s]
        fun x' ↦ ‖x' - s‖⁻¹ * ‖τ x' - τ s - (x' - s) • κ s‖ :=
      Eventually.of_forall fun _ ↦ by positivity
    have hle : (fun x' ↦ ‖x' - s‖⁻¹ * ‖τ x' - τ s - (x' - s) • κ s‖) ≤ᶠ[𝓝 s]
        fun x' ↦ 2 * |x' - s| := by
      filter_upwards [Metric.ball_mem_nhds s hδ_pos] with x hx
      rw [Metric.mem_ball, Real.dist_eq] at hx
      have hx_lo : -(s + r) < x - s :=
        lt_of_le_of_lt (neg_le_neg (min_le_right (r - s) (s + r))) (abs_lt.mp hx).1
      have hx_hi : x - s < r - s := lt_of_lt_of_le (abs_lt.mp hx).2 (min_le_left (r - s) (s + r))
      have hx_I : x ∈ I := ⟨by linarith, by linarith⟩
      have hq := hquad s (x - s) hs_I (by simpa only [add_sub_cancel] using hx_I)
      have hnorm : ‖x - s‖⁻¹ * ‖τ x - τ s - (x - s) • κ s‖ =
          |x - s|⁻¹ * |τ (s + (x - s)) - τ s - κ s * (x - s)| := by
        simp only [Real.norm_eq_abs, smul_eq_mul, add_sub_cancel, mul_comm (κ s)]
      rw [hnorm]
      by_cases hxs : x = s
      · simp [hxs]
      · have hpos : 0 < |x - s| := abs_pos.mpr (sub_ne_zero.mpr hxs)
        calc |x - s|⁻¹ * |τ (s + (x - s)) - τ s - κ s * (x - s)|
            ≤ |x - s|⁻¹ * (2 * (x - s) ^ 2) :=
              mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hpos.le)
          _ = 2 * |x - s| := by
              rw [← sq_abs (x - s)]; field_simp [hpos.ne']
    have hlim : Tendsto (fun x : ℝ ↦ 2 * |x - s|) (𝓝 s) (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ ↦ 2 * |x - s|) (𝓝 s) (𝓝 (2 * |s - s|)) :=
        (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))).tendsto s
      simpa using ht
    exact squeeze_zero' hnonneg hle hlim
  have hdiff : DifferentiableOn ℝ τ (Set.Ioo (-R) R) := fun s hs ↦
    (hderiv s hs).differentiableAt.differentiableWithinAt
  have hderiv_cont : ContinuousOn (deriv τ) (Set.Ioo (-R) R) :=
    hκ_cont.continuousOn.congr fun s hs ↦ (hderiv s hs).deriv
  have hc1 : ContDiffOn ℝ 1 τ (Set.Ioo (-R) R) :=
    (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
      ⟨hdiff, fun h ↦ by simp at h, contDiffOn_zero.mpr hderiv_cont⟩
  exact ⟨κ, hκ_cont, hκ_bnd, hκ_eq, hderiv, hc1⟩

theorem stable_graph_contDiffOn_infty {μS μU r R : ℝ}
    (hμu_lo : 4.31 < μU) (hμu_hi : μU < 4.32) (hμs_lo : 0.862 < μS) (hμs_hi : μS < 0.864)
    (hr0 : 0 < r) (hr : r ≤ 1 / 500) (hR0 : 0 < R) (hRr : R < r)
    {τ : ℝ → ℝ} (hbound_τ : ∀ s : ℝ, |τ s| ≤ |s| / 4)
    (hlip : ∀ s₁ s₂ : ℝ, |τ s₁ - τ s₂| ≤ (1 / 4) * |s₁ - s₂|)
    (hinv_r : ∀ s : ℝ, |s| ≤ r →
      μU * τ s + 25 * (τ s) ^ 2 - s ^ 2 = τ (μS * s + 10 * s * τ s)) :
    ∃ κ : ℝ → ℝ, Continuous κ ∧
      (∀ s ∈ Set.Ioo (-R) R, HasDerivAt τ (κ s) s) ∧
      ContDiffOn ℝ ∞ τ (Set.Ioo (-R) R) := by
  obtain ⟨κ, hκ_cont, hκ_bnd, hκ_eq, hτ_deriv, hτ_c1⟩ :=
    stable_graph_c1 hμu_lo hμu_hi hμs_lo hμs_hi hr0 hr hR0 hRr hbound_τ hlip hinv_r
  let J := Set.Ioo (-R) R
  let g : ℝ → ℝ := fun s ↦ μS * s + 10 * s * τ s
  let g' : ℝ → ℝ := fun s ↦ μS + 10 * τ s + 10 * s * deriv τ s
  let V : Set ℝ := Set.Ioo (-1 / 3 : ℝ) (1 / 3)
  let N : ℝ → ℝ → ℝ := fun s w ↦ 2 * s + w * (μS + 10 * τ s)
  let D : ℝ → ℝ → ℝ := fun s w ↦ μU + 50 * τ s - 10 * s * w
  let Ψ : ℝ → ℝ → ℝ := fun s w ↦ N s w / D s w
  let Ψ₁ : ℝ → ℝ → ℝ := fun s w ↦
    ((2 + 10 * w * deriv τ s) * D s w - N s w * (50 * deriv τ s - 10 * w)) / (D s w) ^ 2
  let Ψ₂ : ℝ → ℝ → ℝ := fun s w ↦
    ((μS + 10 * τ s) * (μU + 50 * τ s) + 20 * s ^ 2) / (D s w) ^ 2
  have hJ_sub : ∀ s ∈ J, |s| ≤ 1 / 500 := fun s hs ↦
    (abs_lt.mpr hs).le.trans (hRr.le.trans hr)
  have hτ_small : ∀ s ∈ J, |τ s| ≤ 1 / 2000 := fun s hs ↦
    (hbound_τ s).trans (by linarith [hJ_sub s hs])
  have hκ_small : ∀ s ∈ J, |κ s| ≤ 1 / 4 := fun s hs ↦
    hκ_bnd s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hg_norm : ∀ s ∈ J, |g s| ≤ |s| := fun s hs ↦ by
    have hτ_le := abs_le.mp (hτ_small s hs)
    have hm : |μS + 10 * τ s| ≤ 87 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |g s| = |s| * |μS + 10 * τ s| := by rw [← abs_mul]; congr 1; simp [g]; ring
      _ ≤ |s| * (87 / 100) := mul_le_mul_of_nonneg_left hm (abs_nonneg s)
      _ ≤ |s| := by linarith [abs_nonneg s]
  have hg_maps : Set.MapsTo g J J := fun s hs ↦
    abs_lt.mp ((hg_norm s hs).trans_lt (abs_lt.mpr hs))
  have hτ_deriv' : ∀ s ∈ J, HasDerivAt τ (deriv τ s) s := fun s hs ↦ by
    rw [(hτ_deriv s hs).deriv]; exact hτ_deriv s hs
  have hg_deriv : ∀ s ∈ J, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hg1 : HasDerivAt (fun t ↦ μS * t) μS s := by
      simpa using (hasDerivAt_id s).const_mul μS
    have hg2 : HasDerivAt (fun t ↦ 10 * t) 10 s := by
      simpa using (hasDerivAt_id s).const_mul (10 : ℝ)
    have hg3 : HasDerivAt (fun t ↦ (10 * t) * τ t) (10 * τ s + (10 * s) * deriv τ s) s :=
      hg2.mul (hτ_deriv' s hs)
    convert hg1.add hg3 using 1
    dsimp [g']; ring
  have hg'_bnd : ∀ s ∈ J, |g' s| ≤ 1 := fun s hs ↦ by
    have hs_le := abs_le.mp (hJ_sub s hs)
    have hτ_le := abs_le.mp (hτ_small s hs)
    have hd_eq : deriv τ s = κ s := (hτ_deriv s hs).deriv
    have hk_le := abs_le.mp ((hd_eq ▸ hκ_small s hs))
    dsimp [g']
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hD_ge : ∀ s ∈ J, ∀ w ∈ V, 4 ≤ D s w := fun s hs w hw ↦ by
    have hs_le := abs_le.mp (hJ_sub s hs)
    have hτ_le := abs_le.mp (hτ_small s hs)
    dsimp [V] at hw
    dsimp [D]
    nlinarith [hw.1, hw.2]
  have hΨ₂_bnd : ∀ s ∈ J, ∀ w ∈ V, |Ψ₂ s w| ≤ 1 / 4 := fun s hs w hw ↦ by
    have hs_le := abs_le.mp (hJ_sub s hs)
    have hτ_le := abs_le.mp (hτ_small s hs)
    have hD4 := hD_ge s hs w hw
    have h2 : |μS + 10 * τ s| ≤ 87 / 100 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h3 : |μU + 50 * τ s| ≤ 44 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h23 : |(μS + 10 * τ s) * (μU + 50 * τ s)| ≤ (87 / 100) * (44 / 10) := by
      rw [abs_mul]; exact mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
    have hsq : |20 * s ^ 2| ≤ 1 / 1000 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hnum : |(μS + 10 * τ s) * (μU + 50 * τ s) + 20 * s ^ 2| ≤ 4 :=
      (abs_add_le _ _).trans (by linarith)
    dsimp [Ψ₂]
    rw [abs_div, abs_of_pos (by positivity : 0 < D s w ^ 2), div_le_iff₀ (by positivity)]
    nlinarith
  have hΨ_fd : ∀ s ∈ J, ∀ w ∈ V,
      HasFDerivAt (fun q : ℝ × ℝ ↦ Ψ q.1 q.2)
        (Ψ₁ s w • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Ψ₂ s w • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, w) := by
    intro s hs w hw
    have hfst : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, w) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hsnd : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, w) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    have hτq : HasFDerivAt (fun q : ℝ × ℝ ↦ τ q.1)
        (deriv τ s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, w) :=
      (hτ_deriv' s hs).comp_hasFDerivAt (s, w) hfst
    have hNq := (hfst.const_mul (2 : ℝ)).add (hsnd.mul ((hτq.const_mul (10 : ℝ)).const_add μS))
    have hDq := ((hτq.const_mul (50 : ℝ)).const_add μU).sub ((hfst.mul hsnd).const_mul (10 : ℝ))
    have hD_ne : D s w ≠ 0 := by linarith [hD_ge s hs w hw]
    have hDinv := ((hasDerivAt_id (D s w)).inv hD_ne).comp_hasFDerivAt_of_eq (s, w) hDq
      (by simp [D, mul_assoc])
    have hprod := hNq.mul hDinv
    have hprod' := hprod.congr_fderiv (show _ =
        Ψ₁ s w • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Ψ₂ s w • ContinuousLinearMap.snd ℝ ℝ ℝ by
      apply ContinuousLinearMap.ext; rintro ⟨ds, dw⟩
      simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Function.comp_apply, Pi.mul_apply, Pi.add_apply,
        Pi.sub_apply, Pi.inv_apply, id_eq, smul_eq_mul, Ψ₁, Ψ₂, N, D]
      field_simp [hD_ne]; ring)
    have hΨ_eq : (fun q : ℝ × ℝ ↦ Ψ q.1 q.2) =
        ((fun q : ℝ × ℝ ↦ 2 * q.1) +
          (fun q : ℝ × ℝ ↦ q.2) * fun x : ℝ × ℝ ↦ μS + 10 * τ x.1) *
          (id⁻¹ ∘ ((fun x : ℝ × ℝ ↦ μU + 50 * τ x.1) -
            fun y : ℝ × ℝ ↦ 10 * ((fun q : ℝ × ℝ ↦ q.1) * fun q : ℝ × ℝ ↦ q.2) y)) :=
      funext fun q ↦ by simp [Ψ, N, D, div_eq_mul_inv, mul_assoc]
    rw [hΨ_eq]
    exact hprod'
  have hτ_cont_J : ContinuousOn τ J := hτ_c1.continuousOn
  have hdτ_cont_J : ContinuousOn (deriv τ) J :=
    hκ_cont.continuousOn.congr fun s hs ↦ (hτ_deriv s hs).deriv
  have hfst_maps : Set.MapsTo Prod.fst (J ×ˢ V) J := fun _ hq ↦ hq.1
  have hD_cont_prod : ContinuousOn (fun q : ℝ × ℝ ↦ D q.1 q.2) (J ×ˢ V) :=
    (continuousOn_const.add (continuousOn_const.mul
      (hτ_cont_J.comp continuousOn_fst hfst_maps))).sub
      ((continuousOn_const.mul continuousOn_fst).mul continuousOn_snd)
  have hN_cont_prod : ContinuousOn (fun q : ℝ × ℝ ↦ N q.1 q.2) (J ×ˢ V) :=
    (continuousOn_const.mul continuousOn_fst).add (continuousOn_snd.mul
      (continuousOn_const.add (continuousOn_const.mul
        (hτ_cont_J.comp continuousOn_fst hfst_maps))))
  have hdτ_cont_prod : ContinuousOn (fun q : ℝ × ℝ ↦ deriv τ q.1) (J ×ˢ V) :=
    hdτ_cont_J.comp continuousOn_fst hfst_maps
  have hΨ₁_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Ψ₁ q.1 q.2) (J ×ˢ V) := by
    refine ContinuousOn.div ?_ (hD_cont_prod.pow 2) fun q hq ↦
      pow_ne_zero 2 (by linarith [hD_ge q.1 hq.1 q.2 hq.2])
    exact ((continuousOn_const.add
      ((continuousOn_const.mul continuousOn_snd).mul hdτ_cont_prod)).mul hD_cont_prod).sub
      (hN_cont_prod.mul ((continuousOn_const.mul hdτ_cont_prod).sub
        (continuousOn_const.mul continuousOn_snd)))
  have hΨ₂_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Ψ₂ q.1 q.2) (J ×ˢ V) := by
    refine ContinuousOn.div ?_ (hD_cont_prod.pow 2) fun q hq ↦
      pow_ne_zero 2 (by linarith [hD_ge q.1 hq.1 q.2 hq.2])
    exact ((continuousOn_const.add (continuousOn_const.mul
      (hτ_cont_J.comp continuousOn_fst hfst_maps))).mul
      (continuousOn_const.add (continuousOn_const.mul
        (hτ_cont_J.comp continuousOn_fst hfst_maps)))).add
      (continuousOn_const.mul (continuousOn_fst.pow 2))
  have hκ_V : ∀ s ∈ J, κ s ∈ V := fun s hs ↦ by
    have h := abs_le.mp (hκ_small s hs); exact ⟨by linarith, by linarith⟩
  have hκ_eq_Ψ : ∀ s ∈ J, κ s = Ψ s (κ (g s)) := fun s hs ↦ by
    have hs_I : s ∈ Set.Icc (-r) r := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := hκ_eq s hs_I
    have hD_pos : 0 < D s (κ (g s)) := by
      linarith [hD_ge s hs (κ (g s)) (hκ_V (g s) (hg_maps hs))]
    dsimp [Ψ, N, D]
    rw [eq_div_iff hD_pos.ne']
    change κ s * (μU + 50 * τ s - 10 * s * κ (g s)) = 2 * s + κ (g s) * (μS + 10 * τ s)
    dsimp [g] at h1 ⊢
    linarith
  obtain ⟨hκ_deriv, hκ'_cont, hκ'_eq⟩ := contraction_hasDerivAt_of_fixedPt (V := V)
    (Ψ := Ψ) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂) hR0 (convex_Ioo (-1 / 3 : ℝ) (1 / 3))
    hκ_cont.continuousOn hκ_V hg_norm hg_deriv (by
      dsimp [g']
      exact ((continuousOn_const.add (continuousOn_const.mul hτ_cont_J)).add
        ((continuousOn_const.mul continuousOn_id).mul hdτ_cont_J)))
    hg'_bnd hΨ_fd hΨ₁_cont hΨ₂_cont hΨ₂_bnd hκ_eq_Ψ
  have hτ_nat : ∀ n : ℕ, ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) τ J := by
    intro n
    induction n with
    | zero => simpa using hτ_c1
    | succ n ih =>
      have ih' : ContDiffOn ℝ ((n : ℕ∞ω) + 1) τ J := by
        simpa [Nat.cast_add, Nat.cast_one] using ih
      have hτ_n : ContDiffOn ℝ n τ J := ih'.of_le (by simp)
      have hdτ_n : ContDiffOn ℝ n (deriv τ) J :=
        ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp ih').2.2
      have hκ_n : ContDiffOn ℝ n κ J := hdτ_n.congr fun s hs ↦ (hτ_deriv s hs).deriv.symm
      have hg_n : ContDiffOn ℝ n g J :=
        (contDiffOn_const.mul contDiffOn_id).add ((contDiffOn_const.mul contDiffOn_id).mul hτ_n)
      have hκg_n : ContDiffOn ℝ n (fun s ↦ κ (g s)) J := hκ_n.comp hg_n hg_maps
      have hg'_n : ContDiffOn ℝ n g' J :=
        (contDiffOn_const.add (contDiffOn_const.mul hτ_n)).add
          ((contDiffOn_const.mul contDiffOn_id).mul hdτ_n)
      have hD_n : ContDiffOn ℝ n (fun s ↦ D s (κ (g s))) J :=
        (contDiffOn_const.add (contDiffOn_const.mul hτ_n)).sub
          ((contDiffOn_const.mul contDiffOn_id).mul hκg_n)
      have hN_n : ContDiffOn ℝ n (fun s ↦ N s (κ (g s))) J :=
        (contDiffOn_const.mul contDiffOn_id).add
          (hκg_n.mul (contDiffOn_const.add (contDiffOn_const.mul hτ_n)))
      have hD_ne : ∀ s ∈ J, (D s (κ (g s))) ^ 2 ≠ 0 := fun s hs ↦ pow_ne_zero 2 (by
        have h := hD_ge s hs (κ (g s)) (hκ_V (g s) (hg_maps hs))
        linarith)
      have hA₁_n : ContDiffOn ℝ n (fun s ↦ Ψ₁ s (κ (g s))) J := by
        refine ContDiffOn.div ?_ (hD_n.pow 2) hD_ne
        exact ((contDiffOn_const.add
          ((contDiffOn_const.mul hκg_n).mul hdτ_n)).mul hD_n).sub
          (hN_n.mul ((contDiffOn_const.mul hdτ_n).sub (contDiffOn_const.mul hκg_n)))
      have hB₁_n : ContDiffOn ℝ n (fun s ↦ Ψ₂ s (κ (g s)) * g' s) J := by
        refine (ContDiffOn.div ?_ (hD_n.pow 2) hD_ne).mul hg'_n
        exact ((contDiffOn_const.add (contDiffOn_const.mul hτ_n)).mul
          (contDiffOn_const.add (contDiffOn_const.mul hτ_n))).add
          (contDiffOn_const.mul (contDiffOn_id.pow 2))
      have hB₁_bnd : ∀ s ∈ J, |Ψ₂ s (κ (g s)) * g' s| ≤ 1 / 4 := fun s hs ↦ by
        rw [abs_mul]
        have h2 := hΨ₂_bnd s hs (κ (g s)) (hκ_V (g s) (hg_maps hs))
        exact (mul_le_mul h2 (hg'_bnd s hs) (abs_nonneg _) (by norm_num)).trans_eq (mul_one _)
      have hg'_bnd_n : 1 ≤ n → ∀ s ∈ J, |deriv g s| ≤ 1 := fun _ s hs ↦ by
        rw [(hg_deriv s hs).deriv]; exact hg'_bnd s hs
      have hderiv_κ_n : ContDiffOn ℝ n (deriv κ) J :=
        linear_contraction_contDiffOn n hR0 hA₁_n hB₁_n hg_n hg_norm hg'_bnd_n hB₁_bnd
          hκ'_cont hκ'_eq
      have hκ_succ : ContDiffOn ℝ ((n : ℕ∞ω) + 1) κ J :=
        (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
          ⟨fun s hs ↦ (hκ_deriv s hs).differentiableAt.differentiableWithinAt,
            fun h ↦ by simp at h, hderiv_κ_n⟩
      have hdτ_succ : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) (deriv τ) J := by
        have hκ_succ' : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) κ J := by
          simpa [Nat.cast_add, Nat.cast_one] using hκ_succ
        exact hκ_succ'.congr fun s hs ↦ (hτ_deriv s hs).deriv
      have hdiff_τ : DifferentiableOn ℝ τ J := fun s hs ↦
        (hτ_deriv s hs).differentiableAt.differentiableWithinAt
      have hτ_succ : ContDiffOn ℝ (((n + 1 : ℕ) : ℕ∞ω) + 1) τ J :=
        (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mpr
          ⟨hdiff_τ, fun h ↦ by simp at h, hdτ_succ⟩
      simpa [Nat.cast_add, Nat.cast_one] using hτ_succ
  have hτ_infty : ContDiffOn ℝ ∞ τ J := by
    rw [contDiffOn_infty]
    intro m
    rcases m with _ | n
    · exact (hτ_nat 0).of_le (by simp)
    · exact hτ_nat n
  exact ⟨κ, hκ_cont, hτ_deriv, hτ_infty⟩

end Papers.arxiv_2408_11256

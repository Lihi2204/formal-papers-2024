module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinlong Lin, Yang Liu, Jianquan Lu, Weihua
   Gui, "Predefined-time distributed non-convex optimization via a time-base generator",
   arXiv:2409.03188, https://arxiv.org/abs/2409.03188. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.ODE.Gronwall

/-!
# Nonautonomous Banach-Space ODE Existence and Uniqueness on `[0, ∞)` and `[0, t_p)`

Extension of local compact-interval Picard–Lindelöf flows (`ODE.nonautFlow`) to half-open
predefined-time intervals `[0, t_p)` (`t_p > 0`) and global intervals `[0, ∞)` for nonautonomous
Banach-space initial-value problems `x'(t) = F(t, x(t))`, `x(0) = x₀`.
-/

public section

namespace Papers.arxiv_2409_03188

open Filter Function Set
open scoped Topology

section NonautonomousBanachIVP

private lemma hasDerivAt_ite_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : ℝ → E} {v : E} (h0 : g₁ 0 = g₂ 0) (hg₁ : HasDerivAt g₁ v 0)
    (hg₂ : HasDerivAt g₂ v 0) : HasDerivAt (fun s ↦ if 0 ≤ s then g₁ s else g₂ s) v 0 := by
  have hr : HasDerivWithinAt (fun s ↦ if 0 ≤ s then g₁ s else g₂ s) v (Ici 0) 0 :=
    hg₁.hasDerivWithinAt.congr (fun s hs ↦ by simp [Set.mem_Ici.mp hs]) (by simp)
  have hl : HasDerivWithinAt (fun s ↦ if 0 ≤ s then g₁ s else g₂ s) v (Iic 0) 0 :=
    hg₂.hasDerivWithinAt.congr (fun s hs ↦ by
      rcases lt_or_eq_of_le hs with hlt | rfl
      · simp [hlt.not_ge]
      · simp [h0]) (by simp [h0])
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]; exact hl.union hr

private noncomputable def clampField {E : Type*} (F : ℝ → E → E) (T s : ℝ) (x : E) : E :=
  F (max (min s T) 0) x

private lemma continuousOn_clampField {E : Type*} [TopologicalSpace E] {F : ℝ → E → E} {tp T : ℝ}
    (hT0 : 0 ≤ T) (hTtp : T < tp) (hF_cont : ContinuousOn (uncurry F) (Ico (0 : ℝ) tp ×ˢ univ)) :
    ContinuousOn (uncurry (clampField F T)) (Icc (-1) T ×ˢ univ) := by
  have hsub : Icc (0 : ℝ) T ×ˢ (univ : Set E) ⊆ Ico 0 tp ×ˢ univ :=
    prod_mono_left fun _ hr ↦ ⟨hr.1, hr.2.trans_lt hTtp⟩
  exact ((hF_cont.mono hsub).comp_continuous
    (((continuous_fst.min continuous_const).max continuous_const).prodMk continuous_snd)
    fun p ↦ ⟨⟨le_max_right _ _, max_le (min_le_right _ _) hT0⟩, mem_univ _⟩).continuousOn

/-- Existence and uniqueness on `[0, t_p)` (`t_p > 0`) for a nonautonomous Banach-space ODE whose
vector field is continuous on `[0, t_p) × E` and globally Lipschitz in state on every compact
`[0, T]` with `0 ≤ T < t_p`. -/
theorem existsUnique_nonautODE_Ico {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {tp : ℝ} (htp : 0 < tp)
    (hF_cont : ContinuousOn (uncurry F) (Ico (0 : ℝ) tp ×ˢ univ))
    (hF_lip : ∀ T : ℝ, 0 ≤ T → T < tp → ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ x y : E,
      ‖F t x - F t y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ (∀ t ∈ Ico (0 : ℝ) tp, HasDerivAt γ (F t (γ t)) t) ∧
      ∀ γ' : ℝ → E, γ' 0 = x₀ → (∀ t ∈ Ico (0 : ℝ) tp, HasDerivAt γ' (F t (γ' t)) t) →
        ∀ t ∈ Ico (0 : ℝ) tp, γ' t = γ t := by
  have hclip_lip : ∀ {T : ℝ}, 0 ≤ T → T < tp → ∃ K : ℝ, ∀ s ∈ Icc (-1) T, ∀ x y : E,
      ‖clampField F T s x - clampField F T s y‖ ≤ K * ‖x - y‖ := fun {T} hT0 hTtp ↦ by
    obtain ⟨K, hK⟩ := hF_lip T hT0 hTtp
    exact ⟨K, fun s _ x y ↦ hK (max (min s T) 0) ⟨le_max_right _ _,
      max_le (min_le_right _ _) hT0⟩ x y⟩
  let solCut : ℝ → ℝ → E := fun T ↦ ODE.nonautFlow (clampField F T) (-1) T 0 x₀
  have hsol_compat : ∀ {T₁ T₂ s : ℝ}, 0 ≤ T₁ → T₁ ≤ T₂ → T₂ < tp → s ∈ Icc (-1) T₁ →
      solCut T₂ s = solCut T₁ s := fun {T₁ T₂ s} hT₁ h12 hT₂ hs ↦ by
    obtain ⟨K, hK⟩ := hclip_lip (hT₁.trans h12) hT₂
    have hcont₂ := continuousOn_clampField (hT₁.trans h12) hT₂ hF_cont
    have ht₀₂ : (0 : ℝ) ∈ Icc (-1) T₂ := ⟨by norm_num, hT₁.trans h12⟩
    exact ODE.eq_nonautFlow_of_hasDerivAt ⟨by norm_num, hT₁⟩
      (continuousOn_clampField hT₁ (h12.trans_lt hT₂) hF_cont)
      (fun r hr x y ↦ by
        have hcl : ∀ z, clampField F T₂ r z = clampField F T₁ r z := fun z ↦ by
          simp [clampField, min_eq_left hr.2, min_eq_left (hr.2.trans h12)]
        simpa only [hcl] using hK r ⟨hr.1, hr.2.trans h12⟩ x y)
      ((ODE.continuousOn_nonautFlow ht₀₂ hcont₂ hK x₀).mono (Icc_subset_Icc le_rfl h12))
      (ODE.nonautFlow_init (clampField F T₂) ht₀₂ x₀)
      (fun r hr ↦ by
        have hderiv := ODE.hasDerivAt_nonautFlow ht₀₂ hcont₂ hK x₀ ⟨hr.1, hr.2.trans_le h12⟩
        have hcl : clampField F T₂ r (solCut T₂ r) = clampField F T₁ r (solCut T₂ r) := by
          simp [clampField, min_eq_left hr.2.le, min_eq_left (hr.2.le.trans h12)]
        rwa [hcl] at hderiv) hs
  let γ : ℝ → E := fun t ↦ solCut ((max t 0 + tp) / 2) t
  have hγ_eq_cut : ∀ {T s : ℝ}, 0 ≤ T → T < tp → s ∈ Ioo (-1) T → γ s = solCut T s :=
    fun {T s} hT0 hTtp hs ↦ by
      set Ts := (max s 0 + tp) / 2 with hTs; set Tm := max T Ts
      have hTs0 : 0 ≤ Ts := by positivity
      have hTstp : Ts < tp := by linarith [hTs, max_le hs.2.le hT0]
      have hTm : Tm < tp := max_lt hTtp hTstp
      exact (hsol_compat hTs0 (le_max_right T Ts) hTm
        ⟨hs.1.le, by linarith [hTs, le_max_left s 0]⟩).symm.trans
        (hsol_compat hT0 (le_max_left T Ts) hTm (Ioo_subset_Icc_self hs))
  refine ⟨γ, ?_, ?_, ?_⟩
  · have h0_mem : (0 : ℝ) ∈ Icc (-1) (tp / 2) := ⟨by norm_num, by linarith⟩
    simpa [γ, solCut] using ODE.nonautFlow_init (clampField F (tp / 2)) h0_mem x₀
  · intro t ht
    set T := (t + tp) / 2 with hT
    have hT0 : 0 ≤ T := by linarith [hT, ht.1]
    have hTtp : T < tp := by linarith [hT, ht.2]
    have ht_mem : t ∈ Ioo (-1) T := ⟨by linarith [ht.1], by linarith [hT, ht.2]⟩
    obtain ⟨K, hK⟩ := hclip_lip hT0 hTtp
    have hbase := ODE.hasDerivAt_nonautFlow ⟨by norm_num, hT0⟩
      (continuousOn_clampField hT0 hTtp hF_cont) hK x₀ ht_mem
    have hcl : clampField F T t (solCut T t) = F t (γ t) := by
      rw [← hγ_eq_cut hT0 hTtp ht_mem]; simp [clampField, min_eq_left ht_mem.2.le, max_eq_left ht.1]
    rw [hcl] at hbase
    refine hbase.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs; exact hγ_eq_cut hT0 hTtp hs
  · intro γ' hγ'0 hγ'_deriv t ht
    set T := (t + tp) / 2 with hT
    have hT0 : 0 ≤ T := by linarith [hT, ht.1]
    have hTtp : T < tp := by linarith [hT, ht.2]
    obtain ⟨K, hK⟩ := hclip_lip hT0 hTtp
    have hcontT := continuousOn_clampField hT0 hTtp hF_cont
    let γ'_ext : ℝ → E := fun s ↦ if 0 ≤ s then γ' s else solCut T s
    have hγ'0_eq : γ' 0 = solCut T 0 :=
      hγ'0.trans (ODE.nonautFlow_init (clampField F T) ⟨by norm_num, hT0⟩ x₀).symm
    have hderiv_ext : ∀ s ∈ Ioo (-1) T,
        HasDerivAt γ'_ext (clampField F T s (γ'_ext s)) s := fun s hs ↦ by
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · have h : HasDerivAt (solCut T) (clampField F T s (solCut T s)) s :=
          ODE.hasDerivAt_nonautFlow ⟨by norm_num, hT0⟩ hcontT hK x₀ hs
        rw [← show γ'_ext s = solCut T s by simp [γ'_ext, hlt.not_ge]] at h
        refine h.congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hlt] with r hr; simp [γ'_ext, hr.not_ge]
      · have h0_sol : HasDerivAt (solCut T) (clampField F T 0 (solCut T 0)) 0 :=
          ODE.hasDerivAt_nonautFlow ⟨by norm_num, hT0⟩ hcontT hK x₀
            ⟨by norm_num, by linarith [hT, ht.1]⟩
        exact hasDerivAt_ite_nonneg hγ'0_eq
          (by simpa [γ'_ext, clampField, min_eq_right hT0] using hγ'_deriv 0 ⟨le_rfl, htp⟩)
          (by simpa [γ'_ext, hγ'0_eq] using h0_sol)
      · have hpos : (0 : ℝ) ≤ s := hgt.le
        have heq_s : γ'_ext s = γ' s := by simp [γ'_ext, hpos]
        have h : HasDerivAt γ' (clampField F T s (γ'_ext s)) s := by
          rw [heq_s]; simpa [clampField, min_eq_left hs.2.le, max_eq_left hpos] using
            hγ'_deriv s ⟨hpos, hs.2.trans hTtp⟩
        refine h.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hgt] with r hr; simp [γ'_ext, hr.le]
    have hcont_ext : ContinuousOn γ'_ext (Icc (-1) T) := by
      have hleft : ContinuousOn γ'_ext (Icc (-1) 0) :=
        ((ODE.continuousOn_nonautFlow ⟨by norm_num, hT0⟩ hcontT hK x₀).mono
          (Icc_subset_Icc le_rfl hT0)).congr fun s hs ↦ by
            rcases lt_or_eq_of_le hs.2 with hlt | rfl
            · simp only [γ'_ext, hlt.not_ge, ↓reduceIte]; rfl
            · simp only [γ'_ext, le_rfl, ↓reduceIte, hγ'0_eq]; rfl
      have hright : ContinuousOn γ'_ext (Icc 0 T) := fun s hs ↦
        ((hγ'_deriv s ⟨hs.1, hs.2.trans_lt hTtp⟩).continuousAt.continuousWithinAt).congr
          (fun r hr ↦ by simp [γ'_ext, hr.1]) (by simp [γ'_ext, hs.1])
      rw [← Icc_union_Icc_eq_Icc (by norm_num) hT0]
      exact ContinuousOn.union_of_isClosed hleft hright isClosed_Icc isClosed_Icc
    have heq := ODE.eq_nonautFlow_of_hasDerivAt (x₀ := x₀) ⟨by norm_num, hT0⟩ hcontT hK
      hcont_ext (by simp [γ'_ext, hγ'0]) hderiv_ext ⟨by linarith [ht.1], by linarith [hT, ht.2]⟩
    have hγt : γ t = ODE.nonautFlow (clampField F T) (-1) T 0 x₀ t :=
      hγ_eq_cut hT0 hTtp ⟨by linarith [ht.1], by linarith [hT, ht.2]⟩
    rw [← hγt] at heq; simpa [γ'_ext, ht.1] using heq

/-- Existence and uniqueness on `[0, ∞)` for a nonautonomous Banach-space ODE whose vector field
is continuous on `[0, ∞) × E` and globally Lipschitz in state on every compact `[0, T]`. -/
theorem existsUnique_nonautODE_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E}
    (hF_cont : ContinuousOn (uncurry F) (Ici (0 : ℝ) ×ˢ univ))
    (hF_lip : ∀ T : ℝ, 0 ≤ T → ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ x y : E,
      ‖F t x - F t y‖ ≤ K * ‖x - y‖) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (F t (γ t)) t) ∧
      ∀ γ' : ℝ → E, γ' 0 = x₀ → (∀ t : ℝ, 0 ≤ t → HasDerivAt γ' (F t (γ' t)) t) →
        ∀ t : ℝ, 0 ≤ t → γ' t = γ t := by
  have hex : ∀ B : ℝ, 0 < B → ∃ γB : ℝ → E, γB 0 = x₀ ∧
      (∀ t ∈ Ico (0 : ℝ) B, HasDerivAt γB (F t (γB t)) t) ∧
      ∀ γ' : ℝ → E, γ' 0 = x₀ → (∀ t ∈ Ico (0 : ℝ) B, HasDerivAt γ' (F t (γ' t)) t) →
        ∀ t ∈ Ico (0 : ℝ) B, γ' t = γB t := fun B hB ↦
    existsUnique_nonautODE_Ico hB (hF_cont.mono (prod_mono_left fun _ ht ↦ ht.1))
      (fun T hT _ ↦ hF_lip T hT) x₀
  choose sol hsol0 hsol_deriv hsol_uniq using hex
  let γ : ℝ → E :=
    fun t ↦ if 0 ≤ t then sol (max t 0 + 1) (by positivity) t else sol 1 zero_lt_one t
  have hcompat : ∀ {B₁ B₂ s : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂),
      s ∈ Ico 0 B₁ → B₁ ≤ B₂ → sol B₂ hB₂ s = sol B₁ hB₁ s :=
    fun {B₁ B₂ s} hB₁ hB₂ hs h12 ↦ hsol_uniq _ hB₁ _ (hsol0 _ hB₂)
      (fun r hr ↦ hsol_deriv _ hB₂ r ⟨hr.1, hr.2.trans_le h12⟩) s hs
  have hγ0 : γ 0 = x₀ := by simp [γ, hsol0 1 zero_lt_one]
  have hγ_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (F t (γ t)) t := fun t ht ↦ by
    set B := t + 2 with hB; have hBpos : 0 < B := by linarith [hB, ht]
    have heq_Ico : ∀ s ∈ Ico (0 : ℝ) (t + 1), γ s = sol B hBpos s := fun s hs ↦ by
      have h1 : γ s = sol (max s 0 + 1) (by positivity) s :=
        ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h
      have hB1 : 0 < max s 0 + 1 := by linarith [le_max_right s 0]
      have hle : max s 0 + 1 ≤ B := by rw [max_eq_left hs.1]; linarith [hB, hs.2]
      exact h1.trans (hcompat hB1 hBpos ⟨hs.1, by linarith [le_max_left s 0]⟩ hle).symm
    have hγt : γ t = sol B hBpos t := heq_Ico t ⟨ht, by linarith⟩
    rcases eq_or_lt_of_le ht with rfl | hpos
    · have h0_sol : HasDerivAt (sol 1 zero_lt_one) (F 0 (γ 0)) 0 := by
        simpa [hγ0, hsol0 1 zero_lt_one] using hsol_deriv 1 zero_lt_one 0 ⟨le_rfl, zero_lt_one⟩
      have hr : HasDerivWithinAt γ (F 0 (γ 0)) (Ici 0) 0 :=
        h0_sol.hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE zero_lt_one) fun s hs ↦
            (heq_Ico s ⟨hs.1, by linarith [hs.2]⟩).trans
              (hcompat zero_lt_one hBpos hs (by linarith [hB])))
          (by simp [hγ0, hsol0 1 zero_lt_one])
      have hl : HasDerivWithinAt γ (F 0 (γ 0)) (Iic 0) 0 :=
        h0_sol.hasDerivWithinAt.congr (fun s hs ↦ by
          rcases lt_or_eq_of_le hs with hlt | rfl
          · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge
          · simp [hγ0, hsol0 1 zero_lt_one]) (by simp [hγ0, hsol0 1 zero_lt_one])
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]; exact hl.union hr
    · have hbase : HasDerivAt (sol B hBpos) (F t (γ t)) t := by
        rw [hγt]; exact hsol_deriv B hBpos t ⟨ht, by linarith [hB]⟩
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hpos (by linarith : t < t + 1)] with s hs
      exact heq_Ico s ⟨hs.1.le, hs.2⟩
  refine ⟨γ, hγ0, hγ_deriv, fun γ' hγ'0 hγ'_deriv t ht ↦ ?_⟩
  exact (hsol_uniq (t + 1) (by linarith) γ' hγ'0 (fun s hs ↦ hγ'_deriv s hs.1)
    t ⟨ht, by linarith⟩).trans (hsol_uniq (t + 1) (by linarith) γ hγ0
      (fun s hs ↦ hγ_deriv s hs.1) t ⟨ht, by linarith⟩).symm

private noncomputable def radialClamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

private lemma radialClamp_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialClamp R x = x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma norm_radialClamp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialClamp R x‖ ≤ min R ‖x‖ := by
  by_cases hx : ‖x‖ ≤ R
  · rw [radialClamp_eq_self hx]
    exact le_min hx le_rfl
  · have hRx : R < ‖x‖ := lt_of_not_ge hx
    have hx_pos : 0 < ‖x‖ := hR.trans_lt hRx
    have hcl : radialClamp R x = (R / ‖x‖) • x := ite_eq_right_iff.mpr fun h ↦ absurd h hx
    rw [hcl, norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le),
      div_mul_cancel₀ R hx_pos.ne']
    exact le_min le_rfl hRx.le

private lemma lipschitz_radialClamp_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {x y : E} (hyx : ‖y‖ ≤ ‖x‖) :
    ‖radialClamp R x - radialClamp R y‖ ≤ 2 * ‖x - y‖ := by
  by_cases hx : ‖x‖ ≤ R
  · rw [radialClamp_eq_self hx, radialClamp_eq_self (hyx.trans hx)]
    linarith [norm_nonneg (x - y)]
  · have hRx : R < ‖x‖ := lt_of_not_ge hx
    have hx_pos : 0 < ‖x‖ := hR.trans hRx
    have hclx : radialClamp R x = (R / ‖x‖) • x := ite_eq_right_iff.mpr fun h ↦ absurd h hx
    by_cases hy : ‖y‖ ≤ R
    · rw [hclx, radialClamp_eq_self hy]
      have hid : (R / ‖x‖) • x - y = (x - y) - ((‖x‖ - R) / ‖x‖) • x := by
        have h1 : (1 : ℝ) - (‖x‖ - R) / ‖x‖ = R / ‖x‖ := by
          field_simp [hx_pos.ne']
          ring
        rw [← h1, sub_smul, one_smul]
        abel
      have hpos1 : 0 ≤ (‖x‖ - R) / ‖x‖ := div_nonneg (sub_nonneg.mpr hRx.le) hx_pos.le
      calc ‖(R / ‖x‖) • x - y‖
          = ‖(x - y) - ((‖x‖ - R) / ‖x‖) • x‖ := by rw [hid]
        _ ≤ ‖x - y‖ + ‖((‖x‖ - R) / ‖x‖) • x‖ := norm_sub_le _ _
        _ = ‖x - y‖ + (‖x‖ - R) := by
          rw [norm_smul, Real.norm_of_nonneg hpos1, div_mul_cancel₀ _ hx_pos.ne']
        _ ≤ ‖x - y‖ + (‖x‖ - ‖y‖) := by linarith
        _ ≤ ‖x - y‖ + ‖x - y‖ := by gcongr; exact norm_sub_norm_le x y
        _ = 2 * ‖x - y‖ := by ring
    · have hRy : R < ‖y‖ := lt_of_not_ge hy
      have hy_pos : 0 < ‖y‖ := hR.trans hRy
      have hcly : radialClamp R y = (R / ‖y‖) • y := ite_eq_right_iff.mpr fun h ↦ absurd h hy
      rw [hclx, hcly]
      have hid : (R / ‖x‖) • x - (R / ‖y‖) • y =
          (R / ‖y‖) • (x - y) - (R / ‖y‖ - R / ‖x‖) • x := by
        rw [smul_sub, sub_smul]
        abel
      have hsub_nonneg : 0 ≤ R / ‖y‖ - R / ‖x‖ :=
        sub_nonneg.mpr (div_le_div_of_nonneg_left hR.le hy_pos hyx)
      have hRy_le : R / ‖y‖ ≤ 1 := (div_le_one hy_pos).mpr hRy.le
      have hnorm2 : ‖(R / ‖y‖ - R / ‖x‖) • x‖ = (R / ‖y‖) * (‖x‖ - ‖y‖) := by
        rw [norm_smul, Real.norm_of_nonneg hsub_nonneg, sub_mul, div_mul_cancel₀ _ hx_pos.ne',
          mul_sub, div_mul_cancel₀ _ hy_pos.ne']
      calc ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖
          = ‖(R / ‖y‖) • (x - y) - (R / ‖y‖ - R / ‖x‖) • x‖ := by rw [hid]
        _ ≤ ‖(R / ‖y‖) • (x - y)‖ + ‖(R / ‖y‖ - R / ‖x‖) • x‖ := norm_sub_le _ _
        _ = (R / ‖y‖) * ‖x - y‖ + (R / ‖y‖) * (‖x‖ - ‖y‖) := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hy_pos.le), hnorm2]
        _ ≤ 1 * ‖x - y‖ + 1 * ‖x - y‖ := by
          gcongr
          exact norm_sub_norm_le x y
        _ = 2 * ‖x - y‖ := by ring

private lemma lipschitz_radialClamp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) :
    ∀ x y : E, ‖radialClamp R x - radialClamp R y‖ ≤ 2 * ‖x - y‖ := fun x y ↦ by
  rcases le_total ‖y‖ ‖x‖ with hyx | hxy
  · exact lipschitz_radialClamp_of_le hR hyx
  · rw [norm_sub_rev (radialClamp R x), norm_sub_rev x y]
    exact lipschitz_radialClamp_of_le hR hxy

private lemma gronwallBound_le_add_mul_exp {δ K ε τ T : ℝ}
    (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) :
    gronwallBound δ K ε τ ≤ (δ + ε * T) * Real.exp (K * T) := by
  have hstep : gronwallBound δ K ε τ ≤ (δ + ε * τ) * Real.exp (K * τ) := by
    rcases eq_or_lt_of_le hK with rfl | hKpos
    · rw [gronwallBound_K0, zero_mul, Real.exp_zero, mul_one]
    · rw [gronwallBound_of_K_ne_0 hKpos.ne']
      have hexp1 : -(K * τ) + 1 ≤ Real.exp (-(K * τ)) := Real.add_one_le_exp (-(K * τ))
      have hexp2 : (-(K * τ) + 1) * Real.exp (K * τ) ≤
          Real.exp (-(K * τ)) * Real.exp (K * τ) :=
        mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le
      have hexp3 : Real.exp (-(K * τ)) * Real.exp (K * τ) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hexp_sub : Real.exp (K * τ) - 1 ≤ K * τ * Real.exp (K * τ) := by linarith
      have hterm : ε / K * (Real.exp (K * τ) - 1) ≤ ε * τ * Real.exp (K * τ) := by
        calc ε / K * (Real.exp (K * τ) - 1)
            ≤ ε / K * (K * τ * Real.exp (K * τ)) := by gcongr
          _ = ε * τ * Real.exp (K * τ) := by field_simp [hKpos.ne']
      linarith
  exact hstep.trans (mul_le_mul
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hτT hε))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτT hK))
    (Real.exp_pos _).le (add_nonneg hδ (mul_nonneg hε (hτ0.trans hτT))))

private lemma existsUnique_clampedODE_Ico
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E} {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hF_cont : ContinuousOn (uncurry F) (Icc (0 : ℝ) B ×ˢ univ))
    (hF_loc : ∃ K : ℝ, ∀ t ∈ Icc 0 B, ∀ x y : E,
      ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧
      (∀ t ∈ Ico (0 : ℝ) B, HasDerivAt γ (F t (radialClamp R (γ t))) t) ∧
      ∀ γ' : ℝ → E, γ' 0 = x₀ →
        (∀ t ∈ Ico (0 : ℝ) B, HasDerivAt γ' (F t (radialClamp R (γ' t))) t) →
        ∀ t ∈ Ico (0 : ℝ) B, γ' t = γ t := by
  obtain ⟨K, hK⟩ := hF_loc
  let G : ℝ → E → E := fun t x ↦ F t (radialClamp R x)
  have hclamp_cont : Continuous (radialClamp R : E → E) :=
    ((lipschitzWith_iff_norm_sub_le (f := radialClamp R) (C := 2)).mpr
      (by simpa using lipschitz_radialClamp hR)).continuous
  have hG_cont : ContinuousOn (uncurry G) (Ico (0 : ℝ) B ×ˢ univ) := by
    have hsub : Ico (0 : ℝ) B ×ˢ (univ : Set E) ⊆ Icc (0 : ℝ) B ×ˢ univ :=
      prod_mono_left Ico_subset_Icc_self
    exact (hF_cont.mono hsub).comp
      (continuousOn_fst.prodMk (hclamp_cont.continuousOn.comp continuousOn_snd
        fun _ _ ↦ mem_univ _))
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hG_lip : ∀ T : ℝ, 0 ≤ T → T < B → ∃ K' : ℝ, ∀ t ∈ Icc 0 T, ∀ x y : E,
      ‖G t x - G t y‖ ≤ K' * ‖x - y‖ := fun T _ hTB ↦ by
    refine ⟨2 * max K 0, fun t ht x y ↦ ?_⟩
    have htB : t ∈ Icc 0 B := ⟨ht.1, ht.2.trans hTB.le⟩
    have hxR : ‖radialClamp R x‖ ≤ R := (norm_radialClamp_le hR.le x).trans (min_le_left _ _)
    have hyR : ‖radialClamp R y‖ ≤ R := (norm_radialClamp_le hR.le y).trans (min_le_left _ _)
    calc ‖G t x - G t y‖
        = ‖F t (radialClamp R x) - F t (radialClamp R y)‖ := rfl
      _ ≤ K * ‖radialClamp R x - radialClamp R y‖ := hK t htB _ _ hxR hyR
      _ ≤ max K 0 * ‖radialClamp R x - radialClamp R y‖ :=
        mul_le_mul_of_nonneg_right (le_max_left K 0) (norm_nonneg _)
      _ ≤ max K 0 * (2 * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (lipschitz_radialClamp hR x y) (le_max_right K 0)
      _ = (2 * max K 0) * ‖x - y‖ := by ring
  exact existsUnique_nonautODE_Ico hB hG_cont hG_lip x₀

private lemma existsUnique_nonautODE_Ico_of_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E} {B : ℝ} (hB : 0 < B)
    (hF_cont : ContinuousOn (uncurry F) (Icc (0 : ℝ) B ×ˢ univ))
    (hF_loc : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ,
      ∀ t ∈ Icc 0 B, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    (hF_growth : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ t ∈ Icc 0 B, ∀ x : E, ‖F t x‖ ≤ a * ‖x‖ + b)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ (∀ t ∈ Ico (0 : ℝ) B, HasDerivAt γ (F t (γ t)) t) ∧
      ∀ γ' : ℝ → E, γ' 0 = x₀ → (∀ t ∈ Ico (0 : ℝ) B, HasDerivAt γ' (F t (γ' t)) t) →
        ∀ t ∈ Ico (0 : ℝ) B, γ' t = γ t := by
  obtain ⟨a, b, ha, hb, hgrowth⟩ := hF_growth
  set R := (‖x₀‖ + b * B) * Real.exp (a * B) + 1
  have hR : 0 < R := by positivity
  obtain ⟨γ, hγ0, hγ_clamped, _⟩ :=
    existsUnique_clampedODE_Ico hB hR hF_cont (hF_loc R hR.le) x₀
  have hγ_norm : ∀ t ∈ Ico (0 : ℝ) B, ‖γ t‖ < R := fun t ht ↦ by
    have hcont : ContinuousOn γ (Icc 0 t) := fun s hs ↦
      (hγ_clamped s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousAt.continuousWithinAt
    have hderiv_r : ∀ s ∈ Ico 0 t, HasDerivWithinAt γ (F s (radialClamp R (γ s))) (Ici s) s :=
      fun s hs ↦ (hγ_clamped s ⟨hs.1, hs.2.trans ht.2⟩).hasDerivWithinAt
    have hbound : ∀ s ∈ Ico 0 t, ‖F s (radialClamp R (γ s))‖ ≤ a * ‖γ s‖ + b := fun s hs ↦ by
      have hsB : s ∈ Icc 0 B := ⟨hs.1, hs.2.le.trans ht.2.le⟩
      calc ‖F s (radialClamp R (γ s))‖
          ≤ a * ‖radialClamp R (γ s)‖ + b := hgrowth s hsB _
        _ ≤ a * ‖γ s‖ + b := by
          gcongr
          exact (norm_radialClamp_le hR.le (γ s)).trans (min_le_right _ _)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv_r
      (by rw [hγ0]) hbound t ⟨ht.1, le_rfl⟩
    rw [sub_zero] at hgr
    have hle := gronwallBound_le_add_mul_exp (norm_nonneg x₀) ha hb ht.1 ht.2.le
    linarith
  have hγ_deriv : ∀ t ∈ Ico (0 : ℝ) B, HasDerivAt γ (F t (γ t)) t := fun t ht ↦ by
    simpa only [radialClamp_eq_self (hγ_norm t ht).le] using hγ_clamped t ht
  refine ⟨γ, hγ0, hγ_deriv, fun γ' hγ'0 hγ'_deriv t ht ↦ ?_⟩
  set B' := (t + B) / 2 with hB'
  have hB'pos : 0 < B' := by linarith [hB', ht.1, hB]
  have htB' : t < B' := by linarith [hB', ht.2]
  have hB'B : B' < B := by linarith [hB', ht.2]
  have hsub : Icc (0 : ℝ) B' ⊆ Ico (0 : ℝ) B := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hB'B⟩
  have hcont1 : ContinuousOn γ (Icc 0 B') := fun s hs ↦
    (hγ_deriv s (hsub hs)).continuousAt.continuousWithinAt
  have hcont2 : ContinuousOn γ' (Icc 0 B') := fun s hs ↦
    (hγ'_deriv s (hsub hs)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hcont1.norm.sup hcont2.norm)
  set R' := max M 1
  have hR' : 0 < R' := by positivity
  have hsub_cc : Icc (0 : ℝ) B' ⊆ Icc (0 : ℝ) B := fun s hs ↦ ⟨hs.1, hs.2.trans hB'B.le⟩
  have hloc' : ∃ K : ℝ, ∀ s ∈ Icc 0 B', ∀ x y : E,
      ‖x‖ ≤ R' → ‖y‖ ≤ R' → ‖F s x - F s y‖ ≤ K * ‖x - y‖ := by
    obtain ⟨K, hK⟩ := hF_loc R' hR'.le
    exact ⟨K, fun s hs x y hx hy ↦ hK s (hsub_cc hs) x y hx hy⟩
  obtain ⟨γ_cl, _, _, h_uniq⟩ :=
    existsUnique_clampedODE_Ico hB'pos hR' (hF_cont.mono (prod_mono_left hsub_cc)) hloc' x₀
  have h1 : ∀ s ∈ Ico (0 : ℝ) B', HasDerivAt γ (F s (radialClamp R' (γ s))) s := fun s hs ↦ by
    have hs_cc : s ∈ Icc (0 : ℝ) B' := Ico_subset_Icc_self hs
    have hle : ‖γ s‖ ≤ R' :=
      (le_max_left _ _).trans ((hM ⟨s, hs_cc, rfl⟩).trans (le_max_left _ _))
    simpa only [radialClamp_eq_self hle] using hγ_deriv s (hsub hs_cc)
  have h2 : ∀ s ∈ Ico (0 : ℝ) B', HasDerivAt γ' (F s (radialClamp R' (γ' s))) s := fun s hs ↦ by
    have hs_cc : s ∈ Icc (0 : ℝ) B' := Ico_subset_Icc_self hs
    have hle : ‖γ' s‖ ≤ R' :=
      (le_max_right _ _).trans ((hM ⟨s, hs_cc, rfl⟩).trans (le_max_left _ _))
    simpa only [radialClamp_eq_self hle] using hγ'_deriv s (hsub hs_cc)
  exact (h_uniq γ' hγ'0 h2 t ⟨ht.1, htB'⟩).trans (h_uniq γ hγ0 h1 t ⟨ht.1, htB'⟩).symm

/-- Existence and uniqueness on `[0, t_p)` (`t_p > 0`) for a nonautonomous Banach-space ODE whose
vector field is continuous on `[0, t_p) × E`, locally Lipschitz in state, and has at most linear
growth in state on every compact `[0, T]` with `0 ≤ T < t_p`. -/
theorem existsUnique_nonautODE_Ico_of_locallyLipschitz_linearGrowth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E} {tp : ℝ} (htp : 0 < tp)
    (hF_cont : ContinuousOn (uncurry F) (Ico (0 : ℝ) tp ×ˢ univ))
    (hF_loc : ∀ T R : ℝ, 0 ≤ T → T < tp → 0 ≤ R → ∃ K : ℝ,
      ∀ t ∈ Icc 0 T, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    (hF_growth : ∀ T : ℝ, 0 ≤ T → T < tp → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ t ∈ Icc 0 T, ∀ x : E, ‖F t x‖ ≤ a * ‖x‖ + b)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ (∀ t ∈ Ico (0 : ℝ) tp, HasDerivAt γ (F t (γ t)) t) ∧
      ∀ γ' : ℝ → E, γ' 0 = x₀ → (∀ t ∈ Ico (0 : ℝ) tp, HasDerivAt γ' (F t (γ' t)) t) →
        ∀ t ∈ Ico (0 : ℝ) tp, γ' t = γ t := by
  have hex : ∀ B : ℝ, 0 < B → B < tp → ∃ γB : ℝ → E, γB 0 = x₀ ∧
      (∀ t ∈ Ico (0 : ℝ) B, HasDerivAt γB (F t (γB t)) t) ∧
      ∀ γ' : ℝ → E, γ' 0 = x₀ → (∀ t ∈ Ico (0 : ℝ) B, HasDerivAt γ' (F t (γ' t)) t) →
        ∀ t ∈ Ico (0 : ℝ) B, γ' t = γB t := fun B hB0 hBtp ↦
    existsUnique_nonautODE_Ico_of_Icc hB0
      (hF_cont.mono (prod_mono_left fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hBtp⟩))
      (fun R hR ↦ hF_loc B R hB0.le hBtp hR) (hF_growth B hB0.le hBtp) x₀
  choose sol hsol0 hsol_deriv hsol_uniq using hex
  have hsol_pi : ∀ {B₁ B₂ : ℝ} (h1a : 0 < B₁) (h1b : B₁ < tp) (h2a : 0 < B₂) (h2b : B₂ < tp),
      B₁ = B₂ → sol B₁ h1a h1b = sol B₂ h2a h2b := by
    rintro B₁ B₂ h1a h1b h2a h2b rfl
    rfl
  let γ : ℝ → E := fun t ↦
    if h : t < tp then
      sol ((max t 0 + tp) / 2) (by linarith [le_max_right t 0, htp])
        (by linarith [max_lt h htp]) t
    else sol (tp / 2) (by positivity) (by linarith) t
  have hcompat : ∀ {B₁ B₂ s : ℝ} (hB₁0 : 0 < B₁) (hB₁tp : B₁ < tp)
      (hB₂0 : 0 < B₂) (hB₂tp : B₂ < tp),
      s ∈ Ico 0 B₁ → B₁ ≤ B₂ → sol B₂ hB₂0 hB₂tp s = sol B₁ hB₁0 hB₁tp s :=
    fun {B₁ B₂ s} hB₁0 hB₁tp hB₂0 hB₂tp hs h12 ↦
      hsol_uniq _ hB₁0 hB₁tp _ (hsol0 _ hB₂0 hB₂tp)
        (fun r hr ↦ hsol_deriv _ hB₂0 hB₂tp r ⟨hr.1, hr.2.trans_le h12⟩) s hs
  have hγ0 : γ 0 = x₀ := by
    simp only [γ, dite_eq_left htp]
    exact hsol0 _ _ _
  have hγ_deriv : ∀ t ∈ Ico (0 : ℝ) tp, HasDerivAt γ (F t (γ t)) t := fun t ht ↦ by
    set B := (t + tp) / 2 with hB
    set B₂ := (B + tp) / 2 with hB₂
    have hB0 : 0 < B := by linarith [hB, ht.1, htp]
    have htB : t < B := by linarith [hB, ht.2]
    have hBtp : B < tp := by linarith [hB, ht.2]
    have hB₂0 : 0 < B₂ := by linarith [hB₂, hB0, htp]
    have hBB₂ : B ≤ B₂ := by linarith [hB₂, hBtp]
    have hB₂tp : B₂ < tp := by linarith [hB₂, hBtp]
    have heq_Ico : ∀ s ∈ Ico (0 : ℝ) B, γ s = sol B₂ hB₂0 hB₂tp s := fun s hs ↦ by
      have hstp : s < tp := hs.2.trans hBtp
      have h1 : γ s = sol ((max s 0 + tp) / 2)
          (by linarith [le_max_right s 0, htp]) (by linarith [max_lt hstp htp]) s :=
        dite_eq_left hstp
      have hBs0 : 0 < (max s 0 + tp) / 2 := by linarith [le_max_right s 0, htp]
      have hBstp : (max s 0 + tp) / 2 < tp := by linarith [max_lt hstp htp]
      have hsBs : s < (max s 0 + tp) / 2 := by linarith [le_max_left s 0, hstp]
      have hBsB₂ : (max s 0 + tp) / 2 ≤ B₂ := by linarith [hB₂, max_le hs.2.le hB0.le]
      exact h1.trans (hcompat hBs0 hBstp hB₂0 hB₂tp ⟨hs.1, hsBs⟩ hBsB₂).symm
    have hγt : γ t = sol B₂ hB₂0 hB₂tp t := heq_Ico t ⟨ht.1, htB⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · have h0_sol : HasDerivAt (sol B₂ hB₂0 hB₂tp) (F 0 (γ 0)) 0 := by
        rw [hγt]
        exact hsol_deriv B₂ hB₂0 hB₂tp 0 ⟨le_rfl, hB₂0⟩
      have hr : HasDerivWithinAt γ (F 0 (γ 0)) (Ici 0) 0 :=
        h0_sol.hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hB0) heq_Ico) hγt
      have h0_sol₀ : HasDerivAt (sol (tp / 2) (by positivity) (by linarith)) (F 0 (γ 0)) 0 := by
        have h00 : sol (tp / 2) (by positivity) (by linarith) 0 = γ 0 :=
          (hsol0 (tp / 2) _ _).trans hγ0.symm
        simpa only [h00] using hsol_deriv (tp / 2) (by positivity) (by linarith) 0
          ⟨le_rfl, by positivity⟩
      have hl : HasDerivWithinAt γ (F 0 (γ 0)) (Iic 0) 0 :=
        h0_sol₀.hasDerivWithinAt.congr (fun s hs ↦ by
          have hstp : s < tp := hs.trans_lt htp
          dsimp only [γ]
          rw [dite_eq_left hstp]
          exact congrFun (hsol_pi _ _ _ _ (by rw [max_eq_right hs, zero_add])) s)
          (by
            dsimp only [γ]
            rw [dite_eq_left htp]
            exact congrFun (hsol_pi _ _ _ _ (by simp)) 0)
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hl.union hr
    · have hbase : HasDerivAt (sol B₂ hB₂0 hB₂tp) (F t (γ t)) t := by
        rw [hγt]
        exact hsol_deriv B₂ hB₂0 hB₂tp t ⟨ht.1, htB.trans_le hBB₂⟩
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hpos htB] with s hs
      exact heq_Ico s ⟨hs.1.le, hs.2⟩
  refine ⟨γ, hγ0, hγ_deriv, fun γ' hγ'0 hγ'_deriv t ht ↦ ?_⟩
  set B := (t + tp) / 2 with hB
  have hB0 : 0 < B := by linarith [hB, ht.1, htp]
  have htB : t < B := by linarith [hB, ht.2]
  have hBtp : B < tp := by linarith [hB, ht.2]
  exact (hsol_uniq B hB0 hBtp γ' hγ'0 (fun s hs ↦ hγ'_deriv s ⟨hs.1, hs.2.trans hBtp⟩)
    t ⟨ht.1, htB⟩).trans (hsol_uniq B hB0 hBtp γ hγ0
      (fun s hs ↦ hγ_deriv s ⟨hs.1, hs.2.trans hBtp⟩) t ⟨ht.1, htB⟩).symm

/-- Existence and uniqueness on `[0, ∞)` for a nonautonomous Banach-space ODE whose vector field
is continuous on `[0, ∞) × E`, locally Lipschitz in state, and has at most linear growth in state
on every compact `[0, T]`. -/
theorem existsUnique_nonautODE_Ici_of_locallyLipschitz_linearGrowth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → E}
    (hF_cont : ContinuousOn (uncurry F) (Ici (0 : ℝ) ×ˢ univ))
    (hF_loc : ∀ T R : ℝ, 0 ≤ T → 0 ≤ R → ∃ K : ℝ,
      ∀ t ∈ Icc 0 T, ∀ x y : E, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F t x - F t y‖ ≤ K * ‖x - y‖)
    (hF_growth : ∀ T : ℝ, 0 ≤ T → ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      ∀ t ∈ Icc 0 T, ∀ x : E, ‖F t x‖ ≤ a * ‖x‖ + b)
    (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ (∀ t : ℝ, 0 ≤ t → HasDerivAt γ (F t (γ t)) t) ∧
      ∀ γ' : ℝ → E, γ' 0 = x₀ → (∀ t : ℝ, 0 ≤ t → HasDerivAt γ' (F t (γ' t)) t) →
        ∀ t : ℝ, 0 ≤ t → γ' t = γ t := by
  have hex : ∀ B : ℝ, 0 < B → ∃ γB : ℝ → E, γB 0 = x₀ ∧
      (∀ t ∈ Ico (0 : ℝ) B, HasDerivAt γB (F t (γB t)) t) ∧
      ∀ γ' : ℝ → E, γ' 0 = x₀ → (∀ t ∈ Ico (0 : ℝ) B, HasDerivAt γ' (F t (γ' t)) t) →
        ∀ t ∈ Ico (0 : ℝ) B, γ' t = γB t := fun B hB ↦
    existsUnique_nonautODE_Ico_of_locallyLipschitz_linearGrowth hB
      (hF_cont.mono (prod_mono_left fun _ ht ↦ ht.1))
      (fun T R hT _ hR ↦ hF_loc T R hT hR) (fun T hT _ ↦ hF_growth T hT) x₀
  choose sol hsol0 hsol_deriv hsol_uniq using hex
  let γ : ℝ → E :=
    fun t ↦ if 0 ≤ t then sol (max t 0 + 1) (by positivity) t else sol 1 zero_lt_one t
  have hcompat : ∀ {B₁ B₂ s : ℝ} (hB₁ : 0 < B₁) (hB₂ : 0 < B₂),
      s ∈ Ico 0 B₁ → B₁ ≤ B₂ → sol B₂ hB₂ s = sol B₁ hB₁ s :=
    fun {B₁ B₂ s} hB₁ hB₂ hs h12 ↦ hsol_uniq _ hB₁ _ (hsol0 _ hB₂)
      (fun r hr ↦ hsol_deriv _ hB₂ r ⟨hr.1, hr.2.trans_le h12⟩) s hs
  have hγ0 : γ 0 = x₀ := by simp [γ, hsol0 1 zero_lt_one]
  have hγ_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt γ (F t (γ t)) t := fun t ht ↦ by
    set B := t + 2 with hB; have hBpos : 0 < B := by linarith [hB, ht]
    have heq_Ico : ∀ s ∈ Ico (0 : ℝ) (t + 1), γ s = sol B hBpos s := fun s hs ↦ by
      have h1 : γ s = sol (max s 0 + 1) (by positivity) s :=
        ite_eq_left_iff.mpr fun h ↦ absurd hs.1 h
      have hB1 : 0 < max s 0 + 1 := by linarith [le_max_right s 0]
      have hle : max s 0 + 1 ≤ B := by rw [max_eq_left hs.1]; linarith [hB, hs.2]
      exact h1.trans (hcompat hB1 hBpos ⟨hs.1, by linarith [le_max_left s 0]⟩ hle).symm
    have hγt : γ t = sol B hBpos t := heq_Ico t ⟨ht, by linarith⟩
    rcases eq_or_lt_of_le ht with rfl | hpos
    · have h0_sol : HasDerivAt (sol 1 zero_lt_one) (F 0 (γ 0)) 0 := by
        simpa [hγ0, hsol0 1 zero_lt_one] using hsol_deriv 1 zero_lt_one 0 ⟨le_rfl, zero_lt_one⟩
      have hr : HasDerivWithinAt γ (F 0 (γ 0)) (Ici 0) 0 :=
        h0_sol.hasDerivWithinAt.congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE zero_lt_one) fun s hs ↦
            (heq_Ico s ⟨hs.1, by linarith [hs.2]⟩).trans
              (hcompat zero_lt_one hBpos hs (by linarith [hB])))
          (by simp [hγ0, hsol0 1 zero_lt_one])
      have hl : HasDerivWithinAt γ (F 0 (γ 0)) (Iic 0) 0 :=
        h0_sol.hasDerivWithinAt.congr (fun s hs ↦ by
          rcases lt_or_eq_of_le hs with hlt | rfl
          · exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_ge
          · simp [hγ0, hsol0 1 zero_lt_one]) (by simp [hγ0, hsol0 1 zero_lt_one])
      rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]; exact hl.union hr
    · have hbase : HasDerivAt (sol B hBpos) (F t (γ t)) t := by
        rw [hγt]; exact hsol_deriv B hBpos t ⟨ht, by linarith [hB]⟩
      refine hbase.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hpos (by linarith : t < t + 1)] with s hs
      exact heq_Ico s ⟨hs.1.le, hs.2⟩
  refine ⟨γ, hγ0, hγ_deriv, fun γ' hγ'0 hγ'_deriv t ht ↦ ?_⟩
  exact (hsol_uniq (t + 1) (by linarith) γ' hγ'0 (fun s hs ↦ hγ'_deriv s hs.1)
    t ⟨ht, by linarith⟩).trans (hsol_uniq (t + 1) (by linarith) γ hγ0
      (fun s hs ↦ hγ_deriv s hs.1) t ⟨ht, by linarith⟩).symm

end NonautonomousBanachIVP

end Papers.arxiv_2409_03188

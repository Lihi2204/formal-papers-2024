module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunchen Tsai, Shingyu Leung, "Local
   Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems", arXiv:2401.09222,
   https://arxiv.org/abs/2401.09222. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09222.Defs

/-!
# Continuous Fréchet Distance on Trajectories

Formalizes the continuous Fréchet distance of Section 3.6.2 (`content.tex:284-293`) of Tsai and
Leung, *Local Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems*
(`arXiv:2401.09222`):

- `IsReparam`: the reparameterization class $\mathcal{P}$ of continuous, surjective,
  non-decreasing self-maps of $[t_0, t_0 + T]$.
- `frechetDist`: continuous Fréchet distance $d_F(\Psi_1, \Psi_2)$ over $\alpha, \beta \in
  \mathcal{P}$, proving nonnegativity, self-vanishing, symmetry, and the triangle inequality
  (`frechetDist_triangle` via convex strictification and homeomorphic right inversion).
- `frechetDist_not_metric_witness`: explicit reparameterization counterexample
  $\Psi_1(t) = (t, 0)$ vs. $\Psi_2(t) = (t^2, 0)$ confirming $d_F$ is a pseudometric.

## Main declarations

- `IsReparam`, `isReparam_id`, `IsReparam.comp`.
- `frechetDist`, `frechetDist_le_sup`, `le_frechetDist`, `frechetDist_triangle`,
  `frechetDist_not_metric_witness`.

## Source correspondence

- `content.tex`:
  Section 3.6.2 (`content.tex:284-293`, Fréchet Distance).
-/

public section

open Set

namespace Papers.arxiv_2401_09222

section ContinuousFrechet

/-- Reparameterization space $\mathcal{P}$ of continuous, surjective, non-decreasing self-maps
of $[t_0, t_0 + T]$ (`content.tex:287`). -/
def IsReparam (t₀ T : ℝ) (α : ℝ → ℝ) : Prop :=
  ContinuousOn α (Icc t₀ (t₀ + T)) ∧
    MapsTo α (Icc t₀ (t₀ + T)) (Icc t₀ (t₀ + T)) ∧
    SurjOn α (Icc t₀ (t₀ + T)) (Icc t₀ (t₀ + T)) ∧
    MonotoneOn α (Icc t₀ (t₀ + T))

theorem IsReparam.continuousOn {t₀ T : ℝ} {α : ℝ → ℝ} (hα : IsReparam t₀ T α) :
    ContinuousOn α (Icc t₀ (t₀ + T)) := hα.1

theorem IsReparam.mapsTo {t₀ T : ℝ} {α : ℝ → ℝ} (hα : IsReparam t₀ T α) :
    MapsTo α (Icc t₀ (t₀ + T)) (Icc t₀ (t₀ + T)) := hα.2.1

theorem IsReparam.surjOn {t₀ T : ℝ} {α : ℝ → ℝ} (hα : IsReparam t₀ T α) :
    SurjOn α (Icc t₀ (t₀ + T)) (Icc t₀ (t₀ + T)) := hα.2.2.1

theorem IsReparam.monotoneOn {t₀ T : ℝ} {α : ℝ → ℝ} (hα : IsReparam t₀ T α) :
    MonotoneOn α (Icc t₀ (t₀ + T)) := hα.2.2.2

theorem isReparam_id (t₀ T : ℝ) : IsReparam t₀ T id :=
  ⟨continuousOn_id, mapsTo_id _, surjOn_id _, monotoneOn_id⟩

theorem IsReparam.comp {t₀ T : ℝ} {α β : ℝ → ℝ}
    (hα : IsReparam t₀ T α) (hβ : IsReparam t₀ T β) : IsReparam t₀ T (α ∘ β) :=
  ⟨hα.1.comp hβ.1 hβ.2.1, hα.2.1.comp hβ.2.1, hα.2.2.1.comp hβ.2.2.1,
    hα.2.2.2.comp hβ.2.2.2 hβ.2.1⟩

/-- Continuous Fréchet distance $d_F(\Psi_1, \Psi_2)$ over reparameterizations
$\alpha, \beta \in \mathcal{P}$ (`content.tex:288-289`). -/
@[expose] noncomputable def frechetDist {E : Type*} [PseudoMetricSpace E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) : ℝ :=
  sInf {r : ℝ | ∃ α β, IsReparam t₀ T α ∧ IsReparam t₀ T β ∧
    ∀ τ ∈ Icc t₀ (t₀ + T), dist (Ψ₁ (α τ)) (Ψ₂ (β τ)) ≤ r}

theorem frechetDist_def {E : Type*} [PseudoMetricSpace E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) :
    frechetDist t₀ T Ψ₁ Ψ₂ =
      sInf {r : ℝ | ∃ α β, IsReparam t₀ T α ∧ IsReparam t₀ T β ∧
        ∀ τ ∈ Icc t₀ (t₀ + T), dist (Ψ₁ (α τ)) (Ψ₂ (β τ)) ≤ r} := rfl

theorem frechetDist_nonneg {E : Type*} [PseudoMetricSpace E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) : 0 ≤ frechetDist t₀ T Ψ₁ Ψ₂ := by
  by_cases hT : 0 ≤ T
  · refine Real.sInf_nonneg ?_
    rintro r ⟨α, β, _, _, hr⟩
    exact le_trans dist_nonneg (hr t₀ (left_mem_Icc.mpr (by linarith)))
  · push Not at hT
    have hemp : Icc t₀ (t₀ + T) = ∅ := Icc_eq_empty_of_lt (by linarith)
    have huniv : {r : ℝ | ∃ α β, IsReparam t₀ T α ∧ IsReparam t₀ T β ∧
        ∀ τ ∈ Icc t₀ (t₀ + T), dist (Ψ₁ (α τ)) (Ψ₂ (β τ)) ≤ r} = univ := by
      ext r
      simp only [mem_ofPred_eq, mem_univ, iff_true, hemp, mem_empty_iff_false,
        IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨id, id, isReparam_id t₀ T, isReparam_id t₀ T⟩
    rw [frechetDist_def, huniv, Real.sInf_univ]

theorem frechetDist_self {E : Type*} [PseudoMetricSpace E]
    {t₀ T : ℝ} (hT : 0 ≤ T) (Ψ : ℝ → E) : frechetDist t₀ T Ψ Ψ = 0 := by
  refine le_antisymm ?_ (frechetDist_nonneg t₀ T Ψ Ψ)
  refine csInf_le ⟨0, ?_⟩ ⟨id, id, isReparam_id t₀ T, isReparam_id t₀ T, fun τ _ ↦ by simp⟩
  rintro r ⟨α, β, _, _, hr⟩
  exact le_trans dist_nonneg (hr t₀ (left_mem_Icc.mpr (by linarith)))

theorem frechetDist_symm {E : Type*} [PseudoMetricSpace E]
    (t₀ T : ℝ) (Ψ₁ Ψ₂ : ℝ → E) :
    frechetDist t₀ T Ψ₁ Ψ₂ = frechetDist t₀ T Ψ₂ Ψ₁ := by
  simp only [frechetDist_def]
  congr 1; ext r
  constructor <;>
  · rintro ⟨α, β, hα, hβ, hr⟩
    exact ⟨β, α, hβ, hα, fun τ hτ ↦ by rw [dist_comm]; exact hr τ hτ⟩

/-- Upper bound on `frechetDist` from any pair of valid reparameterizations `α, β`. -/
theorem frechetDist_le_sup {E : Type*} [PseudoMetricSpace E]
    {t₀ T : ℝ} (hT : 0 ≤ T) {Ψ₁ Ψ₂ : ℝ → E}
    (h₁ : ContinuousOn Ψ₁ (Icc t₀ (t₀ + T)))
    (h₂ : ContinuousOn Ψ₂ (Icc t₀ (t₀ + T)))
    {α β : ℝ → ℝ} (hα : IsReparam t₀ T α) (hβ : IsReparam t₀ T β) :
    frechetDist t₀ T Ψ₁ Ψ₂ ≤
      sSup ((fun τ ↦ dist (Ψ₁ (α τ)) (Ψ₂ (β τ))) '' Icc t₀ (t₀ + T)) := by
  have hcomp : IsCompact ((fun τ ↦ dist (Ψ₁ (α τ)) (Ψ₂ (β τ))) '' Icc t₀ (t₀ + T)) :=
    isCompact_Icc.image_of_continuousOn
      (continuous_dist.comp_continuousOn ((h₁.comp hα.1 hα.2.1).prodMk (h₂.comp hβ.1 hβ.2.1)))
  refine csInf_le ⟨0, ?_⟩ ⟨α, β, hα, hβ, fun τ hτ ↦ le_csSup hcomp.bddAbove ⟨τ, hτ, rfl⟩⟩
  rintro r ⟨α', β', _, _, hr⟩
  exact le_trans dist_nonneg (hr t₀ (left_mem_Icc.mpr (by linarith)))

/-- Lower bound characterization for `frechetDist` via supremum separation over all
reparameterizations. -/
theorem le_frechetDist {E : Type*} [PseudoMetricSpace E]
    {t₀ T b : ℝ} (hT : 0 ≤ T) {Ψ₁ Ψ₂ : ℝ → E}
    (h₁ : ContinuousOn Ψ₁ (Icc t₀ (t₀ + T)))
    (h₂ : ContinuousOn Ψ₂ (Icc t₀ (t₀ + T)))
    (hb : ∀ α β, IsReparam t₀ T α → IsReparam t₀ T β →
      b ≤ sSup ((fun τ ↦ dist (Ψ₁ (α τ)) (Ψ₂ (β τ))) '' Icc t₀ (t₀ + T))) :
    b ≤ frechetDist t₀ T Ψ₁ Ψ₂ := by
  have hne_Icc : (Icc t₀ (t₀ + T)).Nonempty := nonempty_Icc.mpr (by linarith)
  have hcomp0 : IsCompact ((fun τ ↦ dist (Ψ₁ τ) (Ψ₂ τ)) '' Icc t₀ (t₀ + T)) :=
    isCompact_Icc.image_of_continuousOn (continuous_dist.comp_continuousOn (h₁.prodMk h₂))
  have hne : {r : ℝ | ∃ α β, IsReparam t₀ T α ∧ IsReparam t₀ T β ∧
      ∀ τ ∈ Icc t₀ (t₀ + T), dist (Ψ₁ (α τ)) (Ψ₂ (β τ)) ≤ r}.Nonempty :=
    ⟨sSup ((fun τ ↦ dist (Ψ₁ τ) (Ψ₂ τ)) '' Icc t₀ (t₀ + T)), id, id,
      isReparam_id t₀ T, isReparam_id t₀ T, fun τ hτ ↦ le_csSup hcomp0.bddAbove ⟨τ, hτ, rfl⟩⟩
  refine le_csInf hne ?_
  rintro r ⟨α, β, hα, hβ, hr⟩
  refine le_trans (hb α β hα hβ) (csSup_le (hne_Icc.image _) ?_)
  rintro _ ⟨τ, hτ, rfl⟩
  exact hr τ hτ

private theorem strictify_reparam {t₀ T η : ℝ} (hT : 0 < T) (hη0 : 0 < η) (hη1 : η < 1)
    {f : ℝ → ℝ} (hf : IsReparam t₀ T f) :
    let fη : ℝ → ℝ := fun τ ↦ (1 - η) * f τ + η * τ
    IsReparam t₀ T fη ∧
      StrictMonoOn fη (Icc t₀ (t₀ + T)) ∧
      ∀ τ ∈ Icc t₀ (t₀ + T), dist (fη τ) (f τ) ≤ η * T := by
  intro fη
  have hleft : f t₀ = t₀ := by
    obtain ⟨τ, hτ, hτeq⟩ := hf.2.2.1 (left_mem_Icc.mpr (by linarith))
    exact le_antisymm ((hf.2.2.2 (left_mem_Icc.mpr (by linarith)) hτ hτ.1).trans_eq hτeq)
      (hf.2.1 (left_mem_Icc.mpr (by linarith))).1
  have hright : f (t₀ + T) = t₀ + T := by
    obtain ⟨τ, hτ, hτeq⟩ := hf.2.2.1 (right_mem_Icc.mpr (by linarith))
    exact le_antisymm (hf.2.1 (right_mem_Icc.mpr (by linarith))).2
      (hτeq.symm.trans_le (hf.2.2.2 hτ (right_mem_Icc.mpr (by linarith)) hτ.2))
  have hfη_left : fη t₀ = t₀ := by simp only [fη, hleft]; ring
  have hfη_right : fη (t₀ + T) = t₀ + T := by simp only [fη, hright]; ring
  have hfη_cont : ContinuousOn fη (Icc t₀ (t₀ + T)) :=
    (continuousOn_const.mul hf.1).add (continuousOn_const.mul continuousOn_id)
  have hfη_strict : StrictMonoOn fη (Icc t₀ (t₀ + T)) := by
    intro x hx y hy hxy
    have h1 : (1 - η) * f x ≤ (1 - η) * f y :=
      mul_le_mul_of_nonneg_left (hf.2.2.2 hx hy hxy.le) (by linarith)
    have h2 : η * x < η * y := mul_lt_mul_of_pos_left hxy hη0
    dsimp only [fη]; linarith
  have hfη_maps : MapsTo fη (Icc t₀ (t₀ + T)) (Icc t₀ (t₀ + T)) := by
    intro τ hτ
    refine ⟨?_, ?_⟩
    · rw [← hfη_left]; exact hfη_strict.monotoneOn (left_mem_Icc.mpr (by linarith)) hτ hτ.1
    · rw [← hfη_right]; exact hfη_strict.monotoneOn hτ (right_mem_Icc.mpr (by linarith)) hτ.2
  have hfη_surj : SurjOn fη (Icc t₀ (t₀ + T)) (Icc t₀ (t₀ + T)) := by
    have hiv := intermediate_value_Icc (by linarith : t₀ ≤ t₀ + T) hfη_cont
    rwa [hfη_left, hfη_right] at hiv
  refine ⟨⟨hfη_cont, hfη_maps, hfη_surj, hfη_strict.monotoneOn⟩, hfη_strict, fun τ hτ ↦ ?_⟩
  have hfτ := hf.2.1 hτ
  have habs : |τ - f τ| ≤ T := abs_le.mpr ⟨by linarith [hτ.1, hfτ.2], by linarith [hτ.2, hfτ.1]⟩
  calc dist (fη τ) (f τ)
    _ = |((1 - η) * f τ + η * τ) - f τ| := Real.dist_eq _ _
    _ = |η * (τ - f τ)| := by ring_nf
    _ = η * |τ - f τ| := by rw [abs_mul, abs_of_pos hη0]
    _ ≤ η * T := mul_le_mul_of_nonneg_left habs hη0.le

private theorem exists_right_inv_reparam {t₀ T : ℝ} {f : ℝ → ℝ}
    (hf : IsReparam t₀ T f) (hstrict : StrictMonoOn f (Icc t₀ (t₀ + T))) :
    ∃ g : ℝ → ℝ, IsReparam t₀ T g ∧ ∀ y ∈ Icc t₀ (t₀ + T), f (g y) = y := by
  let I := Icc t₀ (t₀ + T)
  have hbij : BijOn f I I := ⟨hf.2.1, hstrict.injOn, hf.2.2.1⟩
  let e : I ≃ I := hbij.equiv f
  have he_cont : Continuous e := hf.1.domRestrict.codRestrict fun x ↦ hf.2.1 x.2
  let he_homeo : I ≃ₜ I := he_cont.homeoOfEquivCompactToT2
  let g : ℝ → ℝ := fun y ↦ if hy : y ∈ I then (e.symm ⟨y, hy⟩ : ℝ) else y
  have hgy : ∀ (y : ℝ) (hy : y ∈ I), g y = (e.symm ⟨y, hy⟩ : ℝ) := by
    intro y hy; dsimp only [g]; split_ifs; rfl
  have hfg : ∀ y ∈ I, f (g y) = y := fun y hy ↦ by
    rw [hgy y hy]; exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  have hgf : ∀ x ∈ I, g (f x) = x := fun x hx ↦ by
    rw [hgy (f x) (hf.2.1 hx)]; exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  have hg_maps : MapsTo g I I := fun y hy ↦ by rw [hgy y hy]; exact (e.symm ⟨y, hy⟩).2
  have hg_mono : MonotoneOn g I := by
    intro y₁ hy₁ y₂ hy₂ hle
    by_contra hlt; push Not at hlt
    have h1 := hstrict (hg_maps hy₂) (hg_maps hy₁) hlt
    rw [hfg y₂ hy₂, hfg y₁ hy₁] at h1; linarith
  have hg_cont : ContinuousOn g I := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestr : I.domRestrict g = Subtype.val ∘ he_homeo.symm := by
      ext ⟨y, hy⟩; exact hgy y hy
    rw [hrestr]
    exact continuous_subtype_val.comp he_homeo.symm.continuous
  exact ⟨g, ⟨hg_cont, hg_maps, fun x hx ↦ ⟨f x, hf.2.1 hx, hgf x hx⟩, hg_mono⟩, hfg⟩

/-- Triangle inequality for the continuous Fréchet distance on continuous trajectories over
$[t_0, t_0 + T]$ when $0 < T$. -/
theorem frechetDist_triangle {E : Type*} [PseudoMetricSpace E]
    {t₀ T : ℝ} (hT : 0 < T) {Ψ₁ Ψ₂ Ψ₃ : ℝ → E}
    (h₁ : ContinuousOn Ψ₁ (Icc t₀ (t₀ + T)))
    (h₂ : ContinuousOn Ψ₂ (Icc t₀ (t₀ + T)))
    (h₃ : ContinuousOn Ψ₃ (Icc t₀ (t₀ + T))) :
    frechetDist t₀ T Ψ₁ Ψ₃ ≤ frechetDist t₀ T Ψ₁ Ψ₂ + frechetDist t₀ T Ψ₂ Ψ₃ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hne_Icc : (Icc t₀ (t₀ + T)).Nonempty := nonempty_Icc.mpr (by linarith)
  have hcomp12 : IsCompact ((fun τ ↦ dist (Ψ₁ τ) (Ψ₂ τ)) '' Icc t₀ (t₀ + T)) :=
    isCompact_Icc.image_of_continuousOn (continuous_dist.comp_continuousOn (h₁.prodMk h₂))
  have hcomp23 : IsCompact ((fun τ ↦ dist (Ψ₂ τ) (Ψ₃ τ)) '' Icc t₀ (t₀ + T)) :=
    isCompact_Icc.image_of_continuousOn (continuous_dist.comp_continuousOn (h₂.prodMk h₃))
  have hne12 : {r : ℝ | ∃ α β, IsReparam t₀ T α ∧ IsReparam t₀ T β ∧
      ∀ τ ∈ Icc t₀ (t₀ + T), dist (Ψ₁ (α τ)) (Ψ₂ (β τ)) ≤ r}.Nonempty :=
    ⟨sSup ((fun τ ↦ dist (Ψ₁ τ) (Ψ₂ τ)) '' Icc t₀ (t₀ + T)), id, id,
      isReparam_id t₀ T, isReparam_id t₀ T, fun τ hτ ↦ le_csSup hcomp12.bddAbove ⟨τ, hτ, rfl⟩⟩
  have hne23 : {r : ℝ | ∃ α β, IsReparam t₀ T α ∧ IsReparam t₀ T β ∧
      ∀ τ ∈ Icc t₀ (t₀ + T), dist (Ψ₂ (α τ)) (Ψ₃ (β τ)) ≤ r}.Nonempty :=
    ⟨sSup ((fun τ ↦ dist (Ψ₂ τ) (Ψ₃ τ)) '' Icc t₀ (t₀ + T)), id, id,
      isReparam_id t₀ T, isReparam_id t₀ T, fun τ hτ ↦ le_csSup hcomp23.bddAbove ⟨τ, hτ, rfl⟩⟩
  obtain ⟨r₁, ⟨α₁, β₁, hα₁, hβ₁, hr₁⟩, hr₁_lt⟩ :=
    exists_lt_of_csInf_lt hne12
      (by linarith : frechetDist t₀ T Ψ₁ Ψ₂ < frechetDist t₀ T Ψ₁ Ψ₂ + ε / 4)
  obtain ⟨r₂, ⟨α₂, β₂, hα₂, hβ₂, hr₂⟩, hr₂_lt⟩ :=
    exists_lt_of_csInf_lt hne23
      (by linarith : frechetDist t₀ T Ψ₂ Ψ₃ < frechetDist t₀ T Ψ₂ Ψ₃ + ε / 4)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous h₂)
      (ε / 2) (by linarith)
  set η := min (1 / 2) (δ / (4 * T))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hηT : η * T < δ / 2 := by
    calc η * T
      _ ≤ (δ / (4 * T)) * T := mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le
      _ = δ / 4 := by field_simp [hT.ne']
      _ < δ / 2 := by linarith
  let β₁η : ℝ → ℝ := fun τ ↦ (1 - η) * β₁ τ + η * τ
  let α₂η : ℝ → ℝ := fun τ ↦ (1 - η) * α₂ τ + η * τ
  obtain ⟨hβ₁η_rep, hβ₁η_strict, hβ₁η_close⟩ := strictify_reparam hT hη0 hη1 hβ₁
  obtain ⟨hα₂η_rep, _, hα₂η_close⟩ := strictify_reparam hT hη0 hη1 hα₂
  obtain ⟨g, hg_rep, hfg⟩ := exists_right_inv_reparam hβ₁η_rep hβ₁η_strict
  let γ : ℝ → ℝ := g ∘ α₂η
  have hγ_rep : IsReparam t₀ T γ := hg_rep.comp hα₂η_rep
  refine csInf_le ⟨0, ?_⟩ ⟨α₁ ∘ γ, β₂, hα₁.comp hγ_rep, hβ₂, fun τ hτ ↦ ?_⟩
  · rintro r ⟨α, β, _, _, hr⟩
    exact le_trans dist_nonneg (hr t₀ (left_mem_Icc.mpr (by linarith)))
  · have hγτ : γ τ ∈ Icc t₀ (t₀ + T) := hγ_rep.2.1 hτ
    have hmatch : β₁η (γ τ) = α₂η τ := hfg (α₂η τ) (hα₂η_rep.2.1 hτ)
    have hclose_mid : dist (β₁ (γ τ)) (α₂ τ) < δ := by
      calc dist (β₁ (γ τ)) (α₂ τ)
        _ ≤ dist (β₁ (γ τ)) (β₁η (γ τ)) + dist (β₁η (γ τ)) (α₂ τ) := dist_triangle _ _ _
        _ = dist (β₁η (γ τ)) (β₁ (γ τ)) + dist (α₂η τ) (α₂ τ) := by
            rw [dist_comm (β₁ (γ τ)), hmatch]
        _ ≤ η * T + η * T := add_le_add (hβ₁η_close (γ τ) hγτ) (hα₂η_close τ hτ)
        _ < δ / 2 + δ / 2 := add_lt_add hηT hηT
        _ = δ := add_halves δ
    have hΨ₂_mid : dist (Ψ₂ (β₁ (γ τ))) (Ψ₂ (α₂ τ)) < ε / 2 :=
      hδ (β₁ (γ τ)) (hβ₁.2.1 hγτ) (α₂ τ) (hα₂.2.1 hτ) hclose_mid
    calc dist (Ψ₁ ((α₁ ∘ γ) τ)) (Ψ₃ (β₂ τ))
      _ ≤ dist (Ψ₁ (α₁ (γ τ))) (Ψ₂ (β₁ (γ τ))) + dist (Ψ₂ (β₁ (γ τ))) (Ψ₃ (β₂ τ)) :=
          dist_triangle _ _ _
      _ ≤ dist (Ψ₁ (α₁ (γ τ))) (Ψ₂ (β₁ (γ τ))) +
            (dist (Ψ₂ (β₁ (γ τ))) (Ψ₂ (α₂ τ)) + dist (Ψ₂ (α₂ τ)) (Ψ₃ (β₂ τ))) :=
          add_le_add_right (dist_triangle (Ψ₂ (β₁ (γ τ))) (Ψ₂ (α₂ τ)) (Ψ₃ (β₂ τ))) _
      _ ≤ r₁ + (ε / 2 + r₂) :=
          add_le_add (hr₁ (γ τ) hγτ) (add_le_add hΨ₂_mid.le (hr₂ τ hτ))
      _ ≤ frechetDist t₀ T Ψ₁ Ψ₂ + frechetDist t₀ T Ψ₂ Ψ₃ + ε := by linarith

/-- Explicit counterexample showing continuous Fréchet distance is not a metric (`content.tex:293`):
$\Psi_1(t) = (t, 0)$ and $\Psi_2(t) = (t^2, 0)$ on $[0, 1]$ satisfy $\Psi_1 \neq \Psi_2$ while
$d_F(\Psi_1, \Psi_2) = 0$. -/
theorem frechetDist_not_metric_witness :
    ∃ Ψ₁ Ψ₂ : ℝ → EuclideanSpace ℝ (Fin 2),
      Continuous Ψ₁ ∧ Continuous Ψ₂ ∧ Ψ₁ ≠ Ψ₂ ∧ frechetDist 0 1 Ψ₁ Ψ₂ = 0 := by
  let Ψ₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, 0]
  let Ψ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t ^ 2, 0]
  refine ⟨Ψ₁, Ψ₂, ?_, ?_, ?_, ?_⟩
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> continuity)
  · exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> continuity)
  · intro h
    have hhalf := congrFun (congrArg WithLp.ofLp (congrFun h (1 / 2))) 0
    norm_num [Ψ₁, Ψ₂] at hhalf
  · refine le_antisymm ?_ (frechetDist_nonneg 0 1 Ψ₁ Ψ₂)
    have hsq_rep : IsReparam 0 1 (fun t : ℝ ↦ t ^ 2) := by
      refine ⟨(continuous_pow 2).continuousOn, ?_, ?_, ?_⟩
      · intro t ht; simp only [zero_add, mem_Icc] at ht ⊢
        exact ⟨sq_nonneg t, by nlinarith [ht.1, ht.2]⟩
      · intro y hy; simp only [zero_add, mem_Icc] at hy
        refine ⟨Real.sqrt y, ?_, Real.sq_sqrt hy.1⟩
        simp only [zero_add, mem_Icc]
        exact ⟨Real.sqrt_nonneg y, Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩⟩
      · intro x hx y hy hxy; simp only [zero_add, mem_Icc] at hx hy; nlinarith [hx.1, hy.1]
    refine csInf_le ⟨0, ?_⟩ ⟨fun t ↦ t ^ 2, id, hsq_rep, isReparam_id 0 1, fun τ _ ↦ ?_⟩
    · rintro r ⟨α, β, _, _, hr⟩
      exact le_trans dist_nonneg (hr 0 (left_mem_Icc.mpr (by norm_num)))
    · simp [Ψ₁, Ψ₂]

end ContinuousFrechet

end Papers.arxiv_2401_09222

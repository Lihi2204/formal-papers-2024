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

public import Papers.arxiv_2405_18341.DarbouxStep

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Interior Darboux-Stieltjes Integral

This module formalizes the general interior Darboux-Stieltjes integral (`DS`) on `[a, b]` for
bounded integrands and bounded-variation integrators, including Jordan decomposition
characterization, integrator linearity, variation bounds, `bvNorm` convergence, and integrability
of continuous functions, following Section 2 of David Cruz-Uribe, OFS and Jacob Glidewell, *The
Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.dsLowerIntegral`, `Papers.arxiv_2405_18341.dsUpperIntegral`,
  `Papers.arxiv_2405_18341.DSIntegrableMono`, `Papers.arxiv_2405_18341.DSIntegrableOn`,
  `Papers.arxiv_2405_18341.dsIntegral`: interior Darboux-Stieltjes lower/upper integrals and
  general integral.
* `Papers.arxiv_2405_18341.dsIntegrableOn_iff_pos_neg`,
  `Papers.arxiv_2405_18341.dsIntegral_eq_pos_sub_neg`,
  `Papers.arxiv_2405_18341.dsIntegrableOn_of_tendstoBVNorm`,
  `Papers.arxiv_2405_18341.tendsto_dsIntegral_of_tendstoBVNorm`,
  `Papers.arxiv_2405_18341.dsIntegrableOn_of_continuousOn`: Jordan decomposition, `BV`-norm
  convergence, and continuous-integrand integrability.

## Source correspondence

* Section 2, `\label{def:DSint}`: `dsLowerIntegral`, `dsUpperIntegral`, `DSIntegrableMono`,
  `DSIntegrableOn`, `dsIntegral`, `dsIntegrableOn_iff_pos_neg`, `dsIntegral_eq_pos_sub_neg`,
  `dsIntegrableOn_of_continuousOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology ENNReal NNReal

private lemma exists_uniform_mesh_lt {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ P : IntervalPartition a b, P.mesh < δ := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hN_gt; exact (div_pos (sub_pos.mpr hab) hδ).not_gt hN_gt
  refine ⟨IntervalPartition.uniform hab N hN, ?_⟩; rw [IntervalPartition.mesh_uniform]
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hN)).mpr (((div_lt_iff₀ hδ).mp hN_gt).trans_eq (mul_comm ..))
private lemma sum_fin_sub_castSucc : ∀ (m : ℕ) (u : Fin (m + 1) → ℝ),
    ∑ i : Fin m, (u i.succ - u i.castSucc) = u (Fin.last m) - u 0
  | 0, _ => by simp
  | m + 1, u => by
    rw [Fin.sum_univ_castSucc]; have ih := sum_fin_sub_castSucc m (fun j ↦ u j.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero, Fin.succ_last] at ih ⊢; linarith
private lemma sum_pts_sub {a b : ℝ} (P : IntervalPartition a b) (g : ℝ → ℝ) :
    ∑ i : Fin P.n, (g (P.pts i.succ) - g (P.pts i.castSucc)) = g b - g a := by
  simpa using sum_fin_sub_castSucc P.n (g ∘ P.pts)
private lemma mem_pointSet_insertPt_self {a b : ℝ} (P : IntervalPartition a b) (y : ℝ)
    (hy : y ∈ Set.Icc a b) : y ∈ (P.insertPt y hy).pointSet := by
  rw [P.pointSet_insertPt y hy]; exact Finset.mem_insert_self y P.pointSet
private lemma mem_pointSet_insertPt_of_mem {a b y : ℝ} {P : IntervalPartition a b} (z : ℝ)
    (hz : z ∈ Set.Icc a b) (hy : y ∈ P.pointSet) : y ∈ (P.insertPt z hz).pointSet := by
  rw [P.pointSet_insertPt z hz]; exact Finset.mem_insert_of_mem hy
private lemma boundedVariationOn_of_monotoneOn {a b : ℝ} {α : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) : BoundedVariationOn α (Set.Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · refine hα.boundedVariationOn (C := max |α a| |α b|) fun x hx ↦ abs_le.mpr
      ⟨((neg_le_neg (le_max_left |α a| |α b|)).trans (neg_abs_le (α a))).trans
          (hα (Set.left_mem_Icc.mpr hab) hx hx.1),
        (hα hx (Set.right_mem_Icc.mpr hab) hx.2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  · exact BoundedVariationOn.of_subsingleton (Set.subsingleton_Icc_of_ge hba.le)
private lemma boundedVariationOn_const_mul_Icc {a b : ℝ} (c : ℝ) {α : ℝ → ℝ}
    (hα : BoundedVariationOn α (Set.Icc a b)) :
    BoundedVariationOn (fun x ↦ c * α x) (Set.Icc a b) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal |c|) fun x y ↦ by
    simp [Real.dist_eq, ← mul_sub, abs_mul]).comp_boundedVariationOn hα
private lemma exists_pos_abs_bound {a b : ℝ} {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) : ∃ M > 0, ∀ x ∈ Set.Icc a b, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hf
  exact ⟨max C 1, by positivity, fun x hx ↦ by
    simpa [Real.dist_eq] using (Metric.mem_closedBall.mp (hC ⟨x, hx, rfl⟩)).trans (le_max_left C 1)⟩

/-! ### Interior Darboux-Stieltjes lower/upper integrals and general integral -/

section DSGeneral

variable {a b : ℝ}

/-- Interior Darboux-Stieltjes lower integral `L_α^i(f, [a, b])`. -/
def dsLowerIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  sSup ((fun v ↦ dsStepIntegral a b v α) '' lowerStepSet a b f)
/-- Interior Darboux-Stieltjes upper integral `U_α^i(f, [a, b])`. -/
def dsUpperIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  sInf ((fun u ↦ dsStepIntegral a b u α) '' upperStepSet a b f)
/-- Interior Darboux-Stieltjes integrability of `f ∈ B[a, b]` with respect to monotone `α`. -/
def DSIntegrableMono (f α : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ MonotoneOn α (Set.Icc a b) ∧
    dsLowerIntegral a b f α = dsUpperIntegral a b f α
/-- Interior Darboux-Stieltjes integrability (`f ∈ DS_α[a, b]`) via Jordan decomposition. -/
def DSIntegrableOn (f α : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ BoundedVariationOn α (Set.Icc a b) ∧
    ∃ α₁ α₂ : ℝ → ℝ, MonotoneOn α₁ (Set.Icc a b) ∧ MonotoneOn α₂ (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, α x = α₁ x - α₂ x) ∧ DSIntegrableMono f α₁ a b ∧ DSIntegrableMono f α₂ a b
theorem dsLowerIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    dsLowerIntegral a b f α = sSup ((fun v ↦ dsStepIntegral a b v α) '' lowerStepSet a b f) := rfl
theorem dsUpperIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    dsUpperIntegral a b f α = sInf ((fun u ↦ dsStepIntegral a b u α) '' upperStepSet a b f) := rfl
theorem dsIntegrableMono_def (f α : ℝ → ℝ) (a b : ℝ) : DSIntegrableMono f α a b =
    (a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ MonotoneOn α (Set.Icc a b) ∧
      dsLowerIntegral a b f α = dsUpperIntegral a b f α) := rfl
theorem dsIntegrableOn_def (f α : ℝ → ℝ) (a b : ℝ) : DSIntegrableOn f α a b =
    (a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ BoundedVariationOn α (Set.Icc a b) ∧
      ∃ α₁ α₂ : ℝ → ℝ, MonotoneOn α₁ (Set.Icc a b) ∧ MonotoneOn α₂ (Set.Icc a b) ∧
        (∀ x ∈ Set.Icc a b, α x = α₁ x - α₂ x) ∧
        DSIntegrableMono f α₁ a b ∧ DSIntegrableMono f α₂ a b) := rfl
theorem dsStepIntegral_le_dsLowerIntegral {f v α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b))
    (hv : v ∈ lowerStepSet a b f) : dsStepIntegral a b v α ≤ dsLowerIntegral a b f α := by
  obtain ⟨_, P, _⟩ := hv.1; obtain ⟨u, hu⟩ := upperStepSet_nonempty P.lt_endpoints hf
  refine le_csSup ⟨dsStepIntegral a b u α, ?_⟩ ⟨v, hv, rfl⟩; rintro _ ⟨w, hw, rfl⟩
  exact dsStepIntegral_mono hw.1 hu.1 hα fun x hx ↦ (hw.2 x hx).trans (hu.2 x hx)
theorem dsUpperIntegral_le_dsStepIntegral {f u α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b))
    (hu : u ∈ upperStepSet a b f) : dsUpperIntegral a b f α ≤ dsStepIntegral a b u α := by
  obtain ⟨_, P, _⟩ := hu.1; obtain ⟨v, hv⟩ := lowerStepSet_nonempty P.lt_endpoints hf
  refine csInf_le ⟨dsStepIntegral a b v α, ?_⟩ ⟨u, hu, rfl⟩; rintro _ ⟨w, hw, rfl⟩
  exact dsStepIntegral_mono hv.1 hw.1 hα fun x hx ↦ (hv.2 x hx).trans (hw.2 x hx)
theorem dsLowerIntegral_le_dsUpperIntegral (hab : a < b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    dsLowerIntegral a b f α ≤ dsUpperIntegral a b f α :=
  csSup_le ((lowerStepSet_nonempty hab hf).image _) fun _ ⟨_, hv, hve⟩ ↦ hve ▸
    le_csInf ((upperStepSet_nonempty hab hf).image _) fun _ ⟨_, hu, hue⟩ ↦ hue ▸
      dsStepIntegral_mono hv.1 hu.1 hα fun x hx ↦ (hv.2 x hx).trans (hu.2 x hx)
theorem dsIntegrableMono_iff_eps (hab : a < b) {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) :
    DSIntegrableMono f α a b ↔
      ∀ ε > 0, ∃ u v : ℝ → ℝ, IsStepBracket a b f u v ∧ dsStepIntegral a b (u - v) α < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨_, ⟨u, hu, rfl⟩, hu_lt⟩ := exists_lt_of_csInf_lt
      ((upperStepSet_nonempty hab h.2.1).image _)
      (lt_add_of_pos_right (dsUpperIntegral a b f α) (half_pos hε))
    obtain ⟨_, ⟨v, hv, rfl⟩, hv_gt⟩ := exists_lt_of_lt_csSup
      ((lowerStepSet_nonempty hab h.2.1).image _)
      (sub_lt_self (dsLowerIntegral a b f α) (half_pos hε))
    exact ⟨u, v, ⟨hu, hv⟩, by rw [dsStepIntegral_sub hu.1 hv.1 α]; linarith [h.2.2.2]⟩
  · obtain ⟨_, _, huv₀, -⟩ := h 1 zero_lt_one; have hf := huv₀.isBounded_image
    refine ⟨hab, hf, hα, le_antisymm (dsLowerIntegral_le_dsUpperIntegral hab hf hα)
      (le_of_forall_pos_lt_add fun ε hε ↦ ?_)⟩
    obtain ⟨u, v, ⟨hu, hv⟩, huv⟩ := h ε hε; rw [dsStepIntegral_sub hu.1 hv.1 α] at huv
    linarith [dsStepIntegral_le_dsLowerIntegral hf hα hv,
      dsUpperIntegral_le_dsStepIntegral hf hα hu]
theorem DSIntegrableMono.exists_stepBracket_abs_le {M : ℝ} {f α : ℝ → ℝ}
    (h : DSIntegrableMono f α a b) (hfM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ u v : ℝ → ℝ, IsStepBracket a b f u v ∧
      (∀ x ∈ Set.Icc a b, -M ≤ v x ∧ u x ≤ M) ∧ dsStepIntegral a b (u - v) α < ε := by
  obtain ⟨u₁, v₁, ⟨hu₁, hv₁⟩, huv₁⟩ := (dsIntegrableMono_iff_eps h.1 h.2.2.1).mp h ε hε
  have hu : (fun x ↦ min (u₁ x) M) ∈ upperStepSet a b f :=
    ⟨hu₁.1.min (isStepFun_const h.1 M), fun x hx ↦ le_min (hu₁.2 x hx) (abs_le.mp (hfM x hx)).2⟩
  have hv : (fun x ↦ max (v₁ x) (-M)) ∈ lowerStepSet a b f :=
    ⟨hv₁.1.max (isStepFun_const h.1 (-M)), fun x hx ↦ max_le (hv₁.2 x hx) (abs_le.mp (hfM x hx)).1⟩
  exact ⟨_, _, ⟨hu, hv⟩, fun _ _ ↦ ⟨le_max_right _ _, min_le_right _ _⟩,
    (dsStepIntegral_mono (hu.1.sub hv.1) (hu₁.1.sub hv₁.1) h.2.2.1
      fun _ _ ↦ sub_le_sub (min_le_left _ _) (le_max_left _ _)).trans_lt huv₁⟩
private lemma dsLowerIntegral_congr_integrator (f : ℝ → ℝ) {α β : ℝ → ℝ}
    (hαβ : Set.EqOn α β (Set.Icc a b)) : dsLowerIntegral a b f α = dsLowerIntegral a b f β :=
  congrArg sSup (Set.image_congr fun v _ ↦ dsStepIntegral_congr_integrator v hαβ)
private lemma dsIntegrableMono_congr_integrator {f α β : ℝ → ℝ}
    (hαβ : Set.EqOn α β (Set.Icc a b)) : DSIntegrableMono f α a b ↔ DSIntegrableMono f β a b := by
  have hmono : MonotoneOn α (Set.Icc a b) ↔ MonotoneOn β (Set.Icc a b) :=
    ⟨fun h x hx y hy hxy ↦ hαβ hx ▸ hαβ hy ▸ h hx hy hxy,
      fun h x hx y hy hxy ↦ (hαβ hx).symm ▸ (hαβ hy).symm ▸ h hx hy hxy⟩
  have hU : dsUpperIntegral a b f α = dsUpperIntegral a b f β :=
    congrArg sInf (Set.image_congr fun u _ ↦ dsStepIntegral_congr_integrator u hαβ)
  simp only [dsIntegrableMono_def, hmono, dsLowerIntegral_congr_integrator f hαβ, hU]
theorem dsLowerIntegral_integrator_const (hab : a < b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (c : ℝ) :
    dsLowerIntegral a b f (fun _ ↦ c) = 0 := by
  obtain ⟨v₀, hv₀⟩ := lowerStepSet_nonempty hab hf
  have himg : ((fun v ↦ dsStepIntegral a b v (fun _ ↦ c)) '' lowerStepSet a b f) = {0} := by
    ext y; simp only [Set.mem_image, dsStepIntegral_integrator_const, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨v₀, hv₀, hy.symm⟩⟩
  rw [dsLowerIntegral_def, himg, csSup_singleton]
theorem dsIntegrableMono_integrator_const (hab : a < b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (c : ℝ) :
    DSIntegrableMono f (fun _ ↦ c) a b :=
  (dsIntegrableMono_iff_eps hab monotoneOn_const).mpr fun ε hε ↦ by
    obtain ⟨u, hu⟩ := upperStepSet_nonempty hab hf; obtain ⟨v, hv⟩ := lowerStepSet_nonempty hab hf
    exact ⟨u, v, ⟨hu, hv⟩, by simp [hε]⟩
theorem dsIntegrableMono_integrator_const_mul_nonneg {r : ℝ} (hr : 0 ≤ r) {f α : ℝ → ℝ}
    (hα : DSIntegrableMono f α a b) :
    DSIntegrableMono f (fun x ↦ r * α x) a b ∧
      dsLowerIntegral a b f (fun x ↦ r * α x) = r * dsLowerIntegral a b f α := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · have heq : (fun x : ℝ ↦ (0 : ℝ) * α x) = fun _ ↦ 0 := by ext; ring
    rw [heq, zero_mul]; exact ⟨dsIntegrableMono_integrator_const hα.1 hα.2.1 0,
      dsLowerIntegral_integrator_const hα.1 hα.2.1 0⟩
  · have hmono : MonotoneOn (fun x ↦ r * α x) (Set.Icc a b) :=
      fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (hα.2.2.1 hx hy hxy) hr
    have hint : DSIntegrableMono f (fun x ↦ r * α x) a b :=
      (dsIntegrableMono_iff_eps hα.1 hmono).mpr fun ε hε ↦ by
        obtain ⟨u, v, huv, hlt⟩ := (dsIntegrableMono_iff_eps hα.1 hα.2.2.1).mp hα (ε / r)
          (div_pos hε hr_pos)
        exact ⟨u, v, huv, by
          rw [dsStepIntegral_integrator_const_mul]; exact (lt_div_iff₀' hr_pos).mp hlt⟩
    refine ⟨hint, eq_of_forall_dist_le fun ε hε ↦ ?_⟩
    obtain ⟨u, v, ⟨hu, hv⟩, hlt⟩ := (dsIntegrableMono_iff_eps hα.1 hα.2.2.1).mp hα (ε / r)
      (div_pos hε hr_pos)
    have hlt' : r * dsStepIntegral a b u α - r * dsStepIntegral a b v α < ε := by
      have := (lt_div_iff₀' hr_pos).mp hlt; rw [dsStepIntegral_sub hu.1 hv.1 α] at this; linarith
    have h1 := dsStepIntegral_le_dsLowerIntegral hα.2.1 hmono hv
    have h2 := hint.2.2.2.le.trans (dsUpperIntegral_le_dsStepIntegral hα.2.1 hmono hu)
    rw [dsStepIntegral_integrator_const_mul] at h1 h2
    have h3 := mul_le_mul_of_nonneg_left (dsStepIntegral_le_dsLowerIntegral hα.2.1 hα.2.2.1 hv) hr
    have h4 := mul_le_mul_of_nonneg_left
      (hα.2.2.2.le.trans (dsUpperIntegral_le_dsStepIntegral hα.2.1 hα.2.2.1 hu)) hr
    rw [Real.dist_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem dsIntegrableMono_integrator_add {f α β : ℝ → ℝ}
    (hα : DSIntegrableMono f α a b) (hβ : DSIntegrableMono f β a b) :
    DSIntegrableMono f (α + β) a b ∧
      dsLowerIntegral a b f (α + β) = dsLowerIntegral a b f α + dsLowerIntegral a b f β := by
  have hmono : MonotoneOn (α + β) (Set.Icc a b) := hα.2.2.1.add hβ.2.2.1
  have hstep : ∀ ε > 0, ∃ u v : ℝ → ℝ, IsStepBracket a b f u v ∧
      dsStepIntegral a b (u - v) (α + β) < ε ∧
      dsStepIntegral a b v α + dsStepIntegral a b v β ≤
        dsLowerIntegral a b f α + dsLowerIntegral a b f β ∧
      dsLowerIntegral a b f α + dsLowerIntegral a b f β ≤
        dsStepIntegral a b u α + dsStepIntegral a b u β := fun ε hε ↦ by
    obtain ⟨u₁, v₁, ⟨hu₁, hv₁⟩, h₁⟩ :=
      (dsIntegrableMono_iff_eps hα.1 hα.2.2.1).mp hα (ε / 2) (half_pos hε)
    obtain ⟨u₂, v₂, ⟨hu₂, hv₂⟩, h₂⟩ :=
      (dsIntegrableMono_iff_eps hβ.1 hβ.2.2.1).mp hβ (ε / 2) (half_pos hε)
    have hu : (fun x ↦ min (u₁ x) (u₂ x)) ∈ upperStepSet a b f :=
      ⟨hu₁.1.min hu₂.1, fun x hx ↦ le_min (hu₁.2 x hx) (hu₂.2 x hx)⟩
    have hv : (fun x ↦ max (v₁ x) (v₂ x)) ∈ lowerStepSet a b f :=
      ⟨hv₁.1.max hv₂.1, fun x hx ↦ max_le (hv₁.2 x hx) (hv₂.2 x hx)⟩
    have hleα := dsStepIntegral_mono (hu.1.sub hv.1) (hu₁.1.sub hv₁.1) hα.2.2.1
      fun _ _ ↦ sub_le_sub (min_le_left _ _) (le_max_left _ _)
    have hleβ := dsStepIntegral_mono (hu.1.sub hv.1) (hu₂.1.sub hv₂.1) hβ.2.2.1
      fun _ _ ↦ sub_le_sub (min_le_right _ _) (le_max_right _ _)
    exact ⟨_, _, ⟨hu, hv⟩, by rw [dsStepIntegral_integrator_add]; linarith,
      add_le_add (dsStepIntegral_le_dsLowerIntegral hα.2.1 hα.2.2.1 hv)
        (dsStepIntegral_le_dsLowerIntegral hβ.2.1 hβ.2.2.1 hv),
      add_le_add (hα.2.2.2.le.trans (dsUpperIntegral_le_dsStepIntegral hα.2.1 hα.2.2.1 hu))
        (hβ.2.2.2.le.trans (dsUpperIntegral_le_dsStepIntegral hβ.2.1 hβ.2.2.1 hu))⟩
  have hint : DSIntegrableMono f (α + β) a b :=
    (dsIntegrableMono_iff_eps hα.1 hmono).mpr fun ε hε ↦
      let ⟨u, v, huv, hlt, _, _⟩ := hstep ε hε; ⟨u, v, huv, hlt⟩
  refine ⟨hint, eq_of_forall_dist_le fun ε hε ↦ ?_⟩
  obtain ⟨u, v, ⟨hu, hv⟩, hlt, hlo, hhi⟩ := hstep ε hε
  have h1 := dsStepIntegral_le_dsLowerIntegral hα.2.1 hmono hv
  have h2 := hint.2.2.2.le.trans (dsUpperIntegral_le_dsStepIntegral hα.2.1 hmono hu)
  rw [dsStepIntegral_sub hu.1 hv.1] at hlt
  rw [dsStepIntegral_integrator_add] at h1 h2 hlt; rw [dsStepIntegral_integrator_add] at hlt
  rw [Real.dist_eq]; exact abs_le.mpr ⟨by linarith, by linarith⟩
theorem dsIntegrableMono_integrator_linear_nonneg {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {f α β : ℝ → ℝ} (hα : DSIntegrableMono f α a b) (hβ : DSIntegrableMono f β a b) :
    DSIntegrableMono f (fun x ↦ r₁ * α x + r₂ * β x) a b ∧
      dsLowerIntegral a b f (fun x ↦ r₁ * α x + r₂ * β x) =
        r₁ * dsLowerIntegral a b f α + r₂ * dsLowerIntegral a b f β := by
  obtain ⟨hm₁, hv₁⟩ := dsIntegrableMono_integrator_const_mul_nonneg hr₁ hα
  obtain ⟨hm₂, hv₂⟩ := dsIntegrableMono_integrator_const_mul_nonneg hr₂ hβ
  obtain ⟨hm, hv⟩ := dsIntegrableMono_integrator_add hm₁ hm₂
  exact ⟨hm, hv.trans (by rw [hv₁, hv₂])⟩
theorem dsIntegrableMono_of_integrator_linear_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {f α β : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) (hβ : MonotoneOn β (Set.Icc a b))
    (hγ : DSIntegrableMono f (fun x ↦ r₁ * α x + r₂ * β x) a b) :
    DSIntegrableMono f α a b ∧ DSIntegrableMono f β a b := by
  have half : ∀ {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {g₁ g₂ : ℝ → ℝ},
      MonotoneOn g₁ (Set.Icc a b) → MonotoneOn g₂ (Set.Icc a b) →
      DSIntegrableMono f (fun x ↦ p * g₁ x + q * g₂ x) a b → DSIntegrableMono f g₁ a b := by
    intro p q hp hq g₁ g₂ hg₁ hg₂ hpg
    refine (dsIntegrableMono_iff_eps hpg.1 hg₁).mpr fun ε hε ↦ ?_
    obtain ⟨u, v, huv, hlt⟩ := (dsIntegrableMono_iff_eps hpg.1 hpg.2.2.1).mp hpg
      (p * ε) (mul_pos hp hε)
    have hnn : 0 ≤ dsStepIntegral a b (u - v) g₂ := by
      rw [← show dsStepIntegral a b (fun _ ↦ 0) g₂ = 0 by rw [dsStepIntegral_const hpg.1]; ring]
      exact dsStepIntegral_mono (isStepFun_const hpg.1 0) (huv.1.1.sub huv.2.1) hg₂
        fun x hx ↦ sub_nonneg.mpr ((huv.2.2 x hx).trans (huv.1.2 x hx))
    have hsplit : dsStepIntegral a b (u - v) (fun x ↦ p * g₁ x + q * g₂ x) =
        p * dsStepIntegral a b (u - v) g₁ + q * dsStepIntegral a b (u - v) g₂ := by
      change dsStepIntegral a b (u - v) ((fun x ↦ p * g₁ x) + (fun x ↦ q * g₂ x)) = _
      rw [dsStepIntegral_integrator_add, dsStepIntegral_integrator_const_mul,
        dsStepIntegral_integrator_const_mul]
    rw [hsplit] at hlt
    exact ⟨u, v, huv, lt_of_mul_lt_mul_left (by linarith [mul_nonneg hq hnn]) hp.le⟩
  refine ⟨half hr₁ hr₂.le hα hβ hγ, ?_⟩
  have hswap : (fun x ↦ r₂ * β x + r₁ * α x) = fun x ↦ r₁ * α x + r₂ * β x := by ext; ring
  exact half hr₂ hr₁.le hβ hα (hswap ▸ hγ)
theorem dsIntegrableMono_of_integrator_add {f α β : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hβ : MonotoneOn β (Set.Icc a b))
    (h : DSIntegrableMono f (α + β) a b) : DSIntegrableMono f α a b ∧ DSIntegrableMono f β a b := by
  have heq : (fun x ↦ 1 * α x + 1 * β x) = α + β := by ext; simp
  exact dsIntegrableMono_of_integrator_linear_pos zero_lt_one zero_lt_one hα hβ (heq.symm ▸ h)
theorem dsLowerIntegral_sub_eq_of_jordan {f α₁ α₂ β₁ β₂ : ℝ → ℝ}
    (heq : ∀ x ∈ Set.Icc a b, α₁ x - α₂ x = β₁ x - β₂ x)
    (hα₁ : DSIntegrableMono f α₁ a b) (hα₂ : DSIntegrableMono f α₂ a b)
    (hβ₁ : DSIntegrableMono f β₁ a b) (hβ₂ : DSIntegrableMono f β₂ a b) :
    dsLowerIntegral a b f α₁ - dsLowerIntegral a b f α₂ =
      dsLowerIntegral a b f β₁ - dsLowerIntegral a b f β₂ := by
  have hEqOn : Set.EqOn (α₁ + β₂) (α₂ + β₁) (Set.Icc a b) := fun x hx ↦ by
    simp only [Pi.add_apply]; linarith [heq x hx]
  linarith [(dsIntegrableMono_integrator_add hα₁ hβ₂).2,
    (dsIntegrableMono_integrator_add hα₂ hβ₁).2, dsLowerIntegral_congr_integrator f hEqOn]
/-- The interior Darboux-Stieltjes integral `(DS) ∫_a^b f dα` on `[a, b]`. -/
def dsIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  dite (h := Classical.propDecidable _) (DSIntegrableOn f α a b)
    (fun h ↦ dsLowerIntegral a b f h.2.2.2.choose -
      dsLowerIntegral a b f h.2.2.2.choose_spec.choose) (fun _ ↦ 0)
theorem dsIntegral_def (a b : ℝ) (f α : ℝ → ℝ) : dsIntegral a b f α =
      dite (h := Classical.propDecidable _) (DSIntegrableOn f α a b)
        (fun h ↦ dsLowerIntegral a b f h.2.2.2.choose -
          dsLowerIntegral a b f h.2.2.2.choose_spec.choose) (fun _ ↦ 0) := rfl
theorem dsIntegral_of_not_dsIntegrableOn {f α : ℝ → ℝ} (h : ¬ DSIntegrableOn f α a b) :
    dsIntegral a b f α = 0 := by classical simp [dsIntegral_def, h]
theorem DSIntegrableOn.dsIntegral_eq_decomp {f α α₁ α₂ : ℝ → ℝ} (h : DSIntegrableOn f α a b)
    (hdecomp : ∀ x ∈ Set.Icc a b, α x = α₁ x - α₂ x)
    (hm₁ : DSIntegrableMono f α₁ a b) (hm₂ : DSIntegrableMono f α₂ a b) :
    dsIntegral a b f α = dsLowerIntegral a b f α₁ - dsLowerIntegral a b f α₂ := by
  classical
  simp only [dsIntegral_def, h, ↓reduceDIte]; have hspec := h.2.2.2.choose_spec.choose_spec
  exact dsLowerIntegral_sub_eq_of_jordan (fun x hx ↦ (hspec.2.2.1 x hx).symm.trans (hdecomp x hx))
    hspec.2.2.2.1 hspec.2.2.2.2 hm₁ hm₂
/-- Canonical `posVariationFun`/`negVariationFun` characterization of `DSIntegrableOn`
(`[TSI, Theorem 4.28]`). -/
theorem dsIntegrableOn_iff_pos_neg {f α : ℝ → ℝ} (hα : BoundedVariationOn α (Set.Icc a b)) :
    DSIntegrableOn f α a b ↔ DSIntegrableMono f (posVariationFun a b α) a b ∧
        DSIntegrableMono f (negVariationFun a b α) a b := by
  refine ⟨fun ⟨hab, hf, _, α₁, α₂, hα₁, hα₂, hdecomp, hm₁, hm₂⟩ ↦ ?_, fun ⟨hP, hN⟩ ↦ ?_⟩
  · obtain ⟨β, hβ, heq₁, heq₂⟩ := exists_monotoneOn_jordan_excess hab.le hα hα₁ hα₂ hdecomp
    have hshift : ∀ {g : ℝ → ℝ}, DSIntegrableMono f g a b →
        DSIntegrableMono f (fun x ↦ g x - g a) a b := fun {g} hg ↦ by
      have heq : (fun x ↦ g x - g a) = g + fun _ ↦ -g a := by ext; simp [sub_eq_add_neg]
      exact heq ▸ (dsIntegrableMono_integrator_add hg
        (dsIntegrableMono_integrator_const hab hf _)).1
    exact ⟨(dsIntegrableMono_of_integrator_add (monotoneOn_posVariationFun hab.le hα) hβ
        ((dsIntegrableMono_congr_integrator heq₁).mp (hshift hm₁))).1,
      (dsIntegrableMono_of_integrator_add (monotoneOn_negVariationFun hab.le hα) hβ
        ((dsIntegrableMono_congr_integrator heq₂).mp (hshift hm₂))).1⟩
  · have hm₁ := (dsIntegrableMono_integrator_add hP
      (dsIntegrableMono_integrator_const hP.1 hP.2.1 (α a))).1
    exact ⟨hP.1, hP.2.1, hα, _, _, hm₁.2.2.1, hN.2.2.1,
      fun x _ ↦ by simp only [Pi.add_apply]; linarith [jordan_decomposition_eq a b α x], hm₁, hN⟩
theorem DSIntegrableMono.dsIntegrableOn {f α : ℝ → ℝ} (h : DSIntegrableMono f α a b) :
    DSIntegrableOn f α a b :=
  ⟨h.1, h.2.1, boundedVariationOn_of_monotoneOn h.2.2.1, α, fun _ ↦ 0,
    h.2.2.1, monotoneOn_const, fun _ _ ↦ by ring, h, dsIntegrableMono_integrator_const h.1 h.2.1 0⟩
theorem DSIntegrableMono.dsIntegral_eq_lower {f α : ℝ → ℝ} (h : DSIntegrableMono f α a b) :
    dsIntegral a b f α = dsLowerIntegral a b f α := by
  rw [h.dsIntegrableOn.dsIntegral_eq_decomp (fun _ _ ↦ by ring) h
    (dsIntegrableMono_integrator_const h.1 h.2.1 0),
    dsLowerIntegral_integrator_const h.1 h.2.1 0, sub_zero]
theorem DSIntegrableMono.dsIntegral_eq_upper {f α : ℝ → ℝ} (h : DSIntegrableMono f α a b) :
    dsIntegral a b f α = dsUpperIntegral a b f α := h.dsIntegral_eq_lower.trans h.2.2.2
theorem dsIntegrableOn_iff_dsIntegrableMono {f α : ℝ → ℝ} (hα : MonotoneOn α (Set.Icc a b)) :
    DSIntegrableOn f α a b ↔ DSIntegrableMono f α a b := by
  refine ⟨fun h ↦ ?_, DSIntegrableMono.dsIntegrableOn⟩
  obtain ⟨hP, -⟩ := (dsIntegrableOn_iff_pos_neg h.2.2.1).mp h
  have hEq : Set.EqOn (posVariationFun a b α + fun _ ↦ α a) α (Set.Icc a b) := fun x hx ↦ by
    simp only [Pi.add_apply, posVariationFun_eq_sub_of_monotoneOn hα hx]; ring
  exact (dsIntegrableMono_congr_integrator hEq).mp
    (dsIntegrableMono_integrator_add hP (dsIntegrableMono_integrator_const h.1 h.2.1 (α a))).1
theorem dsIntegrableOn_of_integrator_add_mono {f α β : ℝ → ℝ}
    (hα : MonotoneOn α (Set.Icc a b)) (hβ : MonotoneOn β (Set.Icc a b))
    (h : DSIntegrableOn f (α + β) a b) : DSIntegrableOn f α a b ∧ DSIntegrableOn f β a b :=
  let ⟨hmα, hmβ⟩ := dsIntegrableMono_of_integrator_add hα hβ
    ((dsIntegrableOn_iff_dsIntegrableMono (hα.add hβ)).mp h)
  ⟨hmα.dsIntegrableOn, hmβ.dsIntegrableOn⟩
/-- Canonical Jordan evaluation `dsIntegral a b f α = dsIntegral a b f (Pα) - dsIntegral a b f (Nα)`
(`[TSI, Theorem 4.28]`). -/
theorem dsIntegral_eq_pos_sub_neg {f α : ℝ → ℝ} (h : DSIntegrableOn f α a b) : dsIntegral a b f α =
      dsIntegral a b f (posVariationFun a b α) - dsIntegral a b f (negVariationFun a b α) := by
  obtain ⟨hP, hN⟩ := (dsIntegrableOn_iff_pos_neg h.2.2.1).mp h
  obtain ⟨hm₁, hv₁⟩ := dsIntegrableMono_integrator_add hP
    (dsIntegrableMono_integrator_const h.1 h.2.1 (α a))
  rw [h.dsIntegral_eq_decomp
      (fun x _ ↦ by simp only [Pi.add_apply]; linarith [jordan_decomposition_eq a b α x]) hm₁ hN,
    hv₁, dsLowerIntegral_integrator_const h.1 h.2.1 (α a), add_zero,
    hP.dsIntegral_eq_lower, hN.dsIntegral_eq_lower]
theorem dsIntegrableOn_of_isStepFun {f α : ℝ → ℝ} (hf : IsStepFun a b f)
    (hα : BoundedVariationOn α (Set.Icc a b)) : DSIntegrableOn f α a b := by
  have ⟨hbdd, P, _⟩ := hf; have hab := P.lt_endpoints
  have hmono : ∀ {β : ℝ → ℝ}, MonotoneOn β (Set.Icc a b) → DSIntegrableMono f β a b :=
    fun hβ ↦ ⟨hab, hbdd, hβ, le_antisymm (dsLowerIntegral_le_dsUpperIntegral hab hbdd hβ)
      (by linarith [dsStepIntegral_le_dsLowerIntegral hbdd hβ ⟨hf, fun _ _ ↦ le_rfl⟩,
        dsUpperIntegral_le_dsStepIntegral hbdd hβ ⟨hf, fun _ _ ↦ le_rfl⟩])⟩
  exact (dsIntegrableOn_iff_pos_neg hα).mpr
    ⟨hmono (monotoneOn_posVariationFun hab.le hα), hmono (monotoneOn_negVariationFun hab.le hα)⟩
theorem dsIntegral_of_isStepFun {f α : ℝ → ℝ} (hf : IsStepFun a b f)
    (hα : BoundedVariationOn α (Set.Icc a b)) : dsIntegral a b f α = dsStepIntegral a b f α := by
  have ⟨hbdd, P, _⟩ := hf; have hab := P.lt_endpoints
  have hmono_eq : ∀ {β : ℝ → ℝ}, MonotoneOn β (Set.Icc a b) →
      dsIntegral a b f β = dsStepIntegral a b f β := fun hβ ↦ by
    have hm := (dsIntegrableOn_iff_dsIntegrableMono hβ).mp
      (dsIntegrableOn_of_isStepFun hf (boundedVariationOn_of_monotoneOn hβ))
    rw [hm.dsIntegral_eq_lower]
    linarith [dsStepIntegral_le_dsLowerIntegral hbdd hβ ⟨hf, fun _ _ ↦ le_rfl⟩,
      dsUpperIntegral_le_dsStepIntegral hbdd hβ ⟨hf, fun _ _ ↦ le_rfl⟩, hm.2.2.2]
  have hEq : Set.EqOn ((posVariationFun a b α - negVariationFun a b α) + fun _ ↦ α a) α
      (Set.Icc a b) := fun x _ ↦ by
    simp only [Pi.add_apply, Pi.sub_apply]; linarith [jordan_decomposition_eq a b α x]
  rw [dsIntegral_eq_pos_sub_neg (dsIntegrableOn_of_isStepFun hf hα),
    hmono_eq (monotoneOn_posVariationFun hab.le hα),
    hmono_eq (monotoneOn_negVariationFun hab.le hα),
    ← dsStepIntegral_integrator_sub, ← dsStepIntegral_congr_integrator f hEq,
    dsStepIntegral_integrator_add, dsStepIntegral_integrator_const, add_zero]
theorem dsIntegrableOn_integrator_const (hab : a < b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (c : ℝ) : DSIntegrableOn f (fun _ ↦ c) a b :=
  (dsIntegrableMono_integrator_const hab hf c).dsIntegrableOn
@[simp]
theorem dsIntegral_integrator_const (a b c : ℝ) (f : ℝ → ℝ) :
    dsIntegral a b f (fun _ ↦ c) = 0 := by
  by_cases h : DSIntegrableOn f (fun _ ↦ c) a b
  · rw [(dsIntegrableMono_integrator_const h.1 h.2.1 c).dsIntegral_eq_lower,
      dsLowerIntegral_integrator_const h.1 h.2.1 c]
  · exact dsIntegral_of_not_dsIntegrableOn h
theorem dsIntegrableOn_congr_integrator {f α β : ℝ → ℝ} (hαβ : Set.EqOn α β (Set.Icc a b)) :
    DSIntegrableOn f α a b ↔ DSIntegrableOn f β a b := by
  have himp : ∀ {g₁ g₂ : ℝ → ℝ}, Set.EqOn g₁ g₂ (Set.Icc a b) →
      DSIntegrableOn f g₁ a b → DSIntegrableOn f g₂ a b :=
    fun hEq ⟨hab, hf, hg₁, α₁, α₂, h₁, h₂, hd, hm₁, hm₂⟩ ↦
      ⟨hab, hf, hg₁.congr hEq, α₁, α₂, h₁, h₂, fun x hx ↦ (hEq hx).symm.trans (hd x hx), hm₁, hm₂⟩
  exact ⟨himp hαβ, himp hαβ.symm⟩
theorem dsIntegral_congr_integrator (f : ℝ → ℝ) {α β : ℝ → ℝ}
    (hαβ : Set.EqOn α β (Set.Icc a b)) : dsIntegral a b f α = dsIntegral a b f β := by
  by_cases hα : DSIntegrableOn f α a b
  · have hβ : DSIntegrableOn f β a b := (dsIntegrableOn_congr_integrator hαβ).mp hα
    have ⟨_, _, _, α₁, α₂, _, _, hd, hm₁, hm₂⟩ := hα; rw [hα.dsIntegral_eq_decomp hd hm₁ hm₂,
      hβ.dsIntegral_eq_decomp (fun x hx ↦ (hαβ hx).symm.trans (hd x hx)) hm₁ hm₂]
  · rw [dsIntegral_of_not_dsIntegrableOn hα, dsIntegral_of_not_dsIntegrableOn
      fun hβ ↦ hα ((dsIntegrableOn_congr_integrator hαβ).mpr hβ)]
private lemma dsIntegrableOn_and_eq_integrator_add {f α β : ℝ → ℝ}
    (hα : DSIntegrableOn f α a b) (hβ : DSIntegrableOn f β a b) :
    DSIntegrableOn f (α + β) a b ∧
      dsIntegral a b f (α + β) = dsIntegral a b f α + dsIntegral a b f β := by
  obtain ⟨hPα, hNα⟩ := (dsIntegrableOn_iff_pos_neg hα.2.2.1).mp hα
  obtain ⟨hPβ, hNβ⟩ := (dsIntegrableOn_iff_pos_neg hβ.2.2.1).mp hβ
  obtain ⟨hmP, hvP⟩ := dsIntegrableMono_integrator_add hPα hPβ
  obtain ⟨hm₁, hv₁⟩ := dsIntegrableMono_integrator_add hmP
    (dsIntegrableMono_integrator_const hα.1 hα.2.1 (α a + β a))
  obtain ⟨hm₂, hv₂⟩ := dsIntegrableMono_integrator_add hNα hNβ
  let γ₁ := (posVariationFun a b α + posVariationFun a b β) + fun _ ↦ α a + β a
  let γ₂ := negVariationFun a b α + negVariationFun a b β
  have hd : ∀ x ∈ Set.Icc a b, (α + β) x = γ₁ x - γ₂ x := fun x _ ↦ by
    simp only [γ₁, γ₂, Pi.add_apply]
    linarith [jordan_decomposition_eq a b α x, jordan_decomposition_eq a b β x]
  have hint : DSIntegrableOn f (α + β) a b :=
    ⟨hα.1, hα.2.1, hα.2.2.1.add hβ.2.2.1, γ₁, γ₂, hm₁.2.2.1, hm₂.2.2.1, hd, hm₁, hm₂⟩
  exact ⟨hint, by
    rw [hint.dsIntegral_eq_decomp hd hm₁ hm₂, hv₁, hvP,
      dsLowerIntegral_integrator_const hα.1 hα.2.1 (α a + β a), hv₂,
      dsIntegral_eq_pos_sub_neg hα, dsIntegral_eq_pos_sub_neg hβ,
      hPα.dsIntegral_eq_lower, hNα.dsIntegral_eq_lower,
      hPβ.dsIntegral_eq_lower, hNβ.dsIntegral_eq_lower]; ring⟩
theorem dsIntegrableOn_integrator_add {f α β : ℝ → ℝ}
    (hα : DSIntegrableOn f α a b) (hβ : DSIntegrableOn f β a b) : DSIntegrableOn f (α + β) a b :=
  (dsIntegrableOn_and_eq_integrator_add hα hβ).1
theorem dsIntegral_integrator_add {f α β : ℝ → ℝ}
    (hα : DSIntegrableOn f α a b) (hβ : DSIntegrableOn f β a b) :
    dsIntegral a b f (α + β) = dsIntegral a b f α + dsIntegral a b f β :=
  (dsIntegrableOn_and_eq_integrator_add hα hβ).2
private lemma dsIntegrableOn_and_eq_integrator_const_mul (c : ℝ) {f α : ℝ → ℝ}
    (hα : DSIntegrableOn f α a b) :
    DSIntegrableOn f (fun x ↦ c * α x) a b ∧
      dsIntegral a b f (fun x ↦ c * α x) = c * dsIntegral a b f α := by
  have hnonneg : ∀ {r : ℝ} (hr : 0 ≤ r) {g : ℝ → ℝ} (hg : DSIntegrableOn f g a b),
      DSIntegrableOn f (fun x ↦ r * g x) a b ∧
        dsIntegral a b f (fun x ↦ r * g x) = r * dsIntegral a b f g := by
    intro r hr g hg; obtain ⟨hP, hN⟩ := (dsIntegrableOn_iff_pos_neg hg.2.2.1).mp hg
    obtain ⟨hmP, hvP⟩ := dsIntegrableMono_integrator_const_mul_nonneg hr hP
    obtain ⟨hm₂, hv₂⟩ := dsIntegrableMono_integrator_const_mul_nonneg hr hN
    obtain ⟨hm₁, hv₁⟩ := dsIntegrableMono_integrator_add hmP
      (dsIntegrableMono_integrator_const hg.1 hg.2.1 (r * g a))
    let γ₁ := (fun x ↦ r * posVariationFun a b g x) + fun _ ↦ r * g a
    let γ₂ := fun x ↦ r * negVariationFun a b g x
    have hd : ∀ x ∈ Set.Icc a b, r * g x = γ₁ x - γ₂ x := fun x _ ↦ by
      simp only [γ₁, γ₂, Pi.add_apply]
      linarith [congrArg (r * ·) (jordan_decomposition_eq a b g x)]
    have hint : DSIntegrableOn f (fun x ↦ r * g x) a b :=
      ⟨hg.1, hg.2.1, boundedVariationOn_const_mul_Icc r hg.2.2.1,
        γ₁, γ₂, hm₁.2.2.1, hm₂.2.2.1, hd, hm₁, hm₂⟩
    exact ⟨hint, by
      rw [hint.dsIntegral_eq_decomp hd hm₁ hm₂, hv₁, hvP,
        dsLowerIntegral_integrator_const hg.1 hg.2.1 (r * g a), hv₂,
        dsIntegral_eq_pos_sub_neg hg, hP.dsIntegral_eq_lower, hN.dsIntegral_eq_lower]; ring⟩
  rcases le_or_gt 0 c with hc | hc
  · exact hnonneg hc hα
  · obtain ⟨hP, hN⟩ := (dsIntegrableOn_iff_pos_neg hα.2.2.1).mp hα
    obtain ⟨hm₂, hv₂⟩ := dsIntegrableMono_integrator_add hP
      (dsIntegrableMono_integrator_const hα.1 hα.2.1 (α a))
    let γ₂ : ℝ → ℝ := posVariationFun a b α + fun _ : ℝ ↦ α a
    have hd_neg : ∀ x ∈ Set.Icc a b, (-α) x = negVariationFun a b α x - γ₂ x := fun x _ ↦ by
      simp only [γ₂, Pi.neg_apply, Pi.add_apply]; linarith [jordan_decomposition_eq a b α x]
    have hbv_neg : BoundedVariationOn (-α) (Set.Icc a b) := by
      have heq : (-α) = fun x ↦ (-1 : ℝ) * α x := by ext; simp
      exact heq ▸ boundedVariationOn_const_mul_Icc (-1) hα.2.2.1
    have hneg : DSIntegrableOn f (-α) a b :=
      ⟨hα.1, hα.2.1, hbv_neg, _, _, hN.2.2.1, hm₂.2.2.1, hd_neg, hN, hm₂⟩
    have hneg_eq : dsIntegral a b f (-α) = -dsIntegral a b f α := by
      rw [hneg.dsIntegral_eq_decomp hd_neg hN hm₂, hv₂,
        dsLowerIntegral_integrator_const hα.1 hα.2.1 (α a),
        dsIntegral_eq_pos_sub_neg hα, hP.dsIntegral_eq_lower, hN.dsIntegral_eq_lower]; ring
    obtain ⟨hi, hv⟩ := hnonneg (neg_nonneg.mpr hc.le) hneg
    have heq : (fun x ↦ -c * (-α) x) = fun x ↦ c * α x := by ext; simp
    exact ⟨heq ▸ hi, by rw [← heq, hv, hneg_eq]; ring⟩
theorem dsIntegrableOn_integrator_const_mul (c : ℝ) {f α : ℝ → ℝ} (hα : DSIntegrableOn f α a b) :
    DSIntegrableOn f (fun x ↦ c * α x) a b := (dsIntegrableOn_and_eq_integrator_const_mul c hα).1
theorem dsIntegral_integrator_const_mul (c : ℝ) {f α : ℝ → ℝ} (hα : DSIntegrableOn f α a b) :
    dsIntegral a b f (fun x ↦ c * α x) = c * dsIntegral a b f α :=
  (dsIntegrableOn_and_eq_integrator_const_mul c hα).2
theorem dsIntegrableOn_integrator_sub {f α β : ℝ → ℝ}
    (hα : DSIntegrableOn f α a b) (hβ : DSIntegrableOn f β a b) : DSIntegrableOn f (α - β) a b := by
  have heq : α - β = α + fun x ↦ (-1 : ℝ) * β x := by ext; simp [sub_eq_add_neg]
  exact heq ▸ dsIntegrableOn_integrator_add hα (dsIntegrableOn_integrator_const_mul (-1) hβ)
theorem dsIntegral_integrator_sub {f α β : ℝ → ℝ}
    (hα : DSIntegrableOn f α a b) (hβ : DSIntegrableOn f β a b) :
    dsIntegral a b f (α - β) = dsIntegral a b f α - dsIntegral a b f β := by
  have heq : α - β = α + fun x ↦ (-1 : ℝ) * β x := by ext; simp [sub_eq_add_neg]
  rw [heq, dsIntegral_integrator_add hα (dsIntegrableOn_integrator_const_mul (-1) hβ),
    dsIntegral_integrator_const_mul (-1) hβ]; ring
theorem abs_dsIntegral_le_variation {M : ℝ} {f α : ℝ → ℝ}
    (hfM : ∀ x ∈ Set.Icc a b, |f x| ≤ M) (hα : BoundedVariationOn α (Set.Icc a b)) :
    |dsIntegral a b f α| ≤ M * (eVariationOn α (Set.Icc a b)).toReal := by
  by_cases h : DSIntegrableOn f α a b
  · obtain ⟨hP, hN⟩ := (dsIntegrableOn_iff_pos_neg hα).mp h
    have hv : (fun _ : ℝ ↦ -M) ∈ lowerStepSet a b f :=
      ⟨isStepFun_const h.1 (-M), fun x hx ↦ (abs_le.mp (hfM x hx)).1⟩
    have hu : (fun _ : ℝ ↦ M) ∈ upperStepSet a b f :=
      ⟨isStepFun_const h.1 M, fun x hx ↦ (abs_le.mp (hfM x hx)).2⟩
    have hbd : ∀ {β : ℝ → ℝ} (hβ : DSIntegrableMono f β a b),
        -M * (β b - β a) ≤ dsLowerIntegral a b f β ∧ dsLowerIntegral a b f β ≤ M * (β b - β a) :=
      fun hβ ↦ ⟨(dsStepIntegral_const h.1 (-M) _).symm.trans_le
          (dsStepIntegral_le_dsLowerIntegral h.2.1 hβ.2.2.1 hv),
        (hβ.2.2.2.le.trans (dsUpperIntegral_le_dsStepIntegral h.2.1 hβ.2.2.1 hu)).trans_eq
          (dsStepIntegral_const h.1 M _)⟩
    have hPb := hbd hP; have hNb := hbd hN
    rw [posVariationFun_left, sub_zero] at hPb; rw [negVariationFun_left, sub_zero] at hNb
    have hsum := (posVariationFun_add_negVariationFun a b α b).trans (variationFun_right h.1.le α)
    rw [dsIntegral_eq_pos_sub_neg h, hP.dsIntegral_eq_lower, hN.dsIntegral_eq_lower]
    refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [congrArg (M * ·) hsum]
  · rw [dsIntegral_of_not_dsIntegrableOn h, abs_zero]
    rcases le_or_gt a b with hab | hba
    · exact mul_nonneg ((abs_nonneg (f a)).trans (hfM a ⟨le_rfl, hab⟩)) ENNReal.toReal_nonneg
    · simp [Set.Icc_eq_empty hba.not_ge]
private lemma dsIntegrableMono_of_tendstoBVNorm {f : ℝ → ℝ} {βseq : ℕ → ℝ → ℝ} {β : ℝ → ℝ}
    (hmono : MonotoneOn β (Set.Icc a b)) (hconv : TendstoBVNorm a b βseq β)
    (hint : ∀ k, DSIntegrableMono f (βseq k) a b) : DSIntegrableMono f β a b := by
  have hab := (hint 0).1; obtain ⟨M, hM_pos, hfM⟩ := exists_pos_abs_bound (hint 0).2.1
  refine (dsIntegrableMono_iff_eps hab hmono).mpr fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ((tendstoBVNorm_def a b βseq β).mp hconv).2
    (ε / (3 * M)) (div_pos hε (by positivity))
  have hbvK : bvNorm a b (βseq K - β) < ε / (3 * M) := by
    simpa [Real.dist_eq, abs_of_nonneg (bvNorm_nonneg hab.le _)] using hK K le_rfl
  obtain ⟨u, v, huv, hbd, hstepK⟩ :=
    (hint K).exists_stepBracket_abs_le hfM (by positivity : 0 < ε / 3)
  refine ⟨u, v, huv, ?_⟩
  have hdiff_bdd : ∀ x ∈ Set.Icc a b, |(u - v) x| ≤ 2 * M := fun x hx ↦ by
    simp only [Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith [(hbd x hx).1, (hbd x hx).2, (huv.2.2 x hx).trans (huv.1.2 x hx)],
      by linarith [(hbd x hx).1, (hbd x hx).2]⟩
  have herr : |dsStepIntegral a b (u - v) (β - βseq K)| ≤ 2 * M * bvNorm a b (βseq K - β) :=
    (abs_dsStepIntegral_le_variation hdiff_bdd (((tendstoBVNorm_def a b βseq β).mp hconv).1.sub
      (boundedVariationOn_of_monotoneOn (hint K).2.2.1))).trans
      (mul_le_mul_of_nonneg_left
        ((toReal_eVariationOn_le_bvNorm hab.le _).trans_eq (bvNorm_sub_comm a b β (βseq K)))
        (by positivity))
  have hdecomp : dsStepIntegral a b (u - v) β =
      dsStepIntegral a b (u - v) (βseq K) + dsStepIntegral a b (u - v) (β - βseq K) := by
    conv_lhs => rw [show β = βseq K + (β - βseq K) by ext; simp]
    exact dsStepIntegral_integrator_add a b (u - v) (βseq K) (β - βseq K)
  have hmul : 2 * M * bvNorm a b (βseq K - β) < 2 * ε / 3 :=
    (mul_lt_mul_of_pos_left hbvK (by positivity)).trans_eq (by field_simp)
  linarith [le_abs_self (dsStepIntegral a b (u - v) (β - βseq K))]
/-- Integrator convergence in `bvNorm` preserves `DSIntegrableOn`. -/
theorem dsIntegrableOn_of_tendstoBVNorm {f : ℝ → ℝ} {αseq : ℕ → ℝ → ℝ} {α : ℝ → ℝ}
    (hconv : TendstoBVNorm a b αseq α) (hint : ∀ k, DSIntegrableOn f (αseq k) a b) :
    DSIntegrableOn f α a b := by
  have hab := (hint 0).1
  have hseq_bv : ∀ k, BoundedVariationOn (αseq k) (Set.Icc a b) := fun k ↦ (hint k).2.2.1
  have hα := ((tendstoBVNorm_def a b αseq α).mp hconv).1; exact (dsIntegrableOn_iff_pos_neg hα).mpr
    ⟨dsIntegrableMono_of_tendstoBVNorm (monotoneOn_posVariationFun hab.le hα)
      (hconv.posVariationFun hab.le hseq_bv)
      (fun k ↦ ((dsIntegrableOn_iff_pos_neg (hseq_bv k)).mp (hint k)).1),
     dsIntegrableMono_of_tendstoBVNorm (monotoneOn_negVariationFun hab.le hα)
      (hconv.negVariationFun hab.le hseq_bv)
      (fun k ↦ ((dsIntegrableOn_iff_pos_neg (hseq_bv k)).mp (hint k)).2)⟩
/-- Integrator convergence in `bvNorm` implies convergence of interior Darboux-Stieltjes integrals.
-/
theorem tendsto_dsIntegral_of_tendstoBVNorm {f : ℝ → ℝ} {αseq : ℕ → ℝ → ℝ} {α : ℝ → ℝ}
    (hconv : TendstoBVNorm a b αseq α) (hint : ∀ k, DSIntegrableOn f (αseq k) a b) :
    Filter.Tendsto (fun k ↦ dsIntegral a b f (αseq k)) Filter.atTop
      (nhds (dsIntegral a b f α)) := by
  have hlim := dsIntegrableOn_of_tendstoBVNorm hconv hint
  obtain ⟨M, hM_pos, hfM⟩ := exists_pos_abs_bound hlim.2.1
  obtain ⟨hα, hbv_lim⟩ := (tendstoBVNorm_def a b αseq α).mp hconv
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp hbv_lim (ε / M) (div_pos hε hM_pos)] with k hk
  rw [Real.dist_eq, ← dsIntegral_integrator_sub (hint k) hlim]
  have hk' : bvNorm a b (αseq k - α) < ε / M := by
    simpa [Real.dist_eq, abs_of_nonneg (bvNorm_nonneg hlim.1.le _)] using hk
  exact ((abs_dsIntegral_le_variation hfM ((hint k).2.2.1.sub hα)).trans
    (mul_le_mul_of_nonneg_left (toReal_eVariationOn_le_bvNorm hlim.1.le _) hM_pos.le)).trans_lt
    ((mul_lt_mul_of_pos_left hk' hM_pos).trans_eq (mul_div_cancel₀ ε hM_pos.ne'))
/-- Every continuous function on `[a, b]` (`a < b`) is `DSIntegrableOn` against every
`α ∈ BV[a, b]` (`[TSI, Theorem 4.35]`). -/
theorem dsIntegrableOn_of_continuousOn (hab : a < b) {f α : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hα : BoundedVariationOn α (Set.Icc a b)) :
    DSIntegrableOn f α a b := by
  have hf_bdd := (isCompact_Icc.image_of_continuousOn hf).isBounded
  have hucont := isCompact_Icc.uniformContinuousOn_of_continuous hf
  have hmono : ∀ {β : ℝ → ℝ}, MonotoneOn β (Set.Icc a b) → DSIntegrableMono f β a b := by
    intro β hβ
    rcases (sub_nonneg.mpr (hβ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)).eq_or_lt with hz | hpos
    · have hEq : Set.EqOn β (fun _ ↦ β a) (Set.Icc a b) := fun x hx ↦
        le_antisymm ((hβ hx ⟨hab.le, le_rfl⟩ hx.2).trans (by linarith))
          (hβ ⟨le_rfl, hab.le⟩ hx hx.1)
      exact (dsIntegrableMono_congr_integrator hEq.symm).mp
        (dsIntegrableMono_integrator_const hab hf_bdd (β a))
    · refine (dsIntegrableMono_iff_eps hab hβ).mpr fun ε hε ↦ ?_
      let η := ε / (2 * (β b - β a))
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hucont η (div_pos hε (by positivity))
      obtain ⟨P, hPmesh⟩ := exists_uniform_mesh_lt hab hδ
      refine ⟨bestFitUpper P f, bestFitLower P f, isStepBracket_bestFit P hf_bdd, ?_⟩
      rw [dsStepIntegral_sub (isStepFun_bestFitUpper P f) (isStepFun_bestFitLower P f) β,
        dsStepIntegral_eq_with (isStepOnPartition_bestFitUpper P f) β,
        dsStepIntegral_eq_with (isStepOnPartition_bestFitLower P f) β,
        dsStepIntegralWith_def, dsStepIntegralWith_def, ← Finset.sum_sub_distrib]
      have hcell_le : ∀ i : Fin P.n,
          sSup (f '' P.openCell i) - sInf (f '' P.openCell i) ≤ η := fun i ↦ by
        rw [sub_le_iff_le_add]
        refine csSup_le ((P.openCell_nonempty i).image f) fun _ ⟨x, hx, hfx⟩ ↦ ?_
        rw [← hfx, ← sub_le_iff_le_add']
        refine le_csInf ((P.openCell_nonempty i).image f) fun _ ⟨y, hy, hfy⟩ ↦ ?_
        have hdist : dist x y < δ := by
          rw [Real.dist_eq]
          exact (abs_sub_lt_iff.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩).trans
            ((P.sub_le_mesh i).trans_lt hPmesh)
        have hfxy := huc x (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo i hx))
          y (Set.Ioo_subset_Icc_self (P.openCell_subset_Ioo i hy)) hdist
        rw [Real.dist_eq] at hfxy; rw [← hfy]; linarith [(abs_lt.mp hfxy).2]
      refine (calc ∑ i : Fin P.n, (P.cellVal (bestFitUpper P f) i *
              classicalAlphaLength β (P.pts i.castSucc) (P.pts i.succ) -
            P.cellVal (bestFitLower P f) i *
              classicalAlphaLength β (P.pts i.castSucc) (P.pts i.succ))
        _ = ∑ i : Fin P.n, (sSup (f '' P.openCell i) - sInf (f '' P.openCell i)) *
              (β (P.pts i.succ) - β (P.pts i.castSucc)) := Finset.sum_congr rfl fun i _ ↦ by
                rw [cellVal_bestFitUpper, cellVal_bestFitLower, classicalAlphaLength_def]; ring
        _ ≤ ∑ i : Fin P.n, η * (β (P.pts i.succ) - β (P.pts i.castSucc)) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcell_le i)
              (sub_nonneg.mpr (hβ (P.pts_mem_Icc i.castSucc) (P.pts_mem_Icc i.succ)
                (P.pts_castSucc_lt_succ i).le))
        _ = η * (β b - β a) := by rw [← Finset.mul_sum, sum_pts_sub P β]).trans_lt ?_
      have hhalf : η * (β b - β a) = ε / 2 := by dsimp [η]; field_simp
      linarith
  exact (dsIntegrableOn_iff_pos_neg hα).mpr
    ⟨hmono (monotoneOn_posVariationFun hab.le hα), hmono (monotoneOn_negVariationFun hab.le hα)⟩

end DSGeneral

end Papers.arxiv_2405_18341

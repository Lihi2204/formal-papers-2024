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

public import Papers.arxiv_2405_18341.OneSidedLimits
public import Papers.arxiv_2405_18341.StepFunctions

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Classical Riemann-Stieltjes, Exterior Darboux-Stieltjes, and Ross Upper/Lower Sum Integrals

This module formalizes the classical Riemann-Stieltjes integral (`RS`), the exterior
Darboux-Stieltjes integral (`DS^e`), and Ross's original upper/lower-sum integral (`RDS^*`) on
`[a, b]`, following Section 1 of David Cruz-Uribe, OFS and Jacob Glidewell, *The
Ross-Darboux-Stieltjes Integral* (`arXiv:2405.18341v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_18341.rsSum`, `Papers.arxiv_2405_18341.HasRSIntegral`,
  `Papers.arxiv_2405_18341.RSIntegrableOn`, `Papers.arxiv_2405_18341.rsIntegral`: classical
  Riemann-Stieltjes sums, integrability, and integral.
* `Papers.arxiv_2405_18341.extUpperSum`, `Papers.arxiv_2405_18341.extLowerSum`,
  `Papers.arxiv_2405_18341.extUpperIntegral`, `Papers.arxiv_2405_18341.extLowerIntegral`,
  `Papers.arxiv_2405_18341.ExtDSIntegrableOn`, `Papers.arxiv_2405_18341.extDSIntegral`:
  exterior Darboux-Stieltjes sums, upper/lower integrals, and integral.
* `Papers.arxiv_2405_18341.rossJumpSum`, `Papers.arxiv_2405_18341.rossUpperSum`,
  `Papers.arxiv_2405_18341.rossLowerSum`, `Papers.arxiv_2405_18341.rossUpperIntegral`,
  `Papers.arxiv_2405_18341.rossLowerIntegral`, `Papers.arxiv_2405_18341.RossDSIntegrableOn`,
  `Papers.arxiv_2405_18341.rossDSIntegral`,
  `Papers.arxiv_2405_18341.rossDSIntegrableOn_iff_eps`: Ross upper/lower sums, integral, and
  `ε`-criterion.

## Source correspondence

* Section 1, `\label{defn:rs-integral}`: `rsSum`, `HasRSIntegral`, `RSIntegrableOn`, `rsIntegral`.
* Section 1, `\label{defn:DS-integral}`: `extUpperSum`, `extLowerSum`, `extUpperIntegral`,
  `extLowerIntegral`, `ExtDSIntegrableOn`, `extDSIntegral`.
* Section 1, `\label{def: RossIntegral}`: `rossJumpSum`, `rossUpperSum`, `rossLowerSum`,
  `rossUpperIntegral`, `rossLowerIntegral`, `RossDSIntegrableOn`, `rossDSIntegral`,
  `rossDSIntegrableOn_iff_eps`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_18341

open Filter Set
open scoped Topology ENNReal NNReal

/-! ### Private partition and boundedness helpers -/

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
private lemma isBounded_neg_image {s : Set ℝ} {f : ℝ → ℝ} (hf : Bornology.IsBounded (f '' s)) :
    Bornology.IsBounded ((-f) '' s) := by
  have heq : (-f) '' s = (fun y : ℝ ↦ -y) '' (f '' s) := by
    ext y; simp only [Set.mem_image, Pi.neg_apply]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨f x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
  rw [heq]; exact LipschitzWith.id.neg.isBounded_image hf
private lemma sInf_image_eq_neg_sSup_neg {s : Set ℝ} (hs : s.Nonempty) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' s)) : sInf (f '' s) = -sSup ((-f) '' s) := by
  have hbelow := hf.bddBelow; have habove := (isBounded_neg_image hf).bddAbove
  refine le_antisymm ?_ (le_csInf (hs.image f) fun _ ⟨x, hx, hy⟩ ↦ by
    rw [← hy, neg_le]; exact le_csSup habove ⟨x, hx, rfl⟩)
  rw [le_neg]; refine csSup_le (hs.image (-f)) fun _ ⟨x, hx, hy⟩ ↦ ?_
  rw [← hy, Pi.neg_apply, neg_le_neg_iff]; exact csInf_le hbelow ⟨x, hx, rfl⟩
private lemma partition_range_bounds {a b : ℝ} {L U : IntervalPartition a b → ℝ} (hab : a < b)
    (h : ∀ P Q, L P ≤ U Q) : BddAbove (Set.range L) ∧ BddBelow (Set.range U) ∧
      sSup (Set.range L) ≤ sInf (Set.range U) :=
  ⟨⟨U (IntervalPartition.trivial hab), by rintro _ ⟨P, rfl⟩; exact h P _⟩,
   ⟨L (IntervalPartition.trivial hab), by rintro _ ⟨P, rfl⟩; exact h _ P⟩,
   csSup_le ⟨_, IntervalPartition.trivial hab, rfl⟩ fun _ ⟨P, hP⟩ ↦ hP ▸
     le_csInf ⟨_, IntervalPartition.trivial hab, rfl⟩ fun _ ⟨Q, hQ⟩ ↦ hQ ▸ h P Q⟩

/-! ### Classical Riemann-Stieltjes integral -/

section RiemannStieltjes

variable {a b : ℝ}

/-- Classical Riemann-Stieltjes sum `∑_{i=1}^n f(x_i^*) (α(x_i) - α(x_{i-1}))` on `P`. -/
def rsSum (P : IntervalPartition a b) (tags : Fin P.n → ℝ) (f α : ℝ → ℝ) : ℝ :=
  ∑ i : Fin P.n, f (tags i) * (α (P.pts i.succ) - α (P.pts i.castSucc))
theorem rsSum_def (P : IntervalPartition a b) (tags : Fin P.n → ℝ) (f α : ℝ → ℝ) :
    rsSum P tags f α = ∑ i : Fin P.n, f (tags i) * (α (P.pts i.succ) - α (P.pts i.castSucc)) := rfl
/-- `f` has classical Riemann-Stieltjes integral `A` with respect to `α` on `[a, b]`. -/
def HasRSIntegral (f α : ℝ → ℝ) (a b A : ℝ) : Prop :=
  a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ BoundedVariationOn α (Set.Icc a b) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ (P : IntervalPartition a b) (tags : Fin P.n → ℝ),
      (∀ i, tags i ∈ P.closedCell i) → P.mesh < δ → |rsSum P tags f α - A| < ε
theorem hasRSIntegral_def (f α : ℝ → ℝ) (a b A : ℝ) : HasRSIntegral f α a b A =
    (a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ BoundedVariationOn α (Set.Icc a b) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (P : IntervalPartition a b) (tags : Fin P.n → ℝ),
        (∀ i, tags i ∈ P.closedCell i) → P.mesh < δ → |rsSum P tags f α - A| < ε) := rfl
/-- Uniqueness of the classical Riemann-Stieltjes integral value. -/
theorem HasRSIntegral.unique {f α : ℝ → ℝ} {A₁ A₂ : ℝ}
    (h₁ : HasRSIntegral f α a b A₁) (h₂ : HasRSIntegral f α a b A₂) : A₁ = A₂ := by
  by_contra hne; have hε : 0 < |A₁ - A₂| / 2 := half_pos (abs_sub_pos.mpr hne)
  obtain ⟨δ₁, hδ₁, H₁⟩ := h₁.2.2.2 _ hε; obtain ⟨δ₂, hδ₂, H₂⟩ := h₂.2.2.2 _ hε
  obtain ⟨P, hP⟩ := exists_uniform_mesh_lt h₁.1 (lt_min hδ₁ hδ₂)
  have ht : ∀ i, P.cellMid i ∈ P.closedCell i :=
    fun i ↦ P.openCell_subset_closedCell i (P.cellMid_mem_openCell i)
  have b1 := H₁ P P.cellMid ht (hP.trans_le (min_le_left _ _))
  have b2 := H₂ P P.cellMid ht (hP.trans_le (min_le_right _ _))
  have htri : |A₁ - A₂| ≤ |rsSum P P.cellMid f α - A₁| + |rsSum P P.cellMid f α - A₂| := by
    calc |A₁ - A₂| = |(A₁ - rsSum P P.cellMid f α) + (rsSum P P.cellMid f α - A₂)| := by ring_nf
      _ ≤ |A₁ - rsSum P P.cellMid f α| + |rsSum P P.cellMid f α - A₂| := abs_add_le _ _
      _ = |rsSum P P.cellMid f α - A₁| + |rsSum P P.cellMid f α - A₂| := by rw [abs_sub_comm]
  linarith
/-- Classical Riemann-Stieltjes integrability of `f` with respect to `α` on `[a, b]`. -/
def RSIntegrableOn (f α : ℝ → ℝ) (a b : ℝ) : Prop := ∃ A : ℝ, HasRSIntegral f α a b A
theorem rsIntegrableOn_def (f α : ℝ → ℝ) (a b : ℝ) :
    RSIntegrableOn f α a b = ∃ A : ℝ, HasRSIntegral f α a b A := rfl
/-- Classical Riemann-Stieltjes integral `(RS) ∫_a^b f dα`, equal to `0` when not integrable. -/
def rsIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  dite (h := Classical.propDecidable _) (RSIntegrableOn f α a b) (fun h ↦ h.choose) (fun _ ↦ 0)
theorem rsIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    rsIntegral a b f α = dite (h := Classical.propDecidable _) (RSIntegrableOn f α a b)
      (fun h ↦ h.choose) (fun _ ↦ 0) := rfl
theorem HasRSIntegral.rsIntegrableOn {f α : ℝ → ℝ} {A : ℝ} (h : HasRSIntegral f α a b A) :
    RSIntegrableOn f α a b := ⟨A, h⟩
theorem RSIntegrableOn.hasRSIntegral {f α : ℝ → ℝ} (h : RSIntegrableOn f α a b) :
    HasRSIntegral f α a b (rsIntegral a b f α) := by
  classical simp only [rsIntegral_def, h, ↓reduceDIte]; exact h.choose_spec
theorem HasRSIntegral.rsIntegral_eq {f α : ℝ → ℝ} {A : ℝ} (h : HasRSIntegral f α a b A) :
    rsIntegral a b f α = A := h.rsIntegrableOn.hasRSIntegral.unique h
theorem rsIntegral_of_not_rsIntegrableOn {f α : ℝ → ℝ} (h : ¬ RSIntegrableOn f α a b) :
    rsIntegral a b f α = 0 := by classical simp [rsIntegral_def, h]

end RiemannStieltjes

/-! ### Exterior Darboux-Stieltjes integral -/

section ExteriorDS

variable {a b : ℝ}

/-- Exterior Darboux-Stieltjes upper sum `U_α^e(f, P)` over closed partition cells. -/
def extUpperSum (P : IntervalPartition a b) (f α : ℝ → ℝ) : ℝ :=
  ∑ i : Fin P.n, sSup (f '' P.closedCell i) * (α (P.pts i.succ) - α (P.pts i.castSucc))
/-- Exterior Darboux-Stieltjes lower sum `L_α^e(f, P)` over closed partition cells. -/
def extLowerSum (P : IntervalPartition a b) (f α : ℝ → ℝ) : ℝ :=
  ∑ i : Fin P.n, sInf (f '' P.closedCell i) * (α (P.pts i.succ) - α (P.pts i.castSucc))
/-- Exterior Darboux-Stieltjes upper integral `inf_P U_α^e(f, P)`. -/
def extUpperIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  sInf (Set.range fun P : IntervalPartition a b ↦ extUpperSum P f α)
/-- Exterior Darboux-Stieltjes lower integral `sup_P L_α^e(f, P)`. -/
def extLowerIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun P : IntervalPartition a b ↦ extLowerSum P f α)
/-- Exterior Darboux-Stieltjes integrability of `f ∈ B[a, b]` with respect to monotone `α`. -/
def ExtDSIntegrableOn (f α : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ MonotoneOn α (Set.Icc a b) ∧
    extUpperIntegral a b f α = extLowerIntegral a b f α
/-- Exterior Darboux-Stieltjes integral `(DS) ∫_a^b f dα` for monotone integrators. -/
def extDSIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  dite (h := Classical.propDecidable _) (ExtDSIntegrableOn f α a b)
    (fun _ ↦ extUpperIntegral a b f α) (fun _ ↦ 0)
theorem extUpperSum_def (P : IntervalPartition a b) (f α : ℝ → ℝ) : extUpperSum P f α =
    ∑ i : Fin P.n, sSup (f '' P.closedCell i) * (α (P.pts i.succ) - α (P.pts i.castSucc)) := rfl
theorem extLowerSum_def (P : IntervalPartition a b) (f α : ℝ → ℝ) : extLowerSum P f α =
    ∑ i : Fin P.n, sInf (f '' P.closedCell i) * (α (P.pts i.succ) - α (P.pts i.castSucc)) := rfl
theorem extUpperIntegral_def (a b : ℝ) (f α : ℝ → ℝ) : extUpperIntegral a b f α =
    sInf (Set.range fun P : IntervalPartition a b ↦ extUpperSum P f α) := rfl
theorem extLowerIntegral_def (a b : ℝ) (f α : ℝ → ℝ) : extLowerIntegral a b f α =
    sSup (Set.range fun P : IntervalPartition a b ↦ extLowerSum P f α) := rfl
theorem extDSIntegrableOn_def (f α : ℝ → ℝ) (a b : ℝ) : ExtDSIntegrableOn f α a b =
    (a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ MonotoneOn α (Set.Icc a b) ∧
      extUpperIntegral a b f α = extLowerIntegral a b f α) := rfl
theorem extDSIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    extDSIntegral a b f α = dite (h := Classical.propDecidable _) (ExtDSIntegrableOn f α a b)
      (fun _ ↦ extUpperIntegral a b f α) (fun _ ↦ 0) := rfl
theorem ExtDSIntegrableOn.extDSIntegral_eq_upper {f α : ℝ → ℝ} (h : ExtDSIntegrableOn f α a b) :
    extDSIntegral a b f α = extUpperIntegral a b f α := by classical simp [extDSIntegral_def, h]
theorem ExtDSIntegrableOn.extDSIntegral_eq_lower {f α : ℝ → ℝ} (h : ExtDSIntegrableOn f α a b) :
    extDSIntegral a b f α = extLowerIntegral a b f α := by rw [h.extDSIntegral_eq_upper, h.2.2.2]
theorem extDSIntegral_of_not_extDSIntegrableOn {f α : ℝ → ℝ} (h : ¬ ExtDSIntegrableOn f α a b) :
    extDSIntegral a b f α = 0 := by classical simp [extDSIntegral_def, h]
private lemma extLowerSum_eq_neg_extUpperSum_neg (P : IntervalPartition a b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (α : ℝ → ℝ) :
    extLowerSum P f α = -extUpperSum P (-f) α := by
  rw [extLowerSum_def, extUpperSum_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [sInf_image_eq_neg_sSup_neg (P.closedCell_nonempty i)
      (hf.subset (Set.image_mono (P.closedCell_subset_Icc i))), neg_mul]
theorem extUpperSum_le_of_isRefinement {P Q : IntervalPartition a b} {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b))
    (hQP : Q.IsRefinement P) : extUpperSum Q f α ≤ extUpperSum P f α := by
  refine hQP.induction_insert (motive := fun S ↦ extUpperSum S f α ≤ extUpperSum P f α) le_rfl
    fun R y hy _ _ _ hyR ih ↦ le_trans ?_ ih
  have hyIcc : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hy
  obtain ⟨ℓ, hyℓ, -⟩ := R.existsUnique_mem_openCell_of_notMem_pointSet hyIcc hyR
  have hsplit := R.sum_insertPt_openCell hyℓ (fun c d ↦ sSup (f '' Set.Icc c d) * (α d - α c))
  simp only [← IntervalPartition.closedCell_def, ← extUpperSum_def] at hsplit
  have hbdd := (hf.subset (Set.image_mono (R.closedCell_subset_Icc ℓ))).bddAbove
  have h1 := mul_le_mul_of_nonneg_right
    (csSup_le ((Set.nonempty_Icc.mpr hyℓ.1.le).image f) fun _ ⟨x, hx, hyx⟩ ↦
      hyx ▸ le_csSup hbdd ⟨x, ⟨hx.1, hx.2.trans hyℓ.2.le⟩, rfl⟩)
    (sub_nonneg.mpr (hα (R.pts_mem_Icc ℓ.castSucc) hyIcc hyℓ.1.le))
  have h2 := mul_le_mul_of_nonneg_right
    (csSup_le ((Set.nonempty_Icc.mpr hyℓ.2.le).image f) fun _ ⟨x, hx, hyx⟩ ↦
      hyx ▸ le_csSup hbdd ⟨x, ⟨hyℓ.1.le.trans hx.1, hx.2⟩, rfl⟩)
    (sub_nonneg.mpr (hα hyIcc (R.pts_mem_Icc ℓ.succ) hyℓ.2.le))
  linarith
theorem extLowerSum_le_of_isRefinement {P Q : IntervalPartition a b} {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b))
    (hQP : Q.IsRefinement P) : extLowerSum P f α ≤ extLowerSum Q f α := by
  rw [extLowerSum_eq_neg_extUpperSum_neg P hf, extLowerSum_eq_neg_extUpperSum_neg Q hf]
  exact neg_le_neg (extUpperSum_le_of_isRefinement (isBounded_neg_image hf) hα hQP)
theorem extLowerSum_le_extUpperSum_any (P Q : IntervalPartition a b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    extLowerSum P f α ≤ extUpperSum Q f α := by
  have hc := P.isCommonRefinement_commonRefinement Q; let R := P.commonRefinement Q
  have hmid : extLowerSum R f α ≤ extUpperSum R f α := Finset.sum_le_sum fun i _ ↦ by
    have hbdd := hf.subset (Set.image_mono (R.closedCell_subset_Icc i))
    obtain ⟨x, hx⟩ := R.closedCell_nonempty i; exact mul_le_mul_of_nonneg_right
      ((csInf_le hbdd.bddBelow ⟨x, hx, rfl⟩).trans (le_csSup hbdd.bddAbove ⟨x, hx, rfl⟩))
      (sub_nonneg.mpr (hα (R.pts_mem_Icc i.castSucc) (R.pts_mem_Icc i.succ)
        (R.pts_castSucc_lt_succ i).le))
  exact (extLowerSum_le_of_isRefinement hf hα hc.1).trans
    (hmid.trans (extUpperSum_le_of_isRefinement hf hα hc.2))
theorem extLowerSum_le_extLowerIntegral (P : IntervalPartition a b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    extLowerSum P f α ≤ extLowerIntegral a b f α :=
  le_csSup (partition_range_bounds P.lt_endpoints
    (fun Q R ↦ extLowerSum_le_extUpperSum_any Q R hf hα)).1 ⟨P, rfl⟩
theorem extUpperIntegral_le_extUpperSum (P : IntervalPartition a b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    extUpperIntegral a b f α ≤ extUpperSum P f α :=
  csInf_le (partition_range_bounds P.lt_endpoints
    (fun Q R ↦ extLowerSum_le_extUpperSum_any Q R hf hα)).2.1 ⟨P, rfl⟩
theorem extLowerIntegral_le_extUpperIntegral (hab : a < b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    extLowerIntegral a b f α ≤ extUpperIntegral a b f α :=
  (partition_range_bounds hab fun P Q ↦ extLowerSum_le_extUpperSum_any P Q hf hα).2.2

end ExteriorDS

/-! ### Ross upper/lower-sum RDS* integral -/

section RossUpperLower

variable {a b : ℝ}

/-- Ross jump term `J_α(f, P) = ∑_{i=0}^n f(x_i) μ_α({x_i})` at the nodes of `P`. -/
def rossJumpSum (P : IntervalPartition a b) (f α : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (P.n + 1), f (P.pts i) * alphaLengthSingleton a b α (P.pts i)
/-- Ross upper sum `U_α^r(f, P)` over open partition cells plus jump weights. -/
def rossUpperSum (P : IntervalPartition a b) (f α : ℝ → ℝ) : ℝ := rossJumpSum P f α +
    ∑ i : Fin P.n, sSup (f '' P.openCell i) * alphaLengthIoo a b α (P.pts i.castSucc) (P.pts i.succ)
/-- Ross lower sum `L_α^r(f, P)` over open partition cells plus jump weights. -/
def rossLowerSum (P : IntervalPartition a b) (f α : ℝ → ℝ) : ℝ := rossJumpSum P f α +
    ∑ i : Fin P.n, sInf (f '' P.openCell i) * alphaLengthIoo a b α (P.pts i.castSucc) (P.pts i.succ)
/-- Ross upper integral `inf_P U_α^r(f, P)`. -/
def rossUpperIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  sInf (Set.range fun P : IntervalPartition a b ↦ rossUpperSum P f α)
/-- Ross lower integral `sup_P L_α^r(f, P)`. -/
def rossLowerIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun P : IntervalPartition a b ↦ rossLowerSum P f α)
/-- Ross upper/lower-sum integrability (`RDS^*_α[a, b]`) for bounded `f` and monotone `α`. -/
def RossDSIntegrableOn (f α : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ MonotoneOn α (Set.Icc a b) ∧
    rossUpperIntegral a b f α = rossLowerIntegral a b f α
/-- Ross upper/lower-sum integral `(RDS^*) ∫_a^b f dα` for monotone integrators. -/
def rossDSIntegral (a b : ℝ) (f α : ℝ → ℝ) : ℝ :=
  dite (h := Classical.propDecidable _) (RossDSIntegrableOn f α a b)
    (fun _ ↦ rossUpperIntegral a b f α) (fun _ ↦ 0)
theorem rossJumpSum_def (P : IntervalPartition a b) (f α : ℝ → ℝ) : rossJumpSum P f α =
    ∑ i : Fin (P.n + 1), f (P.pts i) * alphaLengthSingleton a b α (P.pts i) := rfl
theorem rossUpperSum_def (P : IntervalPartition a b) (f α : ℝ → ℝ) :
    rossUpperSum P f α = rossJumpSum P f α + ∑ i : Fin P.n,
      sSup (f '' P.openCell i) * alphaLengthIoo a b α (P.pts i.castSucc) (P.pts i.succ) := rfl
theorem rossLowerSum_def (P : IntervalPartition a b) (f α : ℝ → ℝ) :
    rossLowerSum P f α = rossJumpSum P f α + ∑ i : Fin P.n,
      sInf (f '' P.openCell i) * alphaLengthIoo a b α (P.pts i.castSucc) (P.pts i.succ) := rfl
theorem rossUpperIntegral_def (a b : ℝ) (f α : ℝ → ℝ) : rossUpperIntegral a b f α =
    sInf (Set.range fun P : IntervalPartition a b ↦ rossUpperSum P f α) := rfl
theorem rossLowerIntegral_def (a b : ℝ) (f α : ℝ → ℝ) : rossLowerIntegral a b f α =
    sSup (Set.range fun P : IntervalPartition a b ↦ rossLowerSum P f α) := rfl
theorem rossDSIntegrableOn_def (f α : ℝ → ℝ) (a b : ℝ) : RossDSIntegrableOn f α a b =
    (a < b ∧ Bornology.IsBounded (f '' Set.Icc a b) ∧ MonotoneOn α (Set.Icc a b) ∧
      rossUpperIntegral a b f α = rossLowerIntegral a b f α) := rfl
theorem rossDSIntegral_def (a b : ℝ) (f α : ℝ → ℝ) :
    rossDSIntegral a b f α = dite (h := Classical.propDecidable _) (RossDSIntegrableOn f α a b)
      (fun _ ↦ rossUpperIntegral a b f α) (fun _ ↦ 0) := rfl
theorem RossDSIntegrableOn.rossDSIntegral_eq_upper {f α : ℝ → ℝ} (h : RossDSIntegrableOn f α a b) :
    rossDSIntegral a b f α = rossUpperIntegral a b f α := by classical simp [rossDSIntegral_def, h]
theorem RossDSIntegrableOn.rossDSIntegral_eq_lower {f α : ℝ → ℝ} (h : RossDSIntegrableOn f α a b) :
    rossDSIntegral a b f α = rossLowerIntegral a b f α := by rw [h.rossDSIntegral_eq_upper, h.2.2.2]
theorem rossDSIntegral_of_not_rossDSIntegrableOn {f α : ℝ → ℝ} (h : ¬ RossDSIntegrableOn f α a b) :
    rossDSIntegral a b f α = 0 := by classical simp [rossDSIntegral_def, h]
private lemma rossLowerSum_eq_neg_rossUpperSum_neg (P : IntervalPartition a b) {f : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (α : ℝ → ℝ) :
    rossLowerSum P f α = -rossUpperSum P (-f) α := by
  have hj : rossJumpSum P (-f) α = -rossJumpSum P f α := by
    simp [rossJumpSum_def, ← Finset.sum_neg_distrib]
  rw [rossLowerSum_def, rossUpperSum_def, hj, neg_add, neg_neg]
  refine congrArg (rossJumpSum P f α + ·) (by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [sInf_image_eq_neg_sSup_neg (P.openCell_nonempty i)
        (hf.subset (Set.image_mono ((P.openCell_subset_Ioo i).trans Set.Ioo_subset_Icc_self))),
        neg_mul])
theorem rossUpperSum_le_of_isRefinement {P Q : IntervalPartition a b} {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b))
    (hQP : Q.IsRefinement P) : rossUpperSum Q f α ≤ rossUpperSum P f α := by
  have hab : a ≤ b := P.lt_endpoints.le
  refine hQP.induction_insert (motive := fun S ↦ rossUpperSum S f α ≤ rossUpperSum P f α) le_rfl
    fun R y hy _ _ _ hyR ih ↦ le_trans ?_ ih
  have hyIcc : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hy
  obtain ⟨ℓ, hyℓ, -⟩ := R.existsUnique_mem_openCell_of_notMem_pointSet hyIcc hyR
  have hjump := R.sum_insertPt_pts hyIcc hyR (fun x ↦ f x * alphaLengthSingleton a b α x)
  have hcell := R.sum_insertPt_openCell hyℓ
    (fun c d ↦ sSup (f '' Set.Ioo c d) * alphaLengthIoo a b α c d)
  simp only [← rossJumpSum_def] at hjump; simp only [← IntervalPartition.openCell_def] at hcell
  have hbdd :=
    (hf.subset (Set.image_mono ((R.openCell_subset_Ioo ℓ).trans Set.Ioo_subset_Icc_self))).bddAbove
  have h1 := mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨y, hyℓ, rfl⟩)
    (alphaLengthSingleton_nonneg hab hα y)
  have h2 := mul_le_mul_of_nonneg_right
    (csSup_le ((Set.nonempty_Ioo.mpr hyℓ.1).image f) fun _ ⟨x, hx, hyx⟩ ↦
      hyx ▸ le_csSup hbdd ⟨x, ⟨hx.1, hx.2.trans hyℓ.2⟩, rfl⟩)
    (alphaLengthIoo_nonneg hα (R.pts_mem_Icc ℓ.castSucc) hyIcc hyℓ.1)
  have h3 := mul_le_mul_of_nonneg_right
    (csSup_le ((Set.nonempty_Ioo.mpr hyℓ.2).image f) fun _ ⟨x, hx, hyx⟩ ↦
      hyx ▸ le_csSup hbdd ⟨x, ⟨hyℓ.1.trans hx.1, hx.2⟩, rfl⟩)
    (alphaLengthIoo_nonneg hα hyIcc (R.pts_mem_Icc ℓ.succ) hyℓ.2)
  have hprod := congrArg (sSup (f '' R.openCell ℓ) * ·)
    (alphaLengthIoo_split a b α (R.pts ℓ.castSucc) y (R.pts ℓ.succ))
  rw [rossUpperSum_def, rossUpperSum_def]; linarith
theorem rossLowerSum_le_of_isRefinement {P Q : IntervalPartition a b} {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b))
    (hQP : Q.IsRefinement P) : rossLowerSum P f α ≤ rossLowerSum Q f α := by
  rw [rossLowerSum_eq_neg_rossUpperSum_neg P hf, rossLowerSum_eq_neg_rossUpperSum_neg Q hf]
  exact neg_le_neg (rossUpperSum_le_of_isRefinement (isBounded_neg_image hf) hα hQP)
theorem rossLowerSum_le_rossUpperSum_any (P Q : IntervalPartition a b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    rossLowerSum P f α ≤ rossUpperSum Q f α := by
  have hc := P.isCommonRefinement_commonRefinement Q; let R := P.commonRefinement Q
  have hmid : rossLowerSum R f α ≤ rossUpperSum R f α := by
    rw [rossLowerSum_def, rossUpperSum_def]
    refine add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ ?_)
    have hbdd :=
      hf.subset (Set.image_mono ((R.openCell_subset_Ioo i).trans Set.Ioo_subset_Icc_self))
    obtain ⟨x, hx⟩ := R.openCell_nonempty i; exact mul_le_mul_of_nonneg_right
      ((csInf_le hbdd.bddBelow ⟨x, hx, rfl⟩).trans (le_csSup hbdd.bddAbove ⟨x, hx, rfl⟩))
      (alphaLengthIoo_nonneg hα (R.pts_mem_Icc i.castSucc) (R.pts_mem_Icc i.succ)
        (R.pts_castSucc_lt_succ i))
  exact (rossLowerSum_le_of_isRefinement hf hα hc.1).trans
    (hmid.trans (rossUpperSum_le_of_isRefinement hf hα hc.2))
theorem bddAbove_range_rossLowerSum (hab : a < b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    BddAbove (Set.range fun P : IntervalPartition a b ↦ rossLowerSum P f α) :=
  (partition_range_bounds hab fun P Q ↦ rossLowerSum_le_rossUpperSum_any P Q hf hα).1
theorem bddBelow_range_rossUpperSum (hab : a < b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    BddBelow (Set.range fun P : IntervalPartition a b ↦ rossUpperSum P f α) :=
  (partition_range_bounds hab fun P Q ↦ rossLowerSum_le_rossUpperSum_any P Q hf hα).2.1
theorem rossLowerSum_le_rossLowerIntegral (P : IntervalPartition a b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    rossLowerSum P f α ≤ rossLowerIntegral a b f α :=
  le_csSup (bddAbove_range_rossLowerSum P.lt_endpoints hf hα) ⟨P, rfl⟩
theorem rossUpperIntegral_le_rossUpperSum (P : IntervalPartition a b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    rossUpperIntegral a b f α ≤ rossUpperSum P f α :=
  csInf_le (bddBelow_range_rossUpperSum P.lt_endpoints hf hα) ⟨P, rfl⟩
theorem rossLowerIntegral_le_rossUpperIntegral (hab : a < b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    rossLowerIntegral a b f α ≤ rossUpperIntegral a b f α :=
  (partition_range_bounds hab fun P Q ↦ rossLowerSum_le_rossUpperSum_any P Q hf hα).2.2
/-- Ross's `ε`-partition criterion for `RossDSIntegrableOn` (`[Ross, Theorem 35.6]`). -/
theorem rossDSIntegrableOn_iff_eps (hab : a < b) {f α : ℝ → ℝ}
    (hf : Bornology.IsBounded (f '' Set.Icc a b)) (hα : MonotoneOn α (Set.Icc a b)) :
    RossDSIntegrableOn f α a b ↔
      ∀ ε > 0, ∃ P : IntervalPartition a b, rossUpperSum P f α - rossLowerSum P f α < ε := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ⟨hab, hf, hα, ?_⟩⟩
  · have hneU : (Set.range fun P : IntervalPartition a b ↦ rossUpperSum P f α).Nonempty :=
      ⟨_, IntervalPartition.trivial hab, rfl⟩
    have hneL : (Set.range fun P : IntervalPartition a b ↦ rossLowerSum P f α).Nonempty :=
      ⟨_, IntervalPartition.trivial hab, rfl⟩
    obtain ⟨_, ⟨P₁, rfl⟩, hP₁⟩ := exists_lt_of_csInf_lt hneU
      (lt_add_of_pos_right (rossUpperIntegral a b f α) (half_pos hε))
    obtain ⟨_, ⟨P₂, rfl⟩, hP₂⟩ := exists_lt_of_lt_csSup hneL
      (sub_lt_self (rossLowerIntegral a b f α) (half_pos hε))
    have hc := P₁.isCommonRefinement_commonRefinement P₂; refine ⟨P₁.commonRefinement P₂, ?_⟩
    linarith [rossUpperSum_le_of_isRefinement hf hα hc.1,
      rossLowerSum_le_of_isRefinement hf hα hc.2, h.2.2.2]
  · refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
      (rossLowerIntegral_le_rossUpperIntegral hab hf hα)
    obtain ⟨P, hP⟩ := h ε hε
    linarith [rossLowerSum_le_rossLowerIntegral P hf hα, rossUpperIntegral_le_rossUpperSum P hf hα]
theorem RossDSIntegrableOn.rossLowerSum_le_and_le_rossUpperSum {f α : ℝ → ℝ}
    (h : RossDSIntegrableOn f α a b) (P : IntervalPartition a b) :
    rossLowerSum P f α ≤ rossDSIntegral a b f α ∧ rossDSIntegral a b f α ≤ rossUpperSum P f α :=
  ⟨(rossLowerSum_le_rossLowerIntegral P h.2.1 h.2.2.1).trans_eq h.rossDSIntegral_eq_lower.symm,
    h.rossDSIntegral_eq_upper.le.trans (rossUpperIntegral_le_rossUpperSum P h.2.1 h.2.2.1)⟩

end RossUpperLower

end Papers.arxiv_2405_18341

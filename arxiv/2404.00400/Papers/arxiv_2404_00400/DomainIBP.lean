module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hillen, Maria R. D’Orsogna, Jacob C.
   Mantooth, Alan E. Lindsay, "Mean First Passage Times for Transport Equations",
   arXiv:2404.00400v3, https://arxiv.org/abs/2404.00400v3, DOI: https://doi.org/10.1137/24m1647667.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Spatial Integration by Parts on Bounded Open Domains

Helper lemmas proving directional integration by parts on arbitrary bounded open sets
`Ω ⊆ EuclideanSpace ℝ (Fin n)` with Dirichlet boundary vanishing on `frontier Ω`, via
line slicing along coordinate directions and the 1D Fundamental Theorem of Calculus on
connected components of open subsets of `ℝ`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Papers.arxiv_2404_00400

private lemma isOpen_connectedComponentIn_real {U : Set ℝ} (hU : IsOpen U) (t : ℝ) :
    IsOpen (connectedComponentIn U t) := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp hU s (connectedComponentIn_subset U t hs)
  rw [Real.ball_eq_Ioo] at hrs
  have hsub : Set.Ioo (s - r) (s + r) ⊆ connectedComponentIn U t := by
    rw [connectedComponentIn_eq hs]
    exact isPreconnected_Ioo.subset_connectedComponentIn ⟨by linarith, by linarith⟩ hrs
  exact mem_nhds_iff.mpr ⟨r, hr, by rw [Real.ball_eq_Ioo]; exact hsub⟩

private lemma connectedComponentIn_eq_Ioo_of_isOpen_isBounded {U : Set ℝ} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {t : ℝ} (ht : t ∈ U) :
    ∃ a b : ℝ, a < b ∧ connectedComponentIn U t = Set.Ioo a b ∧
      a ∈ frontier U ∧ b ∈ frontier U := by
  let C := connectedComponentIn U t
  have hC_open : IsOpen C := isOpen_connectedComponentIn_real hU t
  have htC : t ∈ C := mem_connectedComponentIn ht
  obtain ⟨δ, hδ, hδC⟩ := Metric.isOpen_iff.mp hC_open t htC
  rw [Real.ball_eq_Ioo] at hδC
  have hC_ne : C.Nonempty := ⟨t, htC⟩
  have hC_bdd : Bornology.IsBounded C := hUb.subset (connectedComponentIn_subset U t)
  have hC_ba : BddAbove C := hC_bdd.bddAbove
  have hC_bb : BddBelow C := hC_bdd.bddBelow
  let a := sInf C
  let b := sSup C
  have hab : a < b := by
    have ha1 : a ≤ t - δ / 2 := csInf_le hC_bb (hδC ⟨by linarith, by linarith⟩)
    have hb1 : t + δ / 2 ≤ b := le_csSup hC_ba (hδC ⟨by linarith, by linarith⟩)
    linarith
  have hC_eq : C = Set.Ioo a b := by
    ext x
    constructor
    · intro hx
      obtain ⟨r, hr, hrC⟩ := Metric.isOpen_iff.mp hC_open x hx
      rw [Real.ball_eq_Ioo] at hrC
      have ha1 : a ≤ x - r / 2 := csInf_le hC_bb (hrC ⟨by linarith, by linarith⟩)
      have hb1 : x + r / 2 ≤ b := le_csSup hC_ba (hrC ⟨by linarith, by linarith⟩)
      exact ⟨by linarith, by linarith⟩
    · intro ⟨hax, hxb⟩
      obtain ⟨u, huC, hux⟩ := (csInf_lt_iff hC_bb hC_ne).mp hax
      obtain ⟨w, hwC, hxw⟩ := (lt_csSup_iff hC_ba hC_ne).mp hxb
      exact isPreconnected_connectedComponentIn.ordConnected.out huC hwC ⟨hux.le, hxw.le⟩
  have ha_cl : a ∈ closure U := by
    refine closure_mono (connectedComponentIn_subset U t) ?_
    change a ∈ closure C
    rw [hC_eq, closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  have hb_cl : b ∈ closure U := by
    refine closure_mono (connectedComponentIn_subset U t) ?_
    change b ∈ closure C
    rw [hC_eq, closure_Ioo hab.ne]
    exact ⟨hab.le, le_rfl⟩
  have ha_nU : a ∉ U := by
    intro haU
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU a haU
    rw [Real.ball_eq_Ioo] at hrU
    let z := min (a + r / 2) ((a + b) / 2)
    have hzI : z ∈ Set.Ioo (a - r) (a + r) := ⟨by
      have : a < z := lt_min (by linarith) (by linarith)
      linarith, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    have hzC : z ∈ C := by
      rw [hC_eq]
      exact ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    have hsub : Set.Ioo (a - r) (a + r) ⊆ C := by
      rw [show C = connectedComponentIn U z from connectedComponentIn_eq hzC]
      exact isPreconnected_Ioo.subset_connectedComponentIn hzI hrU
    have : a ≤ a - r / 2 := csInf_le hC_bb (hsub ⟨by linarith, by linarith⟩)
    linarith
  have hb_nU : b ∉ U := by
    intro hbU
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU b hbU
    rw [Real.ball_eq_Ioo] at hrU
    let z := max (b - r / 2) ((a + b) / 2)
    have hzI : z ∈ Set.Ioo (b - r) (b + r) := ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), by
      have : z < b := max_lt (by linarith) (by linarith)
      linarith⟩
    have hzC : z ∈ C := by
      rw [hC_eq]
      exact ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
    have hsub : Set.Ioo (b - r) (b + r) ⊆ C := by
      rw [show C = connectedComponentIn U z from connectedComponentIn_eq hzC]
      exact isPreconnected_Ioo.subset_connectedComponentIn hzI hrU
    have : b + r / 2 ≤ b := le_csSup hC_ba (hsub ⟨by linarith, by linarith⟩)
    linarith
  refine ⟨a, b, hab, hC_eq, ?_, ?_⟩
  · rw [frontier_eq_closure_inter_closure, hU.isClosed_compl.closure_eq, Set.mem_inter_iff,
      Set.mem_compl_iff]
    exact ⟨ha_cl, ha_nU⟩
  · rw [frontier_eq_closure_inter_closure, hU.isClosed_compl.closure_eq, Set.mem_inter_iff,
      Set.mem_compl_iff]
    exact ⟨hb_cl, hb_nU⟩

private lemma integral_hasDerivAt_eq_zero_of_isOpen_isBounded
    {U : Set ℝ} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {g g' : ℝ → ℝ} (hgc : ContinuousOn g (closure U))
    (hg0 : ∀ t ∈ frontier U, g t = 0) (hgd : ∀ t ∈ U, HasDerivAt g (g' t) t)
    (hg'_int : IntegrableOn g' U) :
    ∫ t in U, g' t = 0 := by
  let ℱ : Set (Set ℝ) := (fun t ↦ connectedComponentIn U t) '' U
  have hℱ_count : ℱ.Countable := by
    have hsub : ℱ ⊆ Set.range (fun q : ℚ ↦ connectedComponentIn U q) := by
      rintro C ⟨t, ht, rfl⟩
      have hCo := isOpen_connectedComponentIn_real hU t
      have hCne : (connectedComponentIn U t).Nonempty := ⟨t, mem_connectedComponentIn ht⟩
      obtain ⟨q, hqC⟩ := Rat.denseRange_cast.exists_mem_open hCo hCne
      exact ⟨q, (connectedComponentIn_eq hqC).symm⟩
    exact (Set.countable_range _).mono hsub
  have hℱ_disj : ℱ.PairwiseDisjoint id := by
    rintro C₁ ⟨t₁, ht₁, rfl⟩ C₂ ⟨t₂, ht₂, rfl⟩ hne
    rw [Function.onFun, id_def, Set.disjoint_left]
    intro x hx₁ hx₂
    apply hne
    dsimp only at hx₁ hx₂ ⊢
    rw [connectedComponentIn_eq hx₁, connectedComponentIn_eq hx₂]
  have hℱ_union : ⋃ C : ℱ, (C : Set ℝ) = U := by
    ext t
    simp only [Set.mem_iUnion, Subtype.exists, ℱ, Set.mem_image]
    constructor
    · rintro ⟨C, ⟨s, _, rfl⟩, htC⟩
      exact connectedComponentIn_subset U s htC
    · intro ht
      exact ⟨connectedComponentIn U t, ⟨t, ht, rfl⟩, mem_connectedComponentIn ht⟩
  have hℱ_meas : ∀ C : ℱ, MeasurableSet (C : Set ℝ) := by
    rintro ⟨C, t, _, rfl⟩
    exact (isOpen_connectedComponentIn_real hU t).measurableSet
  have hℱ_zero : ∀ C : ℱ, ∫ x in (C : Set ℝ), g' x = 0 := by
    rintro ⟨C, t, ht, rfl⟩
    dsimp only
    obtain ⟨a, b, hab, hCab, hafr, hbfr⟩ :=
      connectedComponentIn_eq_Ioo_of_isOpen_isBounded hU hUb ht
    have hIcc_cl : Set.Icc a b ⊆ closure U := by
      rw [← closure_Ioo hab.ne, ← hCab]
      exact closure_mono (connectedComponentIn_subset U t)
    have hint_Ioo : IntegrableOn g' (Set.Ioo a b) := by
      rw [← hCab]
      exact hg'_int.mono_set (connectedComponentIn_subset U t)
    have hi : IntervalIntegrable g' volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hint_Ioo
    have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le g g' hab.le
      (s := ∅) Set.countable_empty (hgc.mono hIcc_cl)
      (fun x hx ↦ hgd x (by
        have hx' : x ∈ Set.Ioo a b := hx.1
        rw [← hCab] at hx'
        exact connectedComponentIn_subset U t hx')) hi
    rw [hg0 b hbfr, hg0 a hafr, sub_zero, intervalIntegral.integral_of_le hab.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
    rwa [hCab]
  have : Countable ℱ := hℱ_count.to_subtype
  have hsum := MeasureTheory.hasSum_integral_iUnion hℱ_meas (fun i j hij ↦
    hℱ_disj i.2 j.2 (Subtype.coe_ne_coe.mpr hij)) (by rwa [hℱ_union])
  rw [hℱ_union] at hsum
  exact hsum.unique (hasSum_zero.congr_fun fun C ↦ hℱ_zero C)

private lemma integral_fderiv_single_eq_zero_of_isOpen_isBounded {m : ℕ}
    (i₀ : Fin (m + 1)) {Ω : Set (Fin (m + 1) → ℝ)} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {g : (Fin (m + 1) → ℝ) → ℝ}
    (hgc : ContinuousOn g (closure Ω)) (hg0 : ∀ y ∈ frontier Ω, g y = 0)
    (hgd : ∀ y ∈ Ω, DifferentiableAt ℝ g y)
    (hg'_int : IntegrableOn (fun y ↦ fderiv ℝ g y (Pi.single i₀ 1)) Ω) :
    ∫ y in Ω, fderiv ℝ g y (Pi.single i₀ 1) = 0 := by
  let h : (Fin (m + 1) → ℝ) → ℝ := Ω.indicator (fun y ↦ fderiv ℝ g y (Pi.single i₀ 1))
  have hh_int : Integrable h volume := hg'_int.integrable_indicator hΩ_open.measurableSet
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀
  have he : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i₀
  have hcomp_int : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ h (e.symm p)) volume :=
    (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hh_int
  have hae_slice : ∀ᵐ z : Fin m → ℝ ∂volume, Integrable (fun t : ℝ ↦ h (e.symm (t, z))) volume :=
    hcomp_int.prod_left_ae
  rw [← MeasureTheory.integral_indicator hΩ_open.measurableSet, ← he.symm.integral_comp']
  change ∫ p : ℝ × (Fin m → ℝ), h (e.symm p) ∂(volume.prod volume) = 0
  rw [MeasureTheory.integral_prod_symm _ hcomp_int]
  refine MeasureTheory.integral_eq_zero_of_ae (hae_slice.mono fun z hz ↦ ?_)
  let γ : ℝ → (Fin (m + 1) → ℝ) := fun t ↦ i₀.insertNth t z
  have hγ_eq : ∀ t, e.symm (t, z) = γ t := fun _ ↦ rfl
  simp_rw [hγ_eq] at hz ⊢
  have hγ_affine :
      γ = fun t ↦ t • Pi.single i₀ (1 : ℝ) + Fin.insertNth (α := fun _ ↦ ℝ) i₀ 0 z := by
    ext t j
    by_cases hj : j = i₀
    · subst hj; simp [γ]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [γ, Fin.succAbove_ne]
  have hγ_cont : Continuous γ := by
    rw [hγ_affine]
    exact (continuous_id.smul continuous_const).add continuous_const
  have hγ_deriv : ∀ t, HasDerivAt γ (Pi.single i₀ (1 : ℝ)) t := fun t ↦ by
    rw [hγ_affine]
    simpa using ((hasDerivAt_id t).smul_const (Pi.single i₀ (1 : ℝ))).add_const
      (Fin.insertNth (α := fun _ ↦ ℝ) i₀ 0 z)
  let U : Set ℝ := γ ⁻¹' Ω
  have hU_open : IsOpen U := hΩ_open.preimage hγ_cont
  have hU_bdd : Bornology.IsBounded U := by
    obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball (0 : Fin (m + 1) → ℝ)
    rw [Metric.isBounded_iff_subset_ball (0 : ℝ)]
    refine ⟨R, fun t ht ↦ ?_⟩
    have h1 := hR ht
    rw [Metric.mem_ball, dist_zero_right] at h1 ⊢
    exact lt_of_le_of_lt (by simpa [γ] using norm_le_pi_norm (γ t) i₀) h1
  have hcl_sub : closure U ⊆ γ ⁻¹' closure Ω := hγ_cont.closure_preimage_subset Ω
  have hfr_sub : frontier U ⊆ γ ⁻¹' frontier Ω := by
    intro t ht
    refine ⟨hcl_sub ht.1, ?_⟩
    rw [hΩ_open.interior_eq]
    intro hmem
    apply ht.2
    rw [hU_open.interior_eq]
    exact hmem
  have hslice_eq :
      (fun t ↦ h (γ t)) = U.indicator (fun t ↦ fderiv ℝ g (γ t) (Pi.single i₀ 1)) := by
    ext t
    by_cases ht : t ∈ U
    · have hmem : γ t ∈ Ω := ht
      simp [h, Set.indicator_of_mem ht, Set.indicator_of_mem hmem]
    · have hmem : γ t ∉ Ω := ht
      simp [h, Set.indicator_of_notMem ht, Set.indicator_of_notMem hmem]
  rw [hslice_eq, MeasureTheory.integral_indicator hU_open.measurableSet]
  refine integral_hasDerivAt_eq_zero_of_isOpen_isBounded hU_open hU_bdd
    (hgc.comp hγ_cont.continuousOn hcl_sub) (fun t ht ↦ hg0 (γ t) (hfr_sub ht))
    (fun t ht ↦ (hgd (γ t) ht).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)) ?_
  have hU_ind : Integrable (U.indicator fun t ↦ fderiv ℝ g (γ t) (Pi.single i₀ 1)) volume :=
    hz.congr (ae_of_all _ fun t ↦ by rw [hslice_eq])
  exact ((integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset).mpr
    hU_ind).congr_fun (fun t ht ↦ Set.indicator_of_mem ht _) hU_open.measurableSet

private lemma integral_fderiv_eq_zero_of_isOpen_isBounded {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (v : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfc : ContinuousOn f (closure Ω)) (hf0 : ∀ x ∈ frontier Ω, f x = 0)
    (hfd : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hf'_int : IntegrableOn (fun x ↦ fderiv ℝ f x v) Ω) :
    ∫ x in Ω, fderiv ℝ f x v = 0 := by
  cases n with
  | zero =>
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    simp
  | succ m =>
    by_cases hv : v = 0
    · subst hv; simp
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 1), v i₀ ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext k
        exact h k
      let eL := EuclideanSpace.equiv (Fin (m + 1)) ℝ
      let Lfun : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
        { toFun := fun y k ↦ if k = i₀ then y i₀ * v i₀ else y i₀ * v k + y k
          map_add' := fun y₁ y₂ ↦ by ext k; by_cases hk : k = i₀ <;> simp [hk] <;> ring
          map_smul' := fun c y ↦ by ext k; by_cases hk : k = i₀ <;> simp [hk] <;> ring }
      let LinvFun : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
        { toFun := fun x k ↦ if k = i₀ then (v i₀)⁻¹ * x i₀
            else x k - ((v i₀)⁻¹ * x i₀) * v k
          map_add' := fun x₁ x₂ ↦ by ext k; by_cases hk : k = i₀ <;> simp [hk] <;> ring
          map_smul' := fun c x ↦ by ext k; by_cases hk : k = i₀ <;> simp [hk] <;> ring }
      let Leqv : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
        { toLinearMap := Lfun
          invFun := LinvFun
          left_inv := fun y ↦ by
            ext k
            by_cases hk : k = i₀
            · subst hk; simp [Lfun, LinvFun, mul_left_comm, inv_mul_cancel₀ hi₀]
            · simp [Lfun, LinvFun, hk, mul_left_comm, inv_mul_cancel₀ hi₀]
          right_inv := fun x ↦ by
            ext k
            by_cases hk : k = i₀
            · subst hk; simp only [Lfun, LinvFun, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
              field_simp
            · simp only [Lfun, LinvFun, LinearMap.coe_mk, AddHom.coe_mk, hk, ↓reduceIte]
              field_simp
              ring }
      let T : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) := Leqv.toContinuousLinearEquiv
      let Φ : (Fin (m + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) := T.trans eL.symm
      have hΦ_single : Φ (Pi.single i₀ 1) = v := by
        ext k
        simp only [Φ, ContinuousLinearEquiv.trans_apply, T, Leqv,
          LinearEquiv.toContinuousLinearEquiv, Lfun, eL]
        by_cases hk : k = i₀
        · subst hk; simp
        · simp [hk]
      let Ω₀ : Set (Fin (m + 1) → ℝ) := Φ ⁻¹' Ω
      have hΩ₀_open : IsOpen Ω₀ := hΩ_open.preimage Φ.continuous
      have hΩ₀_bdd : Bornology.IsBounded Ω₀ :=
        (Φ.symm.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ_bdd).subset fun y hy ↦
          ⟨Φ y, hy, Φ.symm_apply_apply y⟩
      have hcl_sub : closure Ω₀ ⊆ Φ ⁻¹' closure Ω := Φ.continuous.closure_preimage_subset Ω
      have hfr_sub : frontier Ω₀ ⊆ Φ ⁻¹' frontier Ω := by
        intro y hy
        refine ⟨hcl_sub hy.1, ?_⟩
        rw [hΩ_open.interior_eq]
        intro hmem
        apply hy.2
        rw [hΩ₀_open.interior_eq]
        exact hmem
      let g : (Fin (m + 1) → ℝ) → ℝ := f ∘ Φ
      have hgd : ∀ y ∈ Ω₀, DifferentiableAt ℝ g y :=
        fun y hy ↦ (hfd (Φ y) hy).comp y Φ.toContinuousLinearMap.differentiableAt
      have hg_deriv : ∀ y ∈ Ω₀, fderiv ℝ g y (Pi.single i₀ 1) = fderiv ℝ f (Φ y) v := by
        intro y hy
        have hf1 := ((hfd (Φ y) hy).hasFDerivAt.comp y
          Φ.toContinuousLinearMap.hasFDerivAt).fderiv
        change fderiv ℝ g y (Pi.single i₀ 1) = _
        rw [hf1]
        simp [hΦ_single]
      let h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := Ω.indicator (fun x ↦ fderiv ℝ f x v)
      have hh_int : Integrable h volume := hf'_int.integrable_indicator hΩ_open.measurableSet
      let me := MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)
      have mp_eL : MeasurePreserving me volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1))).symm
      have hme_eq : ∀ z, me z = eL.symm z := fun _ ↦ rfl
      have hh_pi_int : Integrable (fun y ↦ h (eL.symm y)) volume := by
        change Integrable (fun y ↦ h (me y)) volume
        exact (mp_eL.integrable_comp_emb me.measurableEmbedding).mpr hh_int
      have hT_det : LinearMap.det (T : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) ≠ 0 :=
        (LinearEquiv.isUnit_det' Leqv).ne_zero
      have hmapT : Measure.map T volume =
          ENNReal.ofReal |(LinearMap.det (T : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)))⁻¹| •
            volume :=
        MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar volume hT_det
      have hT_int : Integrable (fun y ↦ h (Φ y)) volume := by
        have h1 : Integrable (fun y ↦ h (eL.symm y)) (Measure.map T volume) := by
          rw [hmapT]
          exact hh_pi_int.smul_measure ENNReal.ofReal_ne_top
        exact (integrable_map_measure h1.aestronglyMeasurable
          T.continuous.aemeasurable).mp h1
      have hΩ₀_ind : Integrable (Ω₀.indicator fun y ↦ fderiv ℝ g y (Pi.single i₀ 1)) volume := by
        refine hT_int.congr (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ Ω₀
        · have hmem : Φ y ∈ Ω := hy
          simp [h, Set.indicator_of_mem hy, Set.indicator_of_mem hmem, hg_deriv y hy]
        · have hmem : Φ y ∉ Ω := hy
          simp [h, Set.indicator_of_notMem hy, Set.indicator_of_notMem hmem]
      have hg'_int : IntegrableOn (fun y ↦ fderiv ℝ g y (Pi.single i₀ 1)) Ω₀ volume :=
        ((integrableOn_iff_integrable_of_support_subset Set.support_indicator_subset).mpr
          hΩ₀_ind).congr_fun (fun y hy ↦ Set.indicator_of_mem hy _) hΩ₀_open.measurableSet
      have hzero := integral_fderiv_single_eq_zero_of_isOpen_isBounded i₀ hΩ₀_open hΩ₀_bdd
        (hfc.comp Φ.continuous.continuousOn hcl_sub) (fun y hy ↦ hf0 (Φ y) (hfr_sub hy))
        hgd hg'_int
      have hzero' : ∫ y, h (Φ y) = 0 := by
        rw [← hzero, ← MeasureTheory.integral_indicator hΩ₀_open.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        by_cases hy : y ∈ Ω₀
        · have hmem : Φ y ∈ Ω := hy
          rw [Set.indicator_of_mem hy]
          simp only [h, Set.indicator_of_mem hmem]
          exact (hg_deriv y hy).symm
        · have hmem : Φ y ∉ Ω := hy
          simp [h, Set.indicator_of_notMem hy, Set.indicator_of_notMem hmem]
      have heq_map : ∫ y, h (Φ y) =
          |(LinearMap.det (T : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)))⁻¹| *
            ∫ x, h x := by
        have hcomp : (fun y ↦ h (Φ y)) = (fun z ↦ h (eL.symm z)) ∘ T := rfl
        have haes : AEStronglyMeasurable (fun z ↦ h (eL.symm z)) (Measure.map T volume) := by
          rw [hmapT]
          exact (hh_pi_int.smul_measure ENNReal.ofReal_ne_top).aestronglyMeasurable
        have hsmul : ∫ z, h (eL.symm z) ∂(Measure.map T volume) =
            |(LinearMap.det (T : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)))⁻¹| *
              ∫ z, h (eL.symm z) := by
          rw [hmapT, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
            smul_eq_mul]
        have hint_me : ∫ z, h (eL.symm z) = ∫ x, h x := by
          change ∫ z, h (me z) = ∫ x, h x
          exact mp_eL.integral_comp' (g := (h : WithLp 2 (Fin (m + 1) → ℝ) → ℝ))
        rw [hcomp]
        change ∫ z, (fun w ↦ h (eL.symm w)) (T z) ∂volume = _
        rw [← MeasureTheory.integral_map T.continuous.aemeasurable haes, hsmul, hint_me]
      rw [← MeasureTheory.integral_indicator hΩ_open.measurableSet]
      have hpos : |(LinearMap.det (T : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)))⁻¹| ≠ 0 :=
        abs_ne_zero.mpr (inv_ne_zero hT_det)
      exact (mul_eq_zero.mp (by rw [← heq_map, hzero'])).resolve_left hpos

/-- `volume.restrict Ω` is a finite measure whenever `Ω ⊆ EuclideanSpace ℝ (Fin n)` is bounded. -/
theorem isFiniteMeasure_restrict_of_isBounded {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) := ⟨by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact lt_of_le_of_lt (measure_mono (hR.trans Metric.ball_subset_closedBall))
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).measure_lt_top⟩

/-- **Spatial integration by parts on a bounded open domain `Ω`**: under `φ x = 0 ∨ ψ x = 0`
on `frontier Ω`,
`∫ x in Ω, φ x * fderiv ℝ ψ x v = -∫ x in Ω, fderiv ℝ φ x v * ψ x`. -/
theorem integral_mul_fderiv_eq_neg {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (v : EuclideanSpace ℝ (Fin n)) {φ ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφc : ContinuousOn φ (closure Ω)) (hψc : ContinuousOn ψ (closure Ω))
    (hφd : ∀ x ∈ Ω, DifferentiableAt ℝ φ x) (hψd : ∀ x ∈ Ω, DifferentiableAt ℝ ψ x)
    (hint₁ : IntegrableOn (fun x ↦ fderiv ℝ φ x v * ψ x) Ω)
    (hint₂ : IntegrableOn (fun x ↦ φ x * fderiv ℝ ψ x v) Ω)
    (hbdy : ∀ x ∈ frontier Ω, φ x = 0 ∨ ψ x = 0) :
    ∫ x in Ω, φ x * fderiv ℝ ψ x v = -∫ x in Ω, fderiv ℝ φ x v * ψ x := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := φ * ψ
  have hf_eq : ∀ x ∈ Ω, fderiv ℝ f x v = fderiv ℝ φ x v * ψ x + φ x * fderiv ℝ ψ x v := by
    intro x hx
    have hf1 := ((hφd x hx).hasFDerivAt.mul (hψd x hx).hasFDerivAt).fderiv
    change fderiv ℝ (φ * ψ) x v = _
    rw [hf1]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hf_int : IntegrableOn (fun x ↦ fderiv ℝ f x v) Ω :=
    (hint₁.add hint₂).congr_fun (fun x hx ↦ (hf_eq x hx).symm) hΩ_open.measurableSet
  have hzero := integral_fderiv_eq_zero_of_isOpen_isBounded hΩ_open hΩ_bdd v (hφc.mul hψc)
    (fun x hx ↦ by rcases hbdy x hx with h0 | h0 <;> simp [h0])
    (fun x hx ↦ (hφd x hx).mul (hψd x hx)) hf_int
  have hzero' : ∫ x in Ω, (fderiv ℝ φ x v * ψ x + φ x * fderiv ℝ ψ x v) = 0 := by
    rw [← hzero]
    exact MeasureTheory.setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ (hf_eq x hx).symm
  rw [MeasureTheory.integral_add hint₁ hint₂] at hzero'
  linarith

section BoxIBP
variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin n)

/-- Basis expansion of a vector in `EuclideanSpace ℝ (Fin n)` along `EuclideanSpace.single i 1`. -/
theorem euclideanSpace_eq_sum_smul_single (v : Euc) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]

/-- Compactness of closed coordinate boxes `Set.Icc a b` in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_Icc_euclideanSpace (a b : Euc) : IsCompact (Set.Icc a b) := by
  let eL := EuclideanSpace.equiv (Fin n) ℝ
  rw [show Set.Icc a b = eL.symm '' Set.Icc (eL a) (eL b) from by
    ext x; exact ⟨fun hx ↦ ⟨eL x, hx, eL.symm_apply_apply x⟩, fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy⟩]
  exact isCompact_Icc.image eL.symm.continuous

private lemma mem_frontier_Icc_euclideanSpace_insertNth {m : ℕ}
    {a b : EuclideanSpace ℝ (Fin (m + 1))} (hle : a ≤ b) (i : Fin (m + 1)) {y : Fin m → ℝ}
    (hy : y ∈ Set.Icc (EuclideanSpace.equiv (Fin (m + 1)) ℝ a ∘ i.succAbove)
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ b ∘ i.succAbove)) (c : ℝ) (hc : c = a i ∨ c = b i) :
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (i.insertNth c y) ∈ frontier (Set.Icc a b) := by
  let eL := EuclideanSpace.equiv (Fin (m + 1)) ℝ; let z := eL.symm (i.insertNth c y)
  refine ⟨subset_closure (Fin.insertNth_mem_Icc.mpr ⟨by
    rcases hc with rfl | rfl <;> [exact ⟨le_rfl, hle i⟩; exact ⟨hle i, le_rfl⟩], hy⟩), fun hzi ↦ ?_⟩
  have hzi' : eL z ∈ interior (Set.Icc (eL a) (eL b)) := by
    rw [← show eL.toHomeomorph ⁻¹' Set.Icc (eL a) (eL b) = Set.Icc a b from rfl,
      ← eL.toHomeomorph.preimage_interior] at hzi; exact hzi
  rw [← Set.pi_univ_Icc, interior_pi_set Set.finite_univ] at hzi'
  have hci := hzi' i (Set.mem_univ i); dsimp only at hci
  rw [interior_Icc, show eL z i = c by simp [z, eL]] at hci
  rcases hc with rfl | rfl <;> [exact lt_irrefl _ hci.1; exact lt_irrefl _ hci.2]

/-- **Spatial integration by parts on `Set.Icc a b`**: under `φ x = 0 ∨ ψ x = 0` on
`frontier (Set.Icc a b)`,
`∫ x in Icc a b, φ x * fderiv ℝ ψ x v = -∫ x in Icc a b, fderiv ℝ φ x v * ψ x`. -/
theorem integral_Icc_mul_fderiv_eq_neg {a b : Euc} (hle : a ≤ b) (v : Euc) {φ ψ : Euc → ℝ}
    (hφc : ContinuousOn φ (Set.Icc a b)) (hψc : ContinuousOn ψ (Set.Icc a b))
    (hφd : ∀ x ∈ interior (Set.Icc a b), DifferentiableAt ℝ φ x)
    (hψd : ∀ x ∈ interior (Set.Icc a b), DifferentiableAt ℝ ψ x)
    (hint₁ : IntegrableOn (fun x ↦ fderiv ℝ φ x v * ψ x) (Set.Icc a b))
    (hint₂ : IntegrableOn (fun x ↦ φ x * fderiv ℝ ψ x v) (Set.Icc a b))
    (hbdy : ∀ x ∈ frontier (Set.Icc a b), φ x = 0 ∨ ψ x = 0) :
    ∫ x in Set.Icc a b, φ x * fderiv ℝ ψ x v = -∫ x in Set.Icc a b, fderiv ℝ φ x v * ψ x := by
  cases n with
  | zero => simp [Subsingleton.elim v 0]
  | succ m =>
    let eL := EuclideanSpace.equiv (Fin (m + 1)) ℝ
    let f : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun i x ↦ (φ x * ψ x) * v i
    let f' : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) →
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
      fun i x ↦ v i • (ψ x • fderiv ℝ φ x + φ x • fderiv ℝ ψ x)
    have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable_of_equiv eL
      (fun _ _ ↦ Iff.rfl) (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (m + 1)))
      f f' ∅ Set.countable_empty a b hle (fun _ ↦ (hφc.mul hψc).mul continuousOn_const)
      (fun x hx i ↦ (((hφd x hx.1).hasFDerivAt.mul (hψd x hx.1).hasFDerivAt).mul_const
        (v i)).congr_fderiv (by ext w; simp only [f', smul_apply, add_apply, smul_eq_mul]; ring))
      (fun x ↦ fderiv ℝ φ x v * ψ x + φ x * fderiv ℝ ψ x v) (fun x ↦ by
        simp_rw [show ∀ i : Fin (m + 1), eL.symm (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1
            from fun i ↦ by ext j; simp [eL], f', smul_apply, add_apply, smul_eq_mul]
        conv_lhs => rw [euclideanSpace_eq_sum_smul_single v]
        simp only [map_sum, map_smul, smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring) (hint₁.add hint₂)
    have hface : ∀ (i : Fin (m + 1)) (c : ℝ), c = a i ∨ c = b i → ∫ y in Set.Icc
        (eL a ∘ i.succAbove) (eL b ∘ i.succAbove), f i (eL.symm (i.insertNth c y)) = 0 :=
      fun i c hc ↦ MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        rcases hbdy _ (mem_frontier_Icc_euclideanSpace_insertNth hle i hy c hc) with h0 | h0 <;>
          dsimp only [f] <;> rw [h0] <;> simp
    simp_rw [hface _ (eL b _) (Or.inr rfl), hface _ (eL a _) (Or.inl rfl), sub_zero,
      Finset.sum_const_zero] at hdiv; rw [MeasureTheory.integral_add hint₁ hint₂] at hdiv; linarith
end BoxIBP

end Papers.arxiv_2404_00400

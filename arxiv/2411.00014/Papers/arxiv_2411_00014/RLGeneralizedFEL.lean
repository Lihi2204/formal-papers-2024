module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, "On Generalized
   Free Electron Laser Equation", arXiv:2411.00014, https://arxiv.org/abs/2411.00014. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00014.RepeatedRLIntegral

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Riemann–Liouville Generalized Free Electron Laser Initial-Value Problem

Complete formalization of Theorem 2.1 from Dharmendra Kumar Singh, *On Generalized Free Electron
Laser Equation* (`arXiv:2411.00014`, Section 2), establishing existence, the closed-form
series-integral solution formula `(2.3)`–`(2.4)` / `(2.6)`, and Volterra–Gronwall uniqueness
on $(0, T]$ for the generalized Free Electron Laser (FEL) integro-differential equation `(2.1)`
with upper-incomplete Prabhakar memory kernel $t^{b - 1} E_{\rho, b}^{[c; x]}(i\zeta t^\rho)$
and unified Riemann–Liouville initial traces `(2.2)`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2411_00014

/-! ### Shared Analytic Helpers for Generalized FEL Solutions -/

private lemma finset_sum_induction {ι : Type*} {P : (ℝ → ℂ) → Prop} (s : Finset ι)
    {f : ι → ℝ → ℂ} (h0 : P 0) (hadd : ∀ g h, P g → P h → P (g + h))
    (hf : ∀ i ∈ s, P (f i)) :
    P (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact h0
  | @insert a s ha ih =>
    have hsum : (fun t ↦ ∑ i ∈ insert a s, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t := by
      ext t; simp [Finset.sum_insert ha]
    rw [hsum]
    exact hadd _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuousOn_finset_sum_set {ι : Type*} (s : Finset ι) {S : Set ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S :=
  finset_sum_induction s (P := fun g ↦ ContinuousOn g S) continuousOn_const
    (fun _ _ hg hh ↦ hg.add hh) hf

lemma integrableOn_finset_sum_set {ι : Type*} (s : Finset ι) {S : Set ℝ} {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) S :=
  finset_sum_induction s (P := fun g ↦ IntegrableOn g S) integrableOn_zero
    (fun _ _ hg hh ↦ hg.add hh) hf

lemma tendsto_finset_sum_nhdsGT {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {L : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) (𝓝[>] 0) (𝓝 (L i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) (𝓝[>] 0) (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn {α T : ℝ} (hα : 0 < α)
    {f : ℝ → ℂ} (hf_int : IntegrableOn f (Ioo 0 T)) (hf_cont : ContinuousOn f (Ioc 0 T))
    {μ : ℝ} (hμ : μ ∈ Ioc 0 T) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0 f μ := by
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hhalf : 0 < μ / 2 := half_pos hμ.1
  have hsub_cc : Icc (μ / 2) μ ⊆ Ioc 0 T := fun s hs ↦
    ⟨lt_of_lt_of_le hhalf hs.1, hs.2.trans hμ.2⟩
  obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf_cont.mono hsub_cc)
  have hM_f0 : 0 ≤ M_f := (norm_nonneg (f μ)).trans (hM_f μ ⟨by linarith, le_rfl⟩)
  let C_k : ℝ := max ((μ / 2) ^ (α - 1)) (μ ^ (α - 1))
  have hC_k0 : 0 ≤ C_k := (Real.rpow_pos_of_pos hμ.1 _).le.trans (le_max_right _ _)
  have h1' : IntegrableOn (fun t : ℝ ↦ (C_k / Real.Gamma α) * ‖f t‖) (Ioo 0 μ) :=
    (hf_int.mono_set (Ioo_subset_Ioo_right hμ.2)).norm.const_mul _
  have h2' : IntegrableOn (fun t : ℝ ↦ (M_f / Real.Gamma α) * (μ - t) ^ (α - 1)) (Ioo 0 μ) := by
    have hp : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ (α - 1)) (Ioo 0 μ) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
      simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := 0) (b := μ) (by linarith)).comp_sub_left μ |>.symm
    exact hp.const_mul _
  refine (h1'.add h2').mono' ?_ ?_
  · have hker : ContinuousOn (fun t : ℝ ↦ (μ - t) ^ (α - 1) / Real.Gamma α) (Ioo 0 μ) :=
      ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo 0 μ) ↦
        Or.inl (sub_pos.mpr ht.2).ne').div_const _
    exact (hker.smul (hf_cont.mono (Ioo_subset_Ioc_self.trans
      (Ioc_subset_Ioc_right hμ.2)))).aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_smul,
      Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le),
      Pi.add_apply]
    rcases le_total t (μ / 2) with ht_lo | ht_hi
    · have hk : (μ - t) ^ (α - 1) ≤ C_k :=
        (le_total 0 (α - 1)).elim
          (fun hp ↦ (Real.rpow_le_rpow (sub_pos.mpr ht.2).le (by linarith [ht.1]) hp).trans
            (le_max_right _ _))
          (fun hp ↦ (Real.rpow_le_rpow_of_nonpos hhalf (by linarith) hp).trans
            (le_max_left _ _))
      have hA : ((μ - t) ^ (α - 1) / Real.Gamma α) * ‖f t‖ ≤ (C_k / Real.Gamma α) * ‖f t‖ :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hk hG.le) (norm_nonneg _)
      have hB : 0 ≤ (M_f / Real.Gamma α) * (μ - t) ^ (α - 1) :=
        mul_nonneg (div_nonneg hM_f0 hG.le) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
      linarith
    · have hd1 := hM_f t ⟨ht_hi, ht.2.le⟩
      have hB : ((μ - t) ^ (α - 1) / Real.Gamma α) * ‖f t‖ ≤
          (M_f / Real.Gamma α) * (μ - t) ^ (α - 1) := by
        calc ((μ - t) ^ (α - 1) / Real.Gamma α) * ‖f t‖
            ≤ ((μ - t) ^ (α - 1) / Real.Gamma α) * M_f :=
              mul_le_mul_of_nonneg_left hd1
                (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le)
          _ = (M_f / Real.Gamma α) * (μ - t) ^ (α - 1) := by ring
      have hA : 0 ≤ (C_k / Real.Gamma α) * ‖f t‖ :=
        mul_nonneg (div_nonneg hC_k0 hG.le) (norm_nonneg _)
      linarith

lemma riemannLiouvilleIntegral_finset_sum {ι : Type*} (s : Finset ι) {α μ : ℝ}
    {f : ι → ℝ → ℂ} (hf : ∀ i ∈ s, MeasureTheory.RiemannLiouvilleIntegrable α 0 (f i) μ) :
    MeasureTheory.RiemannLiouvilleIntegrable α 0 (fun t ↦ ∑ i ∈ s, f i t) μ ∧
      MeasureTheory.riemannLiouvilleIntegral α 0 (fun t ↦ ∑ i ∈ s, f i t) μ =
        ∑ i ∈ s, MeasureTheory.riemannLiouvilleIntegral α 0 (f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
      simp
    · simp [MeasureTheory.riemannLiouvilleIntegral_def]
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs_int, hfs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = f a + fun t ↦ ∑ i ∈ s, f i t := by
      ext t; simp [Finset.sum_insert ha]
    rw [hfun]
    refine ⟨?_, ?_⟩
    · rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hfa hfs_int ⊢
      refine (hfa.add hfs_int).congr (Eventually.of_forall fun t ↦ ?_)
      simp [Pi.add_apply, smul_add]
    · rw [MeasureTheory.riemannLiouvilleIntegral_add hfa hfs_int, hfs_eq, Finset.sum_insert ha]

/-! ### Theorem 2.1: Riemann–Liouville Generalized FEL Initial-Value Problem -/

/-- **Theorem 2.1 (Existence and Explicit Solution Verification, `(2.1)`–`(2.4)`, `(2.6)`)**:
for $n - 1 < a \le n$ ($n \ge 1$), $\mathrm{Re}(b) > 0$, $\mathrm{Re}(c) > 0$, $\rho > 0$,
$x \ge 0$, and $g \in C([0, T])$, the closed-form series-integral function
`rlFELSolution n a b c ω ρ x ζ bCoeff δ g` (`(2.3)`) is continuous on $(0, T)$, satisfies the
Riemann–Liouville generalized FEL integro-differential equation `(2.1)` on $(0, T)$, and attains
the initial traces $D_{0+}^{a - r} h(0^+) = b_r$ (`(2.2)`) for every $r \in \{1, \dots, n\}$. -/
theorem rlFELSolution_solves {n : ℕ} {a T : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < a)
    (hhi : a ≤ (n : ℝ)) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (bCoeff : ℕ → ℂ) («δ» : ℂ)
    {g : ℝ → ℂ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T)) :
    ContinuousOn (rlFELSolution n a b c «ω» ρ x ζ bCoeff «δ» g) (Ioo 0 T) ∧
      (∀ μ ∈ Ioo 0 T,
        rlDeriv n a (rlFELSolution n a b c «ω» ρ x ζ bCoeff «δ» g) μ =
          «ω» * (∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t *
            rlFELSolution n a b c «ω» ρ x ζ bCoeff «δ» g (μ - t)) + «δ» * g μ) ∧
      (∀ r ∈ Finset.Icc 1 n,
        Tendsto (rlInitTrace n r a (rlFELSolution n a b c «ω» ρ x ζ bCoeff «δ» g))
          (𝓝[>] 0) (𝓝 (bCoeff r))) := by
  have ha : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  let γ_res : ℂ := (a : ℂ) - 1
  have hγ_res : -1 < γ_res.re := by simp [γ_res]; linarith
  let γ_tail : ℂ := (a : ℂ) - 1 + ((a : ℂ) + b)
  have hγ_tail : -1 < γ_tail.re := by
    simp only [γ_tail, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    linarith
  let u_inh : ℝ → ℂ := fun μ ↦
    ∫ t in (0 : ℝ)..μ, felResolventKernel a b c «ω» ρ x ζ (μ - t) * g t
  have hu_inh_cont : ContinuousOn u_inh (Icc 0 T) :=
    continuousOn_duhamelPow_Icc hγ_res hσ hc «ω» hρ hx ζ hT hg
  have hhom_cont : ContinuousOn
      (fun μ : ℝ ↦ ∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r μ) (Ioo 0 T) :=
    continuousOn_finset_sum_set _ fun r _ ↦
      continuousOn_const.mul ((continuousOn_rlFELBasis_Ioi hb hc ha «ω» hρ hx ζ r).mono
        Ioo_subset_Ioi_self)
  have hsol_cont : ContinuousOn (rlFELSolution n a b c «ω» ρ x ζ bCoeff «δ» g) (Ioo 0 T) :=
    hhom_cont.add (continuousOn_const.mul (hu_inh_cont.mono Ioo_subset_Icc_self))
  let v_tail : ℝ → ℂ := duhamelPowSucc γ_tail ((a : ℂ) + b) c «ω» ρ x ζ g
  have hu_split : EqOn u_inh (MeasureTheory.riemannLiouvilleIntegral a 0 g + «ω» • v_tail)
      (Ioc 0 T) := fun μ hμ ↦ by
    dsimp only [u_inh, v_tail]
    rw [felResolvent_duhamel_eq ha hb hc «ω» hρ hx ζ hg hμ,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let W_tail : ℝ → ℂ := duhamelPowSucc ((n : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c «ω» ρ x ζ g
  have hW_re : (n : ℝ) - 1 < ((n : ℂ) - 1 + ((a : ℂ) + b)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
      Complex.ofReal_re]
    linarith
  obtain ⟨hW_cd, hW_id⟩ :=
    contDiffOn_and_iteratedDeriv_duhamelPowSucc hσ hc «ω» hρ hx ζ hT hg
      n ((n : ℂ) - 1 + ((a : ℂ) + b)) hW_re
  have hW_id_lt : ∀ j < n, ∀ μ ∈ Ioo 0 T,
      iteratedDeriv j W_tail μ =
        duhamelPowSucc ((n : ℂ) - 1 + ((a : ℂ) + b) - (j : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ g μ := by
    intro j hj μ hμ
    have hj_re : (j : ℝ) - 1 < ((n : ℂ) - 1 + ((a : ℂ) + b)).re := by
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.le
      linarith [hW_re]
    exact (contDiffOn_and_iteratedDeriv_duhamelPowSucc hσ hc «ω» hρ hx ζ hT hg
      j ((n : ℂ) - 1 + ((a : ℂ) + b)) hj_re).2 μ hμ
  have hW_init : ∀ j < n, Tendsto (iteratedDeriv j W_tail) (𝓝[>] 0) (𝓝 0) := by
    intro j hj
    have hev : iteratedDeriv j W_tail =ᶠ[𝓝[>] 0]
        duhamelPowSucc ((n : ℂ) - 1 + ((a : ℂ) + b) - (j : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ g := by
      filter_upwards [Ioo_mem_nhdsGT hT] with y hy using hW_id_lt j hj y hy
    have hre_j : -1 < ((n : ℂ) - 1 + ((a : ℂ) + b) - (j : ℂ)).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
        Complex.ofReal_re]
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.le
      linarith
    have hcont_j := continuousOn_duhamelPowSucc_Icc hre_j hσ hc «ω» hρ hx ζ hT hg
    have hlim : Tendsto
        (duhamelPowSucc ((n : ℂ) - 1 + ((a : ℂ) + b) - (j : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ g)
        (𝓝[>] 0)
        (𝓝 (duhamelPowSucc ((n : ℂ) - 1 + ((a : ℂ) + b) - (j : ℂ))
          ((a : ℂ) + b) c «ω» ρ x ζ g 0)) :=
      (hcont_j 0 ⟨le_rfl, hT.le⟩).mono_left
        (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
          ⟨Iio T, isOpen_Iio, hT, fun t ht ↦ ⟨le_of_lt ht.2, le_of_lt ht.1⟩⟩))
    rw [duhamelPowSucc_zero] at hlim
    exact hlim.congr' hev.symm
  obtain ⟨hIn_cd, hIn_id_lt, hIn_id_eq⟩ :=
    contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat n hn hT hg
  have hIn_init : ∀ j < n,
      Tendsto (iteratedDeriv j (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g))
        (𝓝[>] 0) (𝓝 0) := by
    intro j hj
    have hev : iteratedDeriv j (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g) =ᶠ[𝓝[>] 0]
        MeasureTheory.riemannLiouvilleIntegral ((n - j : ℕ) : ℝ) 0 g := by
      filter_upwards [Ioo_mem_nhdsGT hT] with y hy using hIn_id_lt j hj y hy
    have hpos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcont_j := continuousOn_riemannLiouvilleIntegral_Icc hpos hT hg
    have hlim : Tendsto (MeasureTheory.riemannLiouvilleIntegral ((n - j : ℕ) : ℝ) 0 g)
        (𝓝[>] 0) (𝓝 (MeasureTheory.riemannLiouvilleIntegral ((n - j : ℕ) : ℝ) 0 g 0)) :=
      (hcont_j 0 ⟨le_rfl, hT.le⟩).mono_left
        (nhdsWithin_le_of_mem (mem_nhdsWithin.mpr
          ⟨Iio T, isOpen_Iio, hT, fun t ht ↦ ⟨le_of_lt ht.2, le_of_lt ht.1⟩⟩))
    rw [riemannLiouvilleIntegral_zero_left] at hlim
    exact hlim.congr' hev.symm
  have hFu_eq : EqOn
      (if a = (n : ℝ) then u_inh else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u_inh)
      (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail) (Ioo 0 T) := by
    intro μ hμ
    rcases hhi.eq_or_lt with rfl | hlt
    · simp only
      have h1 := hu_split (Ioo_subset_Ioc_self hμ)
      dsimp only [v_tail, W_tail, γ_tail] at h1 ⊢
      exact h1
    · simp only [ite_eq_right hlt.ne]
      have hna_pos : 0 < (n : ℝ) - a := sub_pos.mpr hlt
      have hcongr := MeasureTheory.riemannLiouvilleIntegral_congr
        (α := (n : ℝ) - a) (a := 0) (x := μ)
        (fun t ht ↦ hu_split ⟨ht.1, ht.2.le.trans hμ.2.le⟩)
      have hcont_a := continuousOn_riemannLiouvilleIntegral_Icc ha hT hg
      have hcont_v := continuousOn_duhamelPowSucc_Icc hγ_tail hσ hc «ω» hρ hx ζ hT hg
      rw [hcongr, MeasureTheory.riemannLiouvilleIntegral_add
        (riemannLiouvilleIntegrable_of_continuousOn_Icc hna_pos hT hcont_a (Ioo_subset_Ioc_self hμ))
        (riemannLiouvilleIntegrable_of_continuousOn_Icc hna_pos hT (hcont_v.const_smul «ω»)
          (Ioo_subset_Ioc_self hμ))]
      have hsem1 := riemannLiouvilleIntegral_semigroup_of_integrableOn hna_pos ha
        (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (hg.mono Ioc_subset_Icc_self)
        (Ioo_subset_Ioc_self hμ)
      rw [show (n : ℝ) - a + a = (n : ℝ) by ring] at hsem1
      have hpull : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 («ω» • v_tail) μ =
          «ω» • MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 v_tail μ := by
        rw [MeasureTheory.riemannLiouvilleIntegral_def, MeasureTheory.riemannLiouvilleIntegral_def,
          ← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
        rw [Pi.smul_apply, smul_comm]
      have hsem2 := riemannLiouvilleIntegral_duhamelPowSucc hna_pos hγ_tail hσ hc «ω» hρ hx ζ hg
        (Ioo_subset_Ioc_self hμ)
      have hexp2 : γ_tail + (((n : ℝ) - a : ℝ) : ℂ) = (n : ℂ) - 1 + ((a : ℂ) + b) := by
        dsimp only [γ_tail]; push_cast; ring
      rw [hsem1, hpull]
      dsimp only [v_tail, W_tail]
      rw [hsem2, hexp2]
      rfl
  have hu_rl_eq : ∀ μ ∈ Ioo 0 T,
      rlDeriv n a u_inh μ =
        «ω» * (∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * u_inh (μ - t)) + g μ := by
    intro μ hμ
    have hev : (if a = (n : ℝ) then u_inh
          else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u_inh) =ᶠ[𝓝 μ]
        MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail := by
      filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy using hFu_eq hy
    have hrl_id : rlDeriv n a u_inh μ =
        iteratedDeriv n (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail) μ := by
      by_cases ha_eq : a = (n : ℝ)
      · have hev' : u_inh =ᶠ[𝓝 μ]
            MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail := by
          simpa [ha_eq] using hev
        rw [ha_eq, rlDeriv_of_eq, hev'.iteratedDeriv_eq n]
      · have hev' : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u_inh =ᶠ[𝓝 μ]
            MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail := by
          simpa [ha_eq] using hev
        rw [rlDeriv_of_ne ha_eq, MeasureTheory.riemannLiouvilleDerivOrder_def,
          hev'.iteratedDeriv_eq n]
    have hW_cd' : ContDiffOn ℝ n W_tail (Ioo 0 T) := hW_cd
    have hW_smul : iteratedDeriv n («ω» • W_tail) μ = «ω» * iteratedDeriv n W_tail μ := by
      have hmul : («ω» • W_tail) = fun t ↦ «ω» * W_tail t := funext fun t ↦ smul_eq_mul «ω» _
      rw [hmul, iteratedDeriv_const_mul_field]
    rw [hrl_id,
      iteratedDeriv_add (f := MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g)
        (g := «ω» • W_tail)
        (hIn_cd.contDiffAt (isOpen_Ioo.mem_nhds hμ))
        ((hW_cd'.const_smul «ω»).contDiffAt (isOpen_Ioo.mem_nhds hμ)),
      hW_smul, hIn_id_eq μ hμ]
    dsimp only [W_tail]
    rw [hW_id μ hμ]
    dsimp only [u_inh]
    rw [felKernel_conv_felResolvent_duhamel ha hb hc «ω» hρ hx ζ hg (Ioo_subset_Ioc_self hμ)]
    have hexp_w : (n : ℂ) - 1 + ((a : ℂ) + b) - (n : ℂ) = (a : ℂ) + b - 1 := by ring
    rw [hexp_w]
    ring
  have hu_rl_init : ∀ r ∈ Finset.Icc 1 n, Tendsto (rlInitTrace n r a u_inh) (𝓝[>] 0) (𝓝 0) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hW_cd' : ContDiffOn ℝ n W_tail (Ioo 0 T) := hW_cd
    have hev_trace : rlInitTrace n r a u_inh =ᶠ[𝓝[>] 0]
        fun y : ℝ ↦ iteratedDeriv (n - r) (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g) y +
          «ω» * iteratedDeriv (n - r) W_tail y := by
      filter_upwards [Ioo_mem_nhdsGT hT] with y hy
      have hev : (if a = (n : ℝ) then u_inh
            else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u_inh) =ᶠ[𝓝 y]
          MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz using hFu_eq hz
      have htr : rlInitTrace n r a u_inh y =
          iteratedDeriv (n - r) (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g +
            «ω» • W_tail) y := by
        by_cases ha_eq : a = (n : ℝ)
        · have hev' : u_inh =ᶠ[𝓝 y]
              MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail := by
            simpa [ha_eq] using hev
          rw [ha_eq, rlInitTrace_of_eq, hev'.iteratedDeriv_eq (n - r)]
        · have hev' : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u_inh =ᶠ[𝓝 y]
              MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail := by
            simpa [ha_eq] using hev
          rw [rlInitTrace_of_ne ha_eq, hev'.iteratedDeriv_eq (n - r)]
      have hW_smul : iteratedDeriv (n - r) («ω» • W_tail) y =
          «ω» * iteratedDeriv (n - r) W_tail y := by
        have hmul : («ω» • W_tail) = fun t ↦ «ω» * W_tail t := funext fun t ↦ smul_eq_mul «ω» _
        rw [hmul, iteratedDeriv_const_mul_field]
      rw [htr,
        iteratedDeriv_add (f := MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g)
          (g := «ω» • W_tail)
          ((hIn_cd.of_le (Nat.cast_le.mpr (Nat.sub_le n r))).contDiffAt (isOpen_Ioo.mem_nhds hy))
          (((hW_cd'.const_smul «ω»).of_le (Nat.cast_le.mpr (Nat.sub_le n r))).contDiffAt
            (isOpen_Ioo.mem_nhds hy)),
        hW_smul]
    refine Tendsto.congr' hev_trace.symm ?_
    simpa only [mul_zero, add_zero] using
      (hIn_init (n - r) (by omega)).add ((hW_init (n - r) (by omega)).const_mul «ω»)
  have hbas_cd : ∀ r ∈ Finset.Icc 1 n,
      ContDiffOn ℝ n (rlFELBasis a b c «ω» ρ x ζ r) (Ioo 0 T) := fun r _ ↦
    (contDiffOn_powCauchyPrabhakar_Ioi n _ hσ hc «ω» hρ hx ζ).mono Ioo_subset_Ioi_self
  have hbas_rl_int : ∀ r ∈ Finset.Icc 1 n, a ≠ (n : ℝ) → ∀ y ∈ Ioo 0 T,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0
        (rlFELBasis a b c «ω» ρ x ζ r) y := by
    intro r hr hne y hy
    rw [Finset.mem_Icc] at hr
    have hna_pos : 0 < (n : ℝ) - a := sub_pos.mpr (lt_of_le_of_ne hhi hne)
    have hγr : -1 < ((a : ℂ) - (r : ℂ)).re := by
      have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr.2
      simp; linarith
    obtain ⟨M_r, hM_r0, hM_r⟩ := exists_norm_powCauchyPrabhakar_le
      ((a : ℂ) - (r : ℂ)) hσ hc «ω» hρ hx ζ T
    rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
    have hG : 0 < Real.Gamma ((n : ℝ) - a) := Real.Gamma_pos_of_pos hna_pos
    have hbeta : IntegrableOn (fun t : ℝ ↦ (y - t) ^ ((n : ℝ) - a - 1) * t ^ (a - (r : ℝ)))
        (Ioo 0 y) := by
      have hb0 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
        (p := 0) (q := y) (α := a - (r : ℝ)) (β := (n : ℝ) - a - 1)
        (by simpa using hγr) (by linarith)
      refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le).mp (hb0.congr fun t ht ↦ ?_)
      rw [uIoc_of_le hy.1.le] at ht
      rw [sub_zero, abs_of_pos ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, mul_comm]
    refine ((hbeta.div_const (Real.Gamma ((n : ℝ) - a))).const_mul M_r).mono' ?_ ?_
    · have hker : ContinuousOn (fun t : ℝ ↦ (y - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a))
          (Ioo 0 y) :=
        ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo 0 y) ↦
          Or.inl (sub_pos.mpr ht.2).ne').div_const _
      exact (hker.smul ((continuousOn_rlFELBasis_Ioi hb hc ha «ω» hρ hx ζ r).mono
        Ioo_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [norm_smul,
        Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le)]
      have h1 := hM_r t ⟨ht.1, ht.2.le.trans hy.2.le⟩
      have hre : ((a : ℂ) - (r : ℂ)).re = a - (r : ℝ) := by simp
      rw [hre] at h1
      calc ((y - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) *
              ‖rlFELBasis a b c «ω» ρ x ζ r t‖
          ≤ ((y - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) * (M_r * t ^ (a - (r : ℝ))) :=
            mul_le_mul_of_nonneg_left h1
              (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le)
        _ = M_r * ((y - t) ^ ((n : ℝ) - a - 1) * t ^ (a - (r : ℝ)) / Real.Gamma ((n : ℝ) - a)) := by
            ring
  have hbas_rl_cd : ∀ r ∈ Finset.Icc 1 n, a ≠ (n : ℝ) → ∀ μ ∈ Ioo 0 T,
      ContDiffAt ℝ n
        (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 (rlFELBasis a b c «ω» ρ x ζ r))
        μ := by
    intro r hr hne μ hμ
    rw [Finset.mem_Icc] at hr
    have hna_pos : 0 < (n : ℝ) - a := sub_pos.mpr (lt_of_le_of_ne hhi hne)
    have hγr : -1 < ((a : ℂ) - (r : ℂ)).re := by
      have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr.2
      simp; linarith
    have hev : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
          (rlFELBasis a b c «ω» ρ x ζ r) =ᶠ[𝓝 μ]
        powCauchyPrabhakar ((n : ℂ) - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ := by
      filter_upwards [Ioi_mem_nhds hμ.1] with y (hy : 0 < y)
      rw [show rlFELBasis a b c «ω» ρ x ζ r =
            powCauchyPrabhakar ((a : ℂ) - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ from
          funext fun t ↦ rlFELBasis_eq_powCauchyPrabhakar a b c «ω» ρ x ζ r t]
      rw [riemannLiouvilleIntegral_powCauchyPrabhakar hna_pos hγr hσ hc «ω» hρ hx ζ hy]
      congr 1; push_cast; ring
    exact ((contDiffOn_powCauchyPrabhakar_Ioi n _ hσ hc «ω» hρ hx ζ).contDiffAt
      (isOpen_Ioi.mem_nhds hμ.1)).congr_of_eventuallyEq hev
  have hu_rl_int : a ≠ (n : ℝ) → ∀ y ∈ Ioo 0 T,
      MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0 u_inh y := fun hne y hy ↦
    riemannLiouvilleIntegrable_of_continuousOn_Icc (sub_pos.mpr (lt_of_le_of_ne hhi hne)) hT
      hu_inh_cont (Ioo_subset_Ioc_self hy)
  have hu_rl_cd : a ≠ (n : ℝ) → ∀ μ ∈ Ioo 0 T,
      ContDiffAt ℝ n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u_inh) μ := by
    intro hne μ hμ
    have hev : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u_inh =ᶠ[𝓝 μ]
        MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail := by
      filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
      have h := hFu_eq hy
      simp only [ite_eq_right hne] at h
      exact h
    exact ((hIn_cd.add (hW_cd.const_smul «ω»)).contDiffAt
      (isOpen_Ioo.mem_nhds hμ)).congr_of_eventuallyEq hev
  refine ⟨hsol_cont, fun μ hμ ↦ ?_, fun r hr ↦ ?_⟩
  · have hsol_fun : rlFELSolution n a b c «ω» ρ x ζ bCoeff «δ» g =
        (fun t ↦ ∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) +
          (fun t ↦ «δ» * u_inh t) := rfl
    rw [hsol_fun,
      rlDeriv_add
        (fun _ ↦ ContDiffAt.sum fun r hr ↦
          contDiffAt_const.mul ((hbas_cd r hr).contDiffAt (isOpen_Ioo.mem_nhds hμ)))
        (fun ha_eq ↦ by
          have hev : u_inh =ᶠ[𝓝 μ]
              MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail := by
            filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
            have h := hFu_eq hy
            simp only [ite_eq_left ha_eq] at h
            exact h
          exact contDiffAt_const.mul
            (((hIn_cd.add (hW_cd.const_smul «ω»)).contDiffAt
              (isOpen_Ioo.mem_nhds hμ)).congr_of_eventuallyEq hev))
        (fun hne ↦ by
          filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
          exact (riemannLiouvilleIntegral_finset_sum (Finset.Icc 1 n) fun r hr ↦ by
            have h1 := hbas_rl_int r hr hne y hy
            have hmul : (fun t ↦ bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) =
                bCoeff r • rlFELBasis a b c «ω» ρ x ζ r :=
              funext fun t ↦ (smul_eq_mul _ _).symm
            rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
            rw [hmul, MeasureTheory.riemannLiouvilleIntegrable_iff]
            exact (h1.smul (bCoeff r)).congr
              (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring)).1)
        (fun hne ↦ by
          filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
          have h1 := hu_rl_int hne y hy
          have hmul : (fun t ↦ «δ» * u_inh t) = «δ» • u_inh :=
            funext fun t ↦ (smul_eq_mul _ _).symm
          rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
          rw [hmul, MeasureTheory.riemannLiouvilleIntegrable_iff]
          exact (h1.smul «δ»).congr
            (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring))
        (fun hne ↦ by
          have hev : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                (fun t ↦ ∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) =ᶠ[𝓝 μ]
              fun y ↦ ∑ r ∈ Finset.Icc 1 n,
                bCoeff r * MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                  (rlFELBasis a b c «ω» ρ x ζ r) y := by
            filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
            have hsum_rl := riemannLiouvilleIntegral_finset_sum
              (f := fun r t ↦ bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) (Finset.Icc 1 n)
              fun r hr ↦ by
                have h1 := hbas_rl_int r hr hne y hy
                have hmul : (fun t ↦ bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) =
                    bCoeff r • rlFELBasis a b c «ω» ρ x ζ r :=
                  funext fun t ↦ (smul_eq_mul _ _).symm
                rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
                rw [hmul, MeasureTheory.riemannLiouvilleIntegrable_iff]
                exact (h1.smul (bCoeff r)).congr
                  (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring)
            rw [hsum_rl.2]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [MeasureTheory.riemannLiouvilleIntegral_def,
              MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
            rw [Complex.real_smul, Complex.real_smul]; ring
          exact (ContDiffAt.sum fun r hr ↦
            contDiffAt_const.mul (hbas_rl_cd r hr hne μ hμ)).congr_of_eventuallyEq hev)
        (fun hne ↦ by
          have hev : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                (fun t ↦ «δ» * u_inh t) =ᶠ[𝓝 μ]
              fun y ↦ «δ» * MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u_inh y := by
            filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
            rw [MeasureTheory.riemannLiouvilleIntegral_def,
              MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
            rw [Complex.real_smul, Complex.real_smul]; ring
          exact (contDiffAt_const.mul (hu_rl_cd hne μ hμ)).congr_of_eventuallyEq hev),
      rlDeriv_sum (Finset.Icc 1 n)
        (fun _ r hr ↦ contDiffAt_const.mul ((hbas_cd r hr).contDiffAt (isOpen_Ioo.mem_nhds hμ)))
        (fun hne r hr ↦ by
          filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
          have h1 := hbas_rl_int r hr hne y hy
          have hmul : (fun t ↦ bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) =
              bCoeff r • rlFELBasis a b c «ω» ρ x ζ r :=
            funext fun t ↦ (smul_eq_mul _ _).symm
          rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
          rw [hmul, MeasureTheory.riemannLiouvilleIntegrable_iff]
          exact (h1.smul (bCoeff r)).congr
            (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring))
        (fun hne r hr ↦ by
          have hev : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                (fun t ↦ bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) =ᶠ[𝓝 μ]
              fun y ↦ bCoeff r * MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                (rlFELBasis a b c «ω» ρ x ζ r) y := by
            filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
            rw [MeasureTheory.riemannLiouvilleIntegral_def,
              MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
            rw [Complex.real_smul, Complex.real_smul]; ring
          exact (contDiffAt_const.mul (hbas_rl_cd r hr hne μ hμ)).congr_of_eventuallyEq hev),
      rlDeriv_const_mul, hu_rl_eq μ hμ]
    have hsum_eq : ∑ r ∈ Finset.Icc 1 n,
          rlDeriv n a (fun t ↦ bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) μ =
        ∑ r ∈ Finset.Icc 1 n, bCoeff r * («ω» * ∫ t in (0 : ℝ)..μ,
          felKernel b c ρ x ζ t * rlFELBasis a b c «ω» ρ x ζ r (μ - t)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      rw [rlDeriv_const_mul, rlDeriv_rlFELBasis_eq_conv hn hlo hhi hb hc «ω» hρ hx ζ hr.1 hr.2 hμ.1]
    rw [hsum_eq]
    obtain ⟨M_ker, hM_ker0, hM_ker⟩ := exists_norm_felKernel_le hc hρ hx ζ T
    have hker_int_r : ∀ r ∈ Finset.Icc 1 n,
        IntervalIntegrable (fun t : ℝ ↦ felKernel b c ρ x ζ t *
          rlFELBasis a b c «ω» ρ x ζ r (μ - t)) volume 0 μ := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
      have hγr : -1 < ((a : ℂ) - (r : ℂ)).re := by
        have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr.2
        simp; linarith
      obtain ⟨M_r, hM_r0, hM_r⟩ := exists_norm_powCauchyPrabhakar_le
        ((a : ℂ) - (r : ℂ)) hσ hc «ω» hρ hx ζ T
      have hbeta : IntegrableOn
          (fun t : ℝ ↦ t ^ (b.re - 1) * (μ - t) ^ (a - (r : ℝ))) (Ioo 0 μ) := by
        have hb0 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (p := 0) (q := μ) (α := b.re - 1) (β := a - (r : ℝ)) (by linarith) (by simpa using hγr)
        refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le).mp (hb0.congr fun t ht ↦ ?_)
        rw [uIoc_of_le hμ.1.le] at ht
        rw [sub_zero, abs_of_pos ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
      refine (hbeta.const_mul (M_ker * M_r)).mono' ?_ ?_
      · exact ((continuousOn_felKernel_Ioi b hc hρ hx ζ).mono Ioo_subset_Ioi_self |>.mul
          ((continuousOn_rlFELBasis_Ioi hb hc ha «ω» hρ hx ζ r).comp
            (continuousOn_const.sub continuousOn_id)
            fun t (ht : t ∈ Ioo 0 μ) ↦ sub_pos.mpr ht.2)).aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_mul]
        have h1 := hM_ker t ⟨ht.1, ht.2.le.trans hμ.2.le⟩
        have h2 := hM_r (μ - t) ⟨sub_pos.mpr ht.2, by linarith [ht.1, hμ.2]⟩
        have hre : ((a : ℂ) - (r : ℂ)).re = a - (r : ℝ) := by simp
        rw [hre] at h2
        calc ‖felKernel b c ρ x ζ t‖ * ‖rlFELBasis a b c «ω» ρ x ζ r (μ - t)‖
            ≤ (M_ker * t ^ (b.re - 1)) * (M_r * (μ - t) ^ (a - (r : ℝ))) :=
              mul_le_mul h1 h2 (norm_nonneg _)
                (mul_nonneg hM_ker0 (Real.rpow_nonneg ht.1.le _))
          _ = (M_ker * M_r) * (t ^ (b.re - 1) * (μ - t) ^ (a - (r : ℝ))) := by ring
    have hker_int_u : IntervalIntegrable
        (fun t : ℝ ↦ felKernel b c ρ x ζ t * u_inh (μ - t)) volume 0 μ := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le]
      obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_inh_cont
      have hM_u0 : 0 ≤ M_u := (norm_nonneg (u_inh 0)).trans (hM_u 0 ⟨le_rfl, hT.le⟩)
      refine (((integrableOn_rpow_Ioo (by linarith : -1 < b.re - 1) hT).mono_set
        (Ioo_subset_Ioo_right hμ.2.le)).const_mul (M_ker * M_u)).mono' ?_ ?_
      · exact ((continuousOn_felKernel_Ioi b hc hρ hx ζ).mono Ioo_subset_Ioi_self |>.mul
          (hu_inh_cont.comp (continuousOn_const.sub continuousOn_id)
            fun t (ht : t ∈ Ioo 0 μ) ↦ ⟨by dsimp; linarith [ht.2],
              by dsimp; linarith [ht.1, hμ.2]⟩)).aestronglyMeasurable
          measurableSet_Ioo
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_mul]
        have h1 := hM_ker t ⟨ht.1, ht.2.le.trans hμ.2.le⟩
        have h2 := hM_u (μ - t) ⟨by linarith [ht.2], by linarith [ht.1, hμ.2]⟩
        calc ‖felKernel b c ρ x ζ t‖ * ‖u_inh (μ - t)‖
            ≤ (M_ker * t ^ (b.re - 1)) * M_u :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _) |>.trans
                (mul_le_mul_of_nonneg_left h2
                  (mul_nonneg hM_ker0 (Real.rpow_nonneg ht.1.le _)))
          _ = (M_ker * M_u) * t ^ (b.re - 1) := by ring
    have hrhs_exp : ∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t *
          ((∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r (μ - t)) +
            «δ» * u_inh (μ - t)) =
        (∑ r ∈ Finset.Icc 1 n, bCoeff r *
          ∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * rlFELBasis a b c «ω» ρ x ζ r (μ - t)) +
          «δ» * ∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * u_inh (μ - t) := by
      have hdist : ∀ t : ℝ, felKernel b c ρ x ζ t *
            ((∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r (μ - t)) +
              «δ» * u_inh (μ - t)) =
          (∑ r ∈ Finset.Icc 1 n, bCoeff r *
            (felKernel b c ρ x ζ t * rlFELBasis a b c «ω» ρ x ζ r (μ - t))) +
            «δ» * (felKernel b c ρ x ζ t * u_inh (μ - t)) := fun t ↦ by
        rw [mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun r _ ↦ by ring
        · ring
      rw [intervalIntegral.integral_of_le hμ.1.le, integral_Ioc_eq_integral_Ioo]
      simp_rw [intervalIntegral.integral_of_le hμ.1.le, integral_Ioc_eq_integral_Ioo, hdist]
      have hint_r : ∀ r ∈ Finset.Icc 1 n,
          IntegrableOn (fun t : ℝ ↦ bCoeff r *
            (felKernel b c ρ x ζ t * rlFELBasis a b c «ω» ρ x ζ r (μ - t))) (Ioo 0 μ) := by
        intro r hr
        exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le).mp
          (hker_int_r r hr)).const_mul (bCoeff r)
      have hint_u : IntegrableOn
          (fun t : ℝ ↦ «δ» * (felKernel b c ρ x ζ t * u_inh (μ - t))) (Ioo 0 μ) :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le).mp hker_int_u).const_mul «δ»
      have hsum_int_eq : ∀ s : Finset ℕ,
          (∀ r ∈ s, IntegrableOn (fun t : ℝ ↦ bCoeff r *
            (felKernel b c ρ x ζ t * rlFELBasis a b c «ω» ρ x ζ r (μ - t))) (Ioo 0 μ)) →
          ∫ t in Ioo 0 μ, ∑ r ∈ s, bCoeff r *
            (felKernel b c ρ x ζ t * rlFELBasis a b c «ω» ρ x ζ r (μ - t)) =
          ∑ r ∈ s, ∫ t in Ioo 0 μ, bCoeff r *
            (felKernel b c ρ x ζ t * rlFELBasis a b c «ω» ρ x ζ r (μ - t)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert r s hr ih =>
          intro hs
          simp only [Finset.sum_insert hr]
          rw [integral_add (hs r (Finset.mem_insert_self r s))
            (integrableOn_finset_sum_set s fun j hj ↦
              hs j (Finset.mem_insert_of_mem hj)),
            ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)]
      rw [integral_add (integrableOn_finset_sum_set (Finset.Icc 1 n) hint_r) hint_u,
        hsum_int_eq (Finset.Icc 1 n) hint_r]
      simp_rw [integral_const_mul]
    have hsol_eval : ((fun t ↦ ∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) +
          (fun t ↦ «δ» * u_inh t)) =
        fun s ↦ (∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r s) +
          «δ» * u_inh s := rfl
    rw [hsol_eval, hrhs_exp]
    have hmul_sum : «ω» * ∑ r ∈ Finset.Icc 1 n, bCoeff r *
          ∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * rlFELBasis a b c «ω» ρ x ζ r (μ - t) =
        ∑ r ∈ Finset.Icc 1 n, bCoeff r * («ω» * ∫ t in (0 : ℝ)..μ,
          felKernel b c ρ x ζ t * rlFELBasis a b c «ω» ρ x ζ r (μ - t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [mul_add «ω», hmul_sum]
    ring
  · rw [Finset.mem_Icc] at hr
    have hW_cd' : ContDiffOn ℝ n W_tail (Ioo 0 T) := hW_cd
    have hsol_fun : rlFELSolution n a b c «ω» ρ x ζ bCoeff «δ» g =
        (fun t ↦ ∑ j ∈ Finset.Icc 1 n, bCoeff j * rlFELBasis a b c «ω» ρ x ζ j t) +
          (fun t ↦ «δ» * u_inh t) := rfl
    have hev : rlInitTrace n r a (rlFELSolution n a b c «ω» ρ x ζ bCoeff «δ» g) =ᶠ[𝓝[>] 0]
        fun μ : ℝ ↦ (∑ j ∈ Finset.Icc 1 n, bCoeff j *
          rlInitTrace n r a (rlFELBasis a b c «ω» ρ x ζ j) μ) +
          «δ» * rlInitTrace n r a u_inh μ := by
      filter_upwards [Ioo_mem_nhdsGT hT] with μ hμ
      rw [hsol_fun,
        rlInitTrace_add
          (fun _ ↦ ContDiffAt.sum fun j hj ↦
            contDiffAt_const.mul (((hbas_cd j hj).of_le
              (Nat.cast_le.mpr (Nat.sub_le n r))).contDiffAt (isOpen_Ioo.mem_nhds hμ)))
          (fun ha_eq ↦ by
            have hev_u : u_inh =ᶠ[𝓝 μ]
                MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail := by
              filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
              have h := hFu_eq hy
              simp only [ite_eq_left ha_eq] at h
              exact h
            exact contDiffAt_const.mul
              ((((hIn_cd.add (hW_cd'.const_smul «ω»)).of_le
                (Nat.cast_le.mpr (Nat.sub_le n r))).contDiffAt
                (isOpen_Ioo.mem_nhds hμ)).congr_of_eventuallyEq hev_u))
          (fun hne ↦ by
            filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
            exact (riemannLiouvilleIntegral_finset_sum
              (f := fun j t ↦ bCoeff j * rlFELBasis a b c «ω» ρ x ζ j t) (Finset.Icc 1 n)
              fun j hj ↦ by
                have h1 := hbas_rl_int j hj hne y hy
                have hmul : (fun t ↦ bCoeff j * rlFELBasis a b c «ω» ρ x ζ j t) =
                    bCoeff j • rlFELBasis a b c «ω» ρ x ζ j :=
                  funext fun t ↦ (smul_eq_mul _ _).symm
                rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
                rw [hmul, MeasureTheory.riemannLiouvilleIntegrable_iff]
                exact (h1.smul (bCoeff j)).congr
                  (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring)).1)
          (fun hne ↦ by
            filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
            have h1 := hu_rl_int hne y hy
            have hmul : (fun t ↦ «δ» * u_inh t) = «δ» • u_inh :=
              funext fun t ↦ (smul_eq_mul _ _).symm
            rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
            rw [hmul, MeasureTheory.riemannLiouvilleIntegrable_iff]
            exact (h1.smul «δ»).congr
              (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring))
          (fun hne ↦ by
            have hev_s : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                  (fun t ↦ ∑ j ∈ Finset.Icc 1 n, bCoeff j * rlFELBasis a b c «ω» ρ x ζ j t) =ᶠ[𝓝 μ]
                fun y ↦ ∑ j ∈ Finset.Icc 1 n,
                  bCoeff j * MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                    (rlFELBasis a b c «ω» ρ x ζ j) y := by
              filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
              have hsum_rl := riemannLiouvilleIntegral_finset_sum
                (f := fun j t ↦ bCoeff j * rlFELBasis a b c «ω» ρ x ζ j t) (Finset.Icc 1 n)
                fun j hj ↦ by
                  have h1 := hbas_rl_int j hj hne y hy
                  have hmul : (fun t ↦ bCoeff j * rlFELBasis a b c «ω» ρ x ζ j t) =
                      bCoeff j • rlFELBasis a b c «ω» ρ x ζ j :=
                    funext fun t ↦ (smul_eq_mul _ _).symm
                  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
                  rw [hmul, MeasureTheory.riemannLiouvilleIntegrable_iff]
                  exact (h1.smul (bCoeff j)).congr
                    (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring)
              rw [hsum_rl.2]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [MeasureTheory.riemannLiouvilleIntegral_def,
                MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
              rw [Complex.real_smul, Complex.real_smul]; ring
            exact (ContDiffAt.sum fun j hj ↦
              contDiffAt_const.mul ((hbas_rl_cd j hj hne μ hμ).of_le
                (Nat.cast_le.mpr (Nat.sub_le n r)))).congr_of_eventuallyEq hev_s)
          (fun hne ↦ by
            have hev_s : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                  (fun t ↦ «δ» * u_inh t) =ᶠ[𝓝 μ]
                fun y ↦ «δ» * MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u_inh y := by
              filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
              rw [MeasureTheory.riemannLiouvilleIntegral_def,
                MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
              rw [Complex.real_smul, Complex.real_smul]; ring
            exact (contDiffAt_const.mul ((hu_rl_cd hne μ hμ).of_le
              (Nat.cast_le.mpr (Nat.sub_le n r)))).congr_of_eventuallyEq hev_s),
        rlInitTrace_sum (Finset.Icc 1 n)
          (fun _ j hj ↦ contDiffAt_const.mul
            (((hbas_cd j hj).of_le (Nat.cast_le.mpr (Nat.sub_le n r))).contDiffAt
              (isOpen_Ioo.mem_nhds hμ)))
          (fun hne j hj ↦ by
            filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
            have h1 := hbas_rl_int j hj hne y hy
            have hmul : (fun t ↦ bCoeff j * rlFELBasis a b c «ω» ρ x ζ j t) =
                bCoeff j • rlFELBasis a b c «ω» ρ x ζ j :=
              funext fun t ↦ (smul_eq_mul _ _).symm
            rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at h1
            rw [hmul, MeasureTheory.riemannLiouvilleIntegrable_iff]
            exact (h1.smul (bCoeff j)).congr
              (Eventually.of_forall fun t ↦ by simp [Pi.smul_apply]; ring))
          (fun hne j hj ↦ by
            have hev_s : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                  (fun t ↦ bCoeff j * rlFELBasis a b c «ω» ρ x ζ j t) =ᶠ[𝓝 μ]
                fun y ↦ bCoeff j * MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                  (rlFELBasis a b c «ω» ρ x ζ j) y := by
              filter_upwards [isOpen_Ioo.mem_nhds hμ] with y hy
              rw [MeasureTheory.riemannLiouvilleIntegral_def,
                MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
              refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
              rw [Complex.real_smul, Complex.real_smul]; ring
            exact (contDiffAt_const.mul ((hbas_rl_cd j hj hne μ hμ).of_le
              (Nat.cast_le.mpr (Nat.sub_le n r)))).congr_of_eventuallyEq hev_s),
        rlInitTrace_const_mul]
      refine congr_arg (· + «δ» * rlInitTrace n r a u_inh μ)
        (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [rlInitTrace_const_mul]
    refine Tendsto.congr' hev.symm ?_
    have hsum_lim : Tendsto
        (fun μ : ℝ ↦ ∑ j ∈ Finset.Icc 1 n, bCoeff j *
          rlInitTrace n r a (rlFELBasis a b c «ω» ρ x ζ j) μ)
        (𝓝[>] 0) (𝓝 (∑ j ∈ Finset.Icc 1 n, bCoeff j * (if r = j then (1 : ℂ) else 0))) := by
      refine tendsto_finset_sum_nhdsGT _ fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hev_j : (fun μ : ℝ ↦ bCoeff j * rlDeriv n (a - (r : ℝ))
            (rlFELBasis a b c «ω» ρ x ζ j) μ) =ᶠ[𝓝[>] 0]
          fun μ : ℝ ↦ bCoeff j * rlInitTrace n r a (rlFELBasis a b c «ω» ρ x ζ j) μ := by
        filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
        congr 1
        have hr_hi : a - (r : ℝ) ≤ (n : ℝ) := by
          have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
          linarith
        have hγj : -1 < ((a : ℂ) - (j : ℂ)).re := by
          have hj2' : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj.2
          simp; linarith
        rw [show rlFELBasis a b c «ω» ρ x ζ j =
              powCauchyPrabhakar ((a : ℂ) - (j : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ from
            funext fun t ↦ rlFELBasis_eq_powCauchyPrabhakar a b c «ω» ρ x ζ j t]
        rw [rlDeriv_powCauchyPrabhakar hr_hi hγj hσ hc «ω» hρ hx ζ hμ]
        rcases hhi.eq_or_lt with rfl | hlt
        · rw [rlInitTrace_of_eq,
            iteratedDeriv_powCauchyPrabhakar (n - r) _ hσ hc «ω» hρ hx ζ hμ]
          congr 1
          rw [Nat.cast_sub hr.2]; push_cast; ring
        · have hrl_eq : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
              (powCauchyPrabhakar ((a : ℂ) - (j : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ) =ᶠ[𝓝 μ]
              powCauchyPrabhakar (((a : ℂ) - (j : ℂ)) + (((n : ℝ) - a : ℝ) : ℂ))
                ((a : ℂ) + b) c «ω» ρ x ζ := by
            filter_upwards [Ioi_mem_nhds hμ] with y (hy : 0 < y)
            exact riemannLiouvilleIntegral_powCauchyPrabhakar
              (sub_pos.mpr hlt) hγj hσ hc «ω» hρ hx ζ hy
          rw [rlInitTrace_of_lt hlt, hrl_eq.iteratedDeriv_eq (n - r),
            iteratedDeriv_powCauchyPrabhakar (n - r) _ hσ hc «ω» hρ hx ζ hμ]
          congr 1
          rw [Nat.cast_sub hr.2]; push_cast; ring
      exact ((tendsto_rlInitTrace_rlFELBasis hn hlo hhi hb hc «ω» hρ hx ζ
        hr.1 hr.2 hj.1 hj.2).const_mul (bCoeff j)).congr' hev_j
    have hdelta : ∑ j ∈ Finset.Icc 1 n, bCoeff j * (if r = j then (1 : ℂ) else 0) = bCoeff r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hjr
        simp [Ne.symm hjr]
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr hr) hnot
    rw [hdelta] at hsum_lim
    simpa only [mul_zero, add_zero] using
      hsum_lim.add ((hu_rl_init r (Finset.mem_Icc.mpr hr)).const_mul «δ»)

/-- **Theorem 2.1 (Existence and Uniqueness on $(0, T]$, `(2.1)`–`(2.4)`, `(2.6)`)**:
under the hypotheses of `rlFELSolution_solves`, `rlFELSolution n a b c ω ρ x ζ bCoeff δ g` is
the unique function in $L^1(0, T) \cap C((0, T])$ (with $C^n((0, T))$ fractional primitive)
solving `(2.1)` on $(0, T)$ with initial traces `(2.2)`. -/
theorem existsUnique_rlFELSolution {n : ℕ} {a T : ℝ} (hn : 1 ≤ n) (hlo : (n : ℝ) - 1 < a)
    (hhi : a ≤ (n : ℝ)) {b c : ℂ} (hb : 0 < b.re) (hc : 0 < c.re) («ω» : ℂ)
    {ρ x : ℝ} (hρ : 0 < ρ) (hx : 0 ≤ x) (ζ : ℝ) (bCoeff : ℕ → ℂ) («δ» : ℂ)
    {g : ℝ → ℂ} (hT : 0 < T) (hg : ContinuousOn g (Icc 0 T)) :
    ∃ h₀ : ℝ → ℂ,
      IntegrableOn h₀ (Ioo 0 T) ∧
      ContinuousOn h₀ (Ioc 0 T) ∧
      ContDiffOn ℝ n
        (if a = (n : ℝ) then h₀ else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h₀)
        (Ioo 0 T) ∧
      (∀ μ ∈ Ioo 0 T,
        rlDeriv n a h₀ μ =
          «ω» * (∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * h₀ (μ - t)) + «δ» * g μ) ∧
      (∀ r ∈ Finset.Icc 1 n, Tendsto (rlInitTrace n r a h₀) (𝓝[>] 0) (𝓝 (bCoeff r))) ∧
      ∀ h : ℝ → ℂ,
        IntegrableOn h (Ioo 0 T) →
        ContinuousOn h (Ioc 0 T) →
        ContDiffOn ℝ n
          (if a = (n : ℝ) then h else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h)
          (Ioo 0 T) →
        (∀ μ ∈ Ioo 0 T,
          rlDeriv n a h μ =
            «ω» * (∫ t in (0 : ℝ)..μ, felKernel b c ρ x ζ t * h (μ - t)) + «δ» * g μ) →
        (∀ r ∈ Finset.Icc 1 n, Tendsto (rlInitTrace n r a h) (𝓝[>] 0) (𝓝 (bCoeff r))) →
        ∀ μ ∈ Ioc 0 T, h μ = h₀ μ := by
  have ha : 0 < a := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hσ : 0 < ((a : ℂ) + b).re := by simp; linarith
  let h₀ := rlFELSolution n a b c «ω» ρ x ζ bCoeff «δ» g
  obtain ⟨_, h₀_eq, h₀_init⟩ :=
    rlFELSolution_solves hn hlo hhi hb hc «ω» hρ hx ζ bCoeff «δ» hT hg
  let u_inh : ℝ → ℂ := fun μ ↦
    ∫ t in (0 : ℝ)..μ, felResolventKernel a b c «ω» ρ x ζ (μ - t) * g t
  have hγ_res : -1 < ((a : ℂ) - 1).re := by simp; linarith
  have hu_inh_cont : ContinuousOn u_inh (Icc 0 T) :=
    continuousOn_duhamelPow_Icc hγ_res hσ hc «ω» hρ hx ζ hT hg
  have h₀_int : IntegrableOn h₀ (Ioo 0 T) := by
    have hhom_int : IntegrableOn
        (fun t : ℝ ↦ ∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t)
        (Ioo 0 T) := by
      refine integrableOn_finset_sum_set (Finset.Icc 1 n) fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      have hγr : -1 < ((a : ℂ) - (r : ℂ)).re := by
        have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr.2
        simp; linarith
      exact (integrableOn_powCauchyPrabhakar_Ioo hγr hσ hc «ω» hρ hx ζ hT).const_mul _
    exact hhom_int.add ((hu_inh_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _)
  have h₀_cont : ContinuousOn h₀ (Ioc 0 T) := by
    have hhom_cont : ContinuousOn
        (fun t : ℝ ↦ ∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t)
        (Ioc 0 T) :=
      continuousOn_finset_sum_set _ fun r _ ↦
        continuousOn_const.mul ((continuousOn_rlFELBasis_Ioi hb hc ha «ω» hρ hx ζ r).mono
          Ioc_subset_Ioi_self)
    exact hhom_cont.add (continuousOn_const.mul (hu_inh_cont.mono Ioc_subset_Icc_self))
  let v_tail : ℝ → ℂ :=
    duhamelPowSucc ((a : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c «ω» ρ x ζ g
  let W_tail : ℝ → ℂ :=
    duhamelPowSucc ((n : ℂ) - 1 + ((a : ℂ) + b)) ((a : ℂ) + b) c «ω» ρ x ζ g
  have hW_re : (n : ℝ) - 1 < ((n : ℂ) - 1 + ((a : ℂ) + b)).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.one_re,
      Complex.ofReal_re]
    linarith
  obtain ⟨hW_cd, _⟩ :=
    contDiffOn_and_iteratedDeriv_duhamelPowSucc hσ hc «ω» hρ hx ζ hT hg
      n ((n : ℂ) - 1 + ((a : ℂ) + b)) hW_re
  obtain ⟨hIn_cd, _, _⟩ :=
    contDiffOn_and_iteratedDeriv_riemannLiouvilleIntegral_nat n hn hT hg
  have h₀_cd : ContDiffOn ℝ n
      (if a = (n : ℝ) then h₀ else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h₀)
      (Ioo 0 T) := by
    rcases hhi.eq_or_lt with rfl | hlt
    · simp only
      have hhom_cd : ContDiffOn ℝ (n : WithTop ℕ∞)
          (fun t : ℝ ↦ ∑ r ∈ Finset.Icc 1 n,
            bCoeff r * rlFELBasis (n : ℝ) b c «ω» ρ x ζ r t) (Ioo 0 T) :=
        ContDiffOn.sum fun r _ ↦
          contDiffOn_const.mul ((contDiffOn_powCauchyPrabhakar_Ioi n _ hσ hc «ω» hρ hx ζ).mono
            Ioo_subset_Ioi_self)
      have hu_cd : ContDiffOn ℝ (n : WithTop ℕ∞) u_inh (Ioo 0 T) := by
        refine (hIn_cd.add (hW_cd.const_smul «ω»)).congr fun t ht ↦ ?_
        dsimp only [u_inh, W_tail]
        rw [felResolvent_duhamel_eq ha hb hc «ω» hρ hx ζ hg (Ioo_subset_Ioc_self ht),
          Complex.ofReal_natCast]
        simp only [smul_eq_mul]
      exact hhom_cd.add (hu_cd.const_smul «δ»)
    · simp only [ite_eq_right hlt.ne]
      have hna_pos : 0 < (n : ℝ) - a := sub_pos.mpr hlt
      have heq_f : EqOn (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h₀)
          ((fun t : ℝ ↦ ∑ r ∈ Finset.Icc 1 n,
              bCoeff r • powCauchyPrabhakar ((n : ℂ) - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ t) +
            «δ» • (MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 g + «ω» • W_tail))
          (Ioo 0 T) := by
        intro μ hμ
        have hsol_fun : h₀ =
            (fun t ↦ ∑ r ∈ Finset.Icc 1 n, bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) +
              (fun t ↦ «δ» * u_inh t) := rfl
        have hbas_int : ∀ r ∈ Finset.Icc 1 n,
            MeasureTheory.RiemannLiouvilleIntegrable ((n : ℝ) - a) 0
              (fun t ↦ bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) μ := by
          intro r hr
          rw [Finset.mem_Icc] at hr
          have hγr : -1 < ((a : ℂ) - (r : ℂ)).re := by
            have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr.2
            simp; linarith
          obtain ⟨M_r, _, hM_r⟩ := exists_norm_powCauchyPrabhakar_le
            ((a : ℂ) - (r : ℂ)) hσ hc «ω» hρ hx ζ T
          rw [MeasureTheory.riemannLiouvilleIntegrable_iff]
          have hG : 0 < Real.Gamma ((n : ℝ) - a) := Real.Gamma_pos_of_pos hna_pos
          have hbeta : IntegrableOn (fun t : ℝ ↦ (μ - t) ^ ((n : ℝ) - a - 1) * t ^ (a - (r : ℝ)))
              (Ioo 0 μ) := by
            have hb0 := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
              (p := 0) (q := μ) (α := a - (r : ℝ)) (β := (n : ℝ) - a - 1)
              (by simpa using hγr) (by linarith)
            refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hμ.1.le).mp
              (hb0.congr fun t ht ↦ ?_)
            rw [uIoc_of_le hμ.1.le] at ht
            rw [sub_zero, abs_of_pos ht.1, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub, mul_comm]
          refine ((hbeta.div_const (Real.Gamma ((n : ℝ) - a))).const_mul (‖bCoeff r‖ * M_r)).mono'
            ?_ ?_
          · have hker : ContinuousOn
                (fun t : ℝ ↦ (μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) (Ioo 0 μ) :=
              ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Ioo 0 μ) ↦
                Or.inl (sub_pos.mpr ht.2).ne').div_const _
            exact (hker.smul (continuousOn_const.mul
              ((continuousOn_rlFELBasis_Ioi hb hc ha «ω» hρ hx ζ r).mono
                Ioo_subset_Ioi_self))).aestronglyMeasurable measurableSet_Ioo
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [norm_smul,
              Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le),
              norm_mul]
            have h1 := hM_r t ⟨ht.1, ht.2.le.trans hμ.2.le⟩
            have hre : ((a : ℂ) - (r : ℂ)).re = a - (r : ℝ) := by simp
            rw [hre] at h1
            calc ((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) *
                    (‖bCoeff r‖ * ‖rlFELBasis a b c «ω» ρ x ζ r t‖)
                ≤ ((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) *
                    (‖bCoeff r‖ * (M_r * t ^ (a - (r : ℝ)))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
                    (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _) hG.le)
              _ = (‖bCoeff r‖ * M_r) *
                    ((μ - t) ^ ((n : ℝ) - a - 1) * t ^ (a - (r : ℝ)) /
                      Real.Gamma ((n : ℝ) - a)) := by
                  ring
        have hu_int1 := riemannLiouvilleIntegrable_of_continuousOn_Icc hna_pos hT
          (hu_inh_cont.const_mul «δ») (Ioo_subset_Ioc_self hμ)
        have hsum_rl := riemannLiouvilleIntegral_finset_sum (Finset.Icc 1 n) hbas_int
        rw [hsol_fun, MeasureTheory.riemannLiouvilleIntegral_add hsum_rl.1 hu_int1, hsum_rl.2]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        congr 1
        · refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr
          have hγr : -1 < ((a : ℂ) - (r : ℂ)).re := by
            have : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr.2
            simp; linarith
          rw [MeasureTheory.riemannLiouvilleIntegral_def]
          have hcongr : ∫ t in Ioo 0 μ, ((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) •
                (bCoeff r * rlFELBasis a b c «ω» ρ x ζ r t) =
              bCoeff r * ∫ t in Ioo 0 μ, ((μ - t) ^ ((n : ℝ) - a - 1) / Real.Gamma ((n : ℝ) - a)) •
                rlFELBasis a b c «ω» ρ x ζ r t := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
            rw [Complex.real_smul, Complex.real_smul]; ring
          rw [hcongr, ← MeasureTheory.riemannLiouvilleIntegral_def
            (f := rlFELBasis a b c «ω» ρ x ζ r)]
          rw [show rlFELBasis a b c «ω» ρ x ζ r =
                powCauchyPrabhakar ((a : ℂ) - (r : ℂ)) ((a : ℂ) + b) c «ω» ρ x ζ from
              funext fun t ↦ rlFELBasis_eq_powCauchyPrabhakar a b c «ω» ρ x ζ r t]
          rw [riemannLiouvilleIntegral_powCauchyPrabhakar hna_pos hγr hσ hc «ω» hρ hx ζ hμ.1]
          congr 2; push_cast; ring
        · have hpull : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                (fun t ↦ «δ» * u_inh t) μ =
              «δ» * MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u_inh μ := by
            rw [MeasureTheory.riemannLiouvilleIntegral_def,
              MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
            rw [Complex.real_smul, Complex.real_smul]; ring
          have hγ_tail : -1 < ((a : ℂ) - 1 + ((a : ℂ) + b)).re := by
            simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
            linarith
          have hcongr := MeasureTheory.riemannLiouvilleIntegral_congr
            (α := (n : ℝ) - a) (a := 0) (x := μ)
            (fun t ht ↦ felResolvent_duhamel_eq ha hb hc «ω» hρ hx ζ hg
              ⟨ht.1, ht.2.le.trans hμ.2.le⟩)
          have hcont_a := continuousOn_riemannLiouvilleIntegral_Icc ha hT hg
          have hcont_v := continuousOn_duhamelPowSucc_Icc hγ_tail hσ hc «ω» hρ hx ζ hT hg
          rw [hpull, hcongr]
          change «δ» * MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
              (MeasureTheory.riemannLiouvilleIntegral a 0 g + (fun t ↦ «ω» * v_tail t)) μ = _
          rw [MeasureTheory.riemannLiouvilleIntegral_add
            (riemannLiouvilleIntegrable_of_continuousOn_Icc hna_pos hT hcont_a
              (Ioo_subset_Ioc_self hμ))
            (riemannLiouvilleIntegrable_of_continuousOn_Icc hna_pos hT (hcont_v.const_mul «ω»)
              (Ioo_subset_Ioc_self hμ))]
          have hsem1 := riemannLiouvilleIntegral_semigroup_of_integrableOn hna_pos ha
            (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (hg.mono Ioc_subset_Icc_self)
            (Ioo_subset_Ioc_self hμ)
          rw [show (n : ℝ) - a + a = (n : ℝ) by ring] at hsem1
          have hpull2 : MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0
                (fun t ↦ «ω» * v_tail t) μ =
              «ω» * MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 v_tail μ := by
            rw [MeasureTheory.riemannLiouvilleIntegral_def,
              MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
            rw [Complex.real_smul, Complex.real_smul]; ring
          have hsem2 := riemannLiouvilleIntegral_duhamelPowSucc hna_pos hγ_tail hσ hc «ω» hρ hx ζ hg
            (Ioo_subset_Ioc_self hμ)
          have hexp2 : (a : ℂ) - 1 + ((a : ℂ) + b) + (((n : ℝ) - a : ℝ) : ℂ) =
              (n : ℂ) - 1 + ((a : ℂ) + b) := by push_cast; ring
          rw [hsem1, hpull2]
          dsimp only [v_tail, W_tail]
          rw [hsem2, hexp2]
      refine ((ContDiffOn.sum fun r _ ↦
          ((contDiffOn_powCauchyPrabhakar_Ioi n _ hσ hc «ω» hρ hx ζ).mono
            Ioo_subset_Ioi_self).const_smul _).add
        ((hIn_cd.add (hW_cd.const_smul «ω»)).const_smul «δ»)).congr heq_f
  refine ⟨h₀, h₀_int, h₀_cont, h₀_cd, h₀_eq, h₀_init,
    fun h hh_int hh_cont hh_cd hh_eq hh_init μ hμ ↦ ?_⟩
  let u : ℝ → ℂ := h - h₀
  obtain ⟨M_ker, hM_ker0, hM_ker⟩ := exists_norm_felKernel_le hc hρ hx ζ T
  have hu_cd : ContDiffOn ℝ n
      (if a = (n : ℝ) then u else MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 u)
      (Ioo 0 T) := by
    by_cases ha_eq : a = (n : ℝ)
    · simp only [ite_eq_left ha_eq] at hh_cd h₀_cd ⊢
      exact hh_cd.sub h₀_cd
    · simp only [ite_eq_right ha_eq] at hh_cd h₀_cd ⊢
      refine (hh_cd.sub h₀_cd).congr fun y hy ↦ ?_
      have hh_rl := riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn
        (sub_pos.mpr (lt_of_le_of_ne hhi ha_eq)) hh_int hh_cont (Ioo_subset_Ioc_self hy)
      have h₀_rl := riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn
        (sub_pos.mpr (lt_of_le_of_ne hhi ha_eq)) h₀_int h₀_cont (Ioo_subset_Ioc_self hy)
      exact MeasureTheory.riemannLiouvilleIntegral_sub hh_rl h₀_rl
  have hu_init : ∀ r ∈ Finset.Icc 1 n, Tendsto (rlInitTrace n r a u) (𝓝[>] 0) (𝓝 0) := by
    intro r hr
    have hev : rlInitTrace n r a u =ᶠ[𝓝[>] 0]
        fun y : ℝ ↦ rlInitTrace n r a h y - rlInitTrace n r a h₀ y := by
      filter_upwards [Ioo_mem_nhdsGT hT] with y hy
      by_cases ha_eq : a = (n : ℝ)
      · have hcd1 := (by simpa [ha_eq] using hh_cd : ContDiffOn ℝ n h (Ioo 0 T))
        have hcd2 := (by simpa [ha_eq] using h₀_cd : ContDiffOn ℝ n h₀ (Ioo 0 T))
        exact rlInitTrace_sub
          (fun _ ↦ (hcd1.of_le (Nat.cast_le.mpr (Nat.sub_le n r))).contDiffAt
            (isOpen_Ioo.mem_nhds hy))
          (fun _ ↦ (hcd2.of_le (Nat.cast_le.mpr (Nat.sub_le n r))).contDiffAt
            (isOpen_Ioo.mem_nhds hy))
          (fun hne ↦ absurd ha_eq hne) (fun hne ↦ absurd ha_eq hne)
          (fun hne ↦ absurd ha_eq hne) (fun hne ↦ absurd ha_eq hne)
      · have hcd1 := (by simpa [ha_eq] using hh_cd :
          ContDiffOn ℝ n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h) (Ioo 0 T))
        have hcd2 := (by simpa [ha_eq] using h₀_cd :
          ContDiffOn ℝ n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h₀) (Ioo 0 T))
        exact rlInitTrace_sub
          (fun h ↦ absurd h ha_eq) (fun h ↦ absurd h ha_eq)
          (fun _ ↦ by
            filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
            exact riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn
              (sub_pos.mpr (lt_of_le_of_ne hhi ha_eq)) hh_int hh_cont (Ioo_subset_Ioc_self hz))
          (fun _ ↦ by
            filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
            exact riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn
              (sub_pos.mpr (lt_of_le_of_ne hhi ha_eq)) h₀_int h₀_cont (Ioo_subset_Ioc_self hz))
          (fun _ ↦ (hcd1.of_le (Nat.cast_le.mpr (Nat.sub_le n r))).contDiffAt
            (isOpen_Ioo.mem_nhds hy))
          (fun _ ↦ (hcd2.of_le (Nat.cast_le.mpr (Nat.sub_le n r))).contDiffAt
            (isOpen_Ioo.mem_nhds hy))
    refine Tendsto.congr' hev.symm ?_
    simpa only [sub_self] using (hh_init r hr).sub (h₀_init r hr)
  have hu_eq : ∀ y ∈ Ioo 0 T,
      rlDeriv n a u y = ∫ t in (0 : ℝ)..y, («ω» * felKernel b c ρ x ζ t) * u (y - t) := by
    intro y hy
    have hsub_rl : rlDeriv n a u y = rlDeriv n a h y - rlDeriv n a h₀ y := by
      by_cases ha_eq : a = (n : ℝ)
      · have hcd1 := (by simpa [ha_eq] using hh_cd : ContDiffOn ℝ n h (Ioo 0 T))
        have hcd2 := (by simpa [ha_eq] using h₀_cd : ContDiffOn ℝ n h₀ (Ioo 0 T))
        exact rlDeriv_sub
          (fun _ ↦ hcd1.contDiffAt (isOpen_Ioo.mem_nhds hy))
          (fun _ ↦ hcd2.contDiffAt (isOpen_Ioo.mem_nhds hy))
          (fun hne ↦ absurd ha_eq hne) (fun hne ↦ absurd ha_eq hne)
          (fun hne ↦ absurd ha_eq hne) (fun hne ↦ absurd ha_eq hne)
      · have hcd1 := (by simpa [ha_eq] using hh_cd :
          ContDiffOn ℝ n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h) (Ioo 0 T))
        have hcd2 := (by simpa [ha_eq] using h₀_cd :
          ContDiffOn ℝ n (MeasureTheory.riemannLiouvilleIntegral ((n : ℝ) - a) 0 h₀) (Ioo 0 T))
        exact rlDeriv_sub
          (fun h ↦ absurd h ha_eq) (fun h ↦ absurd h ha_eq)
          (fun _ ↦ by
            filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
            exact riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn
              (sub_pos.mpr (lt_of_le_of_ne hhi ha_eq)) hh_int hh_cont (Ioo_subset_Ioc_self hz))
          (fun _ ↦ by
            filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
            exact riemannLiouvilleIntegrable_of_integrableOn_of_continuousOn
              (sub_pos.mpr (lt_of_le_of_ne hhi ha_eq)) h₀_int h₀_cont (Ioo_subset_Ioc_self hz))
          (fun _ ↦ hcd1.contDiffAt (isOpen_Ioo.mem_nhds hy))
          (fun _ ↦ hcd2.contDiffAt (isOpen_Ioo.mem_nhds hy))
    rw [hsub_rl, hh_eq y hy, h₀_eq y hy]
    rcases eq_or_ne «ω» 0 with rfl | hω
    · simp only [zero_mul, sub_self, intervalIntegral.integral_zero]
    · have hint_conv : ∀ {f : ℝ → ℂ}, IntegrableOn f (Ioo 0 T) → ContinuousOn f (Ioc 0 T) →
          IntervalIntegrable (fun t : ℝ ↦ felKernel b c ρ x ζ t * f (y - t)) volume 0 y := by
        intro f hf_int hf_cont
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le]
        have hhalf : 0 < y / 2 := half_pos hy.1
        have hsub_cc : Icc (y / 2) y ⊆ Ioc 0 T := fun s hs ↦
          ⟨lt_of_lt_of_le hhalf hs.1, hs.2.trans hy.2.le⟩
        obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf_cont.mono hsub_cc)
        have hM_f0 : 0 ≤ M_f := (norm_nonneg (f y)).trans (hM_f y ⟨by linarith, le_rfl⟩)
        let C_k : ℝ := max ((y / 2) ^ (b.re - 1)) (y ^ (b.re - 1))
        have hC_k0 : 0 ≤ C_k := (Real.rpow_pos_of_pos hy.1 _).le.trans (le_max_right _ _)
        have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ felKernel b c ρ x ζ t * f (y - t))
            (volume.restrict (Ioo 0 y)) :=
          (((continuousOn_felKernel_Ioi b hc hρ hx ζ).mono Ioo_subset_Ioi_self).mul
            (hf_cont.comp (continuousOn_const.sub continuousOn_id)
              fun t (ht : t ∈ Ioo 0 y) ↦
                ⟨sub_pos.mpr ht.2, by dsimp; linarith [ht.1, hy.2]⟩)).aestronglyMeasurable
            measurableSet_Ioo
        have hdom1 : IntegrableOn (fun t : ℝ ↦ (M_ker * M_f) * t ^ (b.re - 1)) (Ioo 0 y) :=
          ((integrableOn_rpow_Ioo (by linarith : -1 < b.re - 1) hT).mono_set
            (Ioo_subset_Ioo_right hy.2.le)).const_mul _
        have hdom2 : IntegrableOn (fun t : ℝ ↦ (M_ker * C_k) * ‖f (y - t)‖) (Ioo 0 y) := by
          have hf_sub : IntegrableOn (fun t : ℝ ↦ f (y - t)) (Ioo 0 y) := by
            rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le]
            have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hy.1.le).mpr
              (hf_int.mono_set (Ioo_subset_Ioo_right hy.2.le))
            simpa [sub_self] using (h.comp_sub_left y).symm
          exact hf_sub.norm.const_mul _
        refine (hdom1.add hdom2).mono' hmeas ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        rw [norm_mul, Pi.add_apply]
        have hk1 := hM_ker t ⟨ht.1, ht.2.le.trans hy.2.le⟩
        rcases le_total t (y / 2) with ht_lo | ht_hi
        · have hf1 := hM_f (y - t) ⟨by linarith, by linarith [ht.1]⟩
          have h1 : ‖felKernel b c ρ x ζ t‖ * ‖f (y - t)‖ ≤ (M_ker * M_f) * t ^ (b.re - 1) := by
            calc ‖felKernel b c ρ x ζ t‖ * ‖f (y - t)‖
                ≤ (M_ker * t ^ (b.re - 1)) * M_f :=
                  mul_le_mul hk1 hf1 (norm_nonneg _)
                    (mul_nonneg hM_ker0 (Real.rpow_nonneg ht.1.le _))
              _ = (M_ker * M_f) * t ^ (b.re - 1) := by ring
          have h2 : 0 ≤ (M_ker * C_k) * ‖f (y - t)‖ :=
            mul_nonneg (mul_nonneg hM_ker0 hC_k0) (norm_nonneg _)
          linarith
        · have hk2 : t ^ (b.re - 1) ≤ C_k := (le_total 0 (b.re - 1)).elim
            (fun hp ↦ (Real.rpow_le_rpow ht.1.le ht.2.le hp).trans (le_max_right _ _))
            (fun hp ↦ (Real.rpow_le_rpow_of_nonpos hhalf ht_hi hp).trans (le_max_left _ _))
          have h2 : ‖felKernel b c ρ x ζ t‖ * ‖f (y - t)‖ ≤ (M_ker * C_k) * ‖f (y - t)‖ :=
            mul_le_mul_of_nonneg_right
              (hk1.trans (mul_le_mul_of_nonneg_left hk2 hM_ker0)) (norm_nonneg _)
          have h1 : 0 ≤ (M_ker * M_f) * t ^ (b.re - 1) :=
            mul_nonneg (mul_nonneg hM_ker0 hM_f0) (Real.rpow_nonneg ht.1.le _)
          linarith
      have hsub_int : ∫ t in (0 : ℝ)..y, («ω» * felKernel b c ρ x ζ t) * u (y - t) =
          «ω» * (∫ t in (0 : ℝ)..y, felKernel b c ρ x ζ t * h (y - t)) -
            «ω» * (∫ t in (0 : ℝ)..y, felKernel b c ρ x ζ t * h₀ (y - t)) := by
        have hrew : ∀ t : ℝ, («ω» * felKernel b c ρ x ζ t) * u (y - t) =
            «ω» * (felKernel b c ρ x ζ t * h (y - t) - felKernel b c ρ x ζ t * h₀ (y - t)) :=
          fun t ↦ by dsimp only [u]; simp only [Pi.sub_apply]; ring
        simp_rw [hrew]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (hint_conv hh_int hh_cont) (hint_conv h₀_int h₀_cont),
          mul_sub]
      rw [hsub_int]
      ring
  have hK_meas : AEStronglyMeasurable (fun t : ℝ ↦ «ω» * felKernel b c ρ x ζ t)
      (volume.restrict (Ioo 0 T)) :=
    (continuousOn_const.mul ((continuousOn_felKernel_Ioi b hc hρ hx ζ).mono
      Ioo_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioo
  have hK_le : ∀ t ∈ Ioo 0 T, ‖«ω» * felKernel b c ρ x ζ t‖ ≤ (‖«ω»‖ * M_ker) * t ^ (b.re - 1) :=
    fun t ht ↦ by
      rw [norm_mul]
      calc ‖«ω»‖ * ‖felKernel b c ρ x ζ t‖
          ≤ ‖«ω»‖ * (M_ker * t ^ (b.re - 1)) :=
            mul_le_mul_of_nonneg_left (hM_ker t (Ioo_subset_Ioc_self ht)) (norm_nonneg _)
        _ = (‖«ω»‖ * M_ker) * t ^ (b.re - 1) := by ring
  exact sub_eq_zero.mp (eq_zero_of_rlDeriv_eq_conv hn hlo hhi hT hb (by positivity) hK_meas hK_le
    (hh_int.sub h₀_int) (hh_cont.sub h₀_cont) hu_cd
    (fun r hr ↦ hu_init r (Finset.mem_Icc.mpr hr)) hu_eq μ hμ)

end Papers.arxiv_2411_00014

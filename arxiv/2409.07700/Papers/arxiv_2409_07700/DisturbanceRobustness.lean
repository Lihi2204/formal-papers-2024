module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. J. van Wijk, Samuel Coogan, Tamas
   G. Molnar, Manoranjan Majji, Kerianne L. Hobbs, "Disturbance-Robust Backup Control Barrier
   Functions: Safety Under Uncertain Dynamics", arXiv:2409.07700 (v1),
   https://arxiv.org/abs/2409.07700v1, DOI: https://doi.org/10.1109/LCSYS.2024.3514998. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07700.Defs
public import Papers.arxiv_2409_07700.Preliminaries
public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.Contraction

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Disturbance-Robust Backup Control Barrier Functions

Formalization of Section IV (`sections/04_DisturbanceRobustness.tex`) of `arXiv:2409.07700v1`:
basic inclusions among $\mathcal{C}_{\mathrm{S}}$, $\mathcal{C}_{\mathrm{D}}$,
$\mathcal{C}_{\mathrm{BI}}$, and $\mathcal{C}_{\mathrm{I}}$,
inclusion $\mathcal{C}_{\mathrm{I}} \subseteq \mathcal{C}_{\mathrm{D}}$, Grönwall and
contraction flow-deviation bounds, forward and controlled invariance of
$\mathcal{C}_{\mathrm{D}}$, main
disturbance-robust safety theorem, disturbed discretization safety,
and `(DR-bCBF-QP)` feasibility, unique minimizer existence, and backup fallback.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2409_07700

/-! ## 1. Basic Set Inclusions -/

/-- Containment $\mathcal{C}_{\mathrm{D}} \subseteq \mathcal{C}_{\mathrm{S}}$ for a specified
disturbed backup flow satisfying $\phi^d_{\mathrm{b}}(0, x) = x$ and `0 ≤ T`. -/
theorem disturbedBackupSetOf_subset_superlevelSet {E : Type*} {X : Set E} {h h_b : E → ℝ}
    {T : ℝ} {φ_d : ℝ → E → E} (h0 : ∀ x ∈ X, φ_d 0 x = x) (hT : 0 ≤ T) :
    disturbedBackupSetOf X h h_b T φ_d ⊆ superlevelSet X h := fun x hx ↦ by
  rw [mem_disturbedBackupSetOf_iff] at hx
  exact ⟨hx.1, by rw [← h0 x hx.1]; exact hx.2.1 0 ⟨le_rfl, hT⟩⟩

/-- Containment $\mathcal{C}_{\mathrm{D}} \subseteq \mathcal{C}_{\mathrm{S}}$ for the uniform
disturbed backup set when nominal piecewise ODE solutions exist. -/
theorem robustDisturbedBackupSet_subset_superlevelSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X : Set E} {h h_b : E → ℝ} {T ξ : ℝ} {f_cl : E → E}
    (hT : 0 ≤ T) (hξ : 0 ≤ ξ)
    (hex : ∀ x ∈ X, ∃ γ, IsPiecewiseODESolOn f_cl (fun _ ↦ 0) X x 0 T γ) :
    robustDisturbedBackupSet X h h_b T ξ f_cl ⊆ superlevelSet X h := fun x hx ↦ by
  rw [mem_robustDisturbedBackupSet_iff] at hx; obtain ⟨γ, hγ⟩ := hex x hx.1
  have h0 := (hx.2 (fun _ ↦ 0) (isPiecewiseContinuousVec_const 0)
    (fun _ ↦ by simpa only [norm_zero] using hξ) γ hγ).1 0 ⟨le_rfl, hT⟩
  rw [hγ.2.1] at h0; exact ⟨hx.1, h0⟩

/-- Containment $\mathcal{C}_{\mathrm{I}} \subseteq \mathcal{C}_{\mathrm{BI}}$ under nonnegative
tightening margins `0 ≤ ε τ` (`τ ∈ Icc 0 T`) and `0 ≤ ε_b`. -/
theorem tightenedBackupSet_subset_nominalBackupSet {E : Type*} {X : Set E} {h h_b : E → ℝ}
    {T : ℝ} {φ_n : ℝ → E → E} {ε : ℝ → ℝ} {ε_b : ℝ}
    (hε : ∀ τ ∈ Icc 0 T, 0 ≤ ε τ) (hε_b : 0 ≤ ε_b) :
    tightenedBackupSet X h h_b T φ_n ε ε_b ⊆ nominalBackupSet X h h_b T φ_n := fun x hx ↦ by
  rw [mem_tightenedBackupSet_iff] at hx; rw [mem_nominalBackupSet_iff]
  exact ⟨hx.1, fun τ hτ ↦ (hε τ hτ).trans (hx.2.1 τ hτ), hε_b.trans hx.2.2⟩

/-- Containment $\mathcal{C}_{\mathrm{I}} \subseteq \mathcal{C}_{\mathrm{S}}$ when
$\phi^n_{\mathrm{b}}(0, x) = x$, `0 ≤ T`, and `0 ≤ ε 0`. -/
theorem tightenedBackupSet_subset_superlevelSet {E : Type*} {X : Set E} {h h_b : E → ℝ}
    {T : ℝ} {φ_n : ℝ → E → E} {ε : ℝ → ℝ} {ε_b : ℝ}
    (h0 : ∀ x ∈ X, φ_n 0 x = x) (hT : 0 ≤ T) (hε0 : 0 ≤ ε 0) :
    tightenedBackupSet X h h_b T φ_n ε ε_b ⊆ superlevelSet X h := fun x hx ↦ by
  rw [mem_tightenedBackupSet_iff] at hx
  exact ⟨hx.1, by rw [← h0 x hx.1]; exact hε0.trans (hx.2.1 0 ⟨le_rfl, hT⟩)⟩

/-! ## 2. Tightened Set Inclusion -/

private lemma lipschitzOn_sub_le {E : Type*} [NormedAddCommGroup E] {C_S : Set E} {φ : E → ℝ}
    {L : ℝ≥0} (hL : LipschitzOnWith L φ C_S) {u v : E} (hu : u ∈ C_S) (hv : v ∈ C_S)
    {δ : ℝ} (huv : ‖u - v‖ ≤ δ) : φ u - φ v ≤ (L : ℝ) * δ := by
  have hdist := hL.dist_le_mul u hu v hv; rw [Real.dist_eq, dist_eq_norm] at hdist
  exact (le_abs_self _).trans (hdist.trans (mul_le_mul_of_nonneg_left huv L.coe_nonneg))

/-- **Tightened-to-Disturbed Set Inclusion**: if `h` and `h_b` are
Lipschitz on `C_S` with constants `L_h`, `L_hb`, the nominal and disturbed trajectories stay in
`C_S` with deviation `‖φ_n τ x - φ_d τ x‖ ≤ δ_max τ`, and `L_h * δ_max τ ≤ ε τ` and
`L_hb * δ_max T ≤ ε_b`, then $\mathcal{C}_{\mathrm{I}} \cap \mathcal{C}_{\mathrm{S}} \subseteq
\mathcal{C}_{\mathrm{D}}$. -/
theorem tightenedBackupSet_inter_subset_disturbedBackupSetOf {E : Type*} [NormedAddCommGroup E]
    {X C_S : Set E} {h h_b : E → ℝ} {L_h L_hb : ℝ≥0} {T : ℝ} {φ_n φ_d : ℝ → E → E}
    {δ_max ε : ℝ → ℝ} {ε_b : ℝ} (hT : 0 ≤ T)
    (hh_lip : LipschitzOnWith L_h h C_S) (hhb_lip : LipschitzOnWith L_hb h_b C_S)
    (hφ_mem : ∀ x ∈ C_S, ∀ τ ∈ Icc 0 T, φ_n τ x ∈ C_S ∧ φ_d τ x ∈ C_S)
    (hdev : ∀ x ∈ C_S, ∀ τ ∈ Icc 0 T, ‖φ_n τ x - φ_d τ x‖ ≤ δ_max τ)
    (hε : ∀ τ ∈ Icc 0 T, (L_h : ℝ) * δ_max τ ≤ ε τ) (hε_b : (L_hb : ℝ) * δ_max T ≤ ε_b) :
    tightenedBackupSet X h h_b T φ_n ε ε_b ∩ C_S ⊆ disturbedBackupSetOf X h h_b T φ_d := by
  rintro x ⟨hxI, hxS⟩; rw [mem_tightenedBackupSet_iff] at hxI; rw [mem_disturbedBackupSetOf_iff]
  refine ⟨hxI.1, fun τ hτ ↦ ?_, ?_⟩
  · have hdiff := lipschitzOn_sub_le hh_lip (hφ_mem x hxS τ hτ).1 (hφ_mem x hxS τ hτ).2
      (hdev x hxS τ hτ); linarith [hxI.2.1 τ hτ, hε τ hτ]
  · have hdiff := lipschitzOn_sub_le hhb_lip (hφ_mem x hxS T ⟨hT, le_rfl⟩).1
      (hφ_mem x hxS T ⟨hT, le_rfl⟩).2 (hdev x hxS T ⟨hT, le_rfl⟩); linarith [hxI.2.2, hε_b]

/-- **Tightened-to-Disturbed Set Inclusion on `X ⊆ C_S`**: when
`X ⊆ C_S`, $\mathcal{C}_{\mathrm{I}} \subseteq \mathcal{C}_{\mathrm{D}}$. -/
theorem tightenedBackupSet_subset_disturbedBackupSetOf {E : Type*} [NormedAddCommGroup E]
    {X C_S : Set E} {h h_b : E → ℝ} {L_h L_hb : ℝ≥0} {T : ℝ} {φ_n φ_d : ℝ → E → E}
    {δ_max ε : ℝ → ℝ} {ε_b : ℝ} (hT : 0 ≤ T) (hX_sub : X ⊆ C_S)
    (hh_lip : LipschitzOnWith L_h h C_S) (hhb_lip : LipschitzOnWith L_hb h_b C_S)
    (hφ_mem : ∀ x ∈ C_S, ∀ τ ∈ Icc 0 T, φ_n τ x ∈ C_S ∧ φ_d τ x ∈ C_S)
    (hdev : ∀ x ∈ C_S, ∀ τ ∈ Icc 0 T, ‖φ_n τ x - φ_d τ x‖ ≤ δ_max τ)
    (hε : ∀ τ ∈ Icc 0 T, (L_h : ℝ) * δ_max τ ≤ ε τ) (hε_b : (L_hb : ℝ) * δ_max T ≤ ε_b) :
    tightenedBackupSet X h h_b T φ_n ε ε_b ⊆ disturbedBackupSetOf X h h_b T φ_d := fun _ hx ↦
  tightenedBackupSet_inter_subset_disturbedBackupSetOf hT hh_lip hhb_lip hφ_mem hdev hε hε_b
    ⟨hx, hX_sub (mem_tightenedBackupSet_iff.mp hx).1⟩

/-- **Uniform Tightened-to-Robust-Disturbed Set Inclusion**:
when every admissible piecewise ODE solution `γ` of `f_cl + d` (`‖d t‖ ≤ ξ`) stays within
`δ_max τ` of `φ_n τ x`, $\mathcal{C}_{\mathrm{I}}$ is contained in the worst-case disturbed backup
set `robustDisturbedBackupSet X h h_b T ξ f_cl`. -/
theorem tightenedBackupSet_subset_robustDisturbedBackupSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {X C_S : Set E} {h h_b : E → ℝ} {L_h L_hb : ℝ≥0} {T ξ : ℝ}
    {f_cl : E → E} {φ_n : ℝ → E → E} {δ_max ε : ℝ → ℝ} {ε_b : ℝ}
    (hT : 0 ≤ T) (hX_sub : X ⊆ C_S)
    (hh_lip : LipschitzOnWith L_h h C_S) (hhb_lip : LipschitzOnWith L_hb h_b C_S)
    (hφ_mem : ∀ x ∈ C_S, ∀ τ ∈ Icc 0 T, φ_n τ x ∈ C_S)
    (hdev : ∀ x ∈ C_S, ∀ d : ℝ → E, IsPiecewiseContinuousVec d → (∀ t, ‖d t‖ ≤ ξ) →
      ∀ γ : ℝ → E, IsPiecewiseODESolOn f_cl d X x 0 T γ →
        ∀ τ ∈ Icc 0 T, γ τ ∈ C_S ∧ ‖φ_n τ x - γ τ‖ ≤ δ_max τ)
    (hε : ∀ τ ∈ Icc 0 T, (L_h : ℝ) * δ_max τ ≤ ε τ) (hε_b : (L_hb : ℝ) * δ_max T ≤ ε_b) :
    tightenedBackupSet X h h_b T φ_n ε ε_b ⊆ robustDisturbedBackupSet X h h_b T ξ f_cl := by
  intro x hx; have hxI := mem_tightenedBackupSet_iff.mp hx; have hxS : x ∈ C_S := hX_sub hxI.1
  rw [mem_robustDisturbedBackupSet_iff]
  refine ⟨hxI.1, fun d hd hd_bd γ hγ ↦ ⟨fun τ hτ ↦ ?_, ?_⟩⟩
  · obtain ⟨hγC, hγ_dev⟩ := hdev x hxS d hd hd_bd γ hγ τ hτ
    linarith [lipschitzOn_sub_le hh_lip (hφ_mem x hxS τ hτ) hγC hγ_dev, hxI.2.1 τ hτ, hε τ hτ]
  · obtain ⟨hγC, hγ_dev⟩ := hdev x hxS d hd hd_bd γ hγ T ⟨hT, le_rfl⟩
    linarith [lipschitzOn_sub_le hhb_lip (hφ_mem x hxS T ⟨hT, le_rfl⟩) hγC hγ_dev, hxI.2.2, hε_b]

/-! ## 3. Grönwall and Contraction Flow Bounds -/

private lemma piecewise_traj_bound_ind {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f_cl : E → E} {ξ : ℝ} {d : ℝ → E} {B : ℝ → ℝ → ℝ}
    (hB_add : ∀ δ u v, B (B δ u) v ≤ B δ (u + v))
    (hbase : ∀ {a b δ : ℝ}, a ≤ b → ∀ {φ_n φ_d : ℝ → E},
      ContinuousOn φ_n (Icc a b) → ContinuousOn φ_d (Icc a b) →
      (∀ t ∈ Icc a b, φ_n t ∈ C) → (∀ t ∈ Icc a b, φ_d t ∈ C) → ‖φ_n a - φ_d a‖ ≤ δ →
      (∀ t ∈ Ioo a b, HasDerivAt φ_n (f_cl (φ_n t)) t) →
      (∀ t ∈ Ioo a b, HasDerivAt φ_d (f_cl (φ_d t) + d t) t) →
      (∀ t ∈ Ioo a b, ‖d t‖ ≤ ξ) → ∀ t ∈ Icc a b, ‖φ_n t - φ_d t‖ ≤ B δ (t - a)) :
    ∀ (n : ℕ) {a b δ : ℝ}, a ≤ b → ∀ {φ_n φ_d : ℝ → E},
      ContinuousOn φ_n (Icc a b) → ContinuousOn φ_d (Icc a b) →
      (∀ t ∈ Icc a b, φ_n t ∈ C) → (∀ t ∈ Icc a b, φ_d t ∈ C) → ‖φ_n a - φ_d a‖ ≤ δ →
      ∀ s : Finset ℝ, (s.filter (· ∈ Ioo a b)).card ≤ n →
      (∀ t ∈ Ioo a b, t ∉ s → HasDerivAt φ_n (f_cl (φ_n t)) t) →
      (∀ t ∈ Ioo a b, t ∉ s → HasDerivAt φ_d (f_cl (φ_d t) + d t) t) →
      (∀ t ∈ Ioo a b, ‖d t‖ ≤ ξ) → ∀ t ∈ Icc a b, ‖φ_n t - φ_d t‖ ≤ B δ (t - a) := by
  classical
  intro n; induction n with
  | zero =>
    intro a b δ hab φ_n φ_d hnc hdc hnC hdC hinit s hs hdn hdd hd_bd
    have hno : ∀ t ∈ Ioo a b, t ∉ s := fun t ht hts ↦
      (Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨hts, ht⟩⟩).not_ge hs
    exact hbase hab hnc hdc hnC hdC hinit (fun t ht ↦ hdn t ht (hno t ht))
      (fun t ht ↦ hdd t ht (hno t ht)) hd_bd
  | succ n ih =>
    intro a b δ hab φ_n φ_d hnc hdc hnC hdC hinit s hs hdn hdd hd_bd t ht
    by_cases hemp : (s.filter (· ∈ Ioo a b)).Nonempty
    · obtain ⟨c, hc⟩ := hemp; have hmem_f := hc; rw [Finset.mem_filter] at hc
      have hsub_ih : ∀ {u w δ' : ℝ}, a ≤ u → u ≤ w → w ≤ b → (w ≤ c ∨ c ≤ u) →
          ‖φ_n u - φ_d u‖ ≤ δ' → ∀ r ∈ Icc u w, ‖φ_n r - φ_d r‖ ≤ B δ' (r - u) := by
        intro u w δ' hau huw hwb hor hinit'
        have hcard : (s.filter (· ∈ Ioo u w)).card ≤ n := by
          have h1 := Finset.card_le_card (s := s.filter (· ∈ Ioo u w))
            (t := (s.filter (· ∈ Ioo a b)).erase c) fun r hr ↦ by
              rw [Finset.mem_filter] at hr
              exact Finset.mem_erase.mpr ⟨hor.elim (fun hwc ↦ (hr.2.2.trans_le hwc).ne)
                (fun hcu ↦ (hcu.trans_lt hr.2.1).ne'),
                Finset.mem_filter.mpr ⟨hr.1, hau.trans_lt hr.2.1, hr.2.2.trans_le hwb⟩⟩
          rw [Finset.card_erase_of_mem hmem_f] at h1; omega
        exact ih huw (hnc.mono (Icc_subset_Icc hau hwb)) (hdc.mono (Icc_subset_Icc hau hwb))
          (fun r hr ↦ hnC r ⟨hau.trans hr.1, hr.2.trans hwb⟩)
          (fun r hr ↦ hdC r ⟨hau.trans hr.1, hr.2.trans hwb⟩) hinit' s hcard
          (fun r hr hrs ↦ hdn r ⟨hau.trans_lt hr.1, hr.2.trans_le hwb⟩ hrs)
          (fun r hr hrs ↦ hdd r ⟨hau.trans_lt hr.1, hr.2.trans_le hwb⟩ hrs)
          (fun r hr ↦ hd_bd r ⟨hau.trans_lt hr.1, hr.2.trans_le hwb⟩)
      have hleft := hsub_ih le_rfl hc.2.1.le hc.2.2.le (Or.inl le_rfl) hinit
      rcases le_total t c with htc | hct
      · exact hleft t ⟨ht.1, htc⟩
      · exact (hsub_ih hc.2.1.le hc.2.2.le le_rfl (Or.inr le_rfl) (hleft c ⟨hc.2.1.le, le_rfl⟩) t
          ⟨hct, ht.2⟩).trans ((by ring : (c - a) + (t - c) = t - a) ▸ hB_add δ (c - a) (t - c))
    · exact ih hab hnc hdc hnC hdC hinit s
        (by rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp) hdn hdd hd_bd t ht

private lemma gronwallBound_add (δ L ξ u v : ℝ) :
    gronwallBound (gronwallBound δ L ξ u) L ξ v = gronwallBound δ L ξ (u + v) := by
  by_cases hL : L = 0
  · subst hL; simp only [gronwallBound_K0]; ring
  · simp only [gronwallBound_of_K_ne_0 hL, mul_add, Real.exp_add]; ring

private lemma gronwallBound_mono_delta {δ₁ δ₂ L ξ x : ℝ} (hδ : δ₁ ≤ δ₂) :
    gronwallBound δ₁ L ξ x ≤ gronwallBound δ₂ L ξ x := by
  by_cases hL : L = 0
  · subst hL; simp only [gronwallBound_K0]; linarith
  · simp only [gronwallBound_of_K_ne_0 hL]; gcongr

private lemma tendsto_right_approx {a b t : ℝ} (hat : a < t) (htb : t ≤ b) :
    ∃ ε : ℕ → ℝ, (∀ k, 0 < ε k) ∧ (∀ k, a + ε k < t) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun k ↦ a + ε k) atTop (𝓝[Icc a b] a) := by
  let ε : ℕ → ℝ := fun k ↦ (t - a) / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hε_lt : ∀ k, a + ε k < t := fun k ↦ by
    have : ε k < t - a := by
      dsimp [ε]; rw [div_lt_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
    linarith
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun k ↦ by dsimp only [Function.comp_def]; push_cast; ring
    simpa only [mul_zero] using (h1.const_mul (t - a)).congr fun k ↦ by dsimp [ε]; ring
  exact ⟨ε, hε_pos, hε_lt, hε_lim, tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa only [add_zero] using tendsto_const_nhds.add hε_lim)
    (Filter.Eventually.of_forall fun k ↦
      ⟨(lt_add_of_pos_right a (hε_pos k)).le, (hε_lt k).le.trans htb⟩)⟩

private lemma norm_sub_le_gronwallBound_of_no_breakpoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f_cl : E → E} {L_cl : ℝ≥0} (hf_lip : LipschitzWith L_cl f_cl)
    {ξ : ℝ} {d : ℝ → E} {a b δ : ℝ} (hab : a ≤ b)
    {φ_n φ_d : ℝ → E} (hφ_n_cont : ContinuousOn φ_n (Icc a b))
    (hφ_d_cont : ContinuousOn φ_d (Icc a b)) (hinit : ‖φ_n a - φ_d a‖ ≤ δ)
    (hderiv_n : ∀ t ∈ Ioo a b, HasDerivAt φ_n (f_cl (φ_n t)) t)
    (hderiv_d : ∀ t ∈ Ioo a b, HasDerivAt φ_d (f_cl (φ_d t) + d t) t)
    (hd_bd : ∀ t ∈ Ioo a b, ‖d t‖ ≤ ξ) :
    ∀ t ∈ Icc a b, ‖φ_n t - φ_d t‖ ≤ gronwallBound δ (L_cl : ℝ) ξ (t - a) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · simpa only [sub_self, gronwallBound_x0] using hinit
  · obtain ⟨ε, hε_pos, hε_lt, hε_lim, hlim_a⟩ := tendsto_right_approx hat ht.2
    have hstep : ∀ k, ‖φ_n t - φ_d t‖ ≤
        gronwallBound ‖φ_n (a + ε k) - φ_d (a + ε k)‖ (L_cl : ℝ) ξ (t - (a + ε k)) := fun k ↦ by
      have hsub_Ioo : Ico (a + ε k) t ⊆ Ioo a b := fun r hr ↦
        ⟨(lt_add_of_pos_right a (hε_pos k)).trans_le hr.1, hr.2.trans_le ht.2⟩
      exact norm_le_gronwallBound_of_norm_deriv_right_le
        ((hφ_n_cont.sub hφ_d_cont).mono fun r hr ↦
          ⟨(lt_add_of_pos_right a (hε_pos k)).le.trans hr.1, hr.2.trans ht.2⟩)
        (fun r hr ↦ ((hderiv_n r (hsub_Ioo hr)).sub (hderiv_d r (hsub_Ioo hr))).hasDerivWithinAt)
        le_rfl (fun r hr ↦ by
          have hlip_r : ‖f_cl (φ_n r) - f_cl (φ_d r)‖ ≤ (L_cl : ℝ) * ‖φ_n r - φ_d r‖ := by
            simpa only [dist_eq_norm] using hf_lip.dist_le_mul (φ_n r) (φ_d r)
          have hsub_r : ‖f_cl (φ_n r) - (f_cl (φ_d r) + d r)‖ ≤
              ‖f_cl (φ_n r) - f_cl (φ_d r)‖ + ‖d r‖ :=
            (by abel : f_cl (φ_n r) - (f_cl (φ_d r) + d r) =
              (f_cl (φ_n r) - f_cl (φ_d r)) - d r) ▸ norm_sub_le _ _
          dsimp only [Pi.sub_apply]; linarith [hd_bd r (hsub_Ioo hr)])
        t ⟨(hε_lt k).le, le_rfl⟩
    have hlim_norm := (((hφ_n_cont.sub hφ_d_cont) a ⟨le_rfl, hab⟩).norm).tendsto.comp hlim_a
    have hlim_x : Tendsto (fun k ↦ t - (a + ε k)) atTop (𝓝 (t - a)) :=
      tendsto_const_nhds.sub (by simpa only [add_zero] using tendsto_const_nhds.add hε_lim)
    have hlim_rhs : Tendsto
        (fun k ↦ gronwallBound ‖φ_n (a + ε k) - φ_d (a + ε k)‖ (L_cl : ℝ) ξ (t - (a + ε k)))
        atTop (𝓝 (gronwallBound ‖φ_n a - φ_d a‖ (L_cl : ℝ) ξ (t - a))) := by
      by_cases hL : (L_cl : ℝ) = 0
      · simp only [gronwallBound_K0, hL]; exact hlim_norm.add (tendsto_const_nhds.mul hlim_x)
      · simp only [gronwallBound_of_K_ne_0 hL]
        have he : Tendsto (fun k ↦ Real.exp ((L_cl : ℝ) * (t - (a + ε k)))) atTop
            (𝓝 (Real.exp ((L_cl : ℝ) * (t - a)))) :=
          Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hlim_x)
        exact (hlim_norm.mul he).add (tendsto_const_nhds.mul (he.sub tendsto_const_nhds))
    exact (le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
      (Filter.Eventually.of_forall hstep)).trans (gronwallBound_mono_delta hinit)

private lemma piecewise_traj_bound_sol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f_cl : E → E} {ξ T : ℝ} {d : ℝ → E} {B : ℝ → ℝ → ℝ}
    (hB_add : ∀ δ u v, B (B δ u) v ≤ B δ (u + v))
    (hbase : ∀ {a b δ : ℝ}, a ≤ b → ∀ {φ_n φ_d : ℝ → E},
      ContinuousOn φ_n (Icc a b) → ContinuousOn φ_d (Icc a b) →
      (∀ t ∈ Icc a b, φ_n t ∈ C) → (∀ t ∈ Icc a b, φ_d t ∈ C) → ‖φ_n a - φ_d a‖ ≤ δ →
      (∀ t ∈ Ioo a b, HasDerivAt φ_n (f_cl (φ_n t)) t) →
      (∀ t ∈ Ioo a b, HasDerivAt φ_d (f_cl (φ_d t) + d t) t) →
      (∀ t ∈ Ioo a b, ‖d t‖ ≤ ξ) → ∀ t ∈ Icc a b, ‖φ_n t - φ_d t‖ ≤ B δ (t - a))
    (hd_bd : ∀ t ∈ Icc 0 T, ‖d t‖ ≤ ξ) {X : Set E} {x : E} {φ_n φ_d : ℝ → E}
    (hφ_n : IsPiecewiseODESolOn f_cl (fun _ ↦ 0) X x 0 T φ_n)
    (hφ_d : IsPiecewiseODESolOn f_cl d X x 0 T φ_d)
    (hφ_nC : ∀ t ∈ Icc 0 T, φ_n t ∈ C) (hφ_dC : ∀ t ∈ Icc 0 T, φ_d t ∈ C) :
    ∀ τ ∈ Icc 0 T, ‖φ_n τ - φ_d τ‖ ≤ B 0 τ := by
  classical
  rcases hφ_n with ⟨hT, hn0, hnc, _, sn, hdn⟩; rcases hφ_d with ⟨_, hd0, hdc, _, sd, hdd⟩
  intro τ hτ
  simpa only [sub_zero] using piecewise_traj_bound_ind hB_add hbase
    ((sn ∪ sd).filter (· ∈ Ioo 0 T)).card hT hnc hdc hφ_nC hφ_dC
    (by rw [hn0, hd0, sub_self, norm_zero] : ‖φ_n 0 - φ_d 0‖ ≤ 0) (sn ∪ sd) le_rfl
    (fun t ht hts ↦ by
      have h1 := hdn t ht fun hm ↦ hts (Finset.mem_union_left _ hm); rwa [add_zero] at h1)
    (fun t ht hts ↦ hdd t ht fun hm ↦ hts (Finset.mem_union_right _ hm))
    (fun t ht ↦ hd_bd t (Ioo_subset_Icc_self ht)) τ hτ

/-- **Grönwall Flow Deviation Bound (Khalil 2002 Theorem 2.5)**: for globally
Lipschitz `f_cl` with constant `L_cl : ℝ≥0` and bounded disturbance `‖d t‖ ≤ ξ`, any nominal and
disturbed piecewise ODE trajectories `φ_n`, `φ_d` starting at `x` satisfy
`‖φ_n τ - φ_d τ‖ ≤ gronwallDeviationBound ξ (L_cl : ℝ) τ` for all `τ ∈ Icc 0 T`. -/
theorem norm_sub_le_gronwallDeviationBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f_cl : E → E} {L_cl : ℝ≥0} (hf_lip : LipschitzWith L_cl f_cl) {ξ T : ℝ} {d : ℝ → E}
    (hd_bd : ∀ t ∈ Icc 0 T, ‖d t‖ ≤ ξ) {X : Set E} {x : E} {φ_n φ_d : ℝ → E}
    (hφ_n : IsPiecewiseODESolOn f_cl (fun _ ↦ 0) X x 0 T φ_n)
    (hφ_d : IsPiecewiseODESolOn f_cl d X x 0 T φ_d) :
    ∀ τ ∈ Icc 0 T, ‖φ_n τ - φ_d τ‖ ≤ gronwallDeviationBound ξ (L_cl : ℝ) τ := fun τ hτ ↦ by
  have h := piecewise_traj_bound_sol (C := univ) (B := fun δ r ↦ gronwallBound δ (L_cl : ℝ) ξ r)
    (fun δ u v ↦ (gronwallBound_add δ (L_cl : ℝ) ξ u v).le)
    (fun {_ _ _} hab {_ _} h1 h2 _ _ hi d1 d2 db ↦
      norm_sub_le_gronwallBound_of_no_breakpoints hf_lip hab h1 h2 hi d1 d2 db)
    hd_bd hφ_n hφ_d (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) τ hτ
  rwa [← gronwallDeviationBound_eq_gronwallBound] at h

private lemma contrBound_add (δ c ξ u v : ℝ) :
    Real.exp (-c * v) * (Real.exp (-c * u) * δ + (ξ / c) * (1 - Real.exp (-c * u))) +
      (ξ / c) * (1 - Real.exp (-c * v)) =
      Real.exp (-c * (u + v)) * δ + (ξ / c) * (1 - Real.exp (-c * (u + v))) := by
  rw [show Real.exp (-c * (u + v)) = Real.exp (-c * v) * Real.exp (-c * u) by
    rw [show -c * (u + v) = -c * v + -c * u by ring, Real.exp_add]]; ring

private lemma norm_sub_le_contrBound_of_no_breakpoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {f_cl : E → E} {k_b ξ : ℝ} (hk : 0 < k_b)
    (hcon : ∀ u ∈ C, ∀ v ∈ C,
      NormedSpace.normTangentPos (u - v) (f_cl u - f_cl v) ≤ -k_b * ‖u - v‖)
    {d : ℝ → E} {a b δ : ℝ} (hab : a ≤ b) {φ_n φ_d : ℝ → E}
    (hφ_n_cont : ContinuousOn φ_n (Icc a b)) (hφ_d_cont : ContinuousOn φ_d (Icc a b))
    (hφ_nC : ∀ t ∈ Icc a b, φ_n t ∈ C) (hφ_dC : ∀ t ∈ Icc a b, φ_d t ∈ C)
    (hinit : ‖φ_n a - φ_d a‖ ≤ δ)
    (hderiv_n : ∀ t ∈ Ioo a b, HasDerivAt φ_n (f_cl (φ_n t)) t)
    (hderiv_d : ∀ t ∈ Ioo a b, HasDerivAt φ_d (f_cl (φ_d t) + d t) t)
    (hd_bd : ∀ t ∈ Ioo a b, ‖d t‖ ≤ ξ) :
    ∀ t ∈ Icc a b, ‖φ_n t - φ_d t‖ ≤
      Real.exp (-k_b * (t - a)) * δ + (ξ / k_b) * (1 - Real.exp (-k_b * (t - a))) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · simpa only [sub_self, mul_zero, Real.exp_zero, one_mul, add_zero] using hinit
  · obtain ⟨ε, hε_pos, hε_lt, hε_lim, hlim_a⟩ := tendsto_right_approx hat ht.2
    have hstep : ∀ k, ‖φ_n t - φ_d t‖ ≤
        Real.exp (-k_b * (t - (a + ε k))) * ‖φ_n (a + ε k) - φ_d (a + ε k)‖ +
          (ξ / k_b) * (1 - Real.exp (-k_b * (t - (a + ε k)))) := fun k ↦ by
      set t₀ : ℝ := a + ε k
      have ht₀_gt : a < t₀ := lt_add_of_pos_right a (hε_pos k)
      have ht₀_lt : t₀ < t := hε_lt k
      have hsub_Icc : Icc t₀ t ⊆ Icc a b := fun r hr ↦ ⟨ht₀_gt.le.trans hr.1, hr.2.trans ht.2⟩
      let G : ℝ → ℝ := fun s ↦ (‖φ_n s - φ_d s‖ - ξ / k_b) * Real.exp (k_b * (s - t₀))
      let G' : ℝ → ℝ := fun s ↦
        NormedSpace.normTangentPos (φ_n s - φ_d s) ((f_cl (φ_n s) - f_cl (φ_d s)) - d s) *
          Real.exp (k_b * (s - t₀)) +
        (‖φ_n s - φ_d s‖ - ξ / k_b) * (Real.exp (k_b * (s - t₀)) * (k_b * 1))
      have hG_cont : ContinuousOn G (Icc t₀ t) :=
        (((hφ_n_cont.sub hφ_d_cont).mono hsub_Icc).norm.sub continuousOn_const).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
      have hG_deriv : ∀ s ∈ Ico t₀ t, HasDerivWithinAt G (G' s) (Ici s) s := fun s hs ↦ by
        have hs_oo : s ∈ Ioo a b := ⟨ht₀_gt.trans_le hs.1, hs.2.trans_le ht.2⟩
        have hzn : HasDerivWithinAt (fun r ↦ φ_n r - φ_d r)
            ((f_cl (φ_n s) - f_cl (φ_d s)) - d s) (Ici s) s := by
          have h1 := ((hderiv_n s hs_oo).sub (hderiv_d s hs_oo)).hasDerivWithinAt (s := Ici s)
          rwa [show f_cl (φ_n s) - (f_cl (φ_d s) + d s) =
            (f_cl (φ_n s) - f_cl (φ_d s)) - d s by abel] at h1
        simpa only [G, G', Pi.mul_def, id_eq] using
          ((NormedSpace.hasDerivWithinAt_norm_of_hasDerivWithinAt hzn).sub_const (ξ / k_b)).mul
            (((hasDerivAt_id s).sub_const t₀).const_mul k_b).exp.hasDerivWithinAt
      have hG'_nonpos : ∀ s ∈ Ico t₀ t, G' s ≤ 0 := fun s hs ↦ by
        have hs_cc : s ∈ Icc a b := ⟨ht₀_gt.le.trans hs.1, hs.2.le.trans ht.2⟩
        have h1 := NormedSpace.normTangentPos_add_le (φ_n s - φ_d s)
          (f_cl (φ_n s) - f_cl (φ_d s)) (-d s); rw [← sub_eq_add_neg] at h1
        have h2 := hcon (φ_n s) (hφ_nC s hs_cc) (φ_d s) (hφ_dC s hs_cc)
        have h3 := NormedSpace.normTangentPos_le_norm (φ_n s - φ_d s) (-d s); rw [norm_neg] at h3
        have h4 := hd_bd s ⟨ht₀_gt.trans_le hs.1, hs.2.trans_le ht.2⟩
        have hexp_pos := Real.exp_pos (k_b * (s - t₀))
        have hk_mul : (ξ / k_b) * k_b = ξ := div_mul_cancel₀ ξ hk.ne'
        dsimp only [G']; nlinarith
      have hGt := le_gronwallBound_of_liminf_deriv_right_le (f' := G') hG_cont
        (fun s hs r hr ↦ (((hasDerivWithinAt_iff_tendsto_slope.mp (hG_deriv s hs)).mono_left
          (nhdsWithin_mono s (s := Ioi s) fun z (hz : s < z) ↦ ⟨hz.le, hz.ne'⟩)).eventually
          (gt_mem_nhds hr)).frequently)
        le_rfl (fun s hs ↦ by rw [zero_mul, zero_add]; exact hG'_nonpos s hs)
        t ⟨ht₀_lt.le, le_rfl⟩
      simp only [G, gronwallBound_K0, sub_self, mul_zero, Real.exp_zero, mul_one] at hGt
      have hmul := mul_le_mul_of_nonneg_left hGt (Real.exp_pos (-k_b * (t - t₀))).le
      have hexp : Real.exp (-k_b * (t - t₀)) * Real.exp (k_b * (t - t₀)) = 1 := by
        rw [← Real.exp_add]; simp
      linarith [show Real.exp (-k_b * (t - t₀)) * ((‖φ_n t - φ_d t‖ - ξ / k_b) *
        Real.exp (k_b * (t - t₀))) = ‖φ_n t - φ_d t‖ - ξ / k_b by
          linear_combination (‖φ_n t - φ_d t‖ - ξ / k_b) * hexp]
    have hlim_exp : Tendsto (fun k ↦ Real.exp (-k_b * (t - (a + ε k)))) atTop
        (𝓝 (Real.exp (-k_b * (t - a)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul
        (tendsto_const_nhds.sub (by simpa only [add_zero] using tendsto_const_nhds.add hε_lim)))
    have hlim_rhs := (hlim_exp.mul
      ((((hφ_n_cont.sub hφ_d_cont) a ⟨le_rfl, hab⟩).norm).tendsto.comp hlim_a)).add
      ((tendsto_const_nhds (x := ξ / k_b)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_exp))
    exact (le_of_tendsto_of_tendsto tendsto_const_nhds hlim_rhs
      (Filter.Eventually.of_forall hstep)).trans (by dsimp only [Pi.sub_apply]; gcongr)

/-- **Contraction Flow Deviation Bound (Bullo Corollary 3.17)**: under
incremental contraction `NormedSpace.normTangentPos (u - v) (f_cl u - f_cl v) ≤ -k_b * ‖u - v‖`
(`0 < k_b`) on `C`, any nominal and disturbed piecewise ODE trajectories `φ_n`, `φ_d` in `C`
starting at `x` with `‖d t‖ ≤ ξ` satisfy `‖φ_n τ - φ_d τ‖ ≤ contractionDeviationBound ξ k_b τ`
for all `τ ∈ Icc 0 T`. -/
theorem norm_sub_le_contractionDeviationBound_of_normTangentPos_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f_cl : E → E} {k_b ξ T : ℝ}
    (hk : 0 < k_b) (hcon : ∀ u ∈ C, ∀ v ∈ C,
      NormedSpace.normTangentPos (u - v) (f_cl u - f_cl v) ≤ -k_b * ‖u - v‖)
    {d : ℝ → E} (hd_bd : ∀ t ∈ Icc 0 T, ‖d t‖ ≤ ξ) {X : Set E} {x : E} {φ_n φ_d : ℝ → E}
    (hφ_n : IsPiecewiseODESolOn f_cl (fun _ ↦ 0) X x 0 T φ_n)
    (hφ_d : IsPiecewiseODESolOn f_cl d X x 0 T φ_d)
    (hφ_nC : ∀ t ∈ Icc 0 T, φ_n t ∈ C) (hφ_dC : ∀ t ∈ Icc 0 T, φ_d t ∈ C) :
    ∀ τ ∈ Icc 0 T, ‖φ_n τ - φ_d τ‖ ≤ contractionDeviationBound ξ k_b τ := fun τ hτ ↦ by
  simpa only [contractionDeviationBound_def,
    ite_eq_right_iff.mpr fun h0' ↦ False.elim (hk.ne' h0'), mul_zero, zero_add] using
    piecewise_traj_bound_sol (C := C)
      (B := fun δ r ↦ Real.exp (-k_b * r) * δ + (ξ / k_b) * (1 - Real.exp (-k_b * r)))
      (fun δ u v ↦ (contrBound_add δ k_b ξ u v).le)
      (fun {_ _ _} hab {_ _} h1 h2 hnC hdC hi d1 d2 db ↦
        norm_sub_le_contrBound_of_no_breakpoints hk hcon hab h1 h2 hnC hdC hi d1 d2 db)
      hd_bd hφ_n hφ_d hφ_nC hφ_dC τ hτ

/-- **Differentiable Contraction Flow Deviation Bound**: when `C` is
convex, `f_cl` is differentiable on `C`, and `ODE.IsStronglyContractingAutonomousOn C k_b f_cl`,
any nominal and disturbed piecewise ODE trajectories in `C` starting at `x` satisfy
`‖φ_n τ - φ_d τ‖ ≤ contractionDeviationBound ξ k_b τ`. -/
theorem norm_sub_le_contractionDeviationBound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} {f_cl : E → E} {k_b ξ T : ℝ}
    (hC : Convex ℝ C) (hf_diff : ∀ z ∈ C, DifferentiableAt ℝ f_cl z)
    (hf_con : ODE.IsStronglyContractingAutonomousOn C k_b f_cl)
    {d : ℝ → E} (hd_bd : ∀ t ∈ Icc 0 T, ‖d t‖ ≤ ξ) {X : Set E} {x : E} {φ_n φ_d : ℝ → E}
    (hφ_n : IsPiecewiseODESolOn f_cl (fun _ ↦ 0) X x 0 T φ_n)
    (hφ_d : IsPiecewiseODESolOn f_cl d X x 0 T φ_d)
    (hφ_nC : ∀ t ∈ Icc 0 T, φ_n t ∈ C) (hφ_dC : ∀ t ∈ Icc 0 T, φ_d t ∈ C) :
    ∀ τ ∈ Icc 0 T, ‖φ_n τ - φ_d τ‖ ≤ contractionDeviationBound ξ k_b τ :=
  norm_sub_le_contractionDeviationBound_of_normTangentPos_le hf_con.pos
    (fun _ hu _ hv ↦ ODE.normTangentPos_sub_le_of_fderiv_logNorm_le hC hf_diff
      (fun _ hz ↦ hf_con.logNorm_fderiv_le hz) hu hv)
    hd_bd hφ_n hφ_d hφ_nC hφ_dC

/-! ## 4. Invariance of $\mathcal{C}_{\mathrm{D}}$ and Safe Backup Control -/

/-- **Forward Invariance of $\mathcal{C}_{\mathrm{D}}$ Under Autonomous Disturbed Flow**: if the
disturbed flow `φ_d` maps `X` into `X`, satisfies the
semigroup identity `φ_d (τ + ϑ) x = φ_d τ (φ_d ϑ x)` for `τ, ϑ ≥ 0`, and renders
`superlevelSet X h_b ⊆ superlevelSet X h` forward invariant, then `φ_d ϑ x ∈ C_D` for all
`x ∈ C_D` and `ϑ ≥ 0`. -/
theorem disturbedBackupSetOf_forwardInvariant_of_semigroup {E : Type*} {X : Set E}
    {h h_b : E → ℝ} {T : ℝ} {φ_d : ℝ → E → E}
    (hsub : superlevelSet X h_b ⊆ superlevelSet X h) (hT : 0 ≤ T)
    (hφX : ∀ x ∈ X, ∀ s ≥ 0, φ_d s x ∈ X)
    (hsemi : ∀ τ ϑ x, 0 ≤ τ → 0 ≤ ϑ → φ_d (τ + ϑ) x = φ_d τ (φ_d ϑ x))
    (hinv_b : ∀ y ∈ superlevelSet X h_b, ∀ s ≥ 0, φ_d s y ∈ superlevelSet X h_b) :
    ∀ x ∈ disturbedBackupSetOf X h h_b T φ_d, ∀ ϑ ≥ 0,
      φ_d ϑ x ∈ disturbedBackupSetOf X h h_b T φ_d := by
  intro x hx ϑ hϑ; rw [mem_disturbedBackupSetOf_iff] at hx ⊢
  have hT_mem : φ_d T x ∈ superlevelSet X h_b := ⟨hφX x hx.1 T hT, hx.2.2⟩
  have htail : ∀ s ≥ 0, φ_d (s + T) x ∈ superlevelSet X h_b := fun s hs ↦ by
    rw [hsemi s T x hs hT]; exact hinv_b _ hT_mem s hs
  refine ⟨hφX x hx.1 ϑ hϑ, fun τ hτ ↦ ?_, ?_⟩
  · rw [← hsemi τ ϑ x hτ.1 hϑ]
    rcases le_or_gt (τ + ϑ) T with hle | hgt
    · exact hx.2.1 (τ + ϑ) ⟨add_nonneg hτ.1 hϑ, hle⟩
    · rw [show τ + ϑ = (τ + ϑ - T) + T by ring]
      exact (hsub (htail _ (sub_nonneg.mpr hgt.le))).2
  · rw [← hsemi T ϑ x hT hϑ, add_comm, hsemi ϑ T x hϑ hT]; exact (hinv_b _ hT_mem ϑ hϑ).2

/-- **Robust Forward Invariance of $\mathcal{C}_{\mathrm{D}}$**:
under `IsRobustBackupInvariant f_cl X (superlevelSet X h_b) ξ` with `C_b ⊆ C_S` and `0 ≤ T`, the
worst-case disturbed backup set `robustDisturbedBackupSet X h h_b T ξ f_cl` is robustly forward
invariant under `f_cl + d` for every admissible piecewise-continuous disturbance `‖d t‖ ≤ ξ`. -/
theorem isRobustBackupInvariant_robustDisturbedBackupSet {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f_cl : E → E} {X : Set E} {h h_b : E → ℝ} {T ξ : ℝ}
    (hinv_b : IsRobustBackupInvariant f_cl X (superlevelSet X h_b) ξ)
    (hsub : superlevelSet X h_b ⊆ superlevelSet X h) (hT : 0 ≤ T) :
    IsRobustBackupInvariant f_cl X (robustDisturbedBackupSet X h h_b T ξ f_cl) ξ := by
  intro x₀ hx₀ d hd hd_bd T_sim _ γ hγ ϑ hϑ
  have hx₀' := mem_robustDisturbedBackupSet_iff.mp hx₀
  rcases hγ with ⟨_, hγ0, hγ_cont, hγX, s₁, hderiv₁⟩; rw [mem_robustDisturbedBackupSet_iff]
  refine ⟨hγX ϑ hϑ, fun d' hd' hd'_bd γ' hγ' ↦ ?_⟩
  rcases hγ' with ⟨_, hγ'0, hγ'_cont, hγ'X, s₂, hderiv₂⟩
  let d_cat : ℝ → E := fun t ↦ if t < ϑ then d t else d' (t - ϑ)
  let γ_cat : ℝ → E := fun t ↦ if t ≤ ϑ then γ t else γ' (t - ϑ)
  have hd_cat : IsPiecewiseContinuousVec d_cat :=
    (by ext t; simp [d_cat, sub_eq_add_neg] :
      d_cat = fun t ↦ if t < ϑ then d t else d' (t + -ϑ)) ▸ hd.splice (hd'.comp_add (-ϑ)) ϑ
  have hd_cat_bd : ∀ t, ‖d_cat t‖ ≤ ξ := fun t ↦ by
    dsimp only [d_cat]; split_ifs; exacts [hd_bd t, hd'_bd (t - ϑ)]
  have hγ_cat_cont : ContinuousOn γ_cat (Icc 0 (ϑ + T)) := by
    have h1 : ContinuousOn γ_cat (Icc 0 ϑ) := (hγ_cont.mono (Icc_subset_Icc_right hϑ.2)).congr
      fun t ht ↦ ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (mem_Icc.mp ht).2)
    have h2 : ContinuousOn γ_cat (Icc ϑ (ϑ + T)) :=
      (hγ'_cont.comp (s := Icc ϑ (ϑ + T))
        (continuous_id.sub (continuous_const (y := ϑ))).continuousOn
        fun t ht ↦ ⟨sub_nonneg.mpr ht.1, by
          dsimp only [Pi.sub_apply, id_eq]; linarith [ht.2]⟩).congr fun t ht ↦ by
          rcases (mem_Icc.mp ht).1.eq_or_lt with rfl | hgt
          · simp [γ_cat, hγ'0]
          · simp [γ_cat, not_le.mpr hgt]
    rw [← Icc_union_Icc_eq_Icc hϑ.1 (le_add_of_nonneg_right hT)]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hγ_cat_sol : IsPiecewiseODESolOn f_cl d_cat X x₀ 0 (ϑ + T) γ_cat := by
    refine ⟨add_nonneg hϑ.1 hT, by simp [γ_cat, hϑ.1, hγ0], hγ_cat_cont, fun t ht ↦ ?_,
      insert ϑ (s₁ ∪ s₂.image (· + ϑ)), fun t ht hts ↦ ?_⟩
    · dsimp only [γ_cat]; split_ifs with htϑ
      · exact hγX t ⟨ht.1, htϑ.trans hϑ.2⟩
      · exact hγ'X (t - ϑ) ⟨sub_nonneg.mpr (not_le.mp htϑ).le, by linarith [ht.2]⟩
    · rcases lt_or_gt_of_ne (fun heq ↦ hts (by simp [heq]) : t ≠ ϑ) with hlt | hgt
      · simpa only [d_cat, γ_cat, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt),
          ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hlt.le)] using
          (hderiv₁ t ⟨ht.1, hlt.trans_le hϑ.2⟩ fun hm ↦ hts (by simp [hm])).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun r hr ↦
              ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (Set.mem_Iio.mp hr).le))
      · have hnot₂ : t - ϑ ∉ s₂ := fun hm ↦ hts (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t - ϑ, hm, sub_add_cancel t ϑ⟩)))
        have hcomp := (hderiv₂ (t - ϑ) ⟨sub_pos.mpr hgt, by linarith [ht.2]⟩ hnot₂).scomp t
          ((hasDerivAt_id t).sub_const ϑ)
        simp only [Function.comp_def, one_smul] at hcomp
        simpa only [d_cat, γ_cat, id_eq,
          ite_eq_right_iff.mpr fun hlt' ↦ False.elim (not_lt.mpr hgt.le hlt'),
          ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr hgt) hle)] using
          hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun r hr ↦
            ite_eq_right_iff.mpr fun hle ↦ False.elim ((not_le.mpr (Set.mem_Ioi.mp hr)) hle))
  have hrestrict := hγ_cat_sol.restrict hT le_rfl (le_add_of_nonneg_left hϑ.1)
  rw [show γ_cat 0 = x₀ by simp [γ_cat, hϑ.1, hγ0]] at hrestrict
  obtain ⟨hcat_h, hcat_hb⟩ := hx₀'.2 d_cat hd_cat hd_cat_bd γ_cat hrestrict
  have hshift_sol := (hγ_cat_sol.restrict (le_add_of_nonneg_left hϑ.1) hT le_rfl).shift_zero
  rw [add_sub_cancel_right] at hshift_sol
  have htail : ∀ s ∈ Icc 0 ϑ, γ_cat (s + T) ∈ superlevelSet X h_b := fun s hs ↦
    hinv_b (γ_cat T) ⟨hγ_cat_sol.2.2.2.1 T ⟨hT, le_add_of_nonneg_left hϑ.1⟩, hcat_hb⟩
      _ (hd_cat.comp_add T) (fun r ↦ hd_cat_bd (r + T)) ϑ hϑ.1 _ hshift_sol s hs
  have hγ'_eq : ∀ τ ∈ Icc 0 T, γ_cat (τ + ϑ) = γ' τ := fun τ hτ ↦ by
    rcases hτ.1.eq_or_lt with rfl | hpos
    · simp [γ_cat, hγ'0]
    · simp [γ_cat, not_le.mpr (lt_add_of_pos_left ϑ hpos)]
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · rw [← hγ'_eq τ hτ]
    rcases le_or_gt (τ + ϑ) T with hle | hgt
    · exact hcat_h (τ + ϑ) ⟨add_nonneg hτ.1 hϑ.1, hle⟩
    · rw [show τ + ϑ = (τ + ϑ - T) + T by ring]
      exact (hsub (htail _ ⟨sub_nonneg.mpr hgt.le, by linarith [hτ.2]⟩)).2
  · rw [← hγ'_eq T ⟨hT, le_rfl⟩, add_comm]; exact (htail ϑ ⟨hϑ.1, le_rfl⟩).2

/-- **Existence of Safe Backup Trajectory from $\mathcal{C}_{\mathrm{I}}$**: for any `x ∈ C_I`,
the backup control law `u_b` keeps the
disturbed flow inside `C_D ⊆ C_S` for all `ϑ ≥ 0`. -/
theorem exists_safe_backup_trajectory_of_mem_tightenedBackupSet {E : Type*} [NormedAddCommGroup E]
    {X C_S : Set E} {h h_b : E → ℝ} {L_h L_hb : ℝ≥0} {T : ℝ} {φ_n φ_d : ℝ → E → E}
    {δ_max ε : ℝ → ℝ} {ε_b : ℝ} (hT : 0 ≤ T) (hX_sub : X ⊆ C_S)
    (hsub : superlevelSet X h_b ⊆ superlevelSet X h)
    (hh_lip : LipschitzOnWith L_h h C_S) (hhb_lip : LipschitzOnWith L_hb h_b C_S)
    (hφ_mem : ∀ x ∈ C_S, ∀ τ ∈ Icc 0 T, φ_n τ x ∈ C_S ∧ φ_d τ x ∈ C_S)
    (hdev : ∀ x ∈ C_S, ∀ τ ∈ Icc 0 T, ‖φ_n τ x - φ_d τ x‖ ≤ δ_max τ)
    (hε : ∀ τ ∈ Icc 0 T, (L_h : ℝ) * δ_max τ ≤ ε τ) (hε_b : (L_hb : ℝ) * δ_max T ≤ ε_b)
    (h0 : ∀ x ∈ X, φ_d 0 x = x) (hφX : ∀ x ∈ X, ∀ s ≥ 0, φ_d s x ∈ X)
    (hsemi : ∀ τ ϑ x, 0 ≤ τ → 0 ≤ ϑ → φ_d (τ + ϑ) x = φ_d τ (φ_d ϑ x))
    (hinv_b : ∀ y ∈ superlevelSet X h_b, ∀ s ≥ 0, φ_d s y ∈ superlevelSet X h_b) :
    ∀ x ∈ tightenedBackupSet X h h_b T φ_n ε ε_b, ∀ ϑ ≥ 0,
      φ_d ϑ x ∈ disturbedBackupSetOf X h h_b T φ_d ∧ φ_d ϑ x ∈ superlevelSet X h := by
  have hsub_CD := tightenedBackupSet_subset_disturbedBackupSetOf hT hX_sub hh_lip hhb_lip
    hφ_mem hdev hε hε_b
  have hinv_CD := disturbedBackupSetOf_forwardInvariant_of_semigroup hsub hT hφX hsemi hinv_b
  exact fun x hx ϑ hϑ ↦ ⟨hinv_CD x (hsub_CD hx) ϑ hϑ,
    disturbedBackupSetOf_subset_superlevelSet h0 hT (hinv_CD x (hsub_CD hx) ϑ hϑ)⟩

/-- **Robust Backup Trajectory Safety from $\mathcal{C}_{\mathrm{I}}$**: for any `x₀ ∈ C_I`,
every piecewise ODE solution `γ` of
`f_cl + d` (`‖d t‖ ≤ ξ`) stays in `robustDisturbedBackupSet X h h_b T ξ f_cl ⊆ superlevelSet X h`
for all `ϑ ∈ Icc 0 T_sim`. -/
theorem robustDisturbedBackupSet_invariant_from_tightenedBackupSet {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X C_S : Set E} {h h_b : E → ℝ} {L_h L_hb : ℝ≥0}
    {T T_sim ξ : ℝ} {f_cl : E → E} {φ_n : ℝ → E → E} {δ_max ε : ℝ → ℝ} {ε_b : ℝ}
    (hT : 0 ≤ T) (hξ : 0 ≤ ξ) (hX_sub : X ⊆ C_S)
    (hsub : superlevelSet X h_b ⊆ superlevelSet X h)
    (hh_lip : LipschitzOnWith L_h h C_S) (hhb_lip : LipschitzOnWith L_hb h_b C_S)
    (hφ_mem : ∀ x ∈ C_S, ∀ τ ∈ Icc 0 T, φ_n τ x ∈ C_S)
    (hdev : ∀ x ∈ C_S, ∀ d : ℝ → E, IsPiecewiseContinuousVec d → (∀ t, ‖d t‖ ≤ ξ) →
      ∀ γ : ℝ → E, IsPiecewiseODESolOn f_cl d X x 0 T γ →
        ∀ τ ∈ Icc 0 T, γ τ ∈ C_S ∧ ‖φ_n τ x - γ τ‖ ≤ δ_max τ)
    (hε : ∀ τ ∈ Icc 0 T, (L_h : ℝ) * δ_max τ ≤ ε τ) (hε_b : (L_hb : ℝ) * δ_max T ≤ ε_b)
    (hinv_b : IsRobustBackupInvariant f_cl X (superlevelSet X h_b) ξ)
    (hex : ∀ y ∈ X, ∃ γ₀, IsPiecewiseODESolOn f_cl (fun _ ↦ 0) X y 0 T γ₀)
    {x₀ : E} (hx₀ : x₀ ∈ tightenedBackupSet X h h_b T φ_n ε ε_b)
    {d : ℝ → E} (hd : IsPiecewiseContinuousVec d) (hd_bd : ∀ t, ‖d t‖ ≤ ξ)
    {γ : ℝ → E} (hγ : IsPiecewiseODESolOn f_cl d X x₀ 0 T_sim γ) :
    ∀ ϑ ∈ Icc 0 T_sim,
      γ ϑ ∈ robustDisturbedBackupSet X h h_b T ξ f_cl ∧ γ ϑ ∈ superlevelSet X h := by
  have hx₀D := tightenedBackupSet_subset_robustDisturbedBackupSet hT hX_sub hh_lip hhb_lip
    hφ_mem hdev hε hε_b hx₀
  have hinvD := isRobustBackupInvariant_robustDisturbedBackupSet hinv_b hsub hT
  exact fun ϑ hϑ ↦ ⟨hinvD x₀ hx₀D d hd hd_bd T_sim (hϑ.1.trans hϑ.2) γ hγ ϑ hϑ,
    robustDisturbedBackupSet_subset_superlevelSet hT hξ hex
      (hinvD x₀ hx₀D d hd hd_bd T_sim (hϑ.1.trans hϑ.2) γ hγ ϑ hϑ)⟩

/-! ## 5. Main Disturbance-Robust Safety Theorem -/

/-- **Disturbance Margin Upper Bound**: for `‖d_x‖ ≤ ξ`,
`robustnessTerm ξ h φ_n τ x` upper-bounds
`|fderiv ℝ h (φ_n τ x) (sensitivityMap φ_n τ x d_x)|`. -/
theorem robustnessTerm_bounds_disturbance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : E → ℝ) (φ_n : ℝ → E → E) (τ : ℝ) (x : E) {ξ : ℝ} {d_x : E} (hd_x : ‖d_x‖ ≤ ξ) :
    |fderiv ℝ h (φ_n τ x) (sensitivityMap φ_n τ x d_x)| ≤ robustnessTerm ξ h φ_n τ x := by
  let L : E →L[ℝ] ℝ := (fderiv ℝ h (φ_n τ x)).comp (sensitivityMap φ_n τ x)
  rw [show fderiv ℝ h (φ_n τ x) (sensitivityMap φ_n τ x d_x) = L d_x from rfl,
    ← Real.norm_eq_abs, robustnessTerm_def]
  exact (L.le_opNorm d_x).trans
    ((mul_le_mul_of_nonneg_left hd_x (norm_nonneg L)).trans_eq (mul_comm _ _))

/-- **Robust Backup CBF Constraints Imply Disturbed CBF Conditions**:
if `u` satisfies `\label{eq: mainthmConstraints}` at `(τ, x)` with margins `η, η_b` and `‖d_x‖ ≤ ξ`,
then `\label{eq: nagumo_ci}` holds for `ẋ^d = affineField f g u x + d_x`. -/
theorem drbCBF_constraints_imply_disturbed_cbf {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ε : ℝ → ℝ} {ε_b ξ T τ : ℝ} {α α_b : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u : EuclideanSpace ℝ (Fin m)}
    (hcbf : -α (h (φ_n τ x) - ε τ) ≤
      fderiv ℝ h (φ_n τ x) (sensitivityMap φ_n τ x (affineField f g u x)) -
        robustnessTerm ξ h φ_n τ x)
    (hcbf_b : -α_b (h_b (φ_n T x) - ε_b) ≤
      fderiv ℝ h_b (φ_n T x) (sensitivityMap φ_n T x (affineField f g u x)) -
        robustnessTerm ξ h_b φ_n T x)
    {d_x : EuclideanSpace ℝ (Fin n)} (hd_x : ‖d_x‖ ≤ ξ) :
    -α (h (φ_n τ x) - ε τ) ≤
        fderiv ℝ h (φ_n τ x) (sensitivityMap φ_n τ x (affineField f g u x + d_x)) ∧
      -α_b (h_b (φ_n T x) - ε_b) ≤
        fderiv ℝ h_b (φ_n T x) (sensitivityMap φ_n T x (affineField f g u x + d_x)) := by
  have h1 := (abs_le.mp (robustnessTerm_bounds_disturbance h φ_n τ x hd_x)).1
  have h2 := (abs_le.mp (robustnessTerm_bounds_disturbance h_b φ_n T x hd_x)).1
  simp only [map_add]; exact ⟨by linarith, by linarith⟩

/-- **Recovery of Nominal Backup CBF Constraints at `ξ = 0`**: when
`ξ = 0`, the disturbance-robust constraints `\label{eq: mainthmConstraints}` reduce directly to
the nominal backup CBF constraints `\label{eq: nom_bcs1}` with tightened thresholds. -/
theorem drbCBF_constraints_zero_disturbance {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ → ℝ) (ε_b T τ : ℝ) (α α_b : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (-α (h (φ_n τ x) - ε τ) ≤
        fderiv ℝ h (φ_n τ x) (sensitivityMap φ_n τ x (affineField f g u x)) -
          robustnessTerm 0 h φ_n τ x ∧
      -α_b (h_b (φ_n T x) - ε_b) ≤
        fderiv ℝ h_b (φ_n T x) (sensitivityMap φ_n T x (affineField f g u x)) -
          robustnessTerm 0 h_b φ_n T x) ↔
      (-α (h (φ_n τ x) - ε τ) ≤
          fderiv ℝ h (φ_n τ x) (sensitivityMap φ_n τ x (affineField f g u x)) ∧
        -α_b (h_b (φ_n T x) - ε_b) ≤
          fderiv ℝ h_b (φ_n T x) (sensitivityMap φ_n T x (affineField f g u x))) := by
  simp only [robustnessTerm_zero, sub_zero]

/-- **Main Disturbance-Robust Safety Theorem**: under extended
class-$\mathcal{K}_\infty$ functions `α, α_b`, if feedback controller `k : X → U` satisfies the
disturbance-robust backup CBF inequalities `\label{eq: mainthmConstraints}` on `X` for all
`τ ∈ Icc 0 T`, then every piecewise ODE solution `γ` of `closedLoopField f g k + d` (`‖d t‖ ≤ ξ`)
starting in $\mathcal{C}_{\mathrm{I}}$ remains in $\mathcal{C}_{\mathrm{I}}$ for all
`t ∈ Icc 0 T_sim`. -/
theorem mainResult_tightenedBackupSet_forwardInvariant {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin n))} {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ε : ℝ → ℝ} {ε_b ξ T T_sim : ℝ} {α α_b : ℝ → ℝ}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {d : ℝ → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hT : 0 ≤ T) (hα : IsExtendedClassKInf α) (hα_b : IsExtendedClassKInf α_b)
    (hφ_diff : ∀ τ ∈ Icc 0 T, ∀ x ∈ X, DifferentiableAt ℝ (φ_n τ) x)
    (hh_diff : ∀ τ ∈ Icc 0 T, ∀ x ∈ X, DifferentiableAt ℝ h (φ_n τ x))
    (hhb_diff : ∀ x ∈ X, DifferentiableAt ℝ h_b (φ_n T x))
    (hk_cbf : ∀ x ∈ X, ∀ τ ∈ Icc 0 T, -α (h (φ_n τ x) - ε τ) ≤
      fderiv ℝ h (φ_n τ x) (sensitivityMap φ_n τ x (affineField f g (k x) x)) -
        robustnessTerm ξ h φ_n τ x)
    (hk_cbf_b : ∀ x ∈ X, -α_b (h_b (φ_n T x) - ε_b) ≤
      fderiv ℝ h_b (φ_n T x) (sensitivityMap φ_n T x (affineField f g (k x) x)) -
        robustnessTerm ξ h_b φ_n T x)
    (hd_bd : ∀ t, ‖d t‖ ≤ ξ) (hx₀ : x₀ ∈ tightenedBackupSet X h h_b T φ_n ε ε_b)
    (hγ : IsPiecewiseODESolOn (closedLoopField f g k) d X x₀ 0 T_sim γ) :
    ∀ t ∈ Icc 0 T_sim, γ t ∈ tightenedBackupSet X h h_b T φ_n ε ε_b := by
  have hx₀I := mem_tightenedBackupSet_iff.mp hx₀
  have hT_mem : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hstep_inv : ∀ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (α' : ℝ → ℝ) (s c : ℝ),
      IsExtendedClassKInf α' → s ∈ Icc 0 T → (∀ x ∈ X, DifferentiableAt ℝ ψ (φ_n s x)) →
      (∀ x ∈ X, ∀ t, -α' (ψ (φ_n s x) - c) ≤
        fderiv ℝ ψ (φ_n s x) (sensitivityMap φ_n s x (closedLoopField f g k x + d t))) →
      c ≤ ψ (φ_n s x₀) → ∀ t ∈ Icc 0 T_sim, γ t ∈ superlevelSet X (fun y ↦ ψ (φ_n s y) - c) := by
    intro ψ α' s c hα' hs hψd hcbf' hc0
    have hfd : ∀ x ∈ X, HasFDerivAt (fun y ↦ ψ (φ_n s y) - c)
        ((fderiv ℝ ψ (φ_n s x)).comp (sensitivityMap φ_n s x)) x := fun x hx ↦
      ((hψd x hx).hasFDerivAt.comp x (hφ_diff s hs x hx).hasFDerivAt).sub_const c
    refine isPiecewiseODESolOn_superlevelSet_of_extendedClassKInf hα'
      (fun x hx ↦ (hfd x hx).fderiv ▸ hfd x hx)
      (fun x hx t ↦ ?_) ⟨hx₀I.1, sub_nonneg.mpr hc0⟩ hγ
    rw [(hfd x hx).fderiv, ContinuousLinearMap.comp_apply]; exact hcbf' x hx t
  have htraj := fun τ hτ ↦ hstep_inv h α τ (ε τ) hα hτ (hh_diff τ hτ) (fun x hx t ↦ by
    rw [closedLoopField_def]
    exact (drbCBF_constraints_imply_disturbed_cbf (hk_cbf x hx τ hτ) (hk_cbf_b x hx)
      (hd_bd t)).1) (hx₀I.2.1 τ hτ)
  have hterm := hstep_inv h_b α_b T ε_b hα_b hT_mem hhb_diff (fun x hx t ↦ by
    rw [closedLoopField_def]
    exact (drbCBF_constraints_imply_disturbed_cbf (hk_cbf x hx T hT_mem) (hk_cbf_b x hx)
      (hd_bd t)).2) hx₀I.2.2
  intro t ht; rw [mem_tightenedBackupSet_iff]
  exact ⟨hγ.2.2.2.1 t ht, fun τ hτ ↦ sub_nonneg.mp (htraj τ hτ t ht).2,
    sub_nonneg.mp (hterm t ht).2⟩

/-! ## 6. Disturbed Discretization Margin and `(DR-bCBF-QP)` -/

private lemma norm_sub_le_of_hasDerivAt_Ioo_le' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ γ' : ℝ → E} {a b M : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hderiv : ∀ s ∈ Ioo a b, HasDerivAt γ (γ' s) s)
    (hbd : ∀ s ∈ Ioo a b, ‖γ' s‖ ≤ M) : ‖γ b - γ a‖ ≤ M * (b - a) := by
  have h := norm_sub_le_gronwallBound_of_no_breakpoints (LipschitzWith.const (0 : E)) hab
    continuousOn_const hcont (by simp : ‖γ a - γ a‖ ≤ 0) (fun s _ ↦ hasDerivAt_const s (γ a))
    (fun s hs ↦ by simpa only [zero_add] using hderiv s hs) hbd b ⟨hab, le_rfl⟩
  rw [norm_sub_rev] at h; simpa only [NNReal.coe_zero, gronwallBound_K0, zero_add] using h

/-- **Disturbed Discretized Backup Barrier Safety**: if `h` is `L_h`-Lipschitz on `C_S`,
`‖f_cl‖ ≤ M` on `C_S`, `|ε a - ε b| ≤ L_h * ξ * (b - a)` on `Icc 0 T`,
`(Δ / 2) * L_h * (M + ξ) ≤ ε_Δ` with `N * Δ = T`, and `ε (k * Δ) + ε_Δ ≤ h (φ_n (k * Δ) x)` for
`k ≤ N`, then `ε τ ≤ h (φ_n τ x)` for all `τ ∈ Icc 0 T`. -/
theorem disturbed_discretization_safety {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {L_h : ℝ≥0} {C_S : Set E} (hh_lip : LipschitzOnWith L_h h C_S) {f_cl : E → E}
    {M ξ Δ T ε_Δ : ℝ} {N : ℕ} (hξ : 0 ≤ ξ) (hf_bd : ∀ y ∈ C_S, ‖f_cl y‖ ≤ M)
    (hNΔ : (N : ℝ) * Δ = T) (hΔ : 0 < Δ) (hε : (Δ / 2) * (L_h : ℝ) * (M + ξ) ≤ ε_Δ)
    {φ_n : ℝ → E → E} {ε : ℝ → ℝ}
    (hε_lip : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → |ε a - ε b| ≤ (L_h : ℝ) * ξ * (b - a))
    {x : E} (hφ_mem : ∀ τ ∈ Icc 0 T, φ_n τ x ∈ C_S)
    (hφ_cont : ContinuousOn (fun τ ↦ φ_n τ x) (Icc 0 T))
    (hφ_deriv : ∀ τ ∈ Ioo 0 T, HasDerivAt (fun s ↦ φ_n s x) (f_cl (φ_n τ x)) τ)
    (hgrid : ∀ k : ℕ, k ≤ N → ε ((k : ℝ) * Δ) + ε_Δ ≤ h (φ_n ((k : ℝ) * Δ) x)) :
    ∀ τ ∈ Icc 0 T, ε τ ≤ h (φ_n τ x) := by
  have hT : 0 ≤ T := hNΔ ▸ mul_nonneg (Nat.cast_nonneg N) hΔ.le
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hf_bd _ (hφ_mem 0 ⟨le_rfl, hT⟩))
  have hseg_abs : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ Δ / 2 →
      |(h (φ_n a x) - ε a) - (h (φ_n b x) - ε b)| ≤ ε_Δ := fun a b ha hab hbT hba ↦ by
    have hsub_Icc : Icc a b ⊆ Icc 0 T := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hbT⟩
    have hnorm_le := norm_sub_le_of_hasDerivAt_Ioo_le' hab (hφ_cont.mono hsub_Icc)
      (fun s hs ↦ hφ_deriv s ⟨ha.trans_lt hs.1, lt_of_lt_of_le hs.2 hbT⟩)
      (fun s hs ↦ hf_bd (φ_n s x) (hφ_mem s (hsub_Icc (Ioo_subset_Icc_self hs))))
    have hdist_h := hh_lip.dist_le_mul (φ_n a x) (hφ_mem a ⟨ha, hab.trans hbT⟩)
      (φ_n b x) (hφ_mem b ⟨ha.trans hab, hbT⟩)
    rw [Real.dist_eq, dist_comm, dist_eq_norm] at hdist_h
    have hh_step := hdist_h.trans (mul_le_mul_of_nonneg_left hnorm_le (NNReal.coe_nonneg L_h))
    have hε_step := hε_lip a b ha hab hbT
    have htri : |(h (φ_n a x) - ε a) - (h (φ_n b x) - ε b)| ≤
        |h (φ_n a x) - h (φ_n b x)| + |ε a - ε b| :=
      (by ring : (h (φ_n a x) - ε a) - (h (φ_n b x) - ε b) =
        (h (φ_n a x) - h (φ_n b x)) - (ε a - ε b)) ▸ abs_sub _ _
    have hmul_le : (L_h : ℝ) * (M + ξ) * (b - a) ≤ (L_h : ℝ) * (M + ξ) * (Δ / 2) :=
      mul_le_mul_of_nonneg_left hba (by positivity)
    linarith [show (L_h : ℝ) * (M * (b - a)) + (L_h : ℝ) * ξ * (b - a) =
      (L_h : ℝ) * (M + ξ) * (b - a) by ring]
  intro τ hτ
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · have hε_nn : 0 ≤ ε_Δ := (by positivity : 0 ≤ (Δ / 2) * (L_h : ℝ) * (M + ξ)).trans hε
    have h0 := hgrid 0 le_rfl; simp only [Nat.cast_zero, zero_mul] at h0
    rw [le_antisymm ((by simpa using hNΔ.symm : T = 0) ▸ hτ.2) hτ.1]; linarith
  · set k : ℕ := min (Nat.floor (τ / Δ)) (N - 1)
    have hk_lt_N : k < N := Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN_pos Nat.one_pos)
    have hk1_le_N : k + 1 ≤ N := Nat.succ_le_of_lt hk_lt_N
    set tk : ℝ := (k : ℝ) * Δ
    set tk1 : ℝ := ((k + 1 : ℕ) : ℝ) * Δ
    have hk_bounds : tk ≤ τ ∧ τ ≤ tk1 := by
      rcases le_or_gt (Nat.floor (τ / Δ)) (N - 1) with hfl | hfl
      · exact ⟨(show tk = (Nat.floor (τ / Δ) : ℝ) * Δ by simp [tk, k, min_eq_left hfl]) ▸
            (le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg hτ.1 hΔ.le)),
          (show tk1 = ((Nat.floor (τ / Δ) : ℝ) + 1) * Δ by
            simp [tk1, k, min_eq_left hfl, Nat.cast_add, Nat.cast_one]) ▸
            ((div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one (τ / Δ))).le⟩
      · have hτ_eq : τ = T := le_antisymm hτ.2 (hNΔ ▸ (le_div_iff₀ hΔ).mp
          ((Nat.cast_le.mpr (by omega : N ≤ Nat.floor (τ / Δ))).trans
            (Nat.floor_le (div_nonneg hτ.1 hΔ.le))))
        exact ⟨hτ_eq ▸ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt_N.le) hΔ.le).trans hNΔ.le,
          (show tk1 = T by
            simp [tk1, (by have := min_eq_right hfl.le; omega : k + 1 = N), hNΔ]) ▸ hτ.2⟩
    rcases le_total τ (tk + Δ / 2) with hhalf | hhalf
    · linarith [(abs_le.mp (hseg_abs tk τ
        (mul_nonneg (Nat.cast_nonneg k) hΔ.le) hk_bounds.1 hτ.2 (by linarith))).2,
        hgrid k hk_lt_N.le]
    · linarith [(abs_le.mp (hseg_abs τ tk1 hτ.1 hk_bounds.2
        (by rw [← hNΔ]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk1_le_N) hΔ.le)
        (by have : tk1 = tk + Δ := by simp only [tk1, tk, Nat.cast_add, Nat.cast_one]; ring
            linarith))).1, hgrid (k + 1) hk1_le_N]

/-- Convexity of the pointwise `(DR-bCBF-QP)` feasible set. -/
theorem convex_drbCBFQPFeasibleSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ → ℝ) (ε_Δ ε_b : ℝ) (α α_b : ℝ → ℝ) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : Convex ℝ U) (ξ Δ : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b U ξ Δ N x) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rw [mem_drbCBFQPFeasibleSet_iff] at hu₁ hu₂ ⊢
  have haff : affineField f g (a • u₁ + b • u₂) x =
      a • affineField f g u₁ x + b • affineField f g u₂ x := by
    simp only [affineField_apply, map_add, map_smul, smul_add]
    conv_lhs => rw [← one_smul ℝ (f x), ← hab, add_smul]
    abel
  have hconv_ineq : ∀ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (s c : ℝ),
      c ≤ fderiv ℝ ψ (φ_n s x) (sensitivityMap φ_n s x (affineField f g u₁ x)) -
        robustnessTerm ξ ψ φ_n s x →
      c ≤ fderiv ℝ ψ (φ_n s x) (sensitivityMap φ_n s x (affineField f g u₂ x)) -
        robustnessTerm ξ ψ φ_n s x →
      c ≤ fderiv ℝ ψ (φ_n s x)
        (sensitivityMap φ_n s x (affineField f g (a • u₁ + b • u₂) x)) -
        robustnessTerm ξ ψ φ_n s x := fun ψ s c h1 h2 ↦ by
    rw [haff, map_add, map_smul, map_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
      show c = a * c + b * c by rw [← add_mul, hab, one_mul],
      show robustnessTerm ξ ψ φ_n s x = a * robustnessTerm ξ ψ φ_n s x +
        b * robustnessTerm ξ ψ φ_n s x by rw [← add_mul, hab, one_mul]]
  exact ⟨hU hu₁.1 hu₂.1 ha hb hab,
    fun k hk ↦ hconv_ineq h ((k : ℝ) * Δ) _ (hu₁.2.1 k hk) (hu₂.2.1 k hk),
    hconv_ineq h_b ((N : ℝ) * Δ) _ hu₁.2.2 hu₂.2.2⟩

/-- Closedness of the pointwise `(DR-bCBF-QP)` feasible set. -/
theorem isClosed_drbCBFQPFeasibleSet {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ → ℝ) (ε_Δ ε_b : ℝ) (α α_b : ℝ → ℝ) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsClosed U) (ξ Δ : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b U ξ Δ N x) := by
  let S (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (s c : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
    {u | c ≤ fderiv ℝ ψ (φ_n s x) (sensitivityMap φ_n s x (affineField f g u x)) -
      robustnessTerm ξ ψ φ_n s x}
  have hcl : ∀ ψ s c, IsClosed (S ψ s c) := fun ψ s c ↦
    isClosed_le continuous_const (((fderiv ℝ ψ (φ_n s x)).continuous.comp
      ((sensitivityMap φ_n s x).continuous.comp
        (continuous_const.add (g x).toEuclideanLin.continuous_of_finiteDimensional))).sub
      continuous_const)
  rw [show drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b U ξ Δ N x =
      U ∩ (⋂ (k : ℕ) (_ : k ≤ N), S h ((k : ℝ) * Δ)
        (-α (h (φ_n ((k : ℝ) * Δ) x) - ε ((k : ℝ) * Δ) - ε_Δ))) ∩
      S h_b ((N : ℝ) * Δ) (-α_b (h_b (φ_n ((N : ℝ) * Δ) x) - ε_b)) by
    ext u; simp [S, mem_drbCBFQPFeasibleSet_iff]; tauto]
  exact (hU.inter (isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦ hcl _ _ _)).inter (hcl _ _ _)

/-- **Pointwise `(DR-bCBF-QP)` Existence and Uniqueness**: for convex
closed `U` with nonempty feasible set at `x`, there is a unique safe control minimizing
`(1 / 2) * ‖u_p - u‖ ^ 2` over `drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b U ξ Δ N x`. -/
theorem existsUnique_isDRbCBFQPMinimizer {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ε : ℝ → ℝ) (ε_Δ ε_b : ℝ) (α α_b : ℝ → ℝ) {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU_conv : Convex ℝ U) (hU_closed : IsClosed U) (u_p : EuclideanSpace ℝ (Fin m))
    (ξ Δ : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (hne : (drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b U ξ Δ N x).Nonempty) :
    ∃! u_safe, IsDRbCBFQPMinimizer f g h h_b φ_n ε ε_Δ ε_b α α_b U u_p ξ Δ N x u_safe := by
  set K := drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b U ξ Δ N x
  have hK_conv := convex_drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b hU_conv ξ Δ N x
  let : Nonempty K := hne.to_subtype
  obtain ⟨u_safe, hu_safe_mem, hu_safe_inf⟩ := exists_norm_eq_iInf_of_complete_convex hne
    (isClosed_drbCBFQPFeasibleSet f g h h_b φ_n ε ε_Δ ε_b α α_b hU_closed ξ Δ N x).isComplete
    hK_conv u_p
  have hbdd : BddBelow (Set.range fun w : K ↦ ‖u_p - (w : EuclideanSpace ℝ (Fin m))‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  refine ⟨u_safe, ⟨hu_safe_mem, fun u hu ↦ ?_⟩, fun v hv ↦ ?_⟩
  · have := pow_le_pow_left₀ (norm_nonneg _) (hu_safe_inf ▸ ciInf_le hbdd ⟨u, hu⟩) 2; linarith
  · have hv_sq : ‖u_p - v‖ ^ 2 ≤ ‖u_p - u_safe‖ ^ 2 := by linarith [hv.2 u_safe hu_safe_mem]
    have hv_le : ‖u_p - v‖ ≤ ‖u_p - u_safe‖ := by
      nlinarith [norm_nonneg (u_p - v), norm_nonneg (u_p - u_safe)]
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero hK_conv hu_safe_mem).mp hu_safe_inf v hv.1
    have h2 := (norm_eq_iInf_iff_real_inner_le_zero hK_conv hv.1).mp
      (le_antisymm (hu_safe_inf ▸ hv_le) (ciInf_le hbdd ⟨v, hv.1⟩)) u_safe hu_safe_mem
    rw [show u_safe - v = -(v - u_safe) by abel, inner_neg_right] at h2
    have hinner : ⟪(u_p - u_safe) - (u_p - v), v - u_safe⟫_ℝ ≤ 0 := by rw [inner_sub_left]; linarith
    rw [show (u_p - u_safe) - (u_p - v) = v - u_safe by abel, real_inner_self_nonpos] at hinner
    exact sub_eq_zero.mp hinner

/-- **Infeasible `(DR-bCBF-QP)` Backup Controller Fallback**: even
when `drbCBFQPFeasibleSet ... x = ∅`, any `x ∈ C_I` lies in `C_D`, so `u_b` keeps the trajectory in
`C_D ⊆ C_S` for all `ϑ ∈ Icc 0 T_sim`. -/
theorem drbCBFQP_infeasible_fallback {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {X C_S : Set (EuclideanSpace ℝ (Fin n))} {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {L_h L_hb : ℝ≥0} {T T_sim ξ : ℝ}
    {φ_n : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {δ_max ε : ℝ → ℝ} {ε_b : ℝ} {u_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hT : 0 ≤ T) (hξ : 0 ≤ ξ) (hX_sub : X ⊆ C_S)
    (hsub : superlevelSet X h_b ⊆ superlevelSet X h)
    (hh_lip : LipschitzOnWith L_h h C_S) (hhb_lip : LipschitzOnWith L_hb h_b C_S)
    (hφ_mem : ∀ x ∈ C_S, ∀ τ ∈ Icc 0 T, φ_n τ x ∈ C_S)
    (hdev : ∀ x ∈ C_S, ∀ d : ℝ → EuclideanSpace ℝ (Fin n),
      IsPiecewiseContinuousVec d → (∀ t, ‖d t‖ ≤ ξ) →
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin n),
        IsPiecewiseODESolOn (closedLoopField f g u_b) d X x 0 T γ →
        ∀ τ ∈ Icc 0 T, γ τ ∈ C_S ∧ ‖φ_n τ x - γ τ‖ ≤ δ_max τ)
    (hε : ∀ τ ∈ Icc 0 T, (L_h : ℝ) * δ_max τ ≤ ε τ) (hε_b : (L_hb : ℝ) * δ_max T ≤ ε_b)
    (hinv_b : IsRobustBackupInvariant (closedLoopField f g u_b) X (superlevelSet X h_b) ξ)
    (hex : ∀ y ∈ X, ∃ γ₀, IsPiecewiseODESolOn (closedLoopField f g u_b) (fun _ ↦ 0) X y 0 T γ₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tightenedBackupSet X h h_b T φ_n ε ε_b)
    {d : ℝ → EuclideanSpace ℝ (Fin n)} (hd : IsPiecewiseContinuousVec d) (hd_bd : ∀ t, ‖d t‖ ≤ ξ)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hγ : IsPiecewiseODESolOn (closedLoopField f g u_b) d X x 0 T_sim γ) :
    ∀ ϑ ∈ Icc 0 T_sim, γ ϑ ∈ robustDisturbedBackupSet X h h_b T ξ (closedLoopField f g u_b) ∧
      γ ϑ ∈ superlevelSet X h :=
  robustDisturbedBackupSet_invariant_from_tightenedBackupSet hT hξ hX_sub hsub hh_lip hhb_lip
    hφ_mem hdev hε hε_b hinv_b hex hx hd hd_bd hγ

end Papers.arxiv_2409_07700

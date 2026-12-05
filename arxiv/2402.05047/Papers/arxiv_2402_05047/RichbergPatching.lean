module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Yu, "On the log-hyperconvexity
   index of pseudoconvex Hölder domains in C^n", arXiv:2402.05047,
   https://arxiv.org/abs/2402.05047. Original paper copyright (c) 2025 Tianlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied. See
   Papers/arxiv_2402_05047/README.md. -/

public import Papers.arxiv_2402_05047.HolderBoundaryCover
public import Papers.arxiv_2402_05047.LocalPatching

/-!
# Richberg Finite-Cover Plurisubharmonic Patching on Hölder Boundary Collars

This module combines the normalized finite Hölder boundary cover
(`exists_finite_holderBoundary_cover`) with the local parameterized plurisubharmonic patching
`localLogLogProfile_bounds`) and Richberg finite-cover gluing (`isPlurisubharmonicOn_richbergPatch`,
`exists_add_norm_sq_isPlurisubharmonicOn`) to prove `exists_collar_richberg_family` from Section
2 of Tianlong Yu, *On the log-hyperconvexity
index of pseudoconvex Hölder domains in $\mathbb{C}^n$* (`arXiv:2402.05047`).

## Main declarations

* `Papers.arxiv_2402_05047.exists_collar_richberg_family`: constructs a parameterized family
  `w_fam t` (`0 < t < t_max`) of continuous plurisubharmonic functions on an open boundary collar
  `{z ∈ Ω | Metric.infDist z (frontier Ω) < δ_col}` satisfying
  `-C₄ + τ₀ * Real.log (-Real.log (d z + t)) ≤ w_fam t z ≤ τ₀ * Real.log (-Real.log (d z + t ^ γ))`
  uniformly in `t` and `z`.

## Source correspondence

* `log-hyper.tex` (`arXiv:2402.05047`), Section 2:
  - lines 170–206 (`\label{eq:2.22}`–`\label{eq:2.28}`): `exists_collar_richberg_family`.

## Formalization Notes

None.
-/

public section

open Complex Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2402_05047

section RichbergPatching

private lemma isOpen_image_of_isBiholomorphicOn {n : ℕ}
    {Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {U V S : Set (EuclideanSpace ℂ (Fin n))}
    (hV : IsOpen V) (hS : IsOpen S) (hSU : S ⊆ U)
    (hΦ : IsBiholomorphicOn Φ U V) :
    IsOpen (Φ '' S) := by
  obtain ⟨Ψ, hΨ, hleft, hright⟩ := hΦ.exists_symm
  obtain ⟨hΨd, hΨbij, _⟩ := isBiholomorphicOn_iff.mp hΨ
  obtain ⟨_, hΦbij, _⟩ := isBiholomorphicOn_iff.mp hΦ
  have heq : Φ '' S = V ∩ Ψ ⁻¹' S := by
    ext w
    simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨z, hzS, rfl⟩
      exact ⟨hΦbij.mapsTo (hSU hzS), by simpa only [hleft (hSU hzS)] using hzS⟩
    · rintro ⟨hwV, hΨS⟩
      exact ⟨Ψ w, hΨS, hright hwV⟩
  rw [heq]
  exact hΨd.continuousOn.isOpen_inter_preimage hV hS

private lemma isPlurisubharmonicOn_nonneg_mul_norm_sq {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    IsPlurisubharmonicOn
      (fun z : EuclideanSpace ℂ (Fin n) ↦ ((c * ‖z‖ ^ 2 : ℝ) : EReal)) Set.univ := by
  obtain ⟨M₀, hM₀_pos, _, hM₀_psh⟩ :=
    exists_add_norm_sq_isPlurisubharmonicOn (n := n)
      (contDiff_const (c := (0 : ℝ))) HasCompactSupport.zero
  have hc_div : 0 ≤ c / M₀ := div_nonneg hc hM₀_pos.le
  refine (hM₀_psh.const_mul hc_div).congr fun z _ ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [← EReal.coe_mul, zero_add]
  congr 1
  field_simp [hM₀_pos.ne']

private lemma exists_local_chart_patch_family {n : ℕ} {hn : 1 ≤ n}
    {Ω U U' : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) (hU'_open : IsOpen U') (hU'_sub_U : U' ⊆ U)
    {Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {r γ t₀ δ₀ C₃ : ℝ} {g : EuclideanSpace ℂ (Fin n) → ℝ}
    (hr : 0 < r) (hγ : 1 < γ) (ht₀ : 0 < t₀) (ht₀_le_r : t₀ ≤ r)
    (hg_cont : ContinuousOn g (holderBaseBall hn (10 * r))) (hg0 : g 0 = 0)
    (hΦ : IsBiholomorphicOn Φ U (Metric.ball 0 (10 * r)))
    (hΦ_U' : Φ '' U' = Metric.ball 0 (2 * r))
    (hEq : Φ '' (U ∩ Ω) = holderGraphDomain hn r g 0)
    (hpsc : ∀ s ∈ Set.Icc 0 (10 * r), IsPseudoconvex (holderGraphDomain hn r g s))
    (hgap : ∀ s ∈ Set.Icc 0 r, ∀ t ∈ Set.Ioo 0 t₀,
      t ^ γ ≤ holderRelShiftGap hn r g s t ∧ holderRelShiftGap hn r g s t ≤ t)
    (hcomp : ∀ t ∈ Set.Ioo 0 t₀, ∀ z ∈ U' ∩ Ω, Metric.infDist z (frontier Ω) < δ₀ →
      (0 < Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)) ∧
        Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)) < Real.exp (-1)) ∧
      0 ≤ Real.log (-Real.log (Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)))) -
          Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ∧
      Real.log (-Real.log (Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)))) -
          Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ≤ C₃ ∧
      Real.log (-Real.log (Metric.infDist (Φ z) (frontier (holderGraphDomain hn r g t)))) ≤
        Real.log (-Real.log (Metric.infDist z (frontier Ω) + t ^ γ)) + Real.log 2) :
    let W_col : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | Metric.infDist z (frontier Ω) < δ₀}
    let W_loc : Set (EuclideanSpace ℂ (Fin n)) := Φ '' (W_col ∩ U')
    ∃ (τ' : ℝ) (C : ℝ) (v : ℝ → EuclideanSpace ℂ (Fin n) → ℝ),
      0 < τ' ∧ 1 < C ∧
      ∀ t ∈ Set.Icc 0 (t₀ / 2), ContinuousOn (v t) W_loc ∧
        IsPlurisubharmonicOn (fun w ↦ (v t w : EReal)) W_loc ∧
        ∀ w ∈ W_loc,
          -C / (-Real.log (Metric.infDist w (frontier (holderGraphDomain hn r g t)))) ^ τ' ≤
            v t w ∧
          v t w ≤
            -1 / (-Real.log (Metric.infDist w (frontier (holderGraphDomain hn r g t)))) ^ τ' := by
  intro W_col W_loc
  have hW_col_open : IsOpen W_col :=
    hΩ_open.inter (isOpen_lt (Metric.continuous_infDist_pt (frontier Ω)) continuous_const)
  have hS_open : IsOpen (W_col ∩ U') := hW_col_open.inter hU'_open
  have hS_sub_U : W_col ∩ U' ⊆ U := fun _ hz ↦ hU'_sub_U hz.2
  have hW_loc_open : IsOpen W_loc :=
    isOpen_image_of_isBiholomorphicOn isOpen_ball hS_open hS_sub_U hΦ
  let d : ℝ → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun s w ↦ Metric.infDist w (frontier (holderGraphDomain hn r g s))
  have hw_mem_graph : ∀ w ∈ W_loc, ∀ s : ℝ, 0 ≤ s →
      w ∈ holderGraphDomain hn r g s ∩ Metric.ball 0 (2 * r) := fun w hw s hs ↦ by
    obtain ⟨z, ⟨⟨hzΩ, _⟩, hzU'⟩, rfl⟩ := hw
    refine ⟨?_, hΦ_U' ▸ mem_image_of_mem Φ hzU'⟩
    have h0 : Φ z ∈ holderGraphDomain hn r g 0 := hEq ▸ ⟨z, ⟨hU'_sub_U hzU', hzΩ⟩, rfl⟩
    exact holderGraphDomain_mono_shift hs h0
  have hd_cont : ∀ s ∈ Set.Icc 0 t₀, ContinuousOn (d s) W_loc := fun s _ ↦
    (Metric.continuous_infDist_pt (frontier (holderGraphDomain hn r g s))).continuousOn
  have hd_pos : ∀ s ∈ Set.Icc 0 t₀, ∀ w ∈ W_loc, 0 < d s w := fun s hs w hw ↦ by
    have hs_10r : s ∈ Set.Icc 0 (10 * r) := ⟨hs.1, hs.2.trans (by linarith)⟩
    have hw_dom : w ∈ holderGraphDomain hn r g s := (hw_mem_graph w hw s hs.1).1
    exact (infDist_frontier_eq_infDist_compl_of_isOpen (hpsc s hs_10r).isOpen
      (holderGraphDomain_ne_univ hn r g s) hw_dom).2
  have hd_psh : ∀ s ∈ Set.Icc 0 t₀,
      IsPlurisubharmonicOn (fun w ↦ ((-Real.log (d s w) : ℝ) : EReal)) W_loc := fun s hs ↦ by
    have hs_10r : s ∈ Set.Icc 0 (10 * r) := ⟨hs.1, hs.2.trans (by linarith)⟩
    have hw_sub : W_loc ⊆ holderGraphDomain hn r g s := fun w hw ↦ (hw_mem_graph w hw s hs.1).1
    have hne : (holderGraphDomain hn r g s).Nonempty := nonempty_holderGraphDomain hr hg0 hs.1
    exact ((hpsc s hs_10r).isPlurisubharmonicOn_neg_log_infDist_frontier hne
      (holderGraphDomain_ne_univ hn r g s)).2.mono hw_sub
  have hd_le : ∀ s ∈ Set.Icc 0 (t₀ / 2), ∀ w ∈ W_loc, d s w ≤ Real.exp (-1) := fun s hs w hw ↦ by
    obtain ⟨z, ⟨⟨hzΩ, hdz⟩, hzU'⟩, rfl⟩ := hw
    have ht_half_mem : t₀ / 2 ∈ Set.Ioo 0 t₀ := ⟨half_pos ht₀, half_lt_self ht₀⟩
    have hdt_half_lt : d (t₀ / 2) (Φ z) < Real.exp (-1) :=
      (hcomp (t₀ / 2) ht_half_mem z ⟨hzU', hzΩ⟩ hdz).1.2
    rcases hs.2.eq_or_lt with h_eq | h_lt
    · exact h_eq ▸ hdt_half_lt.le
    · let δs : ℝ := t₀ / 2 - s
      have hδs_pos : 0 < δs := sub_pos.mpr h_lt
      have hδs_t₀ : δs ∈ Set.Ioo 0 t₀ :=
        ⟨hδs_pos, by dsimp only [δs]; linarith [hs.1, ht₀]⟩
      have hδs_mem : δs ∈ Set.Ioo 0 r := ⟨hδs_t₀.1, hδs_t₀.2.trans_le ht₀_le_r⟩
      have hs_r : s ∈ Set.Icc 0 r := ⟨hs.1, hs.2.trans (by linarith)⟩
      have hgap_pos : 0 < holderRelShiftGap hn r g s δs :=
        (Real.rpow_pos_of_pos hδs_pos γ).trans_le (hgap s hs_r δs hδs_t₀).1
      have hsh := infDist_holderGraphDomain_add_relShiftGap_le hr hg_cont hg0 hs_r hδs_mem
        (hw_mem_graph (Φ z) ⟨z, ⟨⟨hzΩ, hdz⟩, hzU'⟩, rfl⟩ s hs.1)
      have hs_add : s + δs = t₀ / 2 := by dsimp only [δs]; ring
      rw [hs_add] at hsh
      linarith
  have hshift : ∀ s ∈ Set.Icc 0 (t₀ / 2), ∀ u ∈ Set.Ioo 0 (t₀ / 2),
      ∃ C ∈ Set.Icc (u ^ γ) u, ∀ w ∈ W_loc, d s w + C ≤ d (s + u) w ∧ d (s + u) w ≤ d s w + u :=
    fun s hs u hu ↦ by
      have hs_r : s ∈ Set.Icc 0 r := ⟨hs.1, hs.2.trans (by linarith)⟩
      have hu_t₀ : u ∈ Set.Ioo 0 t₀ := ⟨hu.1, hu.2.trans (half_lt_self ht₀)⟩
      have hu_r : u ∈ Set.Ioo 0 r := ⟨hu_t₀.1, hu_t₀.2.trans_le ht₀_le_r⟩
      refine ⟨holderRelShiftGap hn r g s u, hgap s hs_r u hu_t₀, fun w hw ↦ ?_⟩
      have hw_mem := hw_mem_graph w hw s hs.1
      exact ⟨infDist_holderGraphDomain_add_relShiftGap_le hr hg_cont hg0 hs_r hu_r hw_mem,
        infDist_holderGraphDomain_le_add_shift hr hg_cont hg0 hs_r ⟨hu_r.1.le, hu_r.2⟩ hw_mem⟩
  obtain ⟨τ', hτ', C, hC, v, hv⟩ :=
    exists_localFamilyPatch hW_loc_open hγ ht₀ hd_cont hd_pos hd_psh hd_le hshift
  exact ⟨τ', C, v, hτ', hC, hv⟩

/-- **Richberg finite-cover boundary-collar family.**
Every nonempty bounded pseudoconvex domain $\Omega \subseteq \mathbb{C}^n$ with Hölder boundary
admits parameters $\delta_{\mathrm{col}} > 0$, $t_{\max} > 0$, $\gamma > 1$, $\tau_0 > 0$,
$C_4 > 0$, and a family $w_t$ ($0 < t < t_{\max}$) of continuous plurisubharmonic functions on
the boundary collar $\{z \in \Omega \mid d_\Omega(z) < \delta_{\mathrm{col}}\}$ satisfying
$-C_4 + \tau_0 \log(-\log(d_\Omega(z) + t)) \le w_t(z) \le
\tau_0 \log(-\log(d_\Omega(z) + t^\gamma))$. -/
theorem exists_collar_richberg_family {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_psc : IsPseudoconvex Ω)
    (hΩ_hold : HasHolderBoundary Ω) :
    ∃ (δ_col t_max γ τ₀ C₄ : ℝ) (w_fam : ℝ → EuclideanSpace ℂ (Fin n) → ℝ),
      0 < δ_col ∧ 0 < t_max ∧ 1 < γ ∧ 0 < τ₀ ∧ 0 < C₄ ∧
      (∀ t ∈ Set.Ioo 0 t_max,
        ContinuousOn (w_fam t) {z ∈ Ω | Metric.infDist z (frontier Ω) < δ_col}) ∧
      (∀ t ∈ Set.Ioo 0 t_max,
        IsPlurisubharmonicOn (fun z ↦ (w_fam t z : EReal))
          {z ∈ Ω | Metric.infDist z (frontier Ω) < δ_col}) ∧
      (∀ t ∈ Set.Ioo 0 t_max, ∀ z ∈ Ω, Metric.infDist z (frontier Ω) < δ_col →
        -C₄ + τ₀ * Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ≤ w_fam t z ∧
          w_fam t z ≤
            τ₀ * Real.log (-Real.log (Metric.infDist z (frontier Ω) + t ^ γ))) := by
  classical
  let hn : 1 ≤ n := hΩ_hold.one_le_dim
  obtain ⟨m, hm, p, U, U', U'', Φ, r, K, β, g, χ, γ, t₀, δ₀, C₃,
    hγ, ht₀, hδ₀, hC₃, hδ₀_t₀, _, _, hU''_cov_col, hj_spec, hgap, hcomp⟩ :=
    exists_finite_holderBoundary_cover hΩ_ne hΩ_bdd hΩ_psc hΩ_hold
  have hfin_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le zero_lt_one hm⟩, Finset.mem_univ _⟩
  let W_col : Set (EuclideanSpace ℂ (Fin n)) :=
    {z ∈ Ω | Metric.infDist z (frontier Ω) < δ₀}
  have hW_col_open : IsOpen W_col :=
    hΩ_psc.isOpen.inter (isOpen_lt (Metric.continuous_infDist_pt (frontier Ω)) continuous_const)
  have hloc_fam : ∀ j : Fin m,
      ∃ (τ' : ℝ) (C : ℝ) (v : ℝ → EuclideanSpace ℂ (Fin n) → ℝ),
        0 < τ' ∧ 1 < C ∧
        ∀ t ∈ Set.Icc 0 (t₀ / 2), ContinuousOn (v t) (Φ j '' (W_col ∩ U' j)) ∧
          IsPlurisubharmonicOn (fun w ↦ (v t w : EReal)) (Φ j '' (W_col ∩ U' j)) ∧
          ∀ w ∈ Φ j '' (W_col ∩ U' j),
            -C / (-Real.log (Metric.infDist w
                (frontier (holderGraphDomain hn (r j) (g j) t)))) ^ τ' ≤ v t w ∧
            v t w ≤
              -1 / (-Real.log (Metric.infDist w
                (frontier (holderGraphDomain hn (r j) (g j) t)))) ^ τ' := fun j ↦ by
    obtain ⟨_, _, _, hU'o, _, _, _, _, _, hU'U, hrj, ht₀_rj, hβ0, _, _, hΦj, _, hΦjU',
      hgj, hgj0, hEqj, hpscj, _, _, _, _, _⟩ := hj_spec j
    exact exists_local_chart_patch_family hΩ_psc.isOpen hU'o hU'U hrj hγ ht₀ ht₀_rj
      (hgj.continuousOn hβ0) hgj0 hΦj hΦjU' hEqj hpscj (hgap j) (hcomp j)
  choose τ_j C_j v_j hτ_pos hC_gt1 hv_spec using hloc_fam
  let τ₀ : ℝ := Finset.univ.inf' hfin_ne τ_j
  have hτ₀_pos : 0 < τ₀ := (Finset.lt_inf'_iff hfin_ne).mpr fun j _ ↦ hτ_pos j
  have hτ₀_le : ∀ j : Fin m, τ₀ ≤ τ_j j :=
    fun j ↦ Finset.inf'_le τ_j (Finset.mem_univ j)
  let t_max : ℝ := t₀ / 2
  have ht_max_pos : 0 < t_max := half_pos ht₀
  let ψ_raw : Fin m → ℝ → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun j t w ↦ -Real.log (-(-(-v_j j t w) ^ (τ₀ / τ_j j)))
  let ψ_pull : Fin m → ℝ → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun j t z ↦ ψ_raw j t (Φ j z)
  let C_log : ℝ := Finset.univ.sup' hfin_ne fun j ↦ (τ₀ / τ_j j) * Real.log (C_j j)
  have hC_log_pos : 0 < C_log := by
    let j₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le zero_lt_one hm⟩
    have hj₀_pos : 0 < (τ₀ / τ_j j₀) * Real.log (C_j j₀) :=
      mul_pos (div_pos hτ₀_pos (hτ_pos j₀)) (Real.log_pos (hC_gt1 j₀))
    exact hj₀_pos.trans_le
      (Finset.le_sup' (fun j ↦ (τ₀ / τ_j j) * Real.log (C_j j)) (Finset.mem_univ j₀))
  have hψ_loc_props : ∀ j : Fin m, ∀ t ∈ Set.Ioo 0 t_max,
      ContinuousOn (ψ_pull j t) (W_col ∩ U' j) ∧
      IsPlurisubharmonicOn (fun z ↦ (ψ_pull j t z : EReal)) (W_col ∩ U' j) ∧
      ∀ z ∈ W_col ∩ U' j,
        -C_log + τ₀ * Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ≤ ψ_pull j t z ∧
        ψ_pull j t z ≤
          τ₀ * C₃ + τ₀ * Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ∧
        ψ_pull j t z ≤
          τ₀ * Real.log 2 +
            τ₀ * Real.log (-Real.log (Metric.infDist z (frontier Ω) + t ^ γ)) := by
    intro j t ht
    have ht_Icc : t ∈ Set.Icc 0 (t₀ / 2) := ⟨ht.1.le, ht.2.le⟩
    have ht_t₀ : t ∈ Set.Ioo 0 t₀ := ⟨ht.1, ht.2.trans (half_lt_self ht₀)⟩
    obtain ⟨_, _, _, hU'o, _, _, _, _, _, hU'U, hrj, _, _, _, _, hΦj, _, _, _, _, _, _,
      _, _, _, _, _⟩ := hj_spec j
    obtain ⟨hv_cont, hv_psh, hv_bds⟩ := hv_spec j t ht_Icc
    let W_loc_j : Set (EuclideanSpace ℂ (Fin n)) := Φ j '' (W_col ∩ U' j)
    let d_tj : EuclideanSpace ℂ (Fin n) → ℝ :=
      fun w ↦ Metric.infDist w (frontier (holderGraphDomain hn (r j) (g j) t))
    have hd_pos : ∀ w ∈ W_loc_j, 0 < d_tj w := by
      rintro _ ⟨z, ⟨⟨hzΩ, hdz⟩, hzU'⟩, rfl⟩
      exact (hcomp j t ht_t₀ z ⟨hzU', hzΩ⟩ hdz).1.1
    have hd_lt1 : ∀ w ∈ W_loc_j, d_tj w < 1 := by
      rintro _ ⟨z, ⟨⟨hzΩ, hdz⟩, hzU'⟩, rfl⟩
      exact (hcomp j t ht_t₀ z ⟨hzU', hzΩ⟩ hdz).1.2.trans
        (Real.exp_lt_one_iff.mpr (by norm_num))
    obtain ⟨_, _, _, hψ_cont, hψ_psh, hψ_bds⟩ :=
      localLogLogProfile_bounds (hC_gt1 j) hτ₀_pos (hτ₀_le j) hv_cont hv_psh hd_pos hd_lt1 hv_bds
    have hW_loc_open : IsOpen W_loc_j :=
      isOpen_image_of_isBiholomorphicOn isOpen_ball (hW_col_open.inter hU'o)
        (fun _ hz ↦ hU'U hz.2) hΦj
    have hΦ_diff : DifferentiableOn ℂ (Φ j) (W_col ∩ U' j) :=
      (isBiholomorphicOn_iff.mp hΦj).1.mono (fun _ hz ↦ hU'U hz.2)
    have hΦ_maps : MapsTo (Φ j) (W_col ∩ U' j) W_loc_j := mapsTo_image (Φ j) (W_col ∩ U' j)
    obtain ⟨hpull_cont, hpull_psh⟩ := isPlurisubharmonicOn_comp_differentiableOn
      (hW_col_open.inter hU'o) hW_loc_open hΦ_diff hΦ_maps hψ_cont hψ_psh
    refine ⟨hpull_cont, hpull_psh, fun z hz ↦ ?_⟩
    have hψz := hψ_bds (Φ j z) (mem_image_of_mem (Φ j) hz)
    obtain ⟨_, h0_le, hle_C₃, hle_tγ⟩ := hcomp j t ht_t₀ z ⟨hz.2, hz.1.1⟩ hz.1.2
    have hCj_le : (τ₀ / τ_j j) * Real.log (C_j j) ≤ C_log :=
      Finset.le_sup' (fun i ↦ (τ₀ / τ_j i) * Real.log (C_j i)) (Finset.mem_univ j)
    have hmul_lo : τ₀ * Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ≤
        τ₀ * Real.log (-Real.log (d_tj (Φ j z))) :=
      mul_le_mul_of_nonneg_left (by linarith) hτ₀_pos.le
    have hmul_hi₁ : τ₀ * Real.log (-Real.log (d_tj (Φ j z))) ≤
        τ₀ * Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) + τ₀ * C₃ := by
      have h1 : Real.log (-Real.log (d_tj (Φ j z))) ≤
          Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) + C₃ := by linarith
      linarith [mul_le_mul_of_nonneg_left h1 hτ₀_pos.le]
    have hmul_hi₂ : τ₀ * Real.log (-Real.log (d_tj (Φ j z))) ≤
        τ₀ * Real.log (-Real.log (Metric.infDist z (frontier Ω) + t ^ γ)) + τ₀ * Real.log 2 := by
      linarith [mul_le_mul_of_nonneg_left hle_tγ hτ₀_pos.le]
    exact ⟨by linarith [hψz.1], by linarith [hψz.2], by linarith [hψz.2]⟩
  let C_bump : ℝ := C_log + τ₀ * C₃ + 1
  have hC_bump_pos : 0 < C_bump := by dsimp [C_bump]; nlinarith
  let η : Fin m → EuclideanSpace ℂ (Fin n) → ℝ := fun j z ↦ C_bump * χ j z
  have hM_j : ∀ j : Fin m, ∃ M : ℝ, 0 < M ∧
      IsPlurisubharmonicOn (fun z ↦ ((η j z + M * ‖z‖ ^ 2 : ℝ) : EReal)) Set.univ := fun j ↦ by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hχ_cd, hχ_supp, _, _, _⟩ := hj_spec j
    have hη_cd : ContDiff ℝ 2 (η j) := contDiff_const.mul hχ_cd
    have hη_supp : HasCompactSupport (η j) := hχ_supp.mul_left
    obtain ⟨M, hM_pos, _, hM_psh⟩ := exists_add_norm_sq_isPlurisubharmonicOn hη_cd hη_supp
    exact ⟨M, hM_pos, hM_psh⟩
  choose M_j hM_j_pos hM_j_psh using hM_j
  let M : ℝ := Finset.univ.sup' hfin_ne M_j
  have hM_le : ∀ j : Fin m, M_j j ≤ M := fun j ↦ Finset.le_sup' M_j (Finset.mem_univ j)
  have hM_pos : 0 < M := by
    let j₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le zero_lt_one hm⟩
    exact (hM_j_pos j₀).trans_le (hM_le j₀)
  have hηM_cont : ∀ j : Fin m, Continuous fun z ↦ η j z + M * ‖z‖ ^ 2 := fun j ↦ by
    have hχ_cd := (hj_spec j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (continuous_const.mul hχ_cd.continuous).add
      (continuous_const.mul (continuous_norm.pow 2))
  have hηM_psh : ∀ j : Fin m,
      IsPlurisubharmonicOn (fun z ↦ ((η j z + M * ‖z‖ ^ 2 : ℝ) : EReal)) Set.univ := fun j ↦ by
    have hsub_nn : 0 ≤ M - M_j j := sub_nonneg.mpr (hM_le j)
    have hrem_psh := isPlurisubharmonicOn_nonneg_mul_norm_sq (n := n) hsub_nn
    exact ((hM_j_psh j).add hrem_psh).congr fun z _ ↦ by
      dsimp only [Pi.add_apply]
      rw [← EReal.coe_add]
      congr 1
      ring
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_ball (0 : EuclideanSpace ℂ (Fin n))
  let R_Ω : ℝ := max R₀ 1
  have hR_Ω_pos : 0 < R_Ω := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΩ_ball : Ω ⊆ Metric.ball 0 R_Ω := hR₀.trans (ball_subset_ball (le_max_left _ _))
  let C_shift : ℝ := C_bump + M * R_Ω ^ 2 + τ₀ * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_shift_pos : 0 < C_shift := by dsimp [C_shift]; positivity
  let C₄ : ℝ := C_log + C_shift
  have hC₄_pos : 0 < C₄ := add_pos hC_log_pos hC_shift_pos
  let f : ℝ → Fin m → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun t j z ↦ ψ_pull j t z + (η j z + M * ‖z‖ ^ 2)
  let w_fam : ℝ → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun t z ↦ richbergPatch U' (f t) z - C_shift
  have hU'_open : ∀ j : Fin m, IsOpen (U' j) := fun j ↦ (hj_spec j).2.2.2.1
  have hW_cov : W_col ⊆ ⋃ j, U' j := fun z hz ↦ by
    obtain ⟨j, hj⟩ := hU''_cov_col z hz.1 hz.2
    have hcl_sub : closure (U'' j) ⊆ U' j := (hj_spec j).2.2.2.2.2.2.1
    exact mem_iUnion.mpr ⟨j, hcl_sub (subset_closure hj)⟩
  have hrich_raw : ∀ t ∈ Set.Ioo 0 t_max,
      ContinuousOn (richbergPatch U' (f t)) W_col ∧
      IsPlurisubharmonicOn (fun z ↦ (richbergPatch U' (f t) z : EReal)) W_col := by
    intro t ht
    refine isPlurisubharmonicOn_richbergPatch hU'_open hW_col_open hW_cov ?_ ?_ ?_
    · intro j
      exact ((hψ_loc_props j t ht).1.add
        ((hηM_cont j).continuousOn.mono (subset_univ _))).congr fun _ _ ↦ rfl
    · intro j
      exact ((hψ_loc_props j t ht).2.1.add
        ((hηM_psh j).mono (subset_univ _))).congr fun z _ ↦ by
          dsimp only [f, Pi.add_apply]
          rw [← EReal.coe_add]
    · intro z hz
      obtain ⟨k, hzk⟩ := hU''_cov_col z hz.1 hz.2
      have hU''k_open : IsOpen (U'' k) := (hj_spec k).2.2.1
      have hzk_U' : z ∈ U' k := (hj_spec k).2.2.2.2.2.2.1 (subset_closure hzk)
      refine ⟨k, hzk_U', fun i hzi_not ↦ ?_⟩
      have hχi_tsupp : tsupport (χ i) ⊆ U' i :=
        (hj_spec i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hzi_not_ts : z ∉ tsupport (χ i) := fun hmem ↦ hzi_not (hχi_tsupp hmem)
      have hχi_ev : χ i =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hzi_not_ts
      have hU''k_ev : ∀ᶠ w in 𝓝 z, w ∈ U'' k := hU''k_open.mem_nhds hzk
      filter_upwards [hχi_ev, hU''k_ev] with w hw_zero hw_U''k hw_mem
      have hw_χk : χ k w = 1 :=
        (hj_spec k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 w (subset_closure hw_U''k)
      have hw_k_mem : w ∈ W_col ∩ U' k :=
        ⟨hw_mem.1, (hj_spec k).2.2.2.2.2.2.1 (subset_closure hw_U''k)⟩
      have hbi := (hψ_loc_props i t ht).2.2 w hw_mem
      have hbk := (hψ_loc_props k t ht).2.2 w hw_k_mem
      have hw_zero' : χ i w = 0 := hw_zero
      change f t i w < f t k w
      dsimp only [f, η, C_bump]
      rw [hw_zero', hw_χk, mul_zero, mul_one, zero_add]
      linarith [hbi.2.1, hbk.1]
  refine ⟨δ₀, t_max, γ, τ₀, C₄, w_fam, hδ₀, ht_max_pos, hγ, hτ₀_pos, hC₄_pos, ?_, ?_, ?_⟩
  · intro t ht
    exact (hrich_raw t ht).1.sub continuousOn_const
  · intro t ht
    exact ((hrich_raw t ht).2.add (isPlurisubharmonicOn_coe_const (-C_shift) W_col)).congr
      fun z _ ↦ by
        dsimp only [w_fam, Pi.add_apply]
        rw [← EReal.coe_add, sub_eq_add_neg]
  · intro t ht z hzΩ hdz
    have hzW : z ∈ W_col := ⟨hzΩ, hdz⟩
    obtain ⟨j₀, hzj₀_U''⟩ := hU''_cov_col z hzΩ hdz
    have hzj₀_U' : z ∈ U' j₀ := (hj_spec j₀).2.2.2.2.2.2.1 (subset_closure hzj₀_U'')
    have hχj₀_nn : 0 ≤ χ j₀ z :=
      ((hj_spec j₀).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z).1
    have hfj₀_lo : -C_log + τ₀ * Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ≤
        f t j₀ z := by
      have hb := (hψ_loc_props j₀ t ht).2.2 z ⟨hzW, hzj₀_U'⟩
      dsimp only [f, η]
      nlinarith [sq_nonneg ‖z‖]
    have hpatch_lo : -C_log + τ₀ * Real.log (-Real.log (Metric.infDist z (frontier Ω) + t)) ≤
        richbergPatch U' (f t) z := hfj₀_lo.trans (le_richbergPatch (f t) hzj₀_U')
    have hpatch_hi : richbergPatch U' (f t) z ≤
        C_shift + τ₀ * Real.log (-Real.log (Metric.infDist z (frontier Ω) + t ^ γ)) := by
      refine richbergPatch_le ⟨j₀, hzj₀_U'⟩ fun j hzj_U' ↦ ?_
      have hb := (hψ_loc_props j t ht).2.2 z ⟨hzW, hzj_U'⟩
      have hχj_le1 : χ j z ≤ 1 :=
        ((hj_spec j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 z).2
      have hznorm : ‖z‖ ≤ R_Ω := (mem_ball_zero_iff.mp (hΩ_ball hzΩ)).le
      have hzsq : ‖z‖ ^ 2 ≤ R_Ω ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg z) hznorm 2
      dsimp only [f, η, C_shift]
      nlinarith [mul_le_mul_of_nonneg_left hχj_le1 hC_bump_pos.le,
        mul_le_mul_of_nonneg_left hzsq hM_pos.le]
    dsimp only [w_fam, C₄]
    exact ⟨by linarith, by linarith⟩

end RichbergPatching

end Papers.arxiv_2402_05047

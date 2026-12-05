module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tetiana M. Osipchuk, "On weakly $1$-convex
   and weakly $1$-semiconvex sets", arXiv:2412.01022, https://arxiv.org/abs/2412.01022. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01022.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Topological Properties of $1$-Nonconvexity and $1$-Nonsemiconvexity Sets

Formalization of Section 2 (Lemma 1, Theorems 1–4, Corollaries 1–2, Propositions 1–2) and the
planar ($n = 2$) topological specializations of Section 1 (Lemmas 3(a), 4(a), and 6) from
Tetiana M. Osipchuk, *On weakly $1$-convex and weakly $1$-semiconvex sets*.

## Main declarations

- `Papers.arxiv_2412_01022.lemm1_ray` / `lemm1_line`: uniform ball radius $d(y) > 0$ along
  every ray $\eta_\alpha(y)$ (respectively straight line $\gamma_\alpha(y)$) for $y \in
  E^\diamondsuit$ (respectively $y \in E^\triangle$).
- `Papers.arxiv_2412_01022.theor6` / `corol1`: openness and weak $1$-semiconvexity of
  $E^\diamondsuit$ for open weakly $1$-semiconvex $E \subset \mathbb{R}^n$.
- `Papers.arxiv_2412_01022.theor6_2` / `corol1_1`: openness and weak $1$-convexity of
  $E^\triangle$ for open weakly $1$-convex $E \subset \mathbb{R}^n$.
- `Papers.arxiv_2412_01022.theor8` / `theor9`: boundary ray (respectively straight line)
  barrier families on $\partial E^\diamondsuit$ (respectively $\partial E^\triangle$).
- `Papers.arxiv_2412_01022.lemm3_a`, `lemm4_a`: planar ($n = 2$) corollaries stated in
  Section 1.

## Source correspondence

- Section 1 (`Osipchuk_arxiv_2024.tex`, `arXiv:2412.01022`,
  lines 157–186): Lemma 3(a), Lemma 4(a).
- Section 2 (`Osipchuk_arxiv_2024.tex`, lines 216–345): Lemma 1, Theorem 1, Corollary 1, Theorem 2,
  Corollary 2, Proposition 1, Proposition 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_01022

/-! ### Uniform Ball Radius Along Rays and Lines (Lemma 1) -/

/-- Lemma 1 (`\label{lemm1}`, ray version): if $E \subset \mathbb{R}^n$ is open and
$y \in E^\diamondsuit$, then there exists $d > 0$ (depending only on $y$ and $E$) such that for
every unit direction $\alpha \in S^{n-1}$ there is a point $x \in \eta_\alpha(y) \cap E$ with
$U(x, d) \subset E$. -/
theorem lemm1_ray {n : ℕ} {E : Set (Euc n)} (hE : IsOpen E)
    {y : Euc n} (hy : y ∈ nonsemiconvexityPoints E) :
    ∃ d : ℝ, 0 < d ∧ ∀ α ∈ unitSphere n,
      ∃ x ∈ ray y α ∩ E, Metric.ball x d ⊆ E := by
  classical
  rcases mem_nonsemiconvexityPoints_iff.mp hy with ⟨hy_not_E, hy_ray⟩
  by_cases hne : (unitSphere n).Nonempty
  · have hchoice : ∀ α : Euc n, α ∈ unitSphere n →
        ∃ (t : ℝ) (ε : ℝ), 0 < t ∧ 0 < ε ∧ t • α + y ∈ E ∧ Metric.ball (t • α + y) ε ⊆ E := by
      intro α hα
      obtain ⟨z, hz_ray, hz_E⟩ := hy_ray α hα
      rcases mem_ray_iff.mp hz_ray with ⟨t, ht_nonneg, rfl⟩
      have ht_pos : 0 < t := by
        refine lt_of_le_of_ne ht_nonneg ?_
        rintro rfl
        rw [zero_smul, zero_add] at hz_E
        exact hy_not_E hz_E
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hE (t • α + y) hz_E
      exact ⟨t, ε, ht_pos, hε_pos, hz_E, hε_ball⟩
    let t : Euc n → ℝ := fun α ↦ if hα : α ∈ unitSphere n then (hchoice α hα).choose else 1
    let ε : Euc n → ℝ :=
      fun α ↦ if hα : α ∈ unitSphere n then (hchoice α hα).choose_spec.choose else 1
    have ht_pos : ∀ α ∈ unitSphere n, 0 < t α := by
      intro α hα
      simp only [t, hα, ↓reduceDIte]
      exact (hchoice α hα).choose_spec.choose_spec.1
    have hε_pos : ∀ α ∈ unitSphere n, 0 < ε α := by
      intro α hα
      simp only [ε, hα, ↓reduceDIte]
      exact (hchoice α hα).choose_spec.choose_spec.2.1
    have hε_ball : ∀ α ∈ unitSphere n, Metric.ball (t α • α + y) (ε α) ⊆ E := by
      intro α hα
      simp only [t, ε, hα, ↓reduceDIte]
      exact (hchoice α hα).choose_spec.choose_spec.2.2.2
    have hcomp : IsCompact (unitSphere n) := by
      rw [unitSphere_def]
      exact isCompact_sphere (0 : Euc n) 1
    obtain ⟨s, hs_sub, hs_cov⟩ := hcomp.elim_nhds_subcover
      (fun α ↦ Metric.ball α (ε α / (2 * t α)))
      (fun α hα ↦ Metric.ball_mem_nhds α
        (div_pos (hε_pos α hα) (mul_pos two_pos (ht_pos α hα))))
    have hs_ne : s.Nonempty := by
      rcases hne with ⟨α₀, hα₀⟩
      obtain ⟨α, hαs, _⟩ := Set.mem_iUnion₂.mp (hs_cov hα₀)
      exact ⟨α, hαs⟩
    let d : ℝ := s.inf' hs_ne (fun α ↦ ε α / 2)
    have hd_pos : 0 < d :=
      (Finset.lt_inf'_iff hs_ne).mpr fun α hαs ↦
        half_pos (hε_pos α (hs_sub α (Finset.mem_coe.mpr hαs)))
    refine ⟨d, hd_pos, fun β hβ ↦ ?_⟩
    obtain ⟨α, hαs, hβα⟩ := Set.mem_iUnion₂.mp (hs_cov hβ)
    have hα_sph : α ∈ unitSphere n := hs_sub α (Finset.mem_coe.mpr hαs)
    have hdist_βα : ‖β - α‖ < ε α / (2 * t α) := by
      simpa [dist_eq_norm] using hβα
    let x : Euc n := t α • β + y
    have hball_sub : Metric.ball x d ⊆ Metric.ball (t α • α + y) (ε α) := by
      intro w hw
      rw [Metric.mem_ball] at hw ⊢
      have h_xz : dist x (t α • α + y) < ε α / 2 := by
        have hsub_eq : x - (t α • α + y) = t α • (β - α) := by
          simp only [x, add_sub_add_right_eq_sub, smul_sub]
        rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (ht_pos α hα_sph).le]
        calc t α * ‖β - α‖
            < t α * (ε α / (2 * t α)) :=
              mul_lt_mul_of_pos_left hdist_βα (ht_pos α hα_sph)
          _ = ε α / 2 := by
              field_simp [(ht_pos α hα_sph).ne']
      have hd_le : d ≤ ε α / 2 := Finset.inf'_le (fun a ↦ ε a / 2) hαs
      calc dist w (t α • α + y)
          ≤ dist w x + dist x (t α • α + y) := dist_triangle w x (t α • α + y)
        _ < d + ε α / 2 := add_lt_add hw h_xz
        _ ≤ ε α / 2 + ε α / 2 := add_le_add_left hd_le (ε α / 2)
        _ = ε α := add_halves (ε α)
    have hball_E : Metric.ball x d ⊆ E := hball_sub.trans (hε_ball α hα_sph)
    have hx_E : x ∈ E := hball_E (Metric.mem_ball_self hd_pos)
    exact ⟨x, ⟨add_smul_mem_ray y β (ht_pos α hα_sph).le, hx_E⟩, hball_E⟩
  · refine ⟨1, zero_lt_one, fun α hα ↦ False.elim (hne ⟨α, hα⟩)⟩

/-- Lemma 1 (`\label{lemm1}`, straight line version): if $E \subset \mathbb{R}^n$ is open and
$y \in E^\triangle$, then there exists $d > 0$ (depending only on $y$ and $E$) such that for
every unit direction $\alpha \in S^{n-1}$ there is a point $x \in \gamma_\alpha(y) \cap E$ with
$U(x, d) \subset E$. -/
theorem lemm1_line {n : ℕ} {E : Set (Euc n)} (hE : IsOpen E)
    {y : Euc n} (hy : y ∈ nonconvexityPoints E) :
    ∃ d : ℝ, 0 < d ∧ ∀ α ∈ unitSphere n,
      ∃ x ∈ line y α ∩ E, Metric.ball x d ⊆ E := by
  classical
  rcases mem_nonconvexityPoints_iff.mp hy with ⟨hy_not_E, hy_line⟩
  by_cases hne : (unitSphere n).Nonempty
  · have hchoice : ∀ α : Euc n, α ∈ unitSphere n →
        ∃ (t : ℝ) (ε : ℝ), t ≠ 0 ∧ 0 < ε ∧ t • α + y ∈ E ∧ Metric.ball (t • α + y) ε ⊆ E := by
      intro α hα
      obtain ⟨z, hz_line, hz_E⟩ := hy_line α hα
      rcases mem_line_iff.mp hz_line with ⟨t, rfl⟩
      have ht_ne : t ≠ 0 := by
        rintro rfl
        rw [zero_smul, zero_add] at hz_E
        exact hy_not_E hz_E
      obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hE (t • α + y) hz_E
      exact ⟨t, ε, ht_ne, hε_pos, hz_E, hε_ball⟩
    let t : Euc n → ℝ := fun α ↦ if hα : α ∈ unitSphere n then (hchoice α hα).choose else 1
    let ε : Euc n → ℝ :=
      fun α ↦ if hα : α ∈ unitSphere n then (hchoice α hα).choose_spec.choose else 1
    have ht_ne : ∀ α ∈ unitSphere n, t α ≠ 0 := by
      intro α hα
      simp only [t, hα, ↓reduceDIte]
      exact (hchoice α hα).choose_spec.choose_spec.1
    have hε_pos : ∀ α ∈ unitSphere n, 0 < ε α := by
      intro α hα
      simp only [ε, hα, ↓reduceDIte]
      exact (hchoice α hα).choose_spec.choose_spec.2.1
    have hε_ball : ∀ α ∈ unitSphere n, Metric.ball (t α • α + y) (ε α) ⊆ E := by
      intro α hα
      simp only [t, ε, hα, ↓reduceDIte]
      exact (hchoice α hα).choose_spec.choose_spec.2.2.2
    have hcomp : IsCompact (unitSphere n) := by
      rw [unitSphere_def]
      exact isCompact_sphere (0 : Euc n) 1
    obtain ⟨s, hs_sub, hs_cov⟩ := hcomp.elim_nhds_subcover
      (fun α ↦ Metric.ball α (ε α / (2 * |t α|)))
      (fun α hα ↦ Metric.ball_mem_nhds α
        (div_pos (hε_pos α hα) (mul_pos two_pos (abs_pos.mpr (ht_ne α hα)))))
    have hs_ne : s.Nonempty := by
      rcases hne with ⟨α₀, hα₀⟩
      obtain ⟨α, hαs, _⟩ := Set.mem_iUnion₂.mp (hs_cov hα₀)
      exact ⟨α, hαs⟩
    let d : ℝ := s.inf' hs_ne (fun α ↦ ε α / 2)
    have hd_pos : 0 < d :=
      (Finset.lt_inf'_iff hs_ne).mpr fun α hαs ↦
        half_pos (hε_pos α (hs_sub α (Finset.mem_coe.mpr hαs)))
    refine ⟨d, hd_pos, fun β hβ ↦ ?_⟩
    obtain ⟨α, hαs, hβα⟩ := Set.mem_iUnion₂.mp (hs_cov hβ)
    have hα_sph : α ∈ unitSphere n := hs_sub α (Finset.mem_coe.mpr hαs)
    have htabs_pos : 0 < |t α| := abs_pos.mpr (ht_ne α hα_sph)
    have hdist_βα : ‖β - α‖ < ε α / (2 * |t α|) := by
      simpa [dist_eq_norm] using hβα
    let x : Euc n := t α • β + y
    have hball_sub : Metric.ball x d ⊆ Metric.ball (t α • α + y) (ε α) := by
      intro w hw
      rw [Metric.mem_ball] at hw ⊢
      have h_xz : dist x (t α • α + y) < ε α / 2 := by
        have hsub_eq : x - (t α • α + y) = t α • (β - α) := by
          simp only [x, add_sub_add_right_eq_sub, smul_sub]
        rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs]
        calc |t α| * ‖β - α‖
            < |t α| * (ε α / (2 * |t α|)) :=
              mul_lt_mul_of_pos_left hdist_βα htabs_pos
          _ = ε α / 2 := by
              field_simp [htabs_pos.ne']
      have hd_le : d ≤ ε α / 2 := Finset.inf'_le (fun a ↦ ε a / 2) hαs
      calc dist w (t α • α + y)
          ≤ dist w x + dist x (t α • α + y) := dist_triangle w x (t α • α + y)
        _ < d + ε α / 2 := add_lt_add hw h_xz
        _ ≤ ε α / 2 + ε α / 2 := add_le_add_left hd_le (ε α / 2)
        _ = ε α := add_halves (ε α)
    have hball_E : Metric.ball x d ⊆ E := hball_sub.trans (hε_ball α hα_sph)
    have hx_E : x ∈ E := hball_E (Metric.mem_ball_self hd_pos)
    exact ⟨x, ⟨add_smul_mem_line y β (t α), hx_E⟩, hball_E⟩
  · refine ⟨1, zero_lt_one, fun α hα ↦ False.elim (hne ⟨α, hα⟩)⟩

/-! ### Openness and Weak $1$-(Semi)convexity of $E^\diamondsuit$ and $E^\triangle$ -/

/-- Theorem 1: if $E \subset \mathbb{R}^n$ is an open weakly $1$-semiconvex
set (in particular, $E \in \mathbf{WS}^n_1 \setminus \mathbf{S}^n_1$), then $E^\diamondsuit$ is
open. -/
theorem theor6 {n : ℕ} {E : Set (Euc n)}
    (hE : IsWeaklyMSemiconvexOpen 1 E) :
    IsOpen (nonsemiconvexityPoints E) := by
  rw [isWeaklyMSemiconvexOpen_one_iff] at hE
  rcases hE with ⟨hE_open, hE_bdry⟩
  rw [Metric.isOpen_iff]
  intro y hy
  rcases mem_nonsemiconvexityPoints_iff.mp hy with ⟨hy_not_E, hy_ray⟩
  have hy_not_clos : y ∉ closure E := by
    intro hy_clos
    have hy_front : y ∈ frontier E := by
      rw [hE_open.frontier_eq]
      exact ⟨hy_clos, hy_not_E⟩
    obtain ⟨α, hα, hdisj⟩ := hE_bdry y hy_front
    obtain ⟨x, hx_ray, hx_E⟩ := hy_ray α hα
    exact Set.disjoint_left.mp hdisj hx_ray hx_E
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ :=
    Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy_not_clos
  obtain ⟨d, hd_pos, hd_prop⟩ := lemm1_ray hE_open hy
  refine ⟨min ε₁ d, lt_min hε₁_pos hd_pos, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball] at hz
  have hz_not_E : z ∉ E := by
    have hz_ball₁ : z ∈ Metric.ball y ε₁ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le hz (min_le_left ε₁ d))
    have hz_not_clos : z ∉ closure E := hε₁_ball hz_ball₁
    exact fun hz_E ↦ hz_not_clos (subset_closure hz_E)
  rw [mem_nonsemiconvexityPoints_iff]
  refine ⟨hz_not_E, fun α hα ↦ ?_⟩
  obtain ⟨x, ⟨hx_ray, _⟩, hx_ball⟩ := hd_prop α hα
  rcases mem_ray_iff.mp hx_ray with ⟨t, ht_nonneg, rfl⟩
  refine ⟨t • α + z, add_smul_mem_ray z α ht_nonneg, hx_ball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← dist_eq_norm]
  exact lt_of_lt_of_le hz (min_le_right ε₁ d)

/-- Corollary 1: if $E \subset \mathbb{R}^n$ is an open weakly $1$-semiconvex
set (in particular, $E \in \mathbf{WS}^n_1 \setminus \mathbf{S}^n_1$), then $E^\diamondsuit$ is
weakly $1$-semiconvex. -/
theorem corol1 {n : ℕ} {E : Set (Euc n)}
    (hE : IsWeaklyMSemiconvexOpen 1 E) :
    IsWeaklyMSemiconvexOpen 1 (nonsemiconvexityPoints E) := by
  have hopen : IsOpen (nonsemiconvexityPoints E) := theor6 hE
  have hE_open : IsOpen E := (isWeaklyMSemiconvexOpen_one_iff.mp hE).1
  rw [isWeaklyMSemiconvexOpen_one_iff]
  refine ⟨hopen, fun y hy ↦ ?_⟩
  rw [hopen.frontier_eq] at hy
  have hy_not_E : y ∉ E := by
    have hclos_sub : closure (nonsemiconvexityPoints E) ⊆ Eᶜ :=
      hE_open.isClosed_compl.closure_subset_iff.mpr (nonsemiconvexityPoints_subset_compl E)
    exact hclos_sub hy.1
  have hnot_all : ¬ ∀ α ∈ unitSphere n, (ray y α ∩ E).Nonempty := by
    intro hall
    exact hy.2 (mem_nonsemiconvexityPoints_iff.mpr ⟨hy_not_E, hall⟩)
  push Not at hnot_all
  obtain ⟨α, hα, hemp⟩ := hnot_all
  refine ⟨α, hα, Set.disjoint_left.mpr fun z hz_ray hz_ns ↦ ?_⟩
  obtain ⟨w, hw_ray, hw_E⟩ := (mem_nonsemiconvexityPoints_iff.mp hz_ns).2 α hα
  have hw_ray_y : w ∈ ray y α := ray_sub_subset_ray hz_ray hw_ray
  have h_nonempty : (ray y α ∩ E).Nonempty := ⟨w, hw_ray_y, hw_E⟩
  rw [hemp] at h_nonempty
  exact Set.not_nonempty_empty h_nonempty

/-- Theorem 2: if $E \subset \mathbb{R}^n$ is an open weakly $1$-convex set
(in particular, $E \in \mathbf{WC}^n_1 \setminus \mathbf{C}^n_1$), then $E^\triangle$ is
open. -/
theorem theor6_2 {n : ℕ} {E : Set (Euc n)}
    (hE : IsWeaklyMConvexOpen 1 E) :
    IsOpen (nonconvexityPoints E) := by
  rw [isWeaklyMConvexOpen_one_iff] at hE
  rcases hE with ⟨hE_open, hE_bdry⟩
  rw [Metric.isOpen_iff]
  intro y hy
  rcases mem_nonconvexityPoints_iff.mp hy with ⟨hy_not_E, hy_line⟩
  have hy_not_clos : y ∉ closure E := by
    intro hy_clos
    have hy_front : y ∈ frontier E := by
      rw [hE_open.frontier_eq]
      exact ⟨hy_clos, hy_not_E⟩
    obtain ⟨α, hα, hdisj⟩ := hE_bdry y hy_front
    obtain ⟨x, hx_line, hx_E⟩ := hy_line α hα
    exact Set.disjoint_left.mp hdisj hx_line hx_E
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ :=
    Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy_not_clos
  obtain ⟨d, hd_pos, hd_prop⟩ := lemm1_line hE_open hy
  refine ⟨min ε₁ d, lt_min hε₁_pos hd_pos, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball] at hz
  have hz_not_E : z ∉ E := by
    have hz_ball₁ : z ∈ Metric.ball y ε₁ :=
      Metric.mem_ball.mpr (lt_of_lt_of_le hz (min_le_left ε₁ d))
    have hz_not_clos : z ∉ closure E := hε₁_ball hz_ball₁
    exact fun hz_E ↦ hz_not_clos (subset_closure hz_E)
  rw [mem_nonconvexityPoints_iff]
  refine ⟨hz_not_E, fun α hα ↦ ?_⟩
  obtain ⟨x, ⟨hx_line, _⟩, hx_ball⟩ := hd_prop α hα
  rcases mem_line_iff.mp hx_line with ⟨t, rfl⟩
  refine ⟨t • α + z, add_smul_mem_line z α t, hx_ball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub, ← dist_eq_norm]
  exact lt_of_lt_of_le hz (min_le_right ε₁ d)

/-- Corollary 2: if $E \subset \mathbb{R}^n$ is an open weakly $1$-convex
set (in particular, $E \in \mathbf{WC}^n_1 \setminus \mathbf{C}^n_1$), then $E^\triangle$ is
weakly $1$-convex. -/
theorem corol1_1 {n : ℕ} {E : Set (Euc n)}
    (hE : IsWeaklyMConvexOpen 1 E) :
    IsWeaklyMConvexOpen 1 (nonconvexityPoints E) := by
  have hopen : IsOpen (nonconvexityPoints E) := theor6_2 hE
  have hE_open : IsOpen E := (isWeaklyMConvexOpen_one_iff.mp hE).1
  rw [isWeaklyMConvexOpen_one_iff]
  refine ⟨hopen, fun y hy ↦ ?_⟩
  rw [hopen.frontier_eq] at hy
  have hy_not_E : y ∉ E := by
    have hclos_sub : closure (nonconvexityPoints E) ⊆ Eᶜ :=
      hE_open.isClosed_compl.closure_subset_iff.mpr (nonconvexityPoints_subset_compl E)
    exact hclos_sub hy.1
  have hnot_all : ¬ ∀ α ∈ unitSphere n, (line y α ∩ E).Nonempty := by
    intro hall
    exact hy.2 (mem_nonconvexityPoints_iff.mpr ⟨hy_not_E, hall⟩)
  push Not at hnot_all
  obtain ⟨α, hα, hemp⟩ := hnot_all
  refine ⟨α, hα, Set.disjoint_left.mpr fun z hz_line hz_nc ↦ ?_⟩
  obtain ⟨w, hw_line, hw_E⟩ := (mem_nonconvexityPoints_iff.mp hz_nc).2 α hα
  rcases mem_line_iff.mp hz_line with ⟨t₀, rfl⟩
  rcases mem_line_iff.mp hw_line with ⟨t₁, rfl⟩
  have hw_line_y : t₁ • α + (t₀ • α + y) ∈ line y α :=
    mem_line_iff.mpr ⟨t₁ + t₀, by rw [add_smul, add_assoc]⟩
  have h_nonempty : (line y α ∩ E).Nonempty := ⟨t₁ • α + (t₀ • α + y), hw_line_y, hw_E⟩
  rw [hemp] at h_nonempty
  exact Set.not_nonempty_empty h_nonempty

/-! ### Boundary Ray and Line Barrier Families (Propositions 1–2) -/

/-- Proposition 1: if $E \subset \mathbb{R}^n$ is an open weakly
$1$-semiconvex set, then there exists a family of rays
$\{\eta(x)\}_{x \in \partial E^\diamondsuit}$ disjoint from $E$ such that
$\bigl(\bigcup_{x \in \partial E^\diamondsuit} \eta(x)\bigr) \cup E^\diamondsuit$ contains no ray
emanating from any point of $E^\diamondsuit$. -/
theorem theor8 {n : ℕ} {E : Set (Euc n)}
    (hE : IsWeaklyMSemiconvexOpen 1 E) :
    ∃ η : frontier (nonsemiconvexityPoints E) → Euc n,
      (∀ x : frontier (nonsemiconvexityPoints E), η x ∈ unitSphere n) ∧
      (∀ y ∈ nonsemiconvexityPoints E, ∀ α ∈ unitSphere n,
        ¬ (ray y α ⊆ (⋃ x : frontier (nonsemiconvexityPoints E), ray x.1 (η x)) ∪
          nonsemiconvexityPoints E)) ∧
      Disjoint (⋃ x : frontier (nonsemiconvexityPoints E), ray x.1 (η x)) E := by
  classical
  have hopen : IsOpen (nonsemiconvexityPoints E) := theor6 hE
  have hE_open : IsOpen E := (isWeaklyMSemiconvexOpen_one_iff.mp hE).1
  have hex : ∀ x : frontier (nonsemiconvexityPoints E),
      ∃ α ∈ unitSphere n, Disjoint (ray x.1 α) E := by
    intro x
    have hx_front :
        x.1 ∈ closure (nonsemiconvexityPoints E) \ nonsemiconvexityPoints E :=
      hopen.frontier_eq ▸ x.2
    have hx_not_E : x.1 ∉ E := by
      have hclos_sub : closure (nonsemiconvexityPoints E) ⊆ Eᶜ :=
        hE_open.isClosed_compl.closure_subset_iff.mpr (nonsemiconvexityPoints_subset_compl E)
      exact hclos_sub hx_front.1
    have hnot_all : ¬ ∀ α ∈ unitSphere n, (ray x.1 α ∩ E).Nonempty := by
      intro hall
      exact hx_front.2 (mem_nonsemiconvexityPoints_iff.mpr ⟨hx_not_E, hall⟩)
    push Not at hnot_all
    obtain ⟨α, hα, hemp⟩ := hnot_all
    exact ⟨α, hα, Set.disjoint_iff_inter_eq_empty.mpr hemp⟩
  let η : frontier (nonsemiconvexityPoints E) → Euc n := fun x ↦ (hex x).choose
  have hη_sph : ∀ x : frontier (nonsemiconvexityPoints E), η x ∈ unitSphere n :=
    fun x ↦ (hex x).choose_spec.1
  have hη_disj : ∀ x : frontier (nonsemiconvexityPoints E), Disjoint (ray x.1 (η x)) E :=
    fun x ↦ (hex x).choose_spec.2
  have hunion_disj : Disjoint (⋃ x : frontier (nonsemiconvexityPoints E), ray x.1 (η x)) E :=
    Set.disjoint_iUnion_left.mpr hη_disj
  refine ⟨η, hη_sph, fun y hy α hα hsub ↦ ?_, hunion_disj⟩
  obtain ⟨z, hz_ray, hz_E⟩ := (mem_nonsemiconvexityPoints_iff.mp hy).2 α hα
  rcases hsub hz_ray with hz_union | hz_ns
  · exact Set.disjoint_left.mp hunion_disj hz_union hz_E
  · exact nonsemiconvexityPoints_subset_compl E hz_ns hz_E

/-- Proposition 2: if $E \subset \mathbb{R}^n$ is an open weakly $1$-convex
set, then there exists a family of straight lines
$\{\gamma(x)\}_{x \in \partial E^\triangle}$ disjoint from $E$ such that
$\bigl(\bigcup_{x \in \partial E^\triangle} \gamma(x)\bigr) \cup E^\triangle$ contains no
straight line passing through any point of $E^\triangle$. -/
theorem theor9 {n : ℕ} {E : Set (Euc n)}
    (hE : IsWeaklyMConvexOpen 1 E) :
    ∃ γ : frontier (nonconvexityPoints E) → Euc n,
      (∀ x : frontier (nonconvexityPoints E), γ x ∈ unitSphere n) ∧
      (∀ y ∈ nonconvexityPoints E, ∀ α ∈ unitSphere n,
        ¬ (line y α ⊆ (⋃ x : frontier (nonconvexityPoints E), line x.1 (γ x)) ∪
          nonconvexityPoints E)) ∧
      Disjoint (⋃ x : frontier (nonconvexityPoints E), line x.1 (γ x)) E := by
  classical
  have hopen : IsOpen (nonconvexityPoints E) := theor6_2 hE
  have hE_open : IsOpen E := (isWeaklyMConvexOpen_one_iff.mp hE).1
  have hex : ∀ x : frontier (nonconvexityPoints E),
      ∃ α ∈ unitSphere n, Disjoint (line x.1 α) E := by
    intro x
    have hx_front :
        x.1 ∈ closure (nonconvexityPoints E) \ nonconvexityPoints E :=
      hopen.frontier_eq ▸ x.2
    have hx_not_E : x.1 ∉ E := by
      have hclos_sub : closure (nonconvexityPoints E) ⊆ Eᶜ :=
        hE_open.isClosed_compl.closure_subset_iff.mpr (nonconvexityPoints_subset_compl E)
      exact hclos_sub hx_front.1
    have hnot_all : ¬ ∀ α ∈ unitSphere n, (line x.1 α ∩ E).Nonempty := by
      intro hall
      exact hx_front.2 (mem_nonconvexityPoints_iff.mpr ⟨hx_not_E, hall⟩)
    push Not at hnot_all
    obtain ⟨α, hα, hemp⟩ := hnot_all
    exact ⟨α, hα, Set.disjoint_iff_inter_eq_empty.mpr hemp⟩
  let γ : frontier (nonconvexityPoints E) → Euc n := fun x ↦ (hex x).choose
  have hγ_sph : ∀ x : frontier (nonconvexityPoints E), γ x ∈ unitSphere n :=
    fun x ↦ (hex x).choose_spec.1
  have hγ_disj : ∀ x : frontier (nonconvexityPoints E), Disjoint (line x.1 (γ x)) E :=
    fun x ↦ (hex x).choose_spec.2
  have hunion_disj : Disjoint (⋃ x : frontier (nonconvexityPoints E), line x.1 (γ x)) E :=
    Set.disjoint_iUnion_left.mpr hγ_disj
  refine ⟨γ, hγ_sph, fun y hy α hα hsub ↦ ?_, hunion_disj⟩
  obtain ⟨z, hz_line, hz_E⟩ := (mem_nonconvexityPoints_iff.mp hy).2 α hα
  rcases hsub hz_line with hz_union | hz_nc
  · exact Set.disjoint_left.mp hunion_disj hz_union hz_E
  · exact nonconvexityPoints_subset_compl E hz_nc hz_E

/-! ### Interior of Closed Weakly $1$-Convex and $1$-Semiconvex Sets (Theorems 3–4) -/

/-- Theorem 3: if $E \subset \mathbb{R}^n$ is a closed weakly $1$-semiconvex
set with nonempty interior, then $\mathrm{Int}\, E$ is weakly $1$-semiconvex. -/
theorem theor7 {n : ℕ} {E : Set (Euc n)}
    (hE : IsWeaklyMSemiconvexClosed 1 E) (hint : (interior E).Nonempty) :
    IsWeaklyMSemiconvexOpen 1 (interior E) := by
  classical
  obtain ⟨hclosed, G, happrox, hG⟩ := isWeaklyMSemiconvexClosed_iff.mp hE
  obtain ⟨hG_open, _, hG_inter⟩ := isApproximatedFromOutside_iff.mp happrox
  obtain ⟨w₀, hw₀⟩ := hint
  rw [isWeaklyMSemiconvexOpen_one_iff]
  refine ⟨isOpen_interior, fun y hy ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hy_not_int : y ∉ interior E := by
    have hfr : y ∈ closure (interior E) \ interior E :=
      (isOpen_interior (s := E)).frontier_eq ▸ hy
    exact hfr.2
  have hy_ne_w₀ : y ≠ w₀ := fun h ↦ hy_not_int (h ▸ hw₀)
  have hy_ns : y ∈ nonsemiconvexityPoints (interior E) := by
    rw [mem_nonsemiconvexityPoints_iff]
    exact ⟨fun h ↦ hy_ne_w₀ (absurd h hy_not_int),
      fun α hα ↦ Set.not_disjoint_iff_nonempty_inter.mp (hnot α hα)⟩
  obtain ⟨d, hd, hball⟩ := lemm1_ray isOpen_interior hy_ns
  have h_not_all : ¬ ∀ k : ℕ, Metric.ball y d ⊆ G k := by
    intro hall
    have hsub_E : Metric.ball y d ⊆ E := by
      rw [hG_inter]
      exact Set.subset_iInter hall
    have hy_int : y ∈ interior E :=
      interior_maximal hsub_E Metric.isOpen_ball (Metric.mem_ball_self hd)
    exact hy_not_int hy_int
  push Not at h_not_all
  obtain ⟨k, hk_not_sub⟩ := h_not_all
  have hy_E : y ∈ E := by
    have hfr : y ∈ closure (interior E) \ interior E :=
      (isOpen_interior (s := E)).frontier_eq ▸ hy
    exact hclosed.closure_subset_iff.mpr interior_subset hfr.1
  have hy_Gk : y ∈ G k := by
    rw [hG_inter] at hy_E
    exact Set.mem_iInter.mp hy_E k
  have hfront_inter : (Metric.ball y d ∩ frontier (G k)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpre : IsPreconnected (Metric.ball y d) := (convex_ball y d).isPreconnected
    have hcov : Metric.ball y d ⊆ G k ∪ (closure (G k))ᶜ := by
      intro u hu
      by_cases hu_clos : u ∈ closure (G k)
      · left
        by_contra hu_not_Gk
        have hu_fr : u ∈ frontier (G k) := by
          rw [(hG_open k).frontier_eq]
          exact ⟨hu_clos, hu_not_Gk⟩
        have hmem : u ∈ Metric.ball y d ∩ frontier (G k) := ⟨hu, hu_fr⟩
        rw [hemp] at hmem
        exact hmem
      · right
        exact hu_clos
    have hdisj_compl : Disjoint (G k) (closure (G k))ᶜ :=
      Set.disjoint_left.mpr fun _ hx hxc ↦ hxc (subset_closure hx)
    rcases hpre.subset_or_subset (hG_open k) isClosed_closure.isOpen_compl
        hdisj_compl hcov with hsub1 | hsub2
    · exact hk_not_sub hsub1
    · exact hsub2 (Metric.mem_ball_self hd) (subset_closure hy_Gk)
  obtain ⟨z, hz_ball, hz_fr⟩ := hfront_inter
  have hGk_ws := (isWeaklyMSemiconvexOpen_one_iff.mp (hG k)).2 z hz_fr
  obtain ⟨α, hα, hdisj⟩ := hGk_ws
  obtain ⟨x, ⟨hx_ray, _⟩, hx_ball⟩ := hball α hα
  rcases mem_ray_iff.mp hx_ray with ⟨t, ht, rfl⟩
  let w : Euc n := t • α + z
  have hw_ray : w ∈ ray z α := mem_ray_iff.mpr ⟨t, ht, rfl⟩
  have hw_ball : w ∈ Metric.ball (t • α + y) d := by
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball ⊢
    have hdiff : w - (t • α + y) = z - y := by simp [w]
    rwa [hdiff]
  have hw_Gk : w ∈ G k := by
    have hw_E : w ∈ E := interior_subset (hx_ball hw_ball)
    rw [hG_inter] at hw_E
    exact Set.mem_iInter.mp hw_E k
  exact Set.disjoint_left.mp hdisj hw_ray hw_Gk

/-- Theorem 4: if $E \subset \mathbb{R}^n$ is a closed weakly $1$-convex
set with nonempty interior, then $\mathrm{Int}\, E$ is weakly $1$-convex. -/
theorem theor7_1 {n : ℕ} {E : Set (Euc n)}
    (hE : IsWeaklyMConvexClosed 1 E) (hint : (interior E).Nonempty) :
    IsWeaklyMConvexOpen 1 (interior E) := by
  classical
  obtain ⟨hclosed, G, happrox, hG⟩ := isWeaklyMConvexClosed_iff.mp hE
  obtain ⟨hG_open, _, hG_inter⟩ := isApproximatedFromOutside_iff.mp happrox
  obtain ⟨w₀, hw₀⟩ := hint
  rw [isWeaklyMConvexOpen_one_iff]
  refine ⟨isOpen_interior, fun y hy ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hy_not_int : y ∉ interior E := by
    have hfr : y ∈ closure (interior E) \ interior E :=
      (isOpen_interior (s := E)).frontier_eq ▸ hy
    exact hfr.2
  have hy_ne_w₀ : y ≠ w₀ := fun h ↦ hy_not_int (h ▸ hw₀)
  have hy_nc : y ∈ nonconvexityPoints (interior E) := by
    rw [mem_nonconvexityPoints_iff]
    exact ⟨fun h ↦ hy_ne_w₀ (absurd h hy_not_int),
      fun α hα ↦ Set.not_disjoint_iff_nonempty_inter.mp (hnot α hα)⟩
  obtain ⟨d, hd, hball⟩ := lemm1_line isOpen_interior hy_nc
  have h_not_all : ¬ ∀ k : ℕ, Metric.ball y d ⊆ G k := by
    intro hall
    have hsub_E : Metric.ball y d ⊆ E := by
      rw [hG_inter]
      exact Set.subset_iInter hall
    have hy_int : y ∈ interior E :=
      interior_maximal hsub_E Metric.isOpen_ball (Metric.mem_ball_self hd)
    exact hy_not_int hy_int
  push Not at h_not_all
  obtain ⟨k, hk_not_sub⟩ := h_not_all
  have hy_E : y ∈ E := by
    have hfr : y ∈ closure (interior E) \ interior E :=
      (isOpen_interior (s := E)).frontier_eq ▸ hy
    exact hclosed.closure_subset_iff.mpr interior_subset hfr.1
  have hy_Gk : y ∈ G k := by
    rw [hG_inter] at hy_E
    exact Set.mem_iInter.mp hy_E k
  have hfront_inter : (Metric.ball y d ∩ frontier (G k)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hpre : IsPreconnected (Metric.ball y d) := (convex_ball y d).isPreconnected
    have hcov : Metric.ball y d ⊆ G k ∪ (closure (G k))ᶜ := by
      intro u hu
      by_cases hu_clos : u ∈ closure (G k)
      · left
        by_contra hu_not_Gk
        have hu_fr : u ∈ frontier (G k) := by
          rw [(hG_open k).frontier_eq]
          exact ⟨hu_clos, hu_not_Gk⟩
        have hmem : u ∈ Metric.ball y d ∩ frontier (G k) := ⟨hu, hu_fr⟩
        rw [hemp] at hmem
        exact hmem
      · right
        exact hu_clos
    have hdisj_compl : Disjoint (G k) (closure (G k))ᶜ :=
      Set.disjoint_left.mpr fun _ hx hxc ↦ hxc (subset_closure hx)
    rcases hpre.subset_or_subset (hG_open k) isClosed_closure.isOpen_compl
        hdisj_compl hcov with hsub1 | hsub2
    · exact hk_not_sub hsub1
    · exact hsub2 (Metric.mem_ball_self hd) (subset_closure hy_Gk)
  obtain ⟨z, hz_ball, hz_fr⟩ := hfront_inter
  have hGk_wc := (isWeaklyMConvexOpen_one_iff.mp (hG k)).2 z hz_fr
  obtain ⟨α, hα, hdisj⟩ := hGk_wc
  obtain ⟨x, ⟨hx_line, _⟩, hx_ball⟩ := hball α hα
  rcases mem_line_iff.mp hx_line with ⟨t, rfl⟩
  let w : Euc n := t • α + z
  have hw_line : w ∈ line z α := mem_line_iff.mpr ⟨t, rfl⟩
  have hw_ball : w ∈ Metric.ball (t • α + y) d := by
    rw [Metric.mem_ball, dist_eq_norm] at hz_ball ⊢
    have hdiff : w - (t • α + y) = z - y := by simp [w]
    rwa [hdiff]
  have hw_Gk : w ∈ G k := by
    have hw_E : w ∈ E := interior_subset (hx_ball hw_ball)
    rw [hG_inter] at hw_E
    exact Set.mem_iInter.mp hw_E k
  exact Set.disjoint_left.mp hdisj hw_line hw_Gk

/-! ### Planar ($n = 2$) Specializations (Section 1, Lemmas 3(a), 4(a), 6) -/

/-- Lemma 3(a): if an open subset $E \subset \mathbb{R}^2$ is weakly
$1$-convex, then $E^\triangle$ is open and weakly $1$-convex. -/
theorem lemm3_a {E : Set (Euc 2)}
    (hE : IsWeaklyMConvexOpen 1 E) :
    IsOpen (nonconvexityPoints E) ∧ IsWeaklyMConvexOpen 1 (nonconvexityPoints E) :=
  ⟨theor6_2 hE, corol1_1 hE⟩

/-- Lemma 4(a): if an open subset $E \subset \mathbb{R}^2$ is weakly
$1$-semiconvex, then $E^\diamondsuit$ is open and weakly $1$-semiconvex. -/
theorem lemm4_a {E : Set (Euc 2)}
    (hE : IsWeaklyMSemiconvexOpen 1 E) :
    IsOpen (nonsemiconvexityPoints E) ∧ IsWeaklyMSemiconvexOpen 1 (nonsemiconvexityPoints E) :=
  ⟨theor6 hE, corol1 hE⟩

/-- Lemma 6 (`\label{lemm6}`, convex case): if $E \subset \mathbb{R}^2$ is a closed weakly
$1$-convex set with nonempty interior, then $\mathrm{Int}\, E$ is weakly $1$-convex. -/
theorem lemm6_convex {E : Set (Euc 2)}
    (hE : IsWeaklyMConvexClosed 1 E) (hint : (interior E).Nonempty) :
    IsWeaklyMConvexOpen 1 (interior E) :=
  theor7_1 hE hint

/-- Lemma 6 (`\label{lemm6}`, semiconvex case): if $E \subset \mathbb{R}^2$ is a closed weakly
$1$-semiconvex set with nonempty interior, then $\mathrm{Int}\, E$ is weakly $1$-semiconvex. -/
theorem lemm6_semiconvex {E : Set (Euc 2)}
    (hE : IsWeaklyMSemiconvexClosed 1 E) (hint : (interior E).Nonempty) :
    IsWeaklyMSemiconvexOpen 1 (interior E) :=
  theor7 hE hint

end Papers.arxiv_2412_01022

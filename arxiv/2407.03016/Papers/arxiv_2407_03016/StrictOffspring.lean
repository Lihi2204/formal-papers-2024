module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03016.NetConstruction
public import Papers.arxiv_2407_03016.StretchAndGlue

import Mathlib.Topology.Order.Compact

/-!
# Existence of Skeletons, Coordinate-Ordered Nets and Anti-Nets, and Offspring of Souls

Existence of coordinate skeletons for $\beta$-convex bodies, construction of nets and anti-nets
with coordinate-precedence bounds from stations via disc-slice chains, and uniform existence of
offspring of souls with controlled horizontal or vertical diameter under standard Lean axioms.

## Main declarations

* `exists_skeletonFor_of_mem_rhoConvexFamily`: existence of a skeleton
  $\boldsymbol{\chi} \in \mathcal{R}_{n_0}^t$ whenever $t \in \mathcal{F}_\beta$, $d(T) \le 1$,
  and $n_0 \ge 1 / \gamma + 1$.
* `exists_net_and_skeleton_skelPrec`: construction of a net $\mathbf{s}^+ \in \mathcal{N}_{n_1}^t$
  and skeleton $\boldsymbol{\chi}^+ \in \mathcal{R}_{n_1}^t$ satisfying
  $\boldsymbol{\chi}^+ \prec_{3,5}^t \mathbf{s}^+$ for $n_1 = (n_0 - 1) n_\ast + 1$.
* `exists_antiNet_and_skeleton_antiSkelSucc`: mirror construction of an anti-net
  $\mathbf{s}^- \in \mathcal{A}_{n_1}^t$ and skeleton $\boldsymbol{\chi}^- \in \mathcal{R}_{n_1}^t$
  satisfying $\mathbf{s}^- \succ_{-3,-5}^t \boldsymbol{\chi}^-$.
* `exists_net_and_antiNet_uniform`: unconditional uniform existence of $n_\ast > 0$ (independent of
  $T$) simultaneously realizing both the net and anti-net skeleton conditions.
* `exists_offspringOfSouls_diamX_le`, `exists_offspringOfSouls_diamY_le`: uniform even positive
  length $m'$ (independent of $T$) and offspring of souls on $\tau_{\beta\gamma}$ with values in
  $\tau_{\beta'\gamma'}$ satisfying $d_x(\mathbf{t}'(t, t_1)) \le 11\gamma$ and
  $d_y(\mathbf{t}'(t, t_1)) \le 11\gamma$ respectively.

## Source correspondence

* `exists_skeletonFor_of_mem_rhoConvexFamily`: `main.tex` line 1314
  (`arXiv:2407.03016v1`).
* `exists_net_and_skeleton_skelPrec`:  in
  `main.tex` lines 1316–1346 (`arXiv:2407.03016v1`).
* `exists_antiNet_and_skeleton_antiSkelSucc`:  in
  `main.tex` lines 1360–1413 (`arXiv:2407.03016v1`).
* `exists_offspringOfSouls_diamX_le`:  /  in
  `main.tex` lines 1200–1212 and 1776–1805 (`arXiv:2407.03016v1`).
* `exists_offspringOfSouls_diamY_le`:  in
  `main.tex` lines 1226–1262 (`arXiv:2407.03016v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03016

/-! ### 1. Existence of coordinate skeletons (`exists_skeletonFor_of_mem_rhoConvexFamily`) -/

/-- Every body $t \in \mathcal{F}_\beta$ inside $T \in \mathcal{T}$ of diameter $d(T) \le 1$ admits
a skeleton $\boldsymbol{\chi} \in \mathcal{R}_{n_0}^t$ whenever $0 < \gamma$ and
$1 / \gamma + 1 \le n_0$. -/
theorem exists_skeletonFor_of_mem_rhoConvexFamily {T : Set Plane} (hT : T ∈ compactConvexBodies)
    (hdiam : Metric.diam T ≤ 1) {β γ : ℝ} (hγ : 0 < γ) {n₀ : ℕ} (hn₀ : 1 / γ + 1 ≤ (n₀ : ℝ))
    {t : Set Plane} (ht : t ∈ rhoConvexFamily T β) :
    ∃ χ : Fin n₀ → ℝ, IsSkeletonFor γ t χ := by
  rcases mem_rhoConvexFamily_iff.mp ht with ⟨ht_body, ht_sub, _⟩
  have h1_lt : (1 : ℝ) < (n₀ : ℝ) := lt_of_lt_of_le (by linarith [one_div_pos.mpr hγ]) hn₀
  have hn₀_ge2 : 2 ≤ n₀ := by
    by_contra hlt
    have hle1 : (n₀ : ℝ) ≤ 1 := by exact_mod_cast (show n₀ ≤ 1 by omega)
    linarith
  have hn₀_pos : 0 < n₀ := by omega
  have hn₀_ge1 : 1 ≤ n₀ := by omega
  let D : ℝ := ((n₀ - 1 : ℕ) : ℝ)
  have hD_eq : D = (n₀ : ℝ) - 1 := by dsimp only [D]; rw [Nat.cast_sub hn₀_ge1, Nat.cast_one]
  have hD_ge : 1 / γ ≤ D := by linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  have hcp_proj : IsCompact (projX t) := by
    rw [projX_def]
    exact (isCompact_of_mem_compactConvexBodies ht_body).image continuous_coord_zero
  have hne_proj : (projX t).Nonempty := by
    rw [projX_def]
    exact (nonempty_of_mem_compactConvexBodies ht_body).image (fun p ↦ p 0)
  let a : ℝ := sInf (projX t)
  let b : ℝ := sSup (projX t)
  have ha_mem : a ∈ projX t := hcp_proj.isClosed.csInf_mem hne_proj hcp_proj.bddBelow
  have hb_mem : b ∈ projX t := hcp_proj.isClosed.csSup_mem hne_proj hcp_proj.bddAbove
  have hab : a ≤ b := csInf_le hcp_proj.bddBelow hb_mem
  have hproj_eq : projX t = Set.Icc a b := by
    refine Set.Subset.antisymm
      (fun x hx ↦ ⟨csInf_le hcp_proj.bddBelow hx, le_csSup hcp_proj.bddAbove hx⟩) ?_
    rintro z ⟨hza, hzb⟩
    obtain ⟨p₁, hp₁, hp₁0⟩ := mem_projX_iff.mp ha_mem
    obtain ⟨p₂, hp₂, hp₂0⟩ := mem_projX_iff.mp hb_mem
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hza_eq : z = a := le_antisymm (heq ▸ hzb) hza
      exact hza_eq ▸ ha_mem
    · let θ : ℝ := (z - a) / (b - a)
      have hba_pos : 0 < b - a := sub_pos.mpr hlt
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hza) hba_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right hzb a)
      refine mem_projX_iff.mpr ⟨(1 - θ) • p₁ + θ • p₂,
        convex_of_mem_compactConvexBodies ht_body hp₁ hp₂
          (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ), ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp₁0, hp₂0]
      dsimp only [θ]
      have hba_ne : b - a ≠ 0 := hba_pos.ne'
      field_simp
      ring
  have hba_le1 : b - a ≤ 1 := by
    obtain ⟨p₁, hp₁, hp₁0⟩ := mem_projX_iff.mp ha_mem
    obtain ⟨p₂, hp₂, hp₂0⟩ := mem_projX_iff.mp hb_mem
    have ht_bdd := isBounded_of_mem_compactConvexBodies ht_body
    have hT_bdd := isBounded_of_mem_compactConvexBodies hT
    calc b - a ≤ |b - a| := le_abs_self (b - a)
      _ = |p₂ 0 - p₁ 0| := by rw [hp₁0, hp₂0]
      _ ≤ diamX t := abs_sub_coord_zero_le_diamX ht_bdd hp₂ hp₁
      _ ≤ Metric.diam t := diamX_le_diam ht_bdd
      _ ≤ Metric.diam T := Metric.diam_mono ht_sub hT_bdd
      _ ≤ 1 := hdiam
  have hstep_le : (b - a) / D ≤ γ := by
    rw [div_le_iff₀ hD_pos]
    have h1_le : 1 ≤ γ * D := by
      have hmul := mul_le_mul_of_nonneg_left hD_ge hγ.le
      rwa [mul_one_div_cancel hγ.ne'] at hmul
    linarith
  let χ : Fin n₀ → ℝ := fun l ↦ a + (l.val : ℝ) / D * (b - a)
  refine ⟨χ, isSkeletonFor_iff.mpr ⟨hn₀_pos, isSkeleton_iff.mpr ⟨hn₀_pos, fun l hl ↦ ?_⟩, ?_⟩⟩
  · let l' : Fin n₀ := ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩
    have hl_cast : (l.val : ℝ) = (l'.val : ℝ) + 1 := by
      dsimp only [l']
      have hsub : l.val - 1 + 1 = l.val := Nat.sub_add_cancel hl
      exact_mod_cast hsub.symm
    have hdiff : χ l - χ l' = (b - a) / D := by
      dsimp only [χ]
      rw [hl_cast]
      ring
    rw [hdiff]
    exact ⟨div_nonneg (sub_nonneg.mpr hab) hD_pos.le, hstep_le⟩
  · have hχ0 : χ ⟨0, hn₀_pos⟩ = a := by simp [χ]
    have hχL : χ ⟨n₀ - 1, Nat.sub_lt hn₀_pos zero_lt_one⟩ = b := by
      dsimp only [χ, D]
      rw [div_self hD_pos.ne']
      ring
    rw [hχ0, hχL, hproj_eq]

/-! ### 2. Disc-slice geometry and construction of nets and anti-nets with skeletons -/

private theorem inter_closedBall_mem_rhoConvexFamily {T : Set Plane} {ρ₁ ρ₂ r : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hr : 0 < r) (hr₂ : r ≤ ρ₂) {t : Set Plane}
    (ht : t ∈ rhoConvexFamily T ρ₁) (c : Plane)
    (hint : (interior (t ∩ Metric.closedBall c r)).Nonempty) :
    t ∩ Metric.closedBall c r ∈ rhoConvexFamily T ρ₂ := by
  have ht₂ : t ∈ rhoConvexFamily T ρ₂ := rhoConvexFamily_mono hρ₁ hρ₁₂ ht
  rcases mem_rhoConvexFamily_iff.mp ht₂ with ⟨ht_body, ht_sub, ht_rho⟩
  have hB_body : Metric.closedBall c r ∈ compactConvexBodies :=
    closedBall_mem_compactConvexBodies c hr
  have h_cl : IsClosed (t ∩ Metric.closedBall c r) :=
    (isClosed_of_mem_compactConvexBodies ht_body).inter Metric.isClosed_closedBall
  refine mem_rhoConvexFamily_iff.mpr
    ⟨mem_compactConvexBodies_iff.mpr
      ⟨(isCompact_of_mem_compactConvexBodies ht_body).inter_right Metric.isClosed_closedBall,
        (convex_of_mem_compactConvexBodies ht_body).inter
          (convex_of_mem_compactConvexBodies hB_body),
        hint⟩,
      Set.inter_subset_left.trans ht_sub, fun x ⟨hx_fr, hx_intT⟩ ↦ ?_⟩
  have hx_mem : x ∈ t ∩ Metric.closedBall c r := h_cl.closure_eq ▸ hx_fr.1
  have hx_nint : x ∉ interior t ∩ interior (Metric.closedBall c r) := by
    rw [← interior_inter]; exact hx_fr.2
  by_cases hx_intB : x ∈ interior (Metric.closedBall c r)
  · have hx_fr_t : x ∈ frontier t := ⟨subset_closure hx_mem.1, fun h ↦ hx_nint ⟨h, hx_intB⟩⟩
    rcases isRhoConvexAt_iff.mp (ht_rho x ⟨hx_fr_t, hx_intT⟩) with ⟨_, D, hD, ε, hε, hxD, hsub⟩
    exact isRhoConvexAt_iff.mpr ⟨hx_fr, D, hD, ε, hε, hxD,
      (Set.inter_subset_inter_right _ Set.inter_subset_left).trans hsub⟩
  · have hx_frB : x ∈ frontier (Metric.closedBall c r) :=
      ⟨subset_closure hx_mem.2, hx_intB⟩
    have hx_r : IsRhoConvexAt r (t ∩ Metric.closedBall c r) x :=
      isRhoConvexAt_iff.mpr ⟨hx_fr, Metric.closedBall c r,
        mem_discsOfRadius_iff.mpr ⟨c, rfl⟩, 1, zero_lt_one, hx_frB,
        Set.inter_subset_right.trans Set.inter_subset_right⟩
    exact hx_r.mono hr hr₂

private theorem discSlice_unitSquare_bounds {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 4))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1) {p : Plane} (hp : p ∈ unitSquare) :
    let ρ : ℝ := γ / 2 + 1 / (2 * γ)
    let c : Plane := pt (x₀ + 4 * γ - ρ) 0
    (p ∈ Metric.closedBall c ρ → p 0 ≤ x₀ + 4 * γ) ∧
    (p 0 ≤ x₀ + 3 * γ → p ∈ Metric.closedBall c ρ) ∧
    (p 0 < x₀ + 3 * γ → p ∈ Metric.ball c ρ) := by
  intro ρ c
  have hγ_pos : 0 < γ := hγ.1
  have hγ_lt : γ < 1 / 4 := hγ.2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have h1_div_gt : 4 < 1 / γ := by
    rw [lt_div_iff₀ hγ_pos]
    linarith
  rcases mem_unitSquare_iff.mp hp with ⟨hp0, hp1⟩
  have hp1_sq : p 1 ^ 2 ≤ 1 := by nlinarith [hp0.1, hp0.2, hp1.1, hp1.2]
  let u : ℝ := x₀ + 4 * γ - p 0
  have hu_lt : u < 1 / γ := by
    dsimp only [u]
    linarith [hx₀.2, hp0.1]
  have hdist_sq : dist p c ^ 2 - ρ ^ 2 ≤ (u - γ) * (u - 1 / γ) := by
    have hpc : p = pt (p 0) (p 1) := (pt_eta p).symm
    have h2ρ : 2 * ρ = γ + 1 / γ := by dsimp only [ρ]; ring
    have hγ_inv : γ * (1 / γ) = 1 := mul_one_div_cancel hγ_pos.ne'
    calc dist p c ^ 2 - ρ ^ 2
        = (p 0 - (x₀ + 4 * γ - ρ)) ^ 2 + (p 1 - 0) ^ 2 - ρ ^ 2 := by
          conv_lhs => rw [hpc]
          rw [dist_sq_pt]
      _ = u ^ 2 - 2 * ρ * u + p 1 ^ 2 := by dsimp only [u]; ring
      _ ≤ u ^ 2 - 2 * ρ * u + 1 := by linarith
      _ = u ^ 2 - (γ + 1 / γ) * u + γ * (1 / γ) := by rw [h2ρ, hγ_inv]
      _ = (u - γ) * (u - 1 / γ) := by ring
  refine ⟨fun hpB ↦ ?_, fun hle ↦ ?_, fun hlt ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hpB
    have h0 : |p 0 - c 0| ≤ ρ := by
      simpa only [PiLp.sub_apply] using (abs_coord_zero_le_norm (p - c)).trans hpB
    have hc0 : c 0 = x₀ + 4 * γ - ρ := pt_zero _ _
    linarith [(abs_le.mp h0).2, hc0]
  · rw [Metric.mem_closedBall]
    refine (sq_le_sq₀ dist_nonneg hρ_pos.le).mp ?_
    have hu_ge : 0 ≤ u - γ := by dsimp only [u]; linarith
    have hu_neg : u - 1 / γ ≤ 0 := by linarith
    have hprod : (u - γ) * (u - 1 / γ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu_ge hu_neg
    linarith
  · rw [Metric.mem_ball]
    refine (sq_lt_sq₀ dist_nonneg hρ_pos.le).mp ?_
    have hu_gt : 0 < u - γ := by dsimp only [u]; linarith
    have hu_neg : u - 1 / γ < 0 := by linarith
    have hprod : (u - γ) * (u - 1 / γ) < 0 := mul_neg_of_pos_of_neg hu_gt hu_neg
    linarith

private theorem monotone_set_of_adj {N : ℕ} {s : Fin N → Set Plane}
    (hadj : ∀ (r : ℕ) (hr : r + 1 < N), s ⟨r, Nat.lt_of_succ_lt hr⟩ ⊆ s ⟨r + 1, hr⟩) :
    ∀ i j : Fin N, i ≤ j → s i ⊆ s j := by
  intro i j hij
  obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, (Nat.add_sub_of_le hij).symm⟩
  have hstep : ∀ d : ℕ, ∀ (hd' : i.val + d < N), s i ⊆ s ⟨i.val + d, hd'⟩ := by
    intro d; induction d with
    | zero =>
      intro hd'
      exact le_of_eq (congrArg s (Fin.ext (Nat.add_zero i.val)))
    | succ d ih =>
      intro hd'
      exact (ih (Nat.lt_of_succ_lt hd')).trans (hadj (i.val + d) hd')
  exact (congrArg s (Fin.ext hd) : s j = s ⟨i.val + d, hd ▸ j.isLt⟩) ▸ hstep d (hd ▸ j.isLt)

/-- Condition $(\alpha)$: assuming station existence $(\ast)$ of length $n_\ast$ on $T$, for every
$n_0$ with $1 / \gamma + 1 \le n_0$ and every $t \in \mathcal{F}_\beta$, there exist a net
$\mathbf{s}^+ \in \mathcal{N}_{n_1}^t$ and a skeleton $\boldsymbol{\chi}^+ \in \mathcal{R}_{n_1}^t$
of length $n_1 = (n_0 - 1) n_\ast + 1$ satisfying
$\boldsymbol{\chi}^+ \prec_{3,5}^t \mathbf{s}^+$. -/
theorem exists_net_and_skeleton_skelPrec {β γ γ' : ℝ} (hβ : 1 ≤ β)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hγ' : γ' ∈ Set.Ioo (0 : ℝ) (1 / 4))
    {n₀ n_star : ℕ} (hn₀ : 1 / γ + 1 ≤ (n₀ : ℝ))
    {T : Set Plane} (hT : T ∈ compactConvexBodies) (hT_sq : T ⊆ unitSquare)
    (hdiam : Metric.diam T ≤ 1)
    (hstar : ∀ p ∈ soulFamilyRho T (max (2 * β) (γ + 1 / γ) / 2),
      ∃ s_star, IsStation T (max (2 * β) (γ + 1 / γ)) γ' n_star p.2 s_star)
    {t : Set Plane} (ht : t ∈ rhoConvexFamily T β) :
    ∃ (s_plus : Fin ((n₀ - 1) * n_star + 1) → Set Plane)
      (χ_plus : Fin ((n₀ - 1) * n_star + 1) → ℝ),
      IsNet T (max (2 * β) (γ + 1 / γ)) γ' ((n₀ - 1) * n_star + 1) t s_plus ∧
      IsSkeletonFor γ t χ_plus ∧
      SkelPrec γ 3 5 t χ_plus s_plus := by
  set β' : ℝ := max (2 * β) (γ + 1 / γ)
  let ρ : ℝ := γ / 2 + 1 / (2 * γ)
  have hγ_pos : 0 < γ := hγ.1
  have hγ_lt : γ < 1 / 4 := hγ.2
  have hβ_pos : 0 < β := by linarith
  have h1_div_gt : 4 < 1 / γ := (lt_div_iff₀ hγ_pos).mpr (by linarith)
  have h2ρ : 2 * ρ = γ + 1 / γ := by dsimp only [ρ]; ring
  have hρ_gt2 : 2 < ρ := by linarith
  have hρ_pos : 0 < ρ := by linarith
  have hβ'_half_eq : β' / 2 = max β ρ := by
    dsimp only [β']
    rcases le_total (2 * β) (γ + 1 / γ) with hle | hge
    · rw [max_eq_right hle, max_eq_right (by linarith)]; linarith
    · rw [max_eq_left hge, max_eq_left (by linarith)]; linarith
  have hβ'_pos : 0 < β' := by
    have : 2 * β ≤ β' := le_max_left _ _
    linarith
  have hn_star : 0 < n_star := by
    have hT_soul : (T, (∅ : Set Plane)) ∈ soulFamilyRho T (β' / 2) :=
      mem_soulFamilyRho_iff.mpr ⟨isSoul_iff.mpr ⟨Set.empty_subset _, hT, by simpa using hT⟩,
        self_mem_rhoConvexFamily hT (β' / 2), by simpa using self_mem_rhoConvexFamily hT (β' / 2)⟩
    obtain ⟨s₀, hs₀⟩ := hstar (T, ∅) hT_soul
    exact (isStation_iff.mp hs₀).1
  obtain ⟨χ, hχ⟩ := exists_skeletonFor_of_mem_rhoConvexFamily hT hdiam hγ_pos hn₀ ht
  obtain ⟨hn₀_pos, hχ_skel, hproj⟩ := isSkeletonFor_iff.mp hχ
  have hn₀_ge2 : 2 ≤ n₀ := by
    by_contra hlt
    have hle1 : (n₀ : ℝ) ≤ 1 := by exact_mod_cast (show n₀ ≤ 1 by omega)
    linarith
  let L : ℕ := n₀ - 1
  have hL_pos : 0 < L := by dsimp only [L]; omega
  rcases mem_rhoConvexFamily_iff.mp ht with ⟨ht_body, ht_sub, _⟩
  have ht_sq : t ⊆ unitSquare := ht_sub.trans hT_sq
  let i0 : Fin n₀ := ⟨0, hn₀_pos⟩
  let iL : Fin n₀ := ⟨L, Nat.sub_lt hn₀_pos zero_lt_one⟩
  have hχ_in_Icc : ∀ l : Fin n₀, χ l ∈ Set.Icc (-1 : ℝ) 1 := by
    obtain ⟨q₀, hq₀⟩ := nonempty_of_mem_compactConvexBodies ht_body
    have hq₀_proj : q₀ 0 ∈ Set.Icc (χ i0) (χ iL) := hproj ▸ mem_projX_iff.mpr ⟨q₀, hq₀, rfl⟩
    have hle0L : χ i0 ≤ χ iL := hq₀_proj.1.trans hq₀_proj.2
    obtain ⟨p_lo, hp_lo_t, hp_lo0⟩ :=
      mem_projX_iff.mp (hproj.symm ▸ ⟨le_rfl, hle0L⟩ : χ i0 ∈ projX t)
    obtain ⟨p_hi, hp_hi_t, hp_hi0⟩ :=
      mem_projX_iff.mp (hproj.symm ▸ ⟨hle0L, le_rfl⟩ : χ iL ∈ projX t)
    have hlo_ge : -1 ≤ χ i0 := hp_lo0 ▸ (mem_unitSquare_iff.mp (ht_sq hp_lo_t)).1.1
    have hhi_le : χ iL ≤ 1 := hp_hi0 ▸ (mem_unitSquare_iff.mp (ht_sq hp_hi_t)).1.2
    exact fun l ↦ ⟨hlo_ge.trans (hχ_skel.monotone (Fin.le_def.mpr (Nat.zero_le l.val))),
      (hχ_skel.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt l.isLt))).trans hhi_le⟩
  let c : Fin n₀ → Plane := fun l ↦ pt (χ l + 4 * γ - ρ) 0
  let B : Fin n₀ → Set Plane := fun l ↦ Metric.closedBall (c l) ρ
  let t_step : Fin n₀ → Set Plane := fun l ↦ t ∩ B l
  have hslice_lo : ∀ l : Fin n₀, t ∩ { p : Plane | p 0 ≤ χ l + 3 * γ } ⊆ t_step l :=
    fun l p ⟨hpt, hp0⟩ ↦ ⟨hpt,
      (discSlice_unitSquare_bounds hγ (hχ_in_Icc l) (ht_sq hpt)).2.1 hp0⟩
  have hslice_hi : ∀ l : Fin n₀, t_step l ⊆ { p : Plane | p 0 ≤ χ l + 4 * γ } :=
    fun l p ⟨hpt, hpB⟩ ↦ (discSlice_unitSquare_bounds hγ (hχ_in_Icc l) (ht_sq hpt)).1 hpB
  have hstep_fam : ∀ l : Fin n₀, t_step l ∈ rhoConvexFamily T (β' / 2) := by
    intro l
    let U : Set Plane := { p : Plane | p 0 < χ l + 3 * γ }
    have hU_open : IsOpen U := isOpen_Iio.preimage continuous_coord_zero
    obtain ⟨q₀, hq₀⟩ := nonempty_of_mem_compactConvexBodies ht_body
    have hq₀_proj : q₀ 0 ∈ Set.Icc (χ i0) (χ iL) := hproj ▸ mem_projX_iff.mpr ⟨q₀, hq₀, rfl⟩
    obtain ⟨p₀, hp₀_t, hp₀0⟩ := mem_projX_iff.mp
      (hproj.symm ▸ ⟨le_rfl, hq₀_proj.1.trans hq₀_proj.2⟩ : χ i0 ∈ projX t)
    have hp₀_U : p₀ ∈ U := by
      change p₀ 0 < χ l + 3 * γ
      rw [hp₀0]
      linarith [hχ_skel.monotone (Fin.le_def.mpr (Nat.zero_le l.val) : i0 ≤ l)]
    obtain ⟨y, hy_int, hyU⟩ := interior_inter_open_nonempty ht_body hU_open ⟨p₀, hp₀_t, hp₀_U⟩
    have hsub_open : interior t ∩ U ⊆ t_step l := fun q ⟨hqt, hqU⟩ ↦
      ⟨interior_subset hqt, Metric.ball_subset_closedBall
        ((discSlice_unitSquare_bounds hγ (hχ_in_Icc l) (ht_sq (interior_subset hqt))).2.2 hqU)⟩
    have hint : (interior (t_step l)).Nonempty :=
      ⟨y, interior_maximal hsub_open (isOpen_interior.inter hU_open) ⟨hy_int, hyU⟩⟩
    exact inter_closedBall_mem_rhoConvexFamily hβ_pos
      (hβ'_half_eq ▸ le_max_left β ρ) hρ_pos (hβ'_half_eq ▸ le_max_right β ρ) ht (c l) hint
  have hstep_mono : ∀ i j : Fin n₀, i ≤ j → t_step i ⊆ t_step j := by
    intro i j hij p ⟨hpt, hpBi⟩
    refine ⟨hpt, ?_⟩
    by_cases hle : p 0 ≤ χ j + 3 * γ
    · exact (discSlice_unitSquare_bounds hγ (hχ_in_Icc j) (ht_sq hpt)).2.1 hle
    · push Not at hle
      have hχij : χ i ≤ χ j := hχ_skel.monotone hij
      have hpos : 0 ≤ p 0 - (χ j + 4 * γ - ρ) := by linarith
      have hcoord_le : p 0 - (χ j + 4 * γ - ρ) ≤ p 0 - (χ i + 4 * γ - ρ) := by linarith
      have hsq_le : (p 0 - (χ j + 4 * γ - ρ)) ^ 2 ≤ (p 0 - (χ i + 4 * γ - ρ)) ^ 2 :=
        (sq_le_sq₀ hpos (hpos.trans hcoord_le)).mpr hcoord_le
      rw [Metric.mem_closedBall] at hpBi ⊢
      refine (sq_le_sq₀ dist_nonneg hρ_pos.le).mp ?_
      have hp_eta : p = pt (p 0) (p 1) := (pt_eta p).symm
      have hsq_j : dist p (c j) ^ 2 = (p 0 - (χ j + 4 * γ - ρ)) ^ 2 + (p 1 - 0) ^ 2 := by
        conv_lhs => rw [hp_eta]
        exact dist_sq_pt _ _ _ _
      have hsq_i : dist p (c i) ^ 2 = (p 0 - (χ i + 4 * γ - ρ)) ^ 2 + (p 1 - 0) ^ 2 := by
        conv_lhs => rw [hp_eta]
        exact dist_sq_pt _ _ _ _
      have hi_le : dist p (c i) ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ dist_nonneg hρ_pos.le).mpr hpBi
      linarith
  have hstep_last : t_step iL = t := by
    refine Set.Subset.antisymm Set.inter_subset_left fun p hpt ↦ ?_
    have hp_hi : p 0 ≤ χ iL := (hproj ▸ mem_projX_iff.mpr ⟨p, hpt, rfl⟩).2
    exact hslice_lo iL ⟨hpt, by simp only [Set.mem_ofPred_eq]; linarith⟩
  have hsoul_link : ∀ m : Fin L,
      (t_step ⟨m.val + 1, by dsimp only [L] at m; omega⟩,
        t_step ⟨m.val + 1, by dsimp only [L] at m; omega⟩ \
          t_step ⟨m.val, by dsimp only [L] at m; omega⟩) ∈ soulFamilyRho T (β' / 2) := by
    intro m
    let m0 : Fin n₀ := ⟨m.val, by dsimp only [L] at m; omega⟩
    let m1 : Fin n₀ := ⟨m.val + 1, by dsimp only [L] at m; omega⟩
    have hsub : t_step m0 ⊆ t_step m1 := hstep_mono m0 m1 (Fin.le_def.mpr (Nat.le_succ m.val))
    have hcancel : t_step m1 \ (t_step m1 \ t_step m0) = t_step m0 := by
      rw [Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right hsub]
    refine mem_soulFamilyRho_iff.mpr
      ⟨isSoul_iff.mpr ⟨Set.sdiff_subset, (mem_rhoConvexFamily_iff.mp (hstep_fam m1)).1,
        by dsimp only; rw [hcancel]; exact (mem_rhoConvexFamily_iff.mp (hstep_fam m0)).1⟩,
        hstep_fam m1, by dsimp only; rw [hcancel]; exact hstep_fam m0⟩
  let st : Fin L → Fin n_star → Set Plane :=
    fun m ↦ Classical.choose (hstar _ (hsoul_link m))
  have hst : ∀ m : Fin L,
      IsStation T β' γ' n_star
        (t_step ⟨m.val + 1, by dsimp only [L] at m; omega⟩ \
          t_step ⟨m.val, by dsimp only [L] at m; omega⟩) (st m) :=
    fun m ↦ Classical.choose_spec (hstar _ (hsoul_link m))
  let n₁ : ℕ := L * n_star + 1
  have hn₁_pos : 0 < n₁ := Nat.succ_pos (L * n_star)
  have hdiv_lt : ∀ {r : ℕ}, r < L * n_star → r / n_star < L := fun {r} hr ↦
    (Nat.div_lt_iff_lt_mul hn_star).mpr hr
  let k_stretch : Fin n₁ → Fin n₀ := fun idx ↦
    if h : idx.val < L * n_star then
      ⟨idx.val / n_star, lt_trans (hdiv_lt h) (by dsimp only [L]; omega)⟩
    else iL
  have hk_stretch : IsStretchMap k_stretch := by
    refine isStretchMap_iff.mpr ⟨fun a b hab ↦ ?_, fun j ↦ ?_⟩
    · have hab' : a.val ≤ b.val := Fin.le_def.mp hab
      dsimp only [k_stretch]
      split_ifs with ha hb hb
      · exact Fin.le_def.mpr (Nat.div_le_div_right hab')
      · exact Fin.le_def.mpr (le_of_lt (hdiv_lt ha))
      · exact absurd (lt_of_le_of_lt hab' hb) ha
      · exact le_rfl
    · by_cases hj : j.val < L
      · have hlt : j.val * n_star < L * n_star := Nat.mul_lt_mul_of_pos_right hj hn_star
        refine ⟨⟨j.val * n_star, Nat.lt_succ_of_lt hlt⟩, ?_⟩
        simp only [k_stretch, hlt, dite_true]
        exact Fin.ext (Nat.mul_div_cancel j.val hn_star)
      · refine ⟨⟨L * n_star, Nat.lt_succ_self (L * n_star)⟩, ?_⟩
        simp only [k_stretch, lt_irrefl (L * n_star), dite_false]
        exact Fin.ext (by dsimp only [iL, L] at hj ⊢; omega)
  let χ_plus : Fin n₁ → ℝ := fun idx ↦ χ (k_stretch idx)
  have hχ_plus : IsSkeletonFor γ t χ_plus :=
    IsStretch.isSkeletonFor hγ_pos.le (isStretch_iff.mpr ⟨k_stretch, hk_stretch, fun _ ↦ rfl⟩) hχ
  let s_plus : Fin n₁ → Set Plane := fun idx ↦
    if h : idx.val < L * n_star then
      t_step ⟨idx.val / n_star, lt_trans (hdiv_lt h) (by dsimp only [L]; omega)⟩ ∪
        st ⟨idx.val / n_star, hdiv_lt h⟩ ⟨idx.val % n_star, Nat.mod_lt idx.val hn_star⟩
    else t_step iL
  have hs_adj : ∀ (r : ℕ) (hr : r + 1 < n₁),
      s_plus ⟨r, Nat.lt_of_succ_lt hr⟩ ⊆ s_plus ⟨r + 1, hr⟩ ∧
        (s_plus ⟨r + 1, hr⟩, s_plus ⟨r + 1, hr⟩ \ s_plus ⟨r, Nat.lt_of_succ_lt hr⟩) ∈
          soulFamilyRhoSigma T β' γ' := by
    intro r hr
    have hr_lt : r < L * n_star := by dsimp only [n₁] at hr; omega
    let q : ℕ := r / n_star
    let rem : ℕ := r % n_star
    have hq_lt : q < L := hdiv_lt hr_lt
    have hrem_lt : rem < n_star := Nat.mod_lt r hn_star
    have hr_eq : r = q * n_star + rem := by
      have h1 := Nat.div_add_mod r n_star
      dsimp only [q, rem]; rw [Nat.mul_comm n_star (r / n_star)] at h1; omega
    let q_fin : Fin L := ⟨q, hq_lt⟩
    let q0 : Fin n₀ := ⟨q, lt_trans hq_lt (by dsimp only [L]; omega)⟩
    let q1 : Fin n₀ := ⟨q + 1, by dsimp only [L] at hq_lt; omega⟩
    have hsub_q : t_step q0 ⊆ t_step q1 := hstep_mono q0 q1 (Fin.le_def.mpr (Nat.le_succ q))
    have hcancel_q : t_step q1 \ (t_step q1 \ t_step q0) = t_step q0 := by
      rw [Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right hsub_q]
    obtain ⟨_, hst_zero, hst_last, _, hst_net⟩ := isStation_iff.mp (hst q_fin)
    have hnet_q : IsNet T β' γ' n_star (t_step q1) (fun k ↦ t_step q0 ∪ st q_fin k) := by
      have hn0 := hst_net (t_step q1) (hsoul_link q_fin)
      rwa [hcancel_q] at hn0
    obtain ⟨_, hq_mono, hq_last, hq_step⟩ := isNet_iff.mp hnet_q
    have hSr : s_plus ⟨r, Nat.lt_of_succ_lt hr⟩ = t_step q0 ∪ st q_fin ⟨rem, hrem_lt⟩ := by
      simp only [s_plus, hr_lt, dite_true]; rfl
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hrem_lt) with hrem_end | hrem_in
    · have hSr_eq : s_plus ⟨r, Nat.lt_of_succ_lt hr⟩ = t_step q1 := by
        rw [hSr]
        have hrem_fin : (⟨rem, hrem_lt⟩ : Fin n_star) =
            ⟨n_star - 1, Nat.sub_lt hn_star zero_lt_one⟩ := Fin.ext (by dsimp only; omega)
        rw [hrem_fin]
        exact hq_last
      have hr1_mul : r + 1 = (q + 1) * n_star := by
        rw [hr_eq, Nat.add_mul, Nat.one_mul]; omega
      have hSr1_eq : s_plus ⟨r + 1, hr⟩ = t_step q1 := by
        by_cases hq1_lt : q + 1 < L
        · have hr1_lt : r + 1 < L * n_star := hr1_mul ▸ Nat.mul_lt_mul_of_pos_right hq1_lt hn_star
          have hdiv1 : (r + 1) / n_star = q + 1 := by rw [hr1_mul, Nat.mul_div_cancel _ hn_star]
          have hmod1 : (r + 1) % n_star = 0 := by rw [hr1_mul, Nat.mul_mod_left]
          simp only [s_plus, hr1_lt, dite_true]
          have hq1_fin : (⟨(r + 1) / n_star, hdiv_lt hr1_lt⟩ : Fin L) = ⟨q + 1, hq1_lt⟩ :=
            Fin.ext hdiv1
          have hq1_n0 : (⟨(r + 1) / n_star,
              lt_trans (hdiv_lt hr1_lt) (by dsimp only [L]; omega)⟩ : Fin n₀) = q1 := Fin.ext hdiv1
          have hm1_fin : (⟨(r + 1) % n_star, Nat.mod_lt (r + 1) hn_star⟩ : Fin n_star) =
              ⟨0, hn_star⟩ := Fin.ext hmod1
          obtain ⟨_, hz1, _, _, _⟩ := isStation_iff.mp (hst ⟨q + 1, hq1_lt⟩)
          rw [hq1_n0, hq1_fin, hm1_fin, hz1, Set.union_empty]
        · have hr1_top : ¬ (r + 1 < L * n_star) := by
            have hq1_eq : q + 1 = L := by omega
            rw [hr1_mul, hq1_eq]; exact lt_irrefl _
          simp only [s_plus, hr1_top, dite_false]
          exact congrArg t_step (Fin.ext (by dsimp only [iL, q1]; omega))
      have hq1_β' : t_step q1 ∈ rhoConvexFamily T β' :=
        rhoConvexFamily_mono (half_pos hβ'_pos) (half_le_self hβ'_pos.le) (hstep_fam q1)
      rw [hSr_eq, hSr1_eq, Set.sdiff_self]
      exact ⟨Set.Subset.rfl, mem_soulFamilyRhoSigma_iff.mpr ⟨mem_soulFamilyRho_iff.mpr
        ⟨isSoul_iff.mpr ⟨Set.empty_subset _, (mem_rhoConvexFamily_iff.mp hq1_β').1,
          by simpa using (mem_rhoConvexFamily_iff.mp hq1_β').1⟩,
          hq1_β', by simpa using hq1_β'⟩, by simpa using hγ'.1.le⟩⟩
    · have hr1_lt : r + 1 < L * n_star := by
        calc r + 1 = q * n_star + (rem + 1) := by omega
          _ < q * n_star + n_star := Nat.add_lt_add_left hrem_in _
          _ = (q + 1) * n_star := (Nat.succ_mul q n_star).symm
          _ ≤ L * n_star := Nat.mul_le_mul_right n_star (Nat.succ_le_of_lt hq_lt)
      have hr1_eq : r + 1 = (rem + 1) + q * n_star := by omega
      have hdiv1 : (r + 1) / n_star = q := by
        rw [hr1_eq, Nat.add_mul_div_right (rem + 1) q hn_star, Nat.div_eq_of_lt hrem_in, zero_add]
      have hmod1 : (r + 1) % n_star = rem + 1 := by
        rw [hr1_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_in]
      have hSr1 : s_plus ⟨r + 1, hr⟩ = t_step q0 ∪ st q_fin ⟨rem + 1, hrem_in⟩ := by
        simp only [s_plus, hr1_lt, dite_true]
        have hq0_eq : (⟨(r + 1) / n_star,
            lt_trans (hdiv_lt hr1_lt) (by dsimp only [L]; omega)⟩ : Fin n₀) = q0 := Fin.ext hdiv1
        have hqf_eq : (⟨(r + 1) / n_star, hdiv_lt hr1_lt⟩ : Fin L) = q_fin := Fin.ext hdiv1
        have hmf_eq : (⟨(r + 1) % n_star, Nat.mod_lt (r + 1) hn_star⟩ : Fin n_star) =
            ⟨rem + 1, hrem_in⟩ := Fin.ext hmod1
        rw [hq0_eq, hqf_eq, hmf_eq]
      rw [hSr, hSr1]
      exact ⟨hq_mono ⟨rem, hrem_lt⟩ ⟨rem + 1, hrem_in⟩ (Fin.le_def.mpr (Nat.le_succ rem)),
        by simpa using hq_step ⟨rem + 1, hrem_in⟩ (Nat.succ_pos rem)⟩
  have hs_net : IsNet T β' γ' n₁ t s_plus := by
    refine isNet_iff.mpr ⟨hn₁_pos, monotone_set_of_adj (fun r hr ↦ (hs_adj r hr).1), ?_,
      fun l hl ↦ ?_⟩
    · have hlast_eq : (⟨n₁ - 1, Nat.sub_lt hn₁_pos zero_lt_one⟩ : Fin n₁) =
          ⟨L * n_star, Nat.lt_succ_self (L * n_star)⟩ := Fin.ext rfl
      rw [hlast_eq]
      simp only [s_plus, lt_irrefl (L * n_star), dite_false, hstep_last]
    · let r : ℕ := l.val - 1
      have hr_lt : r + 1 < n₁ := by dsimp only [r]; omega
      have hl_eq : s_plus l = s_plus ⟨r + 1, hr_lt⟩ :=
        congrArg s_plus (Fin.ext (by dsimp only [r]; omega))
      have hprev_eq : s_plus ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩ =
          s_plus ⟨r, Nat.lt_of_succ_lt hr_lt⟩ := rfl
      rw [hl_eq, hprev_eq]
      exact (hs_adj r hr_lt).2
  have hs_prec : SkelPrec γ 3 5 t χ_plus s_plus := by
    refine skelPrec_iff.mpr fun idx ↦ ?_
    by_cases hlt : idx.val < L * n_star
    · let q : ℕ := idx.val / n_star
      have hq_lt : q < L := hdiv_lt hlt
      let q_fin : Fin L := ⟨q, hq_lt⟩
      let q0 : Fin n₀ := ⟨q, lt_trans hq_lt (by dsimp only [L]; omega)⟩
      let q1 : Fin n₀ := ⟨q + 1, by dsimp only [L] at hq_lt; omega⟩
      have hχ_eq : χ_plus idx = χ q0 := by simp only [χ_plus, k_stretch, hlt, dite_true]; rfl
      have hs_eq : s_plus idx =
          t_step q0 ∪ st q_fin ⟨idx.val % n_star, Nat.mod_lt idx.val hn_star⟩ := by
        simp only [s_plus, hlt, dite_true]; rfl
      rw [hχ_eq, hs_eq]
      refine ⟨fun p hp ↦ Or.inl (hslice_lo q0 (by simpa using hp)), fun p hp ↦ ?_⟩
      obtain ⟨_, _, hst_last, hst_mono, _⟩ := isStation_iff.mp (hst q_fin)
      have hsub_q1 : t_step q0 ∪ st q_fin ⟨idx.val % n_star, Nat.mod_lt idx.val hn_star⟩ ⊆
          t_step q1 := by
        refine Set.union_subset (hstep_mono q0 q1 (Fin.le_def.mpr (Nat.le_succ q))) ?_
        exact (hst_mono _ ⟨n_star - 1, Nat.sub_lt hn_star zero_lt_one⟩
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt (Nat.mod_lt idx.val hn_star)))).trans
          (hst_last.trans_subset Set.sdiff_subset)
      have hp_q1 : p 0 ≤ χ q1 + 4 * γ := hslice_hi q1 (hsub_q1 hp)
      have hχ_step : χ q1 - χ q0 ≤ γ := by
        have hs := ((isSkeleton_iff.mp hχ_skel).2 q1 (Nat.succ_pos q)).2
        rwa [(Fin.ext (Nat.add_sub_cancel q 1) : (⟨q1.val - 1, _⟩ : Fin n₀) = q0)] at hs
      simp only [Set.mem_ofPred_eq]; push_cast; linarith
    · have hχ_eq : χ_plus idx = χ iL := by simp only [χ_plus, k_stretch, hlt, dite_false]
      have hs_eq : s_plus idx = t_step iL := by simp only [s_plus, hlt, dite_false]
      rw [hχ_eq, hs_eq]
      refine ⟨fun p hp ↦ hslice_lo iL (by simpa using hp), fun p hp ↦ ?_⟩
      have hp_hi : p 0 ≤ χ iL + 4 * γ := hslice_hi iL hp
      simp only [Set.mem_ofPred_eq]; push_cast; linarith
  exact ⟨s_plus, χ_plus, hs_net, hχ_plus, hs_prec⟩

/-- Condition $(\beta)$: under the same hypotheses as `exists_net_and_skeleton_skelPrec`, for every
$t \in \mathcal{F}_\beta$ there exist an anti-net $\mathbf{s}^- \in \mathcal{A}_{n_1}^t$ and a
skeleton $\boldsymbol{\chi}^- \in \mathcal{R}_{n_1}^t$ of length $n_1 = (n_0 - 1) n_\ast + 1$
satisfying $\mathbf{s}^- \succ_{-3,-5}^t \boldsymbol{\chi}^-$. -/
theorem exists_antiNet_and_skeleton_antiSkelSucc {β γ γ' : ℝ} (hβ : 1 ≤ β)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hγ' : γ' ∈ Set.Ioo (0 : ℝ) (1 / 4))
    {n₀ n_star : ℕ} (hn₀ : 1 / γ + 1 ≤ (n₀ : ℝ))
    {T : Set Plane} (hT : T ∈ compactConvexBodies) (hT_sq : T ⊆ unitSquare)
    (hdiam : Metric.diam T ≤ 1)
    (hstar : ∀ p ∈ soulFamilyRho T (max (2 * β) (γ + 1 / γ) / 2),
      ∃ s_star, IsStation T (max (2 * β) (γ + 1 / γ)) γ' n_star p.2 s_star)
    {t : Set Plane} (ht : t ∈ rhoConvexFamily T β) :
    ∃ (s_minus : Fin ((n₀ - 1) * n_star + 1) → Set Plane)
      (χ_minus : Fin ((n₀ - 1) * n_star + 1) → ℝ),
      IsAntiNet T (max (2 * β) (γ + 1 / γ)) γ' ((n₀ - 1) * n_star + 1) t s_minus ∧
      IsSkeletonFor γ t χ_minus ∧
      AntiSkelSucc γ (-3) (-5) t s_minus χ_minus := by
  have hT_refl : reflectX '' T ∈ compactConvexBodies :=
    image_reflectX_mem_compactConvexBodies_iff.mpr hT
  have hT_refl_sq : reflectX '' T ⊆ unitSquare :=
    image_reflectX_unitSquare ▸ Set.image_mono hT_sq
  have hdiam_refl : Metric.diam (reflectX '' T) ≤ 1 := (diam_image_reflectX T).trans_le hdiam
  have ht_refl : reflectX '' t ∈ rhoConvexFamily (reflectX '' T) β :=
    image_reflectX_mem_rhoConvexFamily_iff.mpr ht
  have hstar_refl : ∀ p ∈ soulFamilyRho (reflectX '' T) (max (2 * β) (γ + 1 / γ) / 2),
      ∃ s_star, IsStation (reflectX '' T) (max (2 * β) (γ + 1 / γ)) γ' n_star p.2 s_star := by
    intro p hp
    have hp_src : (reflectX '' p.1, reflectX '' p.2) ∈
        soulFamilyRho T (max (2 * β) (γ + 1 / γ) / 2) := by
      have hp_eq : (reflectX '' (reflectX '' p.1), reflectX '' (reflectX '' p.2)) = p := by
        ext <;> simp
      exact image_reflectX_mem_soulFamilyRho_iff.mp (hp_eq.symm ▸ hp)
    obtain ⟨s₀, hs₀⟩ := hstar (reflectX '' p.1, reflectX '' p.2) hp_src
    refine ⟨fun l ↦ reflectX '' s₀ l, ?_⟩
    have hs_img := isStation_image_reflectX_iff.mpr hs₀
    rwa [image_reflectX_image_reflectX] at hs_img
  obtain ⟨s_bar, χ_bar, hnet, hskel, hprec⟩ :=
    exists_net_and_skeleton_skelPrec hβ hγ hγ' hn₀ hT_refl hT_refl_sq hdiam_refl hstar_refl ht_refl
  exact ⟨fun l ↦ reflectX '' s_bar l.rev, fun l ↦ -χ_bar l.rev,
    isAntiNet_reflectX_iff.mp hnet, isSkeletonFor_reflectX_iff.mp hskel,
    antiSkelSucc_reflectX_iff.mp hprec⟩

/-- Unconditional uniform version of conditions $(\alpha)$ and $(\beta)$: there exists $n_\ast > 0$
independent of $T$ such that for every $n_0 \ge 1 / \gamma + 1$, every $T \in \mathcal{T}$ with
$T \subseteq [-1, 1]^2$ and $d(T) \le 1$, and every $t \in \mathcal{F}_\beta$, both the net
condition $(\alpha)$ and the anti-net condition $(\beta)$ hold at length
$n_1 = (n_0 - 1) n_\ast + 1$. -/
theorem exists_net_and_antiNet_uniform {β γ γ' : ℝ} (hβ : 1 ≤ β)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hγ' : γ' ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ n_star > 0, ∀ {n₀ : ℕ}, 1 / γ + 1 ≤ (n₀ : ℝ) →
      ∀ T ∈ compactConvexBodies, T ⊆ unitSquare → Metric.diam T ≤ 1 →
        ∀ t ∈ rhoConvexFamily T β,
          (∃ (s_plus : Fin ((n₀ - 1) * n_star + 1) → Set Plane)
             (χ_plus : Fin ((n₀ - 1) * n_star + 1) → ℝ),
            IsNet T (max (2 * β) (γ + 1 / γ)) γ' ((n₀ - 1) * n_star + 1) t s_plus ∧
            IsSkeletonFor γ t χ_plus ∧ SkelPrec γ 3 5 t χ_plus s_plus) ∧
          (∃ (s_minus : Fin ((n₀ - 1) * n_star + 1) → Set Plane)
             (χ_minus : Fin ((n₀ - 1) * n_star + 1) → ℝ),
            IsAntiNet T (max (2 * β) (γ + 1 / γ)) γ' ((n₀ - 1) * n_star + 1) t s_minus ∧
            IsSkeletonFor γ t χ_minus ∧ AntiSkelSucc γ (-3) (-5) t s_minus χ_minus) := by
  have hβ'2 : 2 ≤ max (2 * β) (γ + 1 / γ) :=
    (by linarith : 2 ≤ 2 * β).trans (le_max_left _ _)
  obtain ⟨n_star, hn_star, hstar_unif⟩ := exists_station_uniform hβ'2 hγ'.1
  refine ⟨n_star, hn_star, fun hn₀ T hT hT_sq hdiam t ht ↦
    ⟨exists_net_and_skeleton_skelPrec hβ hγ hγ' hn₀ hT hT_sq hdiam
      (hstar_unif T hT hT_sq hdiam) ht,
     exists_antiNet_and_skeleton_antiSkelSucc hβ hγ hγ' hn₀ hT hT_sq hdiam
      (hstar_unif T hT hT_sq hdiam) ht⟩⟩

/-! ### 3. Fundamental theorems on offspring of souls with bounded directional diameter -/

private theorem seqOrthogonal_seqInter_of_seqDilates {m n : ℕ} {a b : Set Plane}
    {s : Fin m → Set Plane} {p : Fin n → Set Plane} (hdil : SeqDilates s p)
    (horth : SeqOrthogonal (seqInter a p) (seqInter b p)) :
    SeqOrthogonal (seqInter a s) (seqInter b s) := by
  obtain ⟨idx, _, heq, hemp⟩ := seqDilates_iff.mp hdil
  refine seqOrthogonal_iff.mpr fun i ↦ ?_
  by_cases hi : i ∈ Set.range idx
  · obtain ⟨j, rfl⟩ := hi
    simpa only [seqInter_apply, heq j] using seqOrthogonal_iff.mp horth j
  · exact Or.inl (by simp [seqInter_apply, hemp i hi])

private theorem seqStrictlySeparated_seqInter_of_seqDilates {m n : ℕ} {a b : Set Plane}
    {s : Fin m → Set Plane} {p : Fin n → Set Plane} (hdil : SeqDilates s p)
    (hsep : SeqStrictlySeparated (seqInter a p) (seqInter b p)) :
    SeqStrictlySeparated (seqInter a s) (seqInter b s) := by
  obtain ⟨idx, hmono, heq, hemp⟩ := seqDilates_iff.mp hdil
  refine seqStrictlySeparated_iff.mpr fun k l hkl ↦ ?_
  by_cases hk : k ∈ Set.range idx
  · by_cases hl : l ∈ Set.range idx
    · obtain ⟨j₁, rfl⟩ := hk
      obtain ⟨j₂, rfl⟩ := hl
      have hj : j₁ < j₂ :=
        not_le.mp fun hge ↦ absurd (hmono.monotone hge) (not_le.mpr hkl)
      simpa only [seqInter_apply, heq j₁, heq j₂] using seqStrictlySeparated_iff.mp hsep j₁ j₂ hj
    · rw [seqInter_apply b s l, hemp l hl, Set.inter_empty]
      exact areSeparated_empty_right _
  · rw [seqInter_apply a s k, hemp k hk, Set.inter_empty]
    exact areSeparated_empty_left _

/-- Fundamental offspring theorem in the horizontal direction: for $\beta \ge 1$ and
$\gamma, \gamma' \in (0, 1 / 4)$ with $\beta' = \max(2\beta, \gamma + 1 / \gamma)$, there exists an
even positive integer $m'$ independent of $T$ such that every $T \in \mathcal{T}$ with
$T \subseteq [-1, 1]^2$ and $d(T) \le 1$ admits an offspring of souls on $\tau_{\beta\gamma}$ with
values in $\tau_{\beta'\gamma'}$ satisfying $d_x(\mathbf{t}'(t, t_1)) \le 11\gamma$. -/
theorem exists_offspringOfSouls_diamX_le {β γ γ' : ℝ} (hβ : 1 ≤ β)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hγ' : γ' ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ m' : ℕ, 0 < m' ∧ Even m' ∧
      ∀ T ∈ compactConvexBodies, T ⊆ unitSquare → Metric.diam T ≤ 1 →
        ∃ t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane,
          IsOffspringOfSouls (soulFamilyRhoSigma T β γ)
            (soulFamilyRhoSigma T (max (2 * β) (γ + 1 / γ)) γ') m' t' t₁' ∧
          ∀ p ∈ soulFamilyRhoSigma T β γ, seqDiamX (t' p) ≤ 11 * γ := by
  classical
  set β' : ℝ := max (2 * β) (γ + 1 / γ)
  have hβ_pos : 0 < β := by linarith
  have hβ_le_β' : β ≤ β' := (by linarith : β ≤ 2 * β).trans (le_max_left _ _)
  have hβ'2 : 2 ≤ β' := (by linarith : 2 ≤ 2 * β).trans (le_max_left _ _)
  have hβ'_pos : 0 < β' := by linarith
  have hβ_le_half : β ≤ β' / 2 := by
    have : 2 * β ≤ β' := le_max_left _ _
    linarith
  obtain ⟨n_star, hn_star, hstar_unif⟩ := exists_station_uniform hβ'2 hγ'.1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / γ)
  let n₀ : ℕ := k₀ + 1
  have hn₀ : 1 / γ + 1 ≤ (n₀ : ℝ) := by
    dsimp only [n₀]; push_cast; linarith
  let n₁ : ℕ := (n₀ - 1) * n_star + 1
  let n_hat : ℕ := 2 * n₁ + n_star
  have hn_hat_pos : 0 < n_hat := by dsimp only [n_hat, n₁]; omega
  let m' : ℕ := 2 * n_hat
  refine ⟨m', by dsimp only [m']; omega, ⟨n_hat, two_mul n_hat⟩, fun T hT hT_sq hdiam ↦ ?_⟩
  have hstarT := hstar_unif T hT hT_sq hdiam
  let P_star (u : Set Plane) : Prop :=
    ∃ s_star : Fin n_star → Set Plane, IsStation T β' γ' n_star u s_star
  let s_star_of (u : Set Plane) : Fin n_star → Set Plane :=
    if h : P_star u then Classical.choose h else fun _ ↦ ∅
  have hs_star_of : ∀ {p : Set Plane × Set Plane},
      p ∈ soulFamilyRho T (β' / 2) → IsStation T β' γ' n_star p.2 (s_star_of p.2) := by
    intro p hp
    have hP : P_star p.2 := hstarT p hp
    dsimp only [s_star_of]
    rw [dite_eq_left_of_eq_true (eq_true hP)]
    exact Classical.choose_spec hP
  let P_plus (v : Set Plane) : Prop :=
    ∃ sp : Fin n₁ → Set Plane, ∃ χp : Fin n₁ → ℝ,
      IsNet T β' γ' n₁ v sp ∧ IsSkeletonFor γ v χp ∧ SkelPrec γ 3 5 v χp sp
  let s_plus_of (v : Set Plane) : Fin n₁ → Set Plane :=
    if h : P_plus v then Classical.choose h else fun _ ↦ ∅
  let χ_plus_of (v : Set Plane) : Fin n₁ → ℝ :=
    if h : P_plus v then Classical.choose (Classical.choose_spec h) else fun _ ↦ 0
  have hs_plus_of : ∀ {v : Set Plane}, v ∈ rhoConvexFamily T β →
      IsNet T β' γ' n₁ v (s_plus_of v) ∧
        IsSkeletonFor γ v (χ_plus_of v) ∧
        SkelPrec γ 3 5 v (χ_plus_of v) (s_plus_of v) := by
    intro v hv
    have hP : P_plus v :=
      exists_net_and_skeleton_skelPrec hβ hγ hγ' hn₀ hT hT_sq hdiam hstarT hv
    dsimp only [s_plus_of, χ_plus_of]
    rw [dite_eq_left_of_eq_true (eq_true hP), dite_eq_left_of_eq_true (eq_true hP)]
    exact Classical.choose_spec (Classical.choose_spec hP)
  let P_minus (w : Set Plane) : Prop :=
    ∃ sm : Fin n₁ → Set Plane, ∃ χm : Fin n₁ → ℝ,
      IsAntiNet T β' γ' n₁ w sm ∧ IsSkeletonFor γ w χm ∧ AntiSkelSucc γ (-3) (-5) w sm χm
  let s_minus_of (w : Set Plane) : Fin n₁ → Set Plane :=
    if h : P_minus w then Classical.choose h else fun _ ↦ ∅
  let χ_minus_of (w : Set Plane) : Fin n₁ → ℝ :=
    if h : P_minus w then Classical.choose (Classical.choose_spec h) else fun _ ↦ 0
  have hs_minus_of : ∀ {w : Set Plane}, w ∈ rhoConvexFamily T β →
      IsAntiNet T β' γ' n₁ w (s_minus_of w) ∧
        IsSkeletonFor γ w (χ_minus_of w) ∧
        AntiSkelSucc γ (-3) (-5) w (s_minus_of w) (χ_minus_of w) := by
    intro w hw
    have hP : P_minus w :=
      exists_antiNet_and_skeleton_antiSkelSucc hβ hγ hγ' hn₀ hT hT_sq hdiam hstarT hw
    dsimp only [s_minus_of, χ_minus_of]
    rw [dite_eq_left_of_eq_true (eq_true hP), dite_eq_left_of_eq_true (eq_true hP)]
    exact Classical.choose_spec (Classical.choose_spec hP)
  let ChildSpec (p : Set Plane × Set Plane) (tp t₁p : Fin m' → Set Plane) : Prop :=
    (∀ k : Fin m', (tp k, t₁p k) ∈ soulFamilyRhoSigma T β' γ') ∧
      IsSoulPopulation tp t₁p ∧
      seqFullUnion tp = p.1 ∧
      seqDiamX tp ≤ 11 * γ ∧
      firstEntry tp = firstEntry (s_plus_of (p.1 \ p.2)) ∧
      lastEntry tp = lastEntry (s_minus_of p.1) ∧
      SeqOrthogonal (seqInter p.2 (oddMask t₁p)) (seqInter (p.1 \ p.2) (oddMask t₁p)) ∧
      SeqStrictlySeparated (seqInter p.2 (oddMask t₁p)) (seqInter (p.1 \ p.2) (oddMask t₁p)) ∧
      SeqDilates (seqInter p.2 (oddMask t₁p)) (forwardDiff (s_star_of p.2)) ∧
      SeqDilates (seqInter (p.1 \ p.2) (oddMask t₁p)) (forwardDiff (s_plus_of (p.1 \ p.2))) ∧
      SeqDilates (evenMask t₁p) (backwardDiff (s_minus_of p.1))
  have hex_child : ∀ p ∈ soulFamilyRhoSigma T β γ,
      ∃ tp t₁p : Fin m' → Set Plane, ChildSpec p tp t₁p := by
    intro p hp
    rcases mem_soulFamilyRhoSigma_iff.mp hp with ⟨hp_rho, hdiam_p2⟩
    have hp_half : p ∈ soulFamilyRho T (β' / 2) := soulFamilyRho_mono hβ_pos hβ_le_half hp_rho
    rcases mem_soulFamilyRho_iff.mp hp_rho with ⟨_, hp1_fam, hp_diff_fam⟩
    obtain ⟨hplus_net, hplus_skel, hplus_prec⟩ := hs_plus_of hp_diff_fam
    obtain ⟨hminus_anti, hminus_skel, hminus_succ⟩ := hs_minus_of hp1_fam
    obtain ⟨t_sharp, s_minus_dhat, χ_minus_dhat,
        hnet_sharp, hprec_sharp, horth_sharp, hsep_sharp, hfirst_sharp,
        hdil_star, hdil_plus, hanti_dhat, hsucc_dhat, hlast_dhat, hdil_minus, hskel_dhat⟩ :=
      exists_glued_net_and_antiNet hβ'_pos hγ.1 hγ'.1.le hp_half hdiam_p2
        (hs_star_of hp_half) hplus_net hminus_anti hplus_skel hminus_skel hplus_prec hminus_succ
    obtain ⟨tp, t₁p, hmem_tau, hpop, hdil_odd, hdil_even, hunion, hdiamX, hfirst_tp, hlast_tp⟩ :=
      exists_soulPopulation_of_net_antiNet_skeleton hβ_pos hβ_le_β' hγ.1 hγ'.1.le hp1_fam
        hnet_sharp hanti_dhat hskel_dhat hsucc_dhat hprec_sharp
    exact ⟨tp, t₁p, hmem_tau, hpop, hunion, hdiamX,
      hfirst_tp.trans hfirst_sharp, hlast_tp.trans hlast_dhat,
      seqOrthogonal_seqInter_of_seqDilates hdil_odd horth_sharp,
      seqStrictlySeparated_seqInter_of_seqDilates hdil_odd hsep_sharp,
      (hdil_odd.seqInter p.2).trans hdil_star,
      (hdil_odd.seqInter (p.1 \ p.2)).trans hdil_plus,
      hdil_even.trans hdil_minus⟩
  let t' (p : Set Plane × Set Plane) : Fin m' → Set Plane :=
    if h : p ∈ soulFamilyRhoSigma T β γ then Classical.choose (hex_child p h) else fun _ ↦ ∅
  let t₁' (p : Set Plane × Set Plane) : Fin m' → Set Plane :=
    if h : p ∈ soulFamilyRhoSigma T β γ then
      Classical.choose (Classical.choose_spec (hex_child p h))
    else fun _ ↦ ∅
  have hspec : ∀ {p : Set Plane × Set Plane},
      p ∈ soulFamilyRhoSigma T β γ → ChildSpec p (t' p) (t₁' p) := by
    intro p hp
    dsimp only [t', t₁']
    rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_left_of_eq_true (eq_true hp)]
    exact Classical.choose_spec (Classical.choose_spec (hex_child p hp))
  refine ⟨t', t₁', isOffspringOfSouls_iff.mpr
    ⟨by dsimp only [m']; omega, ⟨n_hat, two_mul n_hat⟩,
      fun p hp ↦ (hspec hp).1, fun p hp ↦ (hspec hp).2.1,
      isDust_iff.mpr fun p hp ↦ ?_,
      isAntiDust_iff.mpr fun p hp q hq hpq ↦ ?_,
      isFilling_iff.mpr fun p hp ↦ ?_⟩,
    fun p hp ↦ (hspec hp).2.2.2.1⟩
  · have hp_s := hspec hp
    refine ⟨hp_s.2.2.2.2.2.2.1, hp_s.2.2.2.2.2.2.2.1,
      fun q hq hpq ↦ seqEquiv_iff.mpr ⟨n_star, forwardDiff (s_star_of p.2),
        hp_s.2.2.2.2.2.2.2.2.1, hpq ▸ (hspec hq).2.2.2.2.2.2.2.2.1⟩,
      fun q hq hpq ↦ seqEquiv_iff.mpr ⟨n₁, forwardDiff (s_plus_of (p.1 \ p.2)),
        hp_s.2.2.2.2.2.2.2.2.2.1, hpq ▸ (hspec hq).2.2.2.2.2.2.2.2.2.1⟩⟩
  · exact seqEquiv_iff.mpr ⟨n₁, backwardDiff (s_minus_of p.1), (hspec hp).2.2.2.2.2.2.2.2.2.2,
      hpq ▸ (hspec hq).2.2.2.2.2.2.2.2.2.2⟩
  · have hp_s := hspec hp
    exact ⟨hp_s.2.2.1.symm,
      fun q hq hpq ↦ hp_s.2.2.2.2.1.trans (hpq ▸ (hspec hq).2.2.2.2.1.symm),
      fun q hq hpq ↦ hp_s.2.2.2.2.2.1.trans (hpq ▸ (hspec hq).2.2.2.2.2.1.symm)⟩

private theorem image_swapXYSoul_soulFamilyRhoSigma (T : Set Plane) (ρ σ : ℝ) :
    swapXYSoul '' soulFamilyRhoSigma T ρ σ = soulFamilyRhoSigma (swapXY '' T) ρ σ := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [swapXYSoul_def]
    exact image_swapXY_mem_soulFamilyRhoSigma_iff.mpr hp
  · intro hq
    refine ⟨swapXYSoul q, ?_, swapXYSoul_swapXYSoul q⟩
    rw [swapXYSoul_def]
    have hq_eq : (swapXY '' (swapXY '' q.1), swapXY '' (swapXY '' q.2)) = q := by
      ext <;> simp
    exact image_swapXY_mem_soulFamilyRhoSigma_iff.mp (hq_eq.symm ▸ hq)

/-- Fundamental offspring corollary in the vertical direction: under the same hypotheses as
`exists_offspringOfSouls_diamX_le`, there exists an even positive integer $m'$ independent of $T$
such that every $T \in \mathcal{T}$ with $T \subseteq [-1, 1]^2$ and $d(T) \le 1$ admits an
offspring of souls on $\tau_{\beta\gamma}$ with values in $\tau_{\beta'\gamma'}$ satisfying
$d_y(\mathbf{t}'(t, t_1)) \le 11\gamma$. -/
theorem exists_offspringOfSouls_diamY_le {β γ γ' : ℝ} (hβ : 1 ≤ β)
    (hγ : γ ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hγ' : γ' ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    ∃ m' : ℕ, 0 < m' ∧ Even m' ∧
      ∀ T ∈ compactConvexBodies, T ⊆ unitSquare → Metric.diam T ≤ 1 →
        ∃ t' t₁' : (Set Plane × Set Plane) → Fin m' → Set Plane,
          IsOffspringOfSouls (soulFamilyRhoSigma T β γ)
            (soulFamilyRhoSigma T (max (2 * β) (γ + 1 / γ)) γ') m' t' t₁' ∧
          ∀ p ∈ soulFamilyRhoSigma T β γ, seqDiamY (t' p) ≤ 11 * γ := by
  obtain ⟨m', hm'_pos, hm'_even, hX⟩ := exists_offspringOfSouls_diamX_le hβ hγ hγ'
  refine ⟨m', hm'_pos, hm'_even, fun T hT hT_sq hdiam ↦ ?_⟩
  obtain ⟨t'_xy, t₁'_xy, hoff_xy, hdiamX⟩ := hX (swapXY '' T)
    (image_swapXY_mem_compactConvexBodies_iff.mpr hT)
    (image_swapXY_unitSquare ▸ Set.image_mono hT_sq)
    ((diam_image_swapXY T).trans_le hdiam)
  rw [← image_swapXYSoul_soulFamilyRhoSigma T β γ,
    ← image_swapXYSoul_soulFamilyRhoSigma T (max (2 * β) (γ + 1 / γ)) γ'] at hoff_xy
  refine ⟨fun p k ↦ swapXY '' t'_xy (swapXYSoul p) k,
    fun p k ↦ swapXY '' t₁'_xy (swapXYSoul p) k, hoff_xy.conj_swapXY, fun p hp ↦ ?_⟩
  rw [seqDiamY_swapXY]
  exact hdiamX (swapXYSoul p)
    (swapXYSoul_def p ▸ image_swapXY_mem_soulFamilyRhoSigma_iff.mpr hp)

end Papers.arxiv_2407_03016

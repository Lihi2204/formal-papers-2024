module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Paszkiewicz, "The Convex Peano Curve
   Does Exist", arXiv:2407.03016, https://arxiv.org/abs/2407.03016v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03016.CutPerturbation
public import Papers.arxiv_2407_03016.PacksAndStations
public import Papers.arxiv_2407_03016.Souls

/-!
# Constructions of Relative Nets, $\varrho$-Convex Chains, and Uniform Stations

Planar grid coverings of $[-1, 1]^2$, small-Hausdorff-distance relative nets in
$\mathcal{N}_j^{(t, t_1)}$, the advance-step distance threshold $\varepsilon(\delta) > 0$,
$\varrho$-convex Hausdorff-step chains between $t \setminus t_1$ and $t$, uniform relative-net
concatenation, and uniform existence of stations $\mathcal{S}_{n_\ast}^{t_1}$ independent of
$T \in \mathcal{T}$ ($T \subseteq [-1, 1]^2$, $d(T) \le 1$), formalized under standard Lean axioms.

## Main declarations

* `unitSquare`, `mem_unitSquare_iff`, `image_swapXY_unitSquare`, `image_reflectX_unitSquare`:
  closed square $[-1, 1]^2 \subseteq \mathbb{R}^2$ and invariance under $I_{xy}$ and $I_x$.
* `exists_relNet_of_hausdorffDist_le`: uniform parameters $\delta > 0$ and $j > 0$ (independent of
  $T$) ensuring $\mathcal{N}_j^{(t, t_1)} \ne \emptyset$ whenever $(t, t_1) \in \tau_{\beta' / 2}$
  satisfies $d_H(t, t \setminus t_1) \le \delta$.
* `cutAdvanceEps`, `cutAdvanceEps_pos`, `cutAdvanceEps_lt_infDist`,
  `exists_rhoConvexFamily_advance`: advance threshold $\varepsilon(\delta) > 0$ and construction of
  $s \in \mathcal{F}_\varrho$ advancing $r$ by $\varepsilon(\delta)$ within Hausdorff distance
  $\delta$.
* `exists_rhoConvexFamily_chain_hausdorffDist_le`: uniform length $k > 0$ (independent of $T$) for
  monotone chains $t \setminus t_1 = c(0) \subseteq \dots \subseteq c(k - 1) = t$ in
  $\mathcal{F}_{\beta' / 2}$ with step Hausdorff distance $\le \delta$.
* `exists_relNet_uniform`, `exists_station_uniform`: uniform length $n_\ast > 0$ (independent of
  $T$) such that every $(t, t_1) \in \tau_{\beta' / 2}$ admits a relative net in
  $\mathcal{N}_{n_\ast}^{(t, t_1)}$ and a station in $\mathcal{S}_{n_\ast}^{t_1}$.

## Source correspondence

* `exists_relNet_of_hausdorffDist_le`:  in
  `main.tex` lines 2092–2095 and 2209–2216 (`arXiv:2407.03016v1`).
* `exists_rhoConvexFamily_chain_hausdorffDist_le`:  in
  `main.tex` lines 2097–2099 and 2265–2269 (`arXiv:2407.03016v1`).
* `exists_relNet_uniform`:  in `main.tex` lines
  2102–2110 (`arXiv:2407.03016v1`).
* `exists_station_uniform`:  proof in
  `main.tex` lines 1244–1250 and 2118–2120 (`arXiv:2407.03016v1`).
* `cutAdvanceEps`, `exists_rhoConvexFamily_advance`: lines 2222–2228 and  in
  `main.tex` lines 2239–2261 (`arXiv:2407.03016v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_03016

/-! ### 1. The unit square $[-1, 1]^2$ and Hausdorff-distance helpers -/

/-- The closed square $[-1, 1] \times [-1, 1] \subseteq \mathbb{R}^2$. -/
def unitSquare : Set Plane :=
  { p : Plane | p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-1) 1 }

theorem unitSquare_def :
    unitSquare = { p : Plane | p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-1) 1 } := by rfl

@[simp, grind =] theorem mem_unitSquare_iff {p : Plane} :
    p ∈ unitSquare ↔ p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-1) 1 := by rfl

@[simp] theorem image_swapXY_unitSquare : swapXY '' unitSquare = unitSquare := by
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_unitSquare_iff] at hq
    rw [mem_unitSquare_iff, swapXY_coord_zero, swapXY_coord_one]
    exact ⟨hq.2, hq.1⟩
  · intro hp
    refine ⟨swapXY p, ?_, swapXY_swapXY p⟩
    rw [mem_unitSquare_iff] at hp
    rw [mem_unitSquare_iff, swapXY_coord_zero, swapXY_coord_one]
    exact ⟨hp.2, hp.1⟩

@[simp] theorem image_reflectX_unitSquare : reflectX '' unitSquare = unitSquare := by
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_unitSquare_iff] at hq
    rw [mem_unitSquare_iff, reflectX_coord_zero, reflectX_coord_one]
    exact ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩
  · intro hp
    refine ⟨reflectX p, ?_, reflectX_reflectX p⟩
    rw [mem_unitSquare_iff] at hp
    rw [mem_unitSquare_iff, reflectX_coord_zero, reflectX_coord_one]
    exact ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2⟩

private theorem hausdorffDist_sandwich {A B C : Set Plane} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hA_ne : A.Nonempty) (hC_bdd : Bornology.IsBounded C) :
    Metric.hausdorffDist A B ≤ Metric.hausdorffDist A C ∧
      Metric.hausdorffDist B C ≤ Metric.hausdorffDist A C := by
  have hB_ne : B.Nonempty := hA_ne.mono hAB
  have hC_ne : C.Nonempty := hB_ne.mono hBC
  have hA_bdd : Bornology.IsBounded A := hC_bdd.subset (hAB.trans hBC)
  refine ⟨Metric.hausdorffDist_le_of_infDist Metric.hausdorffDist_nonneg ?_ ?_,
    Metric.hausdorffDist_le_of_infDist Metric.hausdorffDist_nonneg ?_ ?_⟩
  · intro x hx
    rw [Metric.infDist_zero_of_mem (hAB hx)]
    exact Metric.hausdorffDist_nonneg
  · intro y hy
    exact infDist_le_hausdorffDist_of_mem_right hA_ne hC_ne hA_bdd hC_bdd (hBC hy)
  · intro y hy
    rw [Metric.infDist_zero_of_mem (hBC hy)]
    exact Metric.hausdorffDist_nonneg
  · intro z hz
    exact (Metric.infDist_le_infDist_of_subset hAB hA_ne).trans
      (infDist_le_hausdorffDist_of_mem_right hA_ne hC_ne hA_bdd hC_bdd hz)

private theorem pair_empty_mem_soulFamilyRhoSigma {T : Set Plane} {β' γ' : ℝ} (hγ' : 0 ≤ γ')
    {u : Set Plane} (hu : u ∈ rhoConvexFamily T β') :
    (u, ∅) ∈ soulFamilyRhoSigma T β' γ' :=
  mem_soulFamilyRhoSigma_iff.mpr ⟨mem_soulFamilyRho_iff.mpr
    ⟨isSoul_iff.mpr ⟨Set.empty_subset _, (mem_rhoConvexFamily_iff.mp hu).1,
      by simpa using (mem_rhoConvexFamily_iff.mp hu).1⟩, hu, by simpa using hu⟩,
    by simpa using hγ'⟩

private theorem sdiff_pair_mem_soulFamilyRhoSigma {T : Set Plane} {β' γ' : ℝ} {a b : Set Plane}
    (ha : a ∈ rhoConvexFamily T β') (hb : b ∈ rhoConvexFamily T β') (hba : b ⊆ a)
    (hd : Metric.diam (a \ b) ≤ γ') : (a, a \ b) ∈ soulFamilyRhoSigma T β' γ' := by
  have hcancel : a \ (a \ b) = b := by
    rw [Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right hba]
  refine mem_soulFamilyRhoSigma_iff.mpr ⟨mem_soulFamilyRho_iff.mpr
    ⟨isSoul_iff.mpr ⟨Set.sdiff_subset, (mem_rhoConvexFamily_iff.mp ha).1, ?_⟩, ha, ?_⟩, hd⟩
  · dsimp only; rw [hcancel]; exact (mem_rhoConvexFamily_iff.mp hb).1
  · dsimp only; rw [hcancel]; exact hb

private theorem monotone_of_adj {n : ℕ} {s : Fin n → Set Plane}
    (hadj : ∀ (m : ℕ) (hm : m + 1 < n), s ⟨m, Nat.lt_of_succ_lt hm⟩ ⊆ s ⟨m + 1, hm⟩) :
    ∀ i j : Fin n, i ≤ j → s i ⊆ s j := by
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ (hd : i.val + d < n), s i ⊆ s ⟨i.val + d, hd⟩ := by
    intro d; induction d with
    | zero => intro hd; exact le_of_eq (congrArg s (Fin.ext (Nat.add_zero i.val)))
    | succ d ih =>
      intro hd
      exact (ih (Nat.lt_of_succ_lt hd)).trans (hadj (i.val + d) hd)
  have hj_eq : j = ⟨i.val + (j.val - i.val), by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [hj_eq]
  exact hstep (j.val - i.val) (by omega)

/-! ### 2. Small-Hausdorff-distance relative nets -/

private def gridInterval (w : ℝ) (a : ℕ) : Set ℝ :=
  Set.Icc (-1 + (a : ℝ) * w) (-1 + ((a + 1 : ℕ) : ℝ) * w)

private theorem exists_mem_gridInterval (w : ℝ) :
    ∀ (m : ℕ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) (-1 + ((m + 1 : ℕ) : ℝ) * w) →
      ∃ a < m + 1, x ∈ gridInterval w a := by
  intro m; induction m with
  | zero =>
    intro x hx
    exact ⟨0, Nat.zero_lt_one, by simpa [gridInterval] using hx⟩
  | succ m ih =>
    intro x hx
    by_cases hle : x ≤ -1 + ((m + 1 : ℕ) : ℝ) * w
    · obtain ⟨a, ha, hxa⟩ := ih ⟨hx.1, hle⟩
      exact ⟨a, Nat.lt_succ_of_lt ha, hxa⟩
    · push Not at hle
      exact ⟨m + 1, Nat.lt_succ_self (m + 1), hle.le, hx.2⟩

private theorem exists_pos_forall_le_of_fin {K : ℕ} (hK : 0 < K) {f : Fin K → ℝ}
    (hf : ∀ i, 0 < f i) : ∃ δ > 0, ∀ i : Fin K, δ ≤ f i := by
  induction K with
  | zero => exact absurd hK (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨f ⟨0, Nat.zero_lt_one⟩, hf _, fun i ↦ by fin_cases i; exact le_rfl⟩
    · obtain ⟨δ₀, hδ₀, hle⟩ := ih hm (fun j ↦ hf ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      refine ⟨min δ₀ (f ⟨m, Nat.lt_succ_self m⟩), lt_min hδ₀ (hf _), fun i ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ i.isLt) with hi | hi
      · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hi
        rw [hi_eq]; exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle ⟨i.val, hi⟩)

/-- For $\beta' \ge 2$ and $\gamma' > 0$, there exist $\delta > 0$ and $j > 0$ independent of $T$
such that for every $T \in \mathcal{T}$ with $T \subseteq [-1, 1]^2$ and $d(T) \le 1$, and every
soul $(t, t_1) \in \tau_{\beta' / 2}$ with $d_H(t, t \setminus t_1) \le \delta$, the family
$\mathcal{N}_j^{(t, t_1)}$ is nonempty. -/
theorem exists_relNet_of_hausdorffDist_le {β' γ' : ℝ} (hβ' : 2 ≤ β') (hγ' : 0 < γ') :
    ∃ δ > 0, ∃ j > 0, ∀ T ∈ compactConvexBodies, T ⊆ unitSquare → Metric.diam T ≤ 1 →
      ∀ p ∈ soulFamilyRho T (β' / 2), Metric.hausdorffDist p.1 (p.1 \ p.2) ≤ δ →
        ∃ s, IsRelNet T β' γ' j p s := by
  have hβ'_half_ge1 : 1 ≤ β' / 2 := by linarith
  have hβ'_half_pos : 0 < β' / 2 := by linarith
  have hβ'_pos : 0 < β' := by linarith
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (12 / γ')
  let M : ℕ := M₀ + 1
  have hM_pos : 0 < M := Nat.succ_pos M₀
  have hM_cast_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_gt : 12 / γ' < (M : ℝ) := hM₀.trans (by exact_mod_cast Nat.lt_succ_self M₀)
  let w : ℝ := 2 / (M : ℝ)
  have hw_pos : 0 < w := by positivity
  have h2w_le : 2 * w ≤ γ' / 3 := by
    dsimp only [w]
    have h1 : 12 < (M : ℝ) * γ' := (div_lt_iff₀ hγ').mp hM_gt
    rw [show 2 * (2 / (M : ℝ)) = 4 / (M : ℝ) by ring, div_le_iff₀ hM_cast_pos]
    linarith
  let K : ℕ := M * M
  have hK_pos : 0 < K := Nat.mul_pos hM_pos hM_pos
  have hK_cast_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  let cell : Fin K → Set Plane := fun idx ↦
    { q : Plane | q 0 ∈ gridInterval w (idx.val / M) ∧ q 1 ∈ gridInterval w (idx.val % M) }
  have hcell_cover : ∀ q ∈ unitSquare, ∃ idx : Fin K, q ∈ cell idx := by
    intro q hq
    rw [mem_unitSquare_iff] at hq
    have htop : -1 + ((M₀ + 1 : ℕ) : ℝ) * w = 1 := by
      change -1 + (M : ℝ) * (2 / (M : ℝ)) = 1
      rw [mul_div_cancel₀ 2 hM_cast_pos.ne']; norm_num
    obtain ⟨ax, hax, hq0⟩ := exists_mem_gridInterval w M₀ ⟨hq.1.1, hq.1.2.trans_eq htop.symm⟩
    obtain ⟨ay, hay, hq1⟩ := exists_mem_gridInterval w M₀ ⟨hq.2.1, hq.2.2.trans_eq htop.symm⟩
    have haxM : ax < M := hax
    have hayM : ay < M := hay
    have hidx_lt : ay + ax * M < K := calc
      ay + ax * M < M + ax * M := Nat.add_lt_add_right hayM _
      _ = (ax + 1) * M := by ring
      _ ≤ M * M := Nat.mul_le_mul_right M (Nat.succ_le_of_lt haxM)
    have hdiv : (ay + ax * M) / M = ax := by
      rw [Nat.add_mul_div_right ay ax hM_pos, Nat.div_eq_of_lt hayM, zero_add]
    have hmod : (ay + ax * M) % M = ay := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hayM]
    refine ⟨⟨ay + ax * M, hidx_lt⟩, ?_, ?_⟩
    · dsimp only; rw [hdiv]; exact hq0
    · dsimp only; rw [hmod]; exact hq1
  have hcell_diam : ∀ (idx : Fin K) {Δ : Set Plane}, Δ ⊆ cell idx → Metric.diam Δ ≤ γ' / 3 := by
    intro idx Δ hΔ
    refine (Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv ↦ ?_).trans h2w_le
    have hu_c := hΔ hu
    have hv_c := hΔ hv
    have habs0 : |u 0 - v 0| ≤ w := by
      rcases hu_c.1 with ⟨hu1, hu2⟩; rcases hv_c.1 with ⟨hv1, hv2⟩
      push_cast at hu2 hv2; rw [abs_le]; constructor <;> linarith
    have habs1 : |u 1 - v 1| ≤ w := by
      rcases hu_c.2 with ⟨hu1, hu2⟩; rcases hv_c.2 with ⟨hv1, hv2⟩
      push_cast at hu2 hv2; rw [abs_le]; constructor <;> linarith
    refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    have hsq0 : (u 0 - v 0) ^ 2 ≤ w ^ 2 :=
      sq_abs (u 0 - v 0) ▸ (sq_le_sq₀ (abs_nonneg _) hw_pos.le).mpr habs0
    have hsq1 : (u 1 - v 1) ^ 2 ≤ w ^ 2 :=
      sq_abs (u 1 - v 1) ▸ (sq_le_sq₀ (abs_nonneg _) hw_pos.le).mpr habs1
    have h4 : (2 * w) ^ 2 = 4 * w ^ 2 := by ring
    linarith [sq_nonneg w]
  let ρ : ℕ → ℝ := fun h ↦ β' / 2 + (h : ℝ) / (K : ℝ) * (β' / 2)
  have hρ_zero : ρ 0 = β' / 2 := by simp [ρ]
  have hρ_K : ρ K = β' := by
    dsimp only [ρ]; rw [div_self hK_cast_pos.ne']; ring
  have hρ_ge_half : ∀ h : ℕ, β' / 2 ≤ ρ h := fun h ↦ by
    dsimp only [ρ]; linarith [show 0 ≤ (h : ℝ) / (K : ℝ) * (β' / 2) by positivity]
  have hρ_ge1 : ∀ h : ℕ, 1 ≤ ρ h := fun h ↦ hβ'_half_ge1.trans (hρ_ge_half h)
  have hρ_lt : ∀ h : ℕ, ρ h < ρ (h + 1) := fun h ↦ by
    dsimp only [ρ]; push_cast
    have hdiff : ((h : ℝ) + 1) / (K : ℝ) * (β' / 2) - (h : ℝ) / (K : ℝ) * (β' / 2) =
        1 / (K : ℝ) * (β' / 2) := by ring
    have hpos : 0 < 1 / (K : ℝ) * (β' / 2) := by positivity
    linarith
  have hρ_le_β' : ∀ {h : ℕ}, h ≤ K → ρ h ≤ β' := fun {h} hh ↦ by
    rw [← hρ_K]; dsimp only [ρ]
    have hcast : (h : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hh
    have hdiv : (h : ℝ) / (K : ℝ) ≤ (K : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_right hcast hK_cast_pos.le
    linarith [mul_le_mul_of_nonneg_right hdiv hβ'_half_pos.le]
  obtain ⟨δ, hδ_pos, hδ_le⟩ := exists_pos_forall_le_of_fin hK_pos
    (f := fun i : Fin K ↦ cutStepRadius γ' (ρ i.val) (ρ (i.val + 1)))
    (fun i ↦ (cutStepRadius_pos hγ' (hρ_ge1 i.val) (hρ_lt i.val)).1)
  refine ⟨δ, hδ_pos, K + 1, Nat.succ_pos K, fun T hT hT_sq hdiam p hp hd_p ↦ ?_⟩
  rcases p with ⟨t, t₁⟩
  rcases mem_soulFamilyRho_iff.mp hp with ⟨ht_soul, ht_fam, htt₁_fam⟩
  dsimp only at ht_fam htt₁_fam hd_p ⊢
  rcases mem_rhoConvexFamily_iff.mp ht_fam with ⟨ht_body, ht_sub, _⟩
  rcases mem_rhoConvexFamily_iff.mp htt₁_fam with ⟨htt₁_body, _, _⟩
  have htt₁_ne := nonempty_of_mem_compactConvexBodies htt₁_body
  have ht_bdd := isBounded_of_mem_compactConvexBodies ht_body
  let StepProp : ℕ → Set Plane → Prop := fun h r ↦
    r ∈ rhoConvexFamily T (ρ h) ∧ t \ t₁ ⊆ r ∧ r ⊆ t
  have hstep_ex : ∀ (h : ℕ) (hh : h < K) {r : Set Plane}, StepProp h r →
      ∃ r_bar : Set Plane, StepProp (h + 1) r_bar ∧
        r ⊆ r_bar ∧ cell ⟨h, hh⟩ ∩ t ⊆ r_bar ∧ Metric.diam (r_bar \ r) ≤ γ' := by
    intro h hh r ⟨hr_fam, htt₁_r, hrt⟩
    have ht_ρh : t ∈ rhoConvexFamily T (ρ h) :=
      rhoConvexFamily_mono hβ'_half_pos (hρ_ge_half h) ht_fam
    have hd_rt : Metric.hausdorffDist r t ≤ cutStepRadius γ' (ρ h) (ρ (h + 1)) := by
      have hs := (hausdorffDist_sandwich htt₁_r hrt htt₁_ne ht_bdd).2
      rw [Metric.hausdorffDist_comm] at hd_p
      exact (hs.trans hd_p).trans (hδ_le ⟨h, hh⟩)
    let Δ : Set Plane := cell ⟨h, hh⟩ ∩ (t \ r)
    obtain ⟨r_bar, hr_bar_fam, h_union, hr_bar_t, hd_diff⟩ :=
      exists_intermediate_rhoConvexFamily_of_hausdorffDist_le hT hdiam hγ' (hρ_ge1 h) (hρ_lt h)
        hr_fam ht_ρh hrt Set.inter_subset_right hd_rt (hcell_diam ⟨h, hh⟩ Set.inter_subset_left)
    have hr_sub : r ⊆ r_bar := Set.subset_union_left.trans h_union
    have hcell_sub : cell ⟨h, hh⟩ ∩ t ⊆ r_bar := fun z ⟨hzc, hzt⟩ ↦ by
      by_cases hzr : z ∈ r
      · exact hr_sub hzr
      · exact h_union (Or.inr ⟨hzc, hzt, hzr⟩)
    exact ⟨r_bar, ⟨hr_bar_fam, htt₁_r.trans hr_sub, hr_bar_t⟩, hr_sub, hcell_sub, hd_diff⟩
  let build : (h : ℕ) → { r : Set Plane // StepProp h r } := fun h ↦
    Nat.rec ⟨t \ t₁, ⟨hρ_zero ▸ htt₁_fam, Set.Subset.rfl, Set.sdiff_subset⟩⟩
      (fun m prev ↦
        if hm : m < K then
          ⟨Classical.choose (hstep_ex m hm prev.2),
            (Classical.choose_spec (hstep_ex m hm prev.2)).1⟩
        else
          ⟨t, ⟨rhoConvexFamily_mono hβ'_half_pos (hρ_ge_half (m + 1)) ht_fam,
            Set.sdiff_subset, Set.Subset.rfl⟩⟩) h
  have hbuild_succ : ∀ (m : ℕ) (hm : m < K),
      (build m).1 ⊆ (build (m + 1)).1 ∧
        cell ⟨m, hm⟩ ∩ t ⊆ (build (m + 1)).1 ∧
        Metric.diam ((build (m + 1)).1 \ (build m).1) ≤ γ' := by
    intro m hm
    have heq : (build (m + 1)).1 = Classical.choose (hstep_ex m hm (build m).2) := by
      change (if hm' : m < K then
        (⟨Classical.choose (hstep_ex m hm' (build m).2),
          (Classical.choose_spec (hstep_ex m hm' (build m).2)).1⟩ : { r // StepProp (m + 1) r })
        else _).1 = _
      split_ifs; rfl
    rw [heq]
    exact (Classical.choose_spec (hstep_ex m hm (build m).2)).2
  let s : Fin (K + 1) → Set Plane := fun l ↦ (build l.val).1
  have hs_adj : ∀ (m : ℕ) (hm : m + 1 < K + 1), s ⟨m, Nat.lt_of_succ_lt hm⟩ ⊆ s ⟨m + 1, hm⟩ :=
    fun m hm ↦ (hbuild_succ m (Nat.lt_of_succ_lt_succ hm)).1
  have hs_mono : ∀ i l : Fin (K + 1), i ≤ l → s i ⊆ s l := monotone_of_adj hs_adj
  have hs_top : s ⟨K, Nat.lt_succ_self K⟩ = t := by
    refine Set.Subset.antisymm (build K).2.2.2 fun x hxt ↦ ?_
    obtain ⟨idx, hx_cell⟩ := hcell_cover x (hT_sq (ht_sub hxt))
    have hx_step : x ∈ s ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ :=
      (hbuild_succ idx.val idx.isLt).2.1 ⟨hx_cell, hxt⟩
    exact hs_mono ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩ ⟨K, Nat.lt_succ_self K⟩
      (Fin.le_def.mpr (Nat.succ_le_of_lt idx.isLt)) hx_step
  refine ⟨s, isRelNet_iff.mpr ⟨Nat.succ_pos K, isNet_iff.mpr ⟨Nat.succ_pos K, hs_mono, ?_, ?_⟩,
    rfl⟩⟩
  · simpa using hs_top
  · intro l hl
    let m : ℕ := l.val - 1
    have hm_lt : m < K := by omega
    change ((build l.val).1, (build l.val).1 \ (build m).1) ∈ soulFamilyRhoSigma T β' γ'
    have hl_val : l.val = m + 1 := by omega
    rw [hl_val]
    have hfam_next : (build (m + 1)).1 ∈ rhoConvexFamily T β' :=
      rhoConvexFamily_mono (zero_lt_one.trans_le (hρ_ge1 (m + 1)))
        (hρ_le_β' (Nat.succ_le_of_lt hm_lt)) (build (m + 1)).2.1
    have hfam_prev : (build m).1 ∈ rhoConvexFamily T β' :=
      rhoConvexFamily_mono (zero_lt_one.trans_le (hρ_ge1 m)) (hρ_le_β' hm_lt.le) (build m).2.1
    exact sdiff_pair_mem_soulFamilyRhoSigma hfam_next hfam_prev (hbuild_succ m hm_lt).1
      (hbuild_succ m hm_lt).2.2

/-! ### 3. Advance step $\varepsilon(\delta)$ and  -/

/-- Advance-step distance threshold
$\varepsilon(\delta) = \inf \{ \|\bar{z} - z\| : \bar{z} \in \overline{B}((0, -\varrho), \varrho),\;
z \in \overline{B}(0, 1) \setminus \overline{B}((0, \delta - \varrho), \varrho) \}$. -/
noncomputable def cutAdvanceEps (ρ δ : ℝ) : ℝ :=
  sInf ((fun p : Plane × Plane ↦ ‖p.1 - p.2‖) ''
    (Metric.closedBall (pt 0 (-ρ)) ρ ×ˢ
      (Metric.closedBall (0 : Plane) 1 \ Metric.closedBall (pt 0 (δ - ρ)) ρ)))

theorem cutAdvanceEps_def (ρ δ : ℝ) :
    cutAdvanceEps ρ δ =
      sInf ((fun p : Plane × Plane ↦ ‖p.1 - p.2‖) ''
        (Metric.closedBall (pt 0 (-ρ)) ρ ×ˢ
          (Metric.closedBall (0 : Plane) 1 \ Metric.closedBall (pt 0 (δ - ρ)) ρ))) := by rfl

private theorem dist_sub_gt_on_advanceRegion {ρ δ : ℝ} (hρ : 1 ≤ ρ) (hδ : 0 < δ) (hδ1 : δ < 1)
    {z : Plane}
    (hz : z ∈ Metric.closedBall (0 : Plane) 1 \ Metric.closedBall (pt 0 (δ - ρ)) ρ) :
    δ * ((2 * ρ + 1) * (ρ - 1) + ρ * (1 - δ)) / ((ρ - δ) * (2 * ρ + 1)) <
      dist z (pt 0 (-ρ)) - ρ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hρδ_pos : 0 < ρ - δ := by linarith
  have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz.1
  have hz_u1 : z 0 ^ 2 + z 1 ^ 2 ≤ 1 := by
    have h1 : ‖z‖ ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (norm_nonneg z) zero_le_one).mpr hz_norm
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, one_pow] at h1
  have hz_c2 : ρ ^ 2 < z 0 ^ 2 + (z 1 + ρ - δ) ^ 2 := by
    have hgt : ρ < dist z (pt 0 (δ - ρ)) :=
      not_le.mp (fun hle ↦ hz.2 (Metric.mem_closedBall.mpr hle))
    have hsq := (sq_lt_sq₀ hρ_pos.le dist_nonneg).mpr hgt
    conv_rhs at hsq => rw [← pt_eta z]
    rw [dist_sq_pt] at hsq
    linarith [show (z 0 - 0) ^ 2 + (z 1 - (δ - ρ)) ^ 2 = z 0 ^ 2 + (z 1 + ρ - δ) ^ 2 by ring]
  have hc1_sq : dist z (pt 0 (-ρ)) ^ 2 = z 0 ^ 2 + (z 1 + ρ) ^ 2 := by
    conv_lhs => rw [← pt_eta z]
    rw [dist_sq_pt]; ring
  let K₀ : ℝ := δ * ((2 * ρ + 1) * (ρ - 1) + ρ * (1 - δ))
  have hK₀_pos : 0 < K₀ := by
    dsimp only [K₀]
    have h1 : 0 ≤ (2 * ρ + 1) * (ρ - 1) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 < ρ * (1 - δ) := mul_pos hρ_pos (by linarith)
    exact mul_pos hδ (by linarith)
  have hquad_gt : K₀ < (ρ - δ) * (dist z (pt 0 (-ρ)) ^ 2 - ρ ^ 2) := by
    rw [hc1_sq]
    have hid : (ρ - δ) * (z 0 ^ 2 + (z 1 + ρ) ^ 2 - ρ ^ 2) =
        ρ * (z 0 ^ 2 + (z 1 + ρ - δ) ^ 2 - ρ ^ 2) +
          δ * (1 - (z 0 ^ 2 + z 1 ^ 2)) + K₀ := by dsimp only [K₀]; ring
    have hp1 : 0 < ρ * (z 0 ^ 2 + (z 1 + ρ - δ) ^ 2 - ρ ^ 2) :=
      mul_pos hρ_pos (by linarith)
    have hp2 : 0 ≤ δ * (1 - (z 0 ^ 2 + z 1 ^ 2)) := mul_nonneg hδ.le (by linarith)
    linarith
  set d : ℝ := dist z (pt 0 (-ρ))
  have hdiff_sq : K₀ / (ρ - δ) < (d - ρ) * (d + ρ) := by
    rw [div_lt_iff₀ hρδ_pos]
    have : (d - ρ) * (d + ρ) * (ρ - δ) = (ρ - δ) * (d ^ 2 - ρ ^ 2) := by ring
    linarith
  have hd_gt_ρ : 0 < d - ρ := by
    by_contra hle; push Not at hle
    have hnonpos : (d - ρ) * (d + ρ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (add_nonneg dist_nonneg hρ_pos.le)
    linarith [div_pos hK₀_pos hρδ_pos]
  have hd_le : d + ρ ≤ 2 * ρ + 1 := by
    have htri : d ≤ dist z 0 + dist (0 : Plane) (pt 0 (-ρ)) := dist_triangle z 0 (pt 0 (-ρ))
    have hc1_norm : dist (0 : Plane) (pt 0 (-ρ)) = ρ := (sq_eq_sq₀ dist_nonneg hρ_pos.le).mp
      (by rw [← pt_zero_zero, dist_sq_pt]; ring)
    have hz0 : dist z 0 ≤ 1 := by simpa [dist_zero_right] using hz_norm
    linarith
  have hmul : K₀ / (ρ - δ) < (d - ρ) * (2 * ρ + 1) :=
    hdiff_sq.trans_le (mul_le_mul_of_nonneg_left hd_le hd_gt_ρ.le)
  have hdiv_eq : K₀ / ((ρ - δ) * (2 * ρ + 1)) = K₀ / (ρ - δ) / (2 * ρ + 1) := by
    rw [div_div]
  rw [hdiv_eq]
  exact (div_lt_iff₀ (by positivity)).mpr hmul

/-- For $\varrho \ge 1$ and $0 < \delta < 1$, the advance threshold $\varepsilon(\delta)$ is
strictly positive. -/
theorem cutAdvanceEps_pos {ρ δ : ℝ} (hρ : 1 ≤ ρ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < cutAdvanceEps ρ δ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  set B₁ : Set Plane := Metric.closedBall (pt 0 (-ρ)) ρ
  set B₂ : Set Plane := Metric.closedBall (pt 0 (δ - ρ)) ρ
  set U : Set Plane := Metric.closedBall (0 : Plane) 1 \ B₂
  have hc₁_mem : pt 0 (-ρ) ∈ B₁ := Metric.mem_closedBall_self hρ_pos.le
  have hz₀_mem : pt 0 1 ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, ← pt_zero_zero]
      exact (sq_le_sq₀ dist_nonneg zero_le_one).mp (by rw [dist_sq_pt]; norm_num)
    · rw [Metric.mem_closedBall]; push Not
      refine (sq_lt_sq₀ hρ_pos.le dist_nonneg).mp ?_
      rw [dist_sq_pt]
      have hid : (0 - 0) ^ 2 + (1 - (δ - ρ)) ^ 2 - ρ ^ 2 =
          (1 - δ) * (2 * ρ + (1 - δ)) := by ring
      have hpos : 0 < (1 - δ) * (2 * ρ + (1 - δ)) := mul_pos (by linarith) (by linarith)
      linarith
  let r₀ : ℝ := δ * ((2 * ρ + 1) * (ρ - 1) + ρ * (1 - δ)) / ((ρ - δ) * (2 * ρ + 1))
  have hr₀_pos : 0 < r₀ := by
    dsimp only [r₀]
    have h1 : 0 ≤ (2 * ρ + 1) * (ρ - 1) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 < ρ * (1 - δ) := mul_pos hρ_pos (by linarith)
    exact div_pos (mul_pos hδ (by linarith)) (mul_pos (by linarith) (by positivity))
  have hS_ne : ((fun p : Plane × Plane ↦ ‖p.1 - p.2‖) '' (B₁ ×ˢ U)).Nonempty :=
    ⟨‖pt 0 (-ρ) - pt 0 1‖, (pt 0 (-ρ), pt 0 1), ⟨hc₁_mem, hz₀_mem⟩, rfl⟩
  refine hr₀_pos.trans_le (le_csInf hS_ne ?_)
  rintro _ ⟨⟨z_bar, z⟩, ⟨hz_bar, hz⟩, rfl⟩
  dsimp only
  have hgap : r₀ < dist z (pt 0 (-ρ)) - ρ := dist_sub_gt_on_advanceRegion hρ hδ hδ1 hz
  have htri : dist z (pt 0 (-ρ)) ≤ dist z z_bar + dist z_bar (pt 0 (-ρ)) :=
    dist_triangle z z_bar (pt 0 (-ρ))
  have hzbar_le : dist z_bar (pt 0 (-ρ)) ≤ ρ := Metric.mem_closedBall.mp hz_bar
  rw [← dist_eq_norm, dist_comm]
  linarith

/-- Strict separation: for $\varrho \ge 1$, $0 < \delta < 1$, and every
$z \in \overline{B}(0, 1) \setminus \overline{B}((0, \delta - \varrho), \varrho)$, we have
$\varepsilon(\delta) < \mathrm{infDist}(z, \overline{B}((0, -\varrho), \varrho))$. -/
theorem cutAdvanceEps_lt_infDist {ρ δ : ℝ} (hρ : 1 ≤ ρ) (hδ : 0 < δ) (hδ1 : δ < 1) {z : Plane}
    (hz : z ∈ Metric.closedBall (0 : Plane) 1 \ Metric.closedBall (pt 0 (δ - ρ)) ρ) :
    cutAdvanceEps ρ δ < Metric.infDist z (Metric.closedBall (pt 0 (-ρ)) ρ) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  set c₁ : Plane := pt 0 (-ρ)
  set B₁ : Set Plane := Metric.closedBall c₁ ρ
  set B₂ : Set Plane := Metric.closedBall (pt 0 (δ - ρ)) ρ
  set U : Set Plane := Metric.closedBall (0 : Plane) 1 \ B₂
  have hr₀_pos : 0 < δ * ((2 * ρ + 1) * (ρ - 1) + ρ * (1 - δ)) / ((ρ - δ) * (2 * ρ + 1)) := by
    have h1 : 0 ≤ (2 * ρ + 1) * (ρ - 1) := mul_nonneg (by positivity) (by linarith)
    have h2 : 0 < ρ * (1 - δ) := mul_pos hρ_pos (by linarith)
    exact div_pos (mul_pos hδ (by linarith)) (mul_pos (by linarith) (by positivity))
  have hz_gt_ρ : ρ < dist z c₁ := by
    have hgap := dist_sub_gt_on_advanceRegion hρ hδ hδ1 hz
    linarith
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp Metric.isClosed_closedBall.isOpen_compl z hz.2
  let p_bot : Plane := pt 0 (-1)
  have hp_bot_mem : p_bot ∈ Metric.closedBall (0 : Plane) 1 := by
    rw [Metric.mem_closedBall, ← pt_zero_zero]
    exact (sq_le_sq₀ dist_nonneg zero_le_one).mp (by dsimp only [p_bot]; rw [dist_sq_pt]; norm_num)
  have hp_bot_c₁ : dist p_bot c₁ = ρ - 1 := (sq_eq_sq₀ dist_nonneg (by linarith)).mp
    (by dsimp only [p_bot, c₁]; rw [dist_sq_pt]; ring)
  set τ_step : ℝ := η / (2 * (‖p_bot - z‖ + 1))
  let τ : ℝ := min (1 / 2) τ_step
  have hτ_pos : 0 < τ := lt_min (by norm_num) (div_pos hη (by positivity))
  have hτ_lt1 : τ < 1 := (min_le_left (1 / 2) τ_step).trans_lt (by norm_num)
  let w : Plane := (1 - τ) • z + τ • p_bot
  have hw_u1 : w ∈ Metric.closedBall (0 : Plane) 1 :=
    (convex_closedBall (0 : Plane) 1) hz.1 hp_bot_mem (by linarith) hτ_pos.le (sub_add_cancel 1 τ)
  have hwz_lt : dist w z < η := by
    have hdiff : w - z = τ • (p_bot - z) := by
      ext i; dsimp only [w]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hτ_pos.le]
    have hle : τ * (‖p_bot - z‖ + 1) ≤ τ_step * (‖p_bot - z‖ + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right (1 / 2) τ_step) (by positivity)
    dsimp only [τ_step] at hle
    have hsimp : η / (2 * (‖p_bot - z‖ + 1)) * (‖p_bot - z‖ + 1) = η / 2 := by field_simp
    have hlt : τ * ‖p_bot - z‖ ≤ τ * (‖p_bot - z‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hτ_pos.le
    linarith
  have hw_U : w ∈ U := ⟨hw_u1, hball hwz_lt⟩
  have hw_gt_ρ : ρ < dist w c₁ := by
    have hgap := dist_sub_gt_on_advanceRegion hρ hδ hδ1 hw_U
    linarith
  have hw_lt_z : dist w c₁ < dist z c₁ := by
    have hdecomp : w - c₁ = (1 - τ) • (z - c₁) + τ • (p_bot - c₁) := by
      ext i; dsimp only [w]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have htri : dist w c₁ ≤ (1 - τ) * dist z c₁ + τ * dist p_bot c₁ := by
      rw [dist_eq_norm, hdecomp]
      calc ‖(1 - τ) • (z - c₁) + τ • (p_bot - c₁)‖
          ≤ ‖(1 - τ) • (z - c₁)‖ + ‖τ • (p_bot - c₁)‖ := norm_add_le _ _
        _ = (1 - τ) * dist z c₁ + τ * dist p_bot c₁ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg hτ_pos.le, ← dist_eq_norm, ← dist_eq_norm]
    rw [hp_bot_c₁] at htri
    have hstrict : τ * (ρ - 1) < τ * dist z c₁ :=
      mul_lt_mul_of_pos_left (by linarith) hτ_pos
    linarith
  have hwc1_pos : 0 < ‖w - c₁‖ := hρ_pos.trans (dist_eq_norm w c₁ ▸ hw_gt_ρ)
  let z_bar : Plane := c₁ + (ρ / ‖w - c₁‖) • (w - c₁)
  have hzbar_B₁ : z_bar ∈ B₁ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ ρ hwc1_pos.ne']
  have hzbar_w : ‖z_bar - w‖ = dist w c₁ - ρ := by
    have hdiff : z_bar - w = -((1 - ρ / ‖w - c₁‖) • (w - c₁)) := by
      ext i; dsimp only [z_bar]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have h1 : 0 ≤ 1 - ρ / ‖w - c₁‖ :=
      sub_nonneg.mpr ((div_le_one hwc1_pos).mpr (dist_eq_norm w c₁ ▸ hw_gt_ρ.le))
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg h1, sub_mul, one_mul,
      div_mul_cancel₀ ρ hwc1_pos.ne', ← dist_eq_norm]
  have hbdd_below : BddBelow ((fun p : Plane × Plane ↦ ‖p.1 - p.2‖) '' (B₁ ×ˢ U)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _
  have heps_le : cutAdvanceEps ρ δ ≤ ‖z_bar - w‖ :=
    csInf_le hbdd_below ⟨(z_bar, w), ⟨hzbar_B₁, hw_U⟩, rfl⟩
  have hz_inf_ge : dist z c₁ - ρ ≤ Metric.infDist z B₁ :=
    (Metric.le_infDist ⟨c₁, Metric.mem_closedBall_self hρ_pos.le⟩).mpr fun q hq ↦ by
      linarith [dist_triangle z q c₁, Metric.mem_closedBall.mp hq]
  linarith

/-- For $T \in \mathcal{T}$ ($d(T) \le 1$), $\varrho \ge 1$, $r \in \mathcal{F}_\varrho$, and
$\delta > 0$, there exists $s \in \mathcal{F}_\varrho$ satisfying $r \subseteq s$,
$d_H(r, s) \le \delta$, and
$\forall x \in T \setminus r,\; \mathrm{infDist}(x, r) \le \varepsilon(\delta) \implies x \in s$. -/
theorem exists_rhoConvexFamily_advance {T : Set Plane} (hT : T ∈ compactConvexBodies)
    (hdiam : Metric.diam T ≤ 1) {ρ : ℝ} (hρ : 1 ≤ ρ) {r : Set Plane}
    (hr : r ∈ rhoConvexFamily T ρ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ rhoConvexFamily T ρ, r ⊆ s ∧ Metric.hausdorffDist r s ≤ δ ∧
      ∀ x ∈ T \ r, Metric.infDist x r ≤ cutAdvanceEps ρ δ → x ∈ s := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  rcases mem_rhoConvexFamily_iff.mp hr with ⟨hr_body, hr_sub, _⟩
  have hT_ne := nonempty_of_mem_compactConvexBodies hT
  have hT_bdd := isBounded_of_mem_compactConvexBodies hT
  have hr_ne := nonempty_of_mem_compactConvexBodies hr_body
  have hr_cl := isClosed_of_mem_compactConvexBodies hr_body
  have hr_cv := convex_of_mem_compactConvexBodies hr_body
  have hr_bdd := isBounded_of_mem_compactConvexBodies hr_body
  by_cases hd_Tr : Metric.hausdorffDist r T ≤ δ
  · exact ⟨T, self_mem_rhoConvexFamily hT ρ, hr_sub, hd_Tr, fun _ hx _ ↦ hx.1⟩
  push Not at hd_Tr
  have hδ1 : δ < 1 := by
    have hd_le_diam : Metric.hausdorffDist r T ≤ Metric.diam T := by
      have h1 := Metric.hausdorffDist_le_diam hr_ne hr_bdd hT_ne hT_bdd
      rwa [Set.union_eq_self_of_subset_left hr_sub] at h1
    exact hd_Tr.trans_le (hd_le_diam.trans hdiam)
  let S_far : Set Plane := { x ∈ T | δ < Metric.infDist x r }
  let yPt : Plane → Plane := fun x ↦
    minDistProj r x + (δ / ‖x - minDistProj r x‖) • (x - minDistProj r x)
  have hx_props : ∀ {x : Plane}, x ∈ S_far →
      x ∈ T \ r ∧
      rhoCut T ρ r x ⊆ rhoCut T ρ {yPt x} x ∧
      rhoCut T ρ {yPt x} x ∈ rhoCutFamily T ρ ∧
      x ∈ excisedComponent T ρ {yPt x} x := by
    intro x ⟨hxT, hx_far⟩
    have hx_not_r : x ∉ r := fun hxr ↦ by
      rw [Metric.infDist_zero_of_mem hxr] at hx_far; linarith
    set y₀ : Plane := minDistProj r x
    have hy₀_r : y₀ ∈ r := minDistProj_mem hr_ne hr_cl hr_cv x
    have hy₀_T : y₀ ∈ T := hr_sub hy₀_r
    set χ : ℝ := ‖x - y₀‖
    have hχ_eq : χ = Metric.infDist x r := by
      change ‖x - minDistProj r x‖ = Metric.infDist x r
      rw [← dist_eq_norm, dist_minDistProj_eq_infDist hr_ne hr_cl hr_cv x]
    have hδ_lt_χ : δ < χ := hχ_eq ▸ hx_far
    have hχ_pos : 0 < χ := hδ.trans hδ_lt_χ
    set u₂ : Plane := χ⁻¹ • (x - y₀)
    have hy_eq : yPt x = y₀ + δ • u₂ := by
      dsimp only [yPt, y₀, χ, u₂]
      rw [smul_smul, div_eq_mul_inv]
    obtain ⟨e, hφ0, _, _, hφB, hφBy⟩ := exists_tangentDisc_coord_frame hr_ne hr_cl hr_cv hx_not_r
    let φ : Plane ≃ₜ Plane := affHomeo y₀ e
    change φ 0 = y₀ at hφ0
    have hiso : Isometry φ := isometry_affHomeo y₀ e
    have hBy_img : φ '' Metric.closedBall (pt 0 (δ - ρ)) ρ = tangentDisc ρ {yPt x} x := by
      rw [hy_eq]; exact hφBy δ ρ hδ_lt_χ
    have hB_sub : T ∩ tangentDisc ρ r x ⊆ T ∩ tangentDisc ρ {yPt x} x := by
      rintro w ⟨hwT, hwB⟩
      refine ⟨hwT, ?_⟩
      let w' : Plane := φ.symm w
      have hφw' : φ w' = w := φ.apply_symm_apply w
      have hw'_u1 : w' ∈ Metric.closedBall (0 : Plane) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hnorm : ‖w'‖ = dist w y₀ := by
          rw [← dist_zero_right, ← hiso.dist_eq w' 0, hφw', hφ0]
        rw [hnorm]
        exact (Metric.dist_le_diam_of_mem hT_bdd hwT hy₀_T).trans hdiam
      have hw'_B1 : w' ∈ Metric.closedBall (pt 0 (-ρ)) ρ := by
        rw [← hφB ρ] at hwB
        obtain ⟨q, hq, hqw⟩ := hwB
        exact φ.injective (hqw.trans hφw'.symm) ▸ hq
      have hw'_B2 : w' ∈ Metric.closedBall (pt 0 (δ - ρ)) ρ := by
        by_contra hnot2
        have hgap := dist_sub_gt_on_advanceRegion hρ hδ hδ1 ⟨hw'_u1, hnot2⟩
        have hr₀_nn : 0 ≤ δ * ((2 * ρ + 1) * (ρ - 1) + ρ * (1 - δ)) /
            ((ρ - δ) * (2 * ρ + 1)) := by
          have h1 : 0 ≤ (2 * ρ + 1) * (ρ - 1) := mul_nonneg (by positivity) (by linarith)
          have h2 : 0 ≤ ρ * (1 - δ) := mul_nonneg hρ_pos.le (by linarith)
          exact div_nonneg (mul_nonneg hδ.le (by linarith))
            (mul_nonneg (by linarith) (by positivity))
        linarith [Metric.mem_closedBall.mp hw'_B1]
      rw [← hBy_img]
      exact ⟨w', hw'_B2, hφw'⟩
    have hcut_sub : rhoCut T ρ r x ⊆ rhoCut T ρ {yPt x} x := by
      have hsdiff_sub : T \ tangentDisc ρ {yPt x} x ⊆ T \ tangentDisc ρ r x :=
        fun w ⟨hwT, hw_not⟩ ↦ ⟨hwT, fun hwB ↦ hw_not (hB_sub ⟨hwT, hwB⟩).2⟩
      intro w hw
      rcases mem_rhoCut_iff.mp hw with ⟨hwT, hw_notE⟩
      refine mem_rhoCut_iff.mpr ⟨hwT, fun hwEy ↦ hw_notE ?_⟩
      rw [excisedComponent_def] at hwEy ⊢
      exact connectedComponentIn_mono x hsdiff_sub hwEy
    have hx_not_y : x ∉ ({yPt x} : Set Plane) := by
      rw [Set.mem_singleton_iff, hy_eq]
      intro hxy
      have hdiff : x - (y₀ + δ • u₂) = (χ - δ) • u₂ := by
        have hx_u : x - y₀ = χ • u₂ := by
          dsimp only [u₂]; rw [smul_smul, mul_inv_cancel₀ hχ_pos.ne', one_smul]
        rw [show x - (y₀ + δ • u₂) = (x - y₀) - δ • u₂ by abel, hx_u, ← sub_smul]
      have h0 : ‖(χ - δ) • u₂‖ = 0 := by rw [← hdiff, hxy, sub_self, norm_zero]
      have hu₂_norm : ‖u₂‖ = 1 := by
        dsimp only [u₂]; rw [norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hχ_pos.ne']
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hu₂_norm, mul_one] at h0
      linarith
    have hx_Ey : x ∈ excisedComponent T ρ {yPt x} x :=
      self_mem_excisedComponent hρ_pos (Set.singleton_nonempty _) isClosed_singleton
        (convex_singleton _) ⟨hxT, hx_not_y⟩
    have hx_notBy : x ∈ T \ tangentDisc ρ {yPt x} x :=
      excisedComponent_subset_sdiff T ρ {yPt x} x hx_Ey
    have hint_By : (interior (T ∩ tangentDisc ρ {yPt x} x)).Nonempty := by
      let c₂' : Plane := φ (pt 0 (δ - ρ))
      have hBy_ball : tangentDisc ρ {yPt x} x = Metric.closedBall c₂' ρ := by
        rw [← hBy_img, affHomeo_image_closedBall]
      have hy₀_open : y₀ ∈ Metric.ball c₂' ρ := by
        rw [Metric.mem_ball, ← hφ0, hiso.dist_eq 0 (pt 0 (δ - ρ))]
        have hd0 : dist (0 : Plane) (pt 0 (δ - ρ)) = ρ - δ :=
          (sq_eq_sq₀ dist_nonneg (by linarith)).mp
            (by rw [← pt_zero_zero, dist_sq_pt]; ring)
        linarith
      obtain ⟨q, hq_intT, hq_ball⟩ := interior_inter_open_nonempty hT Metric.isOpen_ball
        ⟨y₀, hy₀_T, hy₀_open⟩
      refine ⟨q, ?_⟩
      rw [interior_inter, hBy_ball]
      exact ⟨hq_intT, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hq_ball⟩
    have hcut_mem : rhoCut T ρ {yPt x} x ∈ rhoCutFamily T ρ :=
      mem_rhoCutFamily_iff.mpr ⟨tangentDisc ρ {yPt x} x,
        tangentDisc_mem_discsOfRadius ρ {yPt x} x, hint_By, ⟨x, hx_notBy⟩, x, hx_notBy,
        by rw [rhoCut_def, excisedComponent_def]⟩
    exact ⟨⟨hxT, hx_not_r⟩, hcut_sub, hcut_mem, hx_Ey⟩
  let s : Set Plane := T ∩ ⋂ x ∈ S_far, rhoCut T ρ {yPt x} x
  have hr_sub_s : r ⊆ s := fun p hp ↦
    ⟨hr_sub hp, Set.mem_iInter₂.mpr fun x hx ↦
      (hx_props hx).2.1 (subset_rhoCut_of_mem_rhoConvexFamily hT hdiam hρ hr (hx_props hx).1 hp)⟩
  have hs_mem : s ∈ rhoConvexFamily T ρ := by
    let D : Set (Set Plane) := (fun x ↦ rhoCut T ρ {yPt x} x) '' S_far
    have hD_sub : D ⊆ rhoCutFamily T ρ := by
      rintro C ⟨x, hx, rfl⟩; exact (hx_props hx).2.2.1
    have hs_eq : s = ⋂ C ∈ D ∪ {T}, C := by
      ext p; simp only [s, D, Set.mem_inter_iff, Set.mem_iInter₂, Set.mem_union, Set.mem_image,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hpT, hpC⟩ C (⟨x, hx, rfl⟩ | hCT)
        · exact hpC x hx
        · exact hCT ▸ hpT
      · intro h
        exact ⟨h T (Or.inr rfl), fun x hx ↦ h _ (Or.inl ⟨x, hx, rfl⟩)⟩
    rw [hs_eq]
    exact biInter_rhoCutFamily_mem_rhoConvexFamily hT hρ_pos hD_sub
      (hs_eq ▸ (interior_nonempty_of_mem_compactConvexBodies hr_body).mono
        (interior_mono hr_sub_s))
  have hd_rs : Metric.hausdorffDist r s ≤ δ := by
    refine Metric.hausdorffDist_le_of_infDist hδ.le (fun p hp ↦ ?_) (fun q hq ↦ ?_)
    · rw [Metric.infDist_zero_of_mem (hr_sub_s hp)]; exact hδ.le
    · by_contra hgt; push Not at hgt
      have hq_far : q ∈ S_far := ⟨hq.1, hgt⟩
      have hq_cut : q ∈ rhoCut T ρ {yPt q} q := Set.mem_iInter₂.mp hq.2 q hq_far
      exact (mem_rhoCut_iff.mp hq_cut).2 (hx_props hq_far).2.2.2
  refine ⟨s, hs_mem, hr_sub_s, hd_rs, fun z hz hz_inf ↦ ⟨hz.1, Set.mem_iInter₂.mpr fun x hx ↦ ?_⟩⟩
  rcases hx_props hx with ⟨hx_Tr, hcut_sub, _, _⟩
  by_cases hzE : z ∈ excisedComponent T ρ r x
  · have hz_inf_B : Metric.infDist z (tangentDisc ρ r x) ≤ cutAdvanceEps ρ δ := by
      have h1 := infDist_tangentDisc_le_infDist_rhoCut hT hdiam hρ hr hx_Tr hzE
      have h2 : Metric.infDist z (rhoCut T ρ r x) ≤ Metric.infDist z r :=
        Metric.infDist_le_infDist_of_subset
          (subset_rhoCut_of_mem_rhoConvexFamily hT hdiam hρ hr hx_Tr) hr_ne
      linarith
    set y₀ : Plane := minDistProj r x
    have hy₀_T : y₀ ∈ T := hr_sub (minDistProj_mem hr_ne hr_cl hr_cv x)
    set χ : ℝ := ‖x - y₀‖
    have hδ_lt_χ : δ < χ := by
      have hχ_eq : χ = Metric.infDist x r := by
        change ‖x - minDistProj r x‖ = Metric.infDist x r
        rw [← dist_eq_norm, dist_minDistProj_eq_infDist hr_ne hr_cl hr_cv x]
      exact hχ_eq ▸ hx.2
    set u₂ : Plane := χ⁻¹ • (x - y₀)
    have hy_eq : yPt x = y₀ + δ • u₂ := by
      dsimp only [yPt, y₀, χ, u₂]; rw [smul_smul, div_eq_mul_inv]
    obtain ⟨e, hφ0, _, _, hφB, hφBy⟩ := exists_tangentDisc_coord_frame hr_ne hr_cl hr_cv hx_Tr.2
    let φ : Plane ≃ₜ Plane := affHomeo y₀ e
    change φ 0 = y₀ at hφ0
    have hiso : Isometry φ := isometry_affHomeo y₀ e
    let z' : Plane := φ.symm z
    have hφz' : φ z' = z := φ.apply_symm_apply z
    have hz'_u1 : z' ∈ Metric.closedBall (0 : Plane) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnorm : ‖z'‖ = dist z y₀ := by
        rw [← dist_zero_right, ← hiso.dist_eq z' 0, hφz', hφ0]
      rw [hnorm]
      exact (Metric.dist_le_diam_of_mem hT_bdd hz.1 hy₀_T).trans hdiam
    have hz'_inf : Metric.infDist z' (Metric.closedBall (pt 0 (-ρ)) ρ) ≤ cutAdvanceEps ρ δ := by
      have h1 := Metric.infDist_image hiso (x := z') (t := Metric.closedBall (pt 0 (-ρ)) ρ)
      rw [hφz', hφB ρ] at h1; linarith
    have hz'_B2 : z' ∈ Metric.closedBall (pt 0 (δ - ρ)) ρ := by
      by_contra hnot2
      linarith [cutAdvanceEps_lt_infDist hρ hδ hδ1 ⟨hz'_u1, hnot2⟩]
    have hz_By : z ∈ tangentDisc ρ {yPt x} x := by
      rw [hy_eq, ← hφBy δ ρ hδ_lt_χ]
      exact ⟨z', hz'_B2, hφz'⟩
    exact inter_tangentDisc_subset_rhoCut T ρ {yPt x} x ⟨hz.1, hz_By⟩
  · exact hcut_sub (mem_rhoCut_iff.mpr ⟨hz.1, hzE⟩)

/-! ### 4. $\varrho$-convex Hausdorff-step chains -/

private theorem inter_mem_rhoConvexFamily_of_diam_le {T : Set Plane} (hT : T ∈ compactConvexBodies)
    (hdiam : Metric.diam T ≤ 1) {ρ : ℝ} (hρ : 1 ≤ ρ) {s t : Set Plane}
    (hs : s ∈ rhoConvexFamily T ρ) (ht : t ∈ rhoConvexFamily T ρ)
    (hint : (interior (s ∩ t)).Nonempty) :
    s ∩ t ∈ rhoConvexFamily T ρ := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  obtain ⟨D_s, hDs, hs_eq⟩ := (mem_rhoConvexFamily_iff_exists_biInter_rhoCutFamily hT hdiam hρ
    (rhoConvexFamily_subset_subBodies hs)).mp hs
  obtain ⟨D_t, hDt, ht_eq⟩ := (mem_rhoConvexFamily_iff_exists_biInter_rhoCutFamily hT hdiam hρ
    (rhoConvexFamily_subset_subBodies ht)).mp ht
  have hst_eq : s ∩ t = ⋂ C ∈ (D_s ∪ D_t) ∪ {T}, C := by
    ext p; simp only [Set.mem_inter_iff, hs_eq, ht_eq, Set.mem_iInter₂, Set.mem_union,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩ C ((hCs | hCt) | hCT)
      · exact h1 C (Or.inl hCs)
      · exact h2 C (Or.inl hCt)
      · exact hCT ▸ h1 T (Or.inr rfl)
    · intro h
      exact ⟨fun C hC ↦ h C (hC.elim (fun hc ↦ Or.inl (Or.inl hc)) Or.inr),
        fun C hC ↦ h C (hC.elim (fun hc ↦ Or.inl (Or.inr hc)) Or.inr)⟩
  rw [hst_eq]
  exact biInter_rhoCutFamily_mem_rhoConvexFamily hT hρ_pos (Set.union_subset hDs hDt)
    (hst_eq ▸ hint)

/-- For $\beta' \ge 2$ and $\delta > 0$, there exists $k > 0$ independent of $T$ such that for
every $T \in \mathcal{T}$ with $d(T) \le 1$ and every soul $(t, t_1) \in \tau_{\beta' / 2}$, there
is a monotone chain $t \setminus t_1 = c(0) \subseteq \dots \subseteq c(k - 1) = t$ in
$\mathcal{F}_{\beta' / 2}$ satisfying $d_H(c(i), c(i - 1)) \le \delta$ for all $1 \le i < k$. -/
theorem exists_rhoConvexFamily_chain_hausdorffDist_le {β' δ : ℝ} (hβ' : 2 ≤ β') (hδ : 0 < δ) :
    ∃ (k : ℕ) (hk : 0 < k), ∀ T ∈ compactConvexBodies, Metric.diam T ≤ 1 →
      ∀ p ∈ soulFamilyRho T (β' / 2),
        ∃ c : Fin k → Set Plane,
          (∀ i, c i ∈ rhoConvexFamily T (β' / 2)) ∧
          c ⟨0, hk⟩ = p.1 \ p.2 ∧
          c ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = p.1 ∧
          (∀ i j : Fin k, i ≤ j → c i ⊆ c j) ∧
          ∀ (i : Fin k) (hi : 0 < i.val),
            Metric.hausdorffDist (c i) (c ⟨i.val - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.isLt⟩)
              ≤ δ := by
  let ρ : ℝ := β' / 2
  have hρ : 1 ≤ ρ := by dsimp only [ρ]; linarith
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le : δ' ≤ δ := min_le_left δ (1 / 2)
  have hδ'_lt1 : δ' < 1 := (min_le_right δ (1 / 2)).trans_lt (by norm_num)
  let ε : ℝ := cutAdvanceEps ρ δ'
  have hε_pos : 0 < ε := cutAdvanceEps_pos hρ hδ'_pos hδ'_lt1
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ε)
  let M : ℕ := M₀ + 1
  have hM_pos : 0 < M := Nat.succ_pos M₀
  have hM_cast_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hstep_lt_ε : 1 / (M : ℝ) < ε := by
    have hgt : 1 / ε < (M : ℝ) := hM₀.trans (by exact_mod_cast Nat.lt_succ_self M₀)
    have hmul : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hgt
    exact (div_lt_iff₀ hM_cast_pos).mpr (by linarith)
  refine ⟨M + 1, Nat.succ_pos M, fun T hT hdiam p hp ↦ ?_⟩
  rcases p with ⟨t, t₁⟩
  rcases mem_soulFamilyRho_iff.mp hp with ⟨_, ht_fam, htt₁_fam⟩
  dsimp only at ht_fam htt₁_fam ⊢
  rcases mem_rhoConvexFamily_iff.mp ht_fam with ⟨ht_body, ht_sub, _⟩
  rcases mem_rhoConvexFamily_iff.mp htt₁_fam with ⟨htt₁_body, _, _⟩
  have hT_bdd := isBounded_of_mem_compactConvexBodies hT
  have ht_cv := convex_of_mem_compactConvexBodies ht_body
  have htt₁_ne := nonempty_of_mem_compactConvexBodies htt₁_body
  have htt₁_int := interior_nonempty_of_mem_compactConvexBodies htt₁_body
  let ChainProp : Set Plane → Prop := fun r ↦
    r ∈ rhoConvexFamily T ρ ∧ t \ t₁ ⊆ r ∧ r ⊆ t
  have hnext_ex : ∀ {r : Set Plane}, ChainProp r →
      ∃ r' : Set Plane, ChainProp r' ∧ r ⊆ r' ∧ Metric.hausdorffDist r' r ≤ δ ∧
        ∀ x ∈ t, Metric.infDist x r ≤ ε → x ∈ r' := by
    intro r ⟨hr_fam, htt₁_r, hrt⟩
    obtain ⟨s, hs_fam, hrs, hd_rs, hadv⟩ :=
      exists_rhoConvexFamily_advance hT hdiam hρ hr_fam hδ'_pos
    let r' : Set Plane := s ∩ t
    have hr_sub_r' : r ⊆ r' := fun q hq ↦ ⟨hrs hq, hrt hq⟩
    have htt₁_r' : t \ t₁ ⊆ r' := htt₁_r.trans hr_sub_r'
    have hr'_fam : r' ∈ rhoConvexFamily T ρ :=
      inter_mem_rhoConvexFamily_of_diam_le hT hdiam hρ hs_fam ht_fam
        (htt₁_int.mono (interior_mono htt₁_r'))
    have hr_ne := nonempty_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hr_fam).1
    have hs_bdd := isBounded_of_mem_compactConvexBodies (mem_rhoConvexFamily_iff.mp hs_fam).1
    have hd_r'r : Metric.hausdorffDist r' r ≤ δ := by
      rw [Metric.hausdorffDist_comm]
      exact ((hausdorffDist_sandwich hr_sub_r' Set.inter_subset_left hr_ne hs_bdd).1.trans
        hd_rs).trans hδ'_le
    have hadv_t : ∀ x ∈ t, Metric.infDist x r ≤ ε → x ∈ r' := fun x hxt hx_inf ↦ by
      by_cases hxr : x ∈ r
      · exact hr_sub_r' hxr
      · exact ⟨hadv x ⟨ht_sub hxt, hxr⟩ hx_inf, hxt⟩
    exact ⟨r', ⟨hr'_fam, htt₁_r', Set.inter_subset_right⟩, hr_sub_r', hd_r'r, hadv_t⟩
  let build : ℕ → { r : Set Plane // ChainProp r } := fun m ↦
    Nat.rec ⟨t \ t₁, ⟨htt₁_fam, Set.Subset.rfl, Set.sdiff_subset⟩⟩
      (fun _ prev ↦ ⟨Classical.choose (hnext_ex prev.2),
        (Classical.choose_spec (hnext_ex prev.2)).1⟩) m
  have hbuild_step : ∀ m : ℕ,
      (build m).1 ⊆ (build (m + 1)).1 ∧
        Metric.hausdorffDist (build (m + 1)).1 (build m).1 ≤ δ ∧
        ∀ x ∈ t, Metric.infDist x (build m).1 ≤ ε → x ∈ (build (m + 1)).1 :=
    fun m ↦ (Classical.choose_spec (hnext_ex (build m).2)).2
  let c : Fin (M + 1) → Set Plane := fun i ↦ (build i.val).1
  have hc_mono : ∀ i j : Fin (M + 1), i ≤ j → c i ⊆ c j :=
    monotone_of_adj (fun m _ ↦ (hbuild_step m).1)
  have hc_top : c ⟨M, Nat.lt_succ_self M⟩ = t := by
    refine Set.Subset.antisymm (build M).2.2.2 fun x hxt ↦ ?_
    obtain ⟨x₀, hx₀⟩ := htt₁_ne
    have hx₀_t : x₀ ∈ t := hx₀.1
    have hdist_le1 : dist x x₀ ≤ 1 :=
      (Metric.dist_le_diam_of_mem hT_bdd (ht_sub hxt) (ht_sub hx₀_t)).trans hdiam
    let pts : ℕ → Plane := fun m ↦
      (1 - (m : ℝ) / (M : ℝ)) • x₀ + ((m : ℝ) / (M : ℝ)) • x
    have hpts_mem : ∀ m ≤ M, pts m ∈ (build m).1 := by
      intro m; induction m with
      | zero =>
        intro _
        have h0 : pts 0 = x₀ := by simp [pts]
        rw [h0]; exact hx₀
      | succ m ih =>
        intro hm_le
        have hm_prev : pts m ∈ (build m).1 := ih (Nat.le_of_succ_le hm_le)
        have hratio_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) / (M : ℝ) := by positivity
        have hratio_le1 : ((m + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 :=
          (div_le_one hM_cast_pos).mpr (Nat.cast_le.mpr hm_le)
        have hpts_t : pts (m + 1) ∈ t := ht_cv hx₀_t hxt
          (sub_nonneg.mpr hratio_le1) hratio_nn (sub_add_cancel 1 _)
        have hpts_dist : dist (pts (m + 1)) (pts m) ≤ ε := by
          have hdiff : pts (m + 1) - pts m = (1 / (M : ℝ)) • (x - x₀) := by
            ext idx; dsimp only [pts]; push_cast
            simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
          have hle : 1 / (M : ℝ) * dist x x₀ ≤ 1 / (M : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hdist_le1 (by positivity)
          linarith
        exact (hbuild_step m).2.2 (pts (m + 1)) hpts_t
          ((Metric.infDist_le_dist_of_mem hm_prev).trans hpts_dist)
    have hpts_M : pts M = x := by
      dsimp only [pts]; rw [div_self hM_cast_pos.ne', sub_self, zero_smul, one_smul, zero_add]
    exact hpts_M ▸ hpts_mem M le_rfl
  refine ⟨c, fun i ↦ (build i.val).2.1, rfl, by simpa using hc_top, hc_mono, fun i hi ↦ ?_⟩
  change Metric.hausdorffDist (build i.val).1 (build (i.val - 1)).1 ≤ δ
  have hm_eq : i.val = (i.val - 1) + 1 := (Nat.sub_add_cancel hi).symm
  rw [hm_eq]
  exact (hbuild_step (i.val - 1)).2.1

/-! ### 5. Uniform relative nets and stations -/

private theorem concat_relNets_along_chain {T : Set Plane} {β' γ' : ℝ} (hγ' : 0 ≤ γ')
    {L j : ℕ} (hL : 0 < L) (hj : 0 < j) {p : Set Plane × Set Plane}
    {c : Fin (L + 1) → Set Plane} (hc_fam : ∀ i, c i ∈ rhoConvexFamily T β')
    (hc0 : c ⟨0, Nat.succ_pos L⟩ = p.1 \ p.2)
    (hcL : c ⟨L, Nat.lt_succ_self L⟩ = p.1)
    (hc_mono : ∀ i l : Fin (L + 1), i ≤ l → c i ⊆ c l)
    {net : Fin L → Fin j → Set Plane}
    (hnet : ∀ m : Fin L,
      IsRelNet T β' γ' j
        (c ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩,
          c ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ \ c ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩)
        (net m)) :
    ∃ S : Fin (L * j) → Set Plane, IsRelNet T β' γ' (L * j) p S := by
  have hLj_pos : 0 < L * j := Nat.mul_pos hL hj
  have hdiv_lt : ∀ {r : ℕ}, r < L * j → r / j < L := fun {r} hr ↦
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
  let S : Fin (L * j) → Set Plane := fun idx ↦
    net ⟨idx.val / j, hdiv_lt idx.isLt⟩ ⟨idx.val % j, Nat.mod_lt idx.val hj⟩
  have hnet_zero : ∀ m : Fin L, net m ⟨0, hj⟩ = c ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ := by
    intro m
    have h0 := (isRelNet_iff.mp (hnet m)).2.2
    dsimp only at h0
    have hsub : c ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩ ⊆ c ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ :=
      hc_mono _ _ (Fin.le_def.mpr (Nat.le_succ m.val))
    rw [h0, Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right hsub]
  have hnet_last : ∀ m : Fin L,
      net m ⟨j - 1, Nat.sub_lt hj zero_lt_one⟩ = c ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ := by
    intro m
    obtain ⟨_, hm_net, _⟩ := isRelNet_iff.mp (hnet m)
    obtain ⟨_, _, hm_last, _⟩ := isNet_iff.mp hm_net
    exact hm_last
  have hstep_adj : ∀ (r : ℕ) (hr : r + 1 < L * j),
      S ⟨r, Nat.lt_of_succ_lt hr⟩ ⊆ S ⟨r + 1, hr⟩ ∧
        (S ⟨r + 1, hr⟩, S ⟨r + 1, hr⟩ \ S ⟨r, Nat.lt_of_succ_lt hr⟩) ∈
          soulFamilyRhoSigma T β' γ' := by
    intro r hr
    have hr_lt : r < L * j := Nat.lt_of_succ_lt hr
    let q : ℕ := r / j
    let rem : ℕ := r % j
    have hq_lt : q < L := hdiv_lt hr_lt
    have hrem_lt : rem < j := Nat.mod_lt r hj
    have hr_decomp : r = rem + q * j := by
      have h1 := Nat.div_add_mod r j
      dsimp only [q, rem]; rw [Nat.mul_comm j (r / j)] at h1; omega
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hrem_lt) with hrem_end | hrem_in
    · have hr1_eq : r + 1 = 0 + (q + 1) * j := by
        rw [hr_decomp, Nat.add_mul, Nat.one_mul]; omega
      have hdiv1 : (r + 1) / j = q + 1 := by
        rw [hr1_eq, Nat.add_mul_div_right 0 (q + 1) hj, Nat.zero_div, zero_add]
      have hmod1 : (r + 1) % j = 0 := by
        rw [hr1_eq, Nat.add_mul_mod_self_right, Nat.zero_mod]
      have hq1_lt : q + 1 < L := hdiv1 ▸ hdiv_lt hr
      have hSr : S ⟨r, hr_lt⟩ = c ⟨q + 1, Nat.succ_lt_succ hq_lt⟩ := by
        dsimp only [S]
        have hrem_j : (⟨r % j, Nat.mod_lt r hj⟩ : Fin j) = ⟨j - 1, Nat.sub_lt hj zero_lt_one⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hrem_j]
        exact hnet_last ⟨q, hq_lt⟩
      have hSr1 : S ⟨r + 1, hr⟩ = c ⟨q + 1, Nat.succ_lt_succ hq_lt⟩ := by
        dsimp only [S]
        have hq1_fin : (⟨(r + 1) / j, hdiv_lt hr⟩ : Fin L) = ⟨q + 1, hq1_lt⟩ := Fin.ext hdiv1
        have hm1_fin : (⟨(r + 1) % j, Nat.mod_lt (r + 1) hj⟩ : Fin j) = ⟨0, hj⟩ := Fin.ext hmod1
        rw [hq1_fin, hm1_fin, hnet_zero ⟨q + 1, hq1_lt⟩]
      rw [hSr, hSr1, sdiff_self, Set.bot_eq_empty]
      exact ⟨Set.Subset.rfl,
        pair_empty_mem_soulFamilyRhoSigma hγ' (hc_fam ⟨q + 1, Nat.succ_lt_succ hq_lt⟩)⟩
    · have hr1_eq : r + 1 = (rem + 1) + q * j := by omega
      have hdiv1 : (r + 1) / j = q := by
        rw [hr1_eq, Nat.add_mul_div_right (rem + 1) q hj, Nat.div_eq_of_lt hrem_in, zero_add]
      have hmod1 : (r + 1) % j = rem + 1 := by
        rw [hr1_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_in]
      have hSr1 : S ⟨r + 1, hr⟩ = net ⟨q, hq_lt⟩ ⟨rem + 1, hrem_in⟩ := by
        dsimp only [S]
        have hq_fin : (⟨(r + 1) / j, hdiv_lt hr⟩ : Fin L) = ⟨q, hq_lt⟩ := Fin.ext hdiv1
        have hm_fin : (⟨(r + 1) % j, Nat.mod_lt (r + 1) hj⟩ : Fin j) = ⟨rem + 1, hrem_in⟩ :=
          Fin.ext hmod1
        rw [hq_fin, hm_fin]
      have hSr : S ⟨r, hr_lt⟩ = net ⟨q, hq_lt⟩ ⟨rem, hrem_lt⟩ := rfl
      rw [hSr, hSr1]
      obtain ⟨_, hq_net, _⟩ := isRelNet_iff.mp (hnet ⟨q, hq_lt⟩)
      obtain ⟨_, hq_mono, _, hq_step⟩ := isNet_iff.mp hq_net
      refine ⟨hq_mono ⟨rem, hrem_lt⟩ ⟨rem + 1, hrem_in⟩ (Fin.le_def.mpr (Nat.le_succ rem)), ?_⟩
      simpa using hq_step ⟨rem + 1, hrem_in⟩ (Nat.succ_pos rem)
  have hS_mono : ∀ i l : Fin (L * j), i ≤ l → S i ⊆ S l :=
    monotone_of_adj (fun r hr ↦ (hstep_adj r hr).1)
  have hS_zero : S ⟨0, hLj_pos⟩ = p.1 \ p.2 := by
    dsimp only [S]
    have hq0 : (⟨0 / j, hdiv_lt hLj_pos⟩ : Fin L) = ⟨0, hL⟩ := Fin.ext (Nat.zero_div j)
    have hm0 : (⟨0 % j, Nat.mod_lt 0 hj⟩ : Fin j) = ⟨0, hj⟩ := Fin.ext (Nat.zero_mod j)
    rw [hq0, hm0, hnet_zero ⟨0, hL⟩, hc0]
  have hlast_lt : L * j - 1 < L * j := Nat.sub_lt hLj_pos zero_lt_one
  have hS_last : S ⟨L * j - 1, hlast_lt⟩ = p.1 := by
    let L' : ℕ := L - 1
    let j' : ℕ := j - 1
    have hj'_lt : j' < j := Nat.sub_lt hj zero_lt_one
    have hlast_eq : L * j - 1 = j' + L' * j := by
      have hL_eq : L = L' + 1 := by omega
      have hj_eq : j = j' + 1 := by omega
      rw [hL_eq, Nat.add_mul, Nat.one_mul]; omega
    have hdiv_last : (L * j - 1) / j = L' := by
      rw [hlast_eq, Nat.add_mul_div_right j' L' hj, Nat.div_eq_of_lt hj'_lt, zero_add]
    have hmod_last : (L * j - 1) % j = j' := by
      rw [hlast_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj'_lt]
    dsimp only [S]
    have hL'_lt : L' < L := Nat.sub_lt hL zero_lt_one
    have hq_fin : (⟨(L * j - 1) / j, hdiv_lt hlast_lt⟩ : Fin L) = ⟨L', hL'_lt⟩ :=
      Fin.ext hdiv_last
    have hm_fin : (⟨(L * j - 1) % j, Nat.mod_lt (L * j - 1) hj⟩ : Fin j) = ⟨j', hj'_lt⟩ :=
      Fin.ext hmod_last
    rw [hq_fin, hm_fin, hnet_last ⟨L', hL'_lt⟩]
    have hL_fin : (⟨L' + 1, Nat.succ_lt_succ hL'_lt⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ :=
      Fin.ext (by dsimp only [L']; omega)
    rw [hL_fin, hcL]
  refine ⟨S, isRelNet_iff.mpr ⟨hLj_pos, isNet_iff.mpr ⟨hLj_pos, hS_mono, hS_last, ?_⟩, hS_zero⟩⟩
  intro l hl
  let r : ℕ := l.val - 1
  have hr_lt : r + 1 < L * j := by omega
  have hl_eq : S l = S ⟨r + 1, hr_lt⟩ := congrArg S (Fin.ext (by dsimp only [r]; omega))
  have hprev_eq : S ⟨l.val - 1, lt_trans (Nat.sub_lt hl zero_lt_one) l.isLt⟩ =
      S ⟨r, Nat.lt_of_succ_lt hr_lt⟩ := rfl
  rw [hl_eq, hprev_eq]
  exact (hstep_adj r hr_lt).2

/-- Condition $(\ast\ast)$: for $\beta' \ge 2$ and $\gamma' > 0$, there exists
$n_\ast > 0$ independent of $T$ such that for every $T \in \mathcal{T}$ with
$T \subseteq [-1, 1]^2$ and $d(T) \le 1$, and every soul $(t, t_1) \in \tau_{\beta' / 2}$, the
relative-net family $\mathcal{N}_{n_\ast}^{(t, t_1)}$ is nonempty. -/
theorem exists_relNet_uniform {β' γ' : ℝ} (hβ' : 2 ≤ β') (hγ' : 0 < γ') :
    ∃ n_star > 0, ∀ T ∈ compactConvexBodies, T ⊆ unitSquare → Metric.diam T ≤ 1 →
      ∀ p ∈ soulFamilyRho T (β' / 2), ∃ s, IsRelNet T β' γ' n_star p s := by
  obtain ⟨δ, hδ_pos, j, hj_pos, h_small⟩ := exists_relNet_of_hausdorffDist_le hβ' hγ'
  obtain ⟨k, hk_pos, h_chain⟩ := exists_rhoConvexFamily_chain_hausdorffDist_le hβ' hδ_pos
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 1 := ⟨k - 1, (Nat.sub_add_cancel hk_pos).symm⟩
  rcases Nat.eq_zero_or_pos L with rfl | hL_pos
  · refine ⟨j, hj_pos, fun T hT hT_sq hdiam p hp ↦ ?_⟩
    obtain ⟨c, _, hc0, hc_last, _, _⟩ := h_chain T hT hdiam p hp
    have hp_eq : p.1 \ p.2 = p.1 := by rw [← hc0]; exact hc_last
    exact h_small T hT hT_sq hdiam p hp
      (by rw [hp_eq, Metric.hausdorffDist_self_zero]; exact hδ_pos.le)
  · refine ⟨L * j, Nat.mul_pos hL_pos hj_pos, fun T hT hT_sq hdiam p hp ↦ ?_⟩
    obtain ⟨c, hc_fam, hc0, hc_last, hc_mono, hc_dist⟩ := h_chain T hT hdiam p hp
    have hβ'_half_pos : 0 < β' / 2 := by linarith
    have hβ'_half_le : β' / 2 ≤ β' := by linarith
    have hc_β' : ∀ i : Fin (L + 1), c i ∈ rhoConvexFamily T β' :=
      fun i ↦ rhoConvexFamily_mono hβ'_half_pos hβ'_half_le (hc_fam i)
    have hlink_ex : ∀ m : Fin L,
        ∃ sm : Fin j → Set Plane,
          IsRelNet T β' γ' j
            (c ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩,
              c ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩ \ c ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩)
            sm := by
      intro m
      let i_next : Fin (L + 1) := ⟨m.val + 1, Nat.succ_lt_succ m.isLt⟩
      let i_prev : Fin (L + 1) := ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩
      have hsub : c i_prev ⊆ c i_next := hc_mono i_prev i_next (Fin.le_def.mpr (Nat.le_succ m.val))
      have hcancel : c i_next \ (c i_next \ c i_prev) = c i_prev := by
        rw [Set.sdiff_sdiff_right_self, Set.inter_eq_self_of_subset_right hsub]
      have hsoul : (c i_next, c i_next \ c i_prev) ∈ soulFamilyRho T (β' / 2) := by
        refine mem_soulFamilyRho_iff.mpr
          ⟨isSoul_iff.mpr ⟨Set.sdiff_subset, (mem_rhoConvexFamily_iff.mp (hc_fam i_next)).1, ?_⟩,
            hc_fam i_next, ?_⟩
        · dsimp only; rw [hcancel]; exact (mem_rhoConvexFamily_iff.mp (hc_fam i_prev)).1
        · dsimp only; rw [hcancel]; exact hc_fam i_prev
      have hd_step : Metric.hausdorffDist (c i_next) (c i_next \ (c i_next \ c i_prev)) ≤ δ := by
        rw [hcancel]
        exact hc_dist i_next (Nat.succ_pos m.val)
      exact h_small T hT hT_sq hdiam (c i_next, c i_next \ c i_prev) hsoul hd_step
    exact concat_relNets_along_chain hγ'.le hL_pos hj_pos hc_β' hc0
      (by simpa using hc_last) hc_mono
      (net := fun m ↦ Classical.choose (hlink_ex m))
      (fun m ↦ Classical.choose_spec (hlink_ex m))

/-- Condition $(\ast)$: for $\beta' \ge 2$ and $\gamma' > 0$, there exists
$n_\ast > 0$ independent of $T$ such that for every $T \in \mathcal{T}$ with
$T \subseteq [-1, 1]^2$ and $d(T) \le 1$, and every soul $(t, t_1) \in \tau_{\beta' / 2}$, there
exists a station in $\mathcal{S}_{n_\ast}^{t_1}$. -/
theorem exists_station_uniform {β' γ' : ℝ} (hβ' : 2 ≤ β') (hγ' : 0 < γ') :
    ∃ n_star > 0, ∀ T ∈ compactConvexBodies, T ⊆ unitSquare → Metric.diam T ≤ 1 →
      ∀ p ∈ soulFamilyRho T (β' / 2), ∃ s_star, IsStation T β' γ' n_star p.2 s_star := by
  obtain ⟨n_star, hn_star, hrel⟩ := exists_relNet_uniform hβ' hγ'
  refine ⟨n_star, hn_star, fun T hT hT_sq hdiam ↦ ?_⟩
  exact exists_station_of_forall_exists_relNet (by linarith : 0 < β') (hrel T hT hT_sq hdiam)

end Papers.arxiv_2407_03016

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Susana N. Gomes,
   Marie-Therese Wolfram, "Steering opinion dynamics through control of social networks",
   arXiv:2404.09849 (v1), https://arxiv.org/abs/2404.09849. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09849.NonEmptyGathering

/-!
# Diameter Reduction Marches and Case-2 Edge Connection (`arXiv:2404.09849v1`)

Internal diameter-reduction marches (`march_left_to_band`, `march_right_to_band`), middle-agent
connection (`connect_middle_to_a`), and post-`T_R` switching handoff (`finish_after_diam_lt_R`)
for Theorem 3.1 (`main.tex` lines 339–370) of Andrew Nugent, Susana N. Gomes, and Marie-Therese
Wolfram, *"Steering opinion dynamics through control of social networks"* (`arXiv:2404.09849v1`),
proved under standard Lean axioms.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2404_09849

section Helpers
variable {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0} {m : MCtrl}

private lemma abs_neg_sub_neg (a b : ℝ) : |-a - -b| = |a - b| := by rw [← abs_neg]; congr 1; ring
private lemma abs_tri3 (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  linarith [abs_sub_le a b d, abs_sub_le b c d]
private lemma memF {N : ℕ} {p : Fin N → Prop} [DecidablePred p] {i : Fin N} (h : p i) :
    i ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

/-- Quantitative tolerance parameters `(D_cap, δ₀, η, δ_buf, D_c, c₀)` for iterative diameter
reduction marches. -/
structure BandCfg (φ : ℝ → ℝ) (m : MCtrl) (R : ℝ) (N : ℕ) where
  /-- Upper bound on the population opinion diameter. -/
  D_cap : ℝ
  /-- Residual off-chain edge weight bound `δ₀ ∈ (0, 1]`. -/
  δ₀ : ℝ
  /-- Cluster tightness tolerance `η > 0`. -/
  η : ℝ
  /-- Safety margin below `r^*` preserved along the chain. -/
  δ_buf : ℝ
  /-- Interaction cutoff `D_c < r^*` on which `φ ≥ c₀ > 0`. -/
  D_c : ℝ
  /-- Positive lower bound `c₀` on `φ(r)` for `r ∈ [0, D_c]`. -/
  c₀ : ℝ
  hD_R4 : D_cap / m.S < R / 4
  hδ₀_pos : 0 < δ₀
  hδ₀_le : δ₀ ≤ 1
  hη_pos : 0 < η
  hη_le : η ≤ min (R / 64) (rStar φ / 32)
  hη_buf : η ≤ δ_buf / 4
  hDc_ge : rStar φ - δ_buf / 2 ≤ D_c
  hDc_ge2 : (3 / 4 : ℝ) * rStar φ ≤ D_c
  hc₀_pos : 0 < c₀
  hc₀_lb : ∀ r ∈ Icc (0 : ℝ) D_c, c₀ ≤ φ r
  hδ₀_eta : errD N δ₀ m.S / (m.wP * c₀ / N) ^ N + errD N δ₀ m.S ≤ η / 4
  h4Δ_buf : 4 * errD N δ₀ m.S ≤ δ_buf / 2
  hΔ_min : (N + 2) * errD N δ₀ m.S ≤ min ((R / 4 - D_cap / m.S) / 2) (min (R / 64) (rStar φ / 32))
  hΔ_r8 : 4 * N ^ 2 * δ₀ / m.S + 2 * η ≤ rStar φ / 8

/-- Loop invariant preserved during left-to-target band marches for agent `a`. -/
abbrev LeftInv {R : ℝ} (cfg : BandCfg φ m R N) (L_box U_box disp : ℝ) (a b : Fin N)
    (x₁ x' : Fin N → ℝ) (w₁ w' : Fin N → Fin N → ℝ) : Prop :=
  IsBoundedOpinion x' ∧ IsNetworkWeight w' ∧ vecDiameter x' ≤ cfg.D_cap ∧ ChainL m a w' ∧
  (∀ i j : Fin N, b.val < i.val → j.val + 1 = i.val → w' i j = w₁ i j) ∧
  OffEdgeLe a b cfg.δ₀ w' ∧ (∀ i : Fin N, i.val ≤ a.val → |x' i - x' a| ≤ cfg.η) ∧
  (∀ i : Fin N, a.val < i.val → (∀ q : Fin N, ¬ (b.val < i.val ∧ q.val + 1 = i.val)) →
    |x' i - x₁ i| ≤ disp) ∧ (∀ i : Fin N, b.val ≤ i.val → x' i ∈ Icc (L_box - disp) (U_box + disp))

/-- Loop invariant preserved during right-to-target band marches for agent `b`. -/
abbrev RightInv {R : ℝ} (cfg : BandCfg φ m R N) (L_box U_box disp : ℝ) (a b : Fin N)
    (x₁ x' : Fin N → ℝ) (w₁ w' : Fin N → Fin N → ℝ) : Prop :=
  IsBoundedOpinion x' ∧ IsNetworkWeight w' ∧ vecDiameter x' ≤ cfg.D_cap ∧ ChainR m b w' ∧
  (∀ j : ℕ, (hj : j < a.val) →
    w' ⟨j, by omega⟩ ⟨j + 1, by omega⟩ = w₁ ⟨j, by omega⟩ ⟨j + 1, by omega⟩) ∧
  OffEdgeLe a b cfg.δ₀ w' ∧ (∀ i : Fin N, b.val ≤ i.val → |x' i - x' b| ≤ cfg.η) ∧
  (∀ i : Fin N, i.val < b.val → (∀ q : Fin N, ¬ (i.val < a.val ∧ q.val = i.val + 1)) →
    |x' i - x₁ i| ≤ disp) ∧ (∀ i : Fin N, i.val ≤ a.val → x' i ∈ Icc (L_box - disp) (U_box + disp))

lemma march_phase_box_bounds (hφ : IsInteractionFunction φ L_φ)
    {f : ℝ → ℝ → ℝ} {u w : ℝ → Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hsol : IsControlledODESolution φ f u x w) (a b target : Fin N) (hab : a.val < b.val)
    {S δ₀ T U_a L_t L_le L_b U_b : ℝ} (hS : 0 < S) (hδ₀ : 0 < δ₀) (hT : 0 ≤ T)
    (hLe_t : L_le ≤ L_t) (hx_lt0 : ∀ i : Fin N, i.val < a.val → x 0 i ≤ U_a)
    (hx_le0 : ∀ i : Fin N, i.val ≤ a.val → L_le ≤ x 0 i)
    (hx_b0 : ∀ i : Fin N, b.val ≤ i.val → x 0 i ∈ Icc L_b U_b)
    (hw_other : ∀ s ∈ Ioc 0 T, ∀ i j : Fin N, i ≠ j → ¬ (i = a ∧ j = target) →
      ¬ (i.val < a.val ∧ j.val = i.val + 1) → ¬ (b.val < i.val ∧ j.val + 1 = i.val) →
      w s i j ≤ δ₀ * Real.exp (-S * s))
    (hxa_ub : ∀ s ∈ Ioc 0 T, x s a ≤ U_a) (hxt_lb : ∀ s ∈ Ioc 0 T, L_t ≤ x s target) :
    (∀ i : Fin N, i.val < a.val → x T i ≤ U_a + errD N δ₀ S) ∧
    (∀ i : Fin N, i.val ≤ a.val → L_le - errD N δ₀ S ≤ x T i) ∧
    (∀ i : Fin N, b.val ≤ i.val → x T i ∈ Icc (L_b - errD N δ₀ S) (U_b + errD N δ₀ S)) := by
  refine ⟨fun i hi ↦ subset_upper_at hφ hsol (Finset.univ.filter fun j : Fin N ↦ j.val < a.val)
      hS hδ₀ hT (fun j hj ↦ hx_lt0 j (Finset.mem_filter.mp hj).2)
      (fun s hs j hj ↦ Or.inr fun q hq ↦ (eq_or_lt_of_le (Nat.le_of_not_lt fun h ↦
        hq (memF h))).elim (fun he ↦ Or.inr (Fin.ext he.symm ▸ hxa_ub s hs)) fun hlt ↦
          have := (Finset.mem_filter.mp hj).2
          Or.inl (hw_other s hs j q (Fin.ne_of_val_ne (by omega))
            (fun ⟨h1, _⟩ ↦ by subst h1; omega) (fun ⟨_, h2⟩ ↦ by omega)
            (fun ⟨h1, _⟩ ↦ by omega))) i (memF hi),
    fun i hi ↦ subset_lower_at hφ hsol (Finset.univ.filter fun j : Fin N ↦ j.val ≤ a.val)
      hS hδ₀ hT (fun j hj ↦ hx_le0 j (Finset.mem_filter.mp hj).2)
      (fun s hs j hj ↦ Or.inr fun q hq ↦ by
        have hqa := Nat.lt_of_not_le fun hle ↦ hq (memF hle)
        by_cases hqt : q = target
        · exact Or.inr (hLe_t.trans (hqt ▸ hxt_lb s hs))
        · have := (Finset.mem_filter.mp hj).2
          exact Or.inl (hw_other s hs j q (Fin.ne_of_val_ne (by omega)) (fun ⟨_, h2⟩ ↦ hqt h2)
            (fun ⟨h1, _⟩ ↦ by omega) (fun ⟨h1, _⟩ ↦ by omega))) i (memF hi),
    fun i hi ↦ subset_Icc_at hφ hsol (Finset.univ.filter fun j : Fin N ↦ b.val ≤ j.val)
      hS hδ₀ hT (fun j hj ↦ hx_b0 j (Finset.mem_filter.mp hj).2) (fun s hs j hj q hq ↦ by
        have := (Finset.mem_filter.mp hj).2
        have : q.val < b.val := Nat.lt_of_not_le fun hge ↦ hq (memF hge)
        exact hw_other s hs j q (Fin.ne_of_val_ne (by omega)) (fun ⟨h1, _⟩ ↦ by subst h1; omega)
          (fun ⟨h1, _⟩ ↦ by omega) (fun ⟨_, h2⟩ ↦ by omega)) i (memF hi)⟩

/-- Constant control matrix activating `(a, target)` when `keep_edge = true`, freezing the
right-hand chain above `b`, and erasing all remaining edges. -/
noncomputable def marchCtrl (keep_edge : Bool) (a b target : Fin N) (m : MCtrl)
    (i j : Fin N) : ℝ :=
  if keep_edge = true ∧ i.val = a.val ∧ j.val = target.val then m.uP
  else if b.val < i.val ∧ j.val + 1 = i.val then 0 else m.uM

lemma marchCtrl_spec (hφ : IsInteractionFunction φ L_φ)
    {δ₀ : ℝ} (hδ₀_nn : 0 ≤ δ₀) (keep_edge : Bool) (a b target : Fin N) (hab : a.val < b.val)
    {x₁ : Fin N → ℝ} (hx₁ : IsBoundedOpinion x₁) {w₁ : Fin N → Fin N → ℝ}
    (hw₁ : IsNetworkWeight w₁)
    (hw₁_le : ∀ i j : Fin N, i ≠ j → ¬ (keep_edge = false ∧ i = a ∧ j = target) →
      ¬ (i.val < a.val ∧ j.val = i.val + 1) → ¬ (b.val < i.val ∧ j.val + 1 = i.val) →
      w₁ i j ≤ δ₀) : let u₀ := marchCtrl keep_edge a b target m
    let w := constCtrlW m u₀ w₁; let x := opinionTrajectory φ w x₁
    IsControlledODESolution φ (memoryControl m.s m.ℓ) (fun _ ↦ u₀) x w ∧
    m.CtrlMem (fun _ ↦ u₀) ∧ w 0 = w₁ ∧ x 0 = x₁ ∧
    (∀ t : ℝ, ∀ i j : Fin N, b.val < i.val → j.val + 1 = i.val → w t i j = w₁ i j) ∧
    (∀ t ≥ 0, ∀ i j : Fin N, i ≠ j → ¬ (keep_edge = true ∧ i = a ∧ j = target) →
      ¬ (b.val < i.val ∧ j.val + 1 = i.val) → w t i j = w₁ i j * Real.exp (-m.S * t)) ∧
    (∀ t ≥ 0, ∀ i : Fin N, a.val < i.val →
      (∀ q : Fin N, ¬ (b.val < i.val ∧ q.val + 1 = i.val)) → |x t i - x₁ i| ≤ errD N δ₀ m.S) ∧
    (keep_edge = true → a ≠ target → ∀ t ≥ (1 : ℝ), m.wP ≤ w t a target) := by
  let u₀ := marchCtrl keep_edge a b target m
  have hu₀ i j : u₀ i j ∈ ({0, m.uP, m.uM} : Set ℝ) := by
    dsimp [u₀, marchCtrl]; split_ifs <;> simp
  obtain ⟨hsol, hw0, hx0, hw_zero, hw_minus, hw_plus⟩ := constCtrl_spec hφ hx₁ hw₁ u₀ hu₀
  refine ⟨hsol, fun _ _ i j ↦ hu₀ i j, hw0, hx0,
    fun t i j hbi hj ↦ hw_zero t i j (by
      dsimp [u₀, marchCtrl]; split_ifs <;> first | omega | rfl),
    fun t _ i j hij h1 h2 ↦ hw_minus t i j hij (by
      dsimp [u₀, marchCtrl]; rw [ite_eq_right_iff.mpr fun ⟨hk, hi, hj⟩ ↦
        absurd ⟨hk, Fin.ext hi, Fin.ext hj⟩ h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]),
    fun t ht i hai hnf ↦ by
      have hr := erase_row_disp hφ hw₁ hsol hw0 hδ₀_nn
        (fun q hqi ↦ hw₁_le i q hqi.symm (fun ⟨_, hia, _⟩ ↦ by subst hia; omega)
          (fun ⟨hia, _⟩ ↦ by omega) (fun h ↦ hnf q h))
        (fun r _ q _ ↦ by
          dsimp [u₀, marchCtrl]
          rw [ite_eq_right_iff.mpr (fun ⟨_, hia, _⟩ ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ absurd h (hnf q))]) t ht
      rwa [hx0] at hr,
    fun hk hat t ht ↦ hw_plus t ht a target hat (by dsimp [u₀, marchCtrl]; simp [hk])⟩

lemma march_step_left {R : ℝ} (hφ : IsSmoothedBoundedConfidence φ L_φ R)
    (cfg : BandCfg φ m R N) (a b target : Fin N) (hab : a.val < b.val) (htgt : a.val < target.val)
    (hntgt : ∀ j : ℕ, b.val ≤ j → j + 1 < N → target.val ≠ j + 1)
    {x₁ : Fin N → ℝ} (hx₁ : IsBoundedOpinion x₁) {w₁ : Fin N → Fin N → ℝ}
    (hw₁ : IsNetworkWeight w₁) {x_star L_box U_box : ℝ} (hD_cap : vecDiameter x₁ ≤ cfg.D_cap)
    (hw₁_le : OffEdgeLe a b cfg.δ₀ w₁) (hx₁_eta : ∀ i : Fin N, i.val ≤ a.val →
      |x₁ i - x₁ a| ≤ cfg.η)
    (hx₁_box : ∀ i : Fin N, b.val ≤ i.val → x₁ i ∈ Icc L_box U_box)
    (hxa_le : x₁ a ≤ x_star - (7 / 16 : ℝ) * R) (hxt_ge : x_star - R / 4 ≤ x₁ target)
    (hxt_gap : x₁ target - x₁ a ≤ rStar φ - cfg.δ_buf) :
    CanSteer φ m x₁ w₁ fun x' w' ↦
      LeftInv cfg L_box U_box ((N + 2) * errD N cfg.δ₀ m.S) a b x₁ x' w₁ w' ∧
      x' a ≤ x_star - R / 16 ∧
      (x_star - (7 / 16 : ℝ) * R ≤ x' a ∨ x₁ a + rStar φ / 16 ≤ x' a) ∧
      x₁ a - (N + 2) * errD N cfg.δ₀ m.S ≤ x' a := by
  classical
  have hiφ := hφ.isInteractionFunction; have hS := m.hS; have hδ₀_pos := cfg.hδ₀_pos
  let Δ := errD N cfg.δ₀ m.S; have hw_plus_pos := m.wP_pos; have hR_pos := hφ.radius_pos
  have hr_pos := rStar_pos hiφ; have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hΔ_nn : 0 ≤ Δ := by positivity
  have hΔ_bd1 : (N + 2) * Δ ≤ (R / 4 - cfg.D_cap / m.S) / 2 := cfg.hΔ_min.trans (min_le_left _ _)
  have hΔ_bd2 : (N + 2) * Δ ≤ R / 64 :=
    cfg.hΔ_min.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΔ_bd3 : (N + 2) * Δ ≤ rStar φ / 32 :=
    cfg.hΔ_min.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hΔ_le : Δ ≤ (N + 2) * Δ := le_mul_of_one_le_left hΔ_nn (by linarith)
  have hη_r : cfg.η ≤ rStar φ / 32 := cfg.hη_le.trans (min_le_right _ _)
  have hDc_nn : 0 ≤ cfg.D_c := le_trans (by positivity) cfg.hDc_ge2
  let M_goal := min (x_star - (5 / 16 : ℝ) * R) (x₁ a + rStar φ / 8)
  have hxa_lt_M : x₁ a < M_goal := lt_min (by linarith) (by linarith)
  have hM_le_xs : M_goal ≤ x_star - (5 / 16 : ℝ) * R := min_le_left _ _
  have hM_le_r : M_goal ≤ x₁ a + rStar φ / 8 := min_le_right _ _
  have htgt_nf (q : Fin N) : ¬ (b.val < target.val ∧ q.val + 1 = target.val) :=
    fun ⟨h1, h2⟩ ↦ hntgt q.val (by omega) (by omega) h2.symm
  let w1 := constCtrlW m (marchCtrl true a b target m) w₁; let x1 := opinionTrajectory φ w1 x₁
  obtain ⟨hsol1, hu1, hw1_0, hx1_0, hw1_frz, hw1_other, hx1_erase, hw1_plus⟩ :=
    marchCtrl_spec hiφ hδ₀_pos.le true a b target hab hx₁ hw₁ (fun i j hij _ ↦ hw₁_le i j hij)
  have hx1_tgt t (ht : 0 ≤ t) : |x1 t target - x₁ target| ≤ Δ := hx1_erase t ht target htgt htgt_nf
  have hbox1 T (hT : 0 ≤ T) (hxa : ∀ s ∈ Ioc 0 T, x1 s a ≤ M_goal) :=
    march_phase_box_bounds hiφ hsol1 a b target hab hS hδ₀_pos hT (L_le := x₁ a - cfg.η)
      (L_t := x₁ target - Δ) (U_a := M_goal) (L_b := L_box) (U_b := U_box)
      (by linarith [cfg.hη_pos]) (fun i hi ↦ by
        have := (abs_le.mp (hx₁_eta i hi.le)).2; have := cfg.hη_le.trans (min_le_left _ _)
        rw [hx1_0]; exact le_min (by linarith) (by linarith))
      (fun i hi ↦ by rw [hx1_0]; linarith [(abs_le.mp (hx₁_eta i hi)).1])
      (fun i hi ↦ by rw [hx1_0]; exact hx₁_box i hi) (fun s hs i j hij hna hnb hnc ↦ by
        rw [hw1_other s hs.1.le i j hij (fun ⟨_, h1, h2⟩ ↦ hna ⟨h1, h2⟩) hnc]
        exact mul_le_mul_of_nonneg_right (hw₁_le i j hij hnb hnc) (Real.exp_pos _).le)
      hxa (fun s hs ↦ by linarith [(abs_le.mp (hx1_tgt s hs.1.le)).1])
  let S_hit : Set ℝ := {t | 0 ≤ t ∧ M_goal ≤ x1 t a}
  have hS_ne : S_hit.Nonempty := by
    by_contra hnot
    have hx_lt t (ht : 0 ≤ t) : x1 t a < M_goal := lt_of_not_ge fun hle ↦ hnot ⟨t, ht, hle⟩
    have hphi_t t (ht : 0 ≤ t) : cfg.c₀ ≤ φ |x1 t target - x1 t a| := by
      have := (hbox1 t ht (fun s hs ↦ (hx_lt s hs.1.le).le)).2.1 a le_rfl
      have := abs_le.mp (hx1_tgt t ht); have := hx_lt t ht
      exact cfg.hc₀_lb _ ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith [cfg.hη_buf,
        cfg.h4Δ_buf, cfg.hDc_ge, cfg.hη_pos]⟩⟩
    let eps_d := (m.wP * cfg.c₀ * ((3 / 64 : ℝ) * R)) / N
    have heps : 0 < eps_d := by have := cfg.hc₀_pos; positivity
    have hat : a ≠ target := Fin.ne_of_val_ne (by omega)
    have hdrift t (ht : 1 ≤ t) : eps_d - 2 * N * cfg.δ₀ * Real.exp (-m.S * t) ≤
        opinionDrift φ (w1 t) (x1 t) a := by
      have ht0 := zero_le_one.trans ht
      have hdg := drift_ge_of_edge hiφ (hsol1.valid_w t ht0) (hsol1.valid_x t ht0) hat
        cfg.hc₀_pos.le (gap := (3 / 64 : ℝ) * R) (δ := cfg.δ₀ * Real.exp (-m.S * t))
        (by positivity) (by positivity) (hw1_plus rfl hat t ht) (hphi_t t ht0)
        (by linarith [(abs_le.mp (hx1_tgt t ht0)).1, hx_lt t ht0]) fun q hqa hqt ↦ by
          rw [hw1_other t ht0 a q hqa.symm (fun ⟨_, _, h⟩ ↦ hqt h) (fun ⟨h, _⟩ ↦ by omega)]
          exact mul_le_mul_of_nonneg_right (hw₁_le a q hqa.symm (fun ⟨h, _⟩ ↦ by omega)
            (fun ⟨h, _⟩ ↦ by omega)) (Real.exp_pos _).le
      dsimp only [eps_d]; linarith
    have hten : Tendsto (fun t : ℝ ↦ 2 * N * cfg.δ₀ * Real.exp (-m.S * t)) atTop (𝓝 0) := by
      simpa using tendsto_mul_exp_neg_shift (2 * N * cfg.δ₀) m.S 0 hS
    obtain ⟨T0, hT0⟩ := eventually_atTop.mp
      ((hten.eventually (Iio_mem_nhds (half_pos heps))).and (eventually_ge_atTop (1 : ℝ)))
    let T1 := T0 + 5 / (eps_d / 2); have hT01 : 1 ≤ T0 := (hT0 T0 le_rfl).2
    have hT0_le : T0 ≤ T1 := by dsimp [T1]; linarith [show 0 ≤ 5 / (eps_d / 2) by positivity]
    have hlin := mul_le_sub_of_hasDerivWithinAt_Ici (g := fun r ↦ x1 r a)
      (g' := fun r ↦ opinionDrift φ (w1 r) (x1 r) a) (C := eps_d / 2) (zero_le_one.trans hT01)
      hT0_le ((hsol1.cont_x a).mono fun _ hr ↦ (zero_le_one.trans hT01).trans hr.1)
      (fun r hr ↦ hsol1.deriv_x r ((zero_le_one.trans hT01).trans hr.1.le) a)
      (fun r hr ↦ by linarith [(hT0 r hr.1.le).1, hdrift r (hT01.trans hr.1.le)])
    rw [show T1 - T0 = 5 / (eps_d / 2) by dsimp [T1]; ring,
      mul_div_cancel₀ _ (half_pos heps).ne'] at hlin
    linarith [((isBoundedOpinion_iff.mp (hsol1.valid_x T0 (zero_le_one.trans hT01))) a).1,
      ((isBoundedOpinion_iff.mp (hsol1.valid_x T1 ((zero_le_one.trans hT01).trans hT0_le))) a).2]
  let T₁ := sInf S_hit
  have hT1_mem : T₁ ∈ S_hit :=
    ((hsol1.cont_x a).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici).csInf_mem
      hS_ne ⟨0, fun _ h ↦ h.1⟩
  have hT1 := hT1_mem.1
  have hT1_pos : 0 < T₁ := lt_of_le_of_ne hT1 fun h0 ↦ by
    have := hT1_mem.2; dsimp only [x1] at this; rw [← h0, hx1_0] at this; linarith
  have hx1_le_M s (hs : s ∈ Ico (0 : ℝ) T₁) : x1 s a < M_goal := lt_of_not_ge fun hle ↦
    (csInf_le (⟨0, fun _ h ↦ h.1⟩ : BddBelow S_hit) ⟨hs.1, hle⟩).not_gt hs.2
  have hxT1_a : x1 T₁ a = M_goal := le_antisymm (by
    have hnb : (𝓝[<] T₁).NeBot := nhdsLT_neBot T₁
    have hEv : ∀ᶠ s in 𝓝[<] T₁, x1 s a ≤ M_goal := by
      filter_upwards [Ioo_mem_nhdsLT hT1_pos] with s hs; exact (hx1_le_M s ⟨hs.1.le, hs.2⟩).le
    rw [← nhdsWithin_Ioo_eq_nhdsLT hT1_pos] at hEv hnb
    exact le_of_tendsto ((hsol1.cont_x a T₁ hT1).tendsto.mono_left
      (nhdsWithin_mono T₁ fun _ (hs : _ ∈ Ioo 0 T₁) ↦ hs.1.le)) hEv) hT1_mem.2
  have hbox_T1 := hbox1 T₁ hT1 fun s hs ↦
    (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ hxT1_a.le) fun h ↦ (hx1_le_M s ⟨hs.1.le, h⟩).le
  have hD_T1 : vecDiameter (x1 T₁) ≤ cfg.D_cap := by
    have hD : vecDiameter (x1 T₁) ≤ vecDiameter x₁ := by
      simpa [opinionDiameter_apply, hx1_0, vecDiameter_apply] using
        antitoneOn_opinionDiameter hiφ hsol1 le_rfl hT1 hT1
    exact hD.trans hD_cap
  let T_er := -Real.log cfg.δ₀ / m.S
  obtain ⟨hT_er, hexp_er⟩ := exp_neg_log_div hS hδ₀_pos cfg.hδ₀_le
  have hwT1_le i j (hij : i ≠ j) (h1 : ¬ (false = false ∧ i = a ∧ j = target))
      (h2 : ¬ (i.val < a.val ∧ j.val = i.val + 1)) (h3 : ¬ (b.val < i.val ∧ j.val + 1 = i.val)) :
      w1 T₁ i j ≤ cfg.δ₀ := by
    dsimp only [w1]; rw [hw1_other T₁ hT1 i j hij (fun ⟨_, ha, ht⟩ ↦ h1 ⟨rfl, ha, ht⟩) h3]
    exact mul_exp_neg_le (hw₁.nonneg i j) (hw₁_le i j hij h2 h3) hS.le hT1
  let w2 := constCtrlW m (marchCtrl false a b target m) (w1 T₁)
  let x2 := opinionTrajectory φ w2 (x1 T₁)
  obtain ⟨hsol2, hu2, hw2_0, hx2_0, hw2_frz, hw2_other, hx2_erase, _⟩ :=
    marchCtrl_spec hiφ hδ₀_pos.le false a b target hab
      (hsol1.valid_x T₁ hT1) (hsol1.valid_w T₁ hT1) hwT1_le
  have hxa2_disp t (ht : 0 ≤ t) : |x2 t a - M_goal| ≤ cfg.D_cap / m.S + Δ := by
    have hr := abs_sub_le_of_erase_control hiφ hsol2 le_rfl a hS m.hS_eq m.hℓM
      (fun r _ q _ ↦ by dsimp only [marchCtrl]; simp [show ¬ (b.val < a.val) by omega]) ht
    have hk : inDegree (w2 0) a - 1 ≤ 1 + N * cfg.δ₀ := by
      dsimp only [w2]; rw [hw2_0, ← (hsol1.valid_w T₁ hT1).sum_erase_eq_inDegree_sub_one a,
        ← Finset.add_sum_erase _ _
          (Finset.mem_erase.mpr ⟨(Fin.ne_of_val_ne (by omega)).symm, Finset.mem_univ target⟩)]
      have h2 := card_fin_sum_le_mul ((Finset.univ.erase a).erase target) (fun q ↦ w1 T₁ a q)
        hδ₀_pos.le fun q hq ↦ hwT1_le a q (Finset.ne_of_mem_erase (Finset.mem_erase.mp hq).2).symm
          (fun ⟨_, _, h⟩ ↦ Finset.ne_of_mem_erase hq h) (fun ⟨h, _⟩ ↦ by omega)
          (fun ⟨h, _⟩ ↦ by omega)
      dsimp only [w1] at h2; linarith [(hsol1.valid_w T₁ hT1).le_one a target]
    have hD_leD : opinionDiameter x2 0 ≤ cfg.D_cap := by
      dsimp only [x2]; rw [opinionDiameter_apply, hx2_0, ← vecDiameter_apply]; exact hD_T1
    have hmul : opinionDiameter x2 0 * (inDegree (w2 0) a - 1) ≤ cfg.D_cap * 1 + 2 * (N * cfg.δ₀) :=
      by linarith [mul_le_mul_of_nonneg_left hk (opinionDiameter_nonneg x2 0),
           mul_le_mul_of_nonneg_right (opinionDiameter_le_two_of_isBoundedOpinion
             (hsol2.valid_x 0 le_rfl)) (by positivity : 0 ≤ N * cfg.δ₀), hD_leD]
    have hxT1_a' : x1 T₁ a = M_goal := hxT1_a
    dsimp only [x1, w1] at hxT1_a'; dsimp only [x2, w2] at hr hmul ⊢; rw [hx2_0, hxT1_a'] at hr
    exact hr.trans ((div_le_div_of_nonneg_right hmul hS.le).trans_eq (by dsimp [Δ]; ring))
  have hxa2_lb : M_goal - Δ ≤ x2 T_er a := subset_lower_at hiφ hsol2 {a} hS hδ₀_pos hT_er
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi, hx2_0]; exact hxT1_a.ge)
    (fun s hs i hi ↦ Or.inr fun q hq ↦ by
      rw [Finset.mem_singleton.mp hi]
      by_cases hqt : q = target
      · subst hqt; have h2t := (abs_le.mp (hx2_erase s hs.1.le q htgt htgt_nf)).1
        have h1t := (abs_le.mp (hx1_tgt T₁ hT1)).1
        dsimp only [x1, w1, Δ] at h1t; dsimp only [Δ] at hΔ_le hΔ_bd2
        exact Or.inr (by linarith only [h2t, h1t, hxt_ge, hM_le_xs, hΔ_le, hΔ_bd2, hR_pos])
      · refine Or.inl ?_; have hqa : q ≠ a := fun h ↦ hq (Finset.mem_singleton.mpr h)
        rw [hw2_other s hs.1.le a q hqa.symm (fun ⟨h, _⟩ ↦ by simp at h) (fun ⟨h, _⟩ ↦ by omega)]
        exact mul_le_mul_of_nonneg_right (hwT1_le a q hqa.symm (fun ⟨_, _, h⟩ ↦ hqt h)
          (fun ⟨h, _⟩ ↦ by omega) (fun ⟨h, _⟩ ↦ by omega)) (Real.exp_pos _).le)
    a (Finset.mem_singleton_self a)
  have hDc_nonneg : 0 ≤ cfg.D_cap := (vecDiameter_nonneg x₁).trans hD_cap
  have hbox2 := march_phase_box_bounds hiφ hsol2 a b target hab hS hδ₀_pos hT_er
    (L_le := x₁ a - cfg.η - Δ) (L_t := x₁ target - 2 * Δ) (U_a := M_goal + cfg.D_cap / m.S + Δ)
    (L_b := L_box - Δ) (U_b := U_box + Δ) (by linarith [cfg.hη_pos])
    (fun i hi ↦ by rw [hx2_0]; linarith [hbox_T1.1 i hi, div_nonneg hDc_nonneg hS.le])
    (fun i hi ↦ by rw [hx2_0]; exact hbox_T1.2.1 i hi)
    (fun i hi ↦ by rw [hx2_0]; exact hbox_T1.2.2 i hi)
    (fun s hs i j hij hna hnb hnc ↦ by
      rw [hw2_other s hs.1.le i j hij (fun ⟨h, _⟩ ↦ by simp at h) hnc]
      exact mul_le_mul_of_nonneg_right
        (hwT1_le i j hij (fun ⟨_, h1, h2⟩ ↦ hna ⟨h1, h2⟩) hnb hnc) (Real.exp_pos _).le)
    (fun s hs ↦ by linarith [(abs_le.mp (hxa2_disp s hs.1.le)).2])
    (fun s hs ↦ by linarith [(abs_le.mp (hx2_erase s hs.1.le target htgt htgt_nf)).1,
      (abs_le.mp (hx1_tgt T₁ hT1)).1])
  have hw2_all i j (hij : i ≠ j) (hnb : ¬ (b.val < i.val ∧ j.val + 1 = i.val)) :
      w2 T_er i j ≤ cfg.δ₀ := by
    dsimp only [w2]; rw [hw2_other T_er hT_er i j hij (fun ⟨h, _⟩ ↦ by simp at h) hnb, hexp_er]
    exact mul_le_of_le_one_left hδ₀_pos.le ((hsol1.valid_w T₁ hT1).le_one i j)
  have hgather := gather_prefix_nonEmpty hiφ (hsol2.valid_x T_er hT_er)
    (hsol2.valid_w T_er hT_er) a.val a.isLt (fun i j ↦ b.val < i.val ∧ j.val + 1 = i.val)
    (fun i j h ↦ ⟨by omega, Fin.ne_of_val_ne (by omega)⟩)
    (Finset.univ.filter fun i : Fin N ↦ b.val ≤ i.val)
    (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega)
    (fun i hi q hq ⟨hbi, hqi⟩ ↦ hq (memF (by omega)))
    hδ₀_pos cfg.hη_pos hDc_nn cfg.hc₀_pos cfg.hc₀_lb hw2_all
    (fun i hi ↦ hbox2.2.2 i (Finset.mem_filter.mp hi).2) (fun j hj ↦ by
      have h_ub i (hi : i.val ≤ a.val) : x2 T_er i ≤ M_goal + cfg.D_cap / m.S + 2 * Δ :=
        (lt_or_eq_of_le hi).elim
          (fun hlt ↦ by have := hbox2.1 i hlt; dsimp only [Δ] at this ⊢; linarith only [this])
          (fun heq ↦ by
            rw [Fin.ext heq]; linarith only [(abs_le.mp (hxa2_disp T_er hT_er)).2, hΔ_nn])
      have hgap_k : |x2 T_er ⟨j + 1, by omega⟩ - x2 T_er ⟨j, by omega⟩| ≤
          rStar φ / 8 + cfg.D_cap / m.S + cfg.η + 4 * Δ := by
        have hm1 := h_ub ⟨j + 1, by omega⟩ (by dsimp; omega)
        have hm0 := h_ub ⟨j, by omega⟩ (by dsimp; omega)
        have hl1 := hbox2.2.1 ⟨j + 1, by omega⟩ (by dsimp; omega)
        have hl0 := hbox2.2.1 ⟨j, by omega⟩ (by dsimp; omega)
        dsimp only [Δ] at hm1 hm0 hl1 hl0 ⊢
        exact abs_le.mpr
          ⟨by linarith only [hm0, hl1, hM_le_r], by linarith only [hm1, hl0, hM_le_r]⟩
      have h4Δ : 4 * Δ ≤ rStar φ / 32 :=
        (mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ N + 2) hΔ_nn).trans hΔ_bd3
      have hDR : cfg.D_cap / m.S ≤ rStar φ / 4 := by linarith only [cfg.hD_R4, radius_le_rStar hφ]
      dsimp only [Δ] at hgap_k h4Δ
      linarith only [hgap_k, h4Δ, hDR, hη_r, cfg.hΔ_r8, cfg.hDc_ge2, hr_pos]) cfg.hδ₀_eta
  have hs1 : CanSteer φ m x₁ w₁ (fun x' w' ↦ x' = x1 T₁ ∧ w' = w1 T₁) :=
    ⟨T₁, fun _ ↦ marchCtrl true a b target m, w1, hT1, hw1_0, hu1, hsol1, rfl, rfl⟩
  have hs2 : CanSteer φ m (x1 T₁) (w1 T₁) (fun x' w' ↦ x' = x2 T_er ∧ w' = w2 T_er) :=
    ⟨T_er, fun _ ↦ marchCtrl false a b target m, w2, hT_er, hw2_0, hu2, hsol2, rfl, rfl⟩
  obtain ⟨T, u, w, hT, hw0, hu, hsol, ⟨hx', hw', hw_ch, hw_frz, hw_le, hx_eta, hx_stat, hx_box⟩,
    hD'⟩ := canSteer_with_diam hiφ (canSteer_trans hiφ (canSteer_trans hiφ hs1
      (by rintro _ _ ⟨rfl, rfl⟩; exact hs2)) (by rintro _ _ ⟨rfl, rfl⟩; exact hgather))
  have ha_s := hx_stat a le_rfl (fun q ⟨h1, _⟩ ↦ by omega)
  have hmul : (a.val : ℝ) * Δ ≤ N * Δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a.isLt.le) hΔ_nn
  refine ⟨T, u, w, hT, hw0, hu, hsol, ⟨hx', hw', hD'.trans hD_cap, hw_ch,
    fun i j hbi hji ↦ (hw_frz i j ⟨hbi, hji⟩).trans
      (by rw [hw2_frz T_er i j hbi hji, hw1_frz T₁ i j hbi hji]),
    fun i j hij h1 h2 ↦ hw_le i j hij h2 h1, hx_eta, fun i hai hnf ↦ by
      linarith only [abs_tri3 (opinionTrajectory φ w x₁ T i) (x2 T_er i) (x1 T₁ i) (x₁ i),
        hx_stat i hai.le hnf, hx2_erase T_er hT_er i hai hnf, hx1_erase T₁ hT1 i hai hnf, hmul],
    fun i hi ↦ let hb := hx_box i (memF hi)
      ⟨by linarith only [hb.1, hmul], by linarith only [hb.2, hmul]⟩⟩,
    by linarith only [(abs_le.mp ha_s).2, (abs_le.mp (hxa2_disp T_er hT_er)).2, hmul, hΔ_nn,
      hM_le_xs, hΔ_bd1, cfg.hD_R4],
    (min_choice (x_star - (5 / 16 : ℝ) * R) (x₁ a + rStar φ / 8)).imp
      (fun hmin ↦ by dsimp only [M_goal] at hxa2_lb; rw [hmin] at hxa2_lb
                     linarith only [(abs_le.mp ha_s).1, hxa2_lb, hmul, hΔ_nn, hΔ_bd2, hR_pos])
      (fun hmin ↦ by dsimp only [M_goal] at hxa2_lb; rw [hmin] at hxa2_lb
                     linarith only [(abs_le.mp ha_s).1, hxa2_lb, hmul, hΔ_nn, hΔ_bd3, hr_pos]),
    by linarith only [(abs_le.mp ha_s).1, hxa2_lb, hmul, hΔ_nn, hxa_lt_M]⟩

lemma leftInv_refl {R : ℝ} (cfg : BandCfg φ m R N) {x : Fin N → ℝ}
    (hx : IsBoundedOpinion x) {w : Fin N → Fin N → ℝ} (hw : IsNetworkWeight w)
    {L U disp : ℝ} (hdisp : 0 ≤ disp) (hD : vecDiameter x ≤ cfg.D_cap) (a b : Fin N)
    (hwp : ChainL m a w) (hwl : OffEdgeLe a b cfg.δ₀ w)
    (hxe : ∀ i : Fin N, i.val ≤ a.val → |x i - x a| ≤ cfg.η)
    (hxb : ∀ i : Fin N, b.val ≤ i.val → x i ∈ Icc L U) :
    LeftInv cfg L U disp a b x x w w :=
  ⟨hx, hw, hD, hwp, fun _ _ _ _ ↦ rfl, hwl, hxe, fun _ _ _ ↦ by rwa [sub_self, abs_zero],
    fun i hi ↦ ⟨by linarith [(hxb i hi).1], by linarith [(hxb i hi).2]⟩⟩

lemma march_left_to_band {R : ℝ} (hφ : IsSmoothedBoundedConfidence φ L_φ R)
    (cfg : BandCfg φ m R N) (a b target : Fin N) (hab : a.val < b.val) (htgt : a.val < target.val)
    (hntgt : ∀ j : ℕ, b.val ≤ j → j + 1 < N → target.val ≠ j + 1)
    {x₁ : Fin N → ℝ} (hx₁ : IsBoundedOpinion x₁) {w₁ : Fin N → Fin N → ℝ}
    (hw₁ : IsNetworkWeight w₁) {x_star L_box U_box m_tgt : ℝ} (K : ℕ)
    (hD_cap : vecDiameter x₁ ≤ cfg.D_cap)
    (hK_cov : x_star - (7 / 16 : ℝ) * R - K * (rStar φ / 16) ≤ x₁ a)
    (hK_delta : K * ((N + 2) * errD N cfg.δ₀ m.S) ≤ m_tgt) (hw₁_pos : ChainL m a w₁)
    (hw₁_le : OffEdgeLe a b cfg.δ₀ w₁) (hx₁_eta : ∀ i : Fin N, i.val ≤ a.val →
      |x₁ i - x₁ a| ≤ cfg.η)
    (hx₁_box : ∀ i : Fin N, b.val ≤ i.val → x₁ i ∈ Icc L_box U_box)
    (hxt_ge : x_star - R / 4 + m_tgt ≤ x₁ target)
    (hxt_gap : x₁ target - x₁ a ≤ rStar φ - cfg.δ_buf) :
    CanSteer φ m x₁ w₁ fun x' w' ↦
      LeftInv cfg L_box U_box (K * ((N + 2) * errD N cfg.δ₀ m.S)) a b x₁ x' w₁ w' ∧
      x' a ∈ Icc (x_star - (7 / 16 : ℝ) * R) (max (x_star - R / 16) (x₁ a)) ∧ x₁ a ≤ x' a := by
  have hiφ := hφ.isInteractionFunction; have hS := m.hS; have hδ₀_pos := cfg.hδ₀_pos
  let d_step := (N + 2 : ℝ) * errD N cfg.δ₀ m.S; have hd_nn : 0 ≤ d_step := by positivity
  by_cases htop : x_star - R / 16 ≤ x₁ a
  · exact canSteer_refl hiφ hx₁ hw₁ ⟨leftInv_refl cfg hx₁ hw₁
      (mul_nonneg (Nat.cast_nonneg _) hd_nn) hD_cap a b hw₁_pos hw₁_le hx₁_eta hx₁_box,
      ⟨by linarith [hφ.radius_pos], le_max_right _ _⟩, le_rfl⟩
  push Not at htop
  have hΔ_r32 : d_step ≤ rStar φ / 32 :=
    cfg.hΔ_min.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htgt_nf (q : Fin N) : ¬ (b.val < target.val ∧ q.val + 1 = target.val) :=
    fun ⟨h1, h2⟩ ↦ hntgt q.val (by omega) (by omega) h2.symm
  have hind : ∀ (k : ℕ) (x_c : Fin N → ℝ) (w_c : Fin N → Fin N → ℝ) (L_c U_c : ℝ),
      IsBoundedOpinion x_c → IsNetworkWeight w_c → vecDiameter x_c ≤ cfg.D_cap →
      ChainL m a w_c → OffEdgeLe a b cfg.δ₀ w_c →
      (∀ i : Fin N, i.val ≤ a.val → |x_c i - x_c a| ≤ cfg.η) →
      (∀ i : Fin N, b.val ≤ i.val → x_c i ∈ Icc L_c U_c) → x_c a ≤ x_star - R / 16 →
      x_star - (7 / 16 : ℝ) * R - k * (rStar φ / 16) ≤ x_c a →
      x_star - R / 4 + k * d_step ≤ x_c target → x_c target - x_c a ≤ rStar φ - cfg.δ_buf →
      CanSteer φ m x_c w_c fun x' w' ↦
        LeftInv cfg L_c U_c (k * d_step) a b x_c x' w_c w' ∧
        x' a ∈ Icc (x_star - (7 / 16 : ℝ) * R) (x_star - R / 16) ∧ x_c a ≤ x' a := by
    intro k; induction k with
    | zero =>
      intro x_c w_c L_c U_c hxc hwc hDc hwp hwl hxe hxb hxa_u hxa_l _ _
      exact canSteer_refl hiφ hxc hwc
        ⟨leftInv_refl cfg hxc hwc (by simp) hDc a b hwp hwl hxe hxb,
         ⟨by simpa using hxa_l, hxa_u⟩, le_rfl⟩
    | succ k ih =>
      intro x_c w_c L_c U_c hxc hwc hDc hwp hwl hxe hxb hxa_u hxa_l hxt_l hxt_g
      have hkd_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * d_step := mul_nonneg (Nat.cast_nonneg _) hd_nn
      by_cases hband : x_star - (7 / 16 : ℝ) * R ≤ x_c a
      · exact canSteer_refl hiφ hxc hwc
          ⟨leftInv_refl cfg hxc hwc hkd_nn hDc a b hwp hwl hxe hxb, ⟨hband, hxa_u⟩, le_rfl⟩
      · push Not at hband
        refine canSteer_trans hiφ (march_step_left hφ cfg a b target hab
          htgt hntgt hxc hwc hDc hwl hxe hxb hband.le (by linarith) hxt_g) ?_
        rintro x_n w_n ⟨⟨hxn, hwn, hDn, hwn_p, hwn_frz, hwn_l, hxn_e, hxn_s, hxn_b⟩, hxn_u, hst, _⟩
        rcases hst with hdone | hprog
        · have hkd : d_step ≤ (k + 1 : ℕ) * d_step :=
            le_mul_of_one_le_left hd_nn (by push_cast; linarith)
          exact canSteer_refl hiφ hxn hwn ⟨⟨hxn, hwn, hDn, hwn_p, hwn_frz, hwn_l, hxn_e,
            fun i hai hnf ↦ (hxn_s i hai hnf).trans hkd,
            fun i hi ↦ ⟨by linarith [(hxn_b i hi).1], by linarith [(hxn_b i hi).2]⟩⟩,
            ⟨hdone, hxn_u⟩, by linarith⟩
        · have ht_n := abs_le.mp (hxn_s target htgt htgt_nf)
          refine canSteer_mono (ih x_n w_n (L_c - d_step) (U_c + d_step) hxn hwn hDn hwn_p hwn_l
            hxn_e hxn_b hxn_u (by push_cast at hxa_l ⊢; linarith)
            (by dsimp only [d_step] at hxt_l ⊢; push_cast at hxt_l ⊢; linarith)
            (by dsimp only [d_step] at hΔ_r32; linarith)) ?_
          rintro x' w' ⟨⟨hx', hw', hD', hwp', hw_f', hw_l', hx_e', hx_s', hx_b'⟩, hxa', _⟩
          exact ⟨⟨hx', hw', hD', hwp', fun i j hbi hji ↦ (hw_f' i j hbi hji).trans
            (hwn_frz i j hbi hji), hw_l', hx_e', fun i hai hnf ↦ by
              push_cast
              linarith [abs_sub_le (x' i) (x_n i) (x_c i), hx_s' i hai hnf, hxn_s i hai hnf],
            fun i hi ↦ by
              push_cast; exact ⟨by linarith [(hx_b' i hi).1], by linarith [(hx_b' i hi).2]⟩⟩,
            hxa', by linarith⟩
  exact canSteer_mono (hind K x₁ w₁ L_box U_box hx₁ hw₁ hD_cap hw₁_pos hw₁_le hx₁_eta hx₁_box
    htop.le hK_cov (by linarith) hxt_gap) fun _ _ ⟨hinv, hxa', hxa_ge⟩ ↦
      ⟨hinv, ⟨hxa'.1, hxa'.2.trans (le_max_left _ _)⟩, hxa_ge⟩

lemma march_right_to_band {R : ℝ} (hφ : IsSmoothedBoundedConfidence φ L_φ R)
    (cfg : BandCfg φ m R N) (a b target : Fin N) (hab : a.val < b.val) (htgt : target.val < b.val)
    (hntgt : ∀ j : ℕ, j < a.val → target.val ≠ j)
    {x₁ : Fin N → ℝ} (hx₁ : IsBoundedOpinion x₁) {w₁ : Fin N → Fin N → ℝ}
    (hw₁ : IsNetworkWeight w₁) {x_star L_box U_box m_tgt : ℝ} (K : ℕ)
    (hD_cap : vecDiameter x₁ ≤ cfg.D_cap)
    (hK_cov : x₁ b ≤ x_star + (7 / 16 : ℝ) * R + K * (rStar φ / 16))
    (hK_delta : K * ((N + 2) * errD N cfg.δ₀ m.S) ≤ m_tgt) (hw₁_pos : ChainR m b w₁)
    (hw₁_le : OffEdgeLe a b cfg.δ₀ w₁) (hx₁_eta : ∀ i : Fin N, b.val ≤ i.val →
      |x₁ i - x₁ b| ≤ cfg.η)
    (hx₁_box : ∀ i : Fin N, i.val ≤ a.val → x₁ i ∈ Icc L_box U_box)
    (hxt_ge : x₁ target ≤ x_star + R / 4 - m_tgt)
    (hxt_gap : x₁ b - x₁ target ≤ rStar φ - cfg.δ_buf) :
    CanSteer φ m x₁ w₁ fun x' w' ↦
      RightInv cfg L_box U_box (K * ((N + 2) * errD N cfg.δ₀ m.S)) a b x₁ x' w₁ w' ∧
      x' b ∈ Icc (min (x_star + R / 16) (x₁ b)) (x_star + (7 / 16 : ℝ) * R) ∧ x' b ≤ x₁ b := by
  let a' := Fin.rev b; let b' := Fin.rev a; let t' := Fin.rev target
  have hab' : a'.val < b'.val := by simp [a', b', Fin.val_rev]; have := b.isLt; omega
  have htgt' : a'.val < t'.val := by simp [a', t', Fin.val_rev]; have := b.isLt; omega
  obtain ⟨T, u, w, hT, hw0, hu, hsol, ⟨hx', hw', hD', hw_ch, hw_frz, hw_le, hx_eta, hx_stat,
    hx_box⟩, hxb', hxb_le⟩ := canSteer_revNeg hφ.isInteractionFunction (march_left_to_band hφ cfg
    a' b' t' hab' htgt' (fun j hj1 _ ↦ by
      simp only [t', b', Fin.val_rev] at hj1 ⊢; have := hntgt (N - 1 - (j + 1)) (by omega); omega)
    (isBoundedOpinion_revNeg.mpr hx₁) (isNetworkWeight_revMat.mpr hw₁) (x_star := -x_star)
    (L_box := -U_box) (U_box := -L_box) K (by rw [vecDiameter_revNeg]; exact hD_cap)
    (by simp only [revNeg_apply, a', Fin.rev_rev]; linarith) hK_delta ((chainL_rev b).mpr hw₁_pos)
    ((offEdgeLe_rev a b).mpr hw₁_le)
    (fun i hi ↦ by
      have h1 := hx₁_eta i.rev (by simp [a', Fin.val_rev] at hi ⊢; omega)
      simp only [revNeg_apply, a', Fin.rev_rev, abs_neg_sub_neg] at h1 ⊢; exact h1)
    (fun i hi ↦ let hmem := hx₁_box i.rev (by simp [b', Fin.val_rev] at hi ⊢; omega)
      ⟨by simp only [revNeg_apply]; linarith [hmem.2],
       by simp only [revNeg_apply]; linarith [hmem.1]⟩)
    (by simp only [revNeg_apply, t', Fin.rev_rev]; linarith)
    (by simp only [revNeg_apply, t', a', Fin.rev_rev]; linarith))
  refine ⟨T, u, w, hT, hw0, hu, hsol, ⟨isBoundedOpinion_revNeg.mp hx',
    isNetworkWeight_revMat.mp hw',
    by rwa [vecDiameter_revNeg] at hD', (chainL_rev b).mp hw_ch,
    fun j hj ↦ by
      simpa [revMat_apply] using hw_frz (Fin.rev ⟨j, by omega⟩) (Fin.rev ⟨j + 1, by omega⟩)
        (by simp [b', Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega),
    (offEdgeLe_rev a b).mp hw_le,
    fun i hi ↦ by
      have h1 := hx_eta i.rev (by simp [a', Fin.val_rev] at *; omega)
      simp only [revNeg_apply, a', Fin.rev_rev, abs_neg_sub_neg] at h1 ⊢; exact h1,
    fun i hi hnf ↦ by
      have h1 := hx_stat i.rev (by simp [a', Fin.val_rev] at *; omega)
        (fun q ⟨hq1, hq2⟩ ↦ hnf q.rev ⟨by simp [b', Fin.val_rev] at hq1 ⊢; omega,
          by simp [Fin.val_rev] at hq2 ⊢; omega⟩)
      simp only [revNeg_apply, Fin.rev_rev, abs_neg_sub_neg] at h1 ⊢; exact h1,
    fun i hi ↦ by
      have hmem := hx_box i.rev (by simp [b', Fin.val_rev] at *; omega)
      simp only [revNeg_apply, Fin.rev_rev] at hmem
      exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩⟩,
    by simp only [revNeg_apply, a', Fin.rev_rev] at hxb'
       exact ⟨min_le_iff.mpr ((le_max_iff.mp hxb'.2).imp (fun _ ↦ by linarith)
         (fun _ ↦ by linarith)), by linarith [hxb'.1]⟩,
    by simp only [revNeg_apply, a', Fin.rev_rev] at hxb_le; linarith⟩

lemma regather_suffix_after_march_left {R : ℝ} (hφ : IsInteractionFunction φ L_φ)
    (cfg : BandCfg φ m R N) (a b : Fin N) (hab : a.val < b.val)
    {x₃ : Fin N → ℝ} (hx₃ : IsBoundedOpinion x₃) {w₃ : Fin N → Fin N → ℝ}
    (hw₃ : IsNetworkWeight w₃) {m_tgt c_B : ℝ} (hD₃ : vecDiameter x₃ ≤ cfg.D_cap)
    (hΔ_r32 : 32 * N * errD N cfg.δ₀ m.S ≤ rStar φ) (hm_tgt_r : m_tgt ≤ rStar φ / 128)
    (hN_ge2 : 2 ≤ N) (hw3_ch : ChainL m a w₃) (hw3_le : OffEdgeLe a b cfg.δ₀ w₃)
    (hx3_etaA : ∀ i : Fin N, i.val ≤ a.val → |x₃ i - x₃ a| ≤ cfg.η)
    (hx3_boxB : ∀ i : Fin N, b.val ≤ i.val →
      x₃ i ∈ Icc (c_B - cfg.η - m_tgt) (c_B + cfg.η + m_tgt)) :
    let Δ := errD N cfg.δ₀ m.S
    CanSteer φ m x₃ w₃ fun x' w' ↦
      IsBoundedOpinion x' ∧ IsNetworkWeight w' ∧ vecDiameter x' ≤ cfg.D_cap ∧
      ChainL m a w' ∧ ChainR m b w' ∧ OffEdgeLe a b cfg.δ₀ w' ∧
      (∀ i : Fin N, b.val ≤ i.val → |x' i - x' b| ≤ cfg.η) ∧
      (∀ i : Fin N, i.val ≤ a.val →
        x' i ∈ Icc (x₃ a - cfg.η - (N + 1) * Δ) (x₃ a + cfg.η + (N + 1) * Δ)) ∧
      (∀ i : Fin N, a.val ≤ i.val → i.val ≤ b.val → |x' i - x₃ i| ≤ (N + 1) * Δ) := by
  classical
  have hS := m.hS; have hδ₀_pos := cfg.hδ₀_pos
  have hη_r : cfg.η ≤ rStar φ / 32 := cfg.hη_le.trans (min_le_right _ _)
  let Δ := errD N cfg.δ₀ m.S; have hΔ_nn : 0 ≤ Δ := by positivity
  have hN_ge2_R : (2 : ℝ) ≤ N := by exact_mod_cast hN_ge2
  have hr_pos := rStar_pos hφ; have hDc_nn : 0 ≤ cfg.D_c := le_trans (by positivity) cfg.hDc_ge2
  let frozen_L : Fin N → Fin N → Prop := fun i j ↦ i.val < a.val ∧ j.val = i.val + 1
  obtain ⟨x_er, w_er, hsteer_er, hxer, hwer, hD_er, hw_frz, hw_le, _, hstat, hbox⟩ :=
    erase_freeze_step hφ hx₃ hw₃ frozen_L hδ₀_pos cfg.hδ₀_le
  let T_boxA := Finset.univ.filter fun i : Fin N ↦ i.val ≤ a.val
  let S_B := Finset.univ.filter fun i : Fin N ↦ b.val ≤ i.val
  have hxT₀_boxA : ∀ i ∈ T_boxA, x_er i ∈ Icc (x₃ a - cfg.η - Δ) (x₃ a + cfg.η + Δ) :=
    hbox T_boxA (x₃ a - cfg.η) (x₃ a + cfg.η) (fun i hi q hq ↦ by
      have hia := (Finset.mem_filter.mp hi).2
      have hqa : a.val < q.val := Nat.lt_of_not_le fun h ↦ hq (memF h)
      exact ⟨fun ⟨_, h⟩ ↦ by omega, hw3_le i q (Fin.ne_of_val_ne (by omega))
        (fun ⟨_, h⟩ ↦ by omega) (fun ⟨h, _⟩ ↦ by omega)⟩)
      (fun j hj ↦ mem_Icc_of_abs_sub_le (hx3_etaA j (Finset.mem_filter.mp hj).2))
  have hxT₀_SB : ∀ i ∈ S_B,
      x_er i ∈ Icc (c_B - cfg.η - m_tgt - Δ) (c_B + cfg.η + m_tgt + Δ) :=
    hbox S_B (c_B - cfg.η - m_tgt) (c_B + cfg.η + m_tgt) (fun i hi q hq ↦ by
      have hbi := (Finset.mem_filter.mp hi).2
      have hqb : q.val < b.val := Nat.lt_of_not_le fun h ↦ hq (memF h)
      exact ⟨fun ⟨h, _⟩ ↦ by omega, hw3_le i q (Fin.ne_of_val_ne (by omega))
        (fun ⟨h, _⟩ ↦ by omega) (fun ⟨_, h⟩ ↦ by omega)⟩)
      (fun j hj ↦ hx3_boxB j (Finset.mem_filter.mp hj).2)
  have hgather := gather_suffix_nonEmpty hφ hxer hwer b frozen_L
    (fun i j ⟨h1, _⟩ ↦ ⟨by omega, Fin.ne_of_val_ne (by omega)⟩)
    T_boxA (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega)
    (fun i hi q hq ⟨h1, _⟩ ↦ hq (memF (by have := (Finset.mem_filter.mp hi).2; omega)))
    (L_box := x₃ a - cfg.η - Δ) (U_box := x₃ a + cfg.η + Δ) hδ₀_pos cfg.hη_pos hDc_nn
    cfg.hc₀_pos cfg.hc₀_lb hw_le hxT₀_boxA (fun j hj1 hj2 ↦ by
      have hgap := abs_sub_le_of_Icc (hxT₀_SB ⟨j + 1, hj2⟩ (memF (by dsimp; omega)))
        (hxT₀_SB ⟨j, by omega⟩ (memF (by dsimp; omega)))
      have h4N : 4 * (N : ℝ) ^ 2 * cfg.δ₀ / m.S = 2 * N * Δ := by dsimp [Δ]; ring
      have h2N : (2 * N + 2) * Δ ≤ 3 * N * Δ :=
        mul_le_mul_of_nonneg_right (by linarith only [hN_ge2_R]) hΔ_nn
      dsimp only [Δ] at hgap h2N hΔ_r32 ⊢; linarith [cfg.hDc_ge2]) cfg.hδ₀_eta
  obtain ⟨T, u', w', hT, hw'0, hu', hsol', ⟨hx', hw', hw'_chR, hw'_frz, hw'_le, hx'_etaB,
    hx'_stat, hx'_box⟩, hD'⟩ := canSteer_trans hφ (canSteer_with_diam hφ hsteer_er) (by
      rintro _ _ ⟨⟨rfl, rfl⟩, _⟩; exact canSteer_with_diam hφ hgather)
  refine ⟨T, u', w', hT, hw'0, hu', hsol', hx', hw', hD'.trans (hD_er.trans hD₃),
    fun j hj ↦ by rw [hw'_frz _ _ ⟨hj, rfl⟩, hw_frz _ _ ⟨hj, rfl⟩]; exact hw3_ch j hj,
    hw'_chR, hw'_le, hx'_etaB,
    fun i hi ↦ let hm := hx'_box i (memF hi); ⟨by linarith [hm.1], by linarith [hm.2]⟩,
    fun i hai hib ↦ by
      linarith [abs_sub_le (opinionTrajectory φ w' x₃ T i) (x_er i) (x₃ i),
        hx'_stat i hib (fun q ⟨h1, _⟩ ↦ by omega),
        hstat i (fun q ⟨h1, _⟩ ↦ by omega) (fun q hqi ↦ hw3_le i q hqi.symm
          (fun ⟨h1, _⟩ ↦ by omega) (fun ⟨h1, _⟩ ↦ by omega))]⟩

lemma connect_middle_to_a (hφ : IsInteractionFunction φ L_φ)
    (a b : Fin N) (hab : a.val < b.val) {x₁ : Fin N → ℝ} (hx₁ : IsBoundedOpinion x₁)
    {w₁ : Fin N → Fin N → ℝ} (hw₁ : IsNetworkWeight w₁) {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hw₁_le : OffEdgeLe a b δ₀ w₁) :
    CanSteer φ m x₁ w₁ fun x_R w_R ↦
      IsBoundedOpinion x_R ∧ IsNetworkWeight w_R ∧ vecDiameter x_R ≤ vecDiameter x₁ ∧
      (∀ j : ℕ, (hj : j < a.val) →
        w_R ⟨j, by omega⟩ ⟨j + 1, by omega⟩ = w₁ ⟨j, by omega⟩ ⟨j + 1, by omega⟩) ∧
      (∀ i j : Fin N, b.val < i.val → j.val + 1 = i.val → w_R i j = w₁ i j) ∧
      (∀ i : Fin N, a.val < i.val → i.val < b.val → m.wP ≤ w_R i a) ∧
      (∀ q : Fin N, q ≠ a → w_R a q ≤ δ₀) ∧ (∀ q : Fin N, q ≠ b → w_R b q ≤ δ₀) ∧
      |x_R a - x₁ a| ≤ errD N δ₀ m.S ∧ |x_R b - x₁ b| ≤ errD N δ₀ m.S := by
  classical
  let u₀ : Fin N → Fin N → ℝ := fun i j ↦
    if a.val < i.val ∧ i.val < b.val ∧ j.val = a.val then m.uP
    else if (i.val < a.val ∧ j.val = i.val + 1) ∨ (b.val < i.val ∧ j.val + 1 = i.val) then 0
    else m.uM
  have hu₀ i j : u₀ i j ∈ ({0, m.uP, m.uM} : Set ℝ) := by dsimp [u₀]; split_ifs <;> simp
  obtain ⟨hsol, hw0, hx0, hw_zero, hw_minus, hw_plus⟩ := constCtrl_spec hφ hx₁ hw₁ u₀ hu₀
  let w := constCtrlW m u₀ w₁; let x := opinionTrajectory φ w x₁
  have hdisp_ab (i : Fin N) (hi : i = a ∨ i = b) : |x 1 i - x₁ i| ≤ errD N δ₀ m.S := by
    have hr := erase_row_disp hφ hw₁ hsol hw0 hδ₀_pos.le
      (fun q hqi ↦ hw₁_le i q hqi.symm (by rcases hi with rfl | rfl <;> intro ⟨h, _⟩ <;> omega)
        (by rcases hi with rfl | rfl <;> intro ⟨h, _⟩ <;> omega))
      (fun r _ q _ ↦ by dsimp [u₀]; rcases hi with rfl | rfl <;> split_ifs <;> first | omega | rfl)
      1 zero_le_one
    rwa [hx0] at hr
  refine ⟨1, fun _ ↦ u₀, w, zero_le_one, hw0, fun _ _ i j ↦ hu₀ i j, hsol,
    hsol.valid_x 1 zero_le_one, hsol.valid_w 1 zero_le_one,
    by simpa [opinionDiameter_apply, hx0, vecDiameter_apply] using
      antitoneOn_opinionDiameter hφ hsol le_rfl zero_le_one zero_le_one,
    fun j hj ↦ hw_zero 1 _ _ (by dsimp [u₀]; split_ifs <;> first | omega | rfl),
    fun i j hbi hj ↦ hw_zero 1 _ _ (by dsimp [u₀]; split_ifs <;> first | omega | rfl),
    fun i hai hib ↦ hw_plus 1 le_rfl i a (Fin.ne_of_val_ne (by omega))
      (by dsimp [u₀]; split_ifs <;> first | omega | rfl),
    fun q hqa ↦ by
      dsimp only [w]
      rw [hw_minus 1 a q hqa.symm (by dsimp [u₀]; split_ifs <;> first | omega | rfl)]
      exact mul_exp_neg_le (hw₁.nonneg a q) (hw₁_le a q hqa.symm (fun ⟨h, _⟩ ↦ by omega)
        (fun ⟨h, _⟩ ↦ by omega)) m.hS.le zero_le_one,
    fun q hqb ↦ by
      dsimp only [w]
      rw [hw_minus 1 b q hqb.symm (by dsimp [u₀]; split_ifs <;> first | omega | rfl)]
      exact mul_exp_neg_le (hw₁.nonneg b q) (hw₁_le b q hqb.symm (fun ⟨h, _⟩ ↦ by omega)
        (fun ⟨h, _⟩ ↦ by omega)) m.hS.le zero_le_one,
    hdisp_ab a (Or.inl rfl), hdisp_ab b (Or.inr rfl)⟩

/-- Post-band-reduction state invariant with `vecDiameter x_R < R` and a spanning parent forest
into `{a, b}`. -/
abbrev FinalInv (R x_star δ₀ m_end : ℝ) (a b : Fin N)
    (x_R : Fin N → ℝ) (w_R : Fin N → Fin N → ℝ) : Prop :=
  IsBoundedOpinion x_R ∧ IsNetworkWeight w_R ∧ vecDiameter x_R < R ∧
  (∀ j : ℕ, (hj : j < a.val) → 0 < w_R ⟨j, by omega⟩ ⟨j + 1, by omega⟩) ∧
  (∀ i j : Fin N, b.val < i.val → j.val + 1 = i.val → 0 < w_R i j) ∧
  (∀ i : Fin N, a.val < i.val → i.val < b.val → 0 < w_R i a) ∧
  (∀ q : Fin N, q ≠ a → w_R a q ≤ δ₀) ∧ (∀ q : Fin N, q ≠ b → w_R b q ≤ δ₀) ∧
  x_R a ≤ x_star - m_end ∧ x_star + m_end ≤ x_R b

lemma finish_after_diam_lt_R {R : ℝ} (hφ : IsSmoothedBoundedConfidence φ L_φ R)
    (a b : Fin N) (hab : a.val < b.val) {x_R : Fin N → ℝ} {w_R : Fin N → Fin N → ℝ}
    {x_star δ₀ m_end : ℝ} (hδ₀ : 0 < δ₀) (hfin : FinalInv R x_star δ₀ m_end a b x_R w_R)
    (hΔ_end : errD N δ₀ m.S < m_end) :
    ∃ (u w : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ), x 0 = x_R ∧ w 0 = w_R ∧
      m.CtrlMem u ∧ IsControlledODESolution φ (memoryControl m.s m.ℓ) u x w ∧
      ReachesConsensusAt x x_star := by
  rcases hfin with ⟨hxR, hwR, hD, hw_ch, hw_chR, hw_mid, hw_a, hw_b, hxa, hxb⟩
  let parent : Fin N → Fin N := fun k ↦ if h1 : k.val < a.val then ⟨k.val + 1, by omega⟩
    else if h2 : b.val < k.val then ⟨k.val - 1, by omega⟩ else a
  have hparent (k : Fin N) (hka : k ≠ a) (hkb : k ≠ b) : 0 < w_R k (parent k) := by
    dsimp [parent]; split_ifs with h1 h2
    exacts [by simpa using hw_ch k.val h1, hw_chR k ⟨k.val - 1, by omega⟩ h2 (by dsimp; omega),
      hw_mid k (lt_of_le_of_ne (not_lt.mp h1) (Fin.val_ne_of_ne hka).symm)
        (lt_of_le_of_ne (not_lt.mp h2) (Fin.val_ne_of_ne hkb))]
  have hstep : ∀ d (k : Fin N), k.val + d = a.val ∨ b.val + d = k.val →
      parent^[d] k = a ∨ parent^[d] k = b := by
    intro d; induction d with
    | zero =>
      intro k hk; simp only [Function.iterate_zero_apply]
      exact hk.elim (fun _ ↦ Or.inl (Fin.ext (by omega))) (fun _ ↦ Or.inr (Fin.ext (by omega)))
    | succ d ih =>
      intro k hk; rw [Function.iterate_succ_apply]; rcases hk with h | h
      · rw [show parent k = ⟨k.val + 1, by omega⟩ from by
          dsimp [parent]; split_ifs <;> first | rfl | omega]
        exact ih _ (Or.inl (by dsimp; omega))
      · rw [show parent k = ⟨k.val - 1, by omega⟩ from by
          dsimp [parent]; split_ifs <;> first | rfl | omega]
        exact ih _ (Or.inr (by dsimp; omega))
  have hreach (k : Fin N) : ∃ d < N, (parent^[d] k = a ∨ parent^[d] k = b) := by
    by_cases h1 : k.val < a.val; · exact ⟨a.val - k.val, by omega, hstep _ k (Or.inl (by omega))⟩
    by_cases h2 : b.val < k.val; · exact ⟨k.val - b.val, by omega, hstep _ k (Or.inr (by omega))⟩
    by_cases hka : k = a; · exact ⟨0, by omega, Or.inl hka⟩
    by_cases hkb : k = b; · exact ⟨0, by omega, Or.inr hkb⟩
    exact ⟨1, by omega, Or.inl (by dsimp [parent]; split_ifs; rfl)⟩
  obtain ⟨T_ab, hTab, T_ba, hTba, hcons⟩ := exists_nonEmptySwitch_reachesConsensusAt hφ hxR hwR
    hD (Fin.ne_of_val_ne (by omega)) parent hparent hreach m.hs0 m.hsP m.hℓP m.hS m.hS_eq m.hℓM
    (x_star := x_star)
    ((diam_deg_div_le hxR hwR a m.hS hδ₀.le hw_a).trans_lt (lt_of_lt_of_le hΔ_end (by linarith)))
    ((diam_deg_div_le hxR hwR b m.hS hδ₀.le hw_b).trans_lt (lt_of_lt_of_le hΔ_end (by linarith)))
  exact ⟨nonEmptySwitchControl m.uP m.uM a b parent T_ab T_ba,
    nonEmptySwitchWeight m.s m.ℓ m.uP m.uM a b parent T_ab T_ba w_R,
    opinionTrajectory φ (nonEmptySwitchWeight m.s m.ℓ m.uP m.uM a b parent T_ab T_ba w_R) x_R,
    opinionTrajectory_zero _ _ _, by
      ext i j; simp only [nonEmptySwitchWeight_apply]; split_ifs with h1 h2 h3 h4
      exacts [h1 ▸ (hwR.diag i).symm, by simp [switchMemoryWeight_apply, hTab.le, h2.1, h2.2],
        by simp [switchMemoryWeight_apply, hTba.le, h3.1, h3.2], by rw [h4.2.2],
        by simp [constMemoryWeight_apply]],
    fun t _ i j ↦ nonEmptySwitchControl_mem m.uP m.uM a b parent T_ab T_ba t i j,
    isControlledODESolution_nonEmptySwitch hφ.isInteractionFunction hxR hwR a b parent m.hs0
      m.hsP.le ⟨m.hℓP.1.le, m.hℓP.2⟩ (m.hS_eq ▸ m.hS.le) (m.hℓM.symm ▸ ⟨le_rfl, zero_le_one⟩)
      hTab.le hTba.le, hcons⟩

end Helpers

end Papers.arxiv_2404_09849

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Arman Adibi, H. Vincent
   Poor, Sanjeev R. Kulkarni, Aritra Mitra, George J. Pappas, "DASA: Delay-Adaptive Multi-Agent
   Stochastic Approximation", arXiv:2403.17247 (v1), https://arxiv.org/abs/2403.17247. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17247.Defs

/-!
# Lower Bound on the Number of `DASA` Server Updates

Formalizes Lemma 1 (`\label{th:lemmaAtleast}`) of Dal Fabbro et al. (`arXiv:2403.17247v1`): over
$T$ iterations with time-averaged uplink delay $\tau_{\mathrm{avg}}$, the server executes at least
$\lceil T / (8 \tau_{\mathrm{avg}} + 8) \rceil$ parameter updates.

## Main declarations

* `Papers.«arxiv-2403.17247».dasaUpdateSteps`: the finite set of iterations
  $k \in \{0, \dots, T - 1\}$ at which $\mathcal{X}_k = 1$.
* `Papers.«arxiv-2403.17247».dasaUpdateSteps_nonempty`: iteration $0$ always triggers an update, so
  at least one update occurs whenever $1 \le T$.
* `Papers.«arxiv-2403.17247».dasa_update_count_ge_tight`: sharper deterministic bound
  $\lceil T / (8 \tau_{\mathrm{avg}} + 2) \rceil \le m$ valid for all $N \ge 1$ (even or odd).
* `Papers.«arxiv-2403.17247».dasa_update_count_ge`: Lemma 1 (`\label{th:lemmaAtleast}`),
  $\lceil T / (8 \tau_{\mathrm{avg}} + 8) \rceil \le m$.

## Source correspondence

* Lemma 1 (`\label{th:lemmaAtleast}`): `Papers.«arxiv-2403.17247».dasa_update_count_ge` and
  `Papers.«arxiv-2403.17247».dasa_update_count_ge_tight`.
* Remark 1 (`\label{eq:parameters}`): proved for arbitrary $N \ge 1$ without requiring $N$ even.
-/

public section

open Filter Finset
open scoped NNReal ENNReal

namespace Papers.arxiv_2403_17247

/-- The finite set of iterations $k \in \{0, \dots, T - 1\}$ at which `DASA` performs an update
($\mathcal{X}_k = 1$). -/
noncomputable def dasaUpdateSteps {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (T : ℕ) : Finset (Fin T) :=
  Finset.univ.filter fun k : Fin T ↦
    dasaIndicator hN (dasaThreshold α N)
      (stalenessVec (dasaIterate hN g α o τ θ₀) τ k.1) = 1

@[simp]
lemma mem_dasaUpdateSteps {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) (T : ℕ) (k : Fin T) :
    k ∈ dasaUpdateSteps hN g α o τ θ₀ T ↔
      dasaIndicator hN (dasaThreshold α N)
        (stalenessVec (dasaIterate hN g α o τ θ₀) τ k.1) = 1 := by
  simp [dasaUpdateSteps]

/-- At iteration $k = 0$, every delayed iterate satisfies $t_{i,0} = -\tau_{i,0} \le 0$, so
$\boldsymbol{\theta}_{t_{i,0}} = \boldsymbol{\theta}_0$ and $\mathcal{X}_0 = 1$. -/
lemma zero_mem_dasaUpdateSteps {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ) (hα : 0 ≤ α)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) {T : ℕ} (hT : 1 ≤ T) :
    (⟨0, Nat.pos_of_ne_zero (by omega)⟩ : Fin T) ∈ dasaUpdateSteps hN g α o τ θ₀ T := by
  unfold dasaUpdateSteps
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [dasaIndicator_eq_one_iff]
  have hzero : stalenessVec (dasaIterate hN g α o τ θ₀) τ 0 = fun _ ↦ 0 := by
    ext i
    rw [stalenessVec_apply]
    have hle : ((0 : ℕ) : ℤ) - (τ i 0 : ℤ) ≤ 0 := by omega
    rw [dasaIterate_of_nonpos hN g α o τ θ₀ hle, Nat.cast_zero, dasaIterate_zero,
      sub_self, norm_zero]
  rw [hzero]
  exact dasaThreshold_nonneg hα N

lemma dasaUpdateSteps_nonempty {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ) (hα : 0 ≤ α)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) {T : ℕ} (hT : 1 ≤ T) :
    (dasaUpdateSteps hN g α o τ θ₀ T).Nonempty :=
  ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, zero_mem_dasaUpdateSteps hN g α hα o τ θ₀ hT⟩

/-- Between two consecutive update indices $a < b$ (where no index $s \in (a, b)$ is an update
step), the `DASA` parameter sequence remains constant on $\{a + 1, \dots, b\}$. -/
private lemma dasaIterate_const_between_updates {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E)
    {a b : ℕ}
    (hno : ∀ s : ℕ, a < s → s < b →
      dasaIndicator hN (dasaThreshold α N)
        (stalenessVec (dasaIterate hN g α o τ θ₀) τ s) = 0)
    {j : ℕ} (hj1 : a + 1 ≤ j) (hj2 : j ≤ b) :
    dasaIterate hN g α o τ θ₀ j = dasaIterate hN g α o τ θ₀ (a + 1 : ℕ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj1
  induction d with
  | zero => simp
  | succ d ih =>
    have hs_lt : a + 1 + d < b := by omega
    have hs_gt : a < a + 1 + d := by omega
    have hind := hno (a + 1 + d) hs_gt hs_lt
    have hdir := dasaDirection_of_indicator_eq_zero hN g α
      (dasaIterate hN g α o τ θ₀) o τ (a + 1 + d) hind
    have hsucc_eq : ((a + 1 + (d + 1) : ℕ) : ℤ) = (((a + 1 + d) + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hsucc_eq, dasaIterate_succ, hdir, smul_zero, add_zero]
    exact ih (by omega) (by omega)

/-- When `avgDelay τ T = 0`, every step $t \in \{1, \dots, T\}$ has zero delay on every agent, so
every step in $\{0, \dots, T - 1\}$ updates. -/
private lemma card_dasaUpdateSteps_of_avgDelay_eq_zero
    {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ) (hα : 0 ≤ α)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) {T : ℕ} (hT : 1 ≤ T)
    (hzero : avgDelay τ T = 0) :
    (dasaUpdateSteps hN g α o τ θ₀ T).card = T := by
  have hNT : (0 : ℝ) < (N : ℝ) * (T : ℝ) := by positivity
  rw [avgDelay_def, div_eq_zero_iff] at hzero
  have hsum0 : ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, (τ i t : ℝ) = 0 :=
    hzero.resolve_right (ne_of_gt hNT)
  have hτ0 : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin N, τ i t = 0 := by
    intro t ht i
    have houter : ∑ i : Fin N, (τ i t : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)).mp hsum0 t ht
    have hinner : (τ i t : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.cast_nonneg _)).mp
        houter i (Finset.mem_univ i)
    exact Nat.cast_eq_zero.mp hinner
  have huniv : dasaUpdateSteps hN g α o τ θ₀ T = Finset.univ := by
    ext k
    simp only [Finset.mem_univ, iff_true]
    by_cases hk0 : k.1 = 0
    · have hk_eq : k = ⟨0, Nat.pos_of_ne_zero (by omega)⟩ := Fin.ext hk0
      rw [hk_eq]
      exact zero_mem_dasaUpdateSteps hN g α hα o τ θ₀ hT
    · unfold dasaUpdateSteps
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dasaIndicator_eq_one_iff]
      have hk_mem : k.1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hst : stalenessVec (dasaIterate hN g α o τ θ₀) τ k.1 = fun _ ↦ 0 := by
        ext i
        rw [stalenessVec_apply, hτ0 k.1 hk_mem i]
        simp
      rw [hst]
      exact dasaThreshold_nonneg hα N
  rw [huniv, Finset.card_fin]

/-- Markov's inequality for step-averaged delays: at most $T / 2$ time steps $t \in \{1, \dots, T\}$
can have average delay $\frac{1}{N}\sum_{i=1}^N \tau_{i,t} \ge 2 \tau_{\mathrm{avg}}$ when
$\tau_{\mathrm{avg}} > 0$. -/
private lemma two_mul_card_highDelay_le {N T : ℕ} (hN : 1 ≤ N)
    (τ : Fin N → ℕ → ℕ) (hpos : 0 < avgDelay τ T) :
    2 * (((Finset.Icc 1 T).filter (fun t ↦
      2 * avgDelay τ T ≤ (∑ i : Fin N, (τ i t : ℝ)) / (N : ℝ))).card : ℝ) ≤ (T : ℝ) := by
  set U := (Finset.Icc 1 T).filter (fun t ↦
    2 * avgDelay τ T ≤ (∑ i : Fin N, (τ i t : ℝ)) / (N : ℝ))
  have hN_pos : (0 : ℝ) < N := by positivity
  have hsum_U : (U.card : ℝ) * (2 * avgDelay τ T * (N : ℝ)) ≤
      ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, (τ i t : ℝ) := by
    calc
      (U.card : ℝ) * (2 * avgDelay τ T * (N : ℝ))
          = ∑ _t ∈ U, (2 * avgDelay τ T * (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ U, ∑ i : Fin N, (τ i t : ℝ) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht' := (Finset.mem_filter.mp ht).2
            exact (le_div_iff₀ hN_pos).mp ht'
      _ ≤ ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, (τ i t : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have htot : ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin N, (τ i t : ℝ) =
      avgDelay τ T * ((N : ℝ) * (T : ℝ)) := by
    rw [avgDelay_def]
    have hNT_ne : (N : ℝ) * (T : ℝ) ≠ 0 := by
      have : 1 ≤ T := by
        by_contra hT0
        push Not at hT0
        interval_cases T
        simp [avgDelay_def] at hpos
      positivity
    rw [div_mul_cancel₀ _ hNT_ne]
  have hscale_pos : 0 < avgDelay τ T * (N : ℝ) := mul_pos hpos hN_pos
  have hmul : (2 * (U.card : ℝ)) * (avgDelay τ T * (N : ℝ)) ≤
      (T : ℝ) * (avgDelay τ T * (N : ℝ)) := by
    linarith
  exact le_of_mul_le_mul_right hmul hscale_pos

/-- Lemma 1 (`\label{th:lemmaAtleast}`), tight form: for any number of agents $N \ge 1$ (even or
odd) and horizon $T \ge 1$, the number of updates performed by `DASA` is at least
$\lceil T / (8 \tau_{\mathrm{avg}} + 2) \rceil$. -/
theorem dasa_update_count_ge_tight {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ) (hα : 0 ≤ α)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) {T : ℕ} (hT : 1 ≤ T) :
    Nat.ceil ((T : ℝ) / (8 * avgDelay τ T + 2)) ≤
      (dasaUpdateSteps hN g α o τ θ₀ T).card := by
  rcases eq_or_lt_of_le (avgDelay_nonneg τ T) with hzero | hpos
  · rw [card_dasaUpdateSteps_of_avgDelay_eq_zero hN g α hα o τ θ₀ hT hzero.symm, ← hzero]
    rw [Nat.ceil_le]
    have hT_nonneg : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    linarith
  · set upd := dasaUpdateSteps hN g α o τ θ₀ T
    set m := upd.card
    let iso := upd.orderIsoOfFin rfl
    let tExt : ℕ → ℕ := fun r ↦ if hr : r < m then (iso ⟨r, hr⟩).1.1 else T
    have hm_pos : 1 ≤ m := Finset.card_pos.mpr (dasaUpdateSteps_nonempty hN g α hα o τ θ₀ hT)
    have ht0 : tExt 0 = 0 := by
      have h0_mem : (⟨0, Nat.pos_of_ne_zero (by omega)⟩ : Fin T) ∈ upd :=
        zero_mem_dasaUpdateSteps hN g α hα o τ θ₀ hT
      have hle : (iso ⟨0, hm_pos⟩).1 ≤ ⟨0, Nat.pos_of_ne_zero (by omega)⟩ := by
        obtain ⟨idx, hidx⟩ := iso.surjective ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, h0_mem⟩
        have hidx0 : (⟨0, hm_pos⟩ : Fin m) ≤ idx := Fin.le_def.mpr (Nat.zero_le idx.1)
        have hmono : iso ⟨0, hm_pos⟩ ≤ iso idx := iso.monotone hidx0
        rw [hidx] at hmono
        exact hmono
      have hval0 : (iso ⟨0, hm_pos⟩).1.1 = 0 := Nat.eq_zero_of_le_zero (Fin.le_def.mp hle)
      have h0_lt : (0 : ℕ) < m := hm_pos
      simp [tExt, h0_lt, hval0]
    have htm : tExt m = T := by simp [tExt]
    have ht_mono : ∀ r : ℕ, r < m → tExt r < tExt (r + 1) := by
      intro r hr
      by_cases hr1 : r + 1 < m
      · simp only [tExt, hr, hr1, ↓reduceDIte]
        have hlt : (⟨r, hr⟩ : Fin m) < ⟨r + 1, hr1⟩ := by simp [Fin.lt_def]
        exact Fin.lt_def.mp (iso.strictMono hlt)
      · simp only [tExt, hr, hr1, ↓reduceDIte]
        exact (iso ⟨r, hr⟩).1.2
    have hno_upd : ∀ r : ℕ, r < m → ∀ s : ℕ, tExt r < s → s < tExt (r + 1) →
        dasaIndicator hN (dasaThreshold α N)
          (stalenessVec (dasaIterate hN g α o τ θ₀) τ s) = 0 := by
      intro r hr s hs1 hs2
      have hs_lt_T : s < T := by
        by_cases hr1 : r + 1 < m
        · simp only [tExt, hr1, ↓reduceDIte] at hs2
          exact lt_trans hs2 (iso ⟨r + 1, hr1⟩).1.2
        · simp only [tExt, hr1, ↓reduceDIte] at hs2
          exact hs2
      have hs_not_mem : (⟨s, hs_lt_T⟩ : Fin T) ∉ upd := by
        intro hmem
        obtain ⟨idx, hidx⟩ := iso.surjective ⟨⟨s, hs_lt_T⟩, hmem⟩
        have hidx_gt : r < idx.1 := by
          by_contra hle
          push Not at hle
          have hfin_le : idx ≤ ⟨r, hr⟩ := Fin.le_def.mpr hle
          have hval_le : (iso idx).1.1 ≤ tExt r := by
            simp only [tExt, hr, ↓reduceDIte]
            exact Fin.le_def.mp (iso.monotone hfin_le)
          rw [hidx] at hval_le
          exact not_lt.mpr hval_le hs1
        by_cases hr1 : r + 1 < m
        · have hfin_le : (⟨r + 1, hr1⟩ : Fin m) ≤ idx := Fin.le_def.mpr (by dsimp; omega)
          have hval_le : tExt (r + 1) ≤ (iso idx).1.1 := by
            simp only [tExt, hr1, ↓reduceDIte]
            exact Fin.le_def.mp (iso.monotone hfin_le)
          rw [hidx] at hval_le
          exact not_lt.mpr hval_le hs2
        · have := idx.2; omega
      unfold upd dasaUpdateSteps at hs_not_mem
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs_not_mem
      rw [dasaIndicator_def] at hs_not_mem ⊢
      split_ifs at hs_not_mem ⊢
      · exact False.elim (hs_not_mem rfl)
      · rfl
    set U := (Finset.Icc 1 T).filter (fun t ↦
      2 * avgDelay τ T ≤ (∑ i : Fin N, (τ i t : ℝ)) / (N : ℝ))
    set c := max 1 (Nat.ceil (4 * avgDelay τ T))
    have hc_le : (c : ℝ) ≤ 4 * avgDelay τ T + 1 := by
      have h1 : (1 : ℝ) ≤ 4 * avgDelay τ T + 1 := by linarith
      have h2 : (Nat.ceil (4 * avgDelay τ T) : ℝ) ≤ 4 * avgDelay τ T + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      rcases le_total 1 (Nat.ceil (4 * avgDelay τ T)) with h | h
      · simp [c, max_eq_right h, h2]
      · simp [c, max_eq_left h, h1]
    have hN_pos : (0 : ℝ) < N := by positivity
    have hquorum_maj : N < 2 * (N - dasaQuota N + 1) := by
      have := dasaQuota_le hN
      have : 2 * dasaQuota N ≤ N + 1 := by rw [dasaQuota_def]; omega
      omega
    have hinterval_bound : ∀ r ∈ Finset.range m,
        (tExt (r + 1) : ℝ) - (tExt r : ℝ) - (4 * avgDelay τ T + 1) ≤
          ((U ∩ Finset.Ioo (tExt r) (tExt (r + 1))).card : ℝ) := by
      intro r hr_mem
      have hr : r < m := Finset.mem_range.mp hr_mem
      let J := Finset.Ico c (tExt (r + 1) - tExt r)
      have hmap_sub : J.image (fun n ↦ tExt r + n) ⊆ U ∩ Finset.Ioo (tExt r) (tExt (r + 1)) := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨n, hn, rfl⟩
        simp only [J, Finset.mem_Ico] at hn
        have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn.1
        have hceil_le : 4 * avgDelay τ T ≤ (n : ℝ) :=
          Nat.ceil_le.mp ((le_max_right 1 _).trans hn.1)
        have hs_gt : tExt r < tExt r + n := by omega
        have hs_lt : tExt r + n < tExt (r + 1) := by omega
        have hs_le_T : tExt r + n ≤ T := by
          by_cases hr1 : r + 1 < m
          · simp only [tExt, hr1, ↓reduceDIte] at hs_lt
            exact le_of_lt (lt_trans hs_lt (iso ⟨r + 1, hr1⟩).1.2)
          · simp only [tExt, hr1, ↓reduceDIte] at hs_lt
            exact le_of_lt hs_lt
        refine Finset.mem_inter.mpr ⟨?_, Finset.mem_Ioo.mpr ⟨hs_gt, hs_lt⟩⟩
        simp only [U, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, hs_le_T⟩, ?_⟩
        rw [le_div_iff₀ hN_pos]
        have hno_s := hno_upd r hr (tExt r + n) hs_gt hs_lt
        rw [dasaIndicator_eq_zero_iff] at hno_s
        have hgt_card := card_gt_threshold_of_lt_median hN
          (stalenessVec (dasaIterate hN g α o τ θ₀) τ (tExt r + n)) hno_s
        set bigAgents := Finset.univ.filter (fun i : Fin N ↦
          dasaThreshold α N < stalenessVec (dasaIterate hN g α o τ θ₀) τ (tExt r + n) i)
        have hdelay_ge : ∀ i ∈ bigAgents, n ≤ τ i (tExt r + n) := by
          intro i hi
          have hst_gt := (Finset.mem_filter.mp hi).2
          by_contra hlt_n
          push Not at hlt_n
          have hsub_ge : tExt r + 1 ≤ tExt r + n - τ i (tExt r + n) := by omega
          have hsub_le : tExt r + n - τ i (tExt r + n) ≤ tExt (r + 1) := by omega
          have hcast_eq : (((tExt r + n : ℕ) : ℤ) - (τ i (tExt r + n) : ℤ)) =
              ((tExt r + n - τ i (tExt r + n) : ℕ) : ℤ) := by omega
          have hc1 := dasaIterate_const_between_updates hN g α o τ θ₀
            (hno_upd r hr) hsub_ge hsub_le
          have hc2 := dasaIterate_const_between_updates hN g α o τ θ₀
            (hno_upd r hr) (by omega) (le_of_lt hs_lt)
          have hst_zero : stalenessVec (dasaIterate hN g α o τ θ₀) τ (tExt r + n) i = 0 := by
            rw [stalenessVec_apply, hcast_eq, hc1, hc2, sub_self, norm_zero]
          linarith [dasaThreshold_nonneg hα N]
        have hsum_ge : ((bigAgents.card : ℕ) : ℝ) * (n : ℝ) ≤
            ∑ i : Fin N, (τ i (tExt r + n) : ℝ) := by
          calc
            ((bigAgents.card : ℕ) : ℝ) * (n : ℝ)
                = ∑ _i ∈ bigAgents, (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ i ∈ bigAgents, (τ i (tExt r + n) : ℝ) :=
                Finset.sum_le_sum fun i hi ↦ Nat.cast_le.mpr (hdelay_ge i hi)
            _ ≤ ∑ i : Fin N, (τ i (tExt r + n) : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ ↦ Nat.cast_nonneg _)
        have hmaj_real : (N : ℝ) ≤ 2 * ((N - dasaQuota N + 1 : ℕ) : ℝ) := by
          exact_mod_cast le_of_lt hquorum_maj
        have hcard_real : ((N - dasaQuota N + 1 : ℕ) : ℝ) ≤ (bigAgents.card : ℝ) :=
          Nat.cast_le.mpr hgt_card
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hcard_J : (tExt (r + 1) : ℝ) - (tExt r : ℝ) - (c : ℝ) ≤ (J.card : ℝ) := by
        simp only [J, Nat.card_Ico]
        by_cases hle_c : c ≤ tExt (r + 1) - tExt r
        · have hsub_eq : ((tExt (r + 1) - tExt r - c : ℕ) : ℝ) =
              (tExt (r + 1) : ℝ) - (tExt r : ℝ) - (c : ℝ) := by
            have hle_t : tExt r ≤ tExt (r + 1) := le_of_lt (ht_mono r hr)
            rw [Nat.cast_sub hle_c, Nat.cast_sub hle_t]
          linarith
        · push Not at hle_c
          have hle_t : tExt r ≤ tExt (r + 1) := le_of_lt (ht_mono r hr)
          have hdiff_lt : (tExt (r + 1) : ℝ) - (tExt r : ℝ) < (c : ℝ) := by
            have : ((tExt (r + 1) - tExt r : ℕ) : ℝ) < (c : ℝ) := Nat.cast_lt.mpr hle_c
            rw [Nat.cast_sub hle_t] at this
            exact this
          have hzero_nat : tExt (r + 1) - tExt r - c = 0 := Nat.sub_eq_zero_of_le (le_of_lt hle_c)
          rw [hzero_nat]
          simp only [Nat.cast_zero]
          linarith
      have himg_card : (J.card : ℝ) ≤ ((U ∩ Finset.Ioo (tExt r) (tExt (r + 1))).card : ℝ) := by
        have h1 : J.card = (J.image (fun n ↦ tExt r + n)).card :=
          (Finset.card_image_of_injective _ (fun a b hab ↦ Nat.add_left_cancel hab)).symm
        rw [h1]
        exact Nat.cast_le.mpr (Finset.card_le_card hmap_sub)
      linarith
    have hdisj : (Finset.range m : Set ℕ).PairwiseDisjoint
        (fun r ↦ U ∩ Finset.Ioo (tExt r) (tExt (r + 1))) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      have h1 := Finset.mem_Ioo.mp (Finset.mem_inter.mp hs1).2
      have h2 := Finset.mem_Ioo.mp (Finset.mem_inter.mp hs2).2
      have hmono_le : ∀ a b : ℕ, a ≤ b → tExt a ≤ tExt b := by
        intro a b hab
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
        induction d with
        | zero => simp
        | succ d ih =>
          by_cases had : a + d < m
          · exact le_trans (ih (by omega)) (le_of_lt (ht_mono (a + d) had))
          · have h1' : tExt (a + d) = T := by simp [tExt, had]
            have h2' : tExt (a + (d + 1)) = T := by
              have : ¬ (a + (d + 1) < m) := by omega
              simp [tExt, this]
            rw [h2', ← h1']
            exact ih (by omega)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hmono_le (r₁ + 1) r₂ (by omega)
        omega
      · have := hmono_le (r₂ + 1) r₁ (by omega)
        omega
    have hunion_sub :
        (Finset.range m).biUnion (fun r ↦ U ∩ Finset.Ioo (tExt r) (tExt (r + 1))) ⊆ U :=
      Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left
    have hsum_U_ge : (T : ℝ) - (m : ℝ) * (4 * avgDelay τ T + 1) ≤ (U.card : ℝ) := by
      have htele : ∑ r ∈ Finset.range m, ((tExt (r + 1) : ℝ) - (tExt r : ℝ)) = (T : ℝ) := by
        rw [Finset.sum_range_sub (fun r ↦ (tExt r : ℝ)) m, htm, ht0, Nat.cast_zero, sub_zero]
      have hsum_rhs : ∑ r ∈ Finset.range m,
          ((tExt (r + 1) : ℝ) - (tExt r : ℝ) - (4 * avgDelay τ T + 1)) =
          (T : ℝ) - (m : ℝ) * (4 * avgDelay τ T + 1) := by
        rw [Finset.sum_sub_distrib, htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hbi_card : (((Finset.range m).biUnion
          (fun r ↦ U ∩ Finset.Ioo (tExt r) (tExt (r + 1)))).card : ℝ) =
          ∑ r ∈ Finset.range m, ((U ∩ Finset.Ioo (tExt r) (tExt (r + 1))).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion hdisj
      have hle_U : (((Finset.range m).biUnion
          (fun r ↦ U ∩ Finset.Ioo (tExt r) (tExt (r + 1)))).card : ℝ) ≤ (U.card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hunion_sub)
      linarith [Finset.sum_le_sum hinterval_bound]
    have hU_le : 2 * (U.card : ℝ) ≤ (T : ℝ) := two_mul_card_highDelay_le hN τ hpos
    have hden_pos : 0 < 8 * avgDelay τ T + 2 := by linarith
    rw [Nat.ceil_le, div_le_iff₀ hden_pos]
    linarith

/-- Lemma 1 (`\label{th:lemmaAtleast}`): over $T \ge 1$ iterations, `DASA` performs at least
$\lceil T / (8 \tau_{\mathrm{avg}} + 8) \rceil$ parameter updates. -/
theorem dasa_update_count_ge {E 𝒪 : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : E → 𝒪 → E) (α : ℝ) (hα : 0 ≤ α)
    (o : Fin N → ℤ → 𝒪) (τ : Fin N → ℕ → ℕ) (θ₀ : E) {T : ℕ} (hT : 1 ≤ T) :
    Nat.ceil ((T : ℝ) / (8 * avgDelay τ T + 8)) ≤
      (dasaUpdateSteps hN g α o τ θ₀ T).card := by
  refine le_trans (Nat.ceil_mono ?_) (dasa_update_count_ge_tight hN g α hα o τ θ₀ hT)
  have hτ : 0 ≤ avgDelay τ T := avgDelay_nonneg τ T
  have hT_nonneg : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  exact div_le_div_of_nonneg_left hT_nonneg (by linarith) (by linarith)

end Papers.arxiv_2403_17247

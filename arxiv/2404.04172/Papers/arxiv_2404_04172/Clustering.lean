module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04172.ClusterMaster

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# High-Temperature Power-Law Clustering and Unconditional Thermal Area Law

This module proves Theorem 2 (high-temperature power-law clustering of bipartite correlations for
long-range $k$-local quantum spin systems, Supplementary Material Section III `sec3`) and the
resulting unconditional thermal area law for $\alpha > D$ from Kim–Kuwahara–Saito (*Thermal Area
Law in Long-Range Interacting Systems*, `arXiv:2404.04172v3`, PRL 134, 020402 (2025)), using only
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.04172».clustering_highTemp_one_add`, `clustering_highTemp`,
  `re_corFun_clustering_highTemp`, `clustering_highTemp_SM`: Theorem 2 (`theor2`) at
  $\beta \le 1 / (8 u g k)$ and SM `main_thm_1` at $\beta < W_0(1/(2 e^2)) / (2 g (2^\alpha u) k)$.
- `Papers.«arxiv-2404.04172».clusteringConstOfParams`, `clustering_highTemp_sharp`,
  `clustering_highTemp_exact`, `clustering_highTemp_lambertW_exact`: Theorem 2 with explicit
  prefactor and exact exponent `(|X| + |Y|) / k` in the sharp threshold regimes
  `β < 1 / (2 (1 + u e) g k)`, `β < min (1 / (2 (1 + e) g k)) (1 / (2 u e g))`, and
  `β < W(1 / (u e)) / (2 g k)` whenever `(1 + e) * exp (-1 - (1 + e)⁻¹) < u` (`≈ 1.0453 < u`).
- `Papers.«arxiv-2404.04172».clustering_highTemp_lambertW`: unconditional full-interval
  extended Lambert-$W$ clustering across all `u ≥ 1` with explicit prefactor and exponent
  `(1 + 2 β g k) (|X| + |Y|) / k` (covering the narrow corner
  `1 ≤ u ≤ (1 + e) * exp (-1 - (1 + e)⁻¹)`, `1 / (2 (1 + e) g k) ≤ β < W(1 / (u e)) / (2 g k)`).
- `Papers.«arxiv-2404.04172».unconditionalThermalAreaLaw`: unconditional thermal area law for
  $\alpha > D$ and $0 < \beta \le 1 / (8 u_\infty g k)$.

## Source correspondence

`Thermal_area_main.tex` (`v3`):
- Theorem 2 (`theor2` in main text; `main_thm_1` in SM Section `sec3`):
  `clustering_highTemp_one_add`, `clustering_highTemp`, `re_corFun_clustering_highTemp`,
  `clustering_highTemp_SM`, `clustering_highTemp_sharp`, `clustering_highTemp_exact`,
  `clustering_highTemp_lambertW_exact`, `clustering_highTemp_lambertW`.
- Unconditional thermal area law corollary (main text & SM Section II `supp_main_thm`):
  `unconditionalThermalAreaLaw`.

Note: `clustering_master_of_params` and `clustering_highTemp` retain the exact `exp(2βg|X|)`
complement support factor from `re_trace_exp_liftPlus_sdiff_le` (corresponding to
`decomp_cl_and_cl-co` in SM Section `sec3`) and cancel `s'!` cleanly via
`sum_connectedTuples_prod_norm_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

open Matrix TauCeti.QuantumSpin
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Section 2: Theorem 2 (`clustering_highTemp`) and Unconditional Thermal Area Law -/

section Theorem2AndAreaLaw

private lemma corFun_eq_zero_of_isKLocal_zero {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} (hk : IsKLocal Φ 0) (β : ℝ)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
      (inclusion hX OX) (inclusion hY OY) = 0 := by
  rw [clusterExpansion_corFun_eq hX hY hk β OX OY]
  simp [connectedTuples_eq_empty_of_k_zero hXY]

private lemma corFun_eq_zero_of_empty {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hk : IsKLocal Φ k)
    (hEmpty : X = ∅ ∨ Y = ∅) (β : ℝ)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
      (inclusion hX OX) (inclusion hY OY) = 0 := by
  rw [clusterExpansion_corFun_eq hX hY hk β OX OY]
  simp [connectedTuples_eq_empty_of_empty hXY hEmpty]

private lemma inv_one_add_setDist_le_inv_setDist {D : ℕ} {X Y : Finset (Site D)}
    (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : Disjoint X Y) {α : ℝ} (hα : 0 ≤ α) :
    (1 + (setDist X Y : ℝ)) ^ (-α) ≤ (setDist X Y : ℝ) ^ (-α) := by
  have hd_pos : (0 : ℝ) < setDist X Y := by exact_mod_cast setDist_pos_of_disjoint hX hY hXY
  rw [Real.rpow_neg (by positivity), Real.rpow_neg hd_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hd_pos α) (Real.rpow_le_rpow hd_pos.le (by linarith) hα)

/-- Uniform `(1 + d_{X,Y})^{-α}` form of Theorem 2 (`theor2`, `main_thm_1` in
`Thermal_area_main.tex`)
at the temperature threshold `0 ≤ β ≤ 1 / (8 * u * g * k)`. -/
theorem clustering_highTemp_one_add {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hk : IsKLocal Φ k)
    {g α β : ℝ} (hg : 0 ≤ g) (hα : (D : ℝ) < α) (hβ₀ : 0 ≤ β)
    (hβ_le : β ≤ 1 / (8 * maxSiteDecaySum Λ α * g * (k : ℝ)))
    (hDecay : HasPowerLawDecay Φ Λ g α)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
        (inclusion hX OX) (inclusion hY OY)‖ ≤
      clusteringConst α * ‖OX‖ * ‖OY‖ *
        ((X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) /
          (1 + (setDist X Y : ℝ)) ^ α) := by
  have hC_nn := clusteringConst_nonneg α
  by_cases hk0 : k = 0
  · subst hk0
    rw [corFun_eq_zero_of_isKLocal_zero hX hY hXY hk β OX OY, norm_zero]
    positivity
  by_cases hg0 : g = 0
  · rw [hg0, mul_zero, zero_mul, div_zero] at hβ_le
    have hβz : β = 0 := le_antisymm hβ_le hβ₀
    subst hβz
    rw [corFun_gibbsDensity_zero_of_disjoint hX hY hXY (Φ.isHermitian_localHamiltonian Λ),
      norm_zero]
    positivity
  by_cases hEmpty : X = ∅ ∨ Y = ∅
  · rw [corFun_eq_zero_of_empty hX hY hXY hk hEmpty β OX OY, norm_zero]
    positivity
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hg_pos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr (not_or.mp hEmpty).1
  have hΛne : Λ.Nonempty := ⟨hXne.choose, hX hXne.choose_spec⟩
  have hu_ge1 : 1 ≤ maxSiteDecaySum Λ α := one_le_maxSiteDecaySum α hΛne
  have hu_pos : 0 < maxSiteDecaySum Λ α := zero_lt_one.trans_le hu_ge1
  let x : ℝ := 2 * β * g * (k : ℝ)
  have hx_le_u : x ≤ 1 / (4 * maxSiteDecaySum Λ α) := by
    have h1 := mul_le_mul_of_nonneg_right hβ_le (by positivity : 0 ≤ 2 * g * (k : ℝ))
    have h1eq : (1 / (8 * maxSiteDecaySum Λ α * g * (k : ℝ))) * (2 * g * (k : ℝ)) =
        1 / (4 * maxSiteDecaySum Λ α) := by
      field_simp [hu_pos.ne', hg_pos.ne', hk_pos_r.ne']; ring
    exact (le_of_eq (by dsimp [x]; ring)).trans (h1.trans_eq h1eq)
  have hx_le : x ≤ 1 / 4 := hx_le_u.trans (one_div_le_one_div_of_le zero_lt_four (by linarith))
  let η : ℝ := 1 - x
  have hη_ge : 3 / 4 ≤ η := by dsimp [η]; linarith
  have hη_pos : 0 < η := by linarith
  have hsum_eq : 2 * β * g * (k : ℝ) + η = 1 := by dsimp [x, η]; ring
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  let q : ℝ := 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η
  have hq_le : q ≤ Real.exp 1 / 3 := by
    dsimp [q]
    rw [hsum_eq]
    calc x * Real.exp 1 / η
        ≤ ((1 / 4 : ℝ) * Real.exp 1) / (3 / 4) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hx_le (Real.exp_pos _).le)
            (by norm_num) hη_ge
      _ = Real.exp 1 / 3 := by ring
  have hq_lt : q < 1 := hq_le.trans_lt (by linarith)
  let r : ℝ := 2 * β * g * maxSiteDecaySum Λ α * Real.exp (2 * β * g * (k : ℝ) + η)
  have hr_le : r ≤ Real.exp 1 / 4 := by
    dsimp [r]
    rw [hsum_eq]
    have h2bgu : 2 * β * g * maxSiteDecaySum Λ α ≤ 1 / 4 := by
      have h1 := mul_le_mul_of_nonneg_right hβ_le
        (by positivity : 0 ≤ 2 * g * maxSiteDecaySum Λ α)
      have h1eq : (1 / (8 * maxSiteDecaySum Λ α * g * (k : ℝ))) *
          (2 * g * maxSiteDecaySum Λ α) = 1 / (4 * (k : ℝ)) := by
        field_simp [hu_pos.ne', hg_pos.ne', hk_pos_r.ne']; ring
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      exact (le_of_eq (by ring)).trans (h1.trans (h1eq.le.trans
        (one_div_le_one_div_of_le zero_lt_four (by linarith))))
    calc 2 * β * g * maxSiteDecaySum Λ α * Real.exp 1
        ≤ (1 / 4) * Real.exp 1 := mul_le_mul_of_nonneg_right h2bgu (Real.exp_pos _).le
      _ = Real.exp 1 / 4 := by ring
  have hr_lt : r < 1 := hr_le.trans_lt (by linarith)
  have hmast := clustering_master_of_params hX hY hXY hk hk_pos hg hα hβ₀ hη_pos hDecay
    hq_lt hr_lt OX OY
  have h1q_inv : (1 - q)⁻¹ ≤ (1 - Real.exp 1 / 3)⁻¹ :=
    inv_anti₀ (by linarith) (by linarith)
  have hser_le : seriesUpperBound α r ≤ seriesUpperBound α (Real.exp 1 / 4) :=
    seriesUpperBound_mono_right (by positivity) hr_le (by linarith)
  have hC_le : 2 * (1 - q)⁻¹ * seriesUpperBound α r ≤ clusteringConst α := by
    rw [clusteringConst_def]
    have hser_nn := seriesUpperBound_nonneg (α := α) (r := r) (by positivity) hr_lt
    have h1q_nn : 0 ≤ (1 - q)⁻¹ := (inv_nonneg.mpr (sub_pos.mpr hq_lt).le)
    have h3_nn : 0 ≤ 2 * (1 - Real.exp 1 / 3)⁻¹ := by
      have h3_pos : 0 < 1 - Real.exp 1 / 3 := by linarith
      positivity
    gcongr
  have hC_le' : (2 * (1 - q)⁻¹ * seriesUpperBound α r) * ‖OX‖ * ‖OY‖ *
      ((X.card : ℝ) * (Y.card : ℝ) *
        Real.exp ((2 * β * g * (k : ℝ) + η) * ((X.card + Y.card : ℕ) : ℝ) / (k : ℝ)) /
        (1 + (setDist X Y : ℝ)) ^ α) ≤
      clusteringConst α * ‖OX‖ * ‖OY‖ *
        ((X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) /
          (1 + (setDist X Y : ℝ)) ^ α) := by
    rw [hsum_eq, Nat.cast_add, one_mul]
    gcongr
  exact hmast.trans hC_le'

/-- **Theorem 2** (`theor2`, `main_thm_1` in `Thermal_area_main.tex`):
uniform power-law clustering of bipartite Gibbs correlations for `0 ≤ β ≤ 1 / (8 * u * g * k)`,
with an explicit `O(1)` constant `clusteringConst α` depending only on `α`. -/
theorem clustering_highTemp {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hk : IsKLocal Φ k)
    {g α β : ℝ} (hg : 0 ≤ g) (hα : (D : ℝ) < α) (hβ₀ : 0 ≤ β)
    (hβ_le : β ≤ 1 / (8 * maxSiteDecaySum Λ α * g * (k : ℝ)))
    (hDecay : HasPowerLawDecay Φ Λ g α)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
        (inclusion hX OX) (inclusion hY OY)‖ ≤
      clusteringConst α * ‖OX‖ * ‖OY‖ *
        ((X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) /
          (setDist X Y : ℝ) ^ α) := by
  have hC_nn := clusteringConst_nonneg α
  by_cases hEmpty : X = ∅ ∨ Y = ∅
  · rw [corFun_eq_zero_of_empty hX hY hXY hk hEmpty β OX OY, norm_zero]
    positivity
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr (not_or.mp hEmpty).1
  have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr (not_or.mp hEmpty).2
  have hα_nn : 0 ≤ α := (Nat.cast_nonneg D).trans hα.le
  have h1 := clustering_highTemp_one_add hX hY hXY hk hg hα hβ₀ hβ_le hDecay OX OY
  refine h1.trans ?_
  have hd_pos : (0 : ℝ) < setDist X Y := by
    exact_mod_cast setDist_pos_of_disjoint hXne hYne hXY
  have hpow_le : (setDist X Y : ℝ) ^ α ≤ (1 + (setDist X Y : ℝ)) ^ α :=
    Real.rpow_le_rpow hd_pos.le (by linarith) hα_nn
  gcongr

/-- Real-part version of `clustering_highTemp` for Hermitian or general observables. -/
theorem re_corFun_clustering_highTemp {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hk : IsKLocal Φ k)
    {g α β : ℝ} (hg : 0 ≤ g) (hα : (D : ℝ) < α) (hβ₀ : 0 ≤ β)
    (hβ_le : β ≤ 1 / (8 * maxSiteDecaySum Λ α * g * (k : ℝ)))
    (hDecay : HasPowerLawDecay Φ Λ g α)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    Complex.re (corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
        (inclusion hX OX) (inclusion hY OY)) ≤
      clusteringConst α * ‖OX‖ * ‖OY‖ *
        ((X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) /
          (setDist X Y : ℝ) ^ α) :=
  ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans
    (clustering_highTemp hX hY hXY hk hg hα hβ₀ hβ_le hDecay OX OY)

/-- Explicit $\mathcal{O}(1)$ clustering prefactor for parameters `(α, β, g, k, u, η)` matching
`clustering_master_of_params`. For `u = maxSiteDecaySum Λ α ≤ latticeOneAddInvPowSum D α`,
this is monotonically bounded by the `Λ`-independent constant at `u = latticeOneAddInvPowSum D α`.
-/
def clusteringConstOfParams (α β g : ℝ) (k : ℕ) (u η : ℝ) : ℝ :=
  2 * (1 - 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η)⁻¹ *
    seriesUpperBound α (2 * β * g * u * Real.exp (2 * β * g * (k : ℝ) + η))

theorem clusteringConstOfParams_def (α β g : ℝ) (k : ℕ) (u η : ℝ) :
    clusteringConstOfParams α β g k u η =
      2 * (1 - 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η)⁻¹ *
        seriesUpperBound α (2 * β * g * u * Real.exp (2 * β * g * (k : ℝ) + η)) := by rfl

theorem clusteringConstOfParams_nonneg {α β g : ℝ} {k : ℕ} {u η : ℝ}
    (hβ₀ : 0 ≤ β) (hg : 0 ≤ g) (hu : 0 ≤ u)
    (hq : 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η < 1)
    (hr : 2 * β * g * u * Real.exp (2 * β * g * (k : ℝ) + η) < 1) :
    0 ≤ clusteringConstOfParams α β g k u η := by
  rw [clusteringConstOfParams_def]
  have h1q : 0 ≤ (1 - 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η)⁻¹ :=
    inv_nonneg.mpr (sub_pos.mpr hq).le
  have hser := seriesUpperBound_nonneg (α := α) (by positivity) hr
  positivity

theorem clusteringConstOfParams_mono_u {α β g : ℝ} {k : ℕ} {u₁ u₂ η : ℝ}
    (hβ₀ : 0 ≤ β) (hg : 0 ≤ g) (hu₁ : 0 ≤ u₁) (hu₁₂ : u₁ ≤ u₂)
    (hq : 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η < 1)
    (hr₂ : 2 * β * g * u₂ * Real.exp (2 * β * g * (k : ℝ) + η) < 1) :
    clusteringConstOfParams α β g k u₁ η ≤ clusteringConstOfParams α β g k u₂ η := by
  rw [clusteringConstOfParams_def, clusteringConstOfParams_def]
  have h1q : 0 ≤ (1 - 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η)⁻¹ :=
    inv_nonneg.mpr (sub_pos.mpr hq).le
  have hser := seriesUpperBound_mono_right (α := α) (by positivity)
    (by gcongr : 2 * β * g * u₁ * Real.exp (2 * β * g * (k : ℝ) + η) ≤
      2 * β * g * u₂ * Real.exp (2 * β * g * (k : ℝ) + η)) hr₂
  gcongr

/-- **Supplementary Material Theorem `main_thm_1`** (`Thermal_area_main.tex:797–808`):
power-law clustering with explicit `Λ`-independent constant `clusteringConst α` and exact
exponent `(|X| + |Y|) / k` for `0 ≤ β < W₀(1 / (2 e²)) / (2 g (2^α u) k)` (strictly covered by
`clustering_highTemp` since `W₀(1 / (2 e²)) < 1 / 4`). -/
theorem clustering_highTemp_SM {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hk : IsKLocal Φ k)
    {g α β : ℝ} (hg : 0 ≤ g) (hα : (D : ℝ) < α) (hβ₀ : 0 ≤ β)
    (hβ_lt : β < Real.lambertW (1 / (2 * Real.exp 1 ^ 2)) /
      (2 * g * ((2 : ℝ) ^ α * maxSiteDecaySum Λ α) * (k : ℝ)))
    (hDecay : HasPowerLawDecay Φ Λ g α)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
        (inclusion hX OX) (inclusion hY OY)‖ ≤
      clusteringConst α * ‖OX‖ * ‖OY‖ *
        ((X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) /
          (setDist X Y : ℝ) ^ α) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hβ_lt; linarith
  have hg0 : g ≠ 0 := by rintro rfl; simp at hβ_lt; linarith
  have hΛ : Λ.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [hne, maxSiteDecaySum_def] at hβ_lt
    linarith
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
  have hg_pos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
  have hu_pos : 0 < maxSiteDecaySum Λ α := zero_lt_one.trans_le (one_le_maxSiteDecaySum α hΛ)
  have hα_nn : 0 ≤ α := (Nat.cast_nonneg D).trans hα.le
  have h2α : (1 : ℝ) ≤ (2 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα_nn
  have hw_lt : Real.lambertW (1 / (2 * Real.exp 1 ^ 2)) < 1 / 4 := by
    have harg_ge : -Real.exp (-1) ≤ 1 / (2 * Real.exp 1 ^ 2) :=
      (neg_nonpos.mpr (Real.exp_pos _).le).trans (by positivity)
    have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hmul_lt : 1 / (2 * Real.exp 1 ^ 2) < (1 / 4 : ℝ) * Real.exp (1 / 4) := by
      have h8 : (8 : ℝ) < 2 * Real.exp 1 ^ 2 := by nlinarith
      have h18 : 1 / (2 * Real.exp 1 ^ 2) < 1 / 8 :=
        one_div_lt_one_div_of_lt (by positivity) h8
      have hexp : (1 : ℝ) ≤ Real.exp (1 / 4) := Real.one_le_exp (by positivity)
      linarith
    rw [← Real.lambertW_mul_exp harg_ge] at hmul_lt
    by_contra hle
    push Not at hle
    exact hmul_lt.not_ge (mul_le_mul hle (Real.exp_le_exp.mpr hle) (by positivity) (by positivity))
  have hβ_le : β ≤ 1 / (8 * maxSiteDecaySum Λ α * g * (k : ℝ)) := by
    refine hβ_lt.le.trans ?_
    have h1 : Real.lambertW (1 / (2 * Real.exp 1 ^ 2)) /
        (2 * g * ((2 : ℝ) ^ α * maxSiteDecaySum Λ α) * (k : ℝ)) ≤
        (1 / 4) / (2 * g * (1 * maxSiteDecaySum Λ α) * (k : ℝ)) := by
      gcongr
    refine h1.trans_eq ?_
    ring
  exact clustering_highTemp hX hY hXY hk hg hα hβ₀ hβ_le hDecay OX OY

private lemma clustering_exact_of_lt {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ}
    (hk : IsKLocal Φ k) (hk_pos : 1 ≤ k) {g α β : ℝ} (hg : 0 ≤ g) (hα : (D : ℝ) < α)
    (hβ₀ : 0 ≤ β)
    (hx_lt_e : 2 * β * g * (k : ℝ) < 1 / (1 + Real.exp 1))
    (hr_lt_e : 2 * β * g * maxSiteDecaySum Λ α * Real.exp 1 < 1)
    (hDecay : HasPowerLawDecay Φ Λ g α)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
        (inclusion hX OX) (inclusion hY OY)‖ ≤
      clusteringConstOfParams α β g k (maxSiteDecaySum Λ α) (1 - 2 * β * g * (k : ℝ)) *
        ‖OX‖ * ‖OY‖ *
        ((X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) /
          (setDist X Y : ℝ) ^ α) := by
  let x : ℝ := 2 * β * g * (k : ℝ)
  have hx_lt_one : x < 1 :=
    hx_lt_e.trans ((div_lt_one (by positivity)).mpr (by linarith [Real.exp_pos 1]))
  let η : ℝ := 1 - x
  have hη_pos : 0 < η := sub_pos.mpr hx_lt_one
  have hsum_eq : 2 * β * g * (k : ℝ) + η = 1 := by dsimp [x, η]; ring
  let q : ℝ := 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η
  have hq_lt : q < 1 := by
    dsimp [q]; rw [hsum_eq, div_lt_one hη_pos]
    have hmul := mul_lt_mul_of_pos_right hx_lt_e (by positivity : 0 < 1 + Real.exp 1)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    dsimp [η]; linarith
  let r : ℝ := 2 * β * g * maxSiteDecaySum Λ α * Real.exp (2 * β * g * (k : ℝ) + η)
  have hu_nn : 0 ≤ maxSiteDecaySum Λ α := Λ.eq_empty_or_nonempty.elim
    (fun h ↦ by simp [h, maxSiteDecaySum_def])
    (fun h ↦ zero_le_one.trans (one_le_maxSiteDecaySum α h))
  have hr_lt : r < 1 := by dsimp [r]; rwa [hsum_eq]
  have hC_nn : 0 ≤ clusteringConstOfParams α β g k (maxSiteDecaySum Λ α) η :=
    clusteringConstOfParams_nonneg hβ₀ hg hu_nn hq_lt hr_lt
  by_cases hEmpty : X = ∅ ∨ Y = ∅
  · rw [corFun_eq_zero_of_empty hX hY hXY hk hEmpty β OX OY, norm_zero]
    positivity
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr (not_or.mp hEmpty).1
  have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr (not_or.mp hEmpty).2
  have hd_pos : (0 : ℝ) < setDist X Y := by
    exact_mod_cast setDist_pos_of_disjoint hXne hYne hXY
  have hpow_le : (setDist X Y : ℝ) ^ α ≤ (1 + (setDist X Y : ℝ)) ^ α :=
    Real.rpow_le_rpow hd_pos.le (by linarith) ((Nat.cast_nonneg D).trans hα.le)
  have hmast := clustering_master_of_params hX hY hXY hk hk_pos hg hα hβ₀ hη_pos hDecay
    hq_lt hr_lt OX OY
  have hCeq : 2 * (1 - 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + η) / η)⁻¹ *
      seriesUpperBound α
        (2 * β * g * maxSiteDecaySum Λ α * Real.exp (2 * β * g * (k : ℝ) + η)) =
      clusteringConstOfParams α β g k (maxSiteDecaySum Λ α) η := rfl
  rw [hCeq, hsum_eq, Nat.cast_add, one_mul] at hmast
  exact hmast.trans (by gcongr)

/-- Sharp high-temperature power-law clustering in the extended threshold regime
`0 ≤ β < 1 / (2 * (1 + u * e) * g * k)` with explicit prefactor `clusteringConstOfParams`
and exact exponent `exp ((|X| + |Y|) / k)`. -/
theorem clustering_highTemp_sharp {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hk : IsKLocal Φ k)
    {g α β : ℝ} (hg : 0 ≤ g) (hα : (D : ℝ) < α) (hβ₀ : 0 ≤ β)
    (hβ_lt : β < 1 / (2 * (1 + maxSiteDecaySum Λ α * Real.exp 1) * g * (k : ℝ)))
    (hDecay : HasPowerLawDecay Φ Λ g α)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
        (inclusion hX OX) (inclusion hY OY)‖ ≤
      clusteringConstOfParams α β g k (maxSiteDecaySum Λ α) (1 - 2 * β * g * (k : ℝ)) *
        ‖OX‖ * ‖OY‖ *
        ((X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) /
          (setDist X Y : ℝ) ^ α) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hβ_lt; linarith
  have hg0 : g ≠ 0 := by rintro rfl; simp at hβ_lt; linarith
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hg_pos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
  by_cases hΛ : Λ.Nonempty
  · have hu_ge1 : 1 ≤ maxSiteDecaySum Λ α := one_le_maxSiteDecaySum α hΛ
    let u := maxSiteDecaySum Λ α
    have hx_lt_ue : 2 * β * g * (k : ℝ) < 1 / (1 + u * Real.exp 1) := by
      have h1 := mul_lt_mul_of_pos_right hβ_lt (by positivity : 0 < 2 * g * (k : ℝ))
      have h1eq : (1 / (2 * (1 + u * Real.exp 1) * g * (k : ℝ))) * (2 * g * (k : ℝ)) =
          1 / (1 + u * Real.exp 1) := by
        field_simp [show 1 + u * Real.exp 1 ≠ 0 by positivity, hg_pos.ne', hk_pos_r.ne']
      exact (le_of_eq (by ring)).trans_lt (h1.trans_eq h1eq)
    have hue_ge : 1 + Real.exp 1 ≤ 1 + u * Real.exp 1 := by
      gcongr; exact le_mul_of_one_le_left (Real.exp_pos _).le hu_ge1
    have hx_lt_e : 2 * β * g * (k : ℝ) < 1 / (1 + Real.exp 1) :=
      hx_lt_ue.trans_le (one_div_le_one_div_of_le (by positivity) hue_ge)
    have hr_lt_e : 2 * β * g * u * Real.exp 1 < 1 := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      have h2bgu : 2 * β * g * u ≤ u * (2 * β * g * (k : ℝ)) := by
        calc 2 * β * g * u = (2 * β * g * 1) * u := by ring
          _ ≤ (2 * β * g * (k : ℝ)) * u := by gcongr
          _ = u * (2 * β * g * (k : ℝ)) := by ring
      calc 2 * β * g * u * Real.exp 1
          ≤ (u * Real.exp 1) * (2 * β * g * (k : ℝ)) :=
            (mul_le_mul_of_nonneg_right h2bgu (Real.exp_pos _).le).trans_eq (by ring)
        _ < (u * Real.exp 1) * (1 / (1 + u * Real.exp 1)) :=
            mul_lt_mul_of_pos_left hx_lt_ue (mul_pos (by linarith) (Real.exp_pos _))
        _ = (u * Real.exp 1) / (1 + u * Real.exp 1) := by ring
        _ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact clustering_exact_of_lt hX hY hXY hk hk_pos hg hα hβ₀ hx_lt_e hr_lt_e hDecay OX OY
  · rw [Finset.not_nonempty_iff_eq_empty] at hΛ
    subst hΛ
    have hXe : X = ∅ := Finset.subset_empty.mp hX
    rw [corFun_eq_zero_of_empty hX hY hXY hk (Or.inl hXe) β OX OY, norm_zero]
    simp [clusteringConstOfParams_def, seriesUpperBound_def, maxSiteDecaySum_def]

/-- Sharp high-temperature power-law clustering across all finite `Λ` with explicit prefactor
`clusteringConstOfParams` and exact exponent `exp ((|X| + |Y|) / k)` on the tight
exact-exponent threshold `0 ≤ β < min (1 / (2 * (1 + e) * g * k)) (1 / (2 * u * e * g))`. -/
theorem clustering_highTemp_exact {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hk : IsKLocal Φ k)
    {g α β : ℝ} (hg : 0 ≤ g) (hα : (D : ℝ) < α) (hβ₀ : 0 ≤ β)
    (hβ_lt : β < min (1 / (2 * (1 + Real.exp 1) * g * (k : ℝ)))
      (1 / (2 * maxSiteDecaySum Λ α * Real.exp 1 * g)))
    (hDecay : HasPowerLawDecay Φ Λ g α)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
        (inclusion hX OX) (inclusion hY OY)‖ ≤
      clusteringConstOfParams α β g k (maxSiteDecaySum Λ α) (1 - 2 * β * g * (k : ℝ)) *
        ‖OX‖ * ‖OY‖ *
        ((X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) /
          (setDist X Y : ℝ) ^ α) := by
  rw [lt_min_iff] at hβ_lt
  obtain ⟨hβ_q, hβ_r⟩ := hβ_lt
  have hk0 : k ≠ 0 := by rintro rfl; simp at hβ_q; linarith
  have hg0 : g ≠ 0 := by rintro rfl; simp at hβ_q; linarith
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hg_pos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
  have hu_pos : 0 < maxSiteDecaySum Λ α := by
    refine lt_of_le_of_ne (Λ.eq_empty_or_nonempty.elim
      (fun h ↦ by simp [h, maxSiteDecaySum_def])
      (fun h ↦ zero_le_one.trans (one_le_maxSiteDecaySum α h))) (fun h0 ↦ ?_)
    rw [← h0] at hβ_r
    simp at hβ_r
    linarith
  have hx_lt_e : 2 * β * g * (k : ℝ) < 1 / (1 + Real.exp 1) := by
    have h1 := mul_lt_mul_of_pos_right hβ_q (by positivity : 0 < 2 * g * (k : ℝ))
    have h1eq : (1 / (2 * (1 + Real.exp 1) * g * (k : ℝ))) * (2 * g * (k : ℝ)) =
        1 / (1 + Real.exp 1) := by
      field_simp [show 1 + Real.exp 1 ≠ 0 by positivity, hg_pos.ne', hk_pos_r.ne']
    exact (le_of_eq (by ring)).trans_lt (h1.trans_eq h1eq)
  have hr_lt_e : 2 * β * g * maxSiteDecaySum Λ α * Real.exp 1 < 1 := by
    have h1 := mul_lt_mul_of_pos_right hβ_r
      (by positivity : 0 < 2 * maxSiteDecaySum Λ α * Real.exp 1 * g)
    rw [one_div_mul_cancel (by positivity)] at h1
    exact (le_of_eq (by ring)).trans_lt h1
  exact clustering_exact_of_lt hX hY hXY hk hk_pos hg hα hβ₀ hx_lt_e hr_lt_e hDecay OX OY

/-- Exact-exponent extended Lambert-$W$ clustering bound (`W₀(1 / (u e)) / (2 g k)`):
for `(1 + e) * exp (-1 - (1 + e)⁻¹) < u` (`≈ 1.0453 < u`) and
`0 ≤ β < Real.lambertW (1 / (u * exp 1)) / (2 * g * k)`, correlations satisfy clustering with
explicit prefactor `clusteringConstOfParams` and exact `exp ((|X| + |Y|) / k)` exponent via
`η = 1 - 2 * β * g * k`. -/
theorem clustering_highTemp_lambertW_exact {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hk : IsKLocal Φ k)
    {g α β : ℝ} (hg : 0 ≤ g) (hα : (D : ℝ) < α) (hβ₀ : 0 ≤ β)
    (hu : (1 + Real.exp 1) * Real.exp (-1 - (1 + Real.exp 1)⁻¹) < maxSiteDecaySum Λ α)
    (hβ_lt : β < Real.lambertW (1 / (maxSiteDecaySum Λ α * Real.exp 1)) / (2 * g * (k : ℝ)))
    (hDecay : HasPowerLawDecay Φ Λ g α)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
        (inclusion hX OX) (inclusion hY OY)‖ ≤
      clusteringConstOfParams α β g k (maxSiteDecaySum Λ α) (1 - 2 * β * g * (k : ℝ)) *
        ‖OX‖ * ‖OY‖ *
        ((X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) /
          (setDist X Y : ℝ) ^ α) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hβ_lt; linarith
  have hg0 : g ≠ 0 := by rintro rfl; simp at hβ_lt; linarith
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
  have hg_pos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
  let u := maxSiteDecaySum Λ α
  have hu_pos : 0 < u := lt_trans (by positivity) hu
  let w₀ : ℝ := Real.lambertW (1 / (u * Real.exp 1))
  have hw₀_arg : 0 < 1 / (u * Real.exp 1) := by positivity
  have hw₀_arg_ge : -Real.exp (-1) ≤ 1 / (u * Real.exp 1) :=
    (neg_nonpos.mpr (Real.exp_pos _).le).trans hw₀_arg.le
  have hw₀_pos : 0 < w₀ := Real.lambertW_pos hw₀_arg
  let a : ℝ := (1 + Real.exp 1)⁻¹
  have ha_pos : 0 < a := by positivity
  have ha_mul : (1 + Real.exp 1) * a = 1 := mul_inv_cancel₀ (by positivity)
  have hw₀_lt_a : w₀ < a := by
    have hmul1 : 1 < u * Real.exp 1 * a * Real.exp a := by
      have hu' := mul_lt_mul_of_pos_right hu (by positivity : 0 < Real.exp 1 * a * Real.exp a)
      have heq1 : (1 + Real.exp 1) * Real.exp (-1 - (1 + Real.exp 1)⁻¹) *
          (Real.exp 1 * a * Real.exp a) = 1 := by
        calc (1 + Real.exp 1) * Real.exp (-1 - (1 + Real.exp 1)⁻¹) *
              (Real.exp 1 * a * Real.exp a)
            = ((1 + Real.exp 1) * a) * ((Real.exp (-1 - a) * Real.exp 1) * Real.exp a) := by
                dsimp [a]; ring
          _ = 1 * (Real.exp ((-1 - a) + 1) * Real.exp a) := by rw [ha_mul, ← Real.exp_add]
          _ = Real.exp (-a) * Real.exp a := by ring_nf
          _ = 1 := by rw [← Real.exp_add]; simp
      rw [heq1] at hu'
      exact hu'.trans_eq (by dsimp [u]; ring)
    have hw_mul : w₀ * Real.exp w₀ = 1 / (u * Real.exp 1) :=
      Real.lambertW_mul_exp hw₀_arg_ge
    have hweq : w₀ * Real.exp w₀ < a * Real.exp a := by
      rw [hw_mul, div_lt_iff₀ (by positivity)]
      exact lt_of_lt_of_eq hmul1 (by ring)
    by_contra hle
    push Not at hle
    exact hweq.not_ge (mul_le_mul hle (Real.exp_le_exp.mpr hle) (Real.exp_pos _).le hw₀_pos.le)
  have hw₀_lt_ue : w₀ < 1 / (u * Real.exp 1) := by
    have hexp1 : 1 < Real.exp w₀ := Real.one_lt_exp_iff.mpr hw₀_pos
    calc w₀ = w₀ * 1 := (mul_one w₀).symm
      _ < w₀ * Real.exp w₀ := mul_lt_mul_of_pos_left hexp1 hw₀_pos
      _ = 1 / (u * Real.exp 1) := Real.lambertW_mul_exp hw₀_arg_ge
  have hβ_q : β < 1 / (2 * (1 + Real.exp 1) * g * (k : ℝ)) := by
    refine hβ_lt.trans ((div_lt_div_of_pos_right hw₀_lt_a (by positivity)).trans_eq ?_)
    dsimp [a]; field_simp [show 1 + Real.exp 1 ≠ 0 by positivity, hg_pos.ne', hk_pos_r.ne']
  have hβ_r : β < 1 / (2 * u * Real.exp 1 * g) := by
    refine hβ_lt.trans ((div_lt_div_of_pos_right hw₀_lt_ue (by positivity)).trans_le ?_)
    calc (1 / (u * Real.exp 1)) / (2 * g * (k : ℝ))
        ≤ (1 / (u * Real.exp 1)) / (2 * g * 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      _ = 1 / (2 * u * Real.exp 1 * g) := by
          field_simp [hu_pos.ne', (Real.exp_pos 1).ne', hg_pos.ne']
  exact clustering_highTemp_exact hX hY hXY hk hg hα hβ₀ (lt_min hβ_q hβ_r) hDecay OX OY

/-- Unconditional full-interval extended Lambert-$W$ clustering (`W₀(1 / (u e)) / (2 g k)`):
for all `u ≥ 1` and `0 ≤ β < Real.lambertW (1 / (u * exp 1)) / (2 * g * k)`, correlations obey
power-law clustering with explicit prefactor `clusteringConstOfParams` and exponent
`(1 + 2 * β * g * k) * (|X| + |Y|) / k`. (Because `decomp_cl_and_cl-co` in SM Section `sec3`
excludes `X ∪ V_{w_cl}` from the complement Hamiltonian while the Golden–Thompson bound omits
`|X|` from `|X ∪ V_{w_cl}| ≤ |X| + k s`, the exact `(|X| + |Y|) / k` exponent requires
`η = 1 - 2βgk` and holds in `clustering_highTemp_lambertW_exact` whenever
`(1 + e) exp(-1 - (1+e)⁻¹) < u` and in `clustering_highTemp_SM` on the paper's full SM
threshold `β < W₀(1 / (2 e²)) / (2 g (2^α u) k)`.) -/
theorem clustering_highTemp_lambertW {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {Λ X Y : Finset (Site D)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXY : Disjoint X Y)
    {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ} (hk : IsKLocal Φ k)
    {g α β : ℝ} (hg : 0 ≤ g) (hα : (D : ℝ) < α) (hβ₀ : 0 ≤ β)
    (hβ_lt : β < Real.lambertW (1 / (maxSiteDecaySum Λ α * Real.exp 1)) / (2 * g * (k : ℝ)))
    (hDecay : HasPowerLawDecay Φ Λ g α)
    (OX : Matrix (X → S) (X → S) ℂ) (OY : Matrix (Y → S) (Y → S) ℂ) :
    ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
        (inclusion hX OX) (inclusion hY OY)‖ ≤
      clusteringConstOfParams α β g k (maxSiteDecaySum Λ α) 1 * ‖OX‖ * ‖OY‖ *
        ((X.card : ℝ) * (Y.card : ℝ) *
          Real.exp ((1 + 2 * β * g * (k : ℝ)) * (X.card + Y.card : ℝ) / (k : ℝ)) /
          (setDist X Y : ℝ) ^ α) := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hβ_lt; linarith
  have hg0 : g ≠ 0 := by rintro rfl; simp at hβ_lt; linarith
  have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hg_pos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
  have hΛ : Λ.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : maxSiteDecaySum Λ α = 0 := by simp [hne, maxSiteDecaySum_def]
    rw [h0, zero_mul, div_zero, Real.lambertW_zero, zero_div] at hβ_lt
    linarith
  have hu_ge1 : 1 ≤ maxSiteDecaySum Λ α := one_le_maxSiteDecaySum α hΛ
  let u := maxSiteDecaySum Λ α
  let w₀ : ℝ := Real.lambertW (1 / (u * Real.exp 1))
  have hw₀_arg : 0 < 1 / (u * Real.exp 1) := by positivity
  have hw₀_arg_ge : -Real.exp (-1) ≤ 1 / (u * Real.exp 1) :=
    (neg_nonpos.mpr (Real.exp_pos _).le).trans hw₀_arg.le
  have hw₀_pos : 0 < w₀ := Real.lambertW_pos hw₀_arg
  let x : ℝ := 2 * β * g * (k : ℝ)
  have hx_lt : x < w₀ := by
    have h1 := mul_lt_mul_of_pos_right hβ_lt (by positivity : 0 < 2 * g * (k : ℝ))
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    exact (le_of_eq (by dsimp [x]; ring)).trans_lt h1
  have hmul_lt : x * Real.exp x < 1 / (u * Real.exp 1) := by
    have hle : x * Real.exp x ≤ w₀ * Real.exp x :=
      mul_le_mul_of_nonneg_right hx_lt.le (Real.exp_pos _).le
    have hlt : w₀ * Real.exp x < w₀ * Real.exp w₀ :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hx_lt) hw₀_pos
    exact (hle.trans_lt hlt).trans_eq (Real.lambertW_mul_exp hw₀_arg_ge)
  have hxexp_lt : x * Real.exp (x + 1) < 1 / u := by
    rw [Real.exp_add, ← mul_assoc]
    have h1 := mul_lt_mul_of_pos_right hmul_lt (Real.exp_pos 1)
    refine h1.trans_eq ?_
    field_simp [show u ≠ 0 by linarith, (Real.exp_pos 1).ne']
  have hq_lt : 2 * β * g * (k : ℝ) * Real.exp (2 * β * g * (k : ℝ) + 1) / 1 < 1 := by
    rw [div_one]
    exact hxexp_lt.trans_le
      ((one_div_le_one_div_of_le zero_lt_one hu_ge1).trans_eq (div_one 1))
  have hr_lt : 2 * β * g * u * Real.exp (2 * β * g * (k : ℝ) + 1) < 1 := by
    have h1 : 2 * β * g * u ≤ u * x := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
      calc 2 * β * g * u = (2 * β * g * 1) * u := by ring
        _ ≤ (2 * β * g * (k : ℝ)) * u := by gcongr
        _ = u * x := by dsimp [x]; ring
    calc 2 * β * g * u * Real.exp (2 * β * g * (k : ℝ) + 1)
        ≤ u * (x * Real.exp (x + 1)) := by
          exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by ring)
      _ < u * (1 / u) := mul_lt_mul_of_pos_left hxexp_lt (by linarith)
      _ = 1 := mul_one_div_cancel (by linarith)
  have hC_nn : 0 ≤ clusteringConstOfParams α β g k u 1 :=
    clusteringConstOfParams_nonneg hβ₀ hg (by linarith) hq_lt hr_lt
  by_cases hEmpty : X = ∅ ∨ Y = ∅
  · rw [corFun_eq_zero_of_empty hX hY hXY hk hEmpty β OX OY, norm_zero]
    positivity
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr (not_or.mp hEmpty).1
  have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr (not_or.mp hEmpty).2
  have hd_pos : (0 : ℝ) < setDist X Y := by
    exact_mod_cast setDist_pos_of_disjoint hXne hYne hXY
  have hpow_le : (setDist X Y : ℝ) ^ α ≤ (1 + (setDist X Y : ℝ)) ^ α :=
    Real.rpow_le_rpow hd_pos.le (by linarith) ((Nat.cast_nonneg D).trans hα.le)
  have hmast := clustering_master_of_params hX hY hXY hk hk_pos hg hα hβ₀ zero_lt_one hDecay
    hq_lt hr_lt OX OY
  have hexp_eq :
      Real.exp ((2 * β * g * (k : ℝ) + 1) * ((X.card + Y.card : ℕ) : ℝ) / (k : ℝ)) =
        Real.exp ((1 + 2 * β * g * (k : ℝ)) * (X.card + Y.card : ℝ) / (k : ℝ)) := by
    congr 2; push_cast; ring
  change _ ≤ clusteringConstOfParams α β g k u 1 * ‖OX‖ * ‖OY‖ *
      ((X.card : ℝ) * (Y.card : ℝ) *
        Real.exp ((2 * β * g * (k : ℝ) + 1) * ((X.card + Y.card : ℕ) : ℝ) / (k : ℝ)) /
        (1 + (setDist X Y : ℝ)) ^ α) at hmast
  refine hmast.trans ?_
  rw [hexp_eq]
  gcongr

private lemma bipartiteMutualInfo_eq_zero_of_empty_side {D : ℕ} {S : Type*} [Fintype S]
    [DecidableEq S] [Nonempty S] {Λ A B : Finset (Site D)} (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S) {β : ℝ} (hβ : 0 < β)
    (hSide : A = ∅ ∨ B = ∅) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤ 0 := by
  refine (bipartiteMutualInfo_gibbsDensity_le hAB hUnion Φ hβ).trans_eq ?_
  have hemp : Λ.powerset.attach.filter (fun Z : Λ.powerset ↦
      ((Z : Finset (Site D)) ∩ A).Nonempty ∧ ((Z : Finset (Site D)) ∩ B).Nonempty) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro Z _ ⟨hZA, hZB⟩
    rcases hSide with rfl | rfl
    · simp at hZA
    · simp at hZB
  rw [hemp, Finset.sum_empty, mul_zero]

/-- **Unconditional Thermal Area Law** (Theorems 1 & 2 in `Thermal_area_main.tex`, SM Section II
`supp_main_thm`):
for any finite rectangular $D$-dimensional lattice box $\Lambda = A \sqcup B$, any $k$-local
long-range Hamiltonian with $\alpha > D$ and power-law decay constant $g$, and any inverse
temperature $0 < \beta \le 1 / (8 u_\infty g k)$, the bipartite mutual information unconditionally
obeys $\mathcal{I}_{\rho_\beta}(A : B) \le \beta\, |\mathrm{S}|^{2k} g\, C(\alpha, k)\,
C'(\alpha, D)\, |\partial A|$. -/
theorem unconditionalThermalAreaLaw {D : ℕ} {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {Λ A B : Finset (Site D)} (hBox : IsLatticeBox Λ) (hAB : Disjoint A B)
    (hUnion : A ∪ B = Λ) {Φ : TauCeti.QuantumSpin.Interaction ℂ (Site D) S} {k : ℕ}
    (hk : IsKLocal Φ k) {g α β : ℝ} (hg : 0 ≤ g) (hα : (D : ℝ) < α) (hβ : 0 < β)
    (hβ_le : β ≤ 1 / (8 * latticeOneAddInvPowSum D α * g * (k : ℝ)))
    (hDecay : HasPowerLawDecay Φ Λ g α) :
    bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤
      β * ((Fintype.card S : ℝ) ^ (2 * k) * g *
          (clusteringConst α * (k : ℝ) ^ 2 * Real.exp 2) *
          latticeInvPowSum D (2 * α - 1)) *
        ((boundary Λ A).card : ℝ) := by
  have hC_nn : 0 ≤ clusteringConst α * (k : ℝ) ^ 2 * Real.exp 2 := by
    have := clusteringConst_nonneg α
    positivity
  have hL_nn : 0 ≤ latticeInvPowSum D (2 * α - 1) := latticeInvPowSum_nonneg D (2 * α - 1)
  have hrhs_nn : 0 ≤ β * ((Fintype.card S : ℝ) ^ (2 * k) * g *
      (clusteringConst α * (k : ℝ) ^ 2 * Real.exp 2) *
      latticeInvPowSum D (2 * α - 1)) * ((boundary Λ A).card : ℝ) := by positivity
  by_cases hD0 : D = 0
  · subst hD0
    have hSide : A = ∅ ∨ B = ∅ := by
      by_contra hne
      rw [not_or] at hne
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne.1
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hne.2
      exact Finset.disjoint_left.mp hAB ha ((Subsingleton.elim a b).symm ▸ hb)
    exact (bipartiteMutualInfo_eq_zero_of_empty_side hAB hUnion Φ hβ hSide).trans hrhs_nn
  by_cases hΛne : Λ.Nonempty
  · have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD0
    have hα_bd : ((D : ℝ) + 1) / 2 < α := by
      have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
      linarith
    have hk_ne : k ≠ 0 := by rintro rfl; simp at hβ_le; linarith
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk_ne
    have hk_pos_r : (0 : ℝ) < k := by exact_mod_cast hk_pos
    have hg_ne : g ≠ 0 := by rintro rfl; simp at hβ_le; linarith
    have hg_pos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg_ne)
    have hu_pos : 0 < maxSiteDecaySum Λ α :=
      zero_lt_one.trans_le (one_le_maxSiteDecaySum α hΛne)
    have hmax_le : maxSiteDecaySum Λ α ≤ latticeOneAddInvPowSum D α :=
      maxSiteDecaySum_le_latticeOneAddInvPowSum Λ hα
    have hβ_max : β ≤ 1 / (8 * maxSiteDecaySum Λ α * g * (k : ℝ)) := by
      refine hβ_le.trans (one_div_le_one_div_of_le (by positivity) ?_)
      gcongr
    refine thermalAreaLaw_kLocal hBox hAB hUnion hk hg hα_bd hβ hC_nn hDecay
      fun X Y hXΛ hYΛ hXY _ _ hXk hYk OX OY ↦ ?_
    have hcl := clustering_highTemp hXΛ hYΛ hXY hk hg hα hβ.le hβ_max hDecay OX OY
    rw [← l2_opNorm_inclusion_eq hXΛ OX, ← l2_opNorm_inclusion_eq hYΛ OY] at hcl
    have hXY_card : (X.card : ℝ) * (Y.card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hX_r : (X.card : ℝ) ≤ k := by exact_mod_cast hXk
      have hY_r : (Y.card : ℝ) ≤ k := by exact_mod_cast hYk
      calc (X.card : ℝ) * (Y.card : ℝ) ≤ (k : ℝ) * (k : ℝ) := by gcongr
        _ = (k : ℝ) ^ 2 := (sq _).symm
    have hexp_le : Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) ≤ Real.exp 2 := by
      refine Real.exp_le_exp.mpr ((div_le_iff₀ hk_pos_r).mpr ?_)
      have hX_r : (X.card : ℝ) ≤ k := by exact_mod_cast hXk
      have hY_r : (Y.card : ℝ) ≤ k := by exact_mod_cast hYk
      linarith
    refine hcl.trans ?_
    have hnum_le : (X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) ≤
        (k : ℝ) ^ 2 * Real.exp 2 := by gcongr
    have hquot_le : (X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) /
        (setDist X Y : ℝ) ^ α ≤ (k : ℝ) ^ 2 * Real.exp 2 / (setDist X Y : ℝ) ^ α :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    calc clusteringConst α * ‖inclusion hXΛ OX‖ * ‖inclusion hYΛ OY‖ *
          ((X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / (k : ℝ)) /
            (setDist X Y : ℝ) ^ α)
        ≤ clusteringConst α * ‖inclusion hXΛ OX‖ * ‖inclusion hYΛ OY‖ *
            ((k : ℝ) ^ 2 * Real.exp 2 / (setDist X Y : ℝ) ^ α) := by
          have := clusteringConst_nonneg α
          gcongr
      _ = clusteringConst α * (k : ℝ) ^ 2 * Real.exp 2 / (setDist X Y : ℝ) ^ α *
            ‖inclusion hXΛ OX‖ * ‖inclusion hYΛ OY‖ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hΛne
    have hA : A = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
      have : x ∈ Λ := hUnion ▸ Finset.mem_union_left B hx
      simp [hΛne] at this
    exact (bipartiteMutualInfo_eq_zero_of_empty_side hAB hUnion Φ hβ (Or.inl hA)).trans hrhs_nn

end Theorem2AndAreaLaw

end Papers.arxiv_2404_04172

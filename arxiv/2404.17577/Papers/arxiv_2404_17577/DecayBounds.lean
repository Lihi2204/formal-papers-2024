module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_17577.Setup

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Power-Law Decay Bounds and Exponential Series Tails (`arxiv-2404.17577`)

Section 2.2 power-law `F`-function estimates and exponential series tail inequalities:
- Power-law decay function `powerLawF α r = (1 + r)^(-α)`, its `IsFFunction` property and
  convolution bound `C_F ≤ 2^α ‖F‖` (`(258)`) on `ν`-regular metric spaces.
- Tail and double-sum estimates `(658)` and `(509)`/`(669)` in terms of `cEpsilon ε`, plus the
  elementary power inequalities `(700)`, `(704)`, and `(1 + d)^a ≤ 1 + d^a` (`0 ≤ a ≤ 1`).
- Exponential series tails `expTail t k` (`E_t(k)`), integral shift identity `(562)`, and
  exponential/Stirling upper bounds `(663)`, `(680)`/`(854)`, and `(483)`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2404_17577

/-! ### 1. Power-law `F`-functions and regularity sums -/

section PowerLaw

/-- Power-law decay function `F(r) = (1 + r)^(-α)`. -/
def powerLawF (α r : ℝ) : ℝ :=
  (1 + r) ^ (-α)

lemma powerLawF_def (α r : ℝ) : powerLawF α r = (1 + r) ^ (-α) := (rfl)

lemma powerLawF_pos (α : ℝ) {r : ℝ} (hr : 0 ≤ r) : 0 < powerLawF α r :=
  Real.rpow_pos_of_pos (by linarith) _

lemma powerLawF_antitone {α : ℝ} (hα : 0 ≤ α) : AntitoneOn (powerLawF α) (Set.Ici 0) := by
  intro r hr s _ hrs
  simp only [powerLawF_def]
  exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp hr]) (by linarith) (by linarith)

/-- Convexity inequality `(a + b)^α ≤ 2^(α - 1) (a^α + b^α)` for `a, b ≥ 0`, `α ≥ 1`. -/
lemma add_rpow_le_two_rpow {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 1 ≤ α) :
    (a + b) ^ α ≤ 2 ^ (α - 1) * (a ^ α + b ^ α) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ α) := convexOn_rpow hα
  have hj := hconv.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, one_div] at hj
  have havg1 : 2⁻¹ * a + 2⁻¹ * b = (a + b) / 2 := by ring
  have havg2 : 2⁻¹ * a ^ α + 2⁻¹ * b ^ α = (a ^ α + b ^ α) / 2 := by ring
  rw [havg1, havg2] at hj
  have hmul : ((a + b) / 2) ^ α * 2 ^ α ≤ ((a ^ α + b ^ α) / 2) * 2 ^ α :=
    mul_le_mul_of_nonneg_right hj (by positivity)
  have hl : ((a + b) / 2) ^ α * 2 ^ α = (a + b) ^ α := by
    rw [Real.div_rpow (add_nonneg ha hb) (by norm_num), div_mul_cancel₀ _ (by positivity)]
  have hr : ((a ^ α + b ^ α) / 2) * 2 ^ α = 2 ^ (α - 1) * (a ^ α + b ^ α) := by
    have h2 : (2 : ℝ) ^ α = 2 * 2 ^ (α - 1) := by
      rw [← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
      ring_nf
    rw [h2]; ring
  linarith

/-- Concavity inequality `(1 + d)^a ≤ 1 + d^a` for `d ≥ 0` and `a ≤ 1`. -/
lemma one_add_rpow_le_one_add_rpow {d a : ℝ} (hd : 0 ≤ d) (ha1 : a ≤ 1) :
    (1 + d) ^ a ≤ 1 + d ^ a := by
  have hpos : 0 < 1 + d := by linarith
  have h1 : 1 / (1 + d) ≤ (1 / (1 + d)) ^ a := by
    have hlt1 : 1 / (1 + d) ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
    simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1 ha1
  have h2 : d / (1 + d) ≤ (d / (1 + d)) ^ a := by
    rcases eq_or_lt_of_le hd with rfl | hdpos
    · simp only [zero_div]
      exact Real.rpow_nonneg le_rfl a
    · have hlt1 : d / (1 + d) ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
      simpa using Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1 ha1
  have hsum : (1 : ℝ) ≤ (1 / (1 + d)) ^ a + (d / (1 + d)) ^ a := by
    have hadd : 1 / (1 + d) + d / (1 + d) = 1 := by field_simp [hpos.ne']
    linarith
  have hmul : (1 + d) ^ a ≤ ((1 / (1 + d)) ^ a + (d / (1 + d)) ^ a) * (1 + d) ^ a := by
    simpa using mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hpos.le a)
  have hr1 : (1 / (1 + d)) ^ a * (1 + d) ^ a = 1 := by
    rw [Real.div_rpow zero_le_one hpos.le, Real.one_rpow,
      one_div, inv_mul_cancel₀ (Real.rpow_pos_of_pos hpos a).ne']
  have hr2 : (d / (1 + d)) ^ a * (1 + d) ^ a = d ^ a := by
    rw [Real.div_rpow hd hpos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos a).ne']
  rw [add_mul, hr1, hr2] at hmul
  exact hmul

/-- Sharp inequality `(700)`: `1 + R ≤ 3 * (1 + ⌊R/2⌋₊)` for all `R : ℝ`. -/
lemma one_add_le_three_mul_one_add_floor_half (R : ℝ) :
    1 + R ≤ 3 * (1 + (Nat.floor (R / 2) : ℝ)) := by
  have hlt : R / 2 < (Nat.floor (R / 2) : ℝ) + 1 := Nat.lt_floor_add_one (R / 2)
  have hfl0 : (0 : ℝ) ≤ (Nat.floor (R / 2) : ℝ) := Nat.cast_nonneg _
  linarith

/-- Inequality `(704)`: `1 / (1 + d^a) ≤ 2^a / (1 + d)^a` for `1 ≤ d` and `0 ≤ a`. -/
lemma one_div_one_add_rpow_le {d a : ℝ} (hd : 1 ≤ d) (ha : 0 ≤ a) :
    1 / (1 + d ^ a) ≤ 2 ^ a / (1 + d) ^ a := by
  have hd0 : 0 ≤ d := by linarith
  have h1d : 1 + d ≤ 2 * d := by linarith
  have hpow : (1 + d) ^ a ≤ (2 * d) ^ a := Real.rpow_le_rpow (by linarith) h1d ha
  rw [Real.mul_rpow zero_le_two hd0] at hpow
  have hpow2 : (1 + d) ^ a ≤ 2 ^ a * (1 + d ^ a) := by
    have : 2 ^ a * d ^ a ≤ 2 ^ a * (1 + d ^ a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hpow.trans this
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Uniform summability of `∑_{n : ℕ} (1 + n)^(-p)` for `p > 1`. -/
lemma summable_nat_one_add_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-p) := by
  have h := (Real.summable_nat_rpow_inv.mpr hp).comp_injective Nat.succ_injective
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_succ, Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1),
    add_comm (1 : ℝ) (n : ℝ)]

/-- Shell decomposition on `ν`-regular spaces: any `g : ℝ → ℝ` with `g ≥ 0` and antitone on `[0, ∞)`
satisfies `∑'_{y ∈ Γ} g(dist x y) ≤ g 0 + κ ∑'_{n : ℕ} g n * (n + 1)^ν` whenever the right sum
converges. -/
lemma summable_and_tsum_dist_le_of_isNuRegular {Γ : Type*} [MetricSpace Γ]
    {κ ν : ℝ} (hreg : IsNuRegular Γ κ ν) {g : ℝ → ℝ} (hg_nonneg : ∀ ⦃r⦄, 0 ≤ r → 0 ≤ g r)
    (hg_anti : AntitoneOn g (Set.Ici 0))
    (hsum_nat : Summable fun n : ℕ ↦ g n * (n + 1 : ℝ) ^ ν) (x : Γ) :
    Summable (fun y : Γ ↦ g (dist x y)) ∧
      ∑' y : Γ, g (dist x y) ≤ g 0 + κ * ∑' n : ℕ, g n * (n + 1 : ℝ) ^ ν := by
  classical
  have hb (n : ℕ) : (Metric.closedBall x (n + 1 : ℝ)).Finite := hreg.finite_ball x n
  let shell (n : ℕ) : Finset Γ :=
    (hb n).toFinset.filter fun y ↦ (n : ℝ) < dist x y
  have hshell_card (n : ℕ) : (shell n).card ≤ (hb n).toFinset.card :=
    Finset.card_filter_le _ _
  have hshell_le (n : ℕ) : ∑ y ∈ shell n, g (dist x y) ≤ κ * (g n * (n + 1 : ℝ) ^ ν) := by
    have hterm : ∀ y ∈ shell n, g (dist x y) ≤ g n := fun y hy ↦ by
      have hn : (n : ℝ) < dist x y := (Finset.mem_filter.mp hy).2
      exact hg_anti (Set.mem_Ici.mpr (Nat.cast_nonneg n)) (Set.mem_Ici.mpr dist_nonneg) hn.le
    calc ∑ y ∈ shell n, g (dist x y) ≤ ∑ _y ∈ shell n, g n := Finset.sum_le_sum hterm
      _ = (shell n).card * g n := by simp
      _ ≤ ((hb n).toFinset.card : ℝ) * g n :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hshell_card n))
            (hg_nonneg (Nat.cast_nonneg n))
      _ ≤ (κ * (n + 1 : ℝ) ^ ν) * g n :=
          mul_le_mul_of_nonneg_right (hreg.card_ball_le x n) (hg_nonneg (Nat.cast_nonneg n))
      _ = κ * (g n * (n + 1 : ℝ) ^ ν) := by ring
  have hfin_bound : ∀ S : Finset Γ,
      ∑ y ∈ S, g (dist x y) ≤ g 0 + κ * ∑' n : ℕ, g n * (n + 1 : ℝ) ^ ν := by
    intro S
    by_cases hS : S.Nonempty
    · let N : ℕ := S.sup' hS fun y ↦ Nat.ceil (dist x y)
      have hS_sub : S ⊆ insert x (Finset.biUnion (Finset.range (N + 1)) shell) := by
        intro y hy
        rcases eq_or_ne y x with rfl | hyx
        · simp
        · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_)
          have hdy_pos : 0 < dist x y := dist_pos.mpr (Ne.symm hyx)
          let n : ℕ := Nat.ceil (dist x y) - 1
          have hceil_pos : 1 ≤ Nat.ceil (dist x y) := Nat.one_le_ceil_iff.mpr hdy_pos
          have hceil_eq : Nat.ceil (dist x y) = n + 1 := (Nat.sub_add_cancel hceil_pos).symm
          have hn_range : n ∈ Finset.range (N + 1) := by
            rw [Finset.mem_range, Nat.lt_succ_iff]
            have hsup := Finset.le_sup' (fun z ↦ Nat.ceil (dist x z)) hy
            omega
          refine ⟨n, hn_range, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
          · simp only [Set.Finite.mem_toFinset, Metric.mem_closedBall]
            rw [dist_comm]
            exact (Nat.le_ceil _).trans (by exact_mod_cast hceil_eq.le)
          · by_contra! hle
            have : Nat.ceil (dist x y) ≤ n := Nat.ceil_le.mpr hle
            omega
      have hdisj_shells : PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) shell := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro y hya hyb
        simp only [shell, Finset.mem_filter, Set.Finite.mem_toFinset, Metric.mem_closedBall]
          at hya hyb
        rcases Nat.lt_or_gt_of_ne hab with h | h
        · have : (a + 1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
          rw [dist_comm] at hya
          linarith [hya.1, hyb.2]
        · have : (b + 1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
          rw [dist_comm] at hyb
          linarith [hyb.1, hya.2]
      have hins : ∑ y ∈ insert x (Finset.biUnion (Finset.range (N + 1)) shell), g (dist x y) ≤
          g 0 + ∑ y ∈ Finset.biUnion (Finset.range (N + 1)) shell, g (dist x y) := by
        by_cases hxU : x ∈ Finset.biUnion (Finset.range (N + 1)) shell
        · rw [Finset.insert_eq_of_mem hxU]
          exact le_add_of_nonneg_left (hg_nonneg le_rfl)
        · rw [Finset.sum_insert hxU, dist_self]
      calc ∑ y ∈ S, g (dist x y)
          ≤ ∑ y ∈ insert x (Finset.biUnion (Finset.range (N + 1)) shell), g (dist x y) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ ↦ hg_nonneg dist_nonneg)
        _ ≤ g 0 + ∑ y ∈ Finset.biUnion (Finset.range (N + 1)) shell, g (dist x y) := hins
        _ = g 0 + ∑ n ∈ Finset.range (N + 1), ∑ y ∈ shell n, g (dist x y) := by
            rw [Finset.sum_biUnion hdisj_shells]
        _ ≤ g 0 + ∑ n ∈ Finset.range (N + 1), κ * (g n * (n + 1 : ℝ) ^ ν) := by
            gcongr with n
            exact hshell_le n
        _ = g 0 + κ * ∑ n ∈ Finset.range (N + 1), g n * (n + 1 : ℝ) ^ ν := by
            rw [← Finset.mul_sum]
        _ ≤ g 0 + κ * ∑' n : ℕ, g n * (n + 1 : ℝ) ^ ν := by
            gcongr
            · exact hreg.kappa_pos.le
            · exact hsum_nat.sum_le_tsum _ (fun n _ ↦
                mul_nonneg (hg_nonneg (Nat.cast_nonneg n)) (by positivity))
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
      exact add_nonneg (hg_nonneg le_rfl)
        (mul_nonneg hreg.kappa_pos.le (tsum_nonneg fun n ↦
          mul_nonneg (hg_nonneg (Nat.cast_nonneg n)) (by positivity)))
  have hsumm : Summable fun y : Γ ↦ g (dist x y) :=
    summable_of_sum_le (fun _ ↦ hg_nonneg dist_nonneg) hfin_bound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_bound⟩

/-- Power-law `F(r) = (1 + r)^(-α)` is an `F`-function on any `ν`-regular space when `α > ν + 1`.
-/
lemma isFFunction_powerLaw_of_isNuRegular {Γ : Type*} [MetricSpace Γ] [Countable Γ]
    {κ ν α : ℝ} (hreg : IsNuRegular Γ κ ν) (hα : ν + 1 < α) :
    IsFFunction (Γ := Γ) (powerLawF α) := by
  have hα0 : 0 ≤ α := by linarith [hreg.nu_pos]
  have hα1 : 1 ≤ α := by linarith [hreg.nu_pos]
  have hsum_nat : Summable fun n : ℕ ↦ powerLawF α n * (n + 1 : ℝ) ^ ν := by
    have h := summable_nat_one_add_rpow_neg (p := α - ν) (by linarith)
    refine h.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    rw [powerLawF_def, add_comm (n : ℝ) 1, ← Real.rpow_add hpos]
    congr 1; ring
  have hdist : ∀ x : Γ, Summable (fun y : Γ ↦ powerLawF α (dist x y)) ∧
      ∑' y : Γ, powerLawF α (dist x y) ≤
        1 + κ * ∑' n : ℕ, powerLawF α n * (n + 1 : ℝ) ^ ν := fun x ↦ by
    have h := summable_and_tsum_dist_le_of_isNuRegular hreg
      (fun r hr ↦ (powerLawF_pos α hr).le) (powerLawF_antitone hα0) hsum_nat x
    simpa [powerLawF_def] using h
  refine
    { pos := fun _ hr ↦ powerLawF_pos α hr
      antitone := powerLawF_antitone hα0
      summable_dist := fun x ↦ (hdist x).1
      bddAbove_sum := ⟨1 + κ * ∑' n : ℕ, powerLawF α n * (n + 1 : ℝ) ^ ν, by
        rintro _ ⟨x, rfl⟩; exact (hdist x).2⟩
      conv_cond := ?_ }
  let M : ℝ := ⨆ x : Γ, ∑' y : Γ, powerLawF α (dist x y)
  have hM_bdd : BddAbove (Set.range fun x : Γ ↦ ∑' y : Γ, powerLawF α (dist x y)) :=
    ⟨1 + κ * ∑' n : ℕ, powerLawF α n * (n + 1 : ℝ) ^ ν, by
      rintro _ ⟨x, rfl⟩; exact (hdist x).2⟩
  refine ⟨2 ^ α * (M + 1), by
    have hM0 : 0 ≤ M := by
      rcases isEmpty_or_nonempty Γ with _ | hne
      · simp [M]
      · obtain ⟨x₀⟩ := hne
        exact le_trans (tsum_nonneg fun _ ↦ (powerLawF_pos α dist_nonneg).le)
          (le_ciSup hM_bdd x₀)
    positivity, fun x y ↦ ?_⟩
  have hle_pt : ∀ z : Γ, powerLawF α (dist x z) * powerLawF α (dist z y) ≤
      2 ^ (α - 1) * powerLawF α (dist x y) *
        (powerLawF α (dist z y) + powerLawF α (dist x z)) := fun z ↦ by
    have htri : 1 + dist x y ≤ (1 + dist x z) + (1 + dist z y) := by
      linarith [dist_triangle x z y]
    have h1 : (1 + dist x y) ^ α ≤ (2 ^ (α - 1)) * ((1 + dist x z) ^ α + (1 + dist z y) ^ α) :=
      (Real.rpow_le_rpow (by linarith [@dist_nonneg _ _ x y]) htri hα0).trans
        (add_rpow_le_two_rpow (by linarith [@dist_nonneg _ _ x z])
          (by linarith [@dist_nonneg _ _ z y]) hα1)
    have haxz : 0 < (1 + dist x z) ^ α :=
      Real.rpow_pos_of_pos (by linarith [@dist_nonneg _ _ x z]) _
    have hazy : 0 < (1 + dist z y) ^ α :=
      Real.rpow_pos_of_pos (by linarith [@dist_nonneg _ _ z y]) _
    have haxy : 0 < (1 + dist x y) ^ α :=
      Real.rpow_pos_of_pos (by linarith [@dist_nonneg _ _ x y]) _
    have hxz0 : 0 ≤ 1 + dist x z := by linarith [@dist_nonneg _ _ x z]
    have hzy0 : 0 ≤ 1 + dist z y := by linarith [@dist_nonneg _ _ z y]
    have hxy0 : 0 ≤ 1 + dist x y := by linarith [@dist_nonneg _ _ x y]
    simp only [powerLawF_def]
    rw [Real.rpow_neg hxz0, Real.rpow_neg hzy0, Real.rpow_neg hxy0]
    rw [← mul_inv, inv_le_iff_one_le_mul₀ (mul_pos haxz hazy)]
    have hcalc : (2 ^ (α - 1) * ((1 + dist x y) ^ α)⁻¹ *
          (((1 + dist z y) ^ α)⁻¹ + ((1 + dist x z) ^ α)⁻¹)) *
          ((1 + dist x z) ^ α * (1 + dist z y) ^ α) =
        (2 ^ (α - 1) * ((1 + dist x z) ^ α + (1 + dist z y) ^ α)) / (1 + dist x y) ^ α := by
      field_simp [haxz.ne', hazy.ne', haxy.ne']
    rw [hcalc, le_div_iff₀ haxy, one_mul]
    exact h1
  have hsum_zy : Summable fun z : Γ ↦ powerLawF α (dist z y) :=
    ((hdist y).1).congr fun z ↦ by rw [dist_comm]
  have hsum_xz : Summable fun z : Γ ↦ powerLawF α (dist x z) := (hdist x).1
  have hsum_prod : Summable fun z : Γ ↦ powerLawF α (dist x z) * powerLawF α (dist z y) :=
    ((hsum_zy.mul_left (powerLawF α 0)).of_norm_bounded fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (powerLawF_pos α dist_nonneg).le
        (powerLawF_pos α dist_nonneg).le)]
      exact mul_le_mul_of_nonneg_right
        (powerLawF_antitone hα0 (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr dist_nonneg)
          dist_nonneg)
        (powerLawF_pos α dist_nonneg).le)
  calc ∑' z : Γ, powerLawF α (dist x z) * powerLawF α (dist z y)
      ≤ ∑' z : Γ, 2 ^ (α - 1) * powerLawF α (dist x y) *
          (powerLawF α (dist z y) + powerLawF α (dist x z)) :=
        hsum_prod.tsum_le_tsum hle_pt ((hsum_zy.add hsum_xz).mul_left _)
    _ = 2 ^ (α - 1) * powerLawF α (dist x y) *
          ((∑' z : Γ, powerLawF α (dist z y)) + (∑' z : Γ, powerLawF α (dist x z))) := by
        rw [tsum_mul_left, hsum_zy.tsum_add hsum_xz]
    _ ≤ 2 ^ (α - 1) * powerLawF α (dist x y) * (M + M) := by
        gcongr
        · exact mul_nonneg (by positivity) (powerLawF_pos α dist_nonneg).le
        · exact ((tsum_congr fun z ↦ by rw [dist_comm]).le.trans (le_ciSup hM_bdd y))
        · exact le_ciSup hM_bdd x
    _ = 2 ^ α * M * powerLawF α (dist x y) := by
        have h2 : (2 : ℝ) ^ α = 2 * 2 ^ (α - 1) := by
          rw [← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
          ring_nf
        rw [h2]; ring
    _ ≤ 2 ^ α * (M + 1) * powerLawF α (dist x y) := by
        gcongr
        · exact (powerLawF_pos α dist_nonneg).le
        · linarith

/-- Convolution constant bound `(258)` for `powerLawF α`: `C_F ≤ 2^α ‖F‖`. -/
lemma convConst_powerLaw_le {Γ : Type*} [MetricSpace Γ] [Countable Γ] [Nonempty Γ]
    {κ ν α : ℝ} (hreg : IsNuRegular Γ κ ν) (hα : ν + 1 < α) :
    convConst (Γ := Γ) (powerLawF α) ≤ 2 ^ α * fNorm (Γ := Γ) (powerLawF α) := by
  have hF := isFFunction_powerLaw_of_isNuRegular hreg hα
  have hα0 : 0 ≤ α := by linarith [hreg.nu_pos]
  have hα1 : 1 ≤ α := by linarith [hreg.nu_pos]
  refine convConst_le_of_admissible hF (by have := fNorm_pos hF; positivity) fun x y ↦ ?_
  have hle_pt : ∀ z : Γ, powerLawF α (dist x z) * powerLawF α (dist z y) ≤
      2 ^ (α - 1) * powerLawF α (dist x y) *
        (powerLawF α (dist z y) + powerLawF α (dist x z)) := fun z ↦ by
    have htri : 1 + dist x y ≤ (1 + dist x z) + (1 + dist z y) := by
      linarith [dist_triangle x z y]
    have h1 : (1 + dist x y) ^ α ≤ (2 ^ (α - 1)) * ((1 + dist x z) ^ α + (1 + dist z y) ^ α) :=
      (Real.rpow_le_rpow (by linarith [@dist_nonneg _ _ x y]) htri hα0).trans
        (add_rpow_le_two_rpow (by linarith [@dist_nonneg _ _ x z])
          (by linarith [@dist_nonneg _ _ z y]) hα1)
    have haxz : 0 < (1 + dist x z) ^ α :=
      Real.rpow_pos_of_pos (by linarith [@dist_nonneg _ _ x z]) _
    have hazy : 0 < (1 + dist z y) ^ α :=
      Real.rpow_pos_of_pos (by linarith [@dist_nonneg _ _ z y]) _
    have haxy : 0 < (1 + dist x y) ^ α :=
      Real.rpow_pos_of_pos (by linarith [@dist_nonneg _ _ x y]) _
    have hxz0 : 0 ≤ 1 + dist x z := by linarith [@dist_nonneg _ _ x z]
    have hzy0 : 0 ≤ 1 + dist z y := by linarith [@dist_nonneg _ _ z y]
    have hxy0 : 0 ≤ 1 + dist x y := by linarith [@dist_nonneg _ _ x y]
    simp only [powerLawF_def]
    rw [Real.rpow_neg hxz0, Real.rpow_neg hzy0, Real.rpow_neg hxy0]
    rw [← mul_inv, inv_le_iff_one_le_mul₀ (mul_pos haxz hazy)]
    have hcalc : (2 ^ (α - 1) * ((1 + dist x y) ^ α)⁻¹ *
          (((1 + dist z y) ^ α)⁻¹ + ((1 + dist x z) ^ α)⁻¹)) *
          ((1 + dist x z) ^ α * (1 + dist z y) ^ α) =
        (2 ^ (α - 1) * ((1 + dist x z) ^ α + (1 + dist z y) ^ α)) / (1 + dist x y) ^ α := by
      field_simp [haxz.ne', hazy.ne', haxy.ne']
    rw [hcalc, le_div_iff₀ haxy, one_mul]
    exact h1
  have hsum_zy : Summable fun z : Γ ↦ powerLawF α (dist z y) :=
    (hF.summable_dist y).congr fun z ↦ by rw [dist_comm]
  calc ∑' z : Γ, powerLawF α (dist x z) * powerLawF α (dist z y)
      ≤ ∑' z : Γ, 2 ^ (α - 1) * powerLawF α (dist x y) *
          (powerLawF α (dist z y) + powerLawF α (dist x z)) :=
        (summable_mul_dist hF x y).tsum_le_tsum hle_pt
          ((hsum_zy.add (hF.summable_dist x)).mul_left _)
    _ = 2 ^ (α - 1) * powerLawF α (dist x y) *
          ((∑' z : Γ, powerLawF α (dist z y)) + (∑' z : Γ, powerLawF α (dist x z))) := by
        rw [tsum_mul_left, hsum_zy.tsum_add (hF.summable_dist x)]
    _ ≤ 2 ^ (α - 1) * powerLawF α (dist x y) *
          (fNorm (Γ := Γ) (powerLawF α) + fNorm (Γ := Γ) (powerLawF α)) := by
        gcongr
        · exact mul_nonneg (by positivity) (powerLawF_pos α dist_nonneg).le
        · exact ((tsum_congr fun z ↦ by rw [dist_comm]).le.trans (tsum_dist_le_fNorm hF y))
        · exact tsum_dist_le_fNorm hF x
    _ = 2 ^ α * fNorm (Γ := Γ) (powerLawF α) * powerLawF α (dist x y) := by
        have h2 : (2 : ℝ) ^ α = 2 * 2 ^ (α - 1) := by
          rw [← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
          ring_nf
        rw [h2]; ring

/-- Constant `C_ε = ∑' n : ℕ, (1 + n)^(-(1 + ε))` from `(658)`. -/
def cEpsilon (ε : ℝ) : ℝ :=
  ∑' n : ℕ, (1 + (n : ℝ)) ^ (-(1 + ε))

lemma cEpsilon_def (ε : ℝ) : cEpsilon ε = ∑' n : ℕ, (1 + (n : ℝ)) ^ (-(1 + ε)) := (rfl)

lemma cEpsilon_pos {ε : ℝ} (hε : 0 < ε) : 0 < cEpsilon ε := by
  have hsum := summable_nat_one_add_rpow_neg (p := 1 + ε) (by linarith)
  have h0 : (1 : ℝ) ≤ cEpsilon ε := by
    have := hsum.le_tsum 0 (fun _ _ ↦ by positivity)
    simpa [cEpsilon_def] using this
  linarith

/-- Uniform shell bound for `(658)` and `(679)`: if every `y ∈ S` has `r ≤ dist x y` and `x ∉ S`,
then `∑ y ∈ S, (1 + dist x y)^(-α) ≤ κ * cEpsilon ε / (1 + r)^α_ε`, where `α_ε = α - ν - 1 - ε`.
-/
lemma sum_powerLaw_le_of_dist_ge {Γ : Type*} [MetricSpace Γ]
    {κ ν α ε : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    {x : Γ} {S : Finset Γ} {r : ℝ} (hr : 0 ≤ r) (hxS : x ∉ S)
    (hdist : ∀ y ∈ S, r ≤ dist x y) :
    let αε : ℝ := α - ν - 1 - ε
    ∑ y ∈ S, powerLawF α (dist x y) ≤ κ * cEpsilon ε / (1 + r) ^ αε := by
  classical
  intro αε
  have hαε_pos : 0 < αε := by dsimp [αε]; linarith [hreg.nu_pos]
  have hp : 1 + ε > 1 := by linarith
  have hsplit : ∀ y ∈ S, powerLawF α (dist x y) ≤
      (1 + r) ^ (-αε) * (1 + dist x y) ^ (-(ν + 1 + ε)) := fun y hy ↦ by
    have hdy_pos : 0 < 1 + dist x y := by linarith [@dist_nonneg _ _ x y]
    have hpow_eq : powerLawF α (dist x y) =
        (1 + dist x y) ^ (-αε) * (1 + dist x y) ^ (-(ν + 1 + ε)) := by
      rw [powerLawF_def, ← Real.rpow_add hdy_pos]
      congr 1; dsimp [αε]; ring
    rw [hpow_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hdist y hy]) (by linarith)
  have hsum_nat : Summable fun n : ℕ ↦
      (1 + (n : ℝ)) ^ (-(ν + 1 + ε)) * (n + 1 : ℝ) ^ ν := by
    refine (summable_nat_one_add_rpow_neg hp).congr fun n ↦ ?_
    have hpos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
    rw [add_comm (n : ℝ) 1, ← Real.rpow_add hpos]
    congr 1; ring
  have hS_split : ∑ y ∈ S, powerLawF α (dist x y) ≤
      (1 + r) ^ (-αε) * ∑ y ∈ S, (1 + dist x y) ^ (-(ν + 1 + ε)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hsplit
  let g : ℝ → ℝ := fun t ↦ (1 + t) ^ (-(ν + 1 + ε))
  have hg_nonneg : ∀ ⦃t⦄, 0 ≤ t → 0 ≤ g t := fun t _ ↦ by dsimp [g]; positivity
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    intro a ha _ _ hab
    dsimp [g]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [Set.mem_Ici.mp ha]) (by linarith)
      (by linarith [hreg.nu_pos, hε0])
  have hshell_sum : ∑ y ∈ S, g (dist x y) ≤ κ * cEpsilon ε := by
    by_cases hSne : S.Nonempty
    · let N : ℕ := S.sup' hSne fun y ↦ Nat.ceil (dist x y)
      let shell (n : ℕ) : Finset Γ :=
        (hreg.finite_ball x n).toFinset.filter fun y ↦ (n : ℝ) < dist x y
      have hS_sub : S ⊆ Finset.biUnion (Finset.range (N + 1)) shell := by
        intro y hy
        have hyx : y ≠ x := fun h ↦ hxS (h ▸ hy)
        have hdy_pos : 0 < dist x y := dist_pos.mpr (Ne.symm hyx)
        let n : ℕ := Nat.ceil (dist x y) - 1
        have hceil_pos : 1 ≤ Nat.ceil (dist x y) := Nat.one_le_ceil_iff.mpr hdy_pos
        have hceil_eq : Nat.ceil (dist x y) = n + 1 := (Nat.sub_add_cancel hceil_pos).symm
        have hn_range : n ∈ Finset.range (N + 1) := by
          rw [Finset.mem_range, Nat.lt_succ_iff]
          have hsup := Finset.le_sup' (fun z ↦ Nat.ceil (dist x z)) hy
          omega
        refine Finset.mem_biUnion.mpr ⟨n, hn_range, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · simp only [Set.Finite.mem_toFinset, Metric.mem_closedBall]
          rw [dist_comm]
          exact (Nat.le_ceil _).trans (by exact_mod_cast hceil_eq.le)
        · by_contra! hle
          have : Nat.ceil (dist x y) ≤ n := Nat.ceil_le.mpr hle
          omega
      have hdisj : PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) shell := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro y hya hyb
        simp only [shell, Finset.mem_filter, Set.Finite.mem_toFinset, Metric.mem_closedBall]
          at hya hyb
        rcases Nat.lt_or_gt_of_ne hab with h | h
        · have : (a + 1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
          rw [dist_comm] at hya
          linarith [hya.1, hyb.2]
        · have : (b + 1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
          rw [dist_comm] at hyb
          linarith [hyb.1, hya.2]
      calc ∑ y ∈ S, g (dist x y)
          ≤ ∑ y ∈ Finset.biUnion (Finset.range (N + 1)) shell, g (dist x y) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ ↦ hg_nonneg dist_nonneg)
        _ = ∑ n ∈ Finset.range (N + 1), ∑ y ∈ shell n, g (dist x y) := Finset.sum_biUnion hdisj
        _ ≤ ∑ n ∈ Finset.range (N + 1), κ * (g n * (n + 1 : ℝ) ^ ν) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have hterm : ∀ y ∈ shell n, g (dist x y) ≤ g n := fun y hy ↦
              hg_anti (Set.mem_Ici.mpr (Nat.cast_nonneg n)) (Set.mem_Ici.mpr dist_nonneg)
                (Finset.mem_filter.mp hy).2.le
            calc ∑ y ∈ shell n, g (dist x y) ≤ ∑ _y ∈ shell n, g n := Finset.sum_le_sum hterm
              _ = ((shell n).card : ℝ) * g n := by simp
              _ ≤ ((hreg.finite_ball x n).toFinset.card : ℝ) * g n :=
                  mul_le_mul_of_nonneg_right
                    (Nat.cast_le.mpr (Finset.card_filter_le _ _))
                    (hg_nonneg (Nat.cast_nonneg n))
              _ ≤ (κ * (n + 1 : ℝ) ^ ν) * g n :=
                  mul_le_mul_of_nonneg_right (hreg.card_ball_le x n)
                    (hg_nonneg (Nat.cast_nonneg n))
              _ = κ * (g n * (n + 1 : ℝ) ^ ν) := by ring
        _ = κ * ∑ n ∈ Finset.range (N + 1), g n * (n + 1 : ℝ) ^ ν := by rw [← Finset.mul_sum]
        _ ≤ κ * ∑' n : ℕ, g n * (n + 1 : ℝ) ^ ν := by
            gcongr
            · exact hreg.kappa_pos.le
            · exact hsum_nat.sum_le_tsum _
                (fun n _ ↦ mul_nonneg (hg_nonneg (Nat.cast_nonneg n)) (by positivity))
        _ = κ * cEpsilon ε := by
            congr 1; simp only [cEpsilon_def, g]
            refine tsum_congr fun n ↦ ?_
            have hpos : (0 : ℝ) < 1 + (n : ℝ) := by positivity
            rw [add_comm (n : ℝ) 1, ← Real.rpow_add hpos]
            congr 1; ring
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
      exact mul_nonneg hreg.kappa_pos.le (cEpsilon_pos hε0).le
  calc ∑ y ∈ S, powerLawF α (dist x y)
      ≤ (1 + r) ^ (-αε) * ∑ y ∈ S, g (dist x y) := hS_split
    _ ≤ (1 + r) ^ (-αε) * (κ * cEpsilon ε) := mul_le_mul_of_nonneg_left hshell_sum (by positivity)
    _ = κ * cEpsilon ε / (1 + r) ^ αε := by
        rw [Real.rpow_neg (by linarith), div_eq_mul_inv, mul_comm]

/-- Double sum `(658)`: `∑ x ∈ X, ∑ y ∈ Y, F(dist x y) ≤ κ * C_ε * |X| / (1 + d(X, Y))^α_ε`. -/
lemma sum_sum_powerLaw_le {Γ : Type*} [MetricSpace Γ]
    {κ ν α ε : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    {X Y : Finset Γ} (hdisj : Disjoint X Y) :
    let αε : ℝ := α - ν - 1 - ε
    ∑ x ∈ X, ∑ y ∈ Y, powerLawF α (dist x y) ≤
      κ * cEpsilon ε * (X.card : ℝ) / (1 + setDist X Y) ^ αε := by
  intro αε
  have h1 : ∀ x ∈ X, ∑ y ∈ Y, powerLawF α (dist x y) ≤
      κ * cEpsilon ε / (1 + setDist X Y) ^ αε := fun x hx ↦ by
    refine sum_powerLaw_le_of_dist_ge hreg hε0 hε1 (setDist_nonneg X Y)
      (fun hy ↦ Finset.disjoint_left.mp hdisj hx hy) (fun y hy ↦ setDist_le hx hy)
  calc ∑ x ∈ X, ∑ y ∈ Y, powerLawF α (dist x y)
      ≤ ∑ _x ∈ X, (κ * cEpsilon ε / (1 + setDist X Y) ^ αε) := Finset.sum_le_sum h1
    _ = (X.card : ℝ) * (κ * cEpsilon ε / (1 + setDist X Y) ^ αε) := by simp
    _ = κ * cEpsilon ε * (X.card : ℝ) / (1 + setDist X Y) ^ αε := by ring

/-- Tail decay bound `(509)`/`(669)` for `powerLawF α`:
`tailDecay (powerLawF α) r ≤ κ * cEpsilon ε / (1 + ⌊r⌋₊)^α_ε` for all `r ≥ 0`. -/
lemma tailDecay_powerLaw_le {Γ : Type*} [MetricSpace Γ] [Countable Γ]
    {κ ν α ε : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1) {r : ℝ} (hr : 0 ≤ r) :
    let αε : ℝ := α - ν - 1 - ε
    tailDecay (Γ := Γ) (powerLawF α) r ≤ κ * cEpsilon ε / (1 + (Nat.floor r : ℝ)) ^ αε := by
  intro αε
  rcases isEmpty_or_nonempty Γ with hempty | hne
  · have hzero : tailDecay (Γ := Γ) (powerLawF α) r = 0 := by
      rw [tailDecay_def]
      simp
    rw [hzero]
    exact div_nonneg (mul_nonneg hreg.kappa_pos.le (cEpsilon_pos hε0).le)
      (Real.rpow_nonneg (by positivity) _)
  have hF : IsFFunction (Γ := Γ) (powerLawF α) :=
    isFFunction_powerLaw_of_isNuRegular hreg (by linarith [hreg.nu_pos, hε0, hε1])
  rw [tailDecay_def]
  refine @ciSup_le _ _ _ hne _ _ fun x ↦ ?_
  refine (summable_tail hF x r).tsum_le_of_sum_le fun S ↦ ?_
  have hS : (∑ y ∈ S, if r < dist x y then powerLawF α (dist x y) else 0) =
      ∑ y ∈ S.filter (fun y ↦ r < dist x y), powerLawF α (dist x y) := by
    rw [Finset.sum_filter]
  rw [hS]
  refine sum_powerLaw_le_of_dist_ge hreg hε0 hε1 (Nat.cast_nonneg _) ?_ ?_
  · intro hx
    have hlt := (Finset.mem_filter.mp hx).2
    simp only [dist_self] at hlt
    linarith
  · intro y hy
    have hlt : r < dist x y := (Finset.mem_filter.mp hy).2
    exact (Nat.floor_le hr).trans hlt.le

end PowerLaw

/-! ### 2. Exponential tails `E_t(k)` (`(325)`) and integral/Stirling identities -/

section ExpTail

private lemma real_exp_eq_tsum (x : ℝ) :
    Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Exponential tail `E_t(k) = ∑_{n ≥ k} t^n / n!` from `(325)`. -/
def expTail (t k : ℝ) : ℝ :=
  ∑' n : ℕ, if k ≤ (n : ℝ) then t ^ n / (n.factorial : ℝ) else 0

lemma expTail_def (t k : ℝ) :
    expTail t k = ∑' n : ℕ, if k ≤ (n : ℝ) then t ^ n / (n.factorial : ℝ) else 0 := (rfl)

lemma summable_expTail (t k : ℝ) :
    Summable fun n : ℕ ↦ if k ≤ (n : ℝ) then t ^ n / (n.factorial : ℝ) else 0 := by
  refine (Real.summable_pow_div_factorial |t|).of_norm_bounded fun n ↦ ?_
  split_ifs
  · rw [norm_div, norm_pow, Real.norm_natCast]
    rfl
  · simp [div_nonneg (pow_nonneg (abs_nonneg t) n) (Nat.cast_nonneg _)]

lemma expTail_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℝ) : 0 ≤ expTail t k :=
  tsum_nonneg fun n ↦ by
    split_ifs
    · exact div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)
    · exact le_rfl

lemma expTail_zero_right (t : ℝ) : expTail t 0 = Real.exp t := by
  have heq : (fun n : ℕ ↦ if (0 : ℝ) ≤ (n : ℝ) then t ^ n / (n.factorial : ℝ) else 0) =
      fun n : ℕ ↦ t ^ n / (n.factorial : ℝ) := by
    ext n; simp
  rw [expTail_def, heq, real_exp_eq_tsum]

lemma expTail_zero_left {k : ℝ} (hk : 0 < k) : expTail 0 k = 0 := by
  have hfun : ∀ n : ℕ,
      (if k ≤ (n : ℝ) then (0 : ℝ) ^ n / (n.factorial : ℝ) else 0) = 0 := by
    intro n
    split_ifs with hkn
    · have hn : n ≠ 0 := by
        rintro rfl
        simp at hkn
        linarith
      simp [zero_pow hn]
    · rfl
  rw [expTail_def, tsum_congr hfun, tsum_zero]

lemma expTail_le_exp {t : ℝ} (ht : 0 ≤ t) (k : ℝ) : expTail t k ≤ Real.exp t := by
  rw [expTail_def, real_exp_eq_tsum]
  refine (summable_expTail t k).tsum_le_tsum (fun n ↦ ?_) (Real.summable_pow_div_factorial t)
  split_ifs
  · exact le_rfl
  · exact div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)

lemma expTail_le_exp_sub_one {t k : ℝ} (ht : 0 ≤ t) (hk : 0 < k) :
    expTail t k ≤ Real.exp t - 1 := by
  have hadd : 1 + expTail t k ≤ Real.exp t := by
    rw [real_exp_eq_tsum, (Real.summable_pow_div_factorial t).tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_le_add_iff_left]
    have hshift : expTail t k = ∑' n : ℕ,
        if k ≤ ((n + 1 : ℕ) : ℝ) then t ^ (n + 1) / ((n + 1).factorial : ℝ) else 0 := by
      rw [expTail_def, (summable_expTail t k).tsum_eq_zero_add]
      have h0 : ¬ k ≤ ((0 : ℕ) : ℝ) := not_le.mpr (by simpa using hk)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, zero_add]
    rw [hshift]
    have hsum1 : Summable fun n : ℕ ↦ t ^ (n + 1) / ((n + 1).factorial : ℝ) :=
      (Real.summable_pow_div_factorial t).comp_injective Nat.succ_injective
    have hsum2 : Summable fun n : ℕ ↦
        if k ≤ ((n + 1 : ℕ) : ℝ) then t ^ (n + 1) / ((n + 1).factorial : ℝ) else 0 :=
      (summable_expTail t k).comp_injective Nat.succ_injective
    refine hsum2.tsum_le_tsum (fun n ↦ ?_) hsum1
    split_ifs
    · exact le_rfl
    · exact div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)
  linarith

lemma expTail_mono_left {s t k : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    expTail s k ≤ expTail t k := by
  refine (summable_expTail s k).tsum_le_tsum (fun n ↦ ?_) (summable_expTail t k)
  split_ifs
  · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hst n) (Nat.cast_nonneg _)
  · exact le_rfl

lemma expTail_antitone_right {t k₁ k₂ : ℝ} (ht : 0 ≤ t) (hk : k₁ ≤ k₂) :
    expTail t k₂ ≤ expTail t k₁ := by
  refine (summable_expTail t k₂).tsum_le_tsum (fun n ↦ ?_) (summable_expTail t k₁)
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (hk.trans h2) h1
  · exact div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Exact polynomial-remainder representation of `expTail t k`. -/
lemma expTail_eq_exp_sub_sum (t k : ℝ) :
    expTail t k = Real.exp t - ∑ n ∈ Finset.range (Nat.ceil k), t ^ n / (n.factorial : ℝ) := by
  have hsplit : Real.exp t =
      (∑ n ∈ Finset.range (Nat.ceil k), t ^ n / (n.factorial : ℝ)) +
        ∑' n : ℕ, t ^ (n + Nat.ceil k) / ((n + Nat.ceil k).factorial : ℝ) := by
    rw [real_exp_eq_tsum, ← (Real.summable_pow_div_factorial t).sum_add_tsum_nat_add (Nat.ceil k)]
  have hshift : expTail t k =
      ∑' n : ℕ, t ^ (n + Nat.ceil k) / ((n + Nat.ceil k).factorial : ℝ) := by
    have h0 : ∑ n ∈ Finset.range (Nat.ceil k),
        (if k ≤ (n : ℝ) then t ^ n / (n.factorial : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hn_lt : n < Nat.ceil k := Finset.mem_range.mp hn
      have hnot : ¬ k ≤ (n : ℝ) := by
        intro hkn
        exact absurd (Nat.ceil_le.mpr hkn) (not_le_of_gt hn_lt)
      simp [hnot]
    have hrest : (fun n : ℕ ↦
        if k ≤ ((n + Nat.ceil k : ℕ) : ℝ) then
          t ^ (n + Nat.ceil k) / ((n + Nat.ceil k).factorial : ℝ) else 0) =
        fun n : ℕ ↦ t ^ (n + Nat.ceil k) / ((n + Nat.ceil k).factorial : ℝ) := by
      ext n
      have hle : k ≤ ((n + Nat.ceil k : ℕ) : ℝ) := by
        have : k ≤ (Nat.ceil k : ℝ) := Nat.le_ceil k
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hle h
    rw [expTail_def, ← (summable_expTail t k).sum_add_tsum_nat_add (Nat.ceil k), h0, zero_add,
      hrest]
  linarith

/-- Integral shift identity `(562)`: `∫ s in 0..t, E_{v s}(k) = v⁻¹ E_{v t}(k + 1)`. -/
lemma integral_expTail_eq {v t k : ℝ} (hv : 0 < v) (hk : 0 ≤ k) :
    ∫ s in (0 : ℝ)..t, expTail (v * s) k = v⁻¹ * expTail (v * t) (k + 1) := by
  let m : ℕ := Nat.ceil k
  have hm1 : Nat.ceil (k + 1) = m + 1 := Nat.ceil_add_one hk
  let F : ℝ → ℝ := fun s ↦ v⁻¹ * expTail (v * s) (k + 1)
  have hF_eq : ∀ s : ℝ, F s = v⁻¹ * (Real.exp (v * s) -
      ∑ n ∈ Finset.range (m + 1), (v * s) ^ n / (n.factorial : ℝ)) := fun s ↦ by
    dsimp [F]
    rw [expTail_eq_exp_sub_sum (v * s) (k + 1), hm1]
  have hf_eq : ∀ s : ℝ, expTail (v * s) k = Real.exp (v * s) -
      ∑ n ∈ Finset.range m, (v * s) ^ n / (n.factorial : ℝ) := fun s ↦
    expTail_eq_exp_sub_sum (v * s) k
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt F (expTail (v * s) k) s := fun s _ ↦ by
    have hfun : F = fun u ↦ v⁻¹ * (Real.exp (v * u) -
        ∑ n ∈ Finset.range (m + 1), (v * u) ^ n / (n.factorial : ℝ)) := funext hF_eq
    rw [hfun, hf_eq s]
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (v * u)) (Real.exp (v * s) * v) s := by
      have hc := (Real.hasDerivAt_exp (v * s)).comp s ((hasDerivAt_id s).const_mul v)
      refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ rfl) |>.congr_deriv ?_
      ring
    have hpoly : HasDerivAt
        (fun u : ℝ ↦ ∑ n ∈ Finset.range (m + 1), (v * u) ^ n / (n.factorial : ℝ))
        (v * ∑ n ∈ Finset.range m, (v * s) ^ n / (n.factorial : ℝ)) s := by
      have hterm : ∀ n ∈ Finset.range (m + 1),
          HasDerivAt (fun u : ℝ ↦ (v * u) ^ n / (n.factorial : ℝ))
            (if n = 0 then 0 else v * (v * s) ^ (n - 1) / ((n - 1).factorial : ℝ)) s := by
        intro n _
        cases n with
        | zero =>
          simpa using hasDerivAt_const s (1 : ℝ)
        | succ n =>
          have hmul : HasDerivAt (fun u : ℝ ↦ v * u) (v * 1) s := (hasDerivAt_id s).const_mul v
          have hp := hmul.fun_pow' (n + 1)
          have hp' : HasDerivAt (fun u : ℝ ↦ (v * u) ^ (n + 1) / ((n + 1).factorial : ℝ))
              ((∑ i ∈ Finset.range (n + 1),
                (v * s) ^ (n - i) * (v * 1) * (v * s) ^ i) / ((n + 1).factorial : ℝ)) s :=
            hp.div_const _
          refine hp'.congr_deriv ?_
          have hsum_eq : ∑ i ∈ Finset.range (n + 1),
              (v * s) ^ (n - i) * (v * 1) * (v * s) ^ i =
              ((n + 1 : ℕ) : ℝ) * (v * s) ^ n * v := by
            have hterm_eq : ∀ i ∈ Finset.range (n + 1),
                (v * s) ^ (n - i) * (v * 1) * (v * s) ^ i = (v * s) ^ n * v := by
              intro i hi
              have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              calc (v * s) ^ (n - i) * (v * 1) * (v * s) ^ i
                  = ((v * s) ^ (n - i) * (v * s) ^ i) * v := by ring
                _ = (v * s) ^ (n - i + i) * v := by rw [← pow_add]
                _ = (v * s) ^ n * v := by rw [Nat.sub_add_cancel hin]
            rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
          rw [hsum_eq]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [Nat.factorial_succ]
          push_cast
          field_simp
      have hsum := HasDerivAt.fun_sum hterm
      refine hsum.congr_deriv ?_
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      ring
    have hdiff := (hexp.sub hpoly).const_mul v⁻¹
    refine hdiff.congr_deriv ?_
    field_simp [hv.ne']
  have hpoly_cont : ∀ r : ℕ, Continuous
      fun s : ℝ ↦ ∑ n ∈ Finset.range r, (v * s) ^ n / (n.factorial : ℝ) := by
    intro r
    induction r with
    | zero => simp [continuous_const]
    | succ r ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (((continuous_const.mul continuous_id).pow _).div_const _)
  have hcont : Continuous fun s : ℝ ↦ expTail (v * s) k := by
    have : (fun s : ℝ ↦ expTail (v * s) k) =
        fun s ↦ Real.exp (v * s) - ∑ n ∈ Finset.range m, (v * s) ^ n / (n.factorial : ℝ) :=
      funext hf_eq
    rw [this]
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub (hpoly_cont m)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  have hF0 : F 0 = 0 := by
    dsimp [F]
    rw [mul_zero, expTail_zero_left (by linarith), mul_zero]
  simp [F, hF0]

/-- Tail-exponential bound `(663)`: for `0 < d`, `0 ≤ v`, `0 ≤ t`, `0 < R`,
`E_{vt}(d/R) ≤ v * e^{-d/R} * t * e^{e v t + 1}`. -/
lemma expTail_le_mul_exp_add_one {d v t R : ℝ} (hd : 0 < d) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hR : 0 < R) :
    expTail (v * t) (d / R) ≤
      v * Real.exp (-d / R) * t * Real.exp (Real.exp 1 * v * t + 1) := by
  have h1 : expTail (v * t) (d / R) ≤
      Real.exp (-d / R) * (Real.exp (Real.exp 1 * (v * t)) - 1) := by
    have heq : Real.exp (-d / R) * (Real.exp (Real.exp 1 * (v * t)) - 1) =
        ∑' n : ℕ, if 1 ≤ n then
          Real.exp (-d / R) * ((Real.exp 1 * (v * t)) ^ n / (n.factorial : ℝ)) else 0 := by
      have hterm : (fun n : ℕ ↦
            if 1 ≤ n then Real.exp (-d / R) * ((Real.exp 1 * (v * t)) ^ n / (n.factorial : ℝ))
            else 0) =
          fun n : ℕ ↦ Real.exp (-d / R) *
            (if (1 : ℝ) ≤ (n : ℝ) then (Real.exp 1 * (v * t)) ^ n / (n.factorial : ℝ) else 0) := by
        ext n
        by_cases hn : 1 ≤ n
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          simp [hn, this]
        · have : ¬ (1 : ℝ) ≤ (n : ℝ) := fun h ↦ hn (by exact_mod_cast h)
          simp [hn, this]
      rw [hterm, tsum_mul_left, ← expTail_def, expTail_eq_exp_sub_sum (Real.exp 1 * (v * t)) 1]
      simp
    rw [heq, expTail_def]
    refine (summable_expTail (v * t) (d / R)).tsum_le_tsum (fun n ↦ ?_) ?_
    · split_ifs with hkn hn1
      · have hexp_ge : 1 ≤ Real.exp ((n : ℝ) - d / R) :=
          Real.one_le_exp (sub_nonneg.mpr hkn)
        have hvt0 : 0 ≤ (v * t) ^ n / (n.factorial : ℝ) :=
          div_nonneg (pow_nonneg (mul_nonneg hv ht) n) (Nat.cast_nonneg _)
        calc (v * t) ^ n / (n.factorial : ℝ)
            ≤ Real.exp ((n : ℝ) - d / R) * ((v * t) ^ n / (n.factorial : ℝ)) :=
              le_mul_of_one_le_left hvt0 hexp_ge
          _ = Real.exp (-d / R) * ((Real.exp 1 ^ n * (v * t) ^ n) / (n.factorial : ℝ)) := by
              rw [← Real.exp_nat_mul, mul_one, sub_eq_neg_add, Real.exp_add, neg_div]
              ring
          _ = Real.exp (-d / R) * ((Real.exp 1 * (v * t)) ^ n / (n.factorial : ℝ)) := by
              ring
      · exfalso
        have hn0 : n = 0 := by omega
        subst hn0
        simp only [Nat.cast_zero] at hkn
        linarith [div_pos hd hR]
      · exact mul_nonneg (Real.exp_pos _).le
          (div_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hv ht)) n)
            (Nat.cast_nonneg _))
      · exact le_rfl
    · refine ((Real.summable_pow_div_factorial (Real.exp 1 * (v * t))).mul_left
          (Real.exp (-d / R))).of_norm_bounded fun n ↦ ?_
      have hnn : 0 ≤ Real.exp (-d / R) * ((Real.exp 1 * (v * t)) ^ n / (n.factorial : ℝ)) :=
        mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg hv ht)) n) (Nat.cast_nonneg _))
      split_ifs
      · rw [Real.norm_of_nonneg hnn]
      · simpa using hnn
  have h2 : Real.exp (Real.exp 1 * (v * t)) - 1 ≤
      Real.exp 1 * (v * t) * Real.exp (Real.exp 1 * (v * t)) := by
    have h1x : 1 - Real.exp 1 * (v * t) ≤ Real.exp (-(Real.exp 1 * (v * t))) := by
      linarith [Real.add_one_le_exp (-(Real.exp 1 * (v * t)))]
    have hmul := mul_le_mul_of_nonneg_right h1x (Real.exp_pos (Real.exp 1 * (v * t))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_mul, one_mul] at hmul
    linarith
  have h3 : Real.exp (-d / R) * (Real.exp 1 * (v * t) * Real.exp (Real.exp 1 * (v * t))) =
      v * Real.exp (-d / R) * t * Real.exp (Real.exp 1 * v * t + 1) := by
    rw [Real.exp_add]
    ring
  calc expTail (v * t) (d / R)
      ≤ Real.exp (-d / R) * (Real.exp (Real.exp 1 * (v * t)) - 1) := h1
    _ ≤ Real.exp (-d / R) * (Real.exp 1 * (v * t) * Real.exp (Real.exp 1 * (v * t))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = v * Real.exp (-d / R) * t * Real.exp (Real.exp 1 * v * t + 1) := h3

/-- Tail-exponential bound `(680)`/`(854)`: for `0 ≤ r`, `0 ≤ v`, `0 ≤ t`, `0 < R`,
`E_{vt}(1 + r/R) ≤ e^{-r/R} * v * t * e^{e v t}`. -/
lemma expTail_one_add_le {r v t R : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (ht : 0 ≤ t) (hR : 0 < R) :
    expTail (v * t) (1 + r / R) ≤
      Real.exp (-r / R) * v * t * Real.exp (Real.exp 1 * v * t) := by
  have h1 : expTail (v * t) (1 + r / R) ≤
      Real.exp (-1 - r / R) * (Real.exp (Real.exp 1 * (v * t)) - 1) := by
    have heq : Real.exp (-1 - r / R) * (Real.exp (Real.exp 1 * (v * t)) - 1) =
        ∑' n : ℕ, if 1 ≤ n then
          Real.exp (-1 - r / R) * ((Real.exp 1 * (v * t)) ^ n / (n.factorial : ℝ)) else 0 := by
      have hterm : (fun n : ℕ ↦
            if 1 ≤ n then Real.exp (-1 - r / R) * ((Real.exp 1 * (v * t)) ^ n / (n.factorial : ℝ))
            else 0) =
          fun n : ℕ ↦ Real.exp (-1 - r / R) *
            (if (1 : ℝ) ≤ (n : ℝ) then (Real.exp 1 * (v * t)) ^ n / (n.factorial : ℝ) else 0) := by
        ext n
        by_cases hn : 1 ≤ n
        · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          simp [hn, this]
        · have : ¬ (1 : ℝ) ≤ (n : ℝ) := fun h ↦ hn (by exact_mod_cast h)
          simp [hn, this]
      rw [hterm, tsum_mul_left, ← expTail_def, expTail_eq_exp_sub_sum (Real.exp 1 * (v * t)) 1]
      simp
    rw [heq, expTail_def]
    refine (summable_expTail (v * t) (1 + r / R)).tsum_le_tsum (fun n ↦ ?_) ?_
    · split_ifs with hkn hn1
      · have hexp_ge : 1 ≤ Real.exp ((n : ℝ) - (1 + r / R)) :=
          Real.one_le_exp (sub_nonneg.mpr hkn)
        have hvt0 : 0 ≤ (v * t) ^ n / (n.factorial : ℝ) :=
          div_nonneg (pow_nonneg (mul_nonneg hv ht) n) (Nat.cast_nonneg _)
        calc (v * t) ^ n / (n.factorial : ℝ)
            ≤ Real.exp ((n : ℝ) - (1 + r / R)) * ((v * t) ^ n / (n.factorial : ℝ)) :=
              le_mul_of_one_le_left hvt0 hexp_ge
          _ = Real.exp (-1 - r / R) * ((Real.exp 1 ^ n * (v * t) ^ n) / (n.factorial : ℝ)) := by
              rw [← Real.exp_nat_mul, mul_one,
                show (n : ℝ) - (1 + r / R) = (-1 - r / R) + (n : ℝ) by ring, Real.exp_add]
              ring
          _ = Real.exp (-1 - r / R) * ((Real.exp 1 * (v * t)) ^ n / (n.factorial : ℝ)) := by
              ring
      · exfalso
        have hn0 : n = 0 := by omega
        subst hn0
        simp only [Nat.cast_zero] at hkn
        linarith [div_nonneg hr hR.le]
      · exact mul_nonneg (Real.exp_pos _).le
          (div_nonneg (pow_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hv ht)) n)
            (Nat.cast_nonneg _))
      · exact le_rfl
    · refine ((Real.summable_pow_div_factorial (Real.exp 1 * (v * t))).mul_left
          (Real.exp (-1 - r / R))).of_norm_bounded fun n ↦ ?_
      have hnn : 0 ≤ Real.exp (-1 - r / R) * ((Real.exp 1 * (v * t)) ^ n / (n.factorial : ℝ)) :=
        mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg hv ht)) n) (Nat.cast_nonneg _))
      split_ifs
      · rw [Real.norm_of_nonneg hnn]
      · simpa using hnn
  have h2 : Real.exp (Real.exp 1 * (v * t)) - 1 ≤
      Real.exp 1 * (v * t) * Real.exp (Real.exp 1 * (v * t)) := by
    have h1x : 1 - Real.exp 1 * (v * t) ≤ Real.exp (-(Real.exp 1 * (v * t))) := by
      linarith [Real.add_one_le_exp (-(Real.exp 1 * (v * t)))]
    have hmul := mul_le_mul_of_nonneg_right h1x (Real.exp_pos (Real.exp 1 * (v * t))).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, sub_mul, one_mul] at hmul
    linarith
  have h3 : Real.exp (-1 - r / R) *
        (Real.exp 1 * (v * t) * Real.exp (Real.exp 1 * (v * t))) =
      Real.exp (-r / R) * v * t * Real.exp (Real.exp 1 * v * t) := by
    have he : Real.exp (-1 - r / R) * Real.exp 1 = Real.exp (-r / R) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc Real.exp (-1 - r / R) * (Real.exp 1 * (v * t) * Real.exp (Real.exp 1 * (v * t)))
        = (Real.exp (-1 - r / R) * Real.exp 1) * v * t * Real.exp (Real.exp 1 * v * t) := by
            ring_nf
      _ = Real.exp (-r / R) * v * t * Real.exp (Real.exp 1 * v * t) := by rw [he]
  calc expTail (v * t) (1 + r / R)
      ≤ Real.exp (-1 - r / R) * (Real.exp (Real.exp 1 * (v * t)) - 1) := h1
    _ ≤ Real.exp (-1 - r / R) * (Real.exp 1 * (v * t) * Real.exp (Real.exp 1 * (v * t))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (-r / R) * v * t * Real.exp (Real.exp 1 * v * t) := h3

/-- Strong finite-range tail bound `(483)`:
`E_u(m) ≤ (e * u)^m * exp (-m * log m + u)` for all `u ≥ 0`, `m : ℕ`. -/
lemma expTail_le_strong {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    expTail u m ≤ (Real.exp 1 * u) ^ m * Real.exp (-(m : ℝ) * Real.log m + u) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [expTail_zero_right]
  have h1 : expTail u m ≤ u ^ m / (m.factorial : ℝ) * Real.exp u := by
    have heq : u ^ m / (m.factorial : ℝ) * Real.exp u =
        ∑' k : ℕ, u ^ m / (m.factorial : ℝ) * (u ^ k / (k.factorial : ℝ)) := by
      rw [real_exp_eq_tsum, tsum_mul_left]
    have hshift : expTail u m = ∑' k : ℕ, u ^ (k + m) / ((k + m).factorial : ℝ) := by
      rw [expTail_eq_exp_sub_sum u m, Nat.ceil_natCast]
      have hsplit : Real.exp u =
          (∑ n ∈ Finset.range m, u ^ n / (n.factorial : ℝ)) +
            ∑' k : ℕ, u ^ (k + m) / ((k + m).factorial : ℝ) := by
        rw [real_exp_eq_tsum, ← (Real.summable_pow_div_factorial u).sum_add_tsum_nat_add m]
      linarith
    rw [heq, hshift]
    have hsum1 : Summable fun k : ℕ ↦ u ^ (k + m) / ((k + m).factorial : ℝ) :=
      (Real.summable_pow_div_factorial u).comp_injective (add_left_injective m)
    have hsum2 : Summable fun k : ℕ ↦ u ^ m / (m.factorial : ℝ) * (u ^ k / (k.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial u).mul_left _
    refine hsum1.tsum_le_tsum (fun k ↦ ?_) hsum2
    have hfac : m.factorial * k.factorial ≤ (k + m).factorial := by
      have hch : 1 ≤ Nat.choose (k + m) m :=
        Nat.choose_pos (Nat.le_add_left m k)
      have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m k)
      rw [Nat.add_sub_cancel] at hmul
      nlinarith
    have hpow : u ^ (k + m) = u ^ m * u ^ k := by rw [pow_add, mul_comm]
    rw [hpow, ← mul_div_mul_comm]
    refine div_le_div_of_nonneg_left (mul_nonneg (pow_nonneg hu m) (pow_nonneg hu k))
      (by positivity) (by exact_mod_cast hfac)
  have hstirling : (m : ℝ) ^ m ≤ Real.exp m * (m.factorial : ℝ) := by
    have hterm : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp m := by
      rw [real_exp_eq_tsum]
      exact (Real.summable_pow_div_factorial (m : ℝ)).le_tsum m
        (fun n _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg m) n) (Nat.cast_nonneg _))
    exact (div_le_iff₀ (by positivity)).mp hterm
  have hlog : Real.exp (-(m : ℝ) * Real.log m) = ((m : ℝ) ^ m)⁻¹ := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [neg_mul, Real.exp_neg, ← Real.rpow_natCast (m : ℝ) m, Real.rpow_def_of_pos hm_pos,
      mul_comm (Real.log m)]
  have hfact_le :
      ((m.factorial : ℝ))⁻¹ ≤ Real.exp (m : ℝ) * Real.exp (-(m : ℝ) * Real.log m) := by
    rw [hlog, ← one_div]
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hm) m
    refine (div_le_iff₀ hfac_pos).mpr ?_
    calc (1 : ℝ) = (m : ℝ) ^ m * ((m : ℝ) ^ m)⁻¹ := (mul_inv_cancel₀ hm_pos.ne').symm
      _ ≤ (Real.exp m * (m.factorial : ℝ)) * ((m : ℝ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right hstirling (inv_nonneg.mpr hm_pos.le)
      _ = Real.exp m * ((m : ℝ) ^ m)⁻¹ * (m.factorial : ℝ) := by ring
  have hprod : u ^ m / (m.factorial : ℝ) * Real.exp u ≤
      (Real.exp 1 * u) ^ m * Real.exp (-(m : ℝ) * Real.log m + u) := by
    have hexp_m : Real.exp 1 ^ m = Real.exp (m : ℝ) := by
      rw [← Real.exp_nat_mul, mul_one]
    calc u ^ m / (m.factorial : ℝ) * Real.exp u
        = (u ^ m * Real.exp u) * ((m.factorial : ℝ))⁻¹ := by ring
      _ ≤ (u ^ m * Real.exp u) * (Real.exp (m : ℝ) * Real.exp (-(m : ℝ) * Real.log m)) :=
          mul_le_mul_of_nonneg_left hfact_le (mul_nonneg (pow_nonneg hu m) (Real.exp_pos _).le)
      _ = (Real.exp 1 * u) ^ m * Real.exp (-(m : ℝ) * Real.log m + u) := by
          rw [mul_pow, hexp_m, Real.exp_add]
          ring
  exact h1.trans hprod

end ExpTail

end Papers.arxiv_2404_17577

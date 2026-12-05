module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "Fast
   ergodicity of rotations on the circle and stability of one-dimensional non-periodic Sturmian
   ground states", arXiv:2401.15736, https://arxiv.org/abs/2401.15736. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15736.Hamiltonian

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Subsequence Energy Density, Sturmian Hamiltonian `H_α`, and Ground States

This module formalizes `Lemma \ref{lemma-density}`, the non-frustrated Sturmian Hamiltonian `H_α`,
its summability for `1 < α`, Sturmian ground-state energy optimality, forbidden-pair energy lower
bounds, and `Remark \ref{remark-density}` of Głodkowski–Miȩkisz (2024) under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2401_15736

/-! ### 1. Energy Density Shift Invariance, `Lemma \ref{lemma-density}`, and Perturbations -/

private lemma isBoundedUnder_le_of_abs_le {u : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |u n| ≤ B) :
    IsBoundedUnder (· ≤ ·) atTop u :=
  ⟨B, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hB n)).2)⟩

private lemma isBoundedUnder_ge_of_abs_le {u : ℕ → ℝ} {B : ℝ} (hB : ∀ n, |u n| ≤ B) :
    IsBoundedUnder (· ≥ ·) atTop u :=
  ⟨-B, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hB n)).1)⟩

private lemma liminf_le_liminf_of_abs_le {u v : ℕ → ℝ} {B₁ B₂ : ℝ}
    (hu : ∀ n, |u n| ≤ B₁) (hv : ∀ n, |v n| ≤ B₂) (h : ∀ᶠ n in atTop, u n ≤ v n) :
    Filter.liminf u atTop ≤ Filter.liminf v atTop :=
  Filter.liminf_le_liminf h (isBoundedUnder_ge_of_abs_le hu)
    (isBoundedUnder_le_of_abs_le hv).isCobounded_ge

private lemma liminf_add_const_of_abs_le {u : ℕ → ℝ} {B : ℝ} (hu : ∀ n, |u n| ≤ B) (c : ℝ) :
    Filter.liminf (fun n ↦ u n + c) atTop = Filter.liminf u atTop + c :=
  liminf_add_const atTop u c (isBoundedUnder_le_of_abs_le hu).isCobounded_ge
    (isBoundedUnder_ge_of_abs_le hu)

private lemma liminf_le_of_abs_le_tendsto_zero {u v : ℕ → ℝ} {B₁ B₂ : ℝ}
    (hu : ∀ n, |u n| ≤ B₁) (hv : ∀ n, |v n| ≤ B₂)
    (hdiff : Tendsto (fun n ↦ u n - v n) atTop (𝓝 0)) :
    Filter.liminf u atTop ≤ Filter.liminf v atTop := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, u n ≤ v n + ε := by
    filter_upwards [Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hdiff) ε hε)] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    linarith [(abs_lt.mp hn).2]
  have hvε : ∀ n, |v n + ε| ≤ B₂ + |ε| := fun n ↦
    (abs_add_le _ _).trans (add_le_add (hv n) le_rfl)
  exact (liminf_le_liminf_of_abs_le hu hvε hev).trans_eq (liminf_add_const_of_abs_le hv ε)

private lemma liminf_eq_of_abs_le_tendsto_zero {u v : ℕ → ℝ} {B₁ B₂ : ℝ}
    (hu : ∀ n, |u n| ≤ B₁) (hv : ∀ n, |v n| ≤ B₂)
    (hdiff : Tendsto (fun n ↦ u n - v n) atTop (𝓝 0)) :
    Filter.liminf u atTop = Filter.liminf v atTop := by
  refine le_antisymm (liminf_le_of_abs_le_tendsto_zero hu hv hdiff)
    (liminf_le_of_abs_le_tendsto_zero hv hu ?_)
  simpa using hdiff.neg

private lemma liminf_nat_div_eq {w : ℕ → ℝ} {B : ℝ} (hw : ∀ m, |w m| ≤ B) {k : ℕ} (hk : 0 < k) :
    Filter.liminf (fun n ↦ w (n / k)) atTop = Filter.liminf w atTop := by
  have hwk : ∀ n, |w (n / k)| ≤ B := fun n ↦ hw (n / k)
  apply le_antisymm
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hev := Filter.eventually_lt_of_lt_liminf hc (isBoundedUnder_ge_of_abs_le hwk)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₀, hN₀⟩ := hev
    refine Filter.le_liminf_of_le (isBoundedUnder_le_of_abs_le hw).isCobounded_ge
      (Filter.eventually_atTop.mpr ⟨N₀, fun m hm ↦ ?_⟩)
    have hmk : N₀ ≤ m * k := hm.trans (Nat.le_mul_of_pos_right m hk)
    have hlt := hN₀ (m * k) hmk
    rw [Nat.mul_div_cancel m hk] at hlt
    exact hlt.le
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    have hev := Filter.eventually_lt_of_lt_liminf hc (isBoundedUnder_ge_of_abs_le hw)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    refine Filter.le_liminf_of_le (isBoundedUnder_le_of_abs_le hwk).isCobounded_ge
      (Filter.eventually_atTop.mpr ⟨M₀ * k, fun n hn ↦ ?_⟩)
    exact (hM₀ (n / k) ((Nat.le_div_iff_mul_le hk).mpr hn)).le

private lemma tendsto_const_div_two_mul_add_one (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / (2 * (n : ℝ) + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (|C| / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hden]
  have hN_le : (N : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlt : |C| < ε * (2 * (n : ℝ) + 1) := by
    have := (div_lt_iff₀ hε).mp (hN.trans_le hN_le)
    linarith
  exact (div_lt_iff₀ hden).mpr hlt

private lemma abs_segmentEnergy_div_le {H : LatticeHamiltonian} {M : ℝ}
    (hM : ∀ i : ℤ, Summable (fun gp : PatternsContaining i ↦ |H.potential gp.1.2|) ∧
      (∑' gp : PatternsContaining i, |H.potential gp.1.2|) < M)
    (X : ℤ → Fin 2) (n : ℕ) :
    |segmentEnergy H X (-(n : ℤ)) (n : ℤ) / (2 * (n : ℝ) + 1)| ≤ M := by
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have habs := abs_segmentEnergy_le hM X (a := -(n : ℤ)) (b := (n : ℤ)) (by omega)
  have hlen : (((n : ℤ) + 1 - -(n : ℤ) : ℤ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
  rw [hlen] at habs
  linarith

/-- Boundedness of `energyDensity`: `|energyDensity H X| ≤ M` when `IsSummable H` with bound `M`. -/
theorem abs_energyDensity_le {H : LatticeHamiltonian} {M : ℝ}
    (hM : ∀ i : ℤ, Summable (fun gp : PatternsContaining i ↦ |H.potential gp.1.2|) ∧
      (∑' gp : PatternsContaining i, |H.potential gp.1.2|) < M)
    (X : ℤ → Fin 2) : |energyDensity H X| ≤ M := by
  rw [energyDensity_def, abs_le]
  have hbdd : ∀ n : ℕ,
      |segmentEnergy H X (-(n : ℤ)) (n : ℤ) / (2 * (n : ℝ) + 1)| ≤ M :=
    abs_segmentEnergy_div_le hM X
  refine ⟨Filter.le_liminf_of_le (isBoundedUnder_le_of_abs_le hbdd).isCobounded_ge
    (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hbdd n)).1), ?_⟩
  exact Filter.liminf_le_of_frequently_le
    (Filter.Eventually.of_forall fun n ↦ (abs_le.mp (hbdd n)).2).frequently
    (isBoundedUnder_ge_of_abs_le hbdd)

/-- For any summable Hamiltonian `H` and positive integer `k > 0`, `energyDensity H X` equals
the subsequence `liminf` along symmetric segments `[-mk, mk]`. -/
theorem energyDensity_eq_liminf_subseq {H : LatticeHamiltonian} (hH : IsSummable H)
    {k : ℕ} (hk : 0 < k) (X : ℤ → Fin 2) :
    energyDensity H X =
      Filter.liminf (fun m : ℕ ↦
        segmentEnergy H X (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ) /
          (2 * ((m * k : ℕ) : ℝ) + 1)) atTop := by
  obtain ⟨M, hM_pos, hM⟩ := Eq.mp (isSummable_def H) hH
  let u : ℕ → ℝ := fun n ↦ segmentEnergy H X (-(n : ℤ)) (n : ℤ) / (2 * (n : ℝ) + 1)
  let w : ℕ → ℝ := fun m ↦ u (m * k)
  have hu : ∀ n, |u n| ≤ M := abs_segmentEnergy_div_le hM X
  have hw : ∀ m, |w m| ≤ M := fun m ↦ hu (m * k)
  have hwk : ∀ n, |w (n / k)| ≤ M := fun n ↦ hw (n / k)
  rw [energyDensity_def, ← liminf_nat_div_eq hw hk]
  refine liminf_eq_of_abs_le_tendsto_zero hu hwk ?_
  refine squeeze_zero_norm (a := fun n : ℕ ↦ (4 * (k : ℝ) * M) / (2 * (n : ℝ) + 1))
    (fun n ↦ ?_) (tendsto_const_div_two_mul_add_one _)
  rw [Real.norm_eq_abs]
  let m : ℕ := n / k
  set mk : ℕ := m * k
  have hmk_le : mk ≤ n := Nat.div_mul_le_self n k
  have hn_lt : n < mk + k := by
    have hdiv := Nat.div_add_mod n k
    rw [Nat.mul_comm] at hdiv
    have hmod := Nat.mod_lt n hk
    dsimp [mk, m]; omega
  have hden_n : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hcollar := abs_segmentEnergy_sub_nested_le hM_pos hM X
    (a₁ := -(mk : ℤ)) (b₁ := (mk : ℤ)) (a₂ := -(n : ℤ)) (b₂ := (n : ℤ))
    (by omega) (by omega) (by omega)
  have hwidth : (((-(mk : ℤ) - -(n : ℤ)) +
      ((n : ℤ) - (mk : ℤ)) : ℤ) : ℝ) ≤ 2 * (k : ℝ) := by
    have : ((-(mk : ℤ) - -(n : ℤ)) + ((n : ℤ) - (mk : ℤ)) : ℤ) ≤ 2 * (k : ℤ) := by omega
    exact_mod_cast this
  have hcol_k : |segmentEnergy H X (-(n : ℤ)) (n : ℤ) -
      segmentEnergy H X (-(mk : ℤ)) (mk : ℤ)| ≤ 2 * (k : ℝ) * M :=
    hcollar.trans (mul_le_mul_of_nonneg_right hwidth hM_pos.le)
  have hdiff_id : u n - w m =
      ((segmentEnergy H X (-(n : ℤ)) (n : ℤ) -
          segmentEnergy H X (-(mk : ℤ)) (mk : ℤ)) +
        w m * (2 * ((mk : ℝ) - (n : ℝ)))) / (2 * (n : ℝ) + 1) := by
    dsimp [u, w, mk]
    have hden_mk : (2 * ((m * k : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden_n.ne', hden_mk]
    ring
  rw [hdiff_id, abs_div, abs_of_pos hden_n]
  refine div_le_div_of_nonneg_right ?_ hden_n.le
  have hrem_abs : |2 * ((mk : ℝ) - (n : ℝ))| ≤ 2 * (k : ℝ) := by
    have h1 : (mk : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmk_le
    have h2 : (n : ℝ) ≤ ((mk + k : ℕ) : ℝ) := by exact_mod_cast hn_lt.le
    rw [Nat.cast_add] at h2
    rw [abs_le]; constructor <;> linarith
  have hwm_bound : |w m * (2 * ((mk : ℝ) - (n : ℝ)))| ≤ M * (2 * (k : ℝ)) := by
    rw [abs_mul]; exact mul_le_mul (hw m) hrem_abs (abs_nonneg _) hM_pos.le
  exact (abs_add_le _ _).trans (by linarith)

/-- Lower bound `c ≤ energyDensity H X` from an eventual lower bound on normalized segment energies
along `[-m*k, m*k]` (`k > 0`) for any summable Hamiltonian `H`. -/
theorem le_energyDensity_of_eventually_ge_subseq {H : LatticeHamiltonian} (hH : IsSummable H)
    {k : ℕ} (hk : 0 < k) {X : ℤ → Fin 2} {c : ℝ}
    (hge : ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
      c - ε ≤ segmentEnergy H X (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ) /
        (2 * ((m * k : ℕ) : ℝ) + 1)) :
    c ≤ energyDensity H X := by
  obtain ⟨M, _, hM⟩ := Eq.mp (isSummable_def H) hH
  let w : ℕ → ℝ := fun m ↦
    segmentEnergy H X (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ) / (2 * ((m * k : ℕ) : ℝ) + 1)
  have hw : ∀ m, |w m| ≤ M := fun m ↦ abs_segmentEnergy_div_le hM X (m * k)
  rw [energyDensity_eq_liminf_subseq hH hk X]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle := Filter.le_liminf_of_le (isBoundedUnder_le_of_abs_le hw).isCobounded_ge (hge ε hε)
  linarith

/-- Shift invariance of `energyDensity` for summable Hamiltonians. -/
theorem energyDensity_shift {H : LatticeHamiltonian} (hH : IsSummable H)
    (X : ℤ → Fin 2) (r : ℤ) :
    energyDensity H (fun i ↦ X (i + r)) = energyDensity H X := by
  obtain ⟨M, hM_pos, hM⟩ := Eq.mp (isSummable_def H) hH
  rw [energyDensity_def, energyDensity_def]
  let R : ℕ := r.natAbs
  have hbdd₁ : ∀ n : ℕ,
      |segmentEnergy H (fun i ↦ X (i + r)) (-(n : ℤ)) (n : ℤ) / (2 * (n : ℝ) + 1)| ≤ M :=
    abs_segmentEnergy_div_le hM _
  have hbdd₂ : ∀ n : ℕ,
      |segmentEnergy H X (-(n : ℤ)) (n : ℤ) / (2 * (n : ℝ) + 1)| ≤ M :=
    abs_segmentEnergy_div_le hM X
  refine liminf_eq_of_abs_le_tendsto_zero hbdd₁ hbdd₂ ?_
  refine squeeze_zero_norm (a := fun n : ℕ ↦ (4 * (R : ℝ) * M) / (2 * (n : ℝ) + 1))
    (fun n ↦ ?_) (tendsto_const_div_two_mul_add_one _)
  rw [Real.norm_eq_abs, segmentEnergy_shift, ← sub_div, abs_div]
  have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  rw [abs_of_pos hden]
  refine div_le_div_of_nonneg_right ?_ hden.le
  have hR_le : -((R : ℕ) : ℤ) ≤ r ∧ r ≤ ((R : ℕ) : ℤ) := by dsimp [R]; omega
  let N : ℤ := (n : ℤ) + (R : ℤ)
  have hc1 := abs_segmentEnergy_sub_nested_le hM_pos hM X
    (a₁ := -(n : ℤ) + r) (b₁ := (n : ℤ) + r) (a₂ := -N) (b₂ := N)
    (by dsimp [N]; omega) (by omega) (by dsimp [N]; omega)
  have hc2 := abs_segmentEnergy_sub_nested_le hM_pos hM X
    (a₁ := -(n : ℤ)) (b₁ := (n : ℤ)) (a₂ := -N) (b₂ := N)
    (by dsimp [N]; omega) (by omega) (by dsimp [N]; omega)
  have hw1 : (((-(n : ℤ) + r - -N) + (N - ((n : ℤ) + r)) : ℤ) : ℝ) = 2 * (R : ℝ) := by
    dsimp [N]; push_cast; ring
  have hw2 : (((-(n : ℤ) - -N) + (N - (n : ℤ)) : ℤ) : ℝ) = 2 * (R : ℝ) := by
    dsimp [N]; push_cast; ring
  rw [hw1] at hc1; rw [hw2] at hc2
  rw [abs_sub_comm] at hc1
  have htri := abs_add_le
    (segmentEnergy H X (-(n : ℤ) + r) ((n : ℤ) + r) - segmentEnergy H X (-N) N)
    (segmentEnergy H X (-N) N - segmentEnergy H X (-(n : ℤ)) (n : ℤ))
  rw [sub_add_sub_cancel] at htri
  linarith

/-- Uniform perturbation bound on `energyDensity` for any configuration `Z : ℤ → Fin 2`. -/
theorem abs_energyDensity_sub_of_isPerturbation {H Htilde : LatticeHamiltonian} {lam : ℝ}
    {P : Finset AnchoredPattern} (hH : IsSummable H) (hp : IsPerturbation H Htilde lam P)
    (Z : ℤ → Fin 2) :
    |energyDensity Htilde Z - energyDensity H Z| ≤ (P.card : ℝ) * lam := by
  have hHt : IsSummable Htilde := IsSummable.of_isPerturbation hH hp
  rcases isPerturbation_iff.mp hp with ⟨_, hp_lt, hp_eq⟩
  obtain ⟨M, _, hM⟩ := Eq.mp (isSummable_def H) hH
  obtain ⟨M', _, hM'⟩ := Eq.mp (isSummable_def Htilde) hHt
  let u : ℕ → ℝ := fun n ↦ segmentEnergy H Z (-(n : ℤ)) (n : ℤ) / (2 * (n : ℝ) + 1)
  let v : ℕ → ℝ := fun n ↦ segmentEnergy Htilde Z (-(n : ℤ)) (n : ℤ) / (2 * (n : ℝ) + 1)
  have hu : ∀ n, |u n| ≤ M := abs_segmentEnergy_div_le hM Z
  have hv : ∀ n, |v n| ≤ M' := abs_segmentEnergy_div_le hM' Z
  have hpt (n : ℕ) : |v n - u n| ≤ (P.card : ℝ) * lam := by
    dsimp [u, v]
    have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    rw [← sub_div, abs_div, abs_of_pos hden, div_le_iff₀ hden,
      segmentEnergy_sub_eq_sum (fun q hq ↦ (hp_eq q hq).symm) Z (-(n : ℤ)) (n : ℤ)]
    calc |∑ p ∈ P, (patternSegmentCount p Z (-(n : ℤ)) (n : ℤ) : ℝ) *
            (Htilde.potential p - H.potential p)|
        ≤ ∑ p ∈ P, |(patternSegmentCount p Z (-(n : ℤ)) (n : ℤ) : ℝ) *
            (Htilde.potential p - H.potential p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ P, (2 * (n : ℝ) + 1) * lam := Finset.sum_le_sum fun p hpP ↦ by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_sub_comm]
          have hcnt := patternSegmentCount_le p Z (-(n : ℤ)) (n : ℤ)
          have hcnt_r : (patternSegmentCount p Z (-(n : ℤ)) (n : ℤ) : ℝ) ≤ 2 * (n : ℝ) + 1 := by
            have : ((patternSegmentCount p Z (-(n : ℤ)) (n : ℤ) : ℕ) : ℤ) ≤
                (n : ℤ) + 1 - -(n : ℤ) := by omega
            have hr : (((n : ℤ) + 1 - -(n : ℤ) : ℤ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
            rw [← hr]; exact_mod_cast this
          exact mul_le_mul hcnt_r (hp_lt p hpP).le (abs_nonneg _) hden.le
      _ = (P.card : ℝ) * lam * (2 * (n : ℝ) + 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [energyDensity_def, energyDensity_def, abs_sub_le_iff]
  let C := (P.card : ℝ) * lam
  have huC : ∀ n, |u n + C| ≤ M + |C| := fun n ↦ (abs_add_le _ _).trans (add_le_add (hu n) le_rfl)
  have hvC : ∀ n, |v n + C| ≤ M' + |C| := fun n ↦ (abs_add_le _ _).trans (add_le_add (hv n) le_rfl)
  constructor
  · have hle := liminf_le_liminf_of_abs_le hv huC
      (Filter.Eventually.of_forall fun n ↦ by linarith [(abs_sub_le_iff.mp (hpt n)).1])
    rw [liminf_add_const_of_abs_le hu C] at hle; linarith
  · have hle := liminf_le_liminf_of_abs_le hu hvC
      (Filter.Eventually.of_forall fun n ↦ by linarith [(abs_sub_le_iff.mp (hpt n)).2])
    rw [liminf_add_const_of_abs_le hv C] at hle; linarith

/-- Exact perturbation energy-density shift on any Sturmian sequence `W` generated by irrational
`ψ ∈ (0, 1)`: the finite-range perturbation contributes the equilibrium pattern-frequency sum. -/
theorem energyDensity_perturbation_eq_of_isGeneratedBy {H Htilde : LatticeHamiltonian}
    {lam : ℝ} {P : Finset AnchoredPattern} (hH : IsSummable H)
    (hp : IsPerturbation H Htilde lam P) {ψ : ℝ} (hψ : ψ ∈ Set.Ioo (0 : ℝ) 1)
    (hψ_irr : Irrational ψ) {W : ℤ → Fin 2} (hW : IsGeneratedBy ψ W) :
    energyDensity Htilde W = energyDensity H W +
      ∑ p ∈ P, (Htilde.potential p - H.potential p) * cylinderFreq ψ p.support p.config := by
  have hHt : IsSummable Htilde := IsSummable.of_isPerturbation hH hp
  rcases isPerturbation_iff.mp hp with ⟨_, _, hp_eq⟩
  obtain ⟨M, _, hM⟩ := Eq.mp (isSummable_def H) hH
  obtain ⟨M', _, hM'⟩ := Eq.mp (isSummable_def Htilde) hHt
  let u : ℕ → ℝ := fun n ↦ segmentEnergy H W (-(n : ℤ)) (n : ℤ) / (2 * (n : ℝ) + 1)
  let v : ℕ → ℝ := fun n ↦ segmentEnergy Htilde W (-(n : ℤ)) (n : ℤ) / (2 * (n : ℝ) + 1)
  let c : ℝ := ∑ p ∈ P, (Htilde.potential p - H.potential p) * cylinderFreq ψ p.support p.config
  have hu : ∀ n, |u n| ≤ M := abs_segmentEnergy_div_le hM W
  have hv : ∀ n, |v n| ≤ M' := abs_segmentEnergy_div_le hM' W
  have huc : ∀ n, |u n + c| ≤ M + |c| := fun n ↦ (abs_add_le _ _).trans (add_le_add (hu n) le_rfl)
  have hterm_tendsto (p : AnchoredPattern) :
      Tendsto (fun n : ℕ ↦ (patternSegmentCount p W (-(n : ℤ)) (n : ℤ) : ℝ) /
        (2 * (n : ℝ) + 1)) atTop (𝓝 (cylinderFreq ψ p.support p.config)) := by
    obtain ⟨C, hC⟩ := sturmian_cylinder_discrepancy hψ hψ_irr p.support p.config
    have hC_nn : 0 ≤ C := (abs_nonneg _).trans (hC W hW 0 0)
    have hdiff : Tendsto (fun n : ℕ ↦
        (patternSegmentCount p W (-(n : ℤ)) (n : ℤ) : ℝ) / (2 * (n : ℝ) + 1) -
          cylinderFreq ψ p.support p.config) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ (C + (p.maxOffset : ℝ)) / (2 * (n : ℝ) + 1))
        ?_ (tendsto_const_div_two_mul_add_one _)
      rw [Filter.eventually_atTop]
      refine ⟨p.maxOffset, fun n hn ↦ ?_⟩
      rw [Real.norm_eq_abs, patternSegmentCount_eq_cylinderCount]
      set L : ℕ := ((n : ℤ) + 1 - -(n : ℤ) - (p.maxOffset : ℤ)).toNat
      have hL_eq : (L : ℝ) = (2 * (n : ℝ) + 1) - (p.maxOffset : ℝ) := by
        have hnat : (L : ℤ) = 2 * (n : ℤ) + 1 - (p.maxOffset : ℤ) := by dsimp [L]; omega
        exact_mod_cast hnat
      have hden : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      rw [show (cylinderCount p.support p.config W (-(n : ℤ)) L : ℝ) / (2 * (n : ℝ) + 1) -
          cylinderFreq ψ p.support p.config =
        (((cylinderCount p.support p.config W (-(n : ℤ)) L : ℝ) -
            (L : ℝ) * cylinderFreq ψ p.support p.config) -
          (p.maxOffset : ℝ) * cylinderFreq ψ p.support p.config) / (2 * (n : ℝ) + 1) by
        rw [hL_eq]; field_simp [hden.ne']; ring, abs_div, abs_of_pos hden]
      refine div_le_div_of_nonneg_right ?_ hden.le
      have hfreq01 : |cylinderFreq ψ p.support p.config| ≤ 1 :=
        abs_le.mpr ⟨by linarith [cylinderFreq_nonneg ψ p.support p.config],
          cylinderFreq_le_one ψ p.support p.config⟩
      have hm_le : |(p.maxOffset : ℝ) * cylinderFreq ψ p.support p.config| ≤
          (p.maxOffset : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) hfreq01
      exact (abs_sub _ _).trans (add_le_add (hC W hW (-(n : ℤ)) L) hm_le)
    simpa using hdiff.add_const (cylinderFreq ψ p.support p.config)
  have hsum_tendsto : Tendsto (fun n : ℕ ↦ v n - u n) atTop (𝓝 c) := by
    have heq : (fun n : ℕ ↦ v n - u n) = fun n : ℕ ↦
        ∑ p ∈ P, (Htilde.potential p - H.potential p) *
          ((patternSegmentCount p W (-(n : ℤ)) (n : ℤ) : ℝ) / (2 * (n : ℝ) + 1)) := by
      ext n; dsimp [u, v]
      rw [← sub_div, segmentEnergy_sub_eq_sum (fun q hq ↦ (hp_eq q hq).symm), Finset.sum_div]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [heq]; dsimp [c]
    have hfin : ∀ Q : Finset AnchoredPattern, Tendsto (fun n : ℕ ↦
        ∑ p ∈ Q, (Htilde.potential p - H.potential p) *
          ((patternSegmentCount p W (-(n : ℤ)) (n : ℤ) : ℝ) / (2 * (n : ℝ) + 1))) atTop
        (𝓝 (∑ p ∈ Q,
          (Htilde.potential p - H.potential p) * cylinderFreq ψ p.support p.config)) := by
      intro Q; classical
      induction Q using Finset.induction with
      | empty => simp
      | insert p S' hpS ih =>
        simp only [Finset.sum_insert hpS]
        exact ((hterm_tendsto p).const_mul _).add ih
    exact hfin P
  have hdiff0 : Tendsto (fun n : ℕ ↦ v n - (u n + c)) atTop (𝓝 0) := by
    simpa [sub_add_eq_sub_sub] using hsum_tendsto.sub_const c
  rw [energyDensity_def, energyDensity_def,
    liminf_eq_of_abs_le_tendsto_zero hv huc hdiff0, liminf_add_const_of_abs_le hu c]

/-! ### 2. Sturmian Hamiltonian `H_α`, Ground States, and `Remark \ref{remark-density}` -/

/-- `zeroRunBound φ` is always positive. -/
theorem zeroRunBound_pos (φ : ℝ) : 0 < zeroRunBound φ := by
  rw [zeroRunBound_def]; omega

/-- Predicate identifying `pairOnePattern n hn` for `n ∈ forbiddenDistances φ`. -/
def IsForbiddenPairPattern (φ : ℝ) (p : AnchoredPattern) : Prop :=
  ∃ (n : ℕ) (hn : 0 < n), n ∈ forbiddenDistances φ ∧ p = pairOnePattern n hn

/-- Non-frustrated Sturmian Hamiltonian `H_α`: assigns energy `1 / n ^ α` to each pair of `1`'s
at forbidden distance `n ∈ forbiddenDistances φ`, energy `1` to `zeroRunBound φ` consecutive `0`'s,
and `0` to all other patterns. -/
noncomputable def sturmianHamiltonian (φ α : ℝ) : LatticeHamiltonian where
  potential p := by
    classical
    exact if p = zeroRunPattern (zeroRunBound φ) (zeroRunBound_pos φ) then 1
      else if IsForbiddenPairPattern φ p then 1 / (p.maxOffset : ℝ) ^ α
      else 0

/-- Potential of `sturmianHamiltonian φ α` on `zeroRunPattern (zeroRunBound φ)` is `1`. -/
@[simp]
theorem sturmianHamiltonian_zeroRun (φ α : ℝ) :
    (sturmianHamiltonian φ α).potential
      (zeroRunPattern (zeroRunBound φ) (zeroRunBound_pos φ)) = 1 := by
  classical simp [sturmianHamiltonian]

/-- Potential of `sturmianHamiltonian φ α` on `pairOnePattern n hn` when
`n ∈ forbiddenDistances φ`. -/
theorem sturmianHamiltonian_pairOne_of_mem (φ α : ℝ) {n : ℕ} (hn : 0 < n)
    (hmem : n ∈ forbiddenDistances φ) :
    (sturmianHamiltonian φ α).potential (pairOnePattern n hn) = 1 / (n : ℝ) ^ α := by
  classical
  have hne := pairOnePattern_ne_zeroRunPattern n hn (zeroRunBound φ) (zeroRunBound_pos φ)
  have hex : IsForbiddenPairPattern φ (pairOnePattern n hn) := ⟨n, hn, hmem, rfl⟩
  simp [sturmianHamiltonian, hne, hex]

/-- Potential of `sturmianHamiltonian φ α` on `pairOnePattern n hn` when
`n ∉ forbiddenDistances φ`. -/
theorem sturmianHamiltonian_pairOne_of_not_mem (φ α : ℝ) {n : ℕ} (hn : 0 < n)
    (hnot : n ∉ forbiddenDistances φ) :
    (sturmianHamiltonian φ α).potential (pairOnePattern n hn) = 0 := by
  classical
  have hne := pairOnePattern_ne_zeroRunPattern n hn (zeroRunBound φ) (zeroRunBound_pos φ)
  have hno : ¬ IsForbiddenPairPattern φ (pairOnePattern n hn) := by
    rintro ⟨m, hm, hm_mem, heq⟩
    rw [pairOnePattern_inj] at heq
    subst heq; exact hnot hm_mem
  simp [sturmianHamiltonian, hne, hno]

/-- Every pattern potential of `sturmianHamiltonian φ α` is nonnegative. -/
theorem sturmianHamiltonian_potential_nonneg (φ α : ℝ) (p : AnchoredPattern) :
    0 ≤ (sturmianHamiltonian φ α).potential p := by
  classical
  dsimp [sturmianHamiltonian]
  split_ifs
  · norm_num
  · positivity
  · norm_num

/-- For `1 < α`, `sturmianHamiltonian φ α` is summable. -/
theorem isSummable_sturmianHamiltonian {φ α : ℝ} (hα : 1 < α) :
    IsSummable (sturmianHamiltonian φ α) := by
  classical
  rw [isSummable_iff_summable_card_mul]
  have hpser : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ α) :=
    Real.summable_one_div_nat_rpow.mpr hα
  let S₁ : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ α
  have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun n ↦ by positivity
  let p₀ := zeroRunPattern (zeroRunBound φ) (zeroRunBound_pos φ)
  refine summable_of_sum_le (c := (zeroRunBound φ : ℝ) + 2 * S₁)
    (fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) fun P ↦ ?_
  let P_pair := P.filter (fun p ↦ IsForbiddenPairPattern φ p)
  have hsub_zero : ∑ p ∈ P, (p.support.card : ℝ) * |(sturmianHamiltonian φ α).potential p| ≤
      (zeroRunBound φ : ℝ) + ∑ p ∈ P_pair, 2 * (1 / (p.maxOffset : ℝ) ^ α) := by
    have hsplit : ∑ p ∈ P, (p.support.card : ℝ) * |(sturmianHamiltonian φ α).potential p| ≤
        (if p₀ ∈ P then (zeroRunBound φ : ℝ) else 0) +
          ∑ p ∈ P_pair, 2 * (1 / (p.maxOffset : ℝ) ^ α) := by
      have hp0_card : (p₀.support.card : ℝ) = zeroRunBound φ := by
        dsimp [p₀]; rw [support_zeroRunPattern, Finset.card_range]
      calc ∑ p ∈ P, (p.support.card : ℝ) * |(sturmianHamiltonian φ α).potential p|
          ≤ ∑ p ∈ P, ((if p = p₀ then (zeroRunBound φ : ℝ) else 0) +
              if IsForbiddenPairPattern φ p then 2 * (1 / (p.maxOffset : ℝ) ^ α) else 0) :=
            Finset.sum_le_sum fun p _ ↦ by
              rw [abs_of_nonneg (sturmianHamiltonian_potential_nonneg φ α p)]
              by_cases hp0 : p = p₀
              · subst hp0
                rw [sturmianHamiltonian_zeroRun, mul_one, hp0_card]
                have hnn : (0 : ℝ) ≤ 2 * (1 / (p₀.maxOffset : ℝ) ^ α) := by positivity
                simp only [↓reduceIte]; split_ifs <;> linarith
              · by_cases hfp : IsForbiddenPairPattern φ p
                · rcases hfp with ⟨n, hn, hmem, rfl⟩
                  have hex : IsForbiddenPairPattern φ (pairOnePattern n hn) := ⟨n, hn, hmem, rfl⟩
                  rw [sturmianHamiltonian_pairOne_of_mem φ α hn hmem, card_support_pairOnePattern,
                    maxOffset_pairOnePattern]
                  simp [hp0, hex]
                · have hpot0 : (sturmianHamiltonian φ α).potential p = 0 := by
                    dsimp [sturmianHamiltonian]; simp [p₀] at hp0; simp [hp0, hfp]
                  simp [hp0, hfp, hpot0]
        _ = (if p₀ ∈ P then (zeroRunBound φ : ℝ) else 0) +
              ∑ p ∈ P_pair, 2 * (1 / (p.maxOffset : ℝ) ^ α) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' P p₀, Finset.sum_filter]
    have hif_le : (if p₀ ∈ P then (zeroRunBound φ : ℝ) else 0) ≤ zeroRunBound φ := by
      split_ifs
      · exact le_rfl
      · exact Nat.cast_nonneg _
    linarith
  have hinj : Set.InjOn AnchoredPattern.maxOffset (P_pair : Set AnchoredPattern) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases (Finset.mem_filter.mp hp₁).2 with ⟨n₁, hn₁, -, rfl⟩
    rcases (Finset.mem_filter.mp hp₂).2 with ⟨n₂, hn₂, -, rfl⟩
    simp only [maxOffset_pairOnePattern] at heq
    subst heq; rfl
  have hpair_le : ∑ p ∈ P_pair, 2 * (1 / (p.maxOffset : ℝ) ^ α) ≤ 2 * S₁ := by
    rw [← Finset.mul_sum,
      ← Finset.sum_image (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ α) (fun x hx y hy h ↦ hinj hx hy h)]
    exact mul_le_mul_of_nonneg_left
      (hpser.sum_le_tsum (P_pair.image AnchoredPattern.maxOffset) fun _ _ ↦ by positivity)
      (by norm_num)
  linarith

/-- Nonnegativity of `segmentEnergy (sturmianHamiltonian φ α)` on every segment. -/
theorem segmentEnergy_sturmianHamiltonian_nonneg (φ α : ℝ) (X : ℤ → Fin 2) (a b : ℤ) :
    0 ≤ segmentEnergy (sturmianHamiltonian φ α) X a b := by
  rw [segmentEnergy_def]
  split_ifs with hab
  · exact Finset.sum_nonneg fun p _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sturmianHamiltonian_potential_nonneg φ α p)
  · exact le_rfl

/-- Nonnegativity of `energyDensity (sturmianHamiltonian φ α)` for `1 < α`. -/
theorem energyDensity_sturmianHamiltonian_nonneg {φ α : ℝ} (hα : 1 < α) (Y : ℤ → Fin 2) :
    0 ≤ energyDensity (sturmianHamiltonian φ α) Y := by
  obtain ⟨M, _, hM⟩ :=
    Eq.mp (isSummable_def _) (isSummable_sturmianHamiltonian (φ := φ) hα)
  rw [energyDensity_def]
  have hbdd := abs_segmentEnergy_div_le hM Y
  refine Filter.le_liminf_of_le (isBoundedUnder_le_of_abs_le hbdd).isCobounded_ge
    (Filter.Eventually.of_forall fun n ↦ ?_)
  exact div_nonneg (segmentEnergy_sturmianHamiltonian_nonneg φ α Y _ _) (by positivity)

/-- Every Sturmian word generated by `φ ∈ (1/2, 1)` has zero segment energy for
`sturmianHamiltonian φ α`. -/
theorem segmentEnergy_sturmianHamiltonian_eq_zero_of_isGeneratedBy {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (1 / 2 : ℝ) 1) (α : ℝ)
    {X : ℤ → Fin 2} (hX : IsGeneratedBy φ X) (a b : ℤ) :
    segmentEnergy (sturmianHamiltonian φ α) X a b = 0 := by
  classical
  have havoid := isGeneratedBy_avoids_zeroRun_and_forbiddenDistances hφ hX
  rw [segmentEnergy_def]
  split_ifs with hab; swap; · rfl
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp0 : p = zeroRunPattern (zeroRunBound φ) (zeroRunBound_pos φ)
  · subst hp0
    have hcnt0 : patternSegmentCount
        (zeroRunPattern (zeroRunBound φ) (zeroRunBound_pos φ)) X a b = 0 := by
      rw [patternSegmentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _ ⟨_, hm⟩
      rw [matchesCylinder_zeroRunPattern] at hm
      exact havoid.1 g hm
    simp [hcnt0]
  · by_cases hfp : IsForbiddenPairPattern φ p
    · rcases hfp with ⟨n, hn, hmem, rfl⟩
      have hcnt0 : patternSegmentCount (pairOnePattern n hn) X a b = 0 := by
        rw [patternSegmentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g _ ⟨_, hm⟩
        rw [matchesCylinder_pairOnePattern] at hm
        exact havoid.2 g n hmem hm
      simp [hcnt0]
    · have hpot0 : (sturmianHamiltonian φ α).potential p = 0 := by
        dsimp [sturmianHamiltonian]; simp [hp0, hfp]
      simp [hpot0]

/-- Every Sturmian word generated by `φ ∈ (1/2, 1)` has zero asymptotic energy density for
`sturmianHamiltonian φ α`. -/
theorem energyDensity_sturmianHamiltonian_eq_zero_of_isGeneratedBy {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (1 / 2 : ℝ) 1) (α : ℝ)
    {X : ℤ → Fin 2} (hX : IsGeneratedBy φ X) :
    energyDensity (sturmianHamiltonian φ α) X = 0 := by
  rw [energyDensity_def]
  simp [segmentEnergy_sturmianHamiltonian_eq_zero_of_isGeneratedBy hφ α hX,
    Filter.liminf_const]

/-- Ground-state energy minimization: any Sturmian word `X` generated by `φ ∈ (1/2, 1)`
minimizes `energyDensity (sturmianHamiltonian φ α)` over `{0, 1}^ℤ` when `1 < α`. -/
theorem sturmian_minimizes_energyDensity {φ α : ℝ} (hφ : φ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (hα : 1 < α) {X : ℤ → Fin 2} (hX : IsGeneratedBy φ X)
    (Y : ℤ → Fin 2) :
    energyDensity (sturmianHamiltonian φ α) X ≤ energyDensity (sturmianHamiltonian φ α) Y := by
  rw [energyDensity_sturmianHamiltonian_eq_zero_of_isGeneratedBy hφ α hX]
  exact energyDensity_sturmianHamiltonian_nonneg hα Y

/-- Lower bound on `segmentEnergy (sturmianHamiltonian φ α)` by the count of forbidden `0`-runs. -/
theorem segmentEnergy_sturmianHamiltonian_ge_zeroRunCount (φ α : ℝ) (Y : ℤ → Fin 2)
    {a b : ℤ} (hab : a ≤ b) :
    (patternSegmentCount (zeroRunPattern (zeroRunBound φ) (zeroRunBound_pos φ)) Y a b : ℝ) ≤
      segmentEnergy (sturmianHamiltonian φ α) Y a b := by
  let p₀ := zeroRunPattern (zeroRunBound φ) (zeroRunBound_pos φ)
  by_cases hmem : p₀ ∈ anchoredPatternsUpTo (b - a).toNat
  · rw [segmentEnergy_def, ite_eq_left_iff.mpr fun h ↦ absurd hab h]
    have hsingle := Finset.single_le_sum
      (f := fun p : AnchoredPattern ↦
        (patternSegmentCount p Y a b : ℝ) * (sturmianHamiltonian φ α).potential p)
      (fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (sturmianHamiltonian_potential_nonneg φ α p))
      hmem
    simpa [p₀] using hsingle
  · rw [mem_anchoredPatternsUpTo, not_le] at hmem
    have hgt : b < a + (p₀.maxOffset : ℤ) := by omega
    rw [patternSegmentCount_eq_zero_of_gt hgt, Nat.cast_zero]
    exact segmentEnergy_sturmianHamiltonian_nonneg φ α Y a b

/-- Lower bound on `segmentEnergy (sturmianHamiltonian φ α) Y a b` from any finite set `S` of
forbidden `1`-pairs `(u, v)` contained in `[a, b]`. -/
theorem segmentEnergy_sturmianHamiltonian_ge_sum_forbiddenPairs (φ α : ℝ)
    (Y : ℤ → Fin 2) {a b : ℤ} (hab : a ≤ b) (S : Finset (ℤ × ℤ))
    (hS : ∀ uv ∈ S, a ≤ uv.1 ∧ uv.1 < uv.2 ∧ uv.2 ≤ b ∧
      (uv.2 - uv.1).toNat ∈ forbiddenDistances φ ∧ Y uv.1 = 1 ∧ Y uv.2 = 1) :
    (∑ uv ∈ S, (1 : ℝ) / (((uv.2 - uv.1).toNat : ℕ) : ℝ) ^ α) ≤
      segmentEnergy (sturmianHamiltonian φ α) Y a b := by
  classical
  let dists : Finset ℕ := S.image (fun uv ↦ (uv.2 - uv.1).toNat)
  have hpart : ∑ uv ∈ S, (1 : ℝ) / (((uv.2 - uv.1).toNat : ℕ) : ℝ) ^ α =
      ∑ n ∈ dists, ((S.filter (fun uv ↦ (uv.2 - uv.1).toNat = n)).card : ℝ) *
        (1 / (n : ℝ) ^ α) := by
    have hdisj : (dists : Set ℕ).PairwiseDisjoint
        (fun n ↦ S.filter (fun uv ↦ (uv.2 - uv.1).toNat = n)) := by
      intro n₁ _ n₂ _ hne
      refine Finset.disjoint_left.mpr fun uv huv₁ huv₂ ↦ hne ?_
      exact (Finset.mem_filter.mp huv₁).2.symm.trans (Finset.mem_filter.mp huv₂).2
    have hbi : dists.biUnion (fun n ↦ S.filter (fun uv ↦ (uv.2 - uv.1).toNat = n)) = S := by
      ext uv
      constructor
      · intro h
        rcases Finset.mem_biUnion.mp h with ⟨n, -, huv⟩
        exact (Finset.mem_filter.mp huv).1
      · intro h
        exact Finset.mem_biUnion.mpr ⟨(uv.2 - uv.1).toNat,
          Finset.mem_image_of_mem _ h, Finset.mem_filter.mpr ⟨h, rfl⟩⟩
    conv_lhs => rw [← hbi, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_congr rfl fun uv huv ↦ by rw [(Finset.mem_filter.mp huv).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hpart, segmentEnergy_def, ite_eq_left_iff.mpr fun h ↦ absurd hab h]
  have hd_props (n : ℕ) (hn : n ∈ dists) :
      0 < n ∧ n ≤ (b - a).toNat ∧ n ∈ forbiddenDistances φ := by
    rcases Finset.mem_image.mp hn with ⟨uv, huv, rfl⟩
    obtain ⟨hau, huv_lt, hvb, hforb, -, -⟩ := hS uv huv
    exact ⟨by omega, by omega, hforb⟩
  let mkPat (x : {n : ℕ // n ∈ dists}) : AnchoredPattern :=
    pairOnePattern x.1 (hd_props x.1 x.2).1
  have hmk_inj : Function.Injective mkPat := fun x₁ x₂ h ↦
    Subtype.ext (pairOnePattern_inj.mp h)
  have hmk_sub : dists.attach.image mkPat ⊆ anchoredPatternsUpTo (b - a).toNat := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, -, rfl⟩
    rw [mem_anchoredPatternsUpTo]
    simpa [mkPat] using (hd_props x.1 x.2).2.1
  calc ∑ n ∈ dists, ((S.filter (fun uv ↦ (uv.2 - uv.1).toNat = n)).card : ℝ) * (1 / (n : ℝ) ^ α)
      = ∑ x ∈ dists.attach,
          ((S.filter (fun uv ↦ (uv.2 - uv.1).toNat = x.1)).card : ℝ) * (1 / (x.1 : ℝ) ^ α) :=
        (Finset.sum_attach dists _).symm
    _ ≤ ∑ x ∈ dists.attach,
          (patternSegmentCount (mkPat x) Y a b : ℝ) *
            (sturmianHamiltonian φ α).potential (mkPat x) := Finset.sum_le_sum fun x _ ↦ by
        dsimp [mkPat]
        rw [sturmianHamiltonian_pairOne_of_mem φ α (hd_props x.1 x.2).1 (hd_props x.1 x.2).2.2]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : (S.filter (fun uv ↦ (uv.2 - uv.1).toNat = x.1)).card ≤
            patternSegmentCount (pairOnePattern x.1 (hd_props x.1 x.2).1) Y a b := by
          rw [patternSegmentCount_def]
          refine Finset.card_le_card_of_injOn Prod.fst
            (fun uv huv ↦ ?_) (fun uv₁ h₁ uv₂ h₂ heq ↦ ?_)
          · rw [Finset.mem_coe, Finset.mem_filter] at huv
            obtain ⟨huvS, hdist⟩ := huv
            obtain ⟨hau, huv_lt, hvb, -, hu1, hv1⟩ := hS uv huvS
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc,
              AnchoredPattern.support_in_Icc_iff, maxOffset_pairOnePattern,
              matchesCylinder_pairOnePattern]
            have huv_eq : uv.1 + (x.1 : ℤ) = uv.2 := by omega
            exact ⟨⟨hau, by omega⟩, ⟨hau, by omega⟩, hu1, huv_eq.symm ▸ hv1⟩
          · rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
            have hlt₁ := (hS uv₁ h₁.1).2.1
            have hlt₂ := (hS uv₂ h₂.1).2.1
            exact Prod.ext heq (by omega)
        exact_mod_cast hcard
    _ = ∑ p ∈ dists.attach.image mkPat,
          (patternSegmentCount p Y a b : ℝ) * (sturmianHamiltonian φ α).potential p := by
        rw [Finset.sum_image (fun x _ y _ h ↦ hmk_inj h)]
    _ ≤ ∑ p ∈ anchoredPatternsUpTo (b - a).toNat,
          (patternSegmentCount p Y a b : ℝ) * (sturmianHamiltonian φ α).potential p :=
        Finset.sum_le_sum_of_subset_of_nonneg hmk_sub fun p _ _ ↦
          mul_nonneg (Nat.cast_nonneg _) (sturmianHamiltonian_potential_nonneg φ α p)

/-- If a `k`-periodic configuration `Y` (`k > 0`) has at most `k / (2 * zeroRunBound φ)` symbols
equal to `1` per period `[1, k]`, then its energy density in `sturmianHamiltonian φ α` (`1 < α`)
is at least `1 / 2`. -/
theorem energyDensity_sturmianHamiltonian_ge_half_of_low_ones {φ α : ℝ} (hα : 1 < α)
    {Y : ℤ → Fin 2} {k : ℕ} (hk : 0 < k) (hper : ∀ i : ℤ, Y (i + (k : ℤ)) = Y i)
    (hlow : (((Finset.Icc 1 (k : ℤ)).filter (fun j ↦ Y j = 1)).card : ℝ) ≤
      (k : ℝ) / (2 * (zeroRunBound φ : ℝ))) :
    (1 / 2 : ℝ) ≤ energyDensity (sturmianHamiltonian φ α) Y := by
  classical
  have hH : IsSummable (sturmianHamiltonian φ α) := isSummable_sturmianHamiltonian hα
  let m₀ : ℕ := zeroRunBound φ
  have hm₀ : 0 < m₀ := zeroRunBound_pos φ
  let N₁ : ℕ := ((Finset.Icc 1 (k : ℤ)).filter (fun j ↦ Y j = 1)).card
  have hN₁_mul : (m₀ : ℝ) * (N₁ : ℝ) ≤ (k : ℝ) / 2 := by
    have hm₀_pos : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
    have := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hm₀_pos)).mp hlow
    dsimp [N₁, m₀] at this ⊢; linarith
  have hper_zsmul : ∀ (s : ℤ) (i : ℤ), Y (i + s * (k : ℤ)) = Y i := by
    intro s
    induction s using Int.induction_on with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [show i + ((n : ℤ) + 1) * (k : ℤ) = (i + (n : ℤ) * (k : ℤ)) + (k : ℤ) by ring,
        hper, ih]
    | pred n ih =>
      intro i
      have hprev := ih (i - (k : ℤ))
      rw [show (i - (k : ℤ)) + -(n : ℤ) * (k : ℤ) = i + (-(n : ℤ) - 1) * (k : ℤ) by ring] at hprev
      rw [hprev, ← hper (i - (k : ℤ)), sub_add_cancel]
  have hblock_ones (s : ℤ) :
      ((Finset.Icc (s * (k : ℤ) + 1) ((s + 1) * (k : ℤ))).filter (fun j ↦ Y j = 1)).card = N₁ := by
    dsimp [N₁]
    refine Finset.card_bij (fun j _ ↦ j - s * (k : ℤ)) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨by linarith [hj.1.1], by linarith [hj.1.2]⟩, ?_⟩
      have heq := hper_zsmul s (j - s * (k : ℤ))
      rw [sub_add_cancel] at heq
      exact heq.symm.trans hj.2
    · intro j₁ _ j₂ _ h; omega
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      refine ⟨r + s * (k : ℤ), ?_, by ring⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by linarith [hr.1.1], by linarith [hr.1.2]⟩, (hper_zsmul s r).trans hr.2⟩
  have hseg_ones (m : ℕ) :
      ((Finset.Icc (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ)).filter (fun j ↦ Y j = 1)).card ≤
        2 * m * N₁ + 1 := by
    let blocks : Finset ℤ := Finset.Icc (-(m : ℤ)) ((m : ℤ) - 1)
    let cover : Finset ℤ := insert (-((m * k : ℕ) : ℤ))
      (blocks.biUnion fun s ↦
        (Finset.Icc (s * (k : ℤ) + 1) ((s + 1) * (k : ℤ))).filter (fun j ↦ Y j = 1))
    have hsub : (Finset.Icc (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ)).filter (fun j ↦ Y j = 1) ⊆
        cover := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rcases eq_or_lt_of_le hj.1.1 with rfl | hgt
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_)
        let s : ℤ := (j - 1) / (k : ℤ)
        have hk_z : (0 : ℤ) < k := by exact_mod_cast hk
        have hdiv := Int.mul_ediv_add_emod (j - 1) (k : ℤ)
        have hmod0 := Int.emod_nonneg (j - 1) hk_z.ne'
        have hmod1 := Int.emod_lt_of_pos (j - 1) hk_z
        refine ⟨s, Finset.mem_Icc.mpr ⟨?_, ?_⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hj.2⟩⟩
        · dsimp [s]
          have hge : -(m : ℤ) * (k : ℤ) ≤ j - 1 := by push_cast at hgt; linarith
          nlinarith
        · dsimp [s]
          have hle : j - 1 < (m : ℤ) * (k : ℤ) := by push_cast at hj; linarith [hj.1.2]
          nlinarith
        · dsimp [s]; linarith
        · dsimp [s]; linarith
    calc ((Finset.Icc (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ)).filter (fun j ↦ Y j = 1)).card
        ≤ cover.card := Finset.card_le_card hsub
      _ ≤ (blocks.biUnion fun s ↦
            (Finset.Icc (s * (k : ℤ) + 1) ((s + 1) * (k : ℤ))).filter
              (fun j ↦ Y j = 1)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ s ∈ blocks,
            ((Finset.Icc (s * (k : ℤ) + 1) ((s + 1) * (k : ℤ))).filter
              (fun j ↦ Y j = 1)).card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le 1
      _ = blocks.card * N₁ + 1 := by simp [hblock_ones]
      _ = 2 * m * N₁ + 1 := by
          have hb : blocks.card = 2 * m := by
            dsimp [blocks]; rw [Int.card_Icc]; omega
          rw [hb]
  have hzero_lb (m : ℕ) (hm : m₀ ≤ m) :
      (m : ℝ) * (k : ℝ) - 2 * (m₀ : ℝ) ≤
        segmentEnergy (sturmianHamiltonian φ α) Y (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ) := by
    set mk : ℕ := m * k
    have hm_le_mk : m ≤ mk := Nat.le_mul_of_pos_right m hk
    have hm₀_le_mk : m₀ ≤ mk := hm.trans hm_le_mk
    let a : ℤ := -(mk : ℤ)
    let b : ℤ := (mk : ℤ)
    have hab : a ≤ b := by dsimp [a, b]; omega
    let starts : Finset ℤ := Finset.Icc a (b - ((m₀ - 1 : ℕ) : ℤ))
    let p₀ := zeroRunPattern m₀ hm₀
    let good := starts.filter (fun g ↦ MatchesCylinder p₀.support p₀.config Y g)
    let bad := starts.filter (fun g ↦ ¬ MatchesCylinder p₀.support p₀.config Y g)
    have hcard_split : starts.card = good.card + bad.card :=
      (Finset.card_filter_add_card_filter_not _).symm
    have hgood_eq : good.card = patternSegmentCount p₀ Y a b := by
      rw [patternSegmentCount_def]
      congr 1; ext g
      simp only [good, starts, Finset.mem_filter, Finset.mem_Icc,
        AnchoredPattern.support_in_Icc_iff, p₀, maxOffset_zeroRunPattern m₀ hm₀]
      constructor
      · rintro ⟨⟨hag, hgb⟩, hm⟩
        exact ⟨⟨hag, by dsimp [a, b] at hag hgb ⊢; omega⟩,
          ⟨hag, by dsimp [a, b] at hag hgb ⊢; omega⟩, hm⟩
      · rintro ⟨_, ⟨hag, hgb⟩, hm⟩
        exact ⟨⟨hag, by dsimp [a, b] at hag hgb ⊢; omega⟩, hm⟩
    let onesSet := (Finset.Icc a b).filter (fun u ↦ Y u = 1)
    have hbad_sub : bad ⊆ onesSet.biUnion (fun u ↦
        (Finset.range m₀).image (fun j : ℕ ↦ u - (j : ℤ))) := by
      intro g hg
      rw [Finset.mem_filter] at hg
      rcases hg with ⟨hg_st, hnot_m⟩
      rw [Finset.mem_Icc] at hg_st
      dsimp [p₀] at hnot_m
      rw [matchesCylinder_zeroRunPattern m₀ hm₀] at hnot_m
      push Not at hnot_m
      rcases hnot_m with ⟨j, hj⟩
      have hY1 : Y (g + (j : ℤ)) = 1 := by
        have hfin : Y (g + (j : ℤ)) = 0 ∨ Y (g + (j : ℤ)) = 1 :=
          match Y (g + (j : ℤ)) with | 0 => Or.inl rfl | 1 => Or.inr rfl
        exact hfin.resolve_left hj
      refine Finset.mem_biUnion.mpr ⟨g + (j : ℤ),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hY1⟩,
        Finset.mem_image.mpr ⟨j.1, Finset.mem_range.mpr j.2, by omega⟩⟩
      have := j.2; omega
    have hbad_le : bad.card ≤ onesSet.card * m₀ :=
      (Finset.card_le_card hbad_sub).trans
        (Finset.card_biUnion_le.trans (by
          calc ∑ u ∈ onesSet, ((Finset.range m₀).image (fun j : ℕ ↦ u - (j : ℤ))).card
              ≤ ∑ _u ∈ onesSet, (Finset.range m₀).card :=
                Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
            _ = onesSet.card * m₀ := by simp))
    have hst_card : starts.card = 2 * mk + 1 - (m₀ - 1) := by
      dsimp [starts, a, b]
      rw [Int.card_Icc]
      omega
    have hgood_r : (2 * (m : ℝ) * (k : ℝ) + 1 - ((m₀ : ℝ) - 1)) -
        ((2 * (m : ℝ) * (N₁ : ℝ) + 1) * (m₀ : ℝ)) ≤ (good.card : ℝ) := by
      have hnat_ineq : starts.card ≤ good.card + (2 * m * N₁ + 1) * m₀ := by
        have ho : onesSet.card ≤ 2 * m * N₁ + 1 := hseg_ones m
        have : bad.card ≤ (2 * m * N₁ + 1) * m₀ := hbad_le.trans (Nat.mul_le_mul_right m₀ ho)
        omega
      have hr : (starts.card : ℝ) ≤ (good.card : ℝ) + ((2 * m * N₁ + 1) * m₀ : ℕ) := by
        exact_mod_cast hnat_ineq
      have hst_r : (starts.card : ℝ) = 2 * (m : ℝ) * (k : ℝ) + 1 - ((m₀ : ℝ) - 1) := by
        rw [hst_card]
        have hm1 : m₀ - 1 ≤ 2 * mk + 1 := by omega
        rw [Nat.cast_sub hm1, Nat.cast_sub hm₀]
        dsimp [mk]; push_cast; ring
      rw [hst_r] at hr
      push_cast at hr
      linarith
    have hgood_ge : (m : ℝ) * (k : ℝ) - 2 * (m₀ : ℝ) ≤ (good.card : ℝ) := by
      have h2 : 2 * (m : ℝ) * ((m₀ : ℝ) * (N₁ : ℝ)) ≤ (m : ℝ) * (k : ℝ) := by
        nlinarith [hN₁_mul, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      nlinarith [hgood_r, h2, show (1 : ℝ) ≤ m₀ by exact_mod_cast hm₀]
    exact hgood_ge.trans ((by rw [hgood_eq] : (good.card : ℝ) =
      (patternSegmentCount p₀ Y a b : ℝ)).trans_le
        (segmentEnergy_sturmianHamiltonian_ge_zeroRunCount φ α Y hab))
  refine le_energyDensity_of_eventually_ge_subseq hH hk fun ε hε ↦ ?_
  have hrem_t : Tendsto (fun m : ℕ ↦ (2 * (m₀ : ℝ) + 1 / 2) / (2 * ((m * k : ℕ) : ℝ) + 1))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ ↦ (2 * (m₀ : ℝ) + 1 / 2) / (2 * (m : ℝ) + 1))
      (fun m ↦ ?_) (tendsto_const_div_two_mul_add_one _)
    rw [Real.norm_eq_abs, abs_div]
    have h1 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have h2 : 2 * (m : ℝ) + 1 ≤ 2 * ((m * k : ℕ) : ℝ) + 1 := by
      have : m ≤ m * k := Nat.le_mul_of_pos_right m hk
      have hr : (m : ℝ) ≤ (m * k : ℕ) := by exact_mod_cast this
      linarith
    rw [abs_of_pos (by positivity), abs_of_pos (h1.trans_le h2)]
    exact div_le_div_of_nonneg_left (by positivity) h1 h2
  rcases (Metric.tendsto_atTop.mp hrem_t) ε hε with ⟨M₁, hM₁⟩
  refine Filter.eventually_atTop.mpr ⟨max m₀ M₁, fun m hm ↦ ?_⟩
  have hm_m₀ : m₀ ≤ m := (le_max_left _ _).trans hm
  have hm_M₁ : M₁ ≤ m := (le_max_right _ _).trans hm
  have hlt_ε := hM₁ m hm_M₁
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hlt_ε
  have hden : (0 : ℝ) < 2 * ((m * k : ℕ) : ℝ) + 1 := by positivity
  have hlb := div_le_div_of_nonneg_right (hzero_lb m hm_m₀) hden.le
  have hid : ((m : ℝ) * (k : ℝ) - 2 * (m₀ : ℝ)) / (2 * ((m * k : ℕ) : ℝ) + 1) =
      1 / 2 - (2 * (m₀ : ℝ) + 1 / 2) / (2 * ((m * k : ℕ) : ℝ) + 1) := by
    push_cast; field_simp [hden.ne']; ring
  linarith

end Papers.arxiv_2401_15736

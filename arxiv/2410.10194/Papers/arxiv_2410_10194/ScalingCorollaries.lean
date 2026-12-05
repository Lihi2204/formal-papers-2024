module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouédyn Baspin, Dominic Williamson, "Wire
   Codes", arXiv:2410.10194, https://arxiv.org/abs/2410.10194, DOI:
   https://doi.org/10.22331/q-2026-04-24-2083. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10194.LatticeWireCodes
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Scaling and BPT-Saturation Corollaries (Sections 1.1, 2.3, 2.4)

This module proves the quantitative parameter-transfer corollaries of Baspin and Williamson
(*Wire Codes*, `arXiv:2410.10194`), unifying the 2D (`wire_code_2d`) and $D \ge 3$
(`wire_code_high_dim`) wire-code constructions across all dimensions $D \ge 2$ and transferring
good qLDPC parameters and congestion-routable expander parameters unconditionally under standard
Lean axioms:

1. **Unified $D$-dimensional wire code (`wire_code_any_dim`)**: for every dimension $D \ge 2$ and
   every LDPC stabilizer code `C` on $n \ge 1$ qubits with no empty checks, max weight
   $\omega \ge 1$, and max degree $\delta \ge 1$, constructs a weight-3, multi-qubit-degree-3
   subsystem code local on a $D$-dimensional hypercubic grid with constant density
   $\rho_D(\omega, \delta)$, $n_{\mathrm{wire}}^{D-1} \le C_D(\delta) \, n^D$ (i.e.,
   $n_{\mathrm{wire}} \le C_D(\delta)^{1/(D-1)} n^{D/(D-1)}$),
   $k_{\mathrm{wire}} = k_{\mathrm{in}}$, and $d_{\mathrm{in}} \le \omega \, d_{\mathrm{wire}}$.
2. **Corollary `cor:SubsystemBPTSaturation` & Section 2.3 Corollary
   (`wire_code_bpt_saturation_transfer`)**: transfers any linear-rate, linear-distance qLDPC input
   code ($r_k n \le k_{\mathrm{in}}$, $r_d n \le d_{\mathrm{in}}$) to a $D$-dimensional local
   weight-3, degree-3 subsystem code saturating Bravyi's bound
   $k_{\mathrm{wire}} \, d_{\mathrm{wire}}^{1/(D-1)} \ge c_{\mathrm{BPT}} \, n_{\mathrm{wire}}$
   (and both $k_{\mathrm{wire}} = \Omega(n_{\mathrm{wire}}^{(D-1)/D})$ and
   $d_{\mathrm{wire}} = \Omega(n_{\mathrm{wire}}^{(D-1)/D})$) for all $D \ge 2$.
3. **Section 1.1 Multi-Block Corollary (`wire_code_multiblock_bpt_saturation`)**: stacks $B \ge 1$
   disjoint copies of a $D$-dimensional wire code along the $D$-th coordinate axis inside a single
   $D$-dimensional hypercubic grid, preserving weight 3, degree 3, constant vertex density, and
   exact Bravyi BPT saturation
   $k_{\mathrm{tot}} \, d_{\mathrm{tot}}^{1/(D-1)} \ge c \, n_{\mathrm{tot}}$ with arbitrary
   trade-off parameter $\alpha \in [0, 1]$ ($k_{\mathrm{tot}} = \Omega(N^{1 - \alpha / D})$,
   $d_{\mathrm{tot}} = \Omega(N^{\alpha (D - 1) / D})$).
4. **Corollary `cor:expander-wire-codes` (`expander_wire_code_scaling_transfer`)**: transfers any
   bounded-degree $C_{\mathrm{cong}}$-congestion-routable graph (`IsCongestionRoutable`) with
   terminal set $V'$ and any good qLDPC code fitting in $V'$ to a local weight-3, degree-3
   subsystem code with parameters $n_{\mathrm{wire}} \le \rho N$,
   $k_{\mathrm{wire}} \ge r_k n_{\mathrm{in}}$, and
   $d_{\mathrm{wire}} \ge (r_d / \omega) n_{\mathrm{in}}$.

## Main definitions

* `Papers.arxiv_2410_10194.ceilRoot`: minimal positive integer $m \ge 1$ satisfying $n \le m^d$.
* `Papers.arxiv_2410_10194.wireDimOverheadConst`: explicit $D$-dimensional qubit-overhead
  constant $C_D(\delta)$ unifying $D = 2$ and $D \ge 3$.
* `Papers.arxiv_2410_10194.wireDimDensityConst`: explicit $D$-dimensional vertex-density
  constant $\rho_D(\omega, \delta)$ unifying $D = 2$ and $D \ge 3$.

## Main results

* `Papers.arxiv_2410_10194.wire_code_any_dim` (unified $D \ge 2$ wire-code theorem).
* `Papers.arxiv_2410_10194.wire_code_bpt_saturation_transfer`
  (**Corollary `cor:SubsystemBPTSaturation`** and Section 2.3 Corollary).
* `Papers.arxiv_2410_10194.wire_code_multiblock_bpt_saturation`
  (Section 1.1 multi-block Corollary with $\alpha \in [0, 1]$ scaling).
* `Papers.arxiv_2410_10194.expander_wire_code_scaling_transfer`
  (**Corollary `cor:expander-wire-codes`**).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.10194`), Section 1.1
(lines 171–187), Section 2.3 (lines 677–705), and Section 2.4 (lines 752–775).
-/

public section

noncomputable section

open Finset InformationTheory.Coding
open scoped BigOperators

universe u v

namespace Papers.arxiv_2410_10194

/-! ### 1. Integer ceiling `d`-th root and dimension-unified constants -/

/-- Minimal positive integer `m ≥ 1` such that `n ≤ m ^ d` (used to choose the `(D - 1)`-dimensional
hypercubic base side length `m = ⌈M^(1/(D-1))⌉`). -/
def ceilRoot (d n : ℕ) : ℕ :=
  if hd : 1 ≤ d then
    Nat.find (⟨max 1 n, le_max_left _ _, by
      have h1 : n ≤ max 1 n := le_max_right 1 n
      have h2 : max 1 n ≤ (max 1 n) ^ d := Nat.le_self_pow (by omega) _
      exact h1.trans h2⟩ : ∃ m : ℕ, 1 ≤ m ∧ n ≤ m ^ d)
  else 1

theorem one_le_ceilRoot (d n : ℕ) : 1 ≤ ceilRoot d n := by
  unfold ceilRoot
  split_ifs with hd
  · exact (Nat.find_spec (⟨max 1 n, le_max_left _ _,
      (le_max_right 1 n).trans (Nat.le_self_pow (by omega) _)⟩ :
      ∃ m : ℕ, 1 ≤ m ∧ n ≤ m ^ d)).1
  · exact le_rfl

theorem le_ceilRoot_pow {d n : ℕ} (hd : 1 ≤ d) : n ≤ (ceilRoot d n) ^ d := by
  unfold ceilRoot
  simp only [hd, ↓reduceDIte]
  exact (Nat.find_spec (⟨max 1 n, le_max_left _ _,
    (le_max_right 1 n).trans (Nat.le_self_pow (by omega) _)⟩ :
    ∃ m : ℕ, 1 ≤ m ∧ n ≤ m ^ d)).2

theorem ceilRoot_pow_le_two_pow_mul {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (ceilRoot d n) ^ d ≤ 2 ^ d * n := by
  set m := ceilRoot d n
  have hm1 : 1 ≤ m := one_le_ceilRoot d n
  rcases Nat.eq_or_lt_of_le hm1 with h1 | h2
  · rw [← h1, one_pow]
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    simpa only [one_mul] using Nat.mul_le_mul hpow hn
  · have hlt_m : m - 1 < m := by omega
    have hspec : ¬ (1 ≤ m - 1 ∧ n ≤ (m - 1) ^ d) := by
      unfold m ceilRoot at hlt_m ⊢
      simp only [hd, ↓reduceDIte] at hlt_m ⊢
      exact Nat.find_min _ hlt_m
    have hprev : (m - 1) ^ d < n := by
      have hm1' : 1 ≤ m - 1 := by omega
      by_contra hge
      exact hspec ⟨hm1', Nat.le_of_not_lt hge⟩
    have hm_le : m ≤ 2 * (m - 1) := by omega
    calc m ^ d
      _ ≤ (2 * (m - 1)) ^ d := Nat.pow_le_pow_left hm_le d
      _ = 2 ^ d * (m - 1) ^ d := Nat.mul_pow 2 (m - 1) d
      _ ≤ 2 ^ d * n := Nat.mul_le_mul_left (2 ^ d) (Nat.le_of_lt hprev)

/-- Explicit $D$-dimensional qubit-overhead constant $C_D(\delta)$ satisfying
$n_{\mathrm{wire}}^{D-1} \le C_D(\delta) \, n^D$ for all $D \ge 2$ and codes with max degree
$\delta \ge 1$ and no empty checks. -/
def wireDimOverheadConst (D δ : ℕ) : ℕ :=
  if D = 2 then 1 + 3 * (2 * δ + 1) * δ
  else 2 ^ (D - 1) * δ * (1 + 12 * thompsonConst D * δ) ^ (D - 1)

/-- Explicit $D$-dimensional vertex-density constant $\rho_D(\omega, \delta)$ unifying
`2 * ω + 7` ($D = 2$) and `1 + δ + ω + (ω * δ + 1) * (2 * D + 1)` ($D \ge 3$). -/
def wireDimDensityConst (D ω δ : ℕ) : ℕ :=
  if D = 2 then 2 * ω + 7
  else 1 + δ + ω + (ω * δ + 1) * (2 * D + 1)

theorem wireDimOverheadConst_pos {D δ : ℕ} (hδ : 1 ≤ δ) : 0 < wireDimOverheadConst D δ := by
  unfold wireDimOverheadConst
  split_ifs
  · omega
  · have h1 : 0 < 2 ^ (D - 1) := by positivity
    have h2 : 0 < (1 + 12 * thompsonConst D * δ) ^ (D - 1) := by positivity
    exact Nat.mul_pos (Nat.mul_pos h1 (by omega)) h2

/-! ### 2. Unified $D$-dimensional wire code (`D ≥ 2`) and BPT saturation -/

/-- Unified $D$-dimensional wire code theorem for **all** dimensions $D \ge 2$ (`thm:2d-wire-codes`
for $D = 2$ and `thm:wire-codes` for $D \ge 3$): any stabilizer code `C` on $n \ge 1$ qubits with no
empty checks, max check weight $\omega \ge 1$, and max qubit degree $\delta \ge 1$ maps to a
weight-3, multi-qubit-degree-3 subsystem code local on a $D$-dimensional hypercubic grid
`gridGraph (D - 1) W H` with vertex density `wireDimDensityConst D ω δ`,
`n_wire ^ (D - 1) ≤ wireDimOverheadConst D δ * n ^ D`, `k_wire = k_in`, and
`d_in ≤ ω * d_wire`. -/
theorem wire_code_any_dim {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : PresentedStabilizerCode ι κ) {D ω δ : ℕ}
    (hD : 2 ≤ D) (hn1 : 1 ≤ Fintype.card ι)
    (hω : C.HasMaxWeight ω) (hω1 : 1 ≤ ω) (hδ : C.HasMaxDegree δ) (hδ1 : 1 ≤ δ)
    (hne : ∀ s : κ, (C.check s).support.Nonempty) :
    ∃ (W H : ℕ) (ι' κ' : Type (max u v)) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ')
      (Cwire : PresentedSubsystemCode ι' κ') (loc : ι' → GridVertex (D - 1) W H),
      (Fintype.card ι') ^ (D - 1) ≤ wireDimOverheadConst D δ * (Fintype.card ι) ^ D ∧
      Cwire.toSubsystemCode.numLogicalQubits = C.toStabilizerCode.numLogicalQubits ∧
      C.toStabilizerCode.minDist ≤ ω * Cwire.toSubsystemCode.minDist ∧
      Cwire.IsLocalOnGraph (gridGraph (D - 1) W H) loc (wireDimDensityConst D ω δ) ∧
      Cwire.HasMaxWeight 3 ∧
      Cwire.HasMaxMultiQubitDegree 3 := by
  have hmc_le : Fintype.card κ ≤ δ * Fintype.card ι :=
    C.card_checks_le_of_no_empty_checks hδ hne
  rcases Nat.eq_or_lt_of_le hD with rfl | hD3
  · -- `D = 2`: instantiate `wire_code_2d`.
    obtain ⟨ι', κ', hFi, hDi, hFk, Cwire, loc, hn_le, _, hk, hd, hloc, hwt, hdeg⟩ :=
      wire_code_2d C hω hω1 hδ
    let W := max 1 (Fintype.card ι * (δ + 1))
    let H := Fintype.card κ
    have hW_eq : W = Fintype.card ι * (δ + 1) := by
      dsimp only [W]
      refine max_eq_right ?_
      have : 1 * 1 ≤ Fintype.card ι * (δ + 1) := Nat.mul_le_mul hn1 (by omega)
      simpa using this
    have hn_quad : Fintype.card ι' ≤ (1 + 3 * (2 * δ + 1) * δ) * (Fintype.card ι) ^ 2 := by
      have hWH : W + H ≤ (2 * δ + 1) * Fintype.card ι := by
        rw [hW_eq]; dsimp only [H]
        have : Fintype.card ι * (δ + 1) + δ * Fintype.card ι = (2 * δ + 1) * Fintype.card ι := by
          ring
        omega
      have h1 : Fintype.card ι ≤ (Fintype.card ι) ^ 2 := by
        simpa [sq] using Nat.mul_le_mul_left (Fintype.card ι) hn1
      have h2 : 3 * (W + H) * δ * Fintype.card ι ≤
          3 * (2 * δ + 1) * δ * (Fintype.card ι) ^ 2 := by
        calc 3 * (W + H) * δ * Fintype.card ι
          _ ≤ 3 * ((2 * δ + 1) * Fintype.card ι) * δ * Fintype.card ι := by
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hWH))
          _ = 3 * (2 * δ + 1) * δ * (Fintype.card ι) ^ 2 := by ring
      have hsum : (Fintype.card ι) ^ 2 + 3 * (2 * δ + 1) * δ * (Fintype.card ι) ^ 2 =
          (1 + 3 * (2 * δ + 1) * δ) * (Fintype.card ι) ^ 2 := by ring
      dsimp only [W, H] at h2
      omega
    refine ⟨W, H, ι', κ', hFi, hDi, hFk, Cwire, loc, ?_, hk, hd, ?_, hwt, hdeg⟩
    · simpa [wireDimOverheadConst] using hn_quad
    · simpa [wireDimDensityConst] using hloc
  · -- `D ≥ 3`: choose base side `m = ceilRoot (D - 1) (δ * n)` and apply `wire_code_high_dim`.
    have hD_ne : D ≠ 2 := by omega
    let M := δ * Fintype.card ι
    have hM1 : 1 ≤ M := by
      simpa only [one_mul] using Nat.mul_le_mul hδ1 hn1
    let m := ceilRoot (D - 1) M
    have hm1 : 1 ≤ m := one_le_ceilRoot (D - 1) M
    have hM_le : M ≤ m ^ (D - 1) := le_ceilRoot_pow (by omega)
    have hn_le_M : Fintype.card ι ≤ M := by
      dsimp only [M]
      simpa only [one_mul] using Nat.mul_le_mul_right (Fintype.card ι) hδ1
    have hn_base : Fintype.card ι ≤ m ^ (D - 1) := hn_le_M.trans hM_le
    have hmc_base : Fintype.card κ ≤ m ^ (D - 1) := hmc_le.trans hM_le
    obtain ⟨ι', κ', hFi, hDi, hFk, Cwire, loc, hn_le, _, hk, hd, hloc, hwt, hdeg⟩ :=
      wire_code_high_dim C (by omega) hm1 hn_base hmc_base hω hω1 hδ
    have hm_pow : m ^ (D - 1) ≤ 2 ^ (D - 1) * (δ * Fintype.card ι) :=
      ceilRoot_pow_le_two_pow_mul (by omega) hM1
    have hn_lin : Fintype.card ι' ≤ (1 + 12 * thompsonConst D * δ) * m * Fintype.card ι := by
      have h1 : Fintype.card ι ≤ m * Fintype.card ι := by
        simpa only [one_mul] using Nat.mul_le_mul_right (Fintype.card ι) hm1
      have h2 : 12 * (thompsonConst D * m) * δ * Fintype.card ι =
          12 * thompsonConst D * δ * m * Fintype.card ι := by ring
      have h3 : m * Fintype.card ι + 12 * thompsonConst D * δ * m * Fintype.card ι =
          (1 + 12 * thompsonConst D * δ) * m * Fintype.card ι := by ring
      omega
    have hn_pow :
        (Fintype.card ι') ^ (D - 1) ≤ wireDimOverheadConst D δ * (Fintype.card ι) ^ D := by
      have hD_split : D = (D - 1) + 1 := by omega
      calc (Fintype.card ι') ^ (D - 1)
        _ ≤ ((1 + 12 * thompsonConst D * δ) * m * Fintype.card ι) ^ (D - 1) :=
            Nat.pow_le_pow_left hn_lin (D - 1)
        _ = (1 + 12 * thompsonConst D * δ) ^ (D - 1) * m ^ (D - 1) *
              (Fintype.card ι) ^ (D - 1) := by
            rw [Nat.mul_pow, Nat.mul_pow]
        _ ≤ (1 + 12 * thompsonConst D * δ) ^ (D - 1) *
              (2 ^ (D - 1) * (δ * Fintype.card ι)) * (Fintype.card ι) ^ (D - 1) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_pow)
        _ = (2 ^ (D - 1) * δ * (1 + 12 * thompsonConst D * δ) ^ (D - 1)) *
              ((Fintype.card ι) ^ (D - 1) * Fintype.card ι) := by ring
        _ = wireDimOverheadConst D δ * (Fintype.card ι) ^ D := by
            simp only [wireDimOverheadConst, hD_ne, ↓reduceIte]
            rw [← pow_succ, ← hD_split]
    refine ⟨m, thompsonConst D * m, ι', κ', hFi, hDi, hFk, Cwire, loc, hn_pow, hk, hd, ?_,
      hwt, hdeg⟩
    simpa [wireDimDensityConst, hD_ne] using hloc

/-- Helper: algebraic `Real.rpow` consequence of `N ^ (D - 1) ≤ A * x ^ (D - 1) * y`. -/
private lemma rpow_bpt_of_pow_le {N x y A : ℝ} {D : ℕ} (hD : 2 ≤ D)
    (hN : 0 ≤ N) (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 < A)
    (hpow : N ^ (D - 1) ≤ A * x ^ (D - 1) * y) :
    A ^ (-(1 / ((D - 1 : ℕ) : ℝ))) * N ≤ x * y ^ (1 / ((D - 1 : ℕ) : ℝ)) := by
  have hd_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by
    have : 1 ≤ D - 1 := by omega
    exact_mod_cast (by omega : 0 < D - 1)
  have hexp_pos : (0 : ℝ) < 1 / ((D - 1 : ℕ) : ℝ) := div_pos zero_lt_one hd_pos
  have hexp_nonneg : (0 : ℝ) ≤ 1 / ((D - 1 : ℕ) : ℝ) := hexp_pos.le
  have h1 : (N ^ (D - 1)) ^ (1 / ((D - 1 : ℕ) : ℝ)) ≤
      (A * x ^ (D - 1) * y) ^ (1 / ((D - 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hpow hexp_nonneg
  have hL : (N ^ (D - 1)) ^ (1 / ((D - 1 : ℕ) : ℝ)) = N := by
    rw [← Real.rpow_natCast N (D - 1), ← Real.rpow_mul hN,
      mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  have hR : (A * x ^ (D - 1) * y) ^ (1 / ((D - 1 : ℕ) : ℝ)) =
      A ^ (1 / ((D - 1 : ℕ) : ℝ)) * (x * y ^ (1 / ((D - 1 : ℕ) : ℝ))) := by
    rw [Real.mul_rpow (by positivity) hy, Real.mul_rpow hA.le (by positivity),
      ← Real.rpow_natCast x (D - 1), ← Real.rpow_mul hx,
      mul_one_div_cancel hd_pos.ne', Real.rpow_one, mul_assoc]
  rw [hL, hR] at h1
  have hApow_pos : 0 < A ^ (1 / ((D - 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hA _
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hA (-(1 / ((D - 1 : ℕ) : ℝ)))).le
  have hcancel : A ^ (-(1 / ((D - 1 : ℕ) : ℝ))) * A ^ (1 / ((D - 1 : ℕ) : ℝ)) = 1 := by
    rw [← Real.rpow_add hA, neg_add_cancel, Real.rpow_zero]
  linarith [show A ^ (-(1 / ((D - 1 : ℕ) : ℝ))) *
      (A ^ (1 / ((D - 1 : ℕ) : ℝ)) * (x * y ^ (1 / ((D - 1 : ℕ) : ℝ)))) =
      x * y ^ (1 / ((D - 1 : ℕ) : ℝ)) by rw [← mul_assoc, hcancel, one_mul]]

/-- Helper: algebraic `Real.rpow` consequence of `N ^ (D - 1) ≤ A * z ^ D`. -/
private lemma rpow_scale_of_pow_le {N z A : ℝ} {D : ℕ} (hD : 2 ≤ D)
    (hN : 0 ≤ N) (hz : 0 ≤ z) (hA : 0 < A) (hpow : N ^ (D - 1) ≤ A * z ^ D) :
    A ^ (-(1 / (D : ℝ))) * N ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ≤ z := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hexp_nonneg : (0 : ℝ) ≤ 1 / (D : ℝ) := (div_pos zero_lt_one hD_pos).le
  have h1 : (N ^ (D - 1)) ^ (1 / (D : ℝ)) ≤ (A * z ^ D) ^ (1 / (D : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hpow hexp_nonneg
  have hL : (N ^ (D - 1)) ^ (1 / (D : ℝ)) = N ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) := by
    rw [← Real.rpow_natCast N (D - 1), ← Real.rpow_mul hN, mul_one_div]
  have hR : (A * z ^ D) ^ (1 / (D : ℝ)) = A ^ (1 / (D : ℝ)) * z := by
    rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_natCast z D, ← Real.rpow_mul hz,
      mul_one_div_cancel hD_pos.ne', Real.rpow_one]
  rw [hL, hR] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hA (-(1 / (D : ℝ)))).le
  have hcancel : A ^ (-(1 / (D : ℝ))) * A ^ (1 / (D : ℝ)) = 1 := by
    rw [← Real.rpow_add hA, neg_add_cancel, Real.rpow_zero]
  linarith [show A ^ (-(1 / (D : ℝ))) * (A ^ (1 / (D : ℝ)) * z) = z by
    rw [← mul_assoc, hcancel, one_mul]]

/-- **Corollary `cor:SubsystemBPTSaturation`** & Sec. 2.3 Corollary (`main.tex`:171–174, 693–701):
applying the $D$-dimensional wire-code construction ($D \ge 2$) to any good qLDPC stabilizer code
`C` on $n \ge 1$ qubits (max weight $\omega \ge 1$, max degree $\delta \ge 1$, no empty checks,
linear rate $r_k n \le k_{\mathrm{in}}$, linear distance $r_d n \le d_{\mathrm{in}}$) yields a
weight-3, multi-qubit-degree-3 subsystem code local on a $D$-dimensional grid with constant density
`wireDimDensityConst D ω δ` saturating Bravyi's bound
$k_{\mathrm{wire}} \, d_{\mathrm{wire}}^{1/(D-1)} \ge c_{\mathrm{BPT}} \, n_{\mathrm{wire}}$,
$k_{\mathrm{wire}} \ge c_k \, n_{\mathrm{wire}}^{(D-1)/D}$, and
$d_{\mathrm{wire}} \ge c_d \, n_{\mathrm{wire}}^{(D-1)/D}$ for explicit positive constants
depending only on $(D, \omega, \delta, r_k, r_d)$. -/
theorem wire_code_bpt_saturation_transfer {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : PresentedStabilizerCode ι κ) {D ω δ : ℕ} {r_k r_d : ℝ}
    (hD : 2 ≤ D) (hn1 : 1 ≤ Fintype.card ι)
    (hω : C.HasMaxWeight ω) (hω1 : 1 ≤ ω) (hδ : C.HasMaxDegree δ) (hδ1 : 1 ≤ δ)
    (hne : ∀ s : κ, (C.check s).support.Nonempty)
    (hrk : 0 < r_k) (hrd : 0 < r_d)
    (hk_good : r_k * (Fintype.card ι : ℝ) ≤ (C.toStabilizerCode.numLogicalQubits : ℝ))
    (hd_good : r_d * (Fintype.card ι : ℝ) ≤ (C.toStabilizerCode.minDist : ℝ)) :
    let CD : ℝ := (wireDimOverheadConst D δ : ℝ)
    let A_bpt : ℝ := CD * r_k⁻¹ ^ (D - 1) * (ω * r_d⁻¹)
    let A_k : ℝ := CD * r_k⁻¹ ^ D
    let A_d : ℝ := CD * (ω * r_d⁻¹) ^ D
    ∃ (W H : ℕ) (ι' κ' : Type (max u v)) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ')
      (Cwire : PresentedSubsystemCode ι' κ') (loc : ι' → GridVertex (D - 1) W H),
      A_bpt ^ (-(1 / ((D - 1 : ℕ) : ℝ))) * (Fintype.card ι' : ℝ) ≤
        (Cwire.toSubsystemCode.numLogicalQubits : ℝ) *
          (Cwire.toSubsystemCode.minDist : ℝ) ^ (1 / ((D - 1 : ℕ) : ℝ)) ∧
      A_k ^ (-(1 / (D : ℝ))) * (Fintype.card ι' : ℝ) ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ≤
        (Cwire.toSubsystemCode.numLogicalQubits : ℝ) ∧
      A_d ^ (-(1 / (D : ℝ))) * (Fintype.card ι' : ℝ) ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ≤
        (Cwire.toSubsystemCode.minDist : ℝ) ∧
      Cwire.IsLocalOnGraph (gridGraph (D - 1) W H) loc (wireDimDensityConst D ω δ) ∧
      Cwire.HasMaxWeight 3 ∧
      Cwire.HasMaxMultiQubitDegree 3 := by
  intro CD A_bpt A_k A_d
  obtain ⟨W, H, ι', κ', hFi, hDi, hFk, Cwire, loc, hn_pow, hk_eq, hd_ge, hloc, hwt, hdeg⟩ :=
    wire_code_any_dim C hD hn1 hω hω1 hδ hδ1 hne
  have hCD_pos : 0 < CD := by
    dsimp only [CD]; exact_mod_cast wireDimOverheadConst_pos (D := D) hδ1
  have hω_pos : (0 : ℝ) < (ω : ℝ) := by exact_mod_cast (by omega : 0 < ω)
  have hN_powR : (Fintype.card ι' : ℝ) ^ (D - 1) ≤ CD * (Fintype.card ι : ℝ) ^ D := by
    dsimp only [CD]; exact_mod_cast hn_pow
  have hn_le_k : (Fintype.card ι : ℝ) ≤ r_k⁻¹ * (Cwire.toSubsystemCode.numLogicalQubits : ℝ) := by
    rw [hk_eq]
    have := mul_le_mul_of_nonneg_left hk_good (inv_pos.mpr hrk).le
    rwa [← mul_assoc, inv_mul_cancel₀ hrk.ne', one_mul] at this
  have hn_le_d : (Fintype.card ι : ℝ) ≤ (ω * r_d⁻¹) * (Cwire.toSubsystemCode.minDist : ℝ) := by
    have hd_R :
        (C.toStabilizerCode.minDist : ℝ) ≤ (ω : ℝ) * (Cwire.toSubsystemCode.minDist : ℝ) := by
      exact_mod_cast hd_ge
    have h1 := hd_good.trans hd_R
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hrd).le
    rw [← mul_assoc, inv_mul_cancel₀ hrd.ne', one_mul] at h2
    linarith [show r_d⁻¹ * ((ω : ℝ) * (Cwire.toSubsystemCode.minDist : ℝ)) =
      (ω * r_d⁻¹) * (Cwire.toSubsystemCode.minDist : ℝ) by ring]
  have hD_split : D = (D - 1) + 1 := by omega
  have hpow_bpt : (Fintype.card ι' : ℝ) ^ (D - 1) ≤
      A_bpt * (Cwire.toSubsystemCode.numLogicalQubits : ℝ) ^ (D - 1) *
        (Cwire.toSubsystemCode.minDist : ℝ) := by
    have h1 : (Fintype.card ι : ℝ) ^ D =
        (Fintype.card ι : ℝ) ^ (D - 1) * (Fintype.card ι : ℝ) := by
      conv_lhs => rw [hD_split, pow_succ]
    have h2 : (Fintype.card ι : ℝ) ^ (D - 1) ≤
        (r_k⁻¹ * (Cwire.toSubsystemCode.numLogicalQubits : ℝ)) ^ (D - 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_k (D - 1)
    have h3 : (Fintype.card ι : ℝ) ^ D ≤
        (r_k⁻¹ * (Cwire.toSubsystemCode.numLogicalQubits : ℝ)) ^ (D - 1) *
          ((ω * r_d⁻¹) * (Cwire.toSubsystemCode.minDist : ℝ)) := by
      rw [h1]
      exact mul_le_mul h2 hn_le_d (Nat.cast_nonneg _) (by positivity)
    have h4 := hN_powR.trans (mul_le_mul_of_nonneg_left h3 hCD_pos.le)
    rw [mul_pow] at h4
    linarith [show CD * (r_k⁻¹ ^ (D - 1) * (Cwire.toSubsystemCode.numLogicalQubits : ℝ) ^ (D - 1) *
        (ω * r_d⁻¹ * (Cwire.toSubsystemCode.minDist : ℝ))) =
        A_bpt * (Cwire.toSubsystemCode.numLogicalQubits : ℝ) ^ (D - 1) *
          (Cwire.toSubsystemCode.minDist : ℝ) by dsimp only [A_bpt]; ring]
  have hpow_k : (Fintype.card ι' : ℝ) ^ (D - 1) ≤
      A_k * (Cwire.toSubsystemCode.numLogicalQubits : ℝ) ^ D := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_k D
    have h2 := hN_powR.trans (mul_le_mul_of_nonneg_left h1 hCD_pos.le)
    rw [mul_pow] at h2
    linarith [show CD * (r_k⁻¹ ^ D * (Cwire.toSubsystemCode.numLogicalQubits : ℝ) ^ D) =
        A_k * (Cwire.toSubsystemCode.numLogicalQubits : ℝ) ^ D by dsimp only [A_k]; ring]
  have hpow_d : (Fintype.card ι' : ℝ) ^ (D - 1) ≤
      A_d * (Cwire.toSubsystemCode.minDist : ℝ) ^ D := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_d D
    have h2 := hN_powR.trans (mul_le_mul_of_nonneg_left h1 hCD_pos.le)
    rw [mul_pow] at h2
    linarith [show CD * ((ω * r_d⁻¹) ^ D * (Cwire.toSubsystemCode.minDist : ℝ) ^ D) =
        A_d * (Cwire.toSubsystemCode.minDist : ℝ) ^ D by dsimp only [A_d]; ring]
  refine ⟨W, H, ι', κ', hFi, hDi, hFk, Cwire, loc,
    rpow_bpt_of_pow_le hD (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by dsimp only [A_bpt]; positivity) hpow_bpt,
    rpow_scale_of_pow_le hD (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by dsimp only [A_k]; positivity) hpow_k,
    rpow_scale_of_pow_le hD (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by dsimp only [A_d]; positivity) hpow_d,
    hloc, hwt, hdeg⟩

/-! ### 3. Section 1.1 Multi-block Corollary on a single $D$-dimensional grid -/

/-- Stacking `B ≥ 1` disjoint copies of a `D`-dimensional grid `gridGraph d W H` along the vertical
axis embeds `Fin B × GridVertex d W H` injectively and adjacency-preservingly into the single
connected `D`-dimensional grid `gridGraph d W (B * (H + 1) - 1)`. -/
private def stackGridVert {d W H B : ℕ} (hB : 1 ≤ B) :
    Fin B × GridVertex d W H → GridVertex d W (B * (H + 1) - 1) :=
  fun p ↦
    (p.2.1, ⟨p.1.val * (H + 1) + p.2.2.val, by
      have hb : p.1.val + 1 ≤ B := p.1.isLt
      have hz : p.2.2.val < H + 1 := p.2.2.isLt
      have hmul : (p.1.val + 1) * (H + 1) ≤ B * (H + 1) := Nat.mul_le_mul_right (H + 1) hb
      have hpos : 1 ≤ B * (H + 1) := by
        simpa only [one_mul] using Nat.mul_le_mul hB (by omega : 1 ≤ H + 1)
      have hexp : (p.1.val + 1) * (H + 1) = p.1.val * (H + 1) + (H + 1) := by ring
      omega⟩)

private lemma stackGridVert_injective {d W H B : ℕ} (hB : 1 ≤ B) :
    Function.Injective (stackGridVert (d := d) (W := W) (H := H) (B := B) hB) := by
  rintro ⟨b₁, x₁, z₁⟩ ⟨b₂, x₂, z₂⟩ heq
  have hx : x₁ = x₂ := congrArg Prod.fst heq
  have hz_eq : b₁.val * (H + 1) + z₁.val = b₂.val * (H + 1) + z₂.val :=
    congrArg (fun p : GridVertex d W (B * (H + 1) - 1) ↦ p.2.val) heq
  have h1 := z₁.isLt; have h2 := z₂.isLt
  have hb : b₁.val = b₂.val := by
    have hdiv1 : (b₁.val * (H + 1) + z₁.val) / (H + 1) = b₁.val := by
      rw [mul_comm b₁.val (H + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
    have hdiv2 : (b₂.val * (H + 1) + z₂.val) / (H + 1) = b₂.val := by
      rw [mul_comm b₂.val (H + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, add_zero]
    rw [← hdiv1, ← hdiv2, hz_eq]
  have hz : z₁.val = z₂.val := by rw [hb] at hz_eq; omega
  exact Prod.ext (Fin.ext hb) (Prod.ext hx (Fin.ext hz))

private lemma stackGridVert_adj {d W H B : ℕ} (hB : 1 ≤ B) (b : Fin B)
    {u v : GridVertex d W H} (hadj : (gridGraph d W H).Adj u v) :
    (gridGraph d W (B * (H + 1) - 1)).Adj (stackGridVert hB (b, u)) (stackGridVert hB (b, v)) := by
  rw [gridGraph_adj_iff, gridAdj_iff] at hadj ⊢
  rcases hadj with ⟨hz, k, hstep, hoth⟩ | ⟨hx, hstep⟩
  · refine Or.inl ⟨?_, k, hstep, hoth⟩
    ext; dsimp only [stackGridVert]; rw [hz]
  · refine Or.inr ⟨hx, ?_⟩
    dsimp only [stackGridVert]
    rcases hstep with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- **Section 1.1 Multi-Block Corollary** (`main.tex`:176–178): stacking `B ≥ 1` disjoint blocks of
the $D$-dimensional wire code (`wire_code_bpt_saturation_transfer`) along the $D$-th coordinate axis
yields a single weight-3, multi-qubit-degree-3 subsystem code local on a single $D$-dimensional
hypercubic grid with:
1. $n_{\mathrm{tot}} = B \cdot n_{\mathrm{blk}}$, $k_{\mathrm{tot}} = B \cdot k_{\mathrm{in}}$,
   and $d_{\mathrm{in}} \le \omega \, d_{\mathrm{tot}}$,
2. exact Bravyi BPT saturation
   $k_{\mathrm{tot}} \, d_{\mathrm{tot}}^{1/(D-1)} \ge c_{\mathrm{BPT}} \, n_{\mathrm{tot}}$
   with the **same** dimension-dependent constant independent of `B`,
3. for any trade-off exponent $\alpha \in [0, 1]$ and scale $N > 0$ with block size
   $c_{\mathrm{lo}} N^\alpha \le n_{\mathrm{blk}} \le c_{\mathrm{hi}} N^\alpha$ and
   $c_B N^{1-\alpha} \le B$, the exact paper scaling
   $k_{\mathrm{tot}} = \Omega(N^{1 - \alpha / D})$ and
   $d_{\mathrm{tot}} = \Omega(N^{\alpha (D - 1) / D})$. -/
theorem wire_code_multiblock_bpt_saturation {ι : Type u} {κ : Type v}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : PresentedStabilizerCode ι κ) {D ω δ B : ℕ} {r_k r_d : ℝ}
    (hD : 2 ≤ D) (hB : 1 ≤ B) (hn1 : 1 ≤ Fintype.card ι)
    (hω : C.HasMaxWeight ω) (hω1 : 1 ≤ ω) (hδ : C.HasMaxDegree δ) (hδ1 : 1 ≤ δ)
    (hne : ∀ s : κ, (C.check s).support.Nonempty)
    (hrk : 0 < r_k) (hrd : 0 < r_d)
    (hk_good : r_k * (Fintype.card ι : ℝ) ≤ (C.toStabilizerCode.numLogicalQubits : ℝ))
    (hd_good : r_d * (Fintype.card ι : ℝ) ≤ (C.toStabilizerCode.minDist : ℝ)) :
    let CD : ℝ := (wireDimOverheadConst D δ : ℝ)
    let A_bpt : ℝ := CD * r_k⁻¹ ^ (D - 1) * (ω * r_d⁻¹)
    let A_k : ℝ := CD * r_k⁻¹ ^ D
    let A_d : ℝ := CD * (ω * r_d⁻¹) ^ D
    ∃ (W H n_blk : ℕ) (ι' κ' : Type (max u v)) (_ : Fintype ι') (_ : DecidableEq ι')
      (_ : Fintype κ') (Ctot : PresentedSubsystemCode ι' κ')
      (loc : ι' → GridVertex (D - 1) W H),
      Fintype.card ι' = B * n_blk ∧
      Ctot.toSubsystemCode.numLogicalQubits = B * C.toStabilizerCode.numLogicalQubits ∧
      C.toStabilizerCode.minDist ≤ ω * Ctot.toSubsystemCode.minDist ∧
      A_bpt ^ (-(1 / ((D - 1 : ℕ) : ℝ))) * (Fintype.card ι' : ℝ) ≤
        (Ctot.toSubsystemCode.numLogicalQubits : ℝ) *
          (Ctot.toSubsystemCode.minDist : ℝ) ^ (1 / ((D - 1 : ℕ) : ℝ)) ∧
      (∀ (N α c_lo c_B : ℝ), 0 < N → 0 ≤ α → α ≤ 1 → 0 < c_lo → 0 < c_B →
        c_lo * N ^ α ≤ (n_blk : ℝ) → c_B * N ^ (1 - α) ≤ (B : ℝ) →
        c_B * (A_k ^ (-(1 / (D : ℝ))) * c_lo ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ))) *
          N ^ (1 - α / (D : ℝ)) ≤ (Ctot.toSubsystemCode.numLogicalQubits : ℝ) ∧
        (A_d ^ (-(1 / (D : ℝ))) * c_lo ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ))) *
          N ^ (α * (((D - 1 : ℕ) : ℝ) / (D : ℝ))) ≤ (Ctot.toSubsystemCode.minDist : ℝ)) ∧
      Ctot.IsLocalOnGraph (gridGraph (D - 1) W H) loc (wireDimDensityConst D ω δ) ∧
      Ctot.HasMaxWeight 3 ∧
      Ctot.HasMaxMultiQubitDegree 3 := by
  intro CD A_bpt A_k A_d
  have : Nonempty (Fin B) := ⟨⟨0, by omega⟩⟩
  obtain ⟨W, H, ι₀, κ₀, hFi₀, hDi₀, hFk₀, Cblk, loc₀, hn_pow, hk_eq, hd_ge, hloc₀, hwt₀, hdeg₀⟩ :=
    wire_code_any_dim C hD hn1 hω hω1 hδ hδ1 hne
  have hCD_pos : 0 < CD := by dsimp only [CD]; exact_mod_cast wireDimOverheadConst_pos (D := D) hδ1
  have hω_pos : (0 : ℝ) < (ω : ℝ) := by exact_mod_cast (by omega : 0 < ω)
  have hN_powR : (Fintype.card ι₀ : ℝ) ^ (D - 1) ≤ CD * (Fintype.card ι : ℝ) ^ D := by
    dsimp only [CD]; exact_mod_cast hn_pow
  have hn_le_k : (Fintype.card ι : ℝ) ≤ r_k⁻¹ * (Cblk.toSubsystemCode.numLogicalQubits : ℝ) := by
    rw [hk_eq]
    have := mul_le_mul_of_nonneg_left hk_good (inv_pos.mpr hrk).le
    rwa [← mul_assoc, inv_mul_cancel₀ hrk.ne', one_mul] at this
  have hn_le_d : (Fintype.card ι : ℝ) ≤ (ω * r_d⁻¹) * (Cblk.toSubsystemCode.minDist : ℝ) := by
    have hd_R :
        (C.toStabilizerCode.minDist : ℝ) ≤ (ω : ℝ) * (Cblk.toSubsystemCode.minDist : ℝ) := by
      exact_mod_cast hd_ge
    have h1 := hd_good.trans hd_R
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hrd).le
    rw [← mul_assoc, inv_mul_cancel₀ hrd.ne', one_mul] at h2
    linarith [show r_d⁻¹ * ((ω : ℝ) * (Cblk.toSubsystemCode.minDist : ℝ)) =
      (ω * r_d⁻¹) * (Cblk.toSubsystemCode.minDist : ℝ) by ring]
  have hD_split : D = (D - 1) + 1 := by omega
  have hbpt_blk : A_bpt ^ (-(1 / ((D - 1 : ℕ) : ℝ))) * (Fintype.card ι₀ : ℝ) ≤
      (Cblk.toSubsystemCode.numLogicalQubits : ℝ) *
        (Cblk.toSubsystemCode.minDist : ℝ) ^ (1 / ((D - 1 : ℕ) : ℝ)) := by
    refine rpow_bpt_of_pow_le hD (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by dsimp only [A_bpt]; positivity) ?_
    have h1 : (Fintype.card ι : ℝ) ^ D =
        (Fintype.card ι : ℝ) ^ (D - 1) * (Fintype.card ι : ℝ) := by
      conv_lhs => rw [hD_split, pow_succ]
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_k (D - 1)
    have h3 : (Fintype.card ι : ℝ) ^ D ≤
        (r_k⁻¹ * (Cblk.toSubsystemCode.numLogicalQubits : ℝ)) ^ (D - 1) *
          ((ω * r_d⁻¹) * (Cblk.toSubsystemCode.minDist : ℝ)) := by
      rw [h1]; exact mul_le_mul h2 hn_le_d (Nat.cast_nonneg _) (by positivity)
    have h4 := hN_powR.trans (mul_le_mul_of_nonneg_left h3 hCD_pos.le)
    rw [mul_pow] at h4
    linarith [show CD * (r_k⁻¹ ^ (D - 1) * (Cblk.toSubsystemCode.numLogicalQubits : ℝ) ^ (D - 1) *
        (ω * r_d⁻¹ * (Cblk.toSubsystemCode.minDist : ℝ))) =
        A_bpt * (Cblk.toSubsystemCode.numLogicalQubits : ℝ) ^ (D - 1) *
          (Cblk.toSubsystemCode.minDist : ℝ) by dsimp only [A_bpt]; ring]
  have hk_blk : A_k ^ (-(1 / (D : ℝ))) *
      (Fintype.card ι₀ : ℝ) ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ≤
      (Cblk.toSubsystemCode.numLogicalQubits : ℝ) := by
    refine rpow_scale_of_pow_le hD (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by dsimp only [A_k]; positivity) ?_
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_k D
    have h2 := hN_powR.trans (mul_le_mul_of_nonneg_left h1 hCD_pos.le)
    rw [mul_pow] at h2
    linarith [show CD * (r_k⁻¹ ^ D * (Cblk.toSubsystemCode.numLogicalQubits : ℝ) ^ D) =
        A_k * (Cblk.toSubsystemCode.numLogicalQubits : ℝ) ^ D by dsimp only [A_k]; ring]
  have hd_blk : A_d ^ (-(1 / (D : ℝ))) *
      (Fintype.card ι₀ : ℝ) ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ≤
      (Cblk.toSubsystemCode.minDist : ℝ) := by
    refine rpow_scale_of_pow_le hD (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by dsimp only [A_d]; positivity) ?_
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_d D
    have h2 := hN_powR.trans (mul_le_mul_of_nonneg_left h1 hCD_pos.le)
    rw [mul_pow] at h2
    linarith [show CD * ((ω * r_d⁻¹) ^ D * (Cblk.toSubsystemCode.minDist : ℝ) ^ D) =
        A_d * (Cblk.toSubsystemCode.minDist : ℝ) ^ D by dsimp only [A_d]; ring]
  -- Replicate `Cblk` across `Fin B` and stack along the `D`-th axis!
  let Ctot := Cblk.replicate (B := Fin B)
  let Htot := B * (H + 1) - 1
  let loc : Fin B × ι₀ → GridVertex (D - 1) W Htot := fun p ↦ stackGridVert hB (p.1, loc₀ p.2)
  have hcard_tot : Fintype.card (Fin B × ι₀) = B * Fintype.card ι₀ := by
    simp [Fintype.card_prod]
  have hk_tot :
      Ctot.toSubsystemCode.numLogicalQubits = B * C.toStabilizerCode.numLogicalQubits := by
    rw [PresentedSubsystemCode.toSubsystemCode_replicate, SubsystemCode.numLogicalQubits_replicate,
      Fintype.card_fin, hk_eq]
  have hd_tot : Ctot.toSubsystemCode.minDist = Cblk.toSubsystemCode.minDist := by
    rw [PresentedSubsystemCode.toSubsystemCode_replicate, SubsystemCode.minDist_replicate]
  have hloc_tot : Ctot.IsLocalOnGraph (gridGraph (D - 1) W Htot) loc
      (wireDimDensityConst D ω δ) := by
    rw [PresentedSubsystemCode.isLocalOnGraph_iff] at hloc₀ ⊢
    refine ⟨fun v ↦ ?_, fun ⟨b, g⟩ p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    · by_cases hv : ∃ bv : Fin B × GridVertex (D - 1) W H, stackGridVert hB bv = v
      · obtain ⟨⟨b₀, v₀⟩, rfl⟩ := hv
        have hsub : (Finset.univ.filter fun p : Fin B × ι₀ ↦ loc p = stackGridVert hB (b₀, v₀)) ⊆
            (Finset.univ.filter fun q : ι₀ ↦ loc₀ q = v₀).image (fun q ↦ (b₀, q)) := by
          intro ⟨b, q⟩ hp
          have heq := stackGridVert_injective hB (Finset.mem_filter.mp hp).2
          have hb : b = b₀ := congrArg Prod.fst heq
          have hq : loc₀ q = v₀ := congrArg Prod.snd heq
          subst hb
          exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
        exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (hloc₀.1 v₀)
      · have hemp : (Finset.univ.filter fun p : Fin B × ι₀ ↦ loc p = v) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun p _ hp ↦ hv ⟨(p.1, loc₀ p.2), hp⟩
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
    · dsimp only [Ctot] at hp₁ hp₂
      rw [PresentedSubsystemCode.check_replicate] at hp₁ hp₂
      rcases p₁ with ⟨b₁, q₁⟩; rcases p₂ with ⟨b₂, q₂⟩
      have h1 := (SubsystemCode.mem_support_embedBlock_iff b (Cblk.check g) (b₁, q₁)).mp hp₁
      have h2 := (SubsystemCode.mem_support_embedBlock_iff b (Cblk.check g) (b₂, q₂)).mp hp₂
      rcases h1 with ⟨hb1, hq₁⟩
      rcases h2 with ⟨hb2, hq₂⟩
      dsimp only at hb1 hb2
      rcases hloc₀.2 g q₁ hq₁ q₂ hq₂ with heq | hadj
      · exact Or.inl (by dsimp only [loc]; rw [hb1, hb2, heq])
      · exact Or.inr (by dsimp only [loc]; rw [hb1, hb2]; exact stackGridVert_adj hB b hadj)
  refine ⟨W, Htot, Fintype.card ι₀, Fin B × ι₀, Fin B × κ₀, inferInstance, inferInstance,
    inferInstance, Ctot, loc, hcard_tot, hk_tot, hd_tot ▸ hd_ge, ?_, ?_, hloc_tot,
    Cblk.hasMaxWeight_replicate hwt₀, Cblk.hasMaxMultiQubitDegree_replicate hdeg₀⟩
  · -- Exact BPT saturation for `B` blocks (same constant `A_bpt`!).
    rw [hcard_tot, hk_tot, ← hk_eq, hd_tot]
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hbpt_blk (Nat.cast_nonneg B)
    linarith [show (B : ℝ) * (A_bpt ^ (-(1 / ((D - 1 : ℕ) : ℝ))) * (Fintype.card ι₀ : ℝ)) =
      A_bpt ^ (-(1 / ((D - 1 : ℕ) : ℝ))) * ((B : ℝ) * (Fintype.card ι₀ : ℝ)) by ring,
      show (B : ℝ) * ((Cblk.toSubsystemCode.numLogicalQubits : ℝ) *
        (Cblk.toSubsystemCode.minDist : ℝ) ^ (1 / ((D - 1 : ℕ) : ℝ))) =
      (B : ℝ) * (Cblk.toSubsystemCode.numLogicalQubits : ℝ) *
        (Cblk.toSubsystemCode.minDist : ℝ) ^ (1 / ((D - 1 : ℕ) : ℝ)) by ring]
  · -- Explicit `α ∈ [0, 1]` scaling: `k_tot = Ω(N^(1 - α/D))`, `d_tot = Ω(N^(α(D-1)/D))`.
    intro N α c_lo c_B hN _ _ hclo hcB hblk_lo hB_lo
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hexp_nn : (0 : ℝ) ≤ ((D - 1 : ℕ) : ℝ) / (D : ℝ) := by positivity
    have hpow_lo : (c_lo * N ^ α) ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ≤
        (Fintype.card ι₀ : ℝ) ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) :=
      Real.rpow_le_rpow (by positivity) hblk_lo hexp_nn
    rw [Real.mul_rpow hclo.le (by positivity), ← Real.rpow_mul hN.le] at hpow_lo
    have hAk_pos : 0 < A_k ^ (-(1 / (D : ℝ))) :=
      Real.rpow_pos_of_pos (by dsimp only [A_k]; positivity) _
    have hAd_pos : 0 < A_d ^ (-(1 / (D : ℝ))) :=
      Real.rpow_pos_of_pos (by dsimp only [A_d]; positivity) _
    have hk_blk_N : (A_k ^ (-(1 / (D : ℝ))) * c_lo ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ))) *
        N ^ (α * (((D - 1 : ℕ) : ℝ) / (D : ℝ))) ≤
        (Cblk.toSubsystemCode.numLogicalQubits : ℝ) := by
      have := (mul_le_mul_of_nonneg_left hpow_lo hAk_pos.le).trans hk_blk
      linarith [show A_k ^ (-(1 / (D : ℝ))) *
        (c_lo ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) * N ^ (α * (((D - 1 : ℕ) : ℝ) / (D : ℝ)))) =
        (A_k ^ (-(1 / (D : ℝ))) * c_lo ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ))) *
          N ^ (α * (((D - 1 : ℕ) : ℝ) / (D : ℝ))) by ring]
    have hd_blk_N : (A_d ^ (-(1 / (D : ℝ))) * c_lo ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ))) *
        N ^ (α * (((D - 1 : ℕ) : ℝ) / (D : ℝ))) ≤
        (Cblk.toSubsystemCode.minDist : ℝ) := by
      have := (mul_le_mul_of_nonneg_left hpow_lo hAd_pos.le).trans hd_blk
      linarith [show A_d ^ (-(1 / (D : ℝ))) *
        (c_lo ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ)) * N ^ (α * (((D - 1 : ℕ) : ℝ) / (D : ℝ)))) =
        (A_d ^ (-(1 / (D : ℝ))) * c_lo ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ))) *
          N ^ (α * (((D - 1 : ℕ) : ℝ) / (D : ℝ))) by ring]
    refine ⟨?_, hd_tot ▸ hd_blk_N⟩
    rw [hk_tot, ← hk_eq]
    push_cast
    have hmul := mul_le_mul hB_lo hk_blk_N (by positivity) (Nat.cast_nonneg B)
    have hexp_add : (1 - α) + α * (((D - 1 : ℕ) : ℝ) / (D : ℝ)) = 1 - α / (D : ℝ) := by
      have hsub : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
      rw [hsub]
      field_simp [hD_pos.ne']
      ring
    have hrpow_prod : N ^ (1 - α) * N ^ (α * (((D - 1 : ℕ) : ℝ) / (D : ℝ))) =
        N ^ (1 - α / (D : ℝ)) := by
      rw [← Real.rpow_add hN, hexp_add]
    rw [← hrpow_prod]
    linarith [show c_B * N ^ (1 - α) *
        ((A_k ^ (-(1 / (D : ℝ))) * c_lo ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ))) *
          N ^ (α * (((D - 1 : ℕ) : ℝ) / (D : ℝ)))) =
        c_B * (A_k ^ (-(1 / (D : ℝ))) * c_lo ^ (((D - 1 : ℕ) : ℝ) / (D : ℝ))) *
          (N ^ (1 - α) * N ^ (α * (((D - 1 : ℕ) : ℝ) / (D : ℝ)))) by ring]

/-! ### 4. Corollary `cor:expander-wire-codes`: Congestion-routable graph scaling transfer -/

/-- **Corollary `cor:expander-wire-codes`** (`main.tex`:185–187, 769–775): transferring a good qLDPC
code (`r_k n_in ≤ k_in`, `r_d n_in ≤ d_in`, max weight `ω ≥ 1`, max degree `δ`, no empty checks)
fitting inside a `C_cong`-congestion-routable terminal subset `V' ⊆ V` of a bounded-degree graph
`G` (e.g., an `α`-expander routed via Chuzhoy 2016 Theorem 1.2 with `|V'| ≥ c₀ α N / P`) yields a
weight-3, multi-qubit-degree-3 subsystem code local on `G` with constant vertex density
`ρ = 1 + δ + ω + (ω * δ + 1) * (C_cong * Δ + 1)`, `n_wire ≤ ρ * N`,
`k_wire ≥ r_k * c_fill * (α * N / P)`, and
`d_wire ≥ (r_d * c_fill / ω) * (α * N / P)`. -/
theorem expander_wire_code_scaling_transfer {ι : Type u} {κ : Type v} {V : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {V' : Finset V} {Δ C_cong : ℕ}
    (hΔ : ∀ v : V, (Finset.univ.filter fun u : V ↦ G.Adj v u).card ≤ Δ)
    (hroute : IsCongestionRoutable G V' C_cong)
    (C : PresentedStabilizerCode ι κ) {ω δ : ℕ}
    (hω : C.HasMaxWeight ω) (hω1 : 1 ≤ ω) (hδ : C.HasMaxDegree δ)
    (hne : ∀ s : κ, (C.check s).support.Nonempty)
    (hfit : (1 + δ) * Fintype.card ι ≤ V'.card)
    {r_k r_d c_fill α P : ℝ} (hrk : 0 ≤ r_k) (hrd : 0 ≤ r_d)
    (hk_good : r_k * (Fintype.card ι : ℝ) ≤ (C.toStabilizerCode.numLogicalQubits : ℝ))
    (hd_good : r_d * (Fintype.card ι : ℝ) ≤ (C.toStabilizerCode.minDist : ℝ))
    (hfill : c_fill * (α * (Fintype.card V : ℝ) / P) ≤ (Fintype.card ι : ℝ)) :
    let ρ := 1 + δ + ω + (ω * δ + 1) * (C_cong * Δ + 1)
    ∃ (ι' κ' : Type (max u v)) (_ : Fintype ι') (_ : DecidableEq ι') (_ : Fintype κ')
      (Cwire : PresentedSubsystemCode ι' κ') (loc : ι' → V),
      Fintype.card ι' ≤ ρ * Fintype.card V ∧
      r_k * c_fill * (α * (Fintype.card V : ℝ) / P) ≤
        (Cwire.toSubsystemCode.numLogicalQubits : ℝ) ∧
      (r_d * c_fill / (ω : ℝ)) * (α * (Fintype.card V : ℝ) / P) ≤
        (Cwire.toSubsystemCode.minDist : ℝ) ∧
      Cwire.IsLocalOnGraph G loc ρ ∧
      Cwire.HasMaxWeight 3 ∧
      Cwire.HasMaxMultiQubitDegree 3 := by
  intro ρ
  have hmc_le : Fintype.card κ ≤ δ * Fintype.card ι :=
    C.card_checks_le_of_no_empty_checks hδ hne
  have hVcard : Fintype.card ι + Fintype.card κ ≤ V'.card := by
    have : (1 + δ) * Fintype.card ι = Fintype.card ι + δ * Fintype.card ι := by ring
    omega
  obtain ⟨ι', κ', hFi, hDi, hFk, Cwire, loc, hn_le, hk_eq, hd_ge, hloc, hwt, hdeg⟩ :=
    expander_wire_code_of_routable hΔ hroute C hVcard hω hω1 hδ
  have hω_pos : (0 : ℝ) < (ω : ℝ) := by exact_mod_cast (by omega : 0 < ω)
  have hk_bound : r_k * c_fill * (α * (Fintype.card V : ℝ) / P) ≤
      (Cwire.toSubsystemCode.numLogicalQubits : ℝ) := by
    rw [hk_eq]
    have h1 := mul_le_mul_of_nonneg_left hfill hrk
    linarith [show r_k * (c_fill * (α * (Fintype.card V : ℝ) / P)) =
      r_k * c_fill * (α * (Fintype.card V : ℝ) / P) by ring]
  have hd_bound : (r_d * c_fill / (ω : ℝ)) * (α * (Fintype.card V : ℝ) / P) ≤
      (Cwire.toSubsystemCode.minDist : ℝ) := by
    have hd_R : (C.toStabilizerCode.minDist : ℝ) ≤
        (ω : ℝ) * (Cwire.toSubsystemCode.minDist : ℝ) := by
      exact_mod_cast hd_ge
    have h1 := (mul_le_mul_of_nonneg_left hfill hrd).trans (hd_good.trans hd_R)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hω_pos).le
    rw [← mul_assoc (ω : ℝ)⁻¹ (ω : ℝ), inv_mul_cancel₀ hω_pos.ne', one_mul] at h2
    have heq : (ω : ℝ)⁻¹ * (r_d * (c_fill * (α * (Fintype.card V : ℝ) / P))) =
        (r_d * c_fill / (ω : ℝ)) * (α * (Fintype.card V : ℝ) / P) := by
      field_simp [hω_pos.ne']
    linarith
  exact ⟨ι', κ', hFi, hDi, hFk, Cwire, loc, hn_le, hk_bound, hd_bound, hloc, hwt, hdeg⟩

end Papers.arxiv_2410_10194

end

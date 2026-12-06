module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2403_00115.Defs
public import Papers.arxiv_2403_00115.SLPConstruct

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity of `Div2SLP`, `DegSLP`, and `OrdSLP` (§2.3)

Formalization of Section 2.3 of *PosSLP and Sum of Squares* (`arXiv:2403.00115`):

- `reversePolySLP` and `reversePolySLP_spec` (`lem:reversetheslp`): given a univariate `PolySLP`
  `P` of size `s` computing `f`, compute in polynomial time `(Q, m)` with `deg(f) ≤ m ≤ 2^s`,
  `Q.size ≤ 4 * s + 1`, and `Q.eval = x^m f(1/x)`.
- `degSLP_reduces_ordSLP` (`lem:degspltordslp`): `DegSLP ≤_P OrdSLP`.
- `ordSLP_reduces_degSLP` (`lem:ordspltdegslp`): `OrdSLP ≤_P DegSLP`.
- `ordSLP_equiv_degSLP` (Theorem in §2.3): `OrdSLP ≡_P DegSLP`.
- `ordSLP_reduces_div2SLP` and `degSLP_reduces_div2SLP` (`thm:divslphardasdegslp`):
  `OrdSLP ≡_P DegSLP ≤_P Div2SLP`.
-/

public section

namespace Papers.arxiv_2403_00115

open Cslib.Complexity Turing.MultiTapeTM
open IntSLP (encIntSLP)
open PolySLP (encPolySLP)

/-! ### Polynomial Reversal (`polyRev`) and Lemma `lem:reversetheslp` -/

/-- The `m`-reversal `x^m f(1/x)` of a univariate integer polynomial `f`:
its `j`-th coefficient is `f.coeff (m - j)` for `j ≤ m` and `0` otherwise. -/
noncomputable def polyRev (m : ℕ) (f : Polynomial ℤ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (m + 1), Polynomial.C (f.coeff k) * Polynomial.X ^ (m - k)

theorem coeff_polyRev (m : ℕ) (f : Polynomial ℤ) (j : ℕ) :
    (polyRev m f).coeff j = if j ≤ m then f.coeff (m - j) else 0 := by
  unfold polyRev
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j ≤ m
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single (m - j)]
    · have : m - (m - j) = j := by omega
      simp [this]
    · intro k hk hne
      rw [Finset.mem_range] at hk
      have : j ≠ m - k := by omega
      simp [this]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · simp only [hj, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    have : j ≠ m - k := by omega
    simp [this]

theorem polyRev_one_zero : polyRev 0 1 = 1 := by
  ext j
  rw [coeff_polyRev]
  cases j <;> simp [Polynomial.coeff_one]

theorem polyRev_X_one : polyRev 1 Polynomial.X = 1 := by
  ext j
  rw [coeff_polyRev]
  match j with
  | 0 => simp
  | 1 => simp [Polynomial.coeff_one]
  | j + 2 => simp [Polynomial.coeff_one]

private theorem coeff_eq_zero_of_natDegree_le {f : Polynomial ℤ} {m k : ℕ}
    (hdeg : f.natDegree ≤ m) (hk : m < k) : f.coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hk)

theorem polyRev_add {m₁ m₂ : ℕ} {f₁ f₂ : Polynomial ℤ}
    (h₁ : f₁.natDegree ≤ m₁) (h₂ : f₂.natDegree ≤ m₂) :
    polyRev (m₁ + m₂) (f₁ + f₂) =
      Polynomial.X ^ m₂ * polyRev m₁ f₁ + Polynomial.X ^ m₁ * polyRev m₂ f₂ := by
  ext j
  rw [coeff_polyRev, Polynomial.coeff_add, Polynomial.coeff_add,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', coeff_polyRev, coeff_polyRev]
  by_cases hj : j ≤ m₁ + m₂
  · simp only [hj, ↓reduceIte]
    have hL : (if m₂ ≤ j then if j - m₂ ≤ m₁ then f₁.coeff (m₁ - (j - m₂)) else 0 else 0) =
        f₁.coeff (m₁ + m₂ - j) := by
      split_ifs with h1 h2
      · congr 1; omega
      · omega
      · exact (coeff_eq_zero_of_natDegree_le h₁ (by omega)).symm
    have hR : (if m₁ ≤ j then if j - m₁ ≤ m₂ then f₂.coeff (m₂ - (j - m₁)) else 0 else 0) =
        f₂.coeff (m₁ + m₂ - j) := by
      split_ifs with h1 h2
      · congr 1; omega
      · omega
      · exact (coeff_eq_zero_of_natDegree_le h₂ (by omega)).symm
    rw [hL, hR]
  · simp only [hj, ↓reduceIte]
    have hL : (if m₂ ≤ j then if j - m₂ ≤ m₁ then f₁.coeff (m₁ - (j - m₂)) else 0 else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    have hR : (if m₁ ≤ j then if j - m₁ ≤ m₂ then f₂.coeff (m₂ - (j - m₁)) else 0 else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    rw [hL, hR, add_zero]

theorem polyRev_sub {m₁ m₂ : ℕ} {f₁ f₂ : Polynomial ℤ}
    (h₁ : f₁.natDegree ≤ m₁) (h₂ : f₂.natDegree ≤ m₂) :
    polyRev (m₁ + m₂) (f₁ - f₂) =
      Polynomial.X ^ m₂ * polyRev m₁ f₁ - Polynomial.X ^ m₁ * polyRev m₂ f₂ := by
  ext j
  rw [coeff_polyRev, Polynomial.coeff_sub, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', coeff_polyRev, coeff_polyRev]
  by_cases hj : j ≤ m₁ + m₂
  · simp only [hj, ↓reduceIte]
    have hL : (if m₂ ≤ j then if j - m₂ ≤ m₁ then f₁.coeff (m₁ - (j - m₂)) else 0 else 0) =
        f₁.coeff (m₁ + m₂ - j) := by
      split_ifs with h1 h2
      · congr 1; omega
      · omega
      · exact (coeff_eq_zero_of_natDegree_le h₁ (by omega)).symm
    have hR : (if m₁ ≤ j then if j - m₁ ≤ m₂ then f₂.coeff (m₂ - (j - m₁)) else 0 else 0) =
        f₂.coeff (m₁ + m₂ - j) := by
      split_ifs with h1 h2
      · congr 1; omega
      · omega
      · exact (coeff_eq_zero_of_natDegree_le h₂ (by omega)).symm
    rw [hL, hR]
  · simp only [hj, ↓reduceIte]
    have hL : (if m₂ ≤ j then if j - m₂ ≤ m₁ then f₁.coeff (m₁ - (j - m₂)) else 0 else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    have hR : (if m₁ ≤ j then if j - m₁ ≤ m₂ then f₂.coeff (m₂ - (j - m₁)) else 0 else 0) = 0 := by
      split_ifs <;> first | rfl | omega
    rw [hL, hR, sub_zero]

theorem polyRev_mul {m₁ m₂ : ℕ} {f₁ f₂ : Polynomial ℤ}
    (h₁ : f₁.natDegree ≤ m₁) (h₂ : f₂.natDegree ≤ m₂) :
    polyRev (m₁ + m₂) (f₁ * f₂) = polyRev m₁ f₁ * polyRev m₂ f₂ := by
  ext j
  rw [coeff_polyRev, Polynomial.coeff_mul]
  by_cases hj : j ≤ m₁ + m₂
  · simp only [hj, ↓reduceIte]
    rw [Polynomial.coeff_mul]
    -- Both sums range over pairs `(a, b)` with `a + b = m₁ + m₂ - j` (resp. `u + v = j`,
    -- `u ≤ m₁`, `v ≤ m₂`), corresponding via `(u, v) = (m₁ - a, m₂ - b)`.
    have hL : ∑ x ∈ Finset.antidiagonal (m₁ + m₂ - j), f₁.coeff x.1 * f₂.coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal (m₁ + m₂ - j)).filter (fun x => x.1 ≤ m₁ ∧ x.2 ≤ m₂),
          f₁.coeff x.1 * f₂.coeff x.2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hnot
      rw [Finset.mem_filter] at hnot
      have hgt : m₁ < x.1 ∨ m₂ < x.2 := by
        by_contra hle; push Not at hle; exact hnot ⟨hx, hle⟩
      rcases hgt with hgt | hgt
      · rw [coeff_eq_zero_of_natDegree_le h₁ hgt, zero_mul]
      · rw [coeff_eq_zero_of_natDegree_le h₂ hgt, mul_zero]
    have hR : ∑ x ∈ Finset.antidiagonal j, (polyRev m₁ f₁).coeff x.1 * (polyRev m₂ f₂).coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal j).filter (fun x => x.1 ≤ m₁ ∧ x.2 ≤ m₂),
          f₁.coeff (m₁ - x.1) * f₂.coeff (m₂ - x.2) := by
      have h1 : ∑ x ∈ Finset.antidiagonal j,
            (polyRev m₁ f₁).coeff x.1 * (polyRev m₂ f₂).coeff x.2 =
          ∑ x ∈ (Finset.antidiagonal j).filter (fun x => x.1 ≤ m₁ ∧ x.2 ≤ m₂),
            (polyRev m₁ f₁).coeff x.1 * (polyRev m₂ f₂).coeff x.2 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hx hnot
        rw [Finset.mem_filter] at hnot
        have hgt : ¬ x.1 ≤ m₁ ∨ ¬ x.2 ≤ m₂ := by
          by_contra hle; push Not at hle; exact hnot ⟨hx, hle⟩
        rcases hgt with hgt | hgt
        · simp [coeff_polyRev, hgt]
        · simp [coeff_polyRev, hgt]
      rw [h1]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_filter] at hx
      simp only [coeff_polyRev, hx.2.1, hx.2.2, ↓reduceIte]
    rw [hL, hR]
    refine Finset.sum_nbij (fun x => (m₁ - x.1, m₂ - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢
      exact ⟨by omega, by omega, by omega⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      have h1 : m₁ - x.1 = m₁ - y.1 := congrArg Prod.fst hxy
      have h2 : m₂ - x.2 = m₂ - y.2 := congrArg Prod.snd hxy
      exact Prod.ext (by omega) (by omega)
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hy
      refine ⟨(m₁ - y.1, m₂ - y.2), ?_, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨by omega, by omega, by omega⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      simp only [show m₁ - (m₁ - x.1) = x.1 by omega, show m₂ - (m₂ - x.2) = x.2 by omega]
  · simp only [hj, ↓reduceIte]
    symm
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : x.1 ≤ m₁
    · have h2 : ¬ x.2 ≤ m₂ := by omega
      simp [coeff_polyRev, h2]
    · simp [coeff_polyRev, h1]

/-- `X ^ k ∣ f` iff all coefficients below `k` vanish. -/
private theorem X_pow_dvd_iff_coeff_eq_zero (f : Polynomial ℤ) (k : ℕ) :
    Polynomial.X ^ k ∣ f ↔ ∀ j < k, f.coeff j = 0 := by
  rw [Polynomial.X_pow_dvd_iff]

/-- For `deg f ≤ m`, `deg f ≤ d ↔ X ^ (m - d) ∣ polyRev m f`. -/
theorem natDegree_le_iff_X_pow_dvd_polyRev {f : Polynomial ℤ} {m : ℕ}
    (hdeg : f.natDegree ≤ m) (d : ℕ) :
    f.natDegree ≤ d ↔ Polynomial.X ^ (m - d) ∣ polyRev m f := by
  rw [X_pow_dvd_iff_coeff_eq_zero]
  constructor
  · intro hd j hj
    rw [coeff_polyRev]
    split_ifs with hjm
    · exact coeff_eq_zero_of_natDegree_le hd (by omega)
    · rfl
  · intro hzero
    by_cases hf : f = 0
    · subst hf; simp
    · by_contra hgt
      have hlt : d < f.natDegree := Nat.lt_of_not_le hgt
      have hlead : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
      have h0 := hzero (m - f.natDegree) (by omega)
      have hle_m : m - f.natDegree ≤ m := Nat.sub_le _ _
      simp only [coeff_polyRev, hle_m, ↓reduceIte,
        show m - (m - f.natDegree) = f.natDegree by omega] at h0
      exact hlead h0

/-- For `deg f ≤ m` and `ℓ ≤ m`, `X ^ ℓ ∣ f ↔ (polyRev m f).natDegree ≤ m - ℓ`. -/
theorem X_pow_dvd_iff_natDegree_polyRev_le {f : Polynomial ℤ} {m ℓ : ℕ}
    (_hdeg : f.natDegree ≤ m) (hℓ : ℓ ≤ m) :
    Polynomial.X ^ ℓ ∣ f ↔ (polyRev m f).natDegree ≤ m - ℓ := by
  rw [X_pow_dvd_iff_coeff_eq_zero]
  constructor
  · intro hzero
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [coeff_polyRev]
    split_ifs with hjm
    · exact hzero (m - j) (by omega)
    · rfl
  · intro hd j hj
    have hcoeff := coeff_eq_zero_of_natDegree_le hd (k := m - j) (by omega)
    have hle_m : m - j ≤ m := Nat.sub_le _ _
    simp only [coeff_polyRev, hle_m, ↓reduceIte, show m - (m - j) = j by omega] at hcoeff
    exact hcoeff

/-! #### Polynomial-Time SLP Reversal Construction (`lem:reversetheslp`) -/

/-- Degree-bound register sequence for a `PolySLP`: `m_0 = 0`, `m_1 = 1`, `m_{2+i} = m_l + m_r`. -/
def degBoundRegs (gates : List SLPGate) : List ℕ :=
  gates.foldl (fun ms g => ms ++ [ms.getD g.lhs 0 + ms.getD g.rhs 0]) [0, 1]

/-- Register index holding `polyRev m_{idx} f_{idx}` inside the reversed SLP for a `PolySLP`
of size `s`. -/
def revRegIdx (s idx : ℕ) : ℕ :=
  if idx < 2 then 0 else (s + 2) + 3 * (idx - 2) + 2

/-- Three gates emitted for the `i`-th gate `g` of a `PolySLP` of size `s` inside Block 2. -/
def revGateTriplet (s : ℕ) (p : SLPGate × ℕ) : List SLPGate :=
  let g := p.1
  let base := (s + 2) + 3 * p.2
  let rl := revRegIdx s g.lhs
  let rr := revRegIdx s g.rhs
  match g.op with
  | .mul => [⟨.mul, rl, rr⟩, ⟨.mul, 0, base⟩, ⟨.mul, 0, base + 1⟩]
  | .add => [⟨.mul, g.rhs, rl⟩, ⟨.mul, g.lhs, rr⟩, ⟨.add, base, base + 1⟩]
  | .sub => [⟨.mul, g.rhs, rl⟩, ⟨.mul, g.lhs, rr⟩, ⟨.sub, base, base + 1⟩]

/-- Gate list for the reversed `PolySLP` (for nonempty `gates`, Block 1 ++ Block 2). -/
def reversePolySLPGates (gates : List SLPGate) : List SLPGate :=
  if gates.isEmpty then [⟨.mul, 0, 0⟩]
  else gates.map (fun g => ⟨.mul, g.lhs, g.rhs⟩) ++
    gates.zipIdx.flatMap (revGateTriplet gates.length)

private theorem degBoundRegs_append_singleton (gs : List SLPGate) (g : SLPGate) :
    degBoundRegs (gs ++ [g]) =
      degBoundRegs gs ++ [(degBoundRegs gs).getD g.lhs 0 + (degBoundRegs gs).getD g.rhs 0] := by
  simp [degBoundRegs, List.foldl_append]

private theorem length_degBoundRegs (gates : List SLPGate) :
    (degBoundRegs gates).length = 2 + gates.length := by
  induction gates using List.reverseRecOn with
  | nil => simp [degBoundRegs]
  | append_singleton gs g ih =>
    rw [degBoundRegs_append_singleton, List.length_append, List.length_singleton, ih,
      List.length_append, List.length_singleton]
    omega

private theorem degBoundRegs_spec (gates : List SLPGate) (hvalid : IsValidGates 2 gates) :
    ∀ k (_hk : k < 2 + gates.length),
      ((evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gates).getD k 0).natDegree ≤
        (degBoundRegs gates).getD k 0 ∧
      (degBoundRegs gates).getD k 0 ≤ 2 ^ (k - 1) ∧
      (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
        (gates.map fun g => SLPGate.mk .mul g.lhs g.rhs)).getD k 0 =
        Polynomial.X ^ ((degBoundRegs gates).getD k 0) := by
  induction gates using List.reverseRecOn with
  | nil =>
    intro k hk
    match k with
    | 0 => simp [degBoundRegs]
    | 1 => simp [degBoundRegs]
    | k + 2 => simp at hk
  | append_singleton gs g ih =>
    have hgs : IsValidGates 2 gs := fun i hi => by
      have := hvalid i (by simp; omega)
      simpa [List.getElem_append_left hi] using this
    have hg : g.lhs < 2 + gs.length ∧ g.rhs < 2 + gs.length := by
      have := hvalid gs.length (by simp)
      simpa using this
    have ih' := ih hgs
    intro k hk
    rw [List.length_append, List.length_singleton] at hk
    have hlen_m : (degBoundRegs gs).length = 2 + gs.length := length_degBoundRegs gs
    have hlen_f : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs).length =
        2 + gs.length := by simp
    have hlen_p : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
        (gs.map fun g => SLPGate.mk .mul g.lhs g.rhs)).length = 2 + gs.length := by simp
    by_cases hlt : k < 2 + gs.length
    · have hm : (degBoundRegs (gs ++ [g])).getD k 0 = (degBoundRegs gs).getD k 0 := by
        rw [degBoundRegs_append_singleton,
          List.getD_eq_getElem _ 0 (by rw [List.length_append, hlen_m]; omega),
          List.getElem_append_left (by rw [hlen_m]; omega),
          List.getD_eq_getElem _ 0 (by rw [hlen_m]; omega)]
      have hf : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) (gs ++ [g])).getD k 0 =
          (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs).getD k 0 :=
        getD_evalRegs_append_left _ gs [g] (by simpa using hlt)
      have hp : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
          ((gs ++ [g]).map fun g => SLPGate.mk .mul g.lhs g.rhs)).getD k 0 =
          (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
            (gs.map fun g => SLPGate.mk .mul g.lhs g.rhs)).getD k 0 := by
        rw [List.map_append, List.map_singleton]
        exact getD_evalRegs_append_left _ _ _ (by simpa using hlt)
      rw [hm, hf, hp]
      exact ih' k hlt
    · have hk_eq : k = 2 + gs.length := by omega
      subst hk_eq
      have hm : (degBoundRegs (gs ++ [g])).getD (2 + gs.length) 0 =
          (degBoundRegs gs).getD g.lhs 0 + (degBoundRegs gs).getD g.rhs 0 := by
        rw [degBoundRegs_append_singleton,
          List.getD_eq_getElem _ 0
            (by rw [List.length_append, List.length_singleton, hlen_m]; omega),
          List.getElem_append_right (by rw [hlen_m])]
        simp [hlen_m]
      have hf : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) (gs ++ [g])).getD
          (2 + gs.length) 0 =
          g.op.eval ((evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs).getD g.lhs 0)
            ((evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gs).getD g.rhs 0) := by
        rw [evalRegs_append_singleton,
          List.getD_eq_getElem _ 0
            (by rw [List.length_append, List.length_singleton, hlen_f]; omega),
          List.getElem_append_right (by rw [hlen_f])]
        simp [hlen_f]
      have hp : (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
          ((gs ++ [g]).map fun g => SLPGate.mk .mul g.lhs g.rhs)).getD (2 + gs.length) 0 =
          ((evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
            (gs.map fun g => SLPGate.mk .mul g.lhs g.rhs)).getD g.lhs 0) *
          ((evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
            (gs.map fun g => SLPGate.mk .mul g.lhs g.rhs)).getD g.rhs 0) := by
        rw [List.map_append, List.map_singleton, evalRegs_append_singleton,
          List.getD_eq_getElem _ 0
            (by rw [List.length_append, List.length_singleton, hlen_p]; omega),
          List.getElem_append_right (by rw [hlen_p])]
        simp [hlen_p]
      rw [hm, hf, hp]
      obtain ⟨hldeg, hlbd, hlpow⟩ := ih' g.lhs hg.1
      obtain ⟨hrdeg, hrbd, hrpow⟩ := ih' g.rhs hg.2
      refine ⟨?_, ?_, ?_⟩
      · cases g.op with
        | add => exact (Polynomial.natDegree_add_le _ _).trans (max_le (by omega) (by omega))
        | sub => exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
        | mul => exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hldeg hrdeg)
      · have h1 : 2 ^ (g.lhs - 1) ≤ 2 ^ gs.length :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ (g.rhs - 1) ≤ 2 ^ gs.length :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 + gs.length - 1 = gs.length + 1 := by omega
        rw [this, pow_succ, mul_two]
        omega
      · rw [hlpow, hrpow, ← pow_add]

private theorem reversePolySLPGates_valid (gates : List SLPGate) (hvalid : IsValidGates 2 gates) :
    IsValidGates 2 (reversePolySLPGates gates) := by
  unfold reversePolySLPGates
  split_ifs with hemp
  · exact PolySLP.one.valid
  · have hblock1 : IsValidGates 2 (gates.map fun g => ⟨.mul, g.lhs, g.rhs⟩) := by
      intro i hi
      rw [List.length_map] at hi
      rw [List.getElem_map]
      exact hvalid i hi
    refine isValidGates_append hblock1 ?_
    intro idx hidx
    rw [List.length_map]
    -- Each flatMap triplet has length 3, so `idx = 3 * q + r` with `q < gates.length`, `r < 3`.
    have htri_len : ∀ x ∈ gates.zipIdx, (revGateTriplet gates.length x).length = 3 := by
      intro x _
      unfold revGateTriplet; dsimp only
      cases x.1.op <;> rfl
    have hflat_len : (gates.zipIdx.flatMap (revGateTriplet gates.length)).length =
        3 * gates.length := by
      rw [List.length_flatMap]
      have hmap : gates.zipIdx.map (fun x => (revGateTriplet gates.length x).length) =
          List.replicate gates.length 3 := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.getElem_map, List.getElem_replicate]
        exact htri_len _ (List.getElem_mem _)
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
    rw [hflat_len] at hidx
    let q := idx / 3
    let r := idx % 3
    have hq : q < gates.length := by omega
    have hr : r < 3 := Nat.mod_lt _ (by norm_num)
    have hidx_eq : idx = 3 * q + r := by omega
    have hget_flat : ∀ (k : ℕ) (hk : k < gates.length) (r' : ℕ) (hr' : r' < 3)
        (h3 : 3 * k + r' < (gates.zipIdx.flatMap (revGateTriplet gates.length)).length),
        (gates.zipIdx.flatMap (revGateTriplet gates.length))[3 * k + r'] =
          (revGateTriplet gates.length (gates[k], k))[r']'(by
            have hmem : (gates[k], k) ∈ gates.zipIdx := by
              have hz : gates.zipIdx[k]'(by simpa using hk) = (gates[k], k) := by simp
              rw [← hz]; exact List.getElem_mem _
            have := htri_len _ hmem; omega) := by
      -- General helper for uniform-length flatMap indexing
      have hgen : ∀ (l : List (SLPGate × ℕ)) (f : SLPGate × ℕ → List SLPGate)
          (hf : ∀ x ∈ l, (f x).length = 3) (k : ℕ) (hk : k < l.length) (r' : ℕ) (hr' : r' < 3)
          (h3 : 3 * k + r' < (l.flatMap f).length),
          (l.flatMap f)[3 * k + r'] =
            (f l[k])[r']'(by rw [hf _ (List.getElem_mem _)]; exact hr') := by
        intro l f
        induction l with
        | nil => intro _ k hk; simp at hk
        | cons a as ih =>
          intro hf k hk r' hr' h3
          have ha3 : (f a).length = 3 := hf a (List.mem_cons_self ..)
          cases k with
          | zero =>
            simp only [List.flatMap_cons, mul_zero, zero_add]
            rw [List.getElem_append_left (by omega)]
            rfl
          | succ k =>
            simp only [List.flatMap_cons]
            rw [List.getElem_append_right (by omega)]
            have hsub : 3 * (k + 1) + r' - (f a).length = 3 * k + r' := by omega
            simp only [hsub]
            exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) k
              (by simp at hk; omega) r' hr' _
      intro k hk r' hr' h3
      have hzip : gates.zipIdx[k]'(by simpa using hk) = (gates[k], k) := by simp
      have h := hgen gates.zipIdx (revGateTriplet gates.length) htri_len k (by simpa using hk)
        r' hr' h3
      simpa [hzip] using h
    have hg := hvalid q hq
    have helem := hget_flat q hq r hr (by rw [hflat_len]; omega)
    have hidx_rw : (gates.zipIdx.flatMap (revGateTriplet gates.length))[idx] =
        (revGateTriplet gates.length (gates[q], q))[r]'(by
          have hmem : (gates[q], q) ∈ gates.zipIdx := by
            have hz : gates.zipIdx[q]'(by simpa using hq) = (gates[q], q) := by simp
            rw [← hz]; exact List.getElem_mem _
          have := htri_len _ hmem; omega) := by
      simpa [← hidx_eq] using helem
    rw [hidx_rw]
    have htri_valid : ∀ (g : SLPGate) (hg' : g.lhs < 2 + q ∧ g.rhs < 2 + q)
        (r0 : ℕ) (hidx_r : 3 * q + r0 = idx)
        (hr' : r0 < (revGateTriplet gates.length (g, q)).length),
        ((revGateTriplet gates.length (g, q))[r0]'hr').lhs < 2 + gates.length + idx ∧
        ((revGateTriplet gates.length (g, q))[r0]'hr').rhs < 2 + gates.length + idx := by
      rintro ⟨op, l, r'⟩ ⟨hl, hr''⟩ r0 hidx_r hr'
      dsimp only at hl hr''
      have hrl : revRegIdx gates.length l < 2 + gates.length + 3 * q := by
        unfold revRegIdx; split_ifs <;> omega
      have hrr : revRegIdx gates.length r' < 2 + gates.length + 3 * q := by
        unfold revRegIdx; split_ifs <;> omega
      unfold revGateTriplet at hr' ⊢
      dsimp only at hr' ⊢
      have hr0_lt : r0 < 3 := by
        cases op <;> simp only [List.length_cons, List.length_nil] at hr' <;> omega
      rcases (by omega : r0 = 0 ∨ r0 = 1 ∨ r0 = 2) with rfl | rfl | rfl <;>
        cases op <;> simp only [List.getElem_cons_zero, List.getElem_cons_succ] <;> omega
    exact htri_valid gates[q] hg r hidx_eq.symm _

private theorem reversePolySLPGates_eval_aux (gates : List SLPGate)
    (hvalid : IsValidGates 2 gates) :
    let s := gates.length
    let p1 := gates.map (fun g => SLPGate.mk .mul g.lhs g.rhs)
    let regs1 := evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) p1
    let ms := degBoundRegs gates
    let fs := evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) gates
    ∀ k (_hk : k ≤ s),
      ∀ i (_hi : i < 2 + k),
        (evalRegs regs1 ((gates.take k).zipIdx.flatMap (revGateTriplet s))).getD
          (revRegIdx s i) 0 = polyRev (ms.getD i 0) (fs.getD i 0) := by
  intro s p1 regs1 ms fs k
  induction k with
  | zero =>
    intro _ i hi
    have h0 : regs1.getD 0 0 = 1 := by
      have := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) [] p1
        (j := 0) (by simp)
      simpa [regs1] using this
    have hms0 : ms.getD 0 0 = 0 := by
      have : ∀ gs, (degBoundRegs gs).getD 0 0 = 0 := by
        intro gs; induction gs using List.reverseRecOn with
        | nil => rfl
        | append_singleton gs g ih =>
          rw [degBoundRegs_append_singleton,
            List.getD_eq_getElem _ 0 (by simp [length_degBoundRegs]),
            List.getElem_append_left (by simp [length_degBoundRegs]),
            ← List.getD_eq_getElem _ 0 (by simp [length_degBoundRegs])]
          exact ih
      exact this gates
    have hms1 : ms.getD 1 0 = 1 := by
      have : ∀ gs, (degBoundRegs gs).getD 1 0 = 1 := by
        intro gs; induction gs using List.reverseRecOn with
        | nil => rfl
        | append_singleton gs g ih =>
          rw [degBoundRegs_append_singleton,
            List.getD_eq_getElem _ 0 (by simp [length_degBoundRegs]),
            List.getElem_append_left (by simp [length_degBoundRegs]; omega),
            ← List.getD_eq_getElem _ 0 (by simp [length_degBoundRegs]; omega)]
          exact ih
      exact this gates
    have hfs0 : fs.getD 0 0 = 1 := by
      have := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) [] gates
        (j := 0) (by simp)
      simpa [fs] using this
    have hfs1 : fs.getD 1 0 = Polynomial.X := by
      have := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) [] gates
        (j := 1) (by simp)
      simpa [fs] using this
    simp only [List.take_zero, List.zipIdx_nil, List.flatMap_nil, evalRegs_nil]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [show revRegIdx s 0 = 0 from rfl, h0, hms0, hfs0, polyRev_one_zero]
    · rw [show revRegIdx s 1 = 0 from rfl, h0, hms1, hfs1, polyRev_X_one]
  | succ k ih =>
    intro hk
    have hk_lt : k < s := by omega
    have htake : gates.take (k + 1) = gates.take k ++ [gates[k]] :=
      List.take_succ_eq_append_getElem hk_lt
    have hzip : (gates.take (k + 1)).zipIdx = (gates.take k).zipIdx ++ [(gates[k], k)] := by
      rw [htake, List.zipIdx_append]
      simp [List.length_take, Nat.min_eq_left (by omega : k ≤ gates.length)]
    have hb2 : (gates.take (k + 1)).zipIdx.flatMap (revGateTriplet s) =
        (gates.take k).zipIdx.flatMap (revGateTriplet s) ++ revGateTriplet s (gates[k], k) := by
      rw [hzip, List.flatMap_append, List.flatMap_singleton]
    set b2k := (gates.take k).zipIdx.flatMap (revGateTriplet s)
    set regsk := evalRegs regs1 b2k
    have htri_len : ∀ x ∈ (gates.take k).zipIdx, (revGateTriplet s x).length = 3 := by
      intro x _; unfold revGateTriplet; dsimp only; cases x.1.op <;> rfl
    have hb2k_len : b2k.length = 3 * k := by
      rw [List.length_flatMap]
      have hlen_tk : (gates.take k).zipIdx.length = k := by
        simp [List.length_take, Nat.min_eq_left (by omega : k ≤ gates.length)]
      have hmap : (gates.take k).zipIdx.map (fun x => (revGateTriplet s x).length) =
          List.replicate k 3 := by
        apply List.ext_getElem (by simp [hlen_tk])
        intro j hj _
        simp only [List.getElem_map, List.getElem_replicate]
        exact htri_len _ (List.getElem_mem _)
      rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
    have hregsk_len : regsk.length = s + 2 + 3 * k := by
      simp only [regsk, regs1, length_evalRegs, List.length_cons, List.length_nil, p1,
        List.length_map, hb2k_len, s]
      omega
    have ih' := ih (by omega)
    intro i hi
    rw [hb2, evalRegs_append]
    by_cases hlt : i < 2 + k
    · have hidx_lt : revRegIdx s i < regsk.length := by
        rw [hregsk_len]; unfold revRegIdx; split_ifs <;> omega
      have hleft := getD_evalRegs_append_left regsk [] (revGateTriplet s (gates[k], k))
        (by simpa using hidx_lt)
      simpa [regsk] using hleft.trans (ih' i hlt)
    · have hi_eq : i = 2 + k := by omega
      subst hi_eq
      set g := gates[k]
      have hg : g.lhs < 2 + k ∧ g.rhs < 2 + k := hvalid k hk_lt
      have hrl := ih' g.lhs hg.1
      have hrr := ih' g.rhs hg.2
      have hspec := degBoundRegs_spec gates hvalid
      have hl_spec := hspec g.lhs (by omega)
      have hr_spec := hspec g.rhs (by omega)
      have hreg_p1 : ∀ idx < 2 + s, regsk.getD idx 0 = regs1.getD idx 0 := by
        intro idx hidx
        have h := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) p1 b2k
          (j := idx) (by simp [p1]; omega)
        simpa [regsk, regs1, evalRegs_append] using h
      have hreg0 : regsk.getD 0 0 = 1 := by
        rw [hreg_p1 0 (by omega)]
        have := getD_evalRegs_append_left ([1, Polynomial.X] : List (Polynomial ℤ)) [] p1
          (j := 0) (by simp)
        simpa [regs1] using this
      have hregL_pow : regsk.getD g.lhs 0 = Polynomial.X ^ (ms.getD g.lhs 0) := by
        rw [hreg_p1 g.lhs (by omega)]; exact hl_spec.2.2
      have hregR_pow : regsk.getD g.rhs 0 = Polynomial.X ^ (ms.getD g.rhs 0) := by
        rw [hreg_p1 g.rhs (by omega)]; exact hr_spec.2.2
      -- Relate `ms.getD (2 + k)` and `fs.getD (2 + k)` to `g.lhs` and `g.rhs`.
      have hmk : ms.getD (2 + k) 0 = ms.getD g.lhs 0 + ms.getD g.rhs 0 := by
        have hpref : gates.take (k + 1) <+: gates := List.take_prefix (k + 1) gates
        obtain ⟨rest, hrest⟩ := hpref
        have hlen_tk : (gates.take k).length = k := List.length_take_of_le (by omega)
        have hm_pref : ∀ gs₁ gs₂ j, j < 2 + gs₁.length →
            (degBoundRegs (gs₁ ++ gs₂)).getD j 0 = (degBoundRegs gs₁).getD j 0 := by
          intro gs₁ gs₂ j hj
          induction gs₂ using List.reverseRecOn with
          | nil => simp
          | append_singleton as a iha =>
            rw [← List.append_assoc, degBoundRegs_append_singleton,
              List.getD_eq_getElem _ 0 (by simp [length_degBoundRegs]; omega),
              List.getElem_append_left (by simp [length_degBoundRegs]; omega),
              ← List.getD_eq_getElem _ 0 (by simp [length_degBoundRegs]; omega)]
            exact iha
        have hm1 : ms.getD (2 + k) 0 = (degBoundRegs (gates.take (k + 1))).getD (2 + k) 0 := by
          dsimp only [ms]; conv_lhs => rw [← hrest]
          exact hm_pref (gates.take (k + 1)) rest (2 + k) (by rw [htake]; simp [hlen_tk])
        have hmL : ms.getD g.lhs 0 = (degBoundRegs (gates.take k)).getD g.lhs 0 := by
          dsimp only [ms]; conv_lhs => rw [← hrest, htake, List.append_assoc]
          exact hm_pref (gates.take k) (g :: rest) g.lhs (by rw [hlen_tk]; exact hg.1)
        have hmR : ms.getD g.rhs 0 = (degBoundRegs (gates.take k)).getD g.rhs 0 := by
          dsimp only [ms]; conv_lhs => rw [← hrest, htake, List.append_assoc]
          exact hm_pref (gates.take k) (g :: rest) g.rhs (by rw [hlen_tk]; exact hg.2)
        rw [hm1, hmL, hmR, htake, degBoundRegs_append_singleton,
          List.getD_eq_getElem _ 0 (by simp [length_degBoundRegs, hlen_tk]),
          List.getElem_append_right (by simp [length_degBoundRegs, hlen_tk])]
        simp [length_degBoundRegs, hlen_tk]
      have hfk : fs.getD (2 + k) 0 = g.op.eval (fs.getD g.lhs 0) (fs.getD g.rhs 0) := by
        have hpref : gates.take (k + 1) <+: gates := List.take_prefix (k + 1) gates
        obtain ⟨rest, hrest⟩ := hpref
        have hlen_tk : (gates.take k).length = k := List.length_take_of_le (by omega)
        have hf1 : fs.getD (2 + k) 0 =
            (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ))
              (gates.take (k + 1))).getD (2 + k) 0 := by
          dsimp only [fs]; conv_lhs => rw [← hrest]
          exact getD_evalRegs_append_left _ (gates.take (k + 1)) rest
            (by rw [htake]; simp [hlen_tk])
        have hfL : fs.getD g.lhs 0 =
            (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) (gates.take k)).getD g.lhs 0 := by
          dsimp only [fs]; conv_lhs => rw [← hrest, htake, List.append_assoc]
          exact getD_evalRegs_append_left _ (gates.take k) (g :: rest)
            (by simp only [List.length_cons, List.length_nil, hlen_tk]; exact hg.1)
        have hfR : fs.getD g.rhs 0 =
            (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) (gates.take k)).getD g.rhs 0 := by
          dsimp only [fs]; conv_lhs => rw [← hrest, htake, List.append_assoc]
          exact getD_evalRegs_append_left _ (gates.take k) (g :: rest)
            (by simp only [List.length_cons, List.length_nil, hlen_tk]; exact hg.2)
        rw [hf1, hfL, hfR, htake, evalRegs_append_singleton,
          List.getD_eq_getElem _ 0 (by simp [hlen_tk]),
          List.getElem_append_right (by simp [hlen_tk])]
        simp [hlen_tk]
      have hrev_idx : revRegIdx s (2 + k) = regsk.length + 2 := by
        unfold revRegIdx; rw [hregsk_len]; simp; omega
      have hlast3 : ∀ g₀ g₁ g₂ : SLPGate,
          (evalRegs regsk [g₀, g₁, g₂]).getD (regsk.length + 2) 0 =
            let r1 := regsk ++ [g₀.op.eval (regsk.getD g₀.lhs 0) (regsk.getD g₀.rhs 0)]
            let r2 := r1 ++ [g₁.op.eval (r1.getD g₁.lhs 0) (r1.getD g₁.rhs 0)]
            g₂.op.eval (r2.getD g₂.lhs 0) (r2.getD g₂.rhs 0) := by
        intro g₀ g₁ g₂
        have hstep : evalRegs regsk [g₀, g₁, g₂] =
            let r1 := regsk ++ [g₀.op.eval (regsk.getD g₀.lhs 0) (regsk.getD g₀.rhs 0)]
            let r2 := r1 ++ [g₁.op.eval (r1.getD g₁.lhs 0) (r1.getD g₁.rhs 0)]
            r2 ++ [g₂.op.eval (r2.getD g₂.lhs 0) (r2.getD g₂.rhs 0)] := by
          simp [evalRegs_cons]
        rw [hstep, List.getD_eq_getElem _ 0 (by simp), List.getElem_append_right (by simp)]
        simp
      have hrl_lt : revRegIdx s g.lhs < regsk.length := by
        rw [hregsk_len]; unfold revRegIdx; split_ifs <;> omega
      have hrr_lt : revRegIdx s g.rhs < regsk.length := by
        rw [hregsk_len]; unfold revRegIdx; split_ifs <;> omega
      have hgl_lt : g.lhs < regsk.length := by rw [hregsk_len]; omega
      have hgr_lt : g.rhs < regsk.length := by rw [hregsk_len]; omega
      have hget_app : ∀ (l : List (Polynomial ℤ)) (x : Polynomial ℤ) (idx : ℕ),
          idx < l.length → (l ++ [x]).getD idx 0 = l.getD idx 0 := by
        intro l x idx hidx
        rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_append_left hidx,
          List.getD_eq_getElem _ 0 hidx]
      have hget_end : ∀ (l : List (Polynomial ℤ)) (x : Polynomial ℤ),
          (l ++ [x]).getD l.length 0 = x := by
        intro l x
        rw [List.getD_eq_getElem _ 0 (by simp), List.getElem_append_right le_rfl]
        simp
      rw [hrev_idx, hmk, hfk]
      unfold revGateTriplet; dsimp only
      cases hop : g.op with
      | mul =>
        change (evalRegs regsk [_, _, _]).getD (regsk.length + 2) 0 = _
        rw [hlast3]
        simp only [SLPOp.eval_mul, hrl, hrr]
        have h0_1 : (regsk ++ [polyRev (ms.getD g.lhs 0) (fs.getD g.lhs 0) *
            polyRev (ms.getD g.rhs 0) (fs.getD g.rhs 0)]).getD 0 0 = 1 := by
          rw [hget_app _ _ 0 (by rw [hregsk_len]; omega), hreg0]
        have hend1 : (regsk ++ [polyRev (ms.getD g.lhs 0) (fs.getD g.lhs 0) *
            polyRev (ms.getD g.rhs 0) (fs.getD g.rhs 0)]).getD (s + 2 + 3 * k) 0 =
            polyRev (ms.getD g.lhs 0) (fs.getD g.lhs 0) *
              polyRev (ms.getD g.rhs 0) (fs.getD g.rhs 0) := by
          rw [← hregsk_len]; exact hget_end _ _
        simp only [h0_1, hend1, one_mul]
        have h0_2 : ((regsk ++ [polyRev (ms.getD g.lhs 0) (fs.getD g.lhs 0) *
            polyRev (ms.getD g.rhs 0) (fs.getD g.rhs 0)]) ++
            [polyRev (ms.getD g.lhs 0) (fs.getD g.lhs 0) *
              polyRev (ms.getD g.rhs 0) (fs.getD g.rhs 0)]).getD 0 0 = 1 := by
          rw [hget_app _ _ 0 (by simp [hregsk_len]), h0_1]
        have hend2 : ((regsk ++ [polyRev (ms.getD g.lhs 0) (fs.getD g.lhs 0) *
            polyRev (ms.getD g.rhs 0) (fs.getD g.rhs 0)]) ++
            [polyRev (ms.getD g.lhs 0) (fs.getD g.lhs 0) *
              polyRev (ms.getD g.rhs 0) (fs.getD g.rhs 0)]).getD (s + 2 + 3 * k + 1) 0 =
            polyRev (ms.getD g.lhs 0) (fs.getD g.lhs 0) *
              polyRev (ms.getD g.rhs 0) (fs.getD g.rhs 0) := by
          have : s + 2 + 3 * k + 1 = (regsk ++ [polyRev (ms.getD g.lhs 0) (fs.getD g.lhs 0) *
              polyRev (ms.getD g.rhs 0) (fs.getD g.rhs 0)]).length := by simp [hregsk_len]
          rw [this]; exact hget_end _ _
        rw [h0_2, hend2, one_mul, polyRev_mul hl_spec.1 hr_spec.1]
      | add =>
        change (evalRegs regsk [_, _, _]).getD (regsk.length + 2) 0 = _
        rw [hlast3]
        simp only [SLPOp.eval_mul, SLPOp.eval_add, hrl, hregR_pow]
        set v1 := Polynomial.X ^ (ms.getD g.rhs 0) *
          polyRev (ms.getD g.lhs 0) (fs.getD g.lhs 0)
        rw [hget_app regsk v1 g.lhs hgl_lt, hget_app regsk v1 (revRegIdx s g.rhs) hrr_lt,
          hregL_pow, hrr]
        set v2 := Polynomial.X ^ (ms.getD g.lhs 0) *
          polyRev (ms.getD g.rhs 0) (fs.getD g.rhs 0)
        have hbase0 : ((regsk ++ [v1]) ++ [v2]).getD (s + 2 + 3 * k) 0 = v1 := by
          rw [hget_app (regsk ++ [v1]) v2 (s + 2 + 3 * k) (by simp [hregsk_len]), ← hregsk_len]
          exact hget_end regsk v1
        have hbase1 : ((regsk ++ [v1]) ++ [v2]).getD (s + 2 + 3 * k + 1) 0 = v2 := by
          have : s + 2 + 3 * k + 1 = (regsk ++ [v1]).length := by simp [hregsk_len]
          rw [this]; exact hget_end (regsk ++ [v1]) v2
        rw [hbase0, hbase1, polyRev_add hl_spec.1 hr_spec.1]
      | sub =>
        change (evalRegs regsk [_, _, _]).getD (regsk.length + 2) 0 = _
        rw [hlast3]
        simp only [SLPOp.eval_mul, SLPOp.eval_sub, hrl, hregR_pow]
        set v1 := Polynomial.X ^ (ms.getD g.rhs 0) *
          polyRev (ms.getD g.lhs 0) (fs.getD g.lhs 0)
        rw [hget_app regsk v1 g.lhs hgl_lt, hget_app regsk v1 (revRegIdx s g.rhs) hrr_lt,
          hregL_pow, hrr]
        set v2 := Polynomial.X ^ (ms.getD g.lhs 0) *
          polyRev (ms.getD g.rhs 0) (fs.getD g.rhs 0)
        have hbase0 : ((regsk ++ [v1]) ++ [v2]).getD (s + 2 + 3 * k) 0 = v1 := by
          rw [hget_app (regsk ++ [v1]) v2 (s + 2 + 3 * k) (by simp [hregsk_len]), ← hregsk_len]
          exact hget_end regsk v1
        have hbase1 : ((regsk ++ [v1]) ++ [v2]).getD (s + 2 + 3 * k + 1) 0 = v2 := by
          have : s + 2 + 3 * k + 1 = (regsk ++ [v1]).length := by simp [hregsk_len]
          rw [this]; exact hget_end (regsk ++ [v1]) v2
        rw [hbase0, hbase1, polyRev_sub hl_spec.1 hr_spec.1]

/-- **Lemma (`lem:reversetheslp`) construction**: given `P : PolySLP`, construct `(Q, m)` where
`deg(P.eval) ≤ m ≤ 2 ^ P.size`, `Q.size ≤ 4 * P.size + 1`, and `Q.eval = polyRev m P.eval`. -/
def reversePolySLP (P : PolySLP) : PolySLP × ℕ :=
  (⟨reversePolySLPGates P.gates, reversePolySLPGates_valid P.gates P.valid⟩,
    (degBoundRegs P.gates).getLastD 1)

/-- Specification of `reversePolySLP` (`lem:reversetheslp`). -/
theorem reversePolySLP_spec (P : PolySLP) :
    let (Q, m) := reversePolySLP P
    P.eval.natDegree ≤ m ∧ m ≤ 2 ^ P.size ∧ Q.size ≤ 4 * P.size + 1 ∧
      Q.eval = polyRev m P.eval := by
  dsimp only [reversePolySLP]
  have hlen_m : (degBoundRegs P.gates).length = 2 + P.gates.length := length_degBoundRegs P.gates
  have hm_last : (degBoundRegs P.gates).getLastD 1 =
      (degBoundRegs P.gates).getD (1 + P.gates.length) 0 := by
    have hpos : 0 < (degBoundRegs P.gates).length := by omega
    have hne : degBoundRegs P.gates ≠ [] := List.ne_nil_of_length_pos hpos
    have h1 : ∀ (l : List ℕ) (hl : 0 < l.length) (d : ℕ), l.getLastD d = l[l.length - 1] := by
      intro l; induction l with
      | nil => intro h; simp at h
      | cons a as ih =>
        cases as with
        | nil => intro _ _; simp
        | cons b bs => intro _ _; rw [List.getLastD_cons]; exact ih (by simp) a
    rw [h1 _ hpos 1, List.getD_eq_getElem _ 0 (by omega)]
    congr 1; omega
  have hspec := degBoundRegs_spec P.gates P.valid (1 + P.gates.length) (by omega)
  have hP_eval : P.eval =
      (evalRegs ([1, Polynomial.X] : List (Polynomial ℤ)) P.gates).getD (1 + P.gates.length) 0 := by
    have h := evalOutput_eq_getD_last (init := ([1, Polynomial.X] : List (Polynomial ℤ)))
      (by simp) P.gates
    simpa [PolySLP.eval_eq_evalOutput] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm_last, hP_eval]; exact hspec.1
  · rw [hm_last]; simpa [PolySLP.size_eq_length] using hspec.2.1
  · rw [PolySLP.size_eq_length, PolySLP.size_eq_length]
    unfold reversePolySLPGates
    dsimp only
    split_ifs with hemp
    · simp
    · simp only [List.length_append, List.length_map, List.length_flatMap]
      have htri : ∀ x ∈ P.gates.zipIdx, (revGateTriplet P.gates.length x).length = 3 := by
        intro x _; unfold revGateTriplet; dsimp only; cases x.1.op <;> rfl
      have hsum : (P.gates.zipIdx.map fun x => (revGateTriplet P.gates.length x).length).sum =
          3 * P.gates.length := by
        have hmap : P.gates.zipIdx.map (fun x => (revGateTriplet P.gates.length x).length) =
            List.replicate P.gates.length 3 := by
          apply List.ext_getElem (by simp)
          intro i hi _
          simp only [List.getElem_map, List.getElem_replicate]
          exact htri _ (List.getElem_mem _)
        rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
      rw [hsum]; omega
  · rw [hm_last, hP_eval, PolySLP.eval_eq_evalOutput]
    unfold reversePolySLPGates
    rcases P with ⟨gates, hvalid⟩
    dsimp only
    cases gates with
    | nil =>
      simp [evalOutput_eq_getLastD, evalRegs_cons, degBoundRegs, polyRev_X_one]
    | cons g gs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have haux := reversePolySLPGates_eval_aux (g :: gs) hvalid (g :: gs).length le_rfl
        (1 + (g :: gs).length) (by omega)
      rw [List.take_length] at haux
      have hrev_last : revRegIdx (g :: gs).length (1 + (g :: gs).length) =
          1 + ((g :: gs).map (fun g => SLPGate.mk .mul g.lhs g.rhs) ++
            (g :: gs).zipIdx.flatMap (revGateTriplet (g :: gs).length)).length := by
        unfold revRegIdx
        have htri : ∀ x ∈ (g :: gs).zipIdx, (revGateTriplet (g :: gs).length x).length = 3 := by
          intro x _; unfold revGateTriplet; dsimp only; cases x.1.op <;> rfl
        have hflat : ((g :: gs).zipIdx.flatMap (revGateTriplet (g :: gs).length)).length =
            3 * (g :: gs).length := by
          rw [List.length_flatMap]
          have hmap : (g :: gs).zipIdx.map (fun x => (revGateTriplet (g :: gs).length x).length) =
              List.replicate (g :: gs).length 3 := by
            apply List.ext_getElem (by simp)
            intro i hi _
            simp only [List.getElem_map, List.getElem_replicate]
            exact htri _ (List.getElem_mem _)
          rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
        rw [List.length_append, List.length_map, hflat]
        simp only [List.length_cons]
        split_ifs <;> omega
      have hout := evalOutput_eq_getD_last (init := ([1, Polynomial.X] : List (Polynomial ℤ)))
        (by simp) ((g :: gs).map (fun g => SLPGate.mk .mul g.lhs g.rhs) ++
          (g :: gs).zipIdx.flatMap (revGateTriplet (g :: gs).length))
      have hlen2 : ([1, Polynomial.X] : List (Polynomial ℤ)).length = 2 := rfl
      rw [hlen2] at hout
      rw [hout]
      have hidx_eq : 2 + ((g :: gs).map (fun g => SLPGate.mk .mul g.lhs g.rhs) ++
          (g :: gs).zipIdx.flatMap (revGateTriplet (g :: gs).length)).length - 1 =
          revRegIdx (g :: gs).length (1 + (g :: gs).length) := by
        rw [hrev_last]; omega
      rw [hidx_eq, evalRegs_append]
      exact haux

@[fun_prop]
theorem computableInPolyTime_reversePolySLP :
    ComputableInPolyTime reversePolySLP encPolySLP (encPair encPolySLP encNat) := by
  -- Component 1: `reversePolySLPGates P.gates` in polynomial time.
  have hQ :
      ComputableInPolyTime (fun P : PolySLP => (reversePolySLP P).1) encPolySLP encPolySLP := by
    have hgs : ComputableInPolyTime PolySLP.gates encPolySLP (encList encSLPGate) := by fun_prop
    have hisEmp : ComputableInPolyTime (fun P : PolySLP => P.gates.isEmpty) encPolySLP encBool :=
      (ComputableInPolyTime.listIsEmpty' encSLPGate).comp hgs
    have hblock1 : ComputableInPolyTime
        (fun P : PolySLP => P.gates.map fun g => SLPGate.mk .mul g.lhs g.rhs)
        encPolySLP (encList encSLPGate) :=
      (ComputableInPolyTime.map
        (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul)
          computableInPolyTime_slpGate_lhs computableInPolyTime_slpGate_rhs)).comp hgs
    have hlen : ComputableInPolyTime (fun P : PolySLP => P.gates.length) encPolySLP encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length encSLPGate).comp hgs)
    have hzip : ComputableInPolyTime (fun P : PolySLP => P.gates.zipIdx)
        encPolySLP (encList (encPair encSLPGate encUnary)) :=
      (ComputableInPolyTime.zipIdx encSLPGate).comp hgs
    have hrevIdx : ComputableInPolyTime (fun p : ℕ × ℕ => revRegIdx p.1 p.2)
        (encPair encNat encNat) encNat := by
      have hs : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encNat encNat) encNat := by
        fun_prop
      have hi : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encNat encNat) encNat := by
        fun_prop
      have hcond := hi.binary_lt' (ComputableInPolyTime.const 2)
      have hval := ((hs.binary_add' (ComputableInPolyTime.const 2)).binary_add'
        (ComputableInPolyTime.binary_mul.comp
          ((ComputableInPolyTime.const 3).prod
            (hi.binary_sub' (ComputableInPolyTime.const 2))))).binary_add'
        (ComputableInPolyTime.const 2)
      exact (ComputableInPolyTime.ite hcond (ComputableInPolyTime.const 0) hval).of_enc_eq fun p =>
        congrArg encNat (by unfold revRegIdx; by_cases h : p.2 < 2 <;> simp [h])
    have htri : ComputableInPolyTime
        (fun q : ℕ × (SLPGate × ℕ) => revGateTriplet q.1 q.2)
        (encPair encNat (encPair encSLPGate encUnary)) (encList encSLPGate) := by
      have hs : ComputableInPolyTime (fun q : ℕ × (SLPGate × ℕ) => q.1)
          (encPair encNat (encPair encSLPGate encUnary)) encNat := by fun_prop
      have hidx : ComputableInPolyTime (fun q : ℕ × (SLPGate × ℕ) => q.2.2)
          (encPair encNat (encPair encSLPGate encUnary)) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hlhs : ComputableInPolyTime (fun q : ℕ × (SLPGate × ℕ) => q.2.1.lhs)
          (encPair encNat (encPair encSLPGate encUnary)) encNat := by fun_prop
      have hrhs : ComputableInPolyTime (fun q : ℕ × (SLPGate × ℕ) => q.2.1.rhs)
          (encPair encNat (encPair encSLPGate encUnary)) encNat := by fun_prop
      have hbase := (hs.binary_add' (ComputableInPolyTime.const 2)).binary_add'
        (ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 3).prod hidx))
      have hbase1 := hbase.binary_add' (ComputableInPolyTime.const 1)
      have hrl := hrevIdx.comp (hs.prod hlhs)
      have hrr := hrevIdx.comp (hs.prod hrhs)
      have htoPair : ComputableInPolyTime
          (fun q : ℕ × (SLPGate × ℕ) => q.2.1.op.toBoolPair)
          (encPair encNat (encPair encSLPGate encUnary)) (encPair encBool encBool) :=
        (ComputableInPolyTime.of_eq fun op => (encSLPOp_apply op).symm).comp (by fun_prop)
      have hf1 := (ComputableInPolyTime.fst encBool encBool).comp htoPair
      have hf2 := (ComputableInPolyTime.snd encBool encBool).comp htoPair
      have hmul3 : ComputableInPolyTime
          (fun q : ℕ × (SLPGate × ℕ) =>
            [SLPGate.mk .mul (revRegIdx q.1 q.2.1.lhs) (revRegIdx q.1 q.2.1.rhs),
             SLPGate.mk .mul 0 ((q.1 + 2) + 3 * q.2.2),
             SLPGate.mk .mul 0 (((q.1 + 2) + 3 * q.2.2) + 1)])
          (encPair encNat (encPair encSLPGate encUnary)) (encList encSLPGate) :=
        ComputableInPolyTime.cons'
          (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul) hrl hrr)
          (ComputableInPolyTime.cons'
            (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul)
              (ComputableInPolyTime.const 0) hbase)
            (ComputableInPolyTime.cons'
              (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul)
                (ComputableInPolyTime.const 0) hbase1)
              (ComputableInPolyTime.const [])))
      have hadd3 : ComputableInPolyTime
          (fun q : ℕ × (SLPGate × ℕ) =>
            [SLPGate.mk .mul q.2.1.rhs (revRegIdx q.1 q.2.1.lhs),
             SLPGate.mk .mul q.2.1.lhs (revRegIdx q.1 q.2.1.rhs),
             SLPGate.mk .add ((q.1 + 2) + 3 * q.2.2) (((q.1 + 2) + 3 * q.2.2) + 1)])
          (encPair encNat (encPair encSLPGate encUnary)) (encList encSLPGate) :=
        ComputableInPolyTime.cons'
          (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul) hrhs hrl)
          (ComputableInPolyTime.cons'
            (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul) hlhs hrr)
            (ComputableInPolyTime.cons'
              (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.add) hbase hbase1)
              (ComputableInPolyTime.const [])))
      have hsub3 : ComputableInPolyTime
          (fun q : ℕ × (SLPGate × ℕ) =>
            [SLPGate.mk .mul q.2.1.rhs (revRegIdx q.1 q.2.1.lhs),
             SLPGate.mk .mul q.2.1.lhs (revRegIdx q.1 q.2.1.rhs),
             SLPGate.mk .sub ((q.1 + 2) + 3 * q.2.2) (((q.1 + 2) + 3 * q.2.2) + 1)])
          (encPair encNat (encPair encSLPGate encUnary)) (encList encSLPGate) :=
        ComputableInPolyTime.cons'
          (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul) hrhs hrl)
          (ComputableInPolyTime.cons'
            (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.mul) hlhs hrr)
            (ComputableInPolyTime.cons'
              (computableInPolyTime_slpGate_mk (ComputableInPolyTime.const SLPOp.sub) hbase hbase1)
              (ComputableInPolyTime.const [])))
      have hite := ComputableInPolyTime.ite hf1 hmul3 (ComputableInPolyTime.ite hf2 hsub3 hadd3)
      convert hite using 1
      funext ⟨s, ⟨⟨op, l, r⟩, i⟩⟩
      cases op <;> simp [revGateTriplet, Function.comp_apply]
    have hblock2 : ComputableInPolyTime
        (fun P : PolySLP => P.gates.zipIdx.flatMap (revGateTriplet P.gates.length))
        encPolySLP (encList encSLPGate) :=
      ComputableInPolyTime.flatMapWith htri hlen hzip
    have hcomb := (ComputableInPolyTime.listAppend encSLPGate).comp (hblock1.prod hblock2)
    have hall : ComputableInPolyTime (fun P : PolySLP => reversePolySLPGates P.gates)
        encPolySLP (encList encSLPGate) :=
      (ComputableInPolyTime.ite hisEmp
        (ComputableInPolyTime.const [SLPGate.mk .mul 0 0]) hcomb).of_enc_eq fun P =>
          congrArg (encList encSLPGate) (by
            unfold reversePolySLPGates; cases P.gates.isEmpty <;> rfl)
    exact (ComputableInPolyTime.of_eq (f := fun _ => _) (fun _ => rfl)).comp hall
  -- Component 2: `(degBoundRegs P.gates).getLastD 1` in polynomial time.
  have hm : ComputableInPolyTime (fun P : PolySLP => (reversePolySLP P).2) encPolySLP encNat := by
    have hstep : ComputableInPolyTime
        (fun p : List ℕ × SLPGate => p.1 ++ [p.1.getD p.2.lhs 0 + p.1.getD p.2.rhs 0])
        (encPair (encList encNat) encSLPGate) (encList encNat) := by
      have hms : ComputableInPolyTime (fun p : List ℕ × SLPGate => p.1)
          (encPair (encList encNat) encSLPGate) (encList encNat) := by fun_prop
      have hlhs : ComputableInPolyTime (fun p : List ℕ × SLPGate => p.2.lhs)
          (encPair (encList encNat) encSLPGate) encNat := by fun_prop
      have hrhs : ComputableInPolyTime (fun p : List ℕ × SLPGate => p.2.rhs)
          (encPair (encList encNat) encSLPGate) encNat := by fun_prop
      have hL := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hms hlhs
      have hR := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hms hrhs
      exact (ComputableInPolyTime.listAppend encNat).comp
        (hms.prod (ComputableInPolyTime.cons' (hL.binary_add' hR) (ComputableInPolyTime.const [])))
    have hpoly : PolyBounded (fun P : PolySLP => (encPolySLP P).length)
        (fun P => (2 + (encPolySLP P).length) * (2 * ((encPolySLP P).length + 1) + 1)) :=
      ((PolyBounded.const 2).add PolyBounded.self).mul
        (((PolyBounded.const 2).mul (PolyBounded.self.add (PolyBounded.const 1))).add
          (PolyBounded.const 1))
    have hfold := ComputableInPolyTime.foldl_spec
      (encA := encSLPGate) (encL := encList encSLPGate) (encB := encList encNat)
      (list := PolySLP.gates) (init := fun _ => [0, 1])
      (step := fun ms g => ms ++ [ms.getD g.lhs 0 + ms.getD g.rhs 0])
      (by fun_prop) (ComputableInPolyTime.const [0, 1]) hstep
      (invariant := fun _ consumed state =>
        state.length = 2 + consumed.length ∧
        ∀ v ∈ state, v ≤ 2 ^ consumed.length)
      (fun _ => ⟨rfl, fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> norm_num⟩)
      (fun _ consumed state g _ ⟨hlen, hbd⟩ => by
        refine ⟨by simp [hlen]; omega, fun v hv => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hv
        rcases hv with hv | rfl
        · exact (hbd v hv).trans (Nat.pow_le_pow_right (by norm_num) (by simp))
        · have hget_le : ∀ idx, state.getD idx 0 ≤ 2 ^ consumed.length := by
            intro idx
            by_cases h : idx < state.length
            · rw [List.getD_eq_getElem _ 0 h]; exact hbd _ (List.getElem_mem h)
            · rw [List.getD_eq_default _ 0 (Nat.le_of_not_lt h)]; exact Nat.zero_le _
          have h1 := hget_le g.lhs
          have h2 := hget_le g.rhs
          rw [List.length_append, List.length_singleton, pow_succ, mul_two]
          omega)
      (size := fun P => (2 + (encPolySLP P).length) * (2 * ((encPolySLP P).length + 1) + 1))
      hpoly
      (fun P consumed state hpref ⟨hlen, hbd⟩ => by
        have hc : consumed.length ≤ (encPolySLP P).length :=
          hpref.length_le.trans
            (SizedListEncoding.length_le (encA := encSLPGate) (encL := encList encSLPGate) P.gates)
        have hle := length_encList_le encNat state (b := (encPolySLP P).length + 1) (fun v hv => by
          have hvle := hbd v hv
          rw [encNat_apply, Nat.size_eq_bits_len]
          have hs : v.size ≤ (2 ^ consumed.length).size := Nat.size_le_size hvle
          have h2 : (2 ^ consumed.length).size ≤ consumed.length + 1 :=
            Nat.size_le.mpr (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
          omega)
        exact hle.trans (Nat.mul_le_mul_right _ (by omega)))
    have hrev := (ComputableInPolyTime.listReverse encNat).comp hfold.1
    have hhd := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 1).comp hrev
    convert hhd using 1
    funext P
    have hrev_last : ∀ (l : List ℕ) (d : ℕ), l.reverse.headD d = l.getLastD d := by
      intro l d; induction l using List.reverseRecOn with
      | nil => rfl
      | append_singleton as a _ => simp
    exact (hrev_last (degBoundRegs P.gates) 1).symm
  exact hQ.prod hm

/-! ### Equivalence of `DegSLP` and `OrdSLP`, and Reduction to `Div2SLP` -/

/-- **Lemma (`lem:degspltordslp`)**: `DegSLP ≤_P OrdSLP`. -/
theorem degSLP_reduces_ordSLP :
    PolyTimeReducible (encPair encPolySLP encNat) (encPair encPolySLP encNat) DegSLP OrdSLP := by
  let red : PolySLP × ℕ → PolySLP × ℕ := fun p =>
    let r := reversePolySLP p.1
    (r.1, r.2 - p.2)
  have hred : ComputableInPolyTime red (encPair encPolySLP encNat) (encPair encPolySLP encNat) := by
    have hr := computableInPolyTime_reversePolySLP.comp (ComputableInPolyTime.fst encPolySLP encNat)
    exact ((ComputableInPolyTime.fst encPolySLP encNat).comp hr).prod
      (((ComputableInPolyTime.snd encPolySLP encNat).comp hr).binary_sub'
        (ComputableInPolyTime.snd encPolySLP encNat))
  refine ⟨red, hred, fun ⟨P, d⟩ => ?_⟩
  obtain ⟨hdeg, _, _, heval⟩ := reversePolySLP_spec P
  change P.eval.natDegree ≤ d ↔
    Polynomial.X ^ ((reversePolySLP P).2 - d) ∣ (reversePolySLP P).1.eval
  dsimp only [reversePolySLP] at heval ⊢
  rw [heval]
  exact natDegree_le_iff_X_pow_dvd_polyRev hdeg d

/-- **Lemma (`lem:ordspltdegslp`)**: `OrdSLP ≤_P DegSLP`. -/
theorem ordSLP_reduces_degSLP :
    PolyTimeReducible (encPair encPolySLP encNat) (encPair encPolySLP encNat) OrdSLP DegSLP := by
  let red : PolySLP × ℕ → PolySLP × ℕ := fun p =>
    let r := reversePolySLP p.1
    if p.2 ≤ r.2 then (r.1, r.2 - p.2) else (p.1.mulX, 0)
  have hred : ComputableInPolyTime red (encPair encPolySLP encNat) (encPair encPolySLP encNat) := by
    have hr := computableInPolyTime_reversePolySLP.comp (ComputableInPolyTime.fst encPolySLP encNat)
    have hm := (ComputableInPolyTime.snd encPolySLP encNat).comp hr
    have hℓ := ComputableInPolyTime.snd encPolySLP encNat
    have hcond := hℓ.binary_le' hm
    have hthen := ((ComputableInPolyTime.fst encPolySLP encNat).comp hr).prod (hm.binary_sub' hℓ)
    have helse := (PolySLP.computableInPolyTime_mulX.comp
      (ComputableInPolyTime.fst encPolySLP encNat)).prod
      (ComputableInPolyTime.const (encOut := encNat) 0)
    exact (ComputableInPolyTime.ite hcond hthen helse).of_enc_eq fun p =>
      congrArg (encPair encPolySLP encNat) (by
        dsimp only [red]; by_cases h : p.2 ≤ (reversePolySLP p.1).2 <;> simp [h])
  refine ⟨red, hred, fun ⟨P, ℓ⟩ => ?_⟩
  obtain ⟨hdeg, _, _, heval⟩ := reversePolySLP_spec P
  change Polynomial.X ^ ℓ ∣ P.eval ↔ (red (P, ℓ)).1.eval.natDegree ≤ (red (P, ℓ)).2
  dsimp only [red]
  split_ifs with hle
  · dsimp only [reversePolySLP] at heval hle ⊢
    rw [heval]
    exact X_pow_dvd_iff_natDegree_polyRev_le hdeg hle
  · simp only [PolySLP.eval_mulX, Nat.le_zero]
    have hgt : P.eval.natDegree < ℓ := lt_of_le_of_lt hdeg (Nat.lt_of_not_le hle)
    constructor
    · intro hdvd
      have hf0 : P.eval = 0 := by
        by_contra hne
        have hle' := Polynomial.natDegree_le_of_dvd hdvd hne
        rw [Polynomial.natDegree_X_pow] at hle'
        omega
      simp [hf0]
    · intro hdeg0
      have hf0 : P.eval = 0 := by
        by_contra hne
        have hXne : (Polynomial.X : Polynomial ℤ) ≠ 0 := Polynomial.X_ne_zero
        rw [Polynomial.natDegree_mul hXne hne, Polynomial.natDegree_X] at hdeg0
        omega
      rw [hf0]; exact dvd_zero _

/-- **Theorem (§2.3)**: `OrdSLP` and `DegSLP` are polynomial-time many-one equivalent. -/
theorem ordSLP_equiv_degSLP :
    PolyTimeReducible (encPair encPolySLP encNat) (encPair encPolySLP encNat) OrdSLP DegSLP ∧
      PolyTimeReducible (encPair encPolySLP encNat) (encPair encPolySLP encNat) DegSLP OrdSLP :=
  ⟨ordSLP_reduces_degSLP, degSLP_reduces_ordSLP⟩

/-- **Theorem (`thm:divslphardasdegslp`, part 1)**: `OrdSLP ≤_P Div2SLP`. -/
theorem ordSLP_reduces_div2SLP :
    PolyTimeReducible (encPair encPolySLP encNat) (encPair encIntSLP encNat) OrdSLP Div2SLP := by
  let red : PolySLP × ℕ → IntSLP × ℕ := fun p =>
    let k := 3 * p.1.size + 1
    (p.1.substIntSLP (IntSLP.powTwoPow k), p.2 * 2 ^ k)
  have hred : ComputableInPolyTime red (encPair encPolySLP encNat) (encPair encIntSLP encNat) := by
    have hP := ComputableInPolyTime.fst encPolySLP encNat
    have hℓ := ComputableInPolyTime.snd encPolySLP encNat
    have hs := PolySLP.computableInPolyTime_size.comp hP
    have hk : ComputableInPolyTime (fun p : PolySLP × ℕ => 3 * p.1.size + 1)
        (encPair encPolySLP encNat) encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hs)
        (ComputableInPolyTime.const 1)
    have hB := IntSLP.computableInPolyTime_powTwoPow.comp hk
    have hsubst := PolySLP.computableInPolyTime_substIntSLP.comp (hP.prod hB)
    have h2k := ComputableInPolyTime.binary_two_pow.comp hk
    exact hsubst.prod (ComputableInPolyTime.binary_mul.comp (hℓ.prod h2k))
  refine ⟨red, hred, fun ⟨P, ℓ⟩ => ?_⟩
  change Polynomial.X ^ ℓ ∣ P.eval ↔
    2 ^ (ℓ * 2 ^ (3 * P.size + 1)) ∣ (P.substIntSLP (IntSLP.powTwoPow (3 * P.size + 1))).eval.natAbs
  rw [PolySLP.eval_substIntSLP, IntSLP.eval_powTwoPow]
  set k := 3 * P.size + 1
  set B : ℤ := (2 : ℤ) ^ (2 ^ k)
  have hBpow : ((2 ^ (ℓ * 2 ^ k) : ℕ) : ℤ) = B ^ ℓ := by
    dsimp only [B]; push_cast; rw [← pow_mul, mul_comm ℓ (2 ^ k)]
  rw [← Int.natCast_dvd, hBpow]
  constructor
  · rintro ⟨q, hq⟩
    rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact dvd_mul_right _ _
  · intro hBdvd
    classical
    rw [X_pow_dvd_iff_coeff_eq_zero]
    by_contra hnot
    push Not at hnot
    -- Let `m` be the smallest index `< ℓ` with `P.eval.coeff m ≠ 0`.
    let m := Nat.find hnot
    have hm_spec : m < ℓ ∧ P.eval.coeff m ≠ 0 := Nat.find_spec hnot
    have hm_min : ∀ j < m, P.eval.coeff j = 0 := fun j hj => by
      by_contra hne
      exact Nat.find_min hnot hj ⟨lt_trans hj hm_spec.1, hne⟩
    have hm_dvd : Polynomial.X ^ m ∣ P.eval := (X_pow_dvd_iff_coeff_eq_zero P.eval m).mpr hm_min
    obtain ⟨q, hq⟩ := hm_dvd
    have hq0 : q.coeff 0 = P.eval.coeff m := by
      have := congrArg (fun p : Polynomial ℤ => p.coeff m) hq
      rw [Polynomial.coeff_X_pow_mul'] at this
      simp only [le_refl, ↓reduceIte, Nat.sub_self] at this
      exact this.symm
    have hsplit : q = Polynomial.C (q.coeff 0) + Polynomial.X * q.divX := by
      have := Polynomial.X_mul_divX_add q
      rw [add_comm] at this
      exact this.symm
    have heval : P.eval.eval B = B ^ m * (P.eval.coeff m + B * q.divX.eval B) := by
      have hqB : q.eval B = P.eval.coeff m + B * q.divX.eval B := by
        have := congrArg (Polynomial.eval B) hsplit
        simpa [hq0] using this
      conv_lhs => rw [hq]
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hqB]
    have hB_m1 : B ^ (m + 1) ∣ P.eval.eval B :=
      dvd_trans (pow_dvd_pow B (by omega : m + 1 ≤ ℓ)) hBdvd
    rw [heval, pow_succ] at hB_m1
    have hB_ne : B ^ m ≠ 0 := by positivity
    have hB_dvd_sum : B ∣ P.eval.coeff m + B * q.divX.eval B :=
      (mul_dvd_mul_iff_left hB_ne).mp hB_m1
    have hB_dvd_c : B ∣ P.eval.coeff m := (dvd_add_left (dvd_mul_right B _)).mp hB_dvd_sum
    have hle_B : B.natAbs ≤ (P.eval.coeff m).natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hm_spec.2) (Int.natAbs_dvd_natAbs.mpr hB_dvd_c)
    have hB_nat : B.natAbs = 2 ^ (2 ^ k) := by
      dsimp only [B]; exact_mod_cast (Int.natAbs_pow (2 : ℤ) (2 ^ k))
    have hc_le : (P.eval.coeff m).natAbs ≤ 2 ^ (2 ^ P.size) := P.natAbs_coeff_eval_le m
    have hlt_exp : 2 ^ P.size < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hlt_B : 2 ^ (2 ^ P.size) < 2 ^ (2 ^ k) := Nat.pow_lt_pow_right (by norm_num) hlt_exp
    omega

/-- **Theorem (`thm:divslphardasdegslp`, full statement)**:
`OrdSLP ≡_P DegSLP ≤_P Div2SLP`. -/
theorem degSLP_reduces_div2SLP :
    PolyTimeReducible (encPair encPolySLP encNat) (encPair encIntSLP encNat) DegSLP Div2SLP :=
  degSLP_reduces_ordSLP.trans ordSLP_reduces_div2SLP


end Papers.arxiv_2403_00115

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Equable
   Parallelograms on the Eisenstein Lattice", arXiv:2401.08827,
   https://arxiv.org/abs/2401.08827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.Rosenberger.R2Tree
public import Papers.arxiv_2401_08827.Classification
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# The Tree of ELEPs and Induced Transformations on $\mathcal{T}$

Formalizes Section 5 (`\label{S:forest}`, including Figures `\label{F:contract}` and
`\label{F:tree}`) of Christian Aebi and Grant Cairns, *Equable Parallelograms on the Eisenstein
Lattice* (`arXiv:2401.08827v1`) under standard Lean axioms:

- **Vieta involutions and Lemma `\label{L:fix}`**: `phi₁`, `phi₂`, `phi₃` (`phi₁_def`, `phi₂_def`,
  `phi₃_def`) on `ℤ × ℤ × ℤ`, involutivity, `mathcalS`-invariance, and `lemma_fix`.
- **Projection `\eqref{E:pi}`**: `pi : ℤ × ℤ × ℤ → ℕ × ℕ`, `pi_phi₃`, `pi_mem_mathcalT`,
  `pi_surjective`, `pi_eq_two_mul_thd`, and 2-element fibers (`exists_fiber_of_mem_mathcalT`).
- **Contraction tree `\label{F:contract}`**: `elepTree : SimpleGraph {p // p ∈ mathcalT}`,
  `elepTree_isTree`, `elepTree_degree_root`, and `elepTree_degree_of_ne_root`.
- **Induced maps `\eqref{E:vp}`, `\eqref{E:b'}`, `\eqref{E:b''}` and Erratum #1**: `varphi₁`,
  `varphi₂`, `psi₁`, `psi₂`, closed-form `min`/`max` formulas (`varphi₁_eq_min_max`,
  `varphi₂_eq_min_max`, `psi₁_eq_min_max`, `psi₂_eq_min_max`), non-injectivity witness
  (`varphi₂_two_four_eq_varphi₂_four_fourteen`), and Erratum #1 witness
  (`erratum1_psi_formula_discrepancy` for the swapped `± σ(a,b)` signs on lines 584–585 of
  `arXiv:2401.08827v1`).
- **Matrix involutions `\eqref{E:phimatrices}` and Figure `\label{F:tree}`**: `Sigma`, `phi₁Mat`,
  `phi₂Mat`, `phi₁Lin`, `phi₂Lin`, compatibility with `varphi_i, psi_i`, and
  `figure_tree_branches`.
-/

@[expose] public section

namespace Papers.arxiv_2401_08827

open PaperLib

/-! ### Vieta Involutions $\phi_1, \phi_2, \phi_3$ and Lemma `\label{L:fix}` -/

section VietaInvolutions

/-- First Vieta involution $\phi_1(s, t, u) = (6tu - s, t, u)$ on `ℤ × ℤ × ℤ`. -/
def phi₁ (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := Rosenberger.r2Phi₁ x

/-- Second Vieta involution $\phi_2(s, t, u) = (s, 2su - t, u)$ on `ℤ × ℤ × ℤ`. -/
def phi₂ (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := Rosenberger.r2Phi₂ x

/-- Third Vieta involution $\phi_3(s, t, u) = (s, t, 3st - u)$ on `ℤ × ℤ × ℤ`. -/
def phi₃ (x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := Rosenberger.r2Phi₃ x

/-- Definitional unfolding of `phi₁`. -/
theorem phi₁_def (x : ℤ × ℤ × ℤ) : phi₁ x = (6 * x.2.1 * x.2.2 - x.1, x.2.1, x.2.2) := rfl

/-- Definitional unfolding of `phi₂`. -/
theorem phi₂_def (x : ℤ × ℤ × ℤ) : phi₂ x = (x.1, 2 * x.1 * x.2.2 - x.2.1, x.2.2) := rfl

/-- Definitional unfolding of `phi₃`. -/
theorem phi₃_def (x : ℤ × ℤ × ℤ) : phi₃ x = (x.1, x.2.1, 3 * x.1 * x.2.1 - x.2.2) := rfl

private lemma phi₁_eq_r2Phi₁ : phi₁ = Rosenberger.r2Phi₁ := rfl

private lemma phi₂_eq_r2Phi₂ : phi₂ = Rosenberger.r2Phi₂ := rfl

private lemma phi₃_eq_r2Phi₃ : phi₃ = Rosenberger.r2Phi₃ := rfl

/-- Coordinate evaluation of `phi₁`. -/
@[simp, grind =] theorem phi₁_apply (s t u : ℤ) : phi₁ (s, t, u) = (6 * t * u - s, t, u) := rfl

/-- Coordinate evaluation of `phi₂`. -/
@[simp, grind =] theorem phi₂_apply (s t u : ℤ) : phi₂ (s, t, u) = (s, 2 * s * u - t, u) := rfl

/-- Coordinate evaluation of `phi₃`. -/
@[simp, grind =] theorem phi₃_apply (s t u : ℤ) : phi₃ (s, t, u) = (s, t, 3 * s * t - u) := rfl

/-- `phi₁` is an involution on `ℤ × ℤ × ℤ`. -/
@[simp, grind =] theorem phi₁_phi₁ (x : ℤ × ℤ × ℤ) : phi₁ (phi₁ x) = x :=
  Rosenberger.r2Phi₁_r2Phi₁ x

/-- `phi₂` is an involution on `ℤ × ℤ × ℤ`. -/
@[simp, grind =] theorem phi₂_phi₂ (x : ℤ × ℤ × ℤ) : phi₂ (phi₂ x) = x :=
  Rosenberger.r2Phi₂_r2Phi₂ x

/-- `phi₃` is an involution on `ℤ × ℤ × ℤ`. -/
@[simp, grind =] theorem phi₃_phi₃ (x : ℤ × ℤ × ℤ) : phi₃ (phi₃ x) = x :=
  Rosenberger.r2Phi₃_r2Phi₃ x

/-- `phi₁` is involutive. -/
theorem phi₁_involutive : Function.Involutive phi₁ := phi₁_phi₁

/-- `phi₂` is involutive. -/
theorem phi₂_involutive : Function.Involutive phi₂ := phi₂_phi₂

/-- `phi₃` is involutive. -/
theorem phi₃_involutive : Function.Involutive phi₃ := phi₃_phi₃

/-- `phi₁` preserves `mathcalS` in both directions. -/
@[simp, grind =] theorem phi₁_mem_mathcalS_iff {x : ℤ × ℤ × ℤ} : phi₁ x ∈ mathcalS ↔ x ∈ mathcalS :=
  Rosenberger.r2Phi₁_mem_r2Solutions_iff

/-- `phi₂` preserves `mathcalS` in both directions. -/
@[simp, grind =] theorem phi₂_mem_mathcalS_iff {x : ℤ × ℤ × ℤ} : phi₂ x ∈ mathcalS ↔ x ∈ mathcalS :=
  Rosenberger.r2Phi₂_mem_r2Solutions_iff

/-- `phi₃` preserves `mathcalS` in both directions. -/
@[simp, grind =] theorem phi₃_mem_mathcalS_iff {x : ℤ × ℤ × ℤ} : phi₃ x ∈ mathcalS ↔ x ∈ mathcalS :=
  Rosenberger.r2Phi₃_mem_r2Solutions_iff

/-- **Lemma `\label{L:fix}` (part 1).** `phi₁` has no fixed points in `mathcalS`. -/
theorem fixedPoints_phi₁_inter_mathcalS : Function.fixedPoints phi₁ ∩ mathcalS = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Function.mem_fixedPoints_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  exact fun hfix hx ↦ Rosenberger.r2Phi₁_ne_self_of_mem hx hfix

/-- **Lemma `\label{L:fix}` (part 2).** `phi₃` has no fixed points in `mathcalS`. -/
theorem fixedPoints_phi₃_inter_mathcalS : Function.fixedPoints phi₃ ∩ mathcalS = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Function.mem_fixedPoints_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  exact fun hfix hx ↦ Rosenberger.r2Phi₃_ne_self_of_mem hx hfix

/-- **Lemma `\label{L:fix}` (part 3).** `(1, 1, 1)` is the unique fixed point of `phi₂` in
`mathcalS`. -/
theorem phi₂_eq_self_iff_of_mem_mathcalS {x : ℤ × ℤ × ℤ} (hx : x ∈ mathcalS) :
    phi₂ x = x ↔ x = (1, 1, 1) :=
  Rosenberger.r2Phi₂_eq_self_iff_of_mem hx

/-- Set-level fixed-point intersection of `phi₂` with `mathcalS`. -/
theorem fixedPoints_phi₂_inter_mathcalS :
    Function.fixedPoints phi₂ ∩ mathcalS = {(1, 1, 1)} := by
  ext x
  simp only [Set.mem_inter_iff, Function.mem_fixedPoints_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hfix, hx⟩ ↦ (phi₂_eq_self_iff_of_mem_mathcalS hx).mp hfix,
    fun h ↦ h ▸ ⟨rfl, one_mem_mathcalS⟩⟩

/-- **Lemma `\label{L:fix}`.** On `mathcalS`, `phi₁` and `phi₃` have empty fixed-point sets and
`(1, 1, 1)` is the unique fixed point of `phi₂`. -/
theorem lemma_fix :
    Function.fixedPoints phi₁ ∩ mathcalS = ∅ ∧
      Function.fixedPoints phi₃ ∩ mathcalS = ∅ ∧
      ∀ x ∈ mathcalS, phi₂ x = x ↔ x = (1, 1, 1) :=
  ⟨fixedPoints_phi₁_inter_mathcalS, fixedPoints_phi₃_inter_mathcalS,
    fun _ hx ↦ phi₂_eq_self_iff_of_mem_mathcalS hx⟩

end VietaInvolutions

/-! ### Projection Map $\pi : \mathcal{S} \to \mathcal{T}$ (`\eqref{E:pi}`) -/

section ProjectionMap

/-- The projection map $\pi : \mathbb{Z}^3 \to \mathbb{N}^2$ defined in `\eqref{E:pi}` by
$\pi(s, t, u) = (3st - \sqrt{9s^2t^2 - 2(s^2 + 3t^2)},\ 3st + \sqrt{9s^2t^2 - 2(s^2 + 3t^2)})$.
-/
def pi (x : ℤ × ℤ × ℤ) : ℕ × ℕ :=
  let r := Int.sqrt (9 * x.1 ^ 2 * x.2.1 ^ 2 - 2 * (x.1 ^ 2 + 3 * x.2.1 ^ 2))
  ((3 * x.1 * x.2.1 - r).natAbs, (3 * x.1 * x.2.1 + r).natAbs)

/-- Definitional unfolding of `pi`. -/
theorem pi_def (x : ℤ × ℤ × ℤ) :
    pi x =
      let r := Int.sqrt (9 * x.1 ^ 2 * x.2.1 ^ 2 - 2 * (x.1 ^ 2 + 3 * x.2.1 ^ 2))
      ((3 * x.1 * x.2.1 - r).natAbs, (3 * x.1 * x.2.1 + r).natAbs) := rfl

/-- Coordinate evaluation of `pi`. -/
theorem pi_apply (s t u : ℤ) :
    pi (s, t, u) =
      let r := Int.sqrt (9 * s ^ 2 * t ^ 2 - 2 * (s ^ 2 + 3 * t ^ 2))
      ((3 * s * t - r).natAbs, (3 * s * t + r).natAbs) := rfl

/-- `pi` is invariant under the third Vieta involution `phi₃`. -/
@[simp, grind =] theorem pi_phi₃ (x : ℤ × ℤ × ℤ) : pi (phi₃ x) = pi x := rfl

private lemma disc_eq_sq_of_mem_mathcalS {s t u : ℤ} (hx : (s, t, u) ∈ mathcalS) :
    9 * s ^ 2 * t ^ 2 - 2 * (s ^ 2 + 3 * t ^ 2) = (3 * s * t - 2 * u) * (3 * s * t - 2 * u) := by
  obtain ⟨_, _, _, _, hsurf⟩ := Rosenberger.mem_r2Solutions_iff.mp hx
  rw [Rosenberger.mem_r2Surface_iff] at hsurf; dsimp only at hsurf
  linear_combination -2 * hsurf

/-- Explicit evaluation of `pi (s, t, u)` when `(s, t, u) ∈ mathcalS` and `2 * u ≤ 3 * s * t`. -/
theorem pi_eq_of_mem_mathcalS_le {s t u : ℤ} (hx : (s, t, u) ∈ mathcalS)
    (hle : 2 * u ≤ 3 * s * t) :
    pi (s, t, u) = (2 * u.natAbs, 2 * (3 * s * t - u).natAbs) := by
  have hdisc := disc_eq_sq_of_mem_mathcalS hx
  obtain ⟨hs, ht, hu, _, _⟩ := Rosenberger.mem_r2Solutions_iff.mp hx; dsimp only at hs ht hu
  rw [pi_apply, hdisc, Int.sqrt_eq, Int.natAbs_of_nonneg (by linarith)]
  have h1 : (3 * s * t - (3 * s * t - 2 * u)).natAbs = 2 * u.natAbs := by
    rw [show 3 * s * t - (3 * s * t - 2 * u) = 2 * u by ring, Int.natAbs_mul]; rfl
  have h2 : (3 * s * t + (3 * s * t - 2 * u)).natAbs = 2 * (3 * s * t - u).natAbs := by
    rw [show 3 * s * t + (3 * s * t - 2 * u) = 2 * (3 * s * t - u) by ring, Int.natAbs_mul]; rfl
  exact Prod.ext h1 h2

/-- Explicit evaluation of `pi (s, t, u)` when `(s, t, u) ∈ mathcalS` and `3 * s * t < 2 * u`. -/
theorem pi_eq_of_mem_mathcalS_gt {s t u : ℤ} (hx : (s, t, u) ∈ mathcalS)
    (hgt : 3 * s * t < 2 * u) :
    pi (s, t, u) = (2 * (3 * s * t - u).natAbs, 2 * u.natAbs) := by
  have hx3 : phi₃ (s, t, u) ∈ mathcalS := phi₃_mem_mathcalS_iff.mpr hx
  rw [← pi_phi₃ (s, t, u), phi₃_apply,
    pi_eq_of_mem_mathcalS_le hx3 (by dsimp only; linarith),
    show (3 * s * t - (3 * s * t - u)).natAbs = u.natAbs by
      rw [show 3 * s * t - (3 * s * t - u) = u by ring]]

/-- `pi (1, 1, 1) = (2, 4)`. -/
@[simp] theorem pi_one_one_one : pi (1, 1, 1) = (2, 4) := by
  rw [pi_eq_of_mem_mathcalS_le one_mem_mathcalS (by norm_num)]; norm_num

private lemma natAbs_odd_of_pos_odd {k : ℤ} (hk : 0 < k) (hodd : Odd k) : Odd k.natAbs := by
  obtain ⟨m, hm⟩ := hodd
  obtain ⟨mn, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  exact ⟨mn, by omega⟩

/-- Every triple in `mathcalS` projects under `pi` into `mathcalT`. -/
theorem pi_mem_mathcalT {x : ℤ × ℤ × ℤ} (hx : x ∈ mathcalS) : pi x ∈ mathcalT := by
  rcases x with ⟨s, t, u⟩
  obtain ⟨hs, ht, hu, hcop, hsurf⟩ := Rosenberger.mem_r2Solutions_iff.mp hx
  rw [Rosenberger.mem_r2Surface_iff] at hsurf; dsimp only at hs ht hu hcop hsurf
  obtain ⟨hs_odd, ht_odd⟩ := Rosenberger.odd_fst_and_snd_of_mem_r2Solutions hx
  dsimp only at hs_odd ht_odd
  obtain ⟨sn, rfl⟩ := Int.eq_ofNat_of_zero_le hs.le
  obtain ⟨tn, rfl⟩ := Int.eq_ofNat_of_zero_le ht.le
  have hsn : 0 < sn := by exact_mod_cast hs
  have htn : 0 < tn := by exact_mod_cast ht
  have hsOddN : Odd sn := by simpa using natAbs_odd_of_pos_odd hs hs_odd
  have htOddN : Odd tn := by simpa using natAbs_odd_of_pos_odd ht ht_odd
  have hcopN : Nat.Coprime sn tn := Int.isCoprime_iff_nat_coprime.mp hcop
  have aux : ∀ v : ℤ, ((sn : ℤ), (tn : ℤ), v) ∈ mathcalS →
      2 * v ≤ 3 * (sn : ℤ) * (tn : ℤ) → pi ((sn : ℤ), (tn : ℤ), v) ∈ mathcalT := by
    intro v hv hle
    obtain ⟨_, _, hv0, _, hvsurf⟩ := Rosenberger.mem_r2Solutions_iff.mp hv
    rw [Rosenberger.mem_r2Surface_iff] at hvsurf; dsimp only at hv0 hvsurf
    have hv3 := (Rosenberger.mem_r2Solutions_iff.mp (phi₃_mem_mathcalS_iff.mpr hv)).2.2.1
    rw [phi₃_apply] at hv3; dsimp only at hv3
    let q : ℕ := v.natAbs
    let r : ℕ := (3 * (sn : ℤ) * (tn : ℤ) - v).natAbs
    have hqZ : (q : ℤ) = v := Int.natAbs_of_nonneg hv0.le
    have hrZ : (r : ℤ) = 3 * (sn : ℤ) * (tn : ℤ) - v := Int.natAbs_of_nonneg hv3.le
    rw [pi_eq_of_mem_mathcalS_le hv hle, mathcalT_eq_mathcalTParam, mem_mathcalTParam_iff]
    refine ⟨q, r, rfl, (sn, tn),
      ⟨hsn, htn, hsOddN, htOddN, hcopN, by rw [hqZ]; exact hvsurf, by omega,
        by rw [hqZ, hrZ]⟩, ?_⟩
    rintro ⟨s', t'⟩ ⟨hs'0, _, _, _, _, heq', _, hr'⟩; dsimp only at hs'0 heq' hr'
    have hst_eq : (s' : ℤ) * (t' : ℤ) = (sn : ℤ) * (tn : ℤ) := by linarith [hrZ, hr']
    have hsum_eq : (s' : ℤ) ^ 2 + 3 * (t' : ℤ) ^ 2 = (sn : ℤ) ^ 2 + 3 * (tn : ℤ) ^ 2 := by
      rw [hqZ] at heq'; linear_combination heq' - hvsurf + 6 * v * hst_eq
    have hfac : ((s' : ℤ) ^ 2 - (sn : ℤ) ^ 2) * ((s' : ℤ) ^ 2 - 3 * (tn : ℤ) ^ 2) = 0 := by
      calc ((s' : ℤ) ^ 2 - (sn : ℤ) ^ 2) * ((s' : ℤ) ^ 2 - 3 * (tn : ℤ) ^ 2)
        _ = (s' : ℤ) ^ 2 * ((s' : ℤ) ^ 2 + 3 * (t' : ℤ) ^ 2 -
              ((sn : ℤ) ^ 2 + 3 * (tn : ℤ) ^ 2)) -
            3 * ((s' : ℤ) * (t' : ℤ) - (sn : ℤ) * (tn : ℤ)) *
              ((s' : ℤ) * (t' : ℤ) + (sn : ℤ) * (tn : ℤ)) := by ring
        _ = 0 := by rw [hsum_eq, hst_eq]; ring
    rcases mul_eq_zero.mp hfac with hs_sq | h3t_sq
    · have hsub : (s' : ℤ) - (sn : ℤ) = 0 := by
        rcases mul_eq_zero.mp (by linear_combination hs_sq :
          ((s' : ℤ) - (sn : ℤ)) * ((s' : ℤ) + (sn : ℤ)) = 0) with h | h
        · exact h
        · exfalso; linarith [show (0 : ℤ) < s' by positivity, show (0 : ℤ) < sn by positivity]
      have hs_eq : s' = sn := by exact_mod_cast sub_eq_zero.mp hsub
      subst hs_eq
      exact Prod.ext rfl (by exact_mod_cast mul_left_cancel₀ (by positivity : (s' : ℤ) ≠ 0) hst_eq)
    · exact False.elim
        (s_sq_ne_three_mul_t_sq_int (s' : ℤ) (by positivity) (sub_eq_zero.mp h3t_sq))
  rcases le_or_gt (2 * u) (3 * (sn : ℤ) * (tn : ℤ)) with hle | hgt
  · exact aux u hx hle
  · rw [← pi_phi₃ ((sn : ℤ), (tn : ℤ), u), phi₃_apply]
    exact aux (3 * (sn : ℤ) * (tn : ℤ) - u) (phi₃_mem_mathcalS_iff.mpr hx) (by linarith)

/-- For every `(s, t, u) ∈ mathcalS`, either `(pi (s, t, u)).1 = 2 * u.natAbs` or
`(pi (s, t, u)).2 = 2 * u.natAbs`. -/
theorem pi_eq_two_mul_thd {s t u : ℤ} (hx : (s, t, u) ∈ mathcalS) :
    (pi (s, t, u)).1 = 2 * u.natAbs ∨ (pi (s, t, u)).2 = 2 * u.natAbs := by
  rcases le_or_gt (2 * u) (3 * s * t) with hle | hgt
  · left; rw [pi_eq_of_mem_mathcalS_le hx hle]
  · right; rw [pi_eq_of_mem_mathcalS_gt hx hgt]

/-- `pi` maps `mathcalS` surjectively onto `mathcalT`. -/
theorem pi_surjective : ∀ p ∈ mathcalT, ∃ x ∈ mathcalS, pi x = p := by
  rintro ⟨a, b⟩ hp
  obtain ⟨q, r, ha, hb, hq0, hqr, _, _, ⟨s, t⟩, ⟨hs0, ht0, _, _, hstCop, heq, _, hr⟩, _⟩ :=
    existsUnique_st_of_mem_mathcalT hp
  dsimp only at hs0 ht0 hstCop heq hr
  have hx : ((s : ℤ), (t : ℤ), (q : ℤ)) ∈ mathcalS :=
    Rosenberger.mem_r2Solutions_iff.mpr
      ⟨by positivity, by positivity, by positivity, Int.isCoprime_iff_nat_coprime.mpr hstCop, heq⟩
  refine ⟨((s : ℤ), (t : ℤ), (q : ℤ)), hx, ?_⟩
  have hle : 2 * (q : ℤ) ≤ 3 * (s : ℤ) * (t : ℤ) := by
    have hqrZ : (q : ℤ) < (r : ℤ) := by exact_mod_cast hqr
    linarith
  rw [pi_eq_of_mem_mathcalS_le hx hle, Int.natAbs_natCast,
    show (3 * (s : ℤ) * (t : ℤ) - (q : ℤ)).natAbs = r by rw [← hr, Int.natAbs_natCast], ha, hb]

private lemma st_param_of_pi_eq {s t u : ℤ} (hx : (s, t, u) ∈ mathcalS) {a b : ℕ}
    (hpi : pi (s, t, u) = (a, b)) :
    0 < s.natAbs ∧ 0 < t.natAbs ∧ Odd s.natAbs ∧ Odd t.natAbs ∧
      Nat.Coprime s.natAbs t.natAbs ∧
      (s.natAbs : ℤ) ^ 2 + 3 * (t.natAbs : ℤ) ^ 2 + 2 * ((a / 2 : ℕ) : ℤ) ^ 2 =
        6 * (s.natAbs : ℤ) * (t.natAbs : ℤ) * ((a / 2 : ℕ) : ℤ) ∧
      a / 2 ≤ b / 2 ∧
      ((b / 2 : ℕ) : ℤ) = 3 * (s.natAbs : ℤ) * (t.natAbs : ℤ) - ((a / 2 : ℕ) : ℤ) := by
  obtain ⟨hs, ht, hu, hcop, hsurf⟩ := Rosenberger.mem_r2Solutions_iff.mp hx
  rw [Rosenberger.mem_r2Surface_iff] at hsurf; dsimp only at hs ht hu hcop hsurf
  obtain ⟨hs_odd, ht_odd⟩ := Rosenberger.odd_fst_and_snd_of_mem_r2Solutions hx
  dsimp only at hs_odd ht_odd
  have hsZ : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg hs.le
  have htZ : (t.natAbs : ℤ) = t := Int.natAbs_of_nonneg ht.le
  have hcopN : Nat.Coprime s.natAbs t.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  refine ⟨Int.natAbs_pos.mpr hs.ne', Int.natAbs_pos.mpr ht.ne',
    natAbs_odd_of_pos_odd hs hs_odd, natAbs_odd_of_pos_odd ht ht_odd, hcopN, ?_⟩
  have hx3 := (Rosenberger.mem_r2Solutions_iff.mp (phi₃_mem_mathcalS_iff.mpr hx)).2.2.1
  rw [phi₃_apply] at hx3; dsimp only at hx3
  rcases le_or_gt (2 * u) (3 * s * t) with hle | hgt
  · rw [pi_eq_of_mem_mathcalS_le hx hle, Prod.mk.injEq] at hpi
    have ha2Z : ((a / 2 : ℕ) : ℤ) = u := by
      have : a / 2 = u.natAbs := by omega
      rw [this]; exact Int.natAbs_of_nonneg hu.le
    have hb2Z : ((b / 2 : ℕ) : ℤ) = 3 * s * t - u := by
      have : b / 2 = (3 * s * t - u).natAbs := by omega
      rw [this]; exact Int.natAbs_of_nonneg hx3.le
    exact ⟨by rw [hsZ, htZ, ha2Z]; exact hsurf, by omega, by rw [hsZ, htZ, ha2Z, hb2Z]⟩
  · rw [pi_eq_of_mem_mathcalS_gt hx hgt, Prod.mk.injEq] at hpi
    have ha2Z : ((a / 2 : ℕ) : ℤ) = 3 * s * t - u := by
      have : a / 2 = (3 * s * t - u).natAbs := by omega
      rw [this]; exact Int.natAbs_of_nonneg hx3.le
    have hb2Z : ((b / 2 : ℕ) : ℤ) = u := by
      have : b / 2 = u.natAbs := by omega
      rw [this]; exact Int.natAbs_of_nonneg hu.le
    exact ⟨by rw [hsZ, htZ, ha2Z]; linear_combination hsurf, by omega,
      by rw [hsZ, htZ, ha2Z, hb2Z]; ring⟩

/-- Two elements of `mathcalS` have the same `pi`-projection if and only if they are equal or
related by `phi₃`. -/
theorem pi_eq_pi_iff_of_mem_mathcalS {x y : ℤ × ℤ × ℤ} (hx : x ∈ mathcalS) (hy : y ∈ mathcalS) :
    pi x = pi y ↔ x = y ∨ x = phi₃ y := by
  constructor
  · intro hpi
    obtain ⟨a, b, hp_eq⟩ : ∃ a b, pi y = (a, b) := ⟨(pi y).1, (pi y).2, rfl⟩
    have hp : (a, b) ∈ mathcalT := hp_eq ▸ pi_mem_mathcalT hy
    rcases x with ⟨sx, tx, ux⟩; rcases y with ⟨sy, ty, uy⟩
    obtain ⟨q, r, ha, hb, _, _, _, _, ⟨s₀, t₀⟩, _, huniq⟩ := existsUnique_st_of_mem_mathcalT hp
    have hq_eq : a / 2 = q := by omega
    have hr_eq : b / 2 = r := by omega
    have hx_param := st_param_of_pi_eq hx (hpi.trans hp_eq)
    have hy_param := st_param_of_pi_eq hy hp_eq
    rw [hq_eq, hr_eq] at hx_param hy_param
    have hst_x : (sx.natAbs, tx.natAbs) = (s₀, t₀) := huniq _ hx_param
    have hst_y : (sy.natAbs, ty.natAbs) = (s₀, t₀) := huniq _ hy_param
    obtain ⟨hsx0, htx0, _, _, hsurfx⟩ := Rosenberger.mem_r2Solutions_iff.mp hx
    obtain ⟨hsy0, hty0, _, _, hsurfy⟩ := Rosenberger.mem_r2Solutions_iff.mp hy
    rw [Rosenberger.mem_r2Surface_iff] at hsurfx hsurfy
    dsimp only at hsx0 htx0 hsurfx hsy0 hty0 hsurfy
    have hs_eq : sx = sy := by
      have : (sx.natAbs : ℤ) = (sy.natAbs : ℤ) :=
        congrArg Nat.cast ((congrArg Prod.fst hst_x).trans (congrArg Prod.fst hst_y).symm)
      rwa [Int.natAbs_of_nonneg hsx0.le, Int.natAbs_of_nonneg hsy0.le] at this
    have ht_eq : tx = ty := by
      have : (tx.natAbs : ℤ) = (ty.natAbs : ℤ) :=
        congrArg Nat.cast ((congrArg Prod.snd hst_x).trans (congrArg Prod.snd hst_y).symm)
      rwa [Int.natAbs_of_nonneg htx0.le, Int.natAbs_of_nonneg hty0.le] at this
    subst hs_eq ht_eq
    have hquad : 2 * (ux - uy) * (ux - (3 * sx * tx - uy)) = 0 := by
      linear_combination hsurfx - hsurfy
    rcases mul_eq_zero.mp hquad with h12 | h2
    · rcases mul_eq_zero.mp h12 with h0 | h1
      · norm_num at h0
      · left; rw [sub_eq_zero.mp h1]
    · right; rw [sub_eq_zero.mp h2, phi₃_apply]
  · rintro (rfl | rfl)
    · rfl
    · exact pi_phi₃ y

/-- Exact 2-element fiber characterization of `pi` over every `p ∈ mathcalT`. -/
theorem exists_fiber_of_mem_mathcalT {p : ℕ × ℕ} (hp : p ∈ mathcalT) :
    ∃ x₀ ∈ mathcalS, x₀ ≠ phi₃ x₀ ∧ ∀ x ∈ mathcalS, pi x = p ↔ x = x₀ ∨ x = phi₃ x₀ := by
  obtain ⟨x₀, hx₀, hpi₀⟩ := pi_surjective p hp
  refine ⟨x₀, hx₀, (Rosenberger.r2Phi₃_ne_self_of_mem hx₀).symm, fun x hx ↦ ?_⟩
  rw [← hpi₀]; exact pi_eq_pi_iff_of_mem_mathcalS hx hx₀

end ProjectionMap

/-! ### Contraction Tree `elepTree` on $\mathcal{T}$ (Figure `\label{F:contract}`) -/

section ContractionTree

/-- The simple graph on `{p : ℕ × ℕ // p ∈ mathcalT}` obtained by contracting the `phi₃`-edges
of `Rosenberger.r2Graph` (Figure `\label{F:contract}`). -/
def elepTree : SimpleGraph {p : ℕ × ℕ // p ∈ mathcalT} :=
  SimpleGraph.fromRel fun p q ↦ ∃ x y : Rosenberger.r2Solutions,
    pi x.1 = p.1 ∧ pi y.1 = q.1 ∧ (Rosenberger.r2Phi₁ x.1 = y.1 ∨ Rosenberger.r2Phi₂ x.1 = y.1)

/-- Adjacency characterization for `elepTree`. -/
theorem elepTree_adj {p q : {p : ℕ × ℕ // p ∈ mathcalT}} :
    elepTree.Adj p q ↔ p ≠ q ∧ ∃ x y : Rosenberger.r2Solutions,
      pi x.1 = p.1 ∧ pi y.1 = q.1 ∧
        (Rosenberger.r2Phi₁ x.1 = y.1 ∨ Rosenberger.r2Phi₂ x.1 = y.1) := by
  rw [elepTree, SimpleGraph.fromRel_adj]
  refine and_congr_right fun _ ↦ or_iff_left_of_imp ?_
  rintro ⟨y, x, hy, hx, h1 | h2⟩
  · exact ⟨x, y, hx, hy, Or.inl (by rw [← h1, Rosenberger.r2Phi₁_r2Phi₁])⟩
  · exact ⟨x, y, hx, hy, Or.inr (by rw [← h2, Rosenberger.r2Phi₂_r2Phi₂])⟩

/-- Projection `pi` lifted to the subtype `{p : ℕ × ℕ // p ∈ mathcalT}`. -/
noncomputable def piSub (x : Rosenberger.r2Solutions) : {p : ℕ × ℕ // p ∈ mathcalT} :=
  ⟨pi x.1, pi_mem_mathcalT x.2⟩

private lemma elepTree_reachable_of_r2Graph_adj {x y : Rosenberger.r2Solutions}
    (hadj : Rosenberger.r2Graph.Adj x y) :
    elepTree.Reachable (piSub x) (piSub y) := by
  obtain ⟨_, h1 | h2 | h3⟩ := Rosenberger.r2Graph_adj.mp hadj
  · by_cases heq : piSub x = piSub y
    · rw [heq]
    · exact (elepTree_adj.mpr ⟨heq, x, y, rfl, rfl, Or.inl h1⟩).reachable
  · by_cases heq : piSub x = piSub y
    · rw [heq]
    · exact (elepTree_adj.mpr ⟨heq, x, y, rfl, rfl, Or.inr h2⟩).reachable
  · have hpi : piSub x = piSub y := Subtype.ext (by
      change pi x.1 = pi y.1; rw [← h3]; exact (pi_phi₃ x.1).symm)
    rw [hpi]

private lemma elepTree_reachable_of_r2Graph_reachable {x y : Rosenberger.r2Solutions}
    (hr : Rosenberger.r2Graph.Reachable x y) :
    elepTree.Reachable (piSub x) (piSub y) := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons u v z huv _ ih => exact (elepTree_reachable_of_r2Graph_adj huv).trans ih

/-- `elepTree` is connected: every vertex is reachable from the root `(2, 4)`. -/
theorem elepTree_connected : elepTree.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨(2, 4), two_four_mem_mathcalT⟩, fun p ↦ ?_⟩
  obtain ⟨x, hx, hpi⟩ := pi_surjective p.1 p.2
  have hp : piSub ⟨x, hx⟩ = p := Subtype.ext hpi
  have hroot : piSub ⟨(1, 1, 1), Rosenberger.one_mem_r2Solutions⟩ =
      ⟨(2, 4), two_four_mem_mathcalT⟩ := Subtype.ext pi_one_one_one
  rw [← hp, ← hroot]
  exact elepTree_reachable_of_r2Graph_reachable
    (Rosenberger.r2Graph_connected ⟨(1, 1, 1), Rosenberger.one_mem_r2Solutions⟩ ⟨x, hx⟩)

private lemma r2Height_ne_of_r2Graph_adj {x y : Rosenberger.r2Solutions}
    (h : Rosenberger.r2Graph.Adj x y) :
    Rosenberger.r2Height y.1 ≠ Rosenberger.r2Height x.1 := by
  obtain ⟨hxy, h1 | h2 | h3⟩ := Rosenberger.r2Graph_adj.mp h <;> intro heq
  · have h1' : y.1 = Rosenberger.r2Phi₁ x.1 := h1.symm
    rw [h1', Rosenberger.r2Height_def, Rosenberger.r2Height_def,
      Rosenberger.r2Phi₁_fst, Rosenberger.r2Phi₁_snd_fst, Rosenberger.r2Phi₁_snd_snd] at heq
    have hy1 : y.1.1 = x.1.1 := by
      have : y.1.1 = 6 * x.1.2.1 * x.1.2.2 - x.1.1 := by rw [h1', Rosenberger.r2Phi₁_fst]
      linarith
    exact hxy (Subtype.ext (Prod.ext hy1.symm (Prod.ext (by rw [h1', Rosenberger.r2Phi₁_snd_fst])
      (by rw [h1', Rosenberger.r2Phi₁_snd_snd]))))
  · have h2' : y.1 = Rosenberger.r2Phi₂ x.1 := h2.symm
    rw [h2', Rosenberger.r2Height_def, Rosenberger.r2Height_def,
      Rosenberger.r2Phi₂_fst, Rosenberger.r2Phi₂_snd_fst, Rosenberger.r2Phi₂_snd_snd] at heq
    have hy2 : y.1.2.1 = x.1.2.1 := by
      have : y.1.2.1 = 2 * x.1.1 * x.1.2.2 - x.1.2.1 := by rw [h2', Rosenberger.r2Phi₂_snd_fst]
      linarith
    exact hxy (Subtype.ext (Prod.ext (by rw [h2', Rosenberger.r2Phi₂_fst])
      (Prod.ext hy2.symm (by rw [h2', Rosenberger.r2Phi₂_snd_snd]))))
  · have h3' : y.1 = Rosenberger.r2Phi₃ x.1 := h3.symm
    rw [h3', Rosenberger.r2Height_def, Rosenberger.r2Height_def,
      Rosenberger.r2Phi₃_fst, Rosenberger.r2Phi₃_snd_fst, Rosenberger.r2Phi₃_snd_snd] at heq
    have hy3 : y.1.2.2 = x.1.2.2 := by
      have : y.1.2.2 = 3 * x.1.1 * x.1.2.1 - x.1.2.2 := by rw [h3', Rosenberger.r2Phi₃_snd_snd]
      linarith
    exact hxy (Subtype.ext (Prod.ext (by rw [h3', Rosenberger.r2Phi₃_fst])
      (Prod.ext (by rw [h3', Rosenberger.r2Phi₃_snd_fst]) hy3.symm)))

private lemma r2Graph_adj_r2Phi₃ (x : Rosenberger.r2Solutions) :
    Rosenberger.r2Graph.Adj x
      ⟨Rosenberger.r2Phi₃ x.1, Rosenberger.r2Phi₃_mem_r2Solutions_iff.mpr x.2⟩ :=
  Rosenberger.r2Graph_adj.mpr
    ⟨fun h ↦ Rosenberger.r2Phi₃_ne_self_of_mem x.2 (congrArg Subtype.val h).symm,
      Or.inr (Or.inr rfl)⟩

/-- Canonical minimum-height representative in `Rosenberger.r2Solutions` of the `pi`-fiber over
`p ∈ mathcalT`. -/
noncomputable def minFiber (p : {p : ℕ × ℕ // p ∈ mathcalT}) : Rosenberger.r2Solutions :=
  let x : Rosenberger.r2Solutions :=
    ⟨Classical.choose (pi_surjective p.1 p.2), (Classical.choose_spec (pi_surjective p.1 p.2)).1⟩
  let x' : Rosenberger.r2Solutions :=
    ⟨Rosenberger.r2Phi₃ x.1, Rosenberger.r2Phi₃_mem_r2Solutions_iff.mpr x.2⟩
  if Rosenberger.r2Height x.1 ≤ Rosenberger.r2Height x'.1 then x else x'

/-- `minFiber p` lies in the `pi`-fiber over `p.1`. -/
theorem pi_minFiber (p : {p : ℕ × ℕ // p ∈ mathcalT}) : pi (minFiber p).1 = p.1 := by
  dsimp only [minFiber]
  split_ifs
  · exact (Classical.choose_spec (pi_surjective p.1 p.2)).2
  · dsimp only
    exact (pi_phi₃ _).trans (Classical.choose_spec (pi_surjective p.1 p.2)).2

private lemma r2Height_minFiber_lt (p : {p : ℕ × ℕ // p ∈ mathcalT}) :
    Rosenberger.r2Height (minFiber p).1 <
      Rosenberger.r2Height (Rosenberger.r2Phi₃ (minFiber p).1) := by
  let x : Rosenberger.r2Solutions :=
    ⟨Classical.choose (pi_surjective p.1 p.2), (Classical.choose_spec (pi_surjective p.1 p.2)).1⟩
  have hne := r2Height_ne_of_r2Graph_adj (r2Graph_adj_r2Phi₃ x)
  dsimp only [minFiber]
  split_ifs with hle
  · exact lt_of_le_of_ne hle hne.symm
  · rw [Rosenberger.r2Phi₃_r2Phi₃]; exact lt_of_not_ge hle

private noncomputable def elepHeight (p : {p : ℕ × ℕ // p ∈ mathcalT}) : ℤ :=
  Rosenberger.r2Height (minFiber p).1

private lemma ne_one_of_r2Height_gt {x y : Rosenberger.r2Solutions}
    (hlt : Rosenberger.r2Height x.1 < Rosenberger.r2Height y.1) : y.1 ≠ (1, 1, 1) := by
  intro h1
  obtain ⟨hx1, hx2, hx3, _, _⟩ := Rosenberger.mem_r2Solutions_iff.mp x.2
  rw [Rosenberger.r2Height_def, h1, Rosenberger.r2Height_apply] at hlt; linarith

/-- `elepTree` is acyclic: every vertex has at most one neighbor of contracted height at most its
own. -/
theorem elepTree_isAcyclic : elepTree.IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq elepHeight ?_
  intro p q₁ q₂ hpq₁ hpq₂ hle₁ hle₂
  have descend : ∀ q : {p : ℕ × ℕ // p ∈ mathcalT},
      elepTree.Adj p q → elepHeight q ≤ elepHeight p →
      ∃ y : Rosenberger.r2Solutions,
        Rosenberger.r2Graph.Adj (minFiber p) y ∧
          Rosenberger.r2Height y.1 ≤ Rosenberger.r2Height (minFiber p).1 ∧ pi y.1 = q.1 := by
    intro q hpq hle
    obtain ⟨hpq_ne, x, y, hpx, hqy, hphi⟩ := elepTree_adj.mp hpq
    let x₀ := minFiber p
    let x₁ : Rosenberger.r2Solutions :=
      ⟨Rosenberger.r2Phi₃ x₀.1, Rosenberger.r2Phi₃_mem_r2Solutions_iff.mpr x₀.2⟩
    let y₀ := minFiber q
    let y₁ : Rosenberger.r2Solutions :=
      ⟨Rosenberger.r2Phi₃ y₀.1, Rosenberger.r2Phi₃_mem_r2Solutions_iff.mpr y₀.2⟩
    have hx_cases : x = x₀ ∨ x = x₁ :=
      ((pi_eq_pi_iff_of_mem_mathcalS x.2 x₀.2).mp
        (hpx.trans (pi_minFiber p).symm)).imp Subtype.ext Subtype.ext
    have hy_cases : y = y₀ ∨ y = y₁ :=
      ((pi_eq_pi_iff_of_mem_mathcalS y.2 y₀.2).mp
        (hqy.trans (pi_minFiber q).symm)).imp Subtype.ext Subtype.ext
    have hadj_xy : Rosenberger.r2Graph.Adj x y :=
      Rosenberger.r2Graph_adj.mpr ⟨fun h ↦ hpq_ne (Subtype.ext (hpx.symm.trans (h ▸ hqy))),
        hphi.elim Or.inl (fun h2 ↦ Or.inr (Or.inl h2))⟩
    have hy_ne_x3 : y.1 ≠ Rosenberger.r2Phi₃ x.1 := by
      rcases hphi with h1 | h2
      · rw [← h1]; exact Rosenberger.r2Phi₁_ne_r2Phi₃_of_mem x.2
      · rw [← h2]; exact Rosenberger.r2Phi₂_ne_r2Phi₃_of_mem x.2
    have hx_ne_y3 : x.1 ≠ Rosenberger.r2Phi₃ y.1 := by
      rcases hphi with h1 | h2
      · intro h; apply Rosenberger.r2Phi₁_ne_r2Phi₃_of_mem y.2
        calc Rosenberger.r2Phi₁ y.1 = Rosenberger.r2Phi₁ (Rosenberger.r2Phi₁ x.1) := by rw [h1]
          _ = x.1 := Rosenberger.r2Phi₁_r2Phi₁ x.1
          _ = Rosenberger.r2Phi₃ y.1 := h
      · intro h; apply Rosenberger.r2Phi₂_ne_r2Phi₃_of_mem y.2
        calc Rosenberger.r2Phi₂ y.1 = Rosenberger.r2Phi₂ (Rosenberger.r2Phi₂ x.1) := by rw [h2]
          _ = x.1 := Rosenberger.r2Phi₂_r2Phi₂ x.1
          _ = Rosenberger.r2Phi₃ y.1 := h
    have hx0_lt : Rosenberger.r2Height x₀.1 < Rosenberger.r2Height x₁.1 := r2Height_minFiber_lt p
    have hy0_lt : Rosenberger.r2Height y₀.1 < Rosenberger.r2Height y₁.1 := r2Height_minFiber_lt q
    have hadj_y1_y0 : Rosenberger.r2Graph.Adj y₁ y₀ := (r2Graph_adj_r2Phi₃ y₀).symm
    have hx_eq_x₀ : x = x₀ := by
      rcases hx_cases with rfl | rfl
      · rfl
      · exfalso
        have hy_gt_x1 : Rosenberger.r2Height x₁.1 < Rosenberger.r2Height y.1 := by
          by_contra hnot
          have huniq := (Rosenberger.existsUnique_r2Height_lt_adj_of_ne_one
            (ne_one_of_r2Height_gt hx0_lt)).unique
            ⟨hadj_xy, lt_of_le_of_ne (not_lt.mp hnot) (r2Height_ne_of_r2Graph_adj hadj_xy)⟩
            ⟨(r2Graph_adj_r2Phi₃ x₀).symm, hx0_lt⟩
          exact hy_ne_x3
            ((congrArg Subtype.val huniq).trans (Rosenberger.r2Phi₃_r2Phi₃ x₀.1).symm)
        have hy_eq_y1 : y = y₁ := by
          rcases hy_cases with rfl | rfl
          · have : Rosenberger.r2Height y₀.1 ≤ Rosenberger.r2Height x₀.1 := hle; omega
          · rfl
        subst hy_eq_y1
        have huniq_y := (Rosenberger.existsUnique_r2Height_lt_adj_of_ne_one
          (ne_one_of_r2Height_gt hy0_lt)).unique
          ⟨hadj_xy.symm, hy_gt_x1⟩ ⟨hadj_y1_y0, hy0_lt⟩
        exact hx_ne_y3
          ((congrArg Subtype.val huniq_y).trans (Rosenberger.r2Phi₃_r2Phi₃ y₀.1).symm)
    subst hx_eq_x₀
    refine ⟨y, hadj_xy, ?_, hqy⟩
    rcases hy_cases with rfl | rfl
    · exact hle
    · by_contra hnot
      have huniq_y := (Rosenberger.existsUnique_r2Height_lt_adj_of_ne_one
        (ne_one_of_r2Height_gt hy0_lt)).unique
        ⟨hadj_xy.symm, not_le.mp hnot⟩ ⟨hadj_y1_y0, hy0_lt⟩
      exact hx_ne_y3
        ((congrArg Subtype.val huniq_y).trans (Rosenberger.r2Phi₃_r2Phi₃ y₀.1).symm)
  obtain ⟨y₁, hadj₁, hle_y₁, hqy₁⟩ := descend q₁ hpq₁ hle₁
  obtain ⟨y₂, hadj₂, hle_y₂, hqy₂⟩ := descend q₂ hpq₂ hle₂
  have hy_eq : y₁ = y₂ := by
    by_cases h1 : (minFiber p).1 = (1, 1, 1)
    · exfalso
      obtain ⟨hz1, hz2, hz3, _, _⟩ := Rosenberger.mem_r2Solutions_iff.mp y₁.2
      rw [Rosenberger.r2Height_def, h1, Rosenberger.r2Height_apply] at hle_y₁
      have : y₁.1 = (1, 1, 1) := by ext <;> dsimp only <;> omega
      exact hadj₁.ne' (Subtype.ext (this.trans h1.symm))
    · exact (Rosenberger.existsUnique_r2Height_lt_adj_of_ne_one h1).unique
        ⟨hadj₁, lt_of_le_of_ne hle_y₁ (r2Height_ne_of_r2Graph_adj hadj₁)⟩
        ⟨hadj₂, lt_of_le_of_ne hle_y₂ (r2Height_ne_of_r2Graph_adj hadj₂)⟩
  exact Subtype.ext
    (hqy₁.symm.trans ((congrArg (fun z : Rosenberger.r2Solutions ↦ pi z.1) hy_eq).trans hqy₂))

/-- `elepTree` is a tree (`Connected` and `IsAcyclic`). -/
theorem elepTree_isTree : elepTree.IsTree := ⟨elepTree_connected, elepTree_isAcyclic⟩

private lemma r2Graph_adj_r2Phi₁ (x : Rosenberger.r2Solutions) :
    Rosenberger.r2Graph.Adj x
      ⟨Rosenberger.r2Phi₁ x.1, Rosenberger.r2Phi₁_mem_r2Solutions_iff.mpr x.2⟩ :=
  Rosenberger.r2Graph_adj.mpr
    ⟨fun h ↦ Rosenberger.r2Phi₁_ne_self_of_mem x.2 (congrArg Subtype.val h).symm, Or.inl rfl⟩

private lemma r2Graph_adj_r2Phi₂ {x : Rosenberger.r2Solutions} (hx : x.1 ≠ (1, 1, 1)) :
    Rosenberger.r2Graph.Adj x
      ⟨Rosenberger.r2Phi₂ x.1, Rosenberger.r2Phi₂_mem_r2Solutions_iff.mpr x.2⟩ :=
  Rosenberger.r2Graph_adj.mpr
    ⟨fun h ↦ Rosenberger.r2Phi₂_ne_self_of_mem_of_ne x.2 hx (congrArg Subtype.val h).symm,
      Or.inr (Or.inl rfl)⟩

private lemma piSub_ne_of_r2Phi₁ (x : Rosenberger.r2Solutions) :
    piSub x ≠ piSub ⟨Rosenberger.r2Phi₁ x.1, Rosenberger.r2Phi₁_mem_r2Solutions_iff.mpr x.2⟩ := by
  intro h
  rcases (pi_eq_pi_iff_of_mem_mathcalS (Rosenberger.r2Phi₁_mem_r2Solutions_iff.mpr x.2) x.2).mp
    (congrArg Subtype.val h).symm with h1 | h2
  · exact Rosenberger.r2Phi₁_ne_self_of_mem x.2 h1
  · exact Rosenberger.r2Phi₁_ne_r2Phi₃_of_mem x.2 h2

private lemma piSub_ne_of_r2Phi₂ {x : Rosenberger.r2Solutions} (hx : x.1 ≠ (1, 1, 1)) :
    piSub x ≠ piSub ⟨Rosenberger.r2Phi₂ x.1, Rosenberger.r2Phi₂_mem_r2Solutions_iff.mpr x.2⟩ := by
  intro h
  rcases (pi_eq_pi_iff_of_mem_mathcalS (Rosenberger.r2Phi₂_mem_r2Solutions_iff.mpr x.2) x.2).mp
    (congrArg Subtype.val h).symm with h1 | h2
  · exact Rosenberger.r2Phi₂_ne_self_of_mem_of_ne x.2 hx h1
  · exact Rosenberger.r2Phi₂_ne_r2Phi₃_of_mem x.2 h2

private lemma piSub_ne_of_r2Graph_tree {x₀ x₁ w₁ w₂ : Rosenberger.r2Solutions}
    (hadj₀₁ : Rosenberger.r2Graph.Adj x₀ x₁) (hx₀₁ : x₀ ≠ x₁)
    (hw₁ : Rosenberger.r2Graph.Adj x₀ w₁) (hw₁_off : w₁ ≠ x₁)
    (hw₂ : Rosenberger.r2Graph.Adj x₁ w₂) (hw₂_off : w₂ ≠ x₀) :
    piSub w₁ ≠ piSub w₂ := by
  intro heq
  have hpi : pi w₁.1 = pi w₂.1 := congrArg Subtype.val heq
  have hq : (SimpleGraph.Walk.cons hadj₀₁ SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hx₀₁])
  have hw₁_not : w₁ ∉ (SimpleGraph.Walk.cons hadj₀₁ SimpleGraph.Walk.nil).support := by
    simp [hw₁.ne', hw₁_off]
  rcases (pi_eq_pi_iff_of_mem_mathcalS w₁.2 w₂.2).mp hpi with h12 | h12_3
  · exact SimpleGraph.IsAcyclic.ne_of_adj_start_of_adj_end Rosenberger.r2Graph_isAcyclic
      hx₀₁ hq hw₁ hw₁_not hw₂ (Subtype.ext h12)
  · have h12_3' : w₁.1 = Rosenberger.r2Phi₃ w₂.1 := h12_3
    have hadj_w : Rosenberger.r2Graph.Adj w₁ w₂ :=
      Rosenberger.r2Graph_adj.mpr ⟨fun h ↦
        Rosenberger.r2Phi₃_ne_self_of_mem w₂.2 (h12_3'.symm.trans (congrArg Subtype.val h)),
        Or.inr (Or.inr (by rw [h12_3', Rosenberger.r2Phi₃_r2Phi₃]))⟩
    have hw₂_not : w₂ ∉ (SimpleGraph.Walk.cons hadj₀₁ SimpleGraph.Walk.nil).support := by
      simp [hw₂_off, hw₂.ne']
    exact SimpleGraph.IsAcyclic.not_adj_of_adj_start_of_adj_end Rosenberger.r2Graph_isAcyclic
      hq hw₁ hw₁_not hw₂ hw₂_not hadj_w

private lemma piSub_ne_of_common_neighbor {x w₁ w₂ : Rosenberger.r2Solutions}
    (hw₁ : Rosenberger.r2Graph.Adj x w₁) (hw₂ : Rosenberger.r2Graph.Adj x w₂) (hne : w₁ ≠ w₂) :
    piSub w₁ ≠ piSub w₂ := by
  intro heq
  rcases (pi_eq_pi_iff_of_mem_mathcalS w₁.2 w₂.2).mp (congrArg Subtype.val heq) with h12 | h12_3
  · exact hne (Subtype.ext h12)
  · have h12_3' : w₁.1 = Rosenberger.r2Phi₃ w₂.1 := h12_3
    have hadj_w : Rosenberger.r2Graph.Adj w₁ w₂ :=
      Rosenberger.r2Graph_adj.mpr ⟨hne,
        Or.inr (Or.inr (by rw [h12_3', Rosenberger.r2Phi₃_r2Phi₃]))⟩
    have hq : (SimpleGraph.Walk.cons hw₁.symm SimpleGraph.Walk.nil).IsPath :=
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hw₁.ne'])
    have hw₂_not : w₂ ∉ (SimpleGraph.Walk.cons hw₁.symm SimpleGraph.Walk.nil).support := by
      simp [hne.symm, hw₂.ne']
    exact SimpleGraph.IsAcyclic.ne_of_adj_start_of_adj_end Rosenberger.r2Graph_isAcyclic
      hw₁.ne' hq hadj_w hw₂_not hw₂ rfl

/-- `elepTree` is locally finite: every vertex has at most four neighbors. -/
noncomputable instance instLocallyFiniteElepTree : elepTree.LocallyFinite := fun p ↦ by
  let x₀ : Rosenberger.r2Solutions := minFiber p
  let x₁ : Rosenberger.r2Solutions :=
    ⟨Rosenberger.r2Phi₃ x₀.1, Rosenberger.r2Phi₃_mem_r2Solutions_iff.mpr x₀.2⟩
  let q₁ := piSub ⟨Rosenberger.r2Phi₁ x₀.1, Rosenberger.r2Phi₁_mem_r2Solutions_iff.mpr x₀.2⟩
  let q₂ := piSub ⟨Rosenberger.r2Phi₂ x₀.1, Rosenberger.r2Phi₂_mem_r2Solutions_iff.mpr x₀.2⟩
  let q₃ := piSub ⟨Rosenberger.r2Phi₁ x₁.1, Rosenberger.r2Phi₁_mem_r2Solutions_iff.mpr x₁.2⟩
  let q₄ := piSub ⟨Rosenberger.r2Phi₂ x₁.1, Rosenberger.r2Phi₂_mem_r2Solutions_iff.mpr x₁.2⟩
  refine ((Set.Finite.insert q₁ (Set.Finite.insert q₂
    (Set.Finite.insert q₃ (Set.finite_singleton q₄)))).subset fun q hq ↦ ?_).fintype
  obtain ⟨_, x, y, hpx, hqy, hphi⟩ := elepTree_adj.mp hq
  have hx_cases : x = x₀ ∨ x = x₁ :=
    ((pi_eq_pi_iff_of_mem_mathcalS x.2 x₀.2).mp
      (hpx.trans (pi_minFiber p).symm)).imp Subtype.ext Subtype.ext
  have hqy_sub : piSub y = q := Subtype.ext hqy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hx_cases with rfl | rfl <;> rcases hphi with h1 | h2
  · left; rw [← hqy_sub]; exact congrArg piSub (Subtype.ext h1.symm)
  · right; left; rw [← hqy_sub]; exact congrArg piSub (Subtype.ext h2.symm)
  · right; right; left; rw [← hqy_sub]; exact congrArg piSub (Subtype.ext h1.symm)
  · right; right; right; rw [← hqy_sub]; exact congrArg piSub (Subtype.ext h2.symm)

/-- The root vertex `(2, 4)` of `elepTree` has degree `3`. -/
@[simp]
theorem elepTree_degree_root : elepTree.degree ⟨(2, 4), two_four_mem_mathcalT⟩ = 3 := by
  classical
  let r₀ : {p : ℕ × ℕ // p ∈ mathcalT} := ⟨(2, 4), two_four_mem_mathcalT⟩
  let x₀ : Rosenberger.r2Solutions := ⟨(1, 1, 1), Rosenberger.one_mem_r2Solutions⟩
  let x₁ : Rosenberger.r2Solutions :=
    ⟨Rosenberger.r2Phi₃ x₀.1, Rosenberger.r2Phi₃_mem_r2Solutions_iff.mpr x₀.2⟩
  let w₁ : Rosenberger.r2Solutions :=
    ⟨Rosenberger.r2Phi₁ x₀.1, Rosenberger.r2Phi₁_mem_r2Solutions_iff.mpr x₀.2⟩
  let w₃ : Rosenberger.r2Solutions :=
    ⟨Rosenberger.r2Phi₁ x₁.1, Rosenberger.r2Phi₁_mem_r2Solutions_iff.mpr x₁.2⟩
  let w₄ : Rosenberger.r2Solutions :=
    ⟨Rosenberger.r2Phi₂ x₁.1, Rosenberger.r2Phi₂_mem_r2Solutions_iff.mpr x₁.2⟩
  let q₁ := piSub w₁; let q₃ := piSub w₃; let q₄ := piSub w₄
  have hpi_x₀ : pi x₀.1 = r₀.1 := pi_one_one_one
  have hpi_x₁ : pi x₁.1 = r₀.1 := (pi_phi₃ x₀.1).trans hpi_x₀
  have hne_x₀₁ : x₀ ≠ x₁ := (r2Graph_adj_r2Phi₃ x₀).ne
  have hne₁₃ : q₁ ≠ q₃ := piSub_ne_of_r2Graph_tree (r2Graph_adj_r2Phi₃ x₀) hne_x₀₁
    (r2Graph_adj_r2Phi₁ x₀)
    (fun h ↦ Rosenberger.r2Phi₁_ne_r2Phi₃_of_mem x₀.2 (congrArg Subtype.val h))
    (r2Graph_adj_r2Phi₁ x₁) (fun h ↦ Rosenberger.r2Phi₁_ne_r2Phi₃_of_mem x₁.2
      ((congrArg Subtype.val h).trans (Rosenberger.r2Phi₃_r2Phi₃ x₀.1).symm))
  have hne₁₄ : q₁ ≠ q₄ := piSub_ne_of_r2Graph_tree (r2Graph_adj_r2Phi₃ x₀) hne_x₀₁
    (r2Graph_adj_r2Phi₁ x₀)
    (fun h ↦ Rosenberger.r2Phi₁_ne_r2Phi₃_of_mem x₀.2 (congrArg Subtype.val h))
    (r2Graph_adj_r2Phi₂ (by decide)) (fun h ↦ Rosenberger.r2Phi₂_ne_r2Phi₃_of_mem x₁.2
      ((congrArg Subtype.val h).trans (Rosenberger.r2Phi₃_r2Phi₃ x₀.1).symm))
  have hne₃₄ : q₃ ≠ q₄ := piSub_ne_of_common_neighbor (r2Graph_adj_r2Phi₁ x₁)
    (r2Graph_adj_r2Phi₂ (x := x₁) (by decide))
    (fun h ↦ Rosenberger.r2Phi₁_ne_r2Phi₂_of_mem x₁.2 (congrArg Subtype.val h))
  have hr_x₀ : piSub x₀ = r₀ := Subtype.ext hpi_x₀
  have hr_x₁ : piSub x₁ = r₀ := Subtype.ext hpi_x₁
  have hfin : elepTree.neighborFinset r₀ = {q₁, q₃, q₄} := by
    ext q; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hq
      obtain ⟨hneq, x, y, hpx, hqy, hphi⟩ := elepTree_adj.mp hq
      have hx_cases : x = x₀ ∨ x = x₁ :=
        ((pi_eq_pi_iff_of_mem_mathcalS x.2 x₀.2).mp (hpx.trans hpi_x₀.symm)).imp
          Subtype.ext Subtype.ext
      have hqy_sub : piSub y = q := Subtype.ext hqy
      rcases hx_cases with rfl | rfl <;> rcases hphi with h1 | h2
      · left; rw [← hqy_sub]; exact congrArg piSub (Subtype.ext h1.symm)
      · exfalso
        have hy_eq : y.1 = x₀.1 :=
          h2.symm.trans ((Rosenberger.r2Phi₂_eq_self_iff_of_mem x₀.2).mpr rfl)
        exact hneq (Subtype.ext (hpi_x₀.symm.trans ((congrArg pi hy_eq).symm.trans hqy)))
      · right; left; rw [← hqy_sub]; exact congrArg piSub (Subtype.ext h1.symm)
      · right; right; rw [← hqy_sub]; exact congrArg piSub (Subtype.ext h2.symm)
    · rintro (rfl | rfl | rfl)
      · exact elepTree_adj.mpr ⟨hr_x₀ ▸ piSub_ne_of_r2Phi₁ x₀, x₀, w₁, hpi_x₀, rfl, Or.inl rfl⟩
      · exact elepTree_adj.mpr ⟨hr_x₁ ▸ piSub_ne_of_r2Phi₁ x₁, x₁, w₃, hpi_x₁, rfl, Or.inl rfl⟩
      · exact elepTree_adj.mpr
          ⟨hr_x₁ ▸ piSub_ne_of_r2Phi₂ (by decide), x₁, w₄, hpi_x₁, rfl, Or.inr rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hfin,
    Finset.card_insert_of_notMem (by simp [hne₁₃, hne₁₄]), Finset.card_pair hne₃₄]

/-- Every vertex `p` of `elepTree` other than the root `(2, 4)` has degree `4`. -/
theorem elepTree_degree_of_ne_root {p : {p : ℕ × ℕ // p ∈ mathcalT}} (hp : p.1 ≠ (2, 4)) :
    elepTree.degree p = 4 := by
  classical
  let x₀ : Rosenberger.r2Solutions := minFiber p
  let x₁ : Rosenberger.r2Solutions :=
    ⟨Rosenberger.r2Phi₃ x₀.1, Rosenberger.r2Phi₃_mem_r2Solutions_iff.mpr x₀.2⟩
  let w₁ : Rosenberger.r2Solutions :=
    ⟨Rosenberger.r2Phi₁ x₀.1, Rosenberger.r2Phi₁_mem_r2Solutions_iff.mpr x₀.2⟩
  let w₂ : Rosenberger.r2Solutions :=
    ⟨Rosenberger.r2Phi₂ x₀.1, Rosenberger.r2Phi₂_mem_r2Solutions_iff.mpr x₀.2⟩
  let w₃ : Rosenberger.r2Solutions :=
    ⟨Rosenberger.r2Phi₁ x₁.1, Rosenberger.r2Phi₁_mem_r2Solutions_iff.mpr x₁.2⟩
  let w₄ : Rosenberger.r2Solutions :=
    ⟨Rosenberger.r2Phi₂ x₁.1, Rosenberger.r2Phi₂_mem_r2Solutions_iff.mpr x₁.2⟩
  let q₁ := piSub w₁; let q₂ := piSub w₂; let q₃ := piSub w₃; let q₄ := piSub w₄
  have hpi_x₀ : pi x₀.1 = p.1 := pi_minFiber p
  have hpi_x₁ : pi x₁.1 = p.1 := (pi_phi₃ x₀.1).trans hpi_x₀
  have hx₀_ne_one : x₀.1 ≠ (1, 1, 1) := fun h ↦ hp (hpi_x₀.symm.trans (h ▸ pi_one_one_one))
  have hx₁_ne_one : x₁.1 ≠ (1, 1, 1) := fun h ↦ hp (hpi_x₁.symm.trans (h ▸ pi_one_one_one))
  have hne_x₀₁ : x₀ ≠ x₁ := (r2Graph_adj_r2Phi₃ x₀).ne
  have hw₁_off : w₁ ≠ x₁ :=
    fun h ↦ Rosenberger.r2Phi₁_ne_r2Phi₃_of_mem x₀.2 (congrArg Subtype.val h)
  have hw₂_off : w₂ ≠ x₁ :=
    fun h ↦ Rosenberger.r2Phi₂_ne_r2Phi₃_of_mem x₀.2 (congrArg Subtype.val h)
  have hw₃_off : w₃ ≠ x₀ := fun h ↦ Rosenberger.r2Phi₁_ne_r2Phi₃_of_mem x₁.2
    ((congrArg Subtype.val h).trans (Rosenberger.r2Phi₃_r2Phi₃ x₀.1).symm)
  have hw₄_off : w₄ ≠ x₀ := fun h ↦ Rosenberger.r2Phi₂_ne_r2Phi₃_of_mem x₁.2
    ((congrArg Subtype.val h).trans (Rosenberger.r2Phi₃_r2Phi₃ x₀.1).symm)
  have hne₁₂ : q₁ ≠ q₂ := piSub_ne_of_common_neighbor (r2Graph_adj_r2Phi₁ x₀)
    (r2Graph_adj_r2Phi₂ hx₀_ne_one)
    (fun h ↦ Rosenberger.r2Phi₁_ne_r2Phi₂_of_mem x₀.2 (congrArg Subtype.val h))
  have hne₃₄ : q₃ ≠ q₄ := piSub_ne_of_common_neighbor (r2Graph_adj_r2Phi₁ x₁)
    (r2Graph_adj_r2Phi₂ hx₁_ne_one)
    (fun h ↦ Rosenberger.r2Phi₁_ne_r2Phi₂_of_mem x₁.2 (congrArg Subtype.val h))
  have hne₁₃ : q₁ ≠ q₃ := piSub_ne_of_r2Graph_tree (r2Graph_adj_r2Phi₃ x₀) hne_x₀₁
    (r2Graph_adj_r2Phi₁ x₀) hw₁_off (r2Graph_adj_r2Phi₁ x₁) hw₃_off
  have hne₁₄ : q₁ ≠ q₄ := piSub_ne_of_r2Graph_tree (r2Graph_adj_r2Phi₃ x₀) hne_x₀₁
    (r2Graph_adj_r2Phi₁ x₀) hw₁_off (r2Graph_adj_r2Phi₂ hx₁_ne_one) hw₄_off
  have hne₂₃ : q₂ ≠ q₃ := piSub_ne_of_r2Graph_tree (r2Graph_adj_r2Phi₃ x₀) hne_x₀₁
    (r2Graph_adj_r2Phi₂ hx₀_ne_one) hw₂_off (r2Graph_adj_r2Phi₁ x₁) hw₃_off
  have hne₂₄ : q₂ ≠ q₄ := piSub_ne_of_r2Graph_tree (r2Graph_adj_r2Phi₃ x₀) hne_x₀₁
    (r2Graph_adj_r2Phi₂ hx₀_ne_one) hw₂_off (r2Graph_adj_r2Phi₂ hx₁_ne_one) hw₄_off
  have hp_x₀ : piSub x₀ = p := Subtype.ext hpi_x₀
  have hp_x₁ : piSub x₁ = p := Subtype.ext hpi_x₁
  have hfin : elepTree.neighborFinset p = {q₁, q₂, q₃, q₄} := by
    ext q; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hq
      obtain ⟨_, x, y, hpx, hqy, hphi⟩ := elepTree_adj.mp hq
      have hx_cases : x = x₀ ∨ x = x₁ :=
        ((pi_eq_pi_iff_of_mem_mathcalS x.2 x₀.2).mp (hpx.trans hpi_x₀.symm)).imp
          Subtype.ext Subtype.ext
      have hqy_sub : piSub y = q := Subtype.ext hqy
      rcases hx_cases with rfl | rfl <;> rcases hphi with h1 | h2
      · left; rw [← hqy_sub]; exact congrArg piSub (Subtype.ext h1.symm)
      · right; left; rw [← hqy_sub]; exact congrArg piSub (Subtype.ext h2.symm)
      · right; right; left; rw [← hqy_sub]; exact congrArg piSub (Subtype.ext h1.symm)
      · right; right; right; rw [← hqy_sub]; exact congrArg piSub (Subtype.ext h2.symm)
    · rintro (rfl | rfl | rfl | rfl)
      · exact elepTree_adj.mpr ⟨hp_x₀ ▸ piSub_ne_of_r2Phi₁ x₀, x₀, w₁, hpi_x₀, rfl, Or.inl rfl⟩
      · exact elepTree_adj.mpr
          ⟨hp_x₀ ▸ piSub_ne_of_r2Phi₂ hx₀_ne_one, x₀, w₂, hpi_x₀, rfl, Or.inr rfl⟩
      · exact elepTree_adj.mpr ⟨hp_x₁ ▸ piSub_ne_of_r2Phi₁ x₁, x₁, w₃, hpi_x₁, rfl, Or.inl rfl⟩
      · exact elepTree_adj.mpr
          ⟨hp_x₁ ▸ piSub_ne_of_r2Phi₂ hx₁_ne_one, x₁, w₄, hpi_x₁, rfl, Or.inr rfl⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hfin,
    Finset.card_insert_of_notMem (by simp [hne₁₂, hne₁₃, hne₁₄]),
    Finset.card_insert_of_notMem (by simp [hne₂₃, hne₂₄]), Finset.card_pair hne₃₄]

end ContractionTree

/-! ### Induced Maps $\varphi_1, \varphi_2, \psi_1, \psi_2$ and Erratum #1 -/

section InducedMaps

/-- Existence of the associated odd coprime parameter pair `(s, t)` for `p ∈ mathcalT`. -/
theorem exists_st_of_mem_mathcalT {p : ℕ × ℕ} (hp : p ∈ mathcalT) :
    ∃ st : ℕ × ℕ,
      0 < st.1 ∧ 0 < st.2 ∧ Odd st.1 ∧ Odd st.2 ∧ Nat.Coprime st.1 st.2 ∧
        (st.1 : ℤ) ^ 2 + 3 * (st.2 : ℤ) ^ 2 + 2 * ((p.1 / 2 : ℕ) : ℤ) ^ 2 =
          6 * (st.1 : ℤ) * (st.2 : ℤ) * ((p.1 / 2 : ℕ) : ℤ) ∧
        p.1 / 2 ≤ p.2 / 2 ∧
        ((p.2 / 2 : ℕ) : ℤ) = 3 * (st.1 : ℤ) * (st.2 : ℤ) - ((p.1 / 2 : ℕ) : ℤ) := by
  rcases p with ⟨a, b⟩
  obtain ⟨q, r, ha, hb, _, _, _, _, st, hst, _⟩ := existsUnique_st_of_mem_mathcalT hp
  have hq : a / 2 = q := by omega
  have hr : b / 2 = r := by omega
  dsimp only; rw [hq, hr]; exact ⟨st, hst⟩

/-- Canonical odd coprime parameter pair `(s, t)` associated to `p ∈ mathcalT`. -/
noncomputable def stOfMathcalT (p : ℕ × ℕ) (hp : p ∈ mathcalT) : ℕ × ℕ :=
  Classical.choose (exists_st_of_mem_mathcalT hp)

private lemma stOfMathcalT_spec {p : ℕ × ℕ} (hp : p ∈ mathcalT) :
    let st := stOfMathcalT p hp
    0 < st.1 ∧ 0 < st.2 ∧ Odd st.1 ∧ Odd st.2 ∧ Nat.Coprime st.1 st.2 ∧
      (st.1 : ℤ) ^ 2 + 3 * (st.2 : ℤ) ^ 2 + 2 * ((p.1 / 2 : ℕ) : ℤ) ^ 2 =
        6 * (st.1 : ℤ) * (st.2 : ℤ) * ((p.1 / 2 : ℕ) : ℤ) ∧
      p.1 / 2 ≤ p.2 / 2 ∧
      ((p.2 / 2 : ℕ) : ℤ) = 3 * (st.1 : ℤ) * (st.2 : ℤ) - ((p.1 / 2 : ℕ) : ℤ) :=
  Classical.choose_spec (exists_st_of_mem_mathcalT hp)

private lemma triple_fst_mem_mathcalS {a b : ℕ} (hp : (a, b) ∈ mathcalT) :
    let st := stOfMathcalT (a, b) hp
    ((st.1 : ℤ), (st.2 : ℤ), ((a / 2 : ℕ) : ℤ)) ∈ mathcalS := by
  obtain ⟨q, r, ha, hb, hq0, _, _, _, _⟩ := existsUnique_st_of_mem_mathcalT hp
  obtain ⟨hs0, ht0, _, _, hcop, heq, _, _⟩ := stOfMathcalT_spec hp
  exact Rosenberger.mem_r2Solutions_iff.mpr
    ⟨by positivity, by positivity, by dsimp only; omega,
      Int.isCoprime_iff_nat_coprime.mpr hcop, heq⟩

private lemma triple_snd_mem_mathcalS {a b : ℕ} (hp : (a, b) ∈ mathcalT) :
    let st := stOfMathcalT (a, b) hp
    ((st.1 : ℤ), (st.2 : ℤ), ((b / 2 : ℕ) : ℤ)) ∈ mathcalS := by
  dsimp only
  obtain ⟨_, _, hr⟩ := (stOfMathcalT_spec hp).2.2.2.2.2
  have h3 : phi₃ (((stOfMathcalT (a, b) hp).1 : ℤ), ((stOfMathcalT (a, b) hp).2 : ℤ),
      ((a / 2 : ℕ) : ℤ)) =
      (((stOfMathcalT (a, b) hp).1 : ℤ), ((stOfMathcalT (a, b) hp).2 : ℤ),
      ((b / 2 : ℕ) : ℤ)) := by
    rw [phi₃_apply, ← hr]
  rw [← h3]; exact phi₃_mem_mathcalS_iff.mpr (triple_fst_mem_mathcalS hp)

/-- Induced map $\varphi_1 : \mathbb{N}^2 \to \mathbb{N}^2$ defined in `\eqref{E:vp}` by
$\varphi_1(a, b) = \pi(\phi_1(s, t, a/2))$ on $\mathcal{T}$ and the identity outside $\mathcal{T}$.
-/
noncomputable def varphi₁ (p : ℕ × ℕ) : ℕ × ℕ := by
  classical
  exact if hp : p ∈ mathcalT then
    let st := stOfMathcalT p hp
    pi (phi₁ ((st.1 : ℤ), (st.2 : ℤ), ((p.1 / 2 : ℕ) : ℤ)))
  else p

/-- Induced map $\varphi_2 : \mathbb{N}^2 \to \mathbb{N}^2$ defined in `\eqref{E:vp}` by
$\varphi_2(a, b) = \pi(\phi_2(s, t, a/2))$ on $\mathcal{T}$ and the identity outside $\mathcal{T}$.
-/
noncomputable def varphi₂ (p : ℕ × ℕ) : ℕ × ℕ := by
  classical
  exact if hp : p ∈ mathcalT then
    let st := stOfMathcalT p hp
    pi (phi₂ ((st.1 : ℤ), (st.2 : ℤ), ((p.1 / 2 : ℕ) : ℤ)))
  else p

/-- Induced map $\psi_1 : \mathbb{N}^2 \to \mathbb{N}^2$ defined in `\eqref{E:vp}` by
$\psi_1(a, b) = \pi(\phi_1(s, t, b/2))$ on $\mathcal{T}$ and the identity outside $\mathcal{T}$.
-/
noncomputable def psi₁ (p : ℕ × ℕ) : ℕ × ℕ := by
  classical
  exact if hp : p ∈ mathcalT then
    let st := stOfMathcalT p hp
    pi (phi₁ ((st.1 : ℤ), (st.2 : ℤ), ((p.2 / 2 : ℕ) : ℤ)))
  else p

/-- Induced map $\psi_2 : \mathbb{N}^2 \to \mathbb{N}^2$ defined in `\eqref{E:vp}` by
$\psi_2(a, b) = \pi(\phi_2(s, t, b/2))$ on $\mathcal{T}$ and the identity outside $\mathcal{T}$.
-/
noncomputable def psi₂ (p : ℕ × ℕ) : ℕ × ℕ := by
  classical
  exact if hp : p ∈ mathcalT then
    let st := stOfMathcalT p hp
    pi (phi₂ ((st.1 : ℤ), (st.2 : ℤ), ((p.2 / 2 : ℕ) : ℤ)))
  else p

/-- `varphi₁` maps `mathcalT` into `mathcalT`. -/
theorem varphi₁_mem_mathcalT {p : ℕ × ℕ} (hp : p ∈ mathcalT) : varphi₁ p ∈ mathcalT := by
  rcases p with ⟨a, b⟩; simp only [varphi₁, dite_eq_left hp]
  exact pi_mem_mathcalT (phi₁_mem_mathcalS_iff.mpr (triple_fst_mem_mathcalS hp))

/-- `varphi₂` maps `mathcalT` into `mathcalT`. -/
theorem varphi₂_mem_mathcalT {p : ℕ × ℕ} (hp : p ∈ mathcalT) : varphi₂ p ∈ mathcalT := by
  rcases p with ⟨a, b⟩; simp only [varphi₂, dite_eq_left hp]
  exact pi_mem_mathcalT (phi₂_mem_mathcalS_iff.mpr (triple_fst_mem_mathcalS hp))

/-- `psi₁` maps `mathcalT` into `mathcalT`. -/
theorem psi₁_mem_mathcalT {p : ℕ × ℕ} (hp : p ∈ mathcalT) : psi₁ p ∈ mathcalT := by
  rcases p with ⟨a, b⟩; simp only [psi₁, dite_eq_left hp]
  exact pi_mem_mathcalT (phi₁_mem_mathcalS_iff.mpr (triple_snd_mem_mathcalS hp))

/-- `psi₂` maps `mathcalT` into `mathcalT`. -/
theorem psi₂_mem_mathcalT {p : ℕ × ℕ} (hp : p ∈ mathcalT) : psi₂ p ∈ mathcalT := by
  rcases p with ⟨a, b⟩; simp only [psi₂, dite_eq_left hp]
  exact pi_mem_mathcalT (phi₂_mem_mathcalS_iff.mpr (triple_snd_mem_mathcalS hp))

private lemma eq_stOfMathcalT {a b q r s t : ℕ} (hp : (a, b) ∈ mathcalT)
    (ha : a = 2 * q) (hb : b = 2 * r) (hs0 : 0 < s) (ht0 : 0 < t)
    (hsOdd : Odd s) (htOdd : Odd t) (hstCop : Nat.Coprime s t)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hqr : q ≤ r) (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    stOfMathcalT (a, b) hp = (s, t) := by
  obtain ⟨q', r', ha', hb', _, _, _, _, _, _, huniq⟩ := existsUnique_st_of_mem_mathcalT hp
  have hqq : q = q' := by omega
  have hrr : r = r' := by omega
  subst hqq hrr
  have hspec := stOfMathcalT_spec hp
  have hq : a / 2 = q := by omega
  have hr2 : b / 2 = r := by omega
  rw [hq, hr2] at hspec
  exact (huniq _ hspec).trans (huniq (s, t) ⟨hs0, ht0, hsOdd, htOdd, hstCop, heq, hqr, hr⟩).symm

/-- Projection formula `\eqref{E:vp}` for `varphi₁`. -/
theorem varphi₁_eq_pi_phi₁ {a b q r s t : ℕ} (hp : (a, b) ∈ mathcalT)
    (ha : a = 2 * q) (hb : b = 2 * r) (hs0 : 0 < s) (ht0 : 0 < t)
    (hsOdd : Odd s) (htOdd : Odd t) (hstCop : Nat.Coprime s t)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hqr : q ≤ r) (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    varphi₁ (a, b) = pi (phi₁ ((s : ℤ), (t : ℤ), (q : ℤ))) := by
  simp only [varphi₁, dite_eq_left hp]
  rw [eq_stOfMathcalT hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr hr, show a / 2 = q by omega]

/-- Projection formula `\eqref{E:vp}` for `varphi₂`. -/
theorem varphi₂_eq_pi_phi₂ {a b q r s t : ℕ} (hp : (a, b) ∈ mathcalT)
    (ha : a = 2 * q) (hb : b = 2 * r) (hs0 : 0 < s) (ht0 : 0 < t)
    (hsOdd : Odd s) (htOdd : Odd t) (hstCop : Nat.Coprime s t)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hqr : q ≤ r) (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    varphi₂ (a, b) = pi (phi₂ ((s : ℤ), (t : ℤ), (q : ℤ))) := by
  simp only [varphi₂, dite_eq_left hp]
  rw [eq_stOfMathcalT hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr hr, show a / 2 = q by omega]

/-- Projection formula `\eqref{E:vp}` for `psi₁`. -/
theorem psi₁_eq_pi_phi₁ {a b q r s t : ℕ} (hp : (a, b) ∈ mathcalT)
    (ha : a = 2 * q) (hb : b = 2 * r) (hs0 : 0 < s) (ht0 : 0 < t)
    (hsOdd : Odd s) (htOdd : Odd t) (hstCop : Nat.Coprime s t)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hqr : q ≤ r) (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    psi₁ (a, b) = pi (phi₁ ((s : ℤ), (t : ℤ), (r : ℤ))) := by
  simp only [psi₁, dite_eq_left hp]
  rw [eq_stOfMathcalT hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr hr, show b / 2 = r by omega]

/-- Projection formula `\eqref{E:vp}` for `psi₂`. -/
theorem psi₂_eq_pi_phi₂ {a b q r s t : ℕ} (hp : (a, b) ∈ mathcalT)
    (ha : a = 2 * q) (hb : b = 2 * r) (hs0 : 0 < s) (ht0 : 0 < t)
    (hsOdd : Odd s) (htOdd : Odd t) (hstCop : Nat.Coprime s t)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hqr : q ≤ r) (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    psi₂ (a, b) = pi (phi₂ ((s : ℤ), (t : ℤ), (r : ℤ))) := by
  simp only [psi₂, dite_eq_left hp]
  rw [eq_stOfMathcalT hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr hr, show b / 2 = r by omega]

private lemma pi_eq_min_max_of_mem_mathcalS {s' t' u' : ℤ} (hx : (s', t', u') ∈ mathcalS) :
    let u₁ := (2 * u').natAbs
    let u₂ := (2 * (3 * s' * t' - u')).natAbs
    pi (s', t', u') = (min u₁ u₂, max u₁ u₂) := by
  obtain ⟨_, _, hu', _, _⟩ := Rosenberger.mem_r2Solutions_iff.mp hx
  have hu3' := (Rosenberger.mem_r2Solutions_iff.mp (phi₃_mem_mathcalS_iff.mpr hx)).2.2.1
  rw [phi₃_apply] at hu3'; dsimp only at hu' hu3'
  have h1 : (2 * u').natAbs = 2 * u'.natAbs := by rw [Int.natAbs_mul]; rfl
  have h2 : (2 * (3 * s' * t' - u')).natAbs = 2 * (3 * s' * t' - u').natAbs := by
    rw [Int.natAbs_mul]; rfl
  rcases le_or_gt (2 * u') (3 * s' * t') with hle | hgt
  · rw [pi_eq_of_mem_mathcalS_le hx hle]
    have hleN : u'.natAbs ≤ (3 * s' * t' - u').natAbs := Int.ofNat_le.mp (by
      rw [Int.natAbs_of_nonneg hu'.le, Int.natAbs_of_nonneg hu3'.le]; linarith)
    dsimp only; rw [h1, h2, Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)]
  · rw [pi_eq_of_mem_mathcalS_gt hx hgt]
    have hleN : (3 * s' * t' - u').natAbs ≤ u'.natAbs := Int.ofNat_le.mp (by
      rw [Int.natAbs_of_nonneg hu3'.le, Int.natAbs_of_nonneg hu'.le]; linarith)
    dsimp only; rw [h1, h2, Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]

/-- Closed-form formula `\eqref{E:b'}` for `varphi₁ (a, b)` when `(a, b) ∈ mathcalT`. -/
theorem varphi₁_eq_min_max {a b : ℕ} (hp : (a, b) ∈ mathcalT) :
    let b' : ℕ :=
      ((3 * (a : ℤ) ^ 2 * b - sigma a b * a * (sqrtDisc a b : ℤ)) / 2 - 2 * a - b).natAbs
    varphi₁ (a, b) = (min a b', max a b') := by
  obtain ⟨q, r, ha, hb, hq0, hqr, _, _, ⟨s, t⟩, ⟨hs0, ht0, hsOdd, htOdd, hstCop, heq, _, hr⟩, _⟩ :=
    existsUnique_st_of_mem_mathcalT hp
  dsimp only at hs0 ht0 hsOdd htOdd hstCop heq hr
  rw [varphi₁_eq_pi_phi₁ hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr.le hr, phi₁_apply]
  have hx : ((s : ℤ), (t : ℤ), (q : ℤ)) ∈ mathcalS :=
    Rosenberger.mem_r2Solutions_iff.mpr
      ⟨by positivity, by positivity, by positivity, Int.isCoprime_iff_nat_coprime.mpr hstCop, heq⟩
  have hphi_mem := phi₁_mem_mathcalS_iff.mpr hx; rw [phi₁_apply] at hphi_mem
  have hmin_max := pi_eq_min_max_of_mem_mathcalS hphi_mem; dsimp only at hmin_max
  have hu₁ : (2 * (q : ℤ)).natAbs = a := by rw [Int.natAbs_mul]; norm_num; omega
  have h36t2 := thirtySix_mul_t_sq_eq hp ha hb heq hr
  have haddZ : (a : ℤ) + (b : ℤ) = 6 * (s : ℤ) * (t : ℤ) := by
    exact_mod_cast ab_add_eq_of_mem_mathcalT ha hb hr
  have haZ : (a : ℤ) = 2 * (q : ℤ) := by exact_mod_cast ha
  have hu₂_eq : 2 * (3 * (6 * (t : ℤ) * (q : ℤ) - (s : ℤ)) * (t : ℤ) - (q : ℤ)) =
      (3 * (a : ℤ) ^ 2 * b - sigma a b * a * (sqrtDisc a b : ℤ)) / 2 - 2 * a - b := by
    have hnum : 3 * (a : ℤ) ^ 2 * b - sigma a b * a * (sqrtDisc a b : ℤ) =
        2 * (18 * (a : ℤ) * (t : ℤ) ^ 2) := by
      calc 3 * (a : ℤ) ^ 2 * b - sigma a b * a * (sqrtDisc a b : ℤ)
        _ = (a : ℤ) * (3 * (a : ℤ) * b - sigma a b * (sqrtDisc a b : ℤ)) := by ring
        _ = (a : ℤ) * (36 * (t : ℤ) ^ 2) := by rw [← h36t2]
        _ = 2 * (18 * (a : ℤ) * (t : ℤ) ^ 2) := by ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by decide)]
    linear_combination -18 * (t : ℤ) ^ 2 * haZ + haddZ + haZ
  dsimp only; rw [hmin_max, hu₁, hu₂_eq]

/-- Closed-form formula `\eqref{E:b''}` for `varphi₂ (a, b)` when `(a, b) ∈ mathcalT`. -/
theorem varphi₂_eq_min_max {a b : ℕ} (hp : (a, b) ∈ mathcalT) :
    let b'' : ℕ :=
      ((3 * (a : ℤ) ^ 2 * b + sigma a b * a * (sqrtDisc a b : ℤ)) / 2 - 2 * a - b).natAbs
    varphi₂ (a, b) = (min a b'', max a b'') := by
  obtain ⟨q, r, ha, hb, hq0, hqr, _, _, ⟨s, t⟩, ⟨hs0, ht0, hsOdd, htOdd, hstCop, heq, _, hr⟩, _⟩ :=
    existsUnique_st_of_mem_mathcalT hp
  dsimp only at hs0 ht0 hsOdd htOdd hstCop heq hr
  rw [varphi₂_eq_pi_phi₂ hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr.le hr, phi₂_apply]
  have hx : ((s : ℤ), (t : ℤ), (q : ℤ)) ∈ mathcalS :=
    Rosenberger.mem_r2Solutions_iff.mpr
      ⟨by positivity, by positivity, by positivity, Int.isCoprime_iff_nat_coprime.mpr hstCop, heq⟩
  have hphi_mem := phi₂_mem_mathcalS_iff.mpr hx; rw [phi₂_apply] at hphi_mem
  have hmin_max := pi_eq_min_max_of_mem_mathcalS hphi_mem; dsimp only at hmin_max
  have hu₁ : (2 * (q : ℤ)).natAbs = a := by rw [Int.natAbs_mul]; norm_num; omega
  have h12s2 := twelve_mul_s_sq_eq hp ha hb heq hr
  have haddZ : (a : ℤ) + (b : ℤ) = 6 * (s : ℤ) * (t : ℤ) := by
    exact_mod_cast ab_add_eq_of_mem_mathcalT ha hb hr
  have haZ : (a : ℤ) = 2 * (q : ℤ) := by exact_mod_cast ha
  have hu₂_eq : 2 * (3 * (s : ℤ) * (2 * (s : ℤ) * (q : ℤ) - (t : ℤ)) - (q : ℤ)) =
      (3 * (a : ℤ) ^ 2 * b + sigma a b * a * (sqrtDisc a b : ℤ)) / 2 - 2 * a - b := by
    have hnum : 3 * (a : ℤ) ^ 2 * b + sigma a b * a * (sqrtDisc a b : ℤ) =
        2 * (6 * (a : ℤ) * (s : ℤ) ^ 2) := by
      calc 3 * (a : ℤ) ^ 2 * b + sigma a b * a * (sqrtDisc a b : ℤ)
        _ = (a : ℤ) * (3 * (a : ℤ) * b + sigma a b * (sqrtDisc a b : ℤ)) := by ring
        _ = (a : ℤ) * (12 * (s : ℤ) ^ 2) := by rw [← h12s2]
        _ = 2 * (6 * (a : ℤ) * (s : ℤ) ^ 2) := by ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by decide)]
    linear_combination -6 * (s : ℤ) ^ 2 * haZ + haddZ + haZ
  dsimp only; rw [hmin_max, hu₁, hu₂_eq]

/-- Sharp repaired closed-form formula for `psi₁ (a, b)` when `(a, b) ∈ mathcalT` (with
`- sigma a b` in place of `+ sigma a b` in line 584 of `arXiv:2401.08827v1`). -/
theorem psi₁_eq_min_max {a b : ℕ} (hp : (a, b) ∈ mathcalT) :
    let a' : ℕ :=
      ((3 * (a : ℤ) * b ^ 2 - sigma a b * b * (sqrtDisc a b : ℤ)) / 2 - a - 2 * b).natAbs
    psi₁ (a, b) = (min a' b, max a' b) := by
  obtain ⟨q, r, ha, hb, hq0, hqr, _, _, ⟨s, t⟩, ⟨hs0, ht0, hsOdd, htOdd, hstCop, heq, _, hr⟩, _⟩ :=
    existsUnique_st_of_mem_mathcalT hp
  dsimp only at hs0 ht0 hsOdd htOdd hstCop heq hr
  rw [psi₁_eq_pi_phi₁ hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr.le hr, phi₁_apply]
  have hx : ((s : ℤ), (t : ℤ), (q : ℤ)) ∈ mathcalS :=
    Rosenberger.mem_r2Solutions_iff.mpr
      ⟨by positivity, by positivity, by positivity, Int.isCoprime_iff_nat_coprime.mpr hstCop, heq⟩
  have hxr : ((s : ℤ), (t : ℤ), (r : ℤ)) ∈ mathcalS := by
    have : phi₃ ((s : ℤ), (t : ℤ), (q : ℤ)) = ((s : ℤ), (t : ℤ), (r : ℤ)) := by
      rw [phi₃_apply, ← hr]
    rw [← this]; exact phi₃_mem_mathcalS_iff.mpr hx
  have hphi_mem := phi₁_mem_mathcalS_iff.mpr hxr; rw [phi₁_apply] at hphi_mem
  have hmin_max := pi_eq_min_max_of_mem_mathcalS hphi_mem; dsimp only at hmin_max
  have hu₁ : (2 * (r : ℤ)).natAbs = b := by rw [Int.natAbs_mul]; norm_num; omega
  have h36t2 := thirtySix_mul_t_sq_eq hp ha hb heq hr
  have haddZ : (a : ℤ) + (b : ℤ) = 6 * (s : ℤ) * (t : ℤ) := by
    exact_mod_cast ab_add_eq_of_mem_mathcalT ha hb hr
  have hbZ : (b : ℤ) = 2 * (r : ℤ) := by exact_mod_cast hb
  have hu₂_eq : 2 * (3 * (6 * (t : ℤ) * (r : ℤ) - (s : ℤ)) * (t : ℤ) - (r : ℤ)) =
      (3 * (a : ℤ) * b ^ 2 - sigma a b * b * (sqrtDisc a b : ℤ)) / 2 - a - 2 * b := by
    have hnum : 3 * (a : ℤ) * b ^ 2 - sigma a b * b * (sqrtDisc a b : ℤ) =
        2 * (18 * (b : ℤ) * (t : ℤ) ^ 2) := by
      calc 3 * (a : ℤ) * b ^ 2 - sigma a b * b * (sqrtDisc a b : ℤ)
        _ = (b : ℤ) * (3 * (a : ℤ) * b - sigma a b * (sqrtDisc a b : ℤ)) := by ring
        _ = (b : ℤ) * (36 * (t : ℤ) ^ 2) := by rw [← h36t2]
        _ = 2 * (18 * (b : ℤ) * (t : ℤ) ^ 2) := by ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by decide)]
    linear_combination -18 * (t : ℤ) ^ 2 * hbZ + haddZ + hbZ
  dsimp only; rw [hmin_max, hu₁, hu₂_eq, Nat.min_comm, Nat.max_comm]

/-- Sharp repaired closed-form formula for `psi₂ (a, b)` when `(a, b) ∈ mathcalT` (with
`+ sigma a b` in place of `- sigma a b` in line 585 of `arXiv:2401.08827v1`). -/
theorem psi₂_eq_min_max {a b : ℕ} (hp : (a, b) ∈ mathcalT) :
    let a'' : ℕ :=
      ((3 * (a : ℤ) * b ^ 2 + sigma a b * b * (sqrtDisc a b : ℤ)) / 2 - a - 2 * b).natAbs
    psi₂ (a, b) = (min a'' b, max a'' b) := by
  obtain ⟨q, r, ha, hb, hq0, hqr, _, _, ⟨s, t⟩, ⟨hs0, ht0, hsOdd, htOdd, hstCop, heq, _, hr⟩, _⟩ :=
    existsUnique_st_of_mem_mathcalT hp
  dsimp only at hs0 ht0 hsOdd htOdd hstCop heq hr
  rw [psi₂_eq_pi_phi₂ hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr.le hr, phi₂_apply]
  have hx : ((s : ℤ), (t : ℤ), (q : ℤ)) ∈ mathcalS :=
    Rosenberger.mem_r2Solutions_iff.mpr
      ⟨by positivity, by positivity, by positivity, Int.isCoprime_iff_nat_coprime.mpr hstCop, heq⟩
  have hxr : ((s : ℤ), (t : ℤ), (r : ℤ)) ∈ mathcalS := by
    have : phi₃ ((s : ℤ), (t : ℤ), (q : ℤ)) = ((s : ℤ), (t : ℤ), (r : ℤ)) := by
      rw [phi₃_apply, ← hr]
    rw [← this]; exact phi₃_mem_mathcalS_iff.mpr hx
  have hphi_mem := phi₂_mem_mathcalS_iff.mpr hxr; rw [phi₂_apply] at hphi_mem
  have hmin_max := pi_eq_min_max_of_mem_mathcalS hphi_mem; dsimp only at hmin_max
  have hu₁ : (2 * (r : ℤ)).natAbs = b := by rw [Int.natAbs_mul]; norm_num; omega
  have h12s2 := twelve_mul_s_sq_eq hp ha hb heq hr
  have haddZ : (a : ℤ) + (b : ℤ) = 6 * (s : ℤ) * (t : ℤ) := by
    exact_mod_cast ab_add_eq_of_mem_mathcalT ha hb hr
  have hbZ : (b : ℤ) = 2 * (r : ℤ) := by exact_mod_cast hb
  have hu₂_eq : 2 * (3 * (s : ℤ) * (2 * (s : ℤ) * (r : ℤ) - (t : ℤ)) - (r : ℤ)) =
      (3 * (a : ℤ) * b ^ 2 + sigma a b * b * (sqrtDisc a b : ℤ)) / 2 - a - 2 * b := by
    have hnum : 3 * (a : ℤ) * b ^ 2 + sigma a b * b * (sqrtDisc a b : ℤ) =
        2 * (6 * (b : ℤ) * (s : ℤ) ^ 2) := by
      calc 3 * (a : ℤ) * b ^ 2 + sigma a b * b * (sqrtDisc a b : ℤ)
        _ = (b : ℤ) * (3 * (a : ℤ) * b + sigma a b * (sqrtDisc a b : ℤ)) := by ring
        _ = (b : ℤ) * (12 * (s : ℤ) ^ 2) := by rw [← h12s2]
        _ = 2 * (6 * (b : ℤ) * (s : ℤ) ^ 2) := by ring
    rw [hnum, Int.mul_ediv_cancel_left _ (by decide)]
    linear_combination -6 * (s : ℤ) ^ 2 * hbZ + haddZ + hbZ
  dsimp only; rw [hmin_max, hu₁, hu₂_eq, Nat.min_comm, Nat.max_comm]

/-- Membership witness `(4, 14) ∈ mathcalT`. -/
theorem four_fourteen_mem_mathcalT : (4, 14) ∈ mathcalT := by
  rw [mem_mathcalT_iff]; exact ⟨by norm_num, by norm_num, ⟨156, by norm_num⟩⟩

/-- Non-injectivity witness on line 591 of `main.tex`:
`varphi₂ (2, 4) = (2, 4) = varphi₂ (4, 14)`. -/
theorem varphi₂_two_four_eq_varphi₂_four_fourteen :
    varphi₂ (2, 4) = (2, 4) ∧ varphi₂ (4, 14) = (2, 4) := by
  constructor
  · rw [varphi₂_eq_pi_phi₂ two_four_mem_mathcalT (q := 1) (r := 2) (s := 1) (t := 1)
      rfl rfl (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num),
      phi₂_eq_r2Phi₂]
    exact (congrArg pi ((Rosenberger.r2Phi₂_eq_self_iff_of_mem one_mem_mathcalS).mpr rfl)).trans
      pi_one_one_one
  · rw [varphi₂_eq_pi_phi₂ four_fourteen_mem_mathcalT (q := 2) (r := 7) (s := 1) (t := 3)
      rfl rfl (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)]
    have hphi : phi₂ (((1 : ℕ) : ℤ), ((3 : ℕ) : ℤ), ((2 : ℕ) : ℤ)) =
        phi₃ ((1 : ℤ), (1 : ℤ), (1 : ℤ)) := by decide
    rw [hphi, pi_phi₃, pi_one_one_one]

/-- **Erratum #1 witness (`arXiv:2401.08827v1`, Section 5, lines 584–585).** At
`(a, b) = (4, 14) ∈ mathcalT`, `psi₁ (4, 14) = (14, 2236) ∈ mathcalT` and
`psi₂ (4, 14) = (14, 52) ∈ mathcalT`, whereas the literal sign-swapped expressions on lines
584–585 evaluate to `(14, 52) ≠ psi₁ (4, 14)` and `(14, 2236) ≠ psi₂ (4, 14)`. -/
theorem erratum1_psi_formula_discrepancy :
    let a'Lit :=
      ((3 * (4 : ℤ) * 14 ^ 2 + sigma 4 14 * 14 * (sqrtDisc 4 14 : ℤ)) / 2 - 4 - 2 * 14).natAbs
    let a''Lit :=
      ((3 * (4 : ℤ) * 14 ^ 2 - sigma 4 14 * 14 * (sqrtDisc 4 14 : ℤ)) / 2 - 4 - 2 * 14).natAbs
    (4, 14) ∈ mathcalT ∧
      psi₁ (4, 14) = (14, 2236) ∧ (14, 2236) ∈ mathcalT ∧
      psi₂ (4, 14) = (14, 52) ∧ (14, 52) ∈ mathcalT ∧
      (min a'Lit 14, max a'Lit 14) = (14, 52) ∧
      (min a'Lit 14, max a'Lit 14) ≠ psi₁ (4, 14) ∧
      (min a''Lit 14, max a''Lit 14) = (14, 2236) ∧
      (min a''Lit 14, max a''Lit 14) ≠ psi₂ (4, 14) := by
  intro a'Lit a''Lit
  have hd : discriminant 4 14 = 156 * 156 := by rw [discriminant_def]; norm_num
  have hsd : sqrtDisc 4 14 = 156 := by rw [sqrtDisc_def, hd, Int.sqrt_eq]; rfl
  have hsig : sigma 4 14 = -1 := by rw [sigma_def, hsd]; norm_num
  have hpsi₁ : psi₁ (4, 14) = (14, 2236) := by
    rw [psi₁_eq_min_max four_fourteen_mem_mathcalT, hsig, hsd]; norm_num
  have hpsi₂ : psi₂ (4, 14) = (14, 52) := by
    rw [psi₂_eq_min_max four_fourteen_mem_mathcalT, hsig, hsd]; norm_num
  have ha' : a'Lit = 52 := by dsimp only [a'Lit]; rw [hsig, hsd]; norm_num
  have ha'' : a''Lit = 2236 := by dsimp only [a''Lit]; rw [hsig, hsd]; norm_num
  refine ⟨four_fourteen_mem_mathcalT, hpsi₁,
    hpsi₁ ▸ psi₁_mem_mathcalT four_fourteen_mem_mathcalT, hpsi₂,
    hpsi₂ ▸ psi₂_mem_mathcalT four_fourteen_mem_mathcalT, ?_, ?_, ?_, ?_⟩
  · rw [ha']; norm_num
  · rw [ha', hpsi₁]; norm_num
  · rw [ha'']; norm_num
  · rw [ha'', hpsi₂]; norm_num

end InducedMaps

/-! ### Matrix Involutions $\phi_{1,u}, \phi_{2,u}$ on $\Sigma$ and Figure `\label{F:tree}` -/

section MatrixInvolutions

/-- The parameter set $\Sigma = \{(s, t) \in \mathbb{N}^2 : s, t \text{ odd and coprime}\}$
from Section 5 (line 602). -/
def Sigma : Set (ℕ × ℕ) := {p | Odd p.1 ∧ Odd p.2 ∧ Nat.Coprime p.1 p.2}

/-- Definitional unfolding of `Sigma`. -/
theorem Sigma_def : Sigma = {p : ℕ × ℕ | Odd p.1 ∧ Odd p.2 ∧ Nat.Coprime p.1 p.2} := rfl

/-- Membership characterization for `Sigma`. -/
@[grind =] theorem mem_Sigma_iff {p : ℕ × ℕ} :
    p ∈ Sigma ↔ Odd p.1 ∧ Odd p.2 ∧ Nat.Coprime p.1 p.2 := Iff.rfl

/-- Matrix form $\phi_{1,u} = \begin{pmatrix} -1 & 3u \\ 0 & 1 \end{pmatrix}$ from
`\eqref{E:phimatrices}`. -/
def phi₁Mat (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1 | 0, 1 => 3 * u | 1, 0 => 0 | 1, 1 => 1

/-- Matrix form $\phi_{2,u} = \begin{pmatrix} 1 & 0 \\ u & -1 \end{pmatrix}$ from
`\eqref{E:phimatrices}`. -/
def phi₂Mat (u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => u | 1, 1 => -1

/-- `phi₁Mat u` is an involution in `Matrix (Fin 2) (Fin 2) ℤ`. -/
@[simp] theorem phi₁Mat_mul_self (u : ℤ) : phi₁Mat u * phi₁Mat u = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phi₁Mat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `phi₂Mat u` is an involution in `Matrix (Fin 2) (Fin 2) ℤ`. -/
@[simp] theorem phi₂Mat_mul_self (u : ℤ) : phi₂Mat u * phi₂Mat u = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phi₂Mat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Linear involution $\phi_{1,u}(s, t) = (3ut - s, t)$ on `ℤ × ℤ`. -/
def phi₁Lin (u : ℤ) (st : ℤ × ℤ) : ℤ × ℤ := (3 * u * st.2 - st.1, st.2)

/-- Linear involution $\phi_{2,u}(s, t) = (s, us - t)$ on `ℤ × ℤ`. -/
def phi₂Lin (u : ℤ) (st : ℤ × ℤ) : ℤ × ℤ := (st.1, u * st.1 - st.2)

/-- `phi₁Lin u` agrees with left multiplication by `phi₁Mat u`. -/
theorem phi₁Mat_mulVec (u s t : ℤ) :
    (phi₁Mat u).mulVec ![s, t] = ![(phi₁Lin u (s, t)).1, (phi₁Lin u (s, t)).2] := by
  ext i; fin_cases i <;>
    simp [phi₁Mat, phi₁Lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- `phi₂Lin u` agrees with left multiplication by `phi₂Mat u`. -/
theorem phi₂Mat_mulVec (u s t : ℤ) :
    (phi₂Mat u).mulVec ![s, t] = ![(phi₂Lin u (s, t)).1, (phi₂Lin u (s, t)).2] := by
  ext i; fin_cases i <;>
    simp [phi₂Mat, phi₂Lin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- `phi₁Lin u` is involutive on `ℤ × ℤ`. -/
@[simp, grind =] theorem phi₁Lin_phi₁Lin (u : ℤ) (st : ℤ × ℤ) : phi₁Lin u (phi₁Lin u st) = st :=
  Prod.ext (by simp [phi₁Lin]) rfl

/-- `phi₂Lin u` is involutive on `ℤ × ℤ`. -/
@[simp, grind =] theorem phi₂Lin_phi₂Lin (u : ℤ) (st : ℤ × ℤ) : phi₂Lin u (phi₂Lin u st) = st :=
  Prod.ext rfl (by simp [phi₂Lin])

/-- For `(s, t) ∈ Sigma` and `q : ℕ`, `phi₁Lin (2 * q) (s, t)` projects into `Sigma` whenever its
first coordinate is positive. -/
theorem phi₁Lin_mem_Sigma {s t q : ℕ} (hst : (s, t) ∈ Sigma)
    (hpos : 0 < 3 * (2 * (q : ℤ)) * (t : ℤ) - (s : ℤ)) :
    ((3 * (2 * (q : ℤ)) * (t : ℤ) - (s : ℤ)).natAbs, t) ∈ Sigma := by
  obtain ⟨hsOdd, htOdd, hcop⟩ := mem_Sigma_iff.mp hst
  refine mem_Sigma_iff.mpr ⟨?_, htOdd, ?_⟩
  · obtain ⟨k, hk⟩ := hsOdd
    have hZ : 3 * (2 * (q : ℤ)) * (t : ℤ) - (s : ℤ) =
        2 * (3 * (q : ℤ) * (t : ℤ) - (k : ℤ) - 1) + 1 := by
      have : (s : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      linarith
    obtain ⟨m, hm⟩ :=
      Int.eq_ofNat_of_zero_le (by linarith : 0 ≤ 3 * (q : ℤ) * (t : ℤ) - (k : ℤ) - 1)
    refine ⟨m, Int.ofNat_inj.mp ?_⟩
    rw [Int.natAbs_of_nonneg hpos.le]; push_cast; linarith
  · dsimp only
    have hcopZ : IsCoprime (s : ℤ) (t : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using (hcop : Nat.Coprime s t))
    obtain ⟨u, v, huv⟩ := hcopZ
    exact (Int.isCoprime_iff_nat_coprime (a := 3 * (2 * (q : ℤ)) * (t : ℤ) - (s : ℤ))
      (b := (t : ℤ))).mp ⟨-u, v + 6 * u * (q : ℤ), by linear_combination huv⟩

/-- For `(s, t) ∈ Sigma` and `q : ℕ`, `phi₂Lin (2 * q) (s, t)` projects into `Sigma` whenever its
second coordinate is positive. -/
theorem phi₂Lin_mem_Sigma {s t q : ℕ} (hst : (s, t) ∈ Sigma)
    (hpos : 0 < (2 * (q : ℤ)) * (s : ℤ) - (t : ℤ)) :
    (s, ((2 * (q : ℤ)) * (s : ℤ) - (t : ℤ)).natAbs) ∈ Sigma := by
  obtain ⟨hsOdd, htOdd, hcop⟩ := mem_Sigma_iff.mp hst
  refine mem_Sigma_iff.mpr ⟨hsOdd, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := htOdd
    have hZ : (2 * (q : ℤ)) * (s : ℤ) - (t : ℤ) =
        2 * ((q : ℤ) * (s : ℤ) - (k : ℤ) - 1) + 1 := by
      have : (t : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast hk
      linarith
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by linarith : 0 ≤ (q : ℤ) * (s : ℤ) - (k : ℤ) - 1)
    refine ⟨m, Int.ofNat_inj.mp ?_⟩
    rw [Int.natAbs_of_nonneg hpos.le]; push_cast; linarith
  · dsimp only
    have hcopZ : IsCoprime (s : ℤ) (t : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using (hcop : Nat.Coprime s t))
    obtain ⟨u, v, huv⟩ := hcopZ
    exact (Int.isCoprime_iff_nat_coprime (a := (s : ℤ))
      (b := (2 * (q : ℤ)) * (s : ℤ) - (t : ℤ))).mp
      ⟨u + 2 * v * (q : ℤ), -v, by linear_combination huv⟩

/-- Compatibility between `phi₁Lin`, `phi₂Lin` and `varphi₁, varphi₂, psi₁, psi₂` (`\eqref{E:vp}`
and `\eqref{E:phimatrices}`). -/
theorem varphi_psi_eq_pi_phiLin {a b q r s t : ℕ} (hp : (a, b) ∈ mathcalT)
    (ha : a = 2 * q) (hb : b = 2 * r) (hs0 : 0 < s) (ht0 : 0 < t)
    (hsOdd : Odd s) (htOdd : Odd t) (hstCop : Nat.Coprime s t)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hqr : q ≤ r) (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    varphi₁ (a, b) = pi ((phi₁Lin a (s, t)).1, (phi₁Lin a (s, t)).2, q) ∧
      varphi₂ (a, b) = pi ((phi₂Lin a (s, t)).1, (phi₂Lin a (s, t)).2, q) ∧
      psi₁ (a, b) = pi ((phi₁Lin b (s, t)).1, (phi₁Lin b (s, t)).2, r) ∧
      psi₂ (a, b) = pi ((phi₂Lin b (s, t)).1, (phi₂Lin b (s, t)).2, r) := by
  have haZ : (a : ℤ) = 2 * (q : ℤ) := by exact_mod_cast ha
  have hbZ : (b : ℤ) = 2 * (r : ℤ) := by exact_mod_cast hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [varphi₁_eq_pi_phi₁ hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr hr, phi₁_apply, phi₁Lin, haZ]
    exact congrArg pi (Prod.ext (by ring) (Prod.ext rfl rfl))
  · rw [varphi₂_eq_pi_phi₂ hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr hr, phi₂_apply, phi₂Lin, haZ]
    exact congrArg pi (Prod.ext rfl (Prod.ext (by ring) rfl))
  · rw [psi₁_eq_pi_phi₁ hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr hr, phi₁_apply, phi₁Lin, hbZ]
    exact congrArg pi (Prod.ext (by ring) (Prod.ext rfl rfl))
  · rw [psi₂_eq_pi_phi₂ hp ha hb hs0 ht0 hsOdd htOdd hstCop heq hqr hr, phi₂_apply, phi₂Lin, hbZ]
    exact congrArg pi (Prod.ext rfl (Prod.ext (by ring) rfl))

private lemma sol_mem {s t u : ℤ} (hs : 0 < s := by norm_num) (ht : 0 < t := by norm_num)
    (hu : 0 < u := by norm_num) (hcop : IsCoprime s t := by decide)
    (hsurf : s ^ 2 + 3 * t ^ 2 + 2 * u ^ 2 = 6 * s * t * u := by norm_num) :
    (s, t, u) ∈ mathcalS :=
  Rosenberger.mem_r2Solutions_iff.mpr ⟨hs, ht, hu, hcop,
    Rosenberger.mem_r2Surface_iff.mpr hsurf⟩

private lemma pi_of_le {s t u : ℤ} (hx : (s, t, u) ∈ mathcalS) (a b : ℕ)
    (hle : 2 * u ≤ 3 * s * t := by norm_num)
    (ha : 2 * u.natAbs = a := by norm_num) (hb : 2 * (3 * s * t - u).natAbs = b := by norm_num) :
    pi (s, t, u) = (a, b) := by rw [pi_eq_of_mem_mathcalS_le hx hle, ha, hb]

private lemma pi_of_gt {s t u : ℤ} (hx : (s, t, u) ∈ mathcalS) (a b : ℕ)
    (hgt : 3 * s * t < 2 * u := by norm_num)
    (ha : 2 * (3 * s * t - u).natAbs = a := by norm_num) (hb : 2 * u.natAbs = b := by norm_num) :
    pi (s, t, u) = (a, b) := by rw [pi_eq_of_mem_mathcalS_gt hx hgt, ha, hb]

private lemma fig_step₁ {s t u : ℤ} {a₁ b₁ a₂ b₂ : ℕ}
    (hx : (s, t, u) ∈ mathcalS) (hpi₁ : pi (s, t, u) = (a₁, b₁)) (s' t' u' : ℤ)
    (hpi₂ : (s', t', u') ∈ mathcalS → pi (s', t', u') = (a₂, b₂))
    (hphi : phi₁ (s, t, u) = (s', t', u') := by decide)
    (hmat : (phi₁Mat (2 * u)).mulVec ![s, t] = ![s', t'] := by decide)
    (hne : (a₁, b₁) ≠ (a₂, b₂) := by decide) :
    (a₁, b₁) ∈ mathcalT ∧ (a₂, b₂) ∈ mathcalT ∧
      (phi₁Mat (2 * u)).mulVec ![s, t] = ![s', t'] ∧
      elepTree.Adj ⟨(a₁, b₁), hpi₁ ▸ pi_mem_mathcalT hx⟩
        ⟨(a₂, b₂), (hpi₂ (hphi ▸ phi₁_mem_mathcalS_iff.mpr hx)) ▸
          pi_mem_mathcalT (hphi ▸ phi₁_mem_mathcalS_iff.mpr hx)⟩ :=
  ⟨hpi₁ ▸ pi_mem_mathcalT hx,
    (hpi₂ (hphi ▸ phi₁_mem_mathcalS_iff.mpr hx)) ▸
      pi_mem_mathcalT (hphi ▸ phi₁_mem_mathcalS_iff.mpr hx),
    hmat, elepTree_adj.mpr ⟨Subtype.coe_ne_coe.mp hne, ⟨(s, t, u), hx⟩,
      ⟨(s', t', u'), hphi ▸ phi₁_mem_mathcalS_iff.mpr hx⟩, hpi₁,
      hpi₂ (hphi ▸ phi₁_mem_mathcalS_iff.mpr hx), Or.inl hphi⟩⟩

private lemma fig_step₂ {s t u : ℤ} {a₁ b₁ a₂ b₂ : ℕ}
    (hx : (s, t, u) ∈ mathcalS) (hpi₁ : pi (s, t, u) = (a₁, b₁)) (s' t' u' : ℤ)
    (hpi₂ : (s', t', u') ∈ mathcalS → pi (s', t', u') = (a₂, b₂))
    (hphi : phi₂ (s, t, u) = (s', t', u') := by decide)
    (hmat : (phi₂Mat (2 * u)).mulVec ![s, t] = ![s', t'] := by decide)
    (hne : (a₁, b₁) ≠ (a₂, b₂) := by decide) :
    (a₁, b₁) ∈ mathcalT ∧ (a₂, b₂) ∈ mathcalT ∧
      (phi₂Mat (2 * u)).mulVec ![s, t] = ![s', t'] ∧
      elepTree.Adj ⟨(a₁, b₁), hpi₁ ▸ pi_mem_mathcalT hx⟩
        ⟨(a₂, b₂), (hpi₂ (hphi ▸ phi₂_mem_mathcalS_iff.mpr hx)) ▸
          pi_mem_mathcalT (hphi ▸ phi₂_mem_mathcalS_iff.mpr hx)⟩ :=
  ⟨hpi₁ ▸ pi_mem_mathcalT hx,
    (hpi₂ (hphi ▸ phi₂_mem_mathcalS_iff.mpr hx)) ▸
      pi_mem_mathcalT (hphi ▸ phi₂_mem_mathcalS_iff.mpr hx),
    hmat, elepTree_adj.mpr ⟨Subtype.coe_ne_coe.mp hne, ⟨(s, t, u), hx⟩,
      ⟨(s', t', u'), hphi ▸ phi₂_mem_mathcalS_iff.mpr hx⟩, hpi₁,
      hpi₂ (hphi ▸ phi₂_mem_mathcalS_iff.mpr hx), Or.inr hphi⟩⟩

/-- **Figure `\label{F:tree}` verification.** Verifies all 16 vertices in `mathcalT`, all 15
matrix transitions `phi₁Mat` / `phi₂Mat`, and all 15 edges in `elepTree` shown in Figure
`\label{F:tree}`. -/
theorem figure_tree_branches :
    (2, 4) ∈ mathcalT ∧ (2, 28) ∈ mathcalT ∧ (2, 268) ∈ mathcalT ∧
    (2, 2644) ∈ mathcalT ∧ (2, 26164) ∈ mathcalT ∧ (2, 258988) ∈ mathcalT ∧
    (4, 62) ∈ mathcalT ∧ (62, 988) ∈ mathcalT ∧ (988, 15746) ∈ mathcalT ∧
    (4, 14) ∈ mathcalT ∧ (14, 52) ∈ mathcalT ∧ (52, 194) ∈ mathcalT ∧
    (28, 446) ∈ mathcalT ∧ (28, 4142) ∈ mathcalT ∧
    (268, 390206) ∈ mathcalT ∧ (268, 39662) ∈ mathcalT ∧
    (phi₁Mat 2).mulVec ![1, 1] = ![5, 1] ∧ (phi₂Mat 2).mulVec ![5, 1] = ![5, 9] ∧
    (phi₁Mat 2).mulVec ![5, 9] = ![49, 9] ∧ (phi₂Mat 2).mulVec ![49, 9] = ![49, 89] ∧
    (phi₁Mat 2).mulVec ![49, 89] = ![485, 89] ∧ (phi₁Mat 4).mulVec ![1, 1] = ![11, 1] ∧
    (phi₁Mat 62).mulVec ![11, 1] = ![175, 1] ∧ (phi₁Mat 988).mulVec ![175, 1] = ![2789, 1] ∧
    (phi₂Mat 4).mulVec ![1, 1] = ![1, 3] ∧ (phi₂Mat 14).mulVec ![1, 3] = ![1, 11] ∧
    (phi₂Mat 52).mulVec ![1, 11] = ![1, 41] ∧ (phi₁Mat 28).mulVec ![5, 1] = ![79, 1] ∧
    (phi₂Mat 28).mulVec ![5, 1] = ![5, 139] ∧ (phi₁Mat 268).mulVec ![5, 9] = ![7231, 9] ∧
    (phi₂Mat 268).mulVec ![5, 9] = ![5, 1331] ∧
    ∃ (h_2_4 : (2, 4) ∈ mathcalT) (h_2_28 : (2, 28) ∈ mathcalT) (h_2_268 : (2, 268) ∈ mathcalT)
      (h_2_2644 : (2, 2644) ∈ mathcalT) (h_2_26164 : (2, 26164) ∈ mathcalT)
      (h_2_258988 : (2, 258988) ∈ mathcalT) (h_4_62 : (4, 62) ∈ mathcalT)
      (h_62_988 : (62, 988) ∈ mathcalT) (h_988_15746 : (988, 15746) ∈ mathcalT)
      (h_4_14 : (4, 14) ∈ mathcalT) (h_14_52 : (14, 52) ∈ mathcalT)
      (h_52_194 : (52, 194) ∈ mathcalT) (h_28_446 : (28, 446) ∈ mathcalT)
      (h_28_4142 : (28, 4142) ∈ mathcalT) (h_268_390206 : (268, 390206) ∈ mathcalT)
      (h_268_39662 : (268, 39662) ∈ mathcalT),
      elepTree.Adj ⟨(2, 4), h_2_4⟩ ⟨(2, 28), h_2_28⟩ ∧
      elepTree.Adj ⟨(2, 28), h_2_28⟩ ⟨(2, 268), h_2_268⟩ ∧
      elepTree.Adj ⟨(2, 268), h_2_268⟩ ⟨(2, 2644), h_2_2644⟩ ∧
      elepTree.Adj ⟨(2, 2644), h_2_2644⟩ ⟨(2, 26164), h_2_26164⟩ ∧
      elepTree.Adj ⟨(2, 26164), h_2_26164⟩ ⟨(2, 258988), h_2_258988⟩ ∧
      elepTree.Adj ⟨(2, 4), h_2_4⟩ ⟨(4, 62), h_4_62⟩ ∧
      elepTree.Adj ⟨(4, 62), h_4_62⟩ ⟨(62, 988), h_62_988⟩ ∧
      elepTree.Adj ⟨(62, 988), h_62_988⟩ ⟨(988, 15746), h_988_15746⟩ ∧
      elepTree.Adj ⟨(2, 4), h_2_4⟩ ⟨(4, 14), h_4_14⟩ ∧
      elepTree.Adj ⟨(4, 14), h_4_14⟩ ⟨(14, 52), h_14_52⟩ ∧
      elepTree.Adj ⟨(14, 52), h_14_52⟩ ⟨(52, 194), h_52_194⟩ ∧
      elepTree.Adj ⟨(2, 28), h_2_28⟩ ⟨(28, 446), h_28_446⟩ ∧
      elepTree.Adj ⟨(2, 28), h_2_28⟩ ⟨(28, 4142), h_28_4142⟩ ∧
      elepTree.Adj ⟨(2, 268), h_2_268⟩ ⟨(268, 390206), h_268_390206⟩ ∧
      elepTree.Adj ⟨(2, 268), h_2_268⟩ ⟨(268, 39662), h_268_39662⟩ := by
  have hx1 := one_mem_mathcalS
  have hx2 : ((5 : ℤ), 1, 1) ∈ mathcalS := sol_mem
  have hx3 : ((5 : ℤ), 9, 1) ∈ mathcalS := sol_mem
  have hx4 : ((49 : ℤ), 9, 1) ∈ mathcalS := sol_mem
  have hx5 : ((49 : ℤ), 89, 1) ∈ mathcalS := sol_mem
  have hx6 : ((1 : ℤ), 1, 2) ∈ mathcalS := sol_mem
  have hx7 : ((11 : ℤ), 1, 31) ∈ mathcalS := sol_mem
  have hx8 : ((175 : ℤ), 1, 494) ∈ mathcalS := sol_mem
  have hx9 : ((1 : ℤ), 3, 7) ∈ mathcalS := sol_mem
  have hx10 : ((1 : ℤ), 11, 26) ∈ mathcalS := sol_mem
  have hx11 : ((5 : ℤ), 1, 14) ∈ mathcalS := sol_mem
  have hx12 : ((5 : ℤ), 9, 134) ∈ mathcalS := sol_mem
  have s1 := fig_step₁ hx1 pi_one_one_one 5 1 1 (fun h ↦ pi_of_le h 2 28)
  have s2 := fig_step₂ hx2 (pi_of_le hx2 2 28) 5 9 1 (fun h ↦ pi_of_le h 2 268)
  have s3 := fig_step₁ hx3 (pi_of_le hx3 2 268) 49 9 1 (fun h ↦ pi_of_le h 2 2644)
  have s4 := fig_step₂ hx4 (pi_of_le hx4 2 2644) 49 89 1 (fun h ↦ pi_of_le h 2 26164)
  have s5 := fig_step₁ hx5 (pi_of_le hx5 2 26164) 485 89 1 (fun h ↦ pi_of_le h 2 258988)
  have s6 := fig_step₁ hx6 (pi_of_gt hx6 2 4) 11 1 2 (fun h ↦ pi_of_le h 4 62)
  have s7 := fig_step₁ hx7 (pi_of_gt hx7 4 62) 175 1 31 (fun h ↦ pi_of_le h 62 988)
  have s8 := fig_step₁ hx8 (pi_of_gt hx8 62 988) 2789 1 494 (fun h ↦ pi_of_le h 988 15746)
  have s9 := fig_step₂ hx6 (pi_of_gt hx6 2 4) 1 3 2 (fun h ↦ pi_of_le h 4 14)
  have s10 := fig_step₂ hx9 (pi_of_gt hx9 4 14) 1 11 7 (fun h ↦ pi_of_le h 14 52)
  have s11 := fig_step₂ hx10 (pi_of_gt hx10 14 52) 1 41 26 (fun h ↦ pi_of_le h 52 194)
  have s12 := fig_step₁ hx11 (pi_of_gt hx11 2 28) 79 1 14 (fun h ↦ pi_of_le h 28 446)
  have s13 := fig_step₂ hx11 (pi_of_gt hx11 2 28) 5 139 14 (fun h ↦ pi_of_le h 28 4142)
  have s14 := fig_step₁ hx12 (pi_of_gt hx12 2 268) 7231 9 134 (fun h ↦ pi_of_le h 268 390206)
  have s15 := fig_step₂ hx12 (pi_of_gt hx12 2 268) 5 1331 134 (fun h ↦ pi_of_le h 268 39662)
  refine ⟨s1.1, s1.2.1, s2.2.1, s3.2.1, s4.2.1, s5.2.1, s6.2.1, s7.2.1, s8.2.1,
    s9.2.1, s10.2.1, s11.2.1, s12.2.1, s13.2.1, s14.2.1, s15.2.1,
    s1.2.2.1, s2.2.2.1, s3.2.2.1, s4.2.2.1, s5.2.2.1, s6.2.2.1, s7.2.2.1, s8.2.2.1,
    s9.2.2.1, s10.2.2.1, s11.2.2.1, s12.2.2.1, s13.2.2.1, s14.2.2.1, s15.2.2.1,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    s1.2.2.2, s2.2.2.2, s3.2.2.2, s4.2.2.2, s5.2.2.2, s6.2.2.2, s7.2.2.2, s8.2.2.2,
    s9.2.2.2, s10.2.2.2, s11.2.2.2, s12.2.2.2, s13.2.2.2, s14.2.2.2, s15.2.2.2⟩

end MatrixInvolutions

end Papers.arxiv_2401_08827

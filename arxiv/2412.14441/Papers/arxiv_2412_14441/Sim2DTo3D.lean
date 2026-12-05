module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2412_14441.MeshModel
public import Papers.arxiv_2412_14441.Routing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1: 3-D Ghost-Cell Simulation of 2-D Meshes

This module formalizes Section 2.1 of Quentin F. Stout, "Fine-Grained Computation in 3-Space:
Matrix Multiplication and Graph Problems" (`arXiv:2412.14441`): any `T`-step computation on a
`b^3 × b^3` 2-D mesh can be simulated on a `b^2 × b^2 × b^2` 3-D mesh of the same processor count
`b^6` in `≤ 129 * T + 128 * b^2` steps (constant amortized overhead per simulated step).

The simulation partitions the `b^3 × b^3` 2-D mesh into `b × b` tiles of size `b^2 × b^2`, stacked
along the `z`-axis via `embed2DTo3D`. Every epoch of up to `b^2` steps refreshes 8 mirror-folded
ghost tiles per processor via `Mesh3D.routePerm3D` (`8 * (14 * b^2 + 2)` steps) and then executes
the epoch locally using only self and 1-hop 3-D neighbor reads.

## Main definitions

* `Papers.arxiv_2412_14441.embed2DTo3D`: exact bijection `Coord2D (b ^ 3) ≃ Coord3D (b ^ 2)`.
* `Papers.arxiv_2412_14441.ghostCoord2D`: 2-D coordinate stored in ghost slot `(dx, dy)` at `p`.
* `Papers.arxiv_2412_14441.ghostNbrLookup`: local 3-D neighbor lookup for 2-D neighbors.
* `Papers.arxiv_2412_14441.GhostState`: 9-slot ghost state plus 1 scratch slot.
* `Papers.arxiv_2412_14441.simulate2DOn3D`: ghost-cell simulation of `Mesh2D (b ^ 3)` on
  `Mesh3D (b ^ 2)`.

## Main results

* `Papers.arxiv_2412_14441.ghostNbrLookup_spec`: geometric soundness of mirror-folded ghost
  neighbor lookups within Chebyshev radius `≤ b^2`.
* `Papers.arxiv_2412_14441.steps_simulate2DOn3D_le`: `≤ 129 * P.steps + 128 * b^2` step bound.
* `Papers.arxiv_2412_14441.run_simulate2DOn3D`: exactness of 3-D ghost-cell simulation.
-/

public section

namespace Papers.arxiv_2412_14441

/-- Exact coordinate bijection between a `b^3 × b^3` 2-D mesh and a `b^2 × b^2 × b^2` 3-D mesh
(same processor count `b^6`), tiling the 2-D grid into `b × b` tiles of size `b^2 × b^2` stacked
along the `z`-axis. -/
@[expose] def embed2DTo3D (b : ℕ) (hb : 0 < b) : Coord2D (b ^ 3) ≃ Coord3D (b ^ 2) where
  toFun c :=
    have hs : 0 < b ^ 2 := by positivity
    (⟨c.1.val % b ^ 2, Nat.mod_lt _ hs⟩,
     ⟨c.2.val % b ^ 2, Nat.mod_lt _ hs⟩,
     ⟨(c.1.val / b ^ 2) * b + c.2.val / b ^ 2, by
        have h1 : c.1.val / b ^ 2 < b := Nat.div_lt_of_lt_mul (by
          calc c.1.val < b ^ 3 := c.1.isLt
            _ = b ^ 2 * b := by ring)
        have h2 : c.2.val / b ^ 2 < b := Nat.div_lt_of_lt_mul (by
          calc c.2.val < b ^ 3 := c.2.isLt
            _ = b ^ 2 * b := by ring)
        calc (c.1.val / b ^ 2) * b + c.2.val / b ^ 2
            < (c.1.val / b ^ 2) * b + b := by omega
          _ = (c.1.val / b ^ 2 + 1) * b := by ring
          _ ≤ b * b := Nat.mul_le_mul_right b h1
          _ = b ^ 2 := by ring⟩)
  invFun p :=
    (⟨(p.2.2.val / b) * b ^ 2 + p.1.val, by
        have hq : p.2.2.val / b < b := Nat.div_lt_of_lt_mul (by
          calc p.2.2.val < b ^ 2 := p.2.2.isLt
            _ = b * b := by ring)
        calc (p.2.2.val / b) * b ^ 2 + p.1.val
            < (p.2.2.val / b) * b ^ 2 + b ^ 2 := by omega
          _ = (p.2.2.val / b + 1) * b ^ 2 := by ring
          _ ≤ b * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hq
          _ = b ^ 3 := by ring⟩,
     ⟨(p.2.2.val % b) * b ^ 2 + p.2.1.val, by
        have hr : p.2.2.val % b < b := Nat.mod_lt _ hb
        calc (p.2.2.val % b) * b ^ 2 + p.2.1.val
            < (p.2.2.val % b) * b ^ 2 + b ^ 2 := by omega
          _ = (p.2.2.val % b + 1) * b ^ 2 := by ring
          _ ≤ b * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hr
          _ = b ^ 3 := by ring⟩)
  left_inv c := by
    have hq1 : c.1.val / b ^ 2 < b := Nat.div_lt_of_lt_mul (by
      calc c.1.val < b ^ 3 := c.1.isLt
        _ = b ^ 2 * b := by ring)
    have hq2 : c.2.val / b ^ 2 < b := Nat.div_lt_of_lt_mul (by
      calc c.2.val < b ^ 3 := c.2.isLt
        _ = b ^ 2 * b := by ring)
    have hdiv : ((c.1.val / b ^ 2) * b + c.2.val / b ^ 2) / b = c.1.val / b ^ 2 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hq2, zero_add]
    have hmod : ((c.1.val / b ^ 2) * b + c.2.val / b ^ 2) % b = c.2.val / b ^ 2 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq2]
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp only
      rw [hdiv, Nat.mul_comm, Nat.div_add_mod]
    · dsimp only
      rw [hmod, Nat.mul_comm, Nat.div_add_mod]
  right_inv p := by
    have hs : 0 < b ^ 2 := by positivity
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.1.isLt]
    · dsimp only
      rw [Nat.add_comm ((p.2.2.val / b) * b ^ 2), Nat.add_mul_div_right _ _ hs,
        Nat.div_eq_of_lt p.1.isLt, zero_add,
        Nat.add_comm ((p.2.2.val % b) * b ^ 2), Nat.add_mul_div_right _ _ hs,
        Nat.div_eq_of_lt p.2.1.isLt, zero_add, Nat.mul_comm, Nat.div_add_mod]

/-- 1-D mirror folding for ghost tiles (`d = 0` and `d = 2` are reflected so that tile boundaries
align at distance `0` inside the same 3-D processor). -/
private def fold1D {s : ℕ} (d : Fin 3) (u : Fin s) : Fin s :=
  match d with
  | ⟨1, _⟩ => u
  | ⟨0, _⟩ => ⟨s - 1 - u.val, by omega⟩
  | ⟨2, _⟩ => ⟨s - 1 - u.val, by omega⟩

private theorem fold1D_invol {s : ℕ} (d : Fin 3) (u : Fin s) : fold1D d (fold1D d u) = u := by
  rcases d with ⟨_ | _ | _ | d, hd⟩
  · exact Fin.ext (by dsimp [fold1D]; omega)
  · rfl
  · exact Fin.ext (by dsimp [fold1D]; omega)
  · omega

/-- 1-D distance of a folded ghost slot `d : Fin 3` at local offset `u : Fin s` from the center
tile `d = 1` (`0` inside the center tile, `1..s` inside the two adjacent ghost tiles). -/
def slotDist1D {s : ℕ} (d : Fin 3) (u : Fin s) : ℕ :=
  match d with
  | ⟨0, _⟩ => u.val + 1
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => s - u.val

/-- The center tile (`d = 1`) has zero distance from itself. -/
@[simp] theorem slotDist1D_one {s : ℕ} (u : Fin s) : slotDist1D 1 u = 0 := by rfl

/-- The 2-D coordinate represented by ghost slot `(dx, dy)` at 3-D processor `p`, or `none` if that
ghost tile lies outside `[0, b)^2`. -/
def ghostCoord2D (b : ℕ) (_hb : 0 < b) (p : Coord3D (b ^ 2)) (dx dy : Fin 3) :
    Option (Coord2D (b ^ 3)) :=
  let qi := p.2.2.val / b
  let qj := p.2.2.val % b
  if h : 1 ≤ qi + dx.val ∧ qi + dx.val ≤ b ∧ 1 ≤ qj + dy.val ∧ qj + dy.val ≤ b then
    some
      (⟨(qi + dx.val - 1) * b ^ 2 + (fold1D dx p.1).val, by
          calc (qi + dx.val - 1) * b ^ 2 + (fold1D dx p.1).val
              < (qi + dx.val - 1) * b ^ 2 + b ^ 2 := by omega
            _ = (qi + dx.val) * b ^ 2 := by
                have : qi + dx.val - 1 + 1 = qi + dx.val := by omega
                rw [← Nat.add_one_mul, this]
            _ ≤ b * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) h.2.1
            _ = b ^ 3 := by ring⟩,
       ⟨(qj + dy.val - 1) * b ^ 2 + (fold1D dy p.2.1).val, by
          calc (qj + dy.val - 1) * b ^ 2 + (fold1D dy p.2.1).val
              < (qj + dy.val - 1) * b ^ 2 + b ^ 2 := by omega
            _ = (qj + dy.val) * b ^ 2 := by
                have : qj + dy.val - 1 + 1 = qj + dy.val := by omega
                rw [← Nat.add_one_mul, this]
            _ ≤ b * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) h.2.2.2
            _ = b ^ 3 := by ring⟩)
  else none

/-- The center ghost slot `(1, 1)` at processor `p` always stores `(embed2DTo3D b hb).symm p`. -/
theorem ghostCoord2D_center (b : ℕ) (hb : 0 < b) (p : Coord3D (b ^ 2)) :
    ghostCoord2D b hb p 1 1 = some ((embed2DTo3D b hb).symm p) := by
  have hq : p.2.2.val / b < b := Nat.div_lt_of_lt_mul (by
    calc p.2.2.val < b ^ 2 := p.2.2.isLt
      _ = b * b := by ring)
  have hr : p.2.2.val % b < b := Nat.mod_lt _ hb
  have hcond : 1 ≤ p.2.2.val / b + 1 ∧ p.2.2.val / b + 1 ≤ b ∧
      1 ≤ p.2.2.val % b + 1 ∧ p.2.2.val % b + 1 ≤ b :=
    ⟨Nat.succ_pos _, hq, Nat.succ_pos _, hr⟩
  simp only [ghostCoord2D, Fin.val_one, hcond, and_self, dite_true, embed2DTo3D,
    Equiv.coe_fn_symm_mk, fold1D, Nat.add_sub_cancel]

private theorem ghostCoord2D_inj (b : ℕ) (hb : 0 < b) (dx dy : Fin 3) {p₁ p₂ : Coord3D (b ^ 2)}
    {c : Coord2D (b ^ 3)}
    (h1 : ghostCoord2D b hb p₁ dx dy = some c) (h2 : ghostCoord2D b hb p₂ dx dy = some c) :
    p₁ = p₂ := by
  have hs : 0 < b ^ 2 := by positivity
  simp only [ghostCoord2D] at h1 h2
  split_ifs at h1 with hc1
  split_ifs at h2 with hc2
  simp only [Option.some.injEq] at h1 h2
  have hEq := h1.trans h2.symm
  have hI : (p₁.2.2.val / b + dx.val - 1) * b ^ 2 + (fold1D dx p₁.1).val =
      (p₂.2.2.val / b + dx.val - 1) * b ^ 2 + (fold1D dx p₂.1).val :=
    congrArg (fun x : Coord2D (b ^ 3) => x.1.val) hEq
  have hJ : (p₁.2.2.val % b + dy.val - 1) * b ^ 2 + (fold1D dy p₁.2.1).val =
      (p₂.2.2.val % b + dy.val - 1) * b ^ 2 + (fold1D dy p₂.2.1).val :=
    congrArg (fun x : Coord2D (b ^ 3) => x.2.val) hEq
  have hfx : fold1D dx p₁.1 = fold1D dx p₂.1 := Fin.ext (by
    have hm1 := congrArg (· % b ^ 2) hI
    rw [Nat.add_comm _ (fold1D dx p₁.1).val, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (fold1D dx p₁.1).isLt,
      Nat.add_comm _ (fold1D dx p₂.1).val, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (fold1D dx p₂.1).isLt] at hm1
    exact hm1)
  have hx : p₁.1 = p₂.1 := by rw [← fold1D_invol dx p₁.1, hfx, fold1D_invol]
  have hfy : fold1D dy p₁.2.1 = fold1D dy p₂.2.1 := Fin.ext (by
    have hm2 := congrArg (· % b ^ 2) hJ
    rw [Nat.add_comm _ (fold1D dy p₁.2.1).val, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (fold1D dy p₁.2.1).isLt,
      Nat.add_comm _ (fold1D dy p₂.2.1).val, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (fold1D dy p₂.2.1).isLt] at hm2
    exact hm2)
  have hy : p₁.2.1 = p₂.2.1 := by rw [← fold1D_invol dy p₁.2.1, hfy, fold1D_invol]
  have hqi : p₁.2.2.val / b = p₂.2.2.val / b := by
    have hd1 := congrArg (· / b ^ 2) hI
    rw [Nat.add_comm _ (fold1D dx p₁.1).val, Nat.add_mul_div_right _ _ hs,
      Nat.div_eq_of_lt (fold1D dx p₁.1).isLt, zero_add,
      Nat.add_comm _ (fold1D dx p₂.1).val, Nat.add_mul_div_right _ _ hs,
      Nat.div_eq_of_lt (fold1D dx p₂.1).isLt, zero_add] at hd1
    omega
  have hqj : p₁.2.2.val % b = p₂.2.2.val % b := by
    have hd2 := congrArg (· / b ^ 2) hJ
    rw [Nat.add_comm _ (fold1D dy p₁.2.1).val, Nat.add_mul_div_right _ _ hs,
      Nat.div_eq_of_lt (fold1D dy p₁.2.1).isLt, zero_add,
      Nat.add_comm _ (fold1D dy p₂.2.1).val, Nat.add_mul_div_right _ _ hs,
      Nat.div_eq_of_lt (fold1D dy p₂.2.1).isLt, zero_add] at hd2
    omega
  have hz : p₁.2.2 = p₂.2.2 := Fin.ext (by
    rw [← Nat.div_add_mod p₁.2.2.val b, ← Nat.div_add_mod p₂.2.2.val b, hqi, hqj])
  exact Prod.ext hx (Prod.ext hy hz)

/-- Local 3-D lookup (self or 1-hop neighbor, plus target ghost slot) for the 2-D neighbor in
direction `d2` of ghost slot `(dx, dy)` at `(x, y)`. -/
def ghostNbrLookup {s : ℕ} (x y : Fin s) (dx dy : Fin 3) (d2 : Dir2D) :
    Option (Option Dir3D × (Fin 3 × Fin 3)) :=
  match d2 with
  | .xp =>
    match dx with
    | ⟨1, _⟩ => if x.val + 1 < s then some (some .xp, (1, dy)) else some (none, (2, dy))
    | ⟨0, _⟩ => if 0 < x.val then some (some .xm, (0, dy)) else some (none, (1, dy))
    | ⟨2, _⟩ => if 0 < x.val then some (some .xm, (2, dy)) else none
  | .xm =>
    match dx with
    | ⟨1, _⟩ => if 0 < x.val then some (some .xm, (1, dy)) else some (none, (0, dy))
    | ⟨0, _⟩ => if x.val + 1 < s then some (some .xp, (0, dy)) else none
    | ⟨2, _⟩ => if x.val + 1 < s then some (some .xp, (2, dy)) else some (none, (1, dy))
  | .yp =>
    match dy with
    | ⟨1, _⟩ => if y.val + 1 < s then some (some .yp, (dx, 1)) else some (none, (dx, 2))
    | ⟨0, _⟩ => if 0 < y.val then some (some .ym, (dx, 0)) else some (none, (dx, 1))
    | ⟨2, _⟩ => if 0 < y.val then some (some .ym, (dx, 2)) else none
  | .ym =>
    match dy with
    | ⟨1, _⟩ => if 0 < y.val then some (some .ym, (dx, 1)) else some (none, (dx, 0))
    | ⟨0, _⟩ => if y.val + 1 < s then some (some .yp, (dx, 0)) else none
    | ⟨2, _⟩ => if y.val + 1 < s then some (some .yp, (dx, 2)) else some (none, (dx, 1))

private theorem ghost1D_plus {b r : ℕ} (hb : 0 < b) (hr : r ≤ b ^ 2)
    (u : Fin (b ^ 2)) (d : Fin 3) (q : ℕ)
    (hq1 : 1 ≤ q + d.val) (hq2 : q + d.val ≤ b) (hdu : slotDist1D d u < r) :
    ∃ (dir : Option Bool) (d' : Fin 3) (u' : Fin (b ^ 2)),
      (match d with
        | ⟨1, _⟩ => if u.val + 1 < b ^ 2 then dir = some true ∧ d' = 1 ∧ u'.val = u.val + 1
                    else dir = none ∧ d' = 2 ∧ u' = u
        | ⟨0, _⟩ => if 0 < u.val then dir = some false ∧ d' = 0 ∧ u'.val = u.val - 1
                    else dir = none ∧ d' = 1 ∧ u' = u
        | ⟨2, _⟩ => 0 < u.val ∧ dir = some false ∧ d' = 2 ∧ u'.val = u.val - 1) ∧
      slotDist1D d' u' ≤ r ∧
      ((1 ≤ q + d'.val ∧ q + d'.val ≤ b) ↔
        (q + d.val - 1) * b ^ 2 + (fold1D d u).val + 1 < b ^ 3) ∧
      (1 ≤ q + d'.val ∧ q + d'.val ≤ b →
        (q + d'.val - 1) * b ^ 2 + (fold1D d' u').val =
          (q + d.val - 1) * b ^ 2 + (fold1D d u).val + 1) := by
  have hs : 0 < b ^ 2 := by positivity
  match d with
  | ⟨0, _⟩ =>
    dsimp only [slotDist1D] at hdu
    dsimp only at hq1 hq2 ⊢
    by_cases hu : 0 < u.val
    · refine ⟨some false, 0, ⟨u.val - 1, by omega⟩, by simp [hu], ?_, ?_, ?_⟩
      · dsimp only [slotDist1D]; omega
      · simp only [Fin.val_zero]
        constructor
        · intro _
          dsimp only [fold1D]
          calc (q + 0 - 1) * b ^ 2 + (b ^ 2 - 1 - u.val) + 1
              < (q + 0 - 1) * b ^ 2 + b ^ 2 := by omega
            _ = q * b ^ 2 := by
                have : q + 0 - 1 + 1 = q := by omega
                rw [← Nat.add_one_mul, this]
            _ ≤ b * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hq2
            _ = b ^ 3 := by ring
        · intro _; exact ⟨hq1, hq2⟩
      · intro _; simp only [Fin.val_zero, fold1D]; omega
    · refine ⟨none, 1, u, by simp [hu], ?_, ?_, ?_⟩
      · dsimp only [slotDist1D]; omega
      · have hu0 : u.val = 0 := by omega
        simp only [Fin.val_one]
        constructor
        · intro h1'
          dsimp only [fold1D]
          calc (q + 0 - 1) * b ^ 2 + (b ^ 2 - 1 - u.val) + 1
              = q * b ^ 2 := by
                have : (b ^ 2 - 1 - u.val) + 1 = b ^ 2 := by omega
                rw [Nat.add_assoc, this]
                have hq' : q + 0 - 1 + 1 = q := by omega
                rw [← Nat.add_one_mul, hq']
            _ < b * b ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) hs
            _ = b ^ 3 := by ring
        · intro hlt
          refine ⟨by omega, ?_⟩
          by_contra hge
          have hqb : q = b := by omega
          have hval : (q + 0 - 1) * b ^ 2 + (fold1D ⟨0, by decide⟩ u).val + 1 = b ^ 3 := by
            dsimp only [fold1D]
            have h1 : (b ^ 2 - 1 - u.val) + 1 = b ^ 2 := by omega
            rw [Nat.add_assoc, h1, hqb]
            have h2 : b + 0 - 1 + 1 = b := by omega
            rw [← Nat.add_one_mul, h2]; ring
          omega
      · intro _
        simp only [Fin.val_one, fold1D]
        have h1 : (b ^ 2 - 1 - u.val) + 1 = b ^ 2 := by omega
        have h2 : q + 0 - 1 + 1 = q + 1 - 1 := by omega
        rw [Nat.add_assoc, h1, ← Nat.add_one_mul, h2]
        omega
  | ⟨1, _⟩ =>
    dsimp only [slotDist1D] at hdu
    dsimp only at hq1 hq2 ⊢
    by_cases hu : u.val + 1 < b ^ 2
    · refine ⟨some true, 1, ⟨u.val + 1, hu⟩, by simp [hu], ?_, ?_, ?_⟩
      · dsimp only [slotDist1D]; omega
      · simp only [Fin.val_one]
        constructor
        · intro _
          dsimp only [fold1D]
          have hqeq : q + 1 - 1 = q := by omega
          rw [hqeq]
          calc q * b ^ 2 + u.val + 1
              < q * b ^ 2 + b ^ 2 := by omega
            _ = (q + 1) * b ^ 2 := by ring
            _ ≤ b * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hq2
            _ = b ^ 3 := by ring
        · intro _; exact ⟨hq1, hq2⟩
      · intro _; simp only [Fin.val_one, fold1D]; omega
    · refine ⟨none, 2, u, by simp [hu], ?_, ?_, ?_⟩
      · dsimp only [slotDist1D]; omega
      · have hus : u.val + 1 = b ^ 2 := by omega
        have hv2 : (2 : Fin 3).val = 2 := rfl
        simp only [hv2]
        constructor
        · intro h2'
          dsimp only [fold1D]
          have hqeq : q + 1 - 1 = q := by omega
          rw [hqeq]
          calc q * b ^ 2 + u.val + 1
              = (q + 1) * b ^ 2 := by rw [Nat.add_assoc, hus]; ring
            _ < b * b ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) hs
            _ = b ^ 3 := by ring
        · intro hlt
          refine ⟨by omega, ?_⟩
          by_contra hge
          have hqb : q + 1 = b := by omega
          have hval : (q + 1 - 1) * b ^ 2 + (fold1D ⟨1, by decide⟩ u).val + 1 = b ^ 3 := by
            dsimp only [fold1D]
            rw [Nat.add_assoc, hus]
            have : (q + 1 - 1) * b ^ 2 + b ^ 2 = (q + 1) * b ^ 2 := by
              have hq' : q + 1 - 1 + 1 = q + 1 := by omega
              rw [← Nat.add_one_mul, hq']
            rw [this, hqb]; ring
          omega
      · intro _
        have hv2 : (2 : Fin 3).val = 2 := rfl
        simp only [hv2, fold1D]
        have h1 : b ^ 2 - 1 - u.val = 0 := by omega
        have h2 : u.val + 1 = b ^ 2 := by omega
        rw [h1, add_zero, Nat.add_assoc, h2]
        have h3 : q + 1 - 1 + 1 = q + 2 - 1 := by omega
        rw [← Nat.add_one_mul, h3]
  | ⟨2, _⟩ =>
    dsimp only [slotDist1D] at hdu
    dsimp only at hq1 hq2 ⊢
    have hu : 0 < u.val := by omega
    refine ⟨some false, 2, ⟨u.val - 1, by omega⟩, by simp [hu], ?_, ?_, ?_⟩
    · dsimp only [slotDist1D]; omega
    · have hv2 : (2 : Fin 3).val = 2 := rfl
      simp only [hv2]
      constructor
      · intro _
        dsimp only [fold1D]
        calc (q + 2 - 1) * b ^ 2 + (b ^ 2 - 1 - u.val) + 1
            < (q + 2 - 1) * b ^ 2 + b ^ 2 := by omega
          _ = (q + 2) * b ^ 2 := by
              have : q + 2 - 1 + 1 = q + 2 := by omega
              rw [← Nat.add_one_mul, this]
          _ ≤ b * b ^ 2 := Nat.mul_le_mul_right (b ^ 2) hq2
          _ = b ^ 3 := by ring
      · intro _; exact ⟨hq1, hq2⟩
    · intro _
      have hv2 : (2 : Fin 3).val = 2 := rfl
      simp only [hv2, fold1D]
      omega

private theorem ghost1D_minus {b r : ℕ} (hb : 0 < b) (hr : r ≤ b ^ 2)
    (u : Fin (b ^ 2)) (d : Fin 3) (q : ℕ)
    (hq1 : 1 ≤ q + d.val) (hq2 : q + d.val ≤ b) (hdu : slotDist1D d u < r) :
    ∃ (dir : Option Bool) (d' : Fin 3) (u' : Fin (b ^ 2)),
      (match d with
        | ⟨1, _⟩ => if 0 < u.val then dir = some false ∧ d' = 1 ∧ u'.val = u.val - 1
                    else dir = none ∧ d' = 0 ∧ u' = u
        | ⟨0, _⟩ => u.val + 1 < b ^ 2 ∧ dir = some true ∧ d' = 0 ∧ u'.val = u.val + 1
        | ⟨2, _⟩ => if u.val + 1 < b ^ 2 then dir = some true ∧ d' = 2 ∧ u'.val = u.val + 1
                    else dir = none ∧ d' = 1 ∧ u' = u) ∧
      slotDist1D d' u' ≤ r ∧
      ((1 ≤ q + d'.val ∧ q + d'.val ≤ b) ↔
        0 < (q + d.val - 1) * b ^ 2 + (fold1D d u).val) ∧
      (1 ≤ q + d'.val ∧ q + d'.val ≤ b →
        (q + d'.val - 1) * b ^ 2 + (fold1D d' u').val =
          (q + d.val - 1) * b ^ 2 + (fold1D d u).val - 1) := by
  have hs : 0 < b ^ 2 := by positivity
  match d with
  | ⟨0, _⟩ =>
    dsimp only [slotDist1D] at hdu
    dsimp only at hq1 hq2 ⊢
    have hu : u.val + 1 < b ^ 2 := by omega
    refine ⟨some true, 0, ⟨u.val + 1, hu⟩, by simp [hu], ?_, ?_, ?_⟩
    · dsimp only [slotDist1D]; omega
    · simp only [Fin.val_zero]
      constructor
      · intro _; dsimp only [fold1D]; omega
      · intro _; exact ⟨hq1, hq2⟩
    · intro _; simp only [Fin.val_zero, fold1D]; omega
  | ⟨1, _⟩ =>
    dsimp only [slotDist1D] at hdu
    dsimp only at hq1 hq2 ⊢
    by_cases hu : 0 < u.val
    · refine ⟨some false, 1, ⟨u.val - 1, by omega⟩, by simp [hu], ?_, ?_, ?_⟩
      · dsimp only [slotDist1D]; omega
      · simp only [Fin.val_one]
        constructor
        · intro _; dsimp only [fold1D]; omega
        · intro _; exact ⟨hq1, hq2⟩
      · intro _; simp only [Fin.val_one, fold1D]; omega
    · refine ⟨none, 0, u, by simp [hu], ?_, ?_, ?_⟩
      · dsimp only [slotDist1D]; omega
      · have hu0 : u.val = 0 := by omega
        simp only [Fin.val_zero]
        constructor
        · intro h0'
          dsimp only [fold1D]
          have hqpos : 0 < q := by omega
          have hqmul : 0 < q * b ^ 2 := Nat.mul_pos hqpos hs
          have hqeq : q + 1 - 1 = q := by omega
          rw [hqeq]; omega
        · intro hpos
          dsimp only [fold1D] at hpos
          refine ⟨?_, by omega⟩
          by_contra hq0
          have : q = 0 := by omega
          simp [this, hu0] at hpos
      · intro h0'
        simp only [Fin.val_zero, fold1D]
        have hu0 : u.val = 0 := by omega
        have hq' : (q + 1 - 1) * b ^ 2 = (q + 0 - 1) * b ^ 2 + b ^ 2 := by
          have : q + 0 - 1 + 1 = q + 1 - 1 := by omega
          rw [← Nat.add_one_mul, this]
        omega
  | ⟨2, _⟩ =>
    dsimp only [slotDist1D] at hdu
    dsimp only at hq1 hq2 ⊢
    by_cases hu : u.val + 1 < b ^ 2
    · refine ⟨some true, 2, ⟨u.val + 1, hu⟩, by simp [hu], ?_, ?_, ?_⟩
      · dsimp only [slotDist1D]; omega
      · have hv2 : (2 : Fin 3).val = 2 := rfl
        simp only [hv2]
        constructor
        · intro _; dsimp only [fold1D]; omega
        · intro _; exact ⟨hq1, hq2⟩
      · intro _
        have hv2 : (2 : Fin 3).val = 2 := rfl
        simp only [hv2, fold1D]
        omega
    · refine ⟨none, 1, u, by simp [hu], ?_, ?_, ?_⟩
      · dsimp only [slotDist1D]; omega
      · have hus : u.val + 1 = b ^ 2 := by omega
        simp only [Fin.val_one]
        constructor
        · intro _
          dsimp only [fold1D]
          have : 0 < (q + 2 - 1) * b ^ 2 := Nat.mul_pos (by omega) hs
          omega
        · intro _; omega
      · intro _
        simp only [Fin.val_one, fold1D]
        have h1 : b ^ 2 - 1 - u.val = 0 := by omega
        have h2 : u.val + 1 = b ^ 2 := by omega
        have h3 : (q + 2 - 1) * b ^ 2 = (q + 1 - 1) * b ^ 2 + b ^ 2 := by
          have : q + 1 - 1 + 1 = q + 2 - 1 := by omega
          rw [← Nat.add_one_mul, this]
        omega

/-- Master geometric specification of `ghostNbrLookup`: for any ghost slot within Chebyshev radius
`< r` (`r ≤ b^2`) of the center tile, every 2-D neighbor is resolved locally (self or 1-hop 3-D
neighbor), remains within Chebyshev radius `≤ r`, and matches `neighbor2D` identically including
at the outer boundary of `[0, b^3)^2`. -/
theorem ghostNbrLookup_spec {b : ℕ} (hb : 0 < b) (p : Coord3D (b ^ 2))
    (dx dy : Fin 3) (r : ℕ) (hr : r ≤ b ^ 2)
    (hx : slotDist1D dx p.1 < r) (hy : slotDist1D dy p.2.1 < r)
    (c : Coord2D (b ^ 3)) (hc : ghostCoord2D b hb p dx dy = some c) (d2 : Dir2D) :
    ∃ (md3 : Option Dir3D) (dx' dy' : Fin 3) (p' : Coord3D (b ^ 2)),
      ghostNbrLookup p.1 p.2.1 dx dy d2 = some (md3, (dx', dy')) ∧
      (match md3 with | none => p' = p | some d3 => neighbor3D p d3 = some p') ∧
      slotDist1D dx' p'.1 ≤ r ∧
      slotDist1D dy' p'.2.1 ≤ r ∧
      ghostCoord2D b hb p' dx' dy' = neighbor2D c d2 := by
  simp only [ghostCoord2D] at hc
  split_ifs at hc with hcond
  simp only [Option.some.injEq] at hc
  subst hc
  cases d2 with
  | xp =>
    obtain ⟨dir, dx', x', hstep, hdx', hiff, hval⟩ :=
      ghost1D_plus hb hr p.1 dx (p.2.2.val / b) hcond.1 hcond.2.1 hx
    let md3 : Option Dir3D := dir.map (fun b' => if b' then .xp else .xm)
    let p' : Coord3D (b ^ 2) := (x', p.2.1, p.2.2)
    refine ⟨md3, dx', dy, p', ?_, ?_, hdx', le_of_lt hy, ?_⟩
    · match dx, hstep with
      | ⟨0, _⟩, hstep =>
        by_cases hu : 0 < p.1.val
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
      | ⟨1, _⟩, hstep =>
        by_cases hu : p.1.val + 1 < b ^ 2
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
      | ⟨2, _⟩, hstep =>
        rcases hstep with ⟨hu, rfl, rfl, _⟩; simp [ghostNbrLookup, hu, md3]
    · match dx, hstep with
      | ⟨0, _⟩, hstep =>
        by_cases hu : 0 < p.1.val
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, _, hx'⟩
          simp only [md3, Option.map_some, Bool.false_eq_true, ite_false, neighbor3D_xm, hu,
            dite_true, p']
          exact congrArg some (Prod.ext (Fin.ext hx'.symm) rfl)
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; rfl
      | ⟨1, _⟩, hstep =>
        by_cases hu : p.1.val + 1 < b ^ 2
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, _, hx'⟩
          simp only [md3, Option.map_some, ite_true, neighbor3D_xp, hu, dite_true, p']
          exact congrArg some (Prod.ext (Fin.ext hx'.symm) rfl)
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; rfl
      | ⟨2, _⟩, hstep =>
        rcases hstep with ⟨hu, rfl, _, hx'⟩
        simp only [md3, Option.map_some, Bool.false_eq_true, ite_false, neighbor3D_xm, hu,
          dite_true, p']
        exact congrArg some (Prod.ext (Fin.ext hx'.symm) rfl)
    · simp only [ghostCoord2D, neighbor2D_xp, p']
      have hiff' : (1 ≤ p.2.2.val / b + dx'.val ∧ p.2.2.val / b + dx'.val ≤ b ∧
          1 ≤ p.2.2.val % b + dy.val ∧ p.2.2.val % b + dy.val ≤ b) ↔
          (p.2.2.val / b + dx.val - 1) * b ^ 2 + (fold1D dx p.1).val + 1 < b ^ 3 := by
        constructor
        · intro h; exact hiff.mp ⟨h.1, h.2.1⟩
        · intro h; exact ⟨(hiff.mpr h).1, (hiff.mpr h).2, hcond.2.2.1, hcond.2.2.2⟩
      by_cases hvalid : (p.2.2.val / b + dx.val - 1) * b ^ 2 + (fold1D dx p.1).val + 1 < b ^ 3
      · have hv' := hiff'.mpr hvalid
        simp only [hv', and_self, hvalid, dite_true]
        congr 1
        exact Prod.ext (Fin.ext (hval ⟨hv'.1, hv'.2.1⟩)) rfl
      · have hv' : ¬ (1 ≤ p.2.2.val / b + dx'.val ∧ p.2.2.val / b + dx'.val ≤ b ∧
            1 ≤ p.2.2.val % b + dy.val ∧ p.2.2.val % b + dy.val ≤ b) :=
          fun h => hvalid (hiff'.mp h)
        simp [hv', hvalid]
  | xm =>
    obtain ⟨dir, dx', x', hstep, hdx', hiff, hval⟩ :=
      ghost1D_minus hb hr p.1 dx (p.2.2.val / b) hcond.1 hcond.2.1 hx
    let md3 : Option Dir3D := dir.map (fun b' => if b' then .xp else .xm)
    let p' : Coord3D (b ^ 2) := (x', p.2.1, p.2.2)
    refine ⟨md3, dx', dy, p', ?_, ?_, hdx', le_of_lt hy, ?_⟩
    · match dx, hstep with
      | ⟨0, _⟩, hstep =>
        rcases hstep with ⟨hu, rfl, rfl, _⟩; simp [ghostNbrLookup, hu, md3]
      | ⟨1, _⟩, hstep =>
        by_cases hu : 0 < p.1.val
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
      | ⟨2, _⟩, hstep =>
        by_cases hu : p.1.val + 1 < b ^ 2
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
    · match dx, hstep with
      | ⟨0, _⟩, hstep =>
        rcases hstep with ⟨hu, rfl, _, hx'⟩
        simp only [md3, Option.map_some, ite_true, neighbor3D_xp, hu, dite_true, p']
        exact congrArg some (Prod.ext (Fin.ext hx'.symm) rfl)
      | ⟨1, _⟩, hstep =>
        by_cases hu : 0 < p.1.val
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, _, hx'⟩
          simp only [md3, Option.map_some, Bool.false_eq_true, ite_false, neighbor3D_xm, hu,
            dite_true, p']
          exact congrArg some (Prod.ext (Fin.ext hx'.symm) rfl)
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; rfl
      | ⟨2, _⟩, hstep =>
        by_cases hu : p.1.val + 1 < b ^ 2
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, _, hx'⟩
          simp only [md3, Option.map_some, ite_true, neighbor3D_xp, hu, dite_true, p']
          exact congrArg some (Prod.ext (Fin.ext hx'.symm) rfl)
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; rfl
    · simp only [ghostCoord2D, neighbor2D_xm, p']
      have hiff' : (1 ≤ p.2.2.val / b + dx'.val ∧ p.2.2.val / b + dx'.val ≤ b ∧
          1 ≤ p.2.2.val % b + dy.val ∧ p.2.2.val % b + dy.val ≤ b) ↔
          0 < (p.2.2.val / b + dx.val - 1) * b ^ 2 + (fold1D dx p.1).val := by
        constructor
        · intro h; exact hiff.mp ⟨h.1, h.2.1⟩
        · intro h; exact ⟨(hiff.mpr h).1, (hiff.mpr h).2, hcond.2.2.1, hcond.2.2.2⟩
      by_cases hvalid : 0 < (p.2.2.val / b + dx.val - 1) * b ^ 2 + (fold1D dx p.1).val
      · have hv' := hiff'.mpr hvalid
        simp only [hv', and_self, hvalid, dite_true]
        congr 1
        exact Prod.ext (Fin.ext (hval ⟨hv'.1, hv'.2.1⟩)) rfl
      · have hv' : ¬ (1 ≤ p.2.2.val / b + dx'.val ∧ p.2.2.val / b + dx'.val ≤ b ∧
            1 ≤ p.2.2.val % b + dy.val ∧ p.2.2.val % b + dy.val ≤ b) :=
          fun h => hvalid (hiff'.mp h)
        simp [hv', hvalid]
  | yp =>
    obtain ⟨dir, dy', y', hstep, hdy', hiff, hval⟩ :=
      ghost1D_plus hb hr p.2.1 dy (p.2.2.val % b) hcond.2.2.1 hcond.2.2.2 hy
    let md3 : Option Dir3D := dir.map (fun b' => if b' then .yp else .ym)
    let p' : Coord3D (b ^ 2) := (p.1, y', p.2.2)
    refine ⟨md3, dx, dy', p', ?_, ?_, le_of_lt hx, hdy', ?_⟩
    · match dy, hstep with
      | ⟨0, _⟩, hstep =>
        by_cases hu : 0 < p.2.1.val
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
      | ⟨1, _⟩, hstep =>
        by_cases hu : p.2.1.val + 1 < b ^ 2
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
      | ⟨2, _⟩, hstep =>
        rcases hstep with ⟨hu, rfl, rfl, _⟩; simp [ghostNbrLookup, hu, md3]
    · match dy, hstep with
      | ⟨0, _⟩, hstep =>
        by_cases hu : 0 < p.2.1.val
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, _, hy'⟩
          simp only [md3, Option.map_some, Bool.false_eq_true, ite_false, neighbor3D_ym, hu,
            dite_true, p']
          exact congrArg some (Prod.ext rfl (Prod.ext (Fin.ext hy'.symm) rfl))
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; rfl
      | ⟨1, _⟩, hstep =>
        by_cases hu : p.2.1.val + 1 < b ^ 2
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, _, hy'⟩
          simp only [md3, Option.map_some, ite_true, neighbor3D_yp, hu, dite_true, p']
          exact congrArg some (Prod.ext rfl (Prod.ext (Fin.ext hy'.symm) rfl))
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; rfl
      | ⟨2, _⟩, hstep =>
        rcases hstep with ⟨hu, rfl, _, hy'⟩
        simp only [md3, Option.map_some, Bool.false_eq_true, ite_false, neighbor3D_ym, hu,
          dite_true, p']
        exact congrArg some (Prod.ext rfl (Prod.ext (Fin.ext hy'.symm) rfl))
    · simp only [ghostCoord2D, neighbor2D_yp, p']
      have hiff' : (1 ≤ p.2.2.val / b + dx.val ∧ p.2.2.val / b + dx.val ≤ b ∧
          1 ≤ p.2.2.val % b + dy'.val ∧ p.2.2.val % b + dy'.val ≤ b) ↔
          (p.2.2.val % b + dy.val - 1) * b ^ 2 + (fold1D dy p.2.1).val + 1 < b ^ 3 := by
        constructor
        · intro h; exact hiff.mp ⟨h.2.2.1, h.2.2.2⟩
        · intro h; exact ⟨hcond.1, hcond.2.1, (hiff.mpr h).1, (hiff.mpr h).2⟩
      by_cases hvalid : (p.2.2.val % b + dy.val - 1) * b ^ 2 + (fold1D dy p.2.1).val + 1 < b ^ 3
      · have hv' := hiff'.mpr hvalid
        simp only [hv', and_self, hvalid, dite_true]
        congr 1
        exact Prod.ext rfl (Fin.ext (hval ⟨hv'.2.2.1, hv'.2.2.2⟩))
      · have hv' : ¬ (1 ≤ p.2.2.val / b + dx.val ∧ p.2.2.val / b + dx.val ≤ b ∧
            1 ≤ p.2.2.val % b + dy'.val ∧ p.2.2.val % b + dy'.val ≤ b) :=
          fun h => hvalid (hiff'.mp h)
        simp [hv', hvalid]
  | ym =>
    obtain ⟨dir, dy', y', hstep, hdy', hiff, hval⟩ :=
      ghost1D_minus hb hr p.2.1 dy (p.2.2.val % b) hcond.2.2.1 hcond.2.2.2 hy
    let md3 : Option Dir3D := dir.map (fun b' => if b' then .yp else .ym)
    let p' : Coord3D (b ^ 2) := (p.1, y', p.2.2)
    refine ⟨md3, dx, dy', p', ?_, ?_, le_of_lt hx, hdy', ?_⟩
    · match dy, hstep with
      | ⟨0, _⟩, hstep =>
        rcases hstep with ⟨hu, rfl, rfl, _⟩; simp [ghostNbrLookup, hu, md3]
      | ⟨1, _⟩, hstep =>
        by_cases hu : 0 < p.2.1.val
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
      | ⟨2, _⟩, hstep =>
        by_cases hu : p.2.1.val + 1 < b ^ 2
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, rfl, _⟩
          simp [ghostNbrLookup, hu, md3]
    · match dy, hstep with
      | ⟨0, _⟩, hstep =>
        rcases hstep with ⟨hu, rfl, _, hy'⟩
        simp only [md3, Option.map_some, ite_true, neighbor3D_yp, hu, dite_true, p']
        exact congrArg some (Prod.ext rfl (Prod.ext (Fin.ext hy'.symm) rfl))
      | ⟨1, _⟩, hstep =>
        by_cases hu : 0 < p.2.1.val
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, _, hy'⟩
          simp only [md3, Option.map_some, Bool.false_eq_true, ite_false, neighbor3D_ym, hu,
            dite_true, p']
          exact congrArg some (Prod.ext rfl (Prod.ext (Fin.ext hy'.symm) rfl))
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; rfl
      | ⟨2, _⟩, hstep =>
        by_cases hu : p.2.1.val + 1 < b ^ 2
        · simp only [hu, ite_true] at hstep; rcases hstep with ⟨rfl, _, hy'⟩
          simp only [md3, Option.map_some, ite_true, neighbor3D_yp, hu, dite_true, p']
          exact congrArg some (Prod.ext rfl (Prod.ext (Fin.ext hy'.symm) rfl))
        · simp only [hu, ite_false] at hstep; rcases hstep with ⟨rfl, _, rfl⟩; rfl
    · simp only [ghostCoord2D, neighbor2D_ym, p']
      have hiff' : (1 ≤ p.2.2.val / b + dx.val ∧ p.2.2.val / b + dx.val ≤ b ∧
          1 ≤ p.2.2.val % b + dy'.val ∧ p.2.2.val % b + dy'.val ≤ b) ↔
          0 < (p.2.2.val % b + dy.val - 1) * b ^ 2 + (fold1D dy p.2.1).val := by
        constructor
        · intro h; exact hiff.mp ⟨h.2.2.1, h.2.2.2⟩
        · intro h; exact ⟨hcond.1, hcond.2.1, (hiff.mpr h).1, (hiff.mpr h).2⟩
      by_cases hvalid : 0 < (p.2.2.val % b + dy.val - 1) * b ^ 2 + (fold1D dy p.2.1).val
      · have hv' := hiff'.mpr hvalid
        simp only [hv', and_self, hvalid, dite_true]
        congr 1
        exact Prod.ext rfl (Fin.ext (hval ⟨hv'.2.2.1, hv'.2.2.2⟩))
      · have hv' : ¬ (1 ≤ p.2.2.val / b + dx.val ∧ p.2.2.val / b + dx.val ≤ b ∧
            1 ≤ p.2.2.val % b + dy'.val ∧ p.2.2.val % b + dy'.val ≤ b) :=
          fun h => hvalid (hiff'.mp h)
        simp [hv', hvalid]

private def ghostPermDom (b : ℕ) (hb : 0 < b) (dx dy : Fin 3) : Finset (Coord3D (b ^ 2)) :=
  Finset.univ.filter fun p => (ghostCoord2D b hb p dx dy).isSome

private def ghostPermFun (b : ℕ) (hb : 0 < b) (dx dy : Fin 3) (p : Coord3D (b ^ 2)) :
    Coord3D (b ^ 2) :=
  match ghostCoord2D b hb p dx dy with
  | some c => embed2DTo3D b hb c
  | none => p

private theorem ghostPermFun_injOn (b : ℕ) (hb : 0 < b) (dx dy : Fin 3) :
    Set.InjOn (ghostPermFun b hb dx dy) (ghostPermDom b hb dx dy) := by
  intro p₁ hp₁ p₂ hp₂ hEq
  simp only [ghostPermDom, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
  cases h1 : ghostCoord2D b hb p₁ dx dy with
  | none => simp [h1] at hp₁
  | some c₁ =>
    cases h2 : ghostCoord2D b hb p₂ dx dy with
    | none => simp [h2] at hp₂
    | some c₂ =>
      simp only [ghostPermFun, h1, h2] at hEq
      have hc : c₁ = c₂ := (embed2DTo3D b hb).injective hEq
      subst hc
      exact ghostCoord2D_inj b hb dx dy h1 h2

/-- Permutation on `Coord3D (b ^ 2)` delivering each processor `p`'s needed ghost tile `(dx, dy)`
from the processor whose center tile `(1, 1)` owns `ghostCoord2D b hb p dx dy`. -/
noncomputable def ghostPerm (b : ℕ) (hb : 0 < b) (dx dy : Fin 3) :
    Equiv.Perm (Coord3D (b ^ 2)) :=
  (extendPartialInj (ghostPermDom b hb dx dy) (ghostPermFun b hb dx dy)
    (ghostPermFun_injOn b hb dx dy)).symm

/-- Pulling back along `ghostPerm` fetches from `embed2DTo3D b hb c` whenever ghost slot `(dx, dy)`
at `p` corresponds to 2-D coordinate `c`. -/
theorem ghostPerm_symm_apply {b : ℕ} (hb : 0 < b) (dx dy : Fin 3)
    (p : Coord3D (b ^ 2)) (c : Coord2D (b ^ 3))
    (hc : ghostCoord2D b hb p dx dy = some c) :
    (ghostPerm b hb dx dy).symm p = embed2DTo3D b hb c := by
  unfold ghostPerm
  rw [Equiv.symm_symm, extendPartialInj_apply]
  · simp [ghostPermFun, hc]
  · simp [ghostPermDom, hc]

/-- List of the 8 non-center ghost slot offsets `(dx, dy) ≠ (1, 1)`. -/
@[expose] def ghostOffsets : List (Fin 3 × Fin 3) :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)]

theorem ghostOffsets_eq :
    ghostOffsets = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)] := rfl

theorem mem_ghostOffsets_iff (o : Fin 3 × Fin 3) : o ∈ ghostOffsets ↔ o ≠ (1, 1) := by
  rcases o with ⟨dx, dy⟩
  fin_cases dx <;> fin_cases dy <;> decide

/-- Time-shift composition identity for `Mesh2D.runSteps`. -/
theorem runSteps_shift_2D {L : ℕ} {State : Type*}
    (trans : ℕ → Coord2D L → State → (Dir2D → Option State) → State) (t0 : ℕ) :
    ∀ k cfg,
      Mesh2D.runSteps (fun t => trans (t0 + t)) k (Mesh2D.runSteps trans t0 cfg) =
        Mesh2D.runSteps trans (t0 + k) cfg
  | 0, _ => rfl
  | k + 1, cfg => by
    rw [show t0 + (k + 1) = (t0 + k) + 1 by omega, Mesh2D.runSteps_succ, Mesh2D.runSteps_succ,
      runSteps_shift_2D trans t0 k cfg]
    rfl

/-- Lift a `Mesh3D L B` program to operate only on the second component of `A × B`. -/
private def Mesh3D.liftSnd {L : ℕ} {A B : Type*} (P : Mesh3D L B) : Mesh3D L (A × B) where
  steps := P.steps
  trans := fun t p s nbr => (s.1, P.trans t p s.2 (fun d => (nbr d).map Prod.snd))

private theorem Mesh3D.runSteps_liftSnd {L : ℕ} {A B : Type*} (P : Mesh3D L B) (t : ℕ)
    (cfg : Coord3D L → A × B) (p : Coord3D L) :
    Mesh3D.runSteps P.liftSnd.trans t cfg p =
      ((cfg p).1, Mesh3D.runSteps P.trans t (fun q => (cfg q).2) p) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Mesh3D.runSteps_succ, Mesh3D.step_apply]
    change ((Mesh3D.runSteps P.liftSnd.trans t cfg p).1,
      P.trans t p (Mesh3D.runSteps P.liftSnd.trans t cfg p).2
        (fun d => ((neighbor3D p d).map (Mesh3D.runSteps P.liftSnd.trans t cfg)).map Prod.snd)) =
      ((cfg p).1, P.trans t p (Mesh3D.runSteps P.trans t (fun q => (cfg q).2) p)
        (fun d => (neighbor3D p d).map (Mesh3D.runSteps P.trans t (fun q => (cfg q).2))))
    rw [ih p]
    congr 2
    funext d
    cases hd : neighbor3D p d with
    | none => rfl
    | some q => simp [ih q]

/-- Local ghost-cell state on a `b^2 × b^2 × b^2` 3-D mesh simulating a `b^3 × b^3` 2-D mesh:
9 ghost slots `(Fin 3 × Fin 3 → Option State)` plus 1 scratch buffer (`Option State`). -/
abbrev GhostState (State : Type*) : Type _ := (Fin 3 × Fin 3 → Option State) × Option State

/-- Refresh a single ghost slot `(dx, dy)` from the center tiles `(1, 1)` in `14 * b^2 + 2`
steps. -/
private noncomputable def refreshGhostSlotMesh3D {b : ℕ} (hb : 0 < b) {State : Type*}
    (dx dy : Fin 3) : Mesh3D (b ^ 2) (GhostState State) :=
  ((Mesh3D.localStep fun _ (s : GhostState State) => (s.1, s.1 (1, 1))).seq
    (Mesh3D.routePerm3D (ghostPerm b hb dx dy)).liftSnd).seq
    (Mesh3D.localStep fun p (s : GhostState State) =>
      (fun slot =>
        if slot = (dx, dy) then
          match ghostCoord2D b hb p dx dy with
          | some _ => s.2
          | none => none
        else s.1 slot, s.2))

private theorem steps_refreshGhostSlotMesh3D {b : ℕ} (hb : 0 < b) {State : Type*}
    (dx dy : Fin 3) :
    (refreshGhostSlotMesh3D (State := State) hb dx dy).steps = 14 * b ^ 2 + 2 := by
  dsimp only [refreshGhostSlotMesh3D]
  simp only [Mesh3D.steps_seq, Mesh3D.steps_localStep]
  change 1 + (Mesh3D.routePerm3D (State := Option State) (ghostPerm b hb dx dy)).steps + 1 = _
  rw [Mesh3D.steps_routePerm3D]
  ring

private theorem run_refreshGhostSlotMesh3D {b : ℕ} (hb : 0 < b) {State : Type*}
    (dx dy : Fin 3) (cfg : Coord3D (b ^ 2) → GhostState State) (p : Coord3D (b ^ 2))
    (slot : Fin 3 × Fin 3) :
    ((refreshGhostSlotMesh3D hb dx dy).run cfg p).1 slot =
      if slot = (dx, dy) then
        match ghostCoord2D b hb p dx dy with
        | some c => (cfg (embed2DTo3D b hb c)).1 (1, 1)
        | none => none
      else (cfg p).1 slot := by
  dsimp only [refreshGhostSlotMesh3D]
  simp only [Mesh3D.run_seq, Mesh3D.run_localStep]
  have hlift : (Mesh3D.routePerm3D (ghostPerm b hb dx dy)).liftSnd.run
      (fun q => ((cfg q).1, (cfg q).1 (1, 1))) p =
      ((cfg p).1, (cfg ((ghostPerm b hb dx dy).symm p)).1 (1, 1)) := by
    rw [Mesh3D.run_eq_runSteps, Mesh3D.runSteps_liftSnd]
    exact Prod.ext rfl (Mesh3D.run_routePerm3D (ghostPerm b hb dx dy) _ p)
  rw [hlift]
  by_cases hs : slot = (dx, dy)
  · simp only [hs, ite_true]
    cases hc : ghostCoord2D b hb p dx dy with
    | none => rfl
    | some c => rw [ghostPerm_symm_apply hb dx dy p c hc]
  · simp [hs]

/-- Simulate `len` steps (`len ≤ b^2`) of a 2-D mesh program `P` starting from time offset `t0`,
after refreshing all 8 ghost slots. -/
private noncomputable def simEpochMesh3D {b : ℕ} (hb : 0 < b) {State : Type*}
    (P : Mesh2D (b ^ 3) State) (t0 len : ℕ) : Mesh3D (b ^ 2) (GhostState State) :=
  let refreshAll : Mesh3D (b ^ 2) (GhostState State) :=
    Mesh3D.seqList (ghostOffsets.map fun o => refreshGhostSlotMesh3D hb o.1 o.2)
  let simSteps : Mesh3D (b ^ 2) (GhostState State) :=
    { steps := len
      trans := fun k p s nbr =>
        (fun slot =>
          match ghostCoord2D b hb p slot.1 slot.2 with
          | none => none
          | some c =>
            match s.1 slot with
            | none => none
            | some cur =>
              some (P.trans (t0 + k) c cur fun d2 =>
                match ghostNbrLookup p.1 p.2.1 slot.1 slot.2 d2 with
                | none => none
                | some (none, slot') => s.1 slot'
                | some (some d3, slot') => (nbr d3).bind (fun ns => ns.1 slot')),
         s.2) }
  refreshAll.seq simSteps

private theorem steps_simEpochMesh3D {b : ℕ} (hb : 0 < b) {State : Type*}
    (P : Mesh2D (b ^ 3) State) (t0 len : ℕ) :
    (simEpochMesh3D hb P t0 len).steps = 8 * (14 * b ^ 2 + 2) + len := by
  dsimp only [simEpochMesh3D]
  rw [Mesh3D.steps_seq, Mesh3D.steps_seqList]
  simp only [ghostOffsets, List.map_cons, List.map_nil, steps_refreshGhostSlotMesh3D,
    List.sum_cons, List.sum_nil]
  ring

private theorem run_simEpochMesh3D {b : ℕ} (hb : 0 < b) {State : Type*}
    (P : Mesh2D (b ^ 3) State) (t0 len : ℕ) (hlen : len ≤ b ^ 2)
    (cfg2 : Coord2D (b ^ 3) → State) (cfg3 : Coord3D (b ^ 2) → GhostState State)
    (hmatch : ∀ p, (cfg3 p).1 (1, 1) = some (cfg2 ((embed2DTo3D b hb).symm p))) :
    ∀ p, ((simEpochMesh3D hb P t0 len).run cfg3 p).1 (1, 1) =
      some (Mesh2D.runSteps (fun t => P.trans (t0 + t)) len cfg2 ((embed2DTo3D b hb).symm p)) := by
  dsimp only [simEpochMesh3D]
  rw [Mesh3D.run_seq]
  set cfgR := (Mesh3D.seqList (ghostOffsets.map fun o =>
    refreshGhostSlotMesh3D hb o.1 o.2)).run cfg3
  have hrefresh : ∀ (p : Coord3D (b ^ 2)) (dx dy : Fin 3),
      (cfgR p).1 (dx, dy) = (ghostCoord2D b hb p dx dy).map cfg2 := by
    have hfold : ∀ (L : List (Fin 3 × Fin 3)) (c0 : Coord3D (b ^ 2) → GhostState State),
        (∀ p, (c0 p).1 (1, 1) = some (cfg2 ((embed2DTo3D b hb).symm p))) →
        (∀ o ∈ L, o ≠ (1, 1)) →
        (∀ p, ((Mesh3D.seqList (L.map fun o => refreshGhostSlotMesh3D hb o.1 o.2)).run c0 p).1
          (1, 1) = some (cfg2 ((embed2DTo3D b hb).symm p))) ∧
        (∀ p dx dy, (dx, dy) ∈ L →
          ((Mesh3D.seqList (L.map fun o => refreshGhostSlotMesh3D hb o.1 o.2)).run c0 p).1
            (dx, dy) = (ghostCoord2D b hb p dx dy).map cfg2) := by
      intro L
      induction L with
      | nil =>
        intro c0 hc0 _
        simp only [List.map_nil, Mesh3D.run_seqList, List.foldl_nil]
        exact ⟨hc0, fun _ _ _ h => nomatch h⟩
      | cons hd tl ih =>
        intro c0 hc0 hne
        have hhd_ne : hd ≠ (1, 1) := hne hd (List.mem_cons_self ..)
        set c1 := (refreshGhostSlotMesh3D hb hd.1 hd.2).run c0
        have hc1_center : ∀ p, (c1 p).1 (1, 1) = some (cfg2 ((embed2DTo3D b hb).symm p)) := by
          intro p
          rw [run_refreshGhostSlotMesh3D hb hd.1 hd.2 c0 p (1, 1)]
          have h1ne : ((1, 1) : Fin 3 × Fin 3) ≠ (hd.1, hd.2) := fun h => hhd_ne h.symm
          simp [h1ne, hc0 p]
        have hc1_hd : ∀ p, (c1 p).1 (hd.1, hd.2) = (ghostCoord2D b hb p hd.1 hd.2).map cfg2 := by
          intro p
          rw [run_refreshGhostSlotMesh3D hb hd.1 hd.2 c0 p (hd.1, hd.2)]
          simp only [ite_true]
          cases hc : ghostCoord2D b hb p hd.1 hd.2 with
          | none => rfl
          | some c =>
            dsimp only
            rw [hc0 (embed2DTo3D b hb c), Equiv.symm_apply_apply]
            rfl
        have ihtl := ih c1 hc1_center (fun o ho => hne o (List.mem_cons_of_mem hd ho))
        have hseq : (Mesh3D.seqList ((hd :: tl).map fun o =>
            refreshGhostSlotMesh3D hb o.1 o.2)).run c0 =
            (Mesh3D.seqList (tl.map fun o => refreshGhostSlotMesh3D hb o.1 o.2)).run c1 := by
          simp only [List.map_cons, Mesh3D.run_seqList, List.foldl_cons, c1]
        rw [hseq]
        refine ⟨ihtl.1, fun p dx dy hmem => ?_⟩
        rcases List.mem_cons.mp hmem with heq | htl
        · subst heq
          by_cases hdup : (dx, dy) ∈ tl
          · exact ihtl.2 p dx dy hdup
          · have hpres : ∀ (M : List (Fin 3 × Fin 3)) (cm : Coord3D (b ^ 2) → GhostState State),
                (dx, dy) ∉ M →
                ((Mesh3D.seqList (M.map fun o => refreshGhostSlotMesh3D hb o.1 o.2)).run cm p).1
                  (dx, dy) = (cm p).1 (dx, dy) := by
              intro M
              induction M with
              | nil =>
                intro _ _
                simp only [List.map_nil, Mesh3D.run_seqList, List.foldl_nil]
              | cons a as ihas =>
                intro cm hnot
                have hne_a : (dx, dy) ≠ (a.1, a.2) := fun h =>
                  hnot (List.mem_cons.mpr (Or.inl h))
                have hnot_as : (dx, dy) ∉ as := fun h => hnot (List.mem_cons_of_mem a h)
                have hstep_seq : (Mesh3D.seqList ((a :: as).map fun o =>
                    refreshGhostSlotMesh3D hb o.1 o.2)).run cm =
                    (Mesh3D.seqList (as.map fun o => refreshGhostSlotMesh3D hb o.1 o.2)).run
                      ((refreshGhostSlotMesh3D hb a.1 a.2).run cm) := by
                  simp only [List.map_cons, Mesh3D.run_seqList, List.foldl_cons]
                rw [hstep_seq, ihas _ hnot_as, run_refreshGhostSlotMesh3D hb a.1 a.2 cm p (dx, dy),
                  ite_eq_right_iff.mpr (fun h => False.elim (hne_a h))]
            rw [hpres tl c1 hdup]
            exact hc1_hd p
        · exact ihtl.2 p dx dy htl
    have hne_all : ∀ o ∈ ghostOffsets, o ≠ (1, 1) := by
      intro o ho
      simp only [ghostOffsets, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hc, hrest⟩ := hfold ghostOffsets cfg3 hmatch hne_all
    intro p dx dy
    by_cases h11 : (dx, dy) = (1, 1)
    · cases h11
      rw [hc p, ghostCoord2D_center]
      rfl
    · refine hrest p dx dy ?_
      fin_cases dx <;> fin_cases dy <;> simp [ghostOffsets] at h11 ⊢
  let simTrans : ℕ → Coord3D (b ^ 2) → GhostState State →
      (Dir3D → Option (GhostState State)) → GhostState State :=
    fun k p s nbr =>
      (fun slot =>
        match ghostCoord2D b hb p slot.1 slot.2 with
        | none => none
        | some c =>
          match s.1 slot with
          | none => none
          | some cur =>
            some (P.trans (t0 + k) c cur fun d2 =>
              match ghostNbrLookup p.1 p.2.1 slot.1 slot.2 d2 with
              | none => none
              | some (none, slot') => s.1 slot'
              | some (some d3, slot') => (nbr d3).bind (fun ns => ns.1 slot')),
       s.2)
  have hsim : ∀ k ≤ len, ∀ (p : Coord3D (b ^ 2)) (dx dy : Fin 3),
      slotDist1D dx p.1 ≤ len - k → slotDist1D dy p.2.1 ≤ len - k →
      (Mesh3D.runSteps simTrans k cfgR p).1 (dx, dy) =
        (ghostCoord2D b hb p dx dy).map (Mesh2D.runSteps (fun t => P.trans (t0 + t)) k cfg2) := by
    intro k
    induction k with
    | zero =>
      intro _ p dx dy _ _
      exact hrefresh p dx dy
    | succ k ih =>
      intro hk p dx dy hdx hdy
      have hkx : slotDist1D dx p.1 < len - k := by omega
      have hky : slotDist1D dy p.2.1 < len - k := by omega
      set prev := Mesh3D.runSteps simTrans k cfgR
      change (simTrans k p (prev p) (fun d => (neighbor3D p d).map prev)).1 (dx, dy) = _
      dsimp only [simTrans]
      cases hc : ghostCoord2D b hb p dx dy with
      | none => rfl
      | some c =>
        have hself := ih (by omega) p dx dy (le_of_lt hkx) (le_of_lt hky)
        rw [hc] at hself
        change (prev p).1 (dx, dy) = some (Mesh2D.runSteps (fun t => P.trans (t0 + t)) k cfg2 c)
          at hself
        rw [hself]
        simp only [Option.map_some, Mesh2D.runSteps_succ, Mesh2D.step_apply]
        congr 2
        funext d2
        obtain ⟨md3, dx', dy', p', hlook, hnbr, hdx', hdy', hc'⟩ :=
          ghostNbrLookup_spec hb p dx dy (len - k) (by omega) hkx hky c hc d2
        rw [hlook]
        have hp' := ih (by omega) p' dx' dy' hdx' hdy'
        rw [hc'] at hp'
        cases md3 with
        | none =>
          dsimp only at hnbr ⊢
          subst hnbr
          exact hp'
        | some d3 =>
          dsimp only at hnbr ⊢
          rw [hnbr, Option.map_some, Option.bind_some]
          exact hp'
  intro p
  have hfinal := hsim len le_rfl p 1 1 (by simp) (by simp)
  rw [ghostCoord2D_center] at hfinal
  exact hfinal

/-- Auxiliary epoch loop simulating `e * b^2 + rem` steps of `P` starting from `t0`. -/
private noncomputable def simLoopMesh3D {b : ℕ} (hb : 0 < b) {State : Type*}
    (P : Mesh2D (b ^ 3) State) : ℕ → ℕ → ℕ → Mesh3D (b ^ 2) (GhostState State)
  | 0, t0, rem => if rem = 0 then Mesh3D.noop (b ^ 2) (GhostState State)
                  else simEpochMesh3D hb P t0 rem
  | e + 1, t0, rem => (simEpochMesh3D hb P t0 (b ^ 2)).seq (simLoopMesh3D hb P e (t0 + b ^ 2) rem)

private theorem run_simLoopMesh3D {b : ℕ} (hb : 0 < b) {State : Type*}
    (P : Mesh2D (b ^ 3) State) :
    ∀ e t0 rem, rem ≤ b ^ 2 →
      ∀ (cfg2 : Coord2D (b ^ 3) → State) (cfg3 : Coord3D (b ^ 2) → GhostState State),
        (∀ p, (cfg3 p).1 (1, 1) =
          some (Mesh2D.runSteps P.trans t0 cfg2 ((embed2DTo3D b hb).symm p))) →
        ∀ p, ((simLoopMesh3D hb P e t0 rem).run cfg3 p).1 (1, 1) =
          some (Mesh2D.runSteps P.trans (t0 + e * b ^ 2 + rem) cfg2 ((embed2DTo3D b hb).symm p))
  | 0, t0, rem, hrem, cfg2, cfg3, hmatch, p => by
    dsimp only [simLoopMesh3D]
    by_cases hr0 : rem = 0
    · subst hr0
      simp only [ite_true, Mesh3D.run_noop, zero_mul, add_zero]
      exact hmatch p
    · simp only [hr0, ite_false, zero_mul, add_zero]
      rw [run_simEpochMesh3D hb P t0 rem hrem _ cfg3 hmatch p, runSteps_shift_2D]
  | e + 1, t0, rem, hrem, cfg2, cfg3, hmatch, p => by
    dsimp only [simLoopMesh3D]
    rw [Mesh3D.run_seq]
    have hmid : ∀ q, ((simEpochMesh3D hb P t0 (b ^ 2)).run cfg3 q).1 (1, 1) =
        some (Mesh2D.runSteps P.trans (t0 + b ^ 2) cfg2 ((embed2DTo3D b hb).symm q)) := fun q => by
      rw [run_simEpochMesh3D hb P t0 (b ^ 2) le_rfl _ cfg3 hmatch q, runSteps_shift_2D]
    have hrest := run_simLoopMesh3D hb P e (t0 + b ^ 2) rem hrem cfg2 _ hmid p
    rw [show t0 + b ^ 2 + e * b ^ 2 + rem = t0 + (e + 1) * b ^ 2 + rem by ring] at hrest
    exact hrest

private theorem steps_simLoopMesh3D {b : ℕ} (hb : 0 < b) {State : Type*}
    (P : Mesh2D (b ^ 3) State) :
    ∀ e t0 rem,
      (simLoopMesh3D hb P e t0 rem).steps ≤ e * (113 * b ^ 2 + 16) +
        (if rem = 0 then 0 else 112 * b ^ 2 + 16 + rem)
  | 0, t0, rem => by
    dsimp only [simLoopMesh3D]
    by_cases hr0 : rem = 0
    · simp [hr0]
    · simp only [hr0, ite_false, zero_mul, zero_add]
      rw [steps_simEpochMesh3D]
      omega
  | e + 1, t0, rem => by
    dsimp only [simLoopMesh3D]
    rw [Mesh3D.steps_seq, steps_simEpochMesh3D]
    have ih := steps_simLoopMesh3D hb P e (t0 + b ^ 2) rem
    have hlin : (e + 1) * (113 * b ^ 2 + 16) = (113 * b ^ 2 + 16) + e * (113 * b ^ 2 + 16) := by
      ring
    omega

/-- Section 2.1 ghost-cell simulation of any 2-D mesh program `P : Mesh2D (b ^ 3) State` on a
`b^2 × b^2 × b^2` 3-D mesh of the same processor count `b^6`. -/
noncomputable def simulate2DOn3D {b : ℕ} (hb : 0 < b) {State : Type*}
    (P : Mesh2D (b ^ 3) State) : Mesh3D (b ^ 2) (GhostState State) :=
  simLoopMesh3D hb P (P.steps / b ^ 2) 0 (P.steps % b ^ 2)

/-- Constant amortized overhead bound for Section 2.1's 3-D simulation of 2-D meshes:
`(simulate2DOn3D hb P).steps ≤ 129 * P.steps + 128 * b ^ 2`. -/
theorem steps_simulate2DOn3D_le {b : ℕ} (hb : 0 < b) {State : Type*}
    (P : Mesh2D (b ^ 3) State) :
    (simulate2DOn3D hb P).steps ≤ 129 * P.steps + 128 * b ^ 2 := by
  have hs : 1 ≤ b ^ 2 := by
    have : 1 ≤ b := hb
    nlinarith
  have h := steps_simLoopMesh3D hb P (P.steps / b ^ 2) 0 (P.steps % b ^ 2)
  have hdm : b ^ 2 * (P.steps / b ^ 2) + P.steps % b ^ 2 = P.steps :=
    Nat.div_add_mod P.steps (b ^ 2)
  have h1 : (P.steps / b ^ 2) * (113 * b ^ 2 + 16) ≤ 129 * (b ^ 2 * (P.steps / b ^ 2)) := by
    calc (P.steps / b ^ 2) * (113 * b ^ 2 + 16)
        ≤ (P.steps / b ^ 2) * (129 * b ^ 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 129 * (b ^ 2 * (P.steps / b ^ 2)) := by ring
  by_cases hr0 : P.steps % b ^ 2 = 0
  · simp only [simulate2DOn3D, hr0, ite_true, add_zero] at h ⊢
    omega
  · have hrem_pos : 1 ≤ P.steps % b ^ 2 := Nat.pos_of_ne_zero hr0
    simp only [simulate2DOn3D, hr0, ite_false] at h ⊢
    omega

/-- Exactness of Section 2.1's 3-D ghost-cell simulation: if each 3-D processor `p` initially holds
`cfg2 ((embed2DTo3D b hb).symm p)` in its center slot `(1, 1)`, then after running `simulate2DOn3D`
it holds `P.run cfg2 ((embed2DTo3D b hb).symm p)` in its center slot `(1, 1)`. -/
theorem run_simulate2DOn3D {b : ℕ} (hb : 0 < b) {State : Type*}
    (P : Mesh2D (b ^ 3) State) (cfg2 : Coord2D (b ^ 3) → State)
    (cfg3 : Coord3D (b ^ 2) → GhostState State)
    (hmatch : ∀ p, (cfg3 p).1 (1, 1) = some (cfg2 ((embed2DTo3D b hb).symm p)))
    (p : Coord3D (b ^ 2)) :
    ((simulate2DOn3D hb P).run cfg3 p).1 (1, 1) =
      some (P.run cfg2 ((embed2DTo3D b hb).symm p)) := by
  have hs : 0 < b ^ 2 := by positivity
  have hrun := run_simLoopMesh3D hb P (P.steps / b ^ 2) 0 (P.steps % b ^ 2)
    (le_of_lt (Nat.mod_lt _ hs)) cfg2 cfg3 hmatch p
  have hdm : 0 + P.steps / b ^ 2 * b ^ 2 + P.steps % b ^ 2 = P.steps := by
    rw [zero_add, Nat.mul_comm, Nat.div_add_mod]
  rw [Mesh2D.run_eq_runSteps]
  simpa only [simulate2DOn3D, hdm] using hrun

end Papers.arxiv_2412_14441

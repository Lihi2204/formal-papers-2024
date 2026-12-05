module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. R. Emamy-K. and Gustavo A. Meléndez Ríos,
"Notes on a short-cut to the proof of the M_3-N_5 Theorem", arXiv:2402.14931 (v1),
https://arxiv.org/abs/2402.14931v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Order.Lattice.ForbiddenSublattice

/-!
# Three Algebraic Proofs of `u ⊓ v = p` in Modular Lattices

Formalizes Section 3 of M. R. Emamy-K. and Gustavo A. Meléndez Ríos,
*Notes on a short-cut to the proof of the $\mathbf{M}_3$-$\mathbf{N}_5$ Theorem*
(`arXiv:2402.14931v1`), under standard Lean axioms.

Given three elements `d, e, f` in a modular lattice `L`, Birkhoff's diamond construction defines
the lower median `p = birkhoffBot d e f`, the upper median `q = birkhoffTop d e f`, and the three
interior elements `u = birkhoffAtom₁ d e f`, `v = birkhoffAtom₂ d e f`, and
`w = birkhoffAtom₃ d e f`. Section 3 of `arXiv:2402.14931v1` compares three equational derivations
of the meet identity `u ⊓ v = p`:

1. **Proof 1 (Classical Davey–Priestley / Burris–Sankappanavar derivation)**: nine equational lines
   chaining `proof1_step_dp1` through `proof1_step_dp9_end` into `u_inf_v_eq_p_classical`.
2. **Proof 2 (First proposed shortcut)**: reuses the first five lines of Proof 1 and replaces the
   remaining four lines by a single modular-law step (`proof2_step_prof7`, `proof2_step_prof7_end`),
   yielding `u_inf_v_eq_p_shortcut_one` together with its cyclic counterparts
   `v_inf_w_eq_p_shortcut_one` and `w_inf_u_eq_p_shortcut_one`.
3. **Proof 3 (Second proposed shortcut)**: applies modularity simultaneously to both factors at the
   outset and factors out `q` (`proof3_step_def_uv` through `proof3_step_assoc_eq_p`), yielding
   `u_inf_v_eq_p_shortcut_two`.

## Main declarations

- **Proof 1**: `proof1_step_dp1`, `proof1_step_dp2`, `proof1_step_dp3`, `proof1_step_dp4`,
  `proof1_step_dp5`, `proof1_step_dp6`, `proof1_step_dp7`, `proof1_step_dp8`, `proof1_step_dp9`,
  `proof1_step_dp9_end`, `u_inf_v_eq_p_classical`.
- **Proof 2**: `proof2_step_prof7`, `proof2_step_prof7_end`, `u_inf_v_eq_p_shortcut_one`,
  `v_inf_w_eq_p_shortcut_one`, `w_inf_u_eq_p_shortcut_one`.
- **Proof 3**: `proof3_step_def_uv`, `proof3_step_modx2`, `proof3_step_com_assoc_idem`,
  `proof3_step_p_def_abs`, `proof3_step_mod2`, `proof3_step_mod3`, `proof3_step_assoc_eq_p`,
  `u_inf_v_eq_p_shortcut_two`.

## Source correspondence

Section 3 and Section 2.2 (cyclic symmetry remark, line 173) of
`arXiv:2402.14931v1`:
- **Proof 1** (`\label{dp1}`–`\label{dp9}`):
  - `\label{dp1}`: `proof1_step_dp1`
  - `\label{dp2}`: `proof1_step_dp2`
  - `\label{dp3}`: `proof1_step_dp3`
  - `\label{dp4}`: `proof1_step_dp4`
  - `\label{dp5}`: `proof1_step_dp5`
  - `\label{dp6}`: `proof1_step_dp6`
  - `\label{dp7}`: `proof1_step_dp7`
  - `\label{dp8}`: `proof1_step_dp8`
  - `\label{dp9}`: `proof1_step_dp9`, `proof1_step_dp9_end`
  - Complete Proof 1 chain: `u_inf_v_eq_p_classical`
- **Proof 2** (`\label{prof1}`–`\label{prof7}` and cyclic corollaries):
  - `\label{prof1}`–`\label{prof5}`: `proof1_step_dp1`, `proof1_step_dp2`, `proof1_step_dp3`,
    `proof1_step_dp4`, `proof1_step_dp5`
  - `\label{prof7}`: `proof2_step_prof7`, `proof2_step_prof7_end`
  - Complete Proof 2 chain: `u_inf_v_eq_p_shortcut_one`
  - Cyclic identities `v ⊓ w = p` and `w ⊓ u = p` (line 173): `v_inf_w_eq_p_shortcut_one`,
    `w_inf_u_eq_p_shortcut_one`
- **Proof 3** (`\label{def-uv}`–`\label{assoc}`):
  - `\label{def-uv}`: `proof3_step_def_uv`
  - `\label{modx2}`: `proof3_step_modx2`
  - `\label{com-assoc-idem}`: `proof3_step_com_assoc_idem`
  - `\label{p-def+abs}`: `proof3_step_p_def_abs`
  - `\label{mod2}`: `proof3_step_mod2`
  - `\label{mod3}`: `proof3_step_mod3`
  - `\label{assoc}`: `proof3_step_assoc_eq_p`
  - Complete Proof 3 chain: `u_inf_v_eq_p_shortcut_two`

## Formalization Notes

None.
-/

@[expose] public section

/-! ### 1. Proof 1: Classical Davey–Priestley / Burris–Sankappanavar Proof -/

section Proof1

/-- In any lattice `L`, expanding `birkhoffAtom₁ d e f` and `birkhoffAtom₂ d e f` rewrites their
meet as `((d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓
((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f)`. -/
theorem proof1_step_dp1 {L : Type*} [Lattice L] (d e f : L) :
    birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f =
      ((d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓
        ((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) := by
  rw [birkhoffAtom₁_def, birkhoffAtom₂_def]

/-- In a modular lattice `L`, applying the modular law with `a = (e ⊓ birkhoffTop d e f) ⊔
birkhoffBot d e f`, `b = d ⊓ birkhoffTop d e f`, and `c = birkhoffBot d e f` extracts
`⊔ birkhoffBot d e f` on the right. -/
theorem proof1_step_dp2 {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    ((d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓
        ((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) =
      (((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓ (d ⊓ birkhoffTop d e f)) ⊔
        birkhoffBot d e f := by
  rw [inf_comm, ← inf_sup_assoc_of_le (d ⊓ birkhoffTop d e f) le_sup_right]

/-- In a modular lattice `L`, applying the modular law with `a = birkhoffTop d e f`, `b = e`, and
`c = birkhoffBot d e f` rewrites `(e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f` inside the first
factor as `birkhoffTop d e f ⊓ (e ⊔ birkhoffBot d e f)`. -/
theorem proof1_step_dp3 {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    (((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓ (d ⊓ birkhoffTop d e f)) ⊔
        birkhoffBot d e f =
      ((birkhoffTop d e f ⊓ (e ⊔ birkhoffBot d e f)) ⊓ (d ⊓ birkhoffTop d e f)) ⊔
        birkhoffBot d e f := by
  rw [inf_comm e (birkhoffTop d e f),
    inf_sup_assoc_of_le e (birkhoffBot_le_birkhoffTop d e f)]

/-- In any lattice `L`, associativity, commutativity, and idempotency of meet absorb the duplicate
factor `birkhoffTop d e f` in `(birkhoffTop d e f ⊓ (e ⊔ birkhoffBot d e f)) ⊓
(d ⊓ birkhoffTop d e f)`. -/
theorem proof1_step_dp4 {L : Type*} [Lattice L] (d e f : L) :
    ((birkhoffTop d e f ⊓ (e ⊔ birkhoffBot d e f)) ⊓ (d ⊓ birkhoffTop d e f)) ⊔
        birkhoffBot d e f =
      ((e ⊔ birkhoffBot d e f) ⊓ (d ⊓ birkhoffTop d e f)) ⊔ birkhoffBot d e f := by
  rw [inf_comm (birkhoffTop d e f) (e ⊔ birkhoffBot d e f), inf_assoc,
    inf_comm d (birkhoffTop d e f), ← inf_assoc (birkhoffTop d e f) (birkhoffTop d e f) d,
    inf_idem, inf_comm (birkhoffTop d e f) d]

/-- In any lattice `L`, expanding `e ⊔ birkhoffBot d e f` and `d ⊓ birkhoffTop d e f` via lattice
absorption and commuting the outer meet gives `((d ⊓ (e ⊔ f)) ⊓ (e ⊔ (f ⊓ d))) ⊔
birkhoffBot d e f`. -/
theorem proof1_step_dp5 {L : Type*} [Lattice L] (d e f : L) :
    ((e ⊔ birkhoffBot d e f) ⊓ (d ⊓ birkhoffTop d e f)) ⊔ birkhoffBot d e f =
      ((d ⊓ (e ⊔ f)) ⊓ (e ⊔ (f ⊓ d))) ⊔ birkhoffBot d e f := by
  rw [sup_birkhoffBot_mid, inf_birkhoffTop_left, inf_comm (e ⊔ (f ⊓ d)) (d ⊓ (e ⊔ f))]

/-- In any lattice `L`, meet associativity reassociates `((d ⊓ (e ⊔ f)) ⊓ (e ⊔ (f ⊓ d)))` to
`d ⊓ ((e ⊔ f) ⊓ (e ⊔ (f ⊓ d)))`. -/
theorem proof1_step_dp6 {L : Type*} [Lattice L] (d e f : L) :
    ((d ⊓ (e ⊔ f)) ⊓ (e ⊔ (f ⊓ d))) ⊔ birkhoffBot d e f =
      (d ⊓ ((e ⊔ f) ⊓ (e ⊔ (f ⊓ d)))) ⊔ birkhoffBot d e f := by
  rw [inf_assoc]

/-- In a modular lattice `L`, applying the modular law with `a = e ⊔ f`, `b = f ⊓ d`, and `c = e`
rewrites `(e ⊔ f) ⊓ (e ⊔ (f ⊓ d))` as `((e ⊔ f) ⊓ (f ⊓ d)) ⊔ e`. -/
theorem proof1_step_dp7 {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    (d ⊓ ((e ⊔ f) ⊓ (e ⊔ (f ⊓ d)))) ⊔ birkhoffBot d e f =
      (d ⊓ (((e ⊔ f) ⊓ (f ⊓ d)) ⊔ e)) ⊔ birkhoffBot d e f := by
  rw [sup_comm e (f ⊓ d), ← inf_sup_assoc_of_le (f ⊓ d) le_sup_left]

/-- In any lattice `L`, since `f ⊓ d ≤ f ≤ e ⊔ f`, the meet `(e ⊔ f) ⊓ (f ⊓ d)` simplifies to
`f ⊓ d`. -/
theorem proof1_step_dp8 {L : Type*} [Lattice L] (d e f : L) :
    (d ⊓ (((e ⊔ f) ⊓ (f ⊓ d)) ⊔ e)) ⊔ birkhoffBot d e f =
      (d ⊓ ((f ⊓ d) ⊔ e)) ⊔ birkhoffBot d e f := by
  rw [inf_eq_right.mpr (inf_le_left.trans le_sup_right)]

/-- In a modular lattice `L`, applying the modular law with `a = d`, `b = e`, and `c = f ⊓ d`
rewrites `d ⊓ ((f ⊓ d) ⊔ e)` as `(d ⊓ e) ⊔ (f ⊓ d)`. -/
theorem proof1_step_dp9 {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    (d ⊓ ((f ⊓ d) ⊔ e)) ⊔ birkhoffBot d e f =
      ((d ⊓ e) ⊔ (f ⊓ d)) ⊔ birkhoffBot d e f := by
  rw [sup_comm (f ⊓ d) e, ← inf_sup_assoc_of_le e inf_le_right]

/-- In any lattice `L`, since `(d ⊓ e) ⊔ (f ⊓ d) ≤ birkhoffBot d e f`, joining with
`birkhoffBot d e f` collapses to `birkhoffBot d e f`. -/
theorem proof1_step_dp9_end {L : Type*} [Lattice L] (d e f : L) :
    ((d ⊓ e) ⊔ (f ⊓ d)) ⊔ birkhoffBot d e f = birkhoffBot d e f := by
  apply sup_eq_right.mpr
  rw [birkhoffBot_def]
  exact sup_le (le_sup_left.trans le_sup_left) le_sup_right

/-- Classical Davey–Priestley / Burris–Sankappanavar proof that `birkhoffAtom₁ d e f ⊓
birkhoffAtom₂ d e f = birkhoffBot d e f` in any modular lattice `L`, obtained by chaining
`proof1_step_dp1` through `proof1_step_dp9_end`. -/
theorem u_inf_v_eq_p_classical {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f :=
  calc
    birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f
      = ((d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓
          ((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) :=
      proof1_step_dp1 d e f
    _ = (((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓ (d ⊓ birkhoffTop d e f)) ⊔
          birkhoffBot d e f :=
      proof1_step_dp2 d e f
    _ = ((birkhoffTop d e f ⊓ (e ⊔ birkhoffBot d e f)) ⊓ (d ⊓ birkhoffTop d e f)) ⊔
          birkhoffBot d e f :=
      proof1_step_dp3 d e f
    _ = ((e ⊔ birkhoffBot d e f) ⊓ (d ⊓ birkhoffTop d e f)) ⊔ birkhoffBot d e f :=
      proof1_step_dp4 d e f
    _ = ((d ⊓ (e ⊔ f)) ⊓ (e ⊔ (f ⊓ d))) ⊔ birkhoffBot d e f :=
      proof1_step_dp5 d e f
    _ = (d ⊓ ((e ⊔ f) ⊓ (e ⊔ (f ⊓ d)))) ⊔ birkhoffBot d e f :=
      proof1_step_dp6 d e f
    _ = (d ⊓ (((e ⊔ f) ⊓ (f ⊓ d)) ⊔ e)) ⊔ birkhoffBot d e f :=
      proof1_step_dp7 d e f
    _ = (d ⊓ ((f ⊓ d) ⊔ e)) ⊔ birkhoffBot d e f :=
      proof1_step_dp8 d e f
    _ = ((d ⊓ e) ⊔ (f ⊓ d)) ⊔ birkhoffBot d e f :=
      proof1_step_dp9 d e f
    _ = birkhoffBot d e f :=
      proof1_step_dp9_end d e f

end Proof1

/-! ### 2. Proof 2: First Proposed Shortcut Proof and Cyclic Corollaries -/

section Proof2

/-- In a modular lattice `L`, commuting `d ⊓ (e ⊔ f)`, reassociating, and applying the modular law
with `a = d`, `b = e`, and `c = f ⊓ d` directly rewrites `((d ⊓ (e ⊔ f)) ⊓ (e ⊔ (f ⊓ d))) ⊔
birkhoffBot d e f` as `((e ⊔ f) ⊓ ((d ⊓ e) ⊔ (f ⊓ d))) ⊔ birkhoffBot d e f`. -/
theorem proof2_step_prof7 {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    ((d ⊓ (e ⊔ f)) ⊓ (e ⊔ (f ⊓ d))) ⊔ birkhoffBot d e f =
      ((e ⊔ f) ⊓ ((d ⊓ e) ⊔ (f ⊓ d))) ⊔ birkhoffBot d e f := by
  rw [inf_comm d (e ⊔ f), inf_assoc, ← inf_sup_assoc_of_le e inf_le_right]

/-- In any lattice `L`, since `(e ⊔ f) ⊓ ((d ⊓ e) ⊔ (f ⊓ d)) ≤ (d ⊓ e) ⊔ (f ⊓ d) ≤
birkhoffBot d e f`, joining with `birkhoffBot d e f` collapses to `birkhoffBot d e f`. -/
theorem proof2_step_prof7_end {L : Type*} [Lattice L] (d e f : L) :
    ((e ⊔ f) ⊓ ((d ⊓ e) ⊔ (f ⊓ d))) ⊔ birkhoffBot d e f = birkhoffBot d e f := by
  apply sup_eq_right.mpr
  rw [birkhoffBot_def]
  exact inf_le_right.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)

/-- First shortcut proof that `birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f` in
any modular lattice `L`, chaining `proof1_step_dp1` through `proof1_step_dp5` with
`proof2_step_prof7` and `proof2_step_prof7_end`. -/
theorem u_inf_v_eq_p_shortcut_one {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f :=
  calc
    birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f
      = ((d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓
          ((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) :=
      proof1_step_dp1 d e f
    _ = (((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓ (d ⊓ birkhoffTop d e f)) ⊔
          birkhoffBot d e f :=
      proof1_step_dp2 d e f
    _ = ((birkhoffTop d e f ⊓ (e ⊔ birkhoffBot d e f)) ⊓ (d ⊓ birkhoffTop d e f)) ⊔
          birkhoffBot d e f :=
      proof1_step_dp3 d e f
    _ = ((e ⊔ birkhoffBot d e f) ⊓ (d ⊓ birkhoffTop d e f)) ⊔ birkhoffBot d e f :=
      proof1_step_dp4 d e f
    _ = ((d ⊓ (e ⊔ f)) ⊓ (e ⊔ (f ⊓ d))) ⊔ birkhoffBot d e f :=
      proof1_step_dp5 d e f
    _ = ((e ⊔ f) ⊓ ((d ⊓ e) ⊔ (f ⊓ d))) ⊔ birkhoffBot d e f :=
      proof2_step_prof7 d e f
    _ = birkhoffBot d e f :=
      proof2_step_prof7_end d e f

/-- Cyclic corollary of `u_inf_v_eq_p_shortcut_one`: in any modular lattice `L`,
`birkhoffAtom₂ d e f ⊓ birkhoffAtom₃ d e f = birkhoffBot d e f`. -/
theorem v_inf_w_eq_p_shortcut_one {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    birkhoffAtom₂ d e f ⊓ birkhoffAtom₃ d e f = birkhoffBot d e f := by
  rw [← birkhoffAtom₁_rotate, ← birkhoffAtom₂_rotate, u_inf_v_eq_p_shortcut_one,
    birkhoffBot_rotate]

/-- Cyclic corollary of `u_inf_v_eq_p_shortcut_one`: in any modular lattice `L`,
`birkhoffAtom₃ d e f ⊓ birkhoffAtom₁ d e f = birkhoffBot d e f`. -/
theorem w_inf_u_eq_p_shortcut_one {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    birkhoffAtom₃ d e f ⊓ birkhoffAtom₁ d e f = birkhoffBot d e f := by
  rw [← birkhoffAtom₂_rotate, ← birkhoffAtom₃_rotate, v_inf_w_eq_p_shortcut_one,
    birkhoffBot_rotate]

end Proof2

/-! ### 3. Proof 3: Second Proposed Shortcut Proof -/

section Proof3

/-- In any lattice `L`, expanding `birkhoffAtom₁ d e f` and `birkhoffAtom₂ d e f` rewrites their
meet as `((d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓
((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f)`. -/
theorem proof3_step_def_uv {L : Type*} [Lattice L] (d e f : L) :
    birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f =
      ((d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓
        ((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) := by
  rw [birkhoffAtom₁_def, birkhoffAtom₂_def]

/-- In a modular lattice `L`, applying the modular law twice with `a = birkhoffTop d e f`,
`c = birkhoffBot d e f`, and `b = d` respectively `b = e` rewrites the two factors into
`birkhoffTop d e f ⊓ (d ⊔ birkhoffBot d e f)` and `birkhoffTop d e f ⊓ (e ⊔ birkhoffBot d e f)`. -/
theorem proof3_step_modx2 {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    ((d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓
        ((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) =
      (birkhoffTop d e f ⊓ (d ⊔ birkhoffBot d e f)) ⊓
        (birkhoffTop d e f ⊓ (e ⊔ birkhoffBot d e f)) := by
  have hpq : birkhoffBot d e f ≤ birkhoffTop d e f := birkhoffBot_le_birkhoffTop d e f
  rw [inf_comm d (birkhoffTop d e f), inf_sup_assoc_of_le d hpq,
    inf_comm e (birkhoffTop d e f), inf_sup_assoc_of_le e hpq]

/-- In any lattice `L`, commutativity, associativity, and idempotency of meet factor out the common
term `birkhoffTop d e f`. -/
theorem proof3_step_com_assoc_idem {L : Type*} [Lattice L] (d e f : L) :
    (birkhoffTop d e f ⊓ (d ⊔ birkhoffBot d e f)) ⊓
        (birkhoffTop d e f ⊓ (e ⊔ birkhoffBot d e f)) =
      birkhoffTop d e f ⊓ ((d ⊔ birkhoffBot d e f) ⊓ (e ⊔ birkhoffBot d e f)) := by
  rw [inf_assoc, ← inf_assoc (d ⊔ birkhoffBot d e f),
    inf_comm (d ⊔ birkhoffBot d e f) (birkhoffTop d e f), inf_assoc (birkhoffTop d e f),
    ← inf_assoc (birkhoffTop d e f) (birkhoffTop d e f), inf_idem]

/-- In any lattice `L`, join-absorption with `birkhoffBot d e f` simplifies `d ⊔ birkhoffBot d e f`
to `d ⊔ (e ⊓ f)` and `e ⊔ birkhoffBot d e f` to `e ⊔ (d ⊓ f)`. -/
theorem proof3_step_p_def_abs {L : Type*} [Lattice L] (d e f : L) :
    birkhoffTop d e f ⊓ ((d ⊔ birkhoffBot d e f) ⊓ (e ⊔ birkhoffBot d e f)) =
      birkhoffTop d e f ⊓ ((d ⊔ (e ⊓ f)) ⊓ (e ⊔ (d ⊓ f))) := by
  rw [sup_birkhoffBot_left, sup_birkhoffBot_mid, inf_comm f d]

/-- In a modular lattice `L`, since `d ⊓ f ≤ d ≤ d ⊔ (e ⊓ f)`, applying the modular law with
`a = d ⊔ (e ⊓ f)`, `b = e`, and `c = d ⊓ f` rewrites `(d ⊔ (e ⊓ f)) ⊓ (e ⊔ (d ⊓ f))` as
`((d ⊔ (e ⊓ f)) ⊓ e) ⊔ (d ⊓ f)`. -/
theorem proof3_step_mod2 {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    birkhoffTop d e f ⊓ ((d ⊔ (e ⊓ f)) ⊓ (e ⊔ (d ⊓ f))) =
      birkhoffTop d e f ⊓ (((d ⊔ (e ⊓ f)) ⊓ e) ⊔ (d ⊓ f)) := by
  have hca : d ⊓ f ≤ d ⊔ (e ⊓ f) := inf_le_left.trans le_sup_left
  rw [← inf_sup_assoc_of_le e hca]

/-- In a modular lattice `L`, applying the modular law with `a = e`, `b = d`, and `c = e ⊓ f`
rewrites `(d ⊔ (e ⊓ f)) ⊓ e` as `(e ⊓ d) ⊔ (e ⊓ f)`. -/
theorem proof3_step_mod3 {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    birkhoffTop d e f ⊓ (((d ⊔ (e ⊓ f)) ⊓ e) ⊔ (d ⊓ f)) =
      birkhoffTop d e f ⊓ (((e ⊓ d) ⊔ (e ⊓ f)) ⊔ (d ⊓ f)) := by
  rw [inf_comm (d ⊔ (e ⊓ f)) e, ← inf_sup_assoc_of_le d inf_le_left]

/-- In any lattice `L`, commuting the inner meets identifies `((e ⊓ d) ⊔ (e ⊓ f)) ⊔ (d ⊓ f)` with
`birkhoffBot d e f`, and `birkhoffBot d e f ≤ birkhoffTop d e f` reduces the meet with
`birkhoffTop d e f` to `birkhoffBot d e f`. -/
theorem proof3_step_assoc_eq_p {L : Type*} [Lattice L] (d e f : L) :
    birkhoffTop d e f ⊓ (((e ⊓ d) ⊔ (e ⊓ f)) ⊔ (d ⊓ f)) = birkhoffBot d e f := by
  rw [inf_comm e d, inf_comm d f, ← birkhoffBot_def,
    inf_eq_right.mpr (birkhoffBot_le_birkhoffTop d e f)]

/-- Second shortcut proof that `birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f` in
any modular lattice `L`, chaining `proof3_step_def_uv` through `proof3_step_assoc_eq_p`. -/
theorem u_inf_v_eq_p_shortcut_two {L : Type*} [Lattice L] [IsModularLattice L] (d e f : L) :
    birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f = birkhoffBot d e f :=
  calc
    birkhoffAtom₁ d e f ⊓ birkhoffAtom₂ d e f
      = ((d ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) ⊓
          ((e ⊓ birkhoffTop d e f) ⊔ birkhoffBot d e f) :=
      proof3_step_def_uv d e f
    _ = (birkhoffTop d e f ⊓ (d ⊔ birkhoffBot d e f)) ⊓
          (birkhoffTop d e f ⊓ (e ⊔ birkhoffBot d e f)) :=
      proof3_step_modx2 d e f
    _ = birkhoffTop d e f ⊓ ((d ⊔ birkhoffBot d e f) ⊓ (e ⊔ birkhoffBot d e f)) :=
      proof3_step_com_assoc_idem d e f
    _ = birkhoffTop d e f ⊓ ((d ⊔ (e ⊓ f)) ⊓ (e ⊔ (d ⊓ f))) :=
      proof3_step_p_def_abs d e f
    _ = birkhoffTop d e f ⊓ (((d ⊔ (e ⊓ f)) ⊓ e) ⊔ (d ⊓ f)) :=
      proof3_step_mod2 d e f
    _ = birkhoffTop d e f ⊓ (((e ⊓ d) ⊔ (e ⊓ f)) ⊔ (d ⊓ f)) :=
      proof3_step_mod3 d e f
    _ = birkhoffBot d e f :=
      proof3_step_assoc_eq_p d e f

end Proof3

end

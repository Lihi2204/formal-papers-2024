module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Y. He, Mark Holmes, "All In: Give me
   your money!", arXiv:2410.15329, https://arxiv.org/abs/2410.15329. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15329.MILPReduction

/-!
# Symbolic Piecewise-Linear Expansion and Polyhedral Branch-and-Bound Certificates

This module provides a decidable rational/integer certificate checker for the exact
piecewise-constant round-`n` elimination formulas `h_n(x, y, z)` and cumulative differences
`Δ_n(x, y, z)` on homogeneous polyhedral cones in `ℝ³`, formalizing the exact MILP and `MeshItUp`
subproblem verification from Sections 3–5 of He and Holmes (`arXiv:2410.15329`).

## Main declarations

* `Papers.arxiv_2410_15329.LinForm`, `Papers.arxiv_2410_15329.LinAtom`: homogeneous integer
  linear forms `a x + b y + c z` and strict (`> 0`) / non-strict (`≥ 0`) linear atoms.
* `Papers.arxiv_2410_15329.SymTerm`, `Papers.arxiv_2410_15329.SymPoly`,
  `Papers.arxiv_2410_15329.symRoundElim`, `Papers.arxiv_2410_15329.symDeltaSum`: exact symbolic
  unrolling of `roundElimFormula n x y z` and `deltaSum n x y z` into finite sums of indicator
  terms over homogeneous polyhedral chambers.
* `Papers.arxiv_2410_15329.farkasValid`, `Papers.arxiv_2410_15329.farkasValid_unsat`:
  homogeneous integer Farkas infeasibility certificate checker and its soundness proof over `ℝ³`.
* `Papers.arxiv_2410_15329.pruneTerms`, `Papers.arxiv_2410_15329.pruneTerms_eval`: sound
  elimination of chamber terms whose guards are Farkas-infeasible on a base cone.
* `Papers.arxiv_2410_15329.BndCert`, `Papers.arxiv_2410_15329.BndCert.check`,
  `Papers.arxiv_2410_15329.BndCert.sound`: decidable polyhedral branch-and-bound lower-bound
  certificate checker and its soundness theorem over `ℝ³`.

## Source correspondence

* Section 3.1 & Section 4.1 (`\eqref{milp: reducedLP}`): polyhedral chamber
  decomposition, LP/Farkas infeasibility certificates, and branch-and-bound lower bounds
  (`BndCert.check`, `BndCert.sound`).
* `\eqref{h1}`, `\eqref{hrecursion}`, `\eqref{eqn:dn}`: symbolic expansion `symRoundElim`,
  `symDeltaSum`, and evaluation identities `symRoundElim_eval`, `symDeltaSum_eval`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_15329

/-! ### 1. Homogeneous integer linear forms and atoms -/

/-- A homogeneous integer linear form `a x + b y + c z` on `ℝ³`. -/
structure LinForm where
  /-- Coefficient of `x`. -/
  a : ℤ
  /-- Coefficient of `y`. -/
  b : ℤ
  /-- Coefficient of `z`. -/
  c : ℤ
deriving DecidableEq, Repr

/-- Real evaluation `(a : ℝ) * x + (b : ℝ) * y + (c : ℝ) * z` of a `LinForm`. -/
@[expose] def LinForm.eval (l : LinForm) (x y z : ℝ) : ℝ :=
  (l.a : ℝ) * x + (l.b : ℝ) * y + (l.c : ℝ) * z

/-- Zero linear form. -/
@[expose] def LinForm.zero : LinForm :=
  ⟨0, 0, 0⟩

/-- Sum of two linear forms. -/
@[expose] def LinForm.add (l₁ l₂ : LinForm) : LinForm :=
  ⟨l₁.a + l₂.a, l₁.b + l₂.b, l₁.c + l₂.c⟩

/-- Difference of two linear forms. -/
@[expose] def LinForm.sub (l₁ l₂ : LinForm) : LinForm :=
  ⟨l₁.a - l₂.a, l₁.b - l₂.b, l₁.c - l₂.c⟩

/-- Integer scalar multiple of a linear form. -/
@[expose] def LinForm.smul (k : ℤ) (l : LinForm) : LinForm :=
  ⟨k * l.a, k * l.b, k * l.c⟩

/-- Composition `l(fx, fy, fz)` of a linear form with three linear coordinate forms. -/
@[expose] def LinForm.subst (l fx fy fz : LinForm) : LinForm :=
  ⟨l.a * fx.a + l.b * fy.a + l.c * fz.a,
   l.a * fx.b + l.b * fy.b + l.c * fz.b,
   l.a * fx.c + l.b * fy.c + l.c * fz.c⟩

@[simp]
lemma LinForm.eval_zero (x y z : ℝ) : LinForm.zero.eval x y z = 0 := by
  simp [LinForm.eval, LinForm.zero]

@[simp]
lemma LinForm.eval_add (l₁ l₂ : LinForm) (x y z : ℝ) :
    (l₁.add l₂).eval x y z = l₁.eval x y z + l₂.eval x y z := by
  simp only [LinForm.eval, LinForm.add, Int.cast_add]
  ring

@[simp]
lemma LinForm.eval_sub (l₁ l₂ : LinForm) (x y z : ℝ) :
    (l₁.sub l₂).eval x y z = l₁.eval x y z - l₂.eval x y z := by
  simp only [LinForm.eval, LinForm.sub, Int.cast_sub]
  ring

@[simp]
lemma LinForm.eval_smul (k : ℤ) (l : LinForm) (x y z : ℝ) :
    (l.smul k).eval x y z = (k : ℝ) * l.eval x y z := by
  simp only [LinForm.eval, LinForm.smul, Int.cast_mul]
  ring

@[simp]
lemma LinForm.eval_subst (l fx fy fz : LinForm) (x y z : ℝ) :
    (l.subst fx fy fz).eval x y z = l.eval (fx.eval x y z) (fy.eval x y z) (fz.eval x y z) := by
  simp only [LinForm.eval, LinForm.subst, Int.cast_add, Int.cast_mul]
  ring

/-- A homogeneous strict (`l > 0`) or non-strict (`l ≥ 0`) integer linear inequality. -/
inductive LinAtom where
  | pos (l : LinForm)
  | nonneg (l : LinForm)
deriving DecidableEq, Repr

/-- Underlying `LinForm` of a `LinAtom`. -/
@[expose] def LinAtom.form : LinAtom → LinForm
  | .pos l => l
  | .nonneg l => l

/-- Semantics of a `LinAtom` at `(x, y, z) ∈ ℝ³`. -/
@[expose] def LinAtom.holds (x y z : ℝ) : LinAtom → Prop
  | .pos l => 0 < l.eval x y z
  | .nonneg l => 0 ≤ l.eval x y z

/-- Defining equation for `LinForm.eval`. -/
lemma LinForm.eval_def (l : LinForm) (x y z : ℝ) :
    l.eval x y z = (l.a : ℝ) * x + (l.b : ℝ) * y + (l.c : ℝ) * z := rfl

/-- Semantics of a strict `LinAtom.pos` constraint. -/
lemma LinAtom.holds_pos (l : LinForm) (x y z : ℝ) :
    (LinAtom.pos l).holds x y z ↔ 0 < l.eval x y z := Iff.rfl

/-- Semantics of a non-strict `LinAtom.nonneg` constraint. -/
lemma LinAtom.holds_nonneg (l : LinForm) (x y z : ℝ) :
    (LinAtom.nonneg l).holds x y z ↔ 0 ≤ l.eval x y z := Iff.rfl

/-- Logical negation of a `LinAtom`, represented as another `LinAtom`. -/
@[expose] def LinAtom.negate : LinAtom → LinAtom
  | .pos l => .nonneg (l.smul (-1))
  | .nonneg l => .pos (l.smul (-1))

lemma LinAtom.holds_negate_iff (a : LinAtom) (x y z : ℝ) :
    a.negate.holds x y z ↔ ¬a.holds x y z := by
  cases a with
  | pos l =>
    simp only [LinAtom.negate, LinAtom.holds, LinForm.eval_smul, Int.cast_neg, Int.cast_one]
    constructor <;> intro h <;> linarith
  | nonneg l =>
    simp only [LinAtom.negate, LinAtom.holds, LinForm.eval_smul, Int.cast_neg, Int.cast_one]
    constructor <;> intro h <;> linarith

/-- Pullback of a `LinAtom` along a linear endomorphism `(fx, fy, fz)`. -/
@[expose] def LinAtom.subst (fx fy fz : LinForm) : LinAtom → LinAtom
  | .pos l => .pos (l.subst fx fy fz)
  | .nonneg l => .nonneg (l.subst fx fy fz)

@[simp]
lemma LinAtom.holds_subst (fx fy fz : LinForm) (a : LinAtom) (x y z : ℝ) :
    (a.subst fx fy fz).holds x y z ↔ a.holds (fx.eval x y z) (fy.eval x y z) (fz.eval x y z) := by
  cases a <;> simp [LinAtom.subst, LinAtom.holds]

/-! ### 2. Symbolic piecewise-constant linear functions (`SymPoly`) -/

/-- Single chamber indicator term: evaluates to `(val : ℝ) / 1296` if all atoms in `conds` hold,
and `0` otherwise. -/
structure SymTerm where
  /-- Conjunction of homogeneous linear constraints defining the chamber. -/
  conds : List LinAtom
  /-- Integer numerator in units of `1 / 1296` on the chamber. -/
  val : ℤ
deriving DecidableEq, Repr

/-- Real value of a `SymTerm` at `(x, y, z) ∈ ℝ³`. -/
@[expose] noncomputable def SymTerm.eval (t : SymTerm) (x y z : ℝ) : ℝ := by
  classical exact if ∀ a ∈ t.conds, a.holds x y z then (t.val : ℝ) / 1296 else 0

/-- A finite sum of `SymTerm`s representing a piecewise-constant function on homogeneous
polyhedral chambers. -/
abbrev SymPoly := List SymTerm

/-- Real value of a `SymPoly` at `(x, y, z) ∈ ℝ³`. -/
@[expose] noncomputable def SymPoly.eval (P : SymPoly) (x y z : ℝ) : ℝ :=
  (P.map fun t ↦ t.eval x y z).sum

/-- Scale every term of a `SymPoly` by `c : ℤ`. -/
@[expose] def SymPoly.scale (c : ℤ) (P : SymPoly) : SymPoly :=
  P.map fun t ↦ ⟨t.conds, c * t.val⟩

/-- Defining equation for `SymPoly.scale`. -/
lemma SymPoly.scale_def (c : ℤ) (P : SymPoly) :
    P.scale c = P.map fun t ↦ ⟨t.conds, c * t.val⟩ := rfl

/-- Sum of two `SymPoly`s. -/
@[expose] def SymPoly.add (P Q : SymPoly) : SymPoly :=
  P ++ Q

/-- Defining equation for `SymPoly.add`. -/
lemma SymPoly.add_def (P Q : SymPoly) : P.add Q = P ++ Q := rfl

/-- Difference of two `SymPoly`s. -/
@[expose] def SymPoly.sub (P Q : SymPoly) : SymPoly :=
  P ++ Q.scale (-1)

/-- Restrict every term of a `SymPoly` by prepending extra chamber conditions `cs`. -/
@[expose] def SymPoly.guard (cs : List LinAtom) (P : SymPoly) : SymPoly :=
  P.map fun t ↦ ⟨cs ++ t.conds, t.val⟩

/-- Defining equation for `SymPoly.guard`. -/
lemma SymPoly.guard_def (cs : List LinAtom) (P : SymPoly) :
    P.guard cs = P.map fun t ↦ ⟨cs ++ t.conds, t.val⟩ := rfl

/-- Pull back a `SymPoly` along a linear map `(fx, fy, fz)`. -/
@[expose] def SymPoly.subst (fx fy fz : LinForm) (P : SymPoly) : SymPoly :=
  P.map fun t ↦ ⟨t.conds.map (LinAtom.subst fx fy fz), t.val⟩

/-- Defining equation for `SymPoly.subst`. -/
lemma SymPoly.subst_def (fx fy fz : LinForm) (P : SymPoly) :
    P.subst fx fy fz = P.map fun t ↦ ⟨t.conds.map (LinAtom.subst fx fy fz), t.val⟩ := rfl

@[simp]
lemma SymPoly.eval_nil (x y z : ℝ) : SymPoly.eval [] x y z = 0 := rfl

@[simp]
lemma SymPoly.eval_cons (t : SymTerm) (P : SymPoly) (x y z : ℝ) :
    SymPoly.eval (t :: P) x y z = t.eval x y z + P.eval x y z := rfl

@[simp]
lemma SymPoly.eval_add (P Q : SymPoly) (x y z : ℝ) :
    (P.add Q).eval x y z = P.eval x y z + Q.eval x y z := by
  simp [SymPoly.eval, SymPoly.add, List.map_append, List.sum_append]

@[simp]
lemma SymPoly.eval_scale (c : ℤ) (P : SymPoly) (x y z : ℝ) :
    (P.scale c).eval x y z = (c : ℝ) * P.eval x y z := by
  induction P with
  | nil => simp [SymPoly.scale, SymPoly.eval]
  | cons t P ih =>
    change ({ conds := t.conds, val := c * t.val } : SymTerm).eval x y z +
        SymPoly.eval (SymPoly.scale c P) x y z =
      (c : ℝ) * (t.eval x y z + SymPoly.eval P x y z)
    rw [ih]
    simp only [SymTerm.eval, Int.cast_mul]
    split_ifs <;> ring

@[simp]
lemma SymPoly.eval_sub (P Q : SymPoly) (x y z : ℝ) :
    (P.sub Q).eval x y z = P.eval x y z - Q.eval x y z := by
  change (P.add (Q.scale (-1))).eval x y z = P.eval x y z - Q.eval x y z
  rw [SymPoly.eval_add, SymPoly.eval_scale]
  simp only [Int.cast_neg, Int.cast_one]
  ring

lemma SymPoly.eval_guard (cs : List LinAtom) (P : SymPoly) (x y z : ℝ)
    [Decidable (∀ a ∈ cs, a.holds x y z)] :
    (P.guard cs).eval x y z = if ∀ a ∈ cs, a.holds x y z then P.eval x y z else 0 := by
  classical
  induction P with
  | nil => simp [SymPoly.guard]
  | cons t P ih =>
    change ({ conds := cs ++ t.conds, val := t.val } : SymTerm).eval x y z +
        SymPoly.eval (SymPoly.guard cs P) x y z = _
    rw [ih]
    simp only [SymTerm.eval, List.mem_append]
    by_cases hcs : ∀ a ∈ cs, a.holds x y z
    · have hall : (∀ a : LinAtom, a ∈ cs ∨ a ∈ t.conds → a.holds x y z) ↔
          (∀ a ∈ t.conds, a.holds x y z) :=
        ⟨fun h a ha ↦ h a (Or.inr ha), fun h a ha ↦ ha.elim (hcs a) (h a)⟩
      split_ifs <;> simp_all [SymTerm.eval]
    · have h1 : ¬∀ a : LinAtom, a ∈ cs ∨ a ∈ t.conds → a.holds x y z :=
        fun h ↦ hcs fun a ha ↦ h a (Or.inl ha)
      split_ifs; simp_all

lemma SymPoly.eval_subst (fx fy fz : LinForm) (P : SymPoly) (x y z : ℝ) :
    (P.subst fx fy fz).eval x y z = P.eval (fx.eval x y z) (fy.eval x y z) (fz.eval x y z) := by
  classical
  induction P with
  | nil => simp [SymPoly.subst]
  | cons t P ih =>
    change ({ conds := t.conds.map (LinAtom.subst fx fy fz), val := t.val } : SymTerm).eval x y z +
        SymPoly.eval (SymPoly.subst fx fy fz P) x y z =
      t.eval (fx.eval x y z) (fy.eval x y z) (fz.eval x y z) +
        SymPoly.eval P (fx.eval x y z) (fy.eval x y z) (fz.eval x y z)
    rw [ih]
    simp only [SymTerm.eval, List.mem_map]
    have hiff : (∀ a : LinAtom, (∃ b ∈ t.conds, b.subst fx fy fz = a) → a.holds x y z) ↔
        (∀ b ∈ t.conds, b.holds (fx.eval x y z) (fy.eval x y z) (fz.eval x y z)) := by
      constructor
      · intro h b hb
        exact (LinAtom.holds_subst fx fy fz b x y z).mp (h _ ⟨b, hb, rfl⟩)
      · rintro h _ ⟨b, hb, rfl⟩
        exact (LinAtom.holds_subst fx fy fz b x y z).mpr (h b hb)
    split_ifs <;> simp_all

/-- Scaled symbolic unrolling of `roundElimFormula n x y z` in units of `1 / 1296`, carrying
numerator weight `s` at round `1` (where `6 ^ (n - 1) ∣ s`). -/
@[expose] def symRoundElimScaled : ℕ → ℤ → SymPoly
  | 0, _ => []
  | 1, s =>
      let lx : LinForm := ⟨1, 0, 0⟩
      let ly : LinForm := ⟨0, 1, 0⟩
      let lz : LinForm := ⟨0, 0, 1⟩
      [⟨[.pos lx, .pos ly, .pos lz, .nonneg (ly.sub lx)], s⟩,
       ⟨[.pos lx, .pos ly, .pos lz, .nonneg (lz.sub lx)], s⟩]
  | n + 2, s =>
      let lx : LinForm := ⟨1, 0, 0⟩
      let ly : LinForm := ⟨0, 1, 0⟩
      let lz : LinForm := ⟨0, 0, 1⟩
      let prev := symRoundElimScaled (n + 1) (s / 6)
      let p1 := prev.subst ⟨2, 0, 0⟩ ⟨-1, 1, 0⟩ ⟨0, 0, 1⟩
      let p2 := prev.subst ⟨2, 0, 0⟩ ⟨0, 1, 0⟩ ⟨-1, 0, 1⟩
      let p3 := prev.subst ⟨1, -1, 0⟩ ⟨0, 2, 0⟩ ⟨0, 0, 1⟩
      let p4 := prev.subst ⟨1, 0, 0⟩ ⟨0, 2, 0⟩ ⟨0, -1, 1⟩
      let p5 := prev.subst ⟨1, 0, -1⟩ ⟨0, 1, 0⟩ ⟨0, 0, 2⟩
      let p6 := prev.subst ⟨1, 0, 0⟩ ⟨0, 1, -1⟩ ⟨0, 0, 2⟩
      (((((p1.add p2).add p3).add p4).add p5).add p6).guard [.pos lx, .pos ly, .pos lz]

/-- Recursive equation for `symRoundElimScaled (n + 2) s`. -/
lemma symRoundElimScaled_succ_succ (n : ℕ) (s : ℤ) :
    symRoundElimScaled (n + 2) s =
      let lx : LinForm := ⟨1, 0, 0⟩
      let ly : LinForm := ⟨0, 1, 0⟩
      let lz : LinForm := ⟨0, 0, 1⟩
      let prev := symRoundElimScaled (n + 1) (s / 6)
      let p1 := prev.subst ⟨2, 0, 0⟩ ⟨-1, 1, 0⟩ ⟨0, 0, 1⟩
      let p2 := prev.subst ⟨2, 0, 0⟩ ⟨0, 1, 0⟩ ⟨-1, 0, 1⟩
      let p3 := prev.subst ⟨1, -1, 0⟩ ⟨0, 2, 0⟩ ⟨0, 0, 1⟩
      let p4 := prev.subst ⟨1, 0, 0⟩ ⟨0, 2, 0⟩ ⟨0, -1, 1⟩
      let p5 := prev.subst ⟨1, 0, -1⟩ ⟨0, 1, 0⟩ ⟨0, 0, 2⟩
      let p6 := prev.subst ⟨1, 0, 0⟩ ⟨0, 1, -1⟩ ⟨0, 0, 2⟩
      (((((p1.add p2).add p3).add p4).add p5).add p6).guard [.pos lx, .pos ly, .pos lz] := rfl

/-- Symbolic unrolling of `roundElimFormula n x y z` into a `SymPoly` (exact for `n ≤ 4`). -/
@[expose] def symRoundElim (n : ℕ) : SymPoly :=
  symRoundElimScaled n 216

/-- Defining equation for `symRoundElim`. -/
lemma symRoundElim_def (n : ℕ) : symRoundElim n = symRoundElimScaled n 216 := rfl

private theorem symRoundElimScaled_eval (n : ℕ) (s : ℤ) (hdvd : (6 : ℤ) ^ (n - 1) ∣ s)
    (x y z : ℝ) :
    (symRoundElimScaled n s).eval x y z = ((s : ℝ) / 216) * roundElimFormula n x y z := by
  classical
  induction n generalizing s x y z with
  | zero => simp [symRoundElimScaled, roundElimFormula_zero]
  | succ m ih =>
    cases m with
    | zero =>
      simp only [symRoundElimScaled, SymPoly.eval_cons, SymPoly.eval_nil, Nat.zero_add,
        roundElimFormula_one]
      rw [SymTerm.eval, SymTerm.eval]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        LinAtom.holds, LinForm.eval, LinForm.sub, Int.cast_one, Int.cast_zero]
      by_cases hpos : 0 < x ∧ 0 < y ∧ 0 < z
      · obtain ⟨hx, hy, hz⟩ := hpos
        have hx' : 0 < (1 : ℝ) * x + 0 * y + 0 * z := by linarith
        have hy' : 0 < (0 : ℝ) * x + 1 * y + 0 * z := by linarith
        have hz' : 0 < (0 : ℝ) * x + 0 * y + 1 * z := by linarith
        have hxy : (0 ≤ ((0 - 1 : ℤ) : ℝ) * x + ((1 - 0 : ℤ) : ℝ) * y + ((0 - 0 : ℤ) : ℝ) * z) ↔
            x ≤ y := by norm_num
        have hxz : (0 ≤ ((0 - 1 : ℤ) : ℝ) * x + ((0 - 0 : ℤ) : ℝ) * y + ((1 - 0 : ℤ) : ℝ) * z) ↔
            x ≤ z := by norm_num
        simp only [hx', hy', hz', hxy, hxz, hx, hy, hz, true_and, and_self, ↓reduceIte]
        split_ifs <;> ring
      · have hnot : ¬(0 < (1 : ℝ) * x + 0 * y + 0 * z ∧
            0 < (0 : ℝ) * x + 1 * y + 0 * z ∧ 0 < (0 : ℝ) * x + 0 * y + 1 * z) := by
          intro ⟨h1, h2, h3⟩; exact hpos ⟨by linarith, by linarith, by linarith⟩
        have h1 : ¬(0 < (1 : ℝ) * x + 0 * y + 0 * z ∧
            0 < (0 : ℝ) * x + 1 * y + 0 * z ∧ 0 < (0 : ℝ) * x + 0 * y + 1 * z ∧
            0 ≤ ((0 - 1 : ℤ) : ℝ) * x + ((1 - 0 : ℤ) : ℝ) * y + ((0 - 0 : ℤ) : ℝ) * z) :=
          fun h ↦ hnot ⟨h.1, h.2.1, h.2.2.1⟩
        have h2 : ¬(0 < (1 : ℝ) * x + 0 * y + 0 * z ∧
            0 < (0 : ℝ) * x + 1 * y + 0 * z ∧ 0 < (0 : ℝ) * x + 0 * y + 1 * z ∧
            0 ≤ ((0 - 1 : ℤ) : ℝ) * x + ((0 - 0 : ℤ) : ℝ) * y + ((1 - 0 : ℤ) : ℝ) * z) :=
          fun h ↦ hnot ⟨h.1, h.2.1, h.2.2.1⟩
        simp only [h1, h2, hpos, ↓reduceIte, add_zero, mul_zero]
    | succ k =>
      have hdvd' : (6 : ℤ) ^ (k + 1) ∣ s := by simpa using hdvd
      have hdvd6 : (6 : ℤ) ∣ s := dvd_trans ⟨(6 : ℤ) ^ k, by ring⟩ hdvd'
      have hdvd_next : (6 : ℤ) ^ (k + 1 - 1) ∣ s / 6 := by
        rcases hdvd' with ⟨q, rfl⟩
        have hpow : (6 : ℤ) ^ (k + 1) = 6 * (6 : ℤ) ^ k := by ring
        rw [hpow, mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
        exact ⟨q, by simp⟩
      have hcast6 : ((s / 6 : ℤ) : ℝ) = (s : ℝ) / 6 := by
        rcases hdvd6 with ⟨q, rfl⟩
        rw [Int.mul_ediv_cancel_left _ (by decide)]
        push_cast
        ring
      simp only [symRoundElimScaled, SymPoly.eval_guard, SymPoly.eval_add,
        SymPoly.eval_subst, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, LinAtom.holds, LinForm.eval, Int.cast_one, Int.cast_zero,
        Nat.add_assoc, roundElimFormula_succ_succ]
      by_cases hpos : 0 < x ∧ 0 < y ∧ 0 < z
      · obtain ⟨hx, hy, hz⟩ := hpos
        have hx' : 0 < (1 : ℝ) * x + 0 * y + 0 * z := by linarith
        have hy' : 0 < (0 : ℝ) * x + 1 * y + 0 * z := by linarith
        have hz' : 0 < (0 : ℝ) * x + 0 * y + 1 * z := by linarith
        simp only [hx', hy', hz', hx, hy, hz, and_self, ↓reduceIte]
        rw [ih (s / 6) hdvd_next, ih (s / 6) hdvd_next, ih (s / 6) hdvd_next,
          ih (s / 6) hdvd_next, ih (s / 6) hdvd_next, ih (s / 6) hdvd_next, hcast6]
        have e1 : ((2 : ℤ) : ℝ) * x + 0 * y + 0 * z = 2 * x := by norm_num
        have e2 : ((-1 : ℤ) : ℝ) * x + 1 * y + 0 * z = y - x := by norm_num; ring
        have e3 : (0 : ℝ) * x + 1 * y + 0 * z = y := by ring
        have e4 : (0 : ℝ) * x + 0 * y + 1 * z = z := by ring
        have e5 : ((-1 : ℤ) : ℝ) * x + 0 * y + 1 * z = z - x := by norm_num; ring
        have e6 : (1 : ℝ) * x + ((-1 : ℤ) : ℝ) * y + 0 * z = x - y := by norm_num; ring
        have e7 : (0 : ℝ) * x + ((2 : ℤ) : ℝ) * y + 0 * z = 2 * y := by norm_num
        have e8 : (1 : ℝ) * x + 0 * y + 0 * z = x := by ring
        have e9 : (0 : ℝ) * x + ((-1 : ℤ) : ℝ) * y + 1 * z = z - y := by norm_num; ring
        have e10 : (1 : ℝ) * x + 0 * y + ((-1 : ℤ) : ℝ) * z = x - z := by norm_num; ring
        have e11 : (0 : ℝ) * x + 0 * y + ((2 : ℤ) : ℝ) * z = 2 * z := by norm_num
        have e12 : (0 : ℝ) * x + 1 * y + ((-1 : ℤ) : ℝ) * z = y - z := by norm_num; ring
        rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
        ring
      · have hnot : ¬(0 < (1 : ℝ) * x + 0 * y + 0 * z ∧
            0 < (0 : ℝ) * x + 1 * y + 0 * z ∧ 0 < (0 : ℝ) * x + 0 * y + 1 * z) := by
          intro ⟨h1, h2, h3⟩; exact hpos ⟨by linarith, by linarith, by linarith⟩
        simp only [hnot, hpos, ↓reduceIte, mul_zero]

/-- Exact agreement between `(symRoundElim n).eval x y z` and `roundElimFormula n x y z` for
`n ≤ 4`. -/
theorem symRoundElim_eval (n : ℕ) (hn : n ≤ 4) (x y z : ℝ) :
    (symRoundElim n).eval x y z = roundElimFormula n x y z := by
  have hdvd : (6 : ℤ) ^ (n - 1) ∣ 216 := by
    interval_cases n <;> decide
  rw [symRoundElim, symRoundElimScaled_eval n 216 hdvd x y z]
  norm_num

/-- Symbolic representation of `deltaSum n x y z = ∑_{j=1}^n (h_j(x, y, z) - h_j(y, x, z))`. -/
@[expose] def symDeltaSum : ℕ → SymPoly
  | 0 => []
  | n + 1 =>
      let h := symRoundElim (n + 1)
      let hSwap := h.subst ⟨0, 1, 0⟩ ⟨1, 0, 0⟩ ⟨0, 0, 1⟩
      (symDeltaSum n).add (h.sub hSwap)

/-- Exact agreement between `(symDeltaSum n).eval x y z` and `deltaSum n x y z` for `n ≤ 4`. -/
theorem symDeltaSum_eval (n : ℕ) (hn : n ≤ 4) (x y z : ℝ) :
    (symDeltaSum n).eval x y z = deltaSum n x y z := by
  induction n with
  | zero => simp [symDeltaSum, deltaSum_def]
  | succ m ih =>
    have hm : m ≤ 4 := Nat.le_of_succ_le hn
    simp only [symDeltaSum, SymPoly.eval_add, SymPoly.eval_sub, SymPoly.eval_subst, ih hm,
      symRoundElim_eval (m + 1) hn, deltaSum_def, Finset.sum_range_succ, LinForm.eval]
    have hy : ((0 : ℤ) : ℝ) * x + ((1 : ℤ) : ℝ) * y + ((0 : ℤ) : ℝ) * z = y := by norm_num
    have hx : ((1 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y + ((0 : ℤ) : ℝ) * z = x := by norm_num
    have hz : ((0 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) * y + ((1 : ℤ) : ℝ) * z = z := by norm_num
    rw [hy, hx, hz]
    ring

/-! ### 3. Homogeneous integer Farkas infeasibility verifier and branch-and-bound certificates -/

/-- Exposed decidable equality on `LinForm` reducing directly to integer equality. -/
@[expose] def LinForm.beq (l₁ l₂ : LinForm) : Bool :=
  decide (l₁.a = l₂.a) && decide (l₁.b = l₂.b) && decide (l₁.c = l₂.c)

/-- Equivalence between `LinForm.beq` and propositional equality. -/
lemma LinForm.beq_iff (l₁ l₂ : LinForm) : l₁.beq l₂ = true ↔ l₁ = l₂ := by
  cases l₁; cases l₂
  simp [LinForm.beq, and_assoc]

/-- Exposed decidable equality on `LinAtom` reducing directly to `LinForm.beq`. -/
@[expose] def LinAtom.beq : LinAtom → LinAtom → Bool
  | .pos l₁, .pos l₂ => l₁.beq l₂
  | .nonneg l₁, .nonneg l₂ => l₁.beq l₂
  | _, _ => false

/-- Equivalence between `LinAtom.beq` and propositional equality. -/
lemma LinAtom.beq_iff (a₁ a₂ : LinAtom) : a₁.beq a₂ = true ↔ a₁ = a₂ := by
  cases a₁ <;> cases a₂ <;> simp [LinAtom.beq, LinForm.beq_iff]

/-- Decidable check that a natural-number linear combination `farkas : List (ℕ × LinAtom)` of atoms
in `ctx` vanishes identically as a `ℤ`-linear form and puts positive weight on at least one strict
(`LinAtom.pos`) atom. -/
@[expose] def farkasValid (ctx : List LinAtom) (farkas : List (ℕ × LinAtom)) : Bool :=
  let allValid := farkas.all fun p ↦ ctx.any fun b ↦ b.beq p.2
  let sumForm := farkas.foldl (fun acc p ↦ acc.add (p.2.form.smul (p.1 : ℤ))) LinForm.zero
  let strictWeight : ℕ := farkas.foldl (fun acc p ↦
    match p.2 with
    | .pos _ => acc + p.1
    | .nonneg _ => acc) 0
  allValid && sumForm.beq LinForm.zero && decide (0 < strictWeight)

private lemma foldl_add_smul_eval (l : List (ℕ × LinAtom)) (init : LinForm) (x y z : ℝ) :
    (l.foldl (fun acc p ↦ acc.add (p.2.form.smul (p.1 : ℤ))) init).eval x y z =
      init.eval x y z + (l.map fun p ↦ (p.1 : ℝ) * p.2.form.eval x y z).sum := by
  induction l generalizing init with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, LinForm.eval_add, LinForm.eval_smul, Int.cast_natCast,
      List.map_cons, List.sum_cons]
    ring

private lemma foldl_strictWeight_cast (l : List (ℕ × LinAtom)) (init : ℕ) :
    ((l.foldl (fun acc p ↦ match p.2 with | .pos _ => acc + p.1 | .nonneg _ => acc) init : ℕ) : ℝ) =
      (init : ℝ) + (l.map fun p ↦ match p.2 with | .pos _ => (p.1 : ℝ) | .nonneg _ => 0).sum := by
  induction l generalizing init with
  | nil => simp
  | cons p l ih =>
    cases hp : p.2 with
    | pos f =>
      simp only [List.foldl_cons, hp, ih, Nat.cast_add, List.map_cons, List.sum_cons]
      ring
    | nonneg f =>
      simp only [List.foldl_cons, hp, ih, List.map_cons, List.sum_cons]
      ring

private lemma weighted_sum_ge_strict_sum (l : List (ℕ × LinAtom)) (x y z : ℝ)
    (hh : ∀ p ∈ l, p.2.holds x y z) :
    ∀ {ε : ℝ}, 0 < ε →
      (∀ p ∈ l, match p.2 with | .pos _ => ε ≤ p.2.form.eval x y z | .nonneg _ => True) →
      ε * (l.map fun p ↦ match p.2 with | .pos _ => (p.1 : ℝ) | .nonneg _ => 0).sum ≤
        (l.map fun p ↦ (p.1 : ℝ) * p.2.form.eval x y z).sum := by
  induction l with
  | nil => intro ε _ _; simp
  | cons p l ih =>
    intro ε hε hpos
    simp only [List.map_cons, List.sum_cons, mul_add]
    have hw0 : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
    have hh0 : p.2.holds x y z := hh p (List.mem_cons_self ..)
    have hrest := ih (fun q hq ↦ hh q (List.mem_cons_of_mem _ hq)) hε
      (fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq))
    have hp0 := hpos p (List.mem_cons_self ..)
    rcases p with ⟨w, a⟩
    cases a with
    | pos f =>
      change ε ≤ f.eval x y z at hp0
      change ε * (w : ℝ) +
          ε * (l.map fun p ↦ match p.2 with | .pos _ => (p.1 : ℝ) | .nonneg _ => 0).sum ≤
        (w : ℝ) * f.eval x y z + (l.map fun p ↦ (p.1 : ℝ) * p.2.form.eval x y z).sum
      have hmul : ε * (w : ℝ) ≤ (w : ℝ) * f.eval x y z := by
        rw [mul_comm ε]
        exact mul_le_mul_of_nonneg_left hp0 hw0
      linarith
    | nonneg f =>
      change 0 ≤ f.eval x y z at hh0
      change ε * 0 +
          ε * (l.map fun p ↦ match p.2 with | .pos _ => (p.1 : ℝ) | .nonneg _ => 0).sum ≤
        (w : ℝ) * f.eval x y z + (l.map fun p ↦ (p.1 : ℝ) * p.2.form.eval x y z).sum
      have hmul : 0 ≤ (w : ℝ) * f.eval x y z := mul_nonneg hw0 hh0
      linarith

/-- Soundness of `farkasValid`: if `farkasValid ctx farkas = true`, then no `(x, y, z) ∈ ℝ³`
can simultaneously satisfy every atom in `ctx`. -/
theorem farkasValid_unsat {ctx : List LinAtom} {farkas : List (ℕ × LinAtom)}
    (hvalid : farkasValid ctx farkas = true) {x y z : ℝ}
    (hctx : ∀ a ∈ ctx, a.holds x y z) : False := by
  simp only [farkasValid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    LinAtom.beq_iff, LinForm.beq_iff, decide_eq_true_eq] at hvalid
  obtain ⟨⟨hall, hform⟩, hstrict⟩ := hvalid
  have hh : ∀ p ∈ farkas, p.2.holds x y z := by
    intro p hp
    obtain ⟨b, hb_ctx, hbp⟩ := hall p hp
    rw [← hbp]
    exact hctx b hb_ctx
  have hsum0 : (farkas.map fun p ↦ (p.1 : ℝ) * p.2.form.eval x y z).sum = 0 := by
    have hev := foldl_add_smul_eval farkas LinForm.zero x y z
    rw [hform, LinForm.eval_zero, zero_add] at hev
    exact hev.symm
  have hsw :
      0 < (farkas.map fun p ↦ match p.2 with | .pos _ => (p.1 : ℝ) | .nonneg _ => 0).sum := by
    have hcast := foldl_strictWeight_cast farkas 0
    rw [Nat.cast_zero, zero_add] at hcast
    rw [← hcast]
    exact Nat.cast_pos.mpr hstrict
  let strictVals : List ℝ := farkas.filterMap fun p ↦
    match p.2 with | .pos f => some (f.eval x y z) | .nonneg _ => none
  let ε : ℝ := strictVals.foldr min 1
  have hε_pos : 0 < ε := by
    have hmem : ∀ v ∈ strictVals, 0 < v := by
      intro v hv
      simp only [strictVals, List.mem_filterMap] at hv
      obtain ⟨p, hp, hmatch⟩ := hv
      have hhp := hh p hp
      cases hp2 : p.2 with
      | pos f =>
        rw [hp2] at hmatch hhp
        injection hmatch with hfv
        rw [← hfv]
        exact hhp
      | nonneg f =>
        rw [hp2] at hmatch
        cases hmatch
    suffices h : ∀ l : List ℝ, (∀ v ∈ l, 0 < v) → 0 < l.foldr min 1 from h strictVals hmem
    intro l hl
    induction l with
    | nil => exact zero_lt_one
    | cons v l ihl =>
      simp only [List.foldr_cons, lt_min_iff]
      exact ⟨hl v (List.mem_cons_self ..), ihl fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)⟩
  have hpos_eps : ∀ p ∈ farkas,
      match p.2 with | .pos _ => ε ≤ p.2.form.eval x y z | .nonneg _ => True := by
    intro p hp
    cases hp2 : p.2 with
    | pos f =>
      have hv_mem : f.eval x y z ∈ strictVals := by
        simp only [strictVals, List.mem_filterMap]
        exact ⟨p, hp, by simp [hp2]⟩
      suffices h : ∀ l : List ℝ, ∀ v ∈ l, l.foldr min 1 ≤ v from h strictVals _ hv_mem
      intro l v hv
      induction l with
      | nil => cases hv
      | cons u l ihl =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ihl hv')
    | nonneg f => trivial
  have hbound := weighted_sum_ge_strict_sum farkas x y z hh hε_pos hpos_eps
  have hmul_pos : 0 < ε *
      (farkas.map fun p ↦ match p.2 with | .pos _ => (p.1 : ℝ) | .nonneg _ => 0).sum :=
    mul_pos hε_pos hsw
  linarith

/-! ### 4. Sound pruning of base-cone-infeasible chamber terms -/

/-- Drop terms `t` from `P` that carry a witness `some (a, fk)` proving `a ∈ t.conds` is
Farkas-infeasible on `ctx`. -/
@[expose] def pruneTerms (ctx : List LinAtom) :
    SymPoly → List (Option (LinAtom × List (ℕ × LinAtom))) → SymPoly
  | [], _ => []
  | t :: P, none :: ws => t :: pruneTerms ctx P ws
  | t :: P, some (a, fk) :: ws =>
      if (t.conds.any fun b ↦ b.beq a) && farkasValid (a :: ctx) fk then
        pruneTerms ctx P ws
      else
        t :: pruneTerms ctx P ws
  | P, [] => P

/-- Soundness of `pruneTerms`: on any `(x, y, z) ∈ ℝ³` satisfying `ctx`, `pruneTerms ctx P ws`
evaluates to the exact same real number as `P`. -/
theorem pruneTerms_eval (ctx : List LinAtom) (P : SymPoly)
    (ws : List (Option (LinAtom × List (ℕ × LinAtom)))) {x y z : ℝ}
    (hctx : ∀ a ∈ ctx, a.holds x y z) :
    (pruneTerms ctx P ws).eval x y z = P.eval x y z := by
  induction P generalizing ws with
  | nil => simp [pruneTerms]
  | cons t P ih =>
    cases ws with
    | nil => simp [pruneTerms]
    | cons w ws =>
      cases w with
      | none =>
        simp only [pruneTerms, SymPoly.eval_cons]
        rw [ih]
      | some af =>
        rcases af with ⟨a, fk⟩
        simp only [pruneTerms]
        split_ifs with hchk
        · simp only [Bool.and_eq_true, List.any_eq_true, LinAtom.beq_iff] at hchk
          obtain ⟨⟨b, hb_mem, rfl⟩, hfk⟩ := hchk
          simp only [SymPoly.eval_cons]
          have ht0 : t.eval x y z = 0 := by
            rw [SymTerm.eval]
            split_ifs with ht
            · exfalso
              refine farkasValid_unsat hfk (x := x) (y := y) (z := z) ?_
              intro c hc
              rcases List.mem_cons.mp hc with hcb | hc'
              · rw [hcb]; exact ht b hb_mem
              · exact hctx c hc'
            · rfl
          rw [ht0, zero_add, ih]
        · simp only [SymPoly.eval_cons]
          rw [ih]

/-- `pruneTerms` distributes over list concatenation when the witness prefix matches `P`. -/
theorem pruneTerms_append (ctx : List LinAtom) :
    ∀ (P Q : SymPoly) (ws₁ ws₂ : List (Option (LinAtom × List (ℕ × LinAtom)))),
      ws₁.length = P.length →
      pruneTerms ctx (P ++ Q) (ws₁ ++ ws₂) = pruneTerms ctx P ws₁ ++ pruneTerms ctx Q ws₂
  | [], Q, [], ws₂, _ => rfl
  | t :: P, Q, none :: ws₁, ws₂, hlen => by
    simp only [List.cons_append, pruneTerms]
    rw [pruneTerms_append ctx P Q ws₁ ws₂ (Nat.succ.inj hlen)]
  | t :: P, Q, some (a, fk) :: ws₁, ws₂, hlen => by
    simp only [List.cons_append, pruneTerms]
    split_ifs <;>
      simp only [List.cons_append, pruneTerms_append ctx P Q ws₁ ws₂ (Nat.succ.inj hlen)]

/-! ### 5. Branch-and-bound certificate checker and soundness -/

/-- Active-term certificate entry `(bound, proofs)`: certifies that `bound ≤ t.val` (in units of
`1 / 1296`) and, when `0 < bound`, certifies every atom `b ∈ t.conds` via a Farkas proof of
`b.negate :: ctx`. -/
structure ActiveEntry where
  /-- Integer lower-bound numerator (in units of `1 / 1296`) claimed for this term. -/
  bound : ℤ
  /-- One Farkas certificate per condition in `t.conds` (required when `0 < bound`). -/
  proofs : List (List (ℕ × LinAtom))
deriving DecidableEq, Repr

/-- Polyhedral branch-and-bound certificate tree for lower-bounding a `SymPoly` on a cone. -/
inductive BndCert where
  | leaf
      (infeas : List (ℕ × LinAtom))
      (entries : List ActiveEntry)
  | branch
      (atom : LinAtom)
      (left : BndCert)
      (right : BndCert)
deriving DecidableEq, Repr

/-- Check a single `SymTerm` against its `ActiveEntry` on context `ctx`:
* if `e.bound ≤ t.val` and `0 < e.bound`, `e.proofs` must certify `b.negate :: ctx` for each
  `b ∈ t.conds`;
* if `e.bound ≤ t.val` and `e.bound ≤ 0`, no proofs are required;
* if `¬(e.bound ≤ t.val)` (used when `t.val < 0` and `e.bound = 0`), `e.bound ≤ 0` must hold and
  `e.proofs` must be a singleton `[fk]` proving `b :: ctx` infeasible for some `b ∈ t.conds`. -/
@[expose] def checkTermEntry (ctx : List LinAtom) (t : SymTerm) (e : ActiveEntry) : Bool :=
  if decide (e.bound ≤ t.val) then
    if decide (0 < e.bound) then
      decide (t.conds.length = e.proofs.length) &&
        (List.zipWith (fun b fk ↦ farkasValid (b.negate :: ctx) fk) t.conds e.proofs).all id
    else
      true
  else
    decide (e.bound ≤ 0) &&
      match e.proofs with
      | [fk] => t.conds.any fun b ↦ farkasValid (b :: ctx) fk
      | _ => false

private lemma checkTermEntry_sound {ctx : List LinAtom} {t : SymTerm} {e : ActiveEntry}
    (hchk : checkTermEntry ctx t e = true) {x y z : ℝ} (hctx : ∀ a ∈ ctx, a.holds x y z) :
    (e.bound : ℝ) / 1296 ≤ t.eval x y z := by
  unfold checkTermEntry at hchk
  split_ifs at hchk with hle hb
  · have hleR : (e.bound : ℝ) / 1296 ≤ (t.val : ℝ) / 1296 := by
      have hcast : (e.bound : ℝ) ≤ (t.val : ℝ) := Int.cast_le.mpr (decide_eq_true_iff.mp hle)
      linarith
    rw [SymTerm.eval]
    split_ifs with ht
    · exact hleR
    · exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, id_eq] at hchk
      obtain ⟨hlen, hall⟩ := hchk
      apply ht
      intro b hb_mem
      obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hb_mem
      have hi_lt' : i < e.proofs.length := hlen ▸ hi_lt
      have hmem_zip : farkasValid (t.conds[i].negate :: ctx) e.proofs[i] ∈
          List.zipWith (fun b fk ↦ farkasValid (b.negate :: ctx) fk) t.conds e.proofs := by
        rw [List.mem_iff_getElem]
        refine ⟨i, ?_, List.getElem_zipWith⟩
        simp only [List.length_zipWith, lt_min_iff]
        exact ⟨hi_lt, hi_lt'⟩
      have hfk := hall _ hmem_zip
      by_contra hnb
      refine farkasValid_unsat hfk (x := x) (y := y) (z := z) ?_
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact (LinAtom.holds_negate_iff _ x y z).mpr hnb
      · exact hctx a ha'
  · rw [SymTerm.eval]
    split_ifs with ht
    · have hleR : (e.bound : ℝ) / 1296 ≤ (t.val : ℝ) / 1296 := by
        have hcast : (e.bound : ℝ) ≤ (t.val : ℝ) := Int.cast_le.mpr (decide_eq_true_iff.mp hle)
        linarith
      exact hleR
    · have hle0 : (e.bound : ℝ) ≤ 0 :=
        Int.cast_nonpos.mpr (not_lt.mp (decide_eq_true_iff.not.mp hb))
      linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hb0, hfk_match⟩ := hchk
    cases hps : e.proofs with
    | nil => simp [hps] at hfk_match
    | cons fk rest =>
      cases rest with
      | cons _ _ => simp [hps] at hfk_match
      | nil =>
        simp only [hps, List.any_eq_true] at hfk_match
        obtain ⟨b, hb_mem, hfk⟩ := hfk_match
        have ht0 : t.eval x y z = 0 := by
          rw [SymTerm.eval]
          split_ifs with ht
          · exfalso
            refine farkasValid_unsat hfk (x := x) (y := y) (z := z) ?_
            intro a ha
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact ht a hb_mem
            · exact hctx a ha'
          · rfl
        have hle0 : (e.bound : ℝ) ≤ 0 := Int.cast_nonpos.mpr hb0
        linarith

/-- Check a list of `SymTerm`s pairwise against a list of `ActiveEntry`s. -/
@[expose] def checkEntries (ctx : List LinAtom) : SymPoly → List ActiveEntry → Bool
  | [], [] => true
  | t :: P, e :: es => checkTermEntry ctx t e && checkEntries ctx P es
  | _, _ => false

private lemma checkEntries_sound {ctx : List LinAtom} :
    ∀ {P : SymPoly} {es : List ActiveEntry},
      checkEntries ctx P es = true →
      ∀ {x y z : ℝ}, (∀ a ∈ ctx, a.holds x y z) →
        (((es.map ActiveEntry.bound).sum : ℤ) : ℝ) / 1296 ≤ P.eval x y z
  | [], [], _, _, _, _, _ => by simp
  | t :: P, e :: es, hchk, x, y, z, hctx => by
    simp only [checkEntries, Bool.and_eq_true] at hchk
    simp only [List.map_cons, List.sum_cons, Int.cast_add, SymPoly.eval_cons]
    have h1 := checkTermEntry_sound hchk.1 hctx
    have h2 := checkEntries_sound hchk.2 hctx
    linarith
  | [], _ :: _, hchk, _, _, _, _ => by simp [checkEntries] at hchk
  | _ :: _, [], hchk, _, _, _, _ => by simp [checkEntries] at hchk

/-- Decidable verification of a `BndCert` certifying `(lb : ℝ) / 1296 ≤ P.eval x y z` for all
`(x, y, z) ∈ ℝ³` satisfying every atom in `ctx`. -/
@[expose] def BndCert.check (P : SymPoly) (lb : ℤ) (ctx : List LinAtom) : BndCert → Bool
  | .leaf infeas entries =>
      farkasValid ctx infeas ||
        (checkEntries ctx P entries && decide (lb ≤ (entries.map ActiveEntry.bound).sum))
  | .branch atom left right =>
      BndCert.check P lb (atom :: ctx) left && BndCert.check P lb (atom.negate :: ctx) right

/-- Unfolding lemma allowing branch-and-bound checks to split across top-level branches. -/
theorem BndCert.check_branch (P : SymPoly) (lb : ℤ) (ctx : List LinAtom)
    (atom : LinAtom) (left right : BndCert) :
    (BndCert.branch atom left right).check P lb ctx =
      (left.check P lb (atom :: ctx) && right.check P lb (atom.negate :: ctx)) :=
  rfl

/-- Splitting lemma allowing branch-and-bound checks to decompose top-level branches without
traversing deep subtrees. -/
theorem BndCert.check_branch_eq_true {P : SymPoly} {lb : ℤ} {ctx : List LinAtom}
    {atom : LinAtom} {left right : BndCert}
    (hl : left.check P lb (atom :: ctx) = true)
    (hr : right.check P lb (atom.negate :: ctx) = true) :
    (BndCert.branch atom left right).check P lb ctx = true := by
  simp [BndCert.check, hl, hr]

/-- Soundness of `BndCert.check`: if `cert.check P lb ctx = true`, then
`(lb : ℝ) / 1296 ≤ P.eval x y z` at every point `(x, y, z) ∈ ℝ³` satisfying `ctx`. -/
theorem BndCert.sound (P : SymPoly) (lb : ℤ) :
    ∀ (ctx : List LinAtom) (cert : BndCert),
      cert.check P lb ctx = true →
      ∀ {x y z : ℝ}, (∀ a ∈ ctx, a.holds x y z) → (lb : ℝ) / 1296 ≤ P.eval x y z
  | ctx, .leaf infeas entries, hchk, x, y, z, hctx => by
    simp only [BndCert.check, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with hinf | ⟨hent, hsum⟩
    · exact False.elim (farkasValid_unsat hinf hctx)
    · have h1 : (lb : ℝ) / 1296 ≤ (((entries.map ActiveEntry.bound).sum : ℤ) : ℝ) / 1296 := by
        have hcast : (lb : ℝ) ≤ (((entries.map ActiveEntry.bound).sum : ℤ) : ℝ) :=
          Int.cast_le.mpr hsum
        linarith
      have h2 := checkEntries_sound hent hctx
      exact h1.trans h2
  | ctx, .branch atom left right, hchk, x, y, z, hctx => by
    simp only [BndCert.check, Bool.and_eq_true] at hchk
    by_cases ha : atom.holds x y z
    · refine BndCert.sound P lb (atom :: ctx) left hchk.1 ?_
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ha
      · exact hctx b hb'
    · refine BndCert.sound P lb (atom.negate :: ctx) right hchk.2 ?_
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact (LinAtom.holds_negate_iff atom x y z).mpr ha
      · exact hctx b hb'

end Papers.arxiv_2410_15329

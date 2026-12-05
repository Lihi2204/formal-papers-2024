module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Zsuzsa Weiner, "Points
   below a parabola in affine planes of prime order", arXiv:2411.19202,
   https://arxiv.org/abs/2411.19202, DOI: https://doi.org/10.36045/j.bbms.241203. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2411_19202.Parabola

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective Symmetry Rigidity of Points Below a Parabola

This module formalizes Section 3.3 (`\ref{thm:sym}`, `main.tex` lines 459–501) of Sam Adriaensen
and Zsuzsa Weiner, *"Points below a parabola in affine planes of prime order"*
(`arXiv:2411.19202v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Canonical embedding `embedAG2Point` and `embedAG2Set` of `AG(2, p)` into
  `PG(2, p) = ℙ (ZMod p) (Fin 3 → ZMod p)`, direction points `dirPoint` on the line at infinity
  `ℓ_∞`, and the action `pglAct` of `PGL(3, ZMod p)` on `PG(2, p)`.
- The vertical reflection `verticalReflectionPGL p : PGL(3, ZMod p)` induced by
  `(X, Y, Z) ↦ (-X, Y, Z)` and proof that it is non-trivial for `p > 2` and stabilizes
  `embedAG2Set (belowParabola α 0 γ)`.
- **Theorem 3.3 (`thm_sym`, `thm:sym`)**: For every prime `p ≥ 97`, `α ≠ 0`, and `γ : ZMod p`,
  the setwise stabilizer of `embedAG2Set (belowParabola α 0 γ)` in `PGL(3, ZMod p)` consists
  precisely of `{1, verticalReflectionPGL p}`.
-/

@[expose] public section

namespace Papers.arxiv_2411_19202

open scoped LinearAlgebra.Projectivization MatrixGroups Matrix

/-- Classical decidable equality on `ℙ (ZMod p) (Fin 3 → ZMod p)`. -/
noncomputable local instance instDecidableEqPG2 (p : ℕ) [Fact p.Prime] :
    DecidableEq (ℙ (ZMod p) (Fin 3 → ZMod p)) :=
  Classical.decEq _

section ProjectivePlane

/-- Action of `PGL(3, ZMod p)` on the projective plane `PG(2, p) = ℙ (ZMod p) (Fin 3 → ZMod p)`. -/
def pglAct {p : ℕ} [Fact p.Prime] (g : PGL(3, ZMod p))
    (P : ℙ (ZMod p) (Fin 3 → ZMod p)) : ℙ (ZMod p) (Fin 3 → ZMod p) :=
  let : MulAction PGL(3, ZMod p) (ℙ (ZMod p) (Fin 3 → ZMod p)) :=
    Matrix.ProjGenLinGroup.mulActionOfGL fun (u : (ZMod p)ˣ)
        (Q : ℙ (ZMod p) (Fin 3 → ZMod p)) ↦ by
      induction Q using Projectivization.ind with | h v hv =>
      rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff]
      refine ⟨u, ?_⟩
      ext i
      simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.mulVec_diagonal, Units.smul_def]
  g • P

/-- Evaluation of `pglAct` on a lifted matrix `g : GL (Fin 3) (ZMod p)` and homogeneous vector
`v ≠ 0`. -/
@[simp]
theorem pglAct_mk {p : ℕ} [Fact p.Prime] (g : Matrix.GeneralLinearGroup (Fin 3) (ZMod p))
    {v : Fin 3 → ZMod p} (hv : v ≠ 0) :
    pglAct (Matrix.ProjGenLinGroup.mk g) (Projectivization.mk (ZMod p) v hv) =
      Projectivization.mk (ZMod p) ((g : Matrix (Fin 3) (Fin 3) (ZMod p)) *ᵥ v)
        ((smul_ne_zero_iff_ne g).mpr hv) :=
  rfl

/-- The identity element of `PGL(3, ZMod p)` acts trivially on `PG(2, p)`. -/
@[simp]
theorem pglAct_one {p : ℕ} [Fact p.Prime] (P : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    pglAct (1 : PGL(3, ZMod p)) P = P := by
  induction P using Projectivization.ind with | h v hv =>
  change pglAct (Matrix.ProjGenLinGroup.mk 1) _ = _
  rw [pglAct_mk]
  simp

/-- Multiplicativity of `pglAct`. -/
@[simp]
theorem pglAct_mul {p : ℕ} [Fact p.Prime] (g₁ g₂ : PGL(3, ZMod p))
    (P : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    pglAct (g₁ * g₂) P = pglAct g₁ (pglAct g₂ P) := by
  induction g₁ using Matrix.ProjGenLinGroup.induction_on with | mk G₁ =>
  induction g₂ using Matrix.ProjGenLinGroup.induction_on with | mk G₂ =>
  induction P using Projectivization.ind with | h v hv =>
  change pglAct (Matrix.ProjGenLinGroup.mk (G₁ * G₂)) _ = _
  simp only [pglAct_mk, Units.val_mul, Matrix.mulVec_mulVec]

/-- Every element `g : PGL(3, ZMod p)` acts bijectively on `PG(2, p)`. -/
theorem pglAct_bijective {p : ℕ} [Fact p.Prime] (g : PGL(3, ZMod p)) :
    Function.Bijective (pglAct g) := by
  refine ⟨fun P Q h ↦ ?_, fun P ↦ ⟨pglAct g⁻¹ P, ?_⟩⟩
  · calc P = pglAct (g⁻¹ * g) P := by rw [inv_mul_cancel, pglAct_one]
      _ = pglAct g⁻¹ (pglAct g P) := pglAct_mul g⁻¹ g P
      _ = pglAct g⁻¹ (pglAct g Q) := by rw [h]
      _ = pglAct (g⁻¹ * g) Q := (pglAct_mul g⁻¹ g Q).symm
      _ = Q := by rw [inv_mul_cancel, pglAct_one]
  · rw [← pglAct_mul, mul_inv_cancel, pglAct_one]

/-- Canonical embedding of `AG(2, p)` into `PG(2, p)` sending `(x, y)` to `[x : y : 1]`. -/
def embedAG2Point {p : ℕ} [Fact p.Prime] (P : ZMod p × ZMod p) :
    ℙ (ZMod p) (Fin 3 → ZMod p) :=
  Projectivization.mk (ZMod p) ![P.1, P.2, 1] (by
    intro h
    have h2 := congr_fun h 2
    simp at h2)

/-- `embedAG2Point` is injective. -/
theorem embedAG2Point_injective {p : ℕ} [Fact p.Prime] :
    Function.Injective (embedAG2Point (p := p)) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  rw [embedAG2Point, embedAG2Point, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h2 : a * 1 = 1 := by simpa using congr_fun ha 2
  have ha1 : a = 1 := by simpa using h2
  have h0 : a * x₂ = x₁ := by simpa using congr_fun ha 0
  have h1 : a * y₂ = y₁ := by simpa using congr_fun ha 1
  rw [ha1, one_mul] at h0 h1
  exact Prod.ext h0.symm h1.symm

/-- Image of a finite affine point set `S ⊆ (ZMod p)²` in `PG(2, p)`. -/
noncomputable def embedAG2Set {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p × ZMod p)) :
    Finset (ℙ (ZMod p) (Fin 3 → ZMod p)) :=
  S.image embedAG2Point

/-- Membership characterization for `embedAG2Set`. -/
@[simp]
theorem mem_embedAG2Set {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p × ZMod p))
    (P : ZMod p × ZMod p) :
    embedAG2Point P ∈ embedAG2Set S ↔ P ∈ S := by
  classical
  simp [embedAG2Set, embedAG2Point_injective.eq_iff]

/-- Point on the line at infinity `ℓ_∞` (`Z = 0`) corresponding to direction `d : Option (ZMod p)`:
`some d ↦ [1 : d : 0]` (`(d)`) and `none ↦ [0 : 1 : 0]` (`(∞)`). -/
def dirPoint {p : ℕ} [Fact p.Prime] : Option (ZMod p) → ℙ (ZMod p) (Fin 3 → ZMod p)
  | some d => Projectivization.mk (ZMod p) ![1, d, 0] (by
      intro h; have h0 := congr_fun h 0; simp at h0)
  | none => Projectivization.mk (ZMod p) ![0, 1, 0] (by
      intro h; have h1 := congr_fun h 1; simp at h1)

/-- `dirPoint` is injective on `Option (ZMod p)`. -/
theorem dirPoint_injective {p : ℕ} [Fact p.Prime] :
    Function.Injective (dirPoint (p := p)) := by
  intro d₁ d₂ h
  cases d₁ with
  | some m₁ =>
    cases d₂ with
    | some m₂ =>
      simp only [dirPoint, Projectivization.mk_eq_mk_iff'] at h
      obtain ⟨a, ha⟩ := h
      have h0 : a * 1 = 1 := by simpa using congr_fun ha 0
      have ha1 : a = 1 := by simpa using h0
      have h1 : a * m₂ = m₁ := by simpa using congr_fun ha 1
      rw [ha1, one_mul] at h1
      exact congrArg some h1.symm
    | none =>
      simp only [dirPoint, Projectivization.mk_eq_mk_iff'] at h
      obtain ⟨a, ha⟩ := h
      have h0 : a * 0 = 1 := by simpa using congr_fun ha 0
      simp at h0
  | none =>
    cases d₂ with
    | some m₂ =>
      simp only [dirPoint, Projectivization.mk_eq_mk_iff'] at h
      obtain ⟨a, ha⟩ := h
      have h0 : a * 1 = 0 := by simpa using congr_fun ha 0
      have ha0 : a = 0 := by simpa using h0
      have h1 : a * m₂ = 1 := by simpa using congr_fun ha 1
      rw [ha0, zero_mul] at h1
      exact absurd h1 zero_ne_one
    | none => rfl

/-- Every point of `PG(2, p)` is either a direction point `dirPoint d` on `ℓ_∞` or an embedded
affine point `embedAG2Point P`. -/
theorem point_eq_dirPoint_or_embedAG2Point {p : ℕ} [Fact p.Prime]
    (Q : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    (∃ d : Option (ZMod p), Q = dirPoint d) ∨ (∃ P : ZMod p × ZMod p, Q = embedAG2Point P) := by
  induction Q using Projectivization.ind with | h v hv =>
  by_cases hv2 : v 2 = 0
  · by_cases hv0 : v 0 = 0
    · refine Or.inl ⟨none, ?_⟩
      simp only [dirPoint, Projectivization.mk_eq_mk_iff']
      have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> simp [hv0, h1, hv2])
      refine ⟨v 1, ?_⟩
      ext i; fin_cases i <;> simp [hv0, hv2]
    · refine Or.inl ⟨some (v 1 * (v 0)⁻¹), ?_⟩
      simp only [dirPoint, Projectivization.mk_eq_mk_iff']
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i
      · simp
      · simp only [Fin.isValue, Fin.mk_one, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero, smul_eq_mul]
        calc v 0 * (v 1 * (v 0)⁻¹) = v 0 * (v 0)⁻¹ * v 1 := by ring
          _ = v 1 := by rw [mul_inv_cancel₀ hv0, one_mul]
      · simp [hv2]
  · refine Or.inr ⟨(v 0 * (v 2)⁻¹, v 1 * (v 2)⁻¹), ?_⟩
    simp only [embedAG2Point, Projectivization.mk_eq_mk_iff']
    refine ⟨v 2, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul]
      calc v 2 * (v 0 * (v 2)⁻¹) = v 2 * (v 2)⁻¹ * v 0 := by ring
        _ = v 0 := by rw [mul_inv_cancel₀ hv2, one_mul]
    · simp only [Fin.isValue, Fin.mk_one, Pi.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul]
      calc v 2 * (v 1 * (v 2)⁻¹) = v 2 * (v 2)⁻¹ * v 1 := by ring
        _ = v 1 := by rw [mul_inv_cancel₀ hv2, one_mul]
    · simp

/-- Diagonal matrix `diag(-1, 1, 1)` inducing `(X, Y, Z) ↦ (-X, Y, Z)` on `PG(2, p)`. -/
def verticalReflectionMatrix (p : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod p) :=
  Matrix.diagonal ![-1, 1, 1]

/-- General linear element `diag(-1, 1, 1) ∈ GL(3, ZMod p)`. -/
def verticalReflectionGL (p : ℕ) :
    Matrix.GeneralLinearGroup (Fin 3) (ZMod p) where
  val := verticalReflectionMatrix p
  inv := verticalReflectionMatrix p
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [verticalReflectionMatrix]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [verticalReflectionMatrix]

/-- Projective reflection `(X, Y, Z) ↦ (-X, Y, Z)` in `PGL(3, ZMod p)`. -/
def verticalReflectionPGL (p : ℕ) : PGL(3, ZMod p) :=
  Matrix.ProjGenLinGroup.mk (verticalReflectionGL p)

/-- For every prime `p > 2`, `verticalReflectionPGL p` is a non-trivial element of
`PGL(3, ZMod p)`. -/
theorem verticalReflectionPGL_ne_one {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    verticalReflectionPGL p ≠ 1 := by
  intro h
  rw [verticalReflectionPGL, Matrix.ProjGenLinGroup.mk_eq_one,
    Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨u, hu⟩ := h
  have hmat := congr_arg
    (fun g : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) ↦ (g : Matrix (Fin 3) (Fin 3) (ZMod p)))
    hu
  have h00 : (u : ZMod p) = -1 := by
    simpa [verticalReflectionGL, verticalReflectionMatrix, Matrix.GeneralLinearGroup.coe_scalar]
      using congr_fun (congr_fun hmat 0) 0
  have h11 : (u : ZMod p) = 1 := by
    simpa [verticalReflectionGL, verticalReflectionMatrix, Matrix.GeneralLinearGroup.coe_scalar]
      using congr_fun (congr_fun hmat 1) 1
  have h2 : (2 : ZMod p) = 0 := by
    calc (2 : ZMod p) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [← h00, h11]
      _ = 0 := sub_self 1
  have h2zero : ((2 : ℕ) : ZMod p) = 0 := by simpa using h2
  rw [ZMod.natCast_eq_zero_iff] at h2zero
  exact Nat.not_dvd_of_pos_of_lt two_pos hp h2zero

private lemma pglAct_verticalReflection_embed {p : ℕ} [Fact p.Prime] (P : ZMod p × ZMod p) :
    pglAct (verticalReflectionPGL p) (embedAG2Point P) = embedAG2Point (-P.1, P.2) := by
  dsimp only [verticalReflectionPGL]
  rw [embedAG2Point, embedAG2Point, pglAct_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨1, ?_⟩
  ext i
  fin_cases i <;>
    simp [verticalReflectionGL, verticalReflectionMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- For every prime `p` and `α, γ : ZMod p`, `verticalReflectionPGL p` stabilizes
`embedAG2Set (belowParabola α 0 γ)` setwise. -/
theorem verticalReflectionPGL_stabilizes_belowParabola {p : ℕ} [Fact p.Prime] (α γ : ZMod p) :
    (embedAG2Set (belowParabola α 0 γ)).image (pglAct (verticalReflectionPGL p)) =
      embedAG2Set (belowParabola α 0 γ) := by
  classical
  ext Q
  simp only [Finset.mem_image, embedAG2Set]
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    rw [pglAct_verticalReflection_embed]
    refine ⟨(-P.1, P.2), ?_, rfl⟩
    rw [mem_belowParabola] at hP ⊢
    simpa [neg_sq] using hP
  · rintro ⟨P, hP, rfl⟩
    refine ⟨embedAG2Point (-P.1, P.2), ⟨(-P.1, P.2), ?_, rfl⟩, ?_⟩
    · rw [mem_belowParabola] at hP ⊢
      simpa [neg_sq] using hP
    · rw [pglAct_verticalReflection_embed, neg_neg]

end ProjectivePlane

section ProjectiveLines

/-- The projective line `a * X + b * Y + c * Z = 0` in `PG(2, p)` for `(a, b, c) ≠ (0, 0, 0)`. -/
noncomputable def projLine {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (_habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : Finset (ℙ (ZMod p) (Fin 3 → ZMod p)) := by
  classical
  exact ((Finset.univ : Finset { v : Fin 3 → ZMod p // v ≠ 0 }).filter fun v ↦
    a * v.1 0 + b * v.1 1 + c * v.1 2 = 0).image (Projectivization.mk' (ZMod p))

/-- Membership characterization for `projLine` on homogeneous coordinates. -/
@[simp]
theorem mem_projLine_mk {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) {v : Fin 3 → ZMod p} (hv : v ≠ 0) :
    Projectivization.mk (ZMod p) v hv ∈ projLine a b c habc ↔
      a * v 0 + b * v 1 + c * v 2 = 0 := by
  classical
  simp only [projLine, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Projectivization.mk'_eq_mk, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨w, hw_eq, t, ht⟩
    have hw0 : t * v 0 = w.1 0 := by simpa using congr_fun ht 0
    have hw1 : t * v 1 = w.1 1 := by simpa using congr_fun ht 1
    have hw2 : t * v 2 = w.1 2 := by simpa using congr_fun ht 2
    rw [← hw0, ← hw1, ← hw2] at hw_eq
    calc a * v 0 + b * v 1 + c * v 2
        = t⁻¹ * (a * (t * v 0) + b * (t * v 1) + c * (t * v 2)) := by
          have ht0 : t ≠ 0 := by
            rintro rfl
            apply w.2
            ext i
            have hi := congr_fun ht i
            simpa using hi.symm
          field_simp [ht0]
      _ = 0 := by rw [hw_eq, mul_zero]
  · intro hv_eq
    exact ⟨⟨v, hv⟩, hv_eq, 1, one_smul _ _⟩

/-- The image of any projective line under `pglAct g` is again a projective line. -/
theorem image_projLine_pglAct {p : ℕ} [Fact p.Prime] (g : PGL(3, ZMod p))
    (a b c : ZMod p) (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ (a' b' c' : ZMod p) (habc' : a' ≠ 0 ∨ b' ≠ 0 ∨ c' ≠ 0),
      (projLine a b c habc).image (pglAct g) = projLine a' b' c' habc' := by
  classical
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk G =>
  let M : Matrix (Fin 3) (Fin 3) (ZMod p) := (G⁻¹ : Matrix.GeneralLinearGroup (Fin 3) (ZMod p))
  let a' : ZMod p := a * M 0 0 + b * M 1 0 + c * M 2 0
  let b' : ZMod p := a * M 0 1 + b * M 1 1 + c * M 2 1
  let c' : ZMod p := a * M 0 2 + b * M 1 2 + c * M 2 2
  have hdot : ∀ w : Fin 3 → ZMod p,
      a * (M *ᵥ w) 0 + b * (M *ᵥ w) 1 + c * (M *ᵥ w) 2 = a' * w 0 + b' * w 1 + c' * w 2 := by
    intro w
    dsimp [a', b', c']
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have habc' : a' ≠ 0 ∨ b' ≠ 0 ∨ c' ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨ha', hb', hc'⟩ := h
    have hzero : ∀ w : Fin 3 → ZMod p, a * (M *ᵥ w) 0 + b * (M *ᵥ w) 1 + c * (M *ᵥ w) 2 = 0 :=
      fun w ↦ by rw [hdot w, ha', hb', hc']; ring
    have hev : ∀ u : Fin 3 → ZMod p, a * u 0 + b * u 1 + c * u 2 = 0 := by
      intro u
      have hinv : M *ᵥ ((G : Matrix (Fin 3) (Fin 3) (ZMod p)) *ᵥ u) = u := by
        dsimp [M]; rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mulVec]
      simpa [hinv] using hzero ((G : Matrix (Fin 3) (Fin 3) (ZMod p)) *ᵥ u)
    have ha0 : a = 0 := by simpa using hev ![1, 0, 0]
    have hb0 : b = 0 := by simpa using hev ![0, 1, 0]
    have hc0 : c = 0 := by simpa using hev ![0, 0, 1]
    rcases habc with ha | hb | hc
    · exact ha ha0
    · exact hb hb0
    · exact hc hc0
  refine ⟨a', b', c', habc', ?_⟩
  ext Q
  induction Q using Projectivization.ind with | h w hw =>
  simp only [Finset.mem_image, mem_projLine_mk]
  constructor
  · rintro ⟨P, hP, hPQ⟩
    induction P using Projectivization.ind with | h v hv =>
    rw [mem_projLine_mk] at hP
    rw [pglAct_mk, Projectivization.mk_eq_mk_iff'] at hPQ
    obtain ⟨t, ht⟩ := hPQ
    have hMinv : M *ᵥ ((G : Matrix (Fin 3) (Fin 3) (ZMod p)) *ᵥ v) = v := by
      dsimp [M]; rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.one_mulVec]
    have hMw_mul : M *ᵥ (t • w) = M *ᵥ ((G : Matrix (Fin 3) (Fin 3) (ZMod p)) *ᵥ v) :=
      congr_arg (M *ᵥ ·) ht
    rw [Matrix.mulVec_smul, hMinv] at hMw_mul
    have hMw : M *ᵥ w = t⁻¹ • v := by
      have ht0 : t ≠ 0 := by
        rintro rfl
        apply hv
        simpa using hMw_mul.symm
      calc M *ᵥ w = t⁻¹ • (t • (M *ᵥ w)) := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
        _ = t⁻¹ • v := by rw [hMw_mul]
    rw [← hdot w, hMw]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc a * (t⁻¹ * v 0) + b * (t⁻¹ * v 1) + c * (t⁻¹ * v 2)
        = t⁻¹ * (a * v 0 + b * v 1 + c * v 2) := by ring
      _ = 0 := by rw [hP, mul_zero]
  · intro hw_eq
    have hG : (G : Matrix (Fin 3) (Fin 3) (ZMod p)) *ᵥ (M *ᵥ w) = w := by
      dsimp [M]; rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]
    have hv : M *ᵥ w ≠ 0 := fun h0 ↦ hw (by rw [← hG, h0, Matrix.mulVec_zero])
    refine ⟨Projectivization.mk (ZMod p) (M *ᵥ w) hv, ?_, ?_⟩
    · rw [mem_projLine_mk, hdot w]; exact hw_eq
    · rw [pglAct_mk, Projectivization.mk_eq_mk_iff']
      exact ⟨1, by rw [one_smul]; exact hG.symm⟩

/-- Intersection cardinality of a projective line `a * X + b * Y + c * Z = 0` with
`embedAG2Set S`. -/
theorem card_projLine_inter_embedAG2Set {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (S : Finset (ZMod p × ZMod p)) :
    ((projLine a b c habc) ∩ embedAG2Set S).card =
      (S.filter fun P : ZMod p × ZMod p ↦ a * P.1 + b * P.2 + c = 0).card := by
  classical
  refine Finset.card_bij (fun Q hQ ↦ Classical.choose (Finset.mem_image.mp
      (Finset.mem_inter.mp hQ).2)) ?_ ?_ ?_
  · intro Q hQ
    have hmem := Finset.mem_inter.mp hQ
    have hspec := Classical.choose_spec (Finset.mem_image.mp hmem.2)
    have hQ_line := hmem.1
    rw [← hspec.2, embedAG2Point, mem_projLine_mk] at hQ_line
    exact Finset.mem_filter.mpr ⟨hspec.1, by simpa using hQ_line⟩
  · intro Q₁ hQ₁ Q₂ hQ₂ h
    have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hQ₁).2)).2
    have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hQ₂).2)).2
    rw [← h1, ← h2, h]
  · intro P hP
    rw [Finset.mem_filter] at hP
    have hmem : embedAG2Point P ∈ (projLine a b c habc) ∩ embedAG2Set S :=
      Finset.mem_inter.mpr ⟨by rw [embedAG2Point, mem_projLine_mk]; simpa using hP.2,
        (mem_embedAG2Set S P).mpr hP.1⟩
    refine ⟨embedAG2Point P, hmem, embedAG2Point_injective ?_⟩
    exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hmem).2)).2

/-- A projective line `0 * X + 0 * Y + c * Z = 0` (`ℓ_∞`) meets `embedAG2Set S` in `0` points. -/
theorem card_projLine_inter_embedAG2Set_lineInf {p : ℕ} [Fact p.Prime] (c : ZMod p)
    (habc : (0 : ZMod p) ≠ 0 ∨ (0 : ZMod p) ≠ 0 ∨ c ≠ 0) (S : Finset (ZMod p × ZMod p)) :
    ((projLine 0 0 c habc) ∩ embedAG2Set S).card = 0 := by
  have hc : c ≠ 0 := by rcases habc with h | h | h <;> simp_all
  rw [card_projLine_inter_embedAG2Set]
  simp [hc]

/-- A non-vertical projective line `a * X + b * Y + c * Z = 0` (`b ≠ 0`) meets `embedAG2Set S` in
`projFn S (some (-a * b⁻¹)) (-c * b⁻¹)` points. -/
theorem card_projLine_inter_embedAG2Set_of_b_ne_zero {p : ℕ} [Fact p.Prime]
    (a b c : ZMod p) (hb : b ≠ 0) (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (S : Finset (ZMod p × ZMod p)) :
    ((projLine a b c habc) ∩ embedAG2Set S).card =
      projFn S (some (-a * b⁻¹)) (-c * b⁻¹) := by
  rw [card_projLine_inter_embedAG2Set, projFn_def]
  congr 1
  ext P
  simp only [Finset.mem_filter, mem_affineLine_some]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    calc P.2 = (b * P.2) * b⁻¹ := by rw [mul_comm b P.2, mul_assoc, mul_inv_cancel₀ hb, mul_one]
      _ = (-a * P.1 - c) * b⁻¹ := by congr 1; linear_combination h
      _ = (-a * b⁻¹) * P.1 + -c * b⁻¹ := by ring
  · intro h
    calc a * P.1 + b * P.2 + c
        = a * P.1 + b * ((-a * b⁻¹) * P.1 + -c * b⁻¹) + c := by rw [h]
      _ = a * P.1 - (b * b⁻¹) * (a * P.1 + c) + c := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hb]; ring

/-- A vertical projective line `a * X + 0 * Y + c * Z = 0` (`a ≠ 0`) meets `embedAG2Set S` in
`projFn S none (c * a⁻¹)` points. -/
theorem card_projLine_inter_embedAG2Set_of_b_eq_zero {p : ℕ} [Fact p.Prime]
    (a c : ZMod p) (ha : a ≠ 0) (habc : a ≠ 0 ∨ (0 : ZMod p) ≠ 0 ∨ c ≠ 0)
    (S : Finset (ZMod p × ZMod p)) :
    ((projLine a 0 c habc) ∩ embedAG2Set S).card = projFn S none (c * a⁻¹) := by
  rw [card_projLine_inter_embedAG2Set, projFn_def]
  congr 1
  ext P
  simp only [Finset.mem_filter, mem_affineLine_none, zero_mul, add_zero]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    calc P.1 + c * a⁻¹ = (a * P.1 + c) * a⁻¹ := by
          rw [add_mul, mul_comm a P.1, mul_assoc, mul_inv_cancel₀ ha, mul_one]
      _ = 0 := by rw [h, zero_mul]
  · intro h
    calc a * P.1 + c = a * (P.1 + c * a⁻¹) := by
          rw [mul_add, ← mul_assoc, mul_comm a c, mul_assoc, mul_inv_cancel₀ ha, mul_one]
      _ = 0 := by rw [h, mul_zero]

/-- Characterization of lines passing through `dirPoint none = [0 : 1 : 0]`. -/
theorem dirPoint_none_mem_projLine_iff {p : ℕ} [Fact p.Prime] (a b c : ZMod p)
    (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    dirPoint none ∈ projLine a b c habc ↔ b = 0 := by
  simp [dirPoint]

/-- Characterization of lines passing through `dirPoint (some d) = [1 : d : 0]`. -/
theorem dirPoint_some_mem_projLine_iff {p : ℕ} [Fact p.Prime] (d a b c : ZMod p)
    (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    dirPoint (some d) ∈ projLine a b c habc ↔ a + b * d = 0 := by
  simp [dirPoint, mul_comm b d]

/-- Characterization of lines passing through `embedAG2Point (x₀, y₀) = [x₀ : y₀ : 1]`. -/
theorem embedAG2Point_mem_projLine_iff {p : ℕ} [Fact p.Prime] (x₀ y₀ a b c : ZMod p)
    (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    embedAG2Point (x₀, y₀) ∈ projLine a b c habc ↔ a * x₀ + b * y₀ + c = 0 := by
  simp [embedAG2Point]

end ProjectiveLines

section IntersectionSpectra

/-- Analytic threshold for `p ≥ 97`: `√p * ln p + 3 < (p + 1) / 2`. -/
theorem sqrt_mul_log_add_three_lt {p : ℕ} (hp : 97 ≤ p) :
    Real.sqrt p * Real.log p + 3 < (p + 1 : ℝ) / 2 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  by_cases hp_small : p ≤ 2916
  · set s : ℝ := Real.sqrt p
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg p
    have hs_sq : s ^ 2 = p := Real.sq_sqrt hp_pos.le
    have hp_ge : (97 : ℝ) ≤ s ^ 2 := by rw [hs_sq]; exact_mod_cast hp
    have hp_le : s ^ 2 ≤ 2916 := by rw [hs_sq]; exact_mod_cast hp_small
    have hs_gt : (9.84 : ℝ) < s := by nlinarith
    have hs_le : s ≤ 54 := by nlinarith
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hdecomp : (p : ℝ) = 2 ^ 7 * ((p : ℝ) / 128) := by ring
    have hlog_p : Real.log p ≤ 3.9 + s ^ 2 / 128 := by
      have hmul : Real.log p = Real.log (2 ^ 7) + Real.log ((p : ℝ) / 128) := by
        conv_lhs => rw [hdecomp]
        exact Real.log_mul (by norm_num) (by positivity)
      have hpow : Real.log (2 ^ 7) = 7 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have hrem : Real.log ((p : ℝ) / 128) ≤ (p : ℝ) / 128 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [hmul, hpow, hs_sq]; linarith
    have hmul_le : s * Real.log p ≤ s * (3.9 + s ^ 2 / 128) :=
      mul_le_mul_of_nonneg_left hlog_p hs_nonneg
    have hpoly : 128 * (s * (3.9 + s ^ 2 / 128) + 3) < 128 * ((s ^ 2 + 1) / 2) := by
      have hfac : 64 * s ^ 2 - s ^ 3 - 499.2 * s - 320 =
          (s - 9.84) * (s * (54.16 - s) + 33.7344) + 11.946496 := by ring
      have hpos1 : 0 < s - 9.84 := by linarith
      have hpos2 : 0 < s * (54.16 - s) + 33.7344 := by nlinarith
      nlinarith
    have hfinal : s * Real.log p + 3 < (s ^ 2 + 1) / 2 := by linarith
    simpa [s, hs_sq] using hfinal
  · set t : ℝ := Real.sqrt (Real.sqrt p)
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht2 : t ^ 2 = Real.sqrt p := Real.sq_sqrt (Real.sqrt_nonneg p)
    have ht4 : t ^ 4 = p := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (Real.sqrt p) ^ 2 := by rw [ht2]
        _ = p := Real.sq_sqrt hp_pos.le
    have hp_gt : (2916 : ℝ) < t ^ 4 := by rw [ht4]; exact_mod_cast (by omega : 2916 < p)
    have ht2_pos : 0 ≤ t ^ 2 := sq_nonneg t
    have ht2_gt : (54 : ℝ) < t ^ 2 := by nlinarith
    have h734 : (7.34 : ℝ) ^ 2 < 54 := by norm_num
    have ht_gt : (7.34 : ℝ) < t := by nlinarith
    have ht_pos : 0 < t := by linarith
    have hlog_p : Real.log p ≤ 4 * (t - 1) := by
      have hpow : Real.log p = 4 * Real.log t := by rw [← ht4, Real.log_pow]; norm_num
      have hrem : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
      linarith
    have hmul_le : t ^ 2 * Real.log p ≤ t ^ 2 * (4 * (t - 1)) :=
      mul_le_mul_of_nonneg_left hlog_p ht2_pos
    have hpoly : t ^ 2 * (4 * (t - 1)) + 3 < (t ^ 4 + 1) / 2 := by
      have hfac : t ^ 4 - 8 * t ^ 3 + 8 * t ^ 2 - 5 = t ^ 2 * ((t - 4) ^ 2 - 8) - 5 := by ring
      have hsq4 : (3.34 : ℝ) ^ 2 ≤ (t - 4) ^ 2 := by nlinarith
      have hbase : (7.34 : ℝ) ^ 2 ≤ t ^ 2 := by nlinarith
      nlinarith
    have hfinal : t ^ 2 * Real.log p + 3 < (t ^ 4 + 1) / 2 := by linarith
    simpa [t, ht2, ht4] using hfinal

/-- The finite set of intersection sizes `|(L ∩ embedAG2Set S)|` over all projective lines `L`
passing through `P`. -/
noncomputable def lineCardSet {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p × ZMod p))
    (P : ℙ (ZMod p) (Fin 3 → ZMod p)) : Finset ℕ := by
  classical
  exact ((Finset.univ : Finset (ZMod p × ZMod p × ZMod p)).filter fun t ↦
    ∃ habc : t.1 ≠ 0 ∨ t.2.1 ≠ 0 ∨ t.2.2 ≠ 0, P ∈ projLine t.1 t.2.1 t.2.2 habc).image fun t ↦
    if habc : t.1 ≠ 0 ∨ t.2.1 ≠ 0 ∨ t.2.2 ≠ 0 then
      ((projLine t.1 t.2.1 t.2.2 habc) ∩ embedAG2Set S).card
    else 0

/-- Membership characterization for `lineCardSet`. -/
theorem mem_lineCardSet_iff {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p × ZMod p))
    (P : ℙ (ZMod p) (Fin 3 → ZMod p)) (k : ℕ) :
    k ∈ lineCardSet S P ↔
      ∃ (a b c : ZMod p) (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0),
        P ∈ projLine a b c habc ∧
        ((projLine a b c habc) ∩ embedAG2Set S).card = k := by
  classical
  simp only [lineCardSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨a, b, c, ⟨habc, hP⟩, hk⟩
    split_ifs at hk
    exact ⟨a, b, c, habc, hP, hk⟩
  · rintro ⟨a, b, c, habc, hP, hk⟩
    exact ⟨a, b, c, ⟨habc, hP⟩, by split_ifs; exact hk⟩

/-- If `g : PGL(3, ZMod p)` stabilizes `embedAG2Set S`, then `lineCardSet S (pglAct g P)` equals
`lineCardSet S P`. -/
theorem lineCardSet_pglAct {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p × ZMod p))
    {g : PGL(3, ZMod p)}
    (hg : (embedAG2Set S).image (pglAct g) = embedAG2Set S)
    (P : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    lineCardSet S (pglAct g P) = lineCardSet S P := by
  classical
  have hinv_stab : (embedAG2Set S).image (pglAct g⁻¹) = embedAG2Set S := by
    calc (embedAG2Set S).image (pglAct g⁻¹)
        = ((embedAG2Set S).image (pglAct g)).image (pglAct g⁻¹) := by rw [hg]
      _ = (embedAG2Set S).image (pglAct g⁻¹ ∘ pglAct g) := Finset.image_image
      _ = embedAG2Set S := by ext Q; simp [← pglAct_mul]
  have hstep : ∀ (h : PGL(3, ZMod p)) (Q : ℙ (ZMod p) (Fin 3 → ZMod p)),
      (embedAG2Set S).image (pglAct h) = embedAG2Set S →
      lineCardSet S Q ⊆ lineCardSet S (pglAct h Q) := by
    intro h Q hh k hk
    rw [mem_lineCardSet_iff] at hk ⊢
    obtain ⟨a, b, c, habc, hQ, hcard⟩ := hk
    obtain ⟨a', b', c', habc', himg⟩ := image_projLine_pglAct h a b c habc
    refine ⟨a', b', c', habc', ?_, ?_⟩
    · rw [← himg]; exact Finset.mem_image.mpr ⟨Q, hQ, rfl⟩
    · have hinter : (projLine a' b' c' habc') ∩ embedAG2Set S =
          ((projLine a b c habc) ∩ embedAG2Set S).image (pglAct h) := by
        rw [← himg]
        nth_rw 1 [← hh]
        ext R
        simp only [Finset.mem_inter, Finset.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨R₁, hR₁, hR_eq1⟩, ⟨R₂, hR₂, hR_eq2⟩⟩
          have hR12 : R₁ = R₂ := (pglAct_bijective h).1 (hR_eq1.trans hR_eq2.symm)
          subst hR12
          exact ⟨R₁, ⟨hR₁, hR₂⟩, hR_eq1⟩
        · rintro ⟨R₁, ⟨hR₁, hR₂⟩, rfl⟩
          exact ⟨⟨R₁, hR₁, rfl⟩, ⟨R₁, hR₂, rfl⟩⟩
      rw [hinter, Finset.card_image_of_injective _ (pglAct_bijective h).1, hcard]
  refine Finset.Subset.antisymm ?_ (hstep g P hg)
  have hback := hstep g⁻¹ (pglAct g P) hinv_stab
  rwa [← pglAct_mul, inv_mul_cancel, pglAct_one] at hback

/-- For any point `P ∉ {dirPoint (some 0), dirPoint none}`, the lines through `P` meet
`embedAG2Set (belowParabola α 0 γ)` in at most `√p ln p + 3` distinct sizes. -/
theorem card_lineCardSet_le_of_ne_dirPoint_zero_none {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) {P : ℙ (ZMod p) (Fin 3 → ZMod p)}
    (hP0 : P ≠ dirPoint (some 0)) (hPinf : P ≠ dirPoint none) :
    ((lineCardSet (belowParabola α 0 γ) P).card : ℝ) ≤ Real.sqrt p * Real.log p + 3 := by
  classical
  set S := belowParabola α 0 γ
  set img₁ := Finset.univ.image (projFn S (some 1))
  have himg₁_card : (img₁.card : ℝ) ≤ Real.sqrt p * Real.log p + 1 :=
    (projFn_belowParabola_interval hp hα 0 γ one_ne_zero).2.2.2
  have hshift_mem : ∀ {d : ZMod p} (_hd : d ≠ 0) (b : ZMod p), projFn S (some d) b ∈ img₁ := by
    intro d hd b
    rw [projFn_belowParabola_cyclic_shift hp hα 0 γ hd b]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  rcases point_eq_dirPoint_or_embedAG2Point P with ⟨d, rfl⟩ | ⟨⟨x₀, y₀⟩, rfl⟩
  · rcases d with _ | d
    · exact absurd rfl hPinf
    · have hd0 : d ≠ 0 := fun h ↦ hP0 (congrArg (dirPoint ∘ some) h)
      have hsub : lineCardSet S (dirPoint (some d)) ⊆ insert 0 img₁ := by
        intro k hk
        rw [mem_lineCardSet_iff] at hk
        obtain ⟨a, b, c, habc, hmem, hcard⟩ := hk
        rw [dirPoint_some_mem_projLine_iff] at hmem
        by_cases hb : b = 0
        · subst hb
          have ha0 : a = 0 := by simpa using hmem
          subst ha0
          rw [card_projLine_inter_embedAG2Set_lineInf] at hcard
          subst hcard; exact Finset.mem_insert_self _ _
        · rw [card_projLine_inter_embedAG2Set_of_b_ne_zero a b c hb] at hcard
          subst hcard
          have ha_eq : -a = b * d := by linear_combination -hmem
          have hslope : -a * b⁻¹ = d := by
            calc -a * b⁻¹ = (b * d) * b⁻¹ := by rw [ha_eq]
              _ = (b * b⁻¹) * d := by ring
              _ = d := by rw [mul_inv_cancel₀ hb, one_mul]
          rw [hslope]; exact Finset.mem_insert_of_mem (hshift_mem hd0 _)
      have hle : (lineCardSet S (dirPoint (some d))).card ≤ img₁.card + 1 :=
        (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hleR : ((lineCardSet S (dirPoint (some d))).card : ℝ) ≤ (img₁.card : ℝ) + 1 := by
        exact_mod_cast hle
      linarith
  · set c₀ : ℕ := projFn S none (-x₀)
    set c₁ : ℕ := projFn S (some 0) y₀
    have hsub : lineCardSet S (embedAG2Point (x₀, y₀)) ⊆ insert c₀ (insert c₁ img₁) := by
      intro k hk
      rw [mem_lineCardSet_iff] at hk
      obtain ⟨a, b, c, habc, hmem, hcard⟩ := hk
      rw [embedAG2Point_mem_projLine_iff] at hmem
      by_cases hb : b = 0
      · subst hb
        have ha : a ≠ 0 := by
          rcases habc with h | h | h
          · exact h
          · exact absurd rfl h
          · intro ha0; apply h; simpa [ha0] using hmem
        rw [card_projLine_inter_embedAG2Set_of_b_eq_zero a c ha] at hcard
        subst hcard
        have hc_eq : c = -(a * x₀) := by linear_combination hmem
        have hint : c * a⁻¹ = -x₀ := by
          calc c * a⁻¹ = -(a * x₀) * a⁻¹ := by rw [hc_eq]
            _ = -(a * a⁻¹) * x₀ := by ring
            _ = -x₀ := by rw [mul_inv_cancel₀ ha]; ring
        rw [hint]; exact Finset.mem_insert_self _ _
      · rw [card_projLine_inter_embedAG2Set_of_b_ne_zero a b c hb] at hcard
        subst hcard
        by_cases ha : a = 0
        · subst ha
          have hint : -c * b⁻¹ = y₀ := by
            have hby : b * y₀ = -c := by linear_combination hmem
            calc -c * b⁻¹ = (b * y₀) * b⁻¹ := by rw [hby]
              _ = (b * b⁻¹) * y₀ := by ring
              _ = y₀ := by rw [mul_inv_cancel₀ hb, one_mul]
          simp only [neg_zero, zero_mul, hint]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have hsl : -a * b⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) (inv_ne_zero hb)
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hshift_mem hsl _))
    have hle : (lineCardSet S (embedAG2Point (x₀, y₀))).card ≤ img₁.card + 2 :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
    have hleR : ((lineCardSet S (embedAG2Point (x₀, y₀))).card : ℝ) ≤ (img₁.card : ℝ) + 2 := by
      exact_mod_cast hle
    linarith

private def quadImg {p : ℕ} [Fact p.Prime] (α γ : ZMod p) : Finset (ZMod p) :=
  Finset.univ.image fun x : ZMod p ↦ α * x ^ 2 + γ

private lemma quadImg_eq_image_squares {p : ℕ} [Fact p.Prime] (α γ : ZMod p) :
    quadImg α γ = (insert 0 (nonZeroSquares p)).image (fun s ↦ α * s + γ) := by
  ext y
  simp only [quadImg, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    mem_nonZeroSquares]
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ^ 2 = 0
    · exact ⟨0, Or.inl rfl, by rw [hx, mul_zero]⟩
    · exact ⟨x ^ 2, Or.inr ⟨hx, x, sq x⟩, rfl⟩
  · rintro ⟨s, rfl | ⟨_, r, rfl⟩, rfl⟩
    · exact ⟨0, by simp⟩
    · exact ⟨r, by ring⟩

private lemma card_quadImg {p : ℕ} [Fact p.Prime] (hp : 2 < p) {α : ZMod p} (hα : α ≠ 0)
    (γ : ZMod p) :
    (quadImg α γ).card = (p + 1) / 2 := by
  rw [quadImg_eq_image_squares, Finset.card_image_of_injective _ (fun s₁ s₂ h ↦
    mul_left_cancel₀ hα (add_right_cancel h)), Finset.card_insert_of_notMem,
    card_nonZeroSquares p hp]
  · have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
    omega
  · simp [mem_nonZeroSquares]

/-- The lines through `dirPoint none` (`(∞)`) intersect `embedAG2Set (belowParabola α 0 γ)` in
at least `(p + 1) / 2` distinct sizes. -/
theorem card_lineCardSet_dirPoint_none_ge {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) :
    (p + 1) / 2 ≤ (lineCardSet (belowParabola α 0 γ) (dirPoint none)).card := by
  have hsub : (quadImg α γ).image (nu p) ⊆ lineCardSet (belowParabola α 0 γ) (dirPoint none) := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨y, hy, rfl⟩ := hk
    rw [quadImg, Finset.mem_image] at hy
    obtain ⟨x, _, rfl⟩ := hy
    rw [mem_lineCardSet_iff]
    refine ⟨1, 0, -x, Or.inl one_ne_zero, (dirPoint_none_mem_projLine_iff 1 0 (-x) _).mpr rfl, ?_⟩
    rw [card_projLine_inter_embedAG2Set_of_b_eq_zero 1 (-x) one_ne_zero, inv_one, mul_one]
    have hval := projFn_belowGraph_none (fun t : ZMod p ↦ α * t ^ 2 + 0 * t + γ) (-x)
    exact hval.trans (congr_arg (nu p) (by ring))
  have hinj : Function.Injective (nu p) := fun x y h ↦ ZMod.val_injective p h
  calc (p + 1) / 2 = (quadImg α γ).card := (card_quadImg hp hα γ).symm
    _ = ((quadImg α γ).image (nu p)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (lineCardSet (belowParabola α 0 γ) (dirPoint none)).card := Finset.card_le_card hsub

private def horzProjFn {p : ℕ} [Fact p.Prime] (α γ : ZMod p) (y : ZMod p) : ℕ :=
  projFn (belowParabola α 0 γ) (some 0) y

private lemma horzProjFn_eq_card_filter {p : ℕ} [Fact p.Prime] (α γ y : ZMod p) :
    horzProjFn α γ y =
      (Finset.univ.filter fun x : ZMod p ↦ nu p y < nu p (α * x ^ 2 + γ)).card := by
  dsimp [horzProjFn]
  rw [projFn_some]
  congr 1; ext x; simp [mem_belowParabola]

private lemma zmod_val_neg_one {p : ℕ} [Fact p.Prime] : (-1 : ZMod p).val = p - 1 := by
  rw [← nu_def, nu_neg p one_ne_zero, nu_one p (Fact.out : p.Prime).one_lt]

private lemma horzProjFn_neg_one {p : ℕ} [Fact p.Prime] (α γ : ZMod p) :
    horzProjFn α γ (-1) = 0 := by
  rw [horzProjFn_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _
  have hneg1 : nu p (-1 : ZMod p) = p - 1 := by rw [nu_def, zmod_val_neg_one]
  have hlt : nu p (α * x ^ 2 + γ) < p := nu_lt p _
  omega

private def fiberMult {p : ℕ} [Fact p.Prime] (α γ z : ZMod p) : ℕ :=
  (Finset.univ.filter fun x : ZMod p ↦ α * x ^ 2 + γ = z).card

private lemma fiberMult_mem_iff {p : ℕ} [Fact p.Prime] (α γ z : ZMod p) :
    0 < fiberMult α γ z ↔ z ∈ quadImg α γ := by
  simp [fiberMult, Finset.card_pos, Finset.filter_nonempty_iff, quadImg]

private lemma fiberMult_eq_one_iff {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (γ z : ZMod p) :
    fiberMult α γ z = 1 ↔ z = γ := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hcast : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at hcast
    exact Nat.not_dvd_of_pos_of_lt two_pos hp hcast
  constructor
  · intro h1
    by_contra hne
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < fiberMult α γ z by omega)
    rw [Finset.mem_filter] at hr
    have hr0 : r ≠ 0 := fun h0 ↦ hne (by simpa [h0] using hr.2.symm)
    have hr_neg : r ≠ -r := fun h ↦
      (mul_eq_zero.mp (show 2 * r = 0 by linear_combination h)).elim h2 hr0
    have hpair : ({r, -r} : Finset (ZMod p)) ⊆
        Finset.univ.filter fun x : ZMod p ↦ α * x ^ 2 + γ = z := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl
      · exact hr.2
      · linear_combination hr.2
    have hge2 : 2 ≤ fiberMult α γ z := by
      rw [← Finset.card_pair hr_neg]; exact Finset.card_le_card hpair
    omega
  · intro hzg
    subst hzg
    have heq : (Finset.univ.filter fun x : ZMod p ↦ α * x ^ 2 + z = z) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have hmul : α * x ^ 2 = 0 := add_right_cancel (h.trans (zero_add z).symm)
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul).resolve_left hα)
      · rintro rfl; simp
    dsimp [fiberMult]
    rw [heq, Finset.card_singleton]

private lemma horzProjFn_step {p : ℕ} [Fact p.Prime] (α γ : ZMod p) {y : ZMod p} (hy : y ≠ -1) :
    horzProjFn α γ y = horzProjFn α γ (y + 1) + fiberMult α γ (y + 1) := by
  have hy_val : y.val ≠ p - 1 := fun h ↦
    hy (ZMod.val_injective p (by rw [zmod_val_neg_one]; exact h))
  have hlt : y.val < p := ZMod.val_lt y
  have hsucc : nu p (y + 1) = nu p y + 1 := by
    simp only [nu_def]; rw [ZMod.val_add, ZMod.val_one p, Nat.mod_eq_of_lt (by omega)]
  rw [horzProjFn_eq_card_filter, horzProjFn_eq_card_filter, fiberMult,
    ← Finset.card_union_of_disjoint]
  · congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hx; rw [hsucc]
      by_cases heq : α * x ^ 2 + γ = y + 1
      · exact Or.inr heq
      · refine Or.inl ?_
        have hne_val : nu p (α * x ^ 2 + γ) ≠ nu p (y + 1) := fun h ↦ heq (ZMod.val_injective p h)
        rw [hsucc] at hne_val; omega
    · rintro (hx | heq)
      · rw [hsucc] at hx; omega
      · rw [heq, hsucc]; omega
  · rw [Finset.disjoint_filter]; intro x _ h1 h2; rw [h2] at h1; omega

private def walkY {p : ℕ} [Fact p.Prime] (k : ℕ) : ZMod p :=
  ((p - 1 - k : ℕ) : ZMod p)

private lemma walkY_zero {p : ℕ} [Fact p.Prime] : walkY (p := p) 0 = -1 := by
  apply ZMod.val_injective p
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [walkY, ZMod.val_natCast, zmod_val_neg_one, Nat.sub_zero, Nat.mod_eq_of_lt (by omega)]

private lemma walkY_succ_add_one {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k + 1 < p) :
    walkY (p := p) (k + 1) + 1 = walkY (p := p) k := by
  apply ZMod.val_injective p
  have hv1 : (walkY (p := p) (k + 1)).val = p - 1 - (k + 1) := by
    simp only [walkY, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  have hv0 : (walkY (p := p) k).val = p - 1 - k := by
    simp only [walkY, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  rw [ZMod.val_add, ZMod.val_one p, hv1, hv0, Nat.mod_eq_of_lt (by omega)]; omega

private lemma walkY_succ_ne_neg_one {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k + 1 < p) :
    walkY (p := p) (k + 1) ≠ -1 := by
  intro h
  have hv1 : (walkY (p := p) (k + 1)).val = p - 1 - (k + 1) := by
    simp only [walkY, ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  have h2 := congr_arg ZMod.val h
  rw [hv1, zmod_val_neg_one] at h2; omega

private lemma walkY_bijective {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∃ k < p, walkY (p := p) k = y := by
  have hy : y.val < p := ZMod.val_lt y
  refine ⟨p - 1 - y.val, by omega, ?_⟩
  apply ZMod.val_injective p
  simp only [walkY, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : p - 1 - (p - 1 - y.val) < p)]
  omega

private lemma walkY_inj {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℕ} (hk₁ : k₁ < p) (hk₂ : k₂ < p)
    (h : walkY (p := p) k₁ = walkY (p := p) k₂) : k₁ = k₂ := by
  have hval := congr_arg ZMod.val h
  simp only [walkY, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : p - 1 - k₁ < p),
    Nat.mod_eq_of_lt (by omega : p - 1 - k₂ < p)] at hval
  omega

private lemma horzProjFn_walkY_step {p : ℕ} [Fact p.Prime] (α γ : ZMod p) {k : ℕ} (hk : k + 1 < p) :
    horzProjFn α γ (walkY (k + 1)) =
      horzProjFn α γ (walkY k) + fiberMult α γ (walkY k) := by
  rw [horzProjFn_step α γ (walkY_succ_ne_neg_one hk), walkY_succ_add_one hk]

private lemma horzProjFn_walkY_mono {p : ℕ} [Fact p.Prime] (α γ : ZMod p)
    {i j : ℕ} (hij : i ≤ j) (hj : j < p) :
    horzProjFn α γ (walkY i) ≤ horzProjFn α γ (walkY j) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m him ih =>
    have hstep := horzProjFn_walkY_step α γ hj
    have ih' := ih (Nat.lt_of_succ_lt hj)
    omega

/-- The lines through `dirPoint (some 0)` (`(0)`) intersect `embedAG2Set (belowParabola α 0 γ)` in
at least `(p + 1) / 2` distinct sizes. -/
theorem card_lineCardSet_dirPoint_some_zero_ge {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) :
    (p + 1) / 2 ≤ (lineCardSet (belowParabola α 0 γ) (dirPoint (some 0))).card := by
  set S := belowParabola α 0 γ
  have hmem_horz : ∀ y : ZMod p, horzProjFn α γ y ∈ lineCardSet S (dirPoint (some 0)) := by
    intro y
    rw [mem_lineCardSet_iff]
    refine ⟨0, -1, y, Or.inr (Or.inl (neg_ne_zero.mpr one_ne_zero)), ?_, ?_⟩
    · simp [dirPoint_some_mem_projLine_iff]
    · rw [card_projLine_inter_embedAG2Set_of_b_ne_zero 0 (-1) y (neg_ne_zero.mpr one_ne_zero)]
      simp [horzProjFn, S]
  let jumps := (Finset.range (p - 1)).filter fun k ↦ walkY (p := p) k ∈ quadImg α γ
  have hjumps_card : (p - 1) / 2 ≤ jumps.card := by
    have hsub : (quadImg α γ).erase 0 ⊆ jumps.image (walkY (p := p)) := by
      intro z hz
      rw [Finset.mem_erase] at hz
      obtain ⟨k, hk, rfl⟩ := walkY_bijective z
      refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hz.2⟩, rfl⟩
      by_contra hge
      have hkp : k = p - 1 := by omega
      subst hkp
      exact hz.1 (ZMod.val_injective p (by simp [walkY]))
    have hinj_on : Set.InjOn (walkY (p := p)) (jumps : Set ℕ) := by
      intro k₁ hk₁ k₂ hk₂ h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      exact walkY_inj (by omega) (by omega) h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj_on] at hle
    have herase : (quadImg α γ).card - 1 ≤ ((quadImg α γ).erase 0).card :=
      Finset.pred_card_le_card_erase
    rw [card_quadImg hp hα γ] at herase
    have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
    omega
  let vals := insert 0 (jumps.image fun k ↦ horzProjFn α γ (walkY (k + 1)))
  have hvals_sub : vals ⊆ lineCardSet S (dirPoint (some 0)) := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv2
    · simpa [walkY_zero, horzProjFn_neg_one] using hmem_horz (walkY 0)
    · rcases Finset.mem_image.mp hv2 with ⟨k, _, rfl⟩; exact hmem_horz _
  have h0_notMem : 0 ∉ jumps.image fun k ↦ horzProjFn α γ (walkY (k + 1)) := by
    simp only [Finset.mem_image, jumps, Finset.mem_filter, Finset.mem_range]
    rintro ⟨k, ⟨hk, hmem⟩, h0⟩
    have hstep := horzProjFn_walkY_step α γ (by omega : k + 1 < p)
    have hpos : 0 < fiberMult α γ (walkY k) := (fiberMult_mem_iff α γ _).mpr hmem
    omega
  have hinj_vals : Set.InjOn (fun k ↦ horzProjFn α γ (walkY (k + 1))) (jumps : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ h
    dsimp only at h
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    by_contra hne
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have hstep := horzProjFn_walkY_step α γ (by omega : k₂ + 1 < p)
      have hpos : 0 < fiberMult α γ (walkY k₂) := (fiberMult_mem_iff α γ _).mpr hk₂.2
      have hmono := horzProjFn_walkY_mono α γ (show k₁ + 1 ≤ k₂ by omega) (by omega)
      omega
    · exact hne rfl
    · have hstep := horzProjFn_walkY_step α γ (by omega : k₁ + 1 < p)
      have hpos : 0 < fiberMult α γ (walkY k₁) := (fiberMult_mem_iff α γ _).mpr hk₁.2
      have hmono := horzProjFn_walkY_mono α γ (show k₂ + 1 ≤ k₁ by omega) (by omega)
      omega
  have hvals_card : vals.card = jumps.card + 1 := by
    rw [Finset.card_insert_of_notMem h0_notMem, Finset.card_image_of_injOn hinj_vals]
  have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hle_final := Finset.card_le_card hvals_sub
  omega

/-- Number of integers `k ∈ lineCardSet S P` such that `k + 1 ∈ lineCardSet S P`. -/
noncomputable def consecutiveCount {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p × ZMod p))
    (P : ℙ (ZMod p) (Fin 3 → ZMod p)) : ℕ :=
  ((lineCardSet S P).filter fun k ↦ k + 1 ∈ lineCardSet S P).card

/-- `consecutiveCount` is invariant under projectivities stabilizing `embedAG2Set S`. -/
theorem consecutiveCount_pglAct {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p × ZMod p))
    {g : PGL(3, ZMod p)}
    (hg : (embedAG2Set S).image (pglAct g) = embedAG2Set S)
    (P : ℙ (ZMod p) (Fin 3 → ZMod p)) :
    consecutiveCount S (pglAct g P) = consecutiveCount S P := by
  simp only [consecutiveCount, lineCardSet_pglAct S hg P]

/-- For `p ≥ 97`, `consecutiveCount (belowParabola α 0 γ) (dirPoint none) ≥ 23`. -/
theorem consecutiveCount_dirPoint_none_ge {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) :
    23 ≤ consecutiveCount (belowParabola α 0 γ) (dirPoint none) := by
  have hp2 : 2 < p := by omega
  have hquad := quadratic_image_consecutive_pairs hp2 α 0 γ hα
  dsimp only at hquad
  set f : Polynomial (ZMod p) :=
    Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C γ
  set imf : Finset (ZMod p) := Finset.univ.image fun x ↦ f.eval x
  have himf_eq : imf = quadImg α γ := by
    ext z
    simp only [imf, quadImg, f, Finset.mem_image, Finset.mem_univ, true_and, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_mul,
      add_zero]
  have hmem_inf : ∀ z ∈ quadImg α γ,
      nu p z ∈ lineCardSet (belowParabola α 0 γ) (dirPoint none) := by
    intro z hz; rw [quadImg, Finset.mem_image] at hz; obtain ⟨x, _, rfl⟩ := hz
    rw [mem_lineCardSet_iff]
    refine ⟨1, 0, -x, Or.inl one_ne_zero, (dirPoint_none_mem_projLine_iff 1 0 (-x) _).mpr rfl, ?_⟩
    rw [card_projLine_inter_embedAG2Set_of_b_eq_zero 1 (-x) one_ne_zero, inv_one, mul_one]
    have hval := projFn_belowGraph_none (fun t : ZMod p ↦ α * t ^ 2 + 0 * t + γ) (-x)
    exact hval.trans (congr_arg (nu p) (by ring))
  let pairs := (imf ×ˢ imf).filter fun (ab : ZMod p × ZMod p) ↦ AreConsecutive ab.1 ab.2
  have hsub : pairs.image (fun ab ↦ nu p ab.1) ⊆
      (lineCardSet (belowParabola α 0 γ) (dirPoint none)).filter fun k ↦
        k + 1 ∈ lineCardSet (belowParabola α 0 γ) (dirPoint none) := by
    intro k hk; rw [Finset.mem_image] at hk; obtain ⟨⟨a, b⟩, hab, rfl⟩ := hk
    rw [Finset.mem_filter, Finset.mem_product, himf_eq] at hab; dsimp only at hab
    rcases hab with ⟨⟨ha, hb⟩, hbeq, hb0⟩
    have ha_ne_neg1 : a ≠ -1 := fun h1 ↦ hb0 (by rw [hbeq, h1, neg_add_cancel])
    have haval : a.val ≠ p - 1 := fun hv ↦
      ha_ne_neg1 (ZMod.val_injective p (by rw [zmod_val_neg_one]; exact hv))
    have halt : a.val < p := ZMod.val_lt a
    have hsucc : nu p b = nu p a + 1 := by
      rw [hbeq]; simp only [nu_def]; rw [ZMod.val_add, ZMod.val_one p, Nat.mod_eq_of_lt (by omega)]
    exact Finset.mem_filter.mpr ⟨hmem_inf a ha, hsucc ▸ hmem_inf b hb⟩
  have hinj : Set.InjOn (fun ab : ZMod p × ZMod p ↦ nu p ab.1) (pairs : Set (ZMod p × ZMod p)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂; dsimp only at h h₁ h₂
    have ha : a₁ = a₂ := ZMod.val_injective p h
    exact Prod.ext ha (h₁.2.1.trans (ha ▸ h₂.2.1.symm))
  have hcard_le : pairs.card ≤ consecutiveCount (belowParabola α 0 γ) (dirPoint none) := by
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
  have hcardR : (23 : ℝ) ≤ (consecutiveCount (belowParabola α 0 γ) (dirPoint none) : ℝ) := by
    have hpR : (97 : ℝ) ≤ p := by exact_mod_cast hp
    have hleR : (pairs.card : ℝ) ≤ (consecutiveCount (belowParabola α 0 γ) (dirPoint none) : ℝ) :=
      Nat.cast_le.mpr hcard_le
    linarith
  exact_mod_cast hcardR

/-- For every odd prime `p > 2`,
`consecutiveCount (belowParabola α 0 γ) (dirPoint (some 0)) ≤ 1`. -/
theorem consecutiveCount_dirPoint_some_zero_le_one {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) :
    consecutiveCount (belowParabola α 0 γ) (dirPoint (some 0)) ≤ 1 := by
  set S := belowParabola α 0 γ
  have hmem_walk : ∀ k ∈ lineCardSet S (dirPoint (some 0)),
      ∃ i < p, horzProjFn α γ (walkY i) = k := by
    intro k hk
    rw [mem_lineCardSet_iff] at hk
    obtain ⟨a, b, c, habc, hmem, hcard⟩ := hk
    rw [dirPoint_some_mem_projLine_iff] at hmem
    have ha0 : a = 0 := by simpa using hmem
    subst ha0
    by_cases hb : b = 0
    · subst hb
      rw [card_projLine_inter_embedAG2Set_lineInf] at hcard
      exact ⟨0, (Fact.out : p.Prime).pos, by rw [walkY_zero, horzProjFn_neg_one, ← hcard]⟩
    · rw [card_projLine_inter_embedAG2Set_of_b_ne_zero 0 b c hb] at hcard
      simp only [neg_zero, zero_mul] at hcard
      obtain ⟨i, hi, hwi⟩ := walkY_bijective (p := p) (-c * b⁻¹)
      exact ⟨i, hi, hwi ▸ hcard⟩
  have hsub : ((lineCardSet S (dirPoint (some 0))).filter fun k ↦
      k + 1 ∈ lineCardSet S (dirPoint (some 0))) ⊆ {horzProjFn α γ γ} := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_singleton]
    obtain ⟨i, hi, hci⟩ := hmem_walk c hc.1
    obtain ⟨j, hj, hcj⟩ := hmem_walk (c + 1) hc.2
    have hij : i < j := by
      by_contra hle
      have hmono := horzProjFn_walkY_mono α γ (Nat.le_of_not_gt hle) hi
      rw [hcj, hci] at hmono
      omega
    obtain ⟨m, hm, hmc⟩ : ∃ m < p - 1,
        horzProjFn α γ (walkY m) = c ∧ horzProjFn α γ (walkY (m + 1)) = c + 1 := by
      have hex : ∀ (k i₀ : ℕ), i₀ + k = j → horzProjFn α γ (walkY i₀) = c →
          ∃ m, i₀ ≤ m ∧ m + 1 ≤ j ∧
            horzProjFn α γ (walkY m) = c ∧ horzProjFn α γ (walkY (m + 1)) = c + 1 := by
        intro k
        induction k with
        | zero =>
          intro i₀ hk hci₀
          subst hk
          simp only [Nat.add_zero] at hcj
          rw [hci₀] at hcj
          omega
        | succ k' ih =>
          intro i₀ hk hci₀
          by_cases hmid : horzProjFn α γ (walkY (i₀ + 1)) = c
          · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := ih (i₀ + 1) (by omega) hmid
            exact ⟨m, by omega, hm2, hm3, hm4⟩
          · refine ⟨i₀, le_rfl, by omega, hci₀, ?_⟩
            have hle1 := horzProjFn_walkY_mono α γ (show i₀ + 1 ≤ j by omega) hj
            have hstep := horzProjFn_walkY_step α γ (by omega : i₀ + 1 < p)
            rw [hcj] at hle1
            omega
      obtain ⟨m, _, hm2, hm3, hm4⟩ := hex (j - i) i (by omega) hci
      exact ⟨m, by omega, hm3, hm4⟩
    have hstep := horzProjFn_walkY_step α γ (by omega : m + 1 < p)
    have hmult1 : fiberMult α γ (walkY m) = 1 := by omega
    rw [fiberMult_eq_one_iff hp hα γ] at hmult1
    rw [← hmc.1, hmult1]
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

/-- Any projectivity `g : PGL(3, ZMod p)` stabilizing `embedAG2Set (belowParabola α 0 γ)` for
`p ≥ 97` must fix both `dirPoint (some 0)` and `dirPoint none`. -/
theorem pglAct_fixes_dirPoint_zero_and_none {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) {g : PGL(3, ZMod p)}
    (hg : (embedAG2Set (belowParabola α 0 γ)).image (pglAct g) =
      embedAG2Set (belowParabola α 0 γ)) :
    pglAct g (dirPoint (some 0)) = dirPoint (some 0) ∧
      pglAct g (dirPoint none) = dirPoint none := by
  have hp2 : 2 < p := by omega
  have hthresh := sqrt_mul_log_add_three_lt hp
  have hhalf : ((p + 1 : ℝ) / 2) ≤ (((p + 1) / 2 : ℕ) : ℝ) := by
    have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).mod_two_eq_one_iff_ne_two).mpr (by omega)
    rw [Nat.cast_div (by omega : 2 ∣ p + 1) (by norm_num), Nat.cast_add, Nat.cast_one]; norm_num
  have hdist : ∀ Q : ℙ (ZMod p) (Fin 3 → ZMod p),
      (p + 1) / 2 ≤ (lineCardSet (belowParabola α 0 γ) Q).card →
      Q = dirPoint (some 0) ∨ Q = dirPoint none := by
    intro Q hQ; by_contra hnot; push Not at hnot
    have hle := card_lineCardSet_le_of_ne_dirPoint_zero_none hp2 hα γ hnot.1 hnot.2
    have hge : (((p + 1) / 2 : ℕ) : ℝ) ≤ ((lineCardSet (belowParabola α 0 γ) Q).card : ℝ) :=
      Nat.cast_le.mpr hQ
    linarith
  have hzero_cases : pglAct g (dirPoint (some 0)) = dirPoint (some 0) ∨
      pglAct g (dirPoint (some 0)) = dirPoint none :=
    hdist _ (by rw [lineCardSet_pglAct _ hg]; exact card_lineCardSet_dirPoint_some_zero_ge hp2 hα γ)
  have hnone_cases : pglAct g (dirPoint none) = dirPoint (some 0) ∨
      pglAct g (dirPoint none) = dirPoint none :=
    hdist _ (by rw [lineCardSet_pglAct _ hg]; exact card_lineCardSet_dirPoint_none_ge hp2 hα γ)
  have hge := consecutiveCount_dirPoint_none_ge hp hα γ
  have hle := consecutiveCount_dirPoint_some_zero_le_one hp2 hα γ
  have hzero : pglAct g (dirPoint (some 0)) = dirPoint (some 0) := by
    rcases hzero_cases with h | h
    · exact h
    · have hcc := consecutiveCount_pglAct (belowParabola α 0 γ) hg (dirPoint (some 0))
      rw [h] at hcc; omega
  have hnone : pglAct g (dirPoint none) = dirPoint none := by
    rcases hnone_cases with h | h
    · have hcc := consecutiveCount_pglAct (belowParabola α 0 γ) hg (dirPoint none)
      rw [h] at hcc; omega
    · exact h
  exact ⟨hzero, hnone⟩

end IntersectionSpectra

section SymmetryTheorem

private noncomputable def horzLine {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    Finset (ℙ (ZMod p) (Fin 3 → ZMod p)) :=
  projLine 0 (-1) y (Or.inr (Or.inl (neg_ne_zero.mpr one_ne_zero)))

private lemma unique_horzLine_of_consecutive_quadImg {p : ℕ} [Fact p.Prime]
    {α : ZMod p} (γ : ZMod p) {z : ZMod p}
    (hz0 : z ≠ 0) (hz_neg1 : z ≠ -1) (hz : z ∈ quadImg α γ) (hz1 : z + 1 ∈ quadImg α γ) :
    ∀ (a b c : ZMod p) (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0),
      dirPoint (some 0) ∈ projLine a b c habc →
      ((projLine a b c habc) ∩ embedAG2Set (belowParabola α 0 γ)).card =
        horzProjFn α γ z →
      projLine a b c habc = horzLine z := by
  classical
  obtain ⟨k, hk, rfl⟩ := walkY_bijective (p := p) z
  have hk_ne_last : k ≠ p - 1 := fun hkp ↦ hz0 (ZMod.val_injective p (by subst hkp; simp [walkY]))
  have hk_ne_zero : k ≠ 0 := fun hk0 ↦ hz_neg1 (by subst hk0; exact walkY_zero)
  have hstep_k := horzProjFn_walkY_step α γ (show k + 1 < p by omega)
  have hstep_km1 : horzProjFn α γ (walkY k) =
      horzProjFn α γ (walkY (k - 1)) + fiberMult α γ (walkY (k - 1)) := by
    have h := horzProjFn_walkY_step α γ (show (k - 1) + 1 < p by omega)
    rwa [show k - 1 + 1 = k by omega] at h
  have hwalk_km1 : walkY (p := p) (k - 1) = walkY (p := p) k + 1 := by
    have h := walkY_succ_add_one (p := p) (show (k - 1) + 1 < p by omega)
    rw [show k - 1 + 1 = k by omega] at h; exact h.symm
  have hmult_k : 0 < fiberMult α γ (walkY k) := (fiberMult_mem_iff α γ _).mpr hz
  have hmult_km1 : 0 < fiberMult α γ (walkY (k - 1)) :=
    (fiberMult_mem_iff α γ _).mpr (hwalk_km1 ▸ hz1)
  intro a b c habc hmem hcard
  rw [dirPoint_some_mem_projLine_iff] at hmem
  have ha0 : a = 0 := by simpa using hmem
  subst ha0
  by_cases hb : b = 0
  · subst hb; rw [card_projLine_inter_embedAG2Set_lineInf] at hcard; omega
  · rw [card_projLine_inter_embedAG2Set_of_b_ne_zero 0 b c hb] at hcard
    simp only [neg_zero, zero_mul] at hcard
    change horzProjFn α γ (-c * b⁻¹) = horzProjFn α γ (walkY k) at hcard
    obtain ⟨m, hm, hwm⟩ := walkY_bijective (p := p) (-c * b⁻¹)
    rw [← hwm] at hcard
    have hmk : m = k := by
      by_contra hne
      rcases lt_trichotomy m k with hlt | rfl | hgt
      · have hle := horzProjFn_walkY_mono α γ (show m ≤ k - 1 by omega) (by omega); omega
      · exact hne rfl
      · have hle := horzProjFn_walkY_mono α γ (show k + 1 ≤ m by omega) hm; omega
    subst hmk
    have hy_eq : -c * b⁻¹ = walkY m := hwm.symm
    ext Q; induction Q using Projectivization.ind with | h v hv =>
    simp only [horzLine, mem_projLine_mk, zero_mul, zero_add]
    have hc_eq : c = -b * walkY m := by
      calc c = b * (c * b⁻¹) := by rw [mul_comm c b⁻¹, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]
        _ = -b * (-c * b⁻¹) := by ring
        _ = -b * walkY m := by rw [hy_eq]
    rw [hc_eq]
    refine ⟨fun h ↦ (mul_eq_zero.mp (show b * (-1 * v 1 + walkY m * v 2) = 0 by
      linear_combination -h)).resolve_left hb, fun h ↦ by linear_combination -b * h⟩

private lemma matrix_form_of_stabilizes {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p)
    {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p) {g : PGL(3, ZMod p)}
    (hg : (embedAG2Set (belowParabola α 0 γ)).image (pglAct g) =
      embedAG2Set (belowParabola α 0 γ)) :
    ∃ (G : Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) (a b : ZMod p),
      g = Matrix.ProjGenLinGroup.mk G ∧ a ≠ 0 ∧
      (G : Matrix (Fin 3) (Fin 3) (ZMod p)) = ![![a, 0, b], ![0, 1, 0], ![0, 0, 1]] := by
  classical
  have hp2 : 2 < p := by omega
  obtain ⟨hfix0, hfixinf⟩ := pglAct_fixes_dirPoint_zero_and_none hp hα γ hg
  have hquad := quadratic_image_consecutive_pairs hp2 α 0 γ hα
  dsimp only at hquad
  set f : Polynomial (ZMod p) :=
    Polynomial.C α * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C γ
  set imf : Finset (ZMod p) := Finset.univ.image fun x ↦ f.eval x
  have himf_eq : imf = quadImg α γ := by
    ext z
    simp only [imf, quadImg, f, Finset.mem_image, Finset.mem_univ, true_and, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, zero_mul,
      add_zero]
  let goodZ := (quadImg α γ).filter fun z ↦ z ≠ 0 ∧ z ≠ -1 ∧ z + 1 ∈ quadImg α γ
  let pairs := (imf ×ˢ imf).filter fun (ab : ZMod p × ZMod p) ↦ AreConsecutive ab.1 ab.2
  have hsub : (pairs.erase (0, 1)).image (fun ab ↦ ab.1) ⊆ goodZ := by
    intro z hz; rw [Finset.mem_image] at hz; obtain ⟨⟨a, b⟩, hab, rfl⟩ := hz
    rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_product, himf_eq] at hab
    dsimp only at hab; rcases hab with ⟨hne01, ⟨ha, hb⟩, hbeq, hb0⟩
    have ha0 : a ≠ 0 := fun h0 ↦ hne01 (Prod.ext h0 (by simp [hbeq, h0]))
    exact Finset.mem_filter.mpr ⟨ha, ha0, fun h1 ↦ hb0 (by
      dsimp only at h1; rw [hbeq, h1, neg_add_cancel]), hbeq ▸ hb⟩
  have hinj : Set.InjOn (fun ab : ZMod p × ZMod p ↦ ab.1)
      ((pairs.erase (0, 1)) : Set (ZMod p × ZMod p)) := by
    intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at h₁ h₂; dsimp only at h h₁ h₂
    exact Prod.ext h (h₁.2.2.1.trans (h ▸ h₂.2.2.1.symm))
  have hgood_card : 2 ≤ goodZ.card := by
    have hle := Finset.card_le_card hsub; rw [Finset.card_image_of_injOn hinj] at hle
    have herase : pairs.card - 1 ≤ (pairs.erase (0, 1)).card := Finset.pred_card_le_card_erase
    have hpR : (97 : ℝ) ≤ p := by exact_mod_cast hp
    have hpairs : 23 ≤ pairs.card := by
      exact_mod_cast (show (23 : ℝ) ≤ (pairs.card : ℝ) by linarith)
    omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp hgood_card
  rw [Finset.mem_filter] at hy₁ hy₂
  have hfix_horz : ∀ y ∈ goodZ, (horzLine y).image (pglAct g) = horzLine y := by
    intro y hy; rw [Finset.mem_filter] at hy
    obtain ⟨a', b', c', habc', himg⟩ :=
      image_projLine_pglAct g 0 (-1) y (Or.inr (Or.inl (neg_ne_zero.mpr one_ne_zero)))
    dsimp only [horzLine]; rw [himg]
    refine unique_horzLine_of_consecutive_quadImg γ hy.2.1 hy.2.2.1 hy.1 hy.2.2.2
      a' b' c' habc' ?_ ?_
    · rw [← himg, ← hfix0]
      exact Finset.mem_image.mpr ⟨dirPoint (some 0), by simp [dirPoint_some_mem_projLine_iff], rfl⟩
    · have hinter : (projLine a' b' c' habc') ∩ embedAG2Set (belowParabola α 0 γ) =
          ((horzLine y) ∩ embedAG2Set (belowParabola α 0 γ)).image (pglAct g) := by
        rw [← himg]; nth_rw 1 [← hg]; ext R
        simp only [Finset.mem_inter, Finset.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨R₁, hR₁, hR_eq1⟩, ⟨R₂, hR₂, hR_eq2⟩⟩
          have hR12 : R₁ = R₂ := (pglAct_bijective g).1 (hR_eq1.trans hR_eq2.symm)
          subst hR12; exact ⟨R₁, ⟨hR₁, hR₂⟩, hR_eq1⟩
        · rintro ⟨R₁, ⟨hR₁, hR₂⟩, rfl⟩; exact ⟨⟨R₁, hR₁, rfl⟩, ⟨R₁, hR₂, rfl⟩⟩
      rw [hinter, Finset.card_image_of_injective _ (pglAct_bijective g).1, horzLine,
        card_projLine_inter_embedAG2Set_of_b_ne_zero 0 (-1) y (neg_ne_zero.mpr one_ne_zero)]
      simp [horzProjFn]
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk G =>
  let M : Matrix (Fin 3) (Fin 3) (ZMod p) := (G : Matrix (Fin 3) (Fin 3) (ZMod p))
  have hG0 : M 1 0 = 0 ∧ M 2 0 = 0 := by
    dsimp only [dirPoint] at hfix0; rw [pglAct_mk, Projectivization.mk_eq_mk_iff'] at hfix0
    obtain ⟨c₀, hc₀⟩ := hfix0; have h1 := congr_fun hc₀ 1; have h2 := congr_fun hc₀ 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h1 h2; exact ⟨h1.symm, h2.symm⟩
  have hG1 : M 0 1 = 0 ∧ M 2 1 = 0 := by
    dsimp only [dirPoint] at hfixinf; rw [pglAct_mk, Projectivization.mk_eq_mk_iff'] at hfixinf
    obtain ⟨c₁, hc₁⟩ := hfixinf; have h0 := congr_fun hc₁ 0; have h2 := congr_fun hc₁ 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h2; exact ⟨h0.symm, h2.symm⟩
  let Minv : Matrix (Fin 3) (Fin 3) (ZMod p) :=
    (G⁻¹ : Matrix.GeneralLinearGroup (Fin 3) (ZMod p))
  have hMinv_mul : ∀ v : Fin 3 → ZMod p, M *ᵥ (Minv *ᵥ v) = v := fun v ↦ by
    dsimp [M, Minv]; rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  have hG22 : M 2 2 ≠ 0 := by
    intro h22; have h1 := congr_fun (hMinv_mul ![0, 0, 1]) 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hG0.2, hG1.2, h22] at h1
  have hG00 : M 0 0 ≠ 0 := by
    intro h00
    have h0' : M 0 2 * Minv 2 0 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h00, hG1.1] using
        congr_fun (hMinv_mul ![1, 0, 0]) 0
    have h2' : M 2 2 * Minv 2 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hG0.2, hG1.2] using
        congr_fun (hMinv_mul ![1, 0, 0]) 2
    have hw2 : Minv 2 0 = 0 := (mul_eq_zero.mp h2').resolve_left hG22
    rw [hw2, mul_zero] at h0'; exact zero_ne_one h0'
  have hhorz_eq : ∀ y ∈ goodZ, M 1 1 * y + M 1 2 = M 2 2 * y := by
    intro y hy
    have hmem : pglAct (Matrix.ProjGenLinGroup.mk G) (embedAG2Point (0, y)) ∈ horzLine y := by
      rw [← hfix_horz y hy]
      exact Finset.mem_image.mpr ⟨embedAG2Point (0, y), by
        rw [horzLine, embedAG2Point_mem_projLine_iff]; ring, rfl⟩
    dsimp only [embedAG2Point, horzLine] at hmem; rw [pglAct_mk, mem_projLine_mk] at hmem
    change 0 * (M *ᵥ ![0, y, 1]) 0 + -1 * (M *ᵥ ![0, y, 1]) 1 + y * (M *ᵥ ![0, y, 1]) 2 = 0 at hmem
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hG0.1, hG0.2, hG1.1, hG1.2] at hmem
    linear_combination -hmem
  have heq1 := hhorz_eq y₁ (Finset.mem_filter.mpr hy₁)
  have heq2 := hhorz_eq y₂ (Finset.mem_filter.mpr hy₂)
  have hG11 : M 1 1 = M 2 2 := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (M 1 1 - M 2 2) * (y₁ - y₂) = 0 by linear_combination heq1 - heq2)).resolve_right
    (sub_ne_zero.mpr hy12))
  have hG12 : M 1 2 = 0 := by rw [hG11] at heq1; linear_combination heq1
  let u : (ZMod p)ˣ := Units.mk0 (M 2 2)⁻¹ (inv_ne_zero hG22)
  let G' : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) :=
    G * Matrix.GeneralLinearGroup.scalar (Fin 3) u
  refine ⟨G', M 0 0 * (M 2 2)⁻¹, M 0 2 * (M 2 2)⁻¹,
    Matrix.ProjGenLinGroup.mk_eq_mk_iff.mpr ⟨u, rfl⟩,
    mul_ne_zero hG00 (inv_ne_zero hG22), ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [G', M, u, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.mul_diagonal, hG0.1, hG0.2, hG1.1, hG1.2, hG11, hG12, mul_inv_cancel₀ hG22]

/-- **Theorem 3.3 (Symmetry rigidity of points below a parabola, `thm:sym`)**: For every prime
`p ≥ 97`, `α ≠ 0`, and `γ : ZMod p`, an element `g ∈ PGL(3, ZMod p)` stabilizes the projective
image `embedAG2Set (belowParabola α 0 γ)` setwise if and only if `g = 1` or
`g = verticalReflectionPGL p`. -/
theorem thm_sym {p : ℕ} [Fact p.Prime] (hp : 97 ≤ p) {α : ZMod p} (hα : α ≠ 0) (γ : ZMod p)
    (g : PGL(3, ZMod p)) :
    (embedAG2Set (belowParabola α 0 γ)).image (pglAct g) =
      embedAG2Set (belowParabola α 0 γ) ↔
      g = 1 ∨ g = verticalReflectionPGL p := by
  classical
  constructor
  · intro hg
    obtain ⟨G, a, b, hg_mk, ha, hG⟩ := matrix_form_of_stabilizes hp hα γ hg
    subst hg_mk
    have hact_pt : ∀ x y : ZMod p,
        pglAct (Matrix.ProjGenLinGroup.mk G) (embedAG2Point (x, y)) =
          embedAG2Point (a * x + b, y) := by
      intro x y; rw [embedAG2Point, embedAG2Point, pglAct_mk, Projectivization.mk_eq_mk_iff']
      refine ⟨1, ?_⟩; ext i
      fin_cases i <;> simp [hG, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hcard_fiber : ∀ x₀ : ZMod p,
        ((Finset.univ.filter fun y : ZMod p ↦ (x₀, y) ∈ belowParabola α 0 γ)).card =
          nu p (α * x₀ ^ 2 + γ) := by
      intro x₀
      have h := projFn_belowGraph_none (fun t : ZMod p ↦ α * t ^ 2 + 0 * t + γ) (-x₀)
      rw [projFn_none] at h; simpa using h
    have hfiber : ∀ x : ZMod p, nu p (α * (a * x + b) ^ 2 + γ) = nu p (α * x ^ 2 + γ) := by
      intro x; rw [← hcard_fiber, ← hcard_fiber]
      refine Finset.card_bij (fun y _ ↦ y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ h) (fun y hy ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hmem : embedAG2Point (a * x + b, y) ∈
            (embedAG2Set (belowParabola α 0 γ)).image (pglAct (Matrix.ProjGenLinGroup.mk G)) := by
          rw [hg]; exact (mem_embedAG2Set _ _).mpr hy
        rcases Finset.mem_image.mp hmem with ⟨Q, hQ, hQ_eq⟩
        rcases Finset.mem_image.mp hQ with ⟨⟨x', y'⟩, hxy', rfl⟩
        rw [hact_pt] at hQ_eq
        rcases Prod.mk.injEq _ _ _ _ ▸ embedAG2Point_injective hQ_eq with ⟨hx', hy'⟩
        have hxx' : x' = x := mul_left_cancel₀ ha (add_right_cancel hx')
        rwa [← hxx', ← hy']
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        refine ⟨y, (mem_embedAG2Set _ _).mp ?_, rfl⟩
        rw [← hact_pt, ← hg]
        exact Finset.mem_image.mpr ⟨embedAG2Point (x, y), (mem_embedAG2Set _ _).mpr hy, rfl⟩
    have hpoly : ∀ x : ZMod p, (a * x + b) ^ 2 = x ^ 2 := fun x ↦
      mul_left_cancel₀ hα (add_right_cancel (ZMod.val_injective p (hfiber x)))
    have hb0 : b = 0 := by simpa using hpoly 0
    have ha_sq : a = 1 ∨ a = -1 := by
      have h1 := hpoly 1; rw [hb0, mul_one, add_zero, one_pow] at h1
      rcases mul_eq_zero.mp (show (a - 1) * (a + 1) = 0 by linear_combination h1) with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h)
    rcases ha_sq with rfl | rfl
    · left; rw [Matrix.ProjGenLinGroup.mk_eq_one]
      have hG1 : G = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [hG, hb0]
      rw [hG1]; exact Subgroup.one_mem _
    · right; rw [verticalReflectionPGL]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [hG, hb0, verticalReflectionGL, verticalReflectionMatrix]
  · rintro (rfl | rfl)
    · ext Q; simp
    · exact verticalReflectionPGL_stabilizes_belowParabola α γ

end SymmetryTheorem

end Papers.arxiv_2411_19202

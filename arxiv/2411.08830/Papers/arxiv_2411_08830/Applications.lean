module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Homogeneous quadratic
   Lie super algebras", arXiv:2411.08830, https://arxiv.org/abs/2411.08830. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08830.DoubleExtension

/-!
# Applications of Generalized Double Extensions of Odd Quadratic Lie Superalgebras

Formalizes Section 3 (Subsections 3.1 and 3.2) of *Homogeneous quadratic Lie super algebras*
(`arXiv:2411.08830v1`) under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

- **Subsection 3.1 (lines 947–995)**: Generalized double extension of an odd quadratic Lie
  superalgebra `(H, ℋ, B_H)` by a 1-dimensional odd abelian Lie superalgebra `(F, oddLineGrading F)`
  via an odd `B_H`-super-skew-symmetric derivation `D` and even element `w ∈ ℋ 0` with
  `2 • D² = ad_H(w)` and `D w = 0`, recovering the odd quadratic double extension of Albuquerque
  (`oddLineRho`, `oddLineLam`, `oddLineOmega`, `isDoubleExtContext_oddLine`, `oddExtendedDer`,
  and the four bracket and metric equations).
- **Subsection 3.2 (lines 1000–1034)**: Generalized double extension of an odd quadratic Lie
  superalgebra `(H, ℋ, B_H)` by a 1-dimensional even abelian Lie superalgebra
  `(F, purelyEvenGrading F F)` via an even `B_H`-super-skew-symmetric derivation `D`, recovering
  the Heisenberg Lie superalgebra extended by an even derivation (`evenLineRho`,
  `isDoubleExtContext_evenLine`, the repaired general bracket formula `evenDoubleExt_bracket`,
  the metric formulas, the isometric Lie superalgebra isomorphism `heisenbergDoubleExtIso`
  onto `heisenbergExtLieSuperalgebra`, the counterexample
  `erratum_heisenberg_bracket_counterexample` to the unscaled bracket on line 1018, and the
  concrete 4-dimensional non-vacuity witness `heisenberg_odd_quadratic_witness`).

## Main declarations

- `Papers.arxiv_2411_08830.oddLineGrading`, `Papers.arxiv_2411_08830.oddLineRho`,
  `Papers.arxiv_2411_08830.oddLineLam`, `Papers.arxiv_2411_08830.oddLineOmega`,
  `Papers.arxiv_2411_08830.isDoubleExtContext_oddLine`,
  `Papers.arxiv_2411_08830.oddExtendedDer`,
  `Papers.arxiv_2411_08830.oddDoubleExt_bracket_one_one`,
  `Papers.arxiv_2411_08830.oddDoubleExt_bracket_one_of_mem`,
  `Papers.arxiv_2411_08830.oddDoubleExt_bracket_hh`,
  `Papers.arxiv_2411_08830.oddDoubleExt_bracket_one_dual`,
  `Papers.arxiv_2411_08830.oddDoubleExtBilinForm_hh`,
  `Papers.arxiv_2411_08830.oddDoubleExtBilinForm_one_id`.
- `Papers.arxiv_2411_08830.purelyEvenAbelianLieSuperalgebra`,
  `Papers.arxiv_2411_08830.evenLineRho`,
  `Papers.arxiv_2411_08830.isDoubleExtContext_evenLine`,
  `Papers.arxiv_2411_08830.evenDoubleExt_bracket`,
  `Papers.arxiv_2411_08830.erratum_heisenberg_bracket_counterexample`,
  `Papers.arxiv_2411_08830.heisenbergExtGrading`,
  `Papers.arxiv_2411_08830.heisenbergExtLieSuperalgebra`,
  `Papers.arxiv_2411_08830.heisenbergExtBilinForm`,
  `Papers.arxiv_2411_08830.isInvariantMetric_heisenbergExtBilinForm`,
  `Papers.arxiv_2411_08830.heisenbergDoubleExtIso`,
  `Papers.arxiv_2411_08830.heisenbergDoubleExtIso_bracket`,
  `Papers.arxiv_2411_08830.heisenbergDoubleExtIso_bilinForm`,
  `Papers.arxiv_2411_08830.heisenberg_odd_quadratic_witness`.

## Source correspondence

- `main.tex` (`arXiv:2411.08830v1`, §3.1–3.2, lines 947–1034).
-/

public section

namespace Papers.arxiv_2411_08830

open Superalgebra LieSuperalgebra TauCeti.LinearMap TauCeti.Graded

private lemma zmod2_add_self (i : ZMod 2) : i + i = 0 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-! ### Section 3.1: Odd quadratic Lie superalgebras -/

section OddLineSuperspace

/-- Purely odd `R`-superspace grading on `R` with even submodule `⊥` and odd submodule `⊤`. -/
@[expose, nolint defsWithUnderscore]
def oddLineGrading (R : Type*) [Semiring R] (i : ZMod 2) : Submodule R R :=
  if i = 0 then ⊥ else ⊤

theorem oddLineGrading_def (R : Type*) [Semiring R] (i : ZMod 2) :
    oddLineGrading R i = if i = 0 then ⊥ else ⊤ := rfl

@[simp, grind =] theorem oddLineGrading_zero (R : Type*) [Semiring R] :
    oddLineGrading R 0 = ⊥ := rfl

@[simp, grind =] theorem oddLineGrading_one (R : Type*) [Semiring R] :
    oddLineGrading R 1 = ⊤ := by simp [oddLineGrading]

@[grind =] theorem mem_oddLineGrading_zero_iff (R : Type*) [Semiring R] {x : R} :
    x ∈ oddLineGrading R 0 ↔ x = 0 := by simp

@[grind ←] theorem mem_oddLineGrading_one (R : Type*) [Semiring R] (x : R) :
    x ∈ oddLineGrading R 1 := by simp

/-- Canonical direct-sum decomposition of `R` along `oddLineGrading R`. -/
@[nolint defsWithUnderscore] instance instDecompositionOddLineGrading (R : Type*) [Semiring R] :
    DirectSum.Decomposition (oddLineGrading R) :=
  DirectSum.Decomposition.ofLinearMap (oddLineGrading R)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(oddLineGrading R i)) 1).comp
      (LinearMap.id.codRestrict (oddLineGrading R 1) (mem_oddLineGrading_one R)))
    (LinearMap.ext fun _ ↦ DirectSum.coeLinearMap_lof (oddLineGrading R) 1 _)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy : y = 0 := Subtype.ext ((mem_oddLineGrading_zero_iff R).mp y.2)
        subst hy
        simp only [Submodule.coe_zero, map_zero]
      · rfl)

@[simp, grind =] theorem proj_oddLineGrading_zero (R : Type*) [Semiring R] (x : R) :
    proj (oddLineGrading R) 0 x = 0 := by
  have h := proj_mem (oddLineGrading R) 0 x
  rw [oddLineGrading_zero, Submodule.mem_bot] at h
  exact h

@[grind =] theorem proj_oddLineGrading_one (R : Type*) [Semiring R] (x : R) :
    proj (oddLineGrading R) 1 x = x :=
  proj_of_mem_same _ (mem_oddLineGrading_one R x)

/-- The 1-dimensional odd abelian Lie superalgebra structure on `(R, oddLineGrading R)`. -/
@[nolint defsWithUnderscore] instance instLieSuperalgebraOddLineGrading (R : Type*) [CommRing R] :
    LieSuperalgebra R (oddLineGrading R) where
  bracket := 0
  bracket_mem_grading := fun {_ _ _ _} _ _ ↦ zero_mem _
  bracket_skew := fun {_ _ _ _} _ _ ↦ by simp
  bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ by simp

end OddLineSuperspace

section OddLineContext

variable {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The action map `ρ : R →ₗ[R] H →ₗ[R] H` sending `a ↦ a • D` on the odd line `R`. -/
@[nolint defsWithUnderscore] def oddLineRho (D : H →ₗ[R] H) : R →ₗ[R] H →ₗ[R] H where
  toFun a := a • D
  map_add' a b := add_smul a b D
  map_smul' r a := mul_smul r a D

theorem oddLineRho_def (D : H →ₗ[R] H) (a : R) : oddLineRho D a = a • D := by rfl

@[simp, grind =] theorem oddLineRho_apply (D : H →ₗ[R] H) (a : R) :
    oddLineRho D a = a • D := by rfl

/-- The cocycle map `λ : R →ₗ[R] R →ₗ[R] H` sending `(a, b) ↦ (a * b) • w` on the odd line `R`. -/
@[nolint defsWithUnderscore] def oddLineLam (w : H) : R →ₗ[R] R →ₗ[R] H :=
  LinearMap.mk₂ R (fun a b ↦ (a * b) • w)
    (fun _ _ _ ↦ by rw [add_mul, add_smul])
    (fun _ _ _ ↦ by simp only [smul_eq_mul, mul_assoc, mul_smul])
    (fun _ _ _ ↦ by rw [mul_add, add_smul])
    (fun _ _ _ ↦ by simp only [smul_eq_mul, mul_left_comm, mul_smul])

theorem oddLineLam_def (w : H) (a b : R) : oddLineLam w a b = (a * b) • w := by rfl

@[simp, grind =] theorem oddLineLam_apply (w : H) (a b : R) :
    oddLineLam w a b = (a * b) • w := by rfl

/-- The dual cocycle `ω_1 : R →ₗ[R] R →ₗ[R] Module.Dual R R` sending `(a, b) ↦ (a * b * η) • id`. -/
@[nolint defsWithUnderscore] def oddLineOmega (η : R) : R →ₗ[R] R →ₗ[R] Module.Dual R R :=
  LinearMap.mk₂ R (fun a b ↦ (a * b * η) • LinearMap.id)
    (fun _ _ _ ↦ by rw [add_mul, add_mul, add_smul])
    (fun _ _ _ ↦ by simp only [smul_eq_mul, mul_assoc, mul_smul])
    (fun _ _ _ ↦ by rw [mul_add, add_mul, add_smul])
    (fun r a b ↦ by
      simp only [smul_eq_mul]
      rw [show a * (r * b) * η = r * (a * b * η) by ring, mul_smul])

theorem oddLineOmega_def (η : R) (a b : R) :
    oddLineOmega η a b = (a * b * η) • LinearMap.id := by rfl

@[simp, grind =] theorem oddLineOmega_apply (η : R) (a b : R) :
    oddLineOmega η a b = (a * b * η) • LinearMap.id := by rfl

/-- The extended endomorphism `\widehat{D}(u, φ) = (D u, χ_1(1, u))` on `H × Module.Dual R R`
(equations on lines 974–978 of `main.tex`). -/
@[nolint defsWithUnderscore]
def oddExtendedDer (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ]
    (B_H : LinearMap.BilinForm R H) (D : H →ₗ[R] H) (w : H) :
    (H × Module.Dual R R) →ₗ[R] (H × Module.Dual R R) where
  toFun z := (D z.1, chiDelta (oddLineGrading R) ℋ B_H (oddLineLam w) 1 z.1)
  map_add' z₁ z₂ := Prod.ext (map_add D z₁.1 z₂.1) (map_add _ z₁.1 z₂.1)
  map_smul' r z := Prod.ext (map_smul D r z.1) (map_smul _ r z.1)

theorem oddExtendedDer_def (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ]
    (B_H : LinearMap.BilinForm R H) (D : H →ₗ[R] H) (w : H) (z : H × Module.Dual R R) :
    oddExtendedDer ℋ B_H D w z =
      (D z.1, chiDelta (oddLineGrading R) ℋ B_H (oddLineLam w) 1 z.1) := by rfl

@[simp, grind =] theorem oddExtendedDer_apply (ℋ : ZMod 2 → Submodule R H)
    [DirectSum.Decomposition ℋ] (B_H : LinearMap.BilinForm R H) (D : H →ₗ[R] H) (w : H)
    (z : H × Module.Dual R R) :
    oddExtendedDer ℋ B_H D w z =
      (D z.1, chiDelta (oddLineGrading R) ℋ B_H (oddLineLam w) 1 z.1) := by rfl

/-- `\widehat{D}(P(x)^*) = 0` on the dual summand `Module.Dual R R` (line 977 of `main.tex`). -/
theorem oddExtendedDer_zero_left (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ]
    (B_H : LinearMap.BilinForm R H) (D : H →ₗ[R] H) (w : H) (φ : Module.Dual R R) :
    oddExtendedDer ℋ B_H D w (0, φ) = (0, 0) := by
  simp [oddExtendedDer]

/-- Homogeneous evaluation `\widehat{D}(u) = D(u) - (-1)^{|u|} B_H(u, w) P(x)^*` for `u ∈ ℋ j`
(line 976 of `main.tex`). -/
theorem oddExtendedDer_apply_of_mem {ℋ : ZMod 2 → Submodule R H} [DirectSum.Decomposition ℋ]
    {B_H : LinearMap.BilinForm R H} (hBsym : IsSuperSymmForm ℋ B_H)
    (D : H →ₗ[R] H) {w : H} (hw : w ∈ ℋ 0) {j : ZMod 2} {u : H} (hu : u ∈ ℋ j)
    (φ : Module.Dual R R) :
    oddExtendedDer ℋ B_H D w (u, φ) =
      (D u, -((koszulSign 1 j • B_H u w) • LinearMap.id)) := by
  refine Prod.ext rfl (LinearMap.ext fun y ↦ ?_)
  rw [oddExtendedDer_apply, chiDelta_apply_of_mem (oddLineGrading R) ℋ 1 hu
    (mem_oddLineGrading_one R y)]
  simp only [oddLineLam_apply, one_mul, map_smul, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.neg_apply, LinearMap.id_apply]
  rw [koszulSign_comm j 1, hBsym.swap hw hu, koszulSign_zero_left, one_smul]
  rcases Int.units_eq_one_or (koszulSign 1 j) with h1 | h1 <;> simp [h1] <;> ring

end OddLineContext

section OddLineDoubleExt

variable {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
variable (ℋ : ZMod 2 → Submodule F H) [DirectSum.Decomposition ℋ] [LieSuperalgebra F ℋ]

/-- `(oddLineRho D, oddLineLam w, oddLineOmega η)` forms a `1`-context of generalized double
extension of `(H, ℋ, B_H)` by `(F, oddLineGrading F)` whenever `D` is an odd
`B_H`-super-skew-symmetric derivation and `w ∈ ℋ 0` satisfies `2 • D² = ad_H(w)` and `D w = 0`. -/
theorem isDoubleExtContext_oddLine {B_H : LinearMap.BilinForm F H}
    (hBH : IsInvariantMetric ℋ 1 B_H) {D : H →ₗ[F] H}
    (hDder : IsLieSuperderivation ℋ 1 D) (hDskew : IsBilinSkewSuper ℋ B_H 1 D)
    {w : H} (hw : w ∈ ℋ 0) (hD2 : (2 : F) • (D.comp D) = bracket ℋ w) (hDw : D w = 0)
    (η : F) :
    IsDoubleExtContext (oddLineGrading F) ℋ 1 B_H
      (oddLineRho D) (oddLineLam w) (oddLineOmega η) := by
  rw [isDoubleExtContext_def]
  refine ⟨fun {i a} ha ↦ ?_, fun {i j a b} ha hb ↦ ?_, fun {i j a b} ha hb ↦ ?_,
    fun {i j a b} ha hb ↦ ?_, fun {i j k a b c} ha hb hc ↦ ?_, fun {i j a b} ha hb ↦ ?_,
    fun {i j a b} ha hb ↦ ?_, fun {i j k a b c} ha hb hc ↦ ?_, fun {i j k a b c} ha hb hc ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha
      rw [oddLineRho_apply, zero_smul]
      exact ⟨isLieSuperderivation_zero ℋ 0, isBilinSkewSuper_zero ℋ B_H 0⟩
    · rw [oddLineRho_apply]; exact ⟨hDder.smul a, hDskew.smul a⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp hb; simp
    · rw [zmod2_add_self, oddLineLam_apply]; exact Submodule.smul_mem _ (a * b) hw
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp hb; simp
    · simp only [oddLineLam_apply, koszulSign_one_one, Units.neg_smul, one_smul, neg_neg, mul_comm]
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp hb; simp
    · have hbr : bracket (oddLineGrading F) a b = 0 := rfl
      rw [hbr, map_zero, sub_zero, oddLineRho_apply, oddLineRho_apply, oddLineLam_apply]
      ext u
      simp only [supercommutator_linearMap_apply, LinearMap.smul_apply, koszulSign_one_one,
        Units.neg_smul, one_smul, sub_neg_eq_add, map_smul]
      have h2u : (2 : F) • D (D u) = bracket ℋ w u := by
        simpa using LinearMap.congr_fun hD2 u
      rw [← h2u, two_smul, smul_add, smul_smul, smul_smul, mul_comm b a, ← add_smul]
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp hb; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp hb; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp hc; simp
    · have hbr : ∀ x y : F, bracket (oddLineGrading F) x y = 0 := fun _ _ ↦ rfl
      simp [hbr, hDw]
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp hb; simp
    · rw [zmod2_add_self, mem_dualGrading_iff]
      intro y hy
      rw [parityShift_apply, show (0 : ZMod 2) + 1 + 1 = 0 by decide] at hy
      obtain rfl := (mem_oddLineGrading_zero_iff F).mp hy
      simp
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp hb; simp
    · simp only [oddLineOmega_apply, koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
      rw [mul_comm a b]
  · have hbr : ∀ x y : F, bracket (oddLineGrading F) x y = 0 := fun _ _ ↦ rfl
    have hcad : ∀ x : F, ∀ θ : Module.Dual F F,
        coadjointRepDelta (oddLineGrading F) 1 x θ = 0 := fun x θ ↦
      LinearMap.ext fun y ↦ by simp [coadjointRepDelta_apply, hbr]
    have hww : B_H w w = 0 := hBH.homogeneous.apply_eq_zero hw hw (by decide)
    have hchiw : ∀ x : F,
        chiDelta (oddLineGrading F) ℋ B_H (oddLineLam w) x w = 0 :=
      fun x ↦ LinearMap.ext fun d ↦ by
        rw [chiDelta_apply_of_mem (oddLineGrading F) ℋ x hw (mem_oddLineGrading_one F d)]
        simp [oddLineLam_apply, hww]
    simp [hbr, hcad, hchiw]
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
      rcases eq_zero_or_eq_one k with rfl | rfl
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp ha; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp hb; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp hb; simp
    · obtain rfl := (mem_oddLineGrading_zero_iff F).mp hc; simp
    · simp only [oddLineOmega_apply, koszulSign_add_left, koszulSign_one_one, mul_neg, mul_one,
        neg_neg, one_smul, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      ring

/-- Variant of `isDoubleExtContext_oddLine` assuming `(2 : F) ≠ 0` and `D² = (1/2) ad_H(w)` as in
line 962 of `main.tex`. -/
theorem isDoubleExtContext_oddLine_of_half (h2 : (2 : F) ≠ 0) {B_H : LinearMap.BilinForm F H}
    (hBH : IsInvariantMetric ℋ 1 B_H) {D : H →ₗ[F] H}
    (hDder : IsLieSuperderivation ℋ 1 D) (hDskew : IsBilinSkewSuper ℋ B_H 1 D)
    {w : H} (hw : w ∈ ℋ 0) (hD2 : D.comp D = (2 : F)⁻¹ • bracket ℋ w) (hDw : D w = 0)
    (η : F) :
    IsDoubleExtContext (oddLineGrading F) ℋ 1 B_H
      (oddLineRho D) (oddLineLam w) (oddLineOmega η) := by
  refine isDoubleExtContext_oddLine ℋ hBH hDder hDskew hw ?_ hDw η
  rw [hD2, smul_smul, mul_inv_cancel₀ h2, one_smul]

/-- Explicit `[x, x] = w + η P(x)^*` bracket in the odd quadratic double extension (line 983 of
`main.tex`). -/
theorem oddDoubleExt_bracket_one_one {B_H : LinearMap.BilinForm F H}
    (hBH : IsInvariantMetric ℋ 1 B_H) {D : H →ₗ[F] H}
    (hDder : IsLieSuperderivation ℋ 1 D) (hDskew : IsBilinSkewSuper ℋ B_H 1 D)
    {w : H} (hw : w ∈ ℋ 0) (hD2 : (2 : F) • (D.comp D) = bracket ℋ w) (hDw : D w = 0)
    (η : F) :
    let hctx := isDoubleExtContext_oddLine ℋ hBH hDder hDskew hw hD2 hDw η
    (doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous).bracket
        (1, (0, 0)) (1, (0, 0)) =
      (0, (w, η • LinearMap.id)) := by
  intro hctx
  rw [doubleExtBracket_aa]
  have hbr : bracket (oddLineGrading F) (1 : F) 1 = 0 := rfl
  simp [hbr]

/-- Explicit `[x, u] = \widehat{D}(u)` bracket in the odd quadratic double extension (line 984 of
`main.tex`). -/
theorem oddDoubleExt_bracket_one_left {B_H : LinearMap.BilinForm F H}
    (hBH : IsInvariantMetric ℋ 1 B_H) {D : H →ₗ[F] H}
    (hDder : IsLieSuperderivation ℋ 1 D) (hDskew : IsBilinSkewSuper ℋ B_H 1 D)
    {w : H} (hw : w ∈ ℋ 0) (hD2 : (2 : F) • (D.comp D) = bracket ℋ w) (hDw : D w = 0)
    (η : F) (u : H) :
    let hctx := isDoubleExtContext_oddLine ℋ hBH hDder hDskew hw hD2 hDw η
    (doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous).bracket
        (1, (0, 0)) (0, (u, 0)) =
      (0, oddExtendedDer ℋ B_H D w (u, 0)) := by
  intro hctx
  rw [doubleExtBracket_ah]
  simp

/-- Homogeneous evaluation `[x, u] = D(u) - (-1)^{|u|} B_H(u, w) P(x)^*` for `u ∈ ℋ j` (line 984
of `main.tex`). -/
theorem oddDoubleExt_bracket_one_of_mem {B_H : LinearMap.BilinForm F H}
    (hBH : IsInvariantMetric ℋ 1 B_H) {D : H →ₗ[F] H}
    (hDder : IsLieSuperderivation ℋ 1 D) (hDskew : IsBilinSkewSuper ℋ B_H 1 D)
    {w : H} (hw : w ∈ ℋ 0) (hD2 : (2 : F) • (D.comp D) = bracket ℋ w) (hDw : D w = 0)
    (η : F) {j : ZMod 2} {u : H} (hu : u ∈ ℋ j) :
    let hctx := isDoubleExtContext_oddLine ℋ hBH hDder hDskew hw hD2 hDw η
    (doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous).bracket
        (1, (0, 0)) (0, (u, 0)) =
      (0, (D u, -((koszulSign 1 j • B_H u w) • LinearMap.id))) := by
  intro hctx
  rw [oddDoubleExt_bracket_one_left ℋ hBH hDder hDskew hw hD2 hDw η u,
    oddExtendedDer_apply_of_mem hBH.superSymm D hw hu 0]

/-- Explicit `[u, v] = [u, v]_H + B_H(D(u), v) P(x)^*` bracket in the odd quadratic double
extension (line 985 of `main.tex`). -/
theorem oddDoubleExt_bracket_hh {B_H : LinearMap.BilinForm F H}
    (hBH : IsInvariantMetric ℋ 1 B_H) {D : H →ₗ[F] H}
    (hDder : IsLieSuperderivation ℋ 1 D) (hDskew : IsBilinSkewSuper ℋ B_H 1 D)
    {w : H} (hw : w ∈ ℋ 0) (hD2 : (2 : F) • (D.comp D) = bracket ℋ w) (hDw : D w = 0)
    (η : F) (u v : H) :
    let hctx := isDoubleExtContext_oddLine ℋ hBH hDder hDskew hw hD2 hDw η
    (doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous).bracket
        (0, (u, 0)) (0, (v, 0)) =
      (0, (bracket ℋ u v, B_H (D u) v • LinearMap.id)) := by
  intro hctx
  rw [doubleExtBracket_hh]
  refine Prod.ext rfl (Prod.ext rfl (LinearMap.ext fun y ↦ ?_))
  simp only [phiDelta_apply, proj_oddLineGrading_zero, proj_oddLineGrading_one, oddLineRho_apply,
    LinearMap.zero_apply, map_zero, zero_add, LinearMap.smul_apply, map_smul, smul_eq_mul,
    LinearMap.id_apply]
  suffices h : B_H (D (parityInvolution ℋ u)) (parityInvolution ℋ v) = B_H (D u) v by
    rw [h, mul_comm]
  have hhom : ∀ {p q : ZMod 2} {a b : H}, a ∈ ℋ p → b ∈ ℋ q →
      B_H (D (parityInvolution ℋ a)) (parityInvolution ℋ b) = B_H (D a) b :=
    fun {p q a b} ha hb ↦ by
    rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl
    · rw [parityInvolution_of_mem_zero ℋ ha, parityInvolution_of_mem_zero ℋ hb]
    · rw [parityInvolution_of_mem_zero ℋ ha, parityInvolution_of_mem_one ℋ hb, map_neg,
        hBH.homogeneous.apply_eq_zero (hDder.map_mem ha) hb (by decide), neg_zero]
    · rw [parityInvolution_of_mem_one ℋ ha, parityInvolution_of_mem_zero ℋ hb, map_neg, map_neg,
        LinearMap.neg_apply,
        hBH.homogeneous.apply_eq_zero (hDder.map_mem ha) hb (by decide), neg_zero]
    · rw [parityInvolution_of_mem_one ℋ ha, parityInvolution_of_mem_one ℋ hb,
        map_neg (B_H (D (-a))), map_neg D, map_neg B_H, LinearMap.neg_apply, neg_neg]
  conv_lhs => rw [← proj_zero_add_proj_one ℋ u, ← proj_zero_add_proj_one ℋ v]
  conv_rhs => rw [← proj_zero_add_proj_one ℋ u, ← proj_zero_add_proj_one ℋ v]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℋ 0 u) (proj_mem ℋ 0 v), hhom (proj_mem ℋ 0 u) (proj_mem ℋ 1 v),
    hhom (proj_mem ℋ 1 u) (proj_mem ℋ 0 v), hhom (proj_mem ℋ 1 u) (proj_mem ℋ 1 v)]

/-- Explicit `[x, P(x)^*] = 0` bracket in the odd quadratic double extension (line 986 of
`main.tex`). -/
theorem oddDoubleExt_bracket_one_dual {B_H : LinearMap.BilinForm F H}
    (hBH : IsInvariantMetric ℋ 1 B_H) {D : H →ₗ[F] H}
    (hDder : IsLieSuperderivation ℋ 1 D) (hDskew : IsBilinSkewSuper ℋ B_H 1 D)
    {w : H} (hw : w ∈ ℋ 0) (hD2 : (2 : F) • (D.comp D) = bracket ℋ w) (hDw : D w = 0)
    (η : F) (φ : Module.Dual F F) :
    let hctx := isDoubleExtContext_oddLine ℋ hBH hDder hDskew hw hD2 hDw η
    (doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous).bracket
        (1, (0, 0)) (0, (0, φ)) =
      (0, (0, 0)) := by
  intro hctx
  rw [doubleExtBracket_adual]
  refine Prod.ext rfl (Prod.ext rfl (LinearMap.ext fun y ↦ ?_))
  have hbr : ∀ a b : F, bracket (oddLineGrading F) a b = 0 := fun _ _ ↦ rfl
  simp [coadjointRepDelta_apply, hbr]

end OddLineDoubleExt

section OddLineBilinForm

variable {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
variable (ℋ : ZMod 2 → Submodule F H)

/-- Metric equations on `H × H`, `F × (P(F))^*`, and orthogonal cross-terms in the odd quadratic
double extension (lines 992–994 of `main.tex`). -/
theorem oddDoubleExtBilinForm_hh (B_H : LinearMap.BilinForm F H) (u v : H) :
    doubleExtBilinForm (oddLineGrading F) ℋ 1 B_H (0, (u, 0)) (0, (v, 0)) = B_H u v := by
  simp

theorem oddDoubleExtBilinForm_one_id (B_H : LinearMap.BilinForm F H) :
    doubleExtBilinForm (oddLineGrading F) ℋ 1 B_H (1, (0, 0)) (0, (0, LinearMap.id)) = 1 := by
  rw [doubleExtBilinForm_apply]
  simp only [proj_oddLineGrading_zero, proj_oddLineGrading_one, map_zero, zero_add, add_zero]
  have hid : (LinearMap.id : Module.Dual F F) ∈
      dualGrading (parityShift 1 (oddLineGrading F)) 0 := by
    rw [mem_dualGrading_iff]
    intro y hy
    rw [parityShift_apply, show (0 : ZMod 2) + 1 + 1 = 0 by decide] at hy
    obtain rfl := (mem_oddLineGrading_zero_iff F).mp hy
    rfl
  rw [parityInvolution_of_mem_zero _ hid, LinearMap.id_apply]

theorem oddDoubleExtBilinForm_h_left_a (B_H : LinearMap.BilinForm F H) (u : H) (a : F) :
    doubleExtBilinForm (oddLineGrading F) ℋ 1 B_H (0, (u, 0)) (a, (0, 0)) = 0 := by
  simp

theorem oddDoubleExtBilinForm_a_left_h (B_H : LinearMap.BilinForm F H) (a : F) (u : H) :
    doubleExtBilinForm (oddLineGrading F) ℋ 1 B_H (a, (0, 0)) (0, (u, 0)) = 0 := by
  simp

theorem oddDoubleExtBilinForm_h_left_dual (B_H : LinearMap.BilinForm F H) (u : H)
    (φ : Module.Dual F F) :
    doubleExtBilinForm (oddLineGrading F) ℋ 1 B_H (0, (u, 0)) (0, (0, φ)) = 0 := by
  simp

theorem oddDoubleExtBilinForm_dual_left_h (B_H : LinearMap.BilinForm F H)
    (φ : Module.Dual F F) (u : H) :
    doubleExtBilinForm (oddLineGrading F) ℋ 1 B_H (0, (0, φ)) (0, (u, 0)) = 0 := by
  simp

end OddLineBilinForm

/-! ### Section 3.2: Heisenberg Lie superalgebra extended by an even derivation -/

section EvenLineContext

/-- The abelian Lie superalgebra structure on any purely even superspace
`(M, purelyEvenGrading R M)`. -/
@[instance_reducible, nolint defsWithUnderscore]
def purelyEvenAbelianLieSuperalgebra (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] : LieSuperalgebra R (purelyEvenGrading R M) where
  bracket := 0
  bracket_mem_grading := fun {_ _ _ _} _ _ ↦ zero_mem _
  bracket_skew := fun {_ _ _ _} _ _ ↦ by simp
  bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ by simp

/-- The action map `ρ : R →ₗ[R] H →ₗ[R] H` sending `a ↦ a • D` on the even line `R`. -/
@[nolint defsWithUnderscore]
def evenLineRho {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H] (D : H →ₗ[R] H) :
    R →ₗ[R] H →ₗ[R] H where
  toFun a := a • D
  map_add' a b := add_smul a b D
  map_smul' r a := mul_smul r a D

theorem evenLineRho_def {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    (D : H →ₗ[R] H) (a : R) : evenLineRho D a = a • D := by rfl

@[simp, grind =] theorem evenLineRho_apply {R H : Type*} [CommRing R] [AddCommGroup H]
    [Module R H] (D : H →ₗ[R] H) (a : R) : evenLineRho D a = a • D := by rfl

/-- `(evenLineRho D, 0, 0)` forms a `1`-context of generalized double extension of `(H, ℋ, B_H)`
by `(F, purelyEvenGrading F F)` for any even `B_H`-super-skew-symmetric derivation `D`. -/
theorem isDoubleExtContext_evenLine {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) [DirectSum.Decomposition ℋ] [LieSuperalgebra F ℋ]
    {B_H : LinearMap.BilinForm F H} {D : H →ₗ[F] H}
    (hDder : IsLieSuperderivation ℋ 0 D) (hDskew : IsBilinSkewSuper ℋ B_H 0 D) :
    let _ := purelyEvenAbelianLieSuperalgebra F F
    IsDoubleExtContext (purelyEvenGrading F F) ℋ 1 B_H (evenLineRho D) 0 0 := by
  let _ := purelyEvenAbelianLieSuperalgebra F F
  rw [isDoubleExtContext_def]
  refine ⟨fun {i a} ha ↦ ?_, fun {_ _ _ _} _ _ ↦ zero_mem _, fun {_ _ _ _} _ _ ↦ by simp,
    fun {i j a b} ha hb ↦ ?_, fun {_ _ _ _ _ _} _ _ _ ↦ by simp,
    fun {_ _ _ _} _ _ ↦ zero_mem _, fun {_ _ _ _} _ _ ↦ by simp,
    fun {_ _ _ _ _ _} _ _ _ ↦ by simp, fun {_ _ _ _ _ _} _ _ _ ↦ by simp⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [evenLineRho_apply]; exact ⟨hDder.smul a, hDskew.smul a⟩
    · obtain rfl := (mem_purelyEvenGrading_one_iff F F).mp ha
      rw [evenLineRho_apply, zero_smul]
      exact ⟨isLieSuperderivation_zero ℋ 1, isBilinSkewSuper_zero ℋ B_H 1⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · have hbr : bracket (purelyEvenGrading F F) a b = 0 := rfl
      ext u
      simp [hbr, smul_smul, mul_comm b a]
    · obtain rfl := (mem_purelyEvenGrading_one_iff F F).mp hb; simp
    · obtain rfl := (mem_purelyEvenGrading_one_iff F F).mp ha; simp
    · obtain rfl := (mem_purelyEvenGrading_one_iff F F).mp ha; simp

/-- Repaired general bracket formula in Section 3.2 (lines 1017–1018 of `main.tex`):
`[η x + u + ζ P(x)^*, η' x + v + ζ' P(x)^*] = [u, v]_H + η D(v) - η' D(u) + B_H(D(u), v) P(x)^*`.
-/
theorem evenDoubleExt_bracket {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) [DirectSum.Decomposition ℋ] [LieSuperalgebra F ℋ]
    {B_H : LinearMap.BilinForm F H} (hBH : IsInvariantMetric ℋ 1 B_H)
    {D : H →ₗ[F] H} (hDder : IsLieSuperderivation ℋ 0 D) (hDskew : IsBilinSkewSuper ℋ B_H 0 D)
    (z₁ z₂ : F × (H × Module.Dual F F)) :
    let _ := purelyEvenAbelianLieSuperalgebra F F
    let hctx := isDoubleExtContext_evenLine ℋ hDder hDskew
    (doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous).bracket
        z₁ z₂ =
      (0, (bracket ℋ z₁.2.1 z₂.2.1 + z₁.1 • D z₂.2.1 - z₂.1 • D z₁.2.1,
        B_H (D z₁.2.1) z₂.2.1 • LinearMap.id)) := by
  intro _ hctx
  rcases z₁ with ⟨η, u, φ₁⟩
  rcases z₂ with ⟨η', v, φ₂⟩
  let g := doubleExtGrading (purelyEvenGrading F F) ℋ 1
  let d := dualGrading (parityShift 1 (purelyEvenGrading F F))
  let _ := doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous
  have haa (a b : F) : bracket g (a, (0, 0)) (b, (0, 0)) = (0, (0, 0)) := by
    rw [doubleExtBracket_aa]
    have hbr : bracket (purelyEvenGrading F F) a b = 0 := rfl
    simp [hbr]
  have hah (a : F) (w : H) : bracket g (a, (0, 0)) (0, (w, 0)) = (0, (a • D w, 0)) := by
    rw [doubleExtBracket_ah]
    refine Prod.ext rfl (Prod.ext rfl (LinearMap.ext fun y ↦ ?_))
    simp [chiDelta_apply, proj_purelyEvenGrading_zero, proj_purelyEvenGrading_one]
  have hha (w : H) (b : F) : bracket g (0, (w, 0)) (b, (0, 0)) = (0, (-(b • D w), 0)) := by
    have hb : (b, ((0 : H), (0 : Module.Dual F F))) ∈ g 0 :=
      ⟨mem_purelyEvenGrading_zero F F b, zero_mem _, zero_mem _⟩
    have hskew_hom : ∀ {p : ZMod 2} {x : H}, x ∈ ℋ p →
        bracket g (0, (x, 0)) (b, (0, 0)) = -bracket g (b, (0, 0)) (0, (x, 0)) := by
      intro p x hx
      have hx' : ((0 : F), (x, (0 : Module.Dual F F))) ∈ g p := ⟨zero_mem _, hx, zero_mem _⟩
      rw [bracket_skew hx' hb, koszulSign_zero_right, one_smul]
    have hw_split : ((0 : F), (w, (0 : Module.Dual F F))) =
        (0, (proj ℋ 0 w, 0)) + (0, (proj ℋ 1 w, 0)) :=
      Prod.ext (add_zero 0).symm
        (Prod.ext (proj_zero_add_proj_one ℋ w).symm (add_zero 0).symm)
    rw [hw_split, map_add, LinearMap.add_apply,
      hskew_hom (proj_mem ℋ 0 w), hskew_hom (proj_mem ℋ 1 w),
      ← neg_add, ← map_add, ← hw_split, doubleExtBracket_ah]
    refine Prod.ext neg_zero (Prod.ext rfl (LinearMap.ext fun y ↦ ?_))
    simp [chiDelta_apply, proj_purelyEvenGrading_zero, proj_purelyEvenGrading_one]
  have hhh (x y : H) : bracket g (0, (x, 0)) (0, (y, 0)) =
      (0, (bracket ℋ x y, B_H (D x) y • LinearMap.id)) := by
    rw [doubleExtBracket_hh]
    refine Prod.ext rfl (Prod.ext rfl (LinearMap.ext fun y' ↦ ?_))
    simp only [phiDelta_apply, proj_purelyEvenGrading_zero, proj_purelyEvenGrading_one,
      evenLineRho_apply, LinearMap.zero_apply, map_zero, add_zero, LinearMap.smul_apply,
      map_smul, smul_eq_mul, LinearMap.id_apply]
    rw [mul_comm]
  have hadual (a : F) (φ : Module.Dual F F) :
      bracket g (a, (0, 0)) (0, (0, φ)) = (0, (0, 0)) := by
    rw [doubleExtBracket_adual]
    refine Prod.ext rfl (Prod.ext rfl (LinearMap.ext fun y ↦ ?_))
    have hbr : ∀ x₁ x₂ : F, bracket (purelyEvenGrading F F) x₁ x₂ = 0 := fun _ _ ↦ rfl
    simp [coadjointRepDelta_apply, hbr]
  have hduala (φ : Module.Dual F F) (b : F) :
      bracket g (0, (0, φ)) (b, (0, 0)) = (0, (0, 0)) := by
    have hb : (b, ((0 : H), (0 : Module.Dual F F))) ∈ g 0 :=
      ⟨mem_purelyEvenGrading_zero F F b, zero_mem _, zero_mem _⟩
    have hhom : ∀ {p : ZMod 2} {ψ : Module.Dual F F}, ψ ∈ d p →
        bracket g (0, (0, ψ)) (b, (0, 0)) = (0, (0, 0)) := by
      intro p ψ hψ
      have hψ' : ((0 : F), ((0 : H), ψ)) ∈ g p := ⟨zero_mem _, zero_mem _, hψ⟩
      rw [bracket_skew hψ' hb]
      change -(koszulSign p 0 • bracket g (b, (0, 0)) (0, (0, ψ))) = (0, (0, 0))
      rw [hadual b ψ]; simp
    rw [show ((0 : F), ((0 : H), φ)) =
        (0, (0, proj d 0 φ)) + (0, (0, proj d 1 φ)) by
        exact Prod.ext (add_zero 0).symm
          (Prod.ext (add_zero 0).symm (proj_zero_add_proj_one d φ).symm),
      map_add, LinearMap.add_apply, hhom (proj_mem d 0 φ), hhom (proj_mem d 1 φ)]
    simp
  have hdualh (φ : Module.Dual F F) (w : H) :
      bracket g (0, (0, φ)) (0, (w, 0)) = (0, (0, 0)) := by
    have hhom : ∀ {p q : ZMod 2} {ψ : Module.Dual F F} {x : H}, ψ ∈ d p → x ∈ ℋ q →
        bracket g (0, (0, ψ)) (0, (x, 0)) = 0 := by
      intro p q ψ x hψ hx
      have hψ' : ((0 : F), ((0 : H), ψ)) ∈ g p := ⟨zero_mem _, zero_mem _, hψ⟩
      have hx' : ((0 : F), (x, (0 : Module.Dual F F))) ∈ g q := ⟨zero_mem _, hx, zero_mem _⟩
      rw [bracket_skew hψ' hx']
      change -(koszulSign p q • bracket g (0, (x, 0)) (0, (0, ψ))) = 0
      rw [doubleExtBracket_hdual, smul_zero, neg_zero]
    have h1 : ((0 : F), ((0 : H), φ)) = (0, (0, proj d 0 φ)) + (0, (0, proj d 1 φ)) :=
      Prod.ext (add_zero 0).symm (Prod.ext (add_zero 0).symm (proj_zero_add_proj_one d φ).symm)
    have h2 : ((0 : F), (w, (0 : Module.Dual F F))) =
        (0, (proj ℋ 0 w, 0)) + (0, (proj ℋ 1 w, 0)) :=
      Prod.ext (add_zero 0).symm (Prod.ext (proj_zero_add_proj_one ℋ w).symm (add_zero 0).symm)
    rw [h1, h2]
    simp only [map_add, LinearMap.add_apply,
      hhom (proj_mem d 0 φ) (proj_mem ℋ 0 w), hhom (proj_mem d 0 φ) (proj_mem ℋ 1 w),
      hhom (proj_mem d 1 φ) (proj_mem ℋ 0 w), hhom (proj_mem d 1 φ) (proj_mem ℋ 1 w),
      add_zero]
    rfl
  have hz1 : (η, (u, φ₁)) = (η, (0, 0)) + (0, (u, 0)) + (0, (0, φ₁)) :=
    Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have hz2 : (η', (v, φ₂)) = (η', (0, 0)) + (0, (v, 0)) + (0, (0, φ₂)) :=
    Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  conv_lhs =>
    rw [hz1, hz2]
    simp only [map_add, LinearMap.add_apply]
    rw [haa, hah, hadual, hha, hhh, doubleExtBracket_hdual, hduala, hdualh,
      doubleExtBracket_dualdual]
  refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
  simp only [Prod.snd_add, Prod.fst_add, zero_add, add_zero, sub_eq_add_neg]
  abel

/-- Explicit `[x, P(x)^*] = 0` bracket in Section 3.2. -/
theorem evenDoubleExt_bracket_one_dual {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) [DirectSum.Decomposition ℋ] [LieSuperalgebra F ℋ]
    {B_H : LinearMap.BilinForm F H} (hBH : IsInvariantMetric ℋ 1 B_H)
    {D : H →ₗ[F] H} (hDder : IsLieSuperderivation ℋ 0 D) (hDskew : IsBilinSkewSuper ℋ B_H 0 D)
    (φ : Module.Dual F F) :
    let _ := purelyEvenAbelianLieSuperalgebra F F
    let hctx := isDoubleExtContext_evenLine ℋ hDder hDskew
    (doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous).bracket
        (1, (0, 0)) (0, (0, φ)) =
      (0, (0, 0)) := by
  intro _ hctx
  rw [doubleExtBracket_adual]
  refine Prod.ext rfl (Prod.ext rfl (LinearMap.ext fun y ↦ ?_))
  have hbr : ∀ a b : F, bracket (purelyEvenGrading F F) a b = 0 := fun _ _ ↦ rfl
  simp [coadjointRepDelta_apply, hbr]

/-- Metric formulas on `H × H`, `F × (P(F))^*`, and orthogonal cross-terms in Section 3.2
(lines 1023–1025 of `main.tex`). -/
theorem evenDoubleExtBilinForm_hh {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) (B_H : LinearMap.BilinForm F H) (u v : H) :
    doubleExtBilinForm (purelyEvenGrading F F) ℋ 1 B_H (0, (u, 0)) (0, (v, 0)) = B_H u v := by
  simp

theorem evenDoubleExtBilinForm_one_id {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) (B_H : LinearMap.BilinForm F H) :
    doubleExtBilinForm (purelyEvenGrading F F) ℋ 1 B_H (1, (0, 0)) (0, (0, LinearMap.id)) = 1 := by
  simp

theorem evenDoubleExtBilinForm_h_left_a {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) (B_H : LinearMap.BilinForm F H) (u : H) (a : F) :
    doubleExtBilinForm (purelyEvenGrading F F) ℋ 1 B_H (0, (u, 0)) (a, (0, 0)) = 0 := by
  simp

theorem evenDoubleExtBilinForm_a_left_h {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) (B_H : LinearMap.BilinForm F H) (a : F) (u : H) :
    doubleExtBilinForm (purelyEvenGrading F F) ℋ 1 B_H (a, (0, 0)) (0, (u, 0)) = 0 := by
  simp

theorem evenDoubleExtBilinForm_h_left_dual {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) (B_H : LinearMap.BilinForm F H) (u : H) (φ : Module.Dual F F) :
    doubleExtBilinForm (purelyEvenGrading F F) ℋ 1 B_H (0, (u, 0)) (0, (0, φ)) = 0 := by
  simp

theorem evenDoubleExtBilinForm_dual_left_h {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) (B_H : LinearMap.BilinForm F H) (φ : Module.Dual F F) (u : H) :
    doubleExtBilinForm (purelyEvenGrading F F) ℋ 1 B_H (0, (0, φ)) (0, (u, 0)) = 0 := by
  simp

end EvenLineContext

/-! ### Heisenberg Lie superalgebra extended by `D` and isometric isomorphism -/

section HeisenbergExtension

/-- The canonical `ZMod 2`-grading on `R × (H × R)` representing `R D ⊕ H ⊕ R \hbar`, where `D`
is even (`purelyEvenGrading R R`), `H` is graded by `ℋ`, and `\hbar` is odd (`oddLineGrading R`).
-/
@[expose, nolint defsWithUnderscore]
def heisenbergExtGrading {R H : Type*} [Semiring R] [AddCommMonoid H] [Module R H]
    (ℋ : ZMod 2 → Submodule R H) (i : ZMod 2) : Submodule R (R × (H × R)) :=
  sumGrading (purelyEvenGrading R R) (sumGrading ℋ (oddLineGrading R)) i

theorem heisenbergExtGrading_def {R H : Type*} [Semiring R] [AddCommMonoid H] [Module R H]
    (ℋ : ZMod 2 → Submodule R H) (i : ZMod 2) :
    heisenbergExtGrading ℋ i =
      sumGrading (purelyEvenGrading R R) (sumGrading ℋ (oddLineGrading R)) i := rfl

@[simp, grind =] theorem mem_heisenbergExtGrading_iff {R H : Type*} [Semiring R]
    [AddCommMonoid H] [Module R H] {ℋ : ZMod 2 → Submodule R H} {i : ZMod 2}
    {z : R × (H × R)} :
    z ∈ heisenbergExtGrading ℋ i ↔
      z.1 ∈ purelyEvenGrading R R i ∧ z.2.1 ∈ ℋ i ∧ z.2.2 ∈ oddLineGrading R i :=
  Iff.rfl

/-- Canonical direct-sum decomposition of `R × (H × R)` along `heisenbergExtGrading ℋ`. -/
@[nolint defsWithUnderscore]
instance instDecompositionHeisenbergExtGrading {R H : Type*} [Semiring R] [AddCommMonoid H]
    [Module R H] (ℋ : ZMod 2 → Submodule R H) [DirectSum.Decomposition ℋ] :
    DirectSum.Decomposition (heisenbergExtGrading ℋ) :=
  instDecompositionSumGrading (purelyEvenGrading R R) (sumGrading ℋ (oddLineGrading R))

/-- The Heisenberg Lie superbracket `[(η, (u, ζ)), (η', (v, ζ'))] = (0, (η • D v - η' • D u,
B_H (D u) v))` on `R × (H × R)` extended by an even derivation `D`. -/
@[nolint defsWithUnderscore]
def heisenbergExtBracket {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    (B_H : LinearMap.BilinForm R H) (D : H →ₗ[R] H) :
    (R × (H × R)) →ₗ[R] (R × (H × R)) →ₗ[R] (R × (H × R)) :=
  LinearMap.mk₂ R
    (fun z₁ z₂ ↦ (0, (z₁.1 • D z₂.2.1 - z₂.1 • D z₁.2.1, B_H (D z₁.2.1) z₂.2.1)))
    (fun _ _ _ ↦ Prod.ext (add_zero (0 : R)).symm
      (Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul, smul_add]; abel)
        (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply])))
    (fun r z₁ z₂ ↦ Prod.ext (smul_zero r).symm
      (Prod.ext (by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, smul_smul, smul_eq_mul]
          rw [mul_comm r z₂.1])
        (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul])))
    (fun _ _ _ ↦ Prod.ext (add_zero (0 : R)).symm
      (Prod.ext (by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul, smul_add]; abel)
        (by simp only [Prod.fst_add, Prod.snd_add, map_add])))
    (fun r z₁ z₂ ↦ Prod.ext (smul_zero r).symm
      (Prod.ext (by
          simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, smul_smul, smul_eq_mul]
          rw [mul_comm r z₁.1])
        (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul])))

theorem heisenbergExtBracket_def {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    (B_H : LinearMap.BilinForm R H) (D : H →ₗ[R] H) (z₁ z₂ : R × (H × R)) :
    heisenbergExtBracket B_H D z₁ z₂ =
      (0, (z₁.1 • D z₂.2.1 - z₂.1 • D z₁.2.1, B_H (D z₁.2.1) z₂.2.1)) := by rfl

@[simp, grind =] theorem heisenbergExtBracket_apply {R H : Type*} [CommRing R] [AddCommGroup H]
    [Module R H] (B_H : LinearMap.BilinForm R H) (D : H →ₗ[R] H) (z₁ z₂ : R × (H × R)) :
    heisenbergExtBracket B_H D z₁ z₂ =
      (0, (z₁.1 • D z₂.2.1 - z₂.1 • D z₁.2.1, B_H (D z₁.2.1) z₂.2.1)) := by rfl

private lemma isBilinSkewSuper_zero_apply {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    {ℋ : ZMod 2 → Submodule R H} [DirectSum.Decomposition ℋ] {B_H : LinearMap.BilinForm R H}
    {D : H →ₗ[R] H} (hDskew : IsBilinSkewSuper ℋ B_H 0 D) (u v : H) :
    B_H (D u) v = -B_H u (D v) := by
  have h0 : B_H (D (proj ℋ 0 u)) v = -B_H (proj ℋ 0 u) (D v) := by
    simpa using hDskew.skew_apply (proj_mem ℋ 0 u) v
  have h1 : B_H (D (proj ℋ 1 u)) v = -B_H (proj ℋ 1 u) (D v) := by
    simpa using hDskew.skew_apply (proj_mem ℋ 1 u) v
  rw [← proj_zero_add_proj_one ℋ u]
  simp only [map_add, LinearMap.add_apply, h0, h1]
  abel

/-- The Lie superalgebra structure `\mathfrak{h}(D) = R D ⊕ H ⊕ R \hbar` on `R × (H × R)`
induced by an even `B_H`-super-skew-symmetric derivation `D` (line 1027 of `main.tex`). -/
@[instance_reducible, nolint defsWithUnderscore]
def heisenbergExtLieSuperalgebra {R H : Type*} [CommRing R] [AddCommGroup H]
    [Module R H] {ℋ : ZMod 2 → Submodule R H} [DirectSum.Decomposition ℋ]
    [LieSuperalgebra R ℋ] {B_H : LinearMap.BilinForm R H}
    (hBsym : IsSuperSymmForm ℋ B_H) (hBhom : IsHomogeneousForm ℋ 1 B_H)
    {D : H →ₗ[R] H} (hDder : IsLieSuperderivation ℋ 0 D)
    (hDskew : IsBilinSkewSuper ℋ B_H 0 D) :
    LieSuperalgebra R (heisenbergExtGrading ℋ) where
  bracket := heisenbergExtBracket B_H D
  bracket_mem_grading := fun {i j z₁ z₂} hz₁ hz₂ ↦ by
    rcases mem_heisenbergExtGrading_iff.mp hz₁ with ⟨h1, hu, _⟩
    rcases mem_heisenbergExtGrading_iff.mp hz₂ with ⟨h2, hv, _⟩
    refine ⟨zero_mem _, ⟨sub_mem ?_ ?_, ?_⟩⟩
    · rcases eq_zero_or_eq_one i with rfl | rfl
      · have hDv : D z₂.2.1 ∈ ℋ (0 + j) := by
          rw [zero_add]; simpa only [add_zero] using hDder.map_mem hv
        exact Submodule.smul_mem _ z₁.1 hDv
      · obtain h1' := (mem_purelyEvenGrading_one_iff R R).mp h1; simp [h1']
    · rcases eq_zero_or_eq_one j with rfl | rfl
      · have hDu : D z₁.2.1 ∈ ℋ (i + 0) := hDder.map_mem hu
        exact Submodule.smul_mem _ z₂.1 hDu
      · obtain h2' := (mem_purelyEvenGrading_one_iff R R).mp h2; simp [h2']
    · rcases eq_zero_or_eq_one (i + j) with hij | hij
      · have hDu : D z₁.2.1 ∈ ℋ (i + 0) := hDder.map_mem hu
        have hne : (i + 0) + j ≠ 1 := by
          rw [add_zero, hij]; decide
        simp only [heisenbergExtBracket_apply]
        rw [hBhom.apply_eq_zero hDu hv hne]
        exact zero_mem _
      · rw [hij]; exact mem_oddLineGrading_one R _
  bracket_skew := fun {i j z₁ z₂} hz₁ hz₂ ↦ by
    rcases mem_heisenbergExtGrading_iff.mp hz₁ with ⟨h1, hu, _⟩
    rcases mem_heisenbergExtGrading_iff.mp hz₂ with ⟨h2, hv, _⟩
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · simp
      · obtain h2' := (mem_purelyEvenGrading_one_iff R R).mp h2; simp [h2']
      · obtain h1' := (mem_purelyEvenGrading_one_iff R R).mp h1; simp [h1']
      · obtain h1' := (mem_purelyEvenGrading_one_iff R R).mp h1
        obtain h2' := (mem_purelyEvenGrading_one_iff R R).mp h2
        simp [h1', h2']
    · have hDv : D z₂.2.1 ∈ ℋ j := by simpa only [add_zero] using hDder.map_mem hv
      simp only [heisenbergExtBracket_apply, Prod.snd_neg, Prod.smul_snd]
      rw [isBilinSkewSuper_zero_apply hDskew z₁.2.1 z₂.2.1, hBsym.swap hu hDv,
        Units.smul_def, zsmul_eq_mul]
  bracket_jacobi := fun {i j z₁ z₂} z₃ hz₁ hz₂ ↦ by
    rcases mem_heisenbergExtGrading_iff.mp hz₁ with ⟨h1, hu, _⟩
    rcases mem_heisenbergExtGrading_iff.mp hz₂ with ⟨h2, hv, _⟩
    have hDu : D z₁.2.1 ∈ ℋ i := by simpa only [add_zero] using hDder.map_mem hu
    have hDv : D z₂.2.1 ∈ ℋ j := by simpa only [add_zero] using hDder.map_mem hv
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp only [heisenbergExtBracket_apply, map_sub, map_smul, zero_smul, zero_sub,
        Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_sub, smul_smul]
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · simp only [koszulSign_zero_left, one_smul, mul_comm z₁.1 z₂.1, mul_comm z₁.1 z₃.1,
          mul_comm z₂.1 z₃.1]
        abel
      · obtain h2' := (mem_purelyEvenGrading_one_iff R R).mp h2; simp [h2', mul_comm]
      · obtain h1' := (mem_purelyEvenGrading_one_iff R R).mp h1
        simp [h1', mul_comm z₃.1 z₂.1, add_neg_cancel]
      · obtain h1' := (mem_purelyEvenGrading_one_iff R R).mp h1
        obtain h2' := (mem_purelyEvenGrading_one_iff R R).mp h2
        simp [h1', h2']
    · simp only [heisenbergExtBracket_apply, map_sub, map_smul, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
      rw [isBilinSkewSuper_zero_apply hDskew (D z₂.2.1) z₃.2.1,
        isBilinSkewSuper_zero_apply hDskew (D z₁.2.1) z₃.2.1,
        hBsym.swap hDu hDv]
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · simp only [koszulSign_zero_left, one_smul]; ring
      · obtain h2' := (mem_purelyEvenGrading_one_iff R R).mp h2; simp [h2']; ring
      · obtain h1' := (mem_purelyEvenGrading_one_iff R R).mp h1; simp [h1']; ring
      · obtain h1' := (mem_purelyEvenGrading_one_iff R R).mp h1
        obtain h2' := (mem_purelyEvenGrading_one_iff R R).mp h2
        simp [h1', h2']

/-- The odd invariant bilinear form `B_heis((η, u, ζ), (η', v, ζ')) = η * ζ' + B_H(u, v) + ζ * η'`
on `R × (H × R)`. -/
@[nolint defsWithUnderscore]
def heisenbergExtBilinForm {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    (B_H : LinearMap.BilinForm R H) : LinearMap.BilinForm R (R × (H × R)) :=
  LinearMap.mk₂ R
    (fun z₁ z₂ ↦ z₁.1 * z₂.2.2 + B_H z₁.2.1 z₂.2.1 + z₁.2.2 * z₂.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]; ring)

theorem heisenbergExtBilinForm_def {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    (B_H : LinearMap.BilinForm R H) (z₁ z₂ : R × (H × R)) :
    heisenbergExtBilinForm B_H z₁ z₂ =
      z₁.1 * z₂.2.2 + B_H z₁.2.1 z₂.2.1 + z₁.2.2 * z₂.1 := by rfl

@[simp, grind =] theorem heisenbergExtBilinForm_apply {R H : Type*} [CommRing R] [AddCommGroup H]
    [Module R H] (B_H : LinearMap.BilinForm R H) (z₁ z₂ : R × (H × R)) :
    heisenbergExtBilinForm B_H z₁ z₂ =
      z₁.1 * z₂.2.2 + B_H z₁.2.1 z₂.2.1 + z₁.2.2 * z₂.1 := by rfl

/-- `heisenbergExtBilinForm B_H` is an odd invariant metric on
`heisenbergExtLieSuperalgebra` whenever `(H, ℋ, B_H)` is an odd quadratic Lie superalgebra
and `D` is an even `B_H`-super-skew-symmetric derivation. -/
theorem isInvariantMetric_heisenbergExtBilinForm {R H : Type*} [CommRing R] [AddCommGroup H]
    [Module R H] {ℋ : ZMod 2 → Submodule R H} [DirectSum.Decomposition ℋ]
    [LieSuperalgebra R ℋ] {B_H : LinearMap.BilinForm R H}
    (hBH : IsInvariantMetric ℋ 1 B_H) {D : H →ₗ[R] H}
    (hDder : IsLieSuperderivation ℋ 0 D) (hDskew : IsBilinSkewSuper ℋ B_H 0 D) :
    let _ := heisenbergExtLieSuperalgebra hBH.superSymm hBH.homogeneous hDder hDskew
    IsInvariantMetric (heisenbergExtGrading ℋ) 1 (heisenbergExtBilinForm B_H) := by
  let _ := heisenbergExtLieSuperalgebra hBH.superSymm hBH.homogeneous hDder hDskew
  rw [isInvariantMetric_iff]
  refine ⟨⟨fun z₁ h0 ↦ ?_, fun z₂ h0 ↦ ?_⟩, ?_, ?_, ?_⟩
  · have hη : z₁.1 = 0 := by simpa using h0 (0, (0, 1))
    have hζ : z₁.2.2 = 0 := by simpa using h0 (1, (0, 0))
    have hu : z₁.2.1 = 0 := hBH.nondegenerate.1 z₁.2.1 fun v ↦ by simpa using h0 (0, (v, 0))
    exact Prod.ext hη (Prod.ext hu hζ)
  · have hη : z₂.1 = 0 := by simpa using h0 (0, (0, 1))
    have hζ : z₂.2.2 = 0 := by simpa using h0 (1, (0, 0))
    have hu : z₂.2.1 = 0 := hBH.nondegenerate.2 z₂.2.1 fun u ↦ by simpa using h0 (0, (u, 0))
    exact Prod.ext hη (Prod.ext hu hζ)
  · rw [isInvariantForm_iff]
    intro z₁ z₂ z₃
    change heisenbergExtBilinForm B_H (heisenbergExtBracket B_H D z₁ z₂) z₃ =
      heisenbergExtBilinForm B_H z₁ (heisenbergExtBracket B_H D z₂ z₃)
    simp only [heisenbergExtBilinForm_apply, heisenbergExtBracket_apply, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul, mul_zero, zero_add,
      add_zero]
    rw [isBilinSkewSuper_zero_apply hDskew z₁.2.1 z₃.2.1,
      isBilinSkewSuper_zero_apply hDskew z₁.2.1 z₂.2.1]
    ring
  · rw [isSuperSymmForm_iff]
    intro i j z₁ z₂ hz₁ hz₂
    rcases mem_heisenbergExtGrading_iff.mp hz₁ with ⟨h1, hu, hζ1⟩
    rcases mem_heisenbergExtGrading_iff.mp hz₂ with ⟨h2, hv, hζ2⟩
    simp only [heisenbergExtBilinForm_apply]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · obtain hζ1' := (mem_oddLineGrading_zero_iff R).mp hζ1
      obtain hζ2' := (mem_oddLineGrading_zero_iff R).mp hζ2
      rw [hBH.superSymm.swap hu hv, hBH.homogeneous.apply_eq_zero hv hu (by decide)]
      simp [hζ1', hζ2']
    · rw [hBH.superSymm.swap hu hv]
      simp only [koszulSign_zero_left, one_smul]; ring
    · rw [hBH.superSymm.swap hu hv]
      simp only [koszulSign_zero_right, one_smul]; ring
    · obtain h1' := (mem_purelyEvenGrading_one_iff R R).mp h1
      obtain h2' := (mem_purelyEvenGrading_one_iff R R).mp h2
      rw [hBH.superSymm.swap hu hv, hBH.homogeneous.apply_eq_zero hv hu (by decide)]
      simp [h1', h2']
  · rw [isHomogeneousForm_iff]
    intro i j z₁ z₂ hz₁ hz₂ hij
    rcases mem_heisenbergExtGrading_iff.mp hz₁ with ⟨h1, hu, hζ1⟩
    rcases mem_heisenbergExtGrading_iff.mp hz₂ with ⟨h2, hv, hζ2⟩
    simp only [heisenbergExtBilinForm_apply]
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · obtain hζ1' := (mem_oddLineGrading_zero_iff R).mp hζ1
      obtain hζ2' := (mem_oddLineGrading_zero_iff R).mp hζ2
      rw [hBH.homogeneous.apply_eq_zero hu hv (by decide)]
      simp [hζ1', hζ2']
    · exact absurd rfl hij
    · exact absurd (by decide) hij
    · obtain h1' := (mem_purelyEvenGrading_one_iff R R).mp h1
      obtain h2' := (mem_purelyEvenGrading_one_iff R R).mp h2
      rw [hBH.homogeneous.apply_eq_zero hu hv (by decide)]
      simp [h1', h2']

/-- Nondegeneracy of the symplectic/orthogonal form `(u, v) ↦ B_H(D(u), v)` on `H` when `D` is
`B_H`-super-skew-symmetric and `u ↦ B_H(D(u), ·)` is left-separating (line 1027 of `main.tex`).
-/
theorem nondegenerate_heisenbergOmegaForm {R H : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    {ℋ : ZMod 2 → Submodule R H} [DirectSum.Decomposition ℋ]
    {B_H : LinearMap.BilinForm R H} (hBsym : IsSuperSymmForm ℋ B_H)
    (hBhom : IsHomogeneousForm ℋ 1 B_H)
    {D : H →ₗ[R] H} (hDskew : IsBilinSkewSuper ℋ B_H 0 D)
    (hsep : ∀ u : H, (∀ v : H, B_H (D u) v = 0) → u = 0) :
    (B_H.comp D LinearMap.id).Nondegenerate := by
  refine ⟨fun u hu ↦ hsep u fun v ↦ hu v, fun v hv ↦ hsep v fun u ↦ ?_⟩
  have h00 : B_H (D (proj ℋ 0 u)) (proj ℋ 0 v) = 0 :=
    hBhom.apply_eq_zero (by simpa only [add_zero] using hDskew.map_mem (proj_mem ℋ 0 u))
      (proj_mem ℋ 0 v) (by decide)
  have h11 : B_H (D (proj ℋ 1 u)) (proj ℋ 1 v) = 0 :=
    hBhom.apply_eq_zero (by simpa only [add_zero] using hDskew.map_mem (proj_mem ℋ 1 u))
      (proj_mem ℋ 1 v) (by decide)
  have h0 : B_H (D (proj ℋ 0 u)) (proj ℋ 1 v) = 0 := by
    have h := hv (proj ℋ 0 u)
    change B_H (D (proj ℋ 0 u)) v = 0 at h
    rw [← proj_zero_add_proj_one ℋ v, map_add, h00, zero_add] at h
    exact h
  have h1 : B_H (D (proj ℋ 1 u)) (proj ℋ 0 v) = 0 := by
    have h := hv (proj ℋ 1 u)
    change B_H (D (proj ℋ 1 u)) v = 0 at h
    rw [← proj_zero_add_proj_one ℋ v, map_add, h11, add_zero] at h
    exact h
  have hDv0 : D (proj ℋ 0 v) ∈ ℋ 0 := by
    simpa only [add_zero] using hDskew.map_mem (proj_mem ℋ 0 v)
  have hDv1 : D (proj ℋ 1 v) ∈ ℋ 1 := by
    simpa only [add_zero] using hDskew.map_mem (proj_mem ℋ 1 v)
  rw [← proj_zero_add_proj_one ℋ v, ← proj_zero_add_proj_one ℋ u,
    map_add D, map_add B_H, LinearMap.add_apply,
    map_add (B_H (D (proj ℋ 0 v))), map_add (B_H (D (proj ℋ 1 v))),
    hBhom.apply_eq_zero hDv0 (proj_mem ℋ 0 u) (by decide),
    hBhom.apply_eq_zero hDv1 (proj_mem ℋ 1 u) (by decide),
    isBilinSkewSuper_zero_apply hDskew (proj ℋ 0 v) (proj ℋ 1 u),
    hBsym.swap (proj_mem ℋ 0 v) (by simpa only [add_zero] using hDskew.map_mem (proj_mem ℋ 1 u)),
    koszulSign_zero_left, one_smul, h1, neg_zero,
    isBilinSkewSuper_zero_apply hDskew (proj ℋ 1 v) (proj ℋ 0 u),
    hBsym.swap (proj_mem ℋ 1 v) (by simpa only [add_zero] using hDskew.map_mem (proj_mem ℋ 0 u)),
    koszulSign_zero_right, one_smul, h0, neg_zero,
    zero_add, add_zero]

/-- The explicit linear equivalence `\Psi : R × (H × Module.Dual R R) ≃ₗ[R] R × (H × R)`
sending `(η, (u, φ)) ↦ (η, (u, φ 1))` with inverse `(η, (u, ζ)) ↦ (η, (u, ζ • LinearMap.id))`
(equations on lines 1029–1032 of `main.tex`). -/
@[nolint defsWithUnderscore]
def heisenbergDoubleExtIso (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H] :
    (R × (H × Module.Dual R R)) ≃ₗ[R] (R × (H × R)) where
  toFun z := (z.1, (z.2.1, z.2.2 1))
  invFun w := (w.1, (w.2.1, w.2.2 • LinearMap.id))
  left_inv z := by
    rcases z with ⟨η, u, φ⟩
    refine Prod.ext rfl (Prod.ext rfl (LinearMap.ext fun r ↦ ?_))
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.id_apply]
    have hr : r = r • (1 : R) := by simp
    conv_rhs => rw [hr, map_smul, smul_eq_mul, mul_comm]
  right_inv w := by
    rcases w with ⟨η, u, ζ⟩
    simp
  map_add' z₁ z₂ := by simp
  map_smul' r z := by simp

theorem heisenbergDoubleExtIso_def (R H : Type*) [CommRing R] [AddCommGroup H] [Module R H]
    (z : R × (H × Module.Dual R R)) :
    heisenbergDoubleExtIso R H z = (z.1, (z.2.1, z.2.2 1)) := by rfl

@[simp, grind =] theorem heisenbergDoubleExtIso_apply (R H : Type*) [CommRing R] [AddCommGroup H]
    [Module R H] (z : R × (H × Module.Dual R R)) :
    heisenbergDoubleExtIso R H z = (z.1, (z.2.1, z.2.2 1)) := by rfl

@[simp, grind =] theorem heisenbergDoubleExtIso_symm_apply (R H : Type*) [CommRing R]
    [AddCommGroup H] [Module R H] (w : R × (H × R)) :
    (heisenbergDoubleExtIso R H).symm w = (w.1, (w.2.1, w.2.2 • LinearMap.id)) := by rfl

/-- `heisenbergDoubleExtIso F H` is an even linear equivalence between
`doubleExtGrading (purelyEvenGrading F F) ℋ 1` and `heisenbergExtGrading ℋ`. -/
theorem isEvenLinearEquiv_heisenbergDoubleExtIso {F H : Type*} [Field F] [AddCommGroup H]
    [Module F H] (ℋ : ZMod 2 → Submodule F H) :
    IsEvenLinearEquiv (doubleExtGrading (purelyEvenGrading F F) ℋ 1)
      (heisenbergExtGrading ℋ) (heisenbergDoubleExtIso F H) := by
  rw [isEvenLinearEquiv_iff]
  intro i z
  simp only [mem_heisenbergExtGrading_iff, mem_doubleExtGrading_iff, heisenbergDoubleExtIso_apply]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [mem_dualGrading_iff, mem_oddLineGrading_zero_iff]
    refine ⟨fun h1 y _ ↦ ?_, fun h ↦ ?_⟩
    · have hy : y = y • (1 : F) := by simp
      rw [hy, map_smul, h1, smul_zero]
    · refine h 1 ?_
      rw [parityShift_apply, zero_add, show (1 : ZMod 2) + 1 = 0 by decide]
      exact mem_purelyEvenGrading_zero F F 1
  · rw [mem_dualGrading_iff]
    refine ⟨fun _ y hy ↦ ?_, fun _ ↦ mem_oddLineGrading_one F _⟩
    rw [parityShift_apply, show (1 : ZMod 2) + 1 + 1 = 1 by decide] at hy
    obtain rfl := (mem_purelyEvenGrading_one_iff F F).mp hy
    simp

/-- `heisenbergDoubleExtIso F H` preserves the Lie superbracket on the full carrier
`F × (H × Module.Dual F F)` when `(H, ℋ)` is abelian (line 1027 of `main.tex`). -/
theorem heisenbergDoubleExtIso_bracket {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) [DirectSum.Decomposition ℋ] [LieSuperalgebra F ℋ]
    (hab : IsAbelianLieSuperalgebra ℋ) {B_H : LinearMap.BilinForm F H}
    (hBH : IsInvariantMetric ℋ 1 B_H) {D : H →ₗ[F] H}
    (hDder : IsLieSuperderivation ℋ 0 D) (hDskew : IsBilinSkewSuper ℋ B_H 0 D)
    (z₁ z₂ : F × (H × Module.Dual F F)) :
    let _ := purelyEvenAbelianLieSuperalgebra F F
    let hctx := isDoubleExtContext_evenLine ℋ hDder hDskew
    heisenbergDoubleExtIso F H
        ((doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous).bracket
          z₁ z₂) =
      (heisenbergExtLieSuperalgebra hBH.superSymm hBH.homogeneous hDder hDskew).bracket
        (heisenbergDoubleExtIso F H z₁)
        (heisenbergDoubleExtIso F H z₂) := by
  intro _ hctx
  have hbr := evenDoubleExt_bracket ℋ hBH hDder hDskew z₁ z₂
  dsimp only at hbr
  rw [hbr, (isAbelianLieSuperalgebra_iff _).mp hab z₁.2.1 z₂.2.1, zero_add]
  simp only [heisenbergDoubleExtIso_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.id_apply,
    mul_one]
  rfl

/-- `heisenbergDoubleExtIso F H` is an isometry from `doubleExtBilinForm` onto
`heisenbergExtBilinForm B_H` (line 1027 of `main.tex`). -/
theorem heisenbergDoubleExtIso_bilinForm {F H : Type*} [Field F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) (B_H : LinearMap.BilinForm F H)
    (z₁ z₂ : F × (H × Module.Dual F F)) :
    heisenbergExtBilinForm B_H (heisenbergDoubleExtIso F H z₁) (heisenbergDoubleExtIso F H z₂) =
      doubleExtBilinForm (purelyEvenGrading F F) ℋ 1 B_H z₁ z₂ := by
  have hz₁ : z₁ = (z₁.1, (z₁.2.1, (z₁.2.2 1) • LinearMap.id)) :=
    ((heisenbergDoubleExtIso F H).symm_apply_apply z₁).symm
  have hz₂ : z₂ = (z₂.1, (z₂.2.1, (z₂.2.2 1) • LinearMap.id)) :=
    ((heisenbergDoubleExtIso F H).symm_apply_apply z₂).symm
  rw [hz₁, hz₂]
  simp only [heisenbergDoubleExtIso_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.id_apply,
    mul_one, heisenbergExtBilinForm_apply, doubleExtBilinForm_apply, proj_purelyEvenGrading_zero,
    proj_purelyEvenGrading_one, map_zero, add_zero]
  ring

end HeisenbergExtension

/-! ### Counterexample to the unscaled bracket (line 1018) and concrete non-vacuity witnesses -/

section ErratumAndWitnesses

/-- The source's unscaled bracket on `F × (H × Module.Dual F F)` from line 1018 of `main.tex`,
`[η x + u + ζ P(x)^*, η' x + v + ζ' P(x)^*] = [u, v]_H + D(u) - D(v) + B_H(D(u), v) P(x)^*`,
omitting the coefficients `η, η'` and reversing `D(u)` and `D(v)`. -/
@[nolint defsWithUnderscore]
def heisenbergUnscaledBracket {F H : Type*} [CommRing F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) [DirectSum.Decomposition ℋ] [LieSuperalgebra F ℋ]
    (B_H : LinearMap.BilinForm F H) (D : H →ₗ[F] H)
    (z₁ z₂ : F × (H × Module.Dual F F)) : F × (H × Module.Dual F F) :=
  (0, (bracket ℋ z₁.2.1 z₂.2.1 + D z₁.2.1 - D z₂.2.1, B_H (D z₁.2.1) z₂.2.1 • LinearMap.id))

theorem heisenbergUnscaledBracket_def {F H : Type*} [CommRing F] [AddCommGroup H] [Module F H]
    (ℋ : ZMod 2 → Submodule F H) [DirectSum.Decomposition ℋ] [LieSuperalgebra F ℋ]
    (B_H : LinearMap.BilinForm F H) (D : H →ₗ[F] H)
    (z₁ z₂ : F × (H × Module.Dual F F)) :
    heisenbergUnscaledBracket ℋ B_H D z₁ z₂ =
      (0, (bracket ℋ z₁.2.1 z₂.2.1 + D z₁.2.1 - D z₂.2.1,
        B_H (D z₁.2.1) z₂.2.1 • LinearMap.id)) := by
  rfl

@[simp, grind =] theorem heisenbergUnscaledBracket_apply {F H : Type*} [CommRing F]
    [AddCommGroup H] [Module F H] (ℋ : ZMod 2 → Submodule F H) [DirectSum.Decomposition ℋ]
    [LieSuperalgebra F ℋ] (B_H : LinearMap.BilinForm F H) (D : H →ₗ[F] H)
    (z₁ z₂ : F × (H × Module.Dual F F)) :
    heisenbergUnscaledBracket ℋ B_H D z₁ z₂ =
      (0, (bracket ℋ z₁.2.1 z₂.2.1 + D z₁.2.1 - D z₂.2.1,
        B_H (D z₁.2.1) z₂.2.1 • LinearMap.id)) := by
  rfl

private def rat2Grading (i : ZMod 2) : Submodule ℚ (ℚ × ℚ) :=
  if i = 0 then LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) else LinearMap.ker (LinearMap.fst ℚ ℚ ℚ)

@[instance_reducible] private def rat2Decomposition : DirectSum.Decomposition rat2Grading :=
  have h10 : ¬((1 : ZMod 2) = 0) := by decide
  let p (i : ZMod 2) : (ℚ × ℚ) →ₗ[ℚ] ↥(rat2Grading i) :=
    if hi : i = 0 then
      ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ)).codRestrict (rat2Grading i)
        fun x ↦ by simp [rat2Grading, hi]
    else
      ((LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ)).codRestrict (rat2Grading i)
        fun x ↦ by simp [rat2Grading, hi]
  DirectSum.Decomposition.ofLinearMap rat2Grading
    ((DirectSum.lof ℚ (ZMod 2) (fun i ↦ ↥(rat2Grading i)) 0).comp (p 0) +
      (DirectSum.lof ℚ (ZMod 2) (fun i ↦ ↥(rat2Grading i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply, dite_true, h10, dite_false]
      exact Prod.ext (add_zero x.1) (zero_add x.2))
    (DirectSum.linearMap_ext ℚ fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hy : (y : ℚ × ℚ).2 = 0 := by simpa [rat2Grading] using y.2
        have h0 : p 0 (y : ℚ × ℚ) = y :=
          Subtype.ext <| by simp only [p, dite_true]; exact Prod.ext rfl hy.symm
        have h1 : p 1 (y : ℚ × ℚ) = 0 :=
          Subtype.ext <| by simp only [p, h10, dite_false]; exact Prod.ext rfl hy
        rw [h0, h1, map_zero, add_zero]
      · have hy : (y : ℚ × ℚ).1 = 0 := by simpa [rat2Grading, h10] using y.2
        have h0 : p 0 (y : ℚ × ℚ) = 0 :=
          Subtype.ext <| by simp only [p, dite_true]; exact Prod.ext hy rfl
        have h1 : p 1 (y : ℚ × ℚ) = y :=
          Subtype.ext <| by simp only [p, h10, dite_false]; exact Prod.ext hy.symm rfl
        rw [h0, h1, map_zero, zero_add])

@[instance_reducible] private def rat2AbelianLie :
    let _ := rat2Decomposition; LieSuperalgebra ℚ rat2Grading :=
  let _ := rat2Decomposition
  { bracket := 0
    bracket_mem_grading := fun {_ _ _ _} _ _ ↦ zero_mem _
    bracket_skew := fun {_ _ _ _} _ _ ↦ by simp
    bracket_jacobi := fun {_ _ _ _} _ _ _ ↦ by simp }

private def rat2OddBilinForm : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun u v ↦ u.1 * v.2 + u.2 * v.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private lemma rat2_isInvariantMetric :
    let _ := rat2Decomposition; let _ := rat2AbelianLie
    IsInvariantMetric rat2Grading 1 rat2OddBilinForm := by
  let _ := rat2Decomposition; let _ := rat2AbelianLie
  have h10 : ¬((1 : ZMod 2) = 0) := by decide
  rw [isInvariantMetric_iff]
  refine ⟨⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, ?_, ?_, ?_⟩
  · have h1 : u.2 = 0 := by
      have := hu (1, 0); change u.1 * 0 + u.2 * 1 = 0 at this; linarith
    have h2 : u.1 = 0 := by
      have := hu (0, 1); change u.1 * 1 + u.2 * 0 = 0 at this; linarith
    exact Prod.ext h2 h1
  · have h1 : v.2 = 0 := by
      have := hv (1, 0); change 1 * v.2 + 0 * v.1 = 0 at this; linarith
    have h2 : v.1 = 0 := by
      have := hv (0, 1); change 0 * v.2 + 1 * v.1 = 0 at this; linarith
    exact Prod.ext h2 h1
  · rw [isInvariantForm_iff]; intro x y z
    have hbr : ∀ a b : ℚ × ℚ, bracket rat2Grading a b = 0 := fun _ _ ↦ rfl
    simp [hbr]
  · rw [isSuperSymmForm_iff]; intro i j x y hx hy
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [rat2Grading, ite_true, LinearMap.mem_ker, LinearMap.snd_apply] at hx hy
      simp [rat2OddBilinForm, hx, hy]
    · simp only [koszulSign_zero_left, one_smul, rat2OddBilinForm, LinearMap.mk₂_apply]; ring
    · simp only [koszulSign_zero_right, one_smul, rat2OddBilinForm, LinearMap.mk₂_apply]; ring
    · simp only [rat2Grading, ite_eq_right h10, LinearMap.mem_ker, LinearMap.fst_apply] at hx hy
      simp [rat2OddBilinForm, hx, hy]
  · rw [isHomogeneousForm_iff]; intro i j x y hx hy hij
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp only [rat2Grading, ite_true, LinearMap.mem_ker, LinearMap.snd_apply] at hx hy
      simp [rat2OddBilinForm, hx, hy]
    · exact absurd rfl hij
    · exact absurd (by decide) hij
    · simp only [rat2Grading, ite_eq_right h10, LinearMap.mem_ker, LinearMap.fst_apply] at hx hy
      simp [rat2OddBilinForm, hx, hy]

private def rat2EvenSkewEnd : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun u := (u.1, -u.2)
  map_add' _ _ := Prod.ext rfl (neg_add _ _)
  map_smul' _ _ := Prod.ext rfl (smul_neg _ _).symm

private lemma rat2_even_der_skew :
    let _ := rat2Decomposition; let _ := rat2AbelianLie
    IsLieSuperderivation rat2Grading 0 rat2EvenSkewEnd ∧
    IsBilinSkewSuper rat2Grading rat2OddBilinForm 0 rat2EvenSkewEnd := by
  let _ := rat2Decomposition; let _ := rat2AbelianLie
  have h10 : ¬((1 : ZMod 2) = 0) := by decide
  refine ⟨?_, ?_⟩
  · rw [isLieSuperderivation_iff]
    refine ⟨isHomogeneous_def.mpr fun i x hx ↦ ?_, fun i x hx y ↦ ?_⟩
    · rcases eq_zero_or_eq_one i with rfl | rfl
      · simp only [rat2Grading, ite_true, LinearMap.mem_ker, LinearMap.snd_apply] at hx
        simp [rat2Grading, rat2EvenSkewEnd, hx]
      · simp only [rat2Grading, h10, ite_false, LinearMap.mem_ker, LinearMap.fst_apply] at hx
        simp [rat2Grading, h10, rat2EvenSkewEnd, hx]
    · have hbr : ∀ a b : ℚ × ℚ, bracket rat2Grading a b = 0 := fun _ _ ↦ rfl
      simp [hbr]
  · rw [isBilinSkewSuper_iff]
    refine ⟨isHomogeneous_def.mpr fun i x hx ↦ ?_, fun i x hx y ↦ ?_⟩
    · rcases eq_zero_or_eq_one i with rfl | rfl
      · simp only [rat2Grading, ite_true, LinearMap.mem_ker, LinearMap.snd_apply] at hx
        simp [rat2Grading, rat2EvenSkewEnd, hx]
      · simp only [rat2Grading, h10, ite_false, LinearMap.mem_ker, LinearMap.fst_apply] at hx
        simp [rat2Grading, h10, rat2EvenSkewEnd, hx]
    · rcases eq_zero_or_eq_one i with rfl | rfl
      · simp only [rat2Grading, ite_true, LinearMap.mem_ker, LinearMap.snd_apply] at hx
        simp [rat2OddBilinForm, rat2EvenSkewEnd, hx]
      · simp only [rat2Grading, h10, ite_false, LinearMap.mem_ker, LinearMap.fst_apply] at hx
        simp [rat2OddBilinForm, rat2EvenSkewEnd, hx]

/-- Counterexample to the unscaled bracket formula on line 1018 of `main.tex`: on the
2-dimensional odd quadratic abelian Lie superalgebra `H = ℚ × ℚ` with `B_H((a, b), (c, d)) =
a * d + b * c` and even skew-symmetric derivation `D(a, b) = (a, -b)`, `heisenbergUnscaledBracket`
is neither `ℚ`-linear in its first argument nor super skew-symmetric on odd homogeneous elements
of `doubleExtGrading (purelyEvenGrading ℚ ℚ) ℋ 1`. -/
theorem erratum_heisenberg_bracket_counterexample :
    ∃ (ℋ : ZMod 2 → Submodule ℚ (ℚ × ℚ)) (_ : DirectSum.Decomposition ℋ)
      (_ : LieSuperalgebra ℚ ℋ) (B_H : LinearMap.BilinForm ℚ (ℚ × ℚ))
      (D : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)),
      IsInvariantMetric ℋ 1 B_H ∧
      IsAbelianLieSuperalgebra ℋ ∧
      IsLieSuperderivation ℋ 0 D ∧
      IsBilinSkewSuper ℋ B_H 0 D ∧
      (heisenbergUnscaledBracket ℋ B_H D ((2 : ℚ), ((0, 0), 0)) (0, ((1, 0), 0)) ≠
        (2 : ℚ) • heisenbergUnscaledBracket ℋ B_H D (1, ((0, 0), 0)) (0, ((1, 0), 0))) ∧
      (∃ (z₁ z₂ : ℚ × ((ℚ × ℚ) × Module.Dual ℚ ℚ)),
        z₁ ∈ doubleExtGrading (purelyEvenGrading ℚ ℚ) ℋ 1 1 ∧
        z₂ ∈ doubleExtGrading (purelyEvenGrading ℚ ℚ) ℋ 1 1 ∧
        heisenbergUnscaledBracket ℋ B_H D z₁ z₂ ≠
          -(koszulSign 1 1 • heisenbergUnscaledBracket ℋ B_H D z₂ z₁)) := by
  let _ := rat2Decomposition; let _ := rat2AbelianLie
  refine ⟨rat2Grading, rat2Decomposition, rat2AbelianLie, rat2OddBilinForm, rat2EvenSkewEnd,
    rat2_isInvariantMetric, (isAbelianLieSuperalgebra_iff _).mpr fun _ _ ↦ rfl,
    rat2_even_der_skew.1, rat2_even_der_skew.2, ?_, ?_⟩
  · intro hlin
    have hfst := congrArg (fun z : ℚ × ((ℚ × ℚ) × Module.Dual ℚ ℚ) ↦ z.2.1.1) hlin
    have hbr : bracket rat2Grading (0, 0) (1, 0) = 0 := rfl
    simp [heisenbergUnscaledBracket, rat2EvenSkewEnd, hbr] at hfst
  · have h10 : ¬((1 : ZMod 2) = 0) := by decide
    refine ⟨(0, ((0, 1), 0)), (0, ((0, 2), 0)),
      ⟨zero_mem _, by simp [rat2Grading, h10], zero_mem _⟩,
      ⟨zero_mem _, by simp [rat2Grading, h10], zero_mem _⟩, fun hsk ↦ ?_⟩
    have hsnd := congrArg (fun z : ℚ × ((ℚ × ℚ) × Module.Dual ℚ ℚ) ↦ z.2.1.2) hsk
    have hbr1 : bracket rat2Grading (0, 1) (0, 2) = 0 := rfl
    have hbr2 : bracket rat2Grading (0, 2) (0, 1) = 0 := rfl
    simp [heisenbergUnscaledBracket, rat2EvenSkewEnd, hbr1, hbr2] at hsnd
    norm_num at hsnd

/-- Concrete 4-dimensional joint non-vacuity witness for Section 3.2: over `ℚ` with
`H = ℚ × ℚ`, `H_0 = ℚ × {0}`, `H_1 = {0} × ℚ`, abelian bracket, `B_H((a, b), (c, d)) =
a * d + b * c`, and `D(a, b) = (a, -b)`, every hypothesis of Section 3.2 holds simultaneously,
producing a genuine non-abelian 4-dimensional odd quadratic Lie superalgebra isomorphic to the
generalized double extension. -/
theorem heisenberg_odd_quadratic_witness :
    ∃ (ℋ : ZMod 2 → Submodule ℚ (ℚ × ℚ)) (_ : DirectSum.Decomposition ℋ)
      (_ : LieSuperalgebra ℚ ℋ) (B_H : LinearMap.BilinForm ℚ (ℚ × ℚ))
      (D : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ))
      (hBH : IsInvariantMetric ℋ 1 B_H)
      (hDder : IsLieSuperderivation ℋ 0 D)
      (hDskew : IsBilinSkewSuper ℋ B_H 0 D),
      IsAbelianLieSuperalgebra ℋ ∧
      (B_H.comp D LinearMap.id).Nondegenerate ∧
      (let _ := heisenbergExtLieSuperalgebra (IsInvariantMetric.superSymm hBH)
          (IsInvariantMetric.homogeneous hBH) hDder hDskew;
        IsInvariantMetric (heisenbergExtGrading ℋ) 1 (heisenbergExtBilinForm B_H) ∧
        (∃ z₁ z₂ : ℚ × ((ℚ × ℚ) × ℚ), bracket (heisenbergExtGrading ℋ) z₁ z₂ ≠ 0)) := by
  let _ := rat2Decomposition; let _ := rat2AbelianLie
  refine ⟨rat2Grading, rat2Decomposition, rat2AbelianLie, rat2OddBilinForm, rat2EvenSkewEnd,
    rat2_isInvariantMetric, rat2_even_der_skew.1, rat2_even_der_skew.2,
    (isAbelianLieSuperalgebra_iff _).mpr fun _ _ ↦ rfl, ?_, ?_⟩
  · refine nondegenerate_heisenbergOmegaForm (IsInvariantMetric.superSymm rat2_isInvariantMetric)
      (IsInvariantMetric.homogeneous rat2_isInvariantMetric) rat2_even_der_skew.2 fun u hu ↦ ?_
    have h1 : u.2 = 0 := by
      have := hu (1, 0); change u.1 * 0 + -u.2 * 1 = 0 at this; linarith
    have h2 : u.1 = 0 := by
      have := hu (0, 1); change u.1 * 1 + -u.2 * 0 = 0 at this; linarith
    exact Prod.ext h2 h1
  · refine ⟨isInvariantMetric_heisenbergExtBilinForm rat2_isInvariantMetric
      rat2_even_der_skew.1 rat2_even_der_skew.2,
      (1, ((0, 0), 0)), (0, ((1, 0), 0)), fun h0 ↦ ?_⟩
    have hfst := congrArg (fun z : ℚ × ((ℚ × ℚ) × ℚ) ↦ z.2.1.1) h0
    change (1 : ℚ) • (1 : ℚ) - 0 • (0 : ℚ) = 0 at hfst
    norm_num at hfst

private def rat2OddShiftEnd : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun u := (u.2, 0)
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' r _ := Prod.ext rfl (smul_zero r).symm

/-- Concrete 4-dimensional joint non-vacuity witness for Section 3.1: over `ℚ` with
`H = ℚ × ℚ`, `H_0 = ℚ × {0}`, `H_1 = {0} × ℚ`, abelian bracket, `B_H((a, b), (c, d)) =
a * d + b * c`, `D(a, b) = (b, 0)`, `w = (0, 0)`, and `η = 1`, every hypothesis of Section 3.1
holds simultaneously, producing a genuine non-abelian 4-dimensional odd quadratic Lie
superalgebra. -/
theorem oddLine_odd_quadratic_witness :
    ∃ (ℋ : ZMod 2 → Submodule ℚ (ℚ × ℚ)) (_ : DirectSum.Decomposition ℋ)
      (_ : LieSuperalgebra ℚ ℋ) (B_H : LinearMap.BilinForm ℚ (ℚ × ℚ))
      (D : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)) (w : ℚ × ℚ) (η : ℚ)
      (hBH : IsInvariantMetric ℋ 1 B_H),
      IsLieSuperderivation ℋ 1 D ∧
      IsBilinSkewSuper ℋ B_H 1 D ∧
      w ∈ ℋ 0 ∧
      (2 : ℚ) • (D.comp D) = bracket ℋ w ∧
      D w = 0 ∧
      ∃ (hctx : IsDoubleExtContext (oddLineGrading ℚ) ℋ 1 B_H
          (oddLineRho D) (oddLineLam w) (oddLineOmega η)),
        let _ := doubleExtLieSuperalgebra hctx (IsInvariantMetric.invariant hBH)
          (IsInvariantMetric.superSymm hBH) (IsInvariantMetric.homogeneous hBH)
        IsInvariantMetric (doubleExtGrading (oddLineGrading ℚ) ℋ 1) 1
          (doubleExtBilinForm (oddLineGrading ℚ) ℋ 1 B_H) ∧
        (∃ z₁ z₂ : ℚ × ((ℚ × ℚ) × Module.Dual ℚ ℚ),
          bracket (doubleExtGrading (oddLineGrading ℚ) ℋ 1) z₁ z₂ ≠ 0) := by
  let _ := rat2Decomposition; let _ := rat2AbelianLie
  have h10 : ¬((1 : ZMod 2) = 0) := by decide
  have hDder : IsLieSuperderivation rat2Grading 1 rat2OddShiftEnd := by
    rw [isLieSuperderivation_iff]
    refine ⟨isHomogeneous_def.mpr fun i u hu ↦ ?_, fun i u hu v ↦ ?_⟩
    · rcases eq_zero_or_eq_one i with rfl | rfl
      · simp only [rat2Grading, ite_true, LinearMap.mem_ker, LinearMap.snd_apply] at hu
        simp [rat2Grading, h10, rat2OddShiftEnd, hu]
      · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        simp [rat2Grading, h11, rat2OddShiftEnd]
    · have hbr : ∀ a b : ℚ × ℚ, bracket rat2Grading a b = 0 := fun _ _ ↦ rfl
      simp [hbr]
  have hDskew : IsBilinSkewSuper rat2Grading rat2OddBilinForm 1 rat2OddShiftEnd := by
    rw [isBilinSkewSuper_iff]
    refine ⟨hDder.isHomogeneous, fun i u hu v ↦ ?_⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp only [rat2Grading, ite_true, LinearMap.mem_ker, LinearMap.snd_apply] at hu
      simp [rat2OddBilinForm, rat2OddShiftEnd, hu]
    · simp [rat2OddBilinForm, rat2OddShiftEnd]
  have hD2 : (2 : ℚ) • (rat2OddShiftEnd.comp rat2OddShiftEnd) = bracket rat2Grading (0, 0) := by
    refine LinearMap.ext fun u ↦ Prod.ext ?_ ?_
    · simp [rat2OddShiftEnd]; rfl
    · simp [rat2OddShiftEnd]; rfl
  have hDw : rat2OddShiftEnd (0, 0) = 0 := rfl
  refine ⟨rat2Grading, rat2Decomposition, rat2AbelianLie, rat2OddBilinForm, rat2OddShiftEnd,
    (0, 0), 1, rat2_isInvariantMetric, hDder, hDskew, by simp [rat2Grading], hD2, hDw,
    isDoubleExtContext_oddLine rat2Grading rat2_isInvariantMetric hDder hDskew
      (by simp [rat2Grading]) hD2 hDw 1, ?_, ?_⟩
  · exact isInvariantMetric_doubleExtBilinForm (oddLineGrading ℚ) rat2Grading
      (isDoubleExtContext_oddLine rat2Grading rat2_isInvariantMetric hDder hDskew
        (by simp [rat2Grading]) hD2 hDw 1)
      rat2_isInvariantMetric
  · refine ⟨(1, (0, 0)), (1, (0, 0)), fun h0 ↦ ?_⟩
    have hbr := oddDoubleExt_bracket_one_one rat2Grading rat2_isInvariantMetric hDder hDskew
      (by simp [rat2Grading]) hD2 hDw 1
    change (doubleExtLieSuperalgebra _ _ _ _).bracket (1, (0, 0)) (1, (0, 0)) = 0 at h0
    rw [hbr] at h0
    have hev := LinearMap.congr_fun
      (congrArg (fun z : ℚ × ((ℚ × ℚ) × Module.Dual ℚ ℚ) ↦ z.2.2) h0) 1
    norm_num at hev

end ErratumAndWitnesses

end Papers.arxiv_2411_08830

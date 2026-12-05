module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, Armando Reyes, "Smooth
   geometry of skew PBW extensions over commutative polynomial rings I", arXiv:2409.18947,
   https://arxiv.org/abs/2409.18947v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18947.ErrataOneVar
public import Papers.arxiv_2409_18947.TwoVarHighDim

/-!
# Formalization Notes Counterexamples: Higher-Dimensional Two-Variable Extensions (Section 4.2–4.3)

Formalizes compiling counterexamples for the higher-dimensional Section 4.2–4.3 errata of
`arXiv:2409.18947v1`:

1. **Printed `(4.59)`, `(4.62)`, and `(4.63)` errors (`L2060–2072`, `L2370–2381`)**:
   - `printedQ` and `IsTwoVarNPrintedConds`: verbatim printed conditions `(4.56)–(4.63)`
     including the lower-index convention `q_{k,s}^{(s)} = -c_{s,k}^{-1} q_{s,k}^{(s)}` (`s < k`)
     and the omitted index exclusions in `(4.59)` and `(4.62)`.
   - `twoVar3_printed_459_462_refutation`: explicit 3-step iterated Ore extension over `ℚ[t₁, t₂]`
     (`x₁ x₀ = 2 x₀ x₁ + x₀`, `x₂` central) satisfying `IsTwoVarSkewPBW`, `TwoVarNRepairedConds`,
     commuting automorphisms, differential smoothness, and printed `(4.63)`, while refuting
     printed `(4.59)` and `(4.62)`.
   - `Good4Lie` and `twoVar4_printed_463_refutation`: explicit 4D solvable Lie algebra over `ℚ`
     such that `ℚ[t₁, t₂] ⊗[ℚ] U(Good4Lie ℚ)` satisfies `IsTwoVarSkewPBW`, `TwoVarNRepairedConds`,
     commuting automorphisms, and printed `(4.56)–(4.62)`, while printed `(4.63)` evaluates to
     `2 ≠ 0` at `(i, j, s) = (0, 3, 1)`.
2. **Unconditioned Theorems 4.5 (`L2226`) and 4.7 (`L2523`)**:
   - `twoVar_diagonal_leibniz_obstruction` and `twoVar_twistedMultiDeriv_diagonal_obstruction`:
     any `(ν, id)`-twisted derivation `dx` with `dx(1) = 0` and `dx(x_r) = δ_{r,s}` forces
     `q_{i,j}^{(s)} = 0` whenever `i < j` and `s ≠ i, j`.
   - `Heis3Lie` and `twoVar3_heis3_diagonal_obstruction`: `ℚ[t₁, t₂] ⊗[ℚ] U(heis₃)` satisfies
     `IsTwoVarSkewPBW`, `TwoVarNRepairedConds`, `IsTwoVarNPrintedConds`, and commuting
     automorphisms, yet admits no diagonal `(ν, id)`-twisted derivation for `x₂`
     (`q_{0,1}^{(2)} = 1 ≠ 0`).
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus MvPolynomial SkewPBW TauCeti
open scoped TensorProduct

section Erratum5_Printed456_463

/-- Verbatim printed convention (`L2072`, `L2381`) for lower-index coefficients `q_{r,t}^{(p)}`:
`q_{r,t}^{(p)}` for `r < t`, `0` for `r = t`, and `-c_{t,r}⁻¹ q_{t,r}^{(p)}` for `t < r`. -/
def printedQ {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ)
    (qk : Fin n → Fin n → Fin n → k) (r t p : Fin n) : k :=
  if r < t then qk r t p else if r = t then 0 else -(((c t r)⁻¹ : kˣ) : k) * qk t r p

theorem printedQ_def {k : Type*} [Field k] {n : ℕ} (c : Fin n → Fin n → kˣ)
    (qk : Fin n → Fin n → Fin n → k) (r t p : Fin n) :
    printedQ c qk r t p =
      (if r < t then qk r t p else if r = t then 0 else -(((c t r)⁻¹ : kˣ) : k) * qk t r p) := by
  rfl

/-- Verbatim printed conditions `(4.56)–(4.63)` (`L2060–2072`, `L2370–2381`) in Propositions 4.4
and 4.6, retaining the omitted `s ≠ i, j` in `(4.59)`, the omitted `r ≠ s, i, j` in `(4.62)`, and
`q_{k,s}^{(s)}` (`k > s`) in `(4.63)`. -/
def IsTwoVarNPrintedConds {k : Type*} [Field k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (b : Fin n → Fin 2 → k) (p : Fin n → k) (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) : Prop :=
  (∀ (l : Fin 2) (s i : Fin n), b s l * ((a i l : k) - 1) = b i l * ((a s l : k) - 1)) ∧
  (∀ (l : Fin 2) (s i : Fin n), printedQ c qk s i s * ((a i l : k) - 1) = 0) ∧
  (∀ (l : Fin 2) (s i : Fin n),
    p i * ((spbwVarU c s i : k) - (a s l : k)) = b i l * printedQ c qk s i s) ∧
  (∀ i j s : Fin n, i < j →
    qk i j s * ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) = 0) ∧
  (∀ i j s : Fin n, i < j →
    printedQ c qk s j s * ((c i j : k) - 1) = qk i j i * ((spbwVarU c s j : k) - 1)) ∧
  (∀ i j s : Fin n, i < j →
    printedQ c qk s i s * ((c i j : k) - 1) = qk i j j * ((spbwVarU c s i : k) - 1)) ∧
  (∀ i j s r : Fin n, i < j →
    qk i j r * ((spbwVarU c s j : k) * (spbwVarU c s i : k) - (((spbwVarU c r s)⁻¹ : kˣ) : k)) =
      0) ∧
  (∀ i j s : Fin n, i < j →
    (∑ r : Fin n, if r < s then
        (((spbwVarU c r s)⁻¹ : kˣ) : k) * qk i j r * printedQ c qk r s s else 0) -
      (∑ r : Fin n, if s < r then qk i j r * printedQ c qk r s s else 0) +
      printedQ c qk s i s * printedQ c qk s j s * (1 - (c i j : k)) +
      ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * q0 i j = 0)

theorem isTwoVarNPrintedConds_def {k : Type*} [Field k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (b : Fin n → Fin 2 → k) (p : Fin n → k) (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    IsTwoVarNPrintedConds a b p c q0 qk =
      ((∀ (l : Fin 2) (s i : Fin n), b s l * ((a i l : k) - 1) = b i l * ((a s l : k) - 1)) ∧
      (∀ (l : Fin 2) (s i : Fin n), printedQ c qk s i s * ((a i l : k) - 1) = 0) ∧
      (∀ (l : Fin 2) (s i : Fin n),
        p i * ((spbwVarU c s i : k) - (a s l : k)) = b i l * printedQ c qk s i s) ∧
      (∀ i j s : Fin n, i < j →
        qk i j s * ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) = 0) ∧
      (∀ i j s : Fin n, i < j →
        printedQ c qk s j s * ((c i j : k) - 1) = qk i j i * ((spbwVarU c s j : k) - 1)) ∧
      (∀ i j s : Fin n, i < j →
        printedQ c qk s i s * ((c i j : k) - 1) = qk i j j * ((spbwVarU c s i : k) - 1)) ∧
      (∀ i j s r : Fin n, i < j →
        qk i j r *
          ((spbwVarU c s j : k) * (spbwVarU c s i : k) - (((spbwVarU c r s)⁻¹ : kˣ) : k)) = 0) ∧
      (∀ i j s : Fin n, i < j →
        (∑ r : Fin n, if r < s then
            (((spbwVarU c r s)⁻¹ : kˣ) : k) * qk i j r * printedQ c qk r s s else 0) -
          (∑ r : Fin n, if s < r then qk i j r * printedQ c qk r s s else 0) +
          printedQ c qk s i s * printedQ c qk s j s * (1 - (c i j : k)) +
          ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * q0 i j = 0)) := by
  rfl

theorem isTwoVarNPrintedConds_iff {k : Type*} [Field k] {n : ℕ} (a : Fin n → Fin 2 → kˣ)
    (b : Fin n → Fin 2 → k) (p : Fin n → k) (c : Fin n → Fin n → kˣ)
    (q0 : Fin n → Fin n → k) (qk : Fin n → Fin n → Fin n → k) :
    IsTwoVarNPrintedConds a b p c q0 qk ↔
      (∀ (l : Fin 2) (s i : Fin n), b s l * ((a i l : k) - 1) = b i l * ((a s l : k) - 1)) ∧
      (∀ (l : Fin 2) (s i : Fin n), printedQ c qk s i s * ((a i l : k) - 1) = 0) ∧
      (∀ (l : Fin 2) (s i : Fin n),
        p i * ((spbwVarU c s i : k) - (a s l : k)) = b i l * printedQ c qk s i s) ∧
      (∀ i j s : Fin n, i < j →
        qk i j s * ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) = 0) ∧
      (∀ i j s : Fin n, i < j →
        printedQ c qk s j s * ((c i j : k) - 1) = qk i j i * ((spbwVarU c s j : k) - 1)) ∧
      (∀ i j s : Fin n, i < j →
        printedQ c qk s i s * ((c i j : k) - 1) = qk i j j * ((spbwVarU c s i : k) - 1)) ∧
      (∀ i j s r : Fin n, i < j →
        qk i j r *
          ((spbwVarU c s j : k) * (spbwVarU c s i : k) - (((spbwVarU c r s)⁻¹ : kˣ) : k)) = 0) ∧
      (∀ i j s : Fin n, i < j →
        (∑ r : Fin n, if r < s then
            (((spbwVarU c r s)⁻¹ : kˣ) : k) * qk i j r * printedQ c qk r s s else 0) -
          (∑ r : Fin n, if s < r then qk i j r * printedQ c qk r s s else 0) +
          printedQ c qk s i s * printedQ c qk s j s * (1 - (c i j : k)) +
          ((spbwVarU c s j : k) * (spbwVarU c s i : k) - 1) * q0 i j = 0) := by
  exact Iff.rfl

/-- Bivariate polynomial ring `ℚ[t₁, t₂]`. -/
abbrev BasePoly2Q := MvPolynomial (Fin 2) ℚ

/-- First Ore extension step `ℚ[t₁, t₂][x₀]` over `ℚ[t₁, t₂]`. -/
abbrev OreStep1 :=
  OreExtension (AlgHom.id ℚ BasePoly2Q) (0 : SigmaDerivation (AlgHom.id ℚ BasePoly2Q))

/-- `ℚ`-algebra endomorphism of `OreStep1` fixing `ℚ[t₁, t₂]` and scaling `x₀ ↦ 2 x₀`. -/
noncomputable def oreStep1Scale : OreStep1 →ₐ[ℚ] OreStep1 :=
  OreExtension.liftAlgHom OreExtension.CAlgHom ((2 : ℚ) • OreExtension.X) fun f ↦ by
    simp only [OreExtension.CAlgHom_eq_C, smul_mul_assoc, OreExtension.X_mul_C,
      SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, AlgHom.id_apply, mul_smul_comm]

private lemma oreStep1Scale_C (f : BasePoly2Q) :
    oreStep1Scale (OreExtension.C f) = OreExtension.C f := by
  simp only [oreStep1Scale, OreExtension.liftAlgHom_C, OreExtension.CAlgHom_eq_C]

private lemma oreStep1Scale_X : oreStep1Scale OreExtension.X = (2 : ℚ) • OreExtension.X :=
  OreExtension.liftAlgHom_X _ _ _

private noncomputable def oreStep1ScaleInv : OreStep1 →ₐ[ℚ] OreStep1 :=
  OreExtension.liftAlgHom OreExtension.CAlgHom ((2⁻¹ : ℚ) • OreExtension.X) fun f ↦ by
    simp only [OreExtension.CAlgHom_eq_C, smul_mul_assoc, OreExtension.X_mul_C,
      SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, AlgHom.id_apply, mul_smul_comm]

private lemma oreStep1Scale_injective : Function.Injective oreStep1Scale := by
  have hcomp : oreStep1ScaleInv.comp oreStep1Scale = AlgHom.id ℚ OreStep1 := by
    apply OreExtension.algHom_ext
    · intro f
      simp only [AlgHom.comp_apply, oreStep1Scale_C, oreStep1ScaleInv, OreExtension.liftAlgHom_C,
        OreExtension.CAlgHom_eq_C, AlgHom.id_apply]
    · simp only [AlgHom.comp_apply, oreStep1Scale_X, map_smul, oreStep1ScaleInv,
        OreExtension.liftAlgHom_X, smul_smul, AlgHom.id_apply]
      norm_num
  exact Function.LeftInverse.injective (AlgHom.congr_fun hcomp)

/-- Inner `oreStep1Scale`-derivation `y ↦ oreStep1Scale y - y` on `OreStep1`. -/
noncomputable def oreStep1InnerDeriv : SigmaDerivation oreStep1Scale where
  toLinearMap := oreStep1Scale.toLinearMap - LinearMap.id
  leibniz' a b := by
    change oreStep1Scale (a * b) - a * b =
      oreStep1Scale a * (oreStep1Scale b - b) + (oreStep1Scale a - a) * b
    rw [map_mul, mul_sub, sub_mul]
    abel
  map_one' := by simp

private lemma oreStep1InnerDeriv_apply (y : OreStep1) :
    oreStep1InnerDeriv y = oreStep1Scale y - y := rfl

/-- Second Ore extension step `ℚ[t₁, t₂][x₀][x₁; oreStep1Scale, oreStep1InnerDeriv]`. -/
abbrev OreStep2 := OreExtension oreStep1Scale oreStep1InnerDeriv

/-- Third Ore extension step `OreStep2[x₂]` with central variable `x₂`. -/
abbrev OreStep3 :=
  OreExtension (AlgHom.id ℚ OreStep2) (0 : SigmaDerivation (AlgHom.id ℚ OreStep2))

private lemma mv2DiagAffineEquiv_id_symm (f : BasePoly2Q) :
    (mv2DiagAffineEquiv (1 : ℚˣ) 0 1 0).symm f = f := by
  refine (mv2DiagAffineEquiv (1 : ℚˣ) 0 1 0).symm_apply_eq.mpr ?_
  change f = (mv2DiagAffineEquiv (1 : ℚˣ) 0 1 0).toAlgHom f
  rw [mv2DiagAffineEquiv_toAlgHom]
  have hex : mv2DiagAffineEndo ((1 : ℚˣ) : ℚ) 0 ((1 : ℚˣ) : ℚ) 0 =
      AlgHom.id ℚ BasePoly2Q := by
    ext l; fin_cases l <;> simp
  exact (AlgHom.congr_fun hex f).symm

private noncomputable def oreStep3BaseHom : BasePoly2Q →ₐ[ℚ] OreStep3 :=
  (OreExtension.CAlgHom (σ := AlgHom.id ℚ OreStep2) (δ := 0)).comp
    ((OreExtension.CAlgHom (σ := oreStep1Scale) (δ := oreStep1InnerDeriv)).comp
      (OreExtension.CAlgHom (σ := AlgHom.id ℚ BasePoly2Q) (δ := 0)))

private lemma oreStep3BaseHom_apply (f : BasePoly2Q) :
    oreStep3BaseHom f = OreExtension.C (OreExtension.C (OreExtension.C f)) := by
  simp [oreStep3BaseHom, OreExtension.CAlgHom_eq_C]

private noncomputable def oreStep3Vars : Fin 3 → OreStep3 :=
  ![OreExtension.C (OreExtension.C OreExtension.X), OreExtension.C OreExtension.X, OreExtension.X]

private noncomputable def oreStep3U2 : ℚˣ := Units.mk0 2 (by norm_num)

private noncomputable def oreStep3C : Fin 3 → Fin 3 → ℚˣ :=
  fun i j ↦ if i = 0 ∧ j = 1 then oreStep3U2 else 1

private noncomputable def oreStep3Qk : Fin 3 → Fin 3 → Fin 3 → ℚ :=
  fun i j r ↦ if i = 0 ∧ j = 1 ∧ r = 0 then 1 else 0

private lemma oreStep3_isSkewPBW :
    IsSkewPBWExtension oreStep3BaseHom.toRingHom 3 oreStep3Vars := by
  let u2p : BasePoly2Qˣ :=
    ⟨MvPolynomial.C 2, MvPolynomial.C (2⁻¹ : ℚ),
      by rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one],
      by rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]⟩
  have h1 := oreExtension_isSkewPBWExtension (AlgHom.id ℚ BasePoly2Q) Function.injective_id 0
  have h2 := oreExtension_isSkewPBWExtension_step h1 oreStep1Scale oreStep1Scale_injective
    oreStep1InnerDeriv
    (fun f ↦ ⟨f, by simp [OreExtension.CAlgHom_eq_C, oreStep1Scale_C]⟩)
    (fun f ↦ ⟨0, by simp [OreExtension.CAlgHom_eq_C, oreStep1InnerDeriv_apply, oreStep1Scale_C]⟩)
    (fun _ ↦ ⟨u2p, 0, by
      rw [oreStep1Scale_X, OreExtension.CAlgHom_eq_C, OreExtension.CAlgHom_eq_C, map_zero,
        add_zero, Algebra.smul_def, OreExtension.algebraMap_apply, MvPolynomial.algebraMap_eq]⟩)
    (fun _ ↦ ⟨0, fun _ ↦ 1, by
      simp [oreStep1InnerDeriv_apply, oreStep1Scale_X, OreExtension.CAlgHom_eq_C, two_smul]⟩)
  have h3 := oreExtension_isSkewPBWExtension_step h2 (AlgHom.id ℚ OreStep2) Function.injective_id 0
    (fun f ↦ ⟨f, by simp [OreExtension.CAlgHom_eq_C]⟩)
    (fun _ ↦ ⟨0, by simp⟩)
    (fun _ ↦ ⟨1, 0, by simp⟩)
    (fun _ ↦ ⟨0, fun _ ↦ 0, by simp⟩)
  have hx : Fin.snoc (α := fun _ ↦ OreStep3)
      (fun i : Fin 2 ↦ OreExtension.C (Fin.snoc (α := fun _ ↦ OreStep2)
        (fun _ : Fin 1 ↦ OreExtension.C OreExtension.X) OreExtension.X i))
      OreExtension.X = oreStep3Vars := by
    ext i; fin_cases i <;> rfl
  exact hx ▸ h3

private lemma oreStep3_isTwoVarSkewPBW :
    IsTwoVarSkewPBW oreStep3_isSkewPBW 1 0 0 oreStep3C 0 oreStep3Qk := by
  refine isTwoVarSkewPBW_of_generators oreStep3_isSkewPBW 1 0 0 oreStep3C 0 oreStep3Qk
    (fun i l ↦ ?_) (fun i j hij ↦ ?_)
  · simp only [Pi.one_apply, Units.val_one, one_smul, Pi.zero_apply, zero_smul, add_zero, map_zero]
    rw [oreStep3BaseHom_apply]
    fin_cases i
    · change OreExtension.C (OreExtension.C OreExtension.X) *
          OreExtension.C (OreExtension.C (OreExtension.C (MvPolynomial.X l))) =
        OreExtension.C (OreExtension.C (OreExtension.C (MvPolynomial.X l))) *
          OreExtension.C (OreExtension.C OreExtension.X)
      simp only [← OreExtension.C_mul, OreExtension.X_mul_C, SigmaDerivation.coe_zero,
        Pi.zero_apply, map_zero, add_zero, AlgHom.id_apply]
    · change OreExtension.C OreExtension.X *
          OreExtension.C (OreExtension.C (OreExtension.C (MvPolynomial.X l))) =
        OreExtension.C (OreExtension.C (OreExtension.C (MvPolynomial.X l))) *
          OreExtension.C OreExtension.X
      rw [← OreExtension.C_mul, ← OreExtension.C_mul, OreExtension.X_mul_C]
      have hσ : oreStep1Scale (OreExtension.C (MvPolynomial.X l)) =
          OreExtension.C (MvPolynomial.X l) := oreStep1Scale_C _
      have hδ : oreStep1InnerDeriv (OreExtension.C (MvPolynomial.X l)) = 0 := by
        rw [oreStep1InnerDeriv_apply, hσ, sub_self]
      rw [hσ, hδ, map_zero, add_zero]
    · change OreExtension.X *
          OreExtension.C (OreExtension.C (OreExtension.C (MvPolynomial.X l))) =
        OreExtension.C (OreExtension.C (OreExtension.C (MvPolynomial.X l))) * OreExtension.X
      rw [OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
        AlgHom.id_apply]
  · have hij' : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change OreExtension.C OreExtension.X * OreExtension.C (OreExtension.C OreExtension.X) =
        (oreStep3C 0 1 : ℚ) • (OreExtension.C (OreExtension.C OreExtension.X) *
          OreExtension.C OreExtension.X) + algebraMap ℚ OreStep3 0 +
          ∑ r : Fin 3, oreStep3Qk 0 1 r • oreStep3Vars r
      have hc01 : (oreStep3C 0 1 : ℚ) = 2 := by simp [oreStep3C, oreStep3U2]
      have hsum : (∑ r : Fin 3, oreStep3Qk 0 1 r • oreStep3Vars r) = oreStep3Vars 0 := by
        simp [oreStep3Qk]
      have hsm : (2 : ℚ) • (OreExtension.C (OreExtension.C OreExtension.X) *
            OreExtension.C OreExtension.X : OreStep3) =
          OreExtension.C ((2 : ℚ) • (OreExtension.C OreExtension.X * OreExtension.X)) := by
        simp only [← OreExtension.CAlgHom_eq_C, map_smul, map_mul]
      rw [hc01, map_zero, add_zero, hsum, hsm, ← OreExtension.C_mul, OreExtension.X_mul_C,
        oreStep1Scale_X, show oreStep1InnerDeriv OreExtension.X = OreExtension.X from by
          simp [oreStep1InnerDeriv_apply, oreStep1Scale_X, two_smul],
        ← OreExtension.CAlgHom_eq_C (σ := AlgHom.id ℚ OreStep2), map_add, map_mul,
        OreExtension.CAlgHom_eq_C, OreExtension.CAlgHom_eq_C, OreExtension.CAlgHom_eq_C,
        map_smul, ← OreExtension.C_mul, smul_mul_assoc]
      rfl
    · change OreExtension.X * OreExtension.C (OreExtension.C OreExtension.X) =
        (oreStep3C 0 2 : ℚ) • (OreExtension.C (OreExtension.C OreExtension.X) * OreExtension.X) +
          algebraMap ℚ OreStep3 0 + ∑ r : Fin 3, oreStep3Qk 0 2 r • oreStep3Vars r
      have hc02 : (oreStep3C 0 2 : ℚ) = 1 := by simp [oreStep3C]
      have hsum : (∑ r : Fin 3, oreStep3Qk 0 2 r • oreStep3Vars r) = 0 := by
        simp [oreStep3Qk]
      rw [hc02, one_smul, map_zero, add_zero, hsum, add_zero, OreExtension.X_mul_C,
        SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, AlgHom.id_apply]
    · change OreExtension.X * OreExtension.C OreExtension.X =
        (oreStep3C 1 2 : ℚ) • (OreExtension.C OreExtension.X * OreExtension.X) +
          algebraMap ℚ OreStep3 0 + ∑ r : Fin 3, oreStep3Qk 1 2 r • oreStep3Vars r
      have hc12 : (oreStep3C 1 2 : ℚ) = 1 := by simp [oreStep3C]
      have hsum : (∑ r : Fin 3, oreStep3Qk 1 2 r • oreStep3Vars r) = 0 := by
        simp [oreStep3Qk]
      rw [hc12, one_smul, map_zero, add_zero, hsum, add_zero, OreExtension.X_mul_C,
        SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, AlgHom.id_apply]

private lemma oreStep3_repairedConds :
    TwoVarNRepairedConds (k := ℚ) 1 0 0 oreStep3C 0 oreStep3Qk := by
  have hu2 : (oreStep3U2 : ℚ) = 2 := by simp [oreStep3U2]
  have hu : ∀ s i : Fin 3, (spbwVarU oreStep3C s i : ℚ) =
      if s = 0 ∧ i = 1 then 2 else if s = 1 ∧ i = 0 then (2⁻¹ : ℚ) else 1 := fun s i ↦ by
    fin_cases s <;> fin_cases i <;>
      simp [spbwVarU_self, spbwVarU_of_lt, spbwVarU_of_gt, oreStep3C, hu2]
  have hw : ∀ s i : Fin 3, spbwVarW oreStep3C oreStep3Qk s i =
      if s = 0 ∧ i = 1 then 1 else 0 := fun s i ↦ by
    fin_cases s <;> fin_cases i <;>
      simp [spbwVarW_self, spbwVarW_of_lt, spbwVarW_of_gt, oreStep3Qk, oreStep3C, hu2]
  have hqk_diag : ∀ i j : Fin 3, oreStep3Qk i j j = 0 := fun i j ↦ by
    by_cases hj : j = 0 <;> simp [oreStep3Qk, hj]
  rw [twoVarNRepairedConds_iff]
  refine ⟨fun _ _ _ _ ↦ by simp, fun _ s i _ ↦ by simp, fun _ s i _ ↦ by simp, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro i j s _ hsi _
    have hq : oreStep3Qk i j s = 0 := by
      simp only [oreStep3Qk, ite_eq_right_iff, and_imp]
      rintro rfl _ rfl
      exact (hsi rfl).elim
    rw [hq, mul_zero]
  · intro i j s hij
    simp only [hw, hu]
    fin_cases i <;> fin_cases j <;> fin_cases s <;>
      first | exact absurd hij (by decide) | norm_num [oreStep3C, oreStep3U2, oreStep3Qk, hu2]
  · intro i j s hij
    rw [hqk_diag, zero_mul, hw]
    fin_cases i <;> fin_cases j <;> fin_cases s <;>
      first | exact absurd hij (by decide) | norm_num [oreStep3C, oreStep3U2, hu2]
  · intro i j s r _ _ hri _
    have hq : oreStep3Qk i j r = 0 := by
      simp only [oreStep3Qk, ite_eq_right_iff, and_imp]
      rintro rfl _ rfl
      exact (hri rfl).elim
    rw [hq, mul_zero]
  · intro i j s hij
    have hprod : ∀ r : Fin 3, oreStep3Qk i j r * spbwVarW oreStep3C oreStep3Qk s r = 0 := fun r ↦ by
      rw [hw]
      by_cases hr : r = 0 <;> simp [oreStep3Qk, hr]
    have h1 : (∑ r : Fin 3,
        if r < s then -oreStep3Qk i j r * spbwVarW oreStep3C oreStep3Qk s r else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        split_ifs
        · rw [neg_mul, hprod r, neg_zero]
        · rfl
    have h2 : (∑ r : Fin 3,
        if s < r then oreStep3Qk i j r * spbwVarW oreStep3C oreStep3Qk s r else 0) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        split_ifs
        · exact hprod r
        · rfl
    have h3 : spbwVarW oreStep3C oreStep3Qk s i * spbwVarW oreStep3C oreStep3Qk s j = 0 := by
      rw [hw, hw]
      by_cases hi : i = 1
      · have hj : j ≠ 1 := hi ▸ hij.ne'
        simp [hj]
      · simp [hi]
    rw [h1, h2, h3]
    simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, sub_self]

/-- Counterexample to verbatim printed `(4.59)` and `(4.62)` (`L2064, L2067, L2374, L2377`):
explicit 3-step iterated Ore extension over `ℚ[t₁, t₂]` with `x₁ x₀ = 2 x₀ x₁ + x₀` and `x₂`
central. It satisfies `IsTwoVarSkewPBW`, `TwoVarNRepairedConds`, commuting automorphisms,
differential smoothness, and printed `(4.63)`, while refuting printed `(4.59)` at `(0, 1, 0)`
and printed `(4.62)` at `(0, 1, 0, 0)`. -/
theorem twoVar3_printed_459_462_refutation :
    let ι2 : BasePoly2Q →ₐ[ℚ] OreStep2 :=
      (OreExtension.CAlgHom (σ := oreStep1Scale) (δ := oreStep1InnerDeriv)).comp
        (OreExtension.CAlgHom (σ := AlgHom.id ℚ BasePoly2Q) (δ := 0))
    let ι : BasePoly2Q →ₐ[ℚ] OreStep3 :=
      (OreExtension.CAlgHom (σ := AlgHom.id ℚ OreStep2) (δ := 0)).comp ι2
    let x : Fin 3 → OreStep3 := ![OreExtension.C (OreExtension.C OreExtension.X),
      OreExtension.C OreExtension.X, OreExtension.X]
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    let c : Fin 3 → Fin 3 → ℚˣ := fun i j ↦ if i = 0 ∧ j = 1 then u2 else 1
    let qk : Fin 3 → Fin 3 → Fin 3 → ℚ := fun i j r ↦ if i = 0 ∧ j = 1 ∧ r = 0 then 1 else 0
    ∃ (h : IsSkewPBWExtension ι.toRingHom 3 x) (_hs : IsTwoVarSkewPBW h 1 0 0 c 0 qk),
      TwoVarNRepairedConds (k := ℚ) 1 0 0 c 0 qk ∧
      (∃ (νt : Fin 2 → (OreStep3 ≃ₐ[ℚ] OreStep3)) (νx : Fin 3 → (OreStep3 ≃ₐ[ℚ] OreStep3)),
        (∀ (l : Fin 2) (f : BasePoly2Q), νt l (ι f) = ι f) ∧
        (∀ (l : Fin 2) (i : Fin 3), νt l (x i) = x i) ∧
        (∀ (s : Fin 3) (f : BasePoly2Q), νx s (ι f) = ι f) ∧
        (∀ s : Fin 3, νx s (x s) = x s) ∧
        (∀ s j : Fin 3, s < j →
          νx s (x j) = (c s j : ℚ) • x j + algebraMap ℚ OreStep3 (qk s j s)) ∧
        (∀ s i : Fin 3, i < s →
          νx s (x i) = ((c i s)⁻¹ : ℚˣ) • x i +
            algebraMap ℚ OreStep3 (-(((c i s)⁻¹ : ℚˣ) : ℚ) * qk i s s)) ∧
        (∀ l l' : Fin 2, ∀ y : OreStep3, νt l (νt l' y) = νt l' (νt l y)) ∧
        (∀ (l : Fin 2) (s : Fin 3) (y : OreStep3), νt l (νx s y) = νx s (νt l y)) ∧
        (∀ (r s : Fin 3) (y : OreStep3), νx r (νx s y) = νx s (νx r y))) ∧
      IsDifferentiallySmooth ℚ OreStep3 ∧
      qk 0 1 0 * ((spbwVarU c 0 1 : ℚ) * (spbwVarU c 0 0 : ℚ) - 1) ≠ 0 ∧
      qk 0 1 0 *
        ((spbwVarU c 0 1 : ℚ) * (spbwVarU c 0 0 : ℚ) - (((spbwVarU c 0 0)⁻¹ : ℚˣ) : ℚ)) ≠ 0 ∧
      ¬ IsTwoVarNPrintedConds (k := ℚ) 1 0 0 c 0 qk := by
  dsimp only
  change ∃ (h : IsSkewPBWExtension oreStep3BaseHom.toRingHom 3 oreStep3Vars)
      (_hs : IsTwoVarSkewPBW h 1 0 0 oreStep3C 0 oreStep3Qk),
    TwoVarNRepairedConds (k := ℚ) 1 0 0 oreStep3C 0 oreStep3Qk ∧
    (∃ (νt : Fin 2 → (OreStep3 ≃ₐ[ℚ] OreStep3)) (νx : Fin 3 → (OreStep3 ≃ₐ[ℚ] OreStep3)),
      (∀ (l : Fin 2) (f : BasePoly2Q), νt l (oreStep3BaseHom f) = oreStep3BaseHom f) ∧
      (∀ (l : Fin 2) (i : Fin 3), νt l (oreStep3Vars i) = oreStep3Vars i) ∧
      (∀ (s : Fin 3) (f : BasePoly2Q), νx s (oreStep3BaseHom f) = oreStep3BaseHom f) ∧
      (∀ s : Fin 3, νx s (oreStep3Vars s) = oreStep3Vars s) ∧
      (∀ s j : Fin 3, s < j →
        νx s (oreStep3Vars j) =
          (oreStep3C s j : ℚ) • oreStep3Vars j + algebraMap ℚ OreStep3 (oreStep3Qk s j s)) ∧
      (∀ s i : Fin 3, i < s →
        νx s (oreStep3Vars i) = ((oreStep3C i s)⁻¹ : ℚˣ) • oreStep3Vars i +
          algebraMap ℚ OreStep3 (-(((oreStep3C i s)⁻¹ : ℚˣ) : ℚ) * oreStep3Qk i s s)) ∧
      (∀ l l' : Fin 2, ∀ y : OreStep3, νt l (νt l' y) = νt l' (νt l y)) ∧
      (∀ (l : Fin 2) (s : Fin 3) (y : OreStep3), νt l (νx s y) = νx s (νt l y)) ∧
      (∀ (r s : Fin 3) (y : OreStep3), νx r (νx s y) = νx s (νx r y))) ∧
    IsDifferentiallySmooth ℚ OreStep3 ∧
    oreStep3Qk 0 1 0 *
      ((spbwVarU oreStep3C 0 1 : ℚ) * (spbwVarU oreStep3C 0 0 : ℚ) - 1) ≠ 0 ∧
    oreStep3Qk 0 1 0 *
      ((spbwVarU oreStep3C 0 1 : ℚ) * (spbwVarU oreStep3C 0 0 : ℚ) -
        (((spbwVarU oreStep3C 0 0)⁻¹ : ℚˣ) : ℚ)) ≠ 0 ∧
    ¬ IsTwoVarNPrintedConds (k := ℚ) 1 0 0 oreStep3C 0 oreStep3Qk
  have hs := oreStep3_isTwoVarSkewPBW
  have hrep := oreStep3_repairedConds
  obtain ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self, hνx_lt, hνx_gt, htt, htx, hxx⟩ :=
    twoVar3_auto_and_comm hs hrep
  have hsm : IsDifferentiallySmooth ℚ OreStep3 :=
    twoVar3_isDifferentiallySmooth hs hrep fun i j s hij hsi hsj ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases s <;> simp [oreStep3Qk] at hij hsi hsj ⊢
  have hu2 : (oreStep3U2 : ℚ) = 2 := by simp [oreStep3U2]
  have h459 : oreStep3Qk 0 1 0 *
      ((spbwVarU oreStep3C 0 1 : ℚ) * (spbwVarU oreStep3C 0 0 : ℚ) - 1) ≠ 0 := by
    rw [spbwVarU_self, spbwVarU_of_lt (by decide : (0 : Fin 3) < 1)]
    norm_num [oreStep3Qk, oreStep3C, hu2]
  have h462 : oreStep3Qk 0 1 0 *
      ((spbwVarU oreStep3C 0 1 : ℚ) * (spbwVarU oreStep3C 0 0 : ℚ) -
        (((spbwVarU oreStep3C 0 0)⁻¹ : ℚˣ) : ℚ)) ≠ 0 := by
    rw [spbwVarU_self, spbwVarU_of_lt (by decide : (0 : Fin 3) < 1)]
    norm_num [oreStep3Qk, oreStep3C, hu2]
  refine ⟨oreStep3_isSkewPBW, hs, hrep, ⟨νt, νx, hνt_C,
    fun l i ↦ by
      rw [hνt_x l i]
      simp only [Pi.one_apply, Units.val_one, one_smul],
    fun s f ↦ (hνx_C s f).trans
      (congrArg (fun g ↦ oreStep3BaseHom g) (mv2DiagAffineEquiv_id_symm f)),
    hνx_self, hνx_lt, hνx_gt, htt, htx, hxx⟩, hsm, h459, h462, ?_⟩
  intro hprt
  exact h459 ((isTwoVarNPrintedConds_iff 1 0 0 oreStep3C 0 oreStep3Qk).mp hprt |>.2.2.2.1 0 1 0
    (by decide))

/-- Four-dimensional solvable Lie algebra over `k` with nonzero brackets `[e₁, e₀] = e₁`,
`[e₂, e₁] = e₁`, `[e₃, e₀] = e₀ + e₂`, `[e₃, e₂] = -(e₀ + e₂)`. -/
@[ext] structure Good4Lie (k : Type*) where
  /-- Coordinate of `e₀`. -/
  x0 : k
  /-- Coordinate of `e₁`. -/
  x1 : k
  /-- Coordinate of `e₂`. -/
  x2 : k
  /-- Coordinate of `e₃`. -/
  x3 : k

section
variable {k : Type*} [CommRing k]

instance instAddCommGroupGood4Lie : AddCommGroup (Good4Lie k) where
  zero := ⟨0, 0, 0, 0⟩
  add a b := ⟨a.1 + b.1, a.2 + b.2, a.3 + b.3, a.4 + b.4⟩
  neg a := ⟨-a.1, -a.2, -a.3, -a.4⟩
  sub a b := ⟨a.1 - b.1, a.2 - b.2, a.3 - b.3, a.4 - b.4⟩
  nsmul n a := ⟨n • a.1, n • a.2, n • a.3, n • a.4⟩
  zsmul n a := ⟨n • a.1, n • a.2, n • a.3, n • a.4⟩
  add_assoc _ _ _ := Good4Lie.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _)
  zero_add _ := Good4Lie.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := Good4Lie.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := Good4Lie.ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := Good4Lie.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _)
  sub_eq_add_neg _ _ := Good4Lie.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := Good4Lie.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Good4Lie.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
    (succ_nsmul _ _)
  zsmul_zero' _ := Good4Lie.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := Good4Lie.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Good4Lie.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)

instance instModuleGood4Lie : Module k (Good4Lie k) where
  smul c a := ⟨c * a.1, c * a.2, c * a.3, c * a.4⟩
  one_smul _ := Good4Lie.ext (one_mul _) (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := Good4Lie.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
    (mul_assoc _ _ _)
  smul_zero _ := Good4Lie.ext (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := Good4Lie.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := Good4Lie.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := Good4Lie.ext (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)

@[simp] private lemma g4_zero_x0 : (0 : Good4Lie k).x0 = 0 := by rfl
@[simp] private lemma g4_zero_x1 : (0 : Good4Lie k).x1 = 0 := by rfl
@[simp] private lemma g4_zero_x2 : (0 : Good4Lie k).x2 = 0 := by rfl
@[simp] private lemma g4_zero_x3 : (0 : Good4Lie k).x3 = 0 := by rfl
@[simp] private lemma g4_add_x0 (a b : Good4Lie k) : (a + b).x0 = a.x0 + b.x0 := by rfl
@[simp] private lemma g4_add_x1 (a b : Good4Lie k) : (a + b).x1 = a.x1 + b.x1 := by rfl
@[simp] private lemma g4_add_x2 (a b : Good4Lie k) : (a + b).x2 = a.x2 + b.x2 := by rfl
@[simp] private lemma g4_add_x3 (a b : Good4Lie k) : (a + b).x3 = a.x3 + b.x3 := by rfl
@[simp] private lemma g4_neg_x0 (a : Good4Lie k) : (-a).x0 = -a.x0 := by rfl
@[simp] private lemma g4_neg_x1 (a : Good4Lie k) : (-a).x1 = -a.x1 := by rfl
@[simp] private lemma g4_neg_x2 (a : Good4Lie k) : (-a).x2 = -a.x2 := by rfl
@[simp] private lemma g4_neg_x3 (a : Good4Lie k) : (-a).x3 = -a.x3 := by rfl
@[simp] private lemma g4_smul_x0 (c : k) (a : Good4Lie k) : (c • a).x0 = c * a.x0 := by rfl
@[simp] private lemma g4_smul_x1 (c : k) (a : Good4Lie k) : (c • a).x1 = c * a.x1 := by rfl
@[simp] private lemma g4_smul_x2 (c : k) (a : Good4Lie k) : (c • a).x2 = c * a.x2 := by rfl
@[simp] private lemma g4_smul_x3 (c : k) (a : Good4Lie k) : (c • a).x3 = c * a.x3 := by rfl

instance instLieRingGood4Lie : LieRing (Good4Lie k) where
  bracket a b :=
    let da := a.x0 - a.x2
    let db := b.x0 - b.x2
    ⟨a.x3 * db - da * b.x3, a.x1 * db - da * b.x1, a.x3 * db - da * b.x3, 0⟩
  add_lie _ _ _ := Good4Lie.ext
    (by change (_ + _) * _ - ((_ + _) - (_ + _)) * _ = _; simp; ring)
    (by change (_ + _) * _ - ((_ + _) - (_ + _)) * _ = _; simp; ring)
    (by change (_ + _) * _ - ((_ + _) - (_ + _)) * _ = _; simp; ring)
    (by simp)
  lie_add _ _ _ := Good4Lie.ext
    (by change _ * ((_ + _) - (_ + _)) - _ * (_ + _) = _; simp; ring)
    (by change _ * ((_ + _) - (_ + _)) - _ * (_ + _) = _; simp; ring)
    (by change _ * ((_ + _) - (_ + _)) - _ * (_ + _) = _; simp; ring)
    (by simp)
  lie_self _ := Good4Lie.ext
    (by change _ * _ - _ * _ = _; simp; ring)
    (by change _ * _ - _ * _ = _; simp; ring)
    (by change _ * _ - _ * _ = _; simp; ring)
    (by simp)
  leibniz_lie _ _ _ := Good4Lie.ext
    (by change _ * _ - _ * _ = _; simp)
    (by change _ * _ - _ * _ = _; simp; ring)
    (by change _ * _ - _ * _ = _; simp)
    (by simp)

instance instLieAlgebraGood4Lie : LieAlgebra k (Good4Lie k) where
  lie_smul _ _ _ := Good4Lie.ext
    (by dsimp [Bracket.bracket]; simp; ring)
    (by dsimp [Bracket.bracket]; simp; ring)
    (by dsimp [Bracket.bracket]; simp; ring)
    (by simp [Bracket.bracket])

end

/-- Ordered `k`-basis `![e₀, e₁, e₂, e₃]` of `Good4Lie k`. -/
noncomputable def good4Basis (k : Type*) [CommRing k] : Module.Basis (Fin 4) k (Good4Lie k) :=
  Module.Basis.ofEquivFun
    { toFun := fun a i ↦ ![a.x0, a.x1, a.x2, a.x3] i
      invFun := fun f ↦ ⟨f 0, f 1, f 2, f 3⟩
      left_inv := fun _ ↦ Good4Lie.ext rfl rfl rfl rfl
      right_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp }

private lemma good4Basis_val {k : Type*} [CommRing k] (i : Fin 4) :
    good4Basis k i =
      if i = 0 then ⟨1, 0, 0, 0⟩ else if i = 1 then ⟨0, 1, 0, 0⟩ else
        if i = 2 then ⟨0, 0, 1, 0⟩ else ⟨0, 0, 0, 1⟩ := by
  ext <;> fin_cases i <;> simp [good4Basis]

/-- Structure constants `q_{i,j}^{(r)}` of `Good4Lie ℚ` used in `twoVar4_printed_463_refutation`. -/
noncomputable def good4Q (i j r : Fin 4) : ℚ :=
  if i = 0 ∧ j = 1 ∧ r = 1 then 1
  else if i = 1 ∧ j = 2 ∧ r = 1 then 1
  else if i = 0 ∧ j = 3 ∧ (r = 0 ∨ r = 2) then 1
  else if i = 2 ∧ j = 3 ∧ (r = 0 ∨ r = 2) then -1
  else 0

/-- Counterexample to verbatim printed `(4.63)` (`L2068`, `L2378`):
`ℚ[t₁, t₂] ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (Good4Lie ℚ)` (`n = 4`) satisfies `IsTwoVarSkewPBW`,
`TwoVarNRepairedConds`, commuting automorphisms `ν_t, ν_{x_s}`, and all of printed `(4.56)–(4.62)`,
yet printed `(4.63)` fails at `(i, j, s) = (0, 3, 1)` where the LHS evaluates to `2 ≠ 0`. -/
theorem twoVar4_printed_463_refutation :
    let A := BasePoly2Q ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (Good4Lie ℚ)
    let ι : BasePoly2Q →ₐ[ℚ] A := Algebra.TensorProduct.includeLeft
    let x : Fin 4 → A := fun i ↦ (1 : BasePoly2Q) ⊗ₜ[ℚ]
      UniversalEnvelopingAlgebra.ι ℚ (good4Basis ℚ i)
    let h := tensor_uea_isSkewPBW (R := BasePoly2Q) (good4Basis ℚ)
    ∃ (_hs : IsTwoVarSkewPBW h 1 0 0 1 0 good4Q),
      TwoVarNRepairedConds (k := ℚ) 1 0 0 1 0 good4Q ∧
      (∃ (νt : Fin 2 → (A ≃ₐ[ℚ] A)) (νx : Fin 4 → (A ≃ₐ[ℚ] A)),
        (∀ (l : Fin 2) (f : BasePoly2Q), νt l (ι f) = ι f) ∧
        (∀ (l : Fin 2) (i : Fin 4), νt l (x i) = x i) ∧
        (∀ (s : Fin 4) (f : BasePoly2Q), νx s (ι f) = ι f) ∧
        (∀ s : Fin 4, νx s (x s) = x s) ∧
        (∀ s j : Fin 4, s < j → νx s (x j) = x j + algebraMap ℚ A (good4Q s j s)) ∧
        (∀ s i : Fin 4, i < s → νx s (x i) = x i + algebraMap ℚ A (-good4Q i s s)) ∧
        (∀ l l' : Fin 2, ∀ y : A, νt l (νt l' y) = νt l' (νt l y)) ∧
        (∀ (l : Fin 2) (s : Fin 4) (y : A), νt l (νx s y) = νx s (νt l y)) ∧
        (∀ (r s : Fin 4) (y : A), νx r (νx s y) = νx s (νx r y))) ∧
      ((∀ (_l : Fin 2) (_s _i : Fin 4), (0 : ℚ) * ((1 : ℚ) - 1) = 0 * ((1 : ℚ) - 1)) ∧
       (∀ (_l : Fin 2) (s i : Fin 4), printedQ (k := ℚ) 1 good4Q s i s * ((1 : ℚ) - 1) = 0) ∧
       (∀ (_l : Fin 2) (s i : Fin 4),
         (0 : ℚ) * ((spbwVarU (k := ℚ) 1 s i : ℚ) - 1) = 0 * printedQ (k := ℚ) 1 good4Q s i s) ∧
       (∀ i j s : Fin 4, i < j →
         good4Q i j s * ((spbwVarU (k := ℚ) 1 s j : ℚ) * (spbwVarU (k := ℚ) 1 s i : ℚ) - 1) = 0) ∧
       (∀ i j s : Fin 4, i < j →
         printedQ (k := ℚ) 1 good4Q s j s * ((1 : ℚ) - 1) =
           good4Q i j i * ((spbwVarU (k := ℚ) 1 s j : ℚ) - 1)) ∧
       (∀ i j s : Fin 4, i < j →
         printedQ (k := ℚ) 1 good4Q s i s * ((1 : ℚ) - 1) =
           good4Q i j j * ((spbwVarU (k := ℚ) 1 s i : ℚ) - 1)) ∧
       (∀ i j s r : Fin 4, i < j →
         good4Q i j r * ((spbwVarU (k := ℚ) 1 s j : ℚ) * (spbwVarU (k := ℚ) 1 s i : ℚ) -
           (((spbwVarU (k := ℚ) 1 r s)⁻¹ : ℚˣ) : ℚ)) = 0)) ∧
      ((∑ r : Fin 4, if r < 1 then
          (((spbwVarU (k := ℚ) 1 r 1)⁻¹ : ℚˣ) : ℚ) * good4Q 0 3 r *
            printedQ (k := ℚ) 1 good4Q r 1 1 else 0) -
        (∑ r : Fin 4, if 1 < r then good4Q 0 3 r * printedQ (k := ℚ) 1 good4Q r 1 1 else 0) +
        printedQ (k := ℚ) 1 good4Q 1 0 1 * printedQ (k := ℚ) 1 good4Q 1 3 1 * (1 - 1) +
        ((spbwVarU (k := ℚ) (n := 4) 1 1 3 : ℚ) *
          (spbwVarU (k := ℚ) (n := 4) 1 1 0 : ℚ) - 1) * 0 ≠ 0) ∧
      ¬ IsTwoVarNPrintedConds (k := ℚ) 1 0 0 1 0 good4Q := by
  dsimp only
  let A := BasePoly2Q ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (Good4Lie ℚ)
  let ι : BasePoly2Q →ₐ[ℚ] A := Algebra.TensorProduct.includeLeft
  let x : Fin 4 → A := fun i ↦ (1 : BasePoly2Q) ⊗ₜ[ℚ]
    UniversalEnvelopingAlgebra.ι ℚ (good4Basis ℚ i)
  let h := tensor_uea_isSkewPBW (R := BasePoly2Q) (good4Basis ℚ)
  have hs : IsTwoVarSkewPBW h 1 0 0 1 0 good4Q :=
    isTwoVarSkewPBW_of_generators h 1 0 0 1 0 good4Q
      (fun i l ↦ by
        simp only [Pi.one_apply, Units.val_one, one_smul, Pi.zero_apply, zero_smul, add_zero,
          map_zero]
        change x i * (MvPolynomial.X l ⊗ₜ[ℚ] 1) = (MvPolynomial.X l ⊗ₜ[ℚ] 1) * x i
        dsimp only [x]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, mul_one, one_mul])
      (fun i j hij ↦ by
        have hlie := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
          (RingHom.id (UniversalEnvelopingAlgebra ℚ (Good4Lie ℚ)))
          (good4Basis ℚ j) (good4Basis ℚ i)
        simp only [RingHom.id_apply] at hlie
        have hbr : UniversalEnvelopingAlgebra.ι ℚ ⁅good4Basis ℚ j, good4Basis ℚ i⁆ =
            ∑ r : Fin 4, good4Q i j r • UniversalEnvelopingAlgebra.ι ℚ (good4Basis ℚ r) := by
          fin_cases i <;> fin_cases j <;> simp at hij
          · have hb : ⁅good4Basis ℚ 1, good4Basis ℚ 0⁆ = good4Basis ℚ 1 := by
              ext <;> simp [good4Basis_val, Bracket.bracket]
            erw [hb]
            simp [good4Q]
          · have hb : ⁅good4Basis ℚ 2, good4Basis ℚ 0⁆ = 0 := by
              ext <;> simp [good4Basis_val, Bracket.bracket]
            erw [hb]
            rw [map_zero]
            simp [good4Q]
          · have hb : ⁅good4Basis ℚ 3, good4Basis ℚ 0⁆ = good4Basis ℚ 0 + good4Basis ℚ 2 := by
              ext <;> simp [good4Basis_val, Bracket.bracket]
            erw [hb]
            rw [map_add]
            simp [Fin.sum_univ_four, good4Q]
          · have hb : ⁅good4Basis ℚ 2, good4Basis ℚ 1⁆ = good4Basis ℚ 1 := by
              ext <;> simp [good4Basis_val, Bracket.bracket]
            erw [hb]
            simp [good4Q]
          · have hb : ⁅good4Basis ℚ 3, good4Basis ℚ 1⁆ = 0 := by
              ext <;> simp [good4Basis_val, Bracket.bracket]
            erw [hb]
            rw [map_zero]
            simp [good4Q]
          · have hb : ⁅good4Basis ℚ 3, good4Basis ℚ 2⁆ = -(good4Basis ℚ 0 + good4Basis ℚ 2) := by
              ext <;> simp [good4Basis_val, Bracket.bracket]
            erw [hb]
            rw [map_neg, map_add, add_comm (UniversalEnvelopingAlgebra.ι ℚ (good4Basis ℚ 0))]
            simp [Fin.sum_univ_four, good4Q, neg_smul]
        have hrel : UniversalEnvelopingAlgebra.ι ℚ (good4Basis ℚ j) *
              UniversalEnvelopingAlgebra.ι ℚ (good4Basis ℚ i) =
            UniversalEnvelopingAlgebra.ι ℚ (good4Basis ℚ i) *
              UniversalEnvelopingAlgebra.ι ℚ (good4Basis ℚ j) +
              ∑ r : Fin 4, good4Q i j r • UniversalEnvelopingAlgebra.ι ℚ (good4Basis ℚ r) :=
          sub_eq_iff_eq_add'.mp (hlie.trans hbr)
        change x j * x i = ((1 : ℚˣ) : ℚ) • (x i * x j) + algebraMap ℚ A 0 +
          ∑ r : Fin 4, good4Q i j r • x r
        rw [Units.val_one, one_smul, map_zero, add_zero]
        dsimp only [x]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hrel,
          TensorProduct.tmul_add, TensorProduct.tmul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [TensorProduct.tmul_smul])
  have hu1 : ∀ s i : Fin 4, (spbwVarU (k := ℚ) 1 s i : ℚ) = 1 := fun s i ↦ by
    fin_cases s <;> fin_cases i <;> simp [spbwVarU_self, spbwVarU_of_lt, spbwVarU_of_gt]
  have hrep : TwoVarNRepairedConds (k := ℚ) 1 0 0 1 0 good4Q := by
    rw [twoVarNRepairedConds_iff]
    refine ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
      fun _ s i _ ↦ by simp [hu1], fun i j s _ _ _ ↦ by simp [hu1],
      fun i j s _ ↦ by simp [hu1], fun i j s _ ↦ by simp [hu1],
      fun i j s r _ _ _ _ ↦ by simp [hu1],
      fun i j s hij ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases s <;>
          simp [Fin.sum_univ_four, spbwVarW_self, spbwVarW_of_lt, spbwVarW_of_gt,
            hu1, good4Q] at hij ⊢⟩
  obtain ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self, hνx_lt, hνx_gt, htt, htx, hxx⟩ :=
    twoVarN_auto_and_comm hs hrep
  have h56_62 :
      (∀ (l : Fin 2) (s i : Fin 4), (0 : ℚ) * ((1 : ℚ) - 1) = 0 * ((1 : ℚ) - 1)) ∧
      (∀ (l : Fin 2) (s i : Fin 4), printedQ (k := ℚ) 1 good4Q s i s * ((1 : ℚ) - 1) = 0) ∧
      (∀ (l : Fin 2) (s i : Fin 4),
        (0 : ℚ) * ((spbwVarU (k := ℚ) 1 s i : ℚ) - 1) = 0 * printedQ (k := ℚ) 1 good4Q s i s) ∧
      (∀ i j s : Fin 4, i < j →
        good4Q i j s * ((spbwVarU (k := ℚ) 1 s j : ℚ) * (spbwVarU (k := ℚ) 1 s i : ℚ) - 1) = 0) ∧
      (∀ i j s : Fin 4, i < j →
        printedQ (k := ℚ) 1 good4Q s j s * ((1 : ℚ) - 1) =
          good4Q i j i * ((spbwVarU (k := ℚ) 1 s j : ℚ) - 1)) ∧
      (∀ i j s : Fin 4, i < j →
        printedQ (k := ℚ) 1 good4Q s i s * ((1 : ℚ) - 1) =
          good4Q i j j * ((spbwVarU (k := ℚ) 1 s i : ℚ) - 1)) ∧
      (∀ i j s r : Fin 4, i < j →
        good4Q i j r * ((spbwVarU (k := ℚ) 1 s j : ℚ) * (spbwVarU (k := ℚ) 1 s i : ℚ) -
          (((spbwVarU (k := ℚ) 1 r s)⁻¹ : ℚˣ) : ℚ)) = 0) :=
    ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
     fun _ s i ↦ by simp [hu1], fun _ _ s _ ↦ by simp [hu1],
     fun _ j s _ ↦ by simp [hu1], fun i _ s _ ↦ by simp [hu1],
     fun i j s r _ ↦ by simp [hu1]⟩
  have h463_ne :
      (∑ r : Fin 4, if r < 1 then
          (((spbwVarU (k := ℚ) 1 r 1)⁻¹ : ℚˣ) : ℚ) * good4Q 0 3 r *
            printedQ (k := ℚ) 1 good4Q r 1 1 else 0) -
        (∑ r : Fin 4, if 1 < r then good4Q 0 3 r * printedQ (k := ℚ) 1 good4Q r 1 1 else 0) +
        printedQ (k := ℚ) 1 good4Q 1 0 1 * printedQ (k := ℚ) 1 good4Q 1 3 1 * (1 - 1) +
        ((spbwVarU (k := ℚ) (n := 4) 1 1 3 : ℚ) *
          (spbwVarU (k := ℚ) (n := 4) 1 1 0 : ℚ) - 1) * 0 ≠ 0 := by
    simp [Fin.sum_univ_four, printedQ, hu1, good4Q]
  refine ⟨hs, hrep, ⟨νt, νx, hνt_C,
    fun l i ↦ by rw [hνt_x l i]; simp only [Pi.one_apply, Units.val_one, one_smul],
    fun s f ↦ (hνx_C s f).trans (congrArg (fun g ↦ ι g) (mv2DiagAffineEquiv_id_symm f)),
    hνx_self,
    fun s j hsj ↦ by rw [hνx_lt s j hsj]; simp only [Pi.one_apply, Units.val_one, one_smul],
    fun s i his ↦ by
      rw [hνx_gt s i his]
      simp only [Pi.one_apply, inv_one, Units.val_one, one_smul]
      norm_num,
    htt, htx, hxx⟩, h56_62, h463_ne, ?_⟩
  intro hprt
  exact h463_ne ((isTwoVarNPrintedConds_iff 1 0 0 1 0 good4Q).mp hprt |>.2.2.2.2.2.2.2
    0 3 1 (by decide))

end Erratum5_Printed456_463

section Erratum6_OffPairVanishing

/-- Obstruction to Theorems 4.5 (`L2226`) and 4.7 (`L2523`): any `k`-linear `(ν, id)`-twisted
derivation `dx` satisfying `dx(1) = 0` and `dx(x_r) = δ_{r,s}` forces `q_{i,j}^{(s)} = 0` for all
`i < j` with `s ≠ i` and `s ≠ j`. -/
theorem twoVar_diagonal_leibniz_obstruction {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    {i j s : Fin n} (hij : i < j) (hsi : s ≠ i) (hsj : s ≠ j)
    (dx : A →ₗ[k] A) (ν : A → A)
    (hleib : ∀ u v : A, dx (u * v) = dx u * v + ν u * dx v)
    (h1 : dx 1 = 0)
    (hx : ∀ r : Fin n, dx (x r) = if r = s then 1 else 0) :
    qk i j s = 0 := by
  have hd := congrArg dx (hs.mul_var_lt hij)
  have hdx_alg : ∀ t : k, dx (algebraMap k A t) = 0 := fun t ↦ by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  have hxi : dx (x i) = 0 := by simp [hx i, hsi.symm]
  have hxj : dx (x j) = 0 := by simp [hx j, hsj.symm]
  rw [hleib, hxi, hxj, zero_mul, mul_zero, add_zero, map_add, map_add, map_smul, hleib,
    hxi, hxj, zero_mul, mul_zero, add_zero, smul_zero, hdx_alg, zero_add, zero_add,
    map_sum] at hd
  have hsum : (∑ r : Fin n, dx (qk i j r • x r)) = algebraMap k A (qk i j s) := by
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s) (fun r _ hrs ↦ by
      simp [map_smul, hx r, hrs])]
    simp [map_smul, hx s, Algebra.algebraMap_eq_smul_one]
  rw [hsum] at hd
  have hnt : Nontrivial A :=
    (h.nontrivial_of_pos ((Nat.zero_le i.val).trans_lt (Nat.lt_trans hij j.isLt))).1
  exact RingHom.injective (algebraMap k A) (hd.symm.trans (map_zero _).symm)

/-- Corollary for `TwistedMultiDerivation k A (n + 2)`: if each variable partial derivation
satisfies `partialDeriv (Fin.addNat s 2) (x r) = δ_{r,s}`, then `q_{i,j}^{(s)} = 0` for all
`s ∉ {i, j}`. -/
theorem twoVar_twistedMultiDeriv_diagonal_obstruction {k A : Type*} [Field k] [Ring A]
    [Algebra k A] {ι : MvPolynomial (Fin 2) k →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    {h : IsSkewPBWExtension ι.toRingHom n x} {a : Fin n → Fin 2 → kˣ} {b : Fin n → Fin 2 → k}
    {p : Fin n → k} {c : Fin n → Fin n → kˣ} {q0 : Fin n → Fin n → k}
    {qk : Fin n → Fin n → Fin n → k} (hs : IsTwoVarSkewPBW h a b p c q0 qk)
    (data : TwistedMultiDerivation k A (n + 2))
    (h1 : ∀ s : Fin n, data.partialDeriv (Fin.addNat s 2) 1 = 0)
    (hx : ∀ s r : Fin n, data.partialDeriv (Fin.addNat s 2) (x r) = if r = s then 1 else 0)
    {i j s : Fin n} (hij : i < j) (hsi : s ≠ i) (hsj : s ≠ j) :
    qk i j s = 0 :=
  twoVar_diagonal_leibniz_obstruction hs hij hsi hsj (data.partialDeriv (Fin.addNat s 2))
    (data.ν (Fin.addNat s 2)) (data.partialDeriv_leibniz (Fin.addNat s 2)) (h1 s) (hx s)

/-- Three-dimensional Heisenberg Lie algebra `heis₃ = ⟨e₀, e₁, e₂ | [e₁, e₀] = e₂⟩` over `k`. -/
@[ext] structure Heis3Lie (k : Type*) where
  /-- Coordinate of `e₀`. -/
  x0 : k
  /-- Coordinate of `e₁`. -/
  x1 : k
  /-- Central coordinate of `e₂`. -/
  x2 : k

section
variable {k : Type*} [CommRing k]

instance instAddCommGroupHeis3Lie : AddCommGroup (Heis3Lie k) where
  zero := ⟨0, 0, 0⟩
  add a b := ⟨a.1 + b.1, a.2 + b.2, a.3 + b.3⟩
  neg a := ⟨-a.1, -a.2, -a.3⟩
  sub a b := ⟨a.1 - b.1, a.2 - b.2, a.3 - b.3⟩
  nsmul n a := ⟨n • a.1, n • a.2, n • a.3⟩
  zsmul n a := ⟨n • a.1, n • a.2, n • a.3⟩
  add_assoc _ _ _ := Heis3Lie.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Heis3Lie.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := Heis3Lie.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := Heis3Lie.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := Heis3Lie.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := Heis3Lie.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := Heis3Lie.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Heis3Lie.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := Heis3Lie.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := Heis3Lie.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Heis3Lie.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _)

instance instModuleHeis3Lie : Module k (Heis3Lie k) where
  smul c a := ⟨c * a.1, c * a.2, c * a.3⟩
  one_smul _ := Heis3Lie.ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := Heis3Lie.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := Heis3Lie.ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := Heis3Lie.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := Heis3Lie.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := Heis3Lie.ext (zero_mul _) (zero_mul _) (zero_mul _)

@[simp] private lemma h3_zero_x0 : (0 : Heis3Lie k).x0 = 0 := by rfl
@[simp] private lemma h3_zero_x1 : (0 : Heis3Lie k).x1 = 0 := by rfl
@[simp] private lemma h3_zero_x2 : (0 : Heis3Lie k).x2 = 0 := by rfl
@[simp] private lemma h3_add_x0 (a b : Heis3Lie k) : (a + b).x0 = a.x0 + b.x0 := by rfl
@[simp] private lemma h3_add_x1 (a b : Heis3Lie k) : (a + b).x1 = a.x1 + b.x1 := by rfl
@[simp] private lemma h3_add_x2 (a b : Heis3Lie k) : (a + b).x2 = a.x2 + b.x2 := by rfl
@[simp] private lemma h3_smul_x0 (c : k) (a : Heis3Lie k) : (c • a).x0 = c * a.x0 := by rfl
@[simp] private lemma h3_smul_x1 (c : k) (a : Heis3Lie k) : (c • a).x1 = c * a.x1 := by rfl
@[simp] private lemma h3_smul_x2 (c : k) (a : Heis3Lie k) : (c • a).x2 = c * a.x2 := by rfl

instance instLieRingHeis3Lie : LieRing (Heis3Lie k) where
  bracket a b := ⟨0, 0, a.x1 * b.x0 - a.x0 * b.x1⟩
  add_lie _ _ _ := Heis3Lie.ext (by simp) (by simp)
    (by change (_ + _) * _ - (_ + _) * _ = _; simp; ring)
  lie_add _ _ _ := Heis3Lie.ext (by simp) (by simp)
    (by change _ * (_ + _) - _ * (_ + _) = _; simp; ring)
  lie_self _ := Heis3Lie.ext (by simp) (by simp) (by change _ * _ - _ * _ = _; simp; ring)
  leibniz_lie _ _ _ := Heis3Lie.ext (by simp) (by simp)
    (by dsimp [Bracket.bracket]; simp)

instance instLieAlgebraHeis3Lie : LieAlgebra k (Heis3Lie k) where
  lie_smul _ _ _ := Heis3Lie.ext (by simp [Bracket.bracket]) (by simp [Bracket.bracket])
    (by dsimp [Bracket.bracket]; simp; ring)

end

/-- Ordered `k`-basis `![e₀, e₁, e₂]` of `Heis3Lie k`. -/
noncomputable def heis3Basis (k : Type*) [CommRing k] : Module.Basis (Fin 3) k (Heis3Lie k) :=
  Module.Basis.ofEquivFun
    { toFun := fun a i ↦ ![a.x0, a.x1, a.x2] i
      invFun := fun f ↦ ⟨f 0, f 1, f 2⟩
      left_inv := fun _ ↦ Heis3Lie.ext rfl rfl rfl
      right_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> simp }

private lemma heis3Basis_val {k : Type*} [CommRing k] (i : Fin 3) :
    heis3Basis k i = if i = 0 then ⟨1, 0, 0⟩ else if i = 1 then ⟨0, 1, 0⟩ else ⟨0, 0, 1⟩ := by
  ext <;> fin_cases i <;> simp [heis3Basis]

/-- Counterexample to the unconditioned proof step `L2259` / `L2552` in Theorems 4.5 (`L2226`)
and 4.7 (`L2523`): `ℚ[t₁, t₂] ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (Heis3Lie ℚ)` (`x₁ x₀ = x₀ x₁ + x₂`,
`q_{0,1}^{(2)} = 1 ≠ 0`) satisfies `IsTwoVarSkewPBW`, `TwoVarNRepairedConds`,
`IsTwoVarNPrintedConds`, and commuting automorphisms `ν_t, ν_{x_s}`, yet admits no diagonal
`(ν, id)`-twisted derivation `dx₂` with `dx₂(1) = 0` and `dx₂(x_r) = δ_{r,2}`. -/
theorem twoVar3_heis3_diagonal_obstruction :
    let A := BasePoly2Q ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (Heis3Lie ℚ)
    let ι : BasePoly2Q →ₐ[ℚ] A := Algebra.TensorProduct.includeLeft
    let x : Fin 3 → A := fun i ↦ (1 : BasePoly2Q) ⊗ₜ[ℚ]
      UniversalEnvelopingAlgebra.ι ℚ (heis3Basis ℚ i)
    let h := tensor_uea_isSkewPBW (R := BasePoly2Q) (heis3Basis ℚ)
    let qk : Fin 3 → Fin 3 → Fin 3 → ℚ := fun i j r ↦ if i = 0 ∧ j = 1 ∧ r = 2 then 1 else 0
    ∃ (_hs : IsTwoVarSkewPBW h 1 0 0 1 0 qk),
      TwoVarNRepairedConds (k := ℚ) 1 0 0 1 0 qk ∧
      IsTwoVarNPrintedConds (k := ℚ) 1 0 0 1 0 qk ∧
      (∃ (νt : Fin 2 → (A ≃ₐ[ℚ] A)) (νx : Fin 3 → (A ≃ₐ[ℚ] A)),
        (∀ (l : Fin 2) (f : BasePoly2Q), νt l (ι f) = ι f) ∧
        (∀ (l : Fin 2) (i : Fin 3), νt l (x i) = x i) ∧
        (∀ (s : Fin 3) (f : BasePoly2Q), νx s (ι f) = ι f) ∧
        (∀ s : Fin 3, νx s (x s) = x s) ∧
        (∀ s j : Fin 3, s < j → νx s (x j) = x j) ∧
        (∀ s i : Fin 3, i < s → νx s (x i) = x i) ∧
        (∀ l l' : Fin 2, ∀ y : A, νt l (νt l' y) = νt l' (νt l y)) ∧
        (∀ (l : Fin 2) (s : Fin 3) (y : A), νt l (νx s y) = νx s (νt l y)) ∧
        (∀ (r s : Fin 3) (y : A), νx r (νx s y) = νx s (νx r y))) ∧
      ¬ ∃ (dx : A →ₗ[ℚ] A) (ν : A → A),
        (∀ u v : A, dx (u * v) = dx u * v + ν u * dx v) ∧
        dx 1 = 0 ∧
        (∀ r : Fin 3, dx (x r) = if r = 2 then 1 else 0) := by
  dsimp only
  let A := BasePoly2Q ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (Heis3Lie ℚ)
  let ι : BasePoly2Q →ₐ[ℚ] A := Algebra.TensorProduct.includeLeft
  let x : Fin 3 → A := fun i ↦ (1 : BasePoly2Q) ⊗ₜ[ℚ]
    UniversalEnvelopingAlgebra.ι ℚ (heis3Basis ℚ i)
  let h := tensor_uea_isSkewPBW (R := BasePoly2Q) (heis3Basis ℚ)
  let qk : Fin 3 → Fin 3 → Fin 3 → ℚ := fun i j r ↦ if i = 0 ∧ j = 1 ∧ r = 2 then 1 else 0
  have hs : IsTwoVarSkewPBW h 1 0 0 1 0 qk :=
    isTwoVarSkewPBW_of_generators h 1 0 0 1 0 qk
      (fun i l ↦ by
        simp only [Pi.one_apply, Units.val_one, one_smul, Pi.zero_apply, zero_smul, add_zero,
          map_zero]
        change x i * (MvPolynomial.X l ⊗ₜ[ℚ] 1) = (MvPolynomial.X l ⊗ₜ[ℚ] 1) * x i
        dsimp only [x]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, mul_one, one_mul])
      (fun i j hij ↦ by
        have hlie := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
          (RingHom.id (UniversalEnvelopingAlgebra ℚ (Heis3Lie ℚ)))
          (heis3Basis ℚ j) (heis3Basis ℚ i)
        simp only [RingHom.id_apply] at hlie
        have hbr : UniversalEnvelopingAlgebra.ι ℚ ⁅heis3Basis ℚ j, heis3Basis ℚ i⁆ =
            ∑ r : Fin 3, qk i j r • UniversalEnvelopingAlgebra.ι ℚ (heis3Basis ℚ r) := by
          fin_cases i <;> fin_cases j <;> simp at hij
          · have hb : ⁅heis3Basis ℚ 1, heis3Basis ℚ 0⁆ = heis3Basis ℚ 2 := by
              ext <;> simp [heis3Basis_val, Bracket.bracket]
            erw [hb]
            simp [qk]
          · have hb : ⁅heis3Basis ℚ 2, heis3Basis ℚ 0⁆ = 0 := by
              ext <;> simp [heis3Basis_val, Bracket.bracket]
            erw [hb]
            rw [map_zero]
            simp [qk]
          · have hb : ⁅heis3Basis ℚ 2, heis3Basis ℚ 1⁆ = 0 := by
              ext <;> simp [heis3Basis_val, Bracket.bracket]
            erw [hb]
            rw [map_zero]
            simp [qk]
        have hrel : UniversalEnvelopingAlgebra.ι ℚ (heis3Basis ℚ j) *
              UniversalEnvelopingAlgebra.ι ℚ (heis3Basis ℚ i) =
            UniversalEnvelopingAlgebra.ι ℚ (heis3Basis ℚ i) *
              UniversalEnvelopingAlgebra.ι ℚ (heis3Basis ℚ j) +
              ∑ r : Fin 3, qk i j r • UniversalEnvelopingAlgebra.ι ℚ (heis3Basis ℚ r) :=
          sub_eq_iff_eq_add'.mp (hlie.trans hbr)
        change x j * x i = ((1 : ℚˣ) : ℚ) • (x i * x j) + algebraMap ℚ A 0 +
          ∑ r : Fin 3, qk i j r • x r
        rw [Units.val_one, one_smul, map_zero, add_zero]
        dsimp only [x]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hrel,
          TensorProduct.tmul_add, TensorProduct.tmul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [TensorProduct.tmul_smul])
  have hu1 : ∀ s i : Fin 3, (spbwVarU (k := ℚ) 1 s i : ℚ) = 1 := fun s i ↦ by
    fin_cases s <;> fin_cases i <;> simp [spbwVarU_self, spbwVarU_of_lt, spbwVarU_of_gt]
  have hw0 : ∀ s i : Fin 3, spbwVarW (k := ℚ) 1 qk s i = 0 := fun s i ↦ by
    fin_cases s <;> fin_cases i <;>
      simp [spbwVarW_self, spbwVarW_of_lt, spbwVarW_of_gt, qk]
  have hrep : TwoVarNRepairedConds (k := ℚ) 1 0 0 1 0 qk := by
    rw [twoVarNRepairedConds_iff]
    refine ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
      fun _ s i _ ↦ by simp [hu1], fun i j s _ _ _ ↦ by simp [hu1],
      fun i j s _ ↦ by simp [hw0, hu1], fun i j s _ ↦ by simp [hw0, hu1],
      fun i j s r _ _ _ _ ↦ by simp [hu1],
      fun i j s hij ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases s <;> simp [hw0, hu1, qk] at hij ⊢⟩
  have hprt : IsTwoVarNPrintedConds (k := ℚ) 1 0 0 1 0 qk := by
    rw [isTwoVarNPrintedConds_iff]
    refine ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp,
      fun _ s i ↦ by simp [hu1], fun i j s _ ↦ by simp [hu1],
      fun i j s hij ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases s <;> simp [printedQ, hu1, qk] at hij ⊢,
      fun i j s hij ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases s <;> simp [printedQ, hu1, qk] at hij ⊢,
      fun i j s r _ ↦ by simp [hu1],
      fun i j s hij ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases s <;> simp [printedQ, hu1, qk] at hij ⊢⟩
  obtain ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self, hνx_lt, hνx_gt, htt, htx, hxx⟩ :=
    twoVar3_auto_and_comm hs hrep
  refine ⟨hs, hrep, hprt, ⟨νt, νx, hνt_C,
    fun l i ↦ by rw [hνt_x l i]; simp only [Pi.one_apply, Units.val_one, one_smul],
    fun s f ↦ (hνx_C s f).trans (congrArg (fun g ↦ ι g) (mv2DiagAffineEquiv_id_symm f)),
    hνx_self,
    fun s j hsj ↦ by
      have hq0 : qk s j s = 0 := by fin_cases s <;> simp [qk]
      rw [hνx_lt s j hsj, hq0]
      simp only [Pi.one_apply, Units.val_one, one_smul, map_zero, add_zero],
    fun s i his ↦ by
      have hq0 : qk i s s = 0 := by fin_cases s <;> simp [qk]
      rw [hνx_gt s i his, hq0]
      simp only [Pi.one_apply, inv_one, Units.val_one, one_smul, mul_zero, map_zero, add_zero],
    htt, htx, hxx⟩, ?_⟩
  rintro ⟨dx, ν, hleib, h1, hdx⟩
  have hq0 := twoVar_diagonal_leibniz_obstruction hs (by decide : (0 : Fin 3) < 1)
    (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1) dx ν hleib h1 hdx
  norm_num [qk] at hq0

/-- Unconditional non-degenerate joint-hypothesis witness for Theorems 4.5
and 4.7: explicit non-commutative 3-step iterated Ore extension `OreStep3`
over `ℚ[t₁, t₂]` (`x₁ x₀ = 2 x₀ x₁ + x₀`, `x₂` central) satisfying `IsTwoVarSkewPBW`,
`TwoVarNRepairedConds`, off-pair vanishing `q_{i,j}^{(s)} = 0` (`s ≠ i, j`), and
`IsDifferentiallySmooth ℚ OreStep3`. -/
theorem twoVar3_smooth_nonvacuity :
    let ι2 : BasePoly2Q →ₐ[ℚ] OreStep2 :=
      (OreExtension.CAlgHom (σ := oreStep1Scale) (δ := oreStep1InnerDeriv)).comp
        (OreExtension.CAlgHom (σ := AlgHom.id ℚ BasePoly2Q) (δ := 0))
    let ι : BasePoly2Q →ₐ[ℚ] OreStep3 :=
      (OreExtension.CAlgHom (σ := AlgHom.id ℚ OreStep2) (δ := 0)).comp ι2
    let x : Fin 3 → OreStep3 := ![OreExtension.C (OreExtension.C OreExtension.X),
      OreExtension.C OreExtension.X, OreExtension.X]
    let u2 : ℚˣ := Units.mk0 2 (by norm_num)
    let c : Fin 3 → Fin 3 → ℚˣ := fun i j ↦ if i = 0 ∧ j = 1 then u2 else 1
    let qk : Fin 3 → Fin 3 → Fin 3 → ℚ := fun i j r ↦ if i = 0 ∧ j = 1 ∧ r = 0 then 1 else 0
    ∃ (h : IsSkewPBWExtension ι.toRingHom 3 x) (_hs : IsTwoVarSkewPBW h 1 0 0 c 0 qk),
      TwoVarNRepairedConds (k := ℚ) 1 0 0 c 0 qk ∧
      (∀ i j s : Fin 3, i < j → s ≠ i → s ≠ j → qk i j s = 0) ∧
      IsDifferentiallySmooth ℚ OreStep3 := by
  dsimp only
  obtain ⟨h, hs, hrep, _, hsm, _⟩ := twoVar3_printed_459_462_refutation
  refine ⟨h, hs, hrep, fun i j s hij hsi hsj ↦ ?_, hsm⟩
  fin_cases i <;> fin_cases j <;> fin_cases s <;> simp at hij hsi hsj ⊢

end Erratum6_OffPairVanishing

end Papers.arxiv_2409_18947

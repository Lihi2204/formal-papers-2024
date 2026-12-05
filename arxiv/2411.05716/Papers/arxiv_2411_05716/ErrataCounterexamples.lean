module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Bouzid Mosbahi,
   "Classification of ($\rho,\tau,\sigma$)-derivations of two-dimensional left-symmetric
   dialgebras", arXiv:2411.05716, https://arxiv.org/abs/2411.05716. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05716.MatrixEquations
import Mathlib.Tactic.LinearCombination

/-!
# Formal Verification of Source Discrepancies and Boundary Counterexamples

Formal machine-checked counterexamples verifying each typographical, algebraic, and classification
discrepancy identified in `main.tex` (`arXiv:2411.05716v1`):

1. **Example 2.6 (`main.tex:190–194`)**: the printed right product
   $\phi(p,q) \vdash \psi(p,q) = \phi(p,q)\psi(p,q)$ violates Axiom 2
   `(p ⊢ q) ⊢ r = (p ⊣ q) ⊢ r` of Definition 2.2 on `MvPolynomial (Fin 2) ℚ`, whereas the
   corrected diagonal-evaluation product `BivariatePolyDialgebra ℚ` satisfies
   `LeftSymmetricDialgebraRing`.
2. **Proposition 3.2 (`main.tex:237, 240, 248`)**:
   - **(a) Sign omission in `(0, 1, 1)` and `(0, 1, δ)`**: the identity map on `L6Algebra ℚ 1`
     satisfies the printed condition `d(p) * q = p * d(q)` yet is not a `(0, 1, 1)`-derivation.
   - **(b) False parameter restriction $\tau(\tau - \rho) = 0, \sigma(\sigma - \rho) = 0$**: on the
     genuine two-dimensional nilpotent left-symmetric dialgebra `NilpotentTwoDimDialgebra`
     (`e₁ ⊣ e₁ = e₂`, all other basis products `0`), the non-zero diagonal endomorphism
     `mkEnd 1 0 0 2` belongs to `RhoTauSigmaDer ℚ NilpotentTwoDimDialgebra 1 3 (-1)`, even though
     `3 * (3 - 1) ≠ 0` and `(-1) * (-1 - 1) ≠ 0`.
3. **Theorem 4.1 (`main.tex:351–360`) and Conclusion (`main.tex:479`)**: the degenerate
   two-dimensional left-symmetric dialgebra `NullDialgebra (Fin 2 → ℚ)` is not isomorphic to any
   of $L^1_2$–$L^6_2$ and has `RhoTauSigmaDer ℚ (NullDialgebra (Fin 2 → ℚ)) ρ τ σ = ⊤` of
   dimension `4` for every `(ρ, τ, σ) : ℚ × ℚ × ℚ`.
4. **Table 1 $L^1_2(a, b)$ at `(1, 1, 1)` (`main.tex:368`)**: at `a = 1, b = 0`, the printed
   formula divides by `b = 0` and claims dimension `1`, whereas
   `Module.finrank ℚ (RhoTauSigmaDer ℚ (L1Algebra ℚ 1 0) 1 1 1) = 2`.
5. **Table 2 $L^4_2(c)$ at `(1, 1, 0)` (`main.tex:426`)**: Table 2 copy-pastes the $L^3_2(b)$
   entry of dimension `2` with an undefined parameter `b`, whereas over any field `K` and for
   every `c : K`, `Module.finrank K (RhoTauSigmaDer K (L4Algebra K c) 1 1 0) = 1`.
6. **Tables 1 & 2 `(0, 1, δ)` (`main.tex:382, 399, 415, 438, 454, 471`)**: because of the sign
   omission in Proposition 3.2(8), `RhoTauSigmaDer` vanishes (`dim = 0`) for generic `δ ∉ {0, -1}`
   (witnessed at `δ = 2` on `L1Algebra ℚ 1 1` and `L6Algebra ℚ 1`) and has dimension `1` at
   `δ = -1`.

## Main declarations

- `Papers.arxiv_2411_05716.printedEvalDiag`,
  `Papers.arxiv_2411_05716.erratum_example2_6_printed_axiom2_fails`
- `Papers.arxiv_2411_05716.erratum_prop3_2_zero_one_one_sign`
- `Papers.arxiv_2411_05716.NilpotentTwoDimDialgebra`
- `Papers.arxiv_2411_05716.erratum_prop3_2_parameter_restriction_fails`
- `Papers.arxiv_2411_05716.erratum_thm4_1_nullDialgebra_finrank_four`
- `Papers.arxiv_2411_05716.erratum_table1_L1_one_one_one_at_zero`
- `Papers.arxiv_2411_05716.erratum_table2_L4_one_one_zero_finrank_one`
- `Papers.arxiv_2411_05716.erratum_tables_L1_zero_one_two_finrank_zero`
- `Papers.arxiv_2411_05716.erratum_tables_L6_zero_one_two_finrank_zero`

## Source correspondence

- `main.tex` (`arXiv:2411.05716v1`):
  - Section 2, Example 2.6 (lines 190–194)
  - Section 3, Proposition 3.2 (lines 237, 240, 248)
  - Section 4, Theorem 4.1 (lines 351–360), Table 1 (lines 368, 382, 399, 415), Table 2
    (lines 426, 438, 454, 471), and Conclusion (line 479).

## Formalization Notes

All six items above are formally verified in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_05716

open DialgebraModule DialgebraRing LeftSymmetricDialgebraRing TwoDimBase

/-! ### 1. Example 2.6 (`main.tex:190–194`): Bivariate polynomial dialgebra -/

section ErratumExample2_6

/-- Diagonal evaluation `ψ(p, q) ↦ ψ(q, q)` on bivariate polynomials `K[p, q]`. -/
noncomputable def printedEvalDiag {K : Type*} [CommRing K] :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval (fun _ : Fin 2 ↦ MvPolynomial.X 1)

/-- Diagonal evaluation `ψ(p, q) ↦ ψ(q, q)` sends the first indeterminate `X 0` to `X 1`. -/
@[simp]
theorem printedEvalDiag_X_zero {K : Type*} [CommRing K] :
    printedEvalDiag (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) =
      MvPolynomial.X 1 := by
  simp [printedEvalDiag]

/-- **Erratum 1 (`main.tex:190–194`)**: the printed right product
`φ ⊢_print ψ = φ(p, q) * ψ(p, q)` paired with `φ ⊣_print ψ = φ(p, q) * ψ(q, q)` violates
Axiom 2 `(φ ⊢ ψ) ⊢ χ = (φ ⊣ ψ) ⊢ χ` of Definition 2.2 on `MvPolynomial (Fin 2) ℚ`, witnessed by
`φ = 1`, `ψ = MvPolynomial.X 0`, and `χ = 1`. -/
theorem erratum_example2_6_printed_axiom2_fails :
    ∃ φ ψ χ : MvPolynomial (Fin 2) ℚ,
      (φ * ψ) * χ ≠ (φ * printedEvalDiag ψ) * χ := by
  refine ⟨1, MvPolynomial.X 0, 1, ?_⟩
  simp only [one_mul, mul_one, printedEvalDiag_X_zero]
  intro h
  have heval := congrArg (MvPolynomial.eval ![1, 0]) h
  simp at heval

/-- In contrast, `BivariatePolyDialgebra ℚ` with `φ ⊢ ψ = φ(q, q) * ψ(p, q)` satisfies
`LeftSymmetricDialgebraRing` (and Axiom 2 holds on `φ = of 1`, `ψ = of (X 0)`, `χ = of 1`). -/
theorem erratum_example2_6_corrected_axiom2_holds :
    Nonempty (LeftSymmetricDialgebraRing (BivariatePolyDialgebra ℚ)) ∧
      let φ := BivariatePolyDialgebra.of (1 : MvPolynomial (Fin 2) ℚ)
      let ψ := BivariatePolyDialgebra.of (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ)
      let χ := BivariatePolyDialgebra.of (1 : MvPolynomial (Fin 2) ℚ)
      DialgebraRing.vdash (DialgebraRing.vdash φ ψ) χ =
        DialgebraRing.vdash (DialgebraRing.dashv φ ψ) χ :=
  ⟨⟨inferInstance⟩, LeftSymmetricDialgebraRing.vdash_vdash_eq_dashv_vdash' _ _ _⟩

end ErratumExample2_6

/-! ### 2. Proposition 3.2 (`main.tex:237, 240, 248`): Sign omission & parameter restriction -/

section ErratumProp3_2

/-- **Erratum 2(a) (`main.tex:237`)**: the identity map `LinearMap.id` on `L6Algebra ℚ 1`
satisfies the printed condition `d(x) * y = x * d(y)` for both `dashv` and `vdash`, yet fails to
belong to `RhoTauSigmaDer ℚ (L6Algebra ℚ 1) 0 1 1` because `e₂ ⊣ e₂ + e₂ ⊣ e₂ = 2 • e₂ ≠ 0`. -/
theorem erratum_prop3_2_zero_one_one_sign :
    (∀ x y : L6Algebra ℚ 1,
        DialgebraRing.dashv ((LinearMap.id : Module.End ℚ (L6Algebra ℚ 1)) x) y =
          DialgebraRing.dashv x ((LinearMap.id : Module.End ℚ (L6Algebra ℚ 1)) y) ∧
        DialgebraRing.vdash ((LinearMap.id : Module.End ℚ (L6Algebra ℚ 1)) x) y =
          DialgebraRing.vdash x ((LinearMap.id : Module.End ℚ (L6Algebra ℚ 1)) y)) ∧
      (LinearMap.id : Module.End ℚ (L6Algebra ℚ 1)) ∉
        RhoTauSigmaDer ℚ (L6Algebra ℚ 1) 0 1 1 := by
  refine ⟨fun _ _ ↦ ⟨rfl, rfl⟩, ?_⟩
  rw [mem_rhoTauSigmaDer_zero_one_one]
  rintro ⟨hdashv, _⟩
  have h := congrArg (fun z : L6Algebra ℚ 1 ↦ TwoDimBase.coordEquiv (K := ℚ) z 1)
    (hdashv (e₂ (K := ℚ) (S := L6Algebra ℚ 1)) (e₂ (K := ℚ) (S := L6Algebra ℚ 1)))
  change (DialgebraRing.dashv (e₂ (K := ℚ) (S := L6Algebra ℚ 1))
    (e₂ (K := ℚ) (S := L6Algebra ℚ 1))).toInner 1 +
    (DialgebraRing.dashv (e₂ (K := ℚ) (S := L6Algebra ℚ 1))
      (e₂ (K := ℚ) (S := L6Algebra ℚ 1))).toInner 1 = 0 at h
  have he2 : (e₂ (K := ℚ) (S := L6Algebra ℚ 1)).toInner 1 = 1 :=
    coordEquiv_e₂_one (K := ℚ) (S := L6Algebra ℚ 1)
  simp [he2] at h

/-- **Erratum 2(a') (`main.tex:240`)**: at `δ = 1`, the printed condition
`d(x) * y = δ • (x * d(y))` holds for `LinearMap.id` on `L6Algebra ℚ 1`, whereas
`LinearMap.id ∉ RhoTauSigmaDer ℚ (L6Algebra ℚ 1) 0 1 1`. -/
theorem erratum_prop3_2_zero_one_delta_sign :
    (∀ x y : L6Algebra ℚ 1,
        DialgebraRing.dashv ((LinearMap.id : Module.End ℚ (L6Algebra ℚ 1)) x) y =
          (1 : ℚ) • DialgebraRing.dashv x ((LinearMap.id : Module.End ℚ (L6Algebra ℚ 1)) y) ∧
        DialgebraRing.vdash ((LinearMap.id : Module.End ℚ (L6Algebra ℚ 1)) x) y =
          (1 : ℚ) • DialgebraRing.vdash x ((LinearMap.id : Module.End ℚ (L6Algebra ℚ 1)) y)) ∧
      (LinearMap.id : Module.End ℚ (L6Algebra ℚ 1)) ∉
        RhoTauSigmaDer ℚ (L6Algebra ℚ 1) 0 1 1 :=
  ⟨fun _ _ ↦ ⟨(one_smul _ _).symm, (one_smul _ _).symm⟩,
    erratum_prop3_2_zero_one_one_sign.2⟩

/-- Two-dimensional nilpotent left-symmetric dialgebra over `ℚ` with `e₁ ⊣ e₁ = e₂` and all
other basis products zero, used to refute the polynomial restriction
`τ(τ - ρ) = 0, σ(σ - ρ) = 0` in Proposition 3.2 (`main.tex:248`). -/
@[ext]
structure NilpotentTwoDimDialgebra : Type where
  /-- Underlying coordinate vector in `Fin 2 → ℚ`. -/
  toInner : Fin 2 → ℚ

namespace NilpotentTwoDimDialgebra

/-- Embed `Fin 2 → ℚ` into `NilpotentTwoDimDialgebra`. -/
def of (v : Fin 2 → ℚ) : NilpotentTwoDimDialgebra := ⟨v⟩

@[simp] theorem toInner_of (v : Fin 2 → ℚ) : (of v).toInner = v := by rfl
@[simp] theorem of_toInner (x : NilpotentTwoDimDialgebra) : of x.toInner = x := by rfl

instance instAddCommGroup : AddCommGroup NilpotentTwoDimDialgebra where
  add x y := ⟨x.toInner + y.toInner⟩
  add_assoc _ _ _ := NilpotentTwoDimDialgebra.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := NilpotentTwoDimDialgebra.ext (zero_add _)
  add_zero _ := NilpotentTwoDimDialgebra.ext (add_zero _)
  nsmul n x := ⟨n • x.toInner⟩
  nsmul_zero _ := NilpotentTwoDimDialgebra.ext (zero_nsmul _)
  nsmul_succ n _ := NilpotentTwoDimDialgebra.ext (succ_nsmul _ _)
  neg x := ⟨-x.toInner⟩
  zsmul z x := ⟨z • x.toInner⟩
  zsmul_zero' _ := NilpotentTwoDimDialgebra.ext (zero_zsmul _)
  zsmul_succ' n x := NilpotentTwoDimDialgebra.ext (SubNegMonoid.zsmul_succ' n x.toInner)
  zsmul_neg' n x := NilpotentTwoDimDialgebra.ext (SubNegMonoid.zsmul_neg' n x.toInner)
  neg_add_cancel _ := NilpotentTwoDimDialgebra.ext (neg_add_cancel _)
  add_comm _ _ := NilpotentTwoDimDialgebra.ext (add_comm _ _)

@[simp] theorem toInner_zero : (0 : NilpotentTwoDimDialgebra).toInner = 0 := by rfl
@[simp] theorem toInner_add (x y : NilpotentTwoDimDialgebra) :
    (x + y).toInner = x.toInner + y.toInner := by rfl
@[simp] theorem toInner_neg (x : NilpotentTwoDimDialgebra) : (-x).toInner = -x.toInner := by rfl
@[simp] theorem toInner_sub (x y : NilpotentTwoDimDialgebra) :
    (x - y).toInner = x.toInner - y.toInner := by
  rw [sub_eq_add_neg, toInner_add, toInner_neg, ← sub_eq_add_neg]

instance instModule : Module ℚ NilpotentTwoDimDialgebra where
  smul r x := ⟨r • x.toInner⟩
  one_smul _ := NilpotentTwoDimDialgebra.ext (one_smul _ _)
  mul_smul _ _ _ := NilpotentTwoDimDialgebra.ext (mul_smul _ _ _)
  smul_zero _ := NilpotentTwoDimDialgebra.ext (smul_zero _)
  smul_add _ _ _ := NilpotentTwoDimDialgebra.ext (smul_add _ _ _)
  add_smul _ _ _ := NilpotentTwoDimDialgebra.ext (add_smul _ _ _)
  zero_smul _ := NilpotentTwoDimDialgebra.ext (zero_smul _ _)

@[simp] theorem toInner_smul (r : ℚ) (x : NilpotentTwoDimDialgebra) :
    (r • x).toInner = r • x.toInner := by rfl

instance instTwoDimBase : TwoDimBase ℚ NilpotentTwoDimDialgebra where
  coordEquiv :=
    { toFun := toInner
      invFun := of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := of_toInner
      right_inv := toInner_of }

@[simp] theorem toInner_e₁ :
    (e₁ (K := ℚ) (S := NilpotentTwoDimDialgebra)).toInner = Pi.single 0 1 := by
  ext i; fin_cases i
  · exact coordEquiv_e₁_zero (K := ℚ) (S := NilpotentTwoDimDialgebra)
  · exact coordEquiv_e₁_one (K := ℚ) (S := NilpotentTwoDimDialgebra)

@[simp] theorem toInner_e₂ :
    (e₂ (K := ℚ) (S := NilpotentTwoDimDialgebra)).toInner = Pi.single 1 1 := by
  ext i; fin_cases i
  · exact coordEquiv_e₂_zero (K := ℚ) (S := NilpotentTwoDimDialgebra)
  · exact coordEquiv_e₂_one (K := ℚ) (S := NilpotentTwoDimDialgebra)

instance instDialgebraRing : DialgebraRing NilpotentTwoDimDialgebra where
  dashv x y := of ![0, x.toInner 0 * y.toInner 0]
  vdash _ _ := 0
  add_dashv _ _ _ := by ext i; fin_cases i <;> simp; ring
  dashv_add _ _ _ := by ext i; fin_cases i <;> simp; ring
  add_vdash _ _ _ := (add_zero 0).symm
  vdash_add _ _ _ := (add_zero 0).symm

@[simp] theorem dashv_apply_zero (x y : NilpotentTwoDimDialgebra) :
    (DialgebraRing.dashv x y).toInner 0 = 0 := by rfl
@[simp] theorem dashv_apply_one (x y : NilpotentTwoDimDialgebra) :
    (DialgebraRing.dashv x y).toInner 1 = x.toInner 0 * y.toInner 0 := by rfl
@[simp] theorem vdash_eq_zero (x y : NilpotentTwoDimDialgebra) :
    DialgebraRing.vdash x y = 0 := by rfl

instance instDialgebraModule : DialgebraModule ℚ NilpotentTwoDimDialgebra where
  smul_dashv _ _ _ := by ext i; fin_cases i <;> simp; ring
  dashv_smul _ _ _ := by ext i; fin_cases i <;> simp; ring
  smul_vdash r _ _ := (smul_zero r).symm
  vdash_smul r _ _ := (smul_zero r).symm

instance instLeftSymmetricDialgebraRing :
    LeftSymmetricDialgebraRing NilpotentTwoDimDialgebra where
  dashv_dashv_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  vdash_vdash_eq_dashv_vdash' _ _ _ := by ext i; fin_cases i <;> simp
  lsd_mixed' _ _ _ := by ext i; fin_cases i <;> simp
  lsd_vdash' _ _ _ := by ext i; fin_cases i <;> simp

@[simp] theorem dashv_e₁_e₁ :
    DialgebraRing.dashv (e₁ (K := ℚ) (S := NilpotentTwoDimDialgebra))
      (e₁ (K := ℚ) (S := NilpotentTwoDimDialgebra)) =
      e₂ (K := ℚ) (S := NilpotentTwoDimDialgebra) := by
  ext i; fin_cases i <;> simp

@[simp] theorem dashv_e₁_e₂ :
    DialgebraRing.dashv (e₁ (K := ℚ) (S := NilpotentTwoDimDialgebra))
      (e₂ (K := ℚ) (S := NilpotentTwoDimDialgebra)) = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem dashv_e₂_e₁ :
    DialgebraRing.dashv (e₂ (K := ℚ) (S := NilpotentTwoDimDialgebra))
      (e₁ (K := ℚ) (S := NilpotentTwoDimDialgebra)) = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem dashv_e₂_e₂ :
    DialgebraRing.dashv (e₂ (K := ℚ) (S := NilpotentTwoDimDialgebra))
      (e₂ (K := ℚ) (S := NilpotentTwoDimDialgebra)) = 0 := by
  ext i; fin_cases i <;> simp

end NilpotentTwoDimDialgebra

/-- **Erratum 2(b) (`main.tex:248`)**: the diagonal endomorphism `d = mkEnd 1 0 0 2` on the
two-dimensional left-symmetric dialgebra `NilpotentTwoDimDialgebra` is a non-zero
`(1, 3, -1)`-derivation (`d ∈ RhoTauSigmaDer ℚ NilpotentTwoDimDialgebra 1 3 (-1)`), refuting
Proposition 3.2's claim that `ρ ≠ 0` forces `τ(τ - ρ) = 0` and `σ(σ - ρ) = 0`. -/
theorem erratum_prop3_2_parameter_restriction_fails :
    let d : Module.End ℚ NilpotentTwoDimDialgebra := mkEnd 1 0 0 2
    d ≠ 0 ∧
      d ∈ RhoTauSigmaDer ℚ NilpotentTwoDimDialgebra 1 3 (-1) ∧
      (3 : ℚ) * (3 - 1) ≠ 0 ∧
      (-1 : ℚ) * (-1 - 1) ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · intro hd
    have h := congrArg (m11 (K := ℚ) (S := NilpotentTwoDimDialgebra)) hd
    simp at h
  · rw [mem_rhoTauSigmaDer_iff_basis_pairs]
    have hd1 : (mkEnd 1 0 0 2 : Module.End ℚ NilpotentTwoDimDialgebra)
        (e₁ (K := ℚ)) = e₁ (K := ℚ) := by
      rw [apply_e₁]; simp
    have hd2 : (mkEnd 1 0 0 2 : Module.End ℚ NilpotentTwoDimDialgebra)
        (e₂ (K := ℚ)) = (2 : ℚ) • e₂ (K := ℚ) := by
      rw [apply_e₂]; simp
    simp only [NilpotentTwoDimDialgebra.dashv_e₁_e₁, NilpotentTwoDimDialgebra.dashv_e₁_e₂,
      NilpotentTwoDimDialgebra.dashv_e₂_e₁, NilpotentTwoDimDialgebra.dashv_e₂_e₂,
      NilpotentTwoDimDialgebra.vdash_eq_zero,
      DialgebraModule.smul_dashv, DialgebraModule.dashv_smul,
      hd1, hd2, map_zero, smul_zero, add_zero]
    refine ⟨?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ext i; fin_cases i <;> [simp; (simp; ring)]

end ErratumProp3_2

/-! ### 3. Theorem 4.1 (`main.tex:351–360`) & Conclusion (`main.tex:479`): Null 2D dialgebra -/

section ErratumTheorem4_1

/-- Local two-dimensional coordinate basis on `NullDialgebra (Fin 2 → ℚ)`. -/
local instance instNullDialgebraTwoDimBase : TwoDimBase ℚ (NullDialgebra (Fin 2 → ℚ)) where
  coordEquiv :=
    { toFun := NullDialgebra.toInner
      invFun := NullDialgebra.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := NullDialgebra.of_toInner
      right_inv := NullDialgebra.toInner_of }

/-- `NullDialgebra (Fin 2 → ℚ)` has `ℚ`-dimension `2` and is a `LeftSymmetricDialgebraRing`. -/
theorem nullDialgebra_finrank_eq_two :
    Module.finrank ℚ (NullDialgebra (Fin 2 → ℚ)) = 2 := by
  rw [(TwoDimBase.coordEquiv (K := ℚ) (S := NullDialgebra (Fin 2 → ℚ))).finrank_eq]
  simp

/-- For every triple `(ρ, τ, σ) : ℚ × ℚ × ℚ`, every `ℚ`-linear endomorphism of
`NullDialgebra (Fin 2 → ℚ)` is a `(ρ, τ, σ)`-derivation (`RhoTauSigmaDer = ⊤`). -/
theorem nullDialgebra_rhoTauSigmaDer_eq_top (ρ τ σ : ℚ) :
    RhoTauSigmaDer ℚ (NullDialgebra (Fin 2 → ℚ)) ρ τ σ = ⊤ := by
  rw [eq_top_iff]
  intro d _
  rw [mem_rhoTauSigmaDer_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp [NullDialgebra.dashv_eq_zero]
  · simp [NullDialgebra.vdash_eq_zero]

/-- **Erratum 3(a) (`main.tex:351–360, 479`)**: `NullDialgebra (Fin 2 → ℚ)` is a two-dimensional
left-symmetric dialgebra whose `(ρ, τ, σ)`-derivation space has dimension `4` for every
`(ρ, τ, σ) : ℚ × ℚ × ℚ`, contradicting Theorem 4.1 and the Conclusion's bound
$\dim \mathrm{Der}_{(\rho,\tau,\sigma)}(S) \in \{0, 1, 2\}$. -/
theorem erratum_thm4_1_nullDialgebra_finrank_four (ρ τ σ : ℚ) :
    Module.finrank ℚ (RhoTauSigmaDer ℚ (NullDialgebra (Fin 2 → ℚ)) ρ τ σ) = 4 := by
  rw [nullDialgebra_rhoTauSigmaDer_eq_top, finrank_top]
  let e : (ℚ × ℚ × ℚ × ℚ) ≃ₗ[ℚ] Module.End ℚ (NullDialgebra (Fin 2 → ℚ)) :=
    { toFun := fun q ↦ mkEnd q.1 q.2.1 q.2.2.1 q.2.2.2
      invFun := fun d ↦ (m11 d, m12 d, m21 d, m22 d)
      map_add' := fun p q ↦
        end_ext_matrix (by simp) (by simp) (by simp) (by simp)
      map_smul' := fun r p ↦
        end_ext_matrix (by simp) (by simp) (by simp) (by simp)
      left_inv := fun p ↦ by simp
      right_inv := fun d ↦ (eq_mkEnd d).symm }
  rw [← e.finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_self]

/-- **Erratum 3(b) (`main.tex:351–360`)**: `NullDialgebra (Fin 2 → ℚ)` is not dialgebra-isomorphic
to any member of $L^1_2$–$L^6_2$, since `e₂ ⊣ e₂ ≠ 0` in every $L^k_2$ whereas `dashv` vanishes
identically on `NullDialgebra`. -/
theorem erratum_thm4_1_nullDialgebra_not_iso_L1_through_L6 (a b c : ℚ) :
    IsEmpty (DialgebraEquiv ℚ (NullDialgebra (Fin 2 → ℚ)) (L1Algebra ℚ a b)) ∧
    IsEmpty (DialgebraEquiv ℚ (NullDialgebra (Fin 2 → ℚ)) (L2Algebra ℚ b c)) ∧
    IsEmpty (DialgebraEquiv ℚ (NullDialgebra (Fin 2 → ℚ)) (L3Algebra ℚ b)) ∧
    IsEmpty (DialgebraEquiv ℚ (NullDialgebra (Fin 2 → ℚ)) (L4Algebra ℚ c)) ∧
    IsEmpty (DialgebraEquiv ℚ (NullDialgebra (Fin 2 → ℚ)) (L5Algebra ℚ a c)) ∧
    IsEmpty (DialgebraEquiv ℚ (NullDialgebra (Fin 2 → ℚ)) (L6Algebra ℚ a)) := by
  have noIso : ∀ {S : Type} [DialgebraRing S] [DialgebraModule ℚ S] [TwoDimBase ℚ S],
      DialgebraRing.dashv (e₂ (K := ℚ) (S := S)) (e₂ (K := ℚ) (S := S)) ≠ 0 →
      IsEmpty (DialgebraEquiv ℚ (NullDialgebra (Fin 2 → ℚ)) S) := by
    intro S _ _ _ hne
    refine ⟨fun φ ↦ hne ?_⟩
    have h0 := φ.map_dashv (φ.symm (e₂ (K := ℚ) (S := S))) (φ.symm (e₂ (K := ℚ) (S := S)))
    rw [NullDialgebra.dashv_eq_zero, map_zero, DialgebraEquiv.apply_symm_apply] at h0
    exact h0.symm
  refine ⟨noIso ?_, noIso ?_, noIso ?_, noIso ?_, noIso ?_, noIso ?_⟩
  · intro h
    have h1 := congrArg (fun z : L1Algebra ℚ a b ↦ z.toInner 1) h
    have he2 : (e₂ (K := ℚ) (S := L1Algebra ℚ a b)).toInner 1 = 1 :=
      coordEquiv_e₂_one (K := ℚ) (S := L1Algebra ℚ a b)
    simp [he2] at h1
  · intro h
    have h1 := congrArg (fun z : L2Algebra ℚ b c ↦ z.toInner 1) h
    have he2 : (e₂ (K := ℚ) (S := L2Algebra ℚ b c)).toInner 1 = 1 :=
      coordEquiv_e₂_one (K := ℚ) (S := L2Algebra ℚ b c)
    simp [he2] at h1
  · intro h
    have h1 := congrArg (fun z : L3Algebra ℚ b ↦ z.toInner 1) h
    have he2 : (e₂ (K := ℚ) (S := L3Algebra ℚ b)).toInner 1 = 1 :=
      coordEquiv_e₂_one (K := ℚ) (S := L3Algebra ℚ b)
    simp [he2] at h1
  · intro h
    have h1 := congrArg (fun z : L4Algebra ℚ c ↦ z.toInner 1) h
    have he2 : (e₂ (K := ℚ) (S := L4Algebra ℚ c)).toInner 1 = 1 :=
      coordEquiv_e₂_one (K := ℚ) (S := L4Algebra ℚ c)
    simp [he2] at h1
  · intro h
    have h1 := congrArg (fun z : L5Algebra ℚ a c ↦ z.toInner 1) h
    have he2 : (e₂ (K := ℚ) (S := L5Algebra ℚ a c)).toInner 1 = 1 :=
      coordEquiv_e₂_one (K := ℚ) (S := L5Algebra ℚ a c)
    simp [he2] at h1
  · intro h
    have h1 := congrArg (fun z : L6Algebra ℚ a ↦ z.toInner 1) h
    have he2 : (e₂ (K := ℚ) (S := L6Algebra ℚ a)).toInner 1 = 1 :=
      coordEquiv_e₂_one (K := ℚ) (S := L6Algebra ℚ a)
    simp [he2] at h1

end ErratumTheorem4_1

/-! ### 4. Table 1 $L^1_2(a, b)$ at `(1, 1, 1)` (`main.tex:368`): Singularity at `b = 0` -/

section ErratumTable1L1

/-- **Erratum 4 (`main.tex:368`)**: for $L^1_2(1, 0)$ at `(1, 1, 1)`, the matrix entries `m11 d`
and `m12 d` are both completely free (`m21 d = 0` and `m22 d = 0`), so
`Module.finrank ℚ (RhoTauSigmaDer ℚ (L1Algebra ℚ 1 0) 1 1 1) = 2`, contradicting Table 1's
formula dividing by `b` and claiming dimension `1`. -/
theorem erratum_table1_L1_one_one_one_at_zero :
    Module.finrank ℚ (RhoTauSigmaDer ℚ (L1Algebra ℚ 1 0) 1 1 1) = 2 := by
  apply finrank_eq_two_of_param _ 1 0 0 0 0 1 0 0 m11 m12
  · intro t₁ t₂; simp
  · intro t₁ t₂; simp
  · intro d
    rw [L1Algebra.mem_rhoTauSigmaDer_iff]
    constructor
    · rintro ⟨h21, hm22, _, _, _, _, _, _, _⟩
      have hm21 : m21 d = 0 := by linear_combination h21
      have hm22' : m22 d = 0 := by linear_combination -hm22
      exact ⟨m11 d, m12 d, by ring, by ring, by rw [hm21]; ring, by rw [hm22']; ring⟩
    · rintro ⟨t₁, t₂, h11, h12, h21, h22⟩
      rw [h11, h12, h21, h22]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end ErratumTable1L1

/-! ### 5. Table 2 $L^4_2(c)$ at `(1, 1, 0)` (`main.tex:426`): Copy-paste error -/

section ErratumTable2L4

/-- **Erratum 5 (`main.tex:426`)**: over any field `K` and for every `c : K`,
`RhoTauSigmaDer K (L4Algebra K c) 1 1 0` consists of scalar matrices `diag(t, t)` and has
dimension `1`, whereas Table 2 line 426 copy-pastes the $L^3_2(b)$ formula of dimension `2` with
an undefined parameter `b`. -/
theorem erratum_table2_L4_one_one_zero_finrank_one_over_field
    {K : Type*} [Field K] (c : K) :
    Module.finrank K (RhoTauSigmaDer K (L4Algebra K c) 1 1 0) = 1 := by
  apply finrank_eq_one_of_param _ 1 0 0 1 m11
  · intro t; simp
  · intro d
    rw [L4Algebra.mem_rhoTauSigmaDer_iff]
    constructor
    · rintro ⟨_, h21, _, h11_22, h12, _, _⟩
      have hm21 : m21 d = 0 := by linear_combination h21
      have hm12 : m12 d = 0 := by linear_combination h12
      have hm22 : m22 d = m11 d := by linear_combination -h11_22
      exact ⟨m11 d, by ring, by rw [hm12]; ring, by rw [hm21]; ring, by rw [hm22]; ring⟩
    · rintro ⟨t, h11, h12, h21, h22⟩
      rw [h11, h12, h21, h22]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Specialization of Erratum 5 to `ℚ` at `c = 1`. -/
theorem erratum_table2_L4_one_one_zero_finrank_one :
    Module.finrank ℚ (RhoTauSigmaDer ℚ (L4Algebra ℚ 1) 1 1 0) = 1 :=
  erratum_table2_L4_one_one_zero_finrank_one_over_field (1 : ℚ)

end ErratumTable2L4

/-! ### 6. Tables 1 & 2 `(0, 1, δ)` (`main.tex:382, 399, 415, 438, 454, 471`): Sign-flip shift -/

section ErratumTablesZeroOneDelta

/-- **Erratum 6(a) (`main.tex:382`)**: on `L1Algebra ℚ 1 1` at `(0, 1, δ)` with `δ = 2`
(`δ ∉ {0, -1}`), `RhoTauSigmaDer ℚ (L1Algebra ℚ 1 1) 0 1 2` has dimension `0`, contradicting
Table 1's claim of dimension `1` for all `δ ∉ {0, 1}`. -/
theorem erratum_tables_L1_zero_one_two_finrank_zero :
    Module.finrank ℚ (RhoTauSigmaDer ℚ (L1Algebra ℚ 1 1) 0 1 2) = 0 := by
  apply finrank_eq_zero_of_eq_zero
  intro d hd
  rw [L1Algebra.mem_rhoTauSigmaDer_iff] at hd
  rcases hd with ⟨h21, h11_22, _, h12, h22, _, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -h11_22 + (2 / 3 : ℚ) * h22
  · linear_combination -h12
  · linear_combination (1 / 2 : ℚ) * h21
  · linear_combination (-1 / 3 : ℚ) * h22

/-- **Erratum 6(b) (`main.tex:382`)**: on `L1Algebra ℚ 1 1` at `δ = -1`,
`RhoTauSigmaDer ℚ (L1Algebra ℚ 1 1) 0 1 (-1)` has dimension `1` (the true nonzero branch
corresponding to the sign-corrected equation `d(p) * q + δ p * d(q) = 0`). -/
theorem erratum_tables_L1_zero_one_neg_one_finrank_one :
    Module.finrank ℚ (RhoTauSigmaDer ℚ (L1Algebra ℚ 1 1) 0 1 (-1)) = 1 := by
  apply finrank_eq_one_of_param _ 1 0 0 1 m22
  · intro t; simp
  · intro d
    rw [L1Algebra.mem_rhoTauSigmaDer_iff]
    constructor
    · rintro ⟨h21, h11_22, _, h12, _, _, _, _, _⟩
      have hm21 : m21 d = 0 := by linear_combination -h21
      have hm12 : m12 d = 0 := by linear_combination -h12
      have hm11 : m11 d = m22 d := by linear_combination -h11_22
      exact ⟨m22 d, by rw [hm11]; ring, by rw [hm12]; ring, by rw [hm21]; ring, by ring⟩
    · rintro ⟨t, h11, h12, h21, h22⟩
      rw [h11, h12, h21, h22]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **Erratum 6(c) (`main.tex:471`)**: on `L6Algebra ℚ 1` at `(0, 1, δ)` with `δ = 2`
(`δ ∉ {0, -1}`), `RhoTauSigmaDer ℚ (L6Algebra ℚ 1) 0 1 2` has dimension `0`, contradicting
Table 2's claim of dimension `2` for all `δ ∉ {0, 1}`. -/
theorem erratum_tables_L6_zero_one_two_finrank_zero :
    Module.finrank ℚ (RhoTauSigmaDer ℚ (L6Algebra ℚ 1) 0 1 2) = 0 := by
  apply finrank_eq_zero_of_eq_zero
  intro d hd
  rw [L6Algebra.mem_rhoTauSigmaDer_iff] at hd
  rcases hd with ⟨h21, _, _, _, h22, h11_22, h12⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-1 / 2 : ℚ) * h11_22 + (1 / 6 : ℚ) * h22
  · linear_combination (1 / 2 : ℚ) * h12
  · linear_combination (1 / 2 : ℚ) * h21
  · linear_combination (-1 / 3 : ℚ) * h22

/-- **Erratum 6(d) (`main.tex:471`)**: on `L6Algebra ℚ 1` at `δ = -1`,
`RhoTauSigmaDer ℚ (L6Algebra ℚ 1) 0 1 (-1)` has dimension `1` (and not `2` as printed in
Table 2). -/
theorem erratum_tables_L6_zero_one_neg_one_finrank_one :
    Module.finrank ℚ (RhoTauSigmaDer ℚ (L6Algebra ℚ 1) 0 1 (-1)) = 1 := by
  apply finrank_eq_one_of_param _ 1 0 0 1 m22
  · intro t; simp
  · intro d
    rw [L6Algebra.mem_rhoTauSigmaDer_iff]
    constructor
    · rintro ⟨h21, _, _, _, _, h11_22, h12⟩
      have hm21 : m21 d = 0 := by linear_combination -h21
      have hm12 : m12 d = 0 := by linear_combination -h12
      have hm11 : m11 d = m22 d := by linear_combination h11_22
      exact ⟨m22 d, by rw [hm11]; ring, by rw [hm12]; ring, by rw [hm21]; ring, by ring⟩
    · rintro ⟨t, h11, h12, h21, h22⟩
      rw [h11, h12, h21, h22]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end ErratumTablesZeroOneDelta

end Papers.arxiv_2411_05716

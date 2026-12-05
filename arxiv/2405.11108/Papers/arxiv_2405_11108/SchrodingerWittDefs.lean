module

public import Papers.arxiv_2405_11108.WittAB

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Deformative Schrödinger-Witt Algebras $\mathcal{W}(a, b, s)$ and $\mathcal{W}$

Constructs the deformative Schrödinger-Witt Lie algebra `SchrodingerWitt a b s`
($\mathcal{W}(a, b, s)$) for `a, b : ℂ` and `s ∈ {0, 1/2}` on three copies of
`AddMonoidAlgebra ℂ ℤ`, establishes `equivHalf : W(a+1, b, 0) ≃ₗ⁅ℂ⁆ W(a, b, 1/2)` (`[jt20]`),
embeds `WittAB a b` as a Lie subalgebra (`subalgebraHom`), endows `SchrodingerWitt a b sHalf` with
its doubled `ℤ`-indexed $\frac{1}{2}\mathbb{Z}$-grading `halfGrading`, and constructs the
commutative associative algebra $\mathcal{W}$ (`commMul`) and its mutations (`mutationMul`),
proving that every mutation yields a transposed Poisson structure on `SchrodingerWitt a (-1) s`.

## Main declarations

- `Papers.arxiv_2405_11108.sZero`, `sHalf`, `twoShift`.
- `Papers.arxiv_2405_11108.SchrodingerWitt`, `SchrodingerWitt.L`, `SchrodingerWitt.I`,
  `SchrodingerWitt.Y`, `SchrodingerWitt.basis`, `SchrodingerWitt.linearMap_ext`,
  `SchrodingerWitt.lie_L_L`, `SchrodingerWitt.lie_L_I`, `SchrodingerWitt.lie_L_Y`,
  `SchrodingerWitt.lie_Y_Y`, `SchrodingerWitt.lie_I_I`, `SchrodingerWitt.lie_I_Y`.
- `Papers.arxiv_2405_11108.SchrodingerWitt.equivHalf`: Lie isomorphism
  `W(a + 1, b, 0) ≃ₗ⁅ℂ⁆ W(a, b, 1/2)` (`main.tex:460`).
- `Papers.arxiv_2405_11108.SchrodingerWitt.subalgebraHom`: Lie embedding
  `WittAB a b →ₗ⁅ℂ⁆ SchrodingerWitt a b s` (`main.tex:475-476`).
- `Papers.arxiv_2405_11108.SchrodingerWitt.halfGrading`,
  `SchrodingerWitt.instGradedLieAlgebra`: $\frac{1}{2}\mathbb{Z}$-grading (`main.tex:461-467`).
- `Papers.arxiv_2405_11108.SchrodingerWitt.commMul`,
  `SchrodingerWitt.mutationMul`, `SchrodingerWitt.isTransposedPoissonMul_mutationMul`.

## Source correspondence

From `main.tex` (`\section{... \mathcal{W}(a,b,s)}`):
- Defining brackets (`main.tex:446-454`): `SchrodingerWitt` and `lie_*` lemmas.
- Isomorphism `\cite{jt20}` (`main.tex:460`): `SchrodingerWitt.equivHalf`.
- $\frac{1}{2}\mathbb{Z}$-grading (`main.tex:461-467`): `SchrodingerWitt.halfGrading`.
- Subalgebra $\mathcal{W}(a, b)$ (`main.tex:475-476`): `SchrodingerWitt.subalgebraHom`.
- Commutative associative algebra $\mathcal{W}$ (`main.tex:779-785`) and mutations
  (`main.tex:858-861, 863-866`): `SchrodingerWitt.commMul`, `SchrodingerWitt.mutationMul`,
  `SchrodingerWitt.isTransposedPoissonMul_mutationMul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_11108

open scoped DirectSum

/-- The shift parameter `0 ∈ {0, 1/2}`. -/
@[expose] def sZero : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹} :=
  ⟨0, Or.inl rfl⟩

/-- The shift parameter `1/2 ∈ {0, 1/2}`. -/
@[expose] noncomputable def sHalf : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹} :=
  ⟨(2 : ℂ)⁻¹, Or.inr rfl⟩

/-- The integer shift `2s ∈ {0, 1}` associated to `s ∈ {0, 1/2}`. -/
@[expose] noncomputable def twoShift (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}) : ℤ :=
  if s.1 = 0 then 0 else 1

@[simp]
theorem twoShift_sZero : twoShift sZero = 0 := by simp [twoShift, sZero]

@[simp]
theorem twoShift_sHalf : twoShift sHalf = 1 := by simp [twoShift, sHalf]

@[simp]
theorem twoShift_cast (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}) :
    (twoShift s : ℂ) = 2 * s.1 := by
  rcases s with ⟨s, rfl | rfl⟩
  · simp [twoShift]
  · simp [twoShift]

/-- The deformative Schrödinger-Witt Lie algebra `W(a, b, s)` (`a, b : ℂ`, `s ∈ {0, 1/2}`),
realized on three copies `(lVal, iVal, yVal)` of `AddMonoidAlgebra ℂ ℤ`, where `Y m` represents
the generator `Y_{m + s}`. -/
@[ext]
structure SchrodingerWitt (a b : ℂ) (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}) where
  /-- `L`-component in `ℂ[ℤ]`. -/
  lVal : AddMonoidAlgebra ℂ ℤ
  /-- `I`-component in `ℂ[ℤ]`. -/
  iVal : AddMonoidAlgebra ℂ ℤ
  /-- `Y`-component in `ℂ[ℤ]` (where index `m : ℤ` corresponds to `Y_{m + s}`). -/
  yVal : AddMonoidAlgebra ℂ ℤ

namespace SchrodingerWitt

section LinearStructure

variable {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}

noncomputable instance instAddCommGroup : AddCommGroup (SchrodingerWitt a b s) where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.lVal + y.lVal, x.iVal + y.iVal, x.yVal + y.yVal⟩
  neg x := ⟨-x.lVal, -x.iVal, -x.yVal⟩
  sub x y := ⟨x.lVal - y.lVal, x.iVal - y.iVal, x.yVal - y.yVal⟩
  nsmul n x := ⟨n • x.lVal, n • x.iVal, n • x.yVal⟩
  zsmul z x := ⟨z • x.lVal, z • x.iVal, z • x.yVal⟩
  add_assoc _ _ _ := SchrodingerWitt.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := SchrodingerWitt.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := SchrodingerWitt.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero x := SchrodingerWitt.ext (zero_nsmul x.lVal) (zero_nsmul x.iVal) (zero_nsmul x.yVal)
  nsmul_succ k x :=
    SchrodingerWitt.ext (succ_nsmul x.lVal k) (succ_nsmul x.iVal k) (succ_nsmul x.yVal k)
  zsmul_zero' x := SchrodingerWitt.ext (zero_zsmul x.lVal) (zero_zsmul x.iVal) (zero_zsmul x.yVal)
  zsmul_succ' k x :=
    SchrodingerWitt.ext (SubNegMonoid.zsmul_succ' k x.lVal) (SubNegMonoid.zsmul_succ' k x.iVal)
      (SubNegMonoid.zsmul_succ' k x.yVal)
  zsmul_neg' k x :=
    SchrodingerWitt.ext (SubNegMonoid.zsmul_neg' k x.lVal) (SubNegMonoid.zsmul_neg' k x.iVal)
      (SubNegMonoid.zsmul_neg' k x.yVal)
  neg_add_cancel _ :=
    SchrodingerWitt.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := SchrodingerWitt.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ :=
    SchrodingerWitt.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

noncomputable instance instInhabited : Inhabited (SchrodingerWitt a b s) := ⟨0⟩

noncomputable instance instModule : Module ℂ (SchrodingerWitt a b s) where
  smul r x := ⟨r • x.lVal, r • x.iVal, r • x.yVal⟩
  one_smul _ := SchrodingerWitt.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := SchrodingerWitt.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := SchrodingerWitt.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := SchrodingerWitt.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := SchrodingerWitt.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul x := SchrodingerWitt.ext (zero_smul ℂ x.lVal) (zero_smul ℂ x.iVal) (zero_smul ℂ x.yVal)

@[simp] theorem zero_lVal : (0 : SchrodingerWitt a b s).lVal = 0 := rfl
@[simp] theorem zero_iVal : (0 : SchrodingerWitt a b s).iVal = 0 := rfl
@[simp] theorem zero_yVal : (0 : SchrodingerWitt a b s).yVal = 0 := rfl
@[simp] theorem add_lVal (x y : SchrodingerWitt a b s) : (x + y).lVal = x.lVal + y.lVal := rfl
@[simp] theorem add_iVal (x y : SchrodingerWitt a b s) : (x + y).iVal = x.iVal + y.iVal := rfl
@[simp] theorem add_yVal (x y : SchrodingerWitt a b s) : (x + y).yVal = x.yVal + y.yVal := rfl
@[simp] theorem neg_lVal (x : SchrodingerWitt a b s) : (-x).lVal = -x.lVal := rfl
@[simp] theorem neg_iVal (x : SchrodingerWitt a b s) : (-x).iVal = -x.iVal := rfl
@[simp] theorem neg_yVal (x : SchrodingerWitt a b s) : (-x).yVal = -x.yVal := rfl
@[simp] theorem sub_lVal (x y : SchrodingerWitt a b s) : (x - y).lVal = x.lVal - y.lVal := rfl
@[simp] theorem sub_iVal (x y : SchrodingerWitt a b s) : (x - y).iVal = x.iVal - y.iVal := rfl
@[simp] theorem sub_yVal (x y : SchrodingerWitt a b s) : (x - y).yVal = x.yVal - y.yVal := rfl
@[simp] theorem smul_lVal (r : ℂ) (x : SchrodingerWitt a b s) :
    (r • x).lVal = r • x.lVal := rfl
@[simp] theorem smul_iVal (r : ℂ) (x : SchrodingerWitt a b s) :
    (r • x).iVal = r • x.iVal := rfl
@[simp] theorem smul_yVal (r : ℂ) (x : SchrodingerWitt a b s) :
    (r • x).yVal = r • x.yVal := rfl

variable (a b s)

/-- Canonical `ℂ`-linear equivalence `(ℂ[ℤ] × ℂ[ℤ] × ℂ[ℤ]) ≃ₗ[ℂ] SchrodingerWitt a b s`. -/
@[expose] noncomputable def ofTriple :
    (AddMonoidAlgebra ℂ ℤ × (AddMonoidAlgebra ℂ ℤ × AddMonoidAlgebra ℂ ℤ)) ≃ₗ[ℂ]
      SchrodingerWitt a b s where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  invFun x := (x.lVal, (x.iVal, x.yVal))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Basis generator `L_m` of `W(a, b, s)`. -/
@[expose] noncomputable def L (m : ℤ) : SchrodingerWitt a b s :=
  ⟨AddMonoidAlgebra.single m 1, 0, 0⟩

/-- Basis generator `I_m` of `W(a, b, s)`. -/
@[expose] noncomputable def I (m : ℤ) : SchrodingerWitt a b s :=
  ⟨0, AddMonoidAlgebra.single m 1, 0⟩

/-- Basis generator `Y_{m + s}` of `W(a, b, s)`. -/
@[expose] noncomputable def Y (m : ℤ) : SchrodingerWitt a b s :=
  ⟨0, 0, AddMonoidAlgebra.single m 1⟩

@[simp] theorem L_lVal (m : ℤ) : (L a b s m).lVal = AddMonoidAlgebra.single m 1 := rfl
@[simp] theorem L_iVal (m : ℤ) : (L a b s m).iVal = 0 := rfl
@[simp] theorem L_yVal (m : ℤ) : (L a b s m).yVal = 0 := rfl
@[simp] theorem I_lVal (m : ℤ) : (I a b s m).lVal = 0 := rfl
@[simp] theorem I_iVal (m : ℤ) : (I a b s m).iVal = AddMonoidAlgebra.single m 1 := rfl
@[simp] theorem I_yVal (m : ℤ) : (I a b s m).yVal = 0 := rfl
@[simp] theorem Y_lVal (m : ℤ) : (Y a b s m).lVal = 0 := rfl
@[simp] theorem Y_iVal (m : ℤ) : (Y a b s m).iVal = 0 := rfl
@[simp] theorem Y_yVal (m : ℤ) : (Y a b s m).yVal = AddMonoidAlgebra.single m 1 := rfl

/-- Canonical `(ℤ ⊕ ℤ ⊕ ℤ)`-indexed `ℂ`-basis of `SchrodingerWitt a b s`. -/
noncomputable def basis : Module.Basis (ℤ ⊕ ℤ ⊕ ℤ) ℂ (SchrodingerWitt a b s) :=
  ((AddMonoidAlgebra.basis ℤ ℂ).prod
    ((AddMonoidAlgebra.basis ℤ ℂ).prod (AddMonoidAlgebra.basis ℤ ℂ))).map (ofTriple a b s)

@[simp] theorem basis_inl (m : ℤ) : basis a b s (Sum.inl m) = L a b s m := by
  simp [basis, ofTriple, L]

@[simp] theorem basis_inr_inl (m : ℤ) : basis a b s (Sum.inr (Sum.inl m)) = I a b s m := by
  simp [basis, ofTriple, I]

@[simp] theorem basis_inr_inr (m : ℤ) : basis a b s (Sum.inr (Sum.inr m)) = Y a b s m := by
  simp [basis, ofTriple, Y]

/-- Two `ℂ`-linear maps out of `SchrodingerWitt a b s` agree iff they agree on `L m`, `I m`, and
`Y m`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {φ ψ : SchrodingerWitt a b s →ₗ[ℂ] M}
    (hL : ∀ m : ℤ, φ (L a b s m) = ψ (L a b s m))
    (hI : ∀ m : ℤ, φ (I a b s m) = ψ (I a b s m))
    (hY : ∀ m : ℤ, φ (Y a b s m) = ψ (Y a b s m)) : φ = ψ := by
  apply (basis a b s).ext
  rintro (m | (m | m))
  · simpa [basis_inl] using hL m
  · simpa [basis_inr_inl] using hI m
  · simpa [basis_inr_inr] using hY m

end LinearStructure

section LieStructure

variable {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}

/-- Shift monomial `e_{2s}` in `AddMonoidAlgebra ℂ ℤ`. -/
@[expose] noncomputable def shiftMon (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}) :
    AddMonoidAlgebra ℂ ℤ :=
  AddMonoidAlgebra.single (twoShift s) 1

@[simp]
theorem shiftMon_sZero : shiftMon sZero = 1 := by
  rw [shiftMon, twoShift_sZero, ← AddMonoidAlgebra.one_def]

@[simp]
theorem shiftMon_sHalf : shiftMon sHalf = AddMonoidAlgebra.single (1 : ℤ) 1 := by
  rw [shiftMon, twoShift_sHalf]

private lemma eulerDeriv_shiftMon (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}) :
    eulerDeriv (shiftMon s) = (2 * s.1) • shiftMon s := by
  rw [shiftMon, eulerDeriv_single, twoShift_cast]

private lemma eulerDeriv_algMap (r : ℂ) :
    eulerDeriv (algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) r) = 0 := by
  have h1 : algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) r = r • AddMonoidAlgebra.single (0 : ℤ) 1 := by
    rw [Algebra.algebraMap_eq_smul_one]; rfl
  rw [h1, map_smul, eulerDeriv_single, Int.cast_zero, zero_smul, smul_zero]

private lemma wittABAction_add_l (c₁ b₁ : ℂ) (f₁ f₂ g : AddMonoidAlgebra ℂ ℤ) :
    WittAB.wittABAction c₁ b₁ (f₁ + f₂) g =
      WittAB.wittABAction c₁ b₁ f₁ g + WittAB.wittABAction c₁ b₁ f₂ g := by
  simp only [WittAB.wittABAction_def, add_mul, map_add, smul_add]; abel

private lemma wittABAction_add_r (c₁ b₁ : ℂ) (f g₁ g₂ : AddMonoidAlgebra ℂ ℤ) :
    WittAB.wittABAction c₁ b₁ f (g₁ + g₂) =
      WittAB.wittABAction c₁ b₁ f g₁ + WittAB.wittABAction c₁ b₁ f g₂ := by
  simp only [WittAB.wittABAction_def, map_add, mul_add, smul_add]; abel

private lemma wittABAction_smul_l (c₁ b₁ r : ℂ) (f g : AddMonoidAlgebra ℂ ℤ) :
    WittAB.wittABAction c₁ b₁ (r • f) g = r • WittAB.wittABAction c₁ b₁ f g := by
  simp only [WittAB.wittABAction_def, smul_mul_assoc, map_smul, smul_comm _ r, smul_add]

private lemma wittABAction_smul_r (c₁ b₁ r : ℂ) (f g : AddMonoidAlgebra ℂ ℤ) :
    WittAB.wittABAction c₁ b₁ f (r • g) = r • WittAB.wittABAction c₁ b₁ f g := by
  simp only [WittAB.wittABAction_def, map_smul, mul_smul_comm, smul_comm _ r, smul_add]

/-- Lie bracket on `SchrodingerWitt a b s`. -/
noncomputable instance instBracket :
    Bracket (SchrodingerWitt a b s) (SchrodingerWitt a b s) where
  bracket x y :=
    ⟨x.lVal * eulerDeriv y.lVal - y.lVal * eulerDeriv x.lVal,
      WittAB.wittABAction a b x.lVal y.iVal - WittAB.wittABAction a b y.lVal x.iVal +
        (x.yVal * eulerDeriv y.yVal - y.yVal * eulerDeriv x.yVal) * shiftMon s,
      WittAB.wittABAction (s.1 + a / 2) ((b - 1) / 2) x.lVal y.yVal -
        WittAB.wittABAction (s.1 + a / 2) ((b - 1) / 2) y.lVal x.yVal⟩

@[simp] theorem lie_lVal (x y : SchrodingerWitt a b s) :
    (⁅x, y⁆).lVal = x.lVal * eulerDeriv y.lVal - y.lVal * eulerDeriv x.lVal := rfl

@[simp] theorem lie_iVal (x y : SchrodingerWitt a b s) :
    (⁅x, y⁆).iVal = WittAB.wittABAction a b x.lVal y.iVal -
      WittAB.wittABAction a b y.lVal x.iVal +
      (x.yVal * eulerDeriv y.yVal - y.yVal * eulerDeriv x.yVal) * shiftMon s := rfl

@[simp] theorem lie_yVal (x y : SchrodingerWitt a b s) :
    (⁅x, y⁆).yVal = WittAB.wittABAction (s.1 + a / 2) ((b - 1) / 2) x.lVal y.yVal -
      WittAB.wittABAction (s.1 + a / 2) ((b - 1) / 2) y.lVal x.yVal := rfl

noncomputable instance instLieRing : LieRing (SchrodingerWitt a b s) where
  add_lie _ _ _ := SchrodingerWitt.ext
    (by simp only [add_lVal, lie_lVal, add_mul, map_add, mul_add]; abel)
    (by simp only [add_iVal, lie_iVal, add_lVal, add_yVal, wittABAction_add_l,
        wittABAction_add_r, map_add]; ring)
    (by simp only [add_yVal, lie_yVal, add_lVal, wittABAction_add_l, wittABAction_add_r]; abel)
  lie_add _ _ _ := SchrodingerWitt.ext
    (by simp only [add_lVal, lie_lVal, add_mul, map_add, mul_add]; abel)
    (by simp only [add_iVal, lie_iVal, add_lVal, add_yVal, wittABAction_add_l,
        wittABAction_add_r, map_add]; ring)
    (by simp only [add_yVal, lie_yVal, add_lVal, wittABAction_add_l, wittABAction_add_r]; abel)
  lie_self _ := SchrodingerWitt.ext (sub_self _)
    (by simp only [lie_iVal, sub_self, zero_mul, add_zero, zero_iVal]) (sub_self _)
  leibniz_lie x y z := by
    have hD := isMulDerivation_eulerDeriv
    have hmul : ∀ u v : AddMonoidAlgebra ℂ ℤ,
        eulerDeriv (u * v) = u * eulerDeriv v + v * eulerDeriv u := fun u v ↦ by
      simpa only [smul_eq_mul, add_comm] using hD u v
    have htwo : (2 : AddMonoidAlgebra ℂ ℤ) = algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) 2 :=
      (map_ofNat (algebraMap ℂ (AddMonoidAlgebra ℂ ℤ)) 2).symm
    have ha_eq : algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) a = 2 * algebraMap ℂ _ (a / 2) := by
      rw [htwo, ← map_mul]; congr 1; ring
    have hb_eq : algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) b =
        2 * algebraMap ℂ _ ((b - 1) / 2) + 1 := by
      conv_lhs => rw [show b = 2 * ((b - 1) / 2) + 1 by ring]
      rw [map_add, map_mul, map_ofNat, map_one]
    have h2s : algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) (2 * s.1) = 2 * algebraMap ℂ _ s.1 := by
      rw [map_mul, map_ofNat]
    refine SchrodingerWitt.ext ?_ ?_ ?_
    · simp only [lie_lVal, add_lVal, map_sub, hmul]
      ring
    · simp only [lie_iVal, add_iVal, lie_lVal, lie_yVal, WittAB.wittABAction_def, map_sub,
        map_add, hmul, eulerDeriv_shiftMon, Algebra.smul_def, eulerDeriv_algMap, mul_zero,
        add_zero]
      rw [ha_eq, hb_eq, h2s]
      ring
    · simp only [lie_yVal, add_yVal, lie_lVal, WittAB.wittABAction_def, map_sub, map_add,
        hmul, Algebra.smul_def, eulerDeriv_algMap, mul_zero, add_zero]
      ring

noncomputable instance instLieAlgebra : LieAlgebra ℂ (SchrodingerWitt a b s) where
  lie_smul r x y := SchrodingerWitt.ext
    (by simp only [smul_lVal, lie_lVal, map_smul, mul_smul_comm, smul_mul_assoc, smul_sub])
    (by simp only [smul_iVal, lie_iVal, smul_lVal, smul_yVal, wittABAction_smul_l,
          wittABAction_smul_r, map_smul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
        congr 1
        rw [← smul_sub, smul_mul_assoc])
    (by simp only [smul_yVal, lie_yVal, smul_lVal, wittABAction_smul_l, wittABAction_smul_r,
        smul_sub])

@[simp]
theorem lie_L_L (m n : ℤ) :
    ⁅L a b s m, L a b s n⁆ = ((n : ℂ) - m) • L a b s (m + n) := by
  apply SchrodingerWitt.ext
  · simp only [lie_lVal, L_lVal, eulerDeriv_single, mul_smul_comm,
      AddMonoidAlgebra.single_mul_single, one_mul, add_comm n m, smul_lVal]
    rw [sub_smul]
  · simp [WittAB.wittABAction_def]
  · simp [WittAB.wittABAction_def]

@[simp]
theorem lie_L_I (m n : ℤ) :
    ⁅L a b s m, I a b s n⁆ = ((n : ℂ) + b * m + a) • I a b s (m + n) := by
  apply SchrodingerWitt.ext
  · simp
  · simp only [lie_iVal, L_lVal, I_iVal, I_lVal, L_yVal, I_yVal, WittAB.wittABAction_def,
      map_zero, mul_zero, smul_zero, add_zero, sub_zero, zero_mul, eulerDeriv_single,
      mul_smul_comm, smul_mul_assoc, smul_smul, AddMonoidAlgebra.single_mul_single, one_mul,
      smul_iVal, add_assoc]
    rw [add_smul, add_smul]
  · simp [WittAB.wittABAction_def]

@[simp]
theorem lie_I_L (m n : ℤ) :
    ⁅I a b s m, L a b s n⁆ = -(((m : ℂ) + b * n + a) • I a b s (m + n)) := by
  rw [← lie_skew, lie_L_I, add_comm n m]

@[simp]
theorem lie_L_Y (m n : ℤ) :
    ⁅L a b s m, Y a b s n⁆ =
      ((n : ℂ) + s.1 + ((b - 1) * m + a) / 2) • Y a b s (m + n) := by
  apply SchrodingerWitt.ext
  · simp
  · simp [WittAB.wittABAction_def]
  · simp only [lie_yVal, L_lVal, Y_yVal, Y_lVal, L_yVal, WittAB.wittABAction_def, map_zero,
      mul_zero, smul_zero, add_zero, sub_zero, eulerDeriv_single, mul_smul_comm,
      smul_mul_assoc, smul_smul, AddMonoidAlgebra.single_mul_single, one_mul, smul_yVal]
    rw [← add_smul, ← add_smul]
    congr 1
    ring

@[simp]
theorem lie_Y_L (m n : ℤ) :
    ⁅Y a b s m, L a b s n⁆ =
      -(((m : ℂ) + s.1 + ((b - 1) * n + a) / 2) • Y a b s (m + n)) := by
  rw [← lie_skew, lie_L_Y, add_comm n m]

@[simp]
theorem lie_Y_Y (m n : ℤ) :
    ⁅Y a b s m, Y a b s n⁆ = ((n : ℂ) - m) • I a b s (m + n + twoShift s) := by
  apply SchrodingerWitt.ext
  · simp
  · simp only [lie_iVal, Y_lVal, Y_iVal, Y_yVal, WittAB.wittABAction_def, map_zero, mul_zero,
      smul_zero, add_zero, sub_self, zero_add, eulerDeriv_single, mul_smul_comm, smul_mul_assoc,
      sub_mul, AddMonoidAlgebra.single_mul_single, one_mul, shiftMon, smul_iVal, I_iVal]
    rw [add_comm n m, ← sub_smul]
  · simp [WittAB.wittABAction_def]

@[simp] theorem lie_I_I (m n : ℤ) : ⁅I a b s m, I a b s n⁆ = 0 := by
  apply SchrodingerWitt.ext <;> simp [WittAB.wittABAction_def]

@[simp] theorem lie_I_Y (m n : ℤ) : ⁅I a b s m, Y a b s n⁆ = 0 := by
  apply SchrodingerWitt.ext <;> simp [WittAB.wittABAction_def]

@[simp] theorem lie_Y_I (m n : ℤ) : ⁅Y a b s m, I a b s n⁆ = 0 := by
  apply SchrodingerWitt.ext <;> simp [WittAB.wittABAction_def]

end LieStructure

section IsomorphismAndSubalgebra

variable (a b : ℂ)

/-- Canonical Lie isomorphism `W(a + 1, b, 0) ≃ₗ⁅ℂ⁆ W(a, b, 1/2)` (`[jt20]`, `main.tex:460`):
`L_m ↦ L_m`, `I_n ↦ I_{n + 1}`, `Y_n ↦ Y_{n + 1/2}`. -/
@[expose] noncomputable def equivHalf :
    SchrodingerWitt (a + 1) b sZero ≃ₗ⁅ℂ⁆ SchrodingerWitt a b sHalf where
  toFun x := ⟨x.lVal, x.iVal * AddMonoidAlgebra.single (1 : ℤ) 1, x.yVal⟩
  invFun y := ⟨y.lVal, y.iVal * AddMonoidAlgebra.single (-1 : ℤ) 1, y.yVal⟩
  left_inv x := by
    have h1m1 : AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) *
        AddMonoidAlgebra.single (-1 : ℤ) 1 = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
        ← AddMonoidAlgebra.one_def]
    apply SchrodingerWitt.ext
    · rfl
    · dsimp only
      rw [mul_assoc, h1m1, mul_one]
    · rfl
  right_inv y := by
    have hm11 : AddMonoidAlgebra.single (-1 : ℤ) (1 : ℂ) *
        AddMonoidAlgebra.single (1 : ℤ) 1 = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
        ← AddMonoidAlgebra.one_def]
    apply SchrodingerWitt.ext
    · rfl
    · dsimp only
      rw [mul_assoc, hm11, mul_one]
    · rfl
  map_add' _ _ := SchrodingerWitt.ext rfl (add_mul _ _ _) rfl
  map_smul' _ _ := by
    apply SchrodingerWitt.ext
    · rfl
    · simp only [smul_iVal, RingHom.id_apply, smul_mul_assoc]
    · rfl
  map_lie' {x y} := by
    have hD := isMulDerivation_eulerDeriv
    have hmul : ∀ u v : AddMonoidAlgebra ℂ ℤ,
        eulerDeriv (u * v) = u * eulerDeriv v + v * eulerDeriv u := fun u v ↦ by
      simpa only [smul_eq_mul, add_comm] using hD u v
    apply SchrodingerWitt.ext
    · rfl
    · change (WittAB.wittABAction (a + 1) b x.lVal y.iVal -
          WittAB.wittABAction (a + 1) b y.lVal x.iVal +
          (x.yVal * eulerDeriv y.yVal - y.yVal * eulerDeriv x.yVal) * shiftMon sZero) *
          AddMonoidAlgebra.single (1 : ℤ) 1 =
        WittAB.wittABAction a b x.lVal (y.iVal * AddMonoidAlgebra.single (1 : ℤ) 1) -
          WittAB.wittABAction a b y.lVal (x.iVal * AddMonoidAlgebra.single (1 : ℤ) 1) +
          (x.yVal * eulerDeriv y.yVal - y.yVal * eulerDeriv x.yVal) * shiftMon sHalf
      simp only [WittAB.wittABAction_def, shiftMon_sZero, shiftMon_sHalf, mul_one, hmul,
        eulerDeriv_single, Int.cast_one, Algebra.smul_def, map_add, map_one]
      ring
    · have hsum : sZero.1 + (a + 1) / 2 = sHalf.1 + a / 2 := by
        simp only [sZero, sHalf]; ring
      change WittAB.wittABAction (sZero.1 + (a + 1) / 2) ((b - 1) / 2) x.lVal y.yVal -
          WittAB.wittABAction (sZero.1 + (a + 1) / 2) ((b - 1) / 2) y.lVal x.yVal =
        WittAB.wittABAction (sHalf.1 + a / 2) ((b - 1) / 2) x.lVal y.yVal -
          WittAB.wittABAction (sHalf.1 + a / 2) ((b - 1) / 2) y.lVal x.yVal
      rw [hsum]

theorem equivHalf_apply (x : SchrodingerWitt (a + 1) b sZero) :
    equivHalf a b x = ⟨x.lVal, x.iVal * AddMonoidAlgebra.single (1 : ℤ) 1, x.yVal⟩ := rfl

theorem equivHalf_symm_apply (y : SchrodingerWitt a b sHalf) :
    (equivHalf a b).symm y = ⟨y.lVal, y.iVal * AddMonoidAlgebra.single (-1 : ℤ) 1, y.yVal⟩ := rfl

@[simp]
theorem equivHalf_L (m : ℤ) : equivHalf a b (L (a + 1) b sZero m) = L a b sHalf m := by
  apply SchrodingerWitt.ext
  · rfl
  · rw [equivHalf_apply, L_iVal, zero_mul, L_iVal]
  · rfl

@[simp]
theorem equivHalf_I (n : ℤ) : equivHalf a b (I (a + 1) b sZero n) = I a b sHalf (n + 1) := by
  apply SchrodingerWitt.ext
  · rfl
  · simp only [equivHalf_apply, I_iVal, AddMonoidAlgebra.single_mul_single, one_mul]
  · rfl

@[simp]
theorem equivHalf_Y (n : ℤ) : equivHalf a b (Y (a + 1) b sZero n) = Y a b sHalf n := by
  apply SchrodingerWitt.ext
  · rfl
  · rw [equivHalf_apply, Y_iVal, zero_mul, Y_iVal]
  · rfl

@[simp]
theorem equivHalf_symm_L (m : ℤ) :
    (equivHalf a b).symm (L a b sHalf m) = L (a + 1) b sZero m := by
  apply SchrodingerWitt.ext
  · rfl
  · rw [equivHalf_symm_apply, L_iVal, zero_mul, L_iVal]
  · rfl

@[simp]
theorem equivHalf_symm_I (n : ℤ) :
    (equivHalf a b).symm (I a b sHalf n) = I (a + 1) b sZero (n - 1) := by
  apply SchrodingerWitt.ext
  · rfl
  · simp only [equivHalf_symm_apply, I_iVal, AddMonoidAlgebra.single_mul_single, one_mul,
      sub_eq_add_neg]
  · rfl

@[simp]
theorem equivHalf_symm_Y (n : ℤ) :
    (equivHalf a b).symm (Y a b sHalf n) = Y (a + 1) b sZero n := by
  apply SchrodingerWitt.ext
  · rfl
  · rw [equivHalf_symm_apply, Y_iVal, zero_mul, Y_iVal]
  · rfl

/-- Canonical Lie algebra embedding `WittAB a b →ₗ⁅ℂ⁆ SchrodingerWitt a b s`
(`main.tex:475-476`). -/
@[expose] noncomputable def subalgebraHom (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}) :
    WittAB a b →ₗ⁅ℂ⁆ SchrodingerWitt a b s where
  toFun x := ⟨x.lVal, x.iVal, 0⟩
  map_add' _ _ := SchrodingerWitt.ext rfl rfl (add_zero 0).symm
  map_smul' r _ := by
    apply SchrodingerWitt.ext
    · rfl
    · rfl
    · simp only [smul_yVal, RingHom.id_apply, smul_zero]
  map_lie' {x y} := by
    apply SchrodingerWitt.ext
    · simp
    · simp
    · simp [WittAB.wittABAction_def]

@[simp]
theorem subalgebraHom_L (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}) (m : ℤ) :
    subalgebraHom a b s (WittAB.L a b m) = L a b s m := rfl

@[simp]
theorem subalgebraHom_I (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}) (m : ℤ) :
    subalgebraHom a b s (WittAB.I a b m) = I a b s m := rfl

theorem subalgebraHom_injective (s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}) :
    Function.Injective (subalgebraHom a b s) := by
  intro x y h
  exact WittAB.ext (congrArg lVal h) (congrArg iVal h)

end IsomorphismAndSubalgebra

section Grading

variable (a b : ℂ)

/-- The $\frac{1}{2}\mathbb{Z}$-grading of `SchrodingerWitt a b sHalf`, indexed via `2 • _ : ℤ`
so degree `2 * n` is `M_n = ⟨L_n, I_n⟩` and degree `2 * n + 1` is `M_{n + 1/2} = ⟨Y_{n + 1/2}⟩`
(`main.tex:461-467`). -/
noncomputable def halfGrading (d : ℤ) : Submodule ℂ (SchrodingerWitt a b sHalf) where
  carrier := {x | ∀ k : ℤ, (2 * k ≠ d → x.lVal.coeff k = 0 ∧ x.iVal.coeff k = 0) ∧
    (2 * k + 1 ≠ d → x.yVal.coeff k = 0)}
  zero_mem' _ := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩
  add_mem' hx hy k :=
    ⟨fun hk ↦ ⟨by simp [(hx k).1 hk |>.1, (hy k).1 hk |>.1],
        by simp [(hx k).1 hk |>.2, (hy k).1 hk |>.2]⟩,
      fun hk ↦ by simp [(hx k).2 hk, (hy k).2 hk]⟩
  smul_mem' r _ hx k :=
    ⟨fun hk ↦ ⟨by simp [(hx k).1 hk |>.1], by simp [(hx k).1 hk |>.2]⟩,
      fun hk ↦ by simp [(hx k).2 hk]⟩

@[simp]
theorem mem_halfGrading_iff {d : ℤ} {x : SchrodingerWitt a b sHalf} :
    x ∈ halfGrading a b d ↔
      ∀ k : ℤ, (2 * k ≠ d → x.lVal.coeff k = 0 ∧ x.iVal.coeff k = 0) ∧
        (2 * k + 1 ≠ d → x.yVal.coeff k = 0) := Iff.rfl

theorem L_mem_halfGrading (n : ℤ) : L a b sHalf n ∈ halfGrading a b (2 * n) := fun k ↦
  ⟨fun hk ↦ ⟨by
      have hkn : n ≠ k := fun h ↦ hk (by omega)
      simp [hkn],
    by simp⟩,
  fun _ ↦ by simp⟩

theorem I_mem_halfGrading (n : ℤ) : I a b sHalf n ∈ halfGrading a b (2 * n) := fun k ↦
  ⟨fun hk ↦ ⟨by simp, by
      have hkn : n ≠ k := fun h ↦ hk (by omega)
      simp [hkn]⟩,
  fun _ ↦ by simp⟩

theorem Y_mem_halfGrading (n : ℤ) : Y a b sHalf n ∈ halfGrading a b (2 * n + 1) := fun k ↦
  ⟨fun _ ↦ ⟨by simp, by simp⟩,
  fun hk ↦ by
    have hkn : n ≠ k := fun h ↦ hk (by omega)
    simp [hkn]⟩

private lemma schrodinger_eq_coeff_sum {a b : ℂ} (x : SchrodingerWitt a b sHalf) :
    x = (x.lVal.coeff.sum fun k c ↦ c • L a b sHalf k) +
        (x.iVal.coeff.sum fun k c ↦ c • I a b sHalf k) +
        (x.yVal.coeff.sum fun k c ↦ c • Y a b sHalf k) := by
  have hsum_l0 : ∀ (s : Finset ℤ) (f : ℤ → SchrodingerWitt a b sHalf),
      (∀ k, (f k).lVal = 0) → (∑ k ∈ s, f k).lVal = 0 := by
    intro s f hf; induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ih => rw [Finset.sum_insert hm, add_lVal, hf m, ih, add_zero]
  have hsum_i0 : ∀ (s : Finset ℤ) (f : ℤ → SchrodingerWitt a b sHalf),
      (∀ k, (f k).iVal = 0) → (∑ k ∈ s, f k).iVal = 0 := by
    intro s f hf; induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ih => rw [Finset.sum_insert hm, add_iVal, hf m, ih, add_zero]
  have hsum_y0 : ∀ (s : Finset ℤ) (f : ℤ → SchrodingerWitt a b sHalf),
      (∀ k, (f k).yVal = 0) → (∑ k ∈ s, f k).yVal = 0 := by
    intro s f hf; induction s using Finset.induction_on with
    | empty => simp
    | insert m s hm ih => rw [Finset.sum_insert hm, add_yVal, hf m, ih, add_zero]
  have hi_l : (x.iVal.coeff.sum fun k c ↦ c • I a b sHalf k).lVal = 0 :=
    hsum_l0 _ _ (fun k ↦ by simp)
  have hy_l : (x.yVal.coeff.sum fun k c ↦ c • Y a b sHalf k).lVal = 0 :=
    hsum_l0 _ _ (fun k ↦ by simp)
  have hl_i : (x.lVal.coeff.sum fun k c ↦ c • L a b sHalf k).iVal = 0 :=
    hsum_i0 _ _ (fun k ↦ by simp)
  have hy_i : (x.yVal.coeff.sum fun k c ↦ c • Y a b sHalf k).iVal = 0 :=
    hsum_i0 _ _ (fun k ↦ by simp)
  have hl_y : (x.lVal.coeff.sum fun k c ↦ c • L a b sHalf k).yVal = 0 :=
    hsum_y0 _ _ (fun k ↦ by simp)
  have hi_y : (x.iVal.coeff.sum fun k c ↦ c • I a b sHalf k).yVal = 0 :=
    hsum_y0 _ _ (fun k ↦ by simp)
  apply SchrodingerWitt.ext
  · apply AddMonoidAlgebra.coeff_inj.mp
    rw [add_lVal, add_lVal, hi_l, hy_l, add_zero, add_zero, Finsupp.sum]
    symm
    change (∑ k ∈ x.lVal.coeff.support, x.lVal.coeff k • L a b sHalf k).lVal.coeff = x.lVal.coeff
    conv_rhs => rw [← Finsupp.sum_single x.lVal.coeff, Finsupp.sum]
    induction x.lVal.coeff.support using Finset.induction_on with
    | empty => simp
    | insert m s hm ih =>
      rw [Finset.sum_insert hm, Finset.sum_insert hm, add_lVal, AddMonoidAlgebra.coeff_add, ih]
      congr 1; ext q; by_cases h : m = q <;> simp [L_lVal, h]
  · apply AddMonoidAlgebra.coeff_inj.mp
    rw [add_iVal, add_iVal, hl_i, hy_i, zero_add, add_zero, Finsupp.sum]
    symm
    change (∑ k ∈ x.iVal.coeff.support, x.iVal.coeff k • I a b sHalf k).iVal.coeff = x.iVal.coeff
    conv_rhs => rw [← Finsupp.sum_single x.iVal.coeff, Finsupp.sum]
    induction x.iVal.coeff.support using Finset.induction_on with
    | empty => simp
    | insert m s hm ih =>
      rw [Finset.sum_insert hm, Finset.sum_insert hm, add_iVal, AddMonoidAlgebra.coeff_add, ih]
      congr 1; ext q; by_cases h : m = q <;> simp [I_iVal, h]
  · apply AddMonoidAlgebra.coeff_inj.mp
    rw [add_yVal, add_yVal, hl_y, hi_y, zero_add, zero_add, Finsupp.sum]
    symm
    change (∑ k ∈ x.yVal.coeff.support, x.yVal.coeff k • Y a b sHalf k).yVal.coeff = x.yVal.coeff
    conv_rhs => rw [← Finsupp.sum_single x.yVal.coeff, Finsupp.sum]
    induction x.yVal.coeff.support using Finset.induction_on with
    | empty => simp
    | insert m s hm ih =>
      rw [Finset.sum_insert hm, Finset.sum_insert hm, add_yVal, AddMonoidAlgebra.coeff_add, ih]
      congr 1; ext q; by_cases h : m = q <;> simp [Y_yVal, h]

private lemma sw_directSum_of_eq {a b : ℂ} {d₁ d₂ : ℤ} (hd : d₁ = d₂)
    {x : SchrodingerWitt a b sHalf} (hx₁ : x ∈ halfGrading a b d₁)
    (hx₂ : x ∈ halfGrading a b d₂) :
    DirectSum.of (fun d ↦ halfGrading a b d) d₁ ⟨x, hx₁⟩ =
      DirectSum.of (fun d ↦ halfGrading a b d) d₂ ⟨x, hx₂⟩ := by
  subst hd; rfl

/-- `SchrodingerWitt a b sHalf` is `ℤ`-graded (encoding the $\frac{1}{2}\mathbb{Z}$-grading
via `2 • _`) as a Lie algebra. -/
noncomputable instance instGradedLieAlgebra : GradedLieAlgebra (halfGrading a b) where
  decompose' x :=
    (x.lVal.coeff.sum fun k c ↦
      DirectSum.of (fun d ↦ halfGrading a b d) (2 * k)
        ⟨c • L a b sHalf k, (halfGrading a b (2 * k)).smul_mem c (L_mem_halfGrading a b k)⟩) +
    (x.iVal.coeff.sum fun k c ↦
      DirectSum.of (fun d ↦ halfGrading a b d) (2 * k)
        ⟨c • I a b sHalf k, (halfGrading a b (2 * k)).smul_mem c (I_mem_halfGrading a b k)⟩) +
    (x.yVal.coeff.sum fun k c ↦
      DirectSum.of (fun d ↦ halfGrading a b d) (2 * k + 1)
        ⟨c • Y a b sHalf k, (halfGrading a b (2 * k + 1)).smul_mem c (Y_mem_halfGrading a b k)⟩)
  left_inv x := by
    dsimp only
    rw [map_add, map_add, map_finsuppSum, map_finsuppSum, map_finsuppSum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact (schrodinger_eq_coeff_sum x).symm
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      dsimp only
      rw [map_zero, zero_lVal, zero_iVal, zero_yVal, AddMonoidAlgebra.coeff_zero,
        Finsupp.sum_zero_index, Finsupp.sum_zero_index, Finsupp.sum_zero_index, zero_add, zero_add]
    | @of g x =>
      obtain ⟨xv, hx⟩ := x
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      have hl_supp : ∀ k ∈ xv.lVal.coeff.support, 2 * k = g := fun k hk ↦ by
        by_contra hne; exact Finsupp.mem_support_iff.mp hk ((hx k).1 hne).1
      have hi_supp : ∀ k ∈ xv.iVal.coeff.support, 2 * k = g := fun k hk ↦ by
        by_contra hne; exact Finsupp.mem_support_iff.mp hk ((hx k).1 hne).2
      have hy_supp : ∀ k ∈ xv.yVal.coeff.support, 2 * k + 1 = g := fun k hk ↦ by
        by_contra hne; exact Finsupp.mem_support_iff.mp hk ((hx k).2 hne)
      have hsum_fold : ∀ {idx : ℤ → ℤ} {vec : ℤ → SchrodingerWitt a b sHalf}
          (hvec : ∀ k, vec k ∈ halfGrading a b (idx k)) (c : ℤ →₀ ℂ)
          (hsupp : ∀ k ∈ c.support, idx k = g),
          (c.sum fun k r ↦ DirectSum.of (fun d ↦ halfGrading a b d) (idx k)
            ⟨r • vec k, (halfGrading a b (idx k)).smul_mem r (hvec k)⟩) =
          DirectSum.of (fun d ↦ halfGrading a b d) g
            ⟨c.sum fun k r ↦ r • vec k, Submodule.sum_mem _ fun k hk ↦ by
              rw [← hsupp k hk]; exact (halfGrading a b (idx k)).smul_mem _ (hvec k)⟩ := by
        intro idx vec hvec c hsupp
        have hmem_s : ∀ s : Finset ℤ, (∀ k ∈ s, idx k = g) →
            (∑ k ∈ s, c k • vec k) ∈ halfGrading a b g := fun s hs ↦
          Submodule.sum_mem _ fun k hk ↦ by
            rw [← hs k hk]; exact (halfGrading a b (idx k)).smul_mem _ (hvec k)
        have hind : ∀ (s : Finset ℤ) (hs : ∀ k ∈ s, idx k = g),
            ∑ k ∈ s, DirectSum.of (fun d ↦ halfGrading a b d) (idx k)
              ⟨c k • vec k, (halfGrading a b (idx k)).smul_mem _ (hvec k)⟩ =
            DirectSum.of (fun d ↦ halfGrading a b d) g
              ⟨∑ k ∈ s, c k • vec k, hmem_s s hs⟩ := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro _; simp only [Finset.sum_empty]
            have hz : (⟨0, hmem_s ∅ (by simp)⟩ : halfGrading a b g) = 0 := Subtype.ext rfl
            rw [hz, map_zero]
          | insert m s hm ih =>
            intro hs
            rw [Finset.sum_insert hm, ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)]
            have hm1 : idx m = g := hs m (Finset.mem_insert_self m s)
            have hm_mem : c m • vec m ∈ halfGrading a b g := by
              rw [← hm1]; exact (halfGrading a b (idx m)).smul_mem _ (hvec m)
            rw [sw_directSum_of_eq hm1 _ hm_mem, ← map_add]
            congr 1; apply Subtype.ext; rw [Submodule.coe_add]; exact (Finset.sum_insert hm).symm
        exact hind c.support hsupp
      rw [hsum_fold (L_mem_halfGrading a b) xv.lVal.coeff hl_supp,
        hsum_fold (I_mem_halfGrading a b) xv.iVal.coeff hi_supp,
        hsum_fold (Y_mem_halfGrading a b) xv.yVal.coeff hy_supp, ← map_add, ← map_add]
      congr 1; apply Subtype.ext
      rw [Submodule.coe_add, Submodule.coe_add]
      exact (schrodinger_eq_coeff_sum xv).symm
    | add u v hu hv =>
      have hu' := hu; have hv' := hv
      dsimp only at hu' hv' ⊢
      have hlin : ∀ {idx : ℤ → ℤ} {vec : ℤ → SchrodingerWitt a b sHalf}
          (hvec : ∀ k, vec k ∈ halfGrading a b (idx k)) (f g : ℤ →₀ ℂ),
          (f + g).sum (fun k c ↦ DirectSum.of (fun d ↦ halfGrading a b d) (idx k)
            ⟨c • vec k, (halfGrading a b (idx k)).smul_mem c (hvec k)⟩) =
          f.sum (fun k c ↦ DirectSum.of (fun d ↦ halfGrading a b d) (idx k)
            ⟨c • vec k, (halfGrading a b (idx k)).smul_mem c (hvec k)⟩) +
          g.sum (fun k c ↦ DirectSum.of (fun d ↦ halfGrading a b d) (idx k)
            ⟨c • vec k, (halfGrading a b (idx k)).smul_mem c (hvec k)⟩) := by
        intro idx vec hvec f g
        refine Finsupp.sum_add_index' (fun k ↦ ?_) (fun k c₁ c₂ ↦ ?_)
        · have hz : (⟨(0 : ℂ) • vec k,
              (halfGrading a b (idx k)).smul_mem 0 (hvec k)⟩ : halfGrading a b (idx k)) = 0 :=
            Subtype.ext (zero_smul ℂ _)
          rw [hz, map_zero]
        · rw [← map_add]; congr 1; apply Subtype.ext
          rw [Submodule.coe_add]; exact add_smul c₁ c₂ _
      rw [map_add, add_lVal, add_iVal, add_yVal, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        hlin (L_mem_halfGrading a b), hlin (I_mem_halfGrading a b),
        hlin (Y_mem_halfGrading a b)]
      conv_lhs => arg 1; rw [add_add_add_comm]
      rw [add_add_add_comm, hu', hv']
  bracket_mem {d₁ d₂} x y hx hy := by
    rw [vadd_eq_add]
    have hmem : ∀ u : SchrodingerWitt a b sHalf, u ∈ halfGrading a b d₁ →
        ∀ v : SchrodingerWitt a b sHalf, v ∈ halfGrading a b d₂ →
          ⁅u, v⁆ ∈ halfGrading a b (d₁ + d₂) := by
      intro u hu v hv
      rw [schrodinger_eq_coeff_sum u, schrodinger_eq_coeff_sum v]
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum, Finsupp.sum,
        add_lie, add_lie]
      have hl_mem : ∀ (f₁ : ℤ →₀ ℂ) (f₂ : ℤ →₀ ℂ)
          (h1 : ∀ k ∈ f₁.support, 2 * k = d₁) (h2 : ∀ k ∈ f₂.support, 2 * k = d₂),
          ⁅∑ k ∈ f₁.support, f₁ k • L a b sHalf k,
            ∑ k ∈ f₂.support, f₂ k • L a b sHalf k⁆ ∈ halfGrading a b (d₁ + d₂) := by
        intro f₁ f₂ h1 h2
        rw [sum_lie]; refine Submodule.sum_mem _ fun k₁ hk₁ ↦ ?_
        rw [lie_sum]; refine Submodule.sum_mem _ fun k₂ hk₂ ↦ ?_
        rw [smul_lie, lie_smul, lie_L_L]
        have heq : 2 * (k₁ + k₂) = d₁ + d₂ := by
          have := h1 k₁ hk₁; have := h2 k₂ hk₂; omega
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (by rw [← heq]; exact L_mem_halfGrading a b (k₁ + k₂))))
      have hli_mem : ∀ (f₁ : ℤ →₀ ℂ) (f₂ : ℤ →₀ ℂ)
          (h1 : ∀ k ∈ f₁.support, 2 * k = d₁) (h2 : ∀ k ∈ f₂.support, 2 * k = d₂),
          ⁅∑ k ∈ f₁.support, f₁ k • L a b sHalf k,
            ∑ k ∈ f₂.support, f₂ k • I a b sHalf k⁆ ∈ halfGrading a b (d₁ + d₂) := by
        intro f₁ f₂ h1 h2
        rw [sum_lie]; refine Submodule.sum_mem _ fun k₁ hk₁ ↦ ?_
        rw [lie_sum]; refine Submodule.sum_mem _ fun k₂ hk₂ ↦ ?_
        rw [smul_lie, lie_smul, lie_L_I]
        have heq : 2 * (k₁ + k₂) = d₁ + d₂ := by
          have := h1 k₁ hk₁; have := h2 k₂ hk₂; omega
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (by rw [← heq]; exact I_mem_halfGrading a b (k₁ + k₂))))
      have hil_mem : ∀ (f₁ : ℤ →₀ ℂ) (f₂ : ℤ →₀ ℂ)
          (h1 : ∀ k ∈ f₁.support, 2 * k = d₁) (h2 : ∀ k ∈ f₂.support, 2 * k = d₂),
          ⁅∑ k ∈ f₁.support, f₁ k • I a b sHalf k,
            ∑ k ∈ f₂.support, f₂ k • L a b sHalf k⁆ ∈ halfGrading a b (d₁ + d₂) := by
        intro f₁ f₂ h1 h2
        rw [sum_lie]; refine Submodule.sum_mem _ fun k₁ hk₁ ↦ ?_
        rw [lie_sum]; refine Submodule.sum_mem _ fun k₂ hk₂ ↦ ?_
        rw [smul_lie, lie_smul, lie_I_L]
        have heq : 2 * (k₁ + k₂) = d₁ + d₂ := by
          have := h1 k₁ hk₁; have := h2 k₂ hk₂; omega
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.neg_mem _
          (Submodule.smul_mem _ _ (by rw [← heq]; exact I_mem_halfGrading a b (k₁ + k₂)))))
      have hly_mem : ∀ (f₁ : ℤ →₀ ℂ) (f₂ : ℤ →₀ ℂ)
          (h1 : ∀ k ∈ f₁.support, 2 * k = d₁) (h2 : ∀ k ∈ f₂.support, 2 * k + 1 = d₂),
          ⁅∑ k ∈ f₁.support, f₁ k • L a b sHalf k,
            ∑ k ∈ f₂.support, f₂ k • Y a b sHalf k⁆ ∈ halfGrading a b (d₁ + d₂) := by
        intro f₁ f₂ h1 h2
        rw [sum_lie]; refine Submodule.sum_mem _ fun k₁ hk₁ ↦ ?_
        rw [lie_sum]; refine Submodule.sum_mem _ fun k₂ hk₂ ↦ ?_
        rw [smul_lie, lie_smul, lie_L_Y]
        have heq : 2 * (k₁ + k₂) + 1 = d₁ + d₂ := by
          have := h1 k₁ hk₁; have := h2 k₂ hk₂; omega
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (by rw [← heq]; exact Y_mem_halfGrading a b (k₁ + k₂))))
      have hyl_mem : ∀ (f₁ : ℤ →₀ ℂ) (f₂ : ℤ →₀ ℂ)
          (h1 : ∀ k ∈ f₁.support, 2 * k + 1 = d₁) (h2 : ∀ k ∈ f₂.support, 2 * k = d₂),
          ⁅∑ k ∈ f₁.support, f₁ k • Y a b sHalf k,
            ∑ k ∈ f₂.support, f₂ k • L a b sHalf k⁆ ∈ halfGrading a b (d₁ + d₂) := by
        intro f₁ f₂ h1 h2
        rw [sum_lie]; refine Submodule.sum_mem _ fun k₁ hk₁ ↦ ?_
        rw [lie_sum]; refine Submodule.sum_mem _ fun k₂ hk₂ ↦ ?_
        rw [smul_lie, lie_smul, lie_Y_L]
        have heq : 2 * (k₁ + k₂) + 1 = d₁ + d₂ := by
          have := h1 k₁ hk₁; have := h2 k₂ hk₂; omega
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.neg_mem _
          (Submodule.smul_mem _ _ (by rw [← heq]; exact Y_mem_halfGrading a b (k₁ + k₂)))))
      have hyy_mem : ∀ (f₁ : ℤ →₀ ℂ) (f₂ : ℤ →₀ ℂ)
          (h1 : ∀ k ∈ f₁.support, 2 * k + 1 = d₁) (h2 : ∀ k ∈ f₂.support, 2 * k + 1 = d₂),
          ⁅∑ k ∈ f₁.support, f₁ k • Y a b sHalf k,
            ∑ k ∈ f₂.support, f₂ k • Y a b sHalf k⁆ ∈ halfGrading a b (d₁ + d₂) := by
        intro f₁ f₂ h1 h2
        rw [sum_lie]; refine Submodule.sum_mem _ fun k₁ hk₁ ↦ ?_
        rw [lie_sum]; refine Submodule.sum_mem _ fun k₂ hk₂ ↦ ?_
        rw [smul_lie, lie_smul, lie_Y_Y, twoShift_sHalf]
        have heq : 2 * (k₁ + k₂ + 1) = d₁ + d₂ := by
          have := h1 k₁ hk₁; have := h2 k₂ hk₂; omega
        exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
          (by rw [← heq]; exact I_mem_halfGrading a b (k₁ + k₂ + 1))))
      have hii_mem : ∀ (f₁ f₂ : ℤ →₀ ℂ),
          ⁅∑ k ∈ f₁.support, f₁ k • I a b sHalf k,
            ∑ k ∈ f₂.support, f₂ k • I a b sHalf k⁆ ∈ halfGrading a b (d₁ + d₂) := by
        intro f₁ f₂
        rw [sum_lie]; refine Submodule.sum_mem _ fun _ _ ↦ ?_
        rw [lie_sum]; refine Submodule.sum_mem _ fun _ _ ↦ ?_
        rw [smul_lie, lie_smul, lie_I_I, smul_zero, smul_zero]
        exact (halfGrading a b (d₁ + d₂)).zero_mem
      have hiy_mem : ∀ (f₁ f₂ : ℤ →₀ ℂ),
          ⁅∑ k ∈ f₁.support, f₁ k • I a b sHalf k,
            ∑ k ∈ f₂.support, f₂ k • Y a b sHalf k⁆ ∈ halfGrading a b (d₁ + d₂) := by
        intro f₁ f₂
        rw [sum_lie]; refine Submodule.sum_mem _ fun _ _ ↦ ?_
        rw [lie_sum]; refine Submodule.sum_mem _ fun _ _ ↦ ?_
        rw [smul_lie, lie_smul, lie_I_Y, smul_zero, smul_zero]
        exact (halfGrading a b (d₁ + d₂)).zero_mem
      have hyi_mem : ∀ (f₁ f₂ : ℤ →₀ ℂ),
          ⁅∑ k ∈ f₁.support, f₁ k • Y a b sHalf k,
            ∑ k ∈ f₂.support, f₂ k • I a b sHalf k⁆ ∈ halfGrading a b (d₁ + d₂) := by
        intro f₁ f₂
        rw [sum_lie]; refine Submodule.sum_mem _ fun _ _ ↦ ?_
        rw [lie_sum]; refine Submodule.sum_mem _ fun _ _ ↦ ?_
        rw [smul_lie, lie_smul, lie_Y_I, smul_zero, smul_zero]
        exact (halfGrading a b (d₁ + d₂)).zero_mem
      have hu_l : ∀ k ∈ u.lVal.coeff.support, 2 * k = d₁ := fun k hk ↦ by
        by_contra hne; exact Finsupp.mem_support_iff.mp hk ((hu k).1 hne).1
      have hu_i : ∀ k ∈ u.iVal.coeff.support, 2 * k = d₁ := fun k hk ↦ by
        by_contra hne; exact Finsupp.mem_support_iff.mp hk ((hu k).1 hne).2
      have hu_y : ∀ k ∈ u.yVal.coeff.support, 2 * k + 1 = d₁ := fun k hk ↦ by
        by_contra hne; exact Finsupp.mem_support_iff.mp hk ((hu k).2 hne)
      have hv_l : ∀ k ∈ v.lVal.coeff.support, 2 * k = d₂ := fun k hk ↦ by
        by_contra hne; exact Finsupp.mem_support_iff.mp hk ((hv k).1 hne).1
      have hv_i : ∀ k ∈ v.iVal.coeff.support, 2 * k = d₂ := fun k hk ↦ by
        by_contra hne; exact Finsupp.mem_support_iff.mp hk ((hv k).1 hne).2
      have hv_y : ∀ k ∈ v.yVal.coeff.support, 2 * k + 1 = d₂ := fun k hk ↦ by
        by_contra hne; exact Finsupp.mem_support_iff.mp hk ((hv k).2 hne)
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · rw [lie_add, lie_add]
        exact Submodule.add_mem _ (Submodule.add_mem _ (hl_mem _ _ hu_l hv_l)
          (hli_mem _ _ hu_l hv_i)) (hly_mem _ _ hu_l hv_y)
      · rw [lie_add, lie_add]
        exact Submodule.add_mem _ (Submodule.add_mem _ (hil_mem _ _ hu_i hv_l)
          (hii_mem _ _)) (hiy_mem _ _)
      · rw [lie_add, lie_add]
        exact Submodule.add_mem _ (Submodule.add_mem _ (hyl_mem _ _ hu_y hv_l)
          (hyi_mem _ _)) (hyy_mem _ _ hu_y hv_y)
    exact hmem x hx y hy

end Grading

section CommutativeAlgebraW

variable {a b : ℂ} {s : {s : ℂ // s = 0 ∨ s = (2 : ℂ)⁻¹}}

/-- Multiplication of the commutative associative algebra `W` (`main.tex:779-785`) on
`SchrodingerWitt a b s`: `L_i L_j = L_{i+j}`, `L_i I_j = I_{i+j}`, `L_i Y_j = Y_{i+j}`,
`Y_i Y_j = I_{i+j+2s}`, and `I_i I_j = I_i Y_j = 0`. -/
@[expose] noncomputable def commMul :
    SchrodingerWitt a b s →ₗ[ℂ] SchrodingerWitt a b s →ₗ[ℂ] SchrodingerWitt a b s :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ ⟨x.lVal * y.lVal,
      x.lVal * y.iVal + y.lVal * x.iVal + x.yVal * y.yVal * shiftMon s,
      x.lVal * y.yVal + y.lVal * x.yVal⟩)
    (fun _ _ _ ↦ SchrodingerWitt.ext (add_mul _ _ _)
      (by simp only [add_lVal, add_iVal, add_yVal]; ring)
      (by simp only [add_lVal, add_yVal]; ring))
    (fun _ _ _ ↦ SchrodingerWitt.ext (smul_mul_assoc _ _ _)
      (by simp only [smul_lVal, smul_iVal, smul_yVal, smul_mul_assoc, mul_smul_comm, smul_add])
      (by simp only [smul_lVal, smul_yVal, smul_mul_assoc, mul_smul_comm, smul_add]))
    (fun _ _ _ ↦ SchrodingerWitt.ext (mul_add _ _ _)
      (by simp only [add_lVal, add_iVal, add_yVal]; ring)
      (by simp only [add_lVal, add_yVal]; ring))
    (fun _ _ _ ↦ SchrodingerWitt.ext (mul_smul_comm _ _ _)
      (by simp only [smul_lVal, smul_iVal, smul_yVal, smul_mul_assoc, mul_smul_comm, smul_add])
      (by simp only [smul_lVal, smul_yVal, smul_mul_assoc, mul_smul_comm, smul_add]))

theorem commMul_apply (x y : SchrodingerWitt a b s) :
    commMul x y = ⟨x.lVal * y.lVal,
      x.lVal * y.iVal + y.lVal * x.iVal + x.yVal * y.yVal * shiftMon s,
      x.lVal * y.yVal + y.lVal * x.yVal⟩ := rfl

theorem commMul_comm (x y : SchrodingerWitt a b s) : commMul x y = commMul y x := by
  apply SchrodingerWitt.ext <;> simp only [commMul_apply] <;> ring

theorem commMul_assoc (x y z : SchrodingerWitt a b s) :
    commMul (commMul x y) z = commMul x (commMul y z) := by
  apply SchrodingerWitt.ext <;> simp only [commMul_apply] <;> ring

@[simp] theorem commMul_L_L (i j : ℤ) :
    commMul (L a b s i) (L a b s j) = L a b s (i + j) := by
  apply SchrodingerWitt.ext
  · simp only [commMul_apply, L_lVal, AddMonoidAlgebra.single_mul_single, one_mul]
  · simp only [commMul_apply, L_lVal, L_iVal, L_yVal, mul_zero, zero_mul, add_zero]
  · simp only [commMul_apply, L_lVal, L_yVal, mul_zero, zero_mul, add_zero]

@[simp] theorem commMul_L_I (i j : ℤ) :
    commMul (L a b s i) (I a b s j) = I a b s (i + j) := by
  apply SchrodingerWitt.ext
  · simp only [commMul_apply, L_lVal, I_lVal, mul_zero]
  · simp only [commMul_apply, L_lVal, I_lVal, L_iVal, I_iVal, L_yVal, I_yVal,
      AddMonoidAlgebra.single_mul_single, one_mul, zero_mul, mul_zero, add_zero]
  · simp only [commMul_apply, L_lVal, I_lVal, L_yVal, I_yVal, mul_zero, zero_mul, add_zero]

@[simp] theorem commMul_I_L (i j : ℤ) :
    commMul (I a b s i) (L a b s j) = I a b s (i + j) := by
  rw [commMul_comm, commMul_L_I, add_comm j i]

@[simp] theorem commMul_L_Y (i j : ℤ) :
    commMul (L a b s i) (Y a b s j) = Y a b s (i + j) := by
  apply SchrodingerWitt.ext
  · simp only [commMul_apply, L_lVal, Y_lVal, mul_zero]
  · simp only [commMul_apply, L_lVal, Y_lVal, L_iVal, Y_iVal, L_yVal, Y_yVal,
      mul_zero, zero_mul, add_zero]
  · simp only [commMul_apply, L_lVal, Y_lVal, L_yVal, Y_yVal,
      AddMonoidAlgebra.single_mul_single, one_mul, zero_mul, add_zero]

@[simp] theorem commMul_Y_L (i j : ℤ) :
    commMul (Y a b s i) (L a b s j) = Y a b s (i + j) := by
  rw [commMul_comm, commMul_L_Y, add_comm j i]

@[simp] theorem commMul_Y_Y (i j : ℤ) :
    commMul (Y a b s i) (Y a b s j) = I a b s (i + j + twoShift s) := by
  apply SchrodingerWitt.ext
  · simp only [commMul_apply, Y_lVal, mul_zero, I_lVal]
  · simp only [commMul_apply, Y_lVal, Y_iVal, Y_yVal, shiftMon,
      AddMonoidAlgebra.single_mul_single, one_mul, zero_mul, add_zero, zero_add, I_iVal]
  · simp only [commMul_apply, Y_lVal, Y_yVal, zero_mul, add_zero, I_yVal]

@[simp] theorem commMul_I_I (i j : ℤ) :
    commMul (I a b s i) (I a b s j) = 0 := by
  apply SchrodingerWitt.ext <;> simp [commMul_apply]

@[simp] theorem commMul_I_Y (i j : ℤ) :
    commMul (I a b s i) (Y a b s j) = 0 := by
  apply SchrodingerWitt.ext <;> simp [commMul_apply]

@[simp] theorem commMul_Y_I (i j : ℤ) :
    commMul (Y a b s i) (I a b s j) = 0 := by
  apply SchrodingerWitt.ext <;> simp [commMul_apply]

/-- Left multiplication by `w` in `W` is a `1/2`-derivation of `SchrodingerWitt a (-1) s`. -/
theorem isHalfDerivation_commMul (w : SchrodingerWitt a (-1) s) :
    IsHalfDerivation (commMul w) := by
  rw [isHalfDerivation_iff two_ne_zero]
  intro x y
  have hD := isMulDerivation_eulerDeriv
  have hmul : ∀ u v : AddMonoidAlgebra ℂ ℤ,
      eulerDeriv (u * v) = u * eulerDeriv v + v * eulerDeriv u := fun u v ↦ by
    simpa only [smul_eq_mul, add_comm] using hD u v
  have htwo : (2 : AddMonoidAlgebra ℂ ℤ) = algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) 2 :=
    (map_ofNat (algebraMap ℂ (AddMonoidAlgebra ℂ ℤ)) 2).symm
  have ha_eq : algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) a = 2 * algebraMap ℂ _ (a / 2) := by
    rw [htwo, ← map_mul]; congr 1; ring
  have hb1 : algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) (((-1 : ℂ) - 1) / 2) = -1 := by
    rw [show ((-1 : ℂ) - 1) / 2 = -1 by ring, map_neg, map_one]
  have h2s : algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) (2 * s.1) = 2 * algebraMap ℂ _ s.1 := by
    rw [map_mul, map_ofNat]
  apply SchrodingerWitt.ext
  · simp only [two_smul, add_lVal, commMul_apply, lie_lVal, hmul]
    ring
  · simp only [two_smul, add_iVal, commMul_apply, lie_iVal, lie_lVal, lie_yVal,
      WittAB.wittABAction_def, map_add, hmul, eulerDeriv_shiftMon, Algebra.smul_def, map_neg,
      map_one]
    rw [ha_eq, hb1, h2s]
    ring
  · simp only [two_smul, add_yVal, commMul_apply, lie_yVal, lie_lVal, WittAB.wittABAction_def,
      map_add, hmul, Algebra.smul_def]
    rw [hb1]
    ring

/-- Mutation multiplication `x ·_w y = (x ⋆ w) ⋆ y` of `W` (`main.tex:858-861, 863-866`) on
`SchrodingerWitt a b s`. -/
@[expose] noncomputable def mutationMul (w : SchrodingerWitt a b s) :
    SchrodingerWitt a b s →ₗ[ℂ] SchrodingerWitt a b s →ₗ[ℂ] SchrodingerWitt a b s :=
  LinearMap.mk₂ ℂ (fun x y ↦ commMul (commMul x w) y)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun _ _ _ ↦ by simp only [map_add])
    (fun _ _ _ ↦ by simp only [map_smul])

@[simp]
theorem mutationMul_apply (w x y : SchrodingerWitt a b s) :
    mutationMul w x y = commMul (commMul x w) y := rfl

/-- Every mutation of `W` yields a transposed Poisson multiplication on `SchrodingerWitt a (-1) s`
(`main.tex:865-866`). -/
theorem isTransposedPoissonMul_mutationMul (w : SchrodingerWitt a (-1) s) :
    LieAlgebra.IsTransposedPoissonMul (mutationMul w) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · apply SchrodingerWitt.ext <;> simp only [mutationMul_apply, commMul_apply] <;> ring
  · apply SchrodingerWitt.ext <;> simp only [mutationMul_apply, commMul_apply] <;> ring
  · have heq : ∀ u : SchrodingerWitt a (-1) s,
        mutationMul w z u = commMul (commMul z w) u := fun _ ↦ rfl
    simp only [heq]
    rw [two_nsmul, ← two_smul ℂ]
    exact (isHalfDerivation_iff two_ne_zero).mp (isHalfDerivation_commMul (commMul z w)) x y

end CommutativeAlgebraW

end SchrodingerWitt

end Papers.arxiv_2405_11108

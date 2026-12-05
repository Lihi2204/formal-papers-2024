module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Guo, Wenchuan Hu, Hongyu Xiang, Bin
   Zhang, "Hopf algebras for the shuffle algebra and fractions from multiple zeta values",
   arXiv:2401.01372, https://arxiv.org/abs/2401.01372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01372/README.md.
-/

public import Papers.arxiv_2401_01372.ShuffleAlgebra
public import PaperLib.NumberTheory.MultipleZeta.Basic
public import PaperLib.NumberTheory.MultipleZeta.HarmonicRegularization
public import PaperLib.NumberTheory.MultipleZeta.Regularization
public import PaperLib.NumberTheory.MultipleZeta.ShuffleRegularization
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.TensorProduct.Basic
import PaperLib.NumberTheory.MultipleZeta.ShuffleComparison

/-!
# MZV Quasi-Shuffle Algebra, Extended Double Shuffle Relations, and Non-Compatibility

This module formalizes the MZV quasi-shuffle (stuffle) algebra, the finite and extended double
shuffle relations, and the Section 1.2 Hopf non-compatibility remarks from Section 1 of Li Guo,
Wenchuan Hu, Hongyu Xiang, and Bin Zhang, *Hopf algebras for the shuffle algebra and fractions from
multiple zeta values* (`arXiv:2401.01372`), under standard Lean axioms:

1. **MZV quasi-shuffle (stuffle) algebra and admissible MZV diagram**: `MzvStuffleAlgebra`,
   `stuffleVec`, `stuffleBasis`, `mzvShuffleToStuffle`, `stuffleToHoffmanOne`,
   `mzvAdmissibleSubmodule`, `mzvAdmissibleShuffleSubalg`, `mzvAdmissibleStuffleSubalg`,
   `zetaStuffleHom`, `zetaShuffleHom`, `rhoAdmissibleAlgEquiv`, `zetaShuffleHom_comp_rho`, and
   `double_shuffle_relation`.
2. **Regularized stuffle homomorphism and Theorem 1.1**: `zetaStuffleReg`, `edsIdeal`,
   `edsIdeal_le_ker_zetaStuffleReg` (Theorem 1.1), and `not_exists_commuting_reg_algHoms`.
3. **Section 1.2 deconcatenation non-compatibility**: `indexDeconcat`,
   `indexDeconcat_not_mul_compat`, `twoLetterDeconcat`, `twoLetterDeconcat_rho_three`,
   `wordDeconcat_x0_sq_x1_terms_not_mem`, and `twoLetterDeconcat_rho_three_not_mem`.

## Source correspondence & errata

- `Shuffle_Hopf_AlgebraMZV.tex` Section 1.1 (`L399–494`): Equations `eq:cshafalg`–`eq:eds`,
  Diagram `eq:sthhom`, Theorem 1.1 (`thm:eds`).
- `Shuffle_Hopf_AlgebraMZV.tex` Section 1.2 (`L495–525`): index deconcatenation (`L504–506`) and
  word deconcatenation of $x_0^2 x_1 = \rho([3])$ (`L515–518`).
- **Source erratum (`eq:sthhom2`, `L468–474`)**: Diagram `eq:sthhom2` depicts $\zeta_*$ and
  $\zeta_{\sha}$ into $\mathbf{MZV}[T]$ as simultaneously commuting with $\rho$ as algebra
  homomorphisms; in IKZ regularization, $\zeta_*([1] * [1]) = T^2$ whereas
  $\zeta_{\sha}(\rho([1] \overline{\sha} [1])) = T^2 - \zeta(2)$, so no pair of algebra
  homomorphisms extending $\zeta$ on $\mathcal{H}^0$ can make `eq:sthhom2` commute
  (`not_exists_commuting_reg_algHoms`). Theorem 1.1 (`edsIdeal_le_ker_zetaStuffleReg`) holds for
  the regularized stuffle homomorphism $\zeta_*$.
-/

public section

namespace Papers.arxiv_2401_01372

open MultipleZeta
open scoped TensorProduct

/-! ### Part 4: The MZV Quasi-Shuffle (Stuffle) Algebra and Diagram `eq:sthhom` -/

/-- The MZV quasi-shuffle (stuffle) algebra $(\mathcal{H}_{\mathbb{Z}_{\ge 1}}, *)$, with
underlying $\mathbb{Q}$-vector space `List ℕ+ →₀ ℚ` and multiplication pulled back from
`MultipleZeta.hoffmanStuffle` on `MultipleZeta.HoffmanOne` via index reversal. -/
@[ext] structure MzvStuffleAlgebra where
  /-- The underlying finitely supported function `List ℕ+ →₀ ℚ`. -/
  toFinsupp : List ℕ+ →₀ ℚ

namespace MzvStuffleAlgebra
/-- Construct an element of `MzvStuffleAlgebra` from `List ℕ+ →₀ ℚ`. -/
@[expose] def ofFinsupp (f : List ℕ+ →₀ ℚ) : MzvStuffleAlgebra := ⟨f⟩
@[simp, grind =] theorem toFinsupp_ofFinsupp (f : List ℕ+ →₀ ℚ) :
    (ofFinsupp f).toFinsupp = f := by rfl
@[simp, grind =] theorem ofFinsupp_toFinsupp (x : MzvStuffleAlgebra) :
    ofFinsupp x.toFinsupp = x := by rfl

noncomputable instance instAddCommGroup : AddCommGroup MzvStuffleAlgebra where
  zero := ⟨0⟩; add x y := ⟨x.toFinsupp + y.toFinsupp⟩; neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩; nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc _ _ _ := MzvStuffleAlgebra.ext (add_assoc _ _ _)
  zero_add _ := MzvStuffleAlgebra.ext (zero_add _)
  add_zero _ := MzvStuffleAlgebra.ext (add_zero _)
  nsmul_zero _ := MzvStuffleAlgebra.ext (zero_smul ℕ _)
  nsmul_succ _ _ := MzvStuffleAlgebra.ext (succ_nsmul _ _)
  zsmul_zero' _ := MzvStuffleAlgebra.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := MzvStuffleAlgebra.ext (succ_nsmul _ _)
  zsmul_neg' _ _ := MzvStuffleAlgebra.ext (negSucc_zsmul _ _)
  neg_add_cancel _ := MzvStuffleAlgebra.ext (neg_add_cancel _)
  add_comm _ _ := MzvStuffleAlgebra.ext (add_comm _ _)
  sub_eq_add_neg _ _ := MzvStuffleAlgebra.ext (sub_eq_add_neg _ _)

noncomputable instance instSMul : SMul ℚ MzvStuffleAlgebra := ⟨fun q x ↦ ⟨q • x.toFinsupp⟩⟩
noncomputable instance instModule : Module ℚ MzvStuffleAlgebra where
  toSMul := instSMul
  one_smul _ := MzvStuffleAlgebra.ext (one_smul ℚ _)
  mul_smul a b _ := MzvStuffleAlgebra.ext (mul_smul a b _)
  smul_zero q := MzvStuffleAlgebra.ext (smul_zero q)
  smul_add q _ _ := MzvStuffleAlgebra.ext (smul_add q _ _)
  add_smul a b _ := MzvStuffleAlgebra.ext (add_smul a b _)
  zero_smul _ := MzvStuffleAlgebra.ext (zero_smul ℚ _)

@[simp] theorem toFinsupp_zero : (0 : MzvStuffleAlgebra).toFinsupp = 0 := by rfl
@[simp] theorem toFinsupp_add (x y : MzvStuffleAlgebra) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by rfl
@[simp] theorem toFinsupp_neg (x : MzvStuffleAlgebra) :
    (-x).toFinsupp = -x.toFinsupp := by rfl
@[simp] theorem toFinsupp_sub (x y : MzvStuffleAlgebra) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by rfl
@[simp] theorem toFinsupp_smul (q : ℚ) (x : MzvStuffleAlgebra) :
    (q • x).toFinsupp = q • x.toFinsupp := by rfl

/-- Linear equivalence `MzvStuffleAlgebra ≃ₗ[ℚ] (List ℕ+ →₀ ℚ)`. -/
noncomputable def toFinsuppLinearEquiv : MzvStuffleAlgebra ≃ₗ[ℚ] (List ℕ+ →₀ ℚ) :=
  { toFun := toFinsupp, invFun := ofFinsupp, left_inv := ofFinsupp_toFinsupp,
    right_inv := toFinsupp_ofFinsupp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
end MzvStuffleAlgebra

/-- The canonical basis vector $[\vec{s}]$ in `MzvStuffleAlgebra`. -/
noncomputable def stuffleVec (s : List ℕ+) : MzvStuffleAlgebra :=
  MzvStuffleAlgebra.ofFinsupp (Finsupp.single s 1)

theorem stuffleVec_def (s : List ℕ+) :
    stuffleVec s = MzvStuffleAlgebra.ofFinsupp (Finsupp.single s 1) := by rfl

@[simp, grind =] theorem toFinsupp_stuffleVec (s : List ℕ+) :
    (stuffleVec s).toFinsupp = Finsupp.single s 1 := by rfl

/-- The canonical $\mathbb{Q}$-basis of `MzvStuffleAlgebra` indexed by `List ℕ+`. -/
noncomputable def stuffleBasis : Module.Basis (List ℕ+) ℚ MzvStuffleAlgebra :=
  Module.Basis.ofRepr MzvStuffleAlgebra.toFinsuppLinearEquiv

@[simp, grind =] theorem stuffleBasis_repr (x : MzvStuffleAlgebra) :
    stuffleBasis.repr x = x.toFinsupp := by rfl

@[simp, grind =] theorem stuffleBasis_apply (s : List ℕ+) : stuffleBasis s = stuffleVec s :=
  MzvStuffleAlgebra.toFinsuppLinearEquiv.injective (by
    change stuffleBasis.repr (stuffleBasis s) = (stuffleVec s).toFinsupp
    rw [Module.Basis.repr_self, toFinsupp_stuffleVec])

/-- The identity linear isomorphism $\mathcal{H}_{\mathbb{Z}_{\ge 1}} \xrightarrow{\sim}
\mathcal{H}_{\mathbb{Z}_{\ge 1}}$ between the shuffle and stuffle carriers. -/
noncomputable def mzvShuffleToStuffle : MzvShuffleAlgebra ≃ₗ[ℚ] MzvStuffleAlgebra where
  toFun x := MzvStuffleAlgebra.ofFinsupp x.toFinsupp
  invFun x := MzvShuffleAlgebra.ofFinsupp x.toFinsupp
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem mzvShuffleToStuffle_mzvVec (s : List ℕ+) :
    mzvShuffleToStuffle (mzvVec s) = stuffleVec s :=
  MzvStuffleAlgebra.ext (by
    change (mzvVec s).toFinsupp = (stuffleVec s).toFinsupp
    rw [toFinsupp_mzvVec, toFinsupp_stuffleVec])

@[simp, grind =] theorem mzvShuffleToStuffle_symm_stuffleVec (s : List ℕ+) :
    mzvShuffleToStuffle.symm (stuffleVec s) = mzvVec s :=
  MzvShuffleAlgebra.ext (by
    change (stuffleVec s).toFinsupp = (mzvVec s).toFinsupp
    rw [toFinsupp_stuffleVec, toFinsupp_mzvVec])

private noncomputable def stuffleRawTo (x : MzvStuffleAlgebra) : HoffmanOne :=
  ⟨(twoLetterRevAlgEquiv (rhoLinearEquiv (MzvShuffleAlgebra.ofFinsupp x.toFinsupp)).1).toHoffman,
    mem_twoLetterShuffleSubalg_iff_rev_mem_hoffmanOne.mp
      (rhoLinearEquiv (MzvShuffleAlgebra.ofFinsupp x.toFinsupp)).2⟩

private noncomputable def stuffleRawInv (y : HoffmanOne) : MzvStuffleAlgebra :=
  MzvStuffleAlgebra.ofFinsupp
    (rhoLinearEquiv.symm
      ⟨twoLetterRevAlgEquiv (TwoLetterShuffleAlg.ofHoffman y.1), by
        rw [mem_twoLetterShuffleSubalg_iff_rev_mem_hoffmanOne, twoLetterRevAlgEquiv_involutive]
        exact y.2⟩).toFinsupp

private lemma stuffleRaw_left_inv (x : MzvStuffleAlgebra) :
    stuffleRawInv (stuffleRawTo x) = x := by
  apply MzvStuffleAlgebra.ext
  simp [stuffleRawInv, stuffleRawTo, twoLetterRevAlgEquiv_involutive]

private lemma stuffleRaw_right_inv (y : HoffmanOne) : stuffleRawTo (stuffleRawInv y) = y := by
  apply Subtype.ext
  change (twoLetterRevAlgEquiv (rhoLinearEquiv (rhoLinearEquiv.symm _)).1).toHoffman = y.1
  rw [LinearEquiv.apply_symm_apply, twoLetterRevAlgEquiv_involutive]; rfl

private lemma stuffleRawTo_stuffleVec (s : List ℕ+) :
    (stuffleRawTo (stuffleVec s) : HoffmanAlgebra) =
      MonoidAlgebra.single (hoffmanWordOfIndex (s.reverse.map PNat.val)) 1 := by
  change (twoLetterRevAlgEquiv (rhoLinearEquiv
    (MzvShuffleAlgebra.ofFinsupp (Finsupp.single s 1))).1).toHoffman = _
  rw [← mzvVec_def, rhoLinearEquiv_mzvVec, twoLetterRevAlgEquiv_single,
    TwoLetterShuffleAlg.toHoffman_single, wordRev_twoLetterWordOfIndex]

private lemma stuffleRawTo_ofFinsupp_add (f g : List ℕ+ →₀ ℚ) :
    stuffleRawTo ⟨f + g⟩ = stuffleRawTo ⟨f⟩ + stuffleRawTo ⟨g⟩ := by
  apply Subtype.ext
  change (twoLetterRevAlgEquiv (rhoLinearEquiv
    (MzvShuffleAlgebra.ofFinsupp f + MzvShuffleAlgebra.ofFinsupp g)).1).toHoffman = _
  rw [map_add, Subalgebra.coe_add, map_add, TwoLetterShuffleAlg.toHoffman_add]; rfl

private lemma stuffleRawTo_ofFinsupp_smul (q : ℚ) (f : List ℕ+ →₀ ℚ) :
    stuffleRawTo ⟨q • f⟩ = q • stuffleRawTo ⟨f⟩ := by
  apply Subtype.ext
  change (twoLetterRevAlgEquiv (rhoLinearEquiv
    (q • MzvShuffleAlgebra.ofFinsupp f)).1).toHoffman = _
  rw [map_smul, SetLike.val_smul, map_smul, TwoLetterShuffleAlg.toHoffman_smul]; rfl

/-- Linear isomorphism identifying `MzvStuffleAlgebra` with `MultipleZeta.HoffmanOne` via
word reversal of `rhoLinearEquiv`. -/
noncomputable def stuffleToHoffmanOne : MzvStuffleAlgebra ≃ₗ[ℚ] HoffmanOne where
  toFun := stuffleRawTo; invFun := stuffleRawInv
  left_inv := stuffleRaw_left_inv; right_inv := stuffleRaw_right_inv
  map_add' x y := stuffleRawTo_ofFinsupp_add x.toFinsupp y.toFinsupp
  map_smul' q x := stuffleRawTo_ofFinsupp_smul q x.toFinsupp

@[simp, grind =] theorem stuffleToHoffmanOne_stuffleVec (s : List ℕ+) :
    (stuffleToHoffmanOne (stuffleVec s) : HoffmanAlgebra) =
      MonoidAlgebra.single (hoffmanWordOfIndex (s.reverse.map PNat.val)) 1 :=
  stuffleRawTo_stuffleVec s

theorem stuffleToHoffmanOne_stuffleVec_nil :
    (stuffleToHoffmanOne (stuffleVec []) : HoffmanAlgebra) = 1 := by
  rw [stuffleToHoffmanOne_stuffleVec]; rfl

noncomputable instance instOneMzvStuffleAlgebra : One MzvStuffleAlgebra := ⟨stuffleVec []⟩
noncomputable instance instMulMzvStuffleAlgebra : Mul MzvStuffleAlgebra :=
  ⟨fun x y ↦ stuffleToHoffmanOne.symm ⟨hoffmanStuffle (stuffleToHoffmanOne x).1
    (stuffleToHoffmanOne y).1, hoffmanStuffle_mem_hoffmanOne _ _⟩⟩

theorem mzvStuffle_one_def : (1 : MzvStuffleAlgebra) = stuffleVec [] := by rfl
theorem mzvStuffle_mul_def (x y : MzvStuffleAlgebra) :
    x * y = stuffleToHoffmanOne.symm ⟨hoffmanStuffle (stuffleToHoffmanOne x).1
      (stuffleToHoffmanOne y).1, hoffmanStuffle_mem_hoffmanOne _ _⟩ := by rfl

@[simp, grind =] theorem stuffleToHoffmanOne_one :
    (stuffleToHoffmanOne 1 : HoffmanAlgebra) = 1 :=
  stuffleToHoffmanOne_stuffleVec_nil

@[simp, grind =] theorem stuffleToHoffmanOne_mul (x y : MzvStuffleAlgebra) :
    (stuffleToHoffmanOne (x * y) : HoffmanAlgebra) =
      hoffmanStuffle (stuffleToHoffmanOne x).1 (stuffleToHoffmanOne y).1 :=
  congrArg Subtype.val (stuffleToHoffmanOne.apply_symm_apply _)

/-- Commutative ring structure on `MzvStuffleAlgebra` with the pulled-back harmonic stuffle
product `*`. -/
noncomputable instance instCommRingMzvStuffleAlgebra : CommRing MzvStuffleAlgebra where
  __ := MzvStuffleAlgebra.instAddCommGroup; one := 1; mul := (· * ·)
  mul_assoc _ _ _ := stuffleToHoffmanOne.injective (Subtype.ext (by
    simp only [stuffleToHoffmanOne_mul]; exact hoffmanStuffle_assoc _ _ _))
  one_mul x := stuffleToHoffmanOne.injective (Subtype.ext (by
    simp only [stuffleToHoffmanOne_mul, stuffleToHoffmanOne_one]
    exact hoffmanStuffle_one_left (stuffleToHoffmanOne x).2))
  mul_one x := stuffleToHoffmanOne.injective (Subtype.ext (by
    simp only [stuffleToHoffmanOne_mul, stuffleToHoffmanOne_one]
    exact hoffmanStuffle_one_right (stuffleToHoffmanOne x).2))
  left_distrib _ _ _ := stuffleToHoffmanOne.injective (Subtype.ext (by
    simp only [stuffleToHoffmanOne_mul, map_add, Submodule.coe_add]))
  right_distrib _ _ _ := stuffleToHoffmanOne.injective (Subtype.ext (by
    simp only [stuffleToHoffmanOne_mul, map_add, Submodule.coe_add, LinearMap.add_apply]))
  zero_mul _ := stuffleToHoffmanOne.injective (Subtype.ext (by
    simp only [stuffleToHoffmanOne_mul, map_zero, ZeroMemClass.coe_zero, LinearMap.zero_apply]))
  mul_zero _ := stuffleToHoffmanOne.injective (Subtype.ext (by
    simp only [stuffleToHoffmanOne_mul, map_zero, ZeroMemClass.coe_zero]))
  mul_comm _ _ := stuffleToHoffmanOne.injective (Subtype.ext (by
    simp only [stuffleToHoffmanOne_mul]; exact hoffmanStuffle_comm _ _))

/-- The $\mathbb{Q}$-algebra structure on `MzvStuffleAlgebra`. -/
noncomputable instance instAlgebraMzvStuffleAlgebra : Algebra ℚ MzvStuffleAlgebra where
  toSMul := MzvStuffleAlgebra.instSMul
  algebraMap :=
    { toFun := fun q ↦ q • (1 : MzvStuffleAlgebra)
      map_one' := one_smul ℚ _
      map_mul' := fun a b ↦ stuffleToHoffmanOne.injective (Subtype.ext (by
        change (stuffleToHoffmanOne ((a * b) • 1)).1 =
          (stuffleToHoffmanOne ((a • 1) * (b • 1))).1
        rw [stuffleToHoffmanOne_mul, map_smul, map_smul, map_smul, SetLike.val_smul,
          SetLike.val_smul, SetLike.val_smul, stuffleToHoffmanOne_one, LinearMap.map_smul₂,
          map_smul, hoffmanStuffle_one_left one_mem_hoffmanOne, smul_smul]))
      map_zero' := zero_smul ℚ _
      map_add' := fun a b ↦ add_smul a b _ }
  commutes' _ _ := mul_comm _ _
  smul_def' q x := stuffleToHoffmanOne.injective (Subtype.ext (by
    change (stuffleToHoffmanOne (q • x)).1 =
      (stuffleToHoffmanOne ((q • (1 : MzvStuffleAlgebra)) * x)).1
    rw [stuffleToHoffmanOne_mul, map_smul, map_smul, SetLike.val_smul, SetLike.val_smul,
      stuffleToHoffmanOne_one, LinearMap.map_smul₂,
      hoffmanStuffle_one_left (stuffleToHoffmanOne x).2]))

@[simp, grind =] theorem coe_stuffleToHoffmanOne_mzvShuffleToStuffle (x : MzvShuffleAlgebra) :
    (stuffleToHoffmanOne (mzvShuffleToStuffle x) : HoffmanAlgebra) =
      (twoLetterRevAlgEquiv (rhoAlgEquiv x).1).toHoffman := by
  rw [rhoAlgEquiv_apply]; rfl

theorem stuffleToHoffmanOne_mzvShuffleToStuffle_mul (x y : MzvShuffleAlgebra) :
    (stuffleToHoffmanOne (mzvShuffleToStuffle (x * y)) : HoffmanAlgebra) =
      hoffmanShuffle (stuffleToHoffmanOne (mzvShuffleToStuffle x)).1
        (stuffleToHoffmanOne (mzvShuffleToStuffle y)).1 := by
  rw [coe_stuffleToHoffmanOne_mzvShuffleToStuffle, coe_stuffleToHoffmanOne_mzvShuffleToStuffle,
    coe_stuffleToHoffmanOne_mzvShuffleToStuffle, map_mul, Subalgebra.coe_mul, map_mul,
    TwoLetterShuffleAlg.toHoffman_mul]

/-- Explicit stuffle product $[1] * [1] = 2[1, 1] + [2]$. -/
theorem stuffleVec_one_mul_one :
    stuffleVec [1] * stuffleVec [1] = (2 : ℚ) • stuffleVec [1, 1] + stuffleVec [2] := by
  apply stuffleToHoffmanOne.injective; apply Subtype.ext
  rw [stuffleToHoffmanOne_mul, map_add, map_smul, Submodule.coe_add, SetLike.val_smul,
    stuffleToHoffmanOne_stuffleVec, stuffleToHoffmanOne_stuffleVec,
    stuffleToHoffmanOne_stuffleVec]
  have h1 : hoffmanWordOfIndex (([1] : List ℕ+).reverse.map PNat.val) =
      (hoffmanPosIndexEquiv [1]).1 := rfl
  have h11 : hoffmanWordOfIndex (([1, 1] : List ℕ+).reverse.map PNat.val) =
      (hoffmanPosIndexEquiv [1, 1]).1 := rfl
  have h2 : hoffmanWordOfIndex (([2] : List ℕ+).reverse.map PNat.val) =
      (hoffmanPosIndexEquiv [2]).1 := rfl
  rw [h1, h11, h2, hoffmanStuffle_posIndex_single]
  simp [two_smul, add_assoc]

/-- The admissible subspace $\mathcal{H}^0 \subseteq \mathcal{H}_{\mathbb{Z}_{\ge 1}}$
(Eq. `eq:cshafalg`), spanned by basis vectors `mzvVec s` with `IsAdmissibleIndex s`. -/
noncomputable def mzvAdmissibleSubmodule : Submodule ℚ MzvShuffleAlgebra where
  carrier := {x | ∀ s : List ℕ+, x.toFinsupp s ≠ 0 → IsAdmissibleIndex s}
  add_mem' {x y} hx hy s hs := by
    rw [MzvShuffleAlgebra.toFinsupp_add, Finsupp.add_apply] at hs
    by_cases h1 : x.toFinsupp s = 0
    · rw [h1, zero_add] at hs; exact hy s hs
    · exact hx s h1
  zero_mem' s hs := by simp at hs
  smul_mem' q x hx s hs := by
    rw [MzvShuffleAlgebra.toFinsupp_smul, Finsupp.smul_apply, smul_eq_mul] at hs
    exact hx s (right_ne_zero_of_mul hs)

@[simp, grind =] theorem mem_mzvAdmissibleSubmodule_iff {x : MzvShuffleAlgebra} :
    x ∈ mzvAdmissibleSubmodule ↔
      ∀ s : List ℕ+, x.toFinsupp s ≠ 0 → IsAdmissibleIndex s := by rfl

theorem mem_mzvAdmissibleSubmodule_iff_rho_mem {x : MzvShuffleAlgebra} :
    x ∈ mzvAdmissibleSubmodule ↔
      (rhoAlgEquiv x : TwoLetterShuffleAlg) ∈ TwoLetterAdmissibleSubalg := by
  rw [mem_mzvAdmissibleSubmodule_iff, mem_twoLetterAdmissibleSubalg_iff]
  refine ⟨fun hx w hw ↦ ?_, fun hx s hs ↦ ?_⟩
  · rw [rhoAlgEquiv_apply, coeff_rhoLinearEquiv] at hw
    split_ifs at hw with hw1
    · have hweq : twoLetterWordOfIndex (twoLetterPosIndexEquiv.symm ⟨w, hw1⟩) = w := by
        rw [← twoLetterPosIndexEquiv_apply, twoLetterPosIndexEquiv.apply_symm_apply]
      rw [← hweq, isAdmissibleWord_twoLetterWordOfIndex_iff]; exact hx _ hw
    · exact absurd rfl hw
  · rw [← isAdmissibleWord_twoLetterWordOfIndex_iff]
    refine hx (twoLetterWordOfIndex s) ?_
    have hsymm : twoLetterPosIndexEquiv.symm
        ⟨twoLetterWordOfIndex s, isEndX1Word_twoLetterWordOfIndex s⟩ = s := by
      rw [show (⟨twoLetterWordOfIndex s, isEndX1Word_twoLetterWordOfIndex s⟩ :
          {w : TwoLetterWord // IsEndX1Word w}) = twoLetterPosIndexEquiv s from
        Subtype.ext (twoLetterPosIndexEquiv_apply s).symm,
        twoLetterPosIndexEquiv.symm_apply_apply]
    rw [rhoAlgEquiv_apply, coeff_rhoLinearEquiv,
      dite_eq_left (isEndX1Word_twoLetterWordOfIndex s), hsymm]
    exact hs

theorem mem_mzvAdmissibleSubmodule_iff_stuffleToHoffmanOne_mem {x : MzvShuffleAlgebra} :
    x ∈ mzvAdmissibleSubmodule ↔
      (stuffleToHoffmanOne (mzvShuffleToStuffle x) : HoffmanAlgebra) ∈ HoffmanZero := by
  rw [mem_mzvAdmissibleSubmodule_iff_rho_mem,
    mem_twoLetterAdmissibleSubalg_iff_rev_mem_hoffmanZero,
    coe_stuffleToHoffmanOne_mzvShuffleToStuffle]

/-- The admissible shuffle subalgebra $(\mathcal{H}^0, \overline{\sha})$ of
`MzvShuffleAlgebra`. -/
noncomputable def mzvAdmissibleShuffleSubalg : Subalgebra ℚ MzvShuffleAlgebra where
  carrier := mzvAdmissibleSubmodule
  mul_mem' {x y} hx hy := by
    rw [SetLike.mem_coe, mem_mzvAdmissibleSubmodule_iff_rho_mem] at hx hy ⊢
    rw [map_mul, Subalgebra.coe_mul]; exact TwoLetterAdmissibleSubalg.mul_mem hx hy
  one_mem' := by
    rw [SetLike.mem_coe, mem_mzvAdmissibleSubmodule_iff_rho_mem, map_one, Subalgebra.coe_one]
    exact TwoLetterAdmissibleSubalg.one_mem
  add_mem' hx hy := mzvAdmissibleSubmodule.add_mem hx hy
  zero_mem' := mzvAdmissibleSubmodule.zero_mem
  algebraMap_mem' q := by
    rw [SetLike.mem_coe, mem_mzvAdmissibleSubmodule_iff_rho_mem, AlgEquiv.commutes,
      Subalgebra.coe_algebraMap]
    exact TwoLetterAdmissibleSubalg.algebraMap_mem q

/-- The admissible stuffle subalgebra $(\mathcal{H}^0, *)$ of `MzvStuffleAlgebra`. -/
noncomputable def mzvAdmissibleStuffleSubalg : Subalgebra ℚ MzvStuffleAlgebra where
  carrier := {x | mzvShuffleToStuffle.symm x ∈ mzvAdmissibleSubmodule}
  mul_mem' {x y} hx hy := by
    change mzvShuffleToStuffle.symm (x * y) ∈ mzvAdmissibleSubmodule
    rw [mem_mzvAdmissibleSubmodule_iff_stuffleToHoffmanOne_mem, LinearEquiv.apply_symm_apply,
      stuffleToHoffmanOne_mul]
    exact hoffmanStuffle_mem_hoffmanZero
      (by have h := mem_mzvAdmissibleSubmodule_iff_stuffleToHoffmanOne_mem.mp hx
          rwa [LinearEquiv.apply_symm_apply] at h)
      (by have h := mem_mzvAdmissibleSubmodule_iff_stuffleToHoffmanOne_mem.mp hy
          rwa [LinearEquiv.apply_symm_apply] at h)
  one_mem' := by
    change mzvShuffleToStuffle.symm 1 ∈ mzvAdmissibleSubmodule
    rw [mem_mzvAdmissibleSubmodule_iff_stuffleToHoffmanOne_mem, LinearEquiv.apply_symm_apply,
      stuffleToHoffmanOne_one]
    exact one_mem_hoffmanZero
  add_mem' hx hy := by
    change mzvShuffleToStuffle.symm _ ∈ mzvAdmissibleSubmodule
    rw [map_add]; exact mzvAdmissibleSubmodule.add_mem hx hy
  zero_mem' := by
    change mzvShuffleToStuffle.symm 0 ∈ mzvAdmissibleSubmodule
    rw [map_zero]; exact mzvAdmissibleSubmodule.zero_mem
  algebraMap_mem' q := by
    change mzvShuffleToStuffle.symm (algebraMap ℚ MzvStuffleAlgebra q) ∈ mzvAdmissibleSubmodule
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    refine mzvAdmissibleSubmodule.smul_mem q ?_
    rw [mem_mzvAdmissibleSubmodule_iff_stuffleToHoffmanOne_mem, LinearEquiv.apply_symm_apply,
      stuffleToHoffmanOne_one]
    exact one_mem_hoffmanZero

@[simp, grind =] theorem mem_mzvAdmissibleShuffleSubalg_iff {x : MzvShuffleAlgebra} :
    x ∈ mzvAdmissibleShuffleSubalg ↔ x ∈ mzvAdmissibleSubmodule := by rfl

@[simp, grind =] theorem mem_mzvAdmissibleStuffleSubalg_iff {x : MzvStuffleAlgebra} :
    x ∈ mzvAdmissibleStuffleSubalg ↔
      mzvShuffleToStuffle.symm x ∈ mzvAdmissibleSubmodule := by rfl

private lemma stuffleToHoffmanOne_mem_hoffmanZero {x : MzvStuffleAlgebra}
    (hx : x ∈ mzvAdmissibleStuffleSubalg) :
    (stuffleToHoffmanOne x).1 ∈ HoffmanZero := by
  have h := mem_mzvAdmissibleSubmodule_iff_stuffleToHoffmanOne_mem.mp
    (mem_mzvAdmissibleStuffleSubalg_iff.mp hx)
  rwa [LinearEquiv.apply_symm_apply] at h

/-- The stuffle MZV evaluation algebra homomorphism $\zeta_* : (\mathcal{H}^0, *) \to \mathbf{MZV}$
(Eq. `eq:stufhom`). -/
noncomputable def zetaStuffleHom : mzvAdmissibleStuffleSubalg →ₐ[ℚ] mzvSubalgebra where
  toFun x := mzvEvalSubalg (stuffleToHoffmanOne x.1).1
  map_one' := by
    change mzvEvalSubalg (stuffleToHoffmanOne 1).1 = 1
    rw [stuffleToHoffmanOne_one, mzvEvalSubalg_one]
  map_mul' x y := by
    change mzvEvalSubalg (stuffleToHoffmanOne (x.1 * y.1)).1 = _
    rw [stuffleToHoffmanOne_mul,
      mzvEvalSubalg_stuffle (stuffleToHoffmanOne_mem_hoffmanZero x.2)
        (stuffleToHoffmanOne_mem_hoffmanZero y.2)]
  map_zero' := by change mzvEvalSubalg (stuffleToHoffmanOne 0).1 = 0; simp
  map_add' x y := by change mzvEvalSubalg (stuffleToHoffmanOne (x.1 + y.1)).1 = _; simp
  commutes' q := by
    change mzvEvalSubalg (stuffleToHoffmanOne (algebraMap ℚ MzvStuffleAlgebra q)).1 = _
    rw [Algebra.algebraMap_eq_smul_one, map_smul, SetLike.val_smul, stuffleToHoffmanOne_one,
      map_smul, mzvEvalSubalg_one, Algebra.algebraMap_eq_smul_one]

/-- On an admissible basis element $[s] \in \mathcal{H}^0$, `zetaStuffleHom` evaluates to
`MultipleZeta.multipleZeta (s.map PNat.val)`. -/
theorem coe_zetaStuffleHom_stuffleVec {s : List ℕ+} (hs : IsAdmissibleIndex s) :
    ((zetaStuffleHom ⟨stuffleVec s, by
        rw [mem_mzvAdmissibleStuffleSubalg_iff, mzvShuffleToStuffle_symm_stuffleVec,
          mem_mzvAdmissibleSubmodule_iff]
        intro t ht; rw [toFinsupp_mzvVec, Finsupp.single_apply] at ht
        split_ifs at ht with h
        · exact h ▸ hs
        · exact absurd rfl ht⟩ : mzvSubalgebra) : ℝ) =
      multipleZeta (s.map PNat.val) := by
  have hmem : (stuffleToHoffmanOne (stuffleVec s) : HoffmanAlgebra) ∈ HoffmanZero := by
    rw [stuffleToHoffmanOne_stuffleVec]
    refine single_mem_hoffmanZero ?_ 1
    rw [← wordRev_twoLetterWordOfIndex, ← isAdmissibleWord_iff_isHoffmanZeroWord_wordRev,
      isAdmissibleWord_twoLetterWordOfIndex_iff]
    exact hs
  change ((mzvEvalSubalg (stuffleToHoffmanOne (stuffleVec s)).1 : mzvSubalgebra) : ℝ) = _
  rw [coe_mzvEvalSubalg hmem, stuffleToHoffmanOne_stuffleVec,
    hoffmanEval_wordOfIndex mzv (fun c hc ↦ by
      rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos),
    mzv_def, ← List.map_reverse, List.reverse_reverse]

/-- The shuffle MZV evaluation algebra homomorphism $\zeta_{\sha} : (\mathbb{Q}\mathbf{1} \oplus
x_0 \mathbb{Q}\langle x_0, x_1\rangle x_1, \sha) \to \mathbf{MZV}$ (Eq. `eq:shufhom`). -/
noncomputable def zetaShuffleHom : TwoLetterAdmissibleSubalg →ₐ[ℚ] mzvSubalgebra where
  toFun y := mzvEvalSubalg (twoLetterRevAlgEquiv y.1).toHoffman
  map_one' := by
    change mzvEvalSubalg (twoLetterRevAlgEquiv 1).toHoffman = 1
    rw [map_one, TwoLetterShuffleAlg.toHoffman_one, mzvEvalSubalg_one]
  map_mul' x y := by
    have hx := mem_twoLetterAdmissibleSubalg_iff_rev_mem_hoffmanZero.mp x.2
    have hy := mem_twoLetterAdmissibleSubalg_iff_rev_mem_hoffmanZero.mp y.2
    change mzvEvalSubalg (twoLetterRevAlgEquiv (x.1 * y.1)).toHoffman = _
    rw [map_mul, TwoLetterShuffleAlg.toHoffman_mul, mzvEvalSubalg_shuffle hx hy]
  map_zero' := by change mzvEvalSubalg (twoLetterRevAlgEquiv 0).toHoffman = 0; simp
  map_add' x y := by change mzvEvalSubalg (twoLetterRevAlgEquiv (x.1 + y.1)).toHoffman = _; simp
  commutes' q := by
    change mzvEvalSubalg (twoLetterRevAlgEquiv (algebraMap ℚ TwoLetterShuffleAlg q)).toHoffman = _
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, TwoLetterShuffleAlg.toHoffman_smul,
      TwoLetterShuffleAlg.toHoffman_one, map_smul, mzvEvalSubalg_one,
      Algebra.algebraMap_eq_smul_one]

/-- Restriction of $\rho$ to the admissible algebra isomorphism
$(\mathcal{H}^0, \overline{\sha}) \xrightarrow{\sim} (\mathbb{Q}\mathbf{1} \oplus
x_0 \mathbb{Q}\langle x_0, x_1\rangle x_1, \sha)$ (Eq. `eq:rho`). -/
noncomputable def rhoAdmissibleAlgEquiv :
    mzvAdmissibleShuffleSubalg ≃ₐ[ℚ] TwoLetterAdmissibleSubalg :=
  AlgEquiv.ofLinearEquiv
    { toFun := fun x ↦ ⟨(rhoAlgEquiv x.1).1, mem_mzvAdmissibleSubmodule_iff_rho_mem.mp x.2⟩
      invFun := fun y ↦ ⟨rhoAlgEquiv.symm ⟨y.1, twoLetterAdmissibleSubalg_le_shuffleSubalg y.2⟩,
        by rw [mem_mzvAdmissibleShuffleSubalg_iff, mem_mzvAdmissibleSubmodule_iff_rho_mem,
            AlgEquiv.apply_symm_apply]; exact y.2⟩
      map_add' := fun _ _ ↦ by apply Subtype.ext; simp
      map_smul' := fun _ _ ↦ by apply Subtype.ext; simp
      left_inv := fun x ↦ Subtype.ext (rhoAlgEquiv.symm_apply_apply x.1)
      right_inv := fun y ↦ by
        apply Subtype.ext; change (rhoAlgEquiv (rhoAlgEquiv.symm ⟨y.1, _⟩)).1 = y.1
        rw [AlgEquiv.apply_symm_apply] }
    (by apply Subtype.ext; simp)
    (fun _ _ ↦ by apply Subtype.ext; simp)

/-- **Commutative diagram `eq:sthhom`**: $\zeta_{\sha} \circ \rho = \zeta_*$ on $\mathcal{H}^0$. -/
theorem zetaShuffleHom_comp_rho (x : mzvAdmissibleShuffleSubalg) :
    zetaShuffleHom (rhoAdmissibleAlgEquiv x) =
      zetaStuffleHom ⟨mzvShuffleToStuffle x.1, by
        rw [mem_mzvAdmissibleStuffleSubalg_iff, LinearEquiv.symm_apply_apply]; exact x.2⟩ := by
  change mzvEvalSubalg (twoLetterRevAlgEquiv (rhoAlgEquiv x.1).1).toHoffman =
    mzvEvalSubalg (stuffleToHoffmanOne (mzvShuffleToStuffle x.1)).1
  rw [coe_stuffleToHoffmanOne_mzvShuffleToStuffle]

/-- **Finite double shuffle relation**: for $x, y \in \mathcal{H}^0$,
$\zeta_*(x * y) = \zeta_*(x \overline{\sha} y)$. -/
theorem double_shuffle_relation (x y : mzvAdmissibleShuffleSubalg) :
    zetaStuffleHom (⟨mzvShuffleToStuffle x.1, by
        rw [mem_mzvAdmissibleStuffleSubalg_iff, LinearEquiv.symm_apply_apply]; exact x.2⟩ *
      ⟨mzvShuffleToStuffle y.1, by
        rw [mem_mzvAdmissibleStuffleSubalg_iff, LinearEquiv.symm_apply_apply]; exact y.2⟩) =
      zetaStuffleHom ⟨mzvShuffleToStuffle (x.1 * y.1), by
        rw [mem_mzvAdmissibleStuffleSubalg_iff, LinearEquiv.symm_apply_apply]
        exact (x * y).2⟩ := by
  rw [map_mul, ← zetaShuffleHom_comp_rho x, ← zetaShuffleHom_comp_rho y, ← map_mul, ← map_mul]
  exact zetaShuffleHom_comp_rho (x * y)

/-! ### Part 5: Regularized Stuffle Homomorphism, Theorem 1.1, and Diagram `eq:sthhom2` -/

/-- The Ihara--Kaneko--Zagier regularized stuffle algebra homomorphism
$\zeta_* : (\mathcal{H}_{\mathbb{Z}_{\ge 1}}, *) \to \mathbf{MZV}[T]$, extending
`zetaStuffleHom` on $\mathcal{H}^0$ and sending $[1] \mapsto T$. -/
noncomputable def zetaStuffleReg : MzvStuffleAlgebra →ₐ[ℚ] Polynomial mzvSubalgebra where
  toFun x := harmonicRegPoly (stuffleToHoffmanOne x).1
  map_one' := by
    change harmonicRegPoly (stuffleToHoffmanOne 1).1 = 1
    rw [stuffleToHoffmanOne_one, harmonicRegPoly_one]
  map_mul' x y := by
    change harmonicRegPoly (stuffleToHoffmanOne (x * y)).1 = _
    rw [stuffleToHoffmanOne_mul,
      harmonicRegPoly_stuffle (stuffleToHoffmanOne x).2 (stuffleToHoffmanOne y).2]
  map_zero' := by change harmonicRegPoly (stuffleToHoffmanOne 0).1 = 0; simp
  map_add' x y := by change harmonicRegPoly (stuffleToHoffmanOne (x + y)).1 = _; simp
  commutes' q := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, SetLike.val_smul, stuffleToHoffmanOne_one,
      map_smul, harmonicRegPoly_one, Algebra.algebraMap_eq_smul_one]

@[simp, grind =] theorem zetaStuffleReg_of_mem_admissible (x : mzvAdmissibleStuffleSubalg) :
    zetaStuffleReg x.1 = Polynomial.C (zetaStuffleHom x) :=
  harmonicRegPoly_of_mem_hoffmanZero (stuffleToHoffmanOne_mem_hoffmanZero x.2)

@[simp, grind =] theorem zetaStuffleReg_stuffleVec_one :
    zetaStuffleReg (stuffleVec [1]) = Polynomial.X := by
  change harmonicRegPoly (stuffleToHoffmanOne (stuffleVec [1])).1 = Polynomial.X
  rw [stuffleToHoffmanOne_stuffleVec]
  have hy : MonoidAlgebra.single (hoffmanWordOfIndex (([1] : List ℕ+).reverse.map PNat.val))
      (1 : ℚ) = hoffmanY := by simp [hoffmanY_def]
  rw [hy, harmonicRegPoly_hoffmanY]

/-- The extended double shuffle ideal $I_{\mathrm{EDS}}$ of $(\mathcal{H}_{\mathbb{Z}_{\ge 1}},
*)$ (Theorem 1.1 / Eq. `eq:eds`), generated by $x * y - x \overline{\sha} y$ ($x, y \in
\mathcal{H}^0$) and $[1] * y - [1] \overline{\sha} y$ ($y \in \mathcal{H}^0$). -/
noncomputable def edsIdeal : Ideal MzvStuffleAlgebra :=
  Ideal.span
    ({z | ∃ x y : MzvShuffleAlgebra, x ∈ mzvAdmissibleSubmodule ∧ y ∈ mzvAdmissibleSubmodule ∧
        z = mzvShuffleToStuffle x * mzvShuffleToStuffle y - mzvShuffleToStuffle (x * y)} ∪
      {z | ∃ y : MzvShuffleAlgebra, y ∈ mzvAdmissibleSubmodule ∧
        z = stuffleVec [1] * mzvShuffleToStuffle y - mzvShuffleToStuffle (mzvVec [1] * y)})

theorem edsIdeal_def :
    edsIdeal = Ideal.span
      ({z | ∃ x y : MzvShuffleAlgebra, x ∈ mzvAdmissibleSubmodule ∧ y ∈ mzvAdmissibleSubmodule ∧
          z = mzvShuffleToStuffle x * mzvShuffleToStuffle y - mzvShuffleToStuffle (x * y)} ∪
        {z | ∃ y : MzvShuffleAlgebra, y ∈ mzvAdmissibleSubmodule ∧
          z = stuffleVec [1] * mzvShuffleToStuffle y -
            mzvShuffleToStuffle (mzvVec [1] * y)}) := by rfl

/-- **Theorem 1.1**: The extended double shuffle ideal $I_{\mathrm{EDS}}$ lies
in the kernel of the regularized stuffle homomorphism $\zeta_* : (\mathcal{H}_{\mathbb{Z}_{\ge 1}},
*) \to \mathbf{MZV}[T]$. -/
theorem edsIdeal_le_ker_zetaStuffleReg :
    edsIdeal ≤ RingHom.ker zetaStuffleReg.toRingHom := by
  rw [edsIdeal_def, Ideal.span_le]
  rintro z (⟨x, y, hx, hy, rfl⟩ | ⟨y, hy, rfl⟩)
  · rw [SetLike.mem_coe, RingHom.mem_ker]
    change zetaStuffleReg (mzvShuffleToStuffle x * mzvShuffleToStuffle y -
      mzvShuffleToStuffle (x * y)) = 0
    rw [map_sub, sub_eq_zero, map_mul]
    have hx0 := mem_mzvAdmissibleSubmodule_iff_stuffleToHoffmanOne_mem.mp hx
    have hy0 := mem_mzvAdmissibleSubmodule_iff_stuffleToHoffmanOne_mem.mp hy
    change harmonicRegPoly (stuffleToHoffmanOne (mzvShuffleToStuffle x)).1 *
        harmonicRegPoly (stuffleToHoffmanOne (mzvShuffleToStuffle y)).1 =
      harmonicRegPoly (stuffleToHoffmanOne (mzvShuffleToStuffle (x * y))).1
    rw [stuffleToHoffmanOne_mzvShuffleToStuffle_mul,
      harmonicRegPoly_of_mem_hoffmanZero hx0, harmonicRegPoly_of_mem_hoffmanZero hy0,
      harmonicRegPoly_of_mem_hoffmanZero (hoffmanShuffle_mem_hoffmanZero hx0 hy0),
      mzvEvalSubalg_shuffle hx0 hy0, map_mul]
  · rw [SetLike.mem_coe, RingHom.mem_ker]
    change zetaStuffleReg (stuffleVec [1] * mzvShuffleToStuffle y -
      mzvShuffleToStuffle (mzvVec [1] * y)) = 0
    rw [map_sub, sub_eq_zero, map_mul, zetaStuffleReg_stuffleVec_one]
    let u : HoffmanAlgebra := (stuffleToHoffmanOne (mzvShuffleToStuffle y)).1
    have hu : u ∈ HoffmanZero :=
      mem_mzvAdmissibleSubmodule_iff_stuffleToHoffmanOne_mem.mp hy
    have h1 : (stuffleToHoffmanOne (mzvShuffleToStuffle (mzvVec [1]))).1 = hoffmanY := by
      rw [mzvShuffleToStuffle_mzvVec, stuffleToHoffmanOne_stuffleVec]; simp [hoffmanY_def]
    have hdecomp := mul_hoffmanY_pow_eq_sum_shuffleRegProj hu 1
    simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, shuffleRegProj_of_mem_hoffmanZero hu,
      hoffmanShuffle_one_right] at hdecomp
    have hreg := harmonicRegPoly_mul_hoffmanY_pow hu 1
    simp only [pow_one, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, shuffleReg_of_mem_hoffmanZero hu,
      harmonicRegPoly_hoffmanY, harmonicRegPoly_one] at hreg
    have hreg_lhs : harmonicRegPoly (u * hoffmanY) =
        harmonicRegPoly (hoffmanShuffle u hoffmanY) +
          Polynomial.C (shuffleReg (u * hoffmanY)) := by
      have happ := congrArg harmonicRegPoly hdecomp
      rw [map_add, harmonicRegPoly_of_mem_hoffmanZero (shuffleRegProj_mem_hoffmanZero _),
        ← shuffleReg_def] at happ
      exact happ
    have hsh_eq : harmonicRegPoly (hoffmanShuffle u hoffmanY) =
        Polynomial.C (mzvEvalSubalg u) * Polynomial.X :=
      add_right_cancel (b := Polynomial.C (shuffleReg (u * hoffmanY))) (hreg_lhs.symm.trans hreg)
    change Polynomial.X * harmonicRegPoly u =
      harmonicRegPoly (stuffleToHoffmanOne (mzvShuffleToStuffle (mzvVec [1] * y))).1
    rw [stuffleToHoffmanOne_mzvShuffleToStuffle_mul, h1, hoffmanShuffle_comm, hsh_eq,
      harmonicRegPoly_of_mem_hoffmanZero hu, mul_comm]

/-- **Impossibility of diagram `eq:sthhom2` (`Shuffle_Hopf_AlgebraMZV.tex` lines 468–474)**:
there do not exist $\mathbb{Q}$-algebra homomorphisms
$f : (\mathcal{H}_{\mathbb{Z}_{\ge 1}}, *) \to \mathbf{MZV}[T]$ and
$g : (\mathbb{Q}\mathbf{1} \oplus \mathbb{Q}\langle x_0, x_1\rangle x_1, \sha) \to \mathbf{MZV}[T]$
extending $\zeta$ on $\mathcal{H}^0$ (as constant polynomials) and commuting with $\rho$. -/
theorem not_exists_commuting_reg_algHoms :
    ¬ ∃ (f : MzvStuffleAlgebra →ₐ[ℚ] Polynomial mzvSubalgebra)
        (g : TwoLetterShuffleSubalg →ₐ[ℚ] Polynomial mzvSubalgebra),
      (∀ x : mzvAdmissibleStuffleSubalg, f x.1 = Polynomial.C (zetaStuffleHom x)) ∧
      (∀ x : MzvShuffleAlgebra, f (mzvShuffleToStuffle x) = g (rhoAlgEquiv x)) := by
  rintro ⟨f, g, hext, hcomm⟩
  have hst : f (stuffleVec [1] * stuffleVec [1]) =
      (2 : ℚ) • f (stuffleVec [1, 1]) + f (stuffleVec [2]) := by
    rw [stuffleVec_one_mul_one, map_add, map_smul]
  have hsh : f (mzvShuffleToStuffle (mzvVec [1] * mzvVec [1])) =
      (2 : ℚ) • f (stuffleVec [1, 1]) := by
    rw [mzvVec_one_mul_one, map_smul, mzvShuffleToStuffle_mzvVec, map_smul]
  have heq_sq : f (stuffleVec [1] * stuffleVec [1]) =
      f (mzvShuffleToStuffle (mzvVec [1] * mzvVec [1])) := by
    rw [map_mul, ← mzvShuffleToStuffle_mzvVec [1], hcomm (mzvVec [1]), ← map_mul, ← map_mul,
      ← hcomm (mzvVec [1] * mzvVec [1])]
  rw [hst, hsh] at heq_sq
  have hf2 : f (stuffleVec [2]) = 0 := by
    simpa [add_sub_cancel_left] using sub_eq_zero.mpr heq_sq
  have h2adm : stuffleVec [2] ∈ mzvAdmissibleStuffleSubalg := by
    rw [mem_mzvAdmissibleStuffleSubalg_iff, mzvShuffleToStuffle_symm_stuffleVec,
      mem_mzvAdmissibleSubmodule_iff]
    intro t ht; rw [toFinsupp_mzvVec, Finsupp.single_apply] at ht
    split_ifs at ht with h
    · subst h; simp
    · exact absurd rfl ht
  have hf2_val := hext ⟨stuffleVec [2], h2adm⟩
  rw [hf2, ← map_zero Polynomial.C] at hf2_val
  have hzeta0 : zetaStuffleHom ⟨stuffleVec [2], h2adm⟩ = 0 :=
    Polynomial.C_injective hf2_val.symm
  have hreal : (multipleZeta [2] : ℝ) = 0 := by
    have hcoe := coe_zetaStuffleHom_stuffleVec (s := [2]) (by simp)
    rw [show ([2] : List ℕ+).map PNat.val = [2] from rfl] at hcoe
    rw [← hcoe, hzeta0, ZeroMemClass.coe_zero]
  linarith [multipleZeta_singleton_pos (s := 2) le_rfl]

/-! ### Part 6: Section 1.2 Non-Compatibility Remarks -/

/-- The index deconcatenation linear map
$\Delta_{\mathrm{dec}}([s_1, \dots, s_k]) = \sum_{i=0}^{k} [s_1, \dots, s_i] \otimes
[s_{i+1}, \dots, s_k]$ on `MzvShuffleAlgebra`. -/
noncomputable def indexDeconcat :
    MzvShuffleAlgebra →ₗ[ℚ] MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra :=
  mzvBasis.constr ℚ fun s ↦
    ∑ i ∈ Finset.range (s.length + 1), mzvVec (s.take i) ⊗ₜ[ℚ] mzvVec (s.drop i)

@[simp, grind =] theorem indexDeconcat_mzvVec (s : List ℕ+) :
    indexDeconcat (mzvVec s) =
      ∑ i ∈ Finset.range (s.length + 1), mzvVec (s.take i) ⊗ₜ[ℚ] mzvVec (s.drop i) := by
  conv_lhs => rw [← mzvBasis_apply s, indexDeconcat, Module.Basis.constr_basis]

/-- **Section 1.2 non-compatibility (`Shuffle_Hopf_AlgebraMZV.tex` lines 504–506)**:
index deconcatenation is not multiplicative with respect to the MZV shuffle product
$\overline{\sha}$, witnessed on $[2]$ and $[1]$. -/
theorem indexDeconcat_not_mul_compat :
    indexDeconcat (mzvVec [2] * mzvVec [1]) ≠
      indexDeconcat (mzvVec [2]) * indexDeconcat (mzvVec [1]) := by
  intro heq
  let φ : MzvShuffleAlgebra ⊗[ℚ] MzvShuffleAlgebra →ₗ[ℚ] ℚ :=
    TensorProduct.lift
      (LinearMap.mk₂ ℚ (fun x y ↦ x.toFinsupp [2] * y.toFinsupp [1])
        (fun x₁ x₂ y ↦ by simp [add_mul]) (fun q x y ↦ by simp [mul_assoc])
        (fun x y₁ y₂ ↦ by simp [mul_add]) (fun q x y ↦ by simp [mul_left_comm]))
  have hφ : ∀ s t : List ℕ+, φ (mzvVec s ⊗ₜ[ℚ] mzvVec t) =
      (if s = [2] then 1 else 0) * (if t = [1] then 1 else 0) := fun s t ↦ by
    change (mzvVec s).toFinsupp [2] * (mzvVec t).toFinsupp [1] = _
    simp [Finsupp.single_apply]
  have hφ_one_left : ∀ y : MzvShuffleAlgebra, φ ((1 : MzvShuffleAlgebra) ⊗ₜ[ℚ] y) = 0 := fun y ↦ by
    change (1 : MzvShuffleAlgebra).toFinsupp [2] * y.toFinsupp [1] = 0
    rw [mzvShuffle_one_def, toFinsupp_mzvVec]; simp
  have hφ_one_right : ∀ x : MzvShuffleAlgebra, φ (x ⊗ₜ[ℚ] (1 : MzvShuffleAlgebra)) = 0 :=
    fun x ↦ by
      change x.toFinsupp [2] * (1 : MzvShuffleAlgebra).toFinsupp [1] = 0
      rw [mzvShuffle_one_def, toFinsupp_mzvVec]; simp
  have hval := congrArg φ heq
  rw [mzvVec_two_mul_one, map_add, map_smul, map_add, map_smul, indexDeconcat_mzvVec,
    indexDeconcat_mzvVec, indexDeconcat_mzvVec, indexDeconcat_mzvVec] at hval
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, ← mzvShuffle_one_def,
    one_mul, mul_one, map_add, hφ, hφ_one_left, hφ_one_right] at hval
  norm_num at hval

private noncomputable def twoLetterWordDeconcatElem (w : TwoLetterWord) :
    TwoLetterShuffleAlg ⊗[ℚ] TwoLetterShuffleAlg :=
  ∑ i ∈ Finset.range (w.toList.length + 1),
    TwoLetterShuffleAlg.single (FreeMonoid.ofList (w.toList.take i)) 1 ⊗ₜ[ℚ]
      TwoLetterShuffleAlg.single (FreeMonoid.ofList (w.toList.drop i)) 1

/-- The word deconcatenation linear map
$\Delta_{\mathrm{dec}}(w) = \sum_{i=0}^{|w|} w_{[1..i]} \otimes w_{[i+1..|w|]}$ on
`TwoLetterShuffleAlg`. -/
noncomputable def twoLetterDeconcat :
    TwoLetterShuffleAlg →ₗ[ℚ] TwoLetterShuffleAlg ⊗[ℚ] TwoLetterShuffleAlg :=
  (hoffmanLinearLift twoLetterWordDeconcatElem).comp
    ({ toFun := TwoLetterShuffleAlg.toHoffman
       map_add' := TwoLetterShuffleAlg.toHoffman_add
       map_smul' := TwoLetterShuffleAlg.toHoffman_smul } :
      TwoLetterShuffleAlg →ₗ[ℚ] HoffmanAlgebra)

@[simp, grind =] theorem twoLetterDeconcat_single (w : TwoLetterWord) (c : ℚ) :
    twoLetterDeconcat (TwoLetterShuffleAlg.single w c) =
      c • ∑ i ∈ Finset.range (w.toList.length + 1),
        TwoLetterShuffleAlg.single (FreeMonoid.ofList (w.toList.take i)) 1 ⊗ₜ[ℚ]
          TwoLetterShuffleAlg.single (FreeMonoid.ofList (w.toList.drop i)) 1 := by
  change hoffmanLinearLift twoLetterWordDeconcatElem (TwoLetterShuffleAlg.single w c).toHoffman = _
  rw [TwoLetterShuffleAlg.toHoffman_single, hoffmanLinearLift_single]; rfl

/-- **Section 1.2 word deconcatenation of $x_0^2 x_1 = \rho([3])$ (`Shuffle_Hopf_AlgebraMZV.tex`
lines 515–516)**:
$$\Delta_{\mathrm{dec}}(x_0^2 x_1) = x_0^2 x_1 \otimes 1 + x_0^2 \otimes x_1
  + x_0 \otimes x_0 x_1 + 1 \otimes x_0^2 x_1.$$ -/
theorem twoLetterDeconcat_rho_three :
    twoLetterDeconcat (rhoAlgEquiv (mzvVec [3]) : TwoLetterShuffleAlg) =
      TwoLetterShuffleAlg.single (FreeMonoid.of .x ^ 2 * FreeMonoid.of .y) 1 ⊗ₜ[ℚ] 1 +
        TwoLetterShuffleAlg.single (FreeMonoid.of .x ^ 2) 1 ⊗ₜ[ℚ]
          TwoLetterShuffleAlg.single (FreeMonoid.of .y) 1 +
        TwoLetterShuffleAlg.single (FreeMonoid.of .x) 1 ⊗ₜ[ℚ]
          TwoLetterShuffleAlg.single (FreeMonoid.of .x * FreeMonoid.of .y) 1 +
        1 ⊗ₜ[ℚ] TwoLetterShuffleAlg.single (FreeMonoid.of .x ^ 2 * FreeMonoid.of .y) 1 := by
  rw [rhoAlgEquiv_mzvVec, twoLetterDeconcat_single, one_smul ℚ]
  have hlist : (twoLetterWordOfIndex [3]).toList = [.x, .x, .y] := by
    simp [pow_two, FreeMonoid.toList_mul]
  have hlen : (twoLetterWordOfIndex [3]).toList.length + 1 = 4 := by rw [hlist]; rfl
  rw [hlen, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, hlist]
  simp only [List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons]
  have hw3 : ({ toList := [HoffmanLetter.x, HoffmanLetter.x, HoffmanLetter.y] } : TwoLetterWord) =
      FreeMonoid.of HoffmanLetter.x ^ 2 * FreeMonoid.of HoffmanLetter.y := by
    simp [pow_two, mul_assoc]
  have hw2 : ({ toList := [HoffmanLetter.x, HoffmanLetter.x] } : TwoLetterWord) =
      FreeMonoid.of HoffmanLetter.x ^ 2 := by simp [pow_two]
  have hw12 : ({ toList := [HoffmanLetter.x, HoffmanLetter.y] } : TwoLetterWord) =
      FreeMonoid.of HoffmanLetter.x * FreeMonoid.of HoffmanLetter.y := by simp
  have hw1 : ({ toList := [HoffmanLetter.x] } : TwoLetterWord) =
      FreeMonoid.of HoffmanLetter.x := rfl
  have hwy : ({ toList := [HoffmanLetter.y] } : TwoLetterWord) =
      FreeMonoid.of HoffmanLetter.y := rfl
  have hw0 : ({ toList := [] } : TwoLetterWord) = 1 := rfl
  rw [hw0, hw1, hw2, hw3, hw12, hwy, TwoLetterShuffleAlg.single_one_one]
  abel

/-- **Section 1.2 word-deconcatenation non-closure (`Shuffle_Hopf_AlgebraMZV.tex` lines 515–517)**:
in the word deconcatenation of $x_0^2 x_1 = \rho([3])$, the intermediate left factors $x_0$ and
$x_0^2$ do not belong to `TwoLetterShuffleSubalg`. -/
theorem wordDeconcat_x0_sq_x1_terms_not_mem :
    TwoLetterShuffleAlg.single (FreeMonoid.of .x) 1 ∉ TwoLetterShuffleSubalg ∧
      TwoLetterShuffleAlg.single (FreeMonoid.of .x ^ 2) 1 ∉ TwoLetterShuffleSubalg := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hx := mem_twoLetterShuffleSubalg_iff.mp h (FreeMonoid.of HoffmanLetter.x) (by simp)
    rcases (isEndX1Word_iff _).mp hx with h1 | hlast
    · exact FreeMonoid.of_ne_one HoffmanLetter.x h1
    · simp at hlast
  · have hx := mem_twoLetterShuffleSubalg_iff.mp h (FreeMonoid.of HoffmanLetter.x ^ 2) (by simp)
    rcases (isEndX1Word_iff _).mp hx with h1 | hlast
    · have := congrArg (fun w : TwoLetterWord ↦ w.toList.length) h1
      simp [pow_two, FreeMonoid.toList_mul] at this
    · simp [pow_two, FreeMonoid.toList_mul] at hlast

/-- **Section 1.2 non-pullback of word deconcatenation (`Shuffle_Hopf_AlgebraMZV.tex` lines
515–518)**: $\Delta_{\mathrm{dec}}(\rho([3]))$ does not lie in the image of
`TwoLetterShuffleSubalg ⊗[ℚ] TwoLetterShuffleSubalg` inside
`TwoLetterShuffleAlg ⊗[ℚ] TwoLetterShuffleAlg`, so word deconcatenation does not pull back to a
coproduct on `MzvShuffleAlgebra`. -/
theorem twoLetterDeconcat_rho_three_not_mem :
    twoLetterDeconcat (rhoAlgEquiv (mzvVec [3]) : TwoLetterShuffleAlg) ∉
      LinearMap.range (Algebra.TensorProduct.map
        TwoLetterShuffleSubalg.val TwoLetterShuffleSubalg.val).toLinearMap := by
  rintro ⟨z, hz⟩
  let wx : TwoLetterWord := FreeMonoid.of HoffmanLetter.x
  let wy : TwoLetterWord := FreeMonoid.of HoffmanLetter.y
  let ψ : TwoLetterShuffleAlg ⊗[ℚ] TwoLetterShuffleAlg →ₗ[ℚ] ℚ :=
    TensorProduct.lift
      (LinearMap.mk₂ ℚ
        (fun x y ↦ x.toHoffman.coeff wx * y.toHoffman.coeff (wx * wy))
        (fun x₁ x₂ y ↦ by simp [add_mul])
        (fun q x y ↦ by simp [mul_assoc])
        (fun x y₁ y₂ ↦ by simp [mul_add])
        (fun q x y ↦ by simp [mul_left_comm]))
  have hψ_tmul : ∀ a b : TwoLetterShuffleAlg,
      ψ (a ⊗ₜ[ℚ] b) = a.toHoffman.coeff wx * b.toHoffman.coeff (wx * wy) := fun _ _ ↦ rfl
  have hψ_zero : ∀ u : TwoLetterShuffleSubalg ⊗[ℚ] TwoLetterShuffleSubalg,
      ψ ((Algebra.TensorProduct.map TwoLetterShuffleSubalg.val TwoLetterShuffleSubalg.val) u) =
        0 := by
    intro u; refine TensorProduct.inductionOn u (fun a b ↦ ?_) (fun u₁ u₂ h1 h2 ↦ ?_)
    · change a.1.toHoffman.coeff wx * _ = 0
      have ha0 : a.1.toHoffman.coeff wx = 0 := by
        by_contra hne
        rcases (isEndX1Word_iff _).mp (mem_twoLetterShuffleSubalg_iff.mp a.2 _ hne) with h1 | hlast
        · exact FreeMonoid.of_ne_one HoffmanLetter.x h1
        · simp [wx] at hlast
      rw [ha0, zero_mul]
    · rw [map_add, map_add, h1, h2, add_zero]
  have hlhs : ψ (twoLetterDeconcat (rhoAlgEquiv (mzvVec [3]) : TwoLetterShuffleAlg)) = 0 := by
    rw [← hz]; exact hψ_zero z
  rw [twoLetterDeconcat_rho_three, map_add, map_add, map_add] at hlhs
  have h1 : ψ (TwoLetterShuffleAlg.single (wx ^ 2 * wy) 1 ⊗ₜ[ℚ] 1) = 0 := by
    have hne : wx ^ 2 * wy ≠ wx := by
      intro heq; have := congrArg (fun w : TwoLetterWord ↦ w.toList.length) heq
      simp [wx, wy, pow_two, FreeMonoid.toList_mul] at this
    rw [hψ_tmul, TwoLetterShuffleAlg.toHoffman_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
  have h2 : ψ (TwoLetterShuffleAlg.single (wx ^ 2) 1 ⊗ₜ[ℚ] TwoLetterShuffleAlg.single wy 1) =
      0 := by
    have hne : wx ^ 2 ≠ wx := by
      intro heq; have := congrArg (fun w : TwoLetterWord ↦ w.toList.length) heq
      simp [wx, pow_two, FreeMonoid.toList_mul] at this
    rw [hψ_tmul, TwoLetterShuffleAlg.toHoffman_single, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_mul]
  have h3 : ψ (TwoLetterShuffleAlg.single wx 1 ⊗ₜ[ℚ] TwoLetterShuffleAlg.single (wx * wy) 1) =
      1 := by
    rw [hψ_tmul, TwoLetterShuffleAlg.toHoffman_single, TwoLetterShuffleAlg.toHoffman_single]
    simp
  have h4 : ψ (1 ⊗ₜ[ℚ] TwoLetterShuffleAlg.single (wx ^ 2 * wy) 1) = 0 := by
    rw [hψ_tmul, TwoLetterShuffleAlg.toHoffman_one, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun h : (1 : TwoLetterWord) = wx ↦
        (FreeMonoid.of_ne_one HoffmanLetter.x h.symm).elim), zero_mul]
  rw [h1, h2, h3, h4] at hlhs
  norm_num at hlhs

end Papers.arxiv_2401_01372

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import Papers.arxiv_2412_20028.YangBaxter
public import Mathlib.Data.List.TFAE
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Factorizable Anti-Leibniz Bialgebras and Drinfeld Doubles

This module formalizes the factorizable anti-Leibniz bialgebra theory in the first half of
Subsection 3.3 of Bo Hou and Zhanpeng Cui, *Quasi-triangular, triangular, factorizable
anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation* (`arXiv:2412.20028`), under
standard Lean axioms: the coboundary dual multiplication $\cdot_r$ on $A^*$, the factorization
map $\mathcal{I} = r^\sharp - \tau(r)^\sharp : A^* \to A$ and operator characterizations of the
invariance of $r - \tau(r)$, the equivalence between solutions of the aLYBE and anti-Leibniz
homomorphism properties of $r^\sharp$ and $\tau(r)^\sharp$ on $(A^*, \cdot_r)$, factorizable
anti-Leibniz bialgebras and their direct-sum subalgebra embedding and decomposition $a = a_+ + a_-$,
and the factorizability of the Drinfeld double $(A \bowtie A^*, \ast, \Delta_{\tilde{r}})$
together with the explicit $4$-dimensional example on $D(\Lambda^2_1)$.

## Main declarations

- `coboundaryDualMul`, `coboundaryDualMul_eq_comulDualMul`, `CoboundaryDual`.
- `rFactorMap`, `rFactorMap_eq_rSharp_sub`, `dual_rFactorMap_skew`,
  `isInvariantTensor_sub_comm_iff_rFactorMap_coregRight`,
  `isInvariantTensor_sub_comm_iff_rFactorMap_rightMul`.
- `alybe_coboundaryDual_rSharp_tfae`, `isALYBESolution_iff_coboundaryDual_rSharp_hom`,
  `isALYBESolution_iff_coboundaryDual_rSharp_comm_hom`, `rSharpHom`, `rSharpCommHom`.
- `IsFactorizable`, `rFactorEquiv`, `isTriangular_iff_rFactorMap_eq_zero_of_isQuasiTriangular`,
  `rSharpProd`, `subProdLinear`, `rFactorMap_eq_subProdLinear_comp_rSharpProd`.
- `rSharpProdHom`, `rSharpProdSubalgebra`, `rSharpProdSubalgebraEquiv`, `factorizablePos`,
  `factorizableNeg`, `factorizablePos_add_factorizableNeg`,
  `factorizable_existsUnique_coupled_decomp`, `factorizable_uncoupled_unique_iff_disjoint`,
  `prop_3_25_uncoupled_uniqueness_counterexample`.
- `drinfeldRFactorEquiv`, `isFactorizable_drinfeldR`, `lambda21DrinfeldBasis`,
  `lambda21_drinfeldDouble_factorizable_example`.

## Source correspondence

- Coboundary dual multiplication $\cdot_r$ (`antLeib.tex`, lines 1618–1626):
  `coboundaryDualMul`, `coboundaryDualMul_eq_comulDualMul`, `CoboundaryDual`.
- `\label{lem:inva}` (`antLeib.tex`, lines 1631–1648): `rFactorMap`, `dual_rFactorMap_skew`,
  `isInvariantTensor_sub_comm_iff_rFactorMap_coregRight`,
  `isInvariantTensor_sub_comm_iff_rFactorMap_rightMul` (noting that the superscripts on line 1635
  write $(\mathbf{l}_A^* - \mathbf{r}_A^*)(a)\mathcal{I}$ for $(\mathbf{l}_A - \mathbf{r}_A)(a)
  \mathcal{I}$, which is written without stars in the proof on line 1646).
- `\label{pro:r-homo}` (`antLeib.tex`, lines 1650–1702): `alybe_coboundaryDual_rSharp_tfae`,
  `isALYBESolution_iff_coboundaryDual_rSharp_hom`,
  `isALYBESolution_iff_coboundaryDual_rSharp_comm_hom`, `rSharpHom`, `rSharpCommHom`.
- `\label{defi:fact}` and triangularity criterion (`antLeib.tex`, lines 1708–1725):
  `IsFactorizable`, `isTriangular_iff_rFactorMap_eq_zero_of_isQuasiTriangular`, `rSharpProd`,
  `rFactorMap_eq_subProdLinear_comp_rSharpProd`.
- `\label{pro:deco}` (`antLeib.tex`, lines 1728–1753): `rSharpProdSubalgebra`,
  `rSharpProdSubalgebraEquiv`, `factorizablePos_add_factorizableNeg`,
  `factorizable_existsUnique_coupled_decomp`, `factorizable_uncoupled_unique_iff_disjoint`.
- `\label{pro:doufact}` and `\label{ex:double-fact}` (`antLeib.tex`, lines 1765–1832):
  `drinfeldRFactorEquiv`, `isFactorizable_drinfeldR`, `lambda21DrinfeldBasis`,
  `lambda21_drinfeldDouble_factorizable_example`.

## Formalization Notes

- In `\label{pro:deco}` (`arXiv:2412.20028`, `antLeib.tex`, lines 1733–1734 and 1751–1752), the
  statement asserts that for any factorizable coboundary anti-Leibniz bialgebra $(A, \cdot,
  \Delta_r)$, every $a \in A$ has a unique decomposition $a = a_+ + a_-$ with arbitrary
  $a_+ \in \mathrm{Im}(r^\sharp)$ and $a_- \in \mathrm{Im}(\tau(r)^\sharp)$. The proof shows
  existence via $a_+ = r^\sharp(\mathcal{I}^{-1}(a))$ and $a_- = -\tau(r)^\sharp(\mathcal{I}^{-1}
  (a))$ and deduces uniqueness from bijectivity of $\mathcal{I}$, which establishes uniqueness of
  the **coupled** decomposition with $(a_+, -a_-) \in \mathrm{Im}(r^\sharp \oplus \tau(r)^\sharp)$
  (`factorizable_existsUnique_coupled_decomp`), whereas uncoupled uniqueness holds if and only if
  $\mathrm{Im}(r^\sharp) \cap \mathrm{Im}(\tau(r)^\sharp) = \{0\}$
  (`factorizable_uncoupled_unique_iff_disjoint`). On the $4$-dimensional non-commutative Drinfeld
  double $D(\Lambda^2_1)$ over $\mathbb{Q}$, the perturbed tensor $r' = \tilde{r} + f_0 \otimes e_1
  + e_1 \otimes f_0$ is factorizable with $0 \neq e_1 \in \mathrm{Im}((r')^\sharp) \cap
  \mathrm{Im}(\tau(r')^\sharp)$, refuting uncoupled uniqueness
  (`prop_3_25_uncoupled_uniqueness_counterexample`).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2412_20028

/-! ### Coboundary dual multiplication $\cdot_r$ and factorization map $\mathcal{I}$ -/

section CoboundaryDualDefs
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Multiplication $\cdot_r$ on $A^*$ dual to the coboundary comultiplication $\Delta_r$, defined
by $\xi_1 \cdot_r \xi_2 = \mathbf{l}_A^*(r^\sharp(\xi_1))(\xi_2) +
(\mathbf{l}_A^* - \mathbf{r}_A^*)(\tau(r)^\sharp(\xi_2))(\xi_1)$. -/
def coboundaryDualMul (r : A ⊗[R] A) :
    Module.Dual R A →ₗ[R] Module.Dual R A →ₗ[R] Module.Dual R A :=
  LinearMap.mk₂ R
    (fun ξ₁ ξ₂ ↦
      coregLeft R A (rSharp r ξ₁) ξ₂ +
        coregRight R A (rSharp (TensorProduct.comm R A A r) ξ₂) ξ₁)
    (fun ξ₁ ξ₂ η ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c ξ₁ ξ₂ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])
    (fun ξ₁ η₁ η₂ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c ξ₁ ξ₂ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add])

/-- Evaluation of `coboundaryDualMul` on two covectors $\xi_1, \xi_2 \in A^*$. -/
@[simp, grind =] theorem coboundaryDualMul_apply (r : A ⊗[R] A) (ξ₁ ξ₂ : Module.Dual R A) :
    coboundaryDualMul r ξ₁ ξ₂ =
      coregLeft R A (rSharp r ξ₁) ξ₂ +
        coregRight R A (rSharp (TensorProduct.comm R A A r) ξ₂) ξ₁ := by
  simp [coboundaryDualMul]

/-- The operator-form dual product `coboundaryDualMul r` coincides with `comulDualMul` of the
coboundary comultiplication `coboundaryComul r`. -/
theorem coboundaryDualMul_eq_comulDualMul (r : A ⊗[R] A) :
    coboundaryDualMul r = comulDualMul (coboundaryComul r) := by
  ext ξ₁ ξ₂ a
  simp only [coboundaryDualMul_apply, LinearMap.add_apply, coregLeft_apply, coregRight_apply,
    comulDualMul_apply]
  refine TensorProduct.inductionOn r (fun x y ↦ ?_) fun u v hu hv ↦ by
    simp only [rSharp_add, LinearMap.add_apply, add_mul, mul_add, map_add, coboundaryComul_add,
      add_sub_add_comm] at hu hv ⊢
    linear_combination hu + hv
  simp only [rSharp_tmul, TensorProduct.comm_tmul, coboundaryComul_tmul, map_add, dualPair2_tmul,
    smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_eq_mul]
  ring

/-- Dual space $A^*$ equipped with the coboundary dual multiplication $\cdot_r$. -/
abbrev CoboundaryDual (r : A ⊗[R] A) : Type _ := DualSpaceAlg (coboundaryDualMul r)

/-- If $(A, \Delta_r)$ is an anti-Leibniz coalgebra, then `coboundaryDualMul r` satisfies the
anti-Leibniz identity. -/
theorem IsAntiLeibnizCoalgebra.isAntiLeibnizMul_coboundaryDualMul {r : A ⊗[R] A}
    (hΔ : IsAntiLeibnizCoalgebra (coboundaryComul r)) :
    IsAntiLeibnizMul (coboundaryDualMul r) := by
  rw [coboundaryDualMul_eq_comulDualMul]
  exact hΔ.isAntiLeibnizMul

end CoboundaryDualDefs

section CoboundaryDualQuasiTriangular
variable {R A : Type*} [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A]

/-- If $r$ is quasi-triangular, then `coboundaryDualMul r` satisfies the anti-Leibniz identity. -/
theorem IsQuasiTriangular.isAntiLeibnizMul_coboundaryDualMul {r : A ⊗[R] A}
    (hqt : IsQuasiTriangular r) : IsAntiLeibnizMul (coboundaryDualMul r) :=
  hqt.isAntiLeibnizBialgebra.1.isAntiLeibnizMul_coboundaryDualMul

/-- Anti-Leibniz ring constructor on `CoboundaryDual r` when $r$ is quasi-triangular. -/
@[instance_reducible]
def coboundaryDualAntiLeibnizRing {r : A ⊗[R] A} (hqt : IsQuasiTriangular r) :
    AntiLeibnizRing (CoboundaryDual r) :=
  let _ := hqt.isAntiLeibnizMul_coboundaryDualMul
  inferInstance

/-- Anti-Leibniz algebra constructor on `CoboundaryDual r` when $r$ is quasi-triangular. -/
@[instance_reducible]
def coboundaryDualAntiLeibnizAlgebra {r : A ⊗[R] A} (hqt : IsQuasiTriangular r) :
    let _ : AntiLeibnizRing (CoboundaryDual r) := coboundaryDualAntiLeibnizRing hqt
    AntiLeibnizAlgebra R (CoboundaryDual r) :=
  let _ := hqt.isAntiLeibnizMul_coboundaryDualMul
  inferInstance

end CoboundaryDualQuasiTriangular

section RFactorMapDefs
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Transpose duality $\langle \xi_1, \tau(r)^\sharp(\xi_2) \rangle =
\langle \xi_2, r^\sharp(\xi_1) \rangle$ between $r^\sharp$ and $\tau(r)^\sharp$. -/
theorem dual_rSharp_comm_eq (r : V ⊗[R] V) (ξ₁ ξ₂ : Module.Dual R V) :
    ξ₁ (rSharp (TensorProduct.comm R V V r) ξ₂) = ξ₂ (rSharp r ξ₁) :=
  TensorProduct.inductionOn r
    (fun x y ↦ by
      simp only [TensorProduct.comm_tmul, rSharp_tmul, map_smul, smul_eq_mul, mul_comm])
    fun u v hu hv ↦ by
      simp only [map_add, rSharp_add, LinearMap.add_apply] at hu hv ⊢
      linear_combination hu + hv

/-- Factorization linear map $\mathcal{I} = r^\sharp - \tau(r)^\sharp : V^* \to_R V$ associated to
a $2$-tensor $r \in V \otimes_R V$. -/
def rFactorMap (r : V ⊗[R] V) : Module.Dual R V →ₗ[R] V :=
  rSharp r - rSharp (TensorProduct.comm R V V r)

/-- Unapplied operator definition of `rFactorMap`. -/
theorem rFactorMap_def (r : V ⊗[R] V) :
    rFactorMap r = rSharp r - rSharp (TensorProduct.comm R V V r) := by
  ext; simp [rFactorMap]

/-- Evaluation of `rFactorMap`. -/
@[simp, grind =] theorem rFactorMap_apply (r : V ⊗[R] V) (ξ : Module.Dual R V) :
    rFactorMap r ξ = rSharp r ξ - rSharp (TensorProduct.comm R V V r) ξ := by
  simp [rFactorMap]

/-- `rFactorMap r` equals `rSharp` applied to the skew-symmetrized tensor $r - \tau(r)$. -/
theorem rFactorMap_eq_rSharp_sub (r : V ⊗[R] V) :
    rFactorMap r = rSharp (r - TensorProduct.comm R V V r) :=
  (rFactorMap_def r).trans (rSharp_sub r (TensorProduct.comm R V V r)).symm

/-- Transposing the tensor negates `rFactorMap`: $\mathcal{I}_{\tau(r)} = -\mathcal{I}_r$. -/
@[simp] theorem rFactorMap_comm (r : V ⊗[R] V) :
    rFactorMap (TensorProduct.comm R V V r) = -rFactorMap r := by
  ext ξ
  simp [rFactorMap_apply, TensorProduct.comm_comm]

/-- Skew-self-duality $\langle \xi_2, \mathcal{I}(\xi_1) \rangle =
-\langle \xi_1, \mathcal{I}(\xi_2) \rangle$ of `rFactorMap`. -/
theorem dual_rFactorMap_skew (r : V ⊗[R] V) (ξ₁ ξ₂ : Module.Dual R V) :
    ξ₂ (rFactorMap r ξ₁) = -ξ₁ (rFactorMap r ξ₂) := by
  simp only [rFactorMap_apply, map_sub, dual_rSharp_comm_eq]
  ring

/-- Product map $r^\sharp \oplus \tau(r)^\sharp : V^* \to_R V \times V$. -/
def rSharpProd (r : V ⊗[R] V) : Module.Dual R V →ₗ[R] V × V :=
  (rSharp r).prod (rSharp (TensorProduct.comm R V V r))

/-- Unapplied definition of `rSharpProd`. -/
theorem rSharpProd_def (r : V ⊗[R] V) :
    rSharpProd r = (rSharp r).prod (rSharp (TensorProduct.comm R V V r)) := by
  ext <;> simp [rSharpProd]

/-- Evaluation of `rSharpProd`. -/
@[simp, grind =] theorem rSharpProd_apply (r : V ⊗[R] V) (ξ : Module.Dual R V) :
    rSharpProd r ξ = (rSharp r ξ, rSharp (TensorProduct.comm R V V r) ξ) := by
  simp [rSharpProd]

/-- Difference map $(a_1, a_2) \mapsto a_1 - a_2$ on $V \times V$. -/
def subProdLinear : (V × V) →ₗ[R] V := LinearMap.fst R V V - LinearMap.snd R V V

/-- Unapplied definition of `subProdLinear`. -/
theorem subProdLinear_def :
    subProdLinear (R := R) (V := V) = LinearMap.fst R V V - LinearMap.snd R V V :=
  LinearMap.ext fun _ ↦ by simp [subProdLinear]

/-- Evaluation of `subProdLinear`. -/
@[simp, grind =] theorem subProdLinear_apply (p : V × V) :
    subProdLinear (R := R) p = p.1 - p.2 := by
  simp [subProdLinear]

/-- Factorization of $\mathcal{I} = r^\sharp - \tau(r)^\sharp$ through $r^\sharp \oplus
\tau(r)^\sharp$ followed by $(a_1, a_2) \mapsto a_1 - a_2$. -/
theorem rFactorMap_eq_subProdLinear_comp_rSharpProd (r : V ⊗[R] V) :
    rFactorMap r = (subProdLinear (R := R) (V := V)).comp (rSharpProd r) :=
  LinearMap.ext fun _ ↦ by simp

end RFactorMapDefs

/-! ### Invariance of $r - \tau(r)$ and homomorphism characterizations of the aLYBE -/

section InvarianceAndHomomorphisms
variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]

private theorem eq_zero_of_dualPair2_zero_local {U V : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] {t : U ⊗[k] V}
    (h : ∀ (ξ : Module.Dual k U) (η : Module.Dual k V), dualPair2 ξ η t = 0) : t = 0 := by
  have heval : ∀ η : Module.Dual k V, evalRight η t = 0 := fun η ↦
    (Module.forall_dual_apply_eq_zero_iff k _).mp fun ξ ↦ by
      have hd : ξ (evalRight η t) = dualPair2 ξ η t :=
        TensorProduct.inductionOn t (fun _ _ ↦ by simp [mul_comm]) fun _ _ hx hy ↦ by
          simp only [map_add, hx, hy]
      rw [hd]; exact h ξ η
  classical
  let b := Module.Basis.ofVectorSpace k V
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective ?_
  ext i
  have hci : ((TensorProduct.rid k U).toLinearMap ∘ₗ (b.coord i).lTensor U) t = 0 :=
    heval (b.coord i)
  simpa [TensorProduct.equivFinsuppOfBasisRight_apply] using hci

/-- First operator characterization of invariance of $r - \tau(r)$: $r - \tau(r)$ is invariant if
and only if $\mathcal{I} \circ (\mathbf{l}_A^* - \mathbf{r}_A^*)(a) = \mathbf{r}_A(a) \circ
\mathcal{I}$ for all $a \in A$. -/
theorem isInvariantTensor_sub_comm_iff_rFactorMap_coregRight (r : A ⊗[k] A) :
    IsInvariantTensor (r - TensorProduct.comm k A A r) ↔
      ∀ a : A, (rFactorMap r).comp (coregRight k A a) = (rightMul k A a).comp (rFactorMap r) := by
  rw [isInvariantTensor_iff_rSharp (r - TensorProduct.comm k A A r), ← rFactorMap_eq_rSharp_sub]
  refine forall_congr' fun a ↦ ⟨fun h ↦ LinearMap.ext fun ξ ↦ (h ξ).symm,
    fun h ξ ↦ (LinearMap.congr_fun h ξ).symm⟩

/-- Second operator characterization of invariance of $r - \tau(r)$: $r - \tau(r)$ is invariant if
and only if $\mathcal{I} \circ \mathbf{r}_A^*(a) = (\mathbf{l}_A - \mathbf{r}_A)(a) \circ
\mathcal{I}$ for all $a \in A$. -/
theorem isInvariantTensor_sub_comm_iff_rFactorMap_rightMul (r : A ⊗[k] A) :
    IsInvariantTensor (r - TensorProduct.comm k A A r) ↔
      ∀ a : A, (rFactorMap r).comp (dualAct (rightMul k A) a) =
        (leftMul k A a - rightMul k A a).comp (rFactorMap r) := by
  rw [isInvariantTensor_sub_comm_iff_rFactorMap_coregRight]
  refine forall_congr' fun a ↦
    ⟨fun h ↦ LinearMap.ext fun ξ₁ ↦ ?_, fun h ↦ LinearMap.ext fun ξ₂ ↦ ?_⟩
  · refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k _).mp fun ξ₂ ↦ ?_)
    rw [map_sub, sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      leftMul_apply, rightMul_apply]
    have hL : ξ₂ (rFactorMap r (dualAct (rightMul k A) a ξ₁)) =
        -ξ₁ (rFactorMap r (coregRight k A a ξ₂)) := by
      rw [dual_rFactorMap_skew, dualAct_apply, rightMul_apply]
      have ha := LinearMap.congr_fun h ξ₂
      simp only [LinearMap.comp_apply, rightMul_apply] at ha
      rw [ha]
    have hR : ξ₂ (a * rFactorMap r ξ₁ - rFactorMap r ξ₁ * a) =
        -ξ₁ (rFactorMap r (coregRight k A a ξ₂)) := by
      rw [← coregRight_apply, dual_rFactorMap_skew]
    exact hL.trans hR.symm
  · refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff k _).mp fun ξ₁ ↦ ?_)
    rw [map_sub, sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply, rightMul_apply]
    have hL : ξ₁ (rFactorMap r (coregRight k A a ξ₂)) =
        (dualAct (rightMul k A) a ξ₁) (rFactorMap r ξ₂) := by
      rw [dual_rFactorMap_skew, coregRight_apply]
      have ha := congrArg ξ₂ (LinearMap.congr_fun h ξ₁)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, leftMul_apply, rightMul_apply] at ha
      rw [← ha, dual_rFactorMap_skew, neg_neg]
    have hR : ξ₁ (rFactorMap r ξ₂ * a) =
        (dualAct (rightMul k A) a ξ₁) (rFactorMap r ξ₂) := by
      simp only [dualAct_apply, rightMul_apply]
    exact hL.trans hR.symm

/-- When $r - \tau(r)$ is invariant, $r$ is a solution of the aLYBE if and only if
$(A^*, \cdot_r)$ is an anti-Leibniz algebra and $r^\sharp : (A^*, \cdot_r) \to (A, \cdot)$
preserves multiplication. -/
theorem isALYBESolution_iff_coboundaryDual_rSharp_hom {r : A ⊗[k] A}
    (hinv : IsInvariantTensor (r - TensorProduct.comm k A A r)) :
    IsALYBESolution r ↔
      IsAntiLeibnizMul (coboundaryDualMul r) ∧
        ∀ ξ₁ ξ₂ : Module.Dual k A,
          rSharp r (coboundaryDualMul r ξ₁ ξ₂) = rSharp r ξ₁ * rSharp r ξ₂ := by
  refine ⟨fun hr ↦ ?_, fun ⟨_, hmul⟩ ↦ ?_⟩
  · have hqt : IsQuasiTriangular r := ⟨hr, hinv⟩
    refine ⟨hqt.isAntiLeibnizMul_coboundaryDualMul, fun ξ₁ ξ₂ ↦ ?_⟩
    exact ((isALYBESolution_iff_rSharp_of_sub_comm_invariant hinv).mp hr ξ₁ ξ₂).symm
  · exact (isALYBESolution_iff_rSharp_of_sub_comm_invariant hinv).mpr fun ξ₁ ξ₂ ↦ (hmul ξ₁ ξ₂).symm

/-- When $r - \tau(r)$ is invariant, $r$ is a solution of the aLYBE if and only if
$(A^*, \cdot_r)$ is an anti-Leibniz algebra and $\tau(r)^\sharp : (A^*, \cdot_r) \to (A, \cdot)$
preserves multiplication. -/
theorem isALYBESolution_iff_coboundaryDual_rSharp_comm_hom {r : A ⊗[k] A}
    (hinv : IsInvariantTensor (r - TensorProduct.comm k A A r)) :
    IsALYBESolution r ↔
      IsAntiLeibnizMul (coboundaryDualMul r) ∧
        ∀ ξ₁ ξ₂ : Module.Dual k A,
          rSharp (TensorProduct.comm k A A r) (coboundaryDualMul r ξ₁ ξ₂) =
            rSharp (TensorProduct.comm k A A r) ξ₁ *
              rSharp (TensorProduct.comm k A A r) ξ₂ := by
  refine ⟨fun hr ↦ ?_, fun ⟨_, hmul⟩ ↦ ?_⟩
  · have hqt : IsQuasiTriangular r := ⟨hr, hinv⟩
    refine ⟨hqt.isAntiLeibnizMul_coboundaryDualMul, fun ξ₁ ξ₂ ↦ ?_⟩
    exact ((isALYBESolution_iff_rSharp_comm r).mp hr ξ₁ ξ₂).symm
  · exact (isALYBESolution_iff_rSharp_comm r).mpr fun ξ₁ ξ₂ ↦ (hmul ξ₁ ξ₂).symm

/-- When $r - \tau(r)$ is invariant, the homomorphism conditions on $r^\sharp$ and
$\tau(r)^\sharp$ from $(A^*, \cdot_r)$ to $(A, \cdot)$ are equivalent. -/
theorem coboundaryDual_rSharp_hom_iff_comm_hom {r : A ⊗[k] A}
    (hinv : IsInvariantTensor (r - TensorProduct.comm k A A r)) :
    (IsAntiLeibnizMul (coboundaryDualMul r) ∧
        ∀ ξ₁ ξ₂ : Module.Dual k A,
          rSharp r (coboundaryDualMul r ξ₁ ξ₂) = rSharp r ξ₁ * rSharp r ξ₂) ↔
      (IsAntiLeibnizMul (coboundaryDualMul r) ∧
        ∀ ξ₁ ξ₂ : Module.Dual k A,
          rSharp (TensorProduct.comm k A A r) (coboundaryDualMul r ξ₁ ξ₂) =
            rSharp (TensorProduct.comm k A A r) ξ₁ *
              rSharp (TensorProduct.comm k A A r) ξ₂) :=
  (isALYBESolution_iff_coboundaryDual_rSharp_hom hinv).symm.trans
    (isALYBESolution_iff_coboundaryDual_rSharp_comm_hom hinv)

/-- Three-way TFAE characterization of aLYBE solutions when $r - \tau(r)$ is invariant. -/
theorem alybe_coboundaryDual_rSharp_tfae {r : A ⊗[k] A}
    (hinv : IsInvariantTensor (r - TensorProduct.comm k A A r)) :
    List.TFAE
      [IsALYBESolution r,
       IsAntiLeibnizMul (coboundaryDualMul r) ∧
         ∀ ξ₁ ξ₂ : Module.Dual k A,
           rSharp r (coboundaryDualMul r ξ₁ ξ₂) = rSharp r ξ₁ * rSharp r ξ₂,
       IsAntiLeibnizMul (coboundaryDualMul r) ∧
         ∀ ξ₁ ξ₂ : Module.Dual k A,
           rSharp (TensorProduct.comm k A A r) (coboundaryDualMul r ξ₁ ξ₂) =
             rSharp (TensorProduct.comm k A A r) ξ₁ *
               rSharp (TensorProduct.comm k A A r) ξ₂] := by
  tfae_have 1 ↔ 2 := isALYBESolution_iff_coboundaryDual_rSharp_hom hinv
  tfae_have 1 ↔ 3 := isALYBESolution_iff_coboundaryDual_rSharp_comm_hom hinv
  tfae_finish

/-- Bundled anti-Leibniz algebra homomorphism $r^\sharp : (A^*, \cdot_r) \to (A, \cdot)$ for a
quasi-triangular tensor $r$. -/
def rSharpHom {r : A ⊗[k] A} (hqt : IsQuasiTriangular r) :
    AntiLeibnizHom k (CoboundaryDual r) A where
  toFun ξ := rSharp r (BilAlg.toVal (coboundaryDualMul r) ξ)
  map_add' ξ₁ ξ₂ := by simp only [map_add]
  map_smul' c ξ := by simp only [map_smul, MonoidHom.id_apply]
  map_zero' := by simp only [map_zero]
  map_mul' ξ₁ ξ₂ :=
    ((isALYBESolution_iff_coboundaryDual_rSharp_hom hqt.2).mp hqt.1).2
      (BilAlg.toVal (coboundaryDualMul r) ξ₁) (BilAlg.toVal (coboundaryDualMul r) ξ₂)

/-- Evaluation of `rSharpHom`. -/
@[simp, grind =] theorem rSharpHom_apply {r : A ⊗[k] A} (hqt : IsQuasiTriangular r)
    (ξ : CoboundaryDual r) :
    rSharpHom hqt ξ = rSharp r (BilAlg.toVal (coboundaryDualMul r) ξ) := by
  change rSharp r (BilAlg.toVal (coboundaryDualMul r) ξ) = _; rfl

/-- Bundled anti-Leibniz algebra homomorphism $\tau(r)^\sharp : (A^*, \cdot_r) \to (A, \cdot)$ for
a quasi-triangular tensor $r$. -/
def rSharpCommHom {r : A ⊗[k] A} (hqt : IsQuasiTriangular r) :
    AntiLeibnizHom k (CoboundaryDual r) A where
  toFun ξ := rSharp (TensorProduct.comm k A A r) (BilAlg.toVal (coboundaryDualMul r) ξ)
  map_add' ξ₁ ξ₂ := by simp only [map_add]
  map_smul' c ξ := by simp only [map_smul, MonoidHom.id_apply]
  map_zero' := by simp only [map_zero]
  map_mul' ξ₁ ξ₂ :=
    ((isALYBESolution_iff_coboundaryDual_rSharp_comm_hom hqt.2).mp hqt.1).2
      (BilAlg.toVal (coboundaryDualMul r) ξ₁) (BilAlg.toVal (coboundaryDualMul r) ξ₂)

/-- Evaluation of `rSharpCommHom`. -/
@[simp, grind =] theorem rSharpCommHom_apply {r : A ⊗[k] A} (hqt : IsQuasiTriangular r)
    (ξ : CoboundaryDual r) :
    rSharpCommHom hqt ξ =
      rSharp (TensorProduct.comm k A A r) (BilAlg.toVal (coboundaryDualMul r) ξ) := by
  change rSharp (TensorProduct.comm k A A r) (BilAlg.toVal (coboundaryDualMul r) ξ) = _; rfl

end InvarianceAndHomomorphisms

/-! ### Factorizable anti-Leibniz bialgebras and direct-sum decomposition -/

section FactorizableDefs
variable {R A : Type*} [CommRing R] [AntiLeibnizRing A] [AntiLeibnizAlgebra R A]

/-- Predicate that $r \in A \otimes_R A$ induces a factorizable anti-Leibniz bialgebra: $r$ is
quasi-triangular and $\mathcal{I} = r^\sharp - \tau(r)^\sharp : A^* \to A$ is bijective. -/
def IsFactorizable (r : A ⊗[R] A) : Prop :=
  IsQuasiTriangular r ∧ Function.Bijective (rFactorMap r)

/-- Unapplied propositional definition of `IsFactorizable`. -/
theorem isFactorizable_def (r : A ⊗[R] A) :
    IsFactorizable r ↔ IsQuasiTriangular r ∧ Function.Bijective (rFactorMap r) := Iff.rfl

/-- Equational characterization of `IsFactorizable`. -/
@[simp, grind =] theorem isFactorizable_iff (r : A ⊗[R] A) :
    IsFactorizable r ↔ IsQuasiTriangular r ∧ Function.Bijective (rFactorMap r) := Iff.rfl

/-- Every factorizable tensor is quasi-triangular. -/
theorem IsFactorizable.isQuasiTriangular {r : A ⊗[R] A} (hr : IsFactorizable r) :
    IsQuasiTriangular r := hr.1

/-- For a factorizable tensor, `rFactorMap r` is bijective. -/
theorem IsFactorizable.bijective_rFactorMap {r : A ⊗[R] A} (hr : IsFactorizable r) :
    Function.Bijective (rFactorMap r) := hr.2

/-- Linear isomorphism $\mathcal{I} : A^* \simeq_R A$ induced by a factorizable tensor $r$. -/
noncomputable def rFactorEquiv {r : A ⊗[R] A} (hr : IsFactorizable r) :
    Module.Dual R A ≃ₗ[R] A :=
  LinearEquiv.ofBijective (rFactorMap r) hr.bijective_rFactorMap

/-- Evaluation of `rFactorEquiv`. -/
@[simp, grind =] theorem rFactorEquiv_apply {r : A ⊗[R] A} (hr : IsFactorizable r)
    (ξ : Module.Dual R A) : rFactorEquiv hr ξ = rFactorMap r ξ := by
  simp [rFactorEquiv]

/-- Underlying linear map of `rFactorEquiv` is `rFactorMap r`. -/
@[simp] theorem rFactorEquiv_toLinearMap {r : A ⊗[R] A} (hr : IsFactorizable r) :
    (rFactorEquiv hr).toLinearMap = rFactorMap r := by
  ext; simp

/-- Skew-symmetry of the inverse factorization map $\mathcal{I}^{-1}$:
$\langle \mathcal{I}^{-1}(a_1), a_2 \rangle = -\langle \mathcal{I}^{-1}(a_2), a_1 \rangle$. -/
theorem rFactorEquiv_symm_skew {r : A ⊗[R] A} (hr : IsFactorizable r) (a₁ a₂ : A) :
    (rFactorEquiv hr).symm a₁ a₂ = -(rFactorEquiv hr).symm a₂ a₁ := by
  conv_lhs => rw [← (rFactorEquiv hr).apply_symm_apply a₂]
  conv_rhs => rw [← (rFactorEquiv hr).apply_symm_apply a₁]
  simp only [rFactorEquiv_apply]
  exact dual_rFactorMap_skew r ((rFactorEquiv hr).symm a₂) ((rFactorEquiv hr).symm a₁)

/-- Factorizability is preserved under tensor transposition $r \leftrightarrow \tau(r)$. -/
theorem isFactorizable_comm_iff (r : A ⊗[R] A) :
    IsFactorizable (TensorProduct.comm R A A r) ↔ IsFactorizable r := by
  rw [isFactorizable_iff, isFactorizable_iff, ← isQuasiTriangular_comm_iff r, rFactorMap_comm]
  refine and_congr_right' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hneg : Function.Bijective (- -rFactorMap r) :=
      (LinearEquiv.neg R).bijective.comp h
    simpa only [neg_neg] using hneg
  · exact (LinearEquiv.neg R).bijective.comp h

end FactorizableDefs

section FactorizableDecomposition
variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]

/-- Over a field $k$, a $2$-tensor $r \in V \otimes_k V$ is symmetric if and only if
$\mathcal{I} = r^\sharp - \tau(r)^\sharp$ is the zero map. -/
theorem isSymmetricTensor_iff_rFactorMap_eq_zero {V : Type*} [AddCommGroup V] [Module k V]
    (r : V ⊗[k] V) : IsSymmetricTensor r ↔ rFactorMap r = 0 := by
  rw [isSymmetricTensor_iff, rFactorMap_eq_rSharp_sub]
  refine ⟨fun h ↦ by rw [h, sub_self]; ext; simp [rSharp_apply], fun h ↦ ?_⟩
  have hsub : r - TensorProduct.comm k V V r = 0 :=
    eq_zero_of_dualPair2_zero_local fun ξ₁ ξ₂ ↦ by
      rw [← dual_rSharp_eq, h, LinearMap.zero_apply, map_zero]
  exact (sub_eq_zero.mp hsub).symm

/-- A quasi-triangular tensor $r \in A \otimes_k A$ is triangular if and only if
$\mathcal{I} = r^\sharp - \tau(r)^\sharp = 0$. -/
theorem isTriangular_iff_rFactorMap_eq_zero_of_isQuasiTriangular {r : A ⊗[k] A}
    (hqt : IsQuasiTriangular r) : IsTriangular r ↔ rFactorMap r = 0 := by
  rw [isTriangular_iff, ← isSymmetricTensor_iff_rFactorMap_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hqt.1, h⟩⟩

/-- Induced anti-Leibniz ring instance on any `AntiLeibnizSubalgebra`. -/
instance instAntiLeibnizRingSubalgebra (S : AntiLeibnizSubalgebra k A) : AntiLeibnizRing S where
  anti_leibniz := IsAntiLeibniz.anti_leibniz

/-- Induced anti-Leibniz algebra instance on any `AntiLeibnizSubalgebra`. -/
instance instAntiLeibnizAlgebraSubalgebra (S : AntiLeibnizSubalgebra k A) :
    AntiLeibnizAlgebra k S where

/-- Bundled anti-Leibniz algebra homomorphism $r^\sharp \oplus \tau(r)^\sharp :
(A^*, \cdot_r) \to A \times A$ for a quasi-triangular tensor $r$. -/
def rSharpProdHom {r : A ⊗[k] A} (hqt : IsQuasiTriangular r) :
    AntiLeibnizHom k (CoboundaryDual r) (A × A) where
  toFun ξ := rSharpProd r (BilAlg.toVal (coboundaryDualMul r) ξ)
  map_add' ξ₁ ξ₂ := by simp only [map_add]
  map_smul' c ξ := by simp only [map_smul, MonoidHom.id_apply]
  map_zero' := by simp only [map_zero]
  map_mul' ξ₁ ξ₂ := by
    change (rSharp r (BilAlg.toVal (coboundaryDualMul r) (ξ₁ * ξ₂)),
        rSharp (TensorProduct.comm k A A r) (BilAlg.toVal (coboundaryDualMul r) (ξ₁ * ξ₂))) =
      (rSharp r (BilAlg.toVal (coboundaryDualMul r) ξ₁) *
          rSharp r (BilAlg.toVal (coboundaryDualMul r) ξ₂),
        rSharp (TensorProduct.comm k A A r) (BilAlg.toVal (coboundaryDualMul r) ξ₁) *
          rSharp (TensorProduct.comm k A A r) (BilAlg.toVal (coboundaryDualMul r) ξ₂))
    exact Prod.ext ((rSharpHom hqt).map_mul' ξ₁ ξ₂) ((rSharpCommHom hqt).map_mul' ξ₁ ξ₂)

/-- Evaluation of `rSharpProdHom`. -/
@[simp, grind =] theorem rSharpProdHom_apply {r : A ⊗[k] A} (hqt : IsQuasiTriangular r)
    (ξ : CoboundaryDual r) :
    rSharpProdHom hqt ξ = rSharpProd r (BilAlg.toVal (coboundaryDualMul r) ξ) := by
  change rSharpProd r (BilAlg.toVal (coboundaryDualMul r) ξ) = _; rfl

/-- Image $\mathrm{Im}(r^\sharp \oplus \tau(r)^\sharp)$ as an anti-Leibniz subalgebra of the
direct-product anti-Leibniz algebra $A \times A$. -/
def rSharpProdSubalgebra {r : A ⊗[k] A} (hqt : IsQuasiTriangular r) :
    AntiLeibnizSubalgebra k (A × A) where
  toSubmodule := LinearMap.range (rSharpProd r)
  mul_mem' := by
    rintro _ _ ⟨ξ₁, rfl⟩ ⟨ξ₂, rfl⟩
    refine ⟨coboundaryDualMul r ξ₁ ξ₂, ?_⟩
    exact (rSharpProdHom hqt).map_mul'
      (BilAlg.ofVal (coboundaryDualMul r) ξ₁) (BilAlg.ofVal (coboundaryDualMul r) ξ₂)

/-- Membership in `rSharpProdSubalgebra` is membership in `Set.range (rSharpProd r)`. -/
@[simp, grind =] theorem mem_rSharpProdSubalgebra_iff {r : A ⊗[k] A} (hqt : IsQuasiTriangular r)
    (p : A × A) : p ∈ rSharpProdSubalgebra hqt ↔ p ∈ Set.range (rSharpProd r) := by
  change p ∈ LinearMap.range (rSharpProd r) ↔ p ∈ Set.range (rSharpProd r)
  exact LinearMap.mem_range

/-- When $r$ is factorizable, $r^\sharp \oplus \tau(r)^\sharp : A^* \to A \times A$ is injective. -/
theorem rSharpProd_injective {r : A ⊗[k] A} (hr : IsFactorizable r) :
    Function.Injective (rSharpProd r) := by
  refine Function.Injective.of_comp (f := subProdLinear (R := k) (V := A)) ?_
  have hc : (subProdLinear (R := k) (V := A)) ∘ rSharpProd r = rFactorMap r := by
    funext ξ; simp
  rw [hc]
  exact hr.bijective_rFactorMap.injective

/-- When $r$ is factorizable, the anti-Leibniz subalgebra
$\mathrm{Im}(r^\sharp \oplus \tau(r)^\sharp) \subseteq A \times A$ is isomorphic to
$(A^*, \cdot_r)$ as an anti-Leibniz algebra. -/
noncomputable def rSharpProdSubalgebraEquiv {r : A ⊗[k] A} (hr : IsFactorizable r) :
    AntiLeibnizEquiv k (CoboundaryDual r) (rSharpProdSubalgebra hr.isQuasiTriangular) where
  toLinearEquiv :=
    (BilAlg.toVal (coboundaryDualMul r)).trans
      (LinearEquiv.ofInjective (rSharpProd r) (rSharpProd_injective hr))
  map_mul' ξ₁ ξ₂ := Subtype.ext <| by
    change rSharpProd r (BilAlg.toVal (coboundaryDualMul r) (ξ₁ * ξ₂)) =
      rSharpProd r (BilAlg.toVal (coboundaryDualMul r) ξ₁) *
        rSharpProd r (BilAlg.toVal (coboundaryDualMul r) ξ₂)
    exact (rSharpProdHom hr.isQuasiTriangular).map_mul' ξ₁ ξ₂

/-- Evaluation of `rSharpProdSubalgebraEquiv` coerced to $A \times A$. -/
@[simp, grind =] theorem coe_rSharpProdSubalgebraEquiv_apply {r : A ⊗[k] A}
    (hr : IsFactorizable r) (ξ : CoboundaryDual r) :
    (rSharpProdSubalgebraEquiv hr ξ : A × A) =
      rSharpProd r (BilAlg.toVal (coboundaryDualMul r) ξ) := by
  change rSharpProd r (BilAlg.toVal (coboundaryDualMul r) ξ) = _; rfl

/-- Positive component $a_+ = r^\sharp(\mathcal{I}^{-1}(a))$ of the factorizable decomposition. -/
noncomputable def factorizablePos {r : A ⊗[k] A} (hr : IsFactorizable r) : A →ₗ[k] A :=
  (rSharp r).comp (rFactorEquiv hr).symm.toLinearMap

/-- Evaluation of `factorizablePos`. -/
@[simp, grind =] theorem factorizablePos_apply {r : A ⊗[k] A} (hr : IsFactorizable r) (a : A) :
    factorizablePos hr a = rSharp r ((rFactorEquiv hr).symm a) := by
  simp [factorizablePos]

/-- Negative component $a_- = -\tau(r)^\sharp(\mathcal{I}^{-1}(a))$ of the factorizable
decomposition. -/
noncomputable def factorizableNeg {r : A ⊗[k] A} (hr : IsFactorizable r) : A →ₗ[k] A :=
  -(rSharp (TensorProduct.comm k A A r)).comp (rFactorEquiv hr).symm.toLinearMap

/-- Evaluation of `factorizableNeg`. -/
@[simp, grind =] theorem factorizableNeg_apply {r : A ⊗[k] A} (hr : IsFactorizable r) (a : A) :
    factorizableNeg hr a = -rSharp (TensorProduct.comm k A A r) ((rFactorEquiv hr).symm a) := by
  simp [factorizableNeg]

/-- `factorizablePos hr a` lies in $\mathrm{Im}(r^\sharp)$. -/
theorem factorizablePos_mem_range {r : A ⊗[k] A} (hr : IsFactorizable r) (a : A) :
    factorizablePos hr a ∈ LinearMap.range (rSharp r) :=
  ⟨(rFactorEquiv hr).symm a, (factorizablePos_apply hr a).symm⟩

/-- `factorizableNeg hr a` lies in $\mathrm{Im}(\tau(r)^\sharp)$. -/
theorem factorizableNeg_mem_range {r : A ⊗[k] A} (hr : IsFactorizable r) (a : A) :
    factorizableNeg hr a ∈ LinearMap.range (rSharp (TensorProduct.comm k A A r)) :=
  ⟨-(rFactorEquiv hr).symm a, by
    rw [map_neg, factorizableNeg_apply]⟩

/-- Every $a \in A$ decomposes as $a = a_+ + a_-$ with $a_+ = r^\sharp(\mathcal{I}^{-1}(a)) \in
\mathrm{Im}(r^\sharp)$ and $a_- = -\tau(r)^\sharp(\mathcal{I}^{-1}(a)) \in
\mathrm{Im}(\tau(r)^\sharp)$. -/
theorem factorizablePos_add_factorizableNeg {r : A ⊗[k] A} (hr : IsFactorizable r) (a : A) :
    factorizablePos hr a + factorizableNeg hr a = a := by
  rw [factorizablePos_apply, factorizableNeg_apply, ← sub_eq_add_neg, ← rFactorMap_apply,
    ← rFactorEquiv_apply]
  exact (rFactorEquiv hr).apply_symm_apply a

/-- For a factorizable tensor $r$, $A = \mathrm{Im}(r^\sharp) + \mathrm{Im}(\tau(r)^\sharp)$. -/
theorem range_rSharp_sup_range_rSharp_comm {r : A ⊗[k] A} (hr : IsFactorizable r) :
    LinearMap.range (rSharp r) ⊔ LinearMap.range (rSharp (TensorProduct.comm k A A r)) = ⊤ :=
  eq_top_iff.mpr fun a _ ↦ by
    rw [← factorizablePos_add_factorizableNeg hr a]
    exact Submodule.add_mem_sup (factorizablePos_mem_range hr a) (factorizableNeg_mem_range hr a)

/-- Coupled uniqueness of the factorizable decomposition: for every $a \in A$, there is a unique
pair $(a_+, a_-) \in A \times A$ satisfying $(a_+, -a_-) \in \mathrm{Im}(r^\sharp \oplus
\tau(r)^\sharp)$ and $a_+ + a_- = a$. -/
theorem factorizable_existsUnique_coupled_decomp {r : A ⊗[k] A} (hr : IsFactorizable r) (a : A) :
    ∃! p : A × A, (p.1, -p.2) ∈ Set.range (rSharpProd r) ∧ p.1 + p.2 = a := by
  refine ⟨(factorizablePos hr a, factorizableNeg hr a),
    ⟨⟨(rFactorEquiv hr).symm a, by simp⟩, factorizablePos_add_factorizableNeg hr a⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨⟨ξ, hξ⟩, hsum⟩
  have hξ' : (rSharp r ξ, rSharp (TensorProduct.comm k A A r) ξ) = (x, -y) := by
    simpa only [rSharpProd_apply] using hξ
  have hx : rSharp r ξ = x := congrArg Prod.fst hξ'
  have hy : rSharp (TensorProduct.comm k A A r) ξ = -y := congrArg Prod.snd hξ'
  have hI : rFactorEquiv hr ξ = a := by
    simp only [rFactorEquiv_apply, rFactorMap_apply, hx, hy, sub_neg_eq_add, hsum]
  have hξ_eq : ξ = (rFactorEquiv hr).symm a :=
    (rFactorEquiv hr).injective (hI.trans ((rFactorEquiv hr).apply_symm_apply a).symm)
  subst hξ_eq
  refine Prod.ext (hx.symm.trans (factorizablePos_apply hr a).symm) ?_
  have hy' : y = -rSharp (TensorProduct.comm k A A r) ((rFactorEquiv hr).symm a) := by
    rw [← neg_neg y, ← hy]
  exact hy'.trans (factorizableNeg_apply hr a).symm

/-- Necessary and sufficient condition for uncoupled uniqueness: for a factorizable tensor $r$,
every $a \in A$ has a unique decomposition $a = a_+ + a_-$ with independent
$a_+ \in \mathrm{Im}(r^\sharp)$ and $a_- \in \mathrm{Im}(\tau(r)^\sharp)$ if and only if
$\mathrm{Im}(r^\sharp) \cap \mathrm{Im}(\tau(r)^\sharp) = \{0\}$. -/
theorem factorizable_uncoupled_unique_iff_disjoint {r : A ⊗[k] A} (hr : IsFactorizable r) :
    (∀ a : A,
      ∃! p : LinearMap.range (rSharp r) × LinearMap.range (rSharp (TensorProduct.comm k A A r)),
        (p.1 : A) + (p.2 : A) = a) ↔
      LinearMap.range (rSharp r) ⊓
        LinearMap.range (rSharp (TensorProduct.comm k A A r)) = ⊥ := by
  refine ⟨fun huniq ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun hbot a ↦ ?_⟩
  · rcases hx with ⟨hx₁, hx₂⟩
    obtain ⟨p₀, -, hp₀⟩ := huniq 0
    have h0 : (((0 : LinearMap.range (rSharp r)),
        (0 : LinearMap.range (rSharp (TensorProduct.comm k A A r)))).1 : A) +
        (((0 : LinearMap.range (rSharp r)),
          (0 : LinearMap.range (rSharp (TensorProduct.comm k A A r)))).2 : A) = 0 := add_zero 0
    have hx_sum : (((⟨x, hx₁⟩ : LinearMap.range (rSharp r)),
        (⟨-x, Submodule.neg_mem _ hx₂⟩ :
          LinearMap.range (rSharp (TensorProduct.comm k A A r)))).1 : A) +
        (((⟨x, hx₁⟩ : LinearMap.range (rSharp r)),
          (⟨-x, Submodule.neg_mem _ hx₂⟩ :
            LinearMap.range (rSharp (TensorProduct.comm k A A r)))).2 : A) = 0 := add_neg_cancel x
    have heq := (hp₀ _ hx_sum).trans (hp₀ _ h0).symm
    exact congrArg (fun q ↦ (q.1 : A)) heq
  · refine ⟨(⟨factorizablePos hr a, factorizablePos_mem_range hr a⟩,
      ⟨factorizableNeg hr a, factorizableNeg_mem_range hr a⟩),
      factorizablePos_add_factorizableNeg hr a, ?_⟩
    rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ hxy
    have hsub : x₁ - factorizablePos hr a = factorizableNeg hr a - y₁ := by
      have h0 := factorizablePos_add_factorizableNeg hr a
      dsimp at hxy
      calc x₁ - factorizablePos hr a
          = (x₁ + y₁) - (factorizablePos hr a + y₁) := by abel
        _ = (factorizablePos hr a + factorizableNeg hr a) -
              (factorizablePos hr a + y₁) := by rw [hxy, h0]
        _ = factorizableNeg hr a - y₁ := by abel
    have hmem : x₁ - factorizablePos hr a ∈
        LinearMap.range (rSharp r) ⊓ LinearMap.range (rSharp (TensorProduct.comm k A A r)) := by
      refine ⟨Submodule.sub_mem _ hx₁ (factorizablePos_mem_range hr a), ?_⟩
      rw [hsub]
      exact Submodule.sub_mem _ (factorizableNeg_mem_range hr a) hy₁
    rw [hbot, Submodule.mem_bot] at hmem
    have hx_eq : x₁ = factorizablePos hr a := sub_eq_zero.mp hmem
    have hy_eq : y₁ = factorizableNeg hr a := by
      rw [hmem] at hsub
      exact (sub_eq_zero.mp hsub.symm).symm
    exact Prod.ext (Subtype.ext hx_eq) (Subtype.ext hy_eq)

end FactorizableDecomposition

/-! ### Factorizability of the Drinfeld double and explicit $4$-dimensional examples -/

section DrinfeldDoubleFactorizable
variable {k A : Type*} [Field k] [AntiLeibnizRing A] [AntiLeibnizAlgebra k A]
  [FiniteDimensional k A]

private theorem rSharp_drinfeldR (Δ : A →ₗ[k] A ⊗[k] A)
    (Ψ : Module.Dual k (DrinfeldDouble Δ)) :
    rSharp (drinfeldR Δ) Ψ =
      drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (Ψ ∘ₗ drinfeldInl Δ)) := by
  let b := Module.finBasis k A
  have hsum : ∀ (s : Finset (Fin (Module.finrank k A)))
      (f : Fin (Module.finrank k A) → DrinfeldDouble Δ ⊗[k] DrinfeldDouble Δ),
      rSharp (∑ i ∈ s, f i) Ψ = ∑ i ∈ s, rSharp (f i) Ψ := fun s f ↦ by
    classical
    refine Finset.induction_on s (by simp [rSharp_apply]) fun i t hi ih ↦ ?_
    rw [Finset.sum_insert hi, rSharp_add, LinearMap.add_apply, ih, Finset.sum_insert hi]
  rw [drinfeldR_eq_sum_basis Δ b, hsum]
  have hterm : ∀ i, rSharp (drinfeldInl Δ (b i) ⊗ₜ[k]
      drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord i))) Ψ =
      (drinfeldInr Δ ∘ₗ (BilAlg.ofVal (comulDualMul Δ)).toLinearMap)
        (Ψ (drinfeldInl Δ (b i)) • b.coord i) := fun i ↦ by
    simp
  simp only [hterm, ← map_sum, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  refine congrArg (drinfeldInr Δ) (congrArg (BilAlg.ofVal (comulDualMul Δ)) (b.ext fun j ↦ ?_))
  simp [Finsupp.single_apply]

private theorem rSharp_comm_drinfeldR (Δ : A →ₗ[k] A ⊗[k] A)
    (Ψ : Module.Dual k (DrinfeldDouble Δ)) :
    rSharp (TensorProduct.comm k _ _ (drinfeldR Δ)) Ψ =
      drinfeldInl Δ ((Module.evalEquiv k A).symm
        (Ψ ∘ₗ drinfeldInr Δ ∘ₗ (BilAlg.ofVal (comulDualMul Δ)).toLinearMap)) := by
  let b := Module.finBasis k A
  let F : Module.Dual k (Module.Dual k A) :=
    Ψ ∘ₗ drinfeldInr Δ ∘ₗ (BilAlg.ofVal (comulDualMul Δ)).toLinearMap
  let a : A := (Module.evalEquiv k A).symm F
  have hsum : ∀ (s : Finset (Fin (Module.finrank k A)))
      (f : Fin (Module.finrank k A) → DrinfeldDouble Δ ⊗[k] DrinfeldDouble Δ),
      rSharp (∑ i ∈ s, f i) Ψ = ∑ i ∈ s, rSharp (f i) Ψ := fun s f ↦ by
    classical
    refine Finset.induction_on s (by simp [rSharp_apply]) fun i t hi ih ↦ ?_
    rw [Finset.sum_insert hi, rSharp_add, LinearMap.add_apply, ih, Finset.sum_insert hi]
  rw [drinfeldR_eq_sum_basis Δ b, map_sum, hsum]
  simp only [TensorProduct.comm_tmul, rSharp_tmul, ← map_smul, ← map_sum]
  refine congrArg (drinfeldInl Δ) ?_
  have hcoord : ∀ i, Ψ (drinfeldInr Δ (BilAlg.ofVal (comulDualMul Δ) (b.coord i))) =
      b.coord i a := fun i ↦ by
    have hev : (Module.evalEquiv k A a) (b.coord i) = F (b.coord i) :=
      LinearMap.congr_fun ((Module.evalEquiv k A).apply_symm_apply F) (b.coord i)
    exact hev.symm
  simp only [hcoord, Module.Basis.coord_apply, b.sum_repr, a, F]

/-- Explicit linear isomorphism $(A \bowtie A^*)^* \simeq_k A \bowtie A^*$ realized by
$\tilde{\mathcal{I}} = \tilde{r}^\sharp - \tau(\tilde{r})^\sharp$, sending $(\xi, a) \in A^*
\oplus A$ to $(-a, \xi) \in A \oplus A^*$. -/
noncomputable def drinfeldRFactorEquiv (Δ : A →ₗ[k] A ⊗[k] A) :
    Module.Dual k (DrinfeldDouble Δ) ≃ₗ[k] DrinfeldDouble Δ where
  toLinearMap := rFactorMap (drinfeldR Δ)
  invFun d :=
    (maninForm (comulDualMul Δ) (DrinfeldDouble.toProd Δ d)).comp
      (DrinfeldDouble.toProd Δ).toLinearMap
  left_inv Ψ := LinearMap.ext fun d ↦ by
    change ((maninForm (comulDualMul Δ)
      (DrinfeldDouble.toProd Δ (rFactorMap (drinfeldR Δ) Ψ))).comp
      (DrinfeldDouble.toProd Δ).toLinearMap) d = Ψ d
    rw [rFactorMap_apply, rSharp_drinfeldR, rSharp_comm_drinfeldR]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sub, LinearMap.sub_apply,
      toProd_drinfeldInr, toProd_drinfeldInl, maninForm_apply, DualSpaceAlg.ofVal_apply,
      DualSpaceAlg.zero_apply, map_zero, sub_zero, zero_sub, sub_neg_eq_add]
    let F : Module.Dual k (Module.Dual k A) :=
      Ψ ∘ₗ drinfeldInr Δ ∘ₗ (BilAlg.ofVal (comulDualMul Δ)).toLinearMap
    have hF : (DrinfeldDouble.toProd Δ d).2 ((Module.evalEquiv k A).symm F) =
        Ψ (drinfeldInr Δ (DrinfeldDouble.toProd Δ d).2) :=
      Module.apply_evalEquiv_symm_apply (R := k) (M := A)
        (BilAlg.toVal (comulDualMul Δ) (DrinfeldDouble.toProd Δ d).2) F
    rw [hF, ← map_add, ← drinfeldDouble_decomp Δ d]
  right_inv d := (DrinfeldDouble.toProd Δ).injective <| by
    let Ψd : Module.Dual k (DrinfeldDouble Δ) :=
      (maninForm (comulDualMul Δ) (DrinfeldDouble.toProd Δ d)).comp
        (DrinfeldDouble.toProd Δ).toLinearMap
    change DrinfeldDouble.toProd Δ (rFactorMap (drinfeldR Δ) Ψd) = DrinfeldDouble.toProd Δ d
    rw [rFactorMap_apply, rSharp_drinfeldR, rSharp_comm_drinfeldR]
    simp only [map_sub, toProd_drinfeldInr, toProd_drinfeldInl]
    refine Prod.ext ?_ (DualSpaceAlg.ext fun x ↦ ?_)
    · simp only [Prod.fst_sub, zero_sub]
      let F : Module.Dual k (Module.Dual k A) :=
        Ψd ∘ₗ drinfeldInr Δ ∘ₗ (BilAlg.ofVal (comulDualMul Δ)).toLinearMap
      have hF : F = Module.evalEquiv k A (-(DrinfeldDouble.toProd Δ d).1) :=
        LinearMap.ext fun ξ ↦ by
          simp [F, Ψd, maninForm_apply, DualSpaceAlg.ofVal_apply]
      change -((Module.evalEquiv k A).symm F) = (DrinfeldDouble.toProd Δ d).1
      rw [hF, LinearEquiv.symm_apply_apply, neg_neg]
    · simp [Ψd, maninForm_apply]

/-- For any finite-dimensional anti-Leibniz bialgebra $(A, \cdot, \Delta)$, the canonical tensor
$\tilde{r}$ (`drinfeldR Δ`) makes the Drinfeld double $(A \bowtie A^*, \ast, \Delta_{\tilde{r}})$
a factorizable anti-Leibniz bialgebra. -/
theorem isFactorizable_drinfeldR {Δ : A →ₗ[k] A ⊗[k] A} (hbi : IsAntiLeibnizBialgebra Δ) :
    let _ : AntiLeibnizRing (DrinfeldDouble Δ) := drinfeldAntiLeibnizRing hbi
    let _ : AntiLeibnizAlgebra k (DrinfeldDouble Δ) := drinfeldAntiLeibnizAlgebra hbi
    IsFactorizable (drinfeldR Δ) := by
  intro _ _
  exact ⟨isQuasiTriangular_drinfeldR hbi, (drinfeldRFactorEquiv Δ).bijective⟩

/-- Bundled factorizability of `drinfeldR comul` for a finite-dimensional `AntiLeibnizBialgebra`. -/
theorem isFactorizable_drinfeldR_of_bialgebra [hb : AntiLeibnizBialgebra k A] :
    IsFactorizable (drinfeldR (AntiLeibnizCoalgebra.comul (R := k) (A := A))) :=
  isFactorizable_drinfeldR ⟨hb.coalg_anti_leibniz, hb.bialg_compat₁, hb.bialg_compat₂⟩

end DrinfeldDoubleFactorizable

section Lambda21DrinfeldExample

private theorem hb0_lambda21 (k : Type*) [Field k] :
    Lambda21.basis k 0 = Lambda21.e₀ k :=
  (BilAlg.toVal (lambda21Bil k)).injective <|
    Prod.ext (by change (Pi.basisFun k (Fin 2) 0) 0 = 1; simp)
      (by change (Pi.basisFun k (Fin 2) 0) 1 = 0; simp)

private theorem hb1_lambda21 (k : Type*) [Field k] :
    Lambda21.basis k 1 = Lambda21.e₁ k :=
  (BilAlg.toVal (lambda21Bil k)).injective <|
    Prod.ext (by change (Pi.basisFun k (Fin 2) 1) 0 = 0; simp)
      (by change (Pi.basisFun k (Fin 2) 1) 1 = 1; simp)

/-- Canonical $4$-element basis $\{e_0, e_1, f_0, f_1\}$ of `DrinfeldDouble (lambda21Comul 1)`
indexed by `Fin 4`. -/
noncomputable def lambda21DrinfeldBasis (k : Type*) [Field k] :
    Module.Basis (Fin 4) k (DrinfeldDouble (lambda21Comul (1 : k))) :=
  let Δ := lambda21Comul (1 : k)
  let b := Lambda21.basis k
  let bDual : Module.Basis (Fin 2) k (CoalgDual Δ) :=
    b.dualBasis.map (BilAlg.ofVal (comulDualMul Δ))
  ((b.prod bDual).map (DrinfeldDouble.toProd Δ).symm).reindex (finSumFinEquiv (m := 2) (n := 2))

/-- Basis vector $0$ of `lambda21DrinfeldBasis` is $e_0$. -/
@[simp] theorem lambda21DrinfeldBasis_zero (k : Type*) [Field k] :
    lambda21DrinfeldBasis k 0 = drinfeldInl (lambda21Comul (1 : k)) (Lambda21.e₀ k) :=
  (DrinfeldDouble.toProd (lambda21Comul (1 : k))).injective <| by
    have hsum : (finSumFinEquiv (m := 2) (n := 2)).symm (0 : Fin 4) = Sum.inl 0 := by decide
    simp [lambda21DrinfeldBasis, hsum, hb0_lambda21]

/-- Basis vector $1$ of `lambda21DrinfeldBasis` is $e_1$. -/
@[simp] theorem lambda21DrinfeldBasis_one (k : Type*) [Field k] :
    lambda21DrinfeldBasis k 1 = drinfeldInl (lambda21Comul (1 : k)) (Lambda21.e₁ k) :=
  (DrinfeldDouble.toProd (lambda21Comul (1 : k))).injective <| by
    have hsum : (finSumFinEquiv (m := 2) (n := 2)).symm (1 : Fin 4) = Sum.inl 1 := by decide
    simp [lambda21DrinfeldBasis, hsum, hb1_lambda21]

/-- Basis vector $2$ of `lambda21DrinfeldBasis` is $f_0$. -/
@[simp] theorem lambda21DrinfeldBasis_two (k : Type*) [Field k] :
    lambda21DrinfeldBasis k 2 =
      drinfeldInr (lambda21Comul (1 : k))
        (BilAlg.ofVal (comulDualMul (lambda21Comul (1 : k))) ((Lambda21.basis k).coord 0)) :=
  (DrinfeldDouble.toProd (lambda21Comul (1 : k))).injective <| by
    have hsum : (finSumFinEquiv (m := 2) (n := 2)).symm (2 : Fin 4) = Sum.inr 0 := by decide
    simp [lambda21DrinfeldBasis, hsum]

/-- Basis vector $3$ of `lambda21DrinfeldBasis` is $f_1$. -/
@[simp] theorem lambda21DrinfeldBasis_three (k : Type*) [Field k] :
    lambda21DrinfeldBasis k 3 =
      drinfeldInr (lambda21Comul (1 : k))
        (BilAlg.ofVal (comulDualMul (lambda21Comul (1 : k))) ((Lambda21.basis k).coord 1)) :=
  (DrinfeldDouble.toProd (lambda21Comul (1 : k))).injective <| by
    have hsum : (finSumFinEquiv (m := 2) (n := 2)).symm (3 : Fin 4) = Sum.inr 1 := by decide
    simp [lambda21DrinfeldBasis, hsum]

/-- Explicit $4$-dimensional factorizable Drinfeld double example on $D(\Lambda^2_1)$ over a field
$k$: $\tilde{r}$ is factorizable and on the dual basis $\{e_0^\star, e_1^\star, f_0^\star,
f_1^\star\}$ of $\{e_0, e_1, f_0, f_1\}$, $\tilde{\mathcal{I}}(e_0^\star) = f_0$,
$\tilde{\mathcal{I}}(e_1^\star) = f_1$, $\tilde{\mathcal{I}}(f_0^\star) = -e_0$, and
$\tilde{\mathcal{I}}(f_1^\star) = -e_1$. -/
theorem lambda21_drinfeldDouble_factorizable_example (k : Type*) [Field k] :
    let Δ := lambda21Comul (1 : k)
    let hbi := isAntiLeibnizBialgebra_lambda21Comul (1 : k)
    let _ : AntiLeibnizRing (DrinfeldDouble Δ) := drinfeldAntiLeibnizRing hbi
    let _ : AntiLeibnizAlgebra k (DrinfeldDouble Δ) := drinfeldAntiLeibnizAlgebra hbi
    let B4 := lambda21DrinfeldBasis k
    IsFactorizable (drinfeldR Δ) ∧
      rFactorMap (drinfeldR Δ) (B4.coord 0) = B4 2 ∧
      rFactorMap (drinfeldR Δ) (B4.coord 1) = B4 3 ∧
      rFactorMap (drinfeldR Δ) (B4.coord 2) = -B4 0 ∧
      rFactorMap (drinfeldR Δ) (B4.coord 3) = -B4 1 := by
  intro Δ hbi _ _ B4
  obtain ⟨hr, -, -, -, -, -, -⟩ := lambda21_drinfeldDouble_example k
  have hrB4 : drinfeldR Δ = B4 0 ⊗ₜ[k] B4 2 + B4 1 ⊗ₜ[k] B4 3 := by
    rw [lambda21DrinfeldBasis_zero, lambda21DrinfeldBasis_one, lambda21DrinfeldBasis_two,
      lambda21DrinfeldBasis_three]
    exact hr
  refine ⟨isFactorizable_drinfeldR hbi, ?_, ?_, ?_, ?_⟩ <;>
    simp [rFactorMap_apply, hrB4, rSharp_add, TensorProduct.comm_tmul]

/-! ### Counterexample to uncoupled uniqueness in the factorizable decomposition -/

private theorem alybeBil_tmul_right_zero_of_ann {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {u v : A} (hu : ∀ d : A, u * d = 0 ∧ d * u = 0) (hv : ∀ d : A, v * d = 0 ∧ d * v = 0)
    (t : A ⊗[R] A) : alybeBil t (u ⊗ₜ[R] v) = 0 :=
  TensorProduct.inductionOn t
    (fun x y ↦ by
      simp [alybeBil_tmul, (hu x).2, (hu y).2, (hv x).2, (hv y).2])
    fun p q hp hq ↦ by simp only [map_add, LinearMap.add_apply, hp, hq, add_zero]

private theorem alybeBil_tmul_left_zero_of_ann {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    {u v : A} (hu : ∀ d : A, u * d = 0 ∧ d * u = 0) (hv : ∀ d : A, v * d = 0 ∧ d * v = 0)
    (t : A ⊗[R] A) : alybeBil (u ⊗ₜ[R] v) t = 0 :=
  TensorProduct.inductionOn t
    (fun x y ↦ by
      simp [alybeBil_tmul, (hu x).1, (hv x).1, (hu y).1, (hv y).1])
    fun p q hp hq ↦ by simp only [map_add, hp, hq, add_zero]

/-- Genuine $4$-dimensional non-commutative counterexample refuting uncoupled uniqueness of
$a = a_+ + a_-$ with $a_+ \in \mathrm{Im}(r^\sharp)$ and $a_- \in \mathrm{Im}(\tau(r)^\sharp)$: on
$D = D(\Lambda^2_1)$ over $\mathbb{Q}$, the perturbed tensor
$r' = \tilde{r} + f_0 \otimes e_1 + e_1 \otimes f_0$ induces a factorizable anti-Leibniz
bialgebra, $D$ has dimension $4$ and non-commutative multiplication, yet $0 \neq e_1 \in
\mathrm{Im}((r')^\sharp) \cap \mathrm{Im}(\tau(r')^\sharp)$ so $0 = 0 + 0 = e_1 + (-e_1)$ admits
two distinct decompositions. -/
theorem prop_3_25_uncoupled_uniqueness_counterexample :
    ∃ (D : Type) (_ : AntiLeibnizRing D) (_ : AntiLeibnizAlgebra ℚ D) (_ : FiniteDimensional ℚ D)
      (r' : D ⊗[ℚ] D),
      Module.finrank ℚ D = 4 ∧
      (∃ x y : D, x * y ≠ y * x) ∧
      IsFactorizable r' ∧
      IsAntiLeibnizBialgebra (coboundaryComul r') ∧
      (∃ z : D, z ≠ 0 ∧ z ∈ LinearMap.range (rSharp r') ∧
        z ∈ LinearMap.range (rSharp (TensorProduct.comm ℚ D D r'))) ∧
      ¬ ∀ a : D,
        ∃! p : LinearMap.range (rSharp r') ×
          LinearMap.range (rSharp (TensorProduct.comm ℚ D D r')),
          (p.1 : D) + (p.2 : D) = a := by
  let Δ := lambda21Comul (1 : ℚ)
  have hbi : IsAntiLeibnizBialgebra Δ := isAntiLeibnizBialgebra_lambda21Comul (1 : ℚ)
  let D := DrinfeldDouble Δ
  let _ : AntiLeibnizRing D := drinfeldAntiLeibnizRing hbi
  let _ : AntiLeibnizAlgebra ℚ D := drinfeldAntiLeibnizAlgebra hbi
  let B4 := lambda21DrinfeldBasis ℚ
  let e₀ : D := B4 0
  let e₁ : D := B4 1
  let f₀ : D := B4 2
  let f₁ : D := B4 3
  obtain ⟨hrDr, he₀e₀, hf₁f₁, he₀f₁, hf₁e₀, -, -⟩ := lambda21_drinfeldDouble_example ℚ
  have he₀_def : e₀ = drinfeldInl Δ (Lambda21.e₀ ℚ) := lambda21DrinfeldBasis_zero ℚ
  have he₁_def : e₁ = drinfeldInl Δ (Lambda21.e₁ ℚ) := lambda21DrinfeldBasis_one ℚ
  let b := Lambda21.basis ℚ
  let ξ₀ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (b.coord 0)
  let ξ₁ : CoalgDual Δ := BilAlg.ofVal (comulDualMul Δ) (b.coord 1)
  have hf₀_def : f₀ = drinfeldInr Δ ξ₀ := lambda21DrinfeldBasis_two ℚ
  have hf₁_def : f₁ = drinfeldInr Δ ξ₁ := lambda21DrinfeldBasis_three ℚ
  have hrB4 : drinfeldR Δ = e₀ ⊗ₜ[ℚ] f₀ + e₁ ⊗ₜ[ℚ] f₁ := by
    rw [he₀_def, he₁_def, hf₀_def, hf₁_def]
    exact hrDr
  have he₀f₁' : e₀ * f₁ = f₀ := by
    rw [he₀_def, hf₁_def, hf₀_def]
    exact he₀f₁
  have hf₁e₀' : f₁ * e₀ = e₁ := by
    rw [hf₁_def, he₀_def, he₁_def]
    exact hf₁e₀
  have hnoncomm : e₀ * f₁ ≠ f₁ * e₀ := by
    rw [he₀f₁', hf₁e₀']
    intro heq
    have hc := congrArg (B4.coord 2) heq
    simp [f₀, e₁] at hc
  have hfinrank : Module.finrank ℚ D = 4 := by
    rw [Module.finrank_eq_card_basis B4, Fintype.card_fin]
  have hcoord0 : ∀ x : Lambda21 ℚ, b.coord 0 x = (BilAlg.toVal (lambda21Bil ℚ) x).1 := fun x ↦ by
    have hx : x = (BilAlg.toVal (lambda21Bil ℚ) x).1 • b 0 +
        (BilAlg.toVal (lambda21Bil ℚ) x).2 • b 1 :=
      (BilAlg.toVal (lambda21Bil ℚ)).injective <| by
        rw [hb0_lambda21, hb1_lambda21]
        exact Prod.ext
          (by
            change (BilAlg.toVal (lambda21Bil ℚ) x).1 =
              (BilAlg.toVal (lambda21Bil ℚ) x).1 * 1 + (BilAlg.toVal (lambda21Bil ℚ) x).2 * 0
            ring)
          (by
            change (BilAlg.toVal (lambda21Bil ℚ) x).2 =
              (BilAlg.toVal (lambda21Bil ℚ) x).1 * 0 + (BilAlg.toVal (lambda21Bil ℚ) x).2 * 1
            ring)
    conv_lhs => rw [hx]; simp [map_add, map_smul]
  have hΔx : ∀ x : Lambda21 ℚ,
      Δ x = (BilAlg.toVal (lambda21Bil ℚ) x).1 • (Lambda21.e₁ ℚ ⊗ₜ[ℚ] Lambda21.e₁ ℚ) :=
    fun x ↦ by simp [Δ, lambda21Comul_apply]; rfl
  have h01 : (BilAlg.toVal (comulDualMul Δ) ξ₀) (Lambda21.e₁ ℚ) = 0 := by
    change b.coord 0 (Lambda21.e₁ ℚ) = 0
    rw [hcoord0]
    rfl
  have hξ₀_mul : ∀ η : CoalgDual Δ, ξ₀ * η = 0 := fun η ↦ DualSpaceAlg.ext fun x ↦ by
    rw [DualSpaceAlg.mul_apply, comulDualMul_apply, hΔx, DualSpaceAlg.zero_apply]
    simp only [map_smul, dualPair2_tmul, smul_eq_mul, h01, zero_mul, mul_zero]
  have hmul_ξ₀ : ∀ η : CoalgDual Δ, η * ξ₀ = 0 := fun η ↦ DualSpaceAlg.ext fun x ↦ by
    rw [DualSpaceAlg.mul_apply, comulDualMul_apply, hΔx, DualSpaceAlg.zero_apply]
    simp only [map_smul, dualPair2_tmul, smul_eq_mul, h01, mul_zero]
  have hcoadj0 : ∀ x : Lambda21 ℚ, coadjLeft (comulDualMul Δ) ξ₀ x = 0 := fun x ↦
    eq_of_forall_dualSpace_eq (comulDualMul Δ) fun η ↦ by
      rw [dual_coadjLeft_apply, hξ₀_mul, map_zero]; rfl
  have hcoadjR0 : ∀ x : Lambda21 ℚ, coadjRight (comulDualMul Δ) ξ₀ x = 0 := fun x ↦
    eq_of_forall_dualSpace_eq (comulDualMul Δ) fun η ↦ by
      rw [dual_coadjRight_apply, hmul_ξ₀, map_zero]; rfl
  have hcoregL0 : ∀ x : Lambda21 ℚ, coregLeftDual (comulDualMul Δ) x ξ₀ = 0 := fun x ↦
    DualSpaceAlg.ext fun z ↦ by
      simp only [coregLeftDual_apply, ξ₀, DualSpaceAlg.ofVal_apply, hcoord0]
      change (0 : ℚ) = 0; rfl
  have hcoregR0 : ∀ x : Lambda21 ℚ, coregRightDual (comulDualMul Δ) x ξ₀ = 0 := fun x ↦
    DualSpaceAlg.ext fun z ↦ by
      simp only [coregRightDual_apply, ξ₀, DualSpaceAlg.ofVal_apply, hcoord0, map_sub]
      change (0 - 0 : ℚ) = 0; ring
  have hcoadj_diff1 : (coadjLeft (comulDualMul Δ) - coadjRight (comulDualMul Δ)) ξ₁
      (Lambda21.e₁ ℚ) = 0 :=
    eq_of_forall_dualSpace_eq (comulDualMul Δ) fun η ↦ by
      have hcomm : ξ₁ * η = η * ξ₁ := DualSpaceAlg.ext fun x ↦ by
        simp [ξ₁, DualSpaceAlg.mul_apply, hΔx, map_smul, mul_comm]
      simp [LinearMap.sub_apply, map_sub, dual_coadjLeft_apply, dual_coadjRight_apply, hcomm]
  have hcoadj1 : coadjLeft (comulDualMul Δ) ξ₁ (Lambda21.e₁ ℚ) = 0 :=
    eq_of_forall_dualSpace_eq (comulDualMul Δ) fun η ↦ by
      rw [dual_coadjLeft_apply, DualSpaceAlg.mul_apply, comulDualMul_apply, hΔx]
      simp only [map_smul, dualPair2_tmul, smul_eq_mul]
      have h0 : (BilAlg.toVal (lambda21Bil ℚ) (Lambda21.e₁ ℚ)).1 = 0 := rfl
      rw [h0, zero_mul]
      exact (map_zero η).symm
  have hcoregL1 : coregLeftDual (comulDualMul Δ) (Lambda21.e₁ ℚ) ξ₁ = 0 :=
    DualSpaceAlg.ext fun z ↦ by simp [coregLeftDual_apply]
  have hcoregR1 : coregRightDual (comulDualMul Δ) (Lambda21.e₁ ℚ) ξ₁ = 0 :=
    DualSpaceAlg.ext fun z ↦ by simp [coregRightDual_apply]
  have he₁e₀ : e₁ * e₀ = 0 ∧ e₀ * e₁ = 0 := by
    rw [he₁_def, he₀_def, ← drinfeldInl_mul, ← drinfeldInl_mul, Lambda21.e₁_mul, Lambda21.mul_e₁,
      map_zero]
    exact ⟨rfl, rfl⟩
  have he₁e₁ : e₁ * e₁ = 0 := by
    rw [he₁_def, ← drinfeldInl_mul, Lambda21.e₁_mul, map_zero]
  have he₁f₀ : e₁ * f₀ = 0 ∧ f₀ * e₁ = 0 := by
    rw [he₁_def, hf₀_def, drinfeldInl_mul_inr, drinfeldInr_mul_inl]
    simp [LinearMap.sub_apply, hcoadj0, hcoadjR0, hcoregL0, hcoregR0]
  have he₁f₁ : e₁ * f₁ = 0 ∧ f₁ * e₁ = 0 := by
    rw [he₁_def, hf₁_def, drinfeldInl_mul_inr, drinfeldInr_mul_inl, hcoadj_diff1, hcoregL1,
      hcoadj1, hcoregR1]
    simp
  have hf₀e₀ : f₀ * e₀ = 0 ∧ e₀ * f₀ = 0 := by
    rw [hf₀_def, he₀_def, drinfeldInr_mul_inl, drinfeldInl_mul_inr]
    simp [LinearMap.sub_apply, hcoadj0, hcoadjR0, hcoregL0, hcoregR0]
  have hf₀f₀ : f₀ * f₀ = 0 := by
    rw [hf₀_def, ← drinfeldInr_mul, hξ₀_mul, map_zero]
  have hf₀f₁ : f₀ * f₁ = 0 ∧ f₁ * f₀ = 0 := by
    rw [hf₀_def, hf₁_def, ← drinfeldInr_mul, ← drinfeldInr_mul, hξ₀_mul, hmul_ξ₀, map_zero]
    exact ⟨rfl, rfl⟩
  have hB4_repr : ∀ d : D,
      d = B4.repr d 0 • e₀ + B4.repr d 1 • e₁ + B4.repr d 2 • f₀ + B4.repr d 3 • f₁ :=
    fun d ↦ by
      conv_lhs => rw [← B4.sum_repr d]
      rw [Fin.sum_univ_four]
  have he₁_ann : ∀ d : D, e₁ * d = 0 ∧ d * e₁ = 0 := fun d ↦ by
    rw [hB4_repr d]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, he₁e₀.1, he₁e₀.2, he₁e₁,
      he₁f₀.1, he₁f₀.2, he₁f₁.1, he₁f₁.2, smul_zero, add_zero, and_self]
  have hf₀_ann : ∀ d : D, f₀ * d = 0 ∧ d * f₀ = 0 := fun d ↦ by
    rw [hB4_repr d]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hf₀e₀.1, hf₀e₀.2, he₁f₀.2,
      he₁f₀.1, hf₀f₀, hf₀f₁.1, hf₀f₁.2, smul_zero, add_zero, and_self]
  let s : D ⊗[ℚ] D := f₀ ⊗ₜ[ℚ] e₁ + e₁ ⊗ₜ[ℚ] f₀
  let r' : D ⊗[ℚ] D := drinfeldR Δ + s
  have hs_symm : TensorProduct.comm ℚ D D s = s := by
    simp only [s, map_add, TensorProduct.comm_tmul, add_comm]
  have hr'_sub : r' - TensorProduct.comm ℚ D D r' =
      drinfeldR Δ - TensorProduct.comm ℚ D D (drinfeldR Δ) := by
    simp only [r', map_add, hs_symm]
    abel
  have hs_right : ∀ t : D ⊗[ℚ] D, alybeBil t s = 0 := fun t ↦ by
    simp only [s, map_add, alybeBil_tmul_right_zero_of_ann hf₀_ann he₁_ann,
      alybeBil_tmul_right_zero_of_ann he₁_ann hf₀_ann, add_zero]
  have hs_left : ∀ t : D ⊗[ℚ] D, alybeBil s t = 0 := fun t ↦ by
    simp only [s, map_add, LinearMap.add_apply, alybeBil_tmul_left_zero_of_ann hf₀_ann he₁_ann,
      alybeBil_tmul_left_zero_of_ann he₁_ann hf₀_ann, add_zero]
  have hr'_alybe : IsALYBESolution r' := by
    rw [isALYBESolution_iff, alybeBracket_def]
    simp only [r', map_add, LinearMap.add_apply, hs_right, hs_left, add_zero, ← alybeBracket_def]
    exact alybeBracket_drinfeldR Δ
  have hr'_inv : IsInvariantTensor (r' - TensorProduct.comm ℚ D D r') := by
    rw [hr'_sub]
    exact isInvariantTensor_drinfeldR_sub_comm hbi
  have hr'_factMap : rFactorMap r' = rFactorMap (drinfeldR Δ) := by
    rw [rFactorMap_eq_rSharp_sub, rFactorMap_eq_rSharp_sub, hr'_sub]
  have hr'_fact : IsFactorizable r' := by
    refine ⟨⟨hr'_alybe, hr'_inv⟩, ?_⟩
    rw [hr'_factMap]
    exact (isFactorizable_drinfeldR hbi).bijective_rFactorMap
  have he₁_ne : e₁ ≠ 0 := by
    intro h0
    have hc := congrArg (B4.coord 1) h0
    simp [e₁] at hc
  have he₁_mem1 : e₁ ∈ LinearMap.range (rSharp r') := by
    refine ⟨B4.coord 2, ?_⟩
    simp [r', s, hrB4, e₀, e₁, f₀, f₁, rSharp_add]
  have he₁_mem2 : e₁ ∈ LinearMap.range (rSharp (TensorProduct.comm ℚ D D r')) := by
    refine ⟨B4.coord 3, ?_⟩
    simp [r', s, hrB4, e₀, e₁, f₀, f₁, rSharp_add, TensorProduct.comm_tmul]
  have hnot_uniq : ¬ ∀ a : D,
      ∃! p : LinearMap.range (rSharp r') ×
        LinearMap.range (rSharp (TensorProduct.comm ℚ D D r')),
        (p.1 : D) + (p.2 : D) = a := by
    rw [factorizable_uncoupled_unique_iff_disjoint hr'_fact]
    intro hbot
    have hmem : e₁ ∈
        LinearMap.range (rSharp r') ⊓ LinearMap.range (rSharp (TensorProduct.comm ℚ D D r')) :=
      ⟨he₁_mem1, he₁_mem2⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact he₁_ne hmem
  exact ⟨D, inferInstance, inferInstance, inferInstance, r', hfinrank, ⟨e₀, f₁, hnoncomm⟩,
    hr'_fact, hr'_fact.isQuasiTriangular.isAntiLeibnizBialgebra,
    ⟨e₁, he₁_ne, he₁_mem1, he₁_mem2⟩, hnot_uniq⟩

end Lambda21DrinfeldExample

end Papers.arxiv_2412_20028

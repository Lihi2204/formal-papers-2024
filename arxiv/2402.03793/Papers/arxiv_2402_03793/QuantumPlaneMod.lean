module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanu Bera, Sugata Mandal, Soumendu Nandy,
   "Quantum Heisenberg Enveloping Algebra", arXiv:2402.03793, https://arxiv.org/abs/2402.03793.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.MinimalDegree
public import PaperLib.Algebra.PolynomialIdentity.Posner
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2402_03793.Defs
public import Papers.arxiv_2402_03793.QuantumPlanePI
public import Papers.arxiv_2402_03793.SimpleModuleHelpers
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# PI Degree and Min–Oh Simple Modules for the Quantum Plane

This module proves the exact PI degree formula and the Min–Oh simple-module dimension
classification for the quantum plane $\mathcal{O}_c(k^2)$ (`TauCeti.QuantumPlane c`), used in
Sections 2.3, 6.1–6.2, and 9 of Bera, Mandal, and Nandy (*Quantum Heisenberg Enveloping Algebras
at roots of unity*, `arXiv:2402.03793v1`) under standard Lean axioms:
- Explicit $r$-dimensional simple right module `qpSimpleMod` when $c$ is a primitive $r$-th root
  of unity ($0 < r$).
- Base-change isomorphism $L \otimes_k \mathcal{O}_c(k^2) \simeq_L \mathcal{O}_{\varphi(c)}(L^2)$
  (`quantumPlaneBaseChangeAlgEquiv`) and exact PI degree `Algebra.piDegree (TauCeti.QuantumPlane c)`
  `= r` (`quantumPlane_piDegree_eq`).
- Complete Min–Oh (`[moh]`) dimension classification (`quantumPlane_isSimpleModule_finrank`):
  $1$ if $x$- or $y$-torsion, and $r$ if $x, y$-torsionfree, over any algebraically closed field.
-/

public noncomputable section

namespace Papers.arxiv_2402_03793

open scoped TensorProduct

/-! ### 1. Explicit simple module and PI degree of `TauCeti.QuantumPlane` -/

section QuantumPlaneDegree

/-- Simple right $\mathcal{O}_c(k^2)$-module of dimension $r$ when $c$ is a primitive $r$-th root
of unity ($0 < r$). Basis vectors satisfy $v_i x = v_{i+1}$ and $v_i y = c^i v_i$. -/
@[ext] structure qpSimpleMod {k : Type*} [Field k] (c : k) {r : ℕ}
    (hr : 0 < r) (hc : IsPrimitiveRoot c r) : Type _ where
  /-- Coordinate vector on `Fin r`. -/
  toFun : Fin r → k

section QPSimpleInst
variable {k : Type*} [Field k] {c : k} {r : ℕ} {hr : 0 < r} {hc : IsPrimitiveRoot c r}

/-- Additive commutative group structure on `qpSimpleMod`. -/
instance instAddCommGroupQPSimpleMod : AddCommGroup (qpSimpleMod c hr hc) :=
  Equiv.addCommGroup ⟨qpSimpleMod.toFun, qpSimpleMod.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- $k$-vector space structure on `qpSimpleMod`. -/
instance instModuleBaseQPSimpleMod : Module k (qpSimpleMod c hr hc) :=
  AddEquiv.module k (Equiv.addEquiv ⟨qpSimpleMod.toFun, qpSimpleMod.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- Coordinate $k$-linear equivalence `qpSimpleMod c hr hc ≃ₗ[k] (Fin r → k)`. -/
@[expose] def qpSimpleMod.equivFun (c : k) {r : ℕ} (hr : 0 < r) (hc : IsPrimitiveRoot c r) :
    qpSimpleMod c hr hc ≃ₗ[k] (Fin r → k) where
  toFun := qpSimpleMod.toFun
  invFun := qpSimpleMod.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Standard basis vector $v_i$ in `qpSimpleMod`. -/
def qpSimpleMod.vec (c : k) {r : ℕ} (hr : 0 < r) (hc : IsPrimitiveRoot c r) (i : Fin r) :
    qpSimpleMod c hr hc := ⟨Pi.single i 1⟩

private lemma qpSimpleMod_equivFun_symm_single (i : Fin r) :
    (qpSimpleMod.equivFun c hr hc).symm (Pi.single i 1) = qpSimpleMod.vec c hr hc i := rfl

private lemma qpSimpleMod_vec_ne_zero (i : Fin r) : qpSimpleMod.vec c hr hc i ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun v ↦ (qpSimpleMod.equivFun c hr hc v) i) h
  change (Pi.single i (1 : k) : Fin r → k) i = 0 at h0
  rw [Pi.single_eq_same] at h0; exact one_ne_zero h0

/-- `FiniteDimensional k (qpSimpleMod ...)`. -/
instance instFiniteDimensionalQPSimpleMod : FiniteDimensional k (qpSimpleMod c hr hc) :=
  (qpSimpleMod.equivFun c hr hc).symm.finiteDimensional

/-- `qpSimpleMod` is nontrivial. -/
instance instNontrivialQPSimpleMod : Nontrivial (qpSimpleMod c hr hc) :=
  ⟨⟨qpSimpleMod.vec c hr hc ⟨0, hr⟩, 0, qpSimpleMod_vec_ne_zero ⟨0, hr⟩⟩⟩

/-- Dimension of `qpSimpleMod c hr hc` is $r$. -/
theorem qpSimpleMod_finrank (c : k) {r : ℕ} (hr : 0 < r) (hc : IsPrimitiveRoot c r) :
    Module.finrank k (qpSimpleMod c hr hc) = r := by
  rw [(qpSimpleMod.equivFun c hr hc).finrank_eq, Module.finrank_fin_fun]

/-- Right action endomorphism of `x c` on `qpSimpleMod`. -/
def qpSimpleMod.endX : Module.End k (qpSimpleMod c hr hc) :=
  qhNextEnd hr (qpSimpleMod.equivFun c hr hc) (fun _ ↦ 1)

/-- Right action endomorphism of `y c` on `qpSimpleMod`. -/
def qpSimpleMod.endY : Module.End k (qpSimpleMod c hr hc) :=
  qhDiagEnd (qpSimpleMod.equivFun c hr hc) (fun i ↦ c ^ i.val)

private lemma qpSimpleMod_endYX :
    (qpSimpleMod.endY (c := c) (hr := hr) (hc := hc)) ∘ₗ qpSimpleMod.endX =
      c • (qpSimpleMod.endX ∘ₗ qpSimpleMod.endY) := by
  have hc' : c • (qpSimpleMod.endX (c := c) (hr := hr) (hc := hc) ∘ₗ qpSimpleMod.endY) =
      c • (c⁻¹ • (qpSimpleMod.endY ∘ₗ qpSimpleMod.endX)) := by
    congr 1
    refine qhNextEnd_comp_qhDiagEnd hr _ _ _ _ fun i ↦ ?_
    have hci : c ^ (qhFinNext hr i).val = c ^ (i.val + 1) := by
      have h1 : (qhFinNext hr i).val = (i.val + 1) % r := rfl
      rw [h1]
      conv_rhs => rw [← Nat.div_add_mod (i.val + 1) r, pow_add, pow_mul, hc.pow_eq_one,
        one_pow, one_mul]
    rw [hci, pow_succ']; field_simp [hc.ne_zero hr.ne']
  rw [hc', smul_smul, mul_inv_cancel₀ (hc.ne_zero hr.ne'), one_smul]

/-- Universal right-action algebra homomorphism for `qpSimpleMod`. -/
def qpSimpleMod.actHom : (TauCeti.QuantumPlane c)ᵐᵒᵖ →ₐ[k] Module.End k (qpSimpleMod c hr hc) :=
  let φ : TauCeti.QuantumPlane c →ₐ[k] (Module.End k (qpSimpleMod c hr hc))ᵐᵒᵖ :=
    TauCeti.QuantumPlane.lift (MulOpposite.op qpSimpleMod.endX) (MulOpposite.op qpSimpleMod.endY)
      (MulOpposite.unop_injective (by
        change qpSimpleMod.endY ∘ₗ qpSimpleMod.endX = c • (qpSimpleMod.endX ∘ₗ qpSimpleMod.endY)
        exact qpSimpleMod_endYX))
  { toFun := fun u ↦ (φ u.unop).unop
    map_one' := by simp
    map_mul' := fun _ _ ↦ by simp
    map_zero' := by simp
    map_add' := fun _ _ ↦ by simp
    commutes' := fun a ↦ by
      change (φ (algebraMap k _ a)).unop = algebraMap k _ a
      rw [φ.commutes a]; rfl }

/-- Right $\mathcal{O}_c(k^2)$-module structure on `qpSimpleMod`. -/
@[instance_reducible] instance instModuleQPSimpleMod :
    Module (TauCeti.QuantumPlane c)ᵐᵒᵖ (qpSimpleMod c hr hc) :=
  Module.compHom (qpSimpleMod c hr hc) (qpSimpleMod.actHom (c := c) (hr := hr) (hc := hc)).toRingHom

/-- Scalar tower compatibility for `qpSimpleMod`. -/
instance instIsScalarTowerQPSimpleMod :
    IsScalarTower k (TauCeti.QuantumPlane c)ᵐᵒᵖ (qpSimpleMod c hr hc) :=
  ⟨fun a u v ↦ by
    change qpSimpleMod.actHom (a • u) v = a • qpSimpleMod.actHom u v
    rw [map_smul, LinearMap.smul_apply]⟩

private lemma qpSimpleMod_op_x_eq (w : qpSimpleMod c hr hc) :
    MulOpposite.op (TauCeti.QuantumPlane.x c) • w = qpSimpleMod.endX w := by
  change (TauCeti.QuantumPlane.lift (MulOpposite.op (qpSimpleMod.endX (c := c) (hr := hr)
    (hc := hc))) (MulOpposite.op qpSimpleMod.endY) _ (TauCeti.QuantumPlane.x c)).unop w = _
  rw [TauCeti.QuantumPlane.lift_x, MulOpposite.unop_op]

private lemma qpSimpleMod_op_y_eq (w : qpSimpleMod c hr hc) :
    MulOpposite.op (TauCeti.QuantumPlane.y c) • w = qpSimpleMod.endY w := by
  change (TauCeti.QuantumPlane.lift (MulOpposite.op (qpSimpleMod.endX (c := c) (hr := hr)
    (hc := hc))) (MulOpposite.op qpSimpleMod.endY) _ (TauCeti.QuantumPlane.y c)).unop w = _
  rw [TauCeti.QuantumPlane.lift_y, MulOpposite.unop_op]

/-- Action of `x c` on basis vector $v_i$ in `qpSimpleMod`: $v_i x = v_{i+1}$. -/
theorem qpSimpleMod_op_x (i : Fin r) :
    MulOpposite.op (TauCeti.QuantumPlane.x c) • qpSimpleMod.vec c hr hc i =
      qpSimpleMod.vec c hr hc (qhFinNext hr i) := by
  rw [qpSimpleMod_op_x_eq, ← qpSimpleMod_equivFun_symm_single]
  unfold qpSimpleMod.endX
  rw [qhNextEnd_vec, one_smul, qpSimpleMod_equivFun_symm_single]

/-- Action of `y c` on basis vector $v_i$ in `qpSimpleMod`: $v_i y = c^i v_i$. -/
theorem qpSimpleMod_op_y (i : Fin r) :
    MulOpposite.op (TauCeti.QuantumPlane.y c) • qpSimpleMod.vec c hr hc i =
      c ^ i.val • qpSimpleMod.vec c hr hc i := by
  rw [qpSimpleMod_op_y_eq, ← qpSimpleMod_equivFun_symm_single]
  unfold qpSimpleMod.endY
  rw [qhDiagEnd_vec, qpSimpleMod_equivFun_symm_single]

private lemma qpSimpleMod_op_y_coord (w : qpSimpleMod c hr hc) (i : Fin r) :
    qpSimpleMod.equivFun c hr hc (MulOpposite.op (TauCeti.QuantumPlane.y c) • w) i =
      c ^ i.val * qpSimpleMod.equivFun c hr hc w i := by
  have hk : ∀ (a : k) (u : TauCeti.QuantumPlane c) (v : qpSimpleMod c hr hc),
      MulOpposite.op u • (a • v) = a • (MulOpposite.op u • v) := fun a u v ↦ by
    rw [← algebraMap_smul (TauCeti.QuantumPlane c)ᵐᵒᵖ a v, ← mul_smul,
      ← Algebra.commutes a (MulOpposite.op u), mul_smul, algebraMap_smul]
  conv_lhs => rw [qhFin_rep (qpSimpleMod.equivFun c hr hc) w, Finset.smul_sum]
  simp_rw [hk, qpSimpleMod_equivFun_symm_single, qpSimpleMod_op_y, smul_smul, map_sum,
    map_smul]
  change (∑ j : Fin r, (((qpSimpleMod.equivFun c hr hc w j * c ^ j.val) •
    (Pi.single j 1 : Fin r → k)))) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji; simp [hji.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- `qpSimpleMod` is $x$-torsionfree. -/
theorem qpSimpleMod_x_isElemRightTorsionFree :
    IsElemRightTorsionFree (TauCeti.QuantumPlane.x c) (qpSimpleMod c hr hc) := by
  refine isElemRightTorsionFree_of_injective (A := TauCeti.QuantumPlane c) fun u v h ↦ ?_
  dsimp only at h
  rw [qpSimpleMod_op_x_eq, qpSimpleMod_op_x_eq] at h
  exact qhNextEnd_injective hr (qpSimpleMod.equivFun c hr hc) (fun _ ↦ 1) (fun _ ↦ one_ne_zero) h

/-- `qpSimpleMod` is $y$-torsionfree. -/
theorem qpSimpleMod_y_isElemRightTorsionFree :
    IsElemRightTorsionFree (TauCeti.QuantumPlane.y c) (qpSimpleMod c hr hc) := by
  refine isElemRightTorsionFree_of_injective (A := TauCeti.QuantumPlane c) fun u v h ↦ ?_
  dsimp only at h
  apply (qpSimpleMod.equivFun c hr hc).injective; funext i
  have hi := congrArg (fun w ↦ qpSimpleMod.equivFun c hr hc w i) h
  rw [qpSimpleMod_op_y_coord, qpSimpleMod_op_y_coord] at hi
  exact mul_left_cancel₀ (pow_ne_zero i.val (hc.ne_zero hr.ne')) hi

/-- `qpSimpleMod` is a simple right `TauCeti.QuantumPlane c`-module. -/
theorem qpSimpleMod_isSimpleModule :
    IsSimpleModule (TauCeti.QuantumPlane c)ᵐᵒᵖ (qpSimpleMod c hr hc) := by
  classical
  let e := qpSimpleMod.equivFun c hr hc
  have hy_coord : ∀ (w : qpSimpleMod c hr hc) (i : Fin r),
      e (MulOpposite.op (TauCeti.QuantumPlane.y c) • w) i = c ^ i.val * e w i :=
    qpSimpleMod_op_y_coord
  have hk_smul : ∀ (a : k) (u : TauCeti.QuantumPlane c) (v : qpSimpleMod c hr hc),
      MulOpposite.op u • (a • v) = a • (MulOpposite.op u • v) := fun a u v ↦ by
    rw [← algebraMap_smul (TauCeti.QuantumPlane c)ᵐᵒᵖ, ← mul_smul,
      ← Algebra.commutes a (MulOpposite.op u), mul_smul, algebraMap_smul]
  let supp : qpSimpleMod c hr hc → Finset (Fin r) := fun w ↦ Finset.univ.filter fun t ↦ e w t ≠ 0
  have hmain : ∀ m : ℕ, ∀ W : Submodule (TauCeti.QuantumPlane c)ᵐᵒᵖ (qpSimpleMod c hr hc),
      ∀ w ∈ W, w ≠ 0 → (supp w).card ≤ m → ∃ i : Fin r, qpSimpleMod.vec c hr hc i ∈ W := by
    intro m; induction m with
    | zero =>
      intro W w _ hw0 hle
      refine absurd (e.injective (funext fun i ↦ ?_)) hw0
      by_contra hi
      have hmem : i ∈ supp w := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hi⟩
      rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)] at hmem
      exact Finset.notMem_empty i hmem
    | succ m ih =>
      intro W w hwW hw0 hle
      obtain ⟨i, hiS⟩ : (supp w).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hmt ↦ hw0
        (e.injective (funext fun i ↦ by
          by_contra hi; have hmem : i ∈ supp w :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simpa using hi⟩
          rw [hmt] at hmem; exact Finset.notMem_empty i hmem))
      have hi0 : e w i ≠ 0 := (Finset.mem_filter.mp hiS).2
      by_cases hcard1 : (supp w).card = 1
      · have hw_eq : w = e w i • qpSimpleMod.vec c hr hc i := by
          conv_lhs => rw [qhFin_rep e w]
          refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
          have h0 : e w j = 0 := by
            by_contra hj0
            have hsub : {i, j} ⊆ supp w := Finset.insert_subset_iff.mpr
              ⟨hiS, Finset.singleton_subset_iff.mpr
                (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩)⟩
            have h2 := Finset.card_le_card hsub
            rw [Finset.card_pair hji.symm] at h2; omega
          rw [h0, zero_smul]
        refine ⟨i, ?_⟩
        have hbi : qpSimpleMod.vec c hr hc i = (e w i)⁻¹ • w := by
          conv_rhs => arg 2; rw [hw_eq]
          rw [smul_smul, inv_mul_cancel₀ hi0, one_smul]
        rw [hbi, ← algebraMap_smul (TauCeti.QuantumPlane c)ᵐᵒᵖ]; exact W.smul_mem _ hwW
      · obtain ⟨j, hjS, hji⟩ := Finset.exists_mem_ne
          (Nat.lt_of_le_of_ne (Finset.card_pos.mpr ⟨i, hiS⟩) (Ne.symm hcard1)) i
        have hcne : c ^ j.val ≠ c ^ i.val := fun heq ↦ hji (Fin.ext (by
          rcases le_total i.val j.val with hij | hji'
          · have h1 : c ^ (j.val - i.val) = 1 := mul_left_cancel₀
              (pow_ne_zero i.val (hc.ne_zero hr.ne'))
              (by rw [← pow_add, Nat.add_sub_of_le hij, mul_one, heq])
            have hdvd := (hc.pow_eq_one_iff_dvd _).mp h1
            have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega
          · have h1 : c ^ (i.val - j.val) = 1 := mul_left_cancel₀
              (pow_ne_zero j.val (hc.ne_zero hr.ne'))
              (by rw [← pow_add, Nat.add_sub_of_le hji', mul_one, heq.symm])
            have hdvd := (hc.pow_eq_one_iff_dvd _).mp h1
            have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega))
        let w' := MulOpposite.op (TauCeti.QuantumPlane.y c) • w - c ^ i.val • w
        have hw'W : w' ∈ W := W.sub_mem (W.smul_mem _ hwW)
          (by rw [← algebraMap_smul (TauCeti.QuantumPlane c)ᵐᵒᵖ]; exact W.smul_mem _ hwW)
        have hcoord : ∀ t, e w' t = (c ^ t.val - c ^ i.val) * e w t := fun t ↦ by
          simp only [w', map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            hy_coord]; ring
        have hsub : supp w' ⊆ (supp w).erase i := fun t ht' ↦ by
          have hne : (c ^ t.val - c ^ i.val) * e w t ≠ 0 := by
            rw [← hcoord]; exact (Finset.mem_filter.mp ht').2
          exact Finset.mem_erase.mpr ⟨fun hti ↦ hne (by rw [hti, sub_self, zero_mul]),
            Finset.mem_filter.mpr ⟨Finset.mem_univ t, fun hwt ↦ hne (by rw [hwt, mul_zero])⟩⟩
        have hw'0 : w' ≠ 0 := fun h ↦ mul_ne_zero (sub_ne_zero.mpr hcne)
          (Finset.mem_filter.mp hjS).2 (by rw [← hcoord, h, map_zero, Pi.zero_apply])
        exact ih W w' hw'W hw'0
          (by have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hiS] at this; omega)
  refine { toIsSimpleOrder := { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ qpSimpleMod_vec_ne_zero ⟨0, hr⟩
    ((Submodule.mem_bot (R := (TauCeti.QuantumPlane c)ᵐᵒᵖ)).mp
      (by rw [h]; exact Submodule.mem_top))⟩, eq_bot_or_eq_top := ?_ } }
  intro W; by_cases hW : W = ⊥
  · exact Or.inl hW
  · refine Or.inr (Submodule.eq_top_iff'.mpr fun v ↦ ?_)
    obtain ⟨w, hwW, hw0⟩ := (Submodule.ne_bot_iff W).mp hW
    obtain ⟨i, hiW⟩ := hmain r W w hwW hw0
      ((Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin r))
    have hiter : ∀ t : ℕ, qpSimpleMod.vec c hr hc (Nat.iterate (qhFinNext hr) t i) ∈ W :=
      fun t ↦ by
        induction t with
        | zero => exact hiW
        | succ t iht =>
          rw [Function.iterate_succ_apply']
          have hmem := W.smul_mem (MulOpposite.op (TauCeti.QuantumPlane.x c)) iht
          rwa [qpSimpleMod_op_x] at hmem
    have hall : ∀ j : Fin r, qpSimpleMod.vec c hr hc j ∈ W := fun j ↦ by
      obtain ⟨t, rfl⟩ := exists_iterate_qhFinNext hr i j; exact hiter t
    rw [qhFin_rep e v]; refine W.sum_mem fun j _ ↦ ?_
    rw [← algebraMap_smul (TauCeti.QuantumPlane c)ᵐᵒᵖ]; exact W.smul_mem _ (hall j)

end QPSimpleInst

/-- Base-change isomorphism
$L \otimes_k \mathcal{O}_c(k^2) \simeq_L \mathcal{O}_{\varphi(c)}(L^2)$. -/
def quantumPlaneBaseChangeAlgEquiv (k L : Type*) [Field k] [Field L] [Algebra k L] (c : k) :
    L ⊗[k] TauCeti.QuantumPlane c ≃ₐ[L] TauCeti.QuantumPlane (algebraMap k L c) := by
  let _ : Algebra k (TauCeti.QuantumPlane (algebraMap k L c)) :=
    { smul := fun r x ↦ algebraMap k L r • x
      algebraMap := (algebraMap L (TauCeti.QuantumPlane (algebraMap k L c))).comp (algebraMap k L)
      commutes' := fun r x ↦ Algebra.commutes (algebraMap k L r) x
      smul_def' := fun r x ↦ by
        change algebraMap k L r • x =
          algebraMap L (TauCeti.QuantumPlane (algebraMap k L c)) (algebraMap k L r) * x
        exact Algebra.smul_def (algebraMap k L r) x }
  have _ : IsScalarTower k L (TauCeti.QuantumPlane (algebraMap k L c)) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let toQP_k : TauCeti.QuantumPlane c →ₐ[k] TauCeti.QuantumPlane (algebraMap k L c) :=
    TauCeti.QuantumPlane.lift (TauCeti.QuantumPlane.x (algebraMap k L c))
      (TauCeti.QuantumPlane.y (algebraMap k L c)) (by
      rw [TauCeti.QuantumPlane.x_mul_y]; rfl)
  let fwd : L ⊗[k] TauCeti.QuantumPlane c →ₐ[L] TauCeti.QuantumPlane (algebraMap k L c) :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) toQP_k fun r y ↦ by
      change (Algebra.ofId L _) r * toQP_k y = toQP_k y * (Algebra.ofId L _) r
      exact Algebra.commutes r (toQP_k y)
  let bwd : TauCeti.QuantumPlane (algebraMap k L c) →ₐ[L] L ⊗[k] TauCeti.QuantumPlane c :=
    TauCeti.QuantumPlane.lift (1 ⊗ₜ[k] TauCeti.QuantumPlane.x c)
      (1 ⊗ₜ[k] TauCeti.QuantumPlane.y c) (by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TauCeti.QuantumPlane.x_mul_y,
          ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', smul_eq_mul,
          mul_one])
  have hfwd_tmul (r : L) (u : TauCeti.QuantumPlane c) :
      fwd (r ⊗ₜ[k] u) = algebraMap L _ r * toQP_k u :=
    (Algebra.TensorProduct.lift_tmul (R := k) (S := L) _ _ _ r u).trans rfl
  have hbwd_x : bwd (TauCeti.QuantumPlane.x (algebraMap k L c)) =
      1 ⊗ₜ[k] TauCeti.QuantumPlane.x c :=
    TauCeti.QuantumPlane.lift_x _
  have hbwd_y : bwd (TauCeti.QuantumPlane.y (algebraMap k L c)) =
      1 ⊗ₜ[k] TauCeti.QuantumPlane.y c :=
    TauCeti.QuantumPlane.lift_y _
  have hto_x : toQP_k (TauCeti.QuantumPlane.x c) =
      TauCeti.QuantumPlane.x (algebraMap k L c) :=
    TauCeti.QuantumPlane.lift_x _
  have hto_y : toQP_k (TauCeti.QuantumPlane.y c) =
      TauCeti.QuantumPlane.y (algebraMap k L c) :=
    TauCeti.QuantumPlane.lift_y _
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply TauCeti.QuantumPlane.algHom_ext
    · change fwd (bwd (TauCeti.QuantumPlane.x (algebraMap k L c))) = _
      rw [hbwd_x, hfwd_tmul, map_one, one_mul, hto_x]; rfl
    · change fwd (bwd (TauCeti.QuantumPlane.y (algebraMap k L c))) = _
      rw [hbwd_y, hfwd_tmul, map_one, one_mul, hto_y]; rfl
  · refine Algebra.TensorProduct.ext (Subsingleton.elim _ _) ?_
    apply TauCeti.QuantumPlane.algHom_ext
    · change bwd (fwd (1 ⊗ₜ[k] TauCeti.QuantumPlane.x c)) = 1 ⊗ₜ[k] TauCeti.QuantumPlane.x c
      rw [hfwd_tmul, map_one, one_mul, hto_x, hbwd_x]
    · change bwd (fwd (1 ⊗ₜ[k] TauCeti.QuantumPlane.y c)) = 1 ⊗ₜ[k] TauCeti.QuantumPlane.y c
      rw [hfwd_tmul, map_one, one_mul, hto_y, hbwd_y]

/-- Upper bound `Algebra.piDegree (TauCeti.QuantumPlane c) ≤ r` when `c^r = 1` ($0 < r$). -/
theorem quantumPlane_piDegree_le {k : Type*} [Field k] {c : k} {r : ℕ} (hc₀ : c ≠ 0) (hr : 0 < r)
    (hcr : c ^ r = 1) : Algebra.piDegree (TauCeti.QuantumPlane c) ≤ r := by
  classical
  let A := TauCeti.QuantumPlane c
  let _ : IsDomain A := quantumPlane_isDomain hc₀
  let _ : IsPrimeRing A := quantumPlane_isPrimeRing hc₀
  have _ : Algebra.IsPI k A := (quantumPlane_isPI_iff hc₀).mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, hcr⟩)
  have _ : Algebra.IsPI ℤ A := (IsPrimeRing.isPI_int_iff_isPI_field k).mpr inferInstance
  let Q := IsPrimeRing.PosnerQuotient A
  let ZQ := Subring.center Q
  let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
  obtain ⟨_, _, _, _, _, hrank⟩ := IsPrimeRing.posner_theorem (A := A)
  let s : Finset Q := Finset.image (fun ij : Fin r × Fin r ↦
    OreLocalization.numeratorRingHom (TauCeti.QuantumPlane.basis c (ij.1.1, ij.2.1))) Finset.univ
  have hspan : Submodule.span ZQ (s : Set Q) = ⊤ := by
    rw [eq_top_iff]; intro q _
    induction q using OreLocalization.ind with | _ t u =>
    have hu_inv : (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
        (u : A)) ≠ 0 := by
      intro h0
      exact ((IsPrimeRing.mem_centerNonZero_iff A).mp u.2).2
        (IsPrimeRing.numeratorRingHom_centerNonZero_injective A (h0.trans (map_zero _).symm))
    let uZ : ZQ := ⟨OreLocalization.numeratorRingHom (u : A),
      OreLocalization.numeratorRingHom_mem_center
        ((IsPrimeRing.mem_centerNonZero_iff A).mp u.2).1⟩
    have huZ0 : uZ ≠ 0 := fun h ↦ hu_inv (congrArg Subtype.val h)
    have huZ1 : uZ⁻¹.1 * uZ.1 = 1 := congrArg Subtype.val (inv_mul_cancel₀ huZ0)
    have htu : t /ₒ u = uZ⁻¹ •
        OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) t := by
      change t /ₒ u = uZ⁻¹.1 * OreLocalization.numeratorRingHom t
      rw [← OreLocalization.numeratorRingHom_coe_mul_oreDiv (S := IsPrimeRing.centerNonZero A) t u,
        ← mul_assoc]
      change t /ₒ u = (uZ⁻¹.1 * uZ.1) * (t /ₒ u)
      rw [huZ1, one_mul]
    rw [htu]
    refine Submodule.smul_mem _ _ ?_
    rw [← (TauCeti.QuantumPlane.basis c).linearCombination_repr t,
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun ⟨a, b⟩ _ ↦ ?_
    let coeffZ : ZQ := ⟨OreLocalization.numeratorRingHom (algebraMap k A
      ((TauCeti.QuantumPlane.basis c).repr t (a, b))),
      OreLocalization.numeratorRingHom_mem_center
        (Subring.mem_center_iff.mpr fun _ ↦ (Algebra.commutes _ _).symm)⟩
    let yZ : ZQ := ⟨OreLocalization.numeratorRingHom (TauCeti.QuantumPlane.y c ^ r),
      OreLocalization.numeratorRingHom_mem_center (qp_y_pow_mem_center hcr)⟩
    let xZ : ZQ := ⟨OreLocalization.numeratorRingHom (TauCeti.QuantumPlane.x c ^ r),
      OreLocalization.numeratorRingHom_mem_center (qp_x_pow_mem_center hcr)⟩
    have hterm : OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
          (((TauCeti.QuantumPlane.basis c).repr t (a, b)) •
            TauCeti.QuantumPlane.basis c (a, b)) =
        (coeffZ * yZ ^ (a / r) * xZ ^ (b / r)) •
          OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
            (TauCeti.QuantumPlane.basis c (a % r, b % r)) := by
      change OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A) _ =
        (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
          (algebraMap k A ((TauCeti.QuantumPlane.basis c).repr t (a, b))) *
         (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
           (TauCeti.QuantumPlane.y c ^ r)) ^ (a / r) *
         (OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
           (TauCeti.QuantumPlane.x c ^ r)) ^ (b / r)) *
        OreLocalization.numeratorRingHom (S := IsPrimeRing.centerNonZero A)
          (TauCeti.QuantumPlane.basis c (a % r, b % r))
      simp only [← map_pow, ← map_mul]; congr 1
      rw [Algebra.smul_def, TauCeti.QuantumPlane.basis_apply, TauCeti.QuantumPlane.basis_apply]
      have hxcomm : (TauCeti.QuantumPlane.x c ^ r) ^ (b / r) * TauCeti.QuantumPlane.y c ^ (a % r) =
          TauCeti.QuantumPlane.y c ^ (a % r) * (TauCeti.QuantumPlane.x c ^ r) ^ (b / r) :=
        (Subalgebra.mem_center_iff.mp
          (Subalgebra.pow_mem _ (qp_x_pow_mem_center hcr) (b / r)) _).symm
      calc algebraMap k A ((TauCeti.QuantumPlane.basis c).repr t (a, b)) *
            (TauCeti.QuantumPlane.y c ^ a * TauCeti.QuantumPlane.x c ^ b)
          = algebraMap k A ((TauCeti.QuantumPlane.basis c).repr t (a, b)) *
              (((TauCeti.QuantumPlane.y c ^ r) ^ (a / r) * TauCeti.QuantumPlane.y c ^ (a % r)) *
               ((TauCeti.QuantumPlane.x c ^ r) ^ (b / r) *
                 TauCeti.QuantumPlane.x c ^ (b % r))) := by
            rw [← pow_mul, ← pow_add, Nat.div_add_mod, ← pow_mul, ← pow_add, Nat.div_add_mod]
        _ = algebraMap k A ((TauCeti.QuantumPlane.basis c).repr t (a, b)) *
              (TauCeti.QuantumPlane.y c ^ r) ^ (a / r) *
              (((TauCeti.QuantumPlane.x c ^ r) ^ (b / r) * TauCeti.QuantumPlane.y c ^ (a % r)) *
                TauCeti.QuantumPlane.x c ^ (b % r)) := by
            rw [hxcomm]; simp only [mul_assoc]
        _ = algebraMap k A ((TauCeti.QuantumPlane.basis c).repr t (a, b)) *
              (TauCeti.QuantumPlane.y c ^ r) ^ (a / r) *
              (TauCeti.QuantumPlane.x c ^ r) ^ (b / r) *
              (TauCeti.QuantumPlane.y c ^ (a % r) * TauCeti.QuantumPlane.x c ^ (b % r)) := by
            simp only [mul_assoc]
    rw [hterm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨(⟨a % r, Nat.mod_lt _ hr⟩, ⟨b % r, Nat.mod_lt _ hr⟩),
        Finset.mem_univ _, rfl⟩)))
  have hfin_le : Module.finrank ZQ Q ≤ r * r := by
    have hs_le : Module.finrank ZQ Q ≤ s.card := by
      have h1 := finrank_span_le_card (R := ZQ) (s : Set Q)
      rw [hspan, finrank_top] at h1
      simpa using h1
    exact hs_le.trans (Finset.card_image_le.trans
      (by simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; rfl))
  rw [hrank] at hfin_le
  nlinarith

/-- For a primitive $r$-th root of unity $c \in k$ ($0 < r$),
$\mathrm{PI\text{-}deg}(\mathcal{O}_c(k^2)) = r$. -/
theorem quantumPlane_piDegree_eq {k : Type*} [Field k] {c : k} {r : ℕ} (hr : 0 < r)
    (hc : IsPrimitiveRoot c r) : Algebra.piDegree (TauCeti.QuantumPlane c) = r := by
  have hc₀ : c ≠ 0 := hc.ne_zero hr.ne'
  let A := TauCeti.QuantumPlane c
  let _ : IsDomain A := quantumPlane_isDomain hc₀
  let _ : IsPrimeRing A := quantumPlane_isPrimeRing hc₀
  have _ : Algebra.IsPI k A := (quantumPlane_isPI_iff hc₀).mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, hc.pow_eq_one⟩)
  have _ : Algebra.IsPI ℤ A := (IsPrimeRing.isPI_int_iff_isPI_field k).mpr inferInstance
  have hle : Algebra.piDegree A ≤ r := quantumPlane_piDegree_le hc₀ hr hc.pow_eq_one
  let L := AlgebraicClosure k
  let cL := algebraMap k L c
  have hcL : IsPrimitiveRoot cL r := hc.map_of_injective (algebraMap k L).injective
  have hcL₀ : cL ≠ 0 := hcL.ne_zero hr.ne'
  let AL := TauCeti.QuantumPlane cL
  let _ : IsDomain AL := quantumPlane_isDomain hcL₀
  let _ : IsPrimeRing AL := quantumPlane_isPrimeRing hcL₀
  have _ : Algebra.FiniteType L AL := quantumPlane_finiteType cL
  have _ : Algebra.IsPI L AL := (quantumPlane_isPI_iff hcL₀).mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, hcL.pow_eq_one⟩)
  let _ : IsSimpleModule ALᵐᵒᵖ (qpSimpleMod cL hr hcL) := qpSimpleMod_isSimpleModule
  have hge_L : r ≤ Algebra.piDegree AL := by
    have hfin := IsSimpleModule.finrank_le_piDegree_mulOpposite_of_isPrimeRing_of_finiteType L
      (A := AL) (V := qpSimpleMod cL hr hcL)
    rw [qpSimpleMod_finrank] at hfin
    exact hfin.2.2.1
  have hpi_eq : Algebra.piDegree AL = Algebra.piDegree A := by
    rw [← (quantumPlaneBaseChangeAlgEquiv k L c).toRingEquiv.piDegree_eq,
      IsPrimeRing.piDegree_baseChange k L]
  exact le_antisymm hle (hpi_eq ▸ hge_L)

end QuantumPlaneDegree

/-! ### 2. Min–Oh dimension classification of simple modules over `TauCeti.QuantumPlane` -/

private def qpRightActEnd (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (x : A) (V : Type*) [AddCommGroup V] [Module k V] [Module Aᵐᵒᵖ V]
    [IsScalarTower k Aᵐᵒᵖ V] : V →ₗ[k] V where
  toFun m := MulOpposite.op x • m
  map_add' := smul_add (MulOpposite.op x)
  map_smul' a m := by
    rw [← algebraMap_smul Aᵐᵒᵖ a m, ← mul_smul, ← Algebra.commutes a (MulOpposite.op x),
      mul_smul, algebraMap_smul]
    rfl

@[simp] private lemma qpRightActEnd_apply (k : Type*) {A : Type*} [CommSemiring k] [Ring A]
    [Algebra k A] (x : A) (V : Type*) [AddCommGroup V] [Module k V] [Module Aᵐᵒᵖ V]
    [IsScalarTower k Aᵐᵒᵖ V] (m : V) :
    qpRightActEnd k x V m = MulOpposite.op x • m := rfl

section MinOhClassification
variable {k : Type*} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
private lemma qp_simple_right_smul_op_k {c : k} {V : Type*} [AddCommGroup V] [Module k V]
    [Module (TauCeti.QuantumPlane c)ᵐᵒᵖ V] [IsScalarTower k (TauCeti.QuantumPlane c)ᵐᵒᵖ V]
    (a : k) (u : TauCeti.QuantumPlane c) (v : V) :
    MulOpposite.op u • (a • v) = a • (MulOpposite.op u • v) := by
  rw [← algebraMap_smul (TauCeti.QuantumPlane c)ᵐᵒᵖ a v, ← mul_smul,
    ← Algebra.commutes a (MulOpposite.op u), mul_smul, algebraMap_smul]

private lemma qp_simple_finiteDimensional {c : k} {r : ℕ} (hr : 0 < r) (hc : IsPrimitiveRoot c r)
    {V : Type*} [AddCommGroup V] [Module k V] [Module (TauCeti.QuantumPlane c)ᵐᵒᵖ V]
    [IsScalarTower k (TauCeti.QuantumPlane c)ᵐᵒᵖ V]
    [IsSimpleModule (TauCeti.QuantumPlane c)ᵐᵒᵖ V] :
    FiniteDimensional k V := by
  let _ : IsDomain (TauCeti.QuantumPlane c) := quantumPlane_isDomain (hc.ne_zero hr.ne')
  let _ : IsPrimeRing (TauCeti.QuantumPlane c) := quantumPlane_isPrimeRing (hc.ne_zero hr.ne')
  have _ : Algebra.FiniteType k (TauCeti.QuantumPlane c) := quantumPlane_finiteType c
  have _ : Algebra.IsPI k (TauCeti.QuantumPlane c) :=
    (quantumPlane_isPI_iff (hc.ne_zero hr.ne')).mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, hc.pow_eq_one⟩)
  exact (IsSimpleModule.finrank_le_piDegree_mulOpposite_of_isPrimeRing_of_finiteType k
    (A := TauCeti.QuantumPlane c) (V := V)).1

private lemma qp_simple_torsion_finrank_eq_one {c : k} {r : ℕ} (hr : 0 < r)
    (hc : IsPrimitiveRoot c r) {V : Type*} [AddCommGroup V] [Module k V]
    [Module (TauCeti.QuantumPlane c)ᵐᵒᵖ V] [IsScalarTower k (TauCeti.QuantumPlane c)ᵐᵒᵖ V]
    [IsSimpleModule (TauCeti.QuantumPlane c)ᵐᵒᵖ V]
    (ht : IsElemRightTorsion (TauCeti.QuantumPlane.x c) V ∨
      IsElemRightTorsion (TauCeti.QuantumPlane.y c) V) :
    Module.finrank k V = 1 := by
  have _ : FiniteDimensional k V := qp_simple_finiteDimensional hr hc
  have _ : Nontrivial V := IsSimpleModule.nontrivial (TauCeti.QuantumPlane c)ᵐᵒᵖ V
  have hc₀ : c ≠ 0 := hc.ne_zero hr.ne'
  have hstep : ∀ {a b : TauCeti.QuantumPlane c},
      (∀ v : V, MulOpposite.op a • v = 0) →
      (∀ u : TauCeti.QuantumPlane c, u ∈ Algebra.adjoin k ({a, b} : Set _)) →
      (∃ v : V, v ≠ 0 ∧ ∃ μ : k, MulOpposite.op b • v = μ • v) →
      Module.finrank k V = 1 := fun {a b} ha hadj ⟨v, hv0, μ, hbv⟩ ↦ by
    let W : Submodule (TauCeti.QuantumPlane c)ᵐᵒᵖ V :=
      { carrier := {w : V | ∃ s : k, w = s • v}
        zero_mem' := ⟨0, (zero_smul k v).symm⟩
        add_mem' := fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ ⟨s₁ + s₂, by rw [hs₁, hs₂, add_smul]⟩
        smul_mem' := fun u w ⟨s, hs⟩ ↦ by
          obtain ⟨u₀, rfl⟩ := MulOpposite.op_surjective u
          have hu_mem : u₀ ∈ Algebra.adjoin k ({a, b} : Set _) := hadj u₀
          suffices hrec : ∀ y ∈ Algebra.adjoin k ({a, b} : Set (TauCeti.QuantumPlane c)),
              ∀ w : V, (∃ s : k, w = s • v) → ∃ s' : k, MulOpposite.op y • w = s' • v from
            hrec u₀ hu_mem w ⟨s, hs⟩
          intro y hy
          induction hy using Algebra.adjoin_induction with
          | mem x hx =>
            rcases hx with rfl | rfl
            · intro w _; exact ⟨0, by rw [ha, zero_smul]⟩
            · intro w ⟨t, ht'⟩
              exact ⟨t * μ, by rw [ht', qp_simple_right_smul_op_k, hbv, smul_smul]⟩
          | algebraMap r =>
            intro w ⟨t, ht'⟩
            exact ⟨r * t, by rw [← MulOpposite.algebraMap_apply, algebraMap_smul, ht', smul_smul]⟩
          | add x y _ _ hx hy =>
            intro w hw
            obtain ⟨s₁, hs₁⟩ := hx w hw; obtain ⟨s₂, hs₂⟩ := hy w hw
            exact ⟨s₁ + s₂, by rw [MulOpposite.op_add, add_smul, hs₁, hs₂, add_smul]⟩
          | mul x y _ _ hx hy =>
            intro w hw
            obtain ⟨s₁, hs₁⟩ := hx w hw; obtain ⟨s₂, hs₂⟩ := hy _ ⟨s₁, hs₁⟩
            exact ⟨s₂, by rw [MulOpposite.op_mul, mul_smul, hs₂]⟩ }
    have hW_top : W = ⊤ := (eq_bot_or_eq_top W).resolve_left fun hbot ↦ hv0 <| by
      have hvW : v ∈ W := ⟨1, (one_smul k v).symm⟩
      rw [hbot] at hvW; exact hvW
    have hspan : Submodule.span k ({v} : Set V) = ⊤ := eq_top_iff.mpr fun w _ ↦ by
      have hwW : w ∈ W := by rw [hW_top]; trivial
      obtain ⟨s, rfl⟩ := hwW; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact le_antisymm (by
        have hle := finrank_span_le_card (R := k) ({v} : Set V)
        rw [hspan, finrank_top] at hle
        exact hle.trans (by simp))
      Module.finrank_pos
  have hadj : ∀ u : TauCeti.QuantumPlane c, u ∈ Algebra.adjoin k
      ({TauCeti.QuantumPlane.x c, TauCeti.QuantumPlane.y c} : Set _) := fun u ↦ by
    rw [quantumPlane_adjoin_eq_top]; trivial
  have hadj_swap : ∀ u : TauCeti.QuantumPlane c, u ∈ Algebra.adjoin k
      ({TauCeti.QuantumPlane.y c, TauCeti.QuantumPlane.x c} : Set _) := fun u ↦ by
    rw [Set.pair_comm]; exact hadj u
  rcases ht with hx | hy
  · have hxa : ∀ v : V, MulOpposite.op (TauCeti.QuantumPlane.x c) • v = 0 :=
      (isElemRightTorsion_iff_forall_smul_eq_zero (qp_isNormalElement_x hc₀)).mp hx
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue
      (qpRightActEnd k (TauCeti.QuantumPlane.y c) V)
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    exact hstep hxa hadj ⟨v, hv.2, μ, by simpa using hv.apply_eq_smul⟩
  · have hya : ∀ v : V, MulOpposite.op (TauCeti.QuantumPlane.y c) • v = 0 :=
      (isElemRightTorsion_iff_forall_smul_eq_zero (qp_isNormalElement_y hc₀)).mp hy
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue
      (qpRightActEnd k (TauCeti.QuantumPlane.x c) V)
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    exact hstep hya hadj_swap ⟨v, hv.2, μ, by simpa using hv.apply_eq_smul⟩

/-- Min–Oh (`[moh]`) dimension theorem for simple right modules over $\mathcal{O}_c(k^2)$ when
$c$ is a primitive $r$-th root of unity ($0 < r$) and $k$ is algebraically closed:
- $\dim_k V = 1$ if $V$ is $x$-torsion or $y$-torsion;
- $\dim_k V = r$ if $V$ is $x, y$-torsionfree. -/
theorem quantumPlane_isSimpleModule_finrank {c : k} {r : ℕ} (hr : 0 < r)
    (hc : IsPrimitiveRoot c r) {V : Type*} [AddCommGroup V] [Module k V]
    [Module (TauCeti.QuantumPlane c)ᵐᵒᵖ V] [IsScalarTower k (TauCeti.QuantumPlane c)ᵐᵒᵖ V]
    [IsSimpleModule (TauCeti.QuantumPlane c)ᵐᵒᵖ V] :
    (IsElemRightTorsion (TauCeti.QuantumPlane.x c) V ∨
      IsElemRightTorsion (TauCeti.QuantumPlane.y c) V → Module.finrank k V = 1) ∧
    (IsElemRightTorsionFree (TauCeti.QuantumPlane.x c) V ∧
      IsElemRightTorsionFree (TauCeti.QuantumPlane.y c) V → Module.finrank k V = r) ∧
    (Module.finrank k V = 1 ∨ Module.finrank k V = r) := by
  have hc₀ : c ≠ 0 := hc.ne_zero hr.ne'
  have _ : FiniteDimensional k V := qp_simple_finiteDimensional hr hc
  have _ : Nontrivial V := IsSimpleModule.nontrivial (TauCeti.QuantumPlane c)ᵐᵒᵖ V
  have ht_branch := @qp_simple_torsion_finrank_eq_one k _ _ c r hr hc V _ _ _ _
  have htf_branch : IsElemRightTorsionFree (TauCeti.QuantumPlane.x c) V ∧
      IsElemRightTorsionFree (TauCeti.QuantumPlane.y c) V → Module.finrank k V = r := by
    rintro ⟨hxtf, hytf⟩
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue
      (qpRightActEnd k (TauCeti.QuantumPlane.y c) V)
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hlam
    have hv0 : v ≠ 0 := hv.2
    have hvy : MulOpposite.op (TauCeti.QuantumPlane.y c) • v = lam • v := by
      simpa using hv.apply_eq_smul
    have hlam0 : lam ≠ 0 := fun h0 ↦ hv0 <|
      isElemRightTorsionFree_iff.mp hytf v ⟨1, by rw [pow_one, hvy, h0, zero_smul]⟩
    have hvx_pow_ne : ∀ j : ℕ, MulOpposite.op (TauCeti.QuantumPlane.x c ^ j) • v ≠ 0 := fun j hj ↦
      hv0 (isElemRightTorsionFree_iff.mp hxtf v ⟨j, hj⟩)
    have hvy_pow : ∀ j : ℕ, MulOpposite.op (TauCeti.QuantumPlane.y c) •
        (MulOpposite.op (TauCeti.QuantumPlane.x c ^ j) • v) =
        (c ^ j * lam) • (MulOpposite.op (TauCeti.QuantumPlane.x c ^ j) • v) := fun j ↦ by
      rw [← mul_smul, ← MulOpposite.op_mul, qp_x_pow_mul_y, MulOpposite.op_smul,
        MulOpposite.op_mul, IsScalarTower.smul_assoc, mul_smul, hvy,
        qp_simple_right_smul_op_k, smul_smul]
    let basisVec : Fin r → V := fun j ↦ MulOpposite.op (TauCeti.QuantumPlane.x c ^ j.val) • v
    have hli : LinearIndependent k basisVec := by
      have hinj : Function.Injective (fun j : Fin r ↦ c ^ j.val * lam) := fun i j heq ↦ by
        have hpow := mul_right_cancel₀ hlam0 heq
        rcases le_total i.val j.val with hij | hji
        · have h1 : c ^ (j.val - i.val) = 1 := mul_left_cancel₀ (pow_ne_zero i.val hc₀)
            (by rw [← pow_add, Nat.add_sub_of_le hij, mul_one, hpow])
          have hdvd := (hc.pow_eq_one_iff_dvd _).mp h1
          exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega)
        · have h1 : c ^ (i.val - j.val) = 1 := mul_left_cancel₀ (pow_ne_zero j.val hc₀)
            (by rw [← pow_add, Nat.add_sub_of_le hji, mul_one, hpow.symm])
          have hdvd := (hc.pow_eq_one_iff_dvd _).mp h1
          exact Fin.ext (by have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega)
      exact Module.End.eigenvectors_linearIndependent'
        (qpRightActEnd k (TauCeti.QuantumPlane.y c) V)
        (fun j : Fin r ↦ c ^ j.val * lam) hinj basisVec fun j ↦
          Module.End.hasEigenvector_iff.mpr
            ⟨Module.End.mem_eigenspace_iff.mpr
              (by rw [qpRightActEnd_apply]; exact hvy_pow j.val),
              hvx_pow_ne j.val⟩
    have hxr_eig : ∃ α : k, ∀ w : V,
        MulOpposite.op (TauCeti.QuantumPlane.x c ^ r) • w = α • w := by
      obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue
        (qpRightActEnd k (TauCeti.QuantumPlane.x c ^ r) V)
      let K : Submodule (TauCeti.QuantumPlane c)ᵐᵒᵖ V :=
        { carrier := {w : V | MulOpposite.op (TauCeti.QuantumPlane.x c ^ r) • w = α • w}
          zero_mem' := by simp
          add_mem' := fun {w₁ w₂} hw₁ hw₂ ↦ by
            change MulOpposite.op _ • (w₁ + w₂) = α • (w₁ + w₂)
            rw [smul_add, hw₁, hw₂, smul_add]
          smul_mem' := fun u w hw ↦ by
            obtain ⟨u₀, rfl⟩ := MulOpposite.op_surjective u
            have hcomm : u₀ * TauCeti.QuantumPlane.x c ^ r =
                TauCeti.QuantumPlane.x c ^ r * u₀ :=
              Subalgebra.mem_center_iff.mp (qp_x_pow_mem_center hc.pow_eq_one) u₀
            change MulOpposite.op _ • (MulOpposite.op u₀ • w) = α • (MulOpposite.op u₀ • w)
            rw [← mul_smul, ← MulOpposite.op_mul, hcomm, MulOpposite.op_mul, mul_smul, hw,
              qp_simple_right_smul_op_k] }
      have hK_ne : K ≠ ⊥ := fun hbot ↦ by
        obtain ⟨w, hw⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hα
        have hwK : w ∈ K := by simpa [K] using hw.apply_eq_smul
        rw [hbot] at hwK; exact hw.2 hwK
      have hK_top : K = ⊤ := (eq_bot_or_eq_top K).resolve_left hK_ne
      exact ⟨α, fun w ↦ (hK_top ▸ Submodule.mem_top : w ∈ K)⟩
    obtain ⟨α, hxr_act⟩ := hxr_eig
    have hspan_top : Submodule.span k (Set.range basisVec) = ⊤ := by
      let W : Submodule (TauCeti.QuantumPlane c)ᵐᵒᵖ V :=
        { carrier := (Submodule.span k (Set.range basisVec) : Set V)
          zero_mem' := Submodule.zero_mem _
          add_mem' := fun ha hb ↦ Submodule.add_mem _ ha hb
          smul_mem' := fun u w hw ↦ by
            obtain ⟨u₀, rfl⟩ := MulOpposite.op_surjective u
            have hadj : u₀ ∈ Algebra.adjoin k
                ({TauCeti.QuantumPlane.x c, TauCeti.QuantumPlane.y c} : Set _) := by
              rw [quantumPlane_adjoin_eq_top]; trivial
            suffices hrec : ∀ z ∈ Algebra.adjoin k
                ({TauCeti.QuantumPlane.x c, TauCeti.QuantumPlane.y c} : Set _),
                ∀ w ∈ Submodule.span k (Set.range basisVec),
                  MulOpposite.op z • w ∈ Submodule.span k (Set.range basisVec) from
              hrec u₀ hadj w hw
            intro z hz
            induction hz using Algebra.adjoin_induction with
            | mem g hg =>
              intro w hw
              refine Submodule.span_induction (fun y ⟨j, hj⟩ ↦ ?_)
                (by rw [smul_zero]; exact Submodule.zero_mem _)
                (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ h₁ h₂)
                (fun s y _ hy ↦ by
                  rw [qp_simple_right_smul_op_k]; exact Submodule.smul_mem _ s hy) hw
              subst hj
              rcases hg with rfl | rfl
              · have hx_act : MulOpposite.op (TauCeti.QuantumPlane.x c) • basisVec j =
                    MulOpposite.op (TauCeti.QuantumPlane.x c ^ (j.val + 1)) • v := by
                  dsimp only [basisVec]
                  rw [← mul_smul, ← MulOpposite.op_mul, ← pow_succ]
                rw [hx_act]
                by_cases hlt : j.val + 1 < r
                · exact Submodule.subset_span ⟨⟨j.val + 1, hlt⟩, rfl⟩
                · have heq : j.val + 1 = r := by omega
                  rw [heq, hxr_act]
                  exact Submodule.smul_mem _ α (Submodule.subset_span ⟨⟨0, hr⟩, by simp [basisVec]⟩)
              · dsimp only [basisVec]; rw [hvy_pow]
                exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
            | algebraMap s =>
              intro w hw
              rw [← MulOpposite.algebraMap_apply, algebraMap_smul]
              exact Submodule.smul_mem _ s hw
            | add x y _ _ hx hy =>
              intro w hw
              rw [MulOpposite.op_add, add_smul]
              exact Submodule.add_mem _ (hx w hw) (hy w hw)
            | mul x y _ _ hx hy =>
              intro w hw
              rw [MulOpposite.op_mul, mul_smul]
              exact hy _ (hx w hw) }
      have hW_ne : W ≠ ⊥ := fun hbot ↦ hv0 <| by
        have h0 : basisVec ⟨0, hr⟩ ∈ W := Submodule.subset_span ⟨⟨0, hr⟩, rfl⟩
        rw [hbot] at h0; simpa [basisVec] using h0
      have hW_top : W = ⊤ := (eq_bot_or_eq_top W).resolve_left hW_ne
      exact eq_top_iff.mpr fun w _ ↦ by
        have hwW : w ∈ W := by rw [hW_top]; trivial
        exact hwW
    have hbasis := Module.Basis.mk hli hspan_top.ge
    rw [Module.finrank_eq_card_basis hbasis, Fintype.card_fin]
  rcases isSimpleModule_normal_dichotomy (M := V) (qp_isNormalElement_x hc₀) with
    ⟨hxt, _⟩ | ⟨hxtf, _⟩
  · refine ⟨ht_branch, htf_branch, Or.inl (ht_branch (Or.inl hxt))⟩
  · rcases isSimpleModule_normal_dichotomy (M := V) (qp_isNormalElement_y hc₀) with
      ⟨hyt, _⟩ | ⟨hytf, _⟩
    · exact ⟨ht_branch, htf_branch, Or.inl (ht_branch (Or.inr hyt))⟩
    · exact ⟨ht_branch, htf_branch, Or.inr (htf_branch ⟨hxtf, hytf⟩)⟩

end MinOhClassification

end Papers.arxiv_2402_03793

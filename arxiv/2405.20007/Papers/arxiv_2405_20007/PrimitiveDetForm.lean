module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshi Gupta, "On the restriction of
   some irreducible mod $p$ representations", arXiv:2405.20007,
   https://arxiv.org/abs/2405.20007. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20007.ModularGelfandDistinction

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.SymmetricPower.Basic
import TauCeti.RepresentationTheory.Intertwining

/-!
# Primitive Integral $\det^r$-Invariant Form and $(G_p, \det^{r+k})$-Distinction (Section 3.2)

This module constructs the primitive integral $\det^r$-invariant bilinear pairing
$B_{\mathbb{Z}}$ on $\mathrm{Homog}_r(\mathbb{Z}[X, Y])$, reduces it modulo $p$ to obtain a
nonzero $\det^{r+k}$-equivariant functional $V_r \otimes V_r(k) \to \det^{r+k}$ over every
characteristic-$p$ field, and thereby proves the Section 3.2 proposition (line 420) of Shubhanshi
Gupta, *"On the restriction of some irreducible mod $p$ representations"* (`arXiv:2405.20007`)
unconditionally without relying on the auxiliary $V_r(k)^* \cong V_r(-r-k)$ dualization step
(which requires $r < p$; see `DualCounterexample` for the $p = 3$, $r = 3$, $k = 0$
counterexample):

* `primitiveDetFormZ`, `primitiveDetFormZ_monomial`: the primitive integral form
  $B_{\mathbb{Z}}(X^{r-i}Y^i, X^{r-j}Y^j) = \delta_{i+j,r}(-1)^i \frac{M_r}{\binom{r}{i}}$
  with $M_r = \mathrm{lcm}_{0 \le i \le r} \binom{r}{i}$.
* `primitiveDetForm`, `primitiveDetForm_monomial`, `primitiveDetForm_ne_zero`: its base change
  $B_k$ to any commutative ring $k$, proved nonzero in characteristic $p$ for all $r \ge 0$.
* `isDistinguished_tprod_symDetRep_detPow`, `isDistinguished_piSymDetRepFinTwo_diag`: Proposition
  3.11 showing $V_{(r, r)}(k)$ is $(G_p, \det^{r+k})$-distinguished for all $r \ge 0$,
  $k \in \mathbb{Z}$, and every prime $p$.
-/

public section

namespace Papers.arxiv_2405_20007

open Matrix
open scoped MonoidAlgebra TensorProduct

section PrimitiveFormAndDistinction

/-- Common LCM $M_r = \mathrm{lcm}_{0 \le i \le r} \binom{r}{i}$ dividing $r!$. -/
@[expose]
def binomLcm (r : ℕ) : ℕ :=
  (Finset.range (r + 1)).lcm (r.choose)

private theorem binomLcm_pos (r : ℕ) : 0 < binomLcm r := by
  rw [binomLcm]
  refine Nat.pos_of_ne_zero fun h ↦ ?_
  rw [Finset.lcm_eq_zero_iff] at h
  obtain ⟨i, hi, hi0⟩ := h
  exact (Nat.choose_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).ne' hi0

private theorem choose_dvd_binomLcm {r i : ℕ} (hi : i ≤ r) : r.choose i ∣ binomLcm r :=
  Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

private theorem exists_not_dvd_binomLcm_div (r p : ℕ) (hp : p.Prime) :
    ∃ i : Fin (r + 1), ¬ p ∣ binomLcm r / r.choose i.1 := by
  by_contra hall
  push Not at hall
  have h0 : p ∣ binomLcm r := by
    have h := hall 0
    simpa only [Fin.val_zero, Nat.choose_zero_right, Nat.div_one] using h
  obtain ⟨m', hm'⟩ := h0
  have hm'_pos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with rfl | hpos
    · have hp0 := binomLcm_pos r; rw [hm', mul_zero] at hp0; exact (lt_irrefl 0 hp0).elim
    · exact hpos
  have hm'_lt : m' < binomLcm r := by rw [hm']; exact lt_mul_of_one_lt_left hm'_pos hp.one_lt
  have hdvd_all : ∀ i ∈ Finset.range (r + 1), r.choose i ∣ m' := fun i hi ↦ by
    have hir : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    obtain ⟨q, hq⟩ := hall ⟨i, Finset.mem_range.mp hi⟩
    have hmul : binomLcm r = r.choose i * (p * q) := by
      rw [← hq, Nat.mul_div_cancel' (choose_dvd_binomLcm hir)]
    exact ⟨q, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [← hm', hmul]; ring)⟩
  exact (not_le_of_gt hm'_lt) (Nat.le_of_dvd hm'_pos (Finset.lcm_dvd hdvd_all))

/-- Primitive integral coefficient $(-1)^i \frac{M_r}{\binom{r}{i}}$ on matching monomial pairs
$i + j = r$. -/
@[expose]
def primitiveDetCoeff (r : ℕ) (i j : Fin (r + 1)) : ℤ :=
  if i.1 + j.1 = r then (-1 : ℤ) ^ i.1 * ((binomLcm r / r.choose i.1 : ℕ) : ℤ) else 0

/-- The primitive integral $\det^r$-invariant bilinear pairing $B_{\mathbb{Z}}$ on
$\mathrm{Homog}_r(\mathbb{Z}[X, Y])$, defined on monomials $e_i = X^{r-i}Y^i$ by
$B_{\mathbb{Z}}(e_i, e_j) = \delta_{i+j, r} (-1)^i \frac{M_r}{\binom{r}{i}}$. -/
noncomputable def primitiveDetFormZ (r : ℕ) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r) →ₗ[ℤ]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r) →ₗ[ℤ] ℤ :=
  (polyMonomialBasis ℤ r).constr ℤ fun i ↦
    (polyMonomialBasis ℤ r).constr ℤ fun j ↦
      primitiveDetCoeff r i j

@[simp]
theorem primitiveDetFormZ_monomial (r : ℕ) (i j : Fin (r + 1)) :
    primitiveDetFormZ r (polyMonomial ℤ r i) (polyMonomial ℤ r j) =
      if i.1 + j.1 = r then (-1 : ℤ) ^ i.1 * ((binomLcm r / r.choose i.1 : ℕ) : ℤ) else 0 := by
  rw [primitiveDetFormZ, ← polyMonomialBasis_apply ℤ r i, ← polyMonomialBasis_apply ℤ r j,
    Module.Basis.constr_basis, Module.Basis.constr_basis, primitiveDetCoeff]

/-- Base-changed $\det^r$-invariant bilinear form $B_k$ on $\mathrm{Homog}_r(k[X, Y])$ for any
commutative ring $k$. -/
noncomputable def primitiveDetForm (k : Type*) [CommRing k] (r : ℕ) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) →ₗ[k]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r) →ₗ[k] k :=
  (polyMonomialBasis k r).constr k fun i ↦
    (polyMonomialBasis k r).constr k fun j ↦
      (primitiveDetCoeff r i j : k)

@[simp]
theorem primitiveDetForm_monomial (k : Type*) [CommRing k] (r : ℕ) (i j : Fin (r + 1)) :
    primitiveDetForm k r (polyMonomial k r i) (polyMonomial k r j) =
      ((if i.1 + j.1 = r then
        (-1 : ℤ) ^ i.1 * ((binomLcm r / r.choose i.1 : ℕ) : ℤ) else 0 : ℤ) : k) := by
  rw [primitiveDetForm, ← polyMonomialBasis_apply k r i, ← polyMonomialBasis_apply k r j,
    Module.Basis.constr_basis, Module.Basis.constr_basis, primitiveDetCoeff]

theorem primitiveDetForm_ne_zero (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p]
    (r : ℕ) :
    primitiveDetForm k r ≠ 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_not_dvd_binomLcm_div r p Fact.out
  intro hz
  have hval := congr_arg
    (fun B ↦ B (polyMonomial k r i₀) (polyMonomial k r ⟨r - i₀.1, by omega⟩)) hz
  simp only [LinearMap.zero_apply, primitiveDetForm_monomial,
    Nat.add_sub_cancel' (Nat.le_of_lt_succ i₀.2), ↓reduceIte, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast] at hval
  have hneg : (-1 : k) ^ i₀.1 ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hcast : ((binomLcm r / r.choose i₀.1 : ℕ) : k) ≠ 0 :=
    fun hc ↦ hi₀ ((CharP.cast_eq_zero_iff k p _).mp hc)
  exact (mul_ne_zero hneg hcast) hval

private def vecDet2 {R : Type*} [CommRing R] (u v : Fin 2 → R) : R := u 0 * v 1 - u 1 * v 0

private theorem vecDet2_matMulVec {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (u v : Fin 2 → R) : vecDet2 (M *ᵥ u) (M *ᵥ v) = M.det * vecDet2 u v := by
  simp only [vecDet2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem prod_vecDet2_update_right {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (u v : ι → (Fin 2 → R)) (σ : Equiv.Perm ι) (i : ι) (w : Fin 2 → R) :
    ∏ t ∈ Finset.univ.erase (σ.symm i), vecDet2 (u t) ((Function.update v i w) (σ t)) =
      ∏ t ∈ Finset.univ.erase (σ.symm i), vecDet2 (u t) (v (σ t)) :=
  Finset.prod_congr rfl fun _ ht ↦ by
    rw [Function.update_of_ne fun h ↦
      (Finset.ne_of_mem_erase ht) (σ.injective (h.trans (σ.apply_symm_apply i).symm))]

private theorem prod_vecDet2_update_left {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (u v : ι → (Fin 2 → R)) (σ : Equiv.Perm ι) (i : ι) (w : Fin 2 → R) :
    ∏ t ∈ Finset.univ.erase i, vecDet2 ((Function.update u i w) t) (v (σ t)) =
      ∏ t ∈ Finset.univ.erase i, vecDet2 (u t) (v (σ t)) :=
  Finset.prod_congr rfl fun _ ht ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]

private theorem prod_perm_split_right {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (u v : ι → (Fin 2 → R)) (σ : Equiv.Perm ι) (i : ι) (w : Fin 2 → R) :
    (∏ t : ι, vecDet2 (u t) ((Function.update v i w) (σ t))) =
      (∏ t ∈ Finset.univ.erase (σ.symm i), vecDet2 (u t) (v (σ t))) *
        vecDet2 (u (σ.symm i)) w := by
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ (σ.symm i)),
    prod_vecDet2_update_right, σ.apply_symm_apply i, Function.update_self]

private theorem prod_perm_split_left {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (u v : ι → (Fin 2 → R)) (σ : Equiv.Perm ι) (i : ι) (w : Fin 2 → R) :
    (∏ t : ι, vecDet2 ((Function.update u i w) t) (v (σ t))) =
      (∏ t ∈ Finset.univ.erase i, vecDet2 (u t) (v (σ t))) * vecDet2 w (v (σ i)) := by
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), prod_vecDet2_update_left,
    Function.update_self]

private noncomputable def symTensorDetMulti (R : Type*) [CommRing R] (r : ℕ) :
    (Fin r → (Fin 2 → R)) →ₘₗ[R] (Fin r → (Fin 2 → R)) →ₘₗ[R] R where
  toFun u :=
    { toFun := fun v ↦ ∑ σ : Equiv.Perm (Fin r), ∏ t : Fin r, vecDet2 (u t) (v (σ t))
      map_update_add' := fun v i x y ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [prod_perm_split_right u v σ i (x + y), prod_perm_split_right u v σ i x,
          prod_perm_split_right u v σ i y]
        dsimp only [vecDet2]; simp only [Pi.add_apply]; ring
      map_update_smul' := fun v i c x ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [prod_perm_split_right u v σ i (c • x), prod_perm_split_right u v σ i x]
        dsimp only [vecDet2]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_update_add' := fun u i x y ↦ by
    ext v; simp only [add_apply, MultilinearMap.coe_mk]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [prod_perm_split_left u v σ i (x + y), prod_perm_split_left u v σ i x,
      prod_perm_split_left u v σ i y]
    dsimp only [vecDet2]; simp only [Pi.add_apply]; ring
  map_update_smul' := fun u i c x ↦ by
    ext v; simp only [smul_apply, MultilinearMap.coe_mk, smul_eq_mul]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [prod_perm_split_left u v σ i (c • x), prod_perm_split_left u v σ i x]
    dsimp only [vecDet2]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private noncomputable def tensorDetPairing (R : Type*) [CommRing R] (r : ℕ) :
    (⨂[R] (_ : Fin r), Fin 2 → R) →ₗ[R] (⨂[R] (_ : Fin r), Fin 2 → R) →ₗ[R] R :=
  let liftM : (Fin r → (Fin 2 → R)) →ₘₗ[R] ((⨂[R] (_ : Fin r), Fin 2 → R) →ₗ[R] R) :=
    { toFun := fun u ↦ PiTensorProduct.lift (symTensorDetMulti R r u)
      map_update_add' := fun u i x y ↦ PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ by
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply,
          PiTensorProduct.lift.tprod]
        exact congr_arg (fun m ↦ m v) ((symTensorDetMulti R r).map_update_add' u i x y)
      map_update_smul' := fun u i c x ↦ PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ by
        simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply,
          PiTensorProduct.lift.tprod]
        exact congr_arg (fun m ↦ m v) ((symTensorDetMulti R r).map_update_smul' u i c x) }
  PiTensorProduct.lift liftM

private theorem tensorDetPairing_tprod (R : Type*) [CommRing R] (r : ℕ)
    (u v : Fin r → (Fin 2 → R)) :
    tensorDetPairing R r (⨂ₜ[R] i, u i) (⨂ₜ[R] i, v i) =
      ∑ σ : Equiv.Perm (Fin r), ∏ t : Fin r, vecDet2 (u t) (v (σ t)) := by
  dsimp only [tensorDetPairing]
  rw [PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, PiTensorProduct.lift.tprod]; rfl

private theorem tensorDetPairing_perm_left (R : Type*) [CommRing R] (r : ℕ)
    (e : Equiv.Perm (Fin r)) (u v : Fin r → (Fin 2 → R)) :
    tensorDetPairing R r (⨂ₜ[R] i, u (e i)) (⨂ₜ[R] i, v i) =
      tensorDetPairing R r (⨂ₜ[R] i, u i) (⨂ₜ[R] i, v i) := by
  simp only [tensorDetPairing_tprod]
  refine Fintype.sum_bijective (fun σ ↦ σ * e⁻¹) (Group.mulRight_bijective e⁻¹) _ _ fun σ ↦ ?_
  exact Fintype.prod_equiv e _ _ fun t ↦ by simp

private theorem tensorDetPairing_perm_right (R : Type*) [CommRing R] (r : ℕ)
    (e : Equiv.Perm (Fin r)) (u v : Fin r → (Fin 2 → R)) :
    tensorDetPairing R r (⨂ₜ[R] i, u i) (⨂ₜ[R] i, v (e i)) =
      tensorDetPairing R r (⨂ₜ[R] i, u i) (⨂ₜ[R] i, v i) := by
  simp only [tensorDetPairing_tprod]
  refine Fintype.sum_bijective (fun σ ↦ e * σ) (Group.mulLeft_bijective e) _ _ fun σ ↦ ?_
  simp [Equiv.Perm.mul_apply]

private theorem tensorDetPairing_rel_left (r : ℕ) :
    addConGen (SymmetricPower.Rel ℤ (Fin r) (Fin 2 → ℤ)) ≤
      AddCon.ker (tensorDetPairing ℤ r).toAddMonoidHom :=
  AddCon.addConGen_le.2 fun _ _ h ↦ by
    cases h with
    | perm e f =>
      refine (AddCon.ker_rel _).2 (PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ ?_)
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.compMultilinearMap_apply]
      exact (tensorDetPairing_perm_left ℤ r e f v).symm

private theorem tensorDetPairing_rel_right (r : ℕ) (x : ⨂[ℤ] (_ : Fin r), Fin 2 → ℤ) :
    addConGen (SymmetricPower.Rel ℤ (Fin r) (Fin 2 → ℤ)) ≤
      AddCon.ker (tensorDetPairing ℤ r x).toAddMonoidHom :=
  AddCon.addConGen_le.2 fun _ _ h ↦ by
    cases h with
    | perm e f =>
      refine (AddCon.ker_rel _).2 ?_
      change tensorDetPairing ℤ r x (⨂ₜ[ℤ] i, f i) = tensorDetPairing ℤ r x (⨂ₜ[ℤ] i, f (e i))
      induction x using PiTensorProduct.induction_on with
      | smul_tprod c u =>
        simp only [map_smul, LinearMap.smul_apply]
        congr 1; exact (tensorDetPairing_perm_right ℤ r e u f).symm
      | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

private noncomputable def symPowerDetFormZ (r : ℕ) :
    Sym[ℤ]^r (Fin 2 → ℤ) →ₗ[ℤ] Sym[ℤ]^r (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  let toSymRight (x : ⨂[ℤ] (_ : Fin r), Fin 2 → ℤ) : Sym[ℤ]^r (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := (addConGen (SymmetricPower.Rel ℤ (Fin r) (Fin 2 → ℤ))).lift
        (tensorDetPairing ℤ r x).toAddMonoidHom (tensorDetPairing_rel_right r x)
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun c y ↦ AddCon.induction_on y fun z ↦ by
        change tensorDetPairing ℤ r x (c • z) = c • tensorDetPairing ℤ r x z; rw [map_smul] }
  let leftAdd : (⨂[ℤ] (_ : Fin r), Fin 2 → ℤ) →+ (Sym[ℤ]^r (Fin 2 → ℤ) →ₗ[ℤ] ℤ) :=
    { toFun := fun z ↦ toSymRight z
      map_zero' := SymmetricPower.ext fun v ↦ by
        change tensorDetPairing ℤ r 0 (⨂ₜ[ℤ] i, v i) = 0; simp
      map_add' := fun a b ↦ SymmetricPower.ext fun v ↦ by
        change tensorDetPairing ℤ r (a + b) (⨂ₜ[ℤ] i, v i) =
          tensorDetPairing ℤ r a (⨂ₜ[ℤ] i, v i) + tensorDetPairing ℤ r b (⨂ₜ[ℤ] i, v i); simp }
  have hrel : addConGen (SymmetricPower.Rel ℤ (Fin r) (Fin 2 → ℤ)) ≤ AddCon.ker leftAdd :=
    fun _ _ hab ↦ (AddCon.ker_rel _).2 <| SymmetricPower.ext fun v ↦
      LinearMap.congr_fun ((AddCon.ker_rel _).1 (tensorDetPairing_rel_left r hab)) (⨂ₜ[ℤ] i, v i)
  { toFun := (addConGen _).lift leftAdd hrel
    map_add' := fun a b ↦ map_add _ a b
    map_smul' := fun c x ↦ AddCon.induction_on x fun z ↦ SymmetricPower.ext fun v ↦ by
      change tensorDetPairing ℤ r (c • z) (⨂ₜ[ℤ] i, v i) =
        c • tensorDetPairing ℤ r z (⨂ₜ[ℤ] i, v i)
      rw [map_smul, LinearMap.smul_apply] }

private theorem symPowerDetFormZ_tprod (r : ℕ) (u v : Fin r → (Fin 2 → ℤ)) :
    symPowerDetFormZ r (⨂ₛ[ℤ] i, u i) (⨂ₛ[ℤ] i, v i) =
      ∑ σ : Equiv.Perm (Fin r), ∏ t : Fin r, vecDet2 (u t) (v (σ t)) :=
  tensorDetPairing_tprod ℤ r u v

private theorem symPowerDetFormZ_map (r : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (x y : Sym[ℤ]^r(Fin 2 → ℤ)) :
    symPowerDetFormZ r (SymmetricPower.map M.mulVecLin x) (SymmetricPower.map M.mulVecLin y) =
      M.det ^ r * symPowerDetFormZ r x y := by
  let T : Sym[ℤ]^r(Fin 2 → ℤ) →ₗ[ℤ] Sym[ℤ]^r(Fin 2 → ℤ) := SymmetricPower.map M.mulVecLin
  have hbase : ∀ (u v : Fin r → (Fin 2 → ℤ)),
      symPowerDetFormZ r (T (⨂ₛ[ℤ] i, u i)) (T (⨂ₛ[ℤ] i, v i)) =
        M.det ^ r * symPowerDetFormZ r (⨂ₛ[ℤ] i, u i) (⨂ₛ[ℤ] i, v i) := fun u v ↦ by
    change symPowerDetFormZ r (SymmetricPower.map M.mulVecLin (⨂ₛ[ℤ] i, u i))
        (SymmetricPower.map M.mulVecLin (⨂ₛ[ℤ] i, v i)) =
      M.det ^ r * symPowerDetFormZ r (⨂ₛ[ℤ] i, u i) (⨂ₛ[ℤ] i, v i)
    rw [SymmetricPower.map_tprod, SymmetricPower.map_tprod, symPowerDetFormZ_tprod,
      symPowerDetFormZ_tprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hprod : (∏ t : Fin r, vecDet2 (M.mulVecLin (u t)) (M.mulVecLin (v (σ t)))) =
        ∏ t : Fin r, (M.det * vecDet2 (u t) (v (σ t))) :=
      Finset.prod_congr rfl fun t _ ↦ by
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, vecDet2_matMulVec]
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hLeft (U : Sym[ℤ]^r(Fin 2 → ℤ)) (v : Fin r → (Fin 2 → ℤ)) :
      symPowerDetFormZ r (T U) (T (⨂ₛ[ℤ] i, v i)) =
        M.det ^ r * symPowerDetFormZ r U (⨂ₛ[ℤ] i, v i) := by
    let F1 : Sym[ℤ]^r(Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
      { toFun := fun z ↦ symPowerDetFormZ r (T z) (T (⨂ₛ[ℤ] i, v i))
        map_add' := fun a b ↦ by rw [map_add, map_add, LinearMap.add_apply]
        map_smul' := fun c a ↦ by rw [map_smul, map_smul, LinearMap.smul_apply]; rfl }
    let F2 : Sym[ℤ]^r(Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
      { toFun := fun z ↦ M.det ^ r * symPowerDetFormZ r z (⨂ₛ[ℤ] i, v i)
        map_add' := fun a b ↦ by rw [map_add, LinearMap.add_apply, mul_add]
        map_smul' := fun c a ↦ by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]; rfl }
    exact LinearMap.congr_fun (SymmetricPower.ext fun u ↦ hbase u v : F1 = F2) U
  let G1 : Sym[ℤ]^r(Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun z ↦ symPowerDetFormZ r (T x) (T z)
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_smul' := fun c a ↦ by rw [map_smul, map_smul]; rfl }
  let G2 : Sym[ℤ]^r(Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun z ↦ M.det ^ r * symPowerDetFormZ r x z
      map_add' := fun a b ↦ by rw [map_add, mul_add]
      map_smul' := fun c a ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]; rfl }
  exact LinearMap.congr_fun (SymmetricPower.ext fun v ↦ hLeft x v : G1 = G2) y

private noncomputable def basisVecMonomial (R : Type*) [CommRing R] (r : ℕ) (i : Fin (r + 1)) :
    Fin r → (Fin 2 → R) :=
  fun t ↦ Pi.basisFun R (Fin 2) (if t.1 < r - i.1 then 0 else 1)

private theorem card_fin_lt (r k : ℕ) (hk : k ≤ r) : Fintype.card {t : Fin r // t.1 < k} = k := by
  let e : {t : Fin r // t.1 < k} ≃ Fin k :=
    { toFun := fun t ↦ ⟨t.1.1, t.2⟩, invFun := fun m ↦ ⟨⟨m.1, by omega⟩, m.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

private theorem card_fin_not_lt (r k : ℕ) (hk : k ≤ r) :
    Fintype.card {t : Fin r // ¬ t.1 < k} = r - k := by
  let e : {t : Fin r // ¬ t.1 < k} ≃ Fin (r - k) :=
    { toFun := fun t ↦ ⟨t.1.1 - k, by omega⟩,
      invFun := fun m ↦ ⟨⟨m.1 + k, by omega⟩, by dsimp; omega⟩
      left_inv := fun t ↦ Subtype.ext (Fin.ext (by dsimp; omega))
      right_inv := fun m ↦ Fin.ext (by dsimp; omega) }
  rw [Fintype.card_congr e, Fintype.card_fin]

private theorem symPowerEquivHomogPoly_basisVecMonomial (r : ℕ) (i : Fin (r + 1)) :
    symPowerEquivHomogPoly ℤ r (⨂ₛ[ℤ] t, basisVecMonomial ℤ r i t) = polyMonomial ℤ r i := by
  apply Subtype.ext
  rw [coe_symPowerEquivHomogPoly_tprod, coe_polyMonomial]
  have hterm : ∀ t : Fin r,
      (∑ j : Fin 2, basisVecMonomial ℤ r i t j • MvPolynomial.X j) =
        if t.1 < r - i.1 then MvPolynomial.X 0 else MvPolynomial.X 1 := fun t ↦ by
    dsimp only [basisVecMonomial]
    by_cases ht : t.1 < r - i.1
    · rw [ite_eq_left ht, ite_eq_left ht, Fin.sum_univ_two, Pi.basisFun_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne (by decide)]
      change ((1 : ℤ) • (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)) +
        ((0 : ℤ) • (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)) = MvPolynomial.X 0
      simp only [Algebra.smul_def, map_one, map_zero, one_mul, zero_mul, add_zero]
    · rw [ite_eq_right ht, ite_eq_right ht, Fin.sum_univ_two, Pi.basisFun_apply,
        Pi.single_eq_of_ne (by decide), Pi.single_eq_same]
      change ((0 : ℤ) • (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ)) +
        ((1 : ℤ) • (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)) = MvPolynomial.X 1
      simp only [Algebra.smul_def, map_zero, map_one, zero_mul, one_mul, zero_add]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ← Fintype.card_subtype,
    ← Fintype.card_subtype, card_fin_lt r (r - i.1) (Nat.sub_le _ _),
    card_fin_not_lt r (r - i.1) (Nat.sub_le _ _)]
  have hsub : r - (r - i.1) = i.1 := by omega
  rw [hsub]

private theorem vecDet2_basisFun (a b : Fin 2) :
    vecDet2 (Pi.basisFun ℤ (Fin 2) a) (Pi.basisFun ℤ (Fin 2) b) =
      if a = b then 0 else if a = 0 then 1 else -1 := by
  fin_cases a <;> fin_cases b <;> simp [vecDet2, Pi.basisFun_apply]

private theorem symPowerDetFormZ_basisVecMonomial (r : ℕ) (i j : Fin (r + 1)) :
    symPowerDetFormZ r (⨂ₛ[ℤ] t, basisVecMonomial ℤ r i t)
        (⨂ₛ[ℤ] t, basisVecMonomial ℤ r j t) =
      if i.1 + j.1 = r then (-1 : ℤ) ^ i.1 * ((i.1.factorial * (r - i.1).factorial : ℕ) : ℤ)
      else 0 := by
  rw [symPowerDetFormZ_tprod]
  let P := fun t : Fin r ↦ t.1 < r - i.1
  let Q := fun t : Fin r ↦ ¬ t.1 < r - j.1
  have hcardP : Fintype.card {t : Fin r // P t} = r - i.1 :=
    card_fin_lt r (r - i.1) (Nat.sub_le _ _)
  have hcardPc : Fintype.card {t : Fin r // ¬ P t} = i.1 := by
    rw [card_fin_not_lt r (r - i.1) (Nat.sub_le _ _)]; omega
  have hcardQ : Fintype.card {t : Fin r // Q t} = j.1 := by
    rw [card_fin_not_lt r (r - j.1) (Nat.sub_le _ _)]; omega
  have hcardQc : Fintype.card {t : Fin r // ¬ Q t} = r - j.1 :=
    (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ not_not)).trans
      (card_fin_lt r (r - j.1) (Nat.sub_le _ _))
  have hprod : ∀ σ : Equiv.Perm (Fin r),
      (∏ t : Fin r, vecDet2 (basisVecMonomial ℤ r i t) (basisVecMonomial ℤ r j (σ t))) =
        if ∀ t : Fin r, P t ↔ Q (σ t) then (-1 : ℤ) ^ i.1 else 0 := fun σ ↦ by
    by_cases hσ : ∀ t : Fin r, P t ↔ Q (σ t)
    · rw [ite_eq_left hσ]
      have hterm : ∀ t : Fin r,
          vecDet2 (basisVecMonomial ℤ r i t) (basisVecMonomial ℤ r j (σ t)) =
            if P t then 1 else -1 := fun t ↦ by
        dsimp only [basisVecMonomial]
        by_cases ht : P t
        · have hfalse : ¬ (σ t).1 < r - j.1 := (hσ t).mp ht
          have ht' : t.1 < r - i.1 := ht
          rw [ite_eq_left ht', ite_eq_right hfalse, ite_eq_left ht, vecDet2_basisFun]; simp
        · have htrue : (σ t).1 < r - j.1 := not_not.mp (mt (hσ t).mpr ht)
          have ht' : ¬ t.1 < r - i.1 := ht
          rw [ite_eq_right ht', ite_eq_left htrue, ite_eq_right ht, vecDet2_basisFun]; simp
      simp_rw [hterm]
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
        ← Fintype.card_subtype, hcardPc]
    · rw [ite_eq_right hσ]
      push Not at hσ
      obtain ⟨t₀, ht₀⟩ := hσ
      refine Finset.prod_eq_zero (Finset.mem_univ t₀) ?_
      dsimp only [basisVecMonomial]
      rcases ht₀ with ⟨hp, hnq⟩ | ⟨hnp, hq⟩
      · have htrue : (σ t₀).1 < r - j.1 := not_not.mp hnq
        have hp' : t₀.1 < r - i.1 := hp
        rw [ite_eq_left hp', ite_eq_left htrue, vecDet2_basisFun]; simp
      · have hfalse : ¬ (σ t₀).1 < r - j.1 := hq
        have hnp' : ¬ t₀.1 < r - i.1 := hnp
        rw [ite_eq_right hnp', ite_eq_right hfalse, vecDet2_basisFun]; simp
  simp_rw [hprod]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  by_cases hij : i.1 + j.1 = r
  · rw [ite_eq_left hij]
    have e1 : {t : Fin r // P t} ≃ {t : Fin r // Q t} :=
      Fintype.equivOfCardEq (by rw [hcardP, hcardQ]; omega)
    have e2 : {t : Fin r // ¬ P t} ≃ {t : Fin r // ¬ Q t} :=
      Fintype.equivOfCardEq (by rw [hcardPc, hcardQc]; omega)
    let bij : {σ : Equiv.Perm (Fin r) // ∀ t, P t ↔ Q (σ t)} ≃
        ({t : Fin r // P t} ≃ {t : Fin r // Q t}) × ({t : Fin r // ¬ P t} ≃ {t : Fin r // ¬ Q t}) :=
      { toFun := fun ⟨σ, hσ⟩ ↦
          ( { toFun := fun t ↦ ⟨σ t.1, (hσ t.1).mp t.2⟩
              invFun := fun s ↦ ⟨σ.symm s.1, (hσ (σ.symm s.1)).mpr (by simpa using s.2)⟩
              left_inv := fun t ↦ Subtype.ext (σ.symm_apply_apply t.1)
              right_inv := fun s ↦ Subtype.ext (σ.apply_symm_apply s.1) },
            { toFun := fun t ↦ ⟨σ t.1, mt (hσ t.1).mpr t.2⟩
              invFun := fun s ↦ ⟨σ.symm s.1, mt (hσ (σ.symm s.1)).mp (by simpa using s.2)⟩
              left_inv := fun t ↦ Subtype.ext (σ.symm_apply_apply t.1)
              right_inv := fun s ↦ Subtype.ext (σ.apply_symm_apply s.1) } )
        invFun := fun ⟨f, g⟩ ↦
          ⟨ { toFun := fun t ↦ if ht : P t then (f ⟨t, ht⟩).1 else (g ⟨t, ht⟩).1
              invFun := fun s ↦ if hs : Q s then (f.symm ⟨s, hs⟩).1 else (g.symm ⟨s, hs⟩).1
              left_inv := fun t ↦ by by_cases ht : P t <;> simp [ht, (f ⟨t, _⟩).2, (g ⟨t, _⟩).2]
              right_inv := fun s ↦ by
                by_cases hs : Q s <;> simp [hs, (f.symm ⟨s, _⟩).2, (g.symm ⟨s, _⟩).2] },
            fun t ↦ by
              by_cases ht : P t
              · simp only [ht, Equiv.coe_fn_mk, ↓reduceDIte, true_iff]; exact (f ⟨t, ht⟩).2
              · simp only [ht, Equiv.coe_fn_mk, ↓reduceDIte, false_iff]; exact (g ⟨t, ht⟩).2 ⟩
        left_inv := fun ⟨σ, _⟩ ↦ Subtype.ext <| Equiv.ext fun t ↦ by by_cases ht : P t <;> simp
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext
          (Equiv.ext fun t ↦ Subtype.ext <| by simp [t.2])
          (Equiv.ext fun t ↦ Subtype.ext <| by simp [t.2]) }
    have hcard_sol : (Finset.univ.filter fun σ : Equiv.Perm (Fin r) ↦ ∀ t, P t ↔ Q (σ t)).card =
        i.1.factorial * (r - i.1).factorial := by
      rw [← Fintype.card_subtype, Fintype.card_congr bij, Fintype.card_prod,
        Fintype.card_equiv e1, Fintype.card_equiv e2, hcardP, hcardPc, Nat.mul_comm]
    rw [hcard_sol, nsmul_eq_mul, mul_comm]
  · rw [ite_eq_right hij]
    have hempty : (Finset.univ.filter fun σ : Equiv.Perm (Fin r) ↦ ∀ t, P t ↔ Q (σ t)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro σ _ hσ
      have heq := Fintype.card_congr
        { toFun := fun t : {t : Fin r // P t} ↦ ⟨σ t.1, (hσ t.1).mp t.2⟩
          invFun := fun s : {t : Fin r // Q t} ↦
            ⟨σ.symm s.1, (hσ (σ.symm s.1)).mpr (by simpa using s.2)⟩
          left_inv := fun t ↦ Subtype.ext (σ.symm_apply_apply t.1)
          right_inv := fun s ↦ Subtype.ext (σ.apply_symm_apply s.1) }
      rw [hcardP, hcardQ] at heq; omega
    rw [hempty, Finset.card_empty, zero_smul]

private noncomputable def polyActionMatAlgHom (R : Type*) [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval fun i ↦ ∑ j : Fin 2, M j i • MvPolynomial.X j

private theorem polyActionMatAlgHom_isHomogeneous (R : Type*) [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) {r : ℕ} {P : MvPolynomial (Fin 2) R}
    (hP : P.IsHomogeneous r) : (polyActionMatAlgHom R M P).IsHomogeneous r := by
  have hg : ∀ i : Fin 2,
      (∑ j : Fin 2, M j i • (MvPolynomial.X j : MvPolynomial (Fin 2) R)).IsHomogeneous 1 :=
    fun i ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
      rw [Algebra.smul_def]
      exact MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.isHomogeneous_X R j) _
  simpa only [polyActionMatAlgHom, one_mul] using MvPolynomial.IsHomogeneous.aeval hP _ hg

private noncomputable def polyHomogMatMap (R : Type*) [CommRing R] (r : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) R r) →ₗ[R]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) R r) where
  toFun P := ⟨polyActionMatAlgHom R M P.1, (MvPolynomial.mem_homogeneousSubmodule r _).mpr
    (polyActionMatAlgHom_isHomogeneous R M ((MvPolynomial.mem_homogeneousSubmodule r P.1).mp P.2))⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private theorem polyHomogMatMap_coe_GL (k : Type*) [CommRing k] (r : ℕ) (g : GL (Fin 2) k)
    (P : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) :
    polyHomogMatMap k r (g : Matrix (Fin 2) (Fin 2) k) P = polySymDetRep k r 0 g P := by
  apply Subtype.ext
  rw [coe_polySymDetRep_apply, detPowChar_zero, MonoidHom.one_apply, Units.val_one, one_smul]
  change polyActionMatAlgHom k (g : Matrix (Fin 2) (Fin 2) k) P.1 = polyActionAlgHom k g P.1
  have heq : polyActionMatAlgHom k (g : Matrix (Fin 2) (Fin 2) k) = polyActionAlgHom k g :=
    MvPolynomial.algHom_ext fun i ↦ by simp [polyActionMatAlgHom, polyActionAlgHom_X]
  rw [heq]

private theorem polyHomogMatMap_comp_symPowerEquiv (r : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    polyHomogMatMap ℤ r M ∘ₗ (symPowerEquivHomogPoly ℤ r).toLinearMap =
      (symPowerEquivHomogPoly ℤ r).toLinearMap ∘ₗ SymmetricPower.map M.mulVecLin := by
  refine SymmetricPower.ext fun v ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, polyHomogMatMap, LinearMap.coe_mk,
    AddHom.coe_mk, SymmetricPower.map_tprod, Matrix.mulVecLin_apply]
  rw [coe_symPowerEquivHomogPoly_tprod, coe_symPowerEquivHomogPoly_tprod, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [polyActionMatAlgHom, map_sum, map_smul, MvPolynomial.aeval_X,
    Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm (v i l)]

private theorem symPowerDetFormZ_eq_scale_primitiveDetFormZ (r : ℕ) (x y : Sym[ℤ]^r(Fin 2 → ℤ)) :
    (binomLcm r : ℤ) * symPowerDetFormZ r x y =
      (r.factorial : ℤ) *
        primitiveDetFormZ r (symPowerEquivHomogPoly ℤ r x) (symPowerEquivHomogPoly ℤ r y) := by
  let L := (binomLcm r : ℤ) • symPowerDetFormZ r
  let R' := (r.factorial : ℤ) • (primitiveDetFormZ r).compl₁₂
    (symPowerEquivHomogPoly ℤ r).toLinearMap (symPowerEquivHomogPoly ℤ r).toLinearMap
  have hLR : L = R' := by
    let b := Module.Basis.map (polyMonomialBasis ℤ r) (symPowerEquivHomogPoly ℤ r).symm
    refine b.ext fun i ↦ b.ext fun j ↦ ?_
    have hbi : b i = ⨂ₛ[ℤ] t, basisVecMonomial ℤ r i t := by
      rw [Module.Basis.map_apply, polyMonomialBasis_apply,
        ← symPowerEquivHomogPoly_basisVecMonomial r i, LinearEquiv.symm_apply_apply]
    have hbj : b j = ⨂ₛ[ℤ] t, basisVecMonomial ℤ r j t := by
      rw [Module.Basis.map_apply, polyMonomialBasis_apply,
        ← symPowerEquivHomogPoly_basisVecMonomial r j, LinearEquiv.symm_apply_apply]
    change (binomLcm r : ℤ) * symPowerDetFormZ r (b i) (b j) =
      (r.factorial : ℤ) * primitiveDetFormZ r (symPowerEquivHomogPoly ℤ r (b i))
        (symPowerEquivHomogPoly ℤ r (b j))
    rw [hbi, hbj, symPowerDetFormZ_basisVecMonomial, symPowerEquivHomogPoly_basisVecMonomial,
      symPowerEquivHomogPoly_basisVecMonomial, primitiveDetFormZ_monomial]
    by_cases hij : i.1 + j.1 = r
    · rw [ite_eq_left hij, ite_eq_left hij]
      have hir : i.1 ≤ r := Nat.le_of_lt_succ i.2
      have hdivZ : (r.choose i.1 : ℤ) * ((binomLcm r / r.choose i.1 : ℕ) : ℤ) = (binomLcm r : ℤ) :=
        by exact_mod_cast Nat.mul_div_cancel' (choose_dvd_binomLcm hir)
      have hfacZ : ((r.choose i.1 : ℤ) * (i.1.factorial : ℤ)) * ((r - i.1).factorial : ℤ) =
          (r.factorial : ℤ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
      calc (binomLcm r : ℤ) * ((-1 : ℤ) ^ i.1 * ((i.1.factorial : ℤ) * (r - i.1).factorial))
          = (-1 : ℤ) ^ i.1 * ((binomLcm r : ℤ) * ((i.1.factorial : ℤ) * (r - i.1).factorial)) :=
            by ring
        _ = (-1 : ℤ) ^ i.1 * (((r.choose i.1 : ℤ) * ((binomLcm r / r.choose i.1 : ℕ) : ℤ)) *
              ((i.1.factorial : ℤ) * (r - i.1).factorial)) := by rw [← hdivZ]
        _ = (r.factorial : ℤ) * ((-1 : ℤ) ^ i.1 * ((binomLcm r / r.choose i.1 : ℕ) : ℤ)) := by
            rw [← hfacZ]; ring
    · rw [ite_eq_right hij, ite_eq_right hij, mul_zero, mul_zero]
  exact LinearMap.congr_fun (LinearMap.congr_fun hLR x) y

private theorem primitiveDetFormZ_polyHomogMatMap (r : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (P Q : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r)) :
    primitiveDetFormZ r (polyHomogMatMap ℤ r M P) (polyHomogMatMap ℤ r M Q) =
      M.det ^ r * primitiveDetFormZ r P Q := by
  let x := (symPowerEquivHomogPoly ℤ r).symm P
  let y := (symPowerEquivHomogPoly ℤ r).symm Q
  have hP : P = symPowerEquivHomogPoly ℤ r x :=
    ((symPowerEquivHomogPoly ℤ r).apply_symm_apply P).symm
  have hQ : Q = symPowerEquivHomogPoly ℤ r y :=
    ((symPowerEquivHomogPoly ℤ r).apply_symm_apply Q).symm
  have hxMap : polyHomogMatMap ℤ r M P =
      symPowerEquivHomogPoly ℤ r (SymmetricPower.map M.mulVecLin x) := by
    rw [hP]; exact LinearMap.congr_fun (polyHomogMatMap_comp_symPowerEquiv r M) x
  have hyMap : polyHomogMatMap ℤ r M Q =
      symPowerEquivHomogPoly ℤ r (SymmetricPower.map M.mulVecLin y) := by
    rw [hQ]; exact LinearMap.congr_fun (polyHomogMatMap_comp_symPowerEquiv r M) y
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero r))
  rw [hxMap, hyMap, ← symPowerDetFormZ_eq_scale_primitiveDetFormZ, symPowerDetFormZ_map]
  calc (binomLcm r : ℤ) * (M.det ^ r * symPowerDetFormZ r x y)
      = M.det ^ r * ((binomLcm r : ℤ) * symPowerDetFormZ r x y) := by ring
    _ = M.det ^ r * ((r.factorial : ℤ) * primitiveDetFormZ r P Q) := by
        rw [symPowerDetFormZ_eq_scale_primitiveDetFormZ, hP, hQ]
    _ = (r.factorial : ℤ) * (M.det ^ r * primitiveDetFormZ r P Q) := by ring

private noncomputable def mapHomogPoly (R : Type*) [CommRing R] (r : ℕ)
    (P : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r)) :
    ↥(MvPolynomial.homogeneousSubmodule (Fin 2) R r) :=
  ⟨MvPolynomial.map (Int.castRingHom R) P.1, (MvPolynomial.mem_homogeneousSubmodule r _).mpr
    (((MvPolynomial.mem_homogeneousSubmodule r P.1).mp P.2).map (Int.castRingHom R))⟩

private theorem mapHomogPoly_add (R : Type*) [CommRing R] (r : ℕ)
    (P Q : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r)) :
    mapHomogPoly R r (P + Q) = mapHomogPoly R r P + mapHomogPoly R r Q := Subtype.ext (map_add ..)

private theorem mapHomogPoly_smul (R : Type*) [CommRing R] (r : ℕ) (c : ℤ)
    (P : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r)) :
    mapHomogPoly R r (c • P) = c • mapHomogPoly R r P := by
  apply Subtype.ext
  change MvPolynomial.map (Int.castRingHom R) (c • P.1) =
    c • MvPolynomial.map (Int.castRingHom R) P.1
  rw [zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]

private theorem mapHomogPoly_polyMonomial (R : Type*) [CommRing R] (r : ℕ) (i : Fin (r + 1)) :
    mapHomogPoly R r (polyMonomial ℤ r i) = polyMonomial R r i :=
  Subtype.ext (by simp [mapHomogPoly, coe_polyMonomial])

private theorem mapHomogPoly_polyHomogMatMap (R : Type*) [CommRing R] (r : ℕ)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (P : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r)) :
    mapHomogPoly R r (polyHomogMatMap ℤ r M P) =
      polyHomogMatMap R r ((Int.castRingHom R).mapMatrix M) (mapHomogPoly R r P) := by
  apply Subtype.ext
  change MvPolynomial.map (Int.castRingHom R) (polyActionMatAlgHom ℤ M P.1) =
    polyActionMatAlgHom R ((Int.castRingHom R).mapMatrix M)
      (MvPolynomial.map (Int.castRingHom R) P.1)
  induction P.1 using MvPolynomial.induction_on with
  | C a => simp only [polyActionMatAlgHom, eq_intCast, map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, hp]; congr 1
    simp only [polyActionMatAlgHom, MvPolynomial.aeval_X, map_sum,
      Algebra.smul_def, map_mul, MvPolynomial.map_X, map_intCast, eq_intCast]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, map_intCast]

private theorem primitiveDetForm_mapHomogPoly (R : Type*) [CommRing R] (r : ℕ)
    (P Q : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r)) :
    primitiveDetForm R r (mapHomogPoly R r P) (mapHomogPoly R r Q) =
      Int.castRingHom R (primitiveDetFormZ r P Q) := by
  let L : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r) →ₗ[ℤ]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r) →ₗ[ℤ] R :=
    { toFun := fun X ↦
        { toFun := fun Y ↦ primitiveDetForm R r (mapHomogPoly R r X) (mapHomogPoly R r Y)
          map_add' := fun _ _ ↦ by rw [mapHomogPoly_add, map_add]
          map_smul' := fun _ _ ↦ by
            rw [mapHomogPoly_smul, map_zsmul, RingHom.id_apply, zsmul_eq_mul] }
      map_add' := fun _ _ ↦ by ext; rw [mapHomogPoly_add, map_add]; rfl
      map_smul' := fun _ _ ↦ by ext; simp [mapHomogPoly_smul, map_zsmul, zsmul_eq_mul] }
  let R' : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r) →ₗ[ℤ]
      ↥(MvPolynomial.homogeneousSubmodule (Fin 2) ℤ r) →ₗ[ℤ] R :=
    { toFun := fun X ↦
        { toFun := fun Y ↦ (primitiveDetFormZ r X Y : R)
          map_add' := fun _ _ ↦ by rw [map_add, Int.cast_add]
          map_smul' := fun _ _ ↦ by
            rw [map_smul, smul_eq_mul, Int.cast_mul, RingHom.id_apply, zsmul_eq_mul] }
      map_add' := fun _ _ ↦ by ext; simp [map_add, Int.cast_add]
      map_smul' := fun _ _ ↦ by ext; simp [map_smul, zsmul_eq_mul] }
  have hLR : L = R' :=
    (polyMonomialBasis ℤ r).ext fun i ↦ (polyMonomialBasis ℤ r).ext fun j ↦ by
      simp only [L, R', LinearMap.coe_mk, AddHom.coe_mk, polyMonomialBasis_apply,
        mapHomogPoly_polyMonomial, primitiveDetForm_monomial, primitiveDetFormZ_monomial]
  exact LinearMap.congr_fun (LinearMap.congr_fun hLR P) Q

private theorem primitiveDetForm_resGL_base (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [Algebra (ZMod p) k] (r : ℕ) (g : GL (Fin 2) (ZMod p)) (i j : Fin (r + 1)) :
    primitiveDetForm k r
        (polyHomogMatMap k r ((resGLHom p k g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)
          (polyMonomial k r i))
        (polyHomogMatMap k r ((resGLHom p k g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)
          (polyMonomial k r j)) =
      ((detPowChar k r (resGLHom p k g) : kˣ) : k) *
        primitiveDetForm k r (polyMonomial k r i) (polyMonomial k r j) := by
  let M : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun a b ↦ ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) a b).val
  have hM_map : (Int.castRingHom k).mapMatrix M =
      ((resGLHom p k g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) := by
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, resGLHom_apply,
      Matrix.GeneralLinearGroup.map_apply]
    change (((((g : Matrix (Fin 2) (Fin 2) (ZMod p)) a b).val : ℕ) : ℤ) : k) =
      algebraMap (ZMod p) k ((g : Matrix (Fin 2) (Fin 2) (ZMod p)) a b)
    rw [Int.cast_natCast, ← map_natCast (algebraMap (ZMod p) k), ZMod.natCast_zmod_val]
  rw [← mapHomogPoly_polyMonomial k r i, ← mapHomogPoly_polyMonomial k r j,
    ← hM_map, ← mapHomogPoly_polyHomogMatMap, ← mapHomogPoly_polyHomogMatMap,
    primitiveDetForm_mapHomogPoly, primitiveDetFormZ_polyHomogMatMap,
    primitiveDetForm_mapHomogPoly, map_mul, map_pow, RingHom.map_det, hM_map]
  simp [detPowChar_apply, Matrix.GeneralLinearGroup.val_det_apply]

private theorem primitiveDetForm_resGL (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [Algebra (ZMod p) k] (r : ℕ) (g : GL (Fin 2) (ZMod p))
    (P Q : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) :
    primitiveDetForm k r (polySymDetRep k r 0 (resGLHom p k g) P)
        (polySymDetRep k r 0 (resGLHom p k g) Q) =
      ((detPowChar k r (resGLHom p k g) : kˣ) : k) * primitiveDetForm k r P Q := by
  let T := polyHomogMatMap k r ((resGLHom p k g : GL (Fin 2) k) : Matrix (Fin 2) (Fin 2) k)
  let c : k := ((detPowChar k r (resGLHom p k g) : kˣ) : k)
  have hLeft (U : ↥(MvPolynomial.homogeneousSubmodule (Fin 2) k r)) (j : Fin (r + 1)) :
      primitiveDetForm k r (T U) (T (polyMonomialBasis k r j)) =
        c * primitiveDetForm k r U (polyMonomialBasis k r j) := by
    have hU : (LinearMap.comp (LinearMap.flip (primitiveDetForm k r) (T (polyMonomialBasis k r j)))
          T) =
        c • (LinearMap.flip (primitiveDetForm k r) (polyMonomialBasis k r j)) :=
      (polyMonomialBasis k r).ext fun i ↦ by
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, smul_eq_mul,
          polyMonomialBasis_apply]
        exact primitiveDetForm_resGL_base p k r g i j
    simpa only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply, smul_eq_mul]
      using LinearMap.congr_fun hU U
  have hP : (primitiveDetForm k r (T P)).comp T = c • primitiveDetForm k r P :=
    (polyMonomialBasis k r).ext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
      exact hLeft P j
  rw [← polyHomogMatMap_coe_GL, ← polyHomogMatMap_coe_GL]
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    using LinearMap.congr_fun hP Q

private noncomputable def primitiveDetFormTprodIntertwining (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [Algebra (ZMod p) k] (r : ℕ) (m : ℤ) :
    Representation.IntertwiningMap
      (Representation.tprod ((polySymDetRep k r 0).comp (resGLHom p k))
        ((polySymDetRep k r m).comp (resGLHom p k)))
      (Representation.ofLinearCharacter ((detPowChar k (r + m)).comp (resGLHom p k))) where
  toLinearMap := TensorProduct.lift (primitiveDetForm k r)
  isIntertwining' g := TensorProduct.ext' fun P Q ↦ by
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Representation.tprod_apply,
      TensorProduct.map_tmul, TensorProduct.lift.tmul, Representation.ofLinearCharacter_apply]
    have hQ : polySymDetRep k r m (resGLHom p k g) Q =
        ((detPowChar k m (resGLHom p k g) : kˣ) : k) •
          polySymDetRep k r 0 (resGLHom p k g) Q :=
      Subtype.ext (by simp [coe_polySymDetRep_apply])
    rw [hQ, map_smul, smul_eq_mul, primitiveDetForm_resGL]
    have hdet : ((detPowChar k m (resGLHom p k g) : kˣ) : k) *
        ((detPowChar k r (resGLHom p k g) : kˣ) : k) =
        ((detPowChar k (r + m) (resGLHom p k g) : kˣ) : k) := by
      simp only [detPowChar_apply, _root_.zpow_add, Units.val_mul, Units.val_zpow_eq_zpow_val,
        zpow_natCast]
      rw [mul_comm]
    rw [← mul_assoc, hdet]

private theorem primitiveDetFormTprodIntertwining_ne_zero (p : ℕ) [Fact p.Prime] (k : Type)
    [Field k] [CharP k p] [Algebra (ZMod p) k] (r : ℕ) (m : ℤ) :
    primitiveDetFormTprodIntertwining p k r m ≠ 0 := fun h0 ↦
  primitiveDetForm_ne_zero p k r <| LinearMap.ext fun P ↦ LinearMap.ext fun Q ↦ by
    have hlin : TensorProduct.lift (primitiveDetForm k r) = 0 :=
      congr_arg Representation.IntertwiningMap.toLinearMap h0
    have hv := LinearMap.congr_fun hlin (P ⊗ₜ[k] Q)
    rwa [TensorProduct.lift.tmul] at hv

/-- **Proposition (Section 3.2, line 420), tensor-product form.**
For all $r \ge 0$, $m \in \mathbb{Z}$, and any prime $p$ with $\mathrm{char}(k) = p$,
$V_r \otimes V_r(m)$ is $(G_p, \det^{r+m})$-distinguished. -/
theorem isDistinguished_tprod_symDetRep_detPow (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] [Algebra (ZMod p) k] (r : ℕ) (m : ℤ) :
    IsDistinguished (resGLHom p k)
      (Representation.tprod (symDetRep k r 0) (symDetRep k r m))
      ((detPowChar k (r + m)).comp (resGLHom p k)) := by
  let eTprod : Representation.Equiv
      ((Representation.tprod (symDetRep k r 0) (symDetRep k r m)).comp (resGLHom p k))
      (Representation.tprod ((symDetRep k r 0).comp (resGLHom p k))
        ((symDetRep k r m).comp (resGLHom p k))) :=
    Representation.Equiv.mk (LinearEquiv.refl k _) fun _ ↦ TensorProduct.ext' fun _ _ ↦ rfl
  exact isDistinguished_of_equiv
    (eTprod.trans (Representation.Equiv.tprod ((symDetEquivPoly k r 0).res (resGLHom p k))
      ((symDetEquivPoly k r m).res (resGLHom p k))))
    ⟨primitiveDetFormTprodIntertwining p k r m,
      primitiveDetFormTprodIntertwining_ne_zero p k r m⟩

/-- **Proposition (Section 3.2, line 420), $G_q$-representation form.**
For $\vec{r} = (r, r)$, any $r \ge 0$, $m \in \mathbb{Z}$, and any prime $p$, $V_{(r, r)}(m)$
is $(G_p, \det^{r+m})$-distinguished. -/
theorem isDistinguished_piSymDetRepFinTwo_diag (Fq k : Type) (p : ℕ) [Fact p.Prime]
    [Field Fq] [CharP Fq p] [Algebra (ZMod p) Fq]
    [Field k] [CharP k p] [Algebra (ZMod p) k] [Algebra Fq k] [IsScalarTower (ZMod p) Fq k]
    (r : ℕ) (m : ℤ) :
    IsDistinguished (resGLHom p Fq) (piSymDetRep Fq k p ![r, r] m)
      ((detPowChar k (r + m)).comp (resGLHom p k)) := by
  let σ : Representation k (GL (Fin 2) (ZMod p))
      (Sym[k]^r (Fin 2 → k) ⊗[k] Sym[k]^r (Fin 2 → k)) :=
    (Representation.tprod (symDetRep k r 0) (symDetRep k r m)).comp (resGLHom p k)
  let eGL : Representation.Equiv ((piSymDetRep Fq k p ![r, r] m).comp (resGLHom p Fq)) σ :=
    (resPiSymDetRepFinTwoEquiv Fq k p r r m).trans <|
      (charTwistTprodRightEquiv ((detPowChar k m).comp (resGLHom p k))
        ((TauCeti.symPowerRep k 2 r).comp (resGLHom p k))
        ((TauCeti.symPowerRep k 2 r).comp (resGLHom p k))).symm.trans <|
      Representation.Equiv.mk (LinearEquiv.refl k _) fun g ↦ TensorProduct.ext' fun u v ↦ by
        simp [σ, Representation.tprod_apply, symDetRep_zero]
  exact isDistinguished_of_equiv eGL
    ((isDistinguished_iff_exists_ne_zero _ _ _).mp
      (isDistinguished_tprod_symDetRep_detPow p k r m))

end PrimitiveFormAndDistinction

end Papers.arxiv_2405_20007

end

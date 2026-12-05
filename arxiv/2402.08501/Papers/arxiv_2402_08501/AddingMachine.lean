module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costantino Delizia, Mikel E. Garciarena,
   Marialaura Noce, "On verbal subgroups of the group of automorphisms of regular rooted trees",
   arXiv:2402.08501, https://arxiv.org/abs/2402.08501. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2402_08501.WreathCalculus
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.GroupTheory.Perm.Basic

/-!
# The Adding Machine, Conjugacy to Inverses, and Spherically Transitive Elements

This module formalizes the preliminary results on conjugacy to inverses, the $d$-ary adding
machine, cyclic renormalization of spherically transitive automorphisms, products of spherically
transitive automorphisms as commutators, and spinal full-cycle sequences on regular rooted trees
for Delizia, Garciarena, and Noce (*On verbal subgroups of the group of automorphisms of regular
rooted trees*, `arXiv:2402.08501`, Section 3, lines 268–310):

1. **Conjugacy to inverses**: every automorphism of a locally finite regular rooted tree is
   conjugate to its inverse (`exists_paperConj_eq_inv`, `isConj_inv`,
   `exists_paperConj_inv_eq_self`).
2. **The $d$-ary adding machine**: `addingMachine d` satisfying $t = (1, \dots, 1, t)\sigma$ with
   $\sigma = (1\; 2\; \dots\; d)$, its $d$-th power $t^d = (t, \dots, t)$, and its spherical
   transitivity (`addingMachine_eq_wreathPair`, `addingMachine_pow_self`,
   `isSphericallyTransitive_addingMachine`).
3. **Spinal full-cycle sequences and cyclic renormalization**: spherical transitivity of spinal
   sequences of $d$-cycles (`isSphericallyTransitive_of_spinal_fullCycle_seq`) and characterization
   of spherically transitive automorphisms as conjugates of `addingMachine d`
   (`isSphericallyTransitive_iff_exists_paperConj_addingMachine`,
   `isSphericallyTransitive_iff_isConj_addingMachine`).
4. **Products of spherically transitive automorphisms**: expressing any product $g = u u'$ of two
   spherically transitive automorphisms as a commutator $[t^a, b] \in (\mathrm{Aut}\,\mathcal{T})'$
   (`exists_paperComm_addingMachine_of_mul_isSphericallyTransitive`,
   `mem_commutator_of_mul_isSphericallyTransitive`).

## Main declarations

- `Papers.arxiv_2402_08501.exists_paperConj_eq_inv`,
  `Papers.arxiv_2402_08501.isConj_inv`,
  `Papers.arxiv_2402_08501.exists_paperConj_inv_eq_self`
- `Papers.arxiv_2402_08501.addingMachine`,
  `Papers.arxiv_2402_08501.addingMachine_eq_wreathPair`,
  `Papers.arxiv_2402_08501.addingMachine_pow_self`,
  `Papers.arxiv_2402_08501.isSphericallyTransitive_addingMachine`
- `Papers.arxiv_2402_08501.isSphericallyTransitive_iff_exists_paperConj_addingMachine`,
  `Papers.arxiv_2402_08501.isSphericallyTransitive_iff_isConj_addingMachine`
- `Papers.arxiv_2402_08501.exists_paperComm_addingMachine_of_mul_isSphericallyTransitive`,
  `Papers.arxiv_2402_08501.mem_commutator_of_mul_isSphericallyTransitive`
- `Papers.arxiv_2402_08501.isSphericallyTransitive_of_spinal_fullCycle_seq`

## Source correspondence

- `survey.tex`, Section 3 (First results, lines 268–310):
  Lemma 1, adding machine definition, Lemma 2, Lemma 3, and Lemma 4.
-/

public section

namespace Papers.arxiv_2402_08501

/-! ### 1. Conjugacy to Inverses in `TreeAut X` -/

section ConjugacyInverse

private noncomputable def orbitBase {X : Type*} (σ : Equiv.Perm X) (x : X) : X := by
  classical
  exact (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x).out

private lemma sameCycle_orbitBase {X : Type*} (σ : Equiv.Perm X) (x : X) :
    σ.SameCycle (orbitBase σ x) x := by
  classical
  exact Quotient.exact (Quotient.out_eq (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x))

private lemma orbitBase_eq_of_sameCycle {X : Type*} (σ : Equiv.Perm X) {x y : X}
    (h : σ.SameCycle x y) : orbitBase σ x = orbitBase σ y := by
  classical
  exact congrArg Quotient.out (Quotient.sound h)

private lemma orbitBase_orbitBase {X : Type*} (σ : Equiv.Perm X) (x : X) :
    orbitBase σ (orbitBase σ x) = orbitBase σ x :=
  orbitBase_eq_of_sameCycle σ (sameCycle_orbitBase σ x)

private lemma minimalPeriod_perm_pos {X : Type*} [Finite X] (σ : Equiv.Perm X) (x : X) :
    0 < Function.minimalPeriod σ x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)

private lemma pow_minimalPeriod_apply {X : Type*} (σ : Equiv.Perm X) (x : X) :
    (σ ^ Function.minimalPeriod σ x) x = x := by
  simp [Equiv.Perm.coe_pow]

private lemma pow_mod_minimalPeriod_apply {X : Type*} (σ : Equiv.Perm X) (a : X) (j : ℕ) :
    (σ ^ (j % Function.minimalPeriod σ a)) a = (σ ^ j) a := by
  let m := Function.minimalPeriod σ a
  have hpow : ∀ q : ℕ, (σ ^ (m * q)) a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_minimalPeriod_apply, ih]
  have hdiv : j = j % m + m * (j / m) := by
    rw [Nat.add_comm, Nat.div_add_mod]
  calc (σ ^ (j % m)) a
      = (σ ^ (j % m)) ((σ ^ (m * (j / m))) a) := by rw [hpow]
    _ = (σ ^ j) a := by rw [← Equiv.Perm.mul_apply, ← pow_add, ← hdiv]

private lemma exists_lt_minimalPeriod_pow_eq {X : Type*} [Finite X] (σ : Equiv.Perm X) (x : X) :
    ∃ k : ℕ, k < Function.minimalPeriod σ (orbitBase σ x) ∧ (σ ^ k) (orbitBase σ x) = x := by
  let a₀ := orbitBase σ x
  have hm : 0 < Function.minimalPeriod σ a₀ := minimalPeriod_perm_pos σ a₀
  obtain ⟨j, _, hj⟩ := (sameCycle_orbitBase σ x).exists_pos_pow_eq_of_mem_periodicPts
    (σ.injective.mem_periodicPts a₀)
  refine ⟨j % Function.minimalPeriod σ a₀, Nat.mod_lt j hm, ?_⟩
  rw [pow_mod_minimalPeriod_apply, hj]

private noncomputable def orbitIdx {X : Type*} [Finite X] (σ : Equiv.Perm X) (x : X) : ℕ := by
  classical
  exact Nat.find (exists_lt_minimalPeriod_pow_eq σ x)

private lemma orbitIdx_lt {X : Type*} [Finite X] (σ : Equiv.Perm X) (x : X) :
    orbitIdx σ x < Function.minimalPeriod σ (orbitBase σ x) := by
  classical
  exact (Nat.find_spec (exists_lt_minimalPeriod_pow_eq σ x)).1

private lemma pow_orbitIdx_apply {X : Type*} [Finite X] (σ : Equiv.Perm X) (x : X) :
    (σ ^ orbitIdx σ x) (orbitBase σ x) = x := by
  classical
  exact (Nat.find_spec (exists_lt_minimalPeriod_pow_eq σ x)).2

private lemma pow_eq_pow_imp_eq_of_lt_minimalPeriod {X : Type*} (σ : Equiv.Perm X) (a : X)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < Function.minimalPeriod σ a) (hk₂ : k₂ < Function.minimalPeriod σ a)
    (h : (σ ^ k₁) a = (σ ^ k₂) a) : k₁ = k₂ := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
  · exact (this hk₂ hk₁ h.symm (Nat.le_of_not_le hle)).symm
  have hper : Function.IsPeriodicPt (σ : X → X) (k₂ - k₁) a := by
    change (σ : X → X)^[k₂ - k₁] a = a
    rw [← Equiv.Perm.coe_pow]
    apply (σ ^ k₁).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, h]
  have hdvd : Function.minimalPeriod σ a ∣ k₂ - k₁ := hper.minimalPeriod_dvd
  have hsub_lt : k₂ - k₁ < Function.minimalPeriod σ a := by omega
  have hzero : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub_lt
  omega

private lemma orbitIdx_eq_of_pow_eq {X : Type*} [Finite X] (σ : Equiv.Perm X) {x : X} {k : ℕ}
    (hk : k < Function.minimalPeriod σ (orbitBase σ x)) (hx : (σ ^ k) (orbitBase σ x) = x) :
    orbitIdx σ x = k :=
  pow_eq_pow_imp_eq_of_lt_minimalPeriod σ (orbitBase σ x) (orbitIdx_lt σ x) hk
    ((pow_orbitIdx_apply σ x).trans hx.symm)

private lemma inv_pow_eq_pow_sub_minimalPeriod {X : Type*} (σ : Equiv.Perm X) (a : X) {k : ℕ}
    (hk : k ≤ Function.minimalPeriod σ a) :
    (σ⁻¹ ^ k) a = (σ ^ (Function.minimalPeriod σ a - k)) a := by
  apply (σ ^ k).injective
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hk,
    pow_minimalPeriod_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]

private noncomputable def invConjPermFun {X : Type*} [Finite X] (σ : Equiv.Perm X) (x : X) : X :=
  (σ⁻¹ ^ orbitIdx σ x) (orbitBase σ x)

private lemma involutive_invConjPermFun {X : Type*} [Finite X] (σ : Equiv.Perm X) :
    Function.Involutive (invConjPermFun σ) := by
  intro x
  let a₀ := orbitBase σ x
  let m := Function.minimalPeriod σ a₀
  let k := orbitIdx σ x
  have hk : k < m := orbitIdx_lt σ x
  have hx : (σ ^ k) a₀ = x := pow_orbitIdx_apply σ x
  let y := invConjPermFun σ x
  have hbase_y : orbitBase σ y = a₀ := by
    have hsc : σ.SameCycle a₀ y := ⟨-(k : ℤ), by simp [y, invConjPermFun, a₀, k, zpow_neg]⟩
    exact (orbitBase_eq_of_sameCycle σ hsc).symm.trans (orbitBase_orbitBase σ x)
  by_cases hk0 : k = 0
  · have hy : y = a₀ := by simp [y, invConjPermFun, a₀, k, hk0]
    have hidx0 : orbitIdx σ a₀ = 0 := by
      apply orbitIdx_eq_of_pow_eq σ
      · simpa [a₀, orbitBase_orbitBase] using minimalPeriod_perm_pos σ a₀
      · simp [a₀, orbitBase_orbitBase]
    calc invConjPermFun σ y = invConjPermFun σ a₀ := by rw [hy]
      _ = a₀ := by simp [invConjPermFun, a₀, hidx0, orbitBase_orbitBase]
      _ = x := by rw [← hx, hk0, pow_zero, Equiv.Perm.one_apply]
  · have hmk : m - k < m := by omega
    have hy_pow : (σ ^ (m - k)) (orbitBase σ y) = y := by
      rw [hbase_y]
      exact (inv_pow_eq_pow_sub_minimalPeriod σ a₀ (le_of_lt hk)).symm
    have hidx_y : orbitIdx σ y = m - k :=
      orbitIdx_eq_of_pow_eq σ (by rw [hbase_y]; exact hmk) hy_pow
    calc invConjPermFun σ y = (σ⁻¹ ^ (m - k)) a₀ := by
          simp [invConjPermFun, hbase_y, hidx_y]
      _ = (σ ^ (m - (m - k))) a₀ :=
          inv_pow_eq_pow_sub_minimalPeriod σ a₀ (by omega)
      _ = (σ ^ k) a₀ := by rw [show m - (m - k) = k by omega]
      _ = x := hx

private noncomputable def invConjPerm {X : Type*} [Finite X] (σ : Equiv.Perm X) : Equiv.Perm X :=
  (involutive_invConjPermFun σ).toPerm (invConjPermFun σ)

private lemma invConjPerm_apply {X : Type*} [Finite X] (σ : Equiv.Perm X) (x : X) :
    invConjPerm σ x = (σ⁻¹ ^ orbitIdx σ x) (orbitBase σ x) :=
  rfl

private lemma invConjPerm_inv {X : Type*} [Finite X] (σ : Equiv.Perm X) :
    (invConjPerm σ)⁻¹ = invConjPerm σ := by
  ext x
  exact congrArg (· x) (involutive_invConjPermFun σ).toPerm_symm

private lemma invConjPerm_apply_perm {X : Type*} [Finite X] (σ : Equiv.Perm X) (x : X) :
    invConjPerm σ (σ x) = σ⁻¹ (invConjPerm σ x) := by
  let a₀ := orbitBase σ x
  let m := Function.minimalPeriod σ a₀
  let k := orbitIdx σ x
  have hk : k < m := orbitIdx_lt σ x
  have hx : (σ ^ k) a₀ = x := pow_orbitIdx_apply σ x
  have hbase_sx : orbitBase σ (σ x) = a₀ := by
    have hsc : σ.SameCycle x (σ x) := ⟨1, by simp⟩
    exact (orbitBase_eq_of_sameCycle σ hsc).symm
  by_cases hkm : k + 1 < m
  · have hsx : (σ ^ (k + 1)) (orbitBase σ (σ x)) = σ x := by
      rw [hbase_sx, pow_succ', Equiv.Perm.mul_apply, hx]
    have hidx : orbitIdx σ (σ x) = k + 1 :=
      orbitIdx_eq_of_pow_eq σ (by rw [hbase_sx]; exact hkm) hsx
    rw [invConjPerm_apply, invConjPerm_apply, hbase_sx, hidx, pow_succ', Equiv.Perm.mul_apply]
  · have hkm_eq : k + 1 = m := by omega
    have hsx_eq : σ x = a₀ := by
      calc σ x = (σ ^ (k + 1)) a₀ := by rw [pow_succ', Equiv.Perm.mul_apply, hx]
        _ = (σ ^ m) a₀ := by rw [hkm_eq]
        _ = a₀ := pow_minimalPeriod_apply σ a₀
    have hidx0 : orbitIdx σ a₀ = 0 := by
      apply orbitIdx_eq_of_pow_eq σ
      · simpa [a₀, orbitBase_orbitBase] using minimalPeriod_perm_pos σ a₀
      · simp [a₀, orbitBase_orbitBase]
    rw [hsx_eq, invConjPerm_apply, invConjPerm_apply, hidx0, orbitBase_orbitBase, pow_zero,
      Equiv.Perm.one_apply]
    have hinv_m : (σ⁻¹ ^ m) a₀ = a₀ := by
      apply (σ ^ m).injective
      rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply,
        pow_minimalPeriod_apply]
    calc a₀ = (σ⁻¹ ^ m) a₀ := hinv_m.symm
      _ = (σ⁻¹ ^ (k + 1)) a₀ := by rw [← hkm_eq]
      _ = σ⁻¹ ((σ⁻¹ ^ k) a₀) := by rw [pow_succ', Equiv.Perm.mul_apply]

private lemma mul_invConjPerm {X : Type*} [Finite X] (σ : Equiv.Perm X) :
    σ * invConjPerm σ = invConjPerm σ * σ⁻¹ := by
  ext x
  have h := invConjPerm_apply_perm σ (σ⁻¹ x)
  rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at h
  apply σ.symm.injective
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  change σ.symm (σ (invConjPerm σ x)) = σ.symm (invConjPerm σ (σ.symm x))
  rw [Equiv.symm_apply_apply]
  exact h

private def conjLeftProd {X : Type*} (f : X → TreeAut X) (σ : Equiv.Perm X) (a₀ : X) (r : ℕ) :
    TreeAut X :=
  ((List.range r).map (fun j ↦ f ((σ ^ (r - j)) a₀))).prod

private def conjRightProd {X : Type*} (f : X → TreeAut X) (σ : Equiv.Perm X) (a₀ : X) (r : ℕ) :
    TreeAut X :=
  ((List.range r).map (fun j ↦ f ((σ⁻¹ ^ j) a₀))).prod

private lemma conjLeftProd_zero {X : Type*} (f : X → TreeAut X) (σ : Equiv.Perm X) (a₀ : X) :
    conjLeftProd f σ a₀ 0 = 1 := by
  simp [conjLeftProd]

private lemma conjRightProd_zero {X : Type*} (f : X → TreeAut X) (σ : Equiv.Perm X) (a₀ : X) :
    conjRightProd f σ a₀ 0 = 1 := by
  simp [conjRightProd]

private lemma conjLeftProd_succ {X : Type*} (f : X → TreeAut X) (σ : Equiv.Perm X) (a₀ : X)
    (r : ℕ) :
    conjLeftProd f σ a₀ (r + 1) = f ((σ ^ (r + 1)) a₀) * conjLeftProd f σ a₀ r := by
  rw [conjLeftProd, conjLeftProd, List.range_succ_eq_map, List.map_cons, List.prod_cons,
    Nat.sub_zero, List.map_map]
  refine congrArg (f ((σ ^ (r + 1)) a₀) * ·) (congrArg List.prod (List.map_congr_left fun j _ ↦ ?_))
  simp [Function.comp_apply]

private lemma conjRightProd_succ {X : Type*} (f : X → TreeAut X) (σ : Equiv.Perm X) (a₀ : X)
    (r : ℕ) :
    conjRightProd f σ a₀ (r + 1) = conjRightProd f σ a₀ r * f ((σ⁻¹ ^ r) a₀) := by
  rw [conjRightProd, conjRightProd, List.range_succ, List.map_append, List.prod_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

private lemma conjLeftProd_minimalPeriod {X : Type*} (f : X → TreeAut X) (σ : Equiv.Perm X)
    (a₀ : X) :
    conjLeftProd f σ a₀ (Function.minimalPeriod σ a₀) =
      conjRightProd f σ a₀ (Function.minimalPeriod σ a₀) := by
  rw [conjLeftProd, conjRightProd]
  refine congrArg List.prod (List.map_congr_left fun j hj ↦ congrArg f ?_)
  have hle : j ≤ Function.minimalPeriod σ a₀ := Nat.le_of_lt (List.mem_range.mp hj)
  exact (inv_pow_eq_pow_sub_minimalPeriod σ a₀ hle).symm

private noncomputable def conjInvApprox {X : Type*} [Finite X] : ℕ → TreeAut X → TreeAut X
  | 0, _ => 1
  | n + 1, g =>
    let σ := g.firstLevelPerm
    let f := fun y ↦ g.restrictLetter (σ.symm y)
    let h := fun x ↦
      let a₀ := orbitBase σ x
      let m := Function.minimalPeriod σ a₀
      let k := orbitIdx σ x
      conjLeftProd f σ a₀ k * conjInvApprox n (conjRightProd f σ a₀ m) * conjRightProd f σ a₀ k
    wreathPair h (invConjPerm σ)

private lemma conjInvApprox_coherent {X : Type*} [Finite X] :
    ∀ ⦃m n : ℕ⦄ (g : TreeAut X) ⦃w : List X⦄, m ≤ n → w.length ≤ m →
      conjInvApprox n g w = conjInvApprox m g w := by
  intro m
  induction m with
  | zero =>
    intro n g w _ hw
    have hnil : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    subst hnil
    simp
  | succ m ih =>
    intro n g w hmn hw
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [show m + 1 + n = (m + n) + 1 by omega]
    cases w with
    | nil => simp
    | cons y u =>
      have hu : u.length ≤ m := Nat.le_of_succ_le_succ hw
      simp only [conjInvApprox, wreathPair_cons, TreeAut.mul_apply]
      congr 2
      apply ih
      · omega
      · simpa [TreeAut.length_apply] using hu

private lemma conjInvApprox_spec {X : Type*} [Finite X] :
    ∀ (n : ℕ) (g : TreeAut X) ⦃w : List X⦄, w.length ≤ n →
      paperConj g (conjInvApprox n g) w = g⁻¹ w := by
  intro n
  induction n with
  | zero =>
    intro g w hw
    have hnil : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    subst hnil
    simp
  | succ n ih =>
    intro g w hw
    cases w with
    | nil => simp
    | cons y u =>
      have hu : u.length ≤ n := Nat.le_of_succ_le_succ hw
      let σ := g.firstLevelPerm
      let f := fun z ↦ g.restrictLetter (σ.symm z)
      have hg : g = wreathPair f σ := (wreathPair_firstLevelPerm_inv g).symm
      let h := fun x ↦
        let a₀ := orbitBase σ x
        let m := Function.minimalPeriod σ a₀
        let k := orbitIdx σ x
        conjLeftProd f σ a₀ k * conjInvApprox n (conjRightProd f σ a₀ m) * conjRightProd f σ a₀ k
      have hx_def : conjInvApprox (n + 1) g = wreathPair h (invConjPerm σ) := rfl
      suffices hcomm : (g * conjInvApprox (n + 1) g) (y :: u) =
          (conjInvApprox (n + 1) g * g⁻¹) (y :: u) by
        rw [paperConj_def, mul_assoc, TreeAut.mul_apply, hcomm, ← TreeAut.mul_apply, ← mul_assoc,
          inv_mul_cancel, one_mul]
      rw [hx_def, hg, wreathPair_inv, wreathPair_mul, wreathPair_mul, mul_invConjPerm,
        invConjPerm_inv, wreathPair_cons, wreathPair_cons]
      congr 1
      let i := (invConjPerm σ * σ⁻¹) y
      change (f i * h (σ⁻¹ i)) u = (h i * (f (σ (invConjPerm σ i)))⁻¹) u
      let v := (f (σ (invConjPerm σ i)))⁻¹ u
      have hv : v.length ≤ n := by simpa [v, TreeAut.length_apply] using hu
      have huv : u = f (σ (invConjPerm σ i)) v := by simp [v]
      have hgoal : (f i * h (σ⁻¹ i) * f (σ (invConjPerm σ i))) v = h i v := by
        let a₀ := orbitBase σ i
        let m := Function.minimalPeriod σ a₀
        let k := orbitIdx σ i
        have hk : k < m := orbitIdx_lt σ i
        have hi : (σ ^ k) a₀ = i := pow_orbitIdx_apply σ i
        have hbase_inv : orbitBase σ (σ⁻¹ i) = a₀ := by
          have hsc : σ.SameCycle i (σ⁻¹ i) := ⟨-1, by simp⟩
          exact (orbitBase_eq_of_sameCycle σ hsc).symm
        cases hk_eq : k with
        | zero =>
          have hi_eq : i = a₀ := by simpa [k, hk_eq] using hi.symm
          have hm_pos : 0 < m := minimalPeriod_perm_pos σ a₀
          obtain ⟨s, hs⟩ : ∃ s : ℕ, m = s + 1 := ⟨m - 1, by omega⟩
          have hsinv : (σ ^ s) a₀ = σ⁻¹ i := by
            rw [hi_eq]
            apply σ.injective
            rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
              ← hs]
            exact pow_minimalPeriod_apply σ a₀
          have hidx_inv : orbitIdx σ (σ⁻¹ i) = s := by
            apply orbitIdx_eq_of_pow_eq σ
            · rw [hbase_inv]; omega
            · rw [hbase_inv]; exact hsinv
          have hidx_i : orbitIdx σ i = 0 := hk_eq
          have htau_i : invConjPerm σ i = a₀ := by
            rw [invConjPerm_apply, hidx_i, pow_zero, Equiv.Perm.one_apply]
          have hpow_s : (σ⁻¹ ^ s) a₀ = σ a₀ := by
            have hinv_m : (σ⁻¹ ^ m) a₀ = a₀ := by
              apply (σ ^ m).injective
              rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply,
                pow_minimalPeriod_apply]
            calc (σ⁻¹ ^ s) a₀ = σ (σ⁻¹ ((σ⁻¹ ^ s) a₀)) := by simp
              _ = σ ((σ⁻¹ ^ (s + 1)) a₀) := by rw [pow_succ', Equiv.Perm.mul_apply]
              _ = σ ((σ⁻¹ ^ m) a₀) := by rw [← hs]
              _ = σ a₀ := by rw [hinv_m]
          let P := conjRightProd f σ a₀ m
          let h₀ := conjInvApprox n P
          have hhi : h i = h₀ := by
            dsimp [h]
            rw [hidx_i, conjLeftProd_zero, conjRightProd_zero, one_mul, mul_one]
          have hh_inv : h (σ⁻¹ i) = conjLeftProd f σ a₀ s * h₀ * conjRightProd f σ a₀ s := by
            change conjLeftProd f σ (orbitBase σ (σ⁻¹ i)) (orbitIdx σ (σ⁻¹ i)) *
                conjInvApprox n (conjRightProd f σ (orbitBase σ (σ⁻¹ i))
                  (Function.minimalPeriod σ (orbitBase σ (σ⁻¹ i)))) *
                conjRightProd f σ (orbitBase σ (σ⁻¹ i)) (orbitIdx σ (σ⁻¹ i)) = _
            rw [hbase_inv, hidx_inv]
          have hleft_m : f i * conjLeftProd f σ a₀ s = P := by
            calc f i * conjLeftProd f σ a₀ s
                = f ((σ ^ (s + 1)) a₀) * conjLeftProd f σ a₀ s := by
                  rw [hi_eq, ← hs, pow_minimalPeriod_apply]
              _ = conjLeftProd f σ a₀ m := by rw [hs, conjLeftProd_succ]
              _ = P := conjLeftProd_minimalPeriod f σ a₀
          have hright_m : conjRightProd f σ a₀ s * f (σ (invConjPerm σ i)) = P := by
            rw [htau_i, ← hpow_s, ← conjRightProd_succ, ← hs]
          have hprod_eq : f i * h (σ⁻¹ i) * f (σ (invConjPerm σ i)) = P * h₀ * P := by
            rw [hh_inv]
            calc f i * (conjLeftProd f σ a₀ s * h₀ * conjRightProd f σ a₀ s) *
                  f (σ (invConjPerm σ i))
                = (f i * conjLeftProd f σ a₀ s) * h₀ *
                    (conjRightProd f σ a₀ s * f (σ (invConjPerm σ i))) := by simp [mul_assoc]
              _ = P * h₀ * P := by rw [hleft_m, hright_m]
          rw [hprod_eq, hhi]
          have hpv : (P v).length ≤ n := by simpa [TreeAut.length_apply] using hv
          have hih := ih P hpv
          have hih' : h₀⁻¹ (P (h₀ (P v))) = v := by
            simpa [paperConj_def, h₀, mul_assoc] using hih
          calc (P * h₀ * P) v = P (h₀ (P v)) := by simp [mul_assoc]
            _ = h₀ (h₀⁻¹ (P (h₀ (P v)))) := by simp
            _ = h₀ v := by rw [hih']
        | succ r =>
          have hsinv : (σ ^ r) a₀ = σ⁻¹ i := by
            apply σ.injective
            rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
              ← hk_eq, hi]
          have hidx_inv : orbitIdx σ (σ⁻¹ i) = r := by
            apply orbitIdx_eq_of_pow_eq σ
            · rw [hbase_inv]; change r < m; omega
            · rw [hbase_inv]; exact hsinv
          have hidx_i : orbitIdx σ i = r + 1 := hk_eq
          have htau_i : σ (invConjPerm σ i) = (σ⁻¹ ^ r) a₀ := by
            rw [invConjPerm_apply, hidx_i, pow_succ', Equiv.Perm.mul_apply,
              Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
          have hhi : h i =
              conjLeftProd f σ a₀ (r + 1) * conjInvApprox n (conjRightProd f σ a₀ m) *
                conjRightProd f σ a₀ (r + 1) := by
            dsimp [h]
            rw [hidx_i]
          have hh_inv : h (σ⁻¹ i) =
              conjLeftProd f σ a₀ r * conjInvApprox n (conjRightProd f σ a₀ m) *
                conjRightProd f σ a₀ r := by
            change conjLeftProd f σ (orbitBase σ (σ⁻¹ i)) (orbitIdx σ (σ⁻¹ i)) *
                conjInvApprox n (conjRightProd f σ (orbitBase σ (σ⁻¹ i))
                  (Function.minimalPeriod σ (orbitBase σ (σ⁻¹ i)))) *
                conjRightProd f σ (orbitBase σ (σ⁻¹ i)) (orbitIdx σ (σ⁻¹ i)) = _
            rw [hbase_inv, hidx_inv]
          have hi_r : (σ ^ (r + 1)) a₀ = i := by rw [← hk_eq]; exact hi
          have hexact : f i * h (σ⁻¹ i) * f (σ (invConjPerm σ i)) = h i := by
            rw [hh_inv, hhi, conjLeftProd_succ, conjRightProd_succ, hi_r, htau_i]
            simp [mul_assoc]
          rw [hexact]
      calc (f i * h (σ⁻¹ i)) u
          = (f i * h (σ⁻¹ i)) (f (σ (invConjPerm σ i)) ((f (σ (invConjPerm σ i)))⁻¹ u)) := by
            rw [TreeAut.apply_inv_self]
        _ = (f i * h (σ⁻¹ i) * f (σ (invConjPerm σ i))) v := by
            simp [v, TreeAut.mul_apply]
        _ = h i v := hgoal
        _ = (h i * (f (σ (invConjPerm σ i)))⁻¹) u := by
            simp [v, TreeAut.mul_apply]

/-- Every element of `TreeAut X` on a finite alphabet `X` is right-conjugate to its inverse. -/
theorem exists_paperConj_eq_inv {X : Type*} [Finite X] (g : TreeAut X) :
    ∃ x : TreeAut X, paperConj g x = g⁻¹ := by
  let x := limitTreeAut (fun n ↦ conjInvApprox n g) (fun m n w hmn hw ↦
    conjInvApprox_coherent g hmn hw)
  refine ⟨x, TreeAut.ext fun w ↦ ?_⟩
  let n := w.length
  have hx_w : x w = conjInvApprox n g w :=
    limitTreeAut_apply _ _ w
  have hx_inv : x (g⁻¹ w) = conjInvApprox n g (g⁻¹ w) :=
    limitTreeAut_eq_approx_of_le _ _ (by simp [n, TreeAut.length_apply])
  have hspec := conjInvApprox_spec n g (w := w) le_rfl
  have hcomm : g (conjInvApprox n g w) = conjInvApprox n g (g⁻¹ w) := by
    calc g (conjInvApprox n g w)
        = conjInvApprox n g (paperConj g (conjInvApprox n g) w) := by
          simp [paperConj_def, mul_assoc]
      _ = conjInvApprox n g (g⁻¹ w) := by rw [hspec]
  calc paperConj g x w = x⁻¹ (g (x w)) := by simp [paperConj_def, mul_assoc]
    _ = x⁻¹ (g (conjInvApprox n g w)) := by rw [hx_w]
    _ = x⁻¹ (conjInvApprox n g (g⁻¹ w)) := by rw [hcomm]
    _ = x⁻¹ (x (g⁻¹ w)) := by rw [← hx_inv]
    _ = g⁻¹ w := by simp

/-- Every element of `TreeAut X` on a finite alphabet `X` is conjugate to its inverse. -/
theorem isConj_inv {X : Type*} [Finite X] (g : TreeAut X) : IsConj g g⁻¹ :=
  isConj_iff_exists_paperConj.mpr (exists_paperConj_eq_inv g)

/-- For every element `g` of `TreeAut X` on a finite alphabet `X`, there exists `z` conjugating
`g⁻¹` back to `g`. -/
theorem exists_paperConj_inv_eq_self {X : Type*} [Finite X] (g : TreeAut X) :
    ∃ z : TreeAut X, paperConj g⁻¹ z = g := by
  obtain ⟨z, hz⟩ := exists_paperConj_eq_inv g⁻¹
  exact ⟨z, by simpa using hz⟩

end ConjugacyInverse

/-! ### 2. The $d$-ary Adding Machine -/

section AddingMachine

private def addingMachineAutomaton (d : ℕ) : TreeAut.MealyAutomaton Bool (Fin d) where
  output b := if b then finRotate d else 1
  step b x := b && decide ((finRotate d x).1 + 1 = d)

private lemma addingMachineAutomaton_false (d : ℕ) :
    (addingMachineAutomaton d).toTreeAut false = 1 := by
  ext1 w
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [TreeAut.MealyAutomaton.toTreeAut_cons]
    exact congrArg (x :: ·) ih

/-- The $d$-ary adding machine $t = (1, \dots, 1, t)\sigma$ on `TreeAut (Fin d)`, where
$\sigma = \mathrm{finRotate}\;d$ is the standard $d$-cycle $(1\; 2\; \dots\; d)$. -/
def addingMachine (d : ℕ) : TreeAut (Fin d) :=
  (addingMachineAutomaton d).toTreeAut true

/-- Recursive wreath decomposition $t = (1, \dots, 1, t)\sigma$ of `addingMachine d`. -/
theorem addingMachine_eq_wreathPair (d : ℕ) :
    addingMachine d =
      wreathPair (fun i : Fin d ↦ if i.1 + 1 = d then addingMachine d else 1) (finRotate d) := by
  rw [addingMachine, TreeAut.MealyAutomaton.toTreeAut_eq_wreathMk, wreathPair_eq_wreathMk]
  congr 1
  funext x
  have hstep : (addingMachineAutomaton d).step true x = decide ((finRotate d x).1 + 1 = d) := rfl
  have hout : (addingMachineAutomaton d).output true = finRotate d := rfl
  rw [hout, hstep]
  by_cases h : (finRotate d x).1 + 1 = d
  · rw [decide_eq_true h, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
    exact TreeAut.MealyAutomaton.toTreeAut_eq_wreathMk (addingMachineAutomaton d) true
  · rw [decide_eq_false h, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
    exact addingMachineAutomaton_false d

/-- The first-level permutation of `addingMachine d` is `finRotate d`. -/
@[simp]
theorem firstLevelPerm_addingMachine (d : ℕ) :
    (addingMachine d).firstLevelPerm = finRotate d := by
  rw [addingMachine_eq_wreathPair, firstLevelPerm_wreathPair]

private lemma coe_finRotate_pow_succ (m k : ℕ) (i : Fin (m + 1)) :
    (((finRotate (m + 1)) ^ k) i).1 = (i.1 + k) % (m + 1) := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, coe_finRotate]
    by_cases hlast : ((finRotate (m + 1) ^ k) i) = Fin.last m
    · have hval : (((finRotate (m + 1) ^ k) i)).1 = m := congrArg Fin.val hlast
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hlast hn)]
      have hmod : (i.1 + k) % (m + 1) = m := ih.symm.trans hval
      have hdvd : (m + 1) ∣ i.1 + (k + 1) := by
        have hdiv : i.1 + k = (m + 1) * ((i.1 + k) / (m + 1)) + (i.1 + k) % (m + 1) :=
          (Nat.div_add_mod (i.1 + k) (m + 1)).symm
        refine ⟨(i.1 + k) / (m + 1) + 1, ?_⟩
        calc i.1 + (k + 1) = (i.1 + k) + 1 := by omega
          _ = ((m + 1) * ((i.1 + k) / (m + 1)) + (i.1 + k) % (m + 1)) + 1 := by
            conv_lhs => rw [hdiv]
          _ = ((m + 1) * ((i.1 + k) / (m + 1)) + m) + 1 := by rw [hmod]
          _ = (m + 1) * ((i.1 + k) / (m + 1) + 1) := by
                rw [Nat.mul_add, Nat.mul_one]; omega
      exact (Nat.mod_eq_zero_of_dvd hdvd).symm
    · have hval_ne : (((finRotate (m + 1) ^ k) i)).1 ≠ m := fun hv ↦ hlast (Fin.ext hv)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlast), ih]
      have hlt : (i.1 + k) % (m + 1) < m := by
        have hlt' := Nat.mod_lt (i.1 + k) (Nat.succ_pos m)
        omega
      have hmod_lt : (i.1 + k) % (m + 1) + 1 < m + 1 := by omega
      have hsum_mod : ((i.1 + k) + 1) % (m + 1) = ((i.1 + k) % (m + 1) + 1) % (m + 1) := by
        conv_lhs => rw [Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      rw [← Nat.add_assoc, hsum_mod, Nat.mod_eq_of_lt hmod_lt]

private lemma coe_finRotate_pow {d : ℕ} (hd : 1 ≤ d) (k : ℕ) (i : Fin d) :
    (((finRotate d) ^ k) i).1 = (i.1 + k) % d := by
  cases d with
  | zero => omega
  | succ m => exact coe_finRotate_pow_succ m k i

private lemma finRotate_pow_self (d : ℕ) : (finRotate d) ^ d = 1 := by
  cases d with
  | zero => ext x; exact Fin.elim0 x
  | succ m =>
    ext i
    rw [coe_finRotate_pow (Nat.succ_pos m), Equiv.Perm.one_apply, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]

private lemma coe_finRotate_inv_pow {d : ℕ} (hd : 1 ≤ d) {k : ℕ} (hk : k ≤ d) (i : Fin d) :
    (((finRotate d)⁻¹ ^ k) i).1 = (i.1 + (d - k)) % d := by
  have heq : ((finRotate d)⁻¹ ^ k) i = ((finRotate d) ^ (d - k)) i := by
    apply ((finRotate d) ^ k).injective
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hk,
      finRotate_pow_self, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply]
  rw [heq, coe_finRotate_pow hd]

private lemma list_prod_range_ite_unique {M : Type*} [Monoid M] (n k₀ : ℕ) (hk₀ : k₀ < n)
    (b : M) :
    ((List.range n).map (fun k ↦ if k = k₀ then b else 1)).prod = b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    by_cases hkn : k₀ = n
    · subst hkn
      have hleft : ((List.range k₀).map (fun k ↦ if k = k₀ then b else 1)).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        have hne : k ≠ k₀ := Nat.ne_of_lt (List.mem_range.mp hk)
        simp [hne]
      simp [hleft]
    · have hlt : k₀ < n := by omega
      rw [ih hlt, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hkn), mul_one]

private lemma spinal_wreathPair_pow_self {d : ℕ} (hd : 1 ≤ d) (b : TreeAut (Fin d)) :
    (wreathPair (fun i : Fin d ↦ if i.1 + 1 = d then b else 1) (finRotate d)) ^ d =
      wreathPair (fun _ ↦ b) 1 := by
  rw [wreathPair_pow_eq, finRotate_pow_self]
  congr 1
  funext i
  let k₀ := (i.1 + 1) % d
  have hk₀ : k₀ < d := Nat.mod_lt _ hd
  have hmap :
      (List.range d).map
        (fun k ↦ if (((finRotate d)⁻¹ ^ k) i).1 + 1 = d then b else 1) =
      (List.range d).map (fun k ↦ if k = k₀ then b else 1) := by
    refine List.map_congr_left fun k hk ↦ ?_
    have hkd : k < d := List.mem_range.mp hk
    rw [coe_finRotate_inv_pow hd (le_of_lt hkd)]
    have hiff : (i.1 + (d - k)) % d + 1 = d ↔ k = k₀ := by
      have hi : i.1 < d := i.2
      dsimp [k₀]
      by_cases h1 : i.1 + 1 = d
      · have hmod0 : (i.1 + 1) % d = 0 := by rw [h1, Nat.mod_self]
        rw [hmod0]
        by_cases hk0 : k = 0
        · subst hk0
          have h2 : (i.1 + (d - 0)) % d = i.1 := by
            rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          omega
        · have hdecomp : i.1 + (d - k) = d + (i.1 - k) := by omega
          have hmod_eq : (i.1 + (d - k)) % d = i.1 - k := by
            rw [hdecomp, Nat.add_comm d, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
      · have hmod1 : (i.1 + 1) % d = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod1]
        by_cases hkle : k ≤ i.1
        · have hdecomp : i.1 + (d - k) = d + (i.1 - k) := by omega
          have hmod_eq : (i.1 + (d - k)) % d = i.1 - k := by
            rw [hdecomp, Nat.add_comm d, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have hmod_eq : (i.1 + (d - k)) % d = i.1 + (d - k) := Nat.mod_eq_of_lt (by omega)
          omega
    by_cases hk_eq : k = k₀
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hk_eq) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hk_eq h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hk_eq),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk_eq)]
  rw [hmap, list_prod_range_ite_unique d k₀ hk₀ b]

/-- The $d$-th power of `addingMachine d` fixes the first level and acts as `addingMachine d` on
every first-level subtree: $t^d = (t, \dots, t)$. -/
theorem addingMachine_pow_self {d : ℕ} (hd : 1 ≤ d) :
    (addingMachine d) ^ d = wreathPair (fun _ ↦ addingMachine d) 1 := by
  conv_lhs => rw [addingMachine_eq_wreathPair]
  exact spinal_wreathPair_pow_self hd (addingMachine d)

private def wreathPairConstHom (X : Type*) : TreeAut X →* TreeAut X where
  toFun g := wreathPair (fun _ ↦ g) 1
  map_one' := wreathPair_one
  map_mul' g₁ g₂ := by simp [wreathPair_mul]

private lemma zpow_mul_apply_cons_of_pow_self {d : ℕ} {g b : TreeAut (Fin d)}
    (hpow : g ^ d = wreathPair (fun _ ↦ b) 1) (k : ℤ) (x : Fin d) (w : List (Fin d)) :
    (g ^ ((d : ℤ) * k)) (x :: w) = x :: (b ^ k) w := by
  have hzpow : g ^ ((d : ℤ) * k) = wreathPair (fun _ ↦ b ^ k) 1 := by
    rw [zpow_mul, zpow_natCast, hpow]
    exact ((wreathPairConstHom (Fin d)).map_zpow b k).symm
  rw [hzpow, wreathPair_cons, Equiv.Perm.one_apply]

/-- The $d$-ary adding machine `addingMachine d` is spherically transitive for every $d \ge 1$. -/
theorem isSphericallyTransitive_addingMachine {d : ℕ} (hd : 1 ≤ d) :
    (addingMachine d).IsSphericallyTransitive := by
  let t := addingMachine d
  let z₀ : Fin d := ⟨0, hd⟩
  have hreach : ∀ (n : ℕ) (u v : List.Vector (Fin d) n), ∃ k : ℤ, (t ^ k) u.1 = v.1 := by
    intro n
    induction n with
    | zero =>
      intro u v
      exact ⟨0, by rw [zpow_zero, TreeAut.one_apply, List.Vector.eq_of_length_zero rfl u v]⟩
    | succ n ih =>
      suffices hzero : ∀ w : List.Vector (Fin d) (n + 1),
          ∃ k : ℤ, (t ^ k) (List.replicate (n + 1) z₀) = w.1 by
        intro u v
        obtain ⟨ku, hku⟩ := hzero u
        obtain ⟨kv, hkv⟩ := hzero v
        refine ⟨kv - ku, ?_⟩
        rw [← hku, ← TreeAut.mul_apply, ← zpow_add, sub_add_cancel, hkv]
      intro w
      obtain ⟨x, u, rfl⟩ := List.Vector.exists_eq_cons w
      let g₁ := t ^ x.1
      have hhead : g₁.firstLevelPerm z₀ = x := by
        rw [TreeAut.firstLevelPerm_pow, firstLevelPerm_addingMachine]
        ext
        rw [coe_finRotate_pow hd, show z₀.1 = 0 from rfl, Nat.zero_add, Nat.mod_eq_of_lt x.2]
      let u₁ : List.Vector (Fin d) n :=
        ⟨g₁.restrictLetter z₀ (List.replicate n z₀), by simp [TreeAut.length_apply]⟩
      obtain ⟨k, hk⟩ := ih u₁ u
      refine ⟨(d : ℤ) * k + (x.1 : ℤ), ?_⟩
      rw [zpow_add, zpow_natCast, TreeAut.mul_apply, List.replicate_succ, TreeAut.apply_cons,
        hhead, zpow_mul_apply_cons_of_pow_self (addingMachine_pow_self hd), hk]
      rfl
  rw [TreeAut.isSphericallyTransitive_iff]
  intro n
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨k, hk⟩ := hreach n u v
  refine ⟨⟨t ^ k, k, rfl⟩, Subtype.ext ?_⟩
  exact hk

end AddingMachine

/-! ### 3. Spinal Full-Cycle Sequences and Cyclic Renormalization -/

section Renormalization

private lemma exists_paperConj_eq_finRotate_fixing_last {d : ℕ} (hd : 2 ≤ d)
    {σ : Equiv.Perm (Fin d)} (hcycle : σ.IsCycle) (hcard : σ.support.card = d) :
    ∃ α : Equiv.Perm (Fin d), α ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩ ∧
      paperConj σ α = finRotate d := by
  have hct_σ : σ.cycleType = {d} := by rw [hcycle.cycleType, hcard]
  have hct_rot : (finRotate d).cycleType = {d} := cycleType_finRotate_of_le hd
  have hconj : IsConj σ (finRotate d) :=
    Equiv.Perm.isConj_iff_cycleType_eq.mpr (hct_σ.trans hct_rot.symm)
  obtain ⟨β, hβ⟩ := isConj_iff_exists_paperConj.mp hconj
  let last : Fin d := ⟨d - 1, by omega⟩
  let y : Fin d := β⁻¹ last
  let r : ℕ := d - 1 - y.1
  have hy_pow : ((finRotate d) ^ r) y = last := by
    ext
    rw [coe_finRotate_pow (by omega), show y.1 + r = d - 1 by omega,
      Nat.mod_eq_of_lt (show d - 1 < d by omega)]
  let α : Equiv.Perm (Fin d) := β * ((finRotate d) ^ r)⁻¹
  refine ⟨α, ?_, ?_⟩
  · have hinv : ((finRotate d) ^ r)⁻¹ last = y := by
      apply ((finRotate d) ^ r).injective
      simp [hy_pow]
    calc α last = β (((finRotate d) ^ r)⁻¹ last) := rfl
      _ = β (β⁻¹ last) := by rw [hinv]
      _ = last := by simp
  · rw [show α = β * ((finRotate d) ^ r)⁻¹ from rfl, paperConj_mul_right, hβ, paperConj_def,
      inv_inv]
    calc (finRotate d) ^ r * finRotate d * ((finRotate d) ^ r)⁻¹
        = (finRotate d) ^ (r + 1) * ((finRotate d) ^ r)⁻¹ := by rw [pow_succ]
      _ = finRotate d * (finRotate d) ^ r * ((finRotate d) ^ r)⁻¹ := by rw [pow_succ']
      _ = finRotate d := by simp [mul_assoc]

/-- Any tree automorphism $a_0 \in \mathrm{Aut}\,\mathcal{T}$ defined by a spinal recursion
$a_k = (1, \dots, 1, a_{k+1})\sigma_k$ where every $\sigma_k$ is a cycle of full length $d$
is spherically transitive. -/
theorem isSphericallyTransitive_of_spinal_fullCycle_seq {d : ℕ} (hd : 2 ≤ d)
    (a : ℕ → TreeAut (Fin d)) (σ : ℕ → Equiv.Perm (Fin d))
    (hσ : ∀ k, (σ k).IsCycle ∧ (σ k).support = Finset.univ)
    (ha : ∀ k, a k = wreathPair (fun i : Fin d ↦ if i.1 + 1 = d then a (k + 1) else 1) (σ k)) :
    (a 0).IsSphericallyTransitive := by
  have hex : ∀ k : ℕ, ∃ α : Equiv.Perm (Fin d),
      α ⟨d - 1, by omega⟩ = ⟨d - 1, by omega⟩ ∧ paperConj (σ k) α = finRotate d := by
    intro k
    have hcard : (σ k).support.card = d := by rw [(hσ k).2, Finset.card_univ, Fintype.card_fin]
    exact exists_paperConj_eq_finRotate_fixing_last hd (hσ k).1 hcard
  choose α hα_fix hα_conj using hex
  let M : TreeAut.MealyAutomaton ℕ (Fin d) := ⟨α, fun k _ ↦ k + 1⟩
  let x : ℕ → TreeAut (Fin d) := M.toTreeAut
  have hx_eq : ∀ k : ℕ, x k = wreathPair (fun _ ↦ x (k + 1)) (α k) := by
    intro k
    rw [show x k = M.toTreeAut k from rfl, TreeAut.MealyAutomaton.toTreeAut_eq_wreathMk,
      wreathPair_eq_wreathMk]
  have hconj_step : ∀ k : ℕ,
      paperConj (a k) (x k) =
        wreathPair (fun i : Fin d ↦ if i.1 + 1 = d then paperConj (a (k + 1)) (x (k + 1)) else 1)
          (finRotate d) := by
    intro k
    rw [ha k, hx_eq k, wreathPair_conj]
    have hrot : (α k)⁻¹ * σ k * α k = finRotate d := by
      simpa [paperConj_def] using hα_conj k
    rw [hrot]
    congr 1
    funext i
    have hiff : (α k i).1 + 1 = d ↔ i.1 + 1 = d := by
      let last : Fin d := ⟨d - 1, by omega⟩
      have hl1 : (α k i).1 + 1 = d ↔ α k i = last :=
        ⟨fun h ↦ Fin.ext (by dsimp [last]; omega), fun h ↦ by rw [h]; dsimp [last]; omega⟩
      have hl2 : i.1 + 1 = d ↔ i = last :=
        ⟨fun h ↦ Fin.ext (by dsimp [last]; omega), fun h ↦ by rw [h]; dsimp [last]; omega⟩
      have hfix' : α k last = last := hα_fix k
      rw [hl1, hl2]
      constructor
      · intro h
        apply (α k).injective
        rw [h, hfix']
      · intro h
        rw [h, hfix']
    by_cases hi : i.1 + 1 = d
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hiff.mpr hi) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h), paperConj_def]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hiff.mp h) hi),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi), mul_one, inv_mul_cancel]
  have hportrait : ∀ (u : List (Fin d)) (k : ℕ),
      vertexLabel (paperConj (a k) (x k)) u = vertexLabel (addingMachine d) u := by
    intro u
    induction u with
    | nil =>
      intro k
      rw [vertexLabel_nil, vertexLabel_nil, hconj_step k, firstLevelPerm_wreathPair,
        firstLevelPerm_addingMachine]
    | cons y v ih =>
      intro k
      rw [hconj_step k, vertexLabel_wreathPair_cons,
        addingMachine_eq_wreathPair, vertexLabel_wreathPair_cons]
      by_cases hy : (finRotate d y).1 + 1 = d
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
        exact ih (k + 1)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]
  have hconj0 : paperConj (a 0) (x 0) = addingMachine d :=
    eq_of_forall_vertexLabel_eq (fun u ↦ hportrait u 0)
  have ha0 : a 0 = x 0 * addingMachine d * (x 0)⁻¹ := by
    rw [← hconj0, paperConj_def, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc,
      mul_inv_cancel, mul_one]
  rw [ha0]
  exact (isSphericallyTransitive_addingMachine (by omega)).conj (x 0)

private lemma exists_paperConj_firstLevelPerm_eq_finRotate {d : ℕ} (hd : 2 ≤ d)
    {g : TreeAut (Fin d)} (hg : g.IsSphericallyTransitive) :
    ∃ α : Equiv.Perm (Fin d), paperConj g.firstLevelPerm α = finRotate d := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hcyc1 : (TreeAut.levelHom 1 g).IsCycleOn Set.univ := hg.isCycleOn_univ 1
  have himg : List.Vector.singletonEquiv.symm '' (Set.univ : Set (List.Vector (Fin d) 1)) =
      Set.univ := by
    ext x
    refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨List.Vector.singletonEquiv x, trivial, ?_⟩⟩
    exact List.Vector.singletonEquiv.symm_apply_apply x
  have hcyc_first : g.firstLevelPerm.IsCycleOn Set.univ := by
    rw [TreeAut.firstLevelPerm_def, Equiv.permCongr_symm, ← himg]
    exact hcyc1.permCongr List.Vector.singletonEquiv.symm
  obtain ⟨hcycle, hcard⟩ :=
    (Equiv.Perm.isCycleOn_univ_iff_isCycle_and_card_support g.firstLevelPerm).mp hcyc_first
  rw [Fintype.card_fin] at hcard
  obtain ⟨α, _, hα⟩ := exists_paperConj_eq_finRotate_fixing_last hd hcycle hcard
  exact ⟨α, hα⟩

private noncomputable def chooseConjFinRotate (d : ℕ) (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin d) := by
  classical
  exact if h : ∃ α : Equiv.Perm (Fin d), paperConj σ α = finRotate d then h.choose else 1

private lemma chooseConjFinRotate_spec {d : ℕ} (hd : 2 ≤ d) {g : TreeAut (Fin d)}
    (hg : g.IsSphericallyTransitive) :
    paperConj g.firstLevelPerm (chooseConjFinRotate d g.firstLevelPerm) = finRotate d := by
  classical
  have hex := exists_paperConj_firstLevelPerm_eq_finRotate hd hg
  rw [chooseConjFinRotate, dite_eq_left hex]
  exact hex.choose_spec

private def prefixProd {d : ℕ} (hd : 1 ≤ d) (f : Fin d → TreeAut (Fin d)) :
    ℕ → TreeAut (Fin d)
  | 0 => 1
  | r + 1 => f ⟨r % d, Nat.mod_lt r hd⟩ * prefixProd hd f r

private def straightenVec {d : ℕ} (hd : 1 ≤ d) (f : Fin d → TreeAut (Fin d))
    (x₁ : TreeAut (Fin d)) (i : Fin d) : TreeAut (Fin d) :=
  if i.1 + 1 = d then x₁ else prefixProd hd f (i.1 + 1) * x₁

private lemma finRotate_inv_zero {d : ℕ} (hd : 1 ≤ d) :
    ((finRotate d)⁻¹ ⟨0, hd⟩).1 + 1 = d := by
  have h := coe_finRotate_inv_pow hd (k := 1) hd ⟨0, hd⟩
  simp only [pow_one, Nat.zero_add] at h
  have hlt : d - 1 < d := by omega
  rw [h, Nat.mod_eq_of_lt hlt]
  omega

private lemma finRotate_inv_succ {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : r + 1 < d) :
    (finRotate d)⁻¹ ⟨r + 1, hr⟩ = ⟨r, by omega⟩ := by
  apply (finRotate d).injective
  rw [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  ext
  have h := coe_finRotate_pow hd 1 ⟨r, by omega⟩
  simpa [pow_one, Nat.mod_eq_of_lt hr] using h.symm

private lemma paperConj_wreathPair_straightenVec {d : ℕ} (hd : 2 ≤ d)
    (f : Fin d → TreeAut (Fin d)) (x₁ : TreeAut (Fin d)) :
    paperConj (wreathPair f (finRotate d))
        (wreathPair (straightenVec (by omega) f x₁) 1) =
      wreathPair
        (fun i : Fin d ↦ if i.1 + 1 = d then paperConj (prefixProd (by omega) f d) x₁ else 1)
        (finRotate d) := by
  have hd1 : 1 ≤ d := by omega
  rw [wreathPair_conj]
  simp only [Equiv.Perm.one_apply, inv_one, one_mul, mul_one]
  congr 1
  funext i
  by_cases hi : i.1 + 1 = d
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    have hci : straightenVec hd1 f x₁ i = x₁ := by
      dsimp [straightenVec]
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hi h)
    obtain ⟨r, hr⟩ : ∃ r : ℕ, d = r + 2 := ⟨d - 2, by omega⟩
    have hr_lt : r + 1 < d := by omega
    have hi_eq : i = ⟨r + 1, hr_lt⟩ := Fin.ext (by dsimp; omega)
    have hinv_i : (finRotate d)⁻¹ i = ⟨r, by omega⟩ := by
      subst hi_eq
      exact finRotate_inv_succ hd1 hr_lt
    have hnot : ¬ ((finRotate d)⁻¹ i).1 + 1 = d := by
      rw [hinv_i]
      intro h
      have hv : (⟨r, by omega⟩ : Fin d).1 = r := rfl
      omega
    have hcinv : straightenVec hd1 f x₁ ((finRotate d)⁻¹ i) =
        prefixProd hd1 f (r + 1) * x₁ := by
      change (if ((finRotate d)⁻¹ i).1 + 1 = d then x₁
        else prefixProd hd1 f (((finRotate d)⁻¹ i).1 + 1) * x₁) = _
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hinv_i]
    have hpref : f i * prefixProd hd1 f (r + 1) = prefixProd hd1 f d := by
      have hr2 : d = (r + 1) + 1 := by omega
      have hsplit : prefixProd hd1 f d =
          f ⟨(r + 1) % d, Nat.mod_lt (r + 1) hd1⟩ * prefixProd hd1 f (r + 1) := by
        have hp : prefixProd hd1 f ((r + 1) + 1) =
            f ⟨(r + 1) % d, Nat.mod_lt (r + 1) hd1⟩ * prefixProd hd1 f (r + 1) := rfl
        rw [← hp]
        exact congrArg (prefixProd hd1 f) hr2
      rw [hsplit]
      congr 2
      ext
      change i.1 = (r + 1) % d
      rw [hi_eq, Nat.mod_eq_of_lt hr_lt]
    rw [hci, hcinv, paperConj_def, mul_assoc x₁⁻¹ (f i) _, mul_assoc x₁⁻¹ _ x₁]
    rw [← mul_assoc (f i) _ x₁, hpref, ← mul_assoc]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    have hci : straightenVec hd1 f x₁ i = f i * prefixProd hd1 f i.1 * x₁ := by
      change (if i.1 + 1 = d then x₁ else prefixProd hd1 f (i.1 + 1) * x₁) = _
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      have hidx : (⟨i.1 % d, Nat.mod_lt i.1 hd1⟩ : Fin d) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.2)
      change f ⟨i.1 % d, Nat.mod_lt i.1 hd1⟩ * prefixProd hd1 f i.1 * x₁ = _
      rw [hidx]
    cases hval : i.1 with
    | zero =>
      have hi0 : i = ⟨0, hd1⟩ := Fin.ext hval
      have hinv0 : ((finRotate d)⁻¹ i).1 + 1 = d := by
        subst hi0
        exact finRotate_inv_zero hd1
      have hcinv : straightenVec hd1 f x₁ ((finRotate d)⁻¹ i) = x₁ := by
        change (if ((finRotate d)⁻¹ i).1 + 1 = d then x₁
          else prefixProd hd1 f (((finRotate d)⁻¹ i).1 + 1) * x₁) = x₁
        exact ite_eq_left_iff.mpr (fun h ↦ absurd hinv0 h)
      change (straightenVec hd1 f x₁ i)⁻¹ * f i *
          straightenVec hd1 f x₁ ((finRotate d)⁻¹ i) = 1
      rw [hci, hval, hcinv]
      simp [prefixProd, mul_assoc]
    | succ r =>
      have hr_lt : r + 1 < d := by rw [← hval]; exact i.2
      have hi_eq : i = ⟨r + 1, hr_lt⟩ := Fin.ext hval
      have hinv_r : (finRotate d)⁻¹ i = ⟨r, by omega⟩ := by
        subst hi_eq
        exact finRotate_inv_succ hd1 hr_lt
      have hnot : ¬ ((finRotate d)⁻¹ i).1 + 1 = d := by
        rw [hinv_r]
        change ¬ (r + 1 = d)
        omega
      have hcinv : straightenVec hd1 f x₁ ((finRotate d)⁻¹ i) =
          prefixProd hd1 f (r + 1) * x₁ := by
        change (if ((finRotate d)⁻¹ i).1 + 1 = d then x₁
          else prefixProd hd1 f (((finRotate d)⁻¹ i).1 + 1) * x₁) = _
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), hinv_r]
      change (straightenVec hd1 f x₁ i)⁻¹ * f i *
          straightenVec hd1 f x₁ ((finRotate d)⁻¹ i) = 1
      rw [hci, hval, hcinv]
      simp [mul_assoc]

private lemma isSphericallyTransitive_of_spinal_self {d : ℕ} (hd : 1 ≤ d) {b : TreeAut (Fin d)}
    (hg : (wreathPair (fun i : Fin d ↦ if i.1 + 1 = d then b else 1)
      (finRotate d)).IsSphericallyTransitive) :
    b.IsSphericallyTransitive := by
  let g := wreathPair (fun i : Fin d ↦ if i.1 + 1 = d then b else 1) (finRotate d)
  have hpow : g ^ d = wreathPair (fun _ ↦ b) 1 := spinal_wreathPair_pow_self hd b
  let z₀ : Fin d := ⟨0, hd⟩
  rw [TreeAut.isSphericallyTransitive_iff] at hg ⊢
  intro n
  refine ⟨fun u v ↦ ?_⟩
  let u' : List.Vector (Fin d) (n + 1) := ⟨z₀ :: u.1, by simp⟩
  let v' : List.Vector (Fin d) (n + 1) := ⟨z₀ :: v.1, by simp⟩
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (hg (n + 1)).exists_smul_eq u' v'
  have hm_list : (g ^ m) (z₀ :: u.1) = z₀ :: v.1 := congrArg Subtype.val hm
  have hhead : ((finRotate d) ^ m) z₀ = z₀ := by
    have hcons := TreeAut.apply_cons (g ^ m) z₀ u.1
    rw [hm_list, TreeAut.firstLevelPerm_zpow, show g.firstLevelPerm = finRotate d from
      firstLevelPerm_wreathPair _ _] at hcons
    exact (List.cons.inj hcons).1.symm
  have hd_pos : (0 : ℤ) < (d : ℤ) := by omega
  let r : ℕ := (m % (d : ℤ)).toNat
  have hr_lt : r < d := by
    have h1 : m % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos m hd_pos
    have h2 : 0 ≤ m % (d : ℤ) := Int.emod_nonneg m (by omega)
    omega
  have hr_cast : (r : ℤ) = m % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
  let q : ℤ := m / (d : ℤ)
  have hm_decomp : m = (d : ℤ) * q + (r : ℤ) := by
    rw [hr_cast]
    exact (Int.mul_ediv_add_emod m (d : ℤ)).symm
  have hrot_d : (finRotate d) ^ (d : ℤ) = 1 := by
    rw [zpow_natCast, finRotate_pow_self]
  have hr_zero : r = 0 := by
    have h1 : ((finRotate d) ^ r) z₀ = z₀ := by
      calc ((finRotate d) ^ r) z₀
          = ((finRotate d) ^ (r : ℤ)) (((finRotate d) ^ ((d : ℤ) * q)) z₀) := by
            rw [zpow_mul, hrot_d, one_zpow, Equiv.Perm.one_apply, zpow_natCast]
        _ = ((finRotate d) ^ m) z₀ := by
            rw [← Equiv.Perm.mul_apply, ← zpow_add, add_comm, ← hm_decomp]
        _ = z₀ := hhead
    have hval := congrArg Fin.val h1
    rw [coe_finRotate_pow hd, show z₀.1 = 0 from rfl, Nat.zero_add, Nat.mod_eq_of_lt hr_lt] at hval
    exact hval
  have hm_eq : m = (d : ℤ) * q := by simpa [hr_zero] using hm_decomp
  rw [hm_eq, zpow_mul_apply_cons_of_pow_self hpow] at hm_list
  have htail : (b ^ q) u.1 = v.1 := (List.cons.inj hm_list).2
  exact ⟨⟨b ^ q, q, rfl⟩, Subtype.ext htail⟩

private noncomputable def renormApprox (d : ℕ) (hd : 1 ≤ d) :
    ℕ → TreeAut (Fin d) → TreeAut (Fin d)
  | 0, _ => 1
  | n + 1, g =>
    let α := chooseConjFinRotate d g.firstLevelPerm
    let g' := paperConj g (rootedPermHom α)
    let f := fun y ↦ g'.restrictLetter (g'.firstLevelPerm.symm y)
    let g₁ := prefixProd hd f d
    rootedPermHom α * wreathPair (straightenVec hd f (renormApprox d hd n g₁)) 1

private lemma renormApprox_coherent {d : ℕ} (hd : 1 ≤ d) :
    ∀ ⦃m n : ℕ⦄ (g : TreeAut (Fin d)) ⦃w : List (Fin d)⦄, m ≤ n → w.length ≤ m →
      renormApprox d hd n g w = renormApprox d hd m g w := by
  intro m
  induction m with
  | zero =>
    intro n g w _ hw
    have hnil : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    subst hnil
    simp
  | succ m ih =>
    intro n g w hmn hw
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [show m + 1 + n = (m + n) + 1 by omega]
    cases w with
    | nil => simp
    | cons y u =>
      have hu : u.length ≤ m := Nat.le_of_succ_le_succ hw
      simp only [renormApprox, rootedPermHom_apply, wreathPair_mul, Pi.one_apply, one_mul,
        mul_one, wreathPair_cons]
      congr 1
      dsimp [straightenVec]
      split_ifs with hy
      · exact ih _ (by omega) hu
      · simp only [TreeAut.mul_apply]
        congr 1
        exact ih _ (by omega) hu

private lemma renormApprox_spec {d : ℕ} (hd : 2 ≤ d) :
    ∀ (n : ℕ) {g : TreeAut (Fin d)}, g.IsSphericallyTransitive →
      ∀ ⦃w : List (Fin d)⦄, w.length ≤ n →
        paperConj g (renormApprox d (by omega) n g) w = addingMachine d w := by
  have hd1 : 1 ≤ d := by omega
  intro n
  induction n with
  | zero =>
    intro g _ w hw
    have hnil : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    subst hnil
    simp
  | succ n ih =>
    intro g hg w hw
    cases w with
    | nil => simp
    | cons y u =>
      have hu : u.length ≤ n := Nat.le_of_succ_le_succ hw
      let α := chooseConjFinRotate d g.firstLevelPerm
      let g' := paperConj g (rootedPermHom α)
      let f := fun z ↦ g'.restrictLetter (g'.firstLevelPerm.symm z)
      let g₁ := prefixProd hd1 f d
      have hα : paperConj g.firstLevelPerm α = finRotate d := chooseConjFinRotate_spec hd hg
      have hg'_first : g'.firstLevelPerm = finRotate d := by
        dsimp [g']
        rw [paperConj_def, TreeAut.firstLevelPerm_mul, TreeAut.firstLevelPerm_mul,
          TreeAut.firstLevelPerm_inv, firstLevelPerm_rootedPermHom, ← paperConj_def]
        exact hα
      have hg'_eq : g' = wreathPair f (finRotate d) := by
        have hrec := wreathPair_firstLevelPerm_inv g'
        have hf_eq : (fun z ↦ g'.restrictLetter (g'.firstLevelPerm.symm z)) = f := rfl
        calc g' = wreathPair (fun z ↦ g'.restrictLetter (g'.firstLevelPerm.symm z))
              g'.firstLevelPerm := hrec.symm
          _ = wreathPair f (finRotate d) := by rw [hf_eq, hg'_first]
      have hg'_st : g'.IsSphericallyTransitive := by
        have h : g' = (rootedPermHom α)⁻¹ * g * ((rootedPermHom α)⁻¹)⁻¹ := by
          simp [g', paperConj_def]
        rw [h]
        exact hg.conj (rootedPermHom α)⁻¹
      have hg''_st : (wreathPair (fun i : Fin d ↦ if i.1 + 1 = d then g₁ else 1)
          (finRotate d)).IsSphericallyTransitive := by
        have hconj1 := paperConj_wreathPair_straightenVec hd f 1
        rw [paperConj_one_right, ← hg'_eq] at hconj1
        have h : wreathPair (fun i : Fin d ↦ if i.1 + 1 = d then g₁ else 1) (finRotate d) =
            (wreathPair (straightenVec hd1 f 1) 1)⁻¹ * g' *
              ((wreathPair (straightenVec hd1 f 1) 1)⁻¹)⁻¹ := by
          rw [← hconj1, paperConj_def, inv_inv]
        rw [h]
        exact hg'_st.conj _
      have hg₁_st : g₁.IsSphericallyTransitive := isSphericallyTransitive_of_spinal_self hd1 hg''_st
      have hconj_n : paperConj g (renormApprox d hd1 (n + 1) g) =
          wreathPair
            (fun i : Fin d ↦
              if i.1 + 1 = d then paperConj g₁ (renormApprox d hd1 n g₁) else 1)
            (finRotate d) := by
        change paperConj g (rootedPermHom α *
          wreathPair (straightenVec hd1 f (renormApprox d hd1 n g₁)) 1) = _
        rw [paperConj_mul_right, show paperConj g (rootedPermHom α) = g' from rfl, hg'_eq]
        exact paperConj_wreathPair_straightenVec hd f (renormApprox d hd1 n g₁)
      rw [hconj_n, wreathPair_cons]
      conv_rhs => rw [addingMachine_eq_wreathPair, wreathPair_cons]
      congr 1
      by_cases hy : (finRotate d y).1 + 1 = d
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
        exact ih hg₁_st hu
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hy)]

private lemma subsingleton_treeAut_fin_one : Subsingleton (TreeAut (Fin 1)) :=
  ⟨fun g h ↦ TreeAut.ext fun w ↦ by
    refine List.ext_getElem (by simp [TreeAut.length_apply]) fun k _ _ ↦ ?_
    exact Subsingleton.elim _ _⟩

/-- An automorphism $a \in \mathrm{Aut}\,\mathcal{T}$ on the $d$-adic tree ($d \ge 1$) is
spherically transitive if and only if it is a right-conjugate $t^x$ of `addingMachine d`. -/
theorem isSphericallyTransitive_iff_exists_paperConj_addingMachine {d : ℕ} (hd : 1 ≤ d)
    (a : TreeAut (Fin d)) :
    a.IsSphericallyTransitive ↔ ∃ x : TreeAut (Fin d), paperConj (addingMachine d) x = a := by
  refine ⟨fun ha ↦ ?_, ?_⟩
  · by_cases hd2 : 2 ≤ d
    · have hd1 : 1 ≤ d := hd
      let y := limitTreeAut (fun n ↦ renormApprox d hd1 n a) (fun m n w hmn hw ↦
        renormApprox_coherent hd1 a hmn hw)
      have hy_conj : paperConj a y = addingMachine d := by
        ext1 w
        let n := w.length
        have hy_w : y w = renormApprox d hd1 n a w :=
          limitTreeAut_apply _ _ w
        have hy_t : y (addingMachine d w) = renormApprox d hd1 n a (addingMachine d w) :=
          limitTreeAut_eq_approx_of_le _ _ (by simp [n, TreeAut.length_apply])
        have hspec := renormApprox_spec hd2 n ha (w := w) le_rfl
        have hcomm : a (renormApprox d hd1 n a w) =
            renormApprox d hd1 n a (addingMachine d w) := by
          calc a (renormApprox d hd1 n a w)
              = renormApprox d hd1 n a (paperConj a (renormApprox d hd1 n a) w) := by
                simp [paperConj_def, mul_assoc]
            _ = renormApprox d hd1 n a (addingMachine d w) := by rw [hspec]
        calc paperConj a y w = y⁻¹ (a (y w)) := by simp [paperConj_def, mul_assoc]
          _ = y⁻¹ (a (renormApprox d hd1 n a w)) := by rw [hy_w]
          _ = y⁻¹ (renormApprox d hd1 n a (addingMachine d w)) := by rw [hcomm]
          _ = y⁻¹ (y (addingMachine d w)) := by rw [← hy_t]
          _ = addingMachine d w := by simp
      refine ⟨y⁻¹, ?_⟩
      rw [← hy_conj, paperConj_def, paperConj_def, inv_inv, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one]
    · have hd_eq : d = 1 := by omega
      subst hd_eq
      have := subsingleton_treeAut_fin_one
      exact ⟨1, Subsingleton.elim _ _⟩
  · rintro ⟨x, rfl⟩
    have heq : paperConj (addingMachine d) x = x⁻¹ * addingMachine d * (x⁻¹)⁻¹ := by
      simp [paperConj_def]
    rw [heq]
    exact (isSphericallyTransitive_addingMachine hd).conj x⁻¹

/-- An automorphism $a \in \mathrm{Aut}\,\mathcal{T}$ on the $d$-adic tree ($d \ge 1$) is
spherically transitive if and only if it is conjugate to `addingMachine d`. -/
theorem isSphericallyTransitive_iff_isConj_addingMachine {d : ℕ} (hd : 1 ≤ d)
    (a : TreeAut (Fin d)) :
    a.IsSphericallyTransitive ↔ IsConj a (addingMachine d) := by
  rw [isSphericallyTransitive_iff_exists_paperConj_addingMachine hd, isConj_comm,
    isConj_iff_exists_paperConj]

end Renormalization

/-! ### 4. Products of Spherically Transitive Automorphisms -/

section ProductOfSphericallyTransitive

/-- Every product $g = u u'$ of two spherically transitive automorphisms on the $d$-adic tree
($d \ge 1$) is a commutator of the form $[t^a, b]$ with $t = \mathrm{addingMachine}\;d$. -/
theorem exists_paperComm_addingMachine_of_mul_isSphericallyTransitive {d : ℕ} (hd : 1 ≤ d)
    {g u u' : TreeAut (Fin d)} (hg : g = u * u') (hu : u.IsSphericallyTransitive)
    (hu' : u'.IsSphericallyTransitive) :
    ∃ a b : TreeAut (Fin d), g = paperComm (paperConj (addingMachine d) a) b := by
  let t := addingMachine d
  obtain ⟨x, rfl⟩ := (isSphericallyTransitive_iff_exists_paperConj_addingMachine hd u).mp hu
  obtain ⟨y, rfl⟩ := (isSphericallyTransitive_iff_exists_paperConj_addingMachine hd u').mp hu'
  obtain ⟨z, hz⟩ := exists_paperConj_inv_eq_self t
  have hzt : z⁻¹ * t * z = t⁻¹ := by
    calc z⁻¹ * t * z = (z⁻¹ * t⁻¹ * z)⁻¹ := by simp [mul_assoc]
      _ = (paperConj t⁻¹ z)⁻¹ := by rw [paperConj_def]
      _ = t⁻¹ := by rw [hz]
  refine ⟨z * x, x⁻¹ * z⁻¹ * y, ?_⟩
  rw [hg]
  have hp : paperConj t (z * x) = x⁻¹ * t⁻¹ * x := by
    calc paperConj t (z * x)
        = x⁻¹ * (z⁻¹ * t * z) * x := by simp [paperConj_def, mul_assoc]
      _ = x⁻¹ * t⁻¹ * x := by rw [hzt]
  have hp_inv : (paperConj t (z * x))⁻¹ = paperConj t x := by
    rw [hp]
    simp [paperConj_def, mul_assoc]
  have hq : (x⁻¹ * z⁻¹ * y)⁻¹ * paperConj t (z * x) * (x⁻¹ * z⁻¹ * y) = paperConj t y := by
    simp [paperConj_def, mul_assoc]
  calc paperConj t x * paperConj t y
      = (paperConj t (z * x))⁻¹ *
          ((x⁻¹ * z⁻¹ * y)⁻¹ * paperConj t (z * x) * (x⁻¹ * z⁻¹ * y)) := by
        rw [hp_inv, hq]
    _ = paperComm (paperConj t (z * x)) (x⁻¹ * z⁻¹ * y) := by
        simp [paperComm_def, mul_assoc]

/-- Every product $g = u u'$ of two spherically transitive automorphisms on the $d$-adic tree
($d \ge 1$) lies in the derived subgroup `commutator (TreeAut (Fin d))`. -/
theorem mem_commutator_of_mul_isSphericallyTransitive {d : ℕ} (hd : 1 ≤ d)
    {g u u' : TreeAut (Fin d)} (hg : g = u * u') (hu : u.IsSphericallyTransitive)
    (hu' : u'.IsSphericallyTransitive) :
    g ∈ commutator (TreeAut (Fin d)) := by
  obtain ⟨a, b, rfl⟩ :=
    exists_paperComm_addingMachine_of_mul_isSphericallyTransitive hd hg hu hu'
  exact paperComm_mem_commutator _ _

end ProductOfSphericallyTransitive

end Papers.arxiv_2402_08501

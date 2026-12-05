module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan Farrell, Chris Parker, "The
   connectivity of the normalising and permuting graph of a finite soluble group",
   arXiv:2411.19837, https://arxiv.org/abs/2411.19837. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Aschbacher's Fixed-Point Lemma: Abelian Case and Linear-Algebraic Core

This module provides the linear-algebraic infrastructure over $K = \overline{\mathrm{GF}(p)}$ and
the abelian $Q$ case of Aschbacher's fixed-point lemma (Theorem 36.2 of Aschbacher's
*Finite Group Theory*, cited as a preliminary lemma in Farrell and Parker (2024)):
if $p, q, r$ are distinct primes, $X$ is a group of order $r$ acting faithfully on a finite
abelian $q$-group $Q$, and $V$ is a faithful $\mathrm{GF}(p)[Q \rtimes X]$-module, then
$C_V(X) \ne 0$.

It also exports the Fermat-prime arithmetic, finite-dimensional base change to
$\overline{\mathrm{GF}(p)}$, simultaneous weight-space decomposition, and monomial-basis
endomorphism centralizer dimension formulas used by `Aschbacher.lean` for the non-abelian case.

## Main declarations

* `Nat.IsFermatPrime` (from `PaperLib.NumberTheory.Diophantine.ConsecutivePowers`) and
  `fin_zero_val_ne_zero_of_sum_sq`: sum-of-squares eigenspace obstruction.
* `aschbacher_exists_nonzero_fixed_of_abelian`: the abelian $Q$ case of Aschbacher's lemma.
* Linear-algebraic building blocks over algebraically closed fields for `Aschbacher.lean`.
-/

public section

namespace Papers.arxiv_2411_19837

open scoped MonoidAlgebra

/-! ### Section 1: Fermat Primes and Sum-of-Squares Arithmetic -/

private lemma prime_eq_two_and_fermat_of_eq_pow_add_one {q r m : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hm : 1 ≤ m) (hrm : r = q ^ m + 1) : q = 2 ∧ Nat.IsFermatPrime r := by
  have hq2 : q = 2 := by
    by_contra hne
    have hr2 : r = 2 := (Nat.Prime.even_iff hr).mp (hrm ▸ (hq.odd_of_ne_two hne).pow.add_one)
    have hqm : 2 ≤ q ^ m :=
      hq.two_le.trans (by simpa using Nat.pow_le_pow_right hq.pos hm)
    omega
  exact ⟨hq2, (Nat.isFermatPrime_iff r).mpr ⟨hr, m, hm, hq2 ▸ hrm⟩⟩

private lemma sq_sum_le_card_mul_sum_sq_nat {ι : Type*} (t : Finset ι) (a : ι → ℕ) :
    (∑ i ∈ t, a i) ^ 2 ≤ t.card * ∑ i ∈ t, (a i) ^ 2 := by
  zify
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ t, ∑ j ∈ t, ((a i : ℤ) - (a j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : ∑ i ∈ t, ∑ j ∈ t, ((a i : ℤ) - (a j : ℤ)) ^ 2 =
      2 * (t.card : ℤ) * (∑ i ∈ t, (a i : ℤ) ^ 2) - 2 * (∑ i ∈ t, (a i : ℤ)) ^ 2 := by
    have h1 : ∀ i ∈ t, ∑ j ∈ t, ((a i : ℤ) - (a j : ℤ)) ^ 2 =
        (t.card : ℤ) * (a i : ℤ) ^ 2 - 2 * (a i : ℤ) * (∑ j ∈ t, (a j : ℤ)) +
          ∑ j ∈ t, (a j : ℤ) ^ 2 := fun i _ ↦ by
      have hsub : ∀ j ∈ t, ((a i : ℤ) - (a j : ℤ)) ^ 2 =
          (a i : ℤ) ^ 2 - 2 * (a i : ℤ) * (a j : ℤ) + (a j : ℤ) ^ 2 := fun j _ ↦ by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Sum-of-squares obstruction for eigenspace dimensions of an order-$r$ automorphism acting on
a $q^m$-dimensional space with centralizer dimension equation
$r \sum a_i^2 = (q^m)^2 + r - 1$: unless $q = 2$ and $r$ is a Fermat prime, $a_0 \ne 0$. -/
theorem fin_zero_val_ne_zero_of_sum_sq {q r m : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hm : 1 ≤ m) (hnot : ¬ (q = 2 ∧ Nat.IsFermatPrime r)) {a : Fin r → ℕ}
    (hsum : ∑ i : Fin r, a i = q ^ m)
    (hsq : r * ∑ i : Fin r, (a i) ^ 2 = (q ^ m) ^ 2 + r - 1) :
    a ⟨0, hr.pos⟩ ≠ 0 := by
  classical
  intro h0
  let s : Finset (Fin r) := Finset.univ.filter fun i ↦ a i = 0
  let t : Finset (Fin r) := Finset.univ.filter fun i ↦ a i ≠ 0
  have hst_disj : Disjoint s t := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hst_union : s ∪ t = Finset.univ := by ext i; simp [s, t, em]
  have hcard : s.card + t.card = r := by
    rw [← Finset.card_union_of_disjoint hst_disj, hst_union, Finset.card_univ, Fintype.card_fin]
  have hs_pos : 1 ≤ s.card := Finset.one_le_card.mpr ⟨⟨0, hr.pos⟩, by simp [s, h0]⟩
  have hqm_ge : 2 ≤ q ^ m := hq.two_le.trans (by simpa using Nat.pow_le_pow_right hq.pos hm)
  have hsum_t : ∑ j ∈ t, a j = q ^ m := by
    rw [← hsum, ← hst_union, Finset.sum_union hst_disj]
    have hs0 : ∑ i ∈ s, a i = 0 := Finset.sum_eq_zero fun i hi ↦ (Finset.mem_filter.mp hi).2
    omega
  have hsq_t : ∑ j ∈ t, (a j) ^ 2 = ∑ i : Fin r, (a i) ^ 2 := by
    rw [← hst_union, Finset.sum_union hst_disj]
    have hs0 : ∑ i ∈ s, (a i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    omega
  have ht_pos : 1 ≤ t.card := by
    by_contra h; rw [Finset.card_eq_zero.mp (by omega : t.card = 0), Finset.sum_empty] at hsum_t
    omega
  have hCS : (q ^ m) ^ 2 ≤ t.card * ∑ j ∈ t, (a j) ^ 2 := by
    rw [← hsum_t]
    exact sq_sum_le_card_mul_sum_sq_nat t a
  have hle_r1 : s.card * ∑ j ∈ t, (a j) ^ 2 ≤ r - 1 := by
    have hsplit : s.card * ∑ j ∈ t, (a j) ^ 2 + t.card * ∑ j ∈ t, (a j) ^ 2 =
        (q ^ m) ^ 2 + r - 1 := by
      rw [← add_mul, hcard, hsq_t, hsq]
    have hr2 : 2 ≤ r := hr.two_le
    omega
  have hsum_le_sq : ∑ j ∈ t, a j ≤ ∑ j ∈ t, (a j) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ Nat.le_self_pow (by decide) (a j)
  have ht_le_sum : t.card ≤ ∑ j ∈ t, a j := by
    calc t.card = ∑ _j ∈ t, 1 := by simp
      _ ≤ ∑ j ∈ t, a j := Finset.sum_le_sum fun j hj ↦
          Nat.pos_of_ne_zero (Finset.mem_filter.mp hj).2
  have hprod : s.card * t.card ≤ r - 1 :=
    (Nat.mul_le_mul_left s.card (ht_le_sum.trans hsum_le_sq)).trans hle_r1
  have hcases : s.card = 1 ∨ t.card = 1 := by
    have hmul : (s.card - 1) * (t.card - 1) = 0 := by
      have h1 : (s.card - 1) * (t.card - 1) + s.card + t.card = s.card * t.card + 1 := by
        zify [hs_pos, ht_pos]; ring
      omega
    rcases Nat.mul_eq_zero.mp hmul with h | h <;> omega
  rcases hcases with hs1 | ht1
  · rw [hs1, one_mul] at hle_r1
    exact hnot (prime_eq_two_and_fermat_of_eq_pow_add_one hq hr hm (by omega))
  · have hs_eq : s.card = r - 1 := by omega
    rw [hs_eq] at hle_r1
    have hsq1 : ∑ j ∈ t, (a j) ^ 2 ≤ 1 :=
      (Nat.mul_le_mul_left_iff (by have := hr.two_le; omega : 0 < r - 1)).mp (by simpa using hle_r1)
    omega

/-! ### Section 2: Finite-Dimensional Reduction and Base Change to `AlgebraicClosure (ZMod p)` -/

/-- A group of prime order $r$ has a generator $x_0$ of order $r$ such that every element is a
natural-number power of $x_0$. -/
theorem exists_generator_of_prime_card {X : Type*} [Group X] {r : ℕ}
    (hr : r.Prime) (hX : Nat.card X = r) :
    ∃ x₀ : X, orderOf x₀ = r ∧ ∀ x : X, ∃ k : ℕ, x = x₀ ^ k := by
  have : Fact r.Prime := ⟨hr⟩
  have : IsCyclic X := isCyclic_of_prime_card hX
  obtain ⟨x₀, hx₀⟩ := IsCyclic.exists_generator (α := X)
  have htop : Subgroup.zpowers x₀ = ⊤ := eq_top_iff.mpr fun x _ ↦ hx₀ x
  have hord : orderOf x₀ = r := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, hX]
  refine ⟨x₀, hord, fun x ↦ ?_⟩
  obtain ⟨n, rfl⟩ := hx₀ x
  refine ⟨(n % (r : ℤ)).toNat, ?_⟩
  have hnonneg : 0 ≤ n % (r : ℤ) := Int.emod_nonneg n (ne_of_gt (Nat.cast_pos.mpr hr.pos))
  have hdiv : x₀ ^ ((r : ℤ) * (n / (r : ℤ))) = 1 := by
    rw [zpow_mul, zpow_natCast, ← hord, pow_orderOf_eq_one, one_zpow]
  calc x₀ ^ n = x₀ ^ ((r : ℤ) * (n / (r : ℤ)) + n % (r : ℤ)) := by rw [Int.mul_ediv_add_emod]
    _ = x₀ ^ (n % (r : ℤ)) := by rw [zpow_add, hdiv, one_mul]
    _ = x₀ ^ (n % (r : ℤ)).toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]

/-- Passing from a faithful $\mathrm{GF}(p)[Q \rtimes X]$-module $V$ to a faithful
finite-dimensional representation over $\overline{\mathrm{GF}(p)}$, preserving non-trivial
$X$-fixed points. -/
theorem exists_faithful_algebraicClosure_rep {p r : ℕ} [Fact p.Prime] (hr : r.Prime)
    {Q X V : Type*} [Group Q] [Finite Q] [Group X] [Finite X] (hX : Nat.card X = r)
    (φ : X →* MulAut Q) [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) (Q ⋊[φ] X) V) (hρ : Function.Injective ρ) :
    ∃ (d : ℕ) (ρK : Representation (AlgebraicClosure (ZMod p)) (Q ⋊[φ] X)
      (Fin d → AlgebraicClosure (ZMod p))),
      Function.Injective ρK ∧
      ((∃ u : Fin d → AlgebraicClosure (ZMod p),
        u ≠ 0 ∧ ∀ x : X, ρK (SemidirectProduct.inr x) u = u) →
        ∃ v : V, v ≠ 0 ∧ ∀ x : X, ρ (SemidirectProduct.inr x) v = v) := by
  classical
  let G := Q ⋊[φ] X
  have : Finite G := Finite.of_equiv (Q × X) SemidirectProduct.equivProd.symm
  have hv_ex : ∀ g : G, ∃ v : V, g ≠ 1 → ρ g v ≠ v := fun g ↦ by
    by_cases hg : g = 1
    · exact ⟨0, fun h ↦ (h hg).elim⟩
    · have hne : ρ g ≠ 1 := fun h ↦ hg (hρ (h.trans (map_one ρ).symm))
      obtain ⟨v, hv⟩ : ∃ v : V, ρ g v ≠ v := by
        by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
      exact ⟨v, fun _ ↦ hv⟩
  choose v_wit hv_wit using hv_ex
  let V₀ : Submodule (ZMod p) V :=
    Submodule.span (ZMod p) (Set.range fun p : G × G ↦ ρ p.1 (v_wit p.2))
  have : FiniteDimensional (ZMod p) V₀ :=
    FiniteDimensional.span_of_finite (ZMod p) (Set.finite_range _)
  have hV₀_inv : ∀ g : G, ∀ w ∈ V₀, ρ g w ∈ V₀ := fun g w hw ↦
    Submodule.span_induction (p := fun w _ ↦ ρ g w ∈ V₀)
      (by rintro _ ⟨⟨h, k⟩, rfl⟩; exact Submodule.subset_span ⟨⟨g * h, k⟩, by simp [map_mul]⟩)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact V₀.add_mem hx hy)
      (fun c _ _ hx ↦ by rw [map_smul]; exact V₀.smul_mem c hx) hw
  let ρ₀ : Representation (ZMod p) G V₀ :=
    { toFun := fun g ↦ (ρ g).restrict (hV₀_inv g)
      map_one' := by ext w; simp
      map_mul' := fun g h ↦ by ext w; simp [map_mul] }
  have hρ₀_inj : Function.Injective ρ₀ := by
    rw [injective_iff_map_eq_one]
    intro g hg; by_contra hg1
    have hmem : v_wit g ∈ V₀ := Submodule.subset_span ⟨⟨1, g⟩, by simp⟩
    exact hv_wit g hg1 (congrArg (fun f : Module.End (ZMod p) V₀ ↦ (f ⟨v_wit g, hmem⟩ : V)) hg)
  let K := AlgebraicClosure (ZMod p)
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  let b := Module.finBasis (ZMod p) V₀
  let d := Module.finrank (ZMod p) V₀
  let mat : G →* Matrix (Fin d) (Fin d) (ZMod p) :=
    (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ₀
  let mapMat : Matrix (Fin d) (Fin d) (ZMod p) →* Matrix (Fin d) (Fin d) K :=
    (RingHom.mapMatrix ι).toMonoidHom
  let toLinEquiv : Matrix (Fin d) (Fin d) K ≃ₐ[K] Module.End K (Fin d → K) :=
    (LinearMap.toMatrixAlgEquiv' (R := K) (n := Fin d)).symm
  let ρK : Representation K G (Fin d → K) := toLinEquiv.toMonoidHom.comp (mapMat.comp mat)
  have hρK_inj : Function.Injective ρK := fun g₁ g₂ h ↦ by
    have h1 : mapMat (mat g₁) = mapMat (mat g₂) := toLinEquiv.injective h
    exact hρ₀_inj ((LinearMap.toMatrixAlgEquiv b).injective
      (Matrix.ext fun i j ↦ ι.injective (congrFun (congrFun h1 i) j)))
  refine ⟨d, ρK, hρK_inj, ?_⟩
  rintro ⟨u, hu0, hu_fix⟩
  obtain ⟨x₀, _, hx₀_gen⟩ := exists_generator_of_prime_card hr hX
  let A : Matrix (Fin d) (Fin d) (ZMod p) := mat (SemidirectProduct.inr x₀) - 1
  have hAK_mulVec : (A.map ι).mulVec u = 0 := by
    have h1 : ((mat (SemidirectProduct.inr x₀)).map ι).mulVec u = u := hu_fix x₀
    change (ι.mapMatrix (mat (SemidirectProduct.inr x₀) - 1)).mulVec u = 0
    rw [map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact sub_eq_zero.mpr h1
  have hdetK : (ι.mapMatrix A).det = 0 := (Matrix.exists_mulVec_eq_zero_iff).mp ⟨u, hu0, hAK_mulVec⟩
  have hdet : A.det = 0 := by
    rw [← RingHom.map_det] at hdetK
    exact ι.injective (hdetK.trans (map_zero ι).symm)
  obtain ⟨w_vec, hw_vec0, hw_mulVec⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  have hfix_vec : (mat (SemidirectProduct.inr x₀)).mulVec w_vec = w_vec :=
    sub_eq_zero.mp (by simpa [A, Matrix.sub_mulVec, Matrix.one_mulVec] using hw_mulVec)
  let w₀ : V₀ := b.equivFun.symm w_vec
  have hw₀0 : w₀ ≠ 0 := fun h ↦ hw_vec0 <| by
    have h1 := congrArg b.equivFun h; rwa [LinearEquiv.apply_symm_apply, map_zero] at h1
  have hw₀_fix0 : ρ₀ (SemidirectProduct.inr x₀) w₀ = w₀ := by
    apply b.equivFun.injective
    have hlin := LinearMap.toMatrix_mulVec_repr b b (ρ₀ (SemidirectProduct.inr x₀)) w₀
    change b.equivFun (ρ₀ (SemidirectProduct.inr x₀) w₀) = b.equivFun w₀
    rw [show b.equivFun w₀ = w_vec from b.equivFun.apply_symm_apply w_vec]
    rw [show (b.repr w₀ : Fin d → ZMod p) = w_vec from b.equivFun.apply_symm_apply w_vec] at hlin
    exact hlin.symm.trans hfix_vec
  refine ⟨w₀.1, Subtype.coe_ne_coe.mpr hw₀0, fun x ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hx₀_gen x
  have hpow : ρ₀ (SemidirectProduct.inr (x₀ ^ k)) w₀ = w₀ := by
    rw [map_pow, map_pow]
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hw₀_fix0]
  exact congrArg Subtype.val hpow

/-! ### Section 3: Linear Algebra Tools over an Algebraically Closed Field -/

section AlgClosedLinearAlgebra

variable {K : Type*} [Field K]

/-- Simultaneous weight space of a representation $\sigma$ for a linear character $\chi$. -/
def weightSpace {A W : Type*} [Group A] [AddCommGroup W] [Module K W]
    (σ : Representation K A W) (χ : A →* Kˣ) : Submodule K W :=
  ⨅ a : A, Module.End.eigenspace (σ a) (χ a : K)

/-- Definitional equation for `weightSpace`. -/
theorem weightSpace_def {A W : Type*} [Group A] [AddCommGroup W] [Module K W]
    (σ : Representation K A W) (χ : A →* Kˣ) :
    weightSpace σ χ = ⨅ a : A, Module.End.eigenspace (σ a) (χ a : K) := by
  rfl

/-- Membership characterization for `weightSpace`. -/
@[simp] theorem mem_weightSpace_iff {A W : Type*} [Group A] [AddCommGroup W] [Module K W]
    {σ : Representation K A W} {χ : A →* Kˣ} {w : W} :
    w ∈ weightSpace σ χ ↔ ∀ a : A, σ a w = (χ a : K) • w := by
  simp [weightSpace, Submodule.mem_iInf]

/-- Weight spaces for distinct linear characters are linearly independent. -/
theorem weightSpace_iSupIndep {A W : Type*} [Group A] [AddCommGroup W] [Module K W]
    (σ : Representation K A W) : iSupIndep (weightSpace σ) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum
  induction hn : s.card using Nat.strong_induction_on generalizing s v with
  | ind n ih =>
    intro χ₀ hχ₀
    by_cases hcard1 : s.card = 1
    · obtain ⟨χ₁, rfl⟩ := Finset.card_eq_one.mp hcard1
      have hχeq : χ₀ = χ₁ := Finset.mem_singleton.mp hχ₀
      subst hχeq; simpa using hsum
    · obtain ⟨χ₁, hχ₁, hne⟩ : ∃ χ₁ ∈ s, χ₁ ≠ χ₀ := by
        by_contra hall; push Not at hall
        exact hcard1 (by
          rw [show s = {χ₀} from Finset.ext fun χ ↦ by
            simp only [Finset.mem_singleton]; exact ⟨hall χ, fun h ↦ h ▸ hχ₀⟩,
            Finset.card_singleton])
      obtain ⟨a, ha⟩ : ∃ a : A, (χ₁ a : K) ≠ (χ₀ a : K) := by
        by_contra hall; push Not at hall; exact hne (MonoidHom.ext fun a ↦ Units.ext (hall a))
      let s' : Finset (A →* Kˣ) := s.erase χ₁
      let v' : (A →* Kˣ) → W := fun χ ↦ ((χ a : K) - (χ₁ a : K)) • v χ
      have hsum' : ∑ χ ∈ s', v' χ = 0 := by
        have happly := congrArg (fun w : W ↦ σ a w - (χ₁ a : K) • w) hsum
        simp only [map_zero, smul_zero, sub_self, map_sum, Finset.smul_sum,
          ← Finset.sum_sub_distrib] at happly
        have hrew : ∑ χ ∈ s, (σ a (v χ) - (χ₁ a : K) • v χ) = ∑ χ ∈ s, v' χ :=
          Finset.sum_congr rfl fun χ hχ ↦ by rw [mem_weightSpace_iff.mp (hv χ hχ) a, ← sub_smul]
        rw [hrew, ← Finset.add_sum_erase s _ hχ₁] at happly
        simpa [v'] using happly
      have hv'0 : v' χ₀ = 0 := ih s'.card (hn ▸ Finset.card_erase_lt_of_mem hχ₁) s' v'
        (fun χ hχ ↦ (weightSpace σ χ).smul_mem _ (hv χ (Finset.mem_of_mem_erase hχ))) hsum' rfl
        χ₀ (Finset.mem_erase.mpr ⟨hne.symm, hχ₀⟩)
      exact (smul_eq_zero.mp hv'0).resolve_left (sub_ne_zero.mpr ha.symm)

/-- Over an algebraically closed field $K$ of characteristic coprime to $|A|$, every
finite-dimensional representation of a finite abelian group $A$ is spanned by its weight
spaces. -/
theorem iSup_weightSpace_eq_top [IsAlgClosed K] {A : Type*} [CommGroup A] [Finite A]
    (hA : (Nat.card A : K) ≠ 0) :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (σ : Representation K A W), Module.finrank K W = n →
      ⨆ χ : A →* Kˣ, weightSpace σ χ = ⊤ := by
  have : NeZero (Nat.card A : K) := ⟨hA⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ σ hdim
    by_cases hn0 : n = 0
    · have : Subsingleton W := Module.finrank_zero_iff.mp (hdim.trans hn0)
      exact Subsingleton.elim _ _
    · have : Nontrivial W :=
        Module.nontrivial_of_finrank_pos (R := K) (M := W) (hdim.symm ▸ Nat.pos_of_ne_zero hn0)
      obtain ⟨S, hS_atom⟩ := Representation.exists_isAtom σ
      have : Representation.IsIrreducible S.toRepresentation :=
        Representation.isIrreducible_toRepresentation_of_isAtom hS_atom
      have hdim1 : Module.finrank K S.toSubmodule = 1 :=
        Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative S.toRepresentation
      have : Nontrivial S.toSubmodule := Module.nontrivial_of_finrank_eq_succ hdim1
      obtain ⟨v₀, hv₀⟩ := exists_ne (0 : S.toSubmodule)
      have hspan : ∀ u : S.toSubmodule, ∃ c : K, u = c • v₀ := by
        have htop : Submodule.span K ({v₀} : Set S.toSubmodule) = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [hdim1, finrank_span_singleton hv₀])
        intro u
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : u ∈ _)
        exact ⟨c, hc.symm⟩
      choose c_fun hc_fun using fun a : A ↦ hspan (S.toRepresentation a v₀)
      have hc_ne : ∀ a : A, c_fun a ≠ 0 := fun a h0 ↦ hv₀ <| by
        have h1 : (S.toRepresentation a) v₀ = 0 := by rw [hc_fun a, h0, zero_smul]
        have h2 := congrArg (S.toRepresentation a⁻¹) h1
        simpa [← mul_apply_eq_comp, ← map_mul] using h2
      let χ : A →* Kˣ :=
        { toFun := fun a ↦ Units.mk0 (c_fun a) (hc_ne a)
          map_one' := Units.ext <| smul_left_injective K hv₀ (by
            change c_fun 1 • v₀ = (1 : K) • v₀; rw [← hc_fun 1, map_one, one_smul]; rfl)
          map_mul' := fun a b ↦ Units.ext <| smul_left_injective K hv₀ (by
            change c_fun (a * b) • v₀ = (c_fun a * c_fun b) • v₀
            calc c_fun (a * b) • v₀ = S.toRepresentation a (S.toRepresentation b v₀) := by
                  rw [← hc_fun (a * b), map_mul, mul_apply_eq_comp]
              _ = (c_fun a * c_fun b) • v₀ := by
                  rw [hc_fun b, map_smul, hc_fun a, smul_smul, mul_comm]) }
      have hS_le : S.toSubmodule ≤ ⨆ χ' : A →* Kˣ, weightSpace σ χ' := by
        refine le_trans (fun x hx ↦ mem_weightSpace_iff.mpr fun a ↦ ?_) (le_iSup (weightSpace σ) χ)
        obtain ⟨t, ht⟩ := hspan ⟨x, hx⟩
        have hx_eq : x = t • (v₀ : W) := congrArg Subtype.val ht
        have hv₀_act : σ a (v₀ : W) = c_fun a • (v₀ : W) := congrArg Subtype.val (hc_fun a)
        rw [hx_eq, map_smul, hv₀_act, smul_comm]; rfl
      let iso := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := σ)
      obtain ⟨T_mod, hT_compl⟩ := MonoidAlgebra.Submodule.exists_isCompl (iso S)
      let T : Subrepresentation σ := iso.symm T_mod
      have hST_sub : IsCompl S.toSubmodule T.toSubmodule :=
        Subrepresentation.isCompl_toSubmodule.mpr
          (iso.isCompl_iff.mpr (by simpa [T] using hT_compl))
      have hdim_add : Module.finrank K S.toSubmodule + Module.finrank K T.toSubmodule = n := by
        rw [← hdim]
        have := Submodule.finrank_sup_add_finrank_inf_eq S.toSubmodule T.toSubmodule
        rw [hST_sub.sup_eq_top, hST_sub.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this
        exact this.symm
      have hT_top : ⨆ χ' : A →* Kˣ, weightSpace T.toRepresentation χ' = ⊤ :=
        ih (Module.finrank K T.toSubmodule) (by omega) T.toRepresentation rfl
      have hT_le : T.toSubmodule ≤ ⨆ χ' : A →* Kˣ, weightSpace σ χ' := fun x hx ↦
        Submodule.iSup_induction (weightSpace T.toRepresentation)
          (motive := fun u ↦ (u : W) ∈ ⨆ χ' : A →* Kˣ, weightSpace σ χ')
          (hT_top.symm ▸ trivial : (⟨x, hx⟩ : T.toSubmodule) ∈ _)
          (fun χ' u hu ↦ Submodule.mem_iSup_of_mem χ' (mem_weightSpace_iff.mpr fun a ↦
            congrArg Subtype.val (mem_weightSpace_iff.mp hu a)))
          (zero_mem _) (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
      rw [eq_top_iff, ← hST_sub.sup_eq_top]
      exact sup_le hS_le hT_le

/-- Every $K$-algebra automorphism of $\mathrm{End}_K(M)$ for a finite-dimensional non-trivial
$K$-vector space $M$ is inner (Skolem–Noether for $\mathrm{End}_K(M)$). -/
theorem exists_linearEquiv_conj_of_algEquiv_end {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [Nontrivial M] (Φ : Module.End K M ≃ₐ[K] Module.End K M) :
    ∃ S : M ≃ₗ[K] M, ∀ (f : Module.End K M) (v : M), Φ f (S v) = S (f v) := by
  have hdual : ∀ v : M, v ≠ 0 → ∃ α : Module.Dual K M, α v = 1 := fun v hv ↦ by
    obtain ⟨α, hα⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton K M v)
      (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ smul_left_injective K hv (by simpa using h))
    exact ⟨α, by simpa using LinearMap.congr_fun hα 1⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : M)
  obtain ⟨α, hαv₀⟩ := hdual v₀ hv₀
  have hΦe0 : Φ (α.smulRight v₀) ≠ 0 := fun h ↦ hv₀ <| by
    have h0 := LinearMap.congr_fun (Φ.injective (h.trans (map_zero Φ).symm)) v₀
    rwa [LinearMap.smulRight_apply, hαv₀, one_smul, LinearMap.zero_apply] at h0
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : M, Φ (α.smulRight v₀) w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hΦe0 (LinearMap.ext hall)
  let F : M →ₗ[K] M :=
    { toFun := fun v ↦ Φ (α.smulRight v) w₀
      map_add' := fun v₁ v₂ ↦ by
        rw [show α.smulRight (v₁ + v₂) = α.smulRight v₁ + α.smulRight v₂ from
          LinearMap.ext fun x ↦ by simp [smul_add], map_add, LinearMap.add_apply]
      map_smul' := fun c v ↦ by
        rw [show α.smulRight (c • v) = c • α.smulRight v from
          LinearMap.ext fun x ↦ by
            rw [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
              smul_comm], map_smul, LinearMap.smul_apply]; rfl }
  have hF_inter : ∀ (f : Module.End K M) (v : M), F (f v) = Φ f (F v) := fun f v ↦ by
    change Φ (α.smulRight (f v)) w₀ = Φ f (Φ (α.smulRight v) w₀)
    rw [show α.smulRight (f v) = f * α.smulRight v from LinearMap.ext fun x ↦ by simp [map_smul],
      map_mul, mul_apply_eq_comp]
  have hF_inj : Function.Injective F := (injective_iff_map_eq_zero F).mpr fun v hv ↦ by
    by_contra hv0
    obtain ⟨β, hβv⟩ := hdual v hv0
    exact hw₀ (by
      calc F v₀ = F ((β.smulRight v₀) v) := by simp [hβv]
        _ = Φ (β.smulRight v₀) (F v) := hF_inter _ v
        _ = 0 := by rw [hv, map_zero])
  let S := LinearEquiv.ofBijective F ⟨hF_inj, LinearMap.injective_iff_surjective.mp hF_inj⟩
  exact ⟨S, fun f v ↦ (hF_inter f v).symm⟩

private def finCycleEquiv {r : ℕ} (hr : 0 < r) : Fin r ≃ Fin r where
  toFun i := ⟨(i.1 + 1) % r, Nat.mod_lt _ hr⟩
  invFun i := ⟨(i.1 + r - 1) % r, Nat.mod_lt _ hr⟩
  left_inv i := Fin.ext <| by
    dsimp; by_cases h : i.1 + 1 < r
    · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + r - 1 = i.1 + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · rw [show i.1 + 1 = r by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  right_inv i := Fin.ext <| by
    dsimp; by_cases h : i.1 = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : r - 1 < r),
        show r - 1 + 1 = r by omega, Nat.mod_self]
    · rw [show i.1 + r - 1 = (i.1 - 1) + r by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.1 - 1 < r), show i.1 - 1 + 1 = i.1 by omega,
        Nat.mod_eq_of_lt i.isLt]

/-- The centralizer of an endomorphism $T \in \mathrm{End}_K(W)$ as a $K$-submodule of
$\mathrm{End}_K(W)$. -/
def endCentralizerSubmodule {W : Type*} [AddCommGroup W] [Module K W]
    (T : Module.End K W) : Submodule K (Module.End K W) where
  carrier := {f : Module.End K W | T * f = f * T}
  add_mem' {f g} hf hg := by change T * (f + g) = (f + g) * T; rw [mul_add, add_mul, hf, hg]
  zero_mem' := by simp
  smul_mem' c f hf := by
    change T * (c • f) = (c • f) * T; rw [mul_smul_comm, smul_mul_assoc, hf]

/-- Membership characterization for `endCentralizerSubmodule`. -/
@[simp] theorem mem_endCentralizerSubmodule_iff {W : Type*} [AddCommGroup W] [Module K W]
    {T f : Module.End K W} : f ∈ endCentralizerSubmodule T ↔ T * f = f * T := Iff.rfl

/-- For an order-$r$ operator $T$ over an algebraically closed field $K$ with $(r : K) \ne 0$, the
dimension of `endCentralizerSubmodule T` equals $\sum_{i < r} a_i^2$, where $a_i$ are the
eigenspace dimensions of $T$ and $a_0 = \dim_K \ker(T - 1)$. -/
theorem finrank_endCentralizer_eq_sum_sq_eigenspaces [IsAlgClosed K] {r : ℕ}
    (hr : r.Prime) (hrK : (r : K) ≠ 0) {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (T : Module.End K W) (hT : T ^ r = 1) :
    ∃ a : Fin r → ℕ,
      a ⟨0, hr.pos⟩ = Module.finrank K (Module.End.eigenspace T 1) ∧
      ∑ i : Fin r, a i = Module.finrank K W ∧
      ∑ i : Fin r, (a i) ^ 2 = Module.finrank K (endCentralizerSubmodule T) := by
  have : NeZero (r : K) := ⟨hrK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K r
  let E : Fin r → Submodule K W := fun i ↦ Module.End.eigenspace T (ζ ^ (i : ℕ))
  have hζ_inj : Function.Injective (fun i : Fin r ↦ ζ ^ (i : ℕ)) := fun i j hij ↦
    Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) hij)
  have hE_ind : iSupIndep E := (Module.End.eigenspaces_iSupIndep T).comp hζ_inj
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero hr.ne_zero
  let proj : Fin r → W → W := fun i w ↦
    (r : K)⁻¹ • ∑ j : Fin r, ((ζ ^ (i : ℕ))⁻¹ ^ (j : ℕ)) • (T ^ (j : ℕ)) w
  have hproj_mem : ∀ (i : Fin r) (w : W), proj i w ∈ E i := fun i w ↦ by
    rw [Module.End.mem_eigenspace_iff]
    let c : K := ζ ^ (i : ℕ)
    have hc0 : c ≠ 0 := pow_ne_zero _ hζ_ne0
    have hcr : c ^ r = 1 := by
      rw [show c ^ r = (ζ ^ r) ^ (i : ℕ) by rw [← pow_mul, ← pow_mul, mul_comm],
        hζ.pow_eq_one, one_pow]
    have hstep : ∀ j : Fin r, T ((c⁻¹ ^ (j : ℕ)) • (T ^ (j : ℕ)) w) =
        c • ((c⁻¹ ^ ((finCycleEquiv hr.pos j : Fin r) : ℕ)) •
          (T ^ ((finCycleEquiv hr.pos j : Fin r) : ℕ)) w) := fun j ↦ by
      rw [map_smul, ← mul_apply_eq_comp, ← pow_succ']
      have hmod : (c⁻¹ ^ (j : ℕ)) • (T ^ (j.1 + 1)) w =
          (c * c⁻¹ ^ ((j.1 + 1) % r)) • (T ^ ((j.1 + 1) % r)) w := by
        by_cases hlt : j.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hlt, pow_succ' c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
        · have hjr : j.1 + 1 = r := by omega
          rw [hjr, Nat.mod_self, pow_zero, pow_zero, mul_one, hT]
          have h1 : c ^ (j : ℕ) * c = 1 := by rw [← pow_succ, hjr, hcr]
          rw [show c⁻¹ ^ (j : ℕ) = c from by
            calc c⁻¹ ^ (j : ℕ) = (c⁻¹ * c) ^ (j : ℕ) * c := by
                  rw [mul_pow, mul_assoc, h1, mul_one]
              _ = c := by rw [inv_mul_cancel₀ hc0, one_pow, one_mul]]
      rw [hmod, smul_smul]; rfl
    calc T (proj i w)
        = (r : K)⁻¹ • ∑ j : Fin r, c • ((c⁻¹ ^ ((finCycleEquiv hr.pos j : Fin r) : ℕ)) •
            (T ^ ((finCycleEquiv hr.pos j : Fin r) : ℕ)) w) := by
          change T ((r : K)⁻¹ • ∑ j : Fin r, (c⁻¹ ^ (j : ℕ)) • (T ^ (j : ℕ)) w) = _
          rw [map_smul, map_sum]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ hstep j
      _ = c • ((r : K)⁻¹ • ∑ j : Fin r, (c⁻¹ ^ (j : ℕ)) • (T ^ (j : ℕ)) w) := by
          rw [← Finset.smul_sum, smul_comm]; congr 2
          exact Fintype.sum_equiv (finCycleEquiv hr.pos) _ _ (fun _ ↦ rfl)
  have hproj_sum : ∀ w : W, ∑ i : Fin r, proj i w = w := fun w ↦ by
    have hswap : ∑ i : Fin r, proj i w =
        (r : K)⁻¹ • ∑ j : Fin r, (∑ i : Fin r, (ζ⁻¹ ^ (j : ℕ)) ^ (i : ℕ)) • (T ^ (j : ℕ)) w := by
      simp only [proj, ← Finset.smul_sum]; congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ ↦ by
          congr 1; rw [inv_pow, ← pow_mul, ← pow_mul, mul_comm, inv_pow]
    rw [hswap]
    have hcoeff : ∀ j : Fin r, j ≠ ⟨0, hr.pos⟩ →
        ∑ i : Fin r, (ζ⁻¹ ^ (j : ℕ)) ^ (i : ℕ) = 0 := fun j hj ↦ by
      let α : K := ζ⁻¹ ^ (j : ℕ)
      have hα1 : α ≠ 1 := fun h ↦ hj (hζ_inj (by
        simpa using inv_eq_one.mp (by simpa [α, inv_pow] using h : (ζ ^ (j : ℕ))⁻¹ = 1)))
      have hαr : α ^ r = 1 := by
        rw [show α ^ r = (ζ ^ r)⁻¹ ^ (j : ℕ) by simp only [α, inv_pow, ← pow_mul, mul_comm],
          hζ.pow_eq_one, inv_one, one_pow]
      have hgeom : (∑ i : Fin r, α ^ (i : ℕ)) * (α - 1) = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ α ^ k) r, geom_sum_mul, hαr, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hα1)
    rw [Finset.sum_eq_single ⟨0, hr.pos⟩ (fun j _ hj ↦ by rw [hcoeff j hj, zero_smul])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp only [pow_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_apply_eq_self, smul_smul, inv_mul_cancel₀ hrK, one_smul]
  let sumLin : (∀ i : Fin r, E i) →ₗ[K] W :=
    { toFun := fun f ↦ ∑ i : Fin r, (f i : W)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  let eW : (∀ i : Fin r, E i) ≃ₗ[K] W := LinearEquiv.ofBijective sumLin
    ⟨(injective_iff_map_eq_zero sumLin).mpr fun f hf ↦ funext fun i ↦ Subtype.ext
      ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero E).mp hE_ind Finset.univ
        (fun j ↦ (f j : W)) (fun j _ ↦ (f j).2) hf i (Finset.mem_univ i)),
     fun w ↦ ⟨fun i ↦ ⟨proj i w, hproj_mem i w⟩, hproj_sum w⟩⟩
  let toBlocks : endCentralizerSubmodule T →ₗ[K] (∀ i : Fin r, Module.End K (E i)) :=
    { toFun := fun f i ↦ (f.1).restrict fun w hw ↦ by
        rw [Module.End.mem_eigenspace_iff] at hw ⊢
        change T (f.1 w) = (ζ ^ (i : ℕ)) • f.1 w
        rw [show T (f.1 w) = f.1 (T w) from LinearMap.congr_fun f.2 w, hw, map_smul]
      map_add' := fun _ _ ↦ by ext i w; rfl
      map_smul' := fun _ _ ↦ by ext i w; rfl }
  let fromBlocks : (∀ i : Fin r, Module.End K (E i)) →ₗ[K] endCentralizerSubmodule T :=
    { toFun := fun g ↦
        ⟨eW.toLinearMap ∘ₗ
          { toFun := fun v i ↦ g i (v i)
            map_add' := fun v₁ v₂ ↦ funext fun i ↦ map_add (g i) (v₁ i) (v₂ i)
            map_smul' := fun c v ↦ funext fun i ↦ map_smul (g i) c (v i) } ∘ₗ
          eW.symm.toLinearMap, LinearMap.ext fun w ↦ by
            have hT_eW : ∀ v : ∀ i : Fin r, E i,
                T (eW v) = eW (fun i ↦ (ζ ^ (i : ℕ)) • v i) := fun v ↦ by
              change T (∑ i : Fin r, (v i : W)) = ∑ i : Fin r, (ζ ^ (i : ℕ)) • (v i : W)
              rw [map_sum]
              exact Finset.sum_congr rfl fun i _ ↦ Module.End.mem_eigenspace_iff.mp (v i).2
            have h2 : eW.symm (T w) = fun i : Fin r ↦ (ζ ^ (i : ℕ)) • eW.symm w i :=
              eW.injective (by rw [eW.apply_symm_apply, ← hT_eW, eW.apply_symm_apply])
            change T (eW (fun i ↦ g i (eW.symm w i))) = eW (fun i ↦ g i (eW.symm (T w) i))
            rw [hT_eW, h2]; congr 1; funext i; exact (map_smul (g i) _ _).symm⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext <| LinearMap.ext fun w ↦
        map_add eW (fun i ↦ g₁ i (eW.symm w i)) (fun i ↦ g₂ i (eW.symm w i))
      map_smul' := fun c g ↦ Subtype.ext <| LinearMap.ext fun w ↦
        map_smul eW c (fun i ↦ g i (eW.symm w i)) }
  let eC : endCentralizerSubmodule T ≃ₗ[K] (∀ i : Fin r, Module.End K (E i)) :=
    LinearEquiv.ofLinearMap toBlocks fromBlocks
      (LinearMap.ext fun g ↦ funext fun i ↦ LinearMap.ext fun w ↦ Subtype.ext <| by
        let v : ∀ j : Fin r, E j := fun j ↦ if h : j = i then h ▸ w else 0
        have heWv : eW v = (w : W) := by
          change ∑ j : Fin r, (v j : W) = (w : W)
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [v, hj])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [v]
        have hsymm : eW.symm (w : W) = v := eW.injective (by rw [eW.apply_symm_apply, heWv])
        change (eW (fun j ↦ g j (eW.symm (w : W) j))) = (g i w : W)
        rw [hsymm]
        change ∑ j : Fin r, (g j (v j) : W) = (g i w : W)
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [v, hj])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp [v])
      (LinearMap.ext fun f ↦ Subtype.ext <| LinearMap.ext fun w ↦ by
        change ∑ i : Fin r, f.1 (eW.symm w i : W) = f.1 w
        rw [← map_sum]; exact congrArg f.1 (eW.apply_symm_apply w))
  refine ⟨fun i ↦ Module.finrank K (E i), ?_,
    (Module.finrank_pi_fintype K).symm.trans (LinearEquiv.finrank_eq eW), ?_⟩
  · change Module.finrank K (T.eigenspace (ζ ^ 0)) = _; rw [pow_zero]
  · rw [LinearEquiv.finrank_eq eC, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Module.finrank_linearMap, sq]

/-- Monomial-basis dimension formula for `endCentralizerSubmodule T`: if `T` acts on a basis `B`
indexed by `I` via a permutation `α` of prime order `r` fixing `i₁` and acting freely on
`I \ {i₁}`, then `r * finrank (endCentralizerSubmodule T) = Fintype.card I + r - 1`. -/
theorem r_mul_finrank_endCentralizer_of_monomial_basis {r : ℕ} (hr : r.Prime)
    {I W : Type*} [Fintype I] [AddCommGroup W] [Module K W]
    (i₁ : I) (α : Equiv.Perm I)
    (hα1 : α i₁ = i₁) (hαr : α ^ r = 1) (hα_free : ∀ i : I, i ≠ i₁ → α i ≠ i)
    (B : Module.Basis I K (Module.End K W)) (T Tinv : Module.End K W)
    (hTT : T * Tinv = 1) (hTT' : Tinv * T = 1) (hTr : T ^ r = 1)
    (hB1 : T * B i₁ * Tinv = B i₁)
    (hB_mono : ∀ i : I, ∃ c : Kˣ, T * B i * Tinv = (c : K) • B (α i)) :
    r * Module.finrank K (endCentralizerSubmodule T) = Fintype.card I + r - 1 := by
  classical
  let AdT : Module.End K (Module.End K W) :=
    { toFun := fun f ↦ T * f * Tinv
      map_add' := fun _ _ ↦ by rw [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by simp }
  have hAdT_pow : ∀ (k : ℕ) (f : Module.End K W), (AdT ^ k) f = T ^ k * f * Tinv ^ k := fun k ↦ by
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f; rw [pow_succ', mul_apply_eq_comp, ih]
      change T * (T ^ k * f * Tinv ^ k) * Tinv = T ^ (k + 1) * f * Tinv ^ (k + 1)
      rw [pow_succ', pow_succ]; simp only [mul_assoc]
  have hTinv_r : Tinv ^ r = 1 := by
    have h1 : (T * Tinv) ^ r = 1 := by rw [hTT, one_pow]
    have hcomm : Commute T Tinv := hTT.trans hTT'.symm
    rw [hcomm.mul_pow, hTr, one_mul] at h1; exact h1
  have hAdT_r : AdT ^ r = 1 := LinearMap.ext fun f ↦ by
    rw [hAdT_pow, hTr, hTinv_r, one_mul, mul_one]; rfl
  have hAdT_fix_iff : ∀ f : Module.End K W, f ∈ endCentralizerSubmodule T ↔ AdT f = f := fun f ↦
    ⟨fun h ↦ by change T * f * Tinv = f; rw [h, mul_assoc, hTT, mul_one],
     fun h ↦ by
       change T * f = f * T
       change T * f * Tinv = f at h
       calc T * f = (T * f * Tinv) * T := by rw [mul_assoc, hTT', mul_one]
         _ = f * T := by rw [h]⟩
  choose c_step hc_step using hB_mono
  have hAdT_pow_B : ∀ (k : ℕ) (i : I), ∃ d : Kˣ, (AdT ^ k) (B i) = (d : K) • B ((α ^ k) i) := by
    intro k; induction k with
    | zero => intro i; exact ⟨1, by simp⟩
    | succ k ih =>
      intro i; obtain ⟨d, hd⟩ := ih i; refine ⟨c_step ((α ^ k) i) * d, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, hd, map_smul]
      change (d : K) • (T * B ((α ^ k) i) * Tinv) = _
      rw [hc_step _, smul_smul, mul_comm, pow_succ', Equiv.Perm.mul_apply]; rfl
  have hpow_free : ∀ {i : I} {k : ℕ}, i ≠ i₁ → 0 < k → k < r → (α ^ k) i ≠ i := by
    intro i k hi hk0 hkr heq
    have hfix_pow : ∀ n : ℕ, (α ^ (k * n)) i = i := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ihn => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, heq, ihn]
    have : Fact r.Prime := ⟨hr⟩
    have hk_ne : (k : ZMod r) ≠ 0 := fun h0 ↦
      Nat.not_dvd_of_pos_of_lt hk0 hkr ((ZMod.natCast_eq_zero_iff k r).mp h0)
    let u0 : ZMod r := (k : ZMod r)⁻¹
    have hu : k * u0.val % r = 1 := by
      have h1 : ((k * u0.val : ℕ) : ZMod r) = 1 := by
        push_cast; rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ hk_ne]
      have h2 := congrArg ZMod.val h1; rwa [ZMod.val_natCast, ZMod.val_one r] at h2
    have hdiv : k * u0.val = r * (k * u0.val / r) + 1 := by
      have := Nat.div_add_mod (k * u0.val) r; omega
    have h1 := hfix_pow u0.val
    rw [hdiv, pow_add, pow_mul, hαr, one_pow, one_mul, pow_one] at h1
    exact hα_free i hi h1
  let R : Setoid I :=
    { r := fun i j ↦ ∃ k : Fin r, (α ^ (k : ℕ)) i = j
      iseqv :=
        { refl := fun i ↦ ⟨⟨0, hr.pos⟩, by simp⟩
          symm := fun {i j} ⟨k, hk⟩ ↦ ⟨⟨(r - k.1) % r, Nat.mod_lt _ hr.pos⟩, by
            rw [← hk, ← Equiv.Perm.mul_apply, ← pow_add]
            change (α ^ ((r - k.1) % r + k.1)) i = i
            by_cases hk0 : k.1 = 0
            · simp [hk0]
            · rw [Nat.mod_eq_of_lt (by omega : r - k.1 < r),
                show r - k.1 + k.1 = r by omega, hαr]; rfl⟩
          trans := fun {i j l} ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨⟨(k₂.1 + k₁.1) % r, Nat.mod_lt _ hr.pos⟩, by
            rw [← hk₂, ← hk₁, ← Equiv.Perm.mul_apply, ← pow_add]
            conv_rhs =>
              rw [(Nat.div_add_mod (k₂.1 + k₁.1) r).symm, pow_add, pow_mul, hαr, one_pow,
                one_mul]⟩ } }
  let O := Quotient R
  let _ : Fintype O := Fintype.ofFinite O
  let o₁ : O := ⟦i₁⟧
  have ho₁_class : ∀ i : I, (⟦i⟧ : O) = o₁ ↔ i = i₁ := fun i ↦
    ⟨fun h ↦ by
      obtain ⟨k, hk⟩ := Quotient.exact h
      have h1 : (α ^ (k : ℕ)) i₁ = i₁ := by
        induction (k : ℕ) with
        | zero => rfl
        | succ n ihn => rw [pow_succ', Equiv.Perm.mul_apply, ihn, hα1]
      exact (α ^ (k : ℕ)).injective (hk.trans h1.symm), fun h ↦ h ▸ rfl⟩
  have hcard_O : r * Fintype.card O = Fintype.card I + r - 1 := by
    have hpart : Fintype.card I = ∑ o : O, Fintype.card {i : I // (⟦i⟧ : O) = o} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr
        ⟨fun i ↦ ⟨⟦i⟧, ⟨i, rfl⟩⟩, fun x ↦ x.2.1, fun _ ↦ rfl, fun ⟨_, ⟨_, hi⟩⟩ ↦ by subst hi; rfl⟩
    have hcard_o₁ : Fintype.card {i : I // (⟦i⟧ : O) = o₁} = 1 :=
      Fintype.card_congr ⟨fun _ ↦ (), fun _ ↦ ⟨i₁, rfl⟩,
        fun ⟨i, hi⟩ ↦ Subtype.ext ((ho₁_class i).mp hi).symm, fun _ ↦ rfl⟩
    have hcard_ne : ∀ o : O, o ≠ o₁ → Fintype.card {i : I // (⟦i⟧ : O) = o} = r := fun o ho ↦ by
      let i₀ : I := Quotient.out o
      have hi₀_eq : (⟦i₀⟧ : O) = o := Quotient.out_eq o
      have hi₀_ne : i₀ ≠ i₁ := fun h ↦ ho (by rw [← hi₀_eq, h])
      let f : Fin r → {i : I // (⟦i⟧ : O) = o} := fun k ↦
        ⟨(α ^ (k : ℕ)) i₀, by rw [← hi₀_eq]; exact Quotient.sound (R.iseqv.symm ⟨k, rfl⟩)⟩
      have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
        have heq : (α ^ (k₁ : ℕ)) i₀ = (α ^ (k₂ : ℕ)) i₀ := congrArg Subtype.val h
        by_contra hne
        have hk₁ := k₁.isLt
        have hk₂ := k₂.isLt
        rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with h12 | h21
        · exact hpow_free hi₀_ne (by omega : 0 < k₂.1 - k₁.1) (by omega : k₂.1 - k₁.1 < r)
            ((α ^ (k₁ : ℕ)).injective (by
              rw [← Equiv.Perm.mul_apply, ← pow_add, show k₁.1 + (k₂.1 - k₁.1) = k₂.1 by omega]
              exact heq.symm))
        · exact hpow_free hi₀_ne (by omega : 0 < k₁.1 - k₂.1) (by omega : k₁.1 - k₂.1 < r)
            ((α ^ (k₂ : ℕ)).injective (by
              rw [← Equiv.Perm.mul_apply, ← pow_add, show k₂.1 + (k₁.1 - k₂.1) = k₁.1 by omega]
              exact heq))
      have hf_surj : Function.Surjective f := fun ⟨i, hi⟩ ↦ by
        obtain ⟨k', hk'⟩ := R.iseqv.symm (Quotient.exact (hi.trans hi₀_eq.symm))
        exact ⟨k', Subtype.ext hk'⟩
      rw [← Fintype.card_fin r]
      exact (Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)).symm
    have hsum_O : ∑ o : O, Fintype.card {i : I // (⟦i⟧ : O) = o} =
        1 + (Fintype.card O - 1) * r := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ o₁), hcard_o₁]; congr 1
      rw [Finset.sum_congr rfl fun o ho ↦ hcard_ne o (Finset.ne_of_mem_erase ho),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ o₁), Finset.card_univ,
        smul_eq_mul]
    have hO_pos : 1 ≤ Fintype.card O := Fintype.card_pos_iff.mpr ⟨o₁⟩
    rw [hpart, hsum_O]
    have hr1 : 1 ≤ r := hr.pos
    have : r * Fintype.card O = (Fintype.card O - 1) * r + r := by zify [hO_pos]; ring
    omega
  let rep : O → I := fun o ↦ if o = o₁ then i₁ else Quotient.out o
  have hrep_class : ∀ o : O, (⟦rep o⟧ : O) = o := fun o ↦ by
    by_cases h : o = o₁ <;> simp [rep, h, o₁, Quotient.out_eq]
  have hrep_ne : ∀ o : O, o ≠ o₁ → rep o ≠ i₁ := fun o ho h ↦ ho (by rw [← hrep_class o, h])
  let v : O → Module.End K W := fun o ↦
    if o = o₁ then B i₁ else ∑ k : Fin r, (AdT ^ (k : ℕ)) (B (rep o))
  have hv_mem : ∀ o : O, v o ∈ endCentralizerSubmodule T := fun o ↦ by
    rw [hAdT_fix_iff]; by_cases ho : o = o₁
    · simpa [v, ho, AdT] using hB1
    · simp only [v, ho, ↓reduceIte, map_sum]
      have hstep : ∀ k : Fin r, AdT ((AdT ^ (k : ℕ)) (B (rep o))) =
          (AdT ^ ((finCycleEquiv hr.pos k : Fin r) : ℕ)) (B (rep o)) := fun k ↦ by
        rw [← mul_apply_eq_comp, ← pow_succ']
        change (AdT ^ (k.1 + 1)) (B (rep o)) = (AdT ^ ((k.1 + 1) % r)) (B (rep o))
        by_cases hlt : k.1 + 1 < r
        · rw [Nat.mod_eq_of_lt hlt]
        · rw [show k.1 + 1 = r by omega, Nat.mod_self, hAdT_r, pow_zero]
      rw [Finset.sum_congr rfl fun k _ ↦ hstep k]
      exact Fintype.sum_equiv (finCycleEquiv hr.pos) _ _ (fun _ ↦ rfl)
  have heq_coord : ∀ (i j : I), B.equivFun (B i) j = if j = i then 1 else 0 := fun i j ↦ by
    change B.repr (B i) j = _; rw [Module.Basis.repr_self]
    by_cases h : j = i <;> simp [h, Finsupp.single_eq_of_ne]
  have hrepr_v : ∀ o o' : O, B.equivFun (v o) (rep o') = if o = o' then 1 else 0 := fun o o' ↦ by
    by_cases ho : o = o₁
    · subst ho; simp only [v, ↓reduceIte, heq_coord]
      by_cases ho' : o₁ = o'
      · subst ho'; simp [rep]
      · simp [ho', hrep_ne o' (Ne.symm ho')]
    · simp only [v, ho, ↓reduceIte, map_sum, Finset.sum_apply]
      have hterm : ∀ k : Fin r, B.equivFun ((AdT ^ (k : ℕ)) (B (rep o))) (rep o') =
          if k = ⟨0, hr.pos⟩ ∧ o = o' then 1 else 0 := fun k ↦ by
        obtain ⟨d, hd⟩ := hAdT_pow_B (k : ℕ) (rep o)
        by_cases hk0 : k = ⟨0, hr.pos⟩
        · subst hk0; simp only [pow_zero, one_apply_eq_self, heq_coord, true_and]
          by_cases hoo' : o = o'
          · subst hoo'; simp
          · simp only [hoo', ↓reduceIte]
            exact ite_eq_right_iff.mpr fun h ↦
              (hoo' (by rw [← hrep_class o, ← hrep_class o', h])).elim
        · have hne_pt : rep o' ≠ (α ^ (k : ℕ)) (rep o) := fun heq ↦ by
            have hsame : o = o' := by
              rw [← hrep_class o, ← hrep_class o', heq]; exact Quotient.sound ⟨k, rfl⟩
            subst hsame
            exact hpow_free (hrep_ne o ho) (Nat.pos_of_ne_zero fun h0 ↦ hk0 (Fin.ext h0))
              k.isLt heq.symm
          rw [hd, map_smul, Pi.smul_apply, heq_coord, ite_eq_right_iff.mpr fun h ↦ (hne_pt h).elim,
            smul_zero, ite_eq_right_iff.mpr fun h ↦ (hk0 h.1).elim]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
      by_cases hoo' : o = o'
      · subst hoo'
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          Finset.sum_eq_single ⟨0, hr.pos⟩ (fun k _ hk ↦ by simp [hk])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
      · simp [hoo']
  let eO_lin : (O → K) →ₗ[K] endCentralizerSubmodule T :=
    { toFun := fun c ↦ ⟨∑ o : O, c o • v o, Submodule.sum_mem _ fun o _ ↦
        Submodule.smul_mem _ _ (hv_mem o)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [Finset.smul_sum, smul_smul] }
  have hrepr_eO : ∀ (c : O → K) (o' : O), B.equivFun (eO_lin c).1 (rep o') = c o' := fun c o' ↦ by
    change B.equivFun (∑ o : O, c o • v o) (rep o') = c o'
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, hrepr_v]
    rw [Finset.sum_eq_single o' (fun o _ ho ↦ by simp [ho])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp
  have hrepr_AdT_pow : ∀ (k : ℕ) (g : Module.End K W) (j : I),
      ∃ d : Kˣ, B.equivFun ((AdT ^ k) g) ((α ^ k) j) = (d : K) * B.equivFun g j := fun k g j ↦ by
    obtain ⟨d, hd⟩ := hAdT_pow_B k j; refine ⟨d, ?_⟩
    conv_lhs => rw [show g = ∑ l : I, B.equivFun g l • B l from (B.sum_repr g).symm]
    rw [map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [map_smul, hd, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, heq_coord,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    · intro l _ hlj; obtain ⟨dl, hdl⟩ := hAdT_pow_B k l
      have hne : (α ^ k) j ≠ (α ^ k) l := fun h ↦ hlj ((α ^ k).injective h.symm)
      rw [map_smul, hdl, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, heq_coord,
        ite_eq_right_iff.mpr fun h ↦ (hne h).elim, smul_zero, smul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  let eO : (O → K) ≃ₗ[K] endCentralizerSubmodule T := LinearEquiv.ofBijective eO_lin
    ⟨fun c₁ c₂ h ↦ funext fun o ↦ by
      simpa [hrepr_eO] using
        congrArg (fun f : endCentralizerSubmodule T ↦ B.equivFun f.1 (rep o)) h,
     fun f ↦ by
      let c : O → K := fun o ↦ B.equivFun f.1 (rep o)
      refine ⟨c, Subtype.ext (sub_eq_zero.mp (B.equivFun.injective <| funext fun i ↦ ?_)).symm⟩
      rw [map_zero, Pi.zero_apply]
      let g : endCentralizerSubmodule T := f - eO_lin c
      let o : O := ⟦i⟧
      obtain ⟨k, hk⟩ := Quotient.exact (hrep_class o)
      have hfix_g : (AdT ^ (k : ℕ)) g.1 = g.1 := by
        have h1 : AdT g.1 = g.1 := (hAdT_fix_iff g.1).mp g.2
        induction (k : ℕ) with
        | zero => rfl
        | succ n ihn => rw [pow_succ', mul_apply_eq_comp, ihn, h1]
      obtain ⟨d, hd⟩ := hrepr_AdT_pow (k : ℕ) g.1 (rep o)
      rw [hfix_g, hk] at hd
      have hrep0 : B.equivFun g.1 (rep o) = 0 := by
        change B.equivFun (f.1 - (eO_lin c).1) (rep o) = 0
        rw [map_sub, Pi.sub_apply, hrepr_eO, sub_self]
      change B.equivFun g.1 i = 0; rw [hd, hrep0, mul_zero]⟩
  rw [← LinearEquiv.finrank_eq eO, Module.finrank_fintype_fun_eq_card, hcard_O]

end AlgClosedLinearAlgebra

/-! ### Section 4: The Abelian `Q` Case -/

/-- Abelian $Q$ case of Aschbacher's lemma over an algebraically closed field $K$ of
characteristic $p$. -/
theorem exists_nonzero_fixed_over_algClosed_of_abelian {p q r : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    {Q X : Type*} [Group Q] [Finite Q] [IsMulCommutative Q] [Group X] [Finite X]
    (hQ : IsPGroup q Q) (hX : Nat.card X = r) (φ : X →* MulAut Q)
    (hφ : Function.Injective φ)
    {K W : Type*} [Field K] [IsAlgClosed K] [CharP K p] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]
    (ρ : Representation K (Q ⋊[φ] X) W) (hρ : Function.Injective ρ) :
    ∃ w : W, w ≠ 0 ∧ ∀ x : X, ρ (SemidirectProduct.inr x) w = w := by
  let _ : CommGroup Q := { ‹Group Q› with mul_comm := mul_comm' }
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x₀, hx₀_ord, hx₀_gen⟩ := exists_generator_of_prime_card hr hX
  let ρQ : Representation K Q W := ρ.comp SemidirectProduct.inl
  have hQ_ne : (Nat.card Q : K) ≠ 0 := by
    obtain ⟨n, hn⟩ := hQ.exists_card_eq; rw [hn, Nat.cast_pow]
    refine pow_ne_zero n fun hq0 ↦ hpq ?_
    exact (hq.eq_one_or_self_of_dvd p ((CharP.cast_eq_zero_iff K p q).mp hq0)).resolve_left
      (Fact.out : p.Prime).ne_one
  have hsup : ⨆ χ : Q →* Kˣ, weightSpace ρQ χ = ⊤ :=
    iSup_weightSpace_eq_top hQ_ne (Module.finrank K W) ρQ rfl
  have hind : iSupIndep (weightSpace ρQ) := weightSpace_iSupIndep ρQ
  have hshift : ∀ (x : X) (χ : Q →* Kˣ) (w : W), w ∈ weightSpace ρQ χ →
      ρ (SemidirectProduct.inr x) w ∈ weightSpace ρQ (χ.comp (φ x⁻¹).toMonoidHom) := by
    intro x χ w hw; rw [mem_weightSpace_iff] at hw ⊢; intro a
    have hconj : (SemidirectProduct.inl (φ := φ) a) * SemidirectProduct.inr x =
        SemidirectProduct.inr x * SemidirectProduct.inl (φ := φ) (φ x⁻¹ a) := by
      have h1 := SemidirectProduct.inl_aut (φ := φ) x (φ x⁻¹ a)
      simp only [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at h1
      calc (SemidirectProduct.inl (φ := φ) a) * SemidirectProduct.inr x
          = (SemidirectProduct.inr x * SemidirectProduct.inl (φ := φ) (φ x⁻¹ a) *
              SemidirectProduct.inr x⁻¹) * SemidirectProduct.inr x := by rw [← h1]
        _ = SemidirectProduct.inr x * SemidirectProduct.inl (φ := φ) (φ x⁻¹ a) := by
            rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    change ρ (SemidirectProduct.inl a) (ρ (SemidirectProduct.inr x) w) = _
    rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp,
      show ρ (SemidirectProduct.inl (φ x⁻¹ a)) w = (χ (φ x⁻¹ a) : K) • w from hw (φ x⁻¹ a),
      map_smul]; rfl
  have hex : ∃ χ : Q →* Kˣ, weightSpace ρQ χ ≠ ⊥ ∧ χ.comp (φ x₀⁻¹).toMonoidHom ≠ χ := by
    by_contra hall; push Not at hall
    have hx₀1 : x₀ ≠ 1 := fun h ↦ hr.ne_one (by rw [← hx₀_ord, h, orderOf_one])
    have hφx₀ : φ x₀⁻¹ ≠ 1 := fun h ↦ hx₀1 (inv_eq_one.mp (hφ (h.trans (map_one φ).symm)))
    obtain ⟨a, ha⟩ : ∃ a : Q, φ x₀⁻¹ a ≠ a := by
      by_contra h; push Not at h; exact hφx₀ (MulEquiv.ext h)
    let b : Q := φ x₀⁻¹ a * a⁻¹
    have hb_act : ∀ w : W, ρQ b w = w := fun w ↦
      Submodule.iSup_induction (weightSpace ρQ) (motive := fun w ↦ ρQ b w = w)
        (hsup.symm ▸ trivial)
        (fun χ u hu ↦ by
          by_cases hbot : weightSpace ρQ χ = ⊥
          · rw [hbot, Submodule.mem_bot] at hu; rw [hu, map_zero]
          · have hfa : χ (φ x₀⁻¹ a) = χ a := DFunLike.congr_fun (hall χ hbot) a
            have hχb : χ b = 1 := by
              change χ (φ x₀⁻¹ a * a⁻¹) = 1; rw [map_mul, hfa, map_inv, mul_inv_cancel]
            rw [mem_weightSpace_iff.mp hu b, hχb, Units.val_one, one_smul])
        (by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂])
    have hb_one : ρ (SemidirectProduct.inl b) = ρ 1 := by
      rw [map_one]
      exact LinearMap.ext fun w ↦ hb_act w
    exact (fun h ↦ ha (mul_inv_eq_one.mp h)) (SemidirectProduct.inl_injective (hρ hb_one))
  obtain ⟨χ, hχ_ne, hχ_move⟩ := hex
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ_ne
  let χs : Fin r → (Q →* Kˣ) := fun i ↦ χ.comp (φ (x₀ ^ (i : ℕ))⁻¹).toMonoidHom
  have hχs_inj : Function.Injective χs := fun i j hij ↦ by
    let stab : Subgroup X :=
      { carrier := {x : X | χ.comp (φ x).toMonoidHom = χ}
        one_mem' := MonoidHom.ext fun _ ↦ by simp
        mul_mem' := fun {x y} hx hy ↦ MonoidHom.ext fun a ↦ by
          simpa [map_mul] using (DFunLike.congr_fun hx (φ y a)).trans (DFunLike.congr_fun hy a)
        inv_mem' := fun {x} hx ↦ MonoidHom.ext fun a ↦ by
          have h2 : φ x (φ x⁻¹ a) = a := by
            rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
          simpa [h2] using (DFunLike.congr_fun hx (φ x⁻¹ a)).symm }
    have hstab_bot : stab = ⊥ := by
      rcases hr.eq_one_or_self_of_dvd _ (hX ▸ Subgroup.card_subgroup_dvd_card stab) with h1 | hEq
      · exact Subgroup.eq_bot_of_card_eq stab h1
      · exact (hχ_move ((Subgroup.eq_top_of_card_eq stab (hEq.trans hX.symm)).symm ▸ trivial :
          x₀⁻¹ ∈ stab)).elim
    have hmem : (x₀ ^ (i : ℕ))⁻¹ * (x₀ ^ (j : ℕ)) ∈ stab := MonoidHom.ext fun a ↦ by
      have h1 := DFunLike.congr_fun hij (φ (x₀ ^ (j : ℕ)) a)
      simp only [χs, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h1
      have h2 : (φ (x₀ ^ (j : ℕ))⁻¹) ((φ (x₀ ^ (j : ℕ))) a) = a := by
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
      rw [h2] at h1; simpa [map_mul] using h1
    rw [hstab_bot, Subgroup.mem_bot, inv_mul_eq_one] at hmem
    have hmod := pow_eq_pow_iff_modEq.mp hmem
    rw [Nat.ModEq, hx₀_ord, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact Fin.ext hmod
  let vs : Fin r → W := fun i ↦ ρ (SemidirectProduct.inr (x₀ ^ (i : ℕ))) v
  let w : W := ∑ i : Fin r, vs i
  have hw0 : w ≠ 0 := fun hw ↦ hv0 <| by
    have hall0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (hind.comp hχs_inj)
      Finset.univ vs (fun i _ ↦ hshift (x₀ ^ (i : ℕ)) χ v hv_mem) hw
    simpa [vs] using hall0 ⟨0, hr.pos⟩ (Finset.mem_univ _)
  have hw_fix0 : ρ (SemidirectProduct.inr x₀) w = w := by
    have hstep : ∀ i : Fin r, ρ (SemidirectProduct.inr x₀) (vs i) =
        vs (finCycleEquiv hr.pos i) := fun i ↦ by
      change ρ (SemidirectProduct.inr x₀) (ρ (SemidirectProduct.inr (x₀ ^ (i : ℕ))) v) =
        ρ (SemidirectProduct.inr (x₀ ^ ((i.1 + 1) % r))) v
      rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, ← pow_succ']
      congr 2; by_cases h : i.1 + 1 < r
      · rw [Nat.mod_eq_of_lt h]
      · rw [show i.1 + 1 = r by omega, Nat.mod_self, pow_zero, ← hx₀_ord, pow_orderOf_eq_one]
    calc ρ (SemidirectProduct.inr x₀) w
        = ∑ i : Fin r, vs (finCycleEquiv hr.pos i) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ hstep i
      _ = ∑ i : Fin r, vs i := Fintype.sum_equiv (finCycleEquiv hr.pos) _ _ (fun _ ↦ rfl)
  refine ⟨w, hw0, fun x ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hx₀_gen x
  rw [map_pow, map_pow]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, hw_fix0]

/-- **Aschbacher's fixed-point lemma (abelian $Q$ case)**: if $p, q, r$ are distinct primes, $X$
is a group of order $r$ acting faithfully on a finite abelian $q$-group $Q$, and $V$ is a faithful
$\mathrm{GF}(p)[Q \rtimes X]$-module, then $C_V(X) \ne 0$. -/
theorem aschbacher_exists_nonzero_fixed_of_abelian {p q r : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    {Q X : Type*} [Group Q] [Finite Q] [IsMulCommutative Q] [Group X] [Finite X]
    (hQ : IsPGroup q Q) (hX : Nat.card X = r) (φ : X →* MulAut Q)
    (hφ : Function.Injective φ)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (ρ : Representation (ZMod p) (Q ⋊[φ] X) V) (hρ : Function.Injective ρ) :
    ∃ v : V, v ≠ 0 ∧ ∀ x : X, ρ (SemidirectProduct.inr x) v = v := by
  obtain ⟨d, ρK, hρK_inj, hback⟩ := exists_faithful_algebraicClosure_rep hr hX φ ρ hρ
  exact hback (exists_nonzero_fixed_over_algClosed_of_abelian hq hr hpq hQ hX φ hφ ρK hρK_inj)

end Papers.arxiv_2411_19837

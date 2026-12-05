module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jooyoung Shin, "Jacobson radicals of Ore
   extensions", arXiv:2405.16342, https://arxiv.org/abs/2405.16342v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.RowenCenter
public import PaperLib.RingTheory.PowerSeries.OrePowerSeries
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2405_16342.Defs

import Mathlib.Data.ZMod.Basic

/-!
# Rowen's Center Lemma and Nilness of $J(R[x;\sigma,D]) \cap R$ for PI Rings (`arxiv-2405.16342`)

This module formalizes the polynomial-identity results of Section 3 of Jooyoung Shin,
*"Jacobson radicals of Ore extensions"* (`arXiv:2405.16342v3`), all proved unconditionally under
standard Lean axioms:

1. **Lemma 5 (`\label{l11}`, `main.tex:303-306`, Rowen 1980, Theorem 1.6.14)**:
   - `lemma5_rowen_center`: in any PI ring $R$ with trivial upper nilradical $N(R) = 0$, every
     nonzero two-sided ideal of $R$ intersects the center $Z(R)$ nontrivially.
2. **Lemma 6 (`\label{l12}`, `main.tex:309-317`)**:
   - `lemma6_mem_upperNilradical_of_pow_mem`: if $a + N(R) \in Z(R / N(R))$ and $a^t \in N(R)$,
     then $a \in N(R)$.
3. **Theorem 2 (`\label{t3}`, `main.tex:322-473`)**:
   - `theorem2_pi_jacobson_inter_le_upperNilradical`, `theorem2_pi_jacobson_inter_nil`, and
     `theorem2_pi_jacobson_inter_nil_ring`: for any PI ring $R$, locally torsion automorphism
     $\sigma$ of $R$, and $\sigma$-derivation $D$ on $R$ (even without assuming $q$-skewness),
     every element of $J(R[x;\sigma,D]) \cap R$ is nilpotent (equivalently,
     $J(R[x;\sigma,D]) \cap R \le N(R)$).
   - `theorem2_pi_jacobson_inter_nil_sigmaDerivIdeal`: the exact 1-to-1 statement of Theorem 2
     (`main.tex:322-326`), combining nilness with Lemmas 1 and 2 under $q$-skewness to conclude
     that $J(R[x;\sigma,D]) \cap R$ is a nil $(\sigma,D)$-ideal of $R$.
   - `theorem2_nonvacuity_witness`: concrete non-degenerate witness on the infinite-dimensional
     noncommutative PI algebra $M_2(\mathbb{Q}[t])$ with conjugation by $\mathrm{diag}(1, -1)$
     and a nonzero inner $\sigma$-derivation.
-/

public section

namespace Papers.arxiv_2405_16342

open TauCeti TauCeti.OreExtension PowerSeries

/-! ### 1. Lemma 5 and Lemma 6 -/

/-- **Lemma 5 (`\label{l11}`, `main.tex:303-306`, Rowen 1980, Theorem 1.6.14)**: Let $R$ be a PI
ring such that $N(R) = 0$. Then every nonzero two-sided ideal of $R$ intersects the center $Z(R)$
nontrivially. -/
theorem lemma5_rowen_center {R : Type*} [Ring R] [Algebra.IsPI ℤ R]
    (hN : Ring.upperNilradical R = ⊥) {I : Ideal R} [I.IsTwoSided] (hI : I ≠ ⊥) :
    ∃ c ∈ I, c ∈ Subring.center R ∧ c ≠ 0 :=
  Algebra.IsPI.exists_mem_center_ne_zero_of_upperNilradical_eq_bot hN hI

/-- **Lemma 6 (`\label{l12}`, `main.tex:309-317`)**: Let $R$ be a ring and $a \in R$ be such that
$a + N(R) \in Z(R / N(R))$. If $a^t \in N(R)$ for some $t \in \mathbb{N}$, then $a \in N(R)$. -/
theorem lemma6_mem_upperNilradical_of_pow_mem {R : Type*} [Ring R] {a : R} {t : ℕ}
    (hcent : Ideal.Quotient.mk (Ring.upperNilradical R) a ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    (hpow : a ^ t ∈ Ring.upperNilradical R) :
    a ∈ Ring.upperNilradical R := by
  let N := Ring.upperNilradical R
  let π := Ideal.Quotient.mk N
  have ha_nil : IsNilpotent a := by
    obtain ⟨m, hm⟩ := Ring.isNilpotent_of_mem_upperNilradical hpow
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [pow_zero, one_pow] at hm
      exact ⟨1, by rw [pow_one, ← mul_one a, hm, mul_zero]⟩
    · exact ⟨t * m, by rwa [pow_mul]⟩
  have hx_nil : IsNilpotent (π a) := ha_nil.map π
  let I : Ideal (R ⧸ N) := Ideal.span {π a}
  have hI2 : I.IsTwoSided := ⟨fun {y s} hy ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_eq_mul, mul_assoc, ← Subring.mem_center_iff.mp hcent s, ← mul_assoc]
    exact Submodule.mem_span_singleton.mpr ⟨r * s, rfl⟩⟩
  have hInil : ∀ y ∈ I, IsNilpotent y := by
    intro y hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨k, hk⟩ := hx_nil
    refine ⟨k, ?_⟩
    have hcomm : Commute r (π a) := Subring.mem_center_iff.mp hcent r
    rw [smul_eq_mul, hcomm.mul_pow, hk, mul_zero]
  have hIle : I ≤ Ring.upperNilradical (R ⧸ N) :=
    @Ring.le_upperNilradical_of_forall_isNilpotent (R ⧸ N) _ I hI2 hInil
  rw [Ring.upperNilradical_quotient_eq_bot R, le_bot_iff] at hIle
  have hmem : π a ∈ (⊥ : Ideal (R ⧸ N)) := hIle ▸ Ideal.subset_span (Set.mem_singleton (π a))
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hmem)

/-! ### 2. Automorphism Invariance of the Upper Nilradical -/

private theorem ringEquiv_mem_upperNilradical {R : Type*} [Ring R] (σ : R ≃+* R) {x : R}
    (hx : x ∈ Ring.upperNilradical R) : σ x ∈ Ring.upperNilradical R := by
  let N := Ring.upperNilradical R
  let I : Ideal R := N.comap σ.symm.toRingHom
  have hI2 : I.IsTwoSided := ⟨fun {a b} ha ↦ by
    change σ.symm (a * b) ∈ N
    rw [map_mul]
    exact (Ring.instIsTwoSidedUpperNilradical R).mul_mem_of_left (σ.symm b) ha⟩
  have hInil : ∀ y ∈ I, IsNilpotent y := by
    intro y hy
    have hny : IsNilpotent (σ.symm y) := Ring.isNilpotent_of_mem_upperNilradical hy
    have hny' : IsNilpotent (σ (σ.symm y)) := hny.map σ.toRingHom
    rwa [RingEquiv.apply_symm_apply] at hny'
  have hIle : I ≤ N := @Ring.le_upperNilradical_of_forall_isNilpotent R _ I hI2 hInil
  apply hIle
  change σ.symm (σ x) ∈ N
  rwa [RingEquiv.symm_apply_apply]

private theorem ringEquiv_mem_upperNilradical_iff {R : Type*} [Ring R] (σ : R ≃+* R) {x : R} :
    x ∈ Ring.upperNilradical R ↔ σ x ∈ Ring.upperNilradical R :=
  ⟨ringEquiv_mem_upperNilradical σ, fun h ↦ by
    simpa only [RingEquiv.symm_apply_apply] using ringEquiv_mem_upperNilradical σ.symm h⟩

private noncomputable def quotientUpperNilradicalEquiv {R : Type*} [Ring R] (σ : R ≃+* R) :
    (R ⧸ Ring.upperNilradical R) ≃+* (R ⧸ Ring.upperNilradical R) :=
  let f : (R ⧸ Ring.upperNilradical R) →+* (R ⧸ Ring.upperNilradical R) :=
    Ideal.Quotient.lift (Ring.upperNilradical R)
      ((Ideal.Quotient.mk (Ring.upperNilradical R)).comp σ.toRingHom)
      fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (ringEquiv_mem_upperNilradical σ ha)
  let g : (R ⧸ Ring.upperNilradical R) →+* (R ⧸ Ring.upperNilradical R) :=
    Ideal.Quotient.lift (Ring.upperNilradical R)
      ((Ideal.Quotient.mk (Ring.upperNilradical R)).comp σ.symm.toRingHom)
      fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (ringEquiv_mem_upperNilradical σ.symm ha)
  { toFun := f
    invFun := g
    left_inv := fun y ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [f, g, Ideal.Quotient.lift_mk, RingHom.comp_apply]
      change Ideal.Quotient.mk (Ring.upperNilradical R) (σ.symm (σ x)) = _
      rw [RingEquiv.symm_apply_apply]
    right_inv := fun y ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      simp only [f, g, Ideal.Quotient.lift_mk, RingHom.comp_apply]
      change Ideal.Quotient.mk (Ring.upperNilradical R) (σ (σ.symm x)) = _
      rw [RingEquiv.apply_symm_apply]
    map_mul' := f.map_mul
    map_add' := f.map_add }

private theorem quotientUpperNilradicalEquiv_mk {R : Type*} [Ring R] (σ : R ≃+* R) (x : R) :
    quotientUpperNilradicalEquiv σ (Ideal.Quotient.mk (Ring.upperNilradical R) x) =
      Ideal.Quotient.mk (Ring.upperNilradical R) (σ x) := by
  change Ideal.Quotient.lift (Ring.upperNilradical R)
      ((Ideal.Quotient.mk (Ring.upperNilradical R)).comp σ.toRingHom)
      (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (ringEquiv_mem_upperNilradical σ ha))
      (Ideal.Quotient.mk (Ring.upperNilradical R) x) = _
  rw [Ideal.Quotient.lift_mk]
  rfl

private noncomputable def ringEquivPow {A : Type*} [Ring A] (e : A ≃+* A) : ℕ → (A ≃+* A)
  | 0 => RingEquiv.refl A
  | n + 1 => (ringEquivPow e n).trans e

private theorem ringEquivPow_apply {A : Type*} [Ring A] (e : A ≃+* A) (n : ℕ) (x : A) :
    ringEquivPow e n x = (e : A → A)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg e ih

private theorem quotientUpperNilradicalEquivPow_mk {R : Type*} [Ring R] (σ : R ≃+* R) (m : ℕ)
    (x : R) :
    ringEquivPow (quotientUpperNilradicalEquiv σ) m
        (Ideal.Quotient.mk (Ring.upperNilradical R) x) =
      Ideal.Quotient.mk (Ring.upperNilradical R) ((σ : R → R)^[m] x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change quotientUpperNilradicalEquiv σ
        (ringEquivPow (quotientUpperNilradicalEquiv σ) m
          (Ideal.Quotient.mk (Ring.upperNilradical R) x)) = _
    rw [ih, quotientUpperNilradicalEquiv_mk, Function.iterate_succ_apply']

private theorem quotientUpperNilradicalEquivPow_mk_algEquiv {k R : Type*} [CommSemiring k]
    [Ring R] [Algebra k R] (σ : R ≃ₐ[k] R) (m : ℕ) (x : R) :
    ringEquivPow (quotientUpperNilradicalEquiv σ.toRingEquiv) m
        (Ideal.Quotient.mk (Ring.upperNilradical R) x) =
      Ideal.Quotient.mk (Ring.upperNilradical R) ((σ : R → R)^[m] x) :=
  quotientUpperNilradicalEquivPow_mk σ.toRingEquiv m x

private theorem ringEquiv_mem_center {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) {x : A}
    (hx : x ∈ Subring.center A) : e x ∈ Subring.center B := by
  rw [Subring.mem_center_iff] at hx ⊢
  intro b
  have h := congrArg e (hx (e.symm b))
  simpa only [map_mul, RingEquiv.apply_symm_apply] using h

private theorem iterate_fixed_mul_pi {α : Type*} (f : α → α) {a : α} {n : ℕ}
    (hn : f^[n] a = a) (k : ℕ) : f^[k * n] a = a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hn]

private theorem iterate_mod_eq_of_fixed {α : Type*} (f : α → α) {a : α} {n : ℕ}
    (hn : f^[n] a = a) (m : ℕ) : f^[m] a = f^[m % n] a := by
  conv_lhs => rw [← Nat.div_add_mod m n, mul_comm, add_comm]
  rw [Function.iterate_add_apply, iterate_fixed_mul_pi f hn]

private theorem list_prod_mem_of_exists_mem {R : Type*} [Ring R] {S : Ideal R} [S.IsTwoSided]
    {l : List R} (h : ∃ x ∈ l, x ∈ S) : l.prod ∈ S := by
  induction l with
  | nil =>
    rcases h with ⟨_, hmem, _⟩
    exact False.elim (List.not_mem_nil hmem)
  | cons y ys ih =>
    rw [List.prod_cons]
    rcases h with ⟨x, hx, hxS⟩
    rcases List.mem_cons.mp hx with rfl | hys
    · exact Ideal.mul_mem_right ys.prod S hxS
    · exact Ideal.mul_mem_left S y (ih ⟨x, hys, hxS⟩)

/-! ### 3. General Coefficient-Elimination Lemma Modulo `Ring.upperNilradical R` -/

private theorem exists_common_annihilator_of_forall {R : Type*} [Ring R] {A : Submonoid R}
    (hA_cent : ∀ r ∈ A,
      Ideal.Quotient.mk (Ring.upperNilradical R) r ∈
        Subring.center (R ⧸ Ring.upperNilradical R))
    {S : Finset ℕ} {g : ℕ → R}
    (hg : ∀ l ∈ S, ∃ ξ ∈ A, g l * ξ ∈ Ring.upperNilradical R) :
    ∃ Ξ ∈ A, ∀ l ∈ S, g l * Ξ ∈ Ring.upperNilradical R := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, A.one_mem, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
  | @insert a s _ ih =>
    obtain ⟨ξ, hξA, hξ⟩ := hg a (Finset.mem_insert_self a s)
    obtain ⟨Ξ, hΞA, hΞ⟩ := ih fun l hl ↦ hg l (Finset.mem_insert_of_mem hl)
    refine ⟨ξ * Ξ, A.mul_mem hξA hΞA, fun l hl ↦ ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_mul]
    rcases Finset.mem_insert.mp hl with rfl | hls
    · rw [← mul_assoc, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hξ, zero_mul]
    · rw [← Subring.mem_center_iff.mp (hA_cent ξ hξA) (Ideal.Quotient.mk _ Ξ), ← mul_assoc,
        ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hΞ l hls), zero_mul]

/-- Unified coefficient-elimination step in $R[x;\sigma,D]$ modulo $N = N(R)$: if
$p \in J(R[x;\sigma,D])$ has zero constant term and degree $\le d$ ($d > 0$), and $A$ is a
submonoid of $R$ central modulo $N$ containing every $\sigma^m(p_d)$, then $p_d \xi \in N$ for
some $\xi \in A$. -/
private theorem exists_coeff_mul_mem_upperNilradical {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] {σ : R ≃ₐ[k] R} {D : SigmaDerivation σ.toAlgHom}
    {p : OreExtension σ.toAlgHom D} {d : ℕ} (hd : 0 < d)
    (hpJ : p ∈ Ring.jacobson (OreExtension σ.toAlgHom D))
    (hp0 : coeff p 0 = 0) (hp_deg : ∀ s > d, coeff p s = 0)
    {A : Submonoid R}
    (hA_cent : ∀ r ∈ A,
      Ideal.Quotient.mk (Ring.upperNilradical R) r ∈
        Subring.center (R ⧸ Ring.upperNilradical R))
    (hA_mem : ∀ m : ℕ, (σ : R → R)^[m] (coeff p d) ∈ A) :
    ∃ ξ ∈ A, coeff p d * ξ ∈ Ring.upperNilradical R := by
  let N := Ring.upperNilradical R
  let π := Ideal.Quotient.mk N
  have hunit : IsUnit (1 + p) := by
    have hu := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hpJ) 1
    simpa only [one_mul] using hu
  obtain ⟨u, hu⟩ := hunit
  let f : OreExtension σ.toAlgHom D := ↑(u⁻¹) - 1
  have hqinv : f + p + f * p = 0 := by
    have hmul : (↑(u⁻¹) : OreExtension σ.toAlgHom D) * (1 + p) = 1 := by
      rw [← hu]
      exact Units.inv_mul u
    have hcalc : f + p + f * p = (↑(u⁻¹) : OreExtension σ.toAlgHom D) * (1 + p) - 1 := by
      dsimp only [f]
      rw [sub_mul, one_mul, add_assoc, ← add_sub_assoc, add_comm p, add_sub_cancel_right,
        sub_add_eq_add_sub, mul_add, mul_one]
    rw [hcalc, hmul, sub_self]
  have hf0 : coeff f 0 = 0 := by
    have h0 := congrArg (fun q : OreExtension σ.toAlgHom D ↦ coeff q 0) hqinv
    rw [coeff_add, coeff_add, coeff_zero, hp0, add_zero,
      OrePowerSeries.coeff_mul_oreExtension] at h0
    have hprod0 :
        ∑ mj ∈ Finset.antidiagonal 0, ∑ t ∈ Finset.range (f.natDegree + 1),
          coeff f (mj.1 + t) * OrePowerSeries.wordSum σ.toAlgHom D mj.1 t (coeff p mj.2) = 0 := by
      refine Finset.sum_eq_zero fun mj hmj ↦ ?_
      rw [Finset.mem_antidiagonal] at hmj
      have hmj2 : mj.2 = 0 := by omega
      rw [hmj2, hp0]
      exact Finset.sum_eq_zero fun t _ ↦ by rw [map_zero, mul_zero]
    rw [hprod0, add_zero] at h0
    exact h0
  let m : ℕ := f.natDegree
  have hstep : ∀ gap : ℕ, ∀ r : ℕ, 1 ≤ r → m + 1 - r ≤ gap →
      ∃ ξ ∈ A, coeff f r * ξ ∈ N := by
    intro gap
    induction gap with
    | zero =>
      intro r _ hle
      have hmr : m < r := by omega
      exact ⟨1, A.one_mem, by rw [coeff_eq_zero_of_natDegree_lt hmr, zero_mul]; exact N.zero_mem⟩
    | succ gap ih =>
      intro r hr1 hle
      by_cases hmr : m < r
      · exact ⟨1, A.one_mem, by rw [coeff_eq_zero_of_natDegree_lt hmr, zero_mul]; exact N.zero_mem⟩
      · have hih_Ioc : ∀ l ∈ Finset.Ioc r m, ∃ ξ ∈ A, coeff f l * ξ ∈ N := by
          intro l hl
          have hrl : r < l := (Finset.mem_Ioc.mp hl).1
          exact ih l (by omega) (by omega)
        obtain ⟨Ξ, hΞA, hΞ_Ioc⟩ := exists_common_annihilator_of_forall hA_cent hih_Ioc
        have hΞ_gt : ∀ l : ℕ, r < l → coeff f l * Ξ ∈ N := by
          intro l hrl
          by_cases hlm : l ≤ m
          · exact hΞ_Ioc l (Finset.mem_Ioc.mpr ⟨hrl, hlm⟩)
          · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hlm), zero_mul]
            exact N.zero_mem
        have hΞZ : π Ξ ∈ Subring.center (R ⧸ N) := hA_cent Ξ hΞA
        have hmul_zero : ∀ l : ℕ, r < l → ∀ w : R, π (coeff f l * w * Ξ) = 0 := by
          intro l hrl w
          rw [map_mul, map_mul, mul_assoc, Subring.mem_center_iff.mp hΞZ (π w), ← mul_assoc,
            ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hΞ_gt l hrl), zero_mul]
        have hcoeff := congrArg (fun q : OreExtension σ.toAlgHom D ↦ coeff q (r + d)) hqinv
        rw [coeff_add, coeff_add, coeff_zero, hp_deg (r + d) (by omega), add_zero,
          OrePowerSeries.coeff_mul_oreExtension] at hcoeff
        have hπ := congrArg (fun x : R ↦ π (x * Ξ)) hcoeff
        rw [zero_mul, map_zero, add_mul, map_add,
          Ideal.Quotient.eq_zero_iff_mem.mpr (hΞ_gt (r + d) (by omega)), zero_add,
          Finset.sum_mul, map_sum] at hπ
        have hsingle_mj :
            ∑ mj ∈ Finset.antidiagonal (r + d),
              π ((∑ t ∈ Finset.range (m + 1),
                coeff f (mj.1 + t) *
                  OrePowerSeries.wordSum σ.toAlgHom D mj.1 t (coeff p mj.2)) * Ξ) =
            π (coeff f r * (σ : R → R)^[r] (coeff p d) * Ξ) := by
          rw [Finset.sum_eq_single (r, d)]
          · rw [Finset.sum_mul, map_sum, Finset.sum_eq_single 0]
            · rw [add_zero, OrePowerSeries.wordSum_zero_right]
              rfl
            · intro t _ ht0
              exact hmul_zero (r + t) (by omega) _
            · intro h0
              exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos m)))
          · rintro ⟨i, s⟩ his hne
            rw [Finset.mem_antidiagonal] at his
            rw [Finset.sum_mul, map_sum]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            by_cases hsd : s ≤ d
            · have hir : r < i := by
                by_contra hle'
                have hi_eq : i = r := by omega
                have hs_eq : s = d := by omega
                exact hne (Prod.ext hi_eq hs_eq)
              exact hmul_zero (i + t) (by omega) _
            · rw [hp_deg s (Nat.lt_of_not_ge hsd), map_zero, mul_zero, zero_mul, map_zero]
          · intro hmem
            exact False.elim (hmem (Finset.mem_antidiagonal.mpr rfl))
        rw [hsingle_mj] at hπ
        refine ⟨(σ : R → R)^[r] (coeff p d) * Ξ, A.mul_mem (hA_mem r) hΞA, ?_⟩
        rw [← mul_assoc]
        exact Ideal.Quotient.eq_zero_iff_mem.mp hπ
  have hall_Icc : ∀ l ∈ Finset.Icc 1 m, ∃ ξ ∈ A, coeff f l * ξ ∈ N := fun l hl ↦
    hstep (m + 1 - l) l (Finset.mem_Icc.mp hl).1 le_rfl
  obtain ⟨Ξ, hΞA, hΞ_Icc⟩ := exists_common_annihilator_of_forall hA_cent hall_Icc
  have hΞ_all : ∀ l : ℕ, coeff f l * Ξ ∈ N := by
    intro l
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [hf0, zero_mul]
      exact N.zero_mem
    · by_cases hlm : l ≤ m
      · exact hΞ_Icc l (Finset.mem_Icc.mpr ⟨hl, hlm⟩)
      · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hlm), zero_mul]
        exact N.zero_mem
  have hΞZ : π Ξ ∈ Subring.center (R ⧸ N) := hA_cent Ξ hΞA
  have hcoeff_d := congrArg (fun q : OreExtension σ.toAlgHom D ↦ coeff q d) hqinv
  rw [coeff_add, coeff_add, coeff_zero, OrePowerSeries.coeff_mul_oreExtension] at hcoeff_d
  have hπd := congrArg (fun x : R ↦ π (x * Ξ)) hcoeff_d
  rw [zero_mul, map_zero, add_mul, add_mul, map_add, map_add,
    Ideal.Quotient.eq_zero_iff_mem.mpr (hΞ_all d), zero_add, Finset.sum_mul, map_sum] at hπd
  have hprod_d :
      ∑ mj ∈ Finset.antidiagonal d,
        π ((∑ t ∈ Finset.range (m + 1),
          coeff f (mj.1 + t) *
            OrePowerSeries.wordSum σ.toAlgHom D mj.1 t (coeff p mj.2)) * Ξ) = 0 := by
    refine Finset.sum_eq_zero fun mj _ ↦ ?_
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [map_mul, map_mul, mul_assoc, Subring.mem_center_iff.mp hΞZ _, ← mul_assoc, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr (hΞ_all (mj.1 + t)), zero_mul]
  rw [hprod_d, add_zero] at hπd
  exact ⟨Ξ, hΞA, Ideal.Quotient.eq_zero_iff_mem.mp hπd⟩

/-! ### 4. Theorem 2: Nilness of $J(R[x;\sigma,D]) \cap R$ for PI Rings -/

private theorem exists_center_jacobsonInter_notMem_upperNilradical {k R : Type*}
    [CommSemiring k] [Ring R] [Algebra k R] [Algebra.IsPI ℤ R] (σ : R ≃ₐ[k] R)
    (D : SigmaDerivation σ.toAlgHom)
    (hnot : ¬ jacobsonInterIdeal σ.toAlgHom D ≤ Ring.upperNilradical R) :
    ∃ a ∈ jacobsonInterIdeal σ.toAlgHom D,
      Ideal.Quotient.mk (Ring.upperNilradical R) a ∈
        Subring.center (R ⧸ Ring.upperNilradical R) ∧
      a ∉ Ring.upperNilradical R := by
  let N := Ring.upperNilradical R
  let π := Ideal.Quotient.mk N
  let S := jacobsonInterIdeal σ.toAlgHom D
  let L : Ideal (R ⧸ N) :=
    { carrier := π '' (S : Set R)
      zero_mem' := ⟨0, S.zero_mem, map_zero π⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, S.add_mem hx hy, map_add π x y⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact ⟨s * x, Ideal.mul_mem_left S s hx, map_mul π s x⟩ }
  have hL2 : L.IsTwoSided := ⟨fun {y r} hy ↦ by
    rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨x * s, Ideal.mul_mem_right s S hx, map_mul π x s⟩⟩
  have hLne : L ≠ ⊥ := by
    intro hbot
    apply hnot
    intro x hx
    have hxL : π x ∈ (⊥ : Ideal (R ⧸ N)) := hbot ▸ ⟨x, hx, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hxL)
  have hPIQ : Algebra.IsPI ℤ (R ⧸ N) :=
    Algebra.IsPI.of_surjective (Ideal.Quotient.mkₐ ℤ N) Ideal.Quotient.mk_surjective
  have hNQ : Ring.upperNilradical (R ⧸ N) = ⊥ := Ring.upperNilradical_quotient_eq_bot R
  obtain ⟨c, hcL, hcZ, hc0⟩ :=
    @lemma5_rowen_center (R ⧸ N) _ hPIQ hNQ L hL2 hLne
  rcases hcL with ⟨a, haS, hπa_eq⟩
  have haZ : π a ∈ Subring.center (R ⧸ N) := hπa_eq.symm ▸ hcZ
  have haN : a ∉ N := fun haN ↦ hc0 (hπa_eq ▸ Ideal.Quotient.eq_zero_iff_mem.mpr haN)
  exact ⟨a, haS, haZ, haN⟩

private theorem iterate_mem_center_quotient {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R ≃ₐ[k] R) {a : R}
    (haZ : Ideal.Quotient.mk (Ring.upperNilradical R) a ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    (m : ℕ) :
    Ideal.Quotient.mk (Ring.upperNilradical R) ((σ : R → R)^[m] a) ∈
      Subring.center (R ⧸ Ring.upperNilradical R) := by
  rw [← quotientUpperNilradicalEquivPow_mk_algEquiv σ m a]
  exact ringEquiv_mem_center (ringEquivPow (quotientUpperNilradicalEquiv σ.toRingEquiv) m) haZ

private noncomputable def orbitCenterElem {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R ≃ₐ[k] R) {a : R}
    (haZ : Ideal.Quotient.mk (Ring.upperNilradical R) a ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    (n : ℕ) (i : ZMod n) : Subring.center (R ⧸ Ring.upperNilradical R) :=
  ⟨Ideal.Quotient.mk (Ring.upperNilradical R) ((σ : R → R)^[i.val] a),
    iterate_mem_center_quotient σ haZ i.val⟩

private theorem orbitCenterElem_zero {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R ≃ₐ[k] R) {a : R}
    (haZ : Ideal.Quotient.mk (Ring.upperNilradical R) a ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    (n : ℕ) :
    (orbitCenterElem σ haZ n 0 : R ⧸ Ring.upperNilradical R) =
      Ideal.Quotient.mk (Ring.upperNilradical R) a := by
  change Ideal.Quotient.mk (Ring.upperNilradical R) ((σ : R → R)^[(0 : ZMod n).val] a) = _
  rw [ZMod.val_zero, Function.iterate_zero_apply]

private theorem orbitCenterElem_shift {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R ≃ₐ[k] R) {a : R}
    (haZ : Ideal.Quotient.mk (Ring.upperNilradical R) a ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    {n : ℕ} [NeZero n] (hσn : (σ : R → R)^[n] a = a) (i : ZMod n) (m : ℕ) :
    ringEquivPow (quotientUpperNilradicalEquiv σ.toRingEquiv) m
        (orbitCenterElem σ haZ n i : R ⧸ Ring.upperNilradical R) =
      (orbitCenterElem σ haZ n (i + (m : ZMod n)) : R ⧸ Ring.upperNilradical R) := by
  change ringEquivPow (quotientUpperNilradicalEquiv σ.toRingEquiv) m
      (Ideal.Quotient.mk (Ring.upperNilradical R) ((σ : R → R)^[i.val] a)) =
    Ideal.Quotient.mk (Ring.upperNilradical R) ((σ : R → R)^[(i + (m : ZMod n)).val] a)
  rw [quotientUpperNilradicalEquivPow_mk_algEquiv, ← Function.iterate_add_apply,
    iterate_mod_eq_of_fixed (σ : R → R) hσn (m + i.val)]
  have hval : (i + (m : ZMod n)).val = (m + i.val) % n := by
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, add_comm]
  rw [hval]

private def orbitProd {R : Type*} [Ring R] (σ : R → R) (a : R) (n : ℕ)
    (T : Finset (ZMod n)) : R :=
  (((List.finRange n).filter (fun i : Fin n ↦ ((i.1 : ZMod n) ∈ T))).map
    (fun i : Fin n ↦ σ^[i.1] a)).prod

private theorem orbitProd_mk {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R ≃ₐ[k] R) {a : R}
    (haZ : Ideal.Quotient.mk (Ring.upperNilradical R) a ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    {n : ℕ} [NeZero n] (T : Finset (ZMod n)) :
    Ideal.Quotient.mk (Ring.upperNilradical R) (orbitProd (σ : R → R) a n T) =
      ((∏ i ∈ T, orbitCenterElem σ haZ n i :
        Subring.center (R ⧸ Ring.upperNilradical R)) : R ⧸ Ring.upperNilradical R) := by
  let N := Ring.upperNilradical R
  let π := Ideal.Quotient.mk N
  let Z := Subring.center (R ⧸ N)
  let Lf : List (Fin n) :=
    (List.finRange n).filter (fun i : Fin n ↦ ((i.1 : ZMod n) ∈ T))
  have hcast_inj : Function.Injective (fun i : Fin n ↦ (i.1 : ZMod n)) := by
    intro i j hij
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] at hval
    exact Fin.ext hval
  have hnodup : Lf.Nodup := (List.nodup_finRange n).filter _
  have hval_list :
      π (orbitProd (σ : R → R) a n T) =
        Z.subtype (Lf.map (fun i : Fin n ↦ orbitCenterElem σ haZ n (i.1 : ZMod n))).prod := by
    change π (((List.finRange n).filter (fun i : Fin n ↦ ((i.1 : ZMod n) ∈ T))).map
        (fun i : Fin n ↦ (σ : R → R)^[i.1] a)).prod = _
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ ↦ ?_
    change π ((σ : R → R)^[i.1] a) = π ((σ : R → R)^[((i.1 : ZMod n).val)] a)
    rw [ZMod.val_natCast_of_lt i.2]
  rw [hval_list]
  change (((Lf.map (fun i : Fin n ↦ orbitCenterElem σ haZ n (i.1 : ZMod n))).prod : Z) :
      R ⧸ N) = _
  congr 1
  rw [← List.prod_toFinset (f := fun i : Fin n ↦ orbitCenterElem σ haZ n (i.1 : ZMod n)) hnodup]
  have himg : Lf.toFinset.image (fun i : Fin n ↦ (i.1 : ZMod n)) = T := by
    ext x
    simp only [Finset.mem_image, List.mem_toFinset, Lf, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hiT, rfl⟩
      exact hiT
    · intro hxT
      refine ⟨⟨x.val, ZMod.val_lt x⟩, ?_, ZMod.natCast_zmod_val x⟩
      simpa only [ZMod.natCast_zmod_val] using hxT
  rw [← himg, Finset.prod_image (fun i _ j _ hij ↦ hcast_inj hij)]

private theorem orbitProd_mem_jacobsonInterIdeal {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] (σ : R ≃ₐ[k] R) (D : SigmaDerivation σ.toAlgHom) {a : R}
    (haS : a ∈ jacobsonInterIdeal σ.toAlgHom D) {n : ℕ} (hn_pos : 0 < n)
    {T : Finset (ZMod n)} (h0T : (0 : ZMod n) ∈ T) :
    orbitProd (σ : R → R) a n T ∈ jacobsonInterIdeal σ.toAlgHom D := by
  apply list_prod_mem_of_exists_mem
  refine ⟨a, ?_, haS⟩
  refine List.mem_map.mpr ⟨⟨0, hn_pos⟩, ?_, rfl⟩
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Nat.cast_zero]
  exact h0T

private theorem orbitProd_shift_mk {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R ≃ₐ[k] R) {a : R}
    (haZ : Ideal.Quotient.mk (Ring.upperNilradical R) a ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    {n : ℕ} [NeZero n] (hσn : (σ : R → R)^[n] a = a) (U : Finset (ZMod n)) (m : ℕ) :
    ringEquivPow (quotientUpperNilradicalEquiv σ.toRingEquiv) m
        (Ideal.Quotient.mk (Ring.upperNilradical R) (orbitProd (σ : R → R) a n U)) =
      Ideal.Quotient.mk (Ring.upperNilradical R)
        (orbitProd (σ : R → R) a n (U.image (· + (m : ZMod n)))) := by
  let N := Ring.upperNilradical R
  let Z := Subring.center (R ⧸ N)
  let qEquiv := quotientUpperNilradicalEquiv σ.toRingEquiv
  let qZ : Z →* Z :=
    { toFun := fun x ↦
        ⟨ringEquivPow qEquiv m x.1, ringEquiv_mem_center (ringEquivPow qEquiv m) x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y ↦ Subtype.ext (map_mul _ x.1 y.1) }
  rw [orbitProd_mk σ haZ U, orbitProd_mk σ haZ (U.image (· + (m : ZMod n)))]
  change (qZ (∏ i ∈ U, orbitCenterElem σ haZ n i) : R ⧸ N) =
    ((∏ j ∈ U.image (· + (m : ZMod n)), orbitCenterElem σ haZ n j : Z) : R ⧸ N)
  congr 1
  rw [map_prod, Finset.prod_image (fun _ _ _ _ h ↦ add_right_cancel h)]
  exact Finset.prod_congr rfl fun i _ ↦ Subtype.ext (orbitCenterElem_shift σ haZ hσn i m)

private theorem submonoid_closure_iterate_repr {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R ≃ₐ[k] R) {a : R}
    (haZ : Ideal.Quotient.mk (Ring.upperNilradical R) a ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    {n : ℕ} [NeZero n] (hσn : (σ : R → R)^[n] a = a)
    {ξ : R} (hξ : ξ ∈ Submonoid.closure (Set.range fun i : ℕ ↦ (σ : R → R)^[i] a)) :
    ∃ e : ZMod n → ℕ,
      Ideal.Quotient.mk (Ring.upperNilradical R) ξ =
        ((∏ i : ZMod n, orbitCenterElem σ haZ n i ^ e i :
          Subring.center (R ⧸ Ring.upperNilradical R)) : R ⧸ Ring.upperNilradical R) := by
  classical
  let N := Ring.upperNilradical R
  let π := Ideal.Quotient.mk N
  let Z := Subring.center (R ⧸ N)
  refine Submonoid.closure_induction
    (motive := fun x _ ↦ ∃ e : ZMod n → ℕ,
      π x = ((∏ i : ZMod n, orbitCenterElem σ haZ n i ^ e i : Z) : R ⧸ N))
    ?_ ?_ ?_ hξ
  · rintro _ ⟨m, rfl⟩
    refine ⟨Pi.single (m : ZMod n) 1, ?_⟩
    rw [Finset.prod_eq_single (m : ZMod n)]
    · simp only [Pi.single_eq_same, pow_one]
      change π ((σ : R → R)^[m] a) = π ((σ : R → R)^[(m : ZMod n).val] a)
      rw [ZMod.val_natCast, iterate_mod_eq_of_fixed (σ : R → R) hσn m]
    · intro i _ him
      rw [Pi.single_eq_of_ne him, pow_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · refine ⟨fun _ ↦ 0, ?_⟩
    simp
  · rintro x y _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    refine ⟨fun i ↦ e₁ i + e₂ i, ?_⟩
    rw [map_mul, he₁, he₂]
    change Z.subtype (∏ i : ZMod n, orbitCenterElem σ haZ n i ^ e₁ i) *
        Z.subtype (∏ i : ZMod n, orbitCenterElem σ haZ n i ^ e₂ i) =
      Z.subtype (∏ i : ZMod n, orbitCenterElem σ haZ n i ^ (e₁ i + e₂ i))
    rw [← map_mul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦
      (pow_add (orbitCenterElem σ haZ n i) (e₁ i) (e₂ i)).symm

/-- Step A of Theorem 2: coefficient elimination on `C a * X ^ n ∈ J` shows that
the full orbit product `∏_{i < n} σ^i(a)` lies in `Ring.upperNilradical R`. -/
private theorem orbitProd_univ_mem_upperNilradical {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] (σ : R ≃ₐ[k] R) (D : SigmaDerivation σ.toAlgHom) {a : R}
    (haS : a ∈ jacobsonInterIdeal σ.toAlgHom D)
    (haZ : Ideal.Quotient.mk (Ring.upperNilradical R) a ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    {n : ℕ} [NeZero n] (hn_pos : 0 < n) (hσn : (σ : R → R)^[n] a = a) :
    orbitProd (σ : R → R) a n Finset.univ ∈ Ring.upperNilradical R := by
  let N := Ring.upperNilradical R
  let π := Ideal.Quotient.mk N
  let Z := Subring.center (R ⧸ N)
  let A : Submonoid R := Submonoid.closure (Set.range fun i : ℕ ↦ (σ : R → R)^[i] a)
  have hA_cent : ∀ r ∈ A, π r ∈ Z := by
    intro r hr
    refine Submonoid.closure_induction (motive := fun x _ ↦ π x ∈ Z) ?_ ?_ ?_ hr
    · rintro _ ⟨i, rfl⟩
      exact iterate_mem_center_quotient σ haZ i
    · rw [map_one]
      exact Z.one_mem
    · intro x y _ _ hx hy
      rw [map_mul]
      exact Z.mul_mem hx hy
  let pA : OreExtension σ.toAlgHom D := C a * X ^ n
  have hpA_mono : pA = monomial n a := C_mul_X_pow_eq_monomial a n
  have hpAJ : pA ∈ Ring.jacobson (OreExtension σ.toAlgHom D) :=
    Ideal.mul_mem_right (X ^ n) _ (mem_jacobsonInterIdeal_iff.mp haS)
  have hpA0 : coeff pA 0 = 0 := by
    rw [hpA_mono, coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ False.elim (hn_pos.ne' h))]
  have hpA_deg : ∀ s > n, coeff pA s = 0 := fun s hs ↦ by
    rw [hpA_mono, coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ False.elim (hs.ne h))]
  have hpA_n : coeff pA n = a := by
    rw [hpA_mono, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
  obtain ⟨ξA, hξA_mem, haξA⟩ := exists_coeff_mul_mem_upperNilradical (σ := σ) (D := D) hn_pos
    hpAJ hpA0 hpA_deg hA_cent (fun m ↦ by
      rw [hpA_n]
      exact Submonoid.subset_closure ⟨m, rfl⟩)
  rw [hpA_n] at haξA
  obtain ⟨eA, heA⟩ := submonoid_closure_iterate_repr σ haZ hσn hξA_mem
  let e' : ZMod n → ℕ := fun i ↦ eA i + if i = 0 then 1 else 0
  let M : ℕ := Finset.univ.sup e' + 1
  have hprod_e' :
      ((∏ i : ZMod n, orbitCenterElem σ haZ n i ^ e' i : Z) : R ⧸ N) = 0 := by
    have hsplit :
        (∏ i : ZMod n, orbitCenterElem σ haZ n i ^ e' i : Z) =
          orbitCenterElem σ haZ n 0 * ∏ i : ZMod n, orbitCenterElem σ haZ n i ^ eA i := by
      have hmul :
          (∏ i : ZMod n, orbitCenterElem σ haZ n i ^ e' i : Z) =
            (∏ i : ZMod n, orbitCenterElem σ haZ n i ^ eA i) *
              ∏ i : ZMod n, orbitCenterElem σ haZ n i ^ (if i = 0 then 1 else 0) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ pow_add (orbitCenterElem σ haZ n i) (eA i) _
      have hzero :
          (∏ i : ZMod n, orbitCenterElem σ haZ n i ^ (if i = 0 then 1 else 0) : Z) =
            orbitCenterElem σ haZ n 0 := by
        rw [Finset.prod_eq_single (0 : ZMod n)]
        · simp
        · intro i _ hi0
          simp [hi0]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      rw [hmul, hzero, mul_comm]
    rw [hsplit]
    change Z.subtype
        (orbitCenterElem σ haZ n 0 * ∏ i : ZMod n, orbitCenterElem σ haZ n i ^ eA i) = 0
    rw [map_mul]
    change (orbitCenterElem σ haZ n 0 : R ⧸ N) *
        ((∏ i : ZMod n, orbitCenterElem σ haZ n i ^ eA i : Z) : R ⧸ N) = 0
    rw [← heA, orbitCenterElem_zero, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr haξA
  have hpow_mem : (orbitProd (σ : R → R) a n Finset.univ) ^ M ∈ N := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, orbitProd_mk σ haZ Finset.univ]
    change Z.subtype ((∏ i : ZMod n, orbitCenterElem σ haZ n i) ^ M) = 0
    have hfactor :
        (∏ i : ZMod n, orbitCenterElem σ haZ n i) ^ M =
          (∏ i : ZMod n, orbitCenterElem σ haZ n i ^ e' i) *
            ∏ i : ZMod n, orbitCenterElem σ haZ n i ^ (M - e' i) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hle : e' i ≤ M := Nat.le_succ_of_le (Finset.le_sup (f := e') (Finset.mem_univ i))
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hfactor, map_mul]
    change ((∏ i : ZMod n, orbitCenterElem σ haZ n i ^ e' i : Z) : R ⧸ N) * _ = 0
    rw [hprod_e', zero_mul]
  have hcent_univ : π (orbitProd (σ : R → R) a n Finset.univ) ∈ Z := by
    rw [orbitProd_mk σ haZ Finset.univ]
    exact (∏ i : ZMod n, orbitCenterElem σ haZ n i : Z).2
  exact lemma6_mem_upperNilradical_of_pow_mem hcent_univ hpow_mem

/-- Step B of Theorem 2: choose a maximum-cardinality subset `T ⊆ ZMod n` with
`orbitProd T ∉ N`, translate so `0 ∈ T`, and extract its minimal positive period `d` together with
the orthogonality property `a₁ * σ^m(a₁) ∈ N` for `1 ≤ m < d`. -/
private theorem exists_minimalPeriod_orbit_witness {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] (σ : R ≃ₐ[k] R) (D : SigmaDerivation σ.toAlgHom) {a : R}
    (haS : a ∈ jacobsonInterIdeal σ.toAlgHom D)
    (haZ : Ideal.Quotient.mk (Ring.upperNilradical R) a ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    (haN : a ∉ Ring.upperNilradical R) {n : ℕ} [NeZero n] (hn_pos : 0 < n)
    (hσn : (σ : R → R)^[n] a = a) :
    ∃ (a₁ : R) (d : ℕ), 0 < d ∧
      a₁ ∈ jacobsonInterIdeal σ.toAlgHom D ∧
      Ideal.Quotient.mk (Ring.upperNilradical R) a₁ ∈
        Subring.center (R ⧸ Ring.upperNilradical R) ∧
      a₁ ∉ Ring.upperNilradical R ∧
      Ideal.Quotient.mk (Ring.upperNilradical R) ((σ : R → R)^[d] a₁) =
        Ideal.Quotient.mk (Ring.upperNilradical R) a₁ ∧
      ∀ m : ℕ, 1 ≤ m → m < d → a₁ * (σ : R → R)^[m] a₁ ∈ Ring.upperNilradical R := by
  classical
  let N := Ring.upperNilradical R
  let π := Ideal.Quotient.mk N
  let Z := Subring.center (R ⧸ N)
  let qEquiv : (R ⧸ N) ≃+* (R ⧸ N) := quotientUpperNilradicalEquiv σ.toRingEquiv
  let ℱ : Finset (Finset (ZMod n)) :=
    Finset.univ.filter fun T ↦ orbitProd (σ : R → R) a n T ∉ N
  have h0_mem_ℱ : ({0} : Finset (ZMod n)) ∈ ℱ := by
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hmem
    have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [orbitProd_mk σ haZ {0}, Finset.prod_singleton, orbitCenterElem_zero] at h0
    exact haN (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨T₀, hT₀_mem, hT₀_max⟩ := Finset.exists_max_image ℱ Finset.card ⟨{0}, h0_mem_ℱ⟩
  have hT₀_notN : orbitProd (σ : R → R) a n T₀ ∉ N := (Finset.mem_filter.mp hT₀_mem).2
  have hT₀_card_pos : 0 < T₀.card := by
    have hle := hT₀_max {0} h0_mem_ℱ
    simp only [Finset.card_singleton] at hle
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hT₀_card_pos
  let T : Finset (ZMod n) := T₀.image (fun i ↦ i - i₀)
  have h0_mem_T : (0 : ZMod n) ∈ T := Finset.mem_image.mpr ⟨i₀, hi₀, sub_self i₀⟩
  have hT_card : T.card = T₀.card := Finset.card_image_of_injective T₀ sub_left_injective
  have hT_notN : orbitProd (σ : R → R) a n T ∉ N := by
    let k₀ : ℕ := (-i₀).val
    have hT_eq : T = T₀.image (· + (k₀ : ZMod n)) := by
      ext x
      simp only [T, Finset.mem_image, k₀, ZMod.natCast_zmod_val, sub_eq_add_neg]
    intro hTN
    have h0 : π (orbitProd (σ : R → R) a n T) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hTN
    rw [hT_eq, ← orbitProd_shift_mk σ haZ hσn T₀ k₀] at h0
    have hT₀_zero : π (orbitProd (σ : R → R) a n T₀) = 0 :=
      (ringEquivPow qEquiv k₀).injective (h0.trans (map_zero _).symm)
    exact hT₀_notN (Ideal.Quotient.eq_zero_iff_mem.mp hT₀_zero)
  have hT_max : ∀ U : Finset (ZMod n), T.card < U.card → orbitProd (σ : R → R) a n U ∈ N := by
    intro U hlt
    by_contra hnotN
    have hle := hT₀_max U (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hnotN⟩)
    omega
  let a₁ : R := orbitProd (σ : R → R) a n T
  have ha₁S : a₁ ∈ jacobsonInterIdeal σ.toAlgHom D :=
    orbitProd_mem_jacobsonInterIdeal σ D haS hn_pos h0_mem_T
  have ha₁Z : π a₁ ∈ Z := by
    rw [orbitProd_mk σ haZ T]
    exact (∏ i ∈ T, orbitCenterElem σ haZ n i : Z).2
  have ha₁_shift : ∀ m : ℕ,
      π ((σ : R → R)^[m] a₁) =
        π (orbitProd (σ : R → R) a n (T.image (· + (m : ZMod n)))) := fun m ↦ by
    rw [← quotientUpperNilradicalEquivPow_mk_algEquiv σ m a₁]
    exact orbitProd_shift_mk σ haZ hσn T m
  have hex_d : ∃ m : ℕ, 0 < m ∧ T.image (· + (m : ZMod n)) = T := ⟨n, hn_pos, by simp⟩
  let d : ℕ := Nat.find hex_d
  have hd_pos : 0 < d := (Nat.find_spec hex_d).1
  have hd_eq : T.image (· + (d : ZMod n)) = T := (Nat.find_spec hex_d).2
  have hd_min : ∀ m : ℕ, 0 < m → m < d → T.image (· + (m : ZMod n)) ≠ T :=
    fun m hm hmd heq ↦ Nat.find_min hex_d hmd ⟨hm, heq⟩
  have ha₁_period : π ((σ : R → R)^[d] a₁) = π a₁ := by
    rw [ha₁_shift d, hd_eq]
  have ha₁_ortho : ∀ m : ℕ, 1 ≤ m → m < d → a₁ * (σ : R → R)^[m] a₁ ∈ N := by
    intro m hm1 hmd
    let T' : Finset (ZMod n) := T.image (· + (m : ZMod n))
    have hT'_ne : T' ≠ T := hd_min m (by omega) hmd
    have hT'_card : T'.card = T.card := Finset.card_image_of_injective T (add_left_injective _)
    have hnot_sub : ¬ T' ⊆ T := fun hsub ↦
      hT'_ne (Finset.eq_of_subset_of_card_le hsub hT'_card.ge)
    obtain ⟨j, hjT', hjT⟩ := Finset.not_subset.mp hnot_sub
    have hins_mem : orbitProd (σ : R → R) a n (insert j T) ∈ N := by
      apply hT_max (insert j T)
      rw [Finset.card_insert_of_notMem hjT]
      omega
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ha₁_shift m,
      orbitProd_mk σ haZ T, orbitProd_mk σ haZ T']
    change Z.subtype (∏ i ∈ T, orbitCenterElem σ haZ n i) *
        Z.subtype (∏ i ∈ T', orbitCenterElem σ haZ n i) = 0
    rw [← map_mul]
    have hfactor :
        (∏ i ∈ T, orbitCenterElem σ haZ n i) * (∏ i ∈ T', orbitCenterElem σ haZ n i) =
          (∏ i ∈ insert j T, orbitCenterElem σ haZ n i) *
            (∏ i ∈ T'.erase j, orbitCenterElem σ haZ n i) := by
      rw [← Finset.mul_prod_erase T' (orbitCenterElem σ haZ n) hjT', Finset.prod_insert hjT,
        mul_left_comm, mul_assoc]
    rw [hfactor, map_mul]
    change ((∏ i ∈ insert j T, orbitCenterElem σ haZ n i : Z) : R ⧸ N) * _ = 0
    rw [← orbitProd_mk σ haZ (insert j T), Ideal.Quotient.eq_zero_iff_mem.mpr hins_mem, zero_mul]
  exact ⟨a₁, d, hd_pos, ha₁S, ha₁Z, hT_notN, ha₁_period, ha₁_ortho⟩

private theorem orbitSum_props {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R ≃ₐ[k] R) {a₁ : R} {d : ℕ} (hd_pos : 0 < d)
    (ha₁Z : Ideal.Quotient.mk (Ring.upperNilradical R) a₁ ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    (ha₁N : a₁ ∉ Ring.upperNilradical R)
    (ha₁_period : Ideal.Quotient.mk (Ring.upperNilradical R) ((σ : R → R)^[d] a₁) =
      Ideal.Quotient.mk (Ring.upperNilradical R) a₁)
    (ha₁_ortho : ∀ m : ℕ, 1 ≤ m → m < d → a₁ * (σ : R → R)^[m] a₁ ∈ Ring.upperNilradical R) :
    let a₂ : R := ∑ r ∈ Finset.range d, (σ : R → R)^[r] a₁
    Ideal.Quotient.mk (Ring.upperNilradical R) a₂ ∈
        Subring.center (R ⧸ Ring.upperNilradical R) ∧
      (∀ m : ℕ, Ideal.Quotient.mk (Ring.upperNilradical R) ((σ : R → R)^[m] a₂) =
        Ideal.Quotient.mk (Ring.upperNilradical R) a₂) ∧
      a₂ ∉ Ring.upperNilradical R := by
  let N := Ring.upperNilradical R
  let π := Ideal.Quotient.mk N
  let qEquiv : (R ⧸ N) ≃+* (R ⧸ N) := quotientUpperNilradicalEquiv σ.toRingEquiv
  let a₂ : R := ∑ r ∈ Finset.range d, (σ : R → R)^[r] a₁
  have ha₂Z : π a₂ ∈ Subring.center (R ⧸ N) := by
    rw [map_sum]
    refine sum_mem fun r _ ↦ iterate_mem_center_quotient σ ha₁Z r
  have ha₂_sigma : π (σ a₂) = π a₂ := by
    obtain ⟨d', hd'⟩ : ∃ d' : ℕ, d = d' + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
    dsimp only [a₂]
    rw [map_sum, map_sum, map_sum]
    have hσ_term :
        ∀ r : ℕ, π (σ ((σ : R → R)^[r] a₁)) = π ((σ : R → R)^[r + 1] a₁) := fun r ↦ by
      rw [Function.iterate_succ_apply']
    simp_rw [hσ_term]
    rw [hd', Finset.sum_range_succ, Finset.sum_range_succ', ← hd', ha₁_period,
      Function.iterate_zero_apply]
  have ha₂_sigma_iter : ∀ m : ℕ, π ((σ : R → R)^[m] a₂) = π a₂ := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← quotientUpperNilradicalEquivPow_mk_algEquiv σ (m + 1) a₂]
      change qEquiv (ringEquivPow qEquiv m (π a₂)) = π a₂
      rw [quotientUpperNilradicalEquivPow_mk_algEquiv, ih, quotientUpperNilradicalEquiv_mk]
      exact ha₂_sigma
  have ha₂N : a₂ ∉ N := by
    intro ha₂_mem
    have hmul_zero : π (a₁ * a₂) = 0 := by
      rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ha₂_mem, mul_zero]
    obtain ⟨d', hd'⟩ : ∃ d' : ℕ, d = d' + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
    have hsum_eq : π (a₁ * a₂) = π (a₁ ^ 2) := by
      dsimp only [a₂]
      rw [Finset.mul_sum, map_sum, hd', Finset.sum_range_succ']
      have hrest :
          ∑ r ∈ Finset.range d', π (a₁ * (σ : R → R)^[r + 1] a₁) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hrd' : r < d' := Finset.mem_range.mp hr
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (ha₁_ortho (r + 1) (by omega) (by omega))
      rw [hrest, zero_add, Function.iterate_zero_apply, sq]
    rw [hsum_eq] at hmul_zero
    have ha₁_sq : a₁ ^ 2 ∈ N := Ideal.Quotient.eq_zero_iff_mem.mp hmul_zero
    exact ha₁N (lemma6_mem_upperNilradical_of_pow_mem ha₁Z ha₁_sq)
  exact ⟨ha₂Z, ha₂_sigma_iter, ha₂N⟩

private theorem minimalPeriod_orePoly_props {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    (σ : R ≃ₐ[k] R) (D : SigmaDerivation σ.toAlgHom) {a₁ : R} {d : ℕ}
    (ha₁S : a₁ ∈ jacobsonInterIdeal σ.toAlgHom D) :
    let pB : OreExtension σ.toAlgHom D :=
      ∑ r ∈ Finset.range d, (X : OreExtension σ.toAlgHom D) ^ r * C a₁ * X ^ (d - r)
    pB ∈ Ring.jacobson (OreExtension σ.toAlgHom D) ∧
      coeff pB 0 = 0 ∧
      (∀ s > d, coeff pB s = 0) ∧
      coeff pB d = ∑ r ∈ Finset.range d, (σ : R → R)^[r] a₁ := by
  let pB : OreExtension σ.toAlgHom D :=
    ∑ r ∈ Finset.range d, (X : OreExtension σ.toAlgHom D) ^ r * C a₁ * X ^ (d - r)
  have hpBJ : pB ∈ Ring.jacobson (OreExtension σ.toAlgHom D) := by
    refine sum_mem fun r _ ↦ ?_
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (mem_jacobsonInterIdeal_iff.mp ha₁S))
  have hXpow_deg : ∀ m : ℕ, ((X : OreExtension σ.toAlgHom D) ^ m).natDegree ≤ m := fun m ↦ by
    rw [X_pow_eq_monomial]
    exact natDegree_monomial_le m 1
  have hpB0 : coeff pB 0 = 0 := by
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrd : r < d := Finset.mem_range.mp hr
    have hsub : d - r = (d - 1 - r) + 1 := by omega
    rw [hsub, pow_succ, ← mul_assoc, OrePowerSeries.coeff_mul_oreExtension]
    refine Finset.sum_eq_zero fun mj hmj ↦ ?_
    rw [Finset.mem_antidiagonal] at hmj
    have hmj2 : mj.2 = 0 := by omega
    have hX0 : coeff (X : OreExtension σ.toAlgHom D) 0 = 0 := by
      rw [X_eq_monomial, coeff_monomial]
      simp
    rw [hmj2, hX0]
    exact Finset.sum_eq_zero fun t _ ↦ by rw [map_zero, mul_zero]
  have hpB_deg : ∀ s > d, coeff pB s = 0 := by
    intro s hs
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrd : r < d := Finset.mem_range.mp hr
    have hdeg : ((X : OreExtension σ.toAlgHom D) ^ r * C a₁ * X ^ (d - r)).natDegree ≤ d := by
      calc ((X : OreExtension σ.toAlgHom D) ^ r * C a₁ * X ^ (d - r)).natDegree
          ≤ ((X : OreExtension σ.toAlgHom D) ^ r * C a₁).natDegree +
              ((X : OreExtension σ.toAlgHom D) ^ (d - r)).natDegree := natDegree_mul_le _ _
        _ ≤ r + (d - r) := Nat.add_le_add (natDegree_X_pow_mul_C_le r a₁) (hXpow_deg (d - r))
        _ = d := Nat.add_sub_of_le (le_of_lt hrd)
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hs)
  have hpB_d : coeff pB d = ∑ r ∈ Finset.range d, (σ : R → R)^[r] a₁ := by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrd : r < d := Finset.mem_range.mp hr
    have hadd : r + (d - r) = d := Nat.add_sub_of_le (le_of_lt hrd)
    have h1_iter : ∀ m : ℕ, (σ.toAlgHom : R → R)^[m] (1 : R) = 1 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, map_one]
    have hXcoeff : coeff ((X : OreExtension σ.toAlgHom D) ^ (d - r)) (d - r) = 1 := by
      rw [X_pow_eq_monomial, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
    have hterm :
        coeff ((X : OreExtension σ.toAlgHom D) ^ r * C a₁ * X ^ (d - r)) (r + (d - r)) =
          (σ : R → R)^[r] a₁ := by
      rw [coeff_mul_add_eq_of_natDegree_le (natDegree_X_pow_mul_C_le r a₁) (hXpow_deg (d - r)),
        coeff_X_pow_mul_C_self, hXcoeff, h1_iter r, mul_one]
      rfl
    rwa [hadd] at hterm
  exact ⟨hpBJ, hpB0, hpB_deg, hpB_d⟩

/-- Step C of Theorem 2: apply coefficient elimination to the minimal-period sum
`pB = ∑_{r < d} X^r * C a₁ * X^{d-r} ∈ J` to deduce `a₂ ∈ N`, contradicting `a₂ ∉ N`. -/
private theorem contra_of_minimalPeriod_orbit_witness {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] (σ : R ≃ₐ[k] R) (D : SigmaDerivation σ.toAlgHom) {a₁ : R} {d : ℕ}
    (ha₁S : a₁ ∈ jacobsonInterIdeal σ.toAlgHom D)
    (ha₁Z : Ideal.Quotient.mk (Ring.upperNilradical R) a₁ ∈
      Subring.center (R ⧸ Ring.upperNilradical R))
    (ha₁N : a₁ ∉ Ring.upperNilradical R) (hd_pos : 0 < d)
    (ha₁_period : Ideal.Quotient.mk (Ring.upperNilradical R) ((σ : R → R)^[d] a₁) =
      Ideal.Quotient.mk (Ring.upperNilradical R) a₁)
    (ha₁_ortho : ∀ m : ℕ, 1 ≤ m → m < d → a₁ * (σ : R → R)^[m] a₁ ∈ Ring.upperNilradical R) :
    False := by
  let N := Ring.upperNilradical R
  let π := Ideal.Quotient.mk N
  let a₂ : R := ∑ r ∈ Finset.range d, (σ : R → R)^[r] a₁
  obtain ⟨ha₂Z, ha₂_sigma_iter, ha₂N⟩ :=
    orbitSum_props σ hd_pos ha₁Z ha₁N ha₁_period ha₁_ortho
  let pB : OreExtension σ.toAlgHom D :=
    ∑ r ∈ Finset.range d, (X : OreExtension σ.toAlgHom D) ^ r * C a₁ * X ^ (d - r)
  obtain ⟨hpBJ, hpB0, hpB_deg, hpB_d⟩ := minimalPeriod_orePoly_props σ D ha₁S
  let A₂ : Submonoid R := Submonoid.closure (Set.range fun m : ℕ ↦ (σ : R → R)^[m] a₂)
  have hA₂_pow : ∀ ξ ∈ A₂, ∃ e : ℕ, π ξ = (π a₂) ^ e := by
    intro ξ hξ
    refine Submonoid.closure_induction (motive := fun x _ ↦ ∃ e : ℕ, π x = (π a₂) ^ e)
      ?_ ?_ ?_ hξ
    · rintro _ ⟨m, rfl⟩
      exact ⟨1, by rw [pow_one, ha₂_sigma_iter m]⟩
    · exact ⟨0, by rw [map_one, pow_zero]⟩
    · rintro x y _ _ ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
      exact ⟨e₁ + e₂, by rw [map_mul, he₁, he₂, pow_add]⟩
  have hA₂_cent : ∀ r ∈ A₂, π r ∈ Subring.center (R ⧸ N) := by
    intro r hr
    obtain ⟨e, he⟩ := hA₂_pow r hr
    rw [he]
    exact (Subring.center (R ⧸ N)).pow_mem ha₂Z e
  obtain ⟨ξB, hξB_mem, ha₂ξB⟩ := exists_coeff_mul_mem_upperNilradical (σ := σ) (D := D) hd_pos
    hpBJ hpB0 hpB_deg hA₂_cent (fun m ↦ by
      rw [hpB_d]
      exact Submonoid.subset_closure ⟨m, rfl⟩)
  rw [hpB_d] at ha₂ξB
  obtain ⟨eB, heB⟩ := hA₂_pow ξB hξB_mem
  have ha₂_pow_mem : a₂ ^ (eB + 1) ∈ N := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, pow_succ', ← heB, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha₂ξB
  exact ha₂N (lemma6_mem_upperNilradical_of_pow_mem ha₂Z ha₂_pow_mem)

/-- **Theorem 2 (`\label{t3}`, `main.tex:322-473`), ideal formulation**: Let $R$ be a PI ring,
$\sigma$ be a locally torsion automorphism of $R$, and $D$ be a $\sigma$-derivation on $R$. Then
$J(R[x;\sigma,D]) \cap R \le N(R)$. Note that nilness holds even without assuming $q$-skewness of
$D$. -/
theorem theorem2_pi_jacobson_inter_le_upperNilradical {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] [Algebra.IsPI ℤ R] (σ : R ≃ₐ[k] R) (D : SigmaDerivation σ.toAlgHom)
    (hσ : IsLocallyTorsion σ) :
    jacobsonInterIdeal σ.toAlgHom D ≤ Ring.upperNilradical R := by
  by_contra hnot
  obtain ⟨a, haS, haZ, haN⟩ := exists_center_jacobsonInter_notMem_upperNilradical σ D hnot
  obtain ⟨n, hn_pos, hσn⟩ := (isLocallyTorsion_iff σ).mp hσ a
  have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
  obtain ⟨a₁, d, hd_pos, ha₁S, ha₁Z, ha₁N, ha₁_period, ha₁_ortho⟩ :=
    exists_minimalPeriod_orbit_witness σ D haS haZ haN hn_pos hσn
  exact contra_of_minimalPeriod_orbit_witness σ D ha₁S ha₁Z ha₁N hd_pos ha₁_period ha₁_ortho

/-- **Theorem 2 (`\label{t3}`, `main.tex:322-473`)**: Let $R$ be a PI ring, $\sigma$ be a locally
torsion automorphism of $R$, and $D$ be a $\sigma$-derivation on $R$. Then $J(R[x;\sigma,D]) \cap R$
is a nil ideal of $R$. Note that nilness holds even without assuming $q$-skewness of $D$. -/
theorem theorem2_pi_jacobson_inter_nil {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R]
    [Algebra.IsPI ℤ R] (σ : R ≃ₐ[k] R) (D : SigmaDerivation σ.toAlgHom)
    (hσ : IsLocallyTorsion σ) :
    ∀ a ∈ jacobsonInterIdeal σ.toAlgHom D, IsNilpotent a :=
  fun _ ha ↦ Ring.isNilpotent_of_mem_upperNilradical
    (theorem2_pi_jacobson_inter_le_upperNilradical σ D hσ ha)

/-- Bare-ring ($k = \mathbb{Z}$) specialization of **Theorem 2 (`\label{t3}`,
`main.tex:322-473`)**: for any PI ring $R$, locally torsion ring automorphism
$\sigma : R \simeq_{\mathbb{Z}} R$, and $\sigma$-derivation $D$ (even without assuming
$q$-skewness), every element of $J(R[x;\sigma,D]) \cap R$ is nilpotent. -/
theorem theorem2_pi_jacobson_inter_nil_ring {R : Type*} [Ring R] [Algebra.IsPI ℤ R]
    (σ : R ≃ₐ[ℤ] R) (D : SigmaDerivation σ.toAlgHom) (hσ : IsLocallyTorsion σ) :
    ∀ a ∈ jacobsonInterIdeal σ.toAlgHom D, IsNilpotent a :=
  theorem2_pi_jacobson_inter_nil σ D hσ

/-- **Theorem 2 (`\label{t3}`, `main.tex:322-326`)**: Let $R$ be a PI ring, $\sigma$ be a locally
torsion automorphism of $R$, and $D$ be a $q$-skew $\sigma$-derivation on $R$ ($q \in k^\times$).
Then $J(R[x;\sigma,D]) \cap R$ is a nil $(\sigma,D)$-ideal of $R$ (nil, two-sided, and closed under
both $\sigma$ and $D$). -/
theorem theorem2_pi_jacobson_inter_nil_sigmaDerivIdeal {k R : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] [Algebra.IsPI ℤ R] {q : kˣ} (σ : R ≃ₐ[k] R) (D : SigmaDerivation σ.toAlgHom)
    (hσ : IsLocallyTorsion σ) (hq : IsQSkewSigmaDerivation (q : k) σ.toAlgHom D) :
    (∀ a ∈ jacobsonInterIdeal σ.toAlgHom D, IsNilpotent a) ∧
      (jacobsonInterIdeal σ.toAlgHom D).IsTwoSided ∧
      (∀ a ∈ jacobsonInterIdeal σ.toAlgHom D, σ a ∈ jacobsonInterIdeal σ.toAlgHom D) ∧
      (∀ a ∈ jacobsonInterIdeal σ.toAlgHom D, D a ∈ jacobsonInterIdeal σ.toAlgHom D) :=
  ⟨theorem2_pi_jacobson_inter_nil σ D hσ,
    instIsTwoSidedJacobsonInterIdeal σ.toAlgHom D,
    fun _ ha ↦ lemma1_jacobson_inter_mapsTo_sigma hq ha,
    fun _ ha ↦ lemma2_jacobson_inter_mapsTo_deriv hq ha⟩

/-! ### 5. Concrete Non-Vacuity Witness for Theorem 2 -/

private noncomputable def diagSignMat : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
  Matrix.diagonal ![(1 : Polynomial ℚ), -1]

private theorem diagSignMat_mul_self : diagSignMat * diagSignMat = 1 := by
  have hdiag :
      (fun i : Fin 2 ↦ ![(1 : Polynomial ℚ), -1] i * ![(1 : Polynomial ℚ), -1] i) =
        fun _ ↦ 1 := by
    ext i
    rcases i with ⟨_ | _ | _, hi⟩
    · simp
    · simp
    · omega
  rw [diagSignMat, Matrix.diagonal_mul_diagonal, hdiag, Matrix.diagonal_one]

private noncomputable def diagConjAlgEquiv :
    Matrix (Fin 2) (Fin 2) (Polynomial ℚ) ≃ₐ[ℚ] Matrix (Fin 2) (Fin 2) (Polynomial ℚ) where
  toFun A := diagSignMat * A * diagSignMat
  invFun A := diagSignMat * A * diagSignMat
  left_inv A := by
    calc diagSignMat * (diagSignMat * A * diagSignMat) * diagSignMat
        = (diagSignMat * diagSignMat) * A * (diagSignMat * diagSignMat) := by
            simp [Matrix.mul_assoc]
      _ = 1 * A * 1 := by rw [diagSignMat_mul_self]
      _ = A := by simp
  right_inv A := by
    calc diagSignMat * (diagSignMat * A * diagSignMat) * diagSignMat
        = (diagSignMat * diagSignMat) * A * (diagSignMat * diagSignMat) := by
            simp [Matrix.mul_assoc]
      _ = 1 * A * 1 := by rw [diagSignMat_mul_self]
      _ = A := by simp
  map_mul' A B := by
    calc diagSignMat * (A * B) * diagSignMat
        = diagSignMat * A * 1 * B * diagSignMat := by simp [Matrix.mul_assoc]
      _ = diagSignMat * A * (diagSignMat * diagSignMat) * B * diagSignMat := by
            rw [diagSignMat_mul_self]
      _ = (diagSignMat * A * diagSignMat) * (diagSignMat * B * diagSignMat) := by
            simp [Matrix.mul_assoc]
  map_add' A B := by
    rw [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      diagSignMat_mul_self]

private noncomputable def innerSigmaDerivMat :
    SigmaDerivation diagConjAlgEquiv.toAlgHom where
  toFun A := Matrix.single 0 1 (1 : Polynomial ℚ) * A -
    diagConjAlgEquiv A * Matrix.single 0 1 (1 : Polynomial ℚ)
  map_add' A B := by
    rw [Matrix.mul_add, map_add, Matrix.add_mul, add_sub_add_comm]
  map_smul' c A := by
    simp only [RingHom.id_apply, Matrix.mul_smul, map_smul, Matrix.smul_mul, smul_sub]
  map_one' := by
    change Matrix.single 0 1 (1 : Polynomial ℚ) * 1 -
      diagConjAlgEquiv 1 * Matrix.single 0 1 1 = 0
    rw [Matrix.mul_one, map_one, Matrix.one_mul, sub_self]
  leibniz' A B := by
    change Matrix.single 0 1 (1 : Polynomial ℚ) * (A * B) -
        diagConjAlgEquiv (A * B) * Matrix.single 0 1 1 =
      diagConjAlgEquiv A * (Matrix.single 0 1 1 * B -
        diagConjAlgEquiv B * Matrix.single 0 1 1) +
      (Matrix.single 0 1 1 * A - diagConjAlgEquiv A * Matrix.single 0 1 1) * B
    rw [map_mul, Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [add_comm, sub_add_sub_cancel]

private theorem isPI_matrix_fin_two_poly_rat :
    Algebra.IsPI ℤ (Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) := by
  let w : List (Fin 3) → FreeAlgebra ℤ (Fin 3) := fun l ↦ (l.map (FreeAlgebra.ι ℤ)).prod
  let hallPoly : FreeAlgebra ℤ (Fin 3) :=
    ((w [0, 1, 0, 1, 2] - w [1, 0, 0, 1, 2]) - (w [0, 1, 1, 0, 2] - w [1, 0, 1, 0, 2])) -
      ((w [2, 0, 1, 0, 1] - w [2, 1, 0, 0, 1]) - (w [2, 0, 1, 1, 0] - w [2, 1, 0, 1, 0]))
  have hunit : hallPoly.HasUnitWordCoeff := by
    refine ⟨FreeMonoid.ofList [0, 1, 0, 1, 2], ?_⟩
    simp only [hallPoly, w, FreeAlgebra.wordCoeff_sub, FreeAlgebra.wordCoeff_list_prod_map_ι]
    decide
  have hsat : Algebra.SatisfiesPoly ℤ (Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) hallPoly := by
    intro v
    let A := v 0
    let B := v 1
    let C := v 2
    let X : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) := A * B - B * A
    have htr : X 1 1 = -X 0 0 := by
      simp only [X, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rw [mul_comm (B 0 0) (A 0 0), add_sub_add_left_eq_sub,
        mul_comm (B 1 1) (A 1 1), add_sub_add_right_eq_sub,
        mul_comm (A 1 0) (B 0 1), mul_comm (B 1 0) (A 0 1), neg_sub]
    let s : Polynomial ℚ := X 0 0 * X 0 0 + X 0 1 * X 1 0
    have hX2 : X * X = Matrix.diagonal (fun _ : Fin 2 ↦ s) := by
      ext a b
      revert a b
      refine Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · simp [s, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, htr, mul_comm (X 0 0) (X 0 1)]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, htr, mul_comm (X 1 0) (X 0 0)]
      · simp [s, Matrix.mul_apply, Fin.sum_univ_two, htr, mul_comm (X 1 0) (X 0 1), add_comm]
    have hX2C : FreeAlgebra.lift ℤ v hallPoly = X * X * C - C * (X * X) := by
      simp only [hallPoly, w, X, A, B, C, map_sub, map_mul, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, FreeAlgebra.lift_ι_apply, mul_one,
        sub_mul, mul_sub, mul_assoc]
    rw [hX2C, hX2]
    ext a b
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm s]
  exact Algebra.IsPI.of_satisfiesPoly_fin hunit hsat

private theorem upperNilradical_matrix_fin_two_poly_rat :
    Ring.upperNilradical (Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) = ⊥ := by
  rw [eq_bot_iff]
  intro M hM
  rw [Ideal.mem_bot]
  apply Matrix.ext
  intro i j
  let Dmat : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
    ∑ r : Fin 2, Matrix.single r i (1 : Polynomial ℚ) * M * Matrix.single j r 1
  have hDmat_mem : Dmat ∈ Ring.upperNilradical (Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) := by
    refine sum_mem fun r _ ↦ ?_
    exact (Ring.instIsTwoSidedUpperNilradical _).mul_mem_of_left _ (Ideal.mul_mem_left _ _ hM)
  have hDmat_eq : Dmat = Matrix.diagonal (fun _ : Fin 2 ↦ M i j) := by
    ext a b
    have hsingle : ∀ r : Fin 2,
        (Matrix.single r i (1 : Polynomial ℚ) * M * Matrix.single j r 1 :
          Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) = Matrix.single r r (M i j) :=
      fun r ↦ by simp
    simp only [Dmat, hsingle, Matrix.sum_apply, Matrix.single_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b <;> simp [hab]
    · intro r _ hra
      simp [hra]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  obtain ⟨m, hm⟩ := Ring.isNilpotent_of_mem_upperNilradical hDmat_mem
  rw [hDmat_eq, Matrix.diagonal_pow] at hm
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) ↦ A 0 0) hm
  simp only [Matrix.diagonal_apply_eq, Pi.pow_apply, Matrix.zero_apply] at h00
  exact eq_zero_of_pow_eq_zero h00

/-- **Non-vacuity witness for Theorem 2 (`\label{t3}`, `main.tex:322-473`)**: On the
infinite-dimensional noncommutative PI algebra $R = M_2(\mathbb{Q}[t])$, conjugation by
$\mathrm{diag}(1, -1)$ gives a nontrivial locally torsion $\mathbb{Q}$-algebra automorphism
$\sigma$, and $D(A) = E_{12} A - \sigma(A) E_{12}$ is a nonzero $\sigma$-derivation. Theorem 2
together with $N(M_2(\mathbb{Q}[t])) = 0$ yields $J(R[x;\sigma,D]) \cap R = 0$. -/
theorem theorem2_nonvacuity_witness :
    let R := Matrix (Fin 2) (Fin 2) (Polynomial ℚ)
    (∃ A B : R, A * B ≠ B * A) ∧
      Algebra.IsPI ℤ R ∧
      ∃ (σ : R ≃ₐ[ℚ] R) (D : SigmaDerivation σ.toAlgHom),
        (∃ A : R, σ A ≠ A) ∧
        (∃ A : R, D A ≠ 0) ∧
        IsLocallyTorsion σ ∧
        jacobsonInterIdeal σ.toAlgHom D = ⊥ := by
  have hnc : ∃ A B : Matrix (Fin 2) (Fin 2) (Polynomial ℚ), A * B ≠ B * A := by
    refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
    have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) ↦ A 0 0) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hσ : IsLocallyTorsion diagConjAlgEquiv := by
    rw [isLocallyTorsion_iff]
    intro A
    refine ⟨2, by decide, ?_⟩
    change diagConjAlgEquiv (diagConjAlgEquiv A) = A
    exact diagConjAlgEquiv.left_inv A
  have hσ_ne : ∃ A : Matrix (Fin 2) (Fin 2) (Polynomial ℚ), diagConjAlgEquiv A ≠ A := by
    refine ⟨Matrix.single 0 1 1, fun h ↦ ?_⟩
    have h01 : (-1 : Polynomial ℚ) = 1 := by
      simpa [diagConjAlgEquiv, diagSignMat, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) ↦ A 0 1) h
    have hc0 : (-1 : ℚ) = 1 := by
      simpa using congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h01
    exact absurd (congrArg Rat.num hc0) (by decide)
  have hD_ne : ∃ A : Matrix (Fin 2) (Fin 2) (Polynomial ℚ), innerSigmaDerivMat A ≠ 0 := by
    refine ⟨Matrix.single 0 0 1, fun h ↦ ?_⟩
    change Matrix.single 0 1 (1 : Polynomial ℚ) * Matrix.single 0 0 1 -
      diagConjAlgEquiv (Matrix.single 0 0 1) * Matrix.single 0 1 1 = 0 at h
    have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) ↦ A 0 1) h
    simp [diagConjAlgEquiv, diagSignMat] at h01
  have hpi : Algebra.IsPI ℤ (Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) :=
    isPI_matrix_fin_two_poly_rat
  have hJ : jacobsonInterIdeal diagConjAlgEquiv.toAlgHom innerSigmaDerivMat = ⊥ := by
    have hle := @theorem2_pi_jacobson_inter_le_upperNilradical ℚ
      (Matrix (Fin 2) (Fin 2) (Polynomial ℚ)) _ _ _ hpi diagConjAlgEquiv innerSigmaDerivMat hσ
    rw [upperNilradical_matrix_fin_two_poly_rat, le_bot_iff] at hle
    exact hle
  exact ⟨hnc, hpi, diagConjAlgEquiv, innerSigmaDerivMat, hσ_ne, hD_ne, hσ, hJ⟩

end Papers.arxiv_2405_16342

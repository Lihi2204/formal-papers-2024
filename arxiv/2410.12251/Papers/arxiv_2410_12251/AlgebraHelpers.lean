module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Agrim Dewan, Chandan Saha,
   Pulkit Sinha, "NP-hardness of testing equivalence to sparse polynomials and to
   constant-support polynomials", arXiv:2410.12251, https://arxiv.org/abs/2410.12251. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12251.Norm3CNF
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Shared Algebraic Helpers for Sparsity and Linear-Independence Reductions

Reusable degree-separation, affine-power lower bound, linear-independence, and Frobenius
sparsity-multiplicativity lemmas shared across the non-homogeneous $\mathrm{ETsparse}$,
homogeneous $\mathrm{ETsparse}$, $\mathrm{Gap\text{-}ETsparse}$, $\mathrm{ETsupport}$,
and $\mathrm{SETsparse}$ reductions.
-/

public section

namespace Papers.arxiv_2410_12251

open MvPolynomial

section GeneralHelpers

variable {R : Type*} [CommRing R]

/-- Action of `linearSubst A` on a variable `X i`. -/
theorem linearSubst_X_eq {σ τ : Type*} [Fintype τ] (A : Matrix σ τ R) (i : σ) :
    linearSubst A (X i) = ∑ j, C (A i j) * X j :=
  aeval_X _ i

/-- Every variable `X i` has total degree at most `1`. -/
theorem totalDegree_X_le_one {σ : Type*} (i : σ) :
    (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  refine (MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : R)).trans ?_
  simp

/-- The total degree of a finite sum is at most the supremum of total degrees. -/
theorem totalDegree_sum_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup (fun i => (f i).totalDegree) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

/-- The total degree of a finite product is at most the sum of total degrees. -/
theorem totalDegree_prod_le {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Affine substitution cannot increase total degree. -/
theorem totalDegree_affineSubst_le {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (b : Fin n → R)
    (g : MvPolynomial (Fin n) R) :
    (affineSubst A b g).totalDegree ≤ g.totalDegree := by
  have hlin : ∀ i : Fin n, (affineSubst A b (X i)).totalDegree ≤ 1 := by
    intro i
    rw [affineSubst_X]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_sum_le _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro j _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact totalDegree_X_le_one j
    · simp [MvPolynomial.totalDegree_C]
  conv_lhs => rw [MvPolynomial.as_sum g, map_sum]
  refine (totalDegree_sum_le _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro d hd
  have hd_le : d.sum (fun _ e => e) ≤ g.totalDegree := MvPolynomial.le_totalDegree hd
  have hterm_deg : (affineSubst A b (monomial d (g.coeff d))).totalDegree ≤
      d.sum (fun _ e => e) := by
    rw [← mul_one (g.coeff d), ← MvPolynomial.C_mul_monomial, map_mul, MvPolynomial.algHom_C,
      algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd]
    refine (totalDegree_prod_le _ _).trans ?_
    calc ∑ i ∈ d.support, (affineSubst A b (X i ^ d i)).totalDegree
        ≤ ∑ i ∈ d.support, d i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [map_pow]
          have h1 := MvPolynomial.totalDegree_pow (affineSubst A b (X i)) (d i)
          have h2 := hlin i
          nlinarith
      _ = d.sum (fun _ e => e) := rfl
  exact hterm_deg.trans hd_le

/-- Linear substitution cannot increase total degree. -/
theorem totalDegree_linearSubst_le {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (g : MvPolynomial (Fin n) R) :
    (linearSubst A g).totalDegree ≤ g.totalDegree := by
  rw [← affineSubst_zero_eq_linearSubst]
  exact totalDegree_affineSubst_le A 0 g

/-- Every monomial in `(C c * X v)^e * h` has `v`-degree in `[e, e + h.totalDegree]`. -/
theorem mem_support_X_pow_mul_varDeg_bounds {n : ℕ} (v : Fin n) (c : R) (e : ℕ)
    (h : MvPolynomial (Fin n) R) {m : Fin n →₀ ℕ}
    (hm : m ∈ ((C c * X v) ^ e * h).support) :
    e ≤ m v ∧ m v ≤ e + h.totalDegree := by
  have hpow : (C c * X v) ^ e = monomial (Finsupp.single v e) (c ^ e) := by
    rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hpow] at hm
  have hsub := MvPolynomial.support_mul _ _ hm
  rw [Finset.mem_add] at hsub
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hsub
  have hm₁_eq : m₁ = Finsupp.single v e :=
    Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm₁)
  subst hm₁_eq
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  refine ⟨Nat.le_add_right e _, Nat.add_le_add_left ?_ e⟩
  have hm₂_le : m₂ v ≤ m₂.sum (fun _ k => k) := by
    by_cases hv : v ∈ m₂.support
    · exact Finset.single_le_sum (f := fun j => m₂ j) (fun _ _ => Nat.zero_le _) hv
    · rw [Finsupp.notMem_support_iff.1 hv]; exact Nat.zero_le _
  exact hm₂_le.trans (MvPolynomial.le_totalDegree hm₂)

/-- Every monomial in a polynomial of total degree `≤ D` has `v`-degree `≤ D`. -/
theorem apply_le_totalDegree_of_mem_support {n : ℕ} {f : MvPolynomial (Fin n) R}
    {m : Fin n →₀ ℕ} (hm : m ∈ f.support) (v : Fin n) :
    m v ≤ f.totalDegree := by
  have h1 : m v ≤ m.sum (fun _ k => k) := by
    by_cases hv : v ∈ m.support
    · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hv
    · rw [Finsupp.notMem_support_iff.1 hv]; exact Nat.zero_le _
  exact h1.trans (MvPolynomial.le_totalDegree hm)

/-- If every monomial of `g` has total degree `≤ D`, then every monomial of `p` with total degree
`> D` survives in `p + g` with the same coefficient. -/
theorem coeff_add_eq_left_of_totalDegree_lt {n : ℕ} {p g : MvPolynomial (Fin n) R}
    {m : Fin n →₀ ℕ} (hgt : g.totalDegree < m.sum (fun _ e => e)) :
    (p + g).coeff m = p.coeff m := by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt hgt, add_zero]

/-- In a polynomial `p + g` where `g.totalDegree ≤ D`, the sparsity of `p + g` is at least the
number of monomials of `p` of total degree `> D`. -/
theorem card_filter_totalDegree_gt_le_polySparsity_add {n : ℕ} (p g : MvPolynomial (Fin n) R)
    (D : ℕ) (hg : g.totalDegree ≤ D) :
    (p.support.filter fun m : Fin n →₀ ℕ => D < m.sum (fun _ e => e)).card ≤
      polySparsity (p + g) := by
  rw [polySparsity_eq_card_support]
  refine Finset.card_le_card fun m hm => ?_
  rw [Finset.mem_filter] at hm
  rw [MvPolynomial.mem_support_iff,
    coeff_add_eq_left_of_totalDegree_lt (lt_of_le_of_lt hg hm.2)]
  exact MvPolynomial.mem_support_iff.1 hm.1

/-- If `f = (ℓ + C b₀) ^ d + g` where `ℓ` is a nonzero linear form over an integral domain `R`,
`GoodBinomDeg R d`, and `g.totalDegree ≤ D` with `D < d`:
- If `b₀ ≠ 0`, then `polySparsity f ≥ d - D` (one surviving monomial for each degree `D < i ≤ d`).
- If `b₀ = 0` and `2 ≤ polySparsity ℓ`, then `polySparsity f ≥ d + 1`. -/
theorem polySparsity_affinePow_add_ge [IsDomain R] {n d D : ℕ}
    {ℓ g : MvPolynomial (Fin n) R} {b₀ : R}
    (hℓ : IsLinearForm ℓ) (hℓne : ℓ ≠ 0) (hd : GoodBinomDeg R d) (hg : g.totalDegree ≤ D)
    (hD : D < d) :
    (b₀ ≠ 0 → d - D ≤ polySparsity ((ℓ + C b₀) ^ d + g)) ∧
    (b₀ = 0 → 2 ≤ polySparsity ℓ → d + 1 ≤ polySparsity ((ℓ + C b₀) ^ d + g)) := by
  constructor
  · intro hb0
    have hfilt := card_filter_totalDegree_gt_le_polySparsity_add ((ℓ + C b₀) ^ d) g D hg
    have hex : ∀ i ∈ Finset.Ioc D d,
        ∃ m ∈ ((ℓ + C b₀) ^ d).support.filter (fun m : Fin n →₀ ℕ => D < m.sum (fun _ e => e)),
          m.sum (fun _ e => e) = i := by
      intro i hi
      rw [Finset.mem_Ioc] at hi
      have hcomp : MvPolynomial.homogeneousComponent i ((ℓ + C b₀) ^ d) =
          C ((d.choose i : R) * b₀ ^ (d - i)) * ℓ ^ i := by
        rw [add_pow, map_sum, Finset.sum_eq_single i]
        · have hhom : (ℓ ^ i * C b₀ ^ (d - i) *
              ((d.choose i : ℕ) : MvPolynomial (Fin n) R)).IsHomogeneous i := by
            rw [← map_pow, ← MvPolynomial.C_eq_natCast, mul_assoc, mul_comm (ℓ ^ i), ← map_mul]
            simpa only [zero_add, one_mul] using
              (MvPolynomial.isHomogeneous_C (Fin n) (b₀ ^ (d - i) * (d.choose i : R))).mul
                (((isLinearForm_iff_isHomogeneous ℓ).1 hℓ).pow i)
          rw [MvPolynomial.homogeneousComponent_of_mem hhom]
          simp only [↓reduceIte, ← map_pow, ← MvPolynomial.C_eq_natCast, map_mul]
          ring
        · intro j _ hji
          have hhom : (ℓ ^ j * C b₀ ^ (d - j) *
              ((d.choose j : ℕ) : MvPolynomial (Fin n) R)).IsHomogeneous j := by
            rw [← map_pow, ← MvPolynomial.C_eq_natCast, mul_assoc, mul_comm (ℓ ^ j), ← map_mul]
            simpa only [zero_add, one_mul] using
              (MvPolynomial.isHomogeneous_C (Fin n) (b₀ ^ (d - j) * (d.choose j : R))).mul
                (((isLinearForm_iff_isHomogeneous ℓ).1 hℓ).pow j)
          exact MvPolynomial.homogeneousComponent_eq_zero' i _ fun m hm => by
            have hdeg := hhom (MvPolynomial.mem_support_iff.1 hm)
            rw [Finsupp.weight_apply] at hdeg
            simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
            exact fun h => hji (hdeg.symm.trans h)
        · intro hnot
          exact absurd (Finset.mem_range.2 (by omega)) hnot
      have hne : MvPolynomial.homogeneousComponent i ((ℓ + C b₀) ^ d) ≠ 0 := by
        rw [hcomp]
        have hc : (d.choose i : R) * b₀ ^ (d - i) ≠ 0 :=
          mul_ne_zero (natCast_choose_ne_zero_of_goodBinomDeg hd hi.2) (pow_ne_zero _ hb0)
        have hCne : (C ((d.choose i : R) * b₀ ^ (d - i)) : MvPolynomial (Fin n) R) ≠ 0 := by
          intro h0; exact hc (MvPolynomial.C_eq_zero.1 h0)
        exact mul_ne_zero hCne (pow_ne_zero _ hℓne)
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hne
      have hm_supp : m ∈ ((ℓ + C b₀) ^ d).support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        rw [MvPolynomial.coeff_homogeneousComponent] at hm
        split_ifs at hm with hdeg
        · exact hm
        · exact absurd rfl hm
      have hm_deg : m.sum (fun _ e => e) = i := by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hm
        split_ifs at hm with hdeg
        · exact hdeg
        · exact absurd rfl hm
      exact ⟨m, Finset.mem_filter.2 ⟨hm_supp, hm_deg ▸ hi.1⟩, hm_deg⟩
    have hcard_le : (Finset.Ioc D d).card ≤
        (((ℓ + C b₀) ^ d).support.filter
          (fun m : Fin n →₀ ℕ => D < m.sum (fun _ e => e))).card := by
      classical
      have hsub : Finset.Ioc D d ⊆
          (((ℓ + C b₀) ^ d).support.filter (fun m : Fin n →₀ ℕ => D < m.sum (fun _ e => e))).image
            (fun m : Fin n →₀ ℕ => m.sum (fun _ e => e)) := by
        intro i hi
        obtain ⟨m, hm, hdeg⟩ := hex i hi
        exact Finset.mem_image.2 ⟨m, hm, hdeg⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Nat.card_Ioc] at hcard_le
    exact hcard_le.trans hfilt
  · intro hb0 hsp2
    subst hb0
    rw [map_zero, add_zero]
    have hhom : (ℓ ^ d).IsHomogeneous d := by
      simpa using ((isLinearForm_iff_isHomogeneous ℓ).1 hℓ).pow d
    have hfilt_eq : ((ℓ ^ d).support.filter (fun m : Fin n →₀ ℕ => D < m.sum (fun _ e => e))) =
        (ℓ ^ d).support := by
      rw [Finset.filter_eq_self]
      intro m hm
      have hdeg := hhom (MvPolynomial.mem_support_iff.1 hm)
      rw [Finsupp.weight_apply] at hdeg
      simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
      omega
    have hle := card_filter_totalDegree_gt_le_polySparsity_add (ℓ ^ d) g D hg
    rw [hfilt_eq, ← polySparsity_eq_card_support] at hle
    exact (polySparsity_linearForm_ge_two_pow hℓ (hℓ.polySparsity_eq_card_vars ▸ hsp2) hd).trans hle

/-- If `ℓ` is a nonzero linear form over `R` with `polySparsity ℓ = 1`, then `ℓ = C c * X v` for
some unique `v` and `c ≠ 0`. -/
theorem IsLinearForm.eq_C_mul_X_of_polySparsity_eq_one {n : ℕ} {ℓ : MvPolynomial (Fin n) R}
    (hℓ : IsLinearForm ℓ) (hsp : polySparsity ℓ = 1) :
    ∃ (v : Fin n) (c : R), c ≠ 0 ∧ ℓ = C c * X v := by
  have hcard : ℓ.vars.card = 1 := by
    rw [← hℓ.polySparsity_eq_card_vars, hsp]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hcard
  have hv_mem : v ∈ ℓ.vars := hv ▸ Finset.mem_singleton_self v
  refine ⟨v, ℓ.coeff (Finsupp.single v 1), hℓ.coeff_single_ne_zero hv_mem, ?_⟩
  conv_lhs => rw [hℓ.eq_sum_vars, hv, Finset.sum_singleton]

/-- If `ℓ` is a nonzero linear form and `polySparsity (ℓ + C b) = 1`, then `b = 0` and
`ℓ = C c * X v` with `c ≠ 0`. -/
theorem eq_C_mul_X_and_zero_of_affine_polySparsity_eq_one {n : ℕ}
    {ℓ : MvPolynomial (Fin n) R} {b : R}
    (hℓ : IsLinearForm ℓ) (hℓne : ℓ ≠ 0) (hsp : polySparsity (ℓ + C b) = 1) :
    b = 0 ∧ ∃ (v : Fin n) (c : R), c ≠ 0 ∧ ℓ = C c * X v := by
  classical
  have hdisj : Disjoint ℓ.support (C b).support := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rw [MvPolynomial.support_C] at hm₂
    split_ifs at hm₂ with hb0
    · simp at hm₂
    · have hm0 : m = 0 := Finset.mem_singleton.1 hm₂
      have hm1 := ((isLinearForm_iff_isHomogeneous ℓ).1 hℓ) (MvPolynomial.mem_support_iff.1 hm₁)
      rw [hm0] at hm1
      simp at hm1
  have hadd := polySparsity_add_of_disjoint_support hdisj
  have hℓpos : 1 ≤ polySparsity ℓ := by
    rw [polySparsity_eq_card_support]
    exact Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hℓne)
  have hb0 : b = 0 := by
    by_contra hbne
    have hcb : polySparsity (C b : MvPolynomial (Fin n) R) = 1 := polySparsity_C_of_ne_zero hbne
    omega
  subst hb0
  rw [map_zero, add_zero] at hsp
  exact ⟨rfl, hℓ.eq_C_mul_X_of_polySparsity_eq_one hsp⟩

/-- For an invertible matrix `A ∈ GL(N, F)`, the `N` linear forms `i ↦ linearSubst A (X i)` are
linearly independent over `F`. -/
theorem linearIndependent_linearSubst_X {F : Type*} [Field F] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) F} (hA : IsUnit A.det) :
    LinearIndependent F (fun i : Fin N => linearSubst A (X i)) := by
  have hX : LinearIndependent F (fun i : Fin N => (X i : MvPolynomial (Fin N) F)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcoeff := congrArg (fun p : MvPolynomial (Fin N) F => p.coeff (Finsupp.single i 1)) hg
    rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa [MvPolynomial.coeff_X] using hcoeff
    · intro j _ hji
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X]
      have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h => by
        have := congrArg (fun f : Fin N →₀ ℕ => f j) h
        simp [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hji] at this
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  exact hX.map' (linearSubst A).toLinearMap (LinearMap.ker_eq_bot.2 (linearSubst_injective hA))

/-- Generic injectivity from a spanning variable assignment: if `A ∈ GL(N, F)` and every
`linearSubst A (X idx)` lies in `span (Set.range (fun j => X (g j)))`, then `g : Fin N → Fin N`
is injective (and hence bijective). -/
theorem injective_of_linearSubst_span {F : Type*} [Field F] {N : ℕ}
    {A : Matrix (Fin N) (Fin N) F} (hA : IsUnit A.det) (g : Fin N → Fin N)
    (hmem : ∀ idx : Fin N, linearSubst A (X idx) ∈
      Submodule.span F (Set.range fun j : Fin N => (X (g j) : MvPolynomial (Fin N) F))) :
    Function.Injective g := by
  classical
  let S : Finset (Fin N) := Finset.univ.image g
  let T : Finset (MvPolynomial (Fin N) F) := S.image X
  have hrange : Set.range (fun j : Fin N => (X (g j) : MvPolynomial (Fin N) F)) = (T : Set _) := by
    ext p
    simp [T, S]
  let M : Submodule F (MvPolynomial (Fin N) F) := Submodule.span F (T : Set _)
  have hmemM : ∀ idx : Fin N, linearSubst A (X idx) ∈ M := by
    intro idx
    dsimp only [M]
    rw [← hrange]
    exact hmem idx
  have hli := linearIndependent_linearSubst_X hA
  have hliM : LinearIndependent F (fun idx : Fin N =>
      (⟨linearSubst A (X idx), hmemM idx⟩ : M)) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    apply hli c
    simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hc
  have hfin : Module.Finite F M :=
    Module.Finite.span_of_finite F (Finset.finite_toSet T)
  have hcard_ge : N ≤ Module.finrank F M := by
    simpa using hliM.fintype_card_le_finrank
  have hcard_le : Module.finrank F M ≤ S.card := by
    have h1 : Module.finrank F M ≤ (T : Set (MvPolynomial (Fin N) F)).toFinset.card :=
      finrank_span_le_card (R := F) (T : Set (MvPolynomial (Fin N) F))
    have hT : (T : Set (MvPolynomial (Fin N) F)).toFinset = T := by ext x; simp
    rw [hT] at h1
    exact h1.trans Finset.card_image_le
  have hScard : S.card = Fintype.card (Fin N) := by
    have hle : S.card ≤ Fintype.card (Fin N) := Finset.card_le_univ S
    simp only [Fintype.card_fin] at hle ⊢
    omega
  have hsurj : Function.Surjective g := by
    intro y
    have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S hScard
    have hyS : y ∈ S := hS_univ ▸ Finset.mem_univ y
    obtain ⟨x, _, hgx⟩ := Finset.mem_image.1 hyS
    exact ⟨x, hgx⟩
  exact Finite.injective_iff_surjective.2 hsurj

end GeneralHelpers

/-! ### Frobenius sparsity multiplicativity in prime characteristic -/

section FrobeniusSparsity

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- In characteristic `p` (prime), raising a multivariate polynomial `P` to the `p ^ r`-th power
simply scales every monomial exponent by `p ^ r` and raises every coefficient to `p ^ r`. -/
theorem pow_prime_pow_eq_sum {σ : Type*} {p : ℕ} [Fact p.Prime] [CharP R p]
    (P : MvPolynomial σ R) (r : ℕ) :
    P ^ (p ^ r) = ∑ m ∈ P.support, monomial (p ^ r • m) (P.coeff m ^ (p ^ r)) := by
  have : CharP (MvPolynomial σ R) p :=
    ⟨fun k => by rw [← MvPolynomial.C_eq_natCast, MvPolynomial.C_eq_zero, CharP.cast_eq_zero_iff R]⟩
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [sum_pow_char_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.monomial_pow]

/-- In prime characteristic `p` over an integral domain `R`, the support of `P ^ (p ^ r)` is the
exact image of `P.support` under scaling exponents by `p ^ r`. -/
theorem support_pow_prime_pow {σ : Type*} [DecidableEq σ] {p : ℕ} [Fact p.Prime] [CharP R p]
    (P : MvPolynomial σ R) (r : ℕ) :
    (P ^ (p ^ r)).support = P.support.image (fun m => p ^ r • m) := by
  have hppos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hinj : Function.Injective (fun m : σ →₀ ℕ => p ^ r • m) := by
    intro m₁ m₂ h
    ext v
    have hv := congrArg (fun f : σ →₀ ℕ => f v) h
    simp only [Finsupp.smul_apply, smul_eq_mul] at hv
    exact Nat.eq_of_mul_eq_mul_left hppos hv
  rw [pow_prime_pow_eq_sum]
  ext d
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum, Finset.mem_image]
  constructor
  · intro hd
    have hex : ∃ m ∈ P.support, (monomial (p ^ r • m) (P.coeff m ^ (p ^ r))).coeff d ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd (Finset.sum_eq_zero hall)
    obtain ⟨m, hm, hcm⟩ := hex
    rw [MvPolynomial.coeff_monomial] at hcm
    split_ifs at hcm with hmeq
    · exact ⟨m, hm, hmeq⟩
    · exact absurd rfl hcm
  · rintro ⟨m, hm, rfl⟩
    rw [Finset.sum_eq_single m]
    · rw [MvPolynomial.coeff_monomial]
      simp only [↓reduceIte]
      exact pow_ne_zero _ (MvPolynomial.mem_support_iff.1 hm)
    · intro m' _ hm'
      rw [MvPolynomial.coeff_monomial]
      have hne : p ^ r • m' ≠ p ^ r • m := fun h => hm' (hinj h)
      simp only [hne, ↓reduceIte]
    · intro hnot; exact absurd hm hnot

/-- In prime characteristic `p` over an integral domain `R`, `polySparsity (P ^ (p ^ r))` equals
`polySparsity P`. -/
theorem polySparsity_pow_prime_pow {σ : Type*} {p : ℕ} [Fact p.Prime] [CharP R p]
    (P : MvPolynomial σ R) (r : ℕ) :
    polySparsity (P ^ (p ^ r)) = polySparsity P := by
  classical
  have hppos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hinj : Function.Injective (fun m : σ →₀ ℕ => p ^ r • m) := by
    intro m₁ m₂ h
    ext v
    have hv := congrArg (fun f : σ →₀ ℕ => f v) h
    simp only [Finsupp.smul_apply, smul_eq_mul] at hv
    exact Nat.eq_of_mul_eq_mul_left hppos hv
  rw [polySparsity_eq_card_support, polySparsity_eq_card_support, support_pow_prime_pow,
    Finset.card_image_of_injective _ hinj]

/-- **Frobenius sparsity multiplicativity**: in prime characteristic `p` over an integral domain
`R`, if `Q.totalDegree < p ^ r`, then
`polySparsity (P ^ (p ^ r) * Q) = polySparsity P * polySparsity Q`. -/
theorem polySparsity_pow_prime_pow_mul_of_totalDegree_lt {n : ℕ} {p : ℕ} [Fact p.Prime]
    [CharP R p] (P Q : MvPolynomial (Fin n) R) (r : ℕ) (hQ : Q.totalDegree < p ^ r) :
    polySparsity (P ^ (p ^ r) * Q) = polySparsity P * polySparsity Q := by
  have hppos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hinj : Set.InjOn (fun t : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => t.1 + t.2)
      ↑((P ^ (p ^ r)).support ×ˢ Q.support) := by
    rintro ⟨m₁, m₂⟩ h₁ ⟨m₁', m₂'⟩ h₂ heq
    simp only [Finset.mem_coe, Finset.mem_product, support_pow_prime_pow, Finset.mem_image] at h₁ h₂
    obtain ⟨⟨k₁, _, rfl⟩, hm₂⟩ := h₁
    obtain ⟨⟨k₁', _, rfl⟩, hm₂'⟩ := h₂
    have hpair : k₁ = k₁' ∧ m₂ = m₂' := by
      have hv : ∀ v : Fin n, k₁ v = k₁' v ∧ m₂ v = m₂' v := by
        intro v
        have heqv := congrArg (fun f : Fin n →₀ ℕ => f v) heq
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at heqv
        have hlt₂ : m₂ v < p ^ r := lt_of_le_of_lt (apply_le_totalDegree_of_mem_support hm₂ v) hQ
        have hlt₂' : m₂' v < p ^ r := lt_of_le_of_lt (apply_le_totalDegree_of_mem_support hm₂' v) hQ
        have hmod : m₂ v = m₂' v := by
          have := congrArg (· % p ^ r) heqv
          simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt₂, Nat.mod_eq_of_lt hlt₂'] using this
        have hmul : p ^ r * k₁ v = p ^ r * k₁' v := by omega
        exact ⟨Nat.eq_of_mul_eq_mul_left hppos hmul, hmod⟩
      exact ⟨Finsupp.ext fun v => (hv v).1, Finsupp.ext fun v => (hv v).2⟩
    rcases hpair with ⟨rfl, rfl⟩
    rfl
  rw [polySparsity_mul_of_injOn_add hinj, polySparsity_pow_prime_pow]

end FrobeniusSparsity

end Papers.arxiv_2410_12251

end

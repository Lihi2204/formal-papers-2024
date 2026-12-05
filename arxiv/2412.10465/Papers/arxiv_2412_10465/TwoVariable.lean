module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arseny Mingajev, "On the polynomial
   equation $P(Q(x_1,\ldots,x_m))=Q(P(x_1),\ldots,P(x_m))$", arXiv:2412.10465,
   https://arxiv.org/abs/2412.10465v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10465.Defs
public import Papers.arxiv_2412_10465.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Equiv
public import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Two-Variable Classification and Leading-Coefficient Nonconstancy

This module formalizes Section 2 of the paper together with the unified general-dimension
leading-coefficient nonconstancy theorem needed in both Sections 2 and 3. Specifically, it
establishes that for every nondegenerate commuting pair $(P, Q) \in \mathscr{S}_\nu$ with
$\nu \ge 2$ and $\deg P > 1$, the leading coefficient of $Q$ viewed as a polynomial in any single
coordinate $x_i$ is nonconstant, deduces Equation (2.1) and the repaired affine form of $P$
and $Q_m$ in the two-variable case $\nu = 2$, and completes Theorem 1.2 for $\nu = 2$.

## Main declarations

* `Papers.arxiv_2412_10465.aeval_finSuccEquiv'_eq_of_polyCommEq`: pushforward of
  `polyCommEq P Q` along `MvPolynomial.finSuccEquiv' ℂ i`.
* `Papers.arxiv_2412_10465.leadCoeff_finSuccEquiv'_not_const`: unified proof of Lemma 2.1
  ($\nu = 2$) and Lemma 3.2 (general $\nu = m + 1 \ge 2$), showing that the leading coefficient
  of `MvPolynomial.finSuccEquiv' ℂ i Q` has total degree at least $1$.
* `Papers.arxiv_2412_10465.lemma_2_1_bivariate`: explicit specialization of Lemma 2.1 to
  $\nu = 2$ for both variables ($i = 0$ and $i = 1$).
* `Papers.arxiv_2412_10465.leadingCoeff_finSuccEquiv'_pow_eq_bind₁`,
  `Papers.arxiv_2412_10465.eq_two_one_mv`, `Papers.arxiv_2412_10465.eq_two_one`:
  Equation (2.1) equating $Q_m(y)^n$ and $a_n^{m-1} Q_m(P(y))$.
* `Papers.arxiv_2412_10465.eq_unique_root_and_pow_of_pow_eq_C_mul_comp`: reusable univariate
  root-counting classification for equations $c_1 H(y)^n = c_2 H(P(y))$.
* `Papers.arxiv_2412_10465.exists_conjPoly_X_pow_of_eq_C_mul_X_sub_pow_add`: affine
  conjugation of $a_n (x - r_0)^n + r_0$ to $x^n$.
* `Papers.arxiv_2412_10465.lemma_2_2_repaired`: repaired Lemma 2.2 showing $Q_m$ has a unique
  root $r_0$ of multiplicity $\deg Q_m$ and $P(y) = a_n (y - r_0)^n + r_0$.
* `Papers.arxiv_2412_10465.main_theorem_two`: proof of Theorem 1.2 for $\nu = 2$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2412.10465v1`):

* Section 2, Lemma 2.1 (lines 261–291) and Section 3, Lemma 3.2:
  `leadCoeff_finSuccEquiv'_not_const`, `lemma_2_1_bivariate`.
* Section 2, equation `\eqref{1}` (lines 294–301):
  `eq_two_one_mv`, `eq_two_one`.
* Section 2, Lemma 2.2 (lines 304–339):
  `eq_unique_root_and_pow_of_pow_eq_C_mul_comp`,
  `exists_conjPoly_X_pow_of_eq_C_mul_X_sub_pow_add`, `lemma_2_2_repaired`.
* Section 2, lines 341–397 and Section 1, Theorem 1.2 for $\nu = 2$:
  `main_theorem_two`.

## Formalization Notes

1. **Lemma 2.1 proof unification**: In `main.tex` (lines 265–270),
   the proof by contradiction of Lemma 2.1 writes $Q(x, y) = f(x) + g(y) + x y q(x, y)$ with
   $\deg_x q < \deg f - 1$, $\deg_y q < \deg g - 1$, and $\min(\deg f, \deg g) > 1$, which
   tacitly assumes both leading coefficients $Q_m(y)$ and $R_\ell(x)$ are simultaneously constant
   and excludes degree-$1$ univariate terms. The proof of `leadCoeff_finSuccEquiv'_not_const`
   treats a single coordinate $i$ at a time for arbitrary $\nu = m + 1 \ge 2$ without this
   decomposition, unifying Lemma 2.1 and Lemma 3.2.
2. **Lemma 2.2 repair**: In `main.tex` (line 312), Lemma 2.2
   asserts that $Q_m$ has a single root $r_0$ of multiplicity $m = \deg_x Q$ and that
   $P(y) = (y - r_0)^n + r_0$. Both claims fail as stated before normalizing $P$: if $P$ is not
   monic then $P(y) = a_n (y - r_0)^n + r_0$ with $a_n = P.\mathrm{leadingCoeff}$ (as already
   reflected in `a_n^{m-1}` in `\eqref{1}`), and $\deg_y Q_m$ need not equal $m = \deg_x Q$.
   `lemma_2_2_repaired` states the sharp repaired form with multiplicity `Q_m.natDegree` and
   factor `P.leadingCoeff` (recovering `(X - C r₀) ^ P.natDegree + C r₀` under `P.Monic`).
-/

public section

namespace Papers.arxiv_2412_10465

/-! ### Functional Equation under Variable Extraction -/

private lemma aeval_X_eq_map_C {σ : Type*} (P : Polynomial ℂ) :
    Polynomial.aeval (Polynomial.X : Polynomial (MvPolynomial σ ℂ)) P =
      P.map MvPolynomial.C := by
  have h :
      (Polynomial.aeval (Polynomial.X : Polynomial (MvPolynomial σ ℂ))).toRingHom =
        Polynomial.mapRingHom (MvPolynomial.C : ℂ →+* MvPolynomial σ ℂ) :=
    Polynomial.ringHom_ext (fun c ↦ by simp [Polynomial.algebraMap_apply]) (by simp)
  exact RingHom.congr_fun h P

/-- Pushing `polyCommEq P Q` through `MvPolynomial.finSuccEquiv' ℂ i` expresses
$P(Q)$ as substitution of `P.map MvPolynomial.C` into `Qpoly` after applying
`MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P)` to its coefficients. -/
theorem aeval_finSuccEquiv'_eq_of_polyCommEq {m : ℕ} {P : Polynomial ℂ}
    {Q : MvPolynomial (Fin (m + 1)) ℂ} (hcomm : polyCommEq P Q) (i : Fin (m + 1)) :
    Polynomial.aeval (MvPolynomial.finSuccEquiv' ℂ i Q) P =
      ((MvPolynomial.finSuccEquiv' ℂ i Q).map
        (MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P)).toRingHom).comp
        (P.map MvPolynomial.C) := by
  let e := MvPolynomial.finSuccEquiv' ℂ i
  let φ : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ :=
    fun j ↦ Polynomial.aeval (MvPolynomial.X j) P
  let ψ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
    MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P)
  rw [polyCommEq_def] at hcomm
  have hpush := congrArg e hcomm
  rw [← Polynomial.aeval_algHom_apply] at hpush
  have hhom :
      (e.toAlgHom.toRingHom.comp (MvPolynomial.bind₁ φ).toRingHom).comp
          e.symm.toAlgHom.toRingHom =
        (Polynomial.compRingHom (P.map MvPolynomial.C)).comp
          (Polynomial.mapRingHom ψ.toRingHom) := by
    apply Polynomial.ringHom_ext
    · intro g
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Polynomial.coe_compRingHom, Polynomial.map_C,
        Polynomial.C_comp]
      change e (MvPolynomial.bind₁ φ (e.symm (Polynomial.C g))) = Polynomial.C (ψ g)
      rw [MvPolynomial.finSuccEquiv'_symm_C, MvPolynomial.bind₁_rename]
      have halg :
          e.toAlgHom.comp (MvPolynomial.bind₁ (φ ∘ i.succAbove)) =
            Polynomial.CAlgHom.comp ψ := by
        apply MvPolynomial.algHom_ext
        intro j
        simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
          MvPolynomial.bind₁_X_right, ψ, φ]
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.finSuccEquiv'_X_succAbove]
        change Polynomial.aeval (Polynomial.CAlgHom (R := ℂ) (MvPolynomial.X j)) P =
          Polynomial.CAlgHom (Polynomial.aeval (MvPolynomial.X j) P)
        exact Polynomial.aeval_algHom_apply
          (Polynomial.CAlgHom (R := ℂ) (A := MvPolynomial (Fin m) ℂ)) (MvPolynomial.X j) P
      exact AlgHom.congr_fun halg g
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coe_mapRingHom, Polynomial.coe_compRingHom, Polynomial.map_X,
        Polynomial.X_comp]
      change e (MvPolynomial.bind₁ φ (e.symm Polynomial.X)) = P.map MvPolynomial.C
      rw [MvPolynomial.finSuccEquiv'_symm_X, MvPolynomial.bind₁_X_right]
      dsimp [φ]
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.finSuccEquiv'_X_self, aeval_X_eq_map_C]
  have hrhs := RingHom.congr_fun hhom (e Q)
  change e (MvPolynomial.bind₁ φ (e.symm (e Q))) =
    ((e Q).map ψ.toRingHom).comp (P.map MvPolynomial.C) at hrhs
  rw [AlgEquiv.symm_apply_apply] at hrhs
  exact hpush.trans hrhs

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) :
    (∑ k ∈ s, f k).coeff d = ∑ k ∈ s, (f k).coeff d :=
  map_sum (Polynomial.lcoeff R d) f s

/-- Unified proof of Lemma 2.1 ($\nu = 2$) and Lemma 3.2 (general $\nu = m + 1 \ge 2$): under
the hypotheses of Theorem 1.2, for every coordinate $i \in \mathrm{Fin}(m + 1)$, the leading
coefficient of $Q$ viewed as a polynomial in $x_i$ is nonconstant. -/
theorem leadCoeff_finSuccEquiv'_not_const {m : ℕ} (hm : 1 ≤ m) {P : Polynomial ℂ}
    {Q : MvPolynomial (Fin (m + 1)) ℂ} (hPQ : (P, Q) ∈ commPairSet (m + 1))
    (hdeg : 1 < P.natDegree) (hnondeg : NotUnivariate Q) (i : Fin (m + 1)) :
    1 ≤ (MvPolynomial.finSuccEquiv' ℂ i Q).leadingCoeff.totalDegree := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [mem_commPairSet_iff] at hPQ
  rcases hPQ with ⟨_, hQ_deg, hcomm⟩
  set Qpoly : Polynomial (MvPolynomial (Fin m'.succ) ℂ) := MvPolynomial.finSuccEquiv' ℂ i Q
  by_contra hlt
  have hlc_deg : Qpoly.leadingCoeff.totalDegree = 0 := by omega
  set c₀ : ℂ := Qpoly.leadingCoeff.coeff 0
  have hlc_eq : Qpoly.leadingCoeff = MvPolynomial.C c₀ :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hlc_deg
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ_deg
  have hQpoly0 : Qpoly ≠ 0 :=
    fun h0 ↦ hQ0 ((MvPolynomial.finSuccEquiv' ℂ i).injective (by simpa [Qpoly] using h0))
  have hc₀0 : c₀ ≠ 0 := fun hc0 ↦
    hQpoly0 (Polynomial.leadingCoeff_eq_zero.mp (by rw [hlc_eq, hc0, MvPolynomial.C_0]))
  set N : ℕ := Qpoly.natDegree
  have hN_pos : 1 ≤ N := by
    by_contra hN0
    have hN_eq : N = 0 := by omega
    have hQ_C : Q = MvPolynomial.C c₀ := (MvPolynomial.finSuccEquiv' ℂ i).injective (by
      have h0 := Polynomial.eq_C_of_natDegree_eq_zero hN_eq
      rw [show (0 : ℕ) = Qpoly.natDegree from hN_eq.symm, Polynomial.coeff_natDegree,
        hlc_eq] at h0
      change Qpoly = MvPolynomial.finSuccEquiv' ℂ i (MvPolynomial.C c₀)
      rw [h0, MvPolynomial.finSuccEquiv'_C])
    rw [hQ_C, MvPolynomial.totalDegree_C] at hQ_deg; omega
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  set n : ℕ := P.natDegree
  have hP_lc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  set f : Polynomial ℂ := Qpoly.map MvPolynomial.constantCoeff
  set f_C : Polynomial (MvPolynomial (Fin m'.succ) ℂ) := f.map MvPolynomial.C
  have hf_coeff_N : f.coeff N = c₀ := by
    rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hlc_eq, MvPolynomial.constantCoeff_C]
  have hf_natDeg : f.natDegree = N := le_antisymm Polynomial.natDegree_map_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [hf_coeff_N]; exact hc₀0))
  have hf_C_natDeg : f_C.natDegree = N := by
    rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _), hf_natDeg]
  have hf_C_lc : f_C.leadingCoeff = MvPolynomial.C c₀ := by
    rw [Polynomial.leadingCoeff_map_of_injective (MvPolynomial.C_injective _ _),
      Polynomial.leadingCoeff, hf_natDeg, hf_coeff_N]
  have hf_C_ne : f_C ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hf_C_natDeg; omega
  set Rpoly : Polynomial (MvPolynomial (Fin m'.succ) ℂ) := Qpoly - f_C
  have hRpoly_ne : Rpoly ≠ 0 := by
    intro h0
    rw [notUnivariate_def] at hnondeg
    refine hnondeg i ⟨f, (MvPolynomial.finSuccEquiv' ℂ i).injective ?_⟩
    change Qpoly = MvPolynomial.finSuccEquiv' ℂ i (Polynomial.aeval (MvPolynomial.X i) f)
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.finSuccEquiv'_X_self, aeval_X_eq_map_C]
    exact sub_eq_zero.mp h0
  have hQpoly_split : Qpoly = Rpoly + f_C := (sub_add_cancel Qpoly f_C).symm
  set M : ℕ := Rpoly.natDegree
  have hMN : M < N := by
    have hle : M ≤ N :=
      (Polynomial.natDegree_sub_le Qpoly f_C).trans (max_le le_rfl (by rw [hf_C_natDeg]))
    have hN0 : Rpoly.coeff N = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_natDegree, hlc_eq, Polynomial.coeff_map,
        hf_coeff_N, sub_self]
    refine lt_of_le_of_ne hle fun heq' ↦ hRpoly_ne (Polynomial.leadingCoeff_eq_zero.mp ?_)
    change Rpoly.coeff M = 0
    rw [heq', hN0]
  have hR_lc0 : Rpoly.leadingCoeff.coeff 0 = 0 := by
    rw [Polynomial.leadingCoeff, ← MvPolynomial.constantCoeff_eq, Polynomial.coeff_sub, map_sub,
      Polynomial.coeff_map, Polynomial.coeff_map, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_eq, sub_self]
  set d : ℕ := (n - 1) * N + M
  let C_range : Subring (MvPolynomial (Fin m'.succ) ℂ) :=
    (MvPolynomial.C : ℂ →+* MvPolynomial (Fin m'.succ) ℂ).range
  let ψ : MvPolynomial (Fin m'.succ) ℂ →ₐ[ℂ] MvPolynomial (Fin m'.succ) ℂ :=
    MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P)
  have heq_push : Polynomial.aeval Qpoly P =
      (Qpoly.map ψ.toRingHom).comp (P.map MvPolynomial.C) :=
    aeval_finSuccEquiv'_eq_of_polyCommEq hcomm i
  have hrhs_const : ((Qpoly.map ψ.toRingHom).comp (P.map MvPolynomial.C)).coeff d ∈ C_range := by
    have hsplit : (Qpoly.map ψ.toRingHom).comp (P.map MvPolynomial.C) =
        (f_C.map ψ.toRingHom).comp (P.map MvPolynomial.C) +
          (Rpoly.map ψ.toRingHom).comp (P.map MvPolynomial.C) := by
      rw [hQpoly_split, Polynomial.map_add, Polynomial.add_comp, add_comm]
    have hf_map : f_C.map ψ.toRingHom = f_C := by
      change (f.map MvPolynomial.C).map ψ.toRingHom = f.map MvPolynomial.C
      rw [Polynomial.map_map]
      congr 1
      exact RingHom.ext fun c ↦ by simp [MvPolynomial.algebraMap_eq]
    have hR_deg : ((Rpoly.map ψ.toRingHom).comp (P.map MvPolynomial.C)).natDegree < d := by
      have h4 : M * n < d := by
        change M * n < (n - 1) * N + M
        have : n = (n - 1) + 1 := by omega
        nlinarith
      refine (Polynomial.natDegree_comp_le.trans ?_).trans_lt h4
      rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _) P]
      exact Nat.mul_le_mul_right n Polynomial.natDegree_map_le
    rw [hsplit, Polynomial.coeff_add, hf_map, ← Polynomial.map_comp, Polynomial.coeff_map,
      Polynomial.coeff_eq_zero_of_natDegree_lt hR_deg, add_zero]
    exact ⟨_, rfl⟩
  have hlhs_decomp : (Polynomial.aeval Qpoly P).coeff d =
      (∑ k ∈ Finset.range n,
        (Polynomial.C (MvPolynomial.C (P.coeff k)) * Qpoly ^ k).coeff d) +
      (Polynomial.C (MvPolynomial.C P.leadingCoeff) * Qpoly ^ n).coeff d := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_add,
      coeff_finset_sum]
    simp only [Algebra.smul_def, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
      Polynomial.leadingCoeff]
    rfl
  have hbelow_const : (∑ k ∈ Finset.range n,
      (Polynomial.C (MvPolynomial.C (P.coeff k)) * Qpoly ^ k).coeff d) ∈ C_range := by
    refine Subring.sum_mem C_range fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [Polynomial.coeff_C_mul]
    by_cases hhit : k = n - 1 ∧ M = 0
    · rcases hhit with ⟨rfl, hM0⟩
      have hd_eq : d = (Qpoly ^ (n - 1)).natDegree := by
        rw [Polynomial.natDegree_pow, show d = (n - 1) * N by omega]
      rw [hd_eq, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_pow, hlc_eq,
        ← MvPolynomial.C_pow]
      exact mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩
    · have hlt_d : (Qpoly ^ k).natDegree < d := by
        rw [Polynomial.natDegree_pow]
        change k * N < (n - 1) * N + M
        by_cases hM0 : M = 0
        · have hk' : k < n - 1 := by omega
          nlinarith
        · have hk' : k ≤ n - 1 := by omega
          have hM_pos : 1 ≤ M := Nat.pos_of_ne_zero hM0
          nlinarith
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt_d, mul_zero]
      exact zero_mem C_range
  have htop_decomp : (Polynomial.C (MvPolynomial.C P.leadingCoeff) * Qpoly ^ n).coeff d =
      MvPolynomial.C (P.leadingCoeff * (n : ℂ) * c₀ ^ (n - 1)) * Rpoly.leadingCoeff +
        MvPolynomial.C (P.leadingCoeff * (f ^ n).coeff d) := by
    rw [Polynomial.coeff_C_mul, hQpoly_split, add_pow, coeff_finset_sum]
    have h1_mem : 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have h0_mem : 0 ∈ (Finset.range (n + 1)).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.add_sum_erase _ _ h1_mem, ← Finset.add_sum_erase _ _ h0_mem]
    have hterm0 : ((Rpoly ^ 0 * f_C ^ (n - 0) * ((n.choose 0 : ℕ) :
        Polynomial (MvPolynomial (Fin m'.succ) ℂ))).coeff d) =
        MvPolynomial.C ((f ^ n).coeff d) := by
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      change ((f.map MvPolynomial.C) ^ n).coeff d = MvPolynomial.C ((f ^ n).coeff d)
      rw [← Polynomial.map_pow, Polynomial.coeff_map]
    have hterm1 : ((Rpoly ^ 1 * f_C ^ (n - 1) * ((n.choose 1 : ℕ) :
        Polynomial (MvPolynomial (Fin m'.succ) ℂ))).coeff d) =
        MvPolynomial.C ((n : ℂ) * c₀ ^ (n - 1)) * Rpoly.leadingCoeff := by
      simp only [pow_one, Nat.choose_one_right]
      have hcast : ((n : ℕ) : Polynomial (MvPolynomial (Fin m'.succ) ℂ)) =
          Polynomial.C (MvPolynomial.C (n : ℂ)) := by simp only [map_natCast]
      rw [hcast, Polynomial.coeff_mul_C]
      have hdeg_prod : (Rpoly * f_C ^ (n - 1)).natDegree = d := by
        rw [Polynomial.natDegree_mul hRpoly_ne (pow_ne_zero _ hf_C_ne), Polynomial.natDegree_pow,
          hf_C_natDeg]
        change M + (n - 1) * N = (n - 1) * N + M; omega
      rw [← hdeg_prod, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_pow, hf_C_lc, ← MvPolynomial.C_pow, mul_assoc, ← map_mul,
        mul_comm (c₀ ^ (n - 1)), mul_comm Rpoly.leadingCoeff]
    have hrest : ∑ j ∈ ((Finset.range (n + 1)).erase 1).erase 0,
        (Rpoly ^ j * f_C ^ (n - j) * ((n.choose j : ℕ) :
          Polynomial (MvPolynomial (Fin m'.succ) ℂ))).coeff d = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hj1 : j ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hjn : j ≤ n := Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2)
      have hj2 : 2 ≤ j := by omega
      have hcast : ((n.choose j : ℕ) : Polynomial (MvPolynomial (Fin m'.succ) ℂ)) =
          Polynomial.C (MvPolynomial.C (n.choose j : ℂ)) := by simp only [map_natCast]
      rw [hcast, mul_comm _ (Polynomial.C _)]
      refine (Polynomial.natDegree_C_mul_le _ _).trans_lt
        (Polynomial.natDegree_mul_le.trans_lt ?_)
      have hstrict : j * M + (n - j) * N < (n - 1) * N + M := by
        zify [hjn, show 1 ≤ n by omega]; nlinarith
      calc (Rpoly ^ j).natDegree + (f_C ^ (n - j)).natDegree
          ≤ j * M + (n - j) * N := by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, hf_C_natDeg]
        _ < (n - 1) * N + M := hstrict
    rw [hterm0, hterm1, hrest, add_zero, mul_add, ← mul_assoc, ← map_mul, ← mul_assoc,
      ← map_mul, mul_comm (MvPolynomial.C (P.leadingCoeff * (n : ℂ) * c₀ ^ (n - 1)))]
  have hmain_eq := congrArg (fun p : Polynomial (MvPolynomial (Fin m'.succ) ℂ) ↦ p.coeff d)
    heq_push
  rw [hlhs_decomp, htop_decomp] at hmain_eq
  have hterm_const :
      (MvPolynomial.C (P.leadingCoeff * (n : ℂ) * c₀ ^ (n - 1)) * Rpoly.leadingCoeff) ∈
        C_range := by
    rw [show MvPolynomial.C (P.leadingCoeff * (n : ℂ) * c₀ ^ (n - 1)) * Rpoly.leadingCoeff =
        ((Qpoly.map ψ.toRingHom).comp (P.map MvPolynomial.C)).coeff d -
          ((∑ k ∈ Finset.range n,
            (Polynomial.C (MvPolynomial.C (P.coeff k)) * Qpoly ^ k).coeff d) +
            MvPolynomial.C (P.leadingCoeff * (f ^ n).coeff d)) from by rw [← hmain_eq]; ring]
    exact sub_mem hrhs_const (add_mem hbelow_const ⟨_, rfl⟩)
  have hzero_eq :
      MvPolynomial.C (P.leadingCoeff * (n : ℂ) * c₀ ^ (n - 1)) * Rpoly.leadingCoeff = 0 := by
    obtain ⟨c, hc⟩ := hterm_const
    have hc0 : c = 0 := by
      have h0 := congrArg MvPolynomial.constantCoeff hc
      rw [MvPolynomial.constantCoeff_C, map_mul, MvPolynomial.constantCoeff_eq Rpoly.leadingCoeff,
        hR_lc0, mul_zero] at h0
      exact h0
    rw [← hc, hc0, MvPolynomial.C_0]
  rcases mul_eq_zero.mp hzero_eq with hC0 | hR0
  · have hcoeff0 : P.leadingCoeff * (n : ℂ) * c₀ ^ (n - 1) = 0 := by
      simpa using congrArg MvPolynomial.constantCoeff hC0
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero hP_lc hn_ne) (pow_ne_zero _ hc₀0) hcoeff0
  · exact Polynomial.leadingCoeff_ne_zero.mpr hRpoly_ne hR0

/-- The univariate polynomial degree under `MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)` equals the
multivariate `totalDegree`. -/
theorem natDegree_uniqueAlgEquiv_finOne (f : MvPolynomial (Fin 1) ℂ) :
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) f).natDegree = f.totalDegree := by
  let e := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  by_cases hf : f = 0
  · subst hf; simp
  · have hef : e f ≠ 0 := fun h0 ↦ hf (e.injective (by simpa [e] using h0))
    refine le_antisymm ?_ ?_
    · have hcoeff : f.coeff (Finsupp.single (default : Fin 1) (e f).natDegree) ≠ 0 := by
        rw [← MvPolynomial.coeff_uniqueAlgEquiv ℂ f (e f).natDegree]
        exact Polynomial.leadingCoeff_ne_zero.mpr hef
      have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff)
      rwa [Finsupp.sum_single_index (by simp)] at hle
    · refine Finset.sup_le fun s hs ↦ ?_
      have hcoeff : (e f).coeff (s default) ≠ 0 := by
        rw [MvPolynomial.coeff_uniqueAlgEquiv ℂ f (s default), ← Finsupp.unique_single s]
        exact MvPolynomial.mem_support_iff.mp hs
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finset.univ_unique, Finset.sum_singleton]
      exact Polynomial.le_natDegree_of_ne_zero hcoeff

/-- Explicit specialization of Lemma 2.1 to $\nu = 2$: for $(P, Q) \in \mathscr{S}_2$ with
$\deg P > 1$ and $Q$ not univariate, both projections $Q(x, y) \in \mathbb{C}[y][x]$ and
$Q(x, y) \in \mathbb{C}[x][y]$ have degree at least $1$ and nonconstant leading coefficients
$Q_m(y)$ and $R_\ell(x)$. -/
theorem lemma_2_1_bivariate {P : Polynomial ℂ} {Q : MvPolynomial (Fin 2) ℂ}
    (hPQ : (P, Q) ∈ commPairSet 2) (hdeg : 1 < P.natDegree) (hnondeg : NotUnivariate Q) :
    1 ≤ (MvPolynomial.finSuccEquiv' ℂ 0 Q).natDegree ∧
      1 ≤ (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
        (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff).natDegree ∧
      1 ≤ (MvPolynomial.finSuccEquiv' ℂ 1 Q).natDegree ∧
      1 ≤ (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
        (MvPolynomial.finSuccEquiv' ℂ 1 Q).leadingCoeff).natDegree := by
  have hdeg_pos : ∀ i : Fin 2, 1 ≤ (MvPolynomial.finSuccEquiv' ℂ i Q).natDegree := by
    intro i
    by_contra hlt
    let Qpoly := MvPolynomial.finSuccEquiv' ℂ i Q
    let p : Polynomial ℂ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1) (Qpoly.coeff 0)
    have hg : Qpoly.coeff 0 = Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) p := by
      have hsymm := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm_apply_apply (Qpoly.coeff 0)
      change (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm p = Qpoly.coeff 0 at hsymm
      rw [MvPolynomial.uniqueAlgEquiv_symm_apply] at hsymm
      simpa [Polynomial.aeval_def, MvPolynomial.algebraMap_eq,
        show (default : Fin 1) = 0 from rfl] using hsymm.symm
    rw [notUnivariate_def] at hnondeg
    refine hnondeg (i.succAbove 0) ⟨p, (MvPolynomial.finSuccEquiv' ℂ i).injective ?_⟩
    change Qpoly =
      MvPolynomial.finSuccEquiv' ℂ i (Polynomial.aeval (MvPolynomial.X (i.succAbove 0)) p)
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.finSuccEquiv'_X_succAbove]
    change Qpoly =
      Polynomial.aeval (Polynomial.CAlgHom (R := ℂ) (MvPolynomial.X (0 : Fin 1))) p
    rw [Polynomial.aeval_algHom_apply]
    change Qpoly = Polynomial.C (Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) p)
    rw [← hg]
    exact Polynomial.eq_C_of_natDegree_eq_zero (by dsimp [Qpoly] at hlt ⊢; omega)
  have h0 := leadCoeff_finSuccEquiv'_not_const (m := 1) le_rfl hPQ hdeg hnondeg 0
  have h1 := leadCoeff_finSuccEquiv'_not_const (m := 1) le_rfl hPQ hdeg hnondeg 1
  rw [← natDegree_uniqueAlgEquiv_finOne] at h0 h1
  exact ⟨hdeg_pos 0, h0, hdeg_pos 1, h1⟩

/-! ### Equation (2.1) and Root-Counting Characterization (Lemma 2.2) -/

/-- Equating the top-degree coefficients of `aeval_finSuccEquiv'_eq_of_polyCommEq` in any
dimension $\nu + 1$ yields the leading-coefficient equation
$a_n Q_m^n = a_n^m \cdot \mathrm{bind}_1(\ldots, Q_m)$. -/
theorem leadingCoeff_finSuccEquiv'_pow_eq_bind₁ {ν : ℕ} {P : Polynomial ℂ}
    (hP : 1 ≤ P.natDegree) {Q : MvPolynomial (Fin (ν + 1)) ℂ} (hcomm : polyCommEq P Q)
    (i : Fin (ν + 1)) (hm : 1 ≤ (MvPolynomial.finSuccEquiv' ℂ i Q).natDegree) :
    MvPolynomial.C P.leadingCoeff *
        (MvPolynomial.finSuccEquiv' ℂ i Q).leadingCoeff ^ P.natDegree =
      MvPolynomial.C (P.leadingCoeff ^ (MvPolynomial.finSuccEquiv' ℂ i Q).natDegree) *
        MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P)
          (MvPolynomial.finSuccEquiv' ℂ i Q).leadingCoeff := by
  set Qpoly := MvPolynomial.finSuccEquiv' ℂ i Q
  set n : ℕ := P.natDegree
  set m : ℕ := Qpoly.natDegree
  set ψ : MvPolynomial (Fin ν) ℂ →ₐ[ℂ] MvPolynomial (Fin ν) ℂ :=
    MvPolynomial.bind₁ (fun j ↦ Polynomial.aeval (MvPolynomial.X j) P)
  have heq := aeval_finSuccEquiv'_eq_of_polyCommEq hcomm i
  change Polynomial.aeval Qpoly P =
    (Qpoly.map ψ.toRingHom).comp (P.map MvPolynomial.C) at heq
  have hcoeff := congrArg (fun p : Polynomial (MvPolynomial (Fin ν) ℂ) ↦ p.coeff (n * m)) heq
  have hlhs : (Polynomial.aeval Qpoly P).coeff (n * m) =
      MvPolynomial.C P.leadingCoeff * Qpoly.leadingCoeff ^ n := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_add,
      coeff_finset_sum]
    have hlow : ∑ k ∈ Finset.range n,
        ((P.coeff k • Qpoly ^ k : Polynomial (MvPolynomial (Fin ν) ℂ))).coeff (n * m) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Algebra.smul_def, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
        Polynomial.coeff_C_mul]
      have hdeg_lt : (Qpoly ^ k).natDegree < n * m := by
        rw [Polynomial.natDegree_pow]
        exact Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hk) hm
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    rw [hlow, zero_add, Algebra.smul_def, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq,
      Polynomial.coeff_C_mul]
    have htop_deg : (Qpoly ^ n).natDegree = n * m := Polynomial.natDegree_pow Qpoly n
    change MvPolynomial.C P.leadingCoeff * (Qpoly ^ n).coeff (n * m) =
      MvPolynomial.C P.leadingCoeff * Qpoly.leadingCoeff ^ n
    rw [← htop_deg, Polynomial.coeff_natDegree (p := Qpoly ^ n), Polynomial.leadingCoeff_pow]
  have hrhs : ((Qpoly.map ψ.toRingHom).comp (P.map MvPolynomial.C)).coeff (n * m) =
      MvPolynomial.C (P.leadingCoeff ^ m) * ψ Qpoly.leadingCoeff := by
    set P_C : Polynomial (MvPolynomial (Fin ν) ℂ) := P.map MvPolynomial.C
    have hP_C_deg : P_C.natDegree = n :=
      Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _) P
    have hP_C_lc : P_C.leadingCoeff = MvPolynomial.C P.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_injective (MvPolynomial.C_injective _ _) P
    have hQmap_sum : Qpoly.map ψ.toRingHom =
        ∑ k ∈ Finset.range (m + 1), Polynomial.C (ψ (Qpoly.coeff k)) * Polynomial.X ^ k := by
      conv_lhs => rw [Polynomial.as_sum_range Qpoly, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.map_monomial, Polynomial.C_mul_X_pow_eq_monomial]; rfl
    have hcomp_sum : (Qpoly.map ψ.toRingHom).comp P_C =
        ∑ k ∈ Finset.range (m + 1), Polynomial.C (ψ (Qpoly.coeff k)) * P_C ^ k := by
      rw [hQmap_sum]
      simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
    rw [hcomp_sum, Finset.sum_range_succ, Polynomial.coeff_add, coeff_finset_sum]
    have hlow : ∑ k ∈ Finset.range m,
        (Polynomial.C (ψ (Qpoly.coeff k)) * P_C ^ k).coeff (n * m) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      rw [Polynomial.coeff_C_mul]
      have hdeg_lt : (P_C ^ k).natDegree < n * m := by
        rw [Polynomial.natDegree_pow, hP_C_deg]; nlinarith
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    rw [hlow, zero_add, Polynomial.coeff_C_mul]
    have hpow_deg : (P_C ^ m).natDegree = n * m := by
      rw [Polynomial.natDegree_pow, hP_C_deg, mul_comm]
    change ψ Qpoly.leadingCoeff * (P_C ^ m).coeff (n * m) =
      MvPolynomial.C (P.leadingCoeff ^ m) * ψ Qpoly.leadingCoeff
    rw [← hpow_deg, Polynomial.coeff_natDegree (p := P_C ^ m), Polynomial.leadingCoeff_pow,
      hP_C_lc, ← MvPolynomial.C_pow, mul_comm]
  rw [hlhs, hrhs] at hcoeff
  exact hcoeff

/-- Multivariate Equation (2.1) for $\nu = 2$ before passing to univariate polynomials. -/
theorem eq_two_one_mv {P : Polynomial ℂ} (hP : 1 ≤ P.natDegree)
    {Q : MvPolynomial (Fin 2) ℂ} (hcomm : polyCommEq P Q)
    (hm : 1 ≤ (MvPolynomial.finSuccEquiv' ℂ 0 Q).natDegree) :
    MvPolynomial.C P.leadingCoeff *
        (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff ^ P.natDegree =
      MvPolynomial.C (P.leadingCoeff ^ (MvPolynomial.finSuccEquiv' ℂ 0 Q).natDegree) *
        MvPolynomial.bind₁ (fun _ ↦ Polynomial.aeval (MvPolynomial.X 0) P)
          (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff := by
  have h := leadingCoeff_finSuccEquiv'_pow_eq_bind₁ hP hcomm 0 hm
  have hfn :
      (fun j : Fin 1 ↦ Polynomial.aeval (MvPolynomial.X j : MvPolynomial (Fin 1) ℂ) P) =
        fun _ ↦ Polynomial.aeval (MvPolynomial.X 0) P :=
    funext fun j ↦ by rw [Subsingleton.elim j 0]
  rwa [← hfn]

/-- Equation (2.1) (`\eqref{1}`): viewing $Q_m(y) \in \mathbb{C}[y]$ via
`MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)`, one has $Q_m(y)^n = a_n^{m - 1} Q_m(P(y))$ where
$n = \deg P$, $a_n = P.\mathrm{leadingCoeff}$, and $m = \deg_x Q \ge 1$. -/
theorem eq_two_one {P : Polynomial ℂ} (hP : 1 ≤ P.natDegree)
    {Q : MvPolynomial (Fin 2) ℂ} (hcomm : polyCommEq P Q)
    (hm : 1 ≤ (MvPolynomial.finSuccEquiv' ℂ 0 Q).natDegree) :
    (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
        (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff) ^ P.natDegree =
      Polynomial.C (P.leadingCoeff ^ ((MvPolynomial.finSuccEquiv' ℂ 0 Q).natDegree - 1)) *
        (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
          (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff).comp P := by
  let e₁ := MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  have hmv := congrArg e₁ (eq_two_one_mv hP hcomm hm)
  have hbind : ∀ g : MvPolynomial (Fin 1) ℂ,
      e₁ (MvPolynomial.bind₁ (fun _ ↦ Polynomial.aeval (MvPolynomial.X 0) P) g) =
        (e₁ g).comp P := by
    have hhom :
        e₁.toAlgHom.comp
            (MvPolynomial.bind₁ (fun _ : Fin 1 ↦ Polynomial.aeval (MvPolynomial.X 0) P)) =
          (Polynomial.aeval P).comp e₁.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [Subsingleton.elim j 0]
      simp only [AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
        MvPolynomial.bind₁_X_right]
      rw [← Polynomial.aeval_algHom_apply]
      have heX : e₁ (MvPolynomial.X 0) = Polynomial.X := by
        simp [e₁, MvPolynomial.uniqueAlgEquiv_apply]
      rw [heX, Polynomial.aeval_X_left_apply, Polynomial.aeval_X]
    intro g
    simpa [Polynomial.aeval_def, Polynomial.comp] using AlgHom.congr_fun hhom g
  have heC : ∀ r : ℂ, e₁ (MvPolynomial.C r) = Polynomial.C r := fun r ↦ by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, Polynomial.algebraMap_eq]
  simp only [map_mul, map_pow, heC, hbind] at hmv
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hP_lc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hm_split : (MvPolynomial.finSuccEquiv' ℂ 0 Q).natDegree =
      1 + ((MvPolynomial.finSuccEquiv' ℂ 0 Q).natDegree - 1) := by omega
  rw [hm_split, pow_add, pow_one, ← Polynomial.C_pow, mul_assoc] at hmv
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hP_lc) hmv

/-- Univariate root-counting characterization: if $H, P \in \mathbb{C}[y]$ satisfy $\deg H \ge 1$,
$\deg P > 1$, and $c_1 H(y)^{\deg P} = c_2 H(P(y))$ for nonzero $c_1, c_2 \in \mathbb{C}$, then
$H$ has a single root $r_0$ of multiplicity $\deg H$ and $P(y) = a_n (y - r_0)^{\deg P} + r_0$. -/
theorem eq_unique_root_and_pow_of_pow_eq_C_mul_comp {H P : Polynomial ℂ}
    (hH : 1 ≤ H.natDegree) (hP : 1 < P.natDegree) {c₁ c₂ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (heq : Polynomial.C c₁ * H ^ P.natDegree = Polynomial.C c₂ * H.comp P) :
    ∃ r₀ : ℂ,
      H = Polynomial.C H.leadingCoeff * (Polynomial.X - Polynomial.C r₀) ^ H.natDegree ∧
      P = Polynomial.C P.leadingCoeff * (Polynomial.X - Polynomial.C r₀) ^ P.natDegree +
        Polynomial.C r₀ := by
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  set n : ℕ := P.natDegree
  have hn_pos : 0 < n := by omega
  let S : Finset ℂ := H.roots.toFinset
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ by
    have hcard : H.roots.card = H.natDegree := IsAlgClosed.card_roots_eq_natDegree
    rw [Multiset.toFinset_eq_empty.mp hemp, Multiset.card_zero] at hcard
    omega
  have hmem_iff : ∀ z : ℂ, z ∈ S ↔ P.eval z ∈ S := fun z ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hH0, Polynomial.IsRoot.def,
      Multiset.mem_toFinset, Polynomial.mem_roots hH0, Polynomial.IsRoot.def]
    have hev := congrArg (fun f : Polynomial ℂ ↦ f.eval z) heq
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_comp] at hev
    exact ⟨fun hz ↦ (mul_eq_zero.mp
      (by rw [← hev, hz, zero_pow hn_pos.ne', mul_zero])).resolve_left hc₂,
      fun hPz ↦ eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp (by rw [hev, hPz, mul_zero])).resolve_left hc₁)⟩
  let φ : S → S := fun z ↦ ⟨P.eval z.1, (hmem_iff z.1).mp z.2⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨r, hr⟩
    have hdeg_sub : 0 < (P - Polynomial.C r).degree := by
      rw [Polynomial.degree_sub_C (Polynomial.natDegree_pos_iff_degree_pos.mp hn_pos)]
      exact Polynomial.natDegree_pos_iff_degree_pos.mp hn_pos
    obtain ⟨y, hy⟩ := Complex.exists_root hdeg_sub
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hy
    exact ⟨⟨y, (hmem_iff y).mpr (hy ▸ hr)⟩, Subtype.ext hy⟩
  have hφ_inj : Function.Injective φ := Finite.injective_iff_surjective.mpr hφ_surj
  have hP_form : ∀ r ∈ S, ∃ s ∈ S, P.eval s = r ∧
      P = Polynomial.C P.leadingCoeff * (Polynomial.X - Polynomial.C s) ^ n + Polynomial.C r := by
    intro r hr
    obtain ⟨⟨s, hs⟩, hφs⟩ := hφ_surj ⟨r, hr⟩
    have hPs : P.eval s = r := congrArg Subtype.val hφs
    refine ⟨s, hs, hPs, ?_⟩
    have hsub_ne : P - Polynomial.C r ≠ 0 := fun h0 ↦ by
      have hnd := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_zero, Polynomial.natDegree_sub_C] at hnd
      omega
    have hall : ∀ y ∈ (P - Polynomial.C r).roots, y = s := by
      intro y hy
      rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, sub_eq_zero] at hy
      exact congrArg Subtype.val
        (hφ_inj (Subtype.ext (hy.trans hPs.symm) : φ ⟨y, (hmem_iff y).mpr (hy ▸ hr)⟩ = φ ⟨s, hs⟩))
    have hcard : (P - Polynomial.C r).roots.card = n := by
      rw [IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_sub_C]
    have hrep : (P - Polynomial.C r).roots = Multiset.replicate n s :=
      Multiset.eq_replicate.mpr ⟨hcard, hall⟩
    have hprod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (by rw [hcard, Polynomial.natDegree_sub_C])
    rw [hrep, Multiset.map_replicate, Multiset.prod_replicate,
      Polynomial.leadingCoeff_sub_of_degree_lt
        (lt_of_le_of_lt Polynomial.degree_C_le
          (Polynomial.natDegree_pos_iff_degree_pos.mp hn_pos))] at hprod
    exact eq_add_of_sub_eq hprod.symm
  have huniq : ∀ r₁ ∈ S, ∀ r₂ ∈ S, r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂
    obtain ⟨s₁, _, hs₁, hP₁⟩ := hP_form r₁ hr₁
    obtain ⟨s₂, _, hs₂, hP₂⟩ := hP_form r₂ hr₂
    have hcoeff_form : ∀ r s : ℂ,
        P = Polynomial.C P.leadingCoeff * (Polynomial.X - Polynomial.C s) ^ n + Polynomial.C r →
        P.coeff (n - 1) = P.leadingCoeff * (-(n : ℂ) * s) := by
      intro r s hPs
      have hc := congrArg (fun f : Polynomial ℂ ↦ f.coeff (n - 1)) hPs
      have hCr : (Polynomial.C r).coeff (n - 1) = 0 := by
        rw [Polynomial.coeff_C, ite_eq_right_iff]; intro h; omega
      rw [Polynomial.coeff_add, hCr, add_zero, Polynomial.coeff_C_mul,
        sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.coeff_X_add_C_pow,
        show n - (n - 1) = 1 by omega, pow_one,
        ← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
        Nat.choose_one_right] at hc
      rw [hc]; ring
    have hs_eq : s₁ = s₂ := mul_left_cancel₀ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn_pos.ne'))
      (mul_left_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hP0)
        ((hcoeff_form r₁ s₁ hP₁).symm.trans (hcoeff_form r₂ s₂ hP₂)))
    rw [← hs₁, ← hs₂, hs_eq]
  obtain ⟨r₀, hr₀⟩ := hS_ne
  obtain ⟨s₀, hs₀, _, hP₀⟩ := hP_form r₀ hr₀
  rw [huniq s₀ hs₀ r₀ hr₀] at hP₀
  have hH_card : H.roots.card = H.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hH_rep : H.roots = Multiset.replicate H.natDegree r₀ :=
    Multiset.eq_replicate.mpr ⟨hH_card, fun r hr ↦ huniq r (Multiset.mem_toFinset.mpr hr) r₀ hr₀⟩
  have hH_prod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hH_card
  rw [hH_rep, Multiset.map_replicate, Multiset.prod_replicate] at hH_prod
  exact ⟨r₀, hH_prod.symm, hP₀⟩

/-- Any complex polynomial $P(x) = a_n (x - r_0)^n + r_0$ with $n = \deg P > 1$ is affinely
conjugate to $x^n$. -/
theorem exists_conjPoly_X_pow_of_eq_C_mul_X_sub_pow_add {P : Polynomial ℂ}
    (hdeg : 1 < P.natDegree) {r₀ : ℂ}
    (hP : P = Polynomial.C P.leadingCoeff * (Polynomial.X - Polynomial.C r₀) ^ P.natDegree +
      Polynomial.C r₀) :
    ∃ e : ℂ ≃ᵃ[ℂ] ℂ, conjPoly e P = Polynomial.X ^ P.natDegree := by
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  set n : ℕ := P.natDegree
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hm : 0 < n - 1 := by omega
  obtain ⟨c, hc_pow⟩ := IsAlgClosed.exists_pow_nat_eq P.leadingCoeff hm
  have hc0 : c ≠ 0 := fun h ↦ hlc (by rw [h, zero_pow hm.ne'] at hc_pow; exact hc_pow.symm)
  let e : ℂ ≃ᵃ[ℂ] ℂ := mkAff c (-c * r₀) hc0
  refine ⟨e, Polynomial.funext fun w ↦ ?_⟩
  rw [eval_conjPoly, Polynomial.eval_pow, Polynomial.eval_X]
  have he_symm : e.symm w = c⁻¹ * w + r₀ := by
    rw [mkAff_symm_apply]
    calc c⁻¹ * (w - -c * r₀) = c⁻¹ * w + (c⁻¹ * c) * r₀ := by ring
      _ = c⁻¹ * w + r₀ := by rw [inv_mul_cancel₀ hc0, one_mul]
  have hPe : P.eval (e.symm w) = P.leadingCoeff * (c⁻¹ * w) ^ n + r₀ := by
    conv_lhs => rw [hP]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, he_symm]
    ring
  rw [hPe, mkAff_apply]
  have hcoeff_one : c * P.leadingCoeff * c⁻¹ ^ n = 1 := by
    rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    calc c * P.leadingCoeff * (c⁻¹ * c⁻¹ ^ (n - 1))
        = (c * c⁻¹) * (P.leadingCoeff * (c ^ (n - 1))⁻¹) := by rw [inv_pow]; ring
      _ = 1 * (c ^ (n - 1) * (c ^ (n - 1))⁻¹) := by rw [mul_inv_cancel₀ hc0, hc_pow]
      _ = 1 := by rw [mul_inv_cancel₀ (pow_ne_zero _ hc0), one_mul]
  calc c * (P.leadingCoeff * (c⁻¹ * w) ^ n + r₀) + -c * r₀
      = (c * P.leadingCoeff * c⁻¹ ^ n) * w ^ n := by rw [mul_pow]; ring
    _ = w ^ n := by rw [hcoeff_one, one_mul]

/-- Repaired Lemma 2.2: under the hypotheses of Theorem 1.2 for $\nu = 2$, $Q_m$ has a unique root
$r_0$ of multiplicity $\deg Q_m$ and $P(y) = a_n (y - r_0)^n + r_0$ (which simplifies to
$(y - r_0)^n + r_0$ when $P$ is monic); in particular $P$ is affinely conjugate to $x^n$. -/
theorem lemma_2_2_repaired {P : Polynomial ℂ} {Q : MvPolynomial (Fin 2) ℂ}
    (hPQ : (P, Q) ∈ commPairSet 2) (hdeg : 1 < P.natDegree) (hnondeg : NotUnivariate Q) :
    (∃ r₀ : ℂ,
      (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
        (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff) =
        Polynomial.C (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
          (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff).leadingCoeff *
          (Polynomial.X - Polynomial.C r₀) ^
            (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
              (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff).natDegree ∧
      P = Polynomial.C P.leadingCoeff * (Polynomial.X - Polynomial.C r₀) ^ P.natDegree +
        Polynomial.C r₀ ∧
      (P.Monic → P = (Polynomial.X - Polynomial.C r₀) ^ P.natDegree + Polynomial.C r₀)) ∧
    (∃ e : ℂ ≃ᵃ[ℂ] ℂ, conjPoly e P = Polynomial.X ^ P.natDegree) := by
  obtain ⟨hm, hQm_deg, _, _⟩ := lemma_2_1_bivariate hPQ hdeg hnondeg
  have h21 := eq_two_one (by omega : 1 ≤ P.natDegree) (mem_commPairSet_iff.mp hPQ).2.2 hm
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  have hP_lc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have heq : Polynomial.C (1 : ℂ) *
      (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
        (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff) ^ P.natDegree =
      Polynomial.C (P.leadingCoeff ^ ((MvPolynomial.finSuccEquiv' ℂ 0 Q).natDegree - 1)) *
        (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
          (MvPolynomial.finSuccEquiv' ℂ 0 Q).leadingCoeff).comp P := by
    rw [Polynomial.C_1, one_mul]
    exact h21
  obtain ⟨r₀, hQm_eq, hP_eq⟩ := eq_unique_root_and_pow_of_pow_eq_C_mul_comp hQm_deg hdeg
    one_ne_zero (pow_ne_zero _ hP_lc) heq
  refine ⟨⟨r₀, hQm_eq, hP_eq, fun hmonic ↦ ?_⟩,
    exists_conjPoly_X_pow_of_eq_C_mul_X_sub_pow_add hdeg hP_eq⟩
  rw [hmonic.leadingCoeff, Polynomial.C_1, one_mul] at hP_eq
  exact hP_eq

/-! ### Two-Variable Classification (Theorem 1.2 for ν = 2) -/

/-- Theorem 1.2 for $\nu = 2$: if $(P, Q) \in \mathscr{S}_2$ with $\deg P > 1$ and
$Q \notin \mathbb{C}[x_i]$ for all $i$, then $(P, Q)$ is simultaneously affinely conjugate to a
monomial pair $(x^n, c x^\alpha)$ with $\alpha \neq 0$ and $c^{n - 1} = 1$. -/
theorem main_theorem_two {P : Polynomial ℂ} {Q : MvPolynomial (Fin 2) ℂ}
    (hPQ : (P, Q) ∈ commPairSet 2) (hdeg : 1 < P.natDegree) (hnondeg : NotUnivariate Q) :
    ∃ (e : ℂ ≃ᵃ[ℂ] ℂ) (c : ℂ) (α : Fin 2 →₀ ℕ),
      α ≠ 0 ∧ c ^ (P.natDegree - 1) = 1 ∧
      conjPoly e P = Polynomial.X ^ P.natDegree ∧
      conjMvPoly e Q = MvPolynomial.C c * MvPolynomial.monomial α 1 := by
  obtain ⟨_, e, he⟩ := lemma_2_2_repaired hPQ hdeg hnondeg
  have hconj : (conjPoly e P, conjMvPoly e Q) ∈ commPairSet 2 :=
    (mem_commPairSet_conj_iff e P Q).mpr hPQ
  rw [he, mem_commPairSet_iff, polyCommEq_def] at hconj
  rcases hconj with ⟨_, hQ'_deg, hcomm⟩
  simp only [map_pow, Polynomial.aeval_X] at hcomm
  obtain ⟨c, α, hα, hc, hQ'⟩ := eq_C_mul_monomial_of_bind_pow_eq_pow hdeg hQ'_deg hcomm.symm
  exact ⟨e, c, α, hα, hc, he, hQ'⟩

end Papers.arxiv_2412_10465

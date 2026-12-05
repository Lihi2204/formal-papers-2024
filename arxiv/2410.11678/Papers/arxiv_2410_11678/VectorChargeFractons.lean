module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v1), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11678.ConformalKillingPolys

/-!
# Vector-Charge Fractonic Tensor Gauge Theories (`Table 1` Models 3–4 & Section 3.2)

This module formalizes the rank-2 vector-charge fracton models of `Table 1` (Models 3–4) and
Section 3.2 (`eqs. (25)–(28)`) of Erica Bertolini and Hyungrok Kim, *"Strings as Hyper-Fractons"*
(`arXiv:2410.11678v1`), building on `ConformalKillingPolys` and proved under standard Lean axioms:

1. **Conformal Killing polynomial rigidity (`eq. (27)`, $l \ge 3$)**:
   `conformalKilling_poly_eq_zero_of_ge_three` proves that all degree-$l \ge 3$ conformal Killing
   polynomials vanish in spatial dimension $d \ge 3$.
2. **Symmetric traceless 2-tensor with vector charge (`Section 3.2`, `eqs. (25)–(28)` & `Table 1`,
   Model 4)**:
   `tracelessSym2VectorChargeOp` ($\partial_i E^{ij} = \rho^j$, $E^{ij} = E^{\langle ij\rangle}$),
   conservation of the four moments $Q^{(0)j}, Q^{(1)}, Q^{(1')ij}, Q^{(2)i}$
   (`tracelessSym2_vectorCharge_conserved`), and a smooth compactly supported counterexample to the
   printed `+` sign in `Table 1` Row 4 (`table1_tracelessVector_plus_sign_counterexample`).
3. **Pretko symmetric 2-tensor with vector charge without trace constraint (`Table 1`, Model 3)**:
   `sym2VectorChargeOp`, `sym2_annihilates_of_killing`, conservation of vector charge and angular
   momentum (`sym2_vectorCharge_conserved`), and Killing polynomial rigidity for $l \ge 2$
   (`killing_poly_eq_zero_of_ge_two`).

## Source correspondence

* Section 1, `Table 1` (`forme-frattoniche2.tex`, lines 41–67): Pretko rank-2 vector-charge
  theories without and with trace constraint.
* Section 3.2 (`forme-frattoniche2.tex`, lines 266–298): `eqs. (25)–(28)`.

## Formalization Notes

* In `Table 1`, Row 4 (`forme-frattoniche2.tex`, line 61), the degree-2 conserved vector moment of
  the traceless vector-charge theory is printed with a `+` sign as
  $(\vec{x} \cdot \vec{\rho})\vec{x} + \frac{1}{2} x^2 \vec{\rho}$, whereas Section 3.2 `eq. (28d)`
  (line 295) has the relative `-` sign $|x|^2 \rho^i - 2(\rho \cdot x) x^i$
  ($= -2[(\vec{x} \cdot \vec{\rho}) x^i - \frac{1}{2}|x|^2 \rho^i]$). Here
  `table1_tracelessVector_plus_sign_counterexample` constructs a smooth compactly supported
  traceless symmetric field $E$ in every dimension $d \ge 2$ for which the `+`-sign integral is
  nonzero, while `tracelessSym2_vectorCharge_conserved` proves conservation of `eq. (28d)`. See
  `README.md#formalization-notes`.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. Conformal Killing polynomial rigidity (`eq. (27)`, $l \ge 3$) -/

/-- **Conformal Killing polynomial rigidity (`eq. (27)`)**: in $d \ge 3$ spatial dimensions, if
a $d$-tuple of homogeneous polynomials $M_0, \dots, M_{d-1}$ of degree $l \ge 3$ satisfies the
conformal Killing system $\partial_i M_j + \partial_j M_i = \frac{2}{d}\delta_{ij} \sum_k
\partial_k M_k$, then $M_j = 0$ for all $j$. -/
theorem conformalKilling_poly_eq_zero_of_ge_three {d l : ℕ} (hd : 3 ≤ d) (hl : 3 ≤ l)
    (M : Fin d → MvPolynomial (Fin d) ℝ)
    (hM_hom : ∀ j : Fin d, (M j).IsHomogeneous l)
    (hCK : ∀ i j : Fin d,
      (d : ℝ) • (MvPolynomial.pderiv i (M j) + MvPolynomial.pderiv j (M i)) =
        if i = j then (2 : ℝ) • (∑ k : Fin d, MvPolynomial.pderiv k (M k)) else 0) :
    ∀ j : Fin d, M j = 0 := by
  have hCK' : IsConformalKillingPoly M := isConformalKillingPoly_iff.2 hCK
  let divM : MvPolynomial (Fin d) ℝ := ∑ m : Fin d, MvPolynomial.pderiv m (M m)
  have hdiv2_zero : ∀ i j : Fin d, MvPolynomial.pderiv i (MvPolynomial.pderiv j divM) = 0 :=
    conformalKilling_pderiv_pderiv_div_eq_zero hd hCK'
  have hthird_zero : ∀ a i j k : Fin d,
      MvPolynomial.pderiv a (MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k))) = 0 := by
    intro a i j k
    apply smul_right_injective (MvPolynomial (Fin d) ℝ) (by positivity : (d : ℝ) ≠ 0)
    dsimp only
    have h := congrArg (MvPolynomial.pderiv a) (conformalKilling_hessian hCK' i j k)
    change MvPolynomial.pderiv a
      ((d : ℝ) • MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k))) =
      MvPolynomial.pderiv a
        ((if j = k then MvPolynomial.pderiv i divM else 0) +
          (if i = k then MvPolynomial.pderiv j divM else 0) -
          (if i = j then MvPolynomial.pderiv k divM else 0)) at h
    simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, map_sub, map_add] at h
    have h1 : MvPolynomial.pderiv a (if j = k then MvPolynomial.pderiv i divM else 0) = 0 := by
      split_ifs <;> simp [hdiv2_zero a i]
    have h2 : MvPolynomial.pderiv a (if i = k then MvPolynomial.pderiv j divM else 0) = 0 := by
      split_ifs <;> simp [hdiv2_zero a j]
    have h3 : MvPolynomial.pderiv a (if i = j then MvPolynomial.pderiv k divM else 0) = 0 := by
      split_ifs <;> simp [hdiv2_zero a k]
    rw [h1, h2, h3, add_zero, sub_zero, ← MvPolynomial.smul_eq_C_mul] at h
    rw [smul_zero]
    exact h
  intro k
  have he1 : ∑ j : Fin d, MvPolynomial.X (R := ℝ) j * MvPolynomial.pderiv j (M k) =
      (l : ℝ) • M k := by
    simpa [MvPolynomial.smul_eq_C_mul] using (hM_hom k).sum_X_mul_pderiv
  have hM1 : ∀ j : Fin d, (MvPolynomial.pderiv j (M k)).IsHomogeneous (l - 1) := fun j ↦
    (hM_hom k).pderiv
  have he2 : ∀ j : Fin d,
      ∑ i : Fin d, MvPolynomial.X (R := ℝ) i *
        MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k)) =
        ((l - 1 : ℕ) : ℝ) • MvPolynomial.pderiv j (M k) := fun j ↦ by
    simpa [MvPolynomial.smul_eq_C_mul] using (hM1 j).sum_X_mul_pderiv
  have hM2 : ∀ i j : Fin d,
      (MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k))).IsHomogeneous (l - 2) := fun i j ↦
    by convert (hM1 j).pderiv (i := i) using 2
  have he3 : ∀ i j : Fin d,
      ∑ a : Fin d, MvPolynomial.X (R := ℝ) a *
        MvPolynomial.pderiv a (MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k))) =
        ((l - 2 : ℕ) : ℝ) • MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k)) := fun i j ↦ by
    simpa [MvPolynomial.smul_eq_C_mul] using (hM2 i j).sum_X_mul_pderiv
  have h2zero : ∀ i j : Fin d, MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k)) = 0 := by
    intro i j
    have hl2_pos : 1 ≤ l - 2 := by omega
    have hl2 : ((l - 2 : ℕ) : ℝ) ≠ 0 := by positivity
    apply smul_right_injective (MvPolynomial (Fin d) ℝ) hl2
    dsimp only; rw [← he3 i j, smul_zero]; simp [hthird_zero]
  have h1zero : ∀ j : Fin d, MvPolynomial.pderiv j (M k) = 0 := by
    intro j
    have hl1_pos : 1 ≤ l - 1 := by omega
    have hl1 : ((l - 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply smul_right_injective (MvPolynomial (Fin d) ℝ) hl1
    dsimp only; rw [← he2 j, smul_zero]; simp [h2zero]
  apply smul_right_injective (MvPolynomial (Fin d) ℝ) (by positivity : (l : ℝ) ≠ 0)
  dsimp only; rw [← he1, smul_zero]; simp [h1zero]

/-! ### 2. Section 3.2: Symmetric traceless 2-tensor with vector charge & Table 1 Row 4 erratum -/

/-- Gauss law operator $\rho^j(x) = \partial_i E^{ij}(x)$ for a symmetric traceless rank-2
electric field $E^{ij} = E^{\langle ij\rangle}$ (`eq. (26)`). -/
noncomputable def tracelessSym2VectorChargeOp (d : ℕ) (E : Space d → Tensor d 2)
    (x : Space d) (j : Fin d) : ℝ :=
  ∑ i : Fin d, partialDeriv d i (fun y ↦ E y ![i, j]) x

theorem tracelessSym2VectorChargeOp_def (d : ℕ) (E : Space d → Tensor d 2) :
    tracelessSym2VectorChargeOp d E =
      fun x j ↦ ∑ i : Fin d, partialDeriv d i (fun y ↦ E y ![i, j]) x := by
  unfold tracelessSym2VectorChargeOp; rfl

@[simp]
theorem tracelessSym2VectorChargeOp_apply (d : ℕ) (E : Space d → Tensor d 2)
    (x : Space d) (j : Fin d) :
    tracelessSym2VectorChargeOp d E x j =
      ∑ i : Fin d, partialDeriv d i (fun y ↦ E y ![i, j]) x := by
  unfold tracelessSym2VectorChargeOp; rfl

/-- **Four conserved moments of the traceless symmetric vector-charge theory
(`eqs. (28a)–(28d)`)**: for any compactly supported $C^1$ traceless symmetric 2-tensor field
$E^{ij} = E^{\langle ij\rangle}$ with $\partial_i E^{ij} = \rho^j$:
1. $Q^{(0)j} = \int \rho^j = 0$ (`eq. (28a)`),
2. $Q^{(1)} = \int (x \cdot \rho) = 0$ (`eq. (28b)`),
3. $Q^{(1')ij} = \int (x^i \rho^j - x^j \rho^i) = 0$ (`eq. (28c)`),
4. $Q^{(2)i} = \int (|x|^2 \rho^i - 2 (x \cdot \rho) x^i) = 0$ (`eq. (28d)`). -/
theorem tracelessSym2_vectorCharge_conserved {d : ℕ} (E : Space d → Tensor d 2)
    (hE_traceless : ∀ x : Space d, E x ∈ tracelessSymTensor d 2)
    (hE_smooth : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ E x ![i, j]))
    (hE_supp : ∀ i j : Fin d, HasCompactSupport (fun x ↦ E x ![i, j])) :
    (∀ j : Fin d, (∫ x : Space d, tracelessSym2VectorChargeOp d E x j) = 0) ∧
    ((∫ x : Space d, ∑ j : Fin d, x.ofLp j * tracelessSym2VectorChargeOp d E x j) = 0) ∧
    (∀ i j : Fin d,
      (∫ x : Space d,
        x.ofLp i * tracelessSym2VectorChargeOp d E x j -
          x.ofLp j * tracelessSym2VectorChargeOp d E x i) = 0) ∧
    (∀ i : Fin d,
      (∫ x : Space d,
        (∑ k : Fin d, (x.ofLp k) ^ 2) * tracelessSym2VectorChargeOp d E x i -
          2 * (∑ j : Fin d, x.ofLp j * tracelessSym2VectorChargeOp d E x j) * x.ofLp i) = 0) := by
  have hCK_zero : ∀ (M : Fin d → MvPolynomial (Fin d) ℝ), IsConformalKillingPoly M →
      (∫ x : Space d,
        ∑ k : Fin d, polyToField (M k) x * tracelessSym2VectorChargeOp d E x k) = 0 := by
    intro M hM
    simp_rw [tracelessSym2VectorChargeOp_apply]
    exact integral_sum_polyToField_mul_div_eq_zero E hE_smooth hE_supp M fun x ↦
      (annihilates_tracelessSym2_iff_isConformalKillingPoly M).2 hM (E x) (hE_traceless x)
  refine ⟨fun j₀ ↦ ?_, ?_, fun i₀ j₀ ↦ ?_, fun i₀ ↦ ?_⟩
  · let M : Fin d → MvPolynomial (Fin d) ℝ := fun k ↦ MvPolynomial.C (if k = j₀ then 1 else 0)
    have h0 := hCK_zero M ((isConformalKillingPoly_deg0_iff M).2 ⟨_, fun _ ↦ rfl⟩).2
    rw [← h0]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hsum : (∑ k : Fin d, polyToField (M k) x * tracelessSym2VectorChargeOp d E x k) =
        tracelessSym2VectorChargeOp d E x j₀ := by
      rw [Finset.sum_eq_single j₀
        (fun k _ hkj ↦ by simp [M, polyToField_apply, hkj])
        (fun hm ↦ absurd (Finset.mem_univ j₀) hm)]
      simp [M, polyToField_apply]
    exact hsum.symm
  · let M : Fin d → MvPolynomial (Fin d) ℝ :=
      fun k ↦ (1 : ℝ) • MvPolynomial.X k + ∑ m : Fin d, (0 : ℝ) • MvPolynomial.X m
    have h0 := hCK_zero M (isConformalKillingPoly_of_linear 1 (fun _ _ ↦ 0) (by simp))
    rw [← h0]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact Finset.sum_congr rfl fun k _ ↦ by simp [M, polyToField_apply]
  · let ω : Fin d → Fin d → ℝ := fun k m ↦
      (if k = j₀ ∧ m = i₀ then 1 else 0) - (if k = i₀ ∧ m = j₀ then 1 else 0)
    let M : Fin d → MvPolynomial (Fin d) ℝ :=
      fun k ↦ (0 : ℝ) • MvPolynomial.X k + ∑ m : Fin d, ω k m • MvPolynomial.X m
    have hω_skew : ∀ a b : Fin d, ω a b = -ω b a := fun a b ↦ by
      simp only [ω, and_comm (a := b = j₀), and_comm (a := b = i₀)]
      ring
    have h0 := hCK_zero M (isConformalKillingPoly_of_linear 0 ω hω_skew)
    rw [← h0]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hMk : ∀ k : Fin d,
        polyToField (M k) x =
          (if k = j₀ then x.ofLp i₀ else 0) - (if k = i₀ then x.ofLp j₀ else 0) := by
      intro k
      simp only [M, ω, zero_smul, zero_add, sub_smul, Finset.sum_sub_distrib, polyToField_apply,
        map_sub, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X]
      congr 1
      · by_cases hkj : k = j₀
        · rw [Finset.sum_eq_single i₀
            (fun m _ hmi ↦ by simp [hmi])
            (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
          simp [hkj]
        · simp [hkj]
      · by_cases hki : k = i₀
        · rw [Finset.sum_eq_single j₀
            (fun m _ hmj ↦ by simp [hmj])
            (fun hm ↦ absurd (Finset.mem_univ j₀) hm)]
          simp [hki]
        · simp [hki]
    simp_rw [hMk, sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single j₀
        (fun k _ hkj ↦ by simp [hkj])
        (fun hm ↦ absurd (Finset.mem_univ j₀) hm)]
      simp
    · rw [Finset.sum_eq_single i₀
        (fun k _ hki ↦ by simp [hki])
        (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
      simp
  · let b : Fin d → ℝ := fun m ↦ if m = i₀ then 1 else 0
    let M : Fin d → MvPolynomial (Fin d) ℝ := fun k ↦
      b k • MvPolynomial.normSq (Fin d) ℝ -
        (2 : ℝ) • (MvPolynomial.X k * ∑ m : Fin d, b m • MvPolynomial.X m)
    have h0 := hCK_zero M (isConformalKillingPoly_of_quad b)
    rw [← h0]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hMk : ∀ k : Fin d,
        polyToField (M k) x =
          (if k = i₀ then ∑ r : Fin d, (x.ofLp r) ^ 2 else 0) - 2 * x.ofLp k * x.ofLp i₀ := by
      intro k
      simp only [M, b, polyToField_apply, map_sub, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_normSq, MvPolynomial.eval_X]
      have hlin : (∑ m : Fin d, (if m = i₀ then (1 : ℝ) else 0) * x.ofLp m) = x.ofLp i₀ := by
        rw [Finset.sum_eq_single i₀
          (fun m _ hmi ↦ by simp [hmi])
          (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
        simp
      rw [hlin]
      split_ifs <;> ring
    simp_rw [hMk, sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    · suffices (∑ k : Fin d, (if k = i₀ then ∑ r : Fin d, x.ofLp r ^ 2 else 0) *
          tracelessSym2VectorChargeOp d E x k) =
        (∑ k : Fin d, x.ofLp k ^ 2) * tracelessSym2VectorChargeOp d E x i₀ from this.symm
      rw [Finset.sum_eq_single i₀
        (fun k _ hki ↦ by simp [ite_eq_right_iff.2 (fun h ↦ absurd h hki)])
        (fun hm ↦ absurd (Finset.mem_univ i₀) hm),
        ite_eq_left_iff.2 (fun h ↦ (h rfl).elim)]
    · simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Counterexample to the `+` sign in `Table 1`, Row 4 (`forme-frattoniche2.tex`, line 61)**:
in every spatial dimension $d \ge 2$, there exists a smooth ($C^\infty$) compactly supported
traceless symmetric rank-2 electric field $E : \mathbb{R}^d \to \square^{\vee 2}$ such that the
printed `+`-sign combination $\int [(\vec{x} \cdot \vec{\rho}) x^i + \frac{1}{2}|x|^2 \rho^i]\,dx$
is nonzero (whereas `eq. (28d)` with the relative `-` sign vanishes identically). -/
theorem table1_tracelessVector_plus_sign_counterexample {d : ℕ} (hd : 2 ≤ d) :
    ∃ E : Space d → Tensor d 2,
      (∀ x, E x ∈ tracelessSymTensor d 2) ∧
      (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ E x ![i, j])) ∧
      (∀ i j, HasCompactSupport (fun x ↦ E x ![i, j])) ∧
      ∃ i : Fin d,
        (∫ x : Space d,
          (∑ j : Fin d, x.ofLp j * tracelessSym2VectorChargeOp d E x j) * x.ofLp i +
            (1 / 2 : ℝ) * (∑ k : Fin d, (x.ofLp k) ^ 2) *
              tracelessSym2VectorChargeOp d E x i) ≠ 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, hd⟩
  have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by change (1 : ℕ) ≠ 0; decide)
  let T₀ : Tensor d 2 := fun idx ↦
    (if ∀ r : Fin 2, idx r = i₀ then 1 else 0) -
      (if ∀ r : Fin 2, idx r = i₁ then 1 else 0)
  have hT₀_mem : T₀ ∈ tracelessSymTensor d 2 := by
    rw [mem_tracelessSymTensor_add_two_iff]
    refine ⟨fun σ idx ↦ ?_, ?_⟩
    · dsimp only [T₀, Function.comp_apply]
      have heq : ∀ a : Fin d, (∀ r : Fin 2, idx (σ r) = a) ↔ (∀ r : Fin 2, idx r = a) :=
        fun a ↦ ⟨fun h r ↦ by simpa using h (σ.symm r), fun h r ↦ h (σ r)⟩
      simp [heq]
    · ext idx'
      have hidx' : idx' = Fin.elim0 := Subsingleton.elim _ _
      subst hidx'
      simp only [traceContract_apply, Pi.zero_apply]
      have hdiag : ∀ a : Fin d,
          T₀ (Fin.cons a (Fin.cons a Fin.elim0)) =
            (if a = i₀ then 1 else 0) - (if a = i₁ then 1 else 0) := by
        intro a
        dsimp only [T₀]
        have ha : ∀ b : Fin d,
            (∀ r : Fin 2, (Fin.cons a (Fin.cons a Fin.elim0) : Fin 2 → Fin d) r = b) ↔ a = b :=
          fun b ↦ ⟨fun h ↦ h 0, fun h r ↦ by subst h; fin_cases r <;> rfl⟩
        simp [ha]
      simp_rw [hdiag]
      rw [Finset.sum_sub_distrib]
      simp
  let ψ : ContDiffBump (0 : Space d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : Space d → ℝ := fun x ↦ x.ofLp i₀ * ψ x
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i₀).contDiff.of_le le_top).mul ψ.contDiff
  have hφ_supp : HasCompactSupport φ := ψ.hasCompactSupport.mul_left
  let E : Space d → Tensor d 2 := fun x ↦ φ x • T₀
  have hE_tr : ∀ x : Space d, E x ∈ tracelessSymTensor d 2 :=
    fun x ↦ Submodule.smul_mem _ (φ x) hT₀_mem
  have hE_cd : ∀ i j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ E x ![i, j]) :=
    fun i j ↦ hφ_cd.mul contDiff_const
  have hE_supp : ∀ i j : Fin d, HasCompactSupport (fun x ↦ E x ![i, j]) :=
    fun i j ↦ hφ_supp.mul_right
  refine ⟨E, hE_tr, hE_cd, hE_supp, i₀, ?_⟩
  have hE_cd1 : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ E x ![i, j]) := fun i j ↦
    (hE_cd i j).of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  let Mplus : Fin d → MvPolynomial (Fin d) ℝ := fun j ↦
    MvPolynomial.X j * MvPolynomial.X i₀ +
      ((1 / 2 : ℝ) * if j = i₀ then 1 else 0) • MvPolynomial.normSq (Fin d) ℝ
  have hrew :
      (∫ x : Space d,
        (∑ j : Fin d, x.ofLp j * tracelessSym2VectorChargeOp d E x j) * x.ofLp i₀ +
          (1 / 2 : ℝ) * (∑ k : Fin d, (x.ofLp k) ^ 2) *
            tracelessSym2VectorChargeOp d E x i₀) =
      ∫ x : Space d,
        ∑ j : Fin d, polyToField (Mplus j) x *
          ∑ i : Fin d, partialDeriv d i (fun y ↦ E y ![i, j]) x := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp_rw [← tracelessSym2VectorChargeOp_apply]
    have hMj : ∀ j : Fin d,
        polyToField (Mplus j) x * tracelessSym2VectorChargeOp d E x j =
          (x.ofLp j * tracelessSym2VectorChargeOp d E x j) * x.ofLp i₀ +
            if j = i₀ then
              (1 / 2 : ℝ) * (∑ k : Fin d, (x.ofLp k) ^ 2) *
                tracelessSym2VectorChargeOp d E x i₀
            else 0 := by
      intro j
      simp only [Mplus, polyToField_apply, map_add, map_mul, MvPolynomial.smul_eq_C_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_normSq]
      split_ifs with hji
      · subst hji; ring
      · ring
    simp_rw [hMj]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    symm
    rw [Finset.sum_eq_single i₀
      (fun j _ hji ↦ by simp [hji])
      (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
    simp
  rw [hrew, integral_sum_polyToField_mul_div E hE_cd1 hE_supp Mplus]
  have hT₀_val : ∀ i j : Fin d,
      T₀ ![i, j] =
        (if i = i₀ ∧ j = i₀ then 1 else 0) - (if i = i₁ ∧ j = i₁ then 1 else 0) := by
    intro i j
    dsimp only [T₀]
    have hp : ∀ a : Fin d, (∀ r : Fin 2, (![i, j] : Fin 2 → Fin d) r = a) ↔ i = a ∧ j = a :=
      fun a ↦ ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨hi, hj⟩ r ↦ by fin_cases r <;> assumption⟩
    simp [hp]
  have hcontr : ∀ x : Space d,
      polyToField (∑ i : Fin d, ∑ j : Fin d, E x ![i, j] • MvPolynomial.pderiv i (Mplus j)) x =
        2 * ((x.ofLp i₀) ^ 2 * ψ x) := by
    intro x
    have hsum :
        (∑ i : Fin d, ∑ j : Fin d, E x ![i, j] • MvPolynomial.pderiv i (Mplus j)) =
          φ x • (MvPolynomial.pderiv i₀ (Mplus i₀) - MvPolynomial.pderiv i₁ (Mplus i₁)) := by
      dsimp only [E, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_smul, ← Finset.smul_sum]
      congr 1
      simp_rw [hT₀_val, sub_smul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single i₀
          (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
          (fun hm ↦ absurd (Finset.mem_univ i₀) hm),
          Finset.sum_eq_single i₀
            (fun j _ hj ↦ by simp [hj])
            (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
        simp
      · rw [Finset.sum_eq_single i₁
          (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
          (fun hm ↦ absurd (Finset.mem_univ i₁) hm),
          Finset.sum_eq_single i₁
            (fun j _ hj ↦ by simp [hj])
            (fun hm ↦ absurd (Finset.mem_univ i₁) hm)]
        simp
    rw [hsum]
    have hp0 : MvPolynomial.pderiv i₀ (Mplus i₀) = (3 : ℝ) • MvPolynomial.X i₀ := by
      dsimp only [Mplus]
      rw [ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), mul_one, map_add, MvPolynomial.pderiv_mul,
        Derivation.map_smul, MvPolynomial.pderiv_normSq, MvPolynomial.pderiv_X, Pi.single_eq_same]
      simp only [MvPolynomial.smul_eq_C_mul, map_ofNat]
      have hhalf : MvPolynomial.C (σ := Fin d) (1 / 2 : ℝ) * 2 = 1 := by
        calc MvPolynomial.C (σ := Fin d) (1 / 2 : ℝ) * 2
            = MvPolynomial.C (σ := Fin d) (1 / 2 : ℝ) * MvPolynomial.C 2 := by
                simp only [map_ofNat]
          _ = MvPolynomial.C ((1 / 2 : ℝ) * 2) := by rw [← MvPolynomial.C_mul]
          _ = 1 := by norm_num
      linear_combination MvPolynomial.X (R := ℝ) i₀ * hhalf
    have hp1 : MvPolynomial.pderiv i₁ (Mplus i₁) = MvPolynomial.X i₀ := by
      dsimp only [Mplus]
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h h10), mul_zero, zero_smul, add_zero,
        MvPolynomial.pderiv_mul]
      simp [MvPolynomial.pderiv_X, h10.symm]
    rw [hp0, hp1]
    simp only [polyToField_apply, MvPolynomial.smul_eq_C_mul, map_sub, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, φ]
    ring
  simp_rw [hcontr]
  rw [MeasureTheory.integral_const_mul]
  let g : Space d → ℝ := fun x ↦ (x.ofLp i₀) ^ 2 * ψ x
  have hg_nonneg : 0 ≤ g := fun x ↦ mul_nonneg (sq_nonneg _) ψ.nonneg
  have hg_cont : Continuous g :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.pow 2).mul ψ.continuous
  have hg_int : MeasureTheory.Integrable g :=
    hg_cont.integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left
  let x₁ : Space d := (2⁻¹ : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)
  have hx₁_supp : x₁ ∈ Function.support g := by
    rw [Function.mem_support]
    dsimp only [g, x₁]
    have hψ1 : ψ ((2⁻¹ : ℝ) • EuclideanSpace.single i₀ (1 : ℝ)) = 1 := by
      refine ψ.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, EuclideanSpace.single,
        PiLp.norm_single]
      norm_num
    rw [hψ1]
    simp [EuclideanSpace.single]
  have hmeas_pos : 0 < MeasureTheory.volume (Function.support g) :=
    hg_cont.isOpen_support.measure_pos MeasureTheory.volume ⟨x₁, hx₁_supp⟩
  have hint_pos : 0 < ∫ x : Space d, g x :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg hg_nonneg hg_int).2 hmeas_pos
  have hint_pos' : 0 < ∫ a : Space d, a.ofLp i₀ ^ 2 * ψ a := hint_pos
  exact neg_ne_zero.2 (mul_pos two_pos hint_pos').ne'

/-! ### 3. Pretko vector-charge model without trace constraint (`Table 1`, Model 3) -/

/-- Gauss law operator $\rho^j(x) = \partial_i E^{ij}(x)$ for the Pretko symmetric rank-2 vector
charge theory without trace constraint (`Table 1`, Model 3). -/
noncomputable def sym2VectorChargeOp (d : ℕ) (E : Space d → Tensor d 2)
    (x : Space d) (j : Fin d) : ℝ :=
  ∑ i : Fin d, partialDeriv d i (fun y ↦ E y ![i, j]) x

theorem sym2VectorChargeOp_def (d : ℕ) (E : Space d → Tensor d 2) :
    sym2VectorChargeOp d E =
      fun x j ↦ ∑ i : Fin d, partialDeriv d i (fun y ↦ E y ![i, j]) x := by
  unfold sym2VectorChargeOp; rfl

@[simp]
theorem sym2VectorChargeOp_apply (d : ℕ) (E : Space d → Tensor d 2)
    (x : Space d) (j : Fin d) :
    sym2VectorChargeOp d E x j =
      ∑ i : Fin d, partialDeriv d i (fun y ↦ E y ![i, j]) x := by
  unfold sym2VectorChargeOp; rfl

/-- Contraction of any symmetric 2-tensor `T ∈ symTensor d 2` with the partial derivatives of a
Killing polynomial tuple `M` vanishes identically. -/
lemma sym2_annihilates_of_killing {d : ℕ} {T : Tensor d 2} (hT : T ∈ symTensor d 2)
    {M : Fin d → MvPolynomial (Fin d) ℝ}
    (hK : ∀ i j : Fin d, MvPolynomial.pderiv i (M j) + MvPolynomial.pderiv j (M i) = 0) :
    (∑ i : Fin d, ∑ j : Fin d, T ![i, j] • MvPolynomial.pderiv i (M j)) = 0 := by
  let S := ∑ i : Fin d, ∑ j : Fin d, T ![i, j] • MvPolynomial.pderiv i (M j)
  change S = 0
  apply smul_right_injective (MvPolynomial (Fin d) ℝ) (by norm_num : (2 : ℝ) ≠ 0)
  dsimp only
  rw [smul_zero, two_smul]
  have hswap : S = ∑ i : Fin d, ∑ j : Fin d, T ![i, j] • MvPolynomial.pderiv j (M i) := by
    dsimp only [S]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [sym2_sym hT j i]
  nth_rw 2 [hswap]
  dsimp only [S]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [← smul_add, hK i j, smul_zero]

/-- **Pretko rank-2 vector charge theory without trace constraint (`Table 1`, Model 3)**:
for any compactly supported $C^1$ symmetric rank-2 electric field $E^{ij} = E^{(ij)}$ with
$\partial_i E^{ij} = \rho^j$, both the total vector charge $\int \rho^j = 0$ and the angular
momentum moment $\int (x^i \rho^j - x^j \rho^i) = 0$ are conserved. -/
theorem sym2_vectorCharge_conserved {d : ℕ} (E : Space d → Tensor d 2)
    (hE_sym : ∀ x : Space d, E x ∈ symTensor d 2)
    (hE_smooth : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ E x ![i, j]))
    (hE_supp : ∀ i j : Fin d, HasCompactSupport (fun x ↦ E x ![i, j])) :
    (∀ j : Fin d, (∫ x : Space d, sym2VectorChargeOp d E x j) = 0) ∧
    (∀ i j : Fin d,
      (∫ x : Space d,
        x.ofLp i * sym2VectorChargeOp d E x j -
          x.ofLp j * sym2VectorChargeOp d E x i) = 0) := by
  have hK_zero : ∀ (M : Fin d → MvPolynomial (Fin d) ℝ),
      (∀ a b : Fin d, MvPolynomial.pderiv a (M b) + MvPolynomial.pderiv b (M a) = 0) →
      (∫ x : Space d, ∑ k : Fin d, polyToField (M k) x * sym2VectorChargeOp d E x k) = 0 := by
    intro M hK
    simp_rw [sym2VectorChargeOp_apply]
    exact integral_sum_polyToField_mul_div_eq_zero E hE_smooth hE_supp M fun x ↦
      sym2_annihilates_of_killing (hE_sym x) hK
  refine ⟨fun j₀ ↦ ?_, fun i₀ j₀ ↦ ?_⟩
  · let M : Fin d → MvPolynomial (Fin d) ℝ := fun k ↦ MvPolynomial.C (if k = j₀ then 1 else 0)
    have h0 := hK_zero M fun a b ↦ by
      dsimp only [M]
      simp only [MvPolynomial.pderiv_C, add_zero]
    rw [← h0]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hsum : (∑ k : Fin d, polyToField (M k) x * sym2VectorChargeOp d E x k) =
        sym2VectorChargeOp d E x j₀ := by
      rw [Finset.sum_eq_single j₀
        (fun k _ hkj ↦ by simp [M, polyToField_apply, hkj])
        (fun hm ↦ absurd (Finset.mem_univ j₀) hm)]
      simp [M, polyToField_apply]
    exact hsum.symm
  · let M : Fin d → MvPolynomial (Fin d) ℝ := fun k ↦
      (if k = j₀ then MvPolynomial.X i₀ else 0) - (if k = i₀ then MvPolynomial.X j₀ else 0)
    have hp : ∀ a k : Fin d,
        MvPolynomial.pderiv a (M k) =
          MvPolynomial.C ((if k = j₀ ∧ i₀ = a then 1 else 0) -
            (if k = i₀ ∧ j₀ = a then 1 else 0)) := by
      intro a k
      dsimp only [M]
      rw [map_sub]
      have h1 : MvPolynomial.pderiv a (if k = j₀ then MvPolynomial.X (R := ℝ) i₀ else 0) =
          MvPolynomial.C (if k = j₀ ∧ i₀ = a then 1 else 0) := by
        by_cases hkj : k = j₀
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd hkj h), MvPolynomial.pderiv_X, Pi.single_apply]
          by_cases hia : i₀ = a
          · simp [hkj, hia]
          · simp [hkj, hia]
        · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hkj), map_zero]
          simp [hkj]
      have h2 : MvPolynomial.pderiv a (if k = i₀ then MvPolynomial.X (R := ℝ) j₀ else 0) =
          MvPolynomial.C (if k = i₀ ∧ j₀ = a then 1 else 0) := by
        by_cases hki : k = i₀
        · rw [ite_eq_left_iff.2 (fun h ↦ absurd hki h), MvPolynomial.pderiv_X, Pi.single_apply]
          by_cases hja : j₀ = a
          · simp [hki, hja]
          · simp [hki, hja]
        · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hki), map_zero]
          simp [hki]
      rw [h1, h2, ← map_sub]
    have h0 := hK_zero M fun a b ↦ by
      rw [hp a b, hp b a, ← map_add]
      have hscalar : ((if b = j₀ ∧ i₀ = a then (1 : ℝ) else 0) -
          (if b = i₀ ∧ j₀ = a then 1 else 0)) +
          ((if a = j₀ ∧ i₀ = b then 1 else 0) - (if a = i₀ ∧ j₀ = b then 1 else 0)) = 0 := by
        have h1 : (if b = j₀ ∧ i₀ = a then (1 : ℝ) else 0) =
            if a = i₀ ∧ b = j₀ then 1 else 0 := by
          simp only [and_comm (a := b = j₀), eq_comm (a := i₀)]
        have h2 : (if b = i₀ ∧ j₀ = a then (1 : ℝ) else 0) =
            if a = j₀ ∧ b = i₀ then 1 else 0 := by
          simp only [and_comm (a := b = i₀), eq_comm (a := j₀)]
        have h3 : (if a = j₀ ∧ i₀ = b then (1 : ℝ) else 0) =
            if a = j₀ ∧ b = i₀ then 1 else 0 := by
          simp only [eq_comm (a := i₀)]
        have h4 : (if a = i₀ ∧ j₀ = b then (1 : ℝ) else 0) =
            if a = i₀ ∧ b = j₀ then 1 else 0 := by
          simp only [eq_comm (a := j₀)]
        rw [h1, h2, h3, h4]
        ring
      rw [hscalar, MvPolynomial.C_0]
    rw [← h0]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hMk : ∀ k : Fin d,
        polyToField (M k) x =
          (if k = j₀ then x.ofLp i₀ else 0) - (if k = i₀ then x.ofLp j₀ else 0) := by
      intro k
      dsimp only [M]
      rw [polyToField_apply, map_sub]
      congr 1
      · by_cases hkj : k = j₀ <;> simp [hkj]
      · by_cases hki : k = i₀ <;> simp [hki]
    simp_rw [hMk, sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single j₀
        (fun k _ hkj ↦ by simp [hkj])
        (fun hm ↦ absurd (Finset.mem_univ j₀) hm)]
      simp
    · rw [Finset.sum_eq_single i₀
        (fun k _ hki ↦ by simp [hki])
        (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
      simp

/-- **Killing polynomial rigidity ($l \ge 2$)**: if a $d$-tuple of homogeneous polynomials $M$ of
degree $l \ge 2$ satisfies the Killing equation $\partial_i M_j + \partial_j M_i = 0$ for all
$i, j$, then $M_j = 0$ for all $j$. -/
theorem killing_poly_eq_zero_of_ge_two {d l : ℕ} (hl : 2 ≤ l)
    (M : Fin d → MvPolynomial (Fin d) ℝ)
    (hM_hom : ∀ j : Fin d, (M j).IsHomogeneous l)
    (hK : ∀ i j : Fin d, MvPolynomial.pderiv i (M j) + MvPolynomial.pderiv j (M i) = 0) :
    ∀ j : Fin d, M j = 0 := by
  have h2zero : ∀ a i j : Fin d, MvPolynomial.pderiv a (MvPolynomial.pderiv i (M j)) = 0 := by
    intro a i j
    apply smul_right_injective (MvPolynomial (Fin d) ℝ) (by norm_num : (2 : ℝ) ≠ 0)
    dsimp only
    rw [smul_zero, two_smul ℝ]
    have h1 := congrArg (MvPolynomial.pderiv a) (hK i j)
    have h2 := congrArg (MvPolynomial.pderiv i) (hK a j)
    have h3 := congrArg (MvPolynomial.pderiv j) (hK a i)
    simp only [map_add, map_zero] at h1 h2 h3
    rw [MvPolynomial.pderiv_comm i a (M j)] at h2
    rw [MvPolynomial.pderiv_comm j a (M i), MvPolynomial.pderiv_comm j i (M a)] at h3
    linear_combination h1 + h2 - h3
  intro j
  have he1 : ∑ i : Fin d, MvPolynomial.X (R := ℝ) i * MvPolynomial.pderiv i (M j) =
      (l : ℝ) • M j := by
    simpa [MvPolynomial.smul_eq_C_mul] using (hM_hom j).sum_X_mul_pderiv
  have hM1 : ∀ i : Fin d, (MvPolynomial.pderiv i (M j)).IsHomogeneous (l - 1) := fun i ↦
    (hM_hom j).pderiv
  have h1zero : ∀ i : Fin d, MvPolynomial.pderiv i (M j) = 0 := by
    intro i
    have hl1_pos : 1 ≤ l - 1 := by omega
    have hl1 : ((l - 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply smul_right_injective (MvPolynomial (Fin d) ℝ) hl1
    dsimp only
    have he2 : ∑ a : Fin d, MvPolynomial.X (R := ℝ) a *
        MvPolynomial.pderiv a (MvPolynomial.pderiv i (M j)) =
        ((l - 1 : ℕ) : ℝ) • MvPolynomial.pderiv i (M j) := by
      simpa [MvPolynomial.smul_eq_C_mul] using (hM1 i).sum_X_mul_pderiv
    rw [← he2, smul_zero]; simp [h2zero]
  apply smul_right_injective (MvPolynomial (Fin d) ℝ) (by positivity : (l : ℝ) ≠ 0)
  dsimp only; rw [← he1, smul_zero]; simp [h1zero]

end Papers.arxiv_2410_11678

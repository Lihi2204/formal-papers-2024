module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v3), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11678.SubrepKernels

/-!
# Scalar-Charge Fractonic Tensor Gauge Theories (Table 1 Models 1–2, Section 3.1 & Appendix A)

This module formalizes the scalar-charge fracton models of `Table 1` (Models 1–2), Section 3.1
(`eqs. (21)–(28)`), and the exact polynomial cokernel converse to Appendix A (`eq. (77)`) of Erica
Bertolini and Hyungrok Kim, *"Strings as Hyper-Fractons"* (`arXiv:2410.11678v3`), proved under
standard Lean axioms:

1. **Totally traceless totally symmetric rank-$k$ scalar-charge theory (`Section 3.1`,
   `eqs. (21)–(28)`)**:
   `tracelessSymScalarChargeOp` ($\partial_{i_1} \dots \partial_{i_k} E^{i_1 \dots i_k} = \rho$ with
   $E \in \square^{\vee k}$), conservation of radial-harmonic moments
   $Q^{(l-2n, n)} = \int |x|^{2n} H(x) \rho(x)\,dx$ for $2n \le l$ and $l < k + n$
   (`tracelessSymScalarCharge_conserved_moment`), degree bound $l \le 2k - 2$
   (`tracelessSymScalarCharge_degree_bound`), Maxwell ($k = 1$, `maxwell_scalarCharge_conserved`),
   and Pretko traceless rank-2 scalar-charge theory ($k = 2$,
   `tracelessSym2_scalarCharge_conserved`, `Table 1` Model 2).
2. **Pretko rank-2 scalar-charge theory without trace constraint (`Table 1`, Model 1)**:
   `sym2ScalarChargeOp` ($\partial_i \partial_j E^{ij} = \rho$ with $E^{ij} = E^{(ij)}$) and
   monopole/dipole conservation (`sym2_scalarCharge_conserved`).
3. **Exact polynomial cokernel characterizations (`eq. (26)` & Appendix A `eq. (77)`)**:
   `polyharmonic_traceless_poly_mem_iff` (exact `↔` converse to Appendix A for
   $\Delta^m \partial_{\langle i_1}\dots\partial_{i_{k_0}\rangle}$),
   `tracelessSymScalarCharge_poly_mem_iff` (`eq. (26)` cokernel decomposition), and
   `tracelessSymScalarCharge_poly_eq_zero_of_gt` (cokernel vanishing for $l > 2k - 2$, $d \ge 2$).
4. **Intrinsic `GaussKernel` realizations and `IsFractonic` classification**:
   `tracelessSymScalarKernel`, `gaussLawOp_tracelessSymScalarKernel_eq`,
   `isFractonic_tracelessSymScalarKernel` ($d \ge 2, k \ge 2$), together with `sym2ScalarKernel`,
   `gaussLawOp_sym2ScalarKernel_eq`, and `isFractonic_sym2ScalarKernel` ($d \ge 1$).

## Source correspondence

* Section 1, `Table 1` (`forme-frattoniche2.tex`, lines 46–67): Pretko rank-2 scalar-charge
  theories without and with trace constraint.
* Section 3.1 (`forme-frattoniche2.tex`, lines 217–265): `eqs. (21)–(28)`.
* Appendix A (`forme-frattoniche2.tex`, lines 488–554): exact vanishing criterion `eq. (77)`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. Section 3.1: Totally traceless totally symmetric rank-$k$ tensor theory -/

/-- Gauss law operator $\rho(x) = \partial_{i_1} \dots \partial_{i_k} E^{i_1 \dots i_k}(x)$ for a
totally traceless symmetric rank-$k$ electric field (`eq. (21)`). -/
noncomputable def tracelessSymScalarChargeOp (d k : ℕ) (E : Space d → Tensor d k)
    (x : Space d) : ℝ :=
  ∑ idx : Fin k → Fin d, iteratedPartial d idx (fun y ↦ E y idx) x

theorem tracelessSymScalarChargeOp_def (d k : ℕ) (E : Space d → Tensor d k) :
    tracelessSymScalarChargeOp d k E =
      fun x ↦ ∑ idx : Fin k → Fin d, iteratedPartial d idx (fun y ↦ E y idx) x := by
  unfold tracelessSymScalarChargeOp; rfl

@[simp]
theorem tracelessSymScalarChargeOp_apply (d k : ℕ) (E : Space d → Tensor d k)
    (x : Space d) :
    tracelessSymScalarChargeOp d k E x =
      ∑ idx : Fin k → Fin d, iteratedPartial d idx (fun y ↦ E y idx) x := by
  unfold tracelessSymScalarChargeOp; rfl

/-- **Conserved moments of the traceless symmetric rank-$k$ theory (`eq. (27)`)**:
for any $n, l \in \mathbb{N}$ with $2n \le l$ and $l < k + n$ (i.e. $l - k + 1 \le n \le
\lfloor l/2 \rfloor$), and any harmonic homogeneous polynomial $H \in \mathcal{H}_{l - 2n}
(\mathbb{R}^d)$, the multipole moment
$$Q^{(l-2n, n)}_H = \int_{\mathbb{R}^d} |x|^{2n} H(x) \, \rho(x) \, dx$$
vanishes identically on compactly supported smooth traceless symmetric fields $E$. -/
theorem tracelessSymScalarCharge_conserved_moment {d k l n : ℕ}
    (hnl : 2 * n ≤ l) (hlkn : l < k + n)
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * n))
    (E : Space d → Tensor d k)
    (hE_traceless : ∀ x : Space d, E x ∈ tracelessSymTensor d k)
    (hE_smooth : ∀ idx : Fin k → Fin d, ContDiff ℝ k (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin k → Fin d, HasCompactSupport (fun x ↦ E x idx)) :
    (∫ x : Space d,
      polyToField (MvPolynomial.normSq (Fin d) ℝ ^ n * H) x *
        tracelessSymScalarChargeOp d k E x) = 0 := by
  let M : Space d → ℝ := polyToField (MvPolynomial.normSq (Fin d) ℝ ^ n * H)
  have hM_cd : ContDiff ℝ ⊤ M := contDiff_polyToField _
  simp only [tracelessSymScalarChargeOp_apply, Finset.mul_sum]
  have hint_idx : ∀ idx : Fin k → Fin d,
      MeasureTheory.Integrable
        (fun x : Space d ↦ M x * iteratedPartial d idx (fun y ↦ E y idx) x) := by
    intro idx
    have hcont := (contDiff_iteratedPartial (r := 0) idx (by simpa using hE_smooth idx)).continuous
    have hsupp := hasCompactSupport_iteratedPartial idx (hE_supp idx)
    exact (hM_cd.continuous.mul hcont).integrable_of_hasCompactSupport hsupp.mul_left
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun idx _ ↦ hint_idx idx]
  have hibp : ∀ idx : Fin k → Fin d,
      (∫ x : Space d, M x * iteratedPartial d idx (fun y ↦ E y idx) x) =
        (-1 : ℝ) ^ k * ∫ x : Space d, iteratedPartial d idx M x * E x idx := fun idx ↦
    integral_mul_iteratedPartial_eq idx (hM_cd.of_le le_top) (hE_smooth idx) (hE_supp idx)
  simp_rw [hibp, ← Finset.mul_sum]
  have hint_prod : ∀ idx : Fin k → Fin d,
      MeasureTheory.Integrable (fun x : Space d ↦ iteratedPartial d idx M x * E x idx) := by
    intro idx
    have hcont :=
      (contDiff_iteratedPartial (r := 0) idx (by simpa using hM_cd.of_le le_top)).continuous
    exact (hcont.mul (hE_smooth idx).continuous).integrable_of_hasCompactSupport
      (hE_supp idx).mul_left
  rw [← MeasureTheory.integral_finsetSum (s := Finset.univ) fun idx _ ↦ hint_prod idx]
  have hpointwise : ∀ x : Space d,
      (∑ idx : Fin k → Fin d, iteratedPartial d idx M x * E x idx) = 0 := by
    intro x
    have hvan := traceless_deriv_normSq_pow_mul_eq_zero (hE_traceless x) hH
      (show (l - 2 * n) + n < k by omega)
    have heval := congrArg (fun p : MvPolynomial (Fin d) ℝ ↦ polyToField p x) hvan
    simp only [polyToField_apply, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.eval_C, map_zero] at heval
    have hcomm :
        (∑ idx : Fin k → Fin d, iteratedPartial d idx M x * E x idx) =
          ∑ idx : Fin k → Fin d,
            E x idx *
              MvPolynomial.eval (fun i ↦ x.ofLp i)
                ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
                  (MvPolynomial.normSq (Fin d) ℝ ^ n * H)) := by
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      dsimp only [M]
      rw [iteratedPartial_polyToField, polyToField_apply]
      ring
    rw [hcomm, heval]
  simp [hpointwise]

/-- **Finiteness of conserved moments (`eq. (26)`)**: the index range
$l - k + 1 \le n \le \lfloor l/2 \rfloor$ is nonempty only when $l \le 2k - 2$ (for $k \ge 1$). -/
theorem tracelessSymScalarCharge_degree_bound {k l n : ℕ} (hk : 1 ≤ k)
    (hnl : 2 * n ≤ l) (hlkn : l < k + n) :
    l ≤ 2 * k - 2 := by
  omega

/-- **Maxwell theory ($k = 1$)**: only the total scalar monopole charge $Q^{(0,0)} = \int \rho$
is conserved (`Section 3.1`). -/
theorem maxwell_scalarCharge_conserved {d : ℕ} (E : Space d → Tensor d 1)
    (hE_smooth : ∀ idx : Fin 1 → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin 1 → Fin d, HasCompactSupport (fun x ↦ E x idx)) :
    (∫ x : Space d, tracelessSymScalarChargeOp d 1 E x) = 0 := by
  have htr : ∀ x : Space d, E x ∈ tracelessSymTensor d 1 := fun x σ idx ↦ by
    have hσ : σ = 1 := Subsingleton.elim _ _
    subst hσ; rfl
  have h1 : (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ 0 := by
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    refine ⟨?_, ?_⟩
    · simpa using (@MvPolynomial.isHomogeneous_C (Fin d) ℝ _ (1 : ℝ))
    · have hc : (1 : MvPolynomial (Fin d) ℝ) = MvPolynomial.C (σ := Fin d) 1 := by simp
      rw [hc]
      simp [MvPolynomial.laplacian_apply]
  have hres := tracelessSymScalarCharge_conserved_moment (k := 1) (l := 0) (n := 0)
    (by omega) (by omega) h1 E htr hE_smooth hE_supp
  simpa using hres

/-- **Traceless symmetric rank-2 scalar charge theory ($k = 2$, `eq. (28)`)**:
conservation of the scalar monopole $Q^{(0,0)} = \int \rho$, vector dipole $Q^{(1,0)i} =
\int x^i \rho$, and scalar quadrupole $Q^{(0,1)} = \int |x|^2 \rho$. -/
theorem tracelessSym2_scalarCharge_conserved {d : ℕ} (E : Space d → Tensor d 2)
    (hE_traceless : ∀ x : Space d, E x ∈ tracelessSymTensor d 2)
    (hE_smooth : ∀ idx : Fin 2 → Fin d, ContDiff ℝ 2 (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin 2 → Fin d, HasCompactSupport (fun x ↦ E x idx)) :
    ((∫ x : Space d, tracelessSymScalarChargeOp d 2 E x) = 0) ∧
    (∀ i : Fin d, (∫ x : Space d, x.ofLp i * tracelessSymScalarChargeOp d 2 E x) = 0) ∧
    ((∫ x : Space d,
      (∑ i : Fin d, (x.ofLp i) ^ 2) * tracelessSymScalarChargeOp d 2 E x) = 0) := by
  have h1_harm : (1 : MvPolynomial (Fin d) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ 0 := by
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    refine ⟨by simpa using (@MvPolynomial.isHomogeneous_C (Fin d) ℝ _ (1 : ℝ)), ?_⟩
    have hc : (1 : MvPolynomial (Fin d) ℝ) = MvPolynomial.C (σ := Fin d) 1 := by simp
    rw [hc]; simp [MvPolynomial.laplacian_apply]
  have hX_harm : ∀ i : Fin d,
      MvPolynomial.X (R := ℝ) i ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ 1 := by
    intro i
    rw [MvPolynomial.harmonicSubmodule_eq_of_le_one le_rfl, MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_X ℝ i
  refine ⟨?_, ?_, ?_⟩
  · have h00 := tracelessSymScalarCharge_conserved_moment (k := 2) (l := 0) (n := 0)
      (by omega) (by omega) h1_harm E hE_traceless hE_smooth hE_supp
    simpa using h00
  · intro i
    have h10 := tracelessSymScalarCharge_conserved_moment (k := 2) (l := 1) (n := 0)
      (by omega) (by omega) (hX_harm i) E hE_traceless hE_smooth hE_supp
    simpa using h10
  · have h01 := tracelessSymScalarCharge_conserved_moment (k := 2) (l := 2) (n := 1)
      (by omega) (by omega) h1_harm E hE_traceless hE_smooth hE_supp
    simpa [normSq_polyToField] using h01

/-- Gauss law operator $\rho(x) = \partial_i \partial_j E^{ij}(x)$ for the Pretko rank-2 scalar
charge theory without trace constraint (`Table 1`, Model 1). -/
noncomputable def sym2ScalarChargeOp (d : ℕ) (E : Space d → Tensor d 2) (x : Space d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, partialDeriv d i (partialDeriv d j (fun y ↦ E y ![i, j])) x

theorem sym2ScalarChargeOp_def (d : ℕ) (E : Space d → Tensor d 2) :
    sym2ScalarChargeOp d E =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        partialDeriv d i (partialDeriv d j (fun y ↦ E y ![i, j])) x := by
  unfold sym2ScalarChargeOp; rfl

@[simp]
theorem sym2ScalarChargeOp_apply (d : ℕ) (E : Space d → Tensor d 2) (x : Space d) :
    sym2ScalarChargeOp d E x =
      ∑ i : Fin d, ∑ j : Fin d, partialDeriv d i (partialDeriv d j (fun y ↦ E y ![i, j])) x := by
  unfold sym2ScalarChargeOp; rfl

/-- **Pretko rank-2 scalar charge theory without trace constraint (`Table 1`, Model 1)**:
for any compactly supported $C^2$ symmetric rank-2 electric field $E^{ij} = E^{(ij)}$ with
$\partial_i \partial_j E^{ij} = \rho$, both the scalar monopole charge $\int \rho = 0$ and the
vector dipole moment $\int x^k \rho = 0$ are conserved. -/
theorem sym2_scalarCharge_conserved {d : ℕ} (E : Space d → Tensor d 2)
    (hE_sym : ∀ x : Space d, E x ∈ symTensor d 2)
    (hE_smooth : ∀ i j : Fin d, ContDiff ℝ 2 (fun x ↦ E x ![i, j]))
    (hE_supp : ∀ i j : Fin d, HasCompactSupport (fun x ↦ E x ![i, j])) :
    ((∫ x : Space d, sym2ScalarChargeOp d E x) = 0) ∧
    (∀ k : Fin d, (∫ x : Space d, x.ofLp k * sym2ScalarChargeOp d E x) = 0) := by
  have hsym_op : ∀ x : Space d,
      sym2ScalarChargeOp d E x =
        ∑ i : Fin d, ∑ j : Fin d,
          iteratedPartial d ![i, j] (fun y ↦ (2 : ℝ)⁻¹ * (E y ![i, j] + E y ![j, i])) x := by
    intro x
    rw [sym2ScalarChargeOp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hfun : (fun y ↦ (2 : ℝ)⁻¹ * (E y ![i, j] + E y ![j, i])) = fun y ↦ E y ![i, j] := by
      ext y
      have hswap : (![j, i] : Fin 2 → Fin d) ∘ Equiv.swap (0 : Fin 2) 1 = ![i, j] := by
        ext r; fin_cases r <;> rfl
      have hji : E y ![j, i] = E y ![i, j] := by
        rw [← hE_sym y (Equiv.swap 0 1) ![j, i], hswap]
      rw [hji]; ring
    rw [hfun]
    simp [iteratedPartial_succ, iteratedPartial_zero]
  have hpoly_vanish : ∀ {l : ℕ} {p : MvPolynomial (Fin d) ℝ},
      p.IsHomogeneous l → l < 2 →
      (∫ x : Space d, polyToField p x * sym2ScalarChargeOp d E x) = 0 := by
    intro l p hp hl
    simp_rw [hsym_op, Finset.mul_sum]
    have hcd_ij : ∀ i j : Fin d,
        ContDiff ℝ 2 (fun y : Space d ↦ (2 : ℝ)⁻¹ * (E y ![i, j] + E y ![j, i])) :=
      fun i j ↦ contDiff_const.mul ((hE_smooth i j).add (hE_smooth j i))
    have hsupp_ij : ∀ i j : Fin d,
        HasCompactSupport (fun y : Space d ↦ (2 : ℝ)⁻¹ * (E y ![i, j] + E y ![j, i])) :=
      fun i j ↦ ((hE_supp i j).add (hE_supp j i)).comp_left (mul_zero _)
    have hint : ∀ i j : Fin d,
        MeasureTheory.Integrable
          (fun x : Space d ↦
            polyToField p x *
              iteratedPartial d ![i, j]
                (fun y ↦ (2 : ℝ)⁻¹ * (E y ![i, j] + E y ![j, i])) x) := by
      intro i j
      have hcont :=
        (contDiff_iteratedPartial (r := 0) ![i, j] (by simpa using hcd_ij i j)).continuous
      have hsupp := hasCompactSupport_iteratedPartial ![i, j] (hsupp_ij i j)
      exact ((differentiable_polyToField p).continuous.mul hcont).integrable_of_hasCompactSupport
        hsupp.mul_left
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun i _ ↦
      MeasureTheory.integrable_finsetSum (s := Finset.univ) fun j _ ↦ hint i j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun j _ ↦ hint i j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_mul_iteratedPartial_eq ![i, j] ((contDiff_polyToField p).of_le le_top)
      (hcd_ij i j) (hsupp_ij i j), iteratedPartial_polyToField,
      foldr_pderiv_eq_zero_of_lt (List.ofFn ![i, j]) hp (by simp [hl])]
    simp
  refine ⟨?_, fun k ↦ ?_⟩
  · have h0 := hpoly_vanish (@MvPolynomial.isHomogeneous_C (Fin d) ℝ _ (1 : ℝ)) (by omega)
    simpa using h0
  · have h1 := hpoly_vanish (MvPolynomial.isHomogeneous_X ℝ k) (by omega)
    simpa using h1

/-! ### 2. Fischer inner product and exact polynomial cokernel characterizations -/

private noncomputable def fischerWeight {d : ℕ} (m : Fin d →₀ ℕ) : ℝ :=
  ∏ i : Fin d, (Nat.factorial (m i) : ℝ)

private lemma fischerWeight_apply {d : ℕ} (m : Fin d →₀ ℕ) :
    fischerWeight m = ∏ i : Fin d, (Nat.factorial (m i) : ℝ) := by
  unfold fischerWeight; rfl

private lemma fischerWeight_pos {d : ℕ} (m : Fin d →₀ ℕ) : 0 < fischerWeight m := by
  rw [fischerWeight_apply]
  exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.2 (Nat.factorial_pos (m i))

private noncomputable def fischerInner {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∑ m ∈ p.support, fischerWeight m * p.coeff m * q.coeff m

private lemma fischerInner_apply {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) :
    fischerInner p q = ∑ m ∈ p.support, fischerWeight m * p.coeff m * q.coeff m := by
  unfold fischerInner; rfl

private lemma fischerInner_eq_sum_of_support_subset {d : ℕ} {p q : MvPolynomial (Fin d) ℝ}
    {s : Finset (Fin d →₀ ℕ)} (hp : p.support ⊆ s) :
    fischerInner p q = ∑ m ∈ s, fischerWeight m * p.coeff m * q.coeff m := by
  rw [fischerInner_apply]
  refine Finset.sum_subset hp fun m _ hmp ↦ ?_
  have hc : p.coeff m = 0 := MvPolynomial.notMem_support_iff.1 hmp
  simp [hc]

private lemma fischerInner_comm {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) :
    fischerInner p q = fischerInner q p := by
  classical
  rw [fischerInner_eq_sum_of_support_subset Finset.subset_union_left,
    fischerInner_eq_sum_of_support_subset Finset.subset_union_right]
  refine Finset.sum_congr rfl fun m _ ↦ by ring

private noncomputable def fischerBilin (d : ℕ) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ fischerInner p q
      map_add' := fun q₁ q₂ ↦ by
        have hc : ∀ m, (q₁ + q₂).coeff m = q₁.coeff m + q₂.coeff m := fun m ↦ by
          rw [← MvPolynomial.lcoeff_apply (R := ℝ), map_add, MvPolynomial.lcoeff_apply,
            MvPolynomial.lcoeff_apply]
        simp only [fischerInner_apply, hc, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c q ↦ by
        simp only [fischerInner_apply, MvPolynomial.coeff_smul, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ by ring }
  map_add' p₁ p₂ := by
    refine LinearMap.ext fun q ↦ ?_
    change fischerInner (p₁ + p₂) q = fischerInner p₁ q + fischerInner p₂ q
    rw [fischerInner_comm (p₁ + p₂), fischerInner_comm p₁, fischerInner_comm p₂]
    have hc : ∀ m, (p₁ + p₂).coeff m = p₁.coeff m + p₂.coeff m := fun m ↦ by
      rw [← MvPolynomial.lcoeff_apply (R := ℝ), map_add, MvPolynomial.lcoeff_apply,
        MvPolynomial.lcoeff_apply]
    simp only [fischerInner_apply, hc, mul_add, Finset.sum_add_distrib]
  map_smul' c p := by
    refine LinearMap.ext fun q ↦ ?_
    change fischerInner (c • p) q = c * fischerInner p q
    rw [fischerInner_comm (c • p), fischerInner_comm p]
    simp only [fischerInner_apply, MvPolynomial.coeff_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring

private lemma fischerBilin_apply {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) :
    fischerBilin d p q = fischerInner p q := by
  unfold fischerBilin; rfl

private lemma fischerInner_self_eq_zero {d : ℕ} {p : MvPolynomial (Fin d) ℝ} :
    fischerInner p p = 0 ↔ p = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hp ↦ by subst hp; simp [fischerInner_apply]⟩
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  rw [← MvPolynomial.lcoeff_apply (R := ℝ) m 0, map_zero]
  by_contra hcm
  rw [fischerInner_apply] at h0
  have hm : m ∈ p.support := MvPolynomial.mem_support_iff.2 hcm
  have hnonneg : ∀ u ∈ p.support, 0 ≤ fischerWeight u * p.coeff u * p.coeff u := fun u _ ↦ by
    have hsq : fischerWeight u * p.coeff u * p.coeff u = fischerWeight u * (p.coeff u) ^ 2 := by
      ring
    rw [hsq]
    exact mul_nonneg (fischerWeight_pos u).le (sq_nonneg _)
  have hm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 h0 m hm
  have hm_pos : 0 < fischerWeight m * p.coeff m * p.coeff m := by
    have hsq : fischerWeight m * p.coeff m * p.coeff m = fischerWeight m * (p.coeff m) ^ 2 := by
      ring
    rw [hsq]
    exact mul_pos (fischerWeight_pos m) (sq_pos_of_ne_zero hcm)
  exact hm_pos.ne' hm0

private lemma fischerInner_monomial {d : ℕ} (m : Fin d →₀ ℕ) (a : ℝ)
    (q : MvPolynomial (Fin d) ℝ) :
    fischerInner (MvPolynomial.monomial m a) q = fischerWeight m * a * q.coeff m := by
  classical
  simp only [fischerInner_apply, MvPolynomial.support_monomial]
  split_ifs with ha
  · subst ha; simp
  · simp [MvPolynomial.coeff_monomial]

private lemma fischerWeight_add_single {d : ℕ} (u : Fin d →₀ ℕ) (i : Fin d) :
    fischerWeight (u + Finsupp.single i 1) = ((u i : ℝ) + 1) * fischerWeight u := by
  classical
  let v : Fin d →₀ ℕ := u + Finsupp.single i 1
  change fischerWeight v = ((u i : ℝ) + 1) * fischerWeight u
  simp only [fischerWeight_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ (Nat.factorial (u j) : ℝ)) (Finset.mem_univ i)]
  have hi : v i = u i + 1 := by simp [v]
  have hrest :
      ∏ x ∈ Finset.univ.erase i, (Nat.factorial (v x) : ℝ) =
        ∏ x ∈ Finset.univ.erase i, (Nat.factorial (u x) : ℝ) := by
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hne : x ≠ i := Finset.ne_of_mem_erase hx
    simp [v, hne.symm]
  rw [hi, hrest, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

private lemma fischerInner_X_mul {d : ℕ} (i : Fin d) (p q : MvPolynomial (Fin d) ℝ) :
    fischerInner (MvPolynomial.X i * p) q = fischerInner p (MvPolynomial.pderiv i q) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have hX : MvPolynomial.X (R := ℝ) i * MvPolynomial.monomial u a =
        MvPolynomial.monomial (u + Finsupp.single i 1) a := by
      have hX_def : MvPolynomial.X (R := ℝ) i = MvPolynomial.monomial (Finsupp.single i 1) 1 :=
        rfl
      rw [hX_def, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
    rw [hX, fischerInner_monomial, fischerInner_monomial, MvPolynomial.coeff_pderiv,
      fischerWeight_add_single]
    ring
  | add p₁ p₂ ih₁ ih₂ =>
    rw [mul_add, ← fischerBilin_apply, ← fischerBilin_apply, map_add, map_add]
    dsimp only [LinearMap.add_apply]
    rw [fischerBilin_apply, fischerBilin_apply, fischerBilin_apply, fischerBilin_apply, ih₁, ih₂]

private lemma fischerInner_normSq_mul {d : ℕ} (p q : MvPolynomial (Fin d) ℝ) :
    fischerInner (MvPolynomial.normSq (Fin d) ℝ * p) q =
      fischerInner p (MvPolynomial.laplacian q) := by
  rw [MvPolynomial.normSq_def, Finset.sum_mul, MvPolynomial.laplacian_apply,
    ← fischerBilin_apply, ← fischerBilin_apply, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fischerBilin_apply, fischerBilin_apply, sq, mul_assoc, fischerInner_X_mul,
    fischerInner_X_mul]

private lemma fischerInner_normSq_pow_mul {d : ℕ} :
    ∀ (m : ℕ) (p q : MvPolynomial (Fin d) ℝ),
      fischerInner (MvPolynomial.normSq (Fin d) ℝ ^ m * p) q =
        fischerInner p ((MvPolynomial.laplacian)^[m] q)
  | 0, p, q => by simp
  | m + 1, p, q => by
    conv_rhs => rw [Function.iterate_succ_apply]
    rw [pow_succ', mul_assoc, fischerInner_normSq_mul,
      fischerInner_normSq_pow_mul m p (MvPolynomial.laplacian q)]

private lemma fischerInner_prod_X_mul {d : ℕ} :
    ∀ {k : ℕ} (idx : Fin k → Fin d) (R Q : MvPolynomial (Fin d) ℝ),
      fischerInner ((∏ r : Fin k, MvPolynomial.X (R := ℝ) (idx r)) * R) Q =
        fischerInner R ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)
  | 0, _, R, Q => by simp
  | _ + 1, idx, R, Q => by
    rw [Fin.prod_univ_succ, mul_assoc, fischerInner_X_mul,
      fischerInner_prod_X_mul (fun s ↦ idx s.succ) R (MvPolynomial.pderiv (idx 0) Q),
      List.ofFn_succ, List.foldr_cons]
    have hcomm : ∀ (xs : List (Fin d)) (q : MvPolynomial (Fin d) ℝ),
        MvPolynomial.pderiv (idx 0) (xs.foldr (fun i q' ↦ MvPolynomial.pderiv i q') q) =
          xs.foldr (fun i q' ↦ MvPolynomial.pderiv i q') (MvPolynomial.pderiv (idx 0) q) := by
      intro xs q
      induction xs with
      | nil => rfl
      | cons b t iht => simp [iht, MvPolynomial.pderiv_comm (idx 0) b]
    rw [hcomm]

private lemma fischerInner_mul_tensorToPoly {d k : ℕ} (T : Tensor d k)
    (R Q : MvPolynomial (Fin d) ℝ) :
    fischerInner (R * tensorToPoly T) Q =
      fischerInner R
        (∑ idx : Fin k → Fin d,
          T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)) := by
  rw [tensorToPoly_apply, Finset.mul_sum, ← fischerBilin_apply, ← fischerBilin_apply,
    map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [Algebra.mul_smul_comm, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
    fischerBilin_apply, fischerBilin_apply, mul_comm R, fischerInner_prod_X_mul]

private lemma exists_fischer_orth_proj {d : ℕ}
    (U : Submodule ℝ (MvPolynomial (Fin d) ℝ)) [FiniteDimensional ℝ U]
    (v : MvPolynomial (Fin d) ℝ) :
    ∃ u ∈ U, ∀ w ∈ U, fischerInner w (v - u) = 0 := by
  let Φ : U →ₗ[ℝ] Module.Dual ℝ U :=
    { toFun := fun u ↦ (fischerBilin d u.1).comp U.subtype
      map_add' := fun u₁ u₂ ↦ by ext w; simp [fischerBilin_apply]
      map_smul' := fun c u ↦ by ext w; simp [fischerBilin_apply] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have huu : fischerInner u.1 u.1 = 0 := by
      simpa [Φ, fischerBilin_apply] using LinearMap.congr_fun hu u
    exact Subtype.ext (fischerInner_self_eq_zero.1 huu)
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := U)).symm).1 hΦ_inj
  obtain ⟨u, hu⟩ := hΦ_surj ((fischerBilin d v).comp U.subtype)
  refine ⟨u.1, u.2, fun w hw ↦ ?_⟩
  have hwu : fischerInner u.1 w = fischerInner v w :=
    LinearMap.congr_fun hu ⟨w, hw⟩
  rw [← fischerBilin_apply, map_sub, fischerBilin_apply, fischerBilin_apply,
    fischerInner_comm w v, fischerInner_comm w u.1, hwu, sub_self]

private lemma exists_X_mul_of_aeval_zero {d : ℕ} (i₀ : Fin d) (S : MvPolynomial (Fin d) ℝ)
    (hS : MvPolynomial.aeval (R := ℝ)
      (fun j : Fin d ↦ if j = i₀ then (0 : MvPolynomial (Fin d) ℝ) else MvPolynomial.X j) S = 0) :
    ∃ T : MvPolynomial (Fin d) ℝ, S = MvPolynomial.X i₀ * T := by
  classical
  let kill0 : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ := MvPolynomial.aeval (R := ℝ)
    (fun j : Fin d ↦ if j = i₀ then (0 : MvPolynomial (Fin d) ℝ) else MvPolynomial.X j)
  let T : MvPolynomial (Fin d) ℝ :=
    ∑ m ∈ S.support with 1 ≤ m i₀,
      MvPolynomial.monomial (m - Finsupp.single i₀ 1) (S.coeff m)
  let R : MvPolynomial (Fin d) ℝ :=
    ∑ m ∈ S.support with m i₀ = 0,
      MvPolynomial.monomial m (S.coeff m)
  have hXT : MvPolynomial.X i₀ * T =
      ∑ m ∈ S.support with 1 ≤ m i₀, MvPolynomial.monomial m (S.coeff m) := by
    dsimp only [T]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m i₀ := (Finset.mem_filter.1 hm).2
    have hX : MvPolynomial.X (R := ℝ) i₀ = MvPolynomial.monomial (Finsupp.single i₀ 1) 1 := rfl
    have hsub : Finsupp.single i₀ 1 + (m - Finsupp.single i₀ 1) = m := by
      ext j
      rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hj : i₀ = j
      · subst hj; simp; omega
      · simp [hj]
    rw [hX, MvPolynomial.monomial_mul_monomial, one_mul, hsub]
  have hdecomp : S = MvPolynomial.X i₀ * T + R := by
    rw [hXT]
    dsimp only [R]
    conv_lhs => rw [MvPolynomial.as_sum S]
    have hpart : ∀ m : Fin d →₀ ℕ, ¬ (1 ≤ m i₀) ↔ m i₀ = 0 := fun m ↦ by omega
    simpa only [hpart] using
      (Finset.sum_filter_add_sum_filter_not S.support (fun m : Fin d →₀ ℕ ↦ 1 ≤ m i₀)
        (fun m ↦ MvPolynomial.monomial m (S.coeff m))).symm
  have hkill_R : kill0 R = R := by
    dsimp only [R, kill0]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm0 : m i₀ = 0 := (Finset.mem_filter.1 hm).2
    rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
    congr 1
    refine Finsupp.prod_congr fun j _ ↦ ?_
    by_cases hj : j = i₀
    · subst hj; simp [hm0]
    · simp [hj]
  have hR0 : R = 0 := by
    have h1 := congrArg kill0 hdecomp
    have hkillX : kill0 (MvPolynomial.X i₀) = 0 := by simp [kill0]
    rw [hS, map_add, map_mul, hkillX, zero_mul, zero_add, hkill_R] at h1
    exact h1.symm
  exact ⟨T, by rw [hdecomp, hR0, add_zero]⟩

private lemma normSq_mul_harmonic_mem_span {d s : ℕ} (hd : 2 ≤ d)
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ s) :
    MvPolynomial.normSq (Fin d) ℝ * H ∈
      Submodule.span ℝ
        { p | ∃ (i : Fin d) (G : MvPolynomial (Fin d) ℝ),
          G ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ (s + 1) ∧ p = MvPolynomial.X i * G } := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let U : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
    Submodule.span ℝ
      { p | ∃ (i : Fin d) (G : MvPolynomial (Fin d) ℝ),
        G ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ (s + 1) ∧ p = MvPolynomial.X i * G }
  have hU_le : U ≤ MvPolynomial.homogeneousSubmodule (Fin d) ℝ (s + 2) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, G, hG, rfl⟩
    rw [SetLike.mem_coe, MvPolynomial.mem_homogeneousSubmodule]
    have hGi : G.IsHomogeneous (s + 1) := (MvPolynomial.mem_harmonicSubmodule_iff.1 hG).1
    have hXi : (MvPolynomial.X (R := ℝ) i).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℝ i
    simpa [Nat.add_comm 1 (s + 1)] using hXi.mul hGi
  have : FiniteDimensional ℝ U :=
    Module.Finite.of_injective (Submodule.inclusion hU_le) (Submodule.inclusion_injective hU_le)
  obtain ⟨u, hu, horth⟩ := exists_fischer_orth_proj U (MvPolynomial.normSq (Fin d) ℝ * H)
  let F : MvPolynomial (Fin d) ℝ := MvPolynomial.normSq (Fin d) ℝ * H - u
  have hF_hom : F.IsHomogeneous (s + 2) := by
    rw [← MvPolynomial.mem_homogeneousSubmodule]
    have hH_hom : H.IsHomogeneous s := (MvPolynomial.mem_harmonicSubmodule_iff.1 hH).1
    have hnormH :
        MvPolynomial.normSq (Fin d) ℝ * H ∈
          MvPolynomial.homogeneousSubmodule (Fin d) ℝ (s + 2) := by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      simpa [Nat.add_comm 2 s] using
        (MvPolynomial.isHomogeneous_normSq (σ := Fin d) (R := ℝ)).mul hH_hom
    exact Submodule.sub_mem _ hnormH (hU_le hu)
  have hF_pderiv_orth :
      ∀ (i : Fin d) {G : MvPolynomial (Fin d) ℝ},
        G ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ (s + 1) →
        fischerInner G (MvPolynomial.pderiv i F) = 0 := by
    intro i G hG
    rw [← fischerInner_X_mul]
    exact horth (MvPolynomial.X i * G) (Submodule.subset_span ⟨i, G, hG, rfl⟩)
  have hF_zero : F = 0 := by
    cases s with
    | zero =>
      have hp0 : ∀ i : Fin d, MvPolynomial.pderiv i F = 0 := by
        intro i
        have hp_hom : (MvPolynomial.pderiv i F).IsHomogeneous 1 := hF_hom.pderiv
        have hp_harm : MvPolynomial.pderiv i F ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ 1 := by
          rw [MvPolynomial.harmonicSubmodule_eq_of_le_one le_rfl,
            MvPolynomial.mem_homogeneousSubmodule]
          exact hp_hom
        exact fischerInner_self_eq_zero.1 (hF_pderiv_orth i hp_harm)
      have heuler : ∑ i : Fin d, MvPolynomial.X (R := ℝ) i * MvPolynomial.pderiv i F =
          ((0 + 2 : ℕ) : ℝ) • F := by
        simpa [MvPolynomial.smul_eq_C_mul, map_ofNat] using hF_hom.sum_X_mul_pderiv
      simp only [hp0, mul_zero, Finset.sum_const_zero, zero_add, Nat.cast_ofNat] at heuler
      exact smul_right_injective (MvPolynomial (Fin d) ℝ) (by norm_num : (2 : ℝ) ≠ 0)
        (heuler.symm.trans (smul_zero (2 : ℝ)).symm)
    | succ s' =>
      have hex_R : ∀ i : Fin d, ∃ R_i : MvPolynomial (Fin d) ℝ,
          MvPolynomial.pderiv i F = MvPolynomial.normSq (Fin d) ℝ * R_i := by
        intro i
        have hp_mem :
            MvPolynomial.pderiv i F ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ (s' + 2) := by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          exact hF_hom.pderiv
        rw [← MvPolynomial.harmonicSubmodule_sup_map_mulLeft_normSq (K := ℝ) (σ := Fin d) s',
          Submodule.mem_sup] at hp_mem
        rcases hp_mem with ⟨G_i, hG_i, _, ⟨R_i, _, rfl⟩, hdecomp⟩
        rw [LinearMap.mulLeft_apply] at hdecomp
        have hGR_orth : fischerInner G_i (MvPolynomial.normSq (Fin d) ℝ * R_i) = 0 := by
          rw [fischerInner_comm, fischerInner_normSq_mul,
            (MvPolynomial.mem_harmonicSubmodule_iff.1 hG_i).2, ← fischerBilin_apply, map_zero]
        have hGG : fischerInner G_i G_i = 0 := by
          have h0 := hF_pderiv_orth i hG_i
          rw [← hdecomp, ← fischerBilin_apply, map_add, fischerBilin_apply, fischerBilin_apply,
            hGR_orth, add_zero] at h0
          exact h0
        rw [fischerInner_self_eq_zero.1 hGG, zero_add] at hdecomp
        exact ⟨R_i, hdecomp.symm⟩
      choose R hR using hex_R
      have heuler : ∑ i : Fin d, MvPolynomial.X (R := ℝ) i * MvPolynomial.pderiv i F =
          ((s' + 1 + 2 : ℕ) : ℝ) • F := by
        simpa [MvPolynomial.smul_eq_C_mul, map_ofNat] using hF_hom.sum_X_mul_pderiv
      let Gtilde : MvPolynomial (Fin d) ℝ :=
        (((s' + 1 + 2 : ℕ) : ℝ))⁻¹ • ∑ i : Fin d, MvPolynomial.X (R := ℝ) i * R i
      have hF_eq : F = MvPolynomial.normSq (Fin d) ℝ * Gtilde := by
        have hs3 : ((s' + 1 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        apply smul_right_injective (MvPolynomial (Fin d) ℝ) hs3
        dsimp only [Gtilde]
        rw [← heuler, Algebra.mul_smul_comm, smul_inv_smul₀ hs3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hR i]; ring
      let i₀ : Fin d := ⟨0, by omega⟩
      let i₁ : Fin d := ⟨1, hd⟩
      have hp0_eq : MvPolynomial.normSq (Fin d) ℝ * R i₀ =
          2 * MvPolynomial.X (R := ℝ) i₀ * Gtilde +
            MvPolynomial.normSq (Fin d) ℝ * MvPolynomial.pderiv i₀ Gtilde := by
        have h1 := congrArg (MvPolynomial.pderiv i₀) hF_eq
        rw [hR i₀, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_normSq] at h1
        exact h1
      let S₀ : MvPolynomial (Fin d) ℝ := R i₀ - MvPolynomial.pderiv i₀ Gtilde
      have hrel : 2 * MvPolynomial.X (R := ℝ) i₀ * Gtilde =
          MvPolynomial.normSq (Fin d) ℝ * S₀ := by
        dsimp only [S₀]
        linear_combination -hp0_eq
      let kill0 : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ := MvPolynomial.aeval (R := ℝ)
        (fun j : Fin d ↦ if j = i₀ then (0 : MvPolynomial (Fin d) ℝ) else MvPolynomial.X j)
      have hkill_normSq_ne : kill0 (MvPolynomial.normSq (Fin d) ℝ) ≠ 0 := by
        intro hzero
        have heval := congrArg
          (MvPolynomial.eval (fun j : Fin d ↦ if j = i₁ then (1 : ℝ) else 0)) hzero
        simp only [kill0, MvPolynomial.normSq_def, map_sum, map_pow, MvPolynomial.aeval_X,
          map_zero] at heval
        have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by change (1 : ℕ) ≠ 0; decide)
        rw [Finset.sum_eq_single i₁] at heval
        · simp [h10] at heval
        · intro j _ hj1
          by_cases hj0 : j = i₀ <;> simp [hj0, hj1]
        · intro hi₁; exact absurd (Finset.mem_univ i₁) hi₁
      have hkill_S₀ : kill0 S₀ = 0 := by
        have h1 := congrArg kill0 hrel
        have hkillX : kill0 (MvPolynomial.X i₀) = 0 := by simp [kill0]
        rw [map_mul, map_mul, hkillX, mul_zero, zero_mul, map_mul] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_left hkill_normSq_ne
      obtain ⟨T₀, hT₀⟩ := exists_X_mul_of_aeval_zero i₀ S₀ hkill_S₀
      have h2G : 2 * Gtilde = MvPolynomial.normSq (Fin d) ℝ * T₀ := by
        apply mul_left_cancel₀ (MvPolynomial.X_ne_zero (R := ℝ) i₀)
        calc
          MvPolynomial.X (R := ℝ) i₀ * (2 * Gtilde)
            = 2 * MvPolynomial.X (R := ℝ) i₀ * Gtilde := by ring
          _ = MvPolynomial.normSq (Fin d) ℝ * (MvPolynomial.X (R := ℝ) i₀ * T₀) := by
              rw [hrel, hT₀]
          _ = MvPolynomial.X (R := ℝ) i₀ * (MvPolynomial.normSq (Fin d) ℝ * T₀) := by ring
      have hF_sq : F = (2 : ℝ)⁻¹ • (MvPolynomial.normSq (Fin d) ℝ ^ 2 * T₀) := by
        rw [hF_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq]
        have h2F : (2 : MvPolynomial (Fin d) ℝ) * (MvPolynomial.normSq (Fin d) ℝ * Gtilde) =
            MvPolynomial.normSq (Fin d) ℝ ^ 2 * T₀ := by
          calc
            (2 : MvPolynomial (Fin d) ℝ) * (MvPolynomial.normSq (Fin d) ℝ * Gtilde)
              = MvPolynomial.normSq (Fin d) ℝ * (2 * Gtilde) := by ring
            _ = MvPolynomial.normSq (Fin d) ℝ ^ 2 * T₀ := by rw [h2G]; ring
        have hinv : MvPolynomial.C (σ := Fin d) (2 : ℝ)⁻¹ * (2 : MvPolynomial (Fin d) ℝ) = 1 := by
          have hc2 : (2 : MvPolynomial (Fin d) ℝ) = MvPolynomial.C 2 :=
            (map_ofNat MvPolynomial.C 2).symm
          rw [hc2, ← MvPolynomial.C_mul, inv_mul_cancel₀ (by norm_num), MvPolynomial.C_1]
        calc
          MvPolynomial.normSq (Fin d) ℝ * Gtilde
            = (MvPolynomial.C (σ := Fin d) (2 : ℝ)⁻¹ * (2 : MvPolynomial (Fin d) ℝ)) *
                (MvPolynomial.normSq (Fin d) ℝ * Gtilde) := by rw [hinv, one_mul]
          _ = MvPolynomial.C (σ := Fin d) (2 : ℝ)⁻¹ *
                ((2 : MvPolynomial (Fin d) ℝ) * (MvPolynomial.normSq (Fin d) ℝ * Gtilde)) := by
                ring
          _ = MvPolynomial.C (σ := Fin d) (2 : ℝ)⁻¹ * (MvPolynomial.normSq (Fin d) ℝ ^ 2 * T₀) :=
              by rw [h2F]
      have hFF : fischerInner F F = 0 := by
        have huF : fischerInner u F = 0 := horth u hu
        have hsubF : fischerInner F F = fischerInner (MvPolynomial.normSq (Fin d) ℝ * H) F := by
          nth_rw 1 [fischerInner_comm]
          change fischerBilin d F (MvPolynomial.normSq (Fin d) ℝ * H - u) = _
          rw [map_sub, fischerBilin_apply, fischerBilin_apply, fischerInner_comm F u, huF,
            sub_zero, fischerInner_comm]
        rw [hsubF, hF_sq, ← fischerBilin_apply, map_smul, fischerBilin_apply, fischerInner_comm,
          fischerInner_normSq_pow_mul 2, ← pow_one (MvPolynomial.normSq (Fin d) ℝ),
          iterate_laplacian_normSq_pow_mul_eq_zero_of_lt hH (by omega : 1 < 2),
          ← fischerBilin_apply, map_zero, smul_zero]
      exact fischerInner_self_eq_zero.1 hFF
  have hsub0 : MvPolynomial.normSq (Fin d) ℝ * H - u = 0 := hF_zero
  rw [sub_eq_zero.1 hsub0]
  exact hu

private noncomputable def harmonicGenSubmodule (d m : ℕ) :
    Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  Submodule.span ℝ
    { p | ∃ (R G : MvPolynomial (Fin d) ℝ),
      G ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m ∧ p = R * G }

private lemma mul_mem_harmonicGenSubmodule {d m : ℕ} (R₀ : MvPolynomial (Fin d) ℝ)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ harmonicGenSubmodule d m) :
    R₀ * p ∈ harmonicGenSubmodule d m := by
  have hle :
      harmonicGenSubmodule d m ≤
        (harmonicGenSubmodule d m).comap (LinearMap.mulLeft ℝ R₀) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨R, G, hG, rfl⟩
    exact Submodule.subset_span ⟨R₀ * R, G, hG, (mul_assoc R₀ R G).symm⟩
  exact hle hp

private lemma harmonicGenSubmodule_succ_le {d m : ℕ} :
    harmonicGenSubmodule d (m + 1) ≤ harmonicGenSubmodule d m := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨R, G, hG, rfl⟩
  rcases MvPolynomial.mem_harmonicSubmodule_iff.1 hG with ⟨hG_hom, hG_lap⟩
  have hp_harm : ∀ i : Fin d,
      MvPolynomial.pderiv i G ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ m := by
    intro i
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    refine ⟨hG_hom.pderiv, ?_⟩
    rw [MvPolynomial.laplacian_apply]
    have hcomm :
        (∑ j : Fin d,
            MvPolynomial.pderiv j (MvPolynomial.pderiv j (MvPolynomial.pderiv i G))) =
          MvPolynomial.pderiv i (MvPolynomial.laplacian G) := by
      rw [MvPolynomial.laplacian_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPolynomial.pderiv_comm j i, MvPolynomial.pderiv_comm j i]
    rw [hcomm, hG_lap, map_zero]
  have heuler : ∑ i : Fin d, MvPolynomial.X (R := ℝ) i * MvPolynomial.pderiv i G =
      ((m + 1 : ℕ) : ℝ) • G := by
    simpa [MvPolynomial.smul_eq_C_mul, Nat.cast_smul_eq_nsmul] using hG_hom.sum_X_mul_pderiv
  have hG_mem : G ∈ harmonicGenSubmodule d m := by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hG_eq : G =
        (((m + 1 : ℕ) : ℝ))⁻¹ •
          ∑ i : Fin d, MvPolynomial.X (R := ℝ) i * MvPolynomial.pderiv i G := by
      rw [heuler, inv_smul_smul₀ hm1]
    rw [hG_eq]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    exact Submodule.subset_span ⟨MvPolynomial.X i, MvPolynomial.pderiv i G, hp_harm i, rfl⟩
  exact mul_mem_harmonicGenSubmodule R hG_mem

private lemma harmonicGenSubmodule_anti {d : ℕ} {k q : ℕ} (hkq : k ≤ q) :
    harmonicGenSubmodule d q ≤ harmonicGenSubmodule d k := by
  obtain ⟨r, rfl⟩ : ∃ r, q = k + r := ⟨q - k, by omega⟩
  clear hkq
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact harmonicGenSubmodule_succ_le.trans ih

private lemma normSq_mul_mem_harmonicGenSubmodule {d s : ℕ} (hd : 2 ≤ d)
    {p : MvPolynomial (Fin d) ℝ} (hp : p ∈ harmonicGenSubmodule d s) :
    MvPolynomial.normSq (Fin d) ℝ * p ∈ harmonicGenSubmodule d (s + 1) := by
  have hle :
      harmonicGenSubmodule d s ≤
        (harmonicGenSubmodule d (s + 1)).comap
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨R, H, hH, rfl⟩
    change MvPolynomial.normSq (Fin d) ℝ * (R * H) ∈ harmonicGenSubmodule d (s + 1)
    have hcomm : MvPolynomial.normSq (Fin d) ℝ * (R * H) =
        R * (MvPolynomial.normSq (Fin d) ℝ * H) := by ring
    rw [hcomm]
    have hspan_le :
        Submodule.span ℝ
          { q | ∃ (i : Fin d) (G : MvPolynomial (Fin d) ℝ),
            G ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ (s + 1) ∧
              q = MvPolynomial.X i * G } ≤
          harmonicGenSubmodule d (s + 1) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, G, hG, rfl⟩
      exact Submodule.subset_span ⟨MvPolynomial.X i, G, hG, rfl⟩
    exact mul_mem_harmonicGenSubmodule R (hspan_le (normSq_mul_harmonic_mem_span hd hH))
  exact hle hp

private lemma normSq_pow_mul_harmonic_mem_harmonicGenSubmodule {d q : ℕ} (hd : 2 ≤ d)
    {H : MvPolynomial (Fin d) ℝ} (hH : H ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ q) :
    ∀ n : ℕ, MvPolynomial.normSq (Fin d) ℝ ^ n * H ∈ harmonicGenSubmodule d (q + n)
  | 0 => by
    rw [Nat.add_zero, pow_zero, one_mul]
    exact Submodule.subset_span ⟨1, H, hH, (one_mul H).symm⟩
  | n + 1 => by
    rw [pow_succ', mul_assoc]
    exact normSq_mul_mem_harmonicGenSubmodule hd
      (normSq_pow_mul_harmonic_mem_harmonicGenSubmodule hd hH n)

private noncomputable def foldrPderivLinearMap (d : ℕ) :
    List (Fin d) → MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ
  | [] => LinearMap.id
  | i :: rest => (MvPolynomial.pderiv i).toLinearMap.comp (foldrPderivLinearMap d rest)

private lemma foldrPderivLinearMap_apply (d : ℕ) (xs : List (Fin d))
    (Q : MvPolynomial (Fin d) ℝ) :
    foldrPderivLinearMap d xs Q = xs.foldr (fun i q ↦ MvPolynomial.pderiv i q) Q := by
  induction xs with
  | nil => unfold foldrPderivLinearMap; rfl
  | cons i rest ih =>
    conv_lhs => unfold foldrPderivLinearMap
    change MvPolynomial.pderiv i (foldrPderivLinearMap d rest Q) = _
    rw [ih]; rfl

private noncomputable def laplacianPowLinearMap (d : ℕ) :
    ℕ → MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ
  | 0 => LinearMap.id
  | m + 1 => MvPolynomial.laplacian.comp (laplacianPowLinearMap d m)

private lemma laplacianPowLinearMap_apply (d m : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    laplacianPowLinearMap d m Q = (MvPolynomial.laplacian)^[m] Q := by
  induction m with
  | zero => unfold laplacianPowLinearMap; rfl
  | succ m ih =>
    conv_lhs => unfold laplacianPowLinearMap
    change MvPolynomial.laplacian (laplacianPowLinearMap d m Q) = _
    rw [ih, Function.iterate_succ_apply']

private noncomputable def polyharmonicTracelessAnnSubmodule (d k₀ m : ℕ) :
    Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  ⨅ T : tracelessSymTensor d k₀,
    LinearMap.ker
      ((∑ idx : Fin k₀ → Fin d, T.1 idx • foldrPderivLinearMap d (List.ofFn idx)).comp
        (laplacianPowLinearMap d m))

private lemma mem_polyharmonicTracelessAnnSubmodule_iff {d k₀ m : ℕ}
    {Q : MvPolynomial (Fin d) ℝ} :
    Q ∈ polyharmonicTracelessAnnSubmodule d k₀ m ↔
      ∀ T ∈ tracelessSymTensor d k₀,
        (∑ idx : Fin k₀ → Fin d,
          T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
            ((MvPolynomial.laplacian)^[m] Q))) = 0 := by
  unfold polyharmonicTracelessAnnSubmodule
  simp only [Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    foldrPderivLinearMap_apply, laplacianPowLinearMap_apply]
  exact ⟨fun h T hT ↦ h ⟨T, hT⟩, fun h ⟨T, hT⟩ ↦ h T hT⟩

private lemma harmonicGenSubmodule_le_ker_fischerBilin {d k₀ : ℕ}
    {P : MvPolynomial (Fin d) ℝ}
    (hP_ann : ∀ T ∈ tracelessSymTensor d k₀,
      (∑ idx : Fin k₀ → Fin d,
        T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) P)) = 0) :
    harmonicGenSubmodule d k₀ ≤ LinearMap.ker (fischerBilin d P) := by
  unfold harmonicGenSubmodule
  refine Submodule.span_le.2 ?_
  rintro _ ⟨R, G, hG, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, fischerBilin_apply, fischerInner_comm]
  let T := (tracelessSymHarmonicEquiv d k₀).symm ⟨G, hG⟩
  have hTG : tensorToPoly T.1 = G :=
    congrArg Subtype.val ((tracelessSymHarmonicEquiv d k₀).apply_symm_apply ⟨G, hG⟩)
  rw [← hTG, fischerInner_mul_tensorToPoly, hP_ann T.1 T.2, ← fischerBilin_apply, map_zero]

/-- **Exact polynomial cokernel characterization for Appendix A (`eq. (77)`)**:
in spatial dimension $d \ge 2$, a homogeneous polynomial $Q$ of degree $l$ satisfies
$\sum_{i_1,\dots,i_{k_0}} T^{i_1\dots i_{k_0}} \partial_{i_1}\dots\partial_{i_{k_0}}
(\Delta^m Q) = 0$ for all $T \in \square^{\vee k_0}$ if and only if $Q$ lies in the
radial-harmonic span
$$\bigoplus_{\substack{n \le \lfloor l/2 \rfloor \\ n < m \;\lor\; (l - 2n) + n < k_0 + m}}
  |x|^{2n} \mathcal{H}_{l - 2n}(\mathbb{R}^d).$$ -/
theorem polyharmonic_traceless_poly_mem_iff {d k₀ m l : ℕ} (hd : 2 ≤ d)
    {Q : MvPolynomial (Fin d) ℝ} (hQ_hom : Q.IsHomogeneous l) :
    (∀ T ∈ tracelessSymTensor d k₀,
      (∑ idx : Fin k₀ → Fin d,
        T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
          ((MvPolynomial.laplacian)^[m] Q))) = 0) ↔
    Q ∈ ⨆ (n ≤ l / 2) (_ : n < m ∨ (l - 2 * n) + n < k₀ + m),
      (MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * n)).map
        (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ n)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let S : ℕ → Submodule ℝ (MvPolynomial (Fin d) ℝ) := fun n ↦
    (MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * n)).map
      (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ n))
  let U_low : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
    ⨆ (n ≤ l / 2) (_ : n < m ∨ (l - 2 * n) + n < k₀ + m), S n
  let U_high : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
    ⨆ (n ≤ l / 2) (_ : m ≤ n ∧ k₀ + m ≤ (l - 2 * n) + n), S n
  have hlow_ann : U_low ≤ polyharmonicTracelessAnnSubmodule d k₀ m := by
    refine iSup₂_le fun n hn ↦ iSup_le fun hcond ↦ ?_
    rw [Submodule.map_le_iff_le_comap]
    intro H hH
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, mem_polyharmonicTracelessAnnSubmodule_iff]
    intro T hT
    by_cases hnm : n < m
    · rw [iterate_laplacian_normSq_pow_mul_eq_zero_of_lt hH hnm]
      simp [← foldrPderivLinearMap_apply]
    · have hmn : m ≤ n := by omega
      have hlt : (l - 2 * n) + (n - m) < k₀ := by omega
      obtain ⟨c, hc⟩ := exists_iterate_laplacian_normSq_pow_mul_of_ge hH hmn
      rw [hc]
      have hpull : ∀ idx : Fin k₀ → Fin d,
          T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
            (c • (MvPolynomial.normSq (Fin d) ℝ ^ (n - m) * H))) =
          c • (T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
            (MvPolynomial.normSq (Fin d) ℝ ^ (n - m) * H))) := by
        intro idx
        rw [← foldrPderivLinearMap_apply, map_smul, foldrPderivLinearMap_apply, smul_comm]
      simp_rw [hpull, ← Finset.smul_sum]
      rw [traceless_deriv_normSq_pow_mul_eq_zero hT hH hlt, smul_zero]
  refine ⟨fun hQ_ann ↦ ?_, fun hQ_mem ↦
    mem_polyharmonicTracelessAnnSubmodule_iff.1 (hlow_ann hQ_mem)⟩
  have hQ_hom_mem : Q ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ l := by
    rwa [MvPolynomial.mem_homogeneousSubmodule]
  rw [MvPolynomial.homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow (K := ℝ) (σ := Fin d) l]
    at hQ_hom_mem
  have hsplit_sup : (⨆ n ≤ l / 2, S n) ≤ U_low ⊔ U_high := by
    refine iSup₂_le fun n hn ↦ ?_
    by_cases hcond : n < m ∨ (l - 2 * n) + n < k₀ + m
    · exact (le_iSup₂_of_le n hn
        (le_iSup (fun _ : n < m ∨ (l - 2 * n) + n < k₀ + m ↦ S n) hcond)).trans le_sup_left
    · have hneg : m ≤ n ∧ k₀ + m ≤ (l - 2 * n) + n := by omega
      exact (le_iSup₂_of_le n hn
        (le_iSup (fun _ : m ≤ n ∧ k₀ + m ≤ (l - 2 * n) + n ↦ S n) hneg)).trans le_sup_right
  rcases Submodule.mem_sup.1 (hsplit_sup hQ_hom_mem) with
    ⟨Q_low, hQ_low, Q_high, hQ_high, hQ_sum⟩
  have hQ_high_eq : Q_high = Q - Q_low := eq_sub_of_add_eq' hQ_sum
  have hQ_high_ann : Q_high ∈ polyharmonicTracelessAnnSubmodule d k₀ m := by
    rw [hQ_high_eq]
    exact Submodule.sub_mem _
      (mem_polyharmonicTracelessAnnSubmodule_iff.2 hQ_ann) (hlow_ann hQ_low)
  have hIk_orth :
      harmonicGenSubmodule d k₀ ≤
        LinearMap.ker (fischerBilin d ((MvPolynomial.laplacian)^[m] Q_high)) :=
    harmonicGenSubmodule_le_ker_fischerBilin
      (mem_polyharmonicTracelessAnnSubmodule_iff.1 hQ_high_ann)
  have hhigh_lap_mem :
      U_high ≤ (harmonicGenSubmodule d k₀).comap (laplacianPowLinearMap d m) := by
    refine iSup₂_le fun n hn ↦ iSup_le fun hneg ↦ ?_
    rw [Submodule.map_le_iff_le_comap]
    intro H hH
    rw [Submodule.mem_comap, Submodule.mem_comap, LinearMap.mulLeft_apply,
      laplacianPowLinearMap_apply]
    obtain ⟨c, hc⟩ := exists_iterate_laplacian_normSq_pow_mul_of_ge hH hneg.1
    rw [hc]
    have hk_le : k₀ ≤ (l - 2 * n) + (n - m) := by omega
    exact Submodule.smul_mem _ c
      (harmonicGenSubmodule_anti hk_le
        (normSq_pow_mul_harmonic_mem_harmonicGenSubmodule hd hH (n - m)))
  have hlap_mem : (MvPolynomial.laplacian)^[m] Q_high ∈ harmonicGenSubmodule d k₀ := by
    simpa [laplacianPowLinearMap_apply] using hhigh_lap_mem hQ_high
  have hlap_zero : (MvPolynomial.laplacian)^[m] Q_high = 0 :=
    fischerInner_self_eq_zero.1 (hIk_orth hlap_mem)
  have hhigh_div :
      U_high ≤
        (⊤ : Submodule ℝ (MvPolynomial (Fin d) ℝ)).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ m)) := by
    refine iSup₂_le fun n _ ↦ iSup_le fun hneg ↦ ?_
    rw [Submodule.map_le_iff_le_comap]
    intro H _
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
    refine ⟨MvPolynomial.normSq (Fin d) ℝ ^ (n - m) * H, trivial, ?_⟩
    have hn_eq : m + (n - m) = n := Nat.add_sub_of_le hneg.1
    rw [LinearMap.mulLeft_apply, ← mul_assoc, ← pow_add, hn_eq]
  rcases hhigh_div hQ_high with ⟨R, _, hR⟩
  have hQ_high_zero : Q_high = 0 := by
    refine fischerInner_self_eq_zero.1 ?_
    calc
      fischerInner Q_high Q_high
        = fischerInner (MvPolynomial.normSq (Fin d) ℝ ^ m * R) Q_high := by
            rw [← LinearMap.mulLeft_apply (R := ℝ), hR]
      _ = fischerInner R ((MvPolynomial.laplacian)^[m] Q_high) :=
            fischerInner_normSq_pow_mul m R Q_high
      _ = 0 := by rw [hlap_zero, ← fischerBilin_apply, map_zero]
  rw [hQ_high_zero, add_zero] at hQ_sum
  rwa [← hQ_sum]

/-- **Exact polynomial cokernel characterization (`Section 3.1`, `eq. (26)`)**:
in spatial dimension $d \ge 2$, a homogeneous polynomial $Q$ of degree $l$ satisfies
$\sum_{i_1,\dots,i_k} T^{i_1\dots i_k} \partial_{i_1}\dots\partial_{i_k} Q = 0$ for all
$T \in \square^{\vee k}$ if and only if
$$Q \in \bigoplus_{\substack{n \le \lfloor l/2 \rfloor \\ l < k + n}}
  |x|^{2n} \mathcal{H}_{l - 2n}(\mathbb{R}^d).$$ -/
theorem tracelessSymScalarCharge_poly_mem_iff {d k l : ℕ} (hd : 2 ≤ d)
    {Q : MvPolynomial (Fin d) ℝ} (hQ_hom : Q.IsHomogeneous l) :
    (∀ T ∈ tracelessSymTensor d k,
      (∑ idx : Fin k → Fin d,
        T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)) = 0) ↔
    Q ∈ ⨆ (n ≤ l / 2) (_ : l < k + n),
      (MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * n)).map
        (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ n)) := by
  have h0 := polyharmonic_traceless_poly_mem_iff (k₀ := k) (m := 0) hd hQ_hom
  simp only [Function.iterate_zero, id_eq, Nat.add_zero] at h0
  rw [h0]
  have heq :
      (⨆ (n ≤ l / 2) (_ : n < 0 ∨ (l - 2 * n) + n < k),
        (MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * n)).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ n))) =
      ⨆ (n ≤ l / 2) (_ : l < k + n),
        (MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * n)).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ n)) := by
    refine iSup_congr fun n ↦ iSup_congr fun hn ↦ ?_
    have hiff : (n < 0 ∨ (l - 2 * n) + n < k) = (l < k + n) := propext (by omega)
    rw [hiff]
  rw [heq]

/-- **Polynomial cokernel vanishing above degree $2k - 2$ (`Section 3.1`, `eq. (26)`)**:
in spatial dimension $d \ge 2$, for $k \ge 1$ and any homogeneous polynomial $Q$ of degree
$l > 2k - 2$, if every totally traceless symmetric rank-$k$ contraction
$\sum_{i_1,\dots,i_k} T^{i_1\dots i_k} \partial_{i_1}\dots\partial_{i_k} Q$ vanishes for all
$T \in \square^{\vee k}$, then $Q = 0$. -/
theorem tracelessSymScalarCharge_poly_eq_zero_of_gt {d k l : ℕ}
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hl : 2 * k - 2 < l)
    {Q : MvPolynomial (Fin d) ℝ} (hQ_hom : Q.IsHomogeneous l)
    (hQ_ann : ∀ T ∈ tracelessSymTensor d k,
      (∑ idx : Fin k → Fin d,
        T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)) = 0) :
    Q = 0 := by
  have hmem := (tracelessSymScalarCharge_poly_mem_iff hd hQ_hom).1 hQ_ann
  have hbot :
      (⨆ (n ≤ l / 2) (_ : l < k + n),
        (MvPolynomial.harmonicSubmodule (Fin d) ℝ (l - 2 * n)).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ n))) ≤ ⊥ :=
    iSup₂_le fun n hn ↦ iSup_le fun hlt ↦ absurd hlt (by omega)
  exact (Submodule.mem_bot ℝ).1 (hbot hmem)

/-! ### 3. Intrinsic `GaussKernel`s and `IsFractonic` classification for scalar-charge models -/

private lemma exists_tensor_dot_subrepCoordEquiv {d k : ℕ}
    (W : Submodule ℝ (Tensor d k)) (A : Fin (Module.finrank ℝ W)) :
    ∃ u : Tensor d k, ∀ w : W,
      subrepCoordEquiv W w A = ∑ idx : Fin k → Fin d, u idx * w.1 idx := by
  let dotBilin : Tensor d k →ₗ[ℝ] Tensor d k →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ∑ idx : Fin k → Fin d, u idx * v idx
          map_add' := fun v₁ v₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let Φ : W →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun u ↦ (dotBilin u.1).comp W.subtype
      map_add' := fun u₁ u₂ ↦ by
        ext w; change dotBilin (u₁.1 + u₂.1) w.1 = dotBilin u₁.1 w.1 + dotBilin u₂.1 w.1
        rw [map_add]; rfl
      map_smul' := fun c u ↦ by
        ext w; change dotBilin (c • u.1) w.1 = c • dotBilin u.1 w.1
        rw [map_smul]; rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hu0 : (∑ idx : Fin k → Fin d, u.1 idx * u.1 idx) = 0 :=
      LinearMap.congr_fun hu u
    have hnonneg : ∀ idx ∈ (Finset.univ : Finset (Fin k → Fin d)), 0 ≤ u.1 idx * u.1 idx :=
      fun idx _ ↦ mul_self_nonneg (u.1 idx)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hu0
    exact Subtype.ext (funext fun idx ↦ mul_self_eq_zero.1 (hall idx (Finset.mem_univ idx)))
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := W)).symm).1 hΦ_inj
  let target : Module.Dual ℝ W := (LinearMap.proj A).comp (subrepCoordEquiv W).toLinearMap
  obtain ⟨u, hu⟩ := hΦ_surj target
  exact ⟨u.1, fun w ↦ (LinearMap.congr_fun hu w).symm⟩

private lemma partialDeriv_finset_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → Space d → ℝ) (i : Fin d) (x : Space d)
    (hf : ∀ u ∈ s, DifferentiableAt ℝ (f u) x) :
    partialDeriv d i (fun y ↦ ∑ u ∈ s, c u * f u y) x =
      ∑ u ∈ s, c u * partialDeriv d i (f u) x := by
  rw [partialDeriv_apply,
    fderiv_fun_sum (fun u hu ↦ (hf u hu).const_mul (c u)), sum_apply]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [fderiv_const_mul (hf u hu), smul_apply, smul_eq_mul, partialDeriv_apply]

private lemma iteratedPartial_finset_sum_const_mul {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (f : ι → Space d → ℝ) :
    ∀ {k : ℕ} (idx : Fin k → Fin d),
      (∀ u ∈ s, ContDiff ℝ k (f u)) → ∀ x : Space d,
      iteratedPartial d idx (fun y ↦ ∑ u ∈ s, c u * f u y) x =
        ∑ u ∈ s, c u * iteratedPartial d idx (f u) x
  | 0, idx, _, x => by simp [iteratedPartial_zero]
  | k + 1, idx, hf, x => by
    rw [iteratedPartial_succ]
    have htail :
        iteratedPartial d (fun r ↦ idx r.succ) (fun y ↦ ∑ u ∈ s, c u * f u y) =
          fun y ↦ ∑ u ∈ s, c u * iteratedPartial d (fun r ↦ idx r.succ) (f u) y :=
      funext (iteratedPartial_finset_sum_const_mul s c f (fun r ↦ idx r.succ)
        (fun u hu ↦ (hf u hu).of_le (by exact_mod_cast Nat.le_succ k)))
    rw [htail, partialDeriv_finset_sum_const_mul s c
      (fun u ↦ iteratedPartial d (fun r ↦ idx r.succ) (f u)) (idx 0) x
      (fun u hu ↦ (contDiff_iteratedPartial (r := 1) (fun r ↦ idx r.succ)
        (by simpa [Nat.add_comm] using hf u hu)).differentiable one_ne_zero x)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [iteratedPartial_succ]

/-- Intrinsic rank-$k$ `GaussKernel` on $\square^{\vee k}$ (`tracelessSymTensor d k`) with scalar
charge ($n_S = 1$) realizing $\partial_{i_1}\dots\partial_{i_k} E^{i_1\dots i_k} = \rho$
(`Section 3.1`, `eq. (21)`). -/
noncomputable def tracelessSymScalarKernel (d k : ℕ) :
    GaussKernel d k (Module.finrank ℝ (tracelessSymTensor d k)) 1 :=
  fun idx _ A ↦ ((Module.finBasis ℝ (tracelessSymTensor d k)) A).1 idx

theorem tracelessSymScalarKernel_def (d k : ℕ) :
    tracelessSymScalarKernel d k =
      fun idx _ A ↦ ((Module.finBasis ℝ (tracelessSymTensor d k)) A).1 idx := by
  unfold tracelessSymScalarKernel; rfl

@[simp]
theorem tracelessSymScalarKernel_apply (d k : ℕ) (idx : Fin k → Fin d) (a : Fin 1)
    (A : Fin (Module.finrank ℝ (tracelessSymTensor d k))) :
    tracelessSymScalarKernel d k idx a A =
      ((Module.finBasis ℝ (tracelessSymTensor d k)) A).1 idx := by
  unfold tracelessSymScalarKernel; rfl

/-- On $C^k$ fields $E : \mathbb{R}^d \to \square^{\vee k}$, `gaussLawOp` for the intrinsic kernel
`tracelessSymScalarKernel d k` agrees with `tracelessSymScalarChargeOp d k`. -/
theorem gaussLawOp_tracelessSymScalarKernel_eq {d k : ℕ}
    (E : Space d → tracelessSymTensor d k)
    (hE : ∀ idx : Fin k → Fin d, ContDiff ℝ k (fun y ↦ (E y).1 idx))
    (x : Space d) :
    gaussLawOp (tracelessSymScalarKernel d k)
      (fun y ↦ subrepCoordEquiv (tracelessSymTensor d k) (E y)) x 0 =
      tracelessSymScalarChargeOp d k (fun y ↦ (E y).1) x := by
  have hcoord_cd : ∀ A : Fin (Module.finrank ℝ (tracelessSymTensor d k)),
      ContDiff ℝ k (fun y ↦ subrepCoordEquiv (tracelessSymTensor d k) (E y) A) := by
    intro A
    obtain ⟨u, hu⟩ := exists_tensor_dot_subrepCoordEquiv (tracelessSymTensor d k) A
    have hfn : (fun y ↦ subrepCoordEquiv (tracelessSymTensor d k) (E y) A) =
        fun y ↦ ∑ idx : Fin k → Fin d, u idx * (E y).1 idx := funext fun y ↦ hu (E y)
    rw [hfn]
    exact ContDiff.sum fun idx _ ↦ contDiff_const.mul (hE idx)
  simp only [gaussLawOp_apply, tracelessSymScalarKernel_apply, tracelessSymScalarChargeOp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hexp : (fun y : Space d ↦ (E y).1 idx) =
      fun y ↦ ∑ A : Fin (Module.finrank ℝ (tracelessSymTensor d k)),
        ((Module.finBasis ℝ (tracelessSymTensor d k)) A).1 idx *
          subrepCoordEquiv (tracelessSymTensor d k) (E y) A := by
    ext y
    let evalIdx : Tensor d k →ₗ[ℝ] ℝ := LinearMap.proj idx
    have h1 := (sum_dualCoordVec_mul_subrepCoordEquiv (tracelessSymTensor d k) evalIdx (E y)).symm
    simpa [evalIdx, dualCoordVec_apply] using h1
  rw [hexp, iteratedPartial_finset_sum_const_mul Finset.univ
    (fun A ↦ ((Module.finBasis ℝ (tracelessSymTensor d k)) A).1 idx)
    (fun A y ↦ subrepCoordEquiv (tracelessSymTensor d k) (E y) A) idx
    (fun A _ ↦ hcoord_cd A) x]

private lemma sum_coordMonomial_iteratedPartial_eq_polyToField {d k m : ℕ}
    (T : Tensor d (k + m)) (idx : Fin k → Fin d) (x : Space d) :
    (∑ j : Fin (k + m) → Fin d, T j * iteratedPartial d idx (coordMonomial j) x) =
      polyToField
        ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) (tensorToPoly T)) x := by
  rw [tensorToPoly_apply, ← foldrPderivLinearMap_apply, map_sum, polyToField_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, foldrPderivLinearMap_apply, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C, coordMonomial_eq_polyToField, iteratedPartial_polyToField,
    polyToField_apply]

private lemma subrepScalarKernel_annihilates_poly {d k m : ℕ}
    (W : Submodule ℝ (Tensor d k))
    (P : (Fin (k + m) → Fin d) → Fin 1 → ℝ)
    (hsym : ∀ a : Fin 1, (fun j ↦ P j a) ∈ symTensor d (k + m))
    (hZ : AnnihilatesImageZ (fun idx (_ : Fin 1) A ↦ ((Module.finBasis ℝ W) A).1 idx) P) :
    ∀ T ∈ W,
      (∑ idx : Fin k → Fin d,
        T idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q)
          (tensorToPoly (fun j ↦ P j 0)))) = 0 := by
  let Q : MvPolynomial (Fin d) ℝ := tensorToPoly (fun j ↦ P j 0)
  let B := Module.finBasis ℝ W
  have hbasis_ann : ∀ A : Fin (Module.finrank ℝ W),
      (∑ idx : Fin k → Fin d,
        (B A).1 idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)) = 0 := by
    intro A
    rw [← polyToField_eq_zero_iff]
    ext x
    have hvan := annihilatesImageZ_imp_deriv_vanish
      (fun idx (_ : Fin 1) A' ↦ (B A').1 idx) P hsym hZ A x
    simp only [Fin.sum_univ_one] at hvan
    have hrew :
        (∑ idx : Fin k → Fin d,
          ∑ j : Fin (k + m) → Fin d,
            P j 0 * (B A).1 idx * iteratedPartial d idx (coordMonomial j) x) =
        polyToField
          (∑ idx : Fin k → Fin d,
            (B A).1 idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)) x := by
      simp only [polyToField_apply, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have h1 := sum_coordMonomial_iteratedPartial_eq_polyToField (fun j ↦ P j 0) idx x
      rw [polyToField_apply] at h1
      rw [← h1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← hrew]
    exact hvan
  intro T hT
  have hT_exp : (⟨T, hT⟩ : W) = ∑ A, B.equivFun ⟨T, hT⟩ A • B A :=
    (B.sum_equivFun ⟨T, hT⟩).symm
  have hT_val : T = ∑ A, B.equivFun ⟨T, hT⟩ A • (B A).1 := by
    conv_lhs => change (⟨T, hT⟩ : W).1; rw [hT_exp]
    simp only [Submodule.coe_sum, SetLike.val_smul]
  rw [hT_val]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hswap :
      (∑ idx : Fin k → Fin d,
        (∑ A, B.equivFun ⟨T, hT⟩ A * (B A).1 idx) •
          ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)) =
      ∑ A, B.equivFun ⟨T, hT⟩ A •
        (∑ idx : Fin k → Fin d,
          (B A).1 idx • ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)) := by
    simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  rw [hswap]
  exact Finset.sum_eq_zero fun A _ ↦ by rw [hbasis_ann A, smul_zero]

/-- **`IsFractonic` classification of the traceless symmetric rank-$k$ scalar-charge theory
(`Section 3.1`, `eq. (26)`)**: for spatial dimension $d \ge 2$ and derivative order $k \ge 2$,
`tracelessSymScalarKernel d k` is fractonic (conserved dipole moments at $l = 1$, and zero
conserved moments for all $l > 2k - 2$). -/
theorem isFractonic_tracelessSymScalarKernel {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    IsFractonic (tracelessSymScalarKernel d k) := by
  rw [isFractonic_iff]
  refine ⟨?_, ⟨2 * k - 2, fun l hl P hP ↦ ?_⟩⟩
  · let i₀ : Fin d := ⟨0, by omega⟩
    let P₁ : (Fin 1 → Fin d) → Fin 1 → ℝ := fun j _ ↦ if j 0 = i₀ then 1 else 0
    have hsym₁ : ∀ a : Fin 1, (fun j ↦ P₁ j a) ∈ symTensor d 1 := fun _ σ j ↦ by
      have hσ : σ = 1 := Subsingleton.elim _ _
      subst hσ; rfl
    have hne₁ : ∃ j a, P₁ j a ≠ 0 := ⟨fun _ ↦ i₀, 0, by simp [P₁]⟩
    exact ⟨1, le_rfl, P₁,
      isConservedMomentProjector_of_lt (by omega : 1 < k)
        (tracelessSymScalarKernel d k) P₁ hsym₁ hne₁⟩
  · obtain ⟨m, rfl⟩ : ∃ m, l = k + m := ⟨l - k, by omega⟩
    rcases (isConservedMomentProjector_add_iff_annihilatesImageZ
      (tracelessSymScalarKernel d k) P).1 hP with ⟨hsym, ⟨j₀, a₀, hne⟩, hZ⟩
    have hZ' : AnnihilatesImageZ
        (fun idx (_ : Fin 1) A ↦ ((Module.finBasis ℝ (tracelessSymTensor d k)) A).1 idx) P := by
      unfold tracelessSymScalarKernel at hZ; exact hZ
    have hQ0 : tensorToPoly (fun j ↦ P j 0) = 0 :=
      tracelessSymScalarCharge_poly_eq_zero_of_gt hd (by omega) hl (tensorToPoly_isHomogeneous _)
        (subrepScalarKernel_annihilates_poly (tracelessSymTensor d k) P hsym hZ')
    have hP0 : (fun j ↦ P j 0) = 0 := by
      rw [← polyToSymTensor_tensorToPoly (hsym 0), hQ0, map_zero]
    have ha0 : a₀ = 0 := Subsingleton.elim _ _
    subst ha0
    exact hne (congrFun hP0 j₀)

/-- Intrinsic rank-2 `GaussKernel` on $\square^{\odot 2}$ (`symTensor d 2`) with scalar charge
($n_S = 1$) realizing Pretko's scalar-charge Gauss law $\partial_i \partial_j E^{ij} = \rho$
without trace constraint (`Table 1`, Model 1). -/
noncomputable def sym2ScalarKernel (d : ℕ) :
    GaussKernel d 2 (Module.finrank ℝ (symTensor d 2)) 1 :=
  fun idx _ A ↦ ((Module.finBasis ℝ (symTensor d 2)) A).1 idx

theorem sym2ScalarKernel_def (d : ℕ) :
    sym2ScalarKernel d = fun idx _ A ↦ ((Module.finBasis ℝ (symTensor d 2)) A).1 idx := by
  unfold sym2ScalarKernel; rfl

@[simp]
theorem sym2ScalarKernel_apply (d : ℕ) (idx : Fin 2 → Fin d) (a : Fin 1)
    (A : Fin (Module.finrank ℝ (symTensor d 2))) :
    sym2ScalarKernel d idx a A = ((Module.finBasis ℝ (symTensor d 2)) A).1 idx := by
  unfold sym2ScalarKernel; rfl

/-- On $C^2$ fields $E : \mathbb{R}^d \to \square^{\odot 2}$, `gaussLawOp` for the intrinsic kernel
`sym2ScalarKernel d` agrees with `sym2ScalarChargeOp d`. -/
theorem gaussLawOp_sym2ScalarKernel_eq {d : ℕ}
    (E : Space d → symTensor d 2)
    (hE : ∀ i j : Fin d, ContDiff ℝ 2 (fun y ↦ (E y).1 ![i, j]))
    (x : Space d) :
    gaussLawOp (sym2ScalarKernel d)
      (fun y ↦ subrepCoordEquiv (symTensor d 2) (E y)) x 0 =
      sym2ScalarChargeOp d (fun y ↦ (E y).1) x := by
  have hE_idx : ∀ idx : Fin 2 → Fin d, ContDiff ℝ 2 (fun y ↦ (E y).1 idx) := fun idx ↦ by
    have hidx : idx = ![idx 0, idx 1] := by ext r; fin_cases r <;> rfl
    rw [hidx]; exact hE (idx 0) (idx 1)
  have hcoord_cd : ∀ A : Fin (Module.finrank ℝ (symTensor d 2)),
      ContDiff ℝ 2 (fun y ↦ subrepCoordEquiv (symTensor d 2) (E y) A) := by
    intro A
    obtain ⟨u, hu⟩ := exists_tensor_dot_subrepCoordEquiv (symTensor d 2) A
    have hfn : (fun y ↦ subrepCoordEquiv (symTensor d 2) (E y) A) =
        fun y ↦ ∑ idx : Fin 2 → Fin d, u idx * (E y).1 idx := funext fun y ↦ hu (E y)
    rw [hfn]
    exact ContDiff.sum fun idx _ ↦ contDiff_const.mul (hE_idx idx)
  simp only [gaussLawOp_apply, sym2ScalarKernel_apply, sym2ScalarChargeOp_apply]
  rw [Finset.sum_comm]
  let pairEquiv : (Fin 2 → Fin d) ≃ Fin d × Fin d :=
    { toFun := fun idx ↦ (idx 0, idx 1)
      invFun := fun ⟨i, j⟩ ↦ ![i, j]
      left_inv := fun idx ↦ by ext r; fin_cases r <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← pairEquiv.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [pairEquiv, Equiv.coe_fn_symm_mk]
  have hexp : (fun y : Space d ↦ (E y).1 ![i, j]) =
      fun y ↦ ∑ A : Fin (Module.finrank ℝ (symTensor d 2)),
        ((Module.finBasis ℝ (symTensor d 2)) A).1 ![i, j] *
          subrepCoordEquiv (symTensor d 2) (E y) A := by
    ext y
    let evalIJ : Tensor d 2 →ₗ[ℝ] ℝ := LinearMap.proj ![i, j]
    have h1 := (sum_dualCoordVec_mul_subrepCoordEquiv (symTensor d 2) evalIJ (E y)).symm
    simpa [evalIJ, dualCoordVec_apply] using h1
  have hiter : iteratedPartial d ![i, j] (fun y ↦ (E y).1 ![i, j]) x =
      partialDeriv d i (partialDeriv d j (fun y ↦ (E y).1 ![i, j])) x := by
    simp [iteratedPartial_succ, iteratedPartial_zero]
  rw [← hiter, hexp, iteratedPartial_finset_sum_const_mul Finset.univ
    (fun A ↦ ((Module.finBasis ℝ (symTensor d 2)) A).1 ![i, j])
    (fun A y ↦ subrepCoordEquiv (symTensor d 2) (E y) A) ![i, j]
    (fun A _ ↦ hcoord_cd A) x]

/-- **`IsFractonic` classification of Pretko's rank-2 scalar-charge theory (`Table 1`, Model 1)**:
for any spatial dimension $d \ge 1$, `sym2ScalarKernel d` is fractonic (conserved dipole moments at
$l = 1$, and zero conserved moments for all $l > 1$). -/
theorem isFractonic_sym2ScalarKernel {d : ℕ} (hd : 1 ≤ d) :
    IsFractonic (sym2ScalarKernel d) := by
  rw [isFractonic_iff]
  refine ⟨?_, ⟨1, fun l hl P hP ↦ ?_⟩⟩
  · let i₀ : Fin d := ⟨0, hd⟩
    let P₁ : (Fin 1 → Fin d) → Fin 1 → ℝ := fun j _ ↦ if j 0 = i₀ then 1 else 0
    have hsym₁ : ∀ a : Fin 1, (fun j ↦ P₁ j a) ∈ symTensor d 1 := fun _ σ j ↦ by
      have hσ : σ = 1 := Subsingleton.elim _ _
      subst hσ; rfl
    have hne₁ : ∃ j a, P₁ j a ≠ 0 := ⟨fun _ ↦ i₀, 0, by simp [P₁]⟩
    exact ⟨1, le_rfl, P₁,
      isConservedMomentProjector_of_lt (by omega : 1 < 2) (sym2ScalarKernel d) P₁ hsym₁ hne₁⟩
  · obtain ⟨m, rfl⟩ : ∃ m, l = 2 + m := ⟨l - 2, by omega⟩
    rcases (isConservedMomentProjector_add_iff_annihilatesImageZ (sym2ScalarKernel d) P).1 hP with
      ⟨hsym, ⟨j₀, a₀, hne⟩, hZ⟩
    let Q : MvPolynomial (Fin d) ℝ := tensorToPoly (fun j ↦ P j 0)
    have hQ_hom : Q.IsHomogeneous (2 + m) := tensorToPoly_isHomogeneous _
    have hZ' : AnnihilatesImageZ
        (fun idx (_ : Fin 1) A ↦ ((Module.finBasis ℝ (symTensor d 2)) A).1 idx) P := by
      unfold sym2ScalarKernel at hZ; exact hZ
    have hsym_ann := subrepScalarKernel_annihilates_poly (symTensor d 2) P hsym hZ'
    have hpderiv2_zero : ∀ u v : Fin d, MvPolynomial.pderiv u (MvPolynomial.pderiv v Q) = 0 := by
      intro u v
      let Euv : Tensor d 2 := fun idx ↦ if idx = ![u, v] then 1 else 0
      let Tuv : Tensor d 2 := (2 : ℝ) • symmetrize Euv
      have hTuv_sym : Tuv ∈ symTensor d 2 := Submodule.smul_mem _ 2 (symmetrize_mem_symTensor Euv)
      have hTuv_eq : ∀ idx : Fin 2 → Fin d,
          Tuv idx = (if idx = ![u, v] then 1 else 0) + (if idx = ![v, u] then 1 else 0) := by
        intro idx
        have hidx : idx = ![idx 0, idx 1] := by ext r; fin_cases r <;> rfl
        rw [hidx]
        dsimp only [Tuv, Pi.smul_apply, smul_eq_mul]
        rw [symmetrize_rank2]
        dsimp only [Euv]
        have hswap_ite :
            (if (![idx 1, idx 0] : Fin 2 → Fin d) = ![u, v] then (1 : ℝ) else 0) =
              if (![idx 0, idx 1] : Fin 2 → Fin d) = ![v, u] then 1 else 0 := by
          by_cases h1 : (![idx 1, idx 0] : Fin 2 → Fin d) = ![u, v] <;>
            by_cases h2 : (![idx 0, idx 1] : Fin 2 → Fin d) = ![v, u]
          · simp [h1, h2]
          · exfalso; apply h2
            refine funext fun r ↦ ?_
            fin_cases r
            · exact congrFun h1 1
            · exact congrFun h1 0
          · exfalso; apply h1
            refine funext fun r ↦ ?_
            fin_cases r
            · exact congrFun h2 1
            · exact congrFun h2 0
          · simp [h1, h2]
        rw [hswap_ite]
        ring
      have h0 := hsym_ann Tuv hTuv_sym
      simp_rw [hTuv_eq, add_smul] at h0
      rw [Finset.sum_add_distrib] at h0
      have hs1 :
          (∑ idx : Fin 2 → Fin d,
            (if idx = ![u, v] then (1 : ℝ) else 0) •
              ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)) =
          MvPolynomial.pderiv u (MvPolynomial.pderiv v Q) := by
        rw [Finset.sum_eq_single ![u, v]
          (fun idx _ hne' ↦ by simp [hne'])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp
      have hs2 :
          (∑ idx : Fin 2 → Fin d,
            (if idx = ![v, u] then (1 : ℝ) else 0) •
              ((List.ofFn idx).foldr (fun i q ↦ MvPolynomial.pderiv i q) Q)) =
          MvPolynomial.pderiv u (MvPolynomial.pderiv v Q) := by
        rw [Finset.sum_eq_single ![v, u]
          (fun idx _ hne' ↦ by simp [hne'])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp [MvPolynomial.pderiv_comm v u]
      rw [hs1, hs2, ← two_smul ℝ] at h0
      exact smul_right_injective (MvPolynomial (Fin d) ℝ) (by norm_num : (2 : ℝ) ≠ 0)
        (h0.trans (smul_zero (2 : ℝ)).symm)
    have hpderiv1_zero : ∀ v : Fin d, MvPolynomial.pderiv v Q = 0 := by
      intro v
      have hv_hom : (MvPolynomial.pderiv v Q).IsHomogeneous (m + 1) := by
        simpa [Nat.add_comm 2 m] using hQ_hom.pderiv (i := v)
      have heuler1 :
          ∑ u : Fin d, MvPolynomial.X (R := ℝ) u *
            MvPolynomial.pderiv u (MvPolynomial.pderiv v Q) =
          ((m + 1 : ℕ) : ℝ) • MvPolynomial.pderiv v Q := by
        simpa [MvPolynomial.smul_eq_C_mul, map_ofNat] using hv_hom.sum_X_mul_pderiv
      simp only [hpderiv2_zero, mul_zero, Finset.sum_const_zero] at heuler1
      exact smul_right_injective (MvPolynomial (Fin d) ℝ) (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0)
        (heuler1.symm.trans (smul_zero _).symm)
    have hQ0 : Q = 0 := by
      have heuler0 :
          ∑ v : Fin d, MvPolynomial.X (R := ℝ) v * MvPolynomial.pderiv v Q =
          ((2 + m : ℕ) : ℝ) • Q := by
        simpa [MvPolynomial.smul_eq_C_mul, map_ofNat] using hQ_hom.sum_X_mul_pderiv
      simp only [hpderiv1_zero, mul_zero, Finset.sum_const_zero] at heuler0
      exact smul_right_injective (MvPolynomial (Fin d) ℝ) (by positivity : ((2 + m : ℕ) : ℝ) ≠ 0)
        (heuler0.symm.trans (smul_zero _).symm)
    have hP0 : (fun j ↦ P j 0) = 0 := by
      rw [← polyToSymTensor_tensorToPoly (hsym 0)]
      change polyToSymTensor Q = 0
      rw [hQ0, map_zero]
    have ha0 : a₀ = 0 := Subsingleton.elim _ _
    subst ha0
    exact hne (congrFun hP0 j₀)

end Papers.arxiv_2410_11678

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

public import Papers.arxiv_2410_11678.SubrepKernels

/-!
# Conformal Killing Polynomials (`Section 3.2`, `eq. (27)`)

This module formalizes rank-2 symmetry and trace helpers, polynomial integration by parts for
vector-charge Gauss laws, and the conformal Killing polynomial classification of Section 3.2
(`eqs. (27)–(28)`) of Erica Bertolini and Hyungrok Kim, *"Strings as Hyper-Fractons"*
(`arXiv:2410.11678v1`), proved under standard Lean axioms:

* **Rank-2 symmetry/trace and polynomial integration by parts**: `sym2_sym`,
  `tracelessSym2_sym`, `tracelessSym2_trace`, `integral_sum_polyToField_mul_div`, and
  `integral_sum_polyToField_mul_div_eq_zero`.
* **Conformal Killing polynomial characterization (`eq. (27)`)**: `IsConformalKillingPoly`,
  `isConformalKillingPoly_iff`, and equivalence with $\square^{\vee 2}$-annihilation
  (`annihilates_tracelessSym2_iff_isConformalKillingPoly`).
* **Explicit homogeneous solution spaces at degrees $l = 0, 1, 2$ (`eqs. (28a)–(28d)`)**:
  `isConformalKillingPoly_deg0_iff`, `isConformalKillingPoly_deg1_iff`,
  `isConformalKillingPoly_deg2_iff`, together with the linear and quadratic solution families
  `isConformalKillingPoly_of_linear`, `isConformalKillingPoly_of_quad`, and the Hessian
  identities `conformalKilling_hessian` and `conformalKilling_pderiv_pderiv_div_eq_zero`.

## Source correspondence

* Section 3.2 (`forme-frattoniche2.tex`, lines 266–298): `eqs. (27)–(28)`.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. Rank-2 symmetry/trace helpers and polynomial integration by parts -/

/-- Symmetry of components `T ![i, j] = T ![j, i]` for `T ∈ symTensor d 2`. -/
lemma sym2_sym {d : ℕ} {T : Tensor d 2} (hT : T ∈ symTensor d 2) (i j : Fin d) :
    T ![i, j] = T ![j, i] := by
  have heq : (![j, i] : Fin 2 → Fin d) ∘ Equiv.swap (0 : Fin 2) 1 = ![i, j] := by
    ext r; fin_cases r <;> rfl
  rw [← heq]
  exact hT (Equiv.swap 0 1) ![j, i]

/-- Symmetry of components `T ![i, j] = T ![j, i]` for `T ∈ tracelessSymTensor d 2`. -/
lemma tracelessSym2_sym {d : ℕ} {T : Tensor d 2} (hT : T ∈ tracelessSymTensor d 2)
    (i j : Fin d) : T ![i, j] = T ![j, i] :=
  sym2_sym hT.1 i j

/-- Vanishing of the trace `∑ i, T ![i, i] = 0` for `T ∈ tracelessSymTensor d 2`. -/
lemma tracelessSym2_trace {d : ℕ} {T : Tensor d 2} (hT : T ∈ tracelessSymTensor d 2) :
    (∑ i : Fin d, T ![i, i]) = 0 := by
  have h0 := congrFun (mem_tracelessSymTensor_add_two_iff.1 hT).2 Fin.elim0
  simp only [traceContract_apply, Pi.zero_apply] at h0
  have hcons : ∀ i : Fin d, (Fin.cons i (Fin.cons i Fin.elim0) : Fin 2 → Fin d) = ![i, i] := by
    intro i; ext r; fin_cases r <;> rfl
  simp_rw [hcons] at h0
  exact h0

/-- Integration by parts for a $d$-tuple of polynomials `M` paired with the divergence of a
compactly supported $C^1$ rank-2 tensor field `E`. -/
lemma integral_sum_polyToField_mul_div {d : ℕ} (E : Space d → Tensor d 2)
    (hE_smooth : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ E x ![i, j]))
    (hE_supp : ∀ i j : Fin d, HasCompactSupport (fun x ↦ E x ![i, j]))
    (M : Fin d → MvPolynomial (Fin d) ℝ) :
    (∫ x : Space d,
      ∑ j : Fin d, polyToField (M j) x *
        ∑ i : Fin d, partialDeriv d i (fun y ↦ E y ![i, j]) x) =
    -∫ x : Space d,
      polyToField (∑ i : Fin d, ∑ j : Fin d, E x ![i, j] • MvPolynomial.pderiv i (M j)) x := by
  have hint1 : ∀ i j : Fin d,
      MeasureTheory.Integrable
        (fun x : Space d ↦ polyToField (M j) x * partialDeriv d i (fun y ↦ E y ![i, j]) x) := by
    intro i j
    have hd_cont : Continuous (partialDeriv d i (fun y ↦ E y ![i, j])) := by
      rw [partialDeriv_def]
      exact ((hE_smooth i j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hd_supp : HasCompactSupport (partialDeriv d i (fun y ↦ E y ![i, j])) := by
      simpa [iteratedPartial_succ, iteratedPartial_zero] using
        hasCompactSupport_iteratedPartial ![i] (hE_supp i j)
    exact ((differentiable_polyToField _).continuous.mul hd_cont).integrable_of_hasCompactSupport
      hd_supp.mul_left
  have hint2 : ∀ i j : Fin d,
      MeasureTheory.Integrable
        (fun x : Space d ↦ polyToField (MvPolynomial.pderiv i (M j)) x * E x ![i, j]) :=
    fun i j ↦
      ((differentiable_polyToField _).continuous.mul
        (hE_smooth i j).continuous).integrable_of_hasCompactSupport (hE_supp i j).mul_left
  simp_rw [Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun j _ ↦
    MeasureTheory.integrable_finsetSum (s := Finset.univ) fun i _ ↦ hint1 i j]
  simp_rw [MeasureTheory.integral_finsetSum (s := Finset.univ) fun i _ ↦ hint1 i _]
  have hibp : ∀ j i : Fin d,
      (∫ x : Space d, polyToField (M j) x * partialDeriv d i (fun y ↦ E y ![i, j]) x) =
        -∫ x : Space d, polyToField (MvPolynomial.pderiv i (M j)) x * E x ![i, j] := by
    intro j i
    rw [integral_mul_partialDeriv_eq_neg i
      ((contDiff_polyToField _).of_le le_top) (hE_smooth i j) (hE_supp i j),
      partialDeriv_polyToField]
  simp_rw [hibp, Finset.sum_neg_distrib]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  have hinner : ∀ i : Fin d,
      (∑ j : Fin d, ∫ x : Space d, polyToField (MvPolynomial.pderiv i (M j)) x * E x ![i, j]) =
        ∫ x : Space d, ∑ j : Fin d,
          polyToField (MvPolynomial.pderiv i (M j)) x * E x ![i, j] := fun i ↦
    (MeasureTheory.integral_finsetSum (s := Finset.univ) fun j _ ↦ hint2 i j).symm
  have houter :
      (∑ i : Fin d, -∫ x : Space d, ∑ j : Fin d,
        polyToField (MvPolynomial.pderiv i (M j)) x * E x ![i, j]) =
      -∫ x : Space d, ∑ i : Fin d, ∑ j : Fin d,
        polyToField (MvPolynomial.pderiv i (M j)) x * E x ![i, j] := by
    rw [Finset.sum_neg_distrib,
      ← MeasureTheory.integral_finsetSum (s := Finset.univ) fun i _ ↦
        MeasureTheory.integrable_finsetSum (s := Finset.univ) fun j _ ↦ hint2 i j]
  simp_rw [hinner]
  rw [houter]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [polyToField_apply, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Vanishing of the integrated polynomial contraction with `∑ i, ∂_i E^{ij}` whenever `E`
pointwise annihilates `(∂_i M_j)`. -/
lemma integral_sum_polyToField_mul_div_eq_zero {d : ℕ} (E : Space d → Tensor d 2)
    (hE_smooth : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ E x ![i, j]))
    (hE_supp : ∀ i j : Fin d, HasCompactSupport (fun x ↦ E x ![i, j]))
    (M : Fin d → MvPolynomial (Fin d) ℝ)
    (hann : ∀ x : Space d,
      (∑ i : Fin d, ∑ j : Fin d, E x ![i, j] • MvPolynomial.pderiv i (M j)) = 0) :
    (∫ x : Space d,
      ∑ j : Fin d, polyToField (M j) x *
        ∑ i : Fin d, partialDeriv d i (fun y ↦ E y ![i, j]) x) = 0 := by
  rw [integral_sum_polyToField_mul_div E hE_smooth hE_supp M]
  simp [hann]

/-! ### 2. Conformal Killing polynomial characterization (`eq. (27)`) for $l = 0, 1, 2$ -/

/-- Polynomial conformal Killing equation (cleared of $1/d$):
$d (\partial_i M_j + \partial_j M_i) = 2 \delta_{ij} \sum_m \partial_m M_m$, representing the
cokernel condition $\partial_{\langle i} M_{j\rangle} = 0$ for $\partial_i E^{\langle ij\rangle}
= \rho^j$ (`Section 3.2`, `eq. (27)`). -/
def IsConformalKillingPoly {d : ℕ} (M : Fin d → MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ i j : Fin d,
    (d : ℝ) • (MvPolynomial.pderiv i (M j) + MvPolynomial.pderiv j (M i)) =
      if i = j then (2 : ℝ) • ∑ m : Fin d, MvPolynomial.pderiv m (M m) else 0

@[simp]
theorem isConformalKillingPoly_iff {d : ℕ} {M : Fin d → MvPolynomial (Fin d) ℝ} :
    IsConformalKillingPoly M ↔
      ∀ i j : Fin d,
        (d : ℝ) • (MvPolynomial.pderiv i (M j) + MvPolynomial.pderiv j (M i)) =
          if i = j then (2 : ℝ) • ∑ m : Fin d, MvPolynomial.pderiv m (M m) else 0 := by
  unfold IsConformalKillingPoly; rfl

/-- A $d$-tuple of polynomials $M$ annihilates all contractions $\sum_{i,j} T^{ij} \partial_i M_j$
against traceless symmetric 2-tensors $T \in \square^{\vee 2}$ if and only if $M$ satisfies
`IsConformalKillingPoly M`. -/
theorem annihilates_tracelessSym2_iff_isConformalKillingPoly {d : ℕ}
    (M : Fin d → MvPolynomial (Fin d) ℝ) :
    (∀ T ∈ tracelessSymTensor d 2,
      (∑ i : Fin d, ∑ j : Fin d, T ![i, j] • MvPolynomial.pderiv i (M j)) = 0) ↔
    IsConformalKillingPoly M := by
  rw [isConformalKillingPoly_iff]
  cases d with
  | zero =>
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ _ _ ↦ by simp⟩
  | succ d' =>
    have : NeZero (d' + 1) := ⟨Nat.succ_ne_zero d'⟩
    have hd_ne : ((d' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine ⟨fun hann i₀ j₀ ↦ ?_, fun hCK T hT ↦ ?_⟩
    · let Eij : Tensor (d' + 1) 2 := fun idx ↦
        if idx 0 = i₀ ∧ idx 1 = j₀ then 1 else 0
      let Tij : Tensor (d' + 1) 2 :=
        (2 * ((d' + 1 : ℕ) : ℝ)) • tracelessSym2 (d' + 1) Eij
      have hTij_mem : Tij ∈ tracelessSymTensor (d' + 1) 2 :=
        Submodule.smul_mem _ _ (tracelessSym2_mem Eij)
      have hTij_val : ∀ i j : Fin (d' + 1),
          Tij ![i, j] =
            ((d' + 1 : ℕ) : ℝ) *
              ((if i = i₀ ∧ j = j₀ then 1 else 0) + (if j = i₀ ∧ i = j₀ then 1 else 0)) -
              (if i = j then 2 * (if i₀ = j₀ then 1 else 0) else 0) := by
        intro i j
        dsimp only [Tij, Pi.smul_apply, smul_eq_mul]
        rw [tracelessSym2_apply, symmetrize_rank2]
        have htr : (∑ a : Fin (d' + 1), Eij ![a, a]) = if i₀ = j₀ then 1 else 0 := by
          by_cases hij : i₀ = j₀
          · subst hij
            rw [Finset.sum_eq_single i₀
              (fun a _ ha ↦ by simp [Eij, ha])
              (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
            simp [Eij]
          · simp only [hij, ↓reduceIte]
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            simp only [Eij, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            split_ifs with h
            · exact absurd (h.1.symm.trans h.2) hij
            · rfl
        rw [htr]
        simp only [Eij, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hmul : ((d' + 1 : ℕ) : ℝ) * (((d' + 1 : ℕ) : ℝ))⁻¹ = 1 :=
            mul_inv_cancel₀ hd_ne
          linear_combination -2 * (if i₀ = j₀ then (1 : ℝ) else 0) * hmul
        · simp only [hij, ↓reduceIte]
          ring
      have h0 := hann Tij hTij_mem
      simp_rw [hTij_val, sub_smul, Finset.sum_sub_distrib] at h0
      have hs1 :
          (∑ i : Fin (d' + 1), ∑ j : Fin (d' + 1),
            (((d' + 1 : ℕ) : ℝ) *
              ((if i = i₀ ∧ j = j₀ then 1 else 0) + (if j = i₀ ∧ i = j₀ then 1 else 0))) •
              MvPolynomial.pderiv i (M j)) =
          ((d' + 1 : ℕ) : ℝ) •
            (MvPolynomial.pderiv i₀ (M j₀) + MvPolynomial.pderiv j₀ (M i₀)) := by
        simp_rw [mul_smul, ← Finset.smul_sum, add_smul, Finset.sum_add_distrib]
        congr 1
        have ha :
            (∑ x : Fin (d' + 1), ∑ j : Fin (d' + 1),
              (if x = i₀ ∧ j = j₀ then (1 : ℝ) else 0) • MvPolynomial.pderiv x (M j)) =
            MvPolynomial.pderiv i₀ (M j₀) := by
          rw [Finset.sum_eq_single i₀
            (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
            (fun hm ↦ absurd (Finset.mem_univ i₀) hm),
            Finset.sum_eq_single j₀
              (fun j _ hj ↦ by simp [hj])
              (fun hm ↦ absurd (Finset.mem_univ j₀) hm)]
          simp
        have hb :
            (∑ x : Fin (d' + 1), ∑ j : Fin (d' + 1),
              (if j = i₀ ∧ x = j₀ then (1 : ℝ) else 0) • MvPolynomial.pderiv x (M j)) =
            MvPolynomial.pderiv j₀ (M i₀) := by
          rw [Finset.sum_eq_single j₀
            (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
            (fun hm ↦ absurd (Finset.mem_univ j₀) hm),
            Finset.sum_eq_single i₀
              (fun j _ hj ↦ by simp [hj])
              (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
          simp
        rw [ha, hb]
      have hs2 :
          (∑ i : Fin (d' + 1), ∑ j : Fin (d' + 1),
            (if i = j then 2 * (if i₀ = j₀ then (1 : ℝ) else 0) else 0) •
              MvPolynomial.pderiv i (M j)) =
          if i₀ = j₀ then (2 : ℝ) • ∑ m : Fin (d' + 1), MvPolynomial.pderiv m (M m) else 0 := by
        have hdiag : ∀ i : Fin (d' + 1),
            (∑ j : Fin (d' + 1),
              (if i = j then 2 * (if i₀ = j₀ then (1 : ℝ) else 0) else 0) •
                MvPolynomial.pderiv i (M j)) =
            (2 * (if i₀ = j₀ then (1 : ℝ) else 0)) • MvPolynomial.pderiv i (M i) := fun i ↦ by
          rw [Finset.sum_eq_single i
            (fun j _ hj ↦ by simp [hj.symm])
            (fun hm ↦ absurd (Finset.mem_univ i) hm)]
          simp
        simp_rw [hdiag, ← Finset.smul_sum]
        split_ifs <;> simp
      rw [hs1, hs2] at h0
      exact sub_eq_zero.1 h0
    · let S := ∑ i : Fin (d' + 1), ∑ j : Fin (d' + 1), T ![i, j] • MvPolynomial.pderiv i (M j)
      change S = 0
      apply smul_right_injective (MvPolynomial (Fin (d' + 1)) ℝ)
        (by positivity : (2 * ((d' + 1 : ℕ) : ℝ)) ≠ 0)
      dsimp only
      rw [smul_zero]
      have hswap : S =
          ∑ i : Fin (d' + 1), ∑ j : Fin (d' + 1), T ![i, j] • MvPolynomial.pderiv j (M i) := by
        dsimp only [S]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [tracelessSym2_sym hT j i]
      have h2S : (2 : ℝ) • S =
          ∑ i : Fin (d' + 1), ∑ j : Fin (d' + 1),
            T ![i, j] • (MvPolynomial.pderiv i (M j) + MvPolynomial.pderiv j (M i)) := by
        rw [two_smul]
        nth_rw 2 [hswap]
        dsimp only [S]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ (smul_add _ _ _).symm
      rw [mul_comm, mul_smul, h2S, Finset.smul_sum]
      simp_rw [Finset.smul_sum, smul_comm (((d' + 1 : ℕ) : ℝ)), hCK]
      have hdiag : ∀ i : Fin (d' + 1),
          (∑ j : Fin (d' + 1),
            T ![i, j] •
              (if i = j then (2 : ℝ) • ∑ m : Fin (d' + 1), MvPolynomial.pderiv m (M m) else 0)) =
          T ![i, i] • ((2 : ℝ) • ∑ m : Fin (d' + 1), MvPolynomial.pderiv m (M m)) := fun i ↦ by
        rw [Finset.sum_eq_single i
          (fun j _ hj ↦ by simp [hj.symm])
          (fun hm ↦ absurd (Finset.mem_univ i) hm)]
        simp
      simp_rw [hdiag, ← Finset.sum_smul, tracelessSym2_trace hT, zero_smul]

/-- **Degree-0 conformal Killing polynomials (`eq. (28a)`)**: a $d$-tuple $M$ is homogeneous of
degree $0$ and satisfies `IsConformalKillingPoly M` if and only if every component $M_k$ is a
constant polynomial. -/
theorem isConformalKillingPoly_deg0_iff {d : ℕ} (M : Fin d → MvPolynomial (Fin d) ℝ) :
    ((∀ k : Fin d, (M k).IsHomogeneous 0) ∧ IsConformalKillingPoly M) ↔
      ∃ c : Fin d → ℝ, ∀ k : Fin d, M k = MvPolynomial.C (c k) := by
  refine ⟨fun ⟨hhom, _⟩ ↦ ⟨fun k ↦ (M k).coeff 0, fun k ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · have hk := hhom k
    rwa [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hk
  · rw [hc k]
    exact @MvPolynomial.isHomogeneous_C (Fin d) ℝ _ (c k)
  · rw [isConformalKillingPoly_iff]
    intro i j
    simp [hc]

/-- Every linear polynomial vector field `k ↦ α X_k + ∑ j, ω k j X_j` with skew-symmetric `ω`
satisfies `IsConformalKillingPoly`. -/
lemma isConformalKillingPoly_of_linear {d : ℕ} (α : ℝ) (ω : Fin d → Fin d → ℝ)
    (hω : ∀ i j : Fin d, ω i j = -ω j i) :
    IsConformalKillingPoly
      (fun k : Fin d ↦ α • MvPolynomial.X k + ∑ j : Fin d, ω k j • MvPolynomial.X j) := by
  rw [isConformalKillingPoly_iff]
  let M : Fin d → MvPolynomial (Fin d) ℝ :=
    fun k ↦ α • MvPolynomial.X k + ∑ j : Fin d, ω k j • MvPolynomial.X j
  change ∀ i j : Fin d,
    (d : ℝ) • (MvPolynomial.pderiv i (M j) + MvPolynomial.pderiv j (M i)) =
      if i = j then (2 : ℝ) • ∑ m : Fin d, MvPolynomial.pderiv m (M m) else 0
  have hpderiv_M : ∀ r k : Fin d,
      MvPolynomial.pderiv r (M k) = MvPolynomial.C ((if k = r then α else 0) + ω k r) := by
    intro r k
    dsimp only [M]
    rw [map_add, Derivation.map_smul, map_sum]
    simp only [Derivation.map_smul, MvPolynomial.pderiv_X, Pi.single_apply]
    have hsum :
        (∑ x : Fin d, ω k x • (if x = r then (1 : MvPolynomial (Fin d) ℝ) else 0)) =
          MvPolynomial.C (ω k r) := by
      rw [Finset.sum_eq_single r
        (fun x _ hxr ↦ by simp [hxr])
        (fun hm ↦ absurd (Finset.mem_univ r) hm)]
      simp [MvPolynomial.smul_eq_C_mul]
    rw [hsum, MvPolynomial.C_add]
    split_ifs <;> simp [MvPolynomial.smul_eq_C_mul]
  have hdiag_ω : ∀ m : Fin d, ω m m = 0 := fun m ↦ by have := hω m m; linarith
  have hdiag_M : ∀ m : Fin d, MvPolynomial.pderiv m (M m) = MvPolynomial.C α := fun m ↦ by
    rw [hpderiv_M m m, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), hdiag_ω m, add_zero]
  intro i j
  simp_rw [hdiag_M]
  rw [hpderiv_M i j, hpderiv_M j i]
  have hdiv : (∑ _m : Fin d, MvPolynomial.C (σ := Fin d) α) = MvPolynomial.C ((d : ℝ) * α) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← map_nsmul, nsmul_eq_mul]
  rw [hdiv, ← map_add, MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, MvPolynomial.smul_eq_C_mul, ← MvPolynomial.C_mul]
    exact congrArg MvPolynomial.C (by simp [hdiag_ω i]; ring)
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    rw [hω j i]
    simp

/-- **Degree-1 conformal Killing polynomials (`eqs. (28b)–(28c)`)**: for $d \ge 1$, a $d$-tuple
$M$ is homogeneous of degree $1$ and satisfies `IsConformalKillingPoly M` if and only if
$M_k(X) = \alpha X_k + \sum_j \omega_{kj} X_j$ with $\omega_{ij} = -\omega_{ji}$ (the dilation and
$\mathfrak{so}(d)$ rotation generators dual to $Q^{(1)}$ and $Q^{(1')ij}$). -/
theorem isConformalKillingPoly_deg1_iff {d : ℕ} (hd : 1 ≤ d)
    (M : Fin d → MvPolynomial (Fin d) ℝ) :
    ((∀ k : Fin d, (M k).IsHomogeneous 1) ∧ IsConformalKillingPoly M) ↔
      ∃ (α : ℝ) (ω : Fin d → Fin d → ℝ),
        (∀ i j : Fin d, ω i j = -ω j i) ∧
        ∀ k : Fin d,
          M k = α • MvPolynomial.X k + ∑ j : Fin d, ω k j • MvPolynomial.X j := by
  refine ⟨fun ⟨hhom, hCK⟩ ↦ ?_, fun ⟨α, ω, hω, hM⟩ ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · rw [isConformalKillingPoly_iff] at hCK
    let A : Fin d → Fin d → ℝ := fun k j ↦ MvPolynomial.eval 0 (MvPolynomial.pderiv j (M k))
    have hpderiv_eq : ∀ k j : Fin d, MvPolynomial.pderiv j (M k) = MvPolynomial.C (A k j) := by
      intro k j
      have hp0 : (MvPolynomial.pderiv j (M k)).IsHomogeneous 0 := (hhom k).pderiv
      rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp0
      have hev := congrArg (MvPolynomial.eval 0) hp0
      simp only [MvPolynomial.eval_C] at hev
      rw [hp0, ← hev]
    have hM_lin : ∀ k : Fin d, M k = ∑ j : Fin d, A k j • MvPolynomial.X j := by
      intro k
      have heuler : ∑ j : Fin d, MvPolynomial.X (R := ℝ) j * MvPolynomial.pderiv j (M k) =
          M k := by simpa using (hhom k).sum_X_mul_pderiv
      rw [← heuler]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [hpderiv_eq k j, MvPolynomial.smul_eq_C_mul, mul_comm]
    have hA_ck : ∀ i j : Fin d,
        (d : ℝ) * (A j i + A i j) = if i = j then 2 * ∑ m : Fin d, A m m else 0 := by
      intro i j
      have h := congrArg (MvPolynomial.eval 0) (hCK i j)
      simp only [hpderiv_eq, MvPolynomial.smul_eq_C_mul, map_mul, map_add,
        MvPolynomial.eval_C] at h
      split_ifs at h with hij <;> simpa [hij] using h
    let α : ℝ := ((d : ℝ))⁻¹ * ∑ m : Fin d, A m m
    let ω : Fin d → Fin d → ℝ := fun k j ↦ (2 : ℝ)⁻¹ * (A k j - A j k)
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    refine ⟨α, ω, fun i j ↦ by dsimp only [ω]; ring, fun k ↦ ?_⟩
    have hA_split : ∀ j : Fin d, A k j = (if k = j then α else 0) + ω k j := by
      intro j
      have hsym := hA_ck k j
      dsimp only [α, ω]
      split_ifs at hsym with hkj
      · subst hkj
        rw [ite_eq_left_iff.2 (fun h ↦ (h rfl).elim)]
        have h1 : A k k + A k k = ((d : ℝ))⁻¹ * (2 * ∑ m : Fin d, A m m) := by
          apply mul_left_cancel₀ hd_ne
          rw [hsym, ← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
        linarith
      · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hkj), zero_add]
        have h1 : A j k + A k j = 0 := (mul_eq_zero.1 hsym).resolve_left hd_ne
        linarith
    rw [hM_lin k]
    simp_rw [hA_split, add_smul]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [hjk.symm])
      (fun hm ↦ absurd (Finset.mem_univ k) hm)]
    simp
  · rw [hM k, ← MvPolynomial.mem_homogeneousSubmodule]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ α
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℝ k)))
      (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (ω k j)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℝ j)))
  · rw [funext hM]
    exact isConformalKillingPoly_of_linear α ω hω

/-- Every quadratic special conformal vector field
`k ↦ b k • normSq - 2 • (X k * ∑ j, b j • X j)` satisfies `IsConformalKillingPoly`. -/
lemma isConformalKillingPoly_of_quad {d : ℕ} (b : Fin d → ℝ) :
    IsConformalKillingPoly (fun k : Fin d ↦
      b k • MvPolynomial.normSq (Fin d) ℝ -
        (2 : ℝ) • (MvPolynomial.X k * ∑ j : Fin d, b j • MvPolynomial.X j)) := by
  rw [isConformalKillingPoly_iff]
  let L : MvPolynomial (Fin d) ℝ := ∑ m : Fin d, b m • MvPolynomial.X m
  let M : Fin d → MvPolynomial (Fin d) ℝ :=
    fun k ↦ b k • MvPolynomial.normSq (Fin d) ℝ - (2 : ℝ) • (MvPolynomial.X k * L)
  change ∀ i j : Fin d,
    (d : ℝ) • (MvPolynomial.pderiv i (M j) + MvPolynomial.pderiv j (M i)) =
      if i = j then (2 : ℝ) • ∑ m : Fin d, MvPolynomial.pderiv m (M m) else 0
  have hpderiv_M : ∀ r k : Fin d,
      MvPolynomial.pderiv r (M k) =
        (2 * b k) • MvPolynomial.X r -
          (2 : ℝ) • ((if k = r then L else 0) + b r • MvPolynomial.X k) := by
    intro r k
    dsimp only [M]
    rw [map_sub, Derivation.map_smul, MvPolynomial.pderiv_normSq, Derivation.map_smul,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    have hL_deriv : MvPolynomial.pderiv r L = MvPolynomial.C (b r) := by
      dsimp only [L]
      rw [map_sum]
      simp only [Derivation.map_smul, MvPolynomial.pderiv_X, Pi.single_apply]
      rw [Finset.sum_eq_single r
        (fun x _ hxr ↦ by simp [hxr])
        (fun hm ↦ absurd (Finset.mem_univ r) hm)]
      simp [MvPolynomial.smul_eq_C_mul]
    rw [hL_deriv]
    change b k • (2 * MvPolynomial.X r) -
      (2 : ℝ) • ((if k = r then (1 : MvPolynomial (Fin d) ℝ) else 0) * L +
        MvPolynomial.X k * MvPolynomial.C (b r)) = _
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_ofNat]
    split_ifs <;> ring
  have hdiag_M : ∀ m : Fin d, MvPolynomial.pderiv m (M m) = -((2 : ℝ) • L) := by
    intro m
    rw [hpderiv_M m m, ite_eq_left_iff.2 (fun h ↦ (h rfl).elim)]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_ofNat]
    ring
  intro i j
  simp_rw [hdiag_M]
  rw [hpderiv_M i j, hpderiv_M j i]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.2 (fun h ↦ (h rfl).elim), ite_eq_left_iff.2 (fun h ↦ (h rfl).elim),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_ofNat]
    ring
  · have hji : j ≠ i := Ne.symm hij
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij), ite_eq_right_iff.2 (fun h ↦ absurd h hji),
      ite_eq_right_iff.2 (fun h ↦ absurd h hij)]
    simp only [zero_add, MvPolynomial.smul_eq_C_mul, map_mul, map_ofNat]
    ring

/-- Hessian identity for a conformal Killing polynomial tuple `M` in terms of derivatives of the
divergence `∑ m, ∂_m M_m`. -/
lemma conformalKilling_hessian {d : ℕ} {M : Fin d → MvPolynomial (Fin d) ℝ}
    (hCK : IsConformalKillingPoly M) (i j k : Fin d) :
    let divM : MvPolynomial (Fin d) ℝ := ∑ m : Fin d, MvPolynomial.pderiv m (M m)
    (d : ℝ) • MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k)) =
      (if j = k then MvPolynomial.pderiv i divM else 0) +
        (if i = k then MvPolynomial.pderiv j divM else 0) -
        (if i = j then MvPolynomial.pderiv k divM else 0) := by
  rw [isConformalKillingPoly_iff] at hCK
  dsimp only
  let divM : MvPolynomial (Fin d) ℝ := ∑ m : Fin d, MvPolynomial.pderiv m (M m)
  have h1 := congrArg (MvPolynomial.pderiv i) (hCK j k)
  have h2 := congrArg (MvPolynomial.pderiv j) (hCK i k)
  have h3 := congrArg (MvPolynomial.pderiv k) (hCK i j)
  simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, map_add] at h1 h2 h3
  have hc1 := MvPolynomial.pderiv_comm j i (M k)
  have hc2 := MvPolynomial.pderiv_comm i k (M j)
  have hc3 := MvPolynomial.pderiv_comm j k (M i)
  have hcomb :
      (d : ℝ) • MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k)) +
        (d : ℝ) • MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k)) =
      MvPolynomial.pderiv i (if j = k then (2 : ℝ) • divM else 0) +
        MvPolynomial.pderiv j (if i = k then (2 : ℝ) • divM else 0) -
        MvPolynomial.pderiv k (if i = j then (2 : ℝ) • divM else 0) := by
    dsimp only [divM]
    simp only [MvPolynomial.smul_eq_C_mul] at h1 h2 h3 ⊢
    rw [← h1, ← h2, ← h3, hc1, hc2, hc3]
    ring
  apply smul_right_injective (MvPolynomial (Fin d) ℝ) (by norm_num : (2 : ℝ) ≠ 0)
  dsimp only
  rw [two_smul ℝ, hcomb]
  have hterm : ∀ (p q r : Fin d),
      MvPolynomial.pderiv r (if p = q then (2 : ℝ) • divM else 0) =
        (2 : ℝ) • (if p = q then MvPolynomial.pderiv r divM else 0) := by
    intro p q r; split_ifs <;> simp [MvPolynomial.smul_eq_C_mul]
  rw [hterm j k i, hterm i k j, hterm i j k, ← smul_add, ← smul_sub]

/-- For `d ≥ 3`, all second partial derivatives of the divergence `∑ m, ∂_m M_m` of a conformal
Killing polynomial tuple `M` vanish. -/
lemma conformalKilling_pderiv_pderiv_div_eq_zero {d : ℕ} (hd : 3 ≤ d)
    {M : Fin d → MvPolynomial (Fin d) ℝ} (hCK : IsConformalKillingPoly M) (i j : Fin d) :
    MvPolynomial.pderiv i
      (MvPolynomial.pderiv j (∑ m : Fin d, MvPolynomial.pderiv m (M m))) = 0 := by
  let divM : MvPolynomial (Fin d) ℝ := ∑ m : Fin d, MvPolynomial.pderiv m (M m)
  change MvPolynomial.pderiv i (MvPolynomial.pderiv j divM) = 0
  have hhess_div : ∀ a b : Fin d,
      ((d : ℝ) - 2) • MvPolynomial.pderiv a (MvPolynomial.pderiv b divM) =
        -(if a = b then MvPolynomial.laplacian divM else 0) := by
    intro a b
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl
      fun k _ ↦ congrArg (MvPolynomial.pderiv k) (conformalKilling_hessian hCK a b k)
    simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, map_add, map_sub,
      ← Finset.mul_sum] at hsum
    have hlhs :
        (∑ k : Fin d,
            MvPolynomial.pderiv k (MvPolynomial.pderiv a (MvPolynomial.pderiv b (M k)))) =
          MvPolynomial.pderiv a (MvPolynomial.pderiv b divM) := by
      dsimp only [divM]
      simp only [map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [MvPolynomial.pderiv_comm k a, MvPolynomial.pderiv_comm k b]
    rw [hlhs] at hsum
    have hr1 :
        (∑ k : Fin d, MvPolynomial.pderiv k (if b = k then MvPolynomial.pderiv a divM else 0)) =
          MvPolynomial.pderiv b (MvPolynomial.pderiv a divM) := by
      rw [Finset.sum_eq_single b
        (fun k _ hkb ↦ by simp [hkb.symm])
        (fun hm ↦ absurd (Finset.mem_univ b) hm)]
      simp
    have hr2 :
        (∑ k : Fin d, MvPolynomial.pderiv k (if a = k then MvPolynomial.pderiv b divM else 0)) =
          MvPolynomial.pderiv a (MvPolynomial.pderiv b divM) := by
      rw [Finset.sum_eq_single a
        (fun k _ hka ↦ by simp [hka.symm])
        (fun hm ↦ absurd (Finset.mem_univ a) hm)]
      simp
    have hr3 :
        (∑ k : Fin d, MvPolynomial.pderiv k (if a = b then MvPolynomial.pderiv k divM else 0)) =
          if a = b then MvPolynomial.laplacian divM else 0 := by
      split_ifs <;> simp [MvPolynomial.laplacian_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hr1, hr2, hr3,
      MvPolynomial.pderiv_comm b a, ← MvPolynomial.smul_eq_C_mul] at hsum
    rw [sub_smul, two_smul]
    exact sub_eq_of_eq_add (by linear_combination hsum)
  have hlap_div : MvPolynomial.laplacian divM = 0 := by
    have htr := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin d))) rfl
      fun a _ ↦ hhess_div a a
    simp only [↓reduceIte, ← Finset.smul_sum, ← MvPolynomial.laplacian_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin] at htr
    have h2d : (2 * (d : ℝ) - 2) ≠ 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    apply smul_right_injective (MvPolynomial (Fin d) ℝ) h2d
    dsimp only
    rw [sub_smul, two_smul, ← Nat.cast_smul_eq_nsmul ℝ] at htr
    simp only [smul_zero, sub_smul, mul_smul, two_smul, smul_neg,
      MvPolynomial.smul_eq_C_mul] at htr ⊢
    linear_combination htr
  have hd2 : ((d : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  apply smul_right_injective (MvPolynomial (Fin d) ℝ) hd2
  dsimp only
  have h := hhess_div i j
  rw [hlap_div, ite_self, neg_zero] at h
  rw [smul_zero]
  exact h

/-- **Degree-2 conformal Killing polynomials (`eq. (28d)`)**: for $d \ge 3$, a $d$-tuple $M$ is
homogeneous of degree $2$ and satisfies `IsConformalKillingPoly M` if and only if
$M_k(X) = b_k |X|^2 - 2 X_k \sum_j b_j X_j$ for a vector $b \in \mathbb{R}^d$ (the special
conformal generators dual to $Q^{(2)i}$). -/
theorem isConformalKillingPoly_deg2_iff {d : ℕ} (hd : 3 ≤ d)
    (M : Fin d → MvPolynomial (Fin d) ℝ) :
    ((∀ k : Fin d, (M k).IsHomogeneous 2) ∧ IsConformalKillingPoly M) ↔
      ∃ b : Fin d → ℝ,
        ∀ k : Fin d,
          M k = b k • MvPolynomial.normSq (Fin d) ℝ -
            (2 : ℝ) • (MvPolynomial.X k * ∑ j : Fin d, b j • MvPolynomial.X j) := by
  refine ⟨fun ⟨hhom, hCK⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · let divM : MvPolynomial (Fin d) ℝ := ∑ m : Fin d, MvPolynomial.pderiv m (M m)
    have hdiv_hom : divM.IsHomogeneous 1 := by
      rw [← MvPolynomial.mem_homogeneousSubmodule]
      exact Submodule.sum_mem _ fun m _ ↦
        (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (hhom m).pderiv
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    let b : Fin d → ℝ :=
      fun r ↦ -((2 * (d : ℝ))⁻¹ * MvPolynomial.eval 0 (MvPolynomial.pderiv r divM))
    have hpderiv_div : ∀ r : Fin d,
        MvPolynomial.pderiv r divM = MvPolynomial.C (-2 * (d : ℝ) * b r) := by
      intro r
      have hp0 : (MvPolynomial.pderiv r divM).IsHomogeneous 0 := hdiv_hom.pderiv
      rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
        MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp0
      have hev := congrArg (MvPolynomial.eval 0) hp0
      simp only [MvPolynomial.eval_C] at hev
      rw [hp0, ← hev]
      congr 1
      dsimp only [b]
      have h2d : (2 * (d : ℝ)) * (2 * (d : ℝ))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      linear_combination -(MvPolynomial.eval 0 (MvPolynomial.pderiv r divM)) * h2d
    have hhess : ∀ i j k : Fin d,
        MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k)) =
          MvPolynomial.C
            (-2 * (if j = k then b i else 0) -
              2 * (if i = k then b j else 0) +
              2 * (if i = j then b k else 0)) := by
      intro i j k
      apply smul_right_injective (MvPolynomial (Fin d) ℝ) hd_ne
      dsimp only
      have h := conformalKilling_hessian hCK i j k
      change (d : ℝ) • MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k)) =
        (if j = k then MvPolynomial.pderiv i divM else 0) +
          (if i = k then MvPolynomial.pderiv j divM else 0) -
          (if i = j then MvPolynomial.pderiv k divM else 0) at h
      rw [h, hpderiv_div i, hpderiv_div j, hpderiv_div k, MvPolynomial.smul_eq_C_mul]
      have hite_C : ∀ (p : Prop) [Decidable p] (r : ℝ),
          (if p then MvPolynomial.C (σ := Fin d) r else 0) =
            MvPolynomial.C (if p then r else 0) := fun p _ r ↦ by split_ifs <;> simp
      rw [hite_C, hite_C, hite_C, ← map_add, ← map_sub, ← MvPolynomial.C_mul]
      exact congrArg MvPolynomial.C (by split_ifs <;> ring)
    refine ⟨b, fun k ↦ ?_⟩
    apply smul_right_injective (MvPolynomial (Fin d) ℝ) (by norm_num : (2 : ℝ) ≠ 0)
    dsimp only
    have he1 : ∑ j : Fin d, MvPolynomial.X (R := ℝ) j * MvPolynomial.pderiv j (M k) =
        (2 : ℝ) • M k := by
      simpa [MvPolynomial.smul_eq_C_mul, map_ofNat] using (hhom k).sum_X_mul_pderiv
    have he2 : ∀ j : Fin d,
        ∑ i : Fin d, MvPolynomial.X (R := ℝ) i *
          MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k)) =
        MvPolynomial.pderiv j (M k) := fun j ↦ by
      have hj1 : (MvPolynomial.pderiv j (M k)).IsHomogeneous 1 := (hhom k).pderiv
      simpa using hj1.sum_X_mul_pderiv
    have hsum2 :
        (∑ j : Fin d, MvPolynomial.X (R := ℝ) j * MvPolynomial.pderiv j (M k)) =
        ∑ j : Fin d, ∑ i : Fin d,
          MvPolynomial.X (R := ℝ) j *
            (MvPolynomial.X (R := ℝ) i *
              MvPolynomial.pderiv i (MvPolynomial.pderiv j (M k))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, he2 j]
    rw [← he1, hsum2]
    simp_rw [hhess]
    have hsplit : ∀ j i : Fin d,
        MvPolynomial.X (R := ℝ) j *
          (MvPolynomial.X (R := ℝ) i *
            MvPolynomial.C
              (-2 * (if j = k then b i else 0) -
                2 * (if i = k then b j else 0) +
                2 * (if i = j then b k else 0))) =
        (if i = j then (2 * b k) • (MvPolynomial.X (R := ℝ) j ^ 2) else 0) -
          (if j = k then (2 : ℝ) • (MvPolynomial.X k * (b i • MvPolynomial.X i)) else 0) -
          (if i = k then (2 : ℝ) • (MvPolynomial.X k * (b j • MvPolynomial.X j)) else 0) := by
      intro j i
      simp only [MvPolynomial.smul_eq_C_mul]
      by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hik : i = k
      · subst hij; subst hjk
        simp [map_mul, map_neg, map_ofNat]; ring
      · exact absurd (hij.trans hjk) hik
      · exact absurd (hij.symm.trans hik) hjk
      · subst hij; simp [hjk, map_mul, map_ofNat]; ring
      · exact absurd (hjk.trans hik.symm) (Ne.symm hij)
      · subst hjk; simp [hij, map_mul, map_neg, map_ofNat]; ring
      · subst hik; simp [hij, hjk, map_mul, map_ofNat]; ring
      · simp [hij, hjk, hik]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have ht1 :
        (∑ j : Fin d, ∑ i : Fin d,
          if i = j then (2 * b k) • (MvPolynomial.X (R := ℝ) j ^ 2) else 0) =
        (2 : ℝ) • (b k • MvPolynomial.normSq (Fin d) ℝ) := by
      have hinner : ∀ j : Fin d,
          (∑ i : Fin d, if i = j then (2 * b k) • (MvPolynomial.X (R := ℝ) j ^ 2) else 0) =
          (2 * b k) • (MvPolynomial.X (R := ℝ) j ^ 2) := fun j ↦ by
        rw [Finset.sum_eq_single j
          (fun i _ hij ↦ by simp [hij])
          (fun hm ↦ absurd (Finset.mem_univ j) hm)]
        simp
      simp_rw [hinner, ← Finset.smul_sum, ← MvPolynomial.normSq_def, mul_smul]
    have ht2 :
        (∑ j : Fin d, ∑ i : Fin d,
          if j = k then
            (2 : ℝ) • (MvPolynomial.X (R := ℝ) k * (b i • MvPolynomial.X i))
          else 0) =
        (2 : ℝ) • (MvPolynomial.X (R := ℝ) k * ∑ j : Fin d, b j • MvPolynomial.X j) := by
      rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ Finset.sum_eq_zero fun i _ ↦ by simp [hjk])
        (fun hm ↦ absurd (Finset.mem_univ k) hm)]
      simp only [↓reduceIte, ← Finset.smul_sum, ← Finset.mul_sum]
    have ht3 :
        (∑ j : Fin d, ∑ i : Fin d,
          if i = k then
            (2 : ℝ) • (MvPolynomial.X (R := ℝ) k * (b j • MvPolynomial.X j))
          else 0) =
        (2 : ℝ) • (MvPolynomial.X (R := ℝ) k * ∑ j : Fin d, b j • MvPolynomial.X j) := by
      rw [Finset.sum_comm, Finset.sum_eq_single k
        (fun i _ hik ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hik])
        (fun hm ↦ absurd (Finset.mem_univ k) hm)]
      simp only [↓reduceIte, ← Finset.smul_sum, ← Finset.mul_sum]
    rw [ht1, ht2, ht3, smul_sub, two_smul ℝ (MvPolynomial.X k * _), sub_sub]
    simp [two_smul]
  · rw [hb k, ← MvPolynomial.mem_homogeneousSubmodule]
    have hnorm : MvPolynomial.normSq (Fin d) ℝ ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ 2 :=
      (MvPolynomial.mem_homogeneousSubmodule 2 _).2
        (MvPolynomial.isHomogeneous_normSq (σ := Fin d) (R := ℝ))
    have hprod : MvPolynomial.X k * (∑ j : Fin d, b j • MvPolynomial.X j) ∈
        MvPolynomial.homogeneousSubmodule (Fin d) ℝ 2 := by
      rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [Algebra.mul_smul_comm]
      exact Submodule.smul_mem _ (b j)
        ((MvPolynomial.mem_homogeneousSubmodule 2 _).2
          ((MvPolynomial.isHomogeneous_X ℝ k).mul (MvPolynomial.isHomogeneous_X ℝ j)))
    exact Submodule.sub_mem _ (Submodule.smul_mem _ (b k) hnorm) (Submodule.smul_mem _ 2 hprod)
  · rw [funext hb]
    exact isConformalKillingPoly_of_quad b

end Papers.arxiv_2410_11678

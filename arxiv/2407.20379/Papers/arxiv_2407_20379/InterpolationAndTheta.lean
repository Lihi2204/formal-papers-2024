module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Riley Casper, Milen Yakimov, "The
   restricted discrete Fourier transform", arXiv:2407.20379, https://arxiv.org/abs/2407.20379.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20379.SpectralDecomposition
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Fourier Interpolation Formula and Jacobi Theta Function Identities

Formalization of Sections 6 and 7 of W. Riley Casper and Milen Yakimov, *The restricted Discrete
Fourier Transform* (`arXiv:2407.20379`), proved under standard Lean axioms:

1. **Fourier uniqueness pairs and action of `F_N` on double eigenspaces (Section 6,
   Proposition 6.1, Interpolation Theorem (a))**:
   for `(N - 2) / 4 ≤ a ≤ (N - 1) / 2`, the symmetric interval `([-a, a], [-a, a])` is a Fourier
   uniqueness pair (`interval_isFourierUniquenessPair`), and `F_N` acts on each 2-dimensional
   `ν_j`-eigenspace `span {φ_j, \tilde φ_j}` of `J` via `[[α_j, β_j], [β_j, -α_j]]` with
   `β_j ≠ 0`, `α_j, β_j` both real or both purely imaginary, and `|α_j|^2 + |β_j|^2 = N`
   (`JDoubleEigenspaceDFTData`, `exists_jDoubleEigenspaceDFTData`).
2. **Commutation and joint diagonalization of `F_N^a` and `B_N^a` (Interpolation Theorem (b))**:
   `timeBandLimitedDFT_comm_jOp`, `timeBandLimitingOp_comm_jOp`, and
   `joint_eigenbasis_timeBandLimited`.
3. **Explicit Fourier interpolation formula (Interpolation Theorem (c))**:
   `interpCoeffV`, `interpCoeffW`, and `fourier_interpolation_formula`.
4. **Jacobi theta function identities and Wronskian representations (Section 7, Lemma 7.1,
   Interpolation Theorem (d), and Example 7.2)**:
   `thetaN`, `dft_thetaN`, `thetaN_neg_inv_eq`, `theta_interpolation_identity`, the vanishing of
   the unfolded `(4a + 2) × (4a + 2)` Wronskians for `a ≥ 1` with explicit witness `N = 4, a = 1`
   (`interpolation_wronskian_unfolded_vanishes_of_pos`,
   `interpolation_wronskian_counterexample_N4_a1`), the sharp folded `(2a + 2) × (2a + 2)`
   Wronskian repair (`interpolation_wronskian_folded`), and Example 7.2 for `N = 2, a = 0`
   (`example_N2_a0_coeffs`, `example_N2_a0_wronskian_identities`).

## Source correspondence

* `restricted-dft.tex` (`arXiv:2407.20379`):
  - Section 6 (`\label{FN-square}`, Interpolation Theorem (a)–(c)):
    `interval_isFourierUniquenessPair`, `JDoubleEigenspaceDFTData`,
    `exists_jDoubleEigenspaceDFTData`, `timeBandLimitedDFT_comm_jOp`,
    `timeBandLimitingOp_comm_jOp`, `joint_eigenbasis_timeBandLimited`, `interpCoeffV`,
    `interpCoeffW`, `fourier_interpolation_formula`.
  - Section 7 (`\label{sec:theta-functions}`, `\label{DFT-theta}`, `\label{N2}`, Interpolation
    Theorem (d)): `thetaN`, `dft_thetaN`, `thetaN_neg_inv_eq`, `theta_interpolation_identity`,
    `wronskian`, `interpolation_wronskian_unfolded_vanishes_of_pos`,
    `interpolation_wronskian_counterexample_N4_a1`, `interpolation_wronskian_folded`,
    `example_N2_a0_coeffs`, `example_N2_a0_wronskian_identities`.
-/

@[expose] public section

namespace Papers.arxiv_2407_20379

open scoped BigOperators ComplexConjugate InnerProductSpace Matrix ZMod

private lemma reflectOp_apply (N : ℕ) (f : ZMod N → ℂ) (x : ZMod N) :
    reflectOp N f x = f (-x) := rfl
private lemma timeBandLimitedDFT_apply {N a : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    timeBandLimitedDFT N a f = intervalProj N a (𝓕 (intervalProj N a f)) := rfl
private lemma dftAdjoint_apply {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (x : ZMod N) :
    dftAdjoint N f x = ∑ k : ZMod N, ZMod.stdAddChar (x * k) * f k := rfl
private lemma timeBandLimitingOp_apply {N a : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    timeBandLimitingOp N a f = intervalProj N a (dftAdjoint N (timeBandLimitedDFT N a f)) := rfl

/-! ### Section 6: Fourier Uniqueness Pair and Double-Eigenspace DFT Action -/

section FourierUniquenessAndDoubleEigenspace

/-- For `(N - 2) / 4 ≤ a ≤ (N - 1) / 2`, the pair `([-a, a], [-a, a])` is a Fourier uniqueness
pair on `ZMod N`. -/
theorem interval_isFourierUniquenessPair {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) :
    isFourierUniquenessPair N (discreteInterval N a) (discreteInterval N a) := by
  intro f hf hfhat
  refine no_nonzero_compl_dft_compl ha ha4 (fun x hx ↦ ?_) (fun k hk ↦ ?_)
  · rw [mem_discreteIntervalCompl_iff, not_not] at hx
    exact hf x hx
  · rw [mem_discreteIntervalCompl_iff, not_not] at hk
    exact hfhat k hk

private noncomputable def jBasisVec {N a : ℕ} [NeZero N] (B : JOrthonormalEigenbasis N a) :
    Fin (4 * a + 2 - N) ⊕ (Fin (N - (2 * a + 1)) ⊕ Fin (N - (2 * a + 1))) →
      EuclideanSpace ℂ (ZMod N) :=
  Sum.elim (fun k ↦ WithLp.toLp 2 (B.rho k))
    (Sum.elim (fun j ↦ WithLp.toLp 2 (B.phi j)) (fun j ↦ WithLp.toLp 2 (B.phiTilde j)))

private noncomputable def jOrthonormalBasis {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) (B : JOrthonormalEigenbasis N a) :
    OrthonormalBasis
      (Fin (4 * a + 2 - N) ⊕ (Fin (N - (2 * a + 1)) ⊕ Fin (N - (2 * a + 1)))) ℂ
      (EuclideanSpace ℂ (ZMod N)) :=
  have hcard :
      Fintype.card (Fin (4 * a + 2 - N) ⊕ (Fin (N - (2 * a + 1)) ⊕ Fin (N - (2 * a + 1)))) =
        Module.finrank ℂ (EuclideanSpace ℂ (ZMod N)) := by
    simp only [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, ZMod.card]
    omega
  have : Nonempty (Fin (4 * a + 2 - N) ⊕ (Fin (N - (2 * a + 1)) ⊕ Fin (N - (2 * a + 1)))) :=
    Fintype.card_pos_iff.mp (by rw [hcard, finrank_euclideanSpace, ZMod.card N]; exact NeZero.pos N)
  OrthonormalBasis.mk B.orthonormal_basis
    (B.orthonormal_basis.linearIndependent.span_eq_top_of_card_eq_finrank hcard).ge

private lemma ofLp_sum_apply {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℂ (ZMod N)) (x : ZMod N) :
    (∑ i ∈ s, f i).ofLp x = ∑ i ∈ s, (f i).ofLp x := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, WithLp.ofLp_add, Pi.add_apply, ih]

private lemma inner_toLp_of_real {N : ℕ} [NeZero N] {u : ZMod N → ℂ}
    (hu : ∀ x, (u x).im = 0) (v : ZMod N → ℂ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℂ = ∑ x : ZMod N, u x * v x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hstar : star (u x) = u x := Complex.conj_eq_iff_im.mpr (hu x)
  simp [hstar, mul_comm]

private lemma jOp_symm_sum {N a : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    ∑ x : ZMod N, jOp N a f x * g x = ∑ x : ZMod N, f x * jOp N a g x := by
  have h1 : ∑ x : ZMod N, f x * jOp N a g x =
      ∑ x : ZMod N, ∑ y : ZMod N, f x * ((jMatrix N a x y : ℂ) * g y) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct, Finset.mul_sum]
    simp only [Matrix.map_apply]
  have h2 : ∑ x : ZMod N, jOp N a f x * g x =
      ∑ x : ZMod N, ∑ y : ZMod N, f y * ((jMatrix N a x y : ℂ) * g x) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← jMatrix_mulVec_eq_jOp, Matrix.mulVec, dotProduct, Finset.sum_mul]
    simp only [Matrix.map_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hHerm := congrFun (congrFun (jMatrix_isHermitian N a) x) y
  simp only [Matrix.conjTranspose_apply, star_trivial] at hHerm
  rw [hHerm]

private lemma sum_eq_zero_of_jOp_eig_ne {N a : ℕ} [NeZero N] {μ ν : ℝ} (hμν : μ ≠ ν)
    {f g : ZMod N → ℂ} (hf : jOp N a f = (μ : ℂ) • f) (hg : jOp N a g = (ν : ℂ) • g) :
    ∑ x : ZMod N, f x * g x = 0 := by
  have hsym := jOp_symm_sum (N := N) (a := a) f g
  rw [hf, hg] at hsym
  simp only [Pi.smul_apply, smul_eq_mul] at hsym
  have hl : ∑ x : ZMod N, (μ : ℂ) * f x * g x = (μ : ℂ) * ∑ x : ZMod N, f x * g x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hr : ∑ x : ZMod N, f x * ((ν : ℂ) * g x) = (ν : ℂ) * ∑ x : ZMod N, f x * g x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hdiff : ((μ : ℂ) - (ν : ℂ)) * ∑ x : ZMod N, f x * g x = 0 := by
    linear_combination hsym - hl + hr
  exact (mul_eq_zero.mp hdiff).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hμν))

private lemma doubleEig_eigenvector_decomp {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) (B : JOrthonormalEigenbasis N a)
    (j : Fin (N - (2 * a + 1))) {f : ZMod N → ℂ}
    (hf : jOp N a f = (B.doubleEig j : ℂ) • f) :
    f = (∑ x : ZMod N, f x * B.phi j x) • B.phi j +
      (∑ x : ZMod N, f x * B.phiTilde j x) • B.phiTilde j := by
  let b := jOrthonormalBasis ha ha4 B
  have hrepr := b.sum_repr' (WithLp.toLp 2 f)
  have hcoe : ∀ i, b i = jBasisVec B i := fun i ↦
    congrFun (OrthonormalBasis.coe_mk B.orthonormal_basis _) i
  ext x
  have hx := congrFun (congrArg WithLp.ofLp hrepr) x
  simp only [hcoe, Fintype.sum_sum_type, WithLp.ofLp_add, Pi.add_apply, ofLp_sum_apply,
    jBasisVec, Sum.elim_inl, Sum.elim_inr, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hx
  have hrho0 : ∑ k : Fin (4 * a + 2 - N),
      ⟪WithLp.toLp 2 (B.rho k), WithLp.toLp 2 f⟫_ℂ * B.rho k x = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_toLp_of_real (B.rho_real k),
      sum_eq_zero_of_jOp_eig_ne (B.eig_disjoint k j) (B.jOp_rho k) hf, zero_mul]
  have hphi_eq : ∀ (v : Fin (N - (2 * a + 1)) → ZMod N → ℂ)
      (hv_real : ∀ j' y, (v j' y).im = 0)
      (hv_eig : ∀ j', jOp N a (v j') = (B.doubleEig j' : ℂ) • v j'),
      ∑ j' : Fin (N - (2 * a + 1)),
        ⟪WithLp.toLp 2 (v j'), WithLp.toLp 2 f⟫_ℂ * v j' x =
        (∑ y : ZMod N, f y * v j y) * v j x := by
    intro v hv_real hv_eig
    rw [Finset.sum_eq_single j]
    · rw [inner_toLp_of_real (hv_real j)]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    · intro j' _ hj'
      rw [inner_toLp_of_real (hv_real j'),
        sum_eq_zero_of_jOp_eig_ne (B.doubleEig_injective.ne hj') (hv_eig j') hf, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hrho0, hphi_eq B.phi B.phi_real B.jOp_phi, hphi_eq B.phiTilde B.phiTilde_real B.jOp_phiTilde,
    zero_add] at hx
  exact hx.symm

private lemma dft_symm_sum {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    ∑ x : ZMod N, 𝓕 f x * g x = ∑ y : ZMod N, f y * 𝓕 g y := by
  simp only [ZMod.dft_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_comm y x]; ring

private lemma star_stdAddChar {N : ℕ} [NeZero N] (z : ZMod N) :
    star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  have h1 : ZMod.stdAddChar z * starRingEnd ℂ (ZMod.stdAddChar z) = 1 := by
    rw [Complex.mul_conj, ← Complex.sq_norm, (ZMod.stdAddChar (N := N)).norm_apply z]; norm_num
  change starRingEnd ℂ (ZMod.stdAddChar z) = _
  rw [eq_inv_of_mul_eq_one_right h1, AddChar.map_neg_eq_inv]

private lemma dft_neg_eq_star_of_real {N : ℕ} [NeZero N] {u : ZMod N → ℂ}
    (hu : ∀ y, (u y).im = 0) (x : ZMod N) :
    𝓕 u (-x) = star (𝓕 u x) := by
  simp only [ZMod.dft_apply, smul_eq_mul, star_sum, star_mul']
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hstar_u : star (u y) = u y := Complex.conj_eq_iff_im.mpr (hu y)
  rw [hstar_u, star_stdAddChar]
  congr 2; ring

private lemma phi_ne_zero {N a : ℕ} [NeZero N] (B : JOrthonormalEigenbasis N a)
    (j : Fin (N - (2 * a + 1))) : B.phi j ≠ 0 := by
  intro h0
  have hnorm : ‖jBasisVec B (Sum.inr (Sum.inl j))‖ = 1 :=
    B.orthonormal_basis.1 (Sum.inr (Sum.inl j))
  have hv0 : jBasisVec B (Sum.inr (Sum.inl j)) = 0 := by ext x; simp [jBasisVec, h0]
  rw [hv0, norm_zero] at hnorm; exact zero_ne_one hnorm

private lemma phiTilde_ne_zero {N a : ℕ} [NeZero N] (B : JOrthonormalEigenbasis N a)
    (j : Fin (N - (2 * a + 1))) : B.phiTilde j ≠ 0 := by
  intro h0
  have hnorm : ‖jBasisVec B (Sum.inr (Sum.inr j))‖ = 1 :=
    B.orthonormal_basis.1 (Sum.inr (Sum.inr j))
  have hv0 : jBasisVec B (Sum.inr (Sum.inr j)) = 0 := by ext x; simp [jBasisVec, h0]
  rw [hv0, norm_zero] at hnorm; exact zero_ne_one hnorm

private lemma phi_not_mem_restrictedDFTSubspace {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) (B : JOrthonormalEigenbasis N a)
    (j : Fin (N - (2 * a + 1))) :
    B.phi j ∉ restrictedDFTSubspace N a := by
  intro hmem
  let eL2 := (WithLp.linearEquiv 2 ℂ (ZMod N → ℂ)).symm.toLinearMap
  let W := Submodule.map eL2 (restrictedDFTSubspace N a)
  have hfinW : Module.finrank ℂ W = 4 * a + 2 - N := by
    rw [(Submodule.equivMapOfInjective eL2
      (WithLp.linearEquiv 2 ℂ (ZMod N → ℂ)).symm.injective _).symm.finrank_eq,
      finrank_restrictedDFTSubspace ha ha4]
  let vW : W := ⟨WithLp.toLp 2 (B.phi j), ⟨B.phi j, hmem, rfl⟩⟩
  have hinner0 : ⟪(vW : EuclideanSpace ℂ (ZMod N)), (vW : EuclideanSpace ℂ (ZMod N))⟫_ℂ = 0 := by
    rcases Nat.eq_zero_or_pos (4 * a + 2 - N) with hr0 | hrpos
    · rw [hr0] at hfinW
      have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hfinW
      have hv0 : vW = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp (hbot ▸ vW.2))
      rw [hv0, Submodule.coe_zero, inner_zero_left]
    · have : Nonempty (Fin (4 * a + 2 - N)) := ⟨⟨0, hrpos⟩⟩
      let rVec : Fin (4 * a + 2 - N) → W := fun k ↦
        ⟨WithLp.toLp 2 (B.rho k), ⟨B.rho k, B.rho_mem_restrictedDFT k, rfl⟩⟩
      have hr_orth : Orthonormal ℂ rVec :=
        ⟨fun k ↦ B.orthonormal_basis.1 (Sum.inl k),
          fun k₁ k₂ hne ↦ B.orthonormal_basis.2 (fun h ↦ hne (Sum.inl.inj h))⟩
      have hv_mem : vW ∈ Submodule.span ℂ (Set.range rVec) :=
        (hr_orth.linearIndependent.span_eq_top_of_card_eq_finrank (by
          rw [Fintype.card_fin, hfinW])).ge Submodule.mem_top
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv_mem
      obtain ⟨c, hc⟩ := hv_mem
      have hval : (vW : EuclideanSpace ℂ (ZMod N)) =
          c.sum fun k a ↦ a • (rVec k : EuclideanSpace ℂ (ZMod N)) := by
        simpa [Finsupp.sum, Submodule.coe_sum] using congrArg Subtype.val hc.symm
      conv_lhs => arg 3; rw [hval]
      rw [Finsupp.sum, inner_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have horth : ⟪(vW : EuclideanSpace ℂ (ZMod N)), (rVec k : EuclideanSpace ℂ (ZMod N))⟫_ℂ = 0 :=
        B.orthonormal_basis.2 (show Sum.inr (Sum.inl j) ≠ Sum.inl k by simp)
      rw [inner_smul_right, horth, mul_zero]
  have hnorm : ‖WithLp.toLp 2 (B.phi j)‖ = 1 :=
    B.orthonormal_basis.1 (Sum.inr (Sum.inl j))
  rw [inner_self_eq_norm_sq_to_K, hnorm] at hinner0
  norm_num at hinner0

private lemma exists_smul_eq_of_finrank_le_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (hdim : Module.finrank ℂ V ≤ 1) {u : V} (hu : u ≠ 0) (w : V) :
    ∃ c : ℂ, c • u = w := by
  let b := Module.Basis.ofVectorSpace ℂ V
  rw [Module.finrank_eq_card_basis b] at hdim
  have hsub : Subsingleton (Module.Basis.ofVectorSpaceIndex ℂ V) :=
    Fintype.card_le_one_iff_subsingleton.mp hdim
  have hu_repr : ∃ i, b.repr u i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hu
    rw [← b.sum_repr u]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
  obtain ⟨i₀, hi₀⟩ := hu_repr
  refine ⟨b.repr w i₀ / b.repr u i₀, ?_⟩
  conv_lhs => arg 2; rw [← b.sum_repr u]
  rw [Finset.smul_sum]
  conv_rhs => rw [← b.sum_repr w]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hii : i = i₀ := Subsingleton.elim i i₀
  subst hii
  rw [smul_smul, div_mul_cancel₀ _ hi₀]

private lemma reflectOp_phi_parity {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N)
    (B : JOrthonormalEigenbasis N a) (j : Fin (N - (2 * a + 1))) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ reflectOp N (B.phi j) = ε • B.phi j := by
  let u : supportSubspace N (discreteInterval N a) := ⟨B.phi j, B.phi_supp j⟩
  let ru : supportSubspace N (discreteInterval N a) :=
    ⟨reflectOp N (B.phi j), fun x hx ↦ B.phi_supp j (-x) (mt neg_mem_discreteInterval_iff.mp hx)⟩
  have hu_eig : u ∈ Module.End.eigenspace (jIntervalEnd N a ha) (B.doubleEig j : ℂ) := by
    rw [Module.End.mem_eigenspace_iff]
    ext x
    exact congrFun (B.jOp_phi j) x
  have hru_eig : ru ∈ Module.End.eigenspace (jIntervalEnd N a ha) (B.doubleEig j : ℂ) := by
    rw [Module.End.mem_eigenspace_iff]
    ext x
    have hcomm := congrFun (jOp_comm_reflectOp N a (B.phi j)) x
    rw [B.jOp_phi j] at hcomm
    exact hcomm
  let uEig : Module.End.eigenspace (jIntervalEnd N a ha) (B.doubleEig j : ℂ) := ⟨u, hu_eig⟩
  let ruEig : Module.End.eigenspace (jIntervalEnd N a ha) (B.doubleEig j : ℂ) := ⟨ru, hru_eig⟩
  have hu_ne : uEig ≠ 0 := fun h ↦ phi_ne_zero B j (congrArg (fun z ↦ z.1.1) h)
  obtain ⟨ε, hε⟩ :=
    exists_smul_eq_of_finrank_le_one (jOp_simple_on_interval ha (B.doubleEig j : ℂ)) hu_ne ruEig
  have hrefl : reflectOp N (B.phi j) = ε • B.phi j := congrArg (fun z ↦ z.1.1) hε.symm
  have hrefl2 : reflectOp N (reflectOp N (B.phi j)) = B.phi j := by
    ext x; simp [reflectOp_apply]
  rw [hrefl, map_smul, hrefl, smul_smul] at hrefl2
  obtain ⟨x, hx⟩ := Function.ne_iff.mp (phi_ne_zero B j)
  have hx2 := congrFun hrefl2 x
  simp only [Pi.smul_apply, smul_eq_mul] at hx2
  have heps2 : ε ^ 2 = 1 := by
    have : (ε * ε - 1) * B.phi j x = 0 := by linear_combination hx2
    have h0 := (mul_eq_zero.mp this).resolve_right hx
    linear_combination h0
  exact ⟨ε, sq_eq_one_iff.mp heps2, hrefl⟩

/-- Diagonal coefficient `α_j` in `F_N φ_j = α_j φ_j + β_j \tilde φ_j` (Proposition 6.1). -/
noncomputable def jDoubleAlpha {N a : ℕ} [NeZero N] (B : JOrthonormalEigenbasis N a)
    (j : Fin (N - (2 * a + 1))) : ℂ :=
  ∑ x : ZMod N, 𝓕 (B.phi j) x * B.phi j x

/-- Off-diagonal coefficient `β_j` in `F_N φ_j = α_j φ_j + β_j \tilde φ_j` (Proposition 6.1). -/
noncomputable def jDoubleBeta {N a : ℕ} [NeZero N] (B : JOrthonormalEigenbasis N a)
    (j : Fin (N - (2 * a + 1))) : ℂ :=
  ∑ x : ZMod N, 𝓕 (B.phi j) x * B.phiTilde j x

/-- Action of `F_N` on each 2-dimensional `ν_j`-eigenspace `span {φ_j, \tilde φ_j}` of `J`
(Proposition 6.1 and Interpolation Theorem (a)). -/
structure JDoubleEigenspaceDFTData {N a : ℕ} [NeZero N] (B : JOrthonormalEigenbasis N a) where
  /-- Diagonal `2 × 2` block entries `α_j` in `F_N φ_j = α_j φ_j + β_j \tilde{φ}_j`. -/
  alpha : Fin (N - (2 * a + 1)) → ℂ
  /-- Off-diagonal `2 × 2` block entries `β_j` in `F_N φ_j = α_j φ_j + β_j \tilde{φ}_j`. -/
  beta : Fin (N - (2 * a + 1)) → ℂ
  beta_ne_zero : ∀ j, beta j ≠ 0
  real_or_imag : ∀ j, ((alpha j).im = 0 ∧ (beta j).im = 0) ∨ ((alpha j).re = 0 ∧ (beta j).re = 0)
  norm_sq_add : ∀ j, ‖alpha j‖ ^ 2 + ‖beta j‖ ^ 2 = (N : ℝ)
  dft_phi : ∀ j, 𝓕 (B.phi j) = alpha j • B.phi j + beta j • B.phiTilde j
  dft_phiTilde : ∀ j, 𝓕 (B.phiTilde j) = beta j • B.phi j - alpha j • B.phiTilde j

/-- Proposition 6.1 and Interpolation Theorem (a): existence and structure of the `2 × 2` matrix
representing `F_N` on each `ν_j`-eigenspace `span {φ_j, \tilde φ_j}` of `J`. -/
theorem exists_jDoubleEigenspaceDFTData {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) (B : JOrthonormalEigenbasis N a) :
    Nonempty (JDoubleEigenspaceDFTData B) := by
  have hdft_phi : ∀ j, 𝓕 (B.phi j) =
      jDoubleAlpha B j • B.phi j + jDoubleBeta B j • B.phiTilde j := fun j ↦
    doubleEig_eigenvector_decomp ha ha4 B j (by
      rw [jOp_comm_dft, B.jOp_phi j, map_smul])
  let delta : Fin (N - (2 * a + 1)) → ℂ := fun j ↦
    ∑ x : ZMod N, 𝓕 (B.phiTilde j) x * B.phiTilde j x
  have hdft_phiTilde_raw : ∀ j, 𝓕 (B.phiTilde j) =
      jDoubleBeta B j • B.phi j + delta j • B.phiTilde j := by
    intro j
    have h := doubleEig_eigenvector_decomp ha ha4 B j (by
      rw [jOp_comm_dft, B.jOp_phiTilde j, map_smul])
    have hbeta : ∑ x : ZMod N, 𝓕 (B.phiTilde j) x * B.phi j x = jDoubleBeta B j := by
      rw [dft_symm_sum, jDoubleBeta]
      refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rwa [hbeta] at h
  have hbeta_ne : ∀ j, jDoubleBeta B j ≠ 0 := by
    intro j hb0
    apply phi_not_mem_restrictedDFTSubspace ha ha4 B j
    rw [mem_restrictedDFTSubspace_iff]
    refine ⟨B.phi_supp j, ?_⟩
    rw [hdft_phi j, hb0, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (B.phi_supp j)
  have hnorm_sq : ∀ j, ‖jDoubleAlpha B j‖ ^ 2 + ‖jDoubleBeta B j‖ ^ 2 = (N : ℝ) := by
    intro j
    have hp := ZMod.sum_norm_dft_sq_eq (B.phi j)
    have hnorm_phi : ∑ x : ZMod N, ‖B.phi j x‖ ^ 2 = 1 := by
      have hn := B.orthonormal_basis.1 (Sum.inr (Sum.inl j))
      change ‖WithLp.toLp 2 (B.phi j)‖ = 1 at hn
      have hsq : ‖WithLp.toLp 2 (B.phi j)‖ ^ 2 = 1 := by rw [hn]; norm_num
      rwa [EuclideanSpace.norm_sq_eq] at hsq
    have hnorm_phiT : ∑ x : ZMod N, ‖B.phiTilde j x‖ ^ 2 = 1 := by
      have hn := B.orthonormal_basis.1 (Sum.inr (Sum.inr j))
      change ‖WithLp.toLp 2 (B.phiTilde j)‖ = 1 at hn
      have hsq : ‖WithLp.toLp 2 (B.phiTilde j)‖ ^ 2 = 1 := by rw [hn]; norm_num
      rwa [EuclideanSpace.norm_sq_eq] at hsq
    have horth : ∑ x : ZMod N, B.phi j x * B.phiTilde j x = 0 := by
      have h0 : ⟪WithLp.toLp 2 (B.phi j), WithLp.toLp 2 (B.phiTilde j)⟫_ℂ = 0 :=
        B.orthonormal_basis.2 (show Sum.inr (Sum.inl j) ≠ Sum.inr (Sum.inr j) by simp)
      rwa [inner_toLp_of_real (B.phi_real j)] at h0
    rw [hnorm_phi, mul_one, hdft_phi j] at hp
    have hpt : ∀ x : ZMod N,
        ‖(jDoubleAlpha B j • B.phi j + jDoubleBeta B j • B.phiTilde j) x‖ ^ 2 =
          ‖jDoubleAlpha B j‖ ^ 2 * ‖B.phi j x‖ ^ 2 +
            ‖jDoubleBeta B j‖ ^ 2 * ‖B.phiTilde j x‖ ^ 2 +
            2 * (jDoubleAlpha B j * star (jDoubleBeta B j)).re *
              (B.phi j x * B.phiTilde j x).re := by
      intro x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.star_def, B.phi_real j x, B.phiTilde_real j x]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, horth,
      Complex.zero_re, mul_zero, add_zero] at hp
    rw [hnorm_phi, hnorm_phiT] at hp
    linarith
  have hdelta_and_parity : ∀ j, delta j = -jDoubleAlpha B j ∧
      (((jDoubleAlpha B j).im = 0 ∧ (jDoubleBeta B j).im = 0) ∨
        ((jDoubleAlpha B j).re = 0 ∧ (jDoubleBeta B j).re = 0)) := by
    intro j
    obtain ⟨ε, hε_sign, hrefl⟩ := reflectOp_phi_parity ha B j
    have hdft2_1 : 𝓕 (𝓕 (B.phi j)) = ((N : ℂ) * ε) • B.phi j := by
      rw [dft_comp_dft_eq_nsmul_reflectOp, hrefl, smul_smul]
    have hdft2_2 : 𝓕 (𝓕 (B.phi j)) =
        (jDoubleAlpha B j ^ 2 + jDoubleBeta B j ^ 2) • B.phi j +
          (jDoubleBeta B j * (jDoubleAlpha B j + delta j)) • B.phiTilde j := by
      rw [hdft_phi j, map_add, map_smul, map_smul, hdft_phi j, hdft_phiTilde_raw j]
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hlin : (jDoubleAlpha B j ^ 2 + jDoubleBeta B j ^ 2 - (N : ℂ) * ε) • B.phi j +
        (jDoubleBeta B j * (jDoubleAlpha B j + delta j)) • B.phiTilde j = 0 := by
      ext x
      have hrow := congrFun (hdft2_2.symm.trans hdft2_1) x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow ⊢
      linear_combination hrow
    obtain ⟨x_in, hx_in⟩ := Function.ne_iff.mp (phi_ne_zero B j)
    have hx_int : x_in ∈ discreteInterval N a := by
      by_contra hni; exact hx_in (B.phi_supp j x_in hni)
    have hx_compl_zero : B.phiTilde j x_in = 0 := B.phiTilde_supp j x_in (by simp [hx_int])
    have hrow_in := congrFun hlin x_in
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx_compl_zero, mul_zero, add_zero,
      Pi.zero_apply] at hrow_in
    have hsq_eq : jDoubleAlpha B j ^ 2 + jDoubleBeta B j ^ 2 = (N : ℂ) * ε := by
      linear_combination (mul_eq_zero.mp hrow_in).resolve_right hx_in
    obtain ⟨x_out, hx_out⟩ := Function.ne_iff.mp (phiTilde_ne_zero B j)
    have hx_compl : x_out ∈ discreteIntervalCompl N a := by
      by_contra hnc; exact hx_out (B.phiTilde_supp j x_out hnc)
    have hx_int_zero : B.phi j x_out = 0 := by
      rw [mem_discreteIntervalCompl_iff] at hx_compl
      exact B.phi_supp j x_out hx_compl
    have hrow_out := congrFun hlin x_out
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx_int_zero, mul_zero, zero_add,
      Pi.zero_apply] at hrow_out
    have hdel : delta j = -jDoubleAlpha B j := by
      have h0 := (mul_eq_zero.mp hrow_out).resolve_right hx_out
      have h1 := (mul_eq_zero.mp h0).resolve_left (hbeta_ne j)
      linear_combination h1
    refine ⟨hdel, ?_⟩
    have hconj := dft_neg_eq_star_of_real (B.phi_real j) x_in
    rw [hdft_phi j] at hconj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, star_add, star_mul'] at hconj
    have hx_neg_int : -x_in ∈ discreteInterval N a := neg_mem_discreteInterval_iff.mpr hx_int
    have hphiT_neg : B.phiTilde j (-x_in) = 0 := B.phiTilde_supp j (-x_in) (by simp [hx_neg_int])
    have hphi_neg : B.phi j (-x_in) = ε * B.phi j x_in := by
      have hr := congrFun hrefl x_in; simpa [reflectOp_apply] using hr
    have hstar_phi : star (B.phi j x_in) = B.phi j x_in :=
      Complex.conj_eq_iff_im.mpr (B.phi_real j x_in)
    rw [hphiT_neg, hx_compl_zero, hphi_neg, hstar_phi, star_zero, mul_zero, add_zero, mul_zero,
      add_zero] at hconj
    have halpha_star : jDoubleAlpha B j * ε = star (jDoubleAlpha B j) := by
      have h0 : (jDoubleAlpha B j * ε - star (jDoubleAlpha B j)) * B.phi j x_in = 0 := by
        linear_combination hconj
      linear_combination (mul_eq_zero.mp h0).resolve_right hx_in
    have hns := congrArg Complex.ofReal (hnorm_sq j)
    simp only [Complex.ofReal_add, Complex.ofReal_pow] at hns
    rcases hε_sign with rfl | rfl
    · left
      have ha_im : (jDoubleAlpha B j).im = 0 := by
        rw [mul_one] at halpha_star
        exact Complex.conj_eq_iff_im.mp halpha_star.symm
      have ha_sq : jDoubleAlpha B j ^ 2 = ((‖jDoubleAlpha B j‖ : ℂ) ^ 2) := by
        have hn := Complex.normSq_apply (jDoubleAlpha B j)
        rw [← Complex.sq_norm, ha_im] at hn
        apply Complex.ext <;> simp [sq, ha_im]; linarith
      have hb_sq : jDoubleBeta B j ^ 2 = ((‖jDoubleBeta B j‖ : ℂ) ^ 2) := by
        linear_combination hsq_eq - ha_sq - hns
      have hb_im : (jDoubleBeta B j).im = 0 := by
        have hre := congrArg Complex.re hb_sq
        simp only [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero] at hre
        have hn := Complex.normSq_apply (jDoubleBeta B j)
        rw [← Complex.sq_norm] at hn
        nlinarith
      exact ⟨ha_im, hb_im⟩
    · right
      have ha_re : (jDoubleAlpha B j).re = 0 := by
        have hre := congrArg Complex.re halpha_star
        simp at hre
        linarith
      have ha_sq : jDoubleAlpha B j ^ 2 = -((‖jDoubleAlpha B j‖ : ℂ) ^ 2) := by
        have hn := Complex.normSq_apply (jDoubleAlpha B j)
        rw [← Complex.sq_norm, ha_re] at hn
        apply Complex.ext <;> simp [sq, ha_re]; linarith
      have hb_sq : jDoubleBeta B j ^ 2 = -((‖jDoubleBeta B j‖ : ℂ) ^ 2) := by
        linear_combination hsq_eq - ha_sq + hns
      have hb_re : (jDoubleBeta B j).re = 0 := by
        have hre := congrArg Complex.re hb_sq
        simp only [sq, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero] at hre
        have hn := Complex.normSq_apply (jDoubleBeta B j)
        rw [← Complex.sq_norm] at hn
        nlinarith
      exact ⟨ha_re, hb_re⟩
  refine ⟨⟨jDoubleAlpha B, jDoubleBeta B, hbeta_ne,
    fun j ↦ (hdelta_and_parity j).2, hnorm_sq, hdft_phi, fun j ↦ ?_⟩⟩
  rw [hdft_phiTilde_raw j, (hdelta_and_parity j).1, neg_smul, ← sub_eq_add_neg]

/-! ### Interpolation Theorem (b): Commutation and Joint Eigenbasis for `F_N^a` and `B_N^a` -/

/-- The coordinate projection `P_a` commutes with `J` when `2 * a + 1 ≤ N`. -/
theorem intervalProj_comm_jOp {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) (f : ZMod N → ℂ) :
    intervalProj N a (jOp N a f) = jOp N a (intervalProj N a f) := by
  have hdecomp : f = intervalProj N a f + intervalComplProj N a f :=
    (intervalProj_add_intervalComplProj N a f).symm
  have h1 : intervalProj N a (jOp N a (intervalProj N a f)) = jOp N a (intervalProj N a f) :=
    intervalProj_eq_self_iff.mpr (jOp_mapsTo_interval ha (intervalProj_mem_supportSubspace N a f))
  have h2 : intervalProj N a (jOp N a (intervalComplProj N a f)) = 0 := by
    ext x
    by_cases hx : x ∈ discreteInterval N a
    · rw [intervalProj_apply_of_mem _ hx]
      exact jOp_mapsTo_intervalCompl ha (intervalComplProj_mem_supportSubspace N a f) x (by
        simp [hx])
    · exact intervalProj_apply_of_notMem _ hx
  conv_lhs => rw [hdecomp, map_add, map_add, h1, h2, add_zero]

/-- Interpolation Theorem (b), part 1: the time-band limited DFT `F_N^a` commutes with `J`. -/
theorem timeBandLimitedDFT_comm_jOp {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) (f : ZMod N → ℂ) :
    timeBandLimitedDFT N a (jOp N a f) = jOp N a (timeBandLimitedDFT N a f) := by
  rw [timeBandLimitedDFT_apply, timeBandLimitedDFT_apply,
    intervalProj_comm_jOp ha, ← jOp_comm_dft, intervalProj_comm_jOp ha]

/-- The unnormalized inverse DFT `F_N^*` commutes with `J`. -/
theorem dftAdjoint_comm_jOp {N a : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    dftAdjoint N (jOp N a f) = jOp N a (dftAdjoint N f) := by
  rw [dftAdjoint_eq_nsmul_invDFT, dftAdjoint_eq_nsmul_invDFT, map_smul]
  congr 1; apply ZMod.dft.injective
  rw [ZMod.dft.apply_symm_apply, ← jOp_comm_dft, ZMod.dft.apply_symm_apply]

/-- Interpolation Theorem (b), part 2: the time-band limiting operator `B_N^a` commutes with `J`. -/
theorem timeBandLimitingOp_comm_jOp {N a : ℕ} [NeZero N] (ha : 2 * a + 1 ≤ N) (f : ZMod N → ℂ) :
    timeBandLimitingOp N a (jOp N a f) = jOp N a (timeBandLimitingOp N a f) := by
  rw [timeBandLimitingOp_apply, timeBandLimitingOp_apply,
    timeBandLimitedDFT_comm_jOp ha, dftAdjoint_comm_jOp, intervalProj_comm_jOp ha]

/-- Interpolation Theorem (b), part 3: the eigenbasis `{ρ_k, φ_j, \tilde φ_j}` of `J` jointly
diagonalizes `F_N^a` and `B_N^a`. -/
theorem joint_eigenbasis_timeBandLimited {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) (B : JOrthonormalEigenbasis N a) :
    (∀ k : Fin (4 * a + 2 - N),
      timeBandLimitedDFT N a (B.rho k) = 𝓕 (B.rho k) ∧
        (∃ lam : ℂ, 𝓕 (B.rho k) = lam • B.rho k ∧
          timeBandLimitedDFT N a (B.rho k) = lam • B.rho k) ∧
        timeBandLimitingOp N a (B.rho k) = (N : ℂ) • B.rho k) ∧
    (∀ j : Fin (N - (2 * a + 1)),
      timeBandLimitedDFT N a (B.phi j) = jDoubleAlpha B j • B.phi j ∧
        timeBandLimitingOp N a (B.phi j) = ((‖jDoubleAlpha B j‖ ^ 2 : ℝ) : ℂ) • B.phi j) ∧
    (∀ j : Fin (N - (2 * a + 1)),
      timeBandLimitedDFT N a (B.phiTilde j) = 0 ∧
        timeBandLimitingOp N a (B.phiTilde j) = 0) := by
  have hdft_phi : ∀ j, 𝓕 (B.phi j) =
      jDoubleAlpha B j • B.phi j + jDoubleBeta B j • B.phiTilde j := fun j ↦
    doubleEig_eigenvector_decomp ha ha4 B j (by rw [jOp_comm_dft, B.jOp_phi j, map_smul])
  have hp_phiT : ∀ j, intervalProj N a (B.phiTilde j) = 0 := fun j ↦ by
    ext x; by_cases hx : x ∈ discreteInterval N a
    · rw [intervalProj_apply_of_mem _ hx]; exact B.phiTilde_supp j x (by simp [hx])
    · exact intervalProj_apply_of_notMem _ hx
  refine ⟨fun k ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hrho_mem := B.rho_mem_restrictedDFT k
    have htbl : timeBandLimitedDFT N a (B.rho k) = 𝓕 (B.rho k) :=
      timeBandLimitedDFT_eq_dft_of_mem hrho_mem
    have htbl2 : timeBandLimitingOp N a (B.rho k) = (N : ℂ) • B.rho k :=
      timeBandLimitingOp_eq_nsmul_of_mem hrho_mem
    let u : supportSubspace N (discreteInterval N a) := ⟨B.rho k, hrho_mem.1⟩
    let v : supportSubspace N (discreteInterval N a) :=
      ⟨𝓕 (B.rho k), (dft_mem_restrictedDFTSubspace hrho_mem).1⟩
    have hu_eig : u ∈ Module.End.eigenspace (jIntervalEnd N a ha) (B.simpleEig k : ℂ) := by
      rw [Module.End.mem_eigenspace_iff]; ext x; exact congrFun (B.jOp_rho k) x
    have hv_eig : v ∈ Module.End.eigenspace (jIntervalEnd N a ha) (B.simpleEig k : ℂ) := by
      rw [Module.End.mem_eigenspace_iff]; ext x
      have hcomm := congrFun (jOp_comm_dft N a (B.rho k)) x
      rw [B.jOp_rho k, map_smul] at hcomm; exact hcomm
    let uEig : Module.End.eigenspace (jIntervalEnd N a ha) (B.simpleEig k : ℂ) := ⟨u, hu_eig⟩
    let vEig : Module.End.eigenspace (jIntervalEnd N a ha) (B.simpleEig k : ℂ) := ⟨v, hv_eig⟩
    have hu_ne : uEig ≠ 0 := by
      intro h0
      have hnorm := B.orthonormal_basis.1 (Sum.inl k)
      have hv0 : jBasisVec B (Sum.inl k) = 0 := by
        ext x; simp only [jBasisVec, Sum.elim_inl, PiLp.zero_apply, WithLp.ofLp_toLp]
        exact congrFun (congrArg (fun z ↦ z.1.1) h0) x
      change ‖jBasisVec B (Sum.inl k)‖ = 1 at hnorm
      rw [hv0, norm_zero] at hnorm; exact zero_ne_one hnorm
    obtain ⟨lam, hlam⟩ :=
      exists_smul_eq_of_finrank_le_one (jOp_simple_on_interval ha (B.simpleEig k : ℂ)) hu_ne vEig
    have hdft_lam : 𝓕 (B.rho k) = lam • B.rho k := congrArg (fun z ↦ z.1.1) hlam.symm
    exact ⟨htbl, ⟨lam, hdft_lam, htbl.trans hdft_lam⟩, htbl2⟩
  · have hp_phi : intervalProj N a (B.phi j) = B.phi j :=
      intervalProj_eq_self_iff.mpr (B.phi_supp j)
    have htbl : timeBandLimitedDFT N a (B.phi j) = jDoubleAlpha B j • B.phi j := by
      rw [timeBandLimitedDFT_apply, hp_phi, hdft_phi j, map_add, map_smul, map_smul,
        hp_phi, hp_phiT j, smul_zero, add_zero]
    have hadj_phi : dftAdjoint N (B.phi j) =
        star (jDoubleAlpha B j) • B.phi j + star (jDoubleBeta B j) • B.phiTilde j := by
      ext x
      have h1 : dftAdjoint N (B.phi j) x = 𝓕 (B.phi j) (-x) := by
        rw [dftAdjoint_apply, ZMod.dft_apply]; simp only [smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ring
      rw [h1, dft_neg_eq_star_of_real (B.phi_real j), hdft_phi j]
      simp [Complex.conj_eq_iff_im.mpr (B.phi_real j x),
        Complex.conj_eq_iff_im.mpr (B.phiTilde_real j x)]
    have htbl2 : timeBandLimitingOp N a (B.phi j) =
        ((‖jDoubleAlpha B j‖ ^ 2 : ℝ) : ℂ) • B.phi j := by
      rw [timeBandLimitingOp_apply, htbl, map_smul, hadj_phi, map_smul, map_add, map_smul,
        map_smul, hp_phi, hp_phiT j, smul_zero, add_zero, smul_smul,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact ⟨htbl, htbl2⟩
  · have htbl : timeBandLimitedDFT N a (B.phiTilde j) = 0 := by
      rw [timeBandLimitedDFT_apply, hp_phiT j, map_zero, map_zero]
    have htbl2 : timeBandLimitingOp N a (B.phiTilde j) = 0 := by
      rw [timeBandLimitingOp_apply, htbl, map_zero, map_zero]
    exact ⟨htbl, htbl2⟩

/-! ### Interpolation Theorem (c): Explicit Fourier Interpolation Formula -/

/-- The discrete interval `[-a, a]` as a `Finset (ZMod N)`. -/
noncomputable def discreteIntervalFinset (N a : ℕ) [NeZero N] : Finset (ZMod N) := by
  classical
  exact (discreteInterval N a).toFinset

@[simp, grind =]
theorem mem_discreteIntervalFinset_iff {N a : ℕ} [NeZero N] {y : ZMod N} :
    y ∈ discreteIntervalFinset N a ↔ y ∈ discreteInterval N a := by
  classical
  simp [discreteIntervalFinset]

/-- Interpolation kernel `v_y(x) = ∑_{j=1}^s (-α_j / β_j) φ_j(y) \tilde φ_j(x)`
(Interpolation Theorem (c)). -/
noncomputable def interpCoeffV {N a : ℕ} [NeZero N] (B : JOrthonormalEigenbasis N a)
    (y x : ZMod N) : ℂ :=
  ∑ j : Fin (N - (2 * a + 1)),
    (-jDoubleAlpha B j / jDoubleBeta B j) * B.phi j y * B.phiTilde j x

/-- Interpolation kernel `w_y(x) = ∑_{j=1}^s (1 / β_j) φ_j(y) \tilde φ_j(x)`
(Interpolation Theorem (c)). -/
noncomputable def interpCoeffW {N a : ℕ} [NeZero N] (B : JOrthonormalEigenbasis N a)
    (y x : ZMod N) : ℂ :=
  ∑ j : Fin (N - (2 * a + 1)),
    (1 / jDoubleBeta B j) * B.phi j y * B.phiTilde j x

/-- Interpolation Theorem (c): every `f : ZMod N → ℂ` is reconstructed on `[-a, a]'` from its
values and the values of `𝓕 f` on `[-a, a]`. -/
theorem fourier_interpolation_formula {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) (B : JOrthonormalEigenbasis N a)
    (f : ZMod N → ℂ) {x : ZMod N} (hx : x ∈ discreteIntervalCompl N a) :
    f x = ∑ y ∈ discreteIntervalFinset N a,
      (interpCoeffV B y x * f y + interpCoeffW B y x * 𝓕 f y) := by
  obtain ⟨D⟩ := exists_jDoubleEigenspaceDFTData ha ha4 B
  have hD_ab : ∀ j, D.alpha j = jDoubleAlpha B j ∧ D.beta j = jDoubleBeta B j := by
    intro j
    have hnorm_sum : ∀ {u : ZMod N → ℂ} (hu_r : ∀ y, (u y).im = 0),
        ‖WithLp.toLp 2 u‖ = 1 → ∑ y : ZMod N, u y * u y = 1 := by
      intro u hu_r hn
      have h1 : ⟪WithLp.toLp 2 u, WithLp.toLp 2 u⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hn]; norm_num
      rwa [inner_toLp_of_real hu_r] at h1
    have hn1 := hnorm_sum (B.phi_real j) (B.orthonormal_basis.1 (Sum.inr (Sum.inl j)))
    have hn2 := hnorm_sum (B.phiTilde_real j) (B.orthonormal_basis.1 (Sum.inr (Sum.inr j)))
    have ho : ∑ x : ZMod N, B.phi j x * B.phiTilde j x = 0 := by
      have h0 : ⟪WithLp.toLp 2 (B.phi j), WithLp.toLp 2 (B.phiTilde j)⟫_ℂ = 0 :=
        B.orthonormal_basis.2 (show Sum.inr (Sum.inl j) ≠ Sum.inr (Sum.inr j) by simp)
      rwa [inner_toLp_of_real (B.phi_real j)] at h0
    have ho' : ∑ x : ZMod N, B.phiTilde j x * B.phi j x = 0 := by simpa [mul_comm] using ho
    refine ⟨?_, ?_⟩
    · change D.alpha j = ∑ x : ZMod N, 𝓕 (B.phi j) x * B.phi j x
      rw [D.dft_phi j]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, hn1, ho', mul_one, mul_zero, add_zero]
    · change D.beta j = ∑ x : ZMod N, 𝓕 (B.phi j) x * B.phiTilde j x
      rw [D.dft_phi j]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, hn2, ho, mul_one, mul_zero, zero_add]
  let b := jOrthonormalBasis ha ha4 B
  have hcoe : ∀ i, b i = jBasisVec B i := fun i ↦
    congrFun (OrthonormalBasis.coe_mk B.orthonormal_basis _) i
  have hrepr := b.sum_repr' (WithLp.toLp 2 f)
  let cCoeff : Fin (N - (2 * a + 1)) → ℂ := fun j ↦ ∑ y : ZMod N, f y * B.phi j y
  let dCoeff : Fin (N - (2 * a + 1)) → ℂ := fun j ↦ ∑ y : ZMod N, f y * B.phiTilde j y
  have hf_exp : f = (∑ k : Fin (4 * a + 2 - N),
      ⟪WithLp.toLp 2 (B.rho k), WithLp.toLp 2 f⟫_ℂ • B.rho k) +
      ∑ j : Fin (N - (2 * a + 1)), (cCoeff j • B.phi j + dCoeff j • B.phiTilde j) := by
    ext z
    have hz := congrFun (congrArg WithLp.ofLp hrepr) z
    simp only [hcoe, Fintype.sum_sum_type, WithLp.ofLp_add, Pi.add_apply, ofLp_sum_apply,
      jBasisVec, Sum.elim_inl, Sum.elim_inr, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hz
    rw [← hz]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      inner_toLp_of_real (B.phi_real _), inner_toLp_of_real (B.phiTilde_real _), cCoeff, dCoeff]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
  have hfx : f x = ∑ j : Fin (N - (2 * a + 1)), dCoeff j * B.phiTilde j x := by
    have hx_not : x ∉ discreteInterval N a := by rwa [mem_discreteIntervalCompl_iff] at hx
    have hrow := congrFun hf_exp x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hrho_x : ∀ k, B.rho k x = 0 := fun k ↦ (B.rho_mem_restrictedDFT k).1 x hx_not
    have hphi_x : ∀ j, B.phi j x = 0 := fun j ↦ B.phi_supp j x hx_not
    simp only [hrho_x, hphi_x, mul_zero, Finset.sum_const_zero, zero_add] at hrow
    exact hrow
  have hd_rel : ∀ j : Fin (N - (2 * a + 1)),
      ∑ y : ZMod N, 𝓕 f y * B.phi j y =
        cCoeff j * jDoubleAlpha B j + dCoeff j * jDoubleBeta B j := by
    intro j
    have hdft_exp : 𝓕 f =
        (∑ k : Fin (4 * a + 2 - N),
          ⟪WithLp.toLp 2 (B.rho k), WithLp.toLp 2 f⟫_ℂ • 𝓕 (B.rho k)) +
        ∑ j' : Fin (N - (2 * a + 1)),
          (cCoeff j' • 𝓕 (B.phi j') + dCoeff j' • 𝓕 (B.phiTilde j')) := by
      conv_lhs => rw [hf_exp]
      simp only [map_add, map_smul, map_sum]
    have hinner : ∑ y : ZMod N, 𝓕 f y * B.phi j y =
        ⟪WithLp.toLp 2 (B.phi j), WithLp.toLp 2 (𝓕 f)⟫_ℂ := by
      rw [inner_toLp_of_real (B.phi_real j) (𝓕 f)]
      exact Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    rw [hinner, hdft_exp]
    have htoLp : WithLp.toLp 2 ((∑ k : Fin (4 * a + 2 - N),
        ⟪WithLp.toLp 2 (B.rho k), WithLp.toLp 2 f⟫_ℂ • 𝓕 (B.rho k)) +
        ∑ j' : Fin (N - (2 * a + 1)),
          (cCoeff j' • 𝓕 (B.phi j') + dCoeff j' • 𝓕 (B.phiTilde j'))) =
        (∑ k : Fin (4 * a + 2 - N),
          ⟪WithLp.toLp 2 (B.rho k), WithLp.toLp 2 f⟫_ℂ • WithLp.toLp 2 (𝓕 (B.rho k))) +
        ∑ j' : Fin (N - (2 * a + 1)),
          (cCoeff j' • WithLp.toLp 2 (𝓕 (B.phi j')) +
            dCoeff j' • WithLp.toLp 2 (𝓕 (B.phiTilde j'))) := by
      ext z
      simp only [WithLp.ofLp_add, Pi.add_apply, ofLp_sum_apply,
        Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [htoLp, inner_add_right, inner_sum, inner_sum]
    have hrho_orth : ∑ k : Fin (4 * a + 2 - N),
        ⟪WithLp.toLp 2 (B.phi j),
          ⟪WithLp.toLp 2 (B.rho k), WithLp.toLp 2 f⟫_ℂ • WithLp.toLp 2 (𝓕 (B.rho k))⟫_ℂ = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      obtain ⟨_, ⟨lam, hlam, _⟩, _⟩ := (joint_eigenbasis_timeBandLimited ha ha4 B).1 k
      have hvec : WithLp.toLp 2 (𝓕 (B.rho k)) = lam • WithLp.toLp 2 (B.rho k) := by
        ext z; simp [hlam]
      have horth : ⟪WithLp.toLp 2 (B.phi j), WithLp.toLp 2 (B.rho k)⟫_ℂ = 0 :=
        B.orthonormal_basis.2 (show Sum.inr (Sum.inl j) ≠ Sum.inl k by simp)
      rw [hvec, inner_smul_right, inner_smul_right, horth, mul_zero, mul_zero]
    have hphi_vec : ∀ j', WithLp.toLp 2 (𝓕 (B.phi j')) =
        jDoubleAlpha B j' • WithLp.toLp 2 (B.phi j') +
          jDoubleBeta B j' • WithLp.toLp 2 (B.phiTilde j') := fun j' ↦ by
      ext z; simp [D.dft_phi j', (hD_ab j').1, (hD_ab j').2]
    have hphiT_vec : ∀ j', WithLp.toLp 2 (𝓕 (B.phiTilde j')) =
        jDoubleBeta B j' • WithLp.toLp 2 (B.phi j') -
          jDoubleAlpha B j' • WithLp.toLp 2 (B.phiTilde j') := fun j' ↦ by
      ext z; simp [D.dft_phiTilde j', (hD_ab j').1, (hD_ab j').2]
    rw [hrho_orth, zero_add, Finset.sum_eq_single j]
    · have hn1 : ‖WithLp.toLp 2 (B.phi j)‖ = 1 :=
        B.orthonormal_basis.1 (Sum.inr (Sum.inl j))
      have h11 : ⟪WithLp.toLp 2 (B.phi j), WithLp.toLp 2 (B.phi j)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hn1]; norm_num
      have h12 : ⟪WithLp.toLp 2 (B.phi j), WithLp.toLp 2 (B.phiTilde j)⟫_ℂ = 0 :=
        B.orthonormal_basis.2 (show Sum.inr (Sum.inl j) ≠ Sum.inr (Sum.inr j) by simp)
      rw [inner_add_right, inner_smul_right, inner_smul_right, hphi_vec j, hphiT_vec j,
        inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, h11, h12]
      ring
    · intro j' _ hj'
      have ho1 : ⟪WithLp.toLp 2 (B.phi j), WithLp.toLp 2 (B.phi j')⟫_ℂ = 0 :=
        B.orthonormal_basis.2 (show Sum.inr (Sum.inl j) ≠ Sum.inr (Sum.inl j') by simp [hj'.symm])
      have ho2 : ⟪WithLp.toLp 2 (B.phi j), WithLp.toLp 2 (B.phiTilde j')⟫_ℂ = 0 :=
        B.orthonormal_basis.2 (show Sum.inr (Sum.inl j) ≠ Sum.inr (Sum.inr j') by simp)
      rw [inner_add_right, inner_smul_right, inner_smul_right, hphi_vec j', hphiT_vec j',
        inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, ho1, ho2]
      ring
    · intro h; exact absurd (Finset.mem_univ j) h
  have hd_formula : ∀ j : Fin (N - (2 * a + 1)),
      dCoeff j = ∑ y ∈ discreteIntervalFinset N a,
        ((-jDoubleAlpha B j / jDoubleBeta B j) * B.phi j y * f y +
          (1 / jDoubleBeta B j) * B.phi j y * 𝓕 f y) := by
    intro j
    have hb : jDoubleBeta B j ≠ 0 := (hD_ab j).2 ▸ D.beta_ne_zero j
    have hsum_full : dCoeff j = ∑ y : ZMod N,
        ((-jDoubleAlpha B j / jDoubleBeta B j) * B.phi j y * f y +
          (1 / jDoubleBeta B j) * B.phi j y * 𝓕 f y) := by
      have h1 : ∑ y : ZMod N,
          ((-jDoubleAlpha B j / jDoubleBeta B j) * B.phi j y * f y +
            (1 / jDoubleBeta B j) * B.phi j y * 𝓕 f y) =
          (-jDoubleAlpha B j / jDoubleBeta B j) * cCoeff j +
            (1 / jDoubleBeta B j) * (∑ y : ZMod N, 𝓕 f y * B.phi j y) := by
        simp only [Finset.sum_add_distrib, cCoeff, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun y _ ↦ by ring
      rw [h1, hd_rel j]
      field_simp [hb]
      ring
    rw [hsum_full]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
    rw [mem_discreteIntervalFinset_iff] at hy
    simp [B.phi_supp j y hy]
  rw [hfx]
  simp_rw [hd_formula, Finset.sum_mul, interpCoeffV, interpCoeffW, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end FourierUniquenessAndDoubleEigenspace

/-! ### Section 7: Jacobi Theta Function `θ_N`, Lemma 7.1, and Theta Interpolation -/

section ThetaFunctions

/-- The scaled Jacobi theta function `θ_N(z, τ) = exp(π i τ z^2 / N) ϑ(z τ, N τ)`
(Section 7 of Casper–Yakimov). -/
noncomputable def thetaN (N : ℕ) (z τ : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * τ * z ^ 2 / (N : ℂ)) *
    jacobiTheta₂ (z * τ) ((N : ℂ) * τ)

/-- Series representation `θ_N(z, τ) = ∑_{n ∈ ℤ} exp(π i τ (z + n N)^2 / N)`. -/
theorem thetaN_eq_tsum {N : ℕ} (hN : 0 < N) (z τ : ℂ) :
    thetaN N z τ =
      ∑' n : ℤ, Complex.exp (Real.pi * Complex.I * τ * (z + (n : ℂ) * (N : ℂ)) ^ 2 / (N : ℂ)) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [thetaN, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  calc Real.pi * Complex.I * τ * z ^ 2 / (N : ℂ) +
        (2 * Real.pi * Complex.I * (n : ℂ) * (z * τ) +
          Real.pi * Complex.I * (n : ℂ) ^ 2 * ((N : ℂ) * τ))
      = (Real.pi * Complex.I * τ * z ^ 2 +
          (2 * Real.pi * Complex.I * (n : ℂ) * (z * τ) +
            Real.pi * Complex.I * (n : ℂ) ^ 2 * ((N : ℂ) * τ)) * (N : ℂ)) / (N : ℂ) := by
        rw [add_div, mul_div_cancel_right₀ _ hNc]
    _ = Real.pi * Complex.I * τ * (z + (n : ℂ) * (N : ℂ)) ^ 2 / (N : ℂ) := by
        congr 1; ring

/-- `θ_N(-z, τ) = θ_N(z, τ)`. -/
@[simp]
theorem thetaN_neg_left (N : ℕ) (z τ : ℂ) : thetaN N (-z) τ = thetaN N z τ := by
  simp only [thetaN, neg_sq, neg_mul, jacobiTheta₂_neg_left]

/-- `θ_N(z + m N, τ) = θ_N(z, τ)` for every `m : ℤ`. -/
theorem thetaN_add_int_mul {N : ℕ} (hN : 0 < N) (z τ : ℂ) (m : ℤ) :
    thetaN N (z + (m : ℂ) * (N : ℂ)) τ = thetaN N z τ := by
  rw [thetaN_eq_tsum hN, thetaN_eq_tsum hN, ← (Equiv.addRight (-m)).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_neg]
  congr 3
  ring

private def intModEquiv (N : ℕ) (hN : 0 < N) : ℤ × Fin N ≃ ℤ where
  toFun p := p.1 * (N : ℤ) + (p.2 : ℤ)
  invFun m :=
    (m / (N : ℤ),
      ⟨(m % (N : ℤ)).toNat, by
        have hpos : (0 : ℤ) < N := Nat.cast_pos.mpr hN
        have hnonneg : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m hpos.ne'
        have hlt : m % (N : ℤ) < N := Int.emod_lt_of_pos m hpos
        omega⟩)
  left_inv p := by
    have hpos : (0 : ℤ) < N := Nat.cast_pos.mpr hN
    have hj0 : (0 : ℤ) ≤ p.2 := Nat.cast_nonneg _
    have hjlt : (p.2 : ℤ) < N := Nat.cast_lt.mpr p.2.2
    ext
    · dsimp only
      rw [add_comm, Int.add_mul_ediv_right _ _ hpos.ne', Int.ediv_eq_zero_of_lt hj0 hjlt, zero_add]
    · dsimp only
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt hj0 hjlt, Int.toNat_natCast]
  right_inv m := by
    have hpos : (0 : ℤ) < N := Nat.cast_pos.mpr hN
    have hnonneg : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m hpos.ne'
    dsimp only
    rw [Int.ofNat_toNat, max_eq_left hnonneg, mul_comm, Int.mul_ediv_add_emod]

/-- Lemma 7.1: for `0 < N`, `0 < τ.im`, and `k : ℤ`, the discrete Fourier transform of
`x ↦ θ_N(x, τ)` on `ZMod N` is `ϑ(-k / N, τ / N)`. -/
theorem dft_thetaN {N : ℕ} [NeZero N] (hN : 0 < N) {τ : ℂ} (hτ : 0 < τ.im) (k : ℤ) :
    𝓕 (fun x : ZMod N ↦ thetaN N (x.val : ℂ) τ) (k : ZMod N) =
      jacobiTheta₂ (-(k : ℂ) / (N : ℂ)) (τ / (N : ℂ)) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hτN : 0 < (τ / (N : ℂ)).im := by
    have hdiv : (τ / (N : ℂ)).im = τ.im / (N : ℝ) := by simp
    rw [hdiv]
    exact div_pos hτ hNr
  rw [ZMod.dft_apply]
  have hsum_fin : ∑ x : ZMod N,
      ZMod.stdAddChar (-(x * (k : ZMod N))) • thetaN N (x.val : ℂ) τ =
      ∑ j : Fin N,
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) *
          thetaN N (j : ℂ) τ := by
    let e : ZMod N ≃ Fin N :=
      { toFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
        invFun := fun j ↦ (j.1 : ZMod N)
        left_inv := fun x ↦ ZMod.natCast_zmod_val x
        right_inv := fun j ↦ by simp [ZMod.val_natCast, Nat.mod_eq_of_lt j.2] }
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    simp only [e, Equiv.coe_fn_mk, smul_eq_mul]
    congr 1
    calc ZMod.stdAddChar (-(x * (k : ZMod N)))
        = ZMod.stdAddChar (-(((x.val : ℕ) : ZMod N) * (k : ZMod N))) := by
            rw [ZMod.natCast_zmod_val]
      _ = ZMod.stdAddChar (-(((x.val : ℤ) : ZMod N) * (k : ZMod N))) := by simp
      _ = ZMod.stdAddChar (((-(x.val : ℤ) * k : ℤ) : ZMod N)) := by
            rw [← Int.cast_mul, ← Int.cast_neg, neg_mul]
      _ = Complex.exp (-2 * Real.pi * Complex.I * (x.val : ℂ) * (k : ℂ) / (N : ℂ)) := by
            rw [ZMod.stdAddChar_coe]; congr 1; push_cast; ring
  rw [hsum_fin]
  have hterm : ∀ j : Fin N,
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) *
        thetaN N (j : ℂ) τ =
      ∑' n : ℤ, jacobiTheta₂_term (intModEquiv N hN (n, j))
        (-(k : ℂ) / (N : ℂ)) (τ / (N : ℂ)) := by
    intro j
    rw [thetaN_eq_tsum hN, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [jacobiTheta₂_term, intModEquiv]
    simp only [Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    calc Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) *
          Complex.exp (Real.pi * Complex.I * τ * ((j : ℂ) + (n : ℂ) * (N : ℂ)) ^ 2 / (N : ℂ))
        = Complex.exp (((-n * k : ℤ) : ℂ) * ((2 : ℂ) * Real.pi * Complex.I)) *
            (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) *
              Complex.exp
                (Real.pi * Complex.I * τ * ((j : ℂ) + (n : ℂ) * (N : ℂ)) ^ 2 / (N : ℂ))) := by
          have hexp1 : Complex.exp (((-n * k : ℤ) : ℂ) * ((2 : ℂ) * Real.pi * Complex.I)) = 1 := by
            convert Complex.exp_int_mul_two_pi_mul_I (-n * k)
          rw [hexp1, one_mul]
      _ = Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (N : ℂ) + (j : ℂ)) *
            (-(k : ℂ) / (N : ℂ)) +
            Real.pi * Complex.I * ((n : ℂ) * (N : ℂ) + (j : ℂ)) ^ 2 * (τ / (N : ℂ))) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          rw [Int.cast_mul, Int.cast_neg]
          field_simp [hNc]
          ring
  simp_rw [hterm]
  have hsumm : Summable (fun m : ℤ ↦ jacobiTheta₂_term m (-(k : ℂ) / (N : ℂ)) (τ / (N : ℂ))) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr hτN
  have hsumm_prod : Summable (fun p : ℤ × Fin N ↦
      jacobiTheta₂_term (intModEquiv N hN p) (-(k : ℂ) / (N : ℂ)) (τ / (N : ℂ))) :=
    hsumm.comp_injective (intModEquiv N hN).injective
  have hsum_finset : ∀ t : Finset (Fin N), Summable (fun n : ℤ ↦
      ∑ j ∈ t, jacobiTheta₂_term (intModEquiv N hN (n, j)) (-(k : ℂ) / (N : ℂ)) (τ / (N : ℂ))) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      refine ((hsumm_prod.comp_injective fun n₁ n₂ h ↦ (Prod.mk.inj h).1).add ih).congr
        fun n ↦ (Finset.sum_cons (f := fun j ↦
          jacobiTheta₂_term (intModEquiv N hN (n, j)) (-(k : ℂ) / (N : ℂ)) (τ / (N : ℂ))) ha).symm
  symm
  rw [jacobiTheta₂, ← (intModEquiv N hN).tsum_eq,
    hsumm_prod.tsum_prod' (fun _ ↦ Summable.of_finite)]
  simp_rw [tsum_fintype]
  induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    rw [Summable.tsum_add, ih]
    · exact hsumm_prod.comp_injective fun n₁ n₂ h ↦ (Prod.mk.inj h).1
    · exact hsum_finset s

/-- Modular relation `ϑ(-k / N, τ / N) = (-i τ / N)^{-1/2} θ_N(-k, -1 / τ)` from Jacobi's
functional equation (Lemma 7.1). -/
theorem thetaN_neg_inv_eq {N : ℕ} (hN : 0 < N) (k τ : ℂ) (hτ : τ ≠ 0) :
    jacobiTheta₂ (-k / (N : ℂ)) (τ / (N : ℂ)) =
      (1 / (-Complex.I * (τ / (N : ℂ))) ^ (1 / 2 : ℂ)) * thetaN N (-k) (-1 / τ) := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [jacobiTheta₂_functional_equation, thetaN, ← mul_assoc]
  congr 1
  · congr 1
    field_simp [hNc, hτ]
  · conv_rhs => rw [← jacobiTheta₂_neg_left]
    congr 1 <;> field_simp [hNc, hτ]

/-- Theta-function interpolation identity (Section 7, proof of Interpolation Theorem (d))
obtained by specializing
`fourier_interpolation_formula` to `x ↦ θ_N(x, τ)`. -/
theorem theta_interpolation_identity {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) (B : JOrthonormalEigenbasis N a)
    {τ : ℂ} (hτ : 0 < τ.im) {x : ZMod N} (hx : x ∈ discreteIntervalCompl N a) :
    thetaN N (x.val : ℂ) τ = ∑ y ∈ discreteIntervalFinset N a,
      (interpCoeffV B y x * thetaN N (y.val : ℂ) τ +
        interpCoeffW B y x * jacobiTheta₂ (-(y.val : ℂ) / (N : ℂ)) (τ / (N : ℂ))) := by
  have hN : 0 < N := NeZero.pos N
  have h := fourier_interpolation_formula ha ha4 B
    (fun z : ZMod N ↦ thetaN N (z.val : ℂ) τ) hx
  refine h.trans (Finset.sum_congr rfl fun y _ ↦ ?_)
  have hy : (y : ZMod N) = ((y.val : ℤ) : ZMod N) := by simp
  have hdft := dft_thetaN hN hτ (y.val : ℤ)
  rw [← hy] at hdft
  push_cast at hdft
  rw [hdft]

/-! ### Wronskian Identities, `N = 4, a = 1` Counterexample, Folded Repair, and Example 7.2 -/

section WronskianAndExamples

/-- The Wronskian determinant `W(f_0, ..., f_{n-1})(τ) = det (f_c^{(r)}(τ))_{0 ≤ r, c < n}`. -/
noncomputable def wronskian {n : ℕ} (fs : Fin n → ℂ → ℂ) (τ : ℂ) : ℂ :=
  Matrix.det (Matrix.of fun r c : Fin n ↦ iteratedDeriv r.1 (fs c) τ)

/-- The unfolded `(4a + 2)`-tuple of theta functions `(θ_N(-a, τ), ..., θ_N(a, τ),
ϑ(-(-a)/N, τ/N), ..., ϑ(-a/N, τ/N))` in Interpolation Theorem (d) of `arXiv:2407.20379`. -/
noncomputable def unfoldedThetaList (N a : ℕ) : Fin (4 * a + 2) → ℂ → ℂ := fun i τ ↦
  if i.1 < 2 * a + 1 then
    thetaN N ((i.1 : ℤ) - (a : ℤ) : ℂ) τ
  else
    jacobiTheta₂ (-(((i.1 - (2 * a + 1) : ℕ) : ℤ) - (a : ℤ) : ℂ) / (N : ℂ)) (τ / (N : ℂ))

/-- For every `a ≥ 1`, symmetric columns `±a` coincide in `unfoldedThetaList N a`, so the
unfolded `(4a + 2) × (4a + 2)` denominator Wronskian and every single-column-replaced numerator
Wronskian vanish identically for all `τ : ℂ`. -/
theorem interpolation_wronskian_unfolded_vanishes_of_pos (N a : ℕ) (ha : 1 ≤ a) (τ : ℂ) :
    wronskian (unfoldedThetaList N a) τ = 0 ∧
      ∀ (idx : Fin (4 * a + 2)) (g : ℂ → ℂ),
        wronskian (Function.update (unfoldedThetaList N a) idx g) τ = 0 := by
  let i1 : Fin (4 * a + 2) := ⟨0, by omega⟩
  let i2 : Fin (4 * a + 2) := ⟨2 * a, by omega⟩
  let j1 : Fin (4 * a + 2) := ⟨2 * a + 1, by omega⟩
  let j2 : Fin (4 * a + 2) := ⟨4 * a + 1, by omega⟩
  have hi_ne : i1 ≠ i2 := fun h ↦ by have := Fin.mk.inj h; omega
  have hj_ne : j1 ≠ j2 := fun h ↦ by have := Fin.mk.inj h; omega
  have hi_eq : unfoldedThetaList N a i1 = unfoldedThetaList N a i2 := by
    ext τ'
    simp only [unfoldedThetaList, i1, i2, show 0 < 2 * a + 1 by omega,
      show 2 * a < 2 * a + 1 by omega, reduceIte]
    have harg : (((0 : ℕ) : ℤ) - (a : ℤ) : ℂ) = -(((2 * a : ℕ) : ℤ) - (a : ℤ) : ℂ) := by
      push_cast; ring
    rw [harg, thetaN_neg_left]
  have hj_eq : unfoldedThetaList N a j1 = unfoldedThetaList N a j2 := by
    ext τ'
    simp only [unfoldedThetaList, j1, j2, show ¬(2 * a + 1 < 2 * a + 1) by omega,
      show ¬(4 * a + 1 < 2 * a + 1) by omega, reduceIte]
    have hsub1 : 2 * a + 1 - (2 * a + 1) = 0 := by omega
    have hsub2 : 4 * a + 1 - (2 * a + 1) = 2 * a := by omega
    rw [hsub1, hsub2]
    have harg : (-(((0 : ℕ) : ℤ) - (a : ℤ) : ℂ) / (N : ℂ)) =
        -(-(((2 * a : ℕ) : ℤ) - (a : ℤ) : ℂ) / (N : ℂ)) := by
      push_cast; ring
    rw [harg, jacobiTheta₂_neg_left]
  refine ⟨Matrix.det_zero_of_column_eq hi_ne (fun r ↦ by simp [hi_eq]), fun idx g ↦ ?_⟩
  by_cases hidx : idx = i1 ∨ idx = i2
  · have hne1 : idx ≠ j1 := by
      rcases hidx with rfl | rfl <;> intro h <;> have := Fin.mk.inj h <;> omega
    have hne2 : idx ≠ j2 := by
      rcases hidx with rfl | rfl <;> intro h <;> have := Fin.mk.inj h <;> omega
    exact Matrix.det_zero_of_column_eq hj_ne (fun r ↦ by
      simp [Function.update_of_ne hne1.symm, Function.update_of_ne hne2.symm, hj_eq])
  · push Not at hidx
    exact Matrix.det_zero_of_column_eq hi_ne (fun r ↦ by
      simp [Function.update_of_ne hidx.1.symm, Function.update_of_ne hidx.2.symm, hi_eq])

/-- Explicit witness at `N = 4, a = 1`: `(N = 4, a = 1)` satisfies `2a + 1 ≤ N ≤ 4a + 2`, the
interpolation coefficients at `y = 0, x = 2` are `v_0(2) = 1 / 3 ≠ 0` and `w_0(2) = 1 / 3 ≠ 0`,
yet both the unfolded `6 × 6` denominator Wronskian and every numerator Wronskian vanish
identically for all `τ : ℂ`. -/
theorem interpolation_wronskian_counterexample_N4_a1 (B : JOrthonormalEigenbasis 4 1) :
    (2 * 1 + 1 ≤ 4 ∧ 4 ≤ 4 * 1 + 2) ∧
      interpCoeffV B 0 2 = 1 / 3 ∧ interpCoeffW B 0 2 = 1 / 3 ∧
      (∀ τ : ℂ, wronskian (unfoldedThetaList 4 1) τ = 0 ∧
        ∀ (idx : Fin 6) (g : ℂ → ℂ),
          wronskian (Function.update (unfoldedThetaList 4 1) idx g) τ = 0) := by
  have ha : 2 * 1 + 1 ≤ 4 := by omega
  have ha4 : 4 ≤ 4 * 1 + 2 := by omega
  have hfin_img : discreteIntervalFinset 4 1 = Finset.univ.image (intervalEmbed 4 1) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_discreteIntervalFinset_iff]
    exact (Set.ext_iff.mp (range_intervalEmbed 4 1) y).symm
  have hfin_eq : discreteIntervalFinset 4 1 = {0, 1, 3} := by rw [hfin_img]; decide
  have hx2 : (2 : ZMod 4) ∈ discreteIntervalCompl 4 1 := by
    rw [mem_discreteIntervalCompl_iff, ← mem_discreteIntervalFinset_iff, hfin_eq]; decide
  have hform : ∀ f : ZMod 4 → ℂ,
      f 2 = interpCoeffV B 0 2 * f 0 + interpCoeffV B 1 2 * f 1 + interpCoeffV B 3 2 * f 3 +
        interpCoeffW B 0 2 * 𝓕 f 0 + interpCoeffW B 1 2 * 𝓕 f 1 + interpCoeffW B 3 2 * 𝓕 f 3 := by
    intro f
    have h := fourier_interpolation_formula ha ha4 B f hx2
    rw [hfin_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton] at h
    linear_combination h
  have hdft_eval : ∀ (f : ZMod 4 → ℂ) (k : ZMod 4),
      𝓕 f k = f 0 + ZMod.stdAddChar (-(1 * k)) * f 1 +
        ZMod.stdAddChar (-(2 * k)) * f 2 + ZMod.stdAddChar (-(3 * k)) * f 3 := by
    intro f k
    rw [ZMod.dft_apply, (Fintype.sum_equiv (ZMod.finEquiv 4).toEquiv
      (fun j : Fin 4 ↦
        ZMod.stdAddChar (-((ZMod.finEquiv 4 j : ZMod 4) * k)) • f (ZMod.finEquiv 4 j))
      (fun x : ZMod 4 ↦ ZMod.stdAddChar (-(x * k)) • f x)
      (fun _ ↦ rfl)).symm, Fin.sum_univ_four]
    simp [AddChar.map_zero_eq_one, show (ZMod.finEquiv 4) 2 = (2 : ZMod 4) from by decide,
      show (ZMod.finEquiv 4) 3 = (3 : ZMod 4) from by decide]
  have hexp2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 : ℤ) / (4 : ℕ)) = -1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (2 : ℤ) / (4 : ℕ) = Real.pi * Complex.I by
      push_cast; ring, Complex.exp_pi_mul_I]
  have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) / (4 : ℕ)) = Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) / (4 : ℕ) = Real.pi / 2 * Complex.I by
      push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hexp3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (3 : ℤ) / (4 : ℕ)) = -Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (3 : ℤ) / (4 : ℕ) =
      Real.pi * Complex.I + Real.pi / 2 * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
  have hc2 : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
    rw [show (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) by decide, ZMod.stdAddChar_coe, hexp2]
  have hc3' : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
    rw [show (3 : ZMod 4) = ((3 : ℤ) : ZMod 4) by decide, ZMod.stdAddChar_coe, hexp3]
  have hm3 : ZMod.stdAddChar (-3 : ZMod 4) = Complex.I := by
    rw [show (-3 : ZMod 4) = ((1 : ℤ) : ZMod 4) by decide, ZMod.stdAddChar_coe, hexp1]
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  have h21 : (2 : ZMod 4) ≠ 1 := by decide
  have h23 : (2 : ZMod 4) ≠ 3 := by decide
  have h10_4 : (1 : ZMod 4) ≠ 0 := by decide
  have h12_4 : (1 : ZMod 4) ≠ 2 := by decide
  have h30_4 : (3 : ZMod 4) ≠ 0 := by decide
  have h32_4 : (3 : ZMod 4) ≠ 2 := by decide
  have hf_delta2 := hform (fun z : ZMod 4 ↦ if z = 2 then 1 else 0)
  simp only [↓reduceIte, h20.symm, h21.symm, h23.symm, hdft_eval, neg_zero,
    AddChar.map_zero_eq_one, show -(2 * (3 : ZMod 4)) = (2 : ZMod 4) by decide,
    show -(2 : ZMod 4) = (2 : ZMod 4) by decide, hc2, mul_zero, mul_one, zero_add,
    add_zero] at hf_delta2
  let falt : ZMod 4 → ℂ := fun z ↦ if z = 0 ∨ z = 2 then 1 else -1
  have hf_alt := hform falt
  have hdft_alt0 : 𝓕 falt 0 = 0 := by rw [hdft_eval]; simp [falt, h10_4, h12_4, h30_4, h32_4]
  have hdft_alt1 : 𝓕 falt 1 = 0 := by
    rw [hdft_eval]; simp [falt, h10_4, h12_4, h20, h30_4, h32_4, hm3, hc2, hc3',
      show -(2 : ZMod 4) = (2 : ZMod 4) by decide, show (-1 : ZMod 4) = (3 : ZMod 4) by decide]
  have hdft_alt3 : 𝓕 falt 3 = 0 := by
    rw [hdft_eval]; simp [falt, h10_4, h12_4, h20, h30_4, h32_4, hm3, hc2, hc3',
      show -(2 * (3 : ZMod 4)) = (2 : ZMod 4) by decide,
      show -(3 * (3 : ZMod 4)) = (3 : ZMod 4) by decide]
  rw [hdft_alt0, hdft_alt1, hdft_alt3] at hf_alt
  simp only [falt, true_or, or_true, or_self, h10_4, h30_4, h21.symm, h23.symm, reduceIte,
    mul_one, mul_neg, mul_zero, add_zero] at hf_alt
  have hf_delta0 := hform (fun z : ZMod 4 ↦ if z = 0 then (1 : ℂ) else 0)
  have hdft_d0 : ∀ k : ZMod 4, 𝓕 (fun z : ZMod 4 ↦ if z = 0 then (1 : ℂ) else 0) k = 1 := by
    intro k; rw [hdft_eval]; simp [h10_4, h20, h30_4]
  simp only [↓reduceIte, h10_4, h20, h30_4, hdft_d0, mul_one, mul_zero, add_zero] at hf_delta0
  have hsum1 : ∀ g : Fin (4 - (2 * 1 + 1)) → ℂ, ∑ j, g j = g 0 := fun g ↦
    Finset.sum_eq_single 0 (fun j _ hj ↦ absurd (Fin.ext (by omega)) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)
  have hrel0 : interpCoeffV B 0 2 = -jDoubleAlpha B 0 * interpCoeffW B 0 2 ∧
      interpCoeffV B 1 2 = -jDoubleAlpha B 0 * interpCoeffW B 1 2 ∧
      interpCoeffV B 3 2 = -jDoubleAlpha B 0 * interpCoeffW B 3 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [interpCoeffV, interpCoeffW, hsum1, one_div]; ring)
  rcases hrel0 with ⟨hv0, hv1, hv3⟩
  rw [hv0, hv1, hv3] at hf_alt
  rw [hv0] at hf_delta0
  have halpha0 : jDoubleAlpha B 0 = -1 := by
    linear_combination hf_alt + jDoubleAlpha B 0 * hf_delta2
  rw [halpha0] at hf_delta0 hv0
  have hw0 : interpCoeffW B 0 2 = 1 / 3 := by
    linear_combination -(1 / 3 : ℂ) * (hf_delta0 + hf_delta2)
  have hv0_val : interpCoeffV B 0 2 = 1 / 3 := by
    linear_combination hv0 + hw0
  exact ⟨⟨ha, ha4⟩, hv0_val, hw0, interpolation_wronskian_unfolded_vanishes_of_pos 4 1 le_rfl⟩

/-- The folded `(2a + 2)`-tuple `(θ_N(0, τ), ..., θ_N(a, τ), ϑ(0, τ/N), ..., ϑ(-a/N, τ/N))`
obtained by identifying symmetric pairs `±y` (`1 ≤ y ≤ a`). -/
noncomputable def foldedThetaList (N a : ℕ) : Fin (2 * a + 2) → ℂ → ℂ := fun r τ ↦
  if r.1 < a + 1 then thetaN N (r.1 : ℂ) τ
  else jacobiTheta₂ (-((r.1 - (a + 1) : ℕ) : ℂ) / (N : ℂ)) (τ / (N : ℂ))

/-- Folded interpolation coefficients `(v_0(x), v_1(x)+v_{-1}(x), ..., v_a(x)+v_{-a}(x),
w_0(x), w_1(x)+w_{-1}(x), ..., w_a(x)+w_{-a}(x))`. -/
noncomputable def foldedInterpCoeff {N a : ℕ} [NeZero N] (B : JOrthonormalEigenbasis N a)
    (x : ZMod N) : Fin (2 * a + 2) → ℂ := fun r ↦
  if r.1 = 0 then interpCoeffV B 0 x
  else if r.1 < a + 1 then interpCoeffV B (r.1 : ZMod N) x + interpCoeffV B (-(r.1 : ZMod N)) x
  else if r.1 = a + 1 then interpCoeffW B 0 x
  else interpCoeffW B ((r.1 - (a + 1) : ℕ) : ZMod N) x +
    interpCoeffW B (-((r.1 - (a + 1) : ℕ) : ZMod N)) x

private lemma foldedThetaList_smooth {N a : ℕ} (hN : 0 < N) (r : Fin (2 * a + 2))
    {τ : ℂ} (hτ : 0 < τ.im) : ContDiffAt ℂ ⊤ (foldedThetaList N a r) τ := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU : IsOpen U := Complex.continuous_im.isOpen_preimage _ isOpen_Ioi
  have hdiff : DifferentiableOn ℂ (foldedThetaList N a r) U := by
    intro w hw
    by_cases hr : r.1 < a + 1
    · have hfn : foldedThetaList N a r = fun z : ℂ ↦
          Complex.exp (Real.pi * Complex.I * z * (r.1 : ℂ) ^ 2 / (N : ℂ)) *
            jacobiTheta₂ ((r.1 : ℂ) * z) ((N : ℂ) * z) := by
        ext z; simp [foldedThetaList, thetaN, hr]
      rw [hfn]
      have hwN : 0 < ((N : ℂ) * w).im := by simp [mul_pos hNr hw]
      have h1 : DifferentiableAt ℂ
          (fun z : ℂ ↦ Complex.exp (Real.pi * Complex.I * z * (r.1 : ℂ) ^ 2 / (N : ℂ))) w := by
        fun_prop
      exact (h1.mul ((hasFDerivAt_jacobiTheta₂ ((r.1 : ℂ) * w) hwN).comp w
        (((hasFDerivAt_id w).const_mul (r.1 : ℂ)).prodMk
          ((hasFDerivAt_id w).const_mul (N : ℂ)))).differentiableAt).differentiableWithinAt
    · have hfn : foldedThetaList N a r =
          (jacobiTheta₂ (-((r.1 - (a + 1) : ℕ) : ℂ) / (N : ℂ))) ∘
            (fun z : ℂ ↦ z * (N : ℂ)⁻¹) := by
        ext z; simp [foldedThetaList, hr, div_eq_mul_inv]
      rw [hfn]
      have hwN : 0 < (w * (N : ℂ)⁻¹).im := by
        rw [← div_eq_mul_inv]
        have hdiv : (w / (N : ℂ)).im = w.im / (N : ℝ) := by simp
        rw [hdiv]; exact div_pos hw hNr
      exact (((differentiableAt_jacobiTheta₂_snd _ hwN).comp w
        ((hasFDerivAt_id w).mul_const ((N : ℂ)⁻¹)).differentiableAt)).differentiableWithinAt
  exact (hdiff.contDiffOn hU).contDiffAt (hU.mem_nhds hτ)

private lemma theta_folded_expansion {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) (B : JOrthonormalEigenbasis N a)
    {τ : ℂ} (hτ : 0 < τ.im) {x : ZMod N} (hx : x ∈ discreteIntervalCompl N a) :
    thetaN N (x.val : ℂ) τ =
      ∑ r : Fin (2 * a + 2), foldedInterpCoeff B x r * foldedThetaList N a r τ := by
  have hN : 0 < N := NeZero.pos N
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [theta_interpolation_identity ha ha4 B hτ hx]
  let g : ZMod N → ℂ := fun y ↦
    interpCoeffV B y x * thetaN N (y.val : ℂ) τ +
      interpCoeffW B y x * jacobiTheta₂ (-(y.val : ℂ) / (N : ℂ)) (τ / (N : ℂ))
  have hsum_int : ∑ y ∈ discreteIntervalFinset N a, g y =
      ∑ i : Fin (2 * a + 1), g (intervalEmbed N a i) := by
    have hbij : Finset.univ.image (intervalEmbed N a) = discreteIntervalFinset N a := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_discreteIntervalFinset_iff]
      exact (Set.ext_iff.mp (range_intervalEmbed N a) y)
    rw [← hbij, Finset.sum_image fun _ _ _ _ h ↦ intervalEmbed_injective ha h]
  rw [hsum_int]
  have hpair : ∑ i : Fin (2 * a + 1), g (intervalEmbed N a i) =
      g 0 + ∑ m : Fin a,
        (g (((m.1 + 1 : ℕ) : ZMod N)) + g (-((m.1 + 1 : ℕ) : ZMod N))) := by
    have hsp1 : ∑ i : Fin (2 * a + 1), g (intervalEmbed N a i) =
        (∑ i : Fin (a + 1), g (intervalEmbed N a ⟨i.1, by omega⟩)) +
          ∑ m : Fin a, g (intervalEmbed N a ⟨a + 1 + m.1, by omega⟩) :=
      (Fintype.sum_equiv (finCongr (show 2 * a + 1 = (a + 1) + a by omega))
        (fun i : Fin (2 * a + 1) ↦ g (intervalEmbed N a i))
        (fun i : Fin ((a + 1) + a) ↦ g (intervalEmbed N a ⟨i.1, by omega⟩))
        (fun _ ↦ rfl)).trans (Fin.sum_univ_add _)
    rw [hsp1]
    have hfirst : ∑ i : Fin (a + 1), g (intervalEmbed N a ⟨i.1, by omega⟩) =
        (∑ m : Fin a, g (-((m.1 + 1 : ℕ) : ZMod N))) + g 0 := by
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Fintype.sum_equiv Fin.revPerm _ _ fun m ↦ ?_
        have hm := m.2
        congr 1
        rw [intervalEmbed_apply, ← Int.cast_natCast ((Fin.revPerm m).1 + 1), ← Int.cast_neg]
        congr 1
        simp only [Fin.val_castSucc, Fin.revPerm, Function.Involutive.coe_toPerm, Fin.val_rev]
        omega
      · congr 1; rw [intervalEmbed_apply]; simp
    have hsecond : ∑ m : Fin a, g (intervalEmbed N a ⟨a + 1 + m.1, by omega⟩) =
        ∑ m : Fin a, g (((m.1 + 1 : ℕ) : ZMod N)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1; rw [intervalEmbed_apply]
      have hsub : ((a + 1 + m.1 : ℕ) : ℤ) - (a : ℤ) = ((m.1 + 1 : ℕ) : ℤ) := by omega
      rw [hsub, Int.cast_natCast]
    rw [hfirst, hsecond, add_right_comm, add_comm _ (g 0)]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ add_comm _ _
  have hsymm_g : ∀ m : Fin a,
      g (((m.1 + 1 : ℕ) : ZMod N)) + g (-((m.1 + 1 : ℕ) : ZMod N)) =
        (interpCoeffV B (((m.1 + 1 : ℕ) : ZMod N)) x +
            interpCoeffV B (-((m.1 + 1 : ℕ) : ZMod N)) x) *
          thetaN N ((m.1 + 1 : ℕ) : ℂ) τ +
        (interpCoeffW B (((m.1 + 1 : ℕ) : ZMod N)) x +
            interpCoeffW B (-((m.1 + 1 : ℕ) : ZMod N)) x) *
          jacobiTheta₂ (-((m.1 + 1 : ℕ) : ℂ) / (N : ℂ)) (τ / (N : ℂ)) := by
    intro m
    set k := m.1 + 1
    have hk_lt : k < N := by omega
    have hk_pos : 0 < k := by omega
    have hval_pos : ((k : ZMod N).val : ℂ) = (k : ℂ) := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
    have hval_neg : ((-(k : ZMod N)).val : ℂ) = -(k : ℂ) + (1 : ℤ) * (N : ℂ) := by
      have hk_nat : ((k : ℕ) : ZMod N) ≠ 0 := by
        intro h0; rw [ZMod.natCast_eq_zero_iff] at h0
        have := Nat.le_of_dvd hk_pos h0; omega
      let _ : NeZero ((k : ℕ) : ZMod N) := ⟨hk_nat⟩
      have hneg_val : (-(k : ZMod N)).val = N - k := by
        rw [ZMod.val_neg_of_ne_zero ((k : ℕ) : ZMod N), ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
      rw [hneg_val, Nat.cast_sub hk_lt.le]; push_cast; ring
    have hth_neg : thetaN N ((-(k : ZMod N)).val : ℂ) τ = thetaN N (k : ℂ) τ := by
      rw [hval_neg, thetaN_add_int_mul hN, thetaN_neg_left]
    have hj_neg : jacobiTheta₂ (-((-(k : ZMod N)).val : ℂ) / (N : ℂ)) (τ / (N : ℂ)) =
        jacobiTheta₂ (-(k : ℂ) / (N : ℂ)) (τ / (N : ℂ)) := by
      have harg : -((-(k : ZMod N)).val : ℂ) / (N : ℂ) = (k : ℂ) / (N : ℂ) + (-1 : ℤ) := by
        rw [hval_neg]; push_cast; field_simp [hNc]; ring
      rw [harg]
      have hper := jacobiTheta₂_add_left ((k : ℂ) / (N : ℂ) + (-1 : ℤ)) (τ / (N : ℂ))
      have hadd1 : (k : ℂ) / (N : ℂ) + (-1 : ℤ) + 1 = (k : ℂ) / (N : ℂ) := by push_cast; ring
      rw [hadd1] at hper
      rw [← hper, ← jacobiTheta₂_neg_left]; congr 1; ring
    dsimp only [g]
    rw [hval_pos, hth_neg, hj_neg]; ring
  rw [hpair, Finset.sum_congr rfl fun m _ ↦ hsymm_g m]
  have hsplit_fin : ∑ r : Fin (2 * a + 2),
      foldedInterpCoeff B x r * foldedThetaList N a r τ =
      (∑ i : Fin (a + 1),
        foldedInterpCoeff B x ⟨i.1, by omega⟩ * foldedThetaList N a ⟨i.1, by omega⟩ τ) +
      ∑ i : Fin (a + 1),
        foldedInterpCoeff B x ⟨a + 1 + i.1, by omega⟩ *
          foldedThetaList N a ⟨a + 1 + i.1, by omega⟩ τ :=
    (Fintype.sum_equiv (finCongr (show 2 * a + 2 = (a + 1) + (a + 1) by omega))
      (fun r : Fin (2 * a + 2) ↦ foldedInterpCoeff B x r * foldedThetaList N a r τ)
      (fun r : Fin ((a + 1) + (a + 1)) ↦
        foldedInterpCoeff B x ⟨r.1, by omega⟩ * foldedThetaList N a ⟨r.1, by omega⟩ τ)
      (fun _ ↦ rfl)).trans (Fin.sum_univ_add _)
  rw [hsplit_fin, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hv_sum : ∑ m : Fin a,
      foldedInterpCoeff B x ⟨m.succ.1, by omega⟩ * foldedThetaList N a ⟨m.succ.1, by omega⟩ τ =
      ∑ m : Fin a, (interpCoeffV B (((m.1 + 1 : ℕ) : ZMod N)) x +
        interpCoeffV B (-((m.1 + 1 : ℕ) : ZMod N)) x) * thetaN N ((m.1 + 1 : ℕ) : ℂ) τ :=
    Finset.sum_congr rfl fun m _ ↦ by
      simp [foldedInterpCoeff, foldedThetaList, Nat.succ_lt_succ m.2]
  have hw_sum : ∑ m : Fin a,
      foldedInterpCoeff B x ⟨a + 1 + m.succ.1, by omega⟩ *
        foldedThetaList N a ⟨a + 1 + m.succ.1, by omega⟩ τ =
      ∑ m : Fin a, (interpCoeffW B (((m.1 + 1 : ℕ) : ZMod N)) x +
        interpCoeffW B (-((m.1 + 1 : ℕ) : ZMod N)) x) *
        jacobiTheta₂ (-((m.1 + 1 : ℕ) : ℂ) / (N : ℂ)) (τ / (N : ℂ)) :=
    Finset.sum_congr rfl fun m _ ↦ by
      have hnlt : ¬(a + 1 + (m.1 + 1) < a + 1) := by omega
      have hsub : a + 1 + (m.1 + 1) - (a + 1) = m.1 + 1 := by omega
      simp [foldedInterpCoeff, foldedThetaList, hnlt, hsub]
  rw [hv_sum, hw_sum, Finset.sum_add_distrib]
  dsimp only [g]
  simp only [Fin.val_zero, add_zero, foldedInterpCoeff, foldedThetaList, Nat.zero_lt_succ,
    lt_irrefl, Nat.sub_self, ZMod.val_zero, ↓reduceIte]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero a))]
  ring

/-- Sharp repair of Interpolation Theorem (d) for all `a ≥ 0`: folding symmetric pairs `±y`
(`1 ≤ y ≤ a`) yields a `(2a + 2) × (2a + 2)` Wronskian Cramer formula for the folded
interpolation coefficients whenever the `(2a + 2) × (2a + 2)` Wronskian denominator is nonzero. -/
theorem interpolation_wronskian_folded {N a : ℕ} [NeZero N]
    (ha : 2 * a + 1 ≤ N) (ha4 : N ≤ 4 * a + 2) (B : JOrthonormalEigenbasis N a)
    {τ : ℂ} (hτ : 0 < τ.im) (hW : wronskian (foldedThetaList N a) τ ≠ 0)
    {x : ZMod N} (hx : x ∈ discreteIntervalCompl N a) (r : Fin (2 * a + 2)) :
    foldedInterpCoeff B x r =
      wronskian
        (Function.update (foldedThetaList N a) r (fun τ' ↦ thetaN N (x.val : ℂ) τ')) τ /
      wronskian (foldedThetaList N a) τ := by
  have hN : 0 < N := NeZero.pos N
  let A : Matrix (Fin (2 * a + 2)) (Fin (2 * a + 2)) ℂ :=
    Matrix.of fun m c : Fin (2 * a + 2) ↦ iteratedDeriv m.1 (foldedThetaList N a c) τ
  let rhs : Fin (2 * a + 2) → ℂ := fun m ↦
    iteratedDeriv m.1 (fun τ' ↦ thetaN N (x.val : ℂ) τ') τ
  have hsys : A.mulVec (foldedInterpCoeff B x) = rhs := by
    ext m
    simp only [A, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply]
    have hfun : (fun τ' ↦ thetaN N (x.val : ℂ) τ') =ᶠ[nhds τ]
        fun τ' ↦ ∑ c : Fin (2 * a + 2), foldedInterpCoeff B x c * foldedThetaList N a c τ' := by
      have hopen : IsOpen {w : ℂ | 0 < w.im} :=
        Complex.continuous_im.isOpen_preimage _ isOpen_Ioi
      filter_upwards [hopen.mem_nhds hτ] with w hw
      exact theta_folded_expansion ha ha4 B hw hx
    rw [hfun.iteratedDeriv_eq m.1]
    have hsum_fn :
        (fun τ' ↦ ∑ c : Fin (2 * a + 2), foldedInterpCoeff B x c * foldedThetaList N a c τ') =
        ∑ c : Fin (2 * a + 2), fun τ' ↦ foldedInterpCoeff B x c * foldedThetaList N a c τ' := by
      ext τ'; simp
    have hlin : iteratedDeriv m.1
        (fun τ' ↦ ∑ c : Fin (2 * a + 2), foldedInterpCoeff B x c * foldedThetaList N a c τ') τ =
        ∑ c : Fin (2 * a + 2),
          foldedInterpCoeff B x c * iteratedDeriv m.1 (foldedThetaList N a c) τ := by
      rw [hsum_fn, iteratedDeriv_sum fun c _ ↦
        (contDiffAt_const.mul (foldedThetaList_smooth hN c hτ)).of_le le_top]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [iteratedDeriv_const_mul (foldedInterpCoeff B x c)
        ((foldedThetaList_smooth hN c hτ).of_le le_top)]
    rw [hlin]
    refine Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
  have hv : A⁻¹ *ᵥ rhs = foldedInterpCoeff B x := by
    rw [← hsys, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hW), Matrix.one_mulVec]
  have hcramer :=
    congrFun (Matrix.det_smul_inv_mulVec_eq_cramer A rhs (isUnit_iff_ne_zero.mpr hW)) r
  rw [hv, Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hcramer
  have hdetA : A.det = wronskian (foldedThetaList N a) τ := rfl
  have hdetUpd : (A.updateCol r rhs).det =
      wronskian (Function.update (foldedThetaList N a) r (fun τ' ↦ thetaN N (x.val : ℂ) τ')) τ := by
    congr 1; ext m c
    by_cases hcr : c = r
    · subst hcr; simp [A, rhs]
    · simp [A, hcr]
  rw [hdetA, hdetUpd] at hcramer
  exact eq_div_of_mul_eq hW (by linear_combination hcramer)

private lemma discreteIntervalFinset_2_0 : discreteIntervalFinset 2 0 = {0} := by
  ext y; simp only [mem_discreteIntervalFinset_iff, Finset.mem_singleton]
  exact ⟨fun ⟨m, hm1, hm2, hy⟩ ↦ by
    have hm0 : m = 0 := by omega
    subst hm0; simpa using hy, fun hy ↦ ⟨0, by simp [hy]⟩⟩

private lemma mem_discreteIntervalCompl_2_0 : (1 : ZMod 2) ∈ discreteIntervalCompl 2 0 := by
  rw [mem_discreteIntervalCompl_iff, ← mem_discreteIntervalFinset_iff, discreteIntervalFinset_2_0]
  decide

/-- Example 7.2, part 1: for `N = 2, a = 0`, `v_0(1) = -1` and `w_0(1) = 1`. -/
theorem example_N2_a0_coeffs (B : JOrthonormalEigenbasis 2 0) :
    interpCoeffV B 0 1 = -1 ∧ interpCoeffW B 0 1 = 1 := by
  have hform : ∀ f : ZMod 2 → ℂ,
      f 1 = interpCoeffV B 0 1 * f 0 + interpCoeffW B 0 1 * (f 0 + f 1) := by
    intro f
    have h := fourier_interpolation_formula (by omega : 2 * 0 + 1 ≤ 2)
      (by omega : 2 ≤ 4 * 0 + 2) B f mem_discreteIntervalCompl_2_0
    rw [discreteIntervalFinset_2_0, Finset.sum_singleton, ZMod.dft_apply] at h
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul] at h
    have hsum2 : ∑ x ∈ (Finset.univ : Finset (ZMod 2)), f x = f 0 + f 1 := Fin.sum_univ_two f
    rwa [hsum2] at h
  have hf1 := hform (fun z : ZMod 2 ↦ if z = 0 then 0 else 1)
  have hf2 := hform (fun _ : ZMod 2 ↦ 1)
  simp only [show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul_zero, zero_add, mul_one] at hf1 hf2
  exact ⟨by linear_combination -hf2 - 2 * hf1.symm, hf1.symm⟩

/-- Example 7.2, part 2: for `N = 2, a = 0` and `0 < τ.im`, `ϑ(0, τ/2) = θ_2(0, τ) + θ_2(1, τ)`
and the `2 × 2` Wronskian ratio and differential identities hold. -/
theorem example_N2_a0_wronskian_identities {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ 0 (τ / 2) = thetaN 2 0 τ + thetaN 2 1 τ ∧
      (wronskian ![fun τ' ↦ thetaN 2 0 τ', fun τ' ↦ jacobiTheta₂ 0 (τ' / 2)] τ ≠ 0 →
        wronskian ![fun τ' ↦ thetaN 2 1 τ', fun τ' ↦ jacobiTheta₂ 0 (τ' / 2)] τ /
          wronskian ![fun τ' ↦ thetaN 2 0 τ', fun τ' ↦ jacobiTheta₂ 0 (τ' / 2)] τ = -1 ∧
        wronskian ![fun τ' ↦ thetaN 2 0 τ', fun τ' ↦ thetaN 2 1 τ'] τ /
          wronskian ![fun τ' ↦ thetaN 2 0 τ', fun τ' ↦ jacobiTheta₂ 0 (τ' / 2)] τ = 1) ∧
      (deriv (fun τ' ↦ thetaN 2 0 τ' + thetaN 2 1 τ') τ * jacobiTheta₂ 0 (τ / 2) -
        (thetaN 2 0 τ + thetaN 2 1 τ) * deriv (fun τ' ↦ jacobiTheta₂ 0 (τ' / 2)) τ = 0) := by
  obtain ⟨B⟩ := exists_jOrthonormalEigenbasis (N := 2) (a := 0) (by omega) (by omega)
  obtain ⟨hv, hw⟩ := example_N2_a0_coeffs B
  have hval1 : ((1 : ZMod 2).val : ℂ) = 1 := by simp [show (1 : ZMod 2).val = 1 from rfl]
  have hrel : ∀ w : ℂ, 0 < w.im → jacobiTheta₂ 0 (w / 2) = thetaN 2 0 w + thetaN 2 1 w := by
    intro w hw_im
    have h := theta_interpolation_identity (by omega : 2 * 0 + 1 ≤ 2)
      (by omega : 2 ≤ 4 * 0 + 2) B hw_im mem_discreteIntervalCompl_2_0
    rw [discreteIntervalFinset_2_0, Finset.sum_singleton, hv, hw] at h
    simp only [ZMod.val_zero, CharP.cast_eq_zero, hval1, neg_zero, zero_div] at h
    norm_num at h; linear_combination -h
  have hrel_tau := hrel τ hτ
  refine ⟨hrel_tau, fun hW ↦ ?_, ?_⟩
  · have hlist : foldedThetaList 2 0 =
        ![fun τ' ↦ thetaN 2 0 τ', fun τ' ↦ jacobiTheta₂ 0 (τ' / 2)] := by
      ext r τ'; fin_cases r <;> simp [foldedThetaList]
    have hW' : wronskian (foldedThetaList 2 0) τ ≠ 0 := by rwa [hlist]
    have h0 := interpolation_wronskian_folded (by omega) (by omega) B hτ hW'
      mem_discreteIntervalCompl_2_0 ⟨0, by omega⟩
    have h1 := interpolation_wronskian_folded (by omega) (by omega) B hτ hW'
      mem_discreteIntervalCompl_2_0 ⟨1, by omega⟩
    rw [show foldedInterpCoeff B 1 ⟨0, by omega⟩ = -1 by simpa [foldedInterpCoeff] using hv,
      show Function.update (foldedThetaList 2 0) ⟨0, by omega⟩
        (fun τ' ↦ thetaN 2 ((1 : ZMod 2).val : ℂ) τ') =
        ![fun τ' ↦ thetaN 2 1 τ', fun τ' ↦ jacobiTheta₂ 0 (τ' / 2)] by
          ext r τ'; fin_cases r <;> simp [hlist, hval1], hlist] at h0
    rw [show foldedInterpCoeff B 1 ⟨1, by omega⟩ = 1 by simpa [foldedInterpCoeff] using hw,
      show Function.update (foldedThetaList 2 0) ⟨1, by omega⟩
        (fun τ' ↦ thetaN 2 ((1 : ZMod 2).val : ℂ) τ') =
        ![fun τ' ↦ thetaN 2 0 τ', fun τ' ↦ thetaN 2 1 τ'] by
          ext r τ'; fin_cases r <;> simp [hlist, hval1], hlist] at h1
    exact ⟨h0.symm, h1.symm⟩
  · have hev : (fun w ↦ thetaN 2 0 w + thetaN 2 1 w) =ᶠ[nhds τ] fun w ↦ jacobiTheta₂ 0 (w / 2) := by
      filter_upwards [(Complex.continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hτ] with w hw_im
      exact (hrel w hw_im).symm
    rw [hev.deriv_eq, hrel_tau]; ring

end WronskianAndExamples
end ThetaFunctions
end Papers.arxiv_2407_20379

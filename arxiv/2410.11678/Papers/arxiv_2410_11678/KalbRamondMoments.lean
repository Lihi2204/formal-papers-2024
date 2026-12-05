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

public import Papers.arxiv_2410_11678.PFormCartanHooks

/-!
# Kalb–Ramond ($p = 2$) Gauss Law, Cokernel Decomposition, and Conserved Moments

This module formalizes the explicit $p = 2$ (Kalb–Ramond field) analysis of Section 4.2 of Erica
Bertolini and Hyungrok Kim, *"Strings as Hyper-Fractons"* (`arXiv:2410.11678v1`), proved under
standard Lean axioms:

* `Papers.arxiv_2410_11678.kalbRamondGaussLawOp`: the $p = 2$ spatial Gauss law operator
  $\rho^j(x) = \partial_i E^{ij}(x)$ (`kalbRamondGaussLawOp_eq_div`).
* `Papers.arxiv_2410_11678.annihilates_altTensor2_iff`,
  `Papers.arxiv_2410_11678.exists_potential_of_curl_zero`,
  `Papers.arxiv_2410_11678.eq_zero_of_isHomogeneous_succ_of_pderiv_eq_zero`,
  `Papers.arxiv_2410_11678.kalbRamondCokernelEquiv`, and `kalbRamondCokernel_harmonic_decomp`
  (with explicit $l = 1, 2, 3$ specializations): exact cokernel identification
  $\mathrm{coker}(Z) \cong \mathrm{Sym}^{l+1}(\mathbb{R}^d) =
  \bigoplus_{2n \le l+1} |x|^{2n}\mathcal{H}_{l+1-2n}(\mathbb{R}^d)$ via the polynomial Poincaré
  lemma.
* `Papers.arxiv_2410_11678.kalbRamond_potential_moment_eq_zero`: exact vanishing of every
  polynomial-gradient moment $\int (\nabla \varphi \cdot \rho) = 0$.
* `Papers.arxiv_2410_11678.kalbRamond_conserved_l0`, `kalbRamond_conserved_l1`,
  `kalbRamond_conserved_l2`, `kalbRamond_conserved_l3`, and `kalbRamond_conserved_traceless`:
  explicit conservation of monopole ($l = 0$), symmetric dipole ($l = 1$), vector and rank-3
  traceless symmetric quadrupole ($l = 2$), scalar, rank-2 traceless symmetric, and rank-4
  traceless symmetric octupole ($l = 3$), and general-$l$ totally traceless symmetric moments.
* `Papers.arxiv_2410_11678.kalbRamondKernel`, `gaussLawOp_kalbRamondKernel_eq`, and
  `isHyperFractonic_kalbRamondKernel`: intrinsic `GaussKernel` specialization and
  hyper-fractonicity for $d \ge 2$.

## Source correspondence

* Section 4.2 (`forme-frattoniche2.tex`, lines 375–431): $p = 2$ Kalb–Ramond Gauss law, cokernel of
  $Z$ for $l = 0, 1, 2, 3$, explicit multipole moments $Q^{(0)i}$, $Q^{(1)ij}$, $Q^{(2)i}$,
  $Q^{(2)ijk}$, $Q^{(3)}$, $Q^{(3)ij}$, $Q^{(3)ijkl}$, and general $Q^{(l)i_0 \dots i_l}$.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. Kalb–Ramond ($p = 2$) spatial Gauss law operator -/

/-- The Kalb–Ramond ($p = 2$) spatial Gauss law operator
$\rho_j(x) = \sum_i \partial_i E_{ij}(x)$ for a rank-2 tensor field $E : \mathbb{R}^d \to
\square^{\otimes 2}$. -/
noncomputable def kalbRamondGaussLawOp (d : ℕ) (E : Space d → Tensor d 2)
    (x : Space d) (j : Fin d) : ℝ :=
  pFormGaussLawOp d 2 E x ![j]

theorem kalbRamondGaussLawOp_def (d : ℕ) (E : Space d → Tensor d 2) :
    kalbRamondGaussLawOp d E = fun x j ↦ pFormGaussLawOp d 2 E x ![j] := by
  unfold kalbRamondGaussLawOp; rfl

@[simp]
theorem kalbRamondGaussLawOp_apply (d : ℕ) (E : Space d → Tensor d 2)
    (x : Space d) (j : Fin d) :
    kalbRamondGaussLawOp d E x j = pFormGaussLawOp d 2 E x ![j] := by
  unfold kalbRamondGaussLawOp; rfl

/-- Divergence form $\rho_j(x) = \sum_{i=1}^d \partial_i E_{ij}(x)$ of `kalbRamondGaussLawOp`. -/
theorem kalbRamondGaussLawOp_eq_div (d : ℕ) (E : Space d → Tensor d 2)
    (x : Space d) (j : Fin d) :
    kalbRamondGaussLawOp d E x j = ∑ i : Fin d, partialDeriv d i (fun y ↦ E y ![i, j]) x := by
  rw [kalbRamondGaussLawOp_apply, pFormGaussLawOp_apply, dite_eq_left (by decide : 1 ≤ 2)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hidx :
      ((Fin.cons i ![j] : Fin 2 → Fin d) ∘ Fin.cast (by omega : 2 = (2 - 1) + 1)) = ![i, j] := by
    ext r; fin_cases r <;> rfl
  rw [hidx]

/-! ### 2. Cokernel of $Z$, polynomial Poincaré lemma, and radial-harmonic decomposition -/

private lemma altTensor2_swap {d : ℕ} {T : Tensor d 2} (hT : T ∈ altTensor d 2) (i j : Fin d) :
    T ![i, j] = -T ![j, i] := by
  have h := hT (Equiv.swap 0 1) ![j, i]
  have hsgn : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
  have heq : (![j, i] ∘ Equiv.swap (0 : Fin 2) 1) = ![i, j] := by
    ext r; fin_cases r <;> rfl
  rw [heq, hsgn] at h
  simpa using h

/-- A family of polynomials `M : Fin d → MvPolynomial (Fin d) ℝ` annihilates all antisymmetric
rank-2 tensors under $\sum_{i,j} T_{ij} \partial_i M_j = 0$ if and only if its curl vanishes
($\partial_i M_j = \partial_j M_i$ for all $i, j$). -/
theorem annihilates_altTensor2_iff {d : ℕ} (M : Fin d → MvPolynomial (Fin d) ℝ) :
    (∀ T ∈ altTensor d 2,
      (∑ i : Fin d, ∑ j : Fin d, T ![i, j] • MvPolynomial.pderiv i (M j)) = 0) ↔
      ∀ i j : Fin d, MvPolynomial.pderiv i (M j) = MvPolynomial.pderiv j (M i) := by
  refine ⟨fun hann i j ↦ ?_, fun hcurl T hT ↦ ?_⟩
  · let T : Tensor d 2 := fun idx ↦
      (if idx 0 = i ∧ idx 1 = j then (1 : ℝ) else 0) -
        (if idx 0 = j ∧ idx 1 = i then (1 : ℝ) else 0)
    have hT : T ∈ altTensor d 2 := by
      intro σ idx
      have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 :=
        (by decide : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1) σ
      rcases hσ with rfl | rfl
      · simp
      · have hsgn : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
        simp only [hsgn, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
          one_mul, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
          and_comm, T]
        ring
    have h0 := hann T hT
    have hT_ab : ∀ a b : Fin d,
        T ![a, b] = (if a = i ∧ b = j then (1 : ℝ) else 0) -
          (if a = j ∧ b = i then (1 : ℝ) else 0) := fun _ _ ↦ rfl
    simp_rw [hT_ab, sub_smul, Finset.sum_sub_distrib] at h0
    have hsum : ∀ u v : Fin d,
        (∑ a : Fin d, ∑ b : Fin d,
          (if a = u ∧ b = v then (1 : ℝ) else 0) • MvPolynomial.pderiv a (M b)) =
          MvPolynomial.pderiv u (M v) := by
      intro u v
      simp [ite_and, ite_smul, Finset.sum_ite_eq']
    rw [hsum i j, hsum j i] at h0
    exact sub_eq_zero.1 h0
  · let S := ∑ i : Fin d, ∑ j : Fin d, T ![i, j] • MvPolynomial.pderiv i (M j)
    have hS_neg : S = -S := by
      calc S = ∑ j : Fin d, ∑ i : Fin d, T ![i, j] • MvPolynomial.pderiv i (M j) := Finset.sum_comm
        _ = ∑ j : Fin d, ∑ i : Fin d, -(T ![j, i] • MvPolynomial.pderiv j (M i)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [altTensor2_swap hT i j, hcurl i j, neg_smul]
        _ = -S := by simp only [Finset.sum_neg_distrib, S]
    have h2S : (2 : ℝ) • S = 0 := by
      rw [two_smul]; conv_lhs => rhs; rw [hS_neg]
      exact add_neg_cancel S
    exact (smul_eq_zero.1 h2S).resolve_left two_ne_zero

/-- **Homogeneous polynomial Poincaré lemma**: if `M : Fin d → MvPolynomial (Fin d) ℝ` is
homogeneous of degree `l` in each component and curl-free ($\partial_i M_j = \partial_j M_i$),
then the radial cone integral $\varphi = \frac{1}{l+1}\sum_k X_k M_k$ is homogeneous of degree
$l + 1$ and satisfies $\partial_j \varphi = M_j$ for every $j$. -/
theorem exists_potential_of_curl_zero {d l : ℕ} {M : Fin d → MvPolynomial (Fin d) ℝ}
    (hM : ∀ j : Fin d, (M j).IsHomogeneous l)
    (hcurl : ∀ i j : Fin d, MvPolynomial.pderiv i (M j) = MvPolynomial.pderiv j (M i)) :
    let φ : MvPolynomial (Fin d) ℝ :=
      ((l + 1 : ℕ) : ℝ)⁻¹ • ∑ k : Fin d, MvPolynomial.X (R := ℝ) k * M k
    φ ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ (l + 1) ∧
      ∀ j : Fin d, MvPolynomial.pderiv j φ = M j := by
  intro φ
  refine ⟨?_, fun j ↦ ?_⟩
  · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ ?_)
    rw [MvPolynomial.mem_homogeneousSubmodule, add_comm l 1]
    exact (MvPolynomial.isHomogeneous_X ℝ k).mul (hM k)
  · dsimp only [φ]
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, map_sum]
    have hterm : ∀ k : Fin d,
        MvPolynomial.pderiv j (MvPolynomial.X (R := ℝ) k * M k) =
          (if j = k then M k else 0) + MvPolynomial.X (R := ℝ) k * MvPolynomial.pderiv k (M j) := by
      intro k
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, hcurl j k]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [show (∑ k : Fin d, if j = k then M k else 0) = M j by simp,
      (hM j).sum_X_mul_pderiv, ← MvPolynomial.smul_eq_C_mul]
    calc ((l + 1 : ℕ) : ℝ)⁻¹ • (M j + l • M j)
        = ((l + 1 : ℕ) : ℝ)⁻¹ • ((1 : ℝ) • M j + (l : ℝ) • M j) := by
          rw [one_smul, Nat.cast_smul_eq_nsmul]
      _ = ((l + 1 : ℕ) : ℝ)⁻¹ • (((l + 1 : ℕ) : ℝ) • M j) := by
          rw [← add_smul, Nat.cast_add, Nat.cast_one, add_comm]
      _ = M j := inv_smul_smul₀ (by positivity) (M j)

/-- **Uniqueness of homogeneous potentials**: a homogeneous polynomial of degree $l + 1$ whose
first-order partial derivatives all vanish must be identically zero. -/
theorem eq_zero_of_isHomogeneous_succ_of_pderiv_eq_zero {d l : ℕ}
    {φ : MvPolynomial (Fin d) ℝ} (hφ : φ.IsHomogeneous (l + 1))
    (hderiv : ∀ j : Fin d, MvPolynomial.pderiv j φ = 0) : φ = 0 := by
  have heuler := hφ.sum_X_mul_pderiv
  simp_rw [hderiv, mul_zero, Finset.sum_const_zero, ← Nat.cast_smul_eq_nsmul ℝ] at heuler
  exact (smul_eq_zero.1 heuler.symm).resolve_left (by positivity)

/-- Submodule of curl-free $d$-tuples of degree-$l$ homogeneous polynomials, modeling the
cokernel $\mathrm{coker}(Z)$ for Kalb–Ramond ($p = 2$) electrodynamics at multipole order $l$. -/
def curlFreeHomogeneousSubmodule (d l : ℕ) :
    Submodule ℝ (Fin d → MvPolynomial (Fin d) ℝ) where
  carrier :=
    {M | (∀ j : Fin d, M j ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ l) ∧
      ∀ i j : Fin d, MvPolynomial.pderiv i (M j) = MvPolynomial.pderiv j (M i)}
  zero_mem' :=
    ⟨fun _ ↦ (MvPolynomial.homogeneousSubmodule (Fin d) ℝ l).zero_mem, fun _ _ ↦ by simp⟩
  add_mem' {M₁ M₂} h₁ h₂ :=
    ⟨fun j ↦ (MvPolynomial.homogeneousSubmodule (Fin d) ℝ l).add_mem (h₁.1 j) (h₂.1 j),
     fun i j ↦ by simp [h₁.2 i j, h₂.2 i j]⟩
  smul_mem' c {M} h :=
    ⟨fun j ↦ (MvPolynomial.homogeneousSubmodule (Fin d) ℝ l).smul_mem c (h.1 j),
     fun i j ↦ by
       simp only [Pi.smul_apply, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, h.2 i j]⟩

@[simp]
theorem mem_curlFreeHomogeneousSubmodule_iff {d l : ℕ}
    {M : Fin d → MvPolynomial (Fin d) ℝ} :
    M ∈ curlFreeHomogeneousSubmodule d l ↔
      (∀ j : Fin d, M j ∈ MvPolynomial.homogeneousSubmodule (Fin d) ℝ l) ∧
        ∀ i j : Fin d, MvPolynomial.pderiv i (M j) = MvPolynomial.pderiv j (M i) :=
  Iff.rfl

/-- Canonical linear isomorphism between curl-free degree-$l$ polynomial $d$-tuples
(`curlFreeHomogeneousSubmodule d l`, i.e. $\mathrm{coker}(Z)$ at order $l$) and homogeneous
polynomials of degree $l + 1$ (`MvPolynomial.homogeneousSubmodule (Fin d) ℝ (l + 1)`). -/
noncomputable def kalbRamondCokernelEquiv (d l : ℕ) :
    curlFreeHomogeneousSubmodule d l ≃ₗ[ℝ] MvPolynomial.homogeneousSubmodule (Fin d) ℝ (l + 1) where
  toFun M :=
    ⟨((l + 1 : ℕ) : ℝ)⁻¹ • ∑ k : Fin d, MvPolynomial.X (R := ℝ) k * M.1 k,
      (exists_potential_of_curl_zero
        (fun j ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).1 (M.2.1 j)) M.2.2).1⟩
  map_add' M₁ M₂ := Subtype.ext <| by
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, smul_add]
  map_smul' c M := Subtype.ext <| by
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, smul_comm c,
      Algebra.mul_smul_comm, ← Finset.smul_sum]
  invFun φ :=
    ⟨fun j ↦ MvPolynomial.pderiv j φ.1,
      ⟨fun j ↦ by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have hp := ((MvPolynomial.mem_homogeneousSubmodule _ _).1 φ.2).pderiv (i := j)
        simpa [Nat.add_sub_cancel] using hp,
       fun i j ↦ MvPolynomial.pderiv_comm i j φ.1⟩⟩
  left_inv M := Subtype.ext <| funext fun j ↦
    (exists_potential_of_curl_zero
      (fun k ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).1 (M.2.1 k)) M.2.2).2 j
  right_inv φ := Subtype.ext <| by
    have hφ : φ.1.IsHomogeneous (l + 1) := (MvPolynomial.mem_homogeneousSubmodule _ _).1 φ.2
    have heuler := hφ.sum_X_mul_pderiv
    rw [← Nat.cast_smul_eq_nsmul ℝ] at heuler
    dsimp only; rw [heuler, inv_smul_smul₀ (by positivity)]

@[simp]
theorem kalbRamondCokernelEquiv_apply (d l : ℕ) (M : curlFreeHomogeneousSubmodule d l) :
    ((kalbRamondCokernelEquiv d l M : MvPolynomial.homogeneousSubmodule (Fin d) ℝ (l + 1)) :
        MvPolynomial (Fin d) ℝ) =
      ((l + 1 : ℕ) : ℝ)⁻¹ • ∑ k : Fin d, MvPolynomial.X (R := ℝ) k * (M : _ → _) k := by
  unfold kalbRamondCokernelEquiv; rfl

@[simp]
theorem kalbRamondCokernelEquiv_symm_apply (d l : ℕ)
    (φ : MvPolynomial.homogeneousSubmodule (Fin d) ℝ (l + 1)) (j : Fin d) :
    ((kalbRamondCokernelEquiv d l).symm φ : Fin d → MvPolynomial (Fin d) ℝ) j =
      MvPolynomial.pderiv j (φ : MvPolynomial (Fin d) ℝ) := by
  unfold kalbRamondCokernelEquiv; rfl

/-- Radial-harmonic decomposition of the Kalb–Ramond cokernel space
$\mathrm{Sym}^{l+1}(\mathbb{R}^d) =
\bigoplus_{2n \le l+1} |x|^{2n}\mathcal{H}_{l+1-2n}(\mathbb{R}^d)$ for $d \ge 1$. -/
theorem kalbRamondCokernel_harmonic_decomp {d l : ℕ} (hd : 1 ≤ d) :
    MvPolynomial.homogeneousSubmodule (Fin d) ℝ (l + 1) =
      ⨆ n ≤ (l + 1) / 2,
        (MvPolynomial.harmonicSubmodule (Fin d) ℝ (l + 1 - 2 * n)).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ n)) :=
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  MvPolynomial.homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow (l + 1)

/-- Explicit $l = 1$ cokernel decomposition $\mathrm{Sym}^2(\mathbb{R}^d) =
\mathcal{H}_2 \oplus |x|^2 \mathcal{H}_0 \cong \square^{\vee 2} \oplus \mathbf{1}$. -/
theorem kalbRamondCokernel_l1 {d : ℕ} (hd : 1 ≤ d) :
    Disjoint (MvPolynomial.harmonicSubmodule (Fin d) ℝ 2)
        ((MvPolynomial.harmonicSubmodule (Fin d) ℝ 0).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ))) ∧
      MvPolynomial.harmonicSubmodule (Fin d) ℝ 2 ⊔
        (MvPolynomial.harmonicSubmodule (Fin d) ℝ 0).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ)) =
        MvPolynomial.homogeneousSubmodule (Fin d) ℝ 2 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [MvPolynomial.harmonicSubmodule_eq_of_le_one (d := 0) (by decide)]
  exact ⟨(MvPolynomial.disjoint_ker_laplacian_range_mulLeft_normSq.mono_left
      fun _ hp ↦ (MvPolynomial.mem_harmonicSubmodule_iff.1 hp).2).mono_right
      LinearMap.map_le_range,
    MvPolynomial.harmonicSubmodule_sup_map_mulLeft_normSq 0⟩

/-- Explicit $l = 2$ cokernel decomposition $\mathrm{Sym}^3(\mathbb{R}^d) =
\mathcal{H}_3 \oplus |x|^2 \mathcal{H}_1 \cong \square^{\vee 3} \oplus \square$. -/
theorem kalbRamondCokernel_l2 {d : ℕ} (hd : 1 ≤ d) :
    Disjoint (MvPolynomial.harmonicSubmodule (Fin d) ℝ 3)
        ((MvPolynomial.harmonicSubmodule (Fin d) ℝ 1).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ))) ∧
      MvPolynomial.harmonicSubmodule (Fin d) ℝ 3 ⊔
        (MvPolynomial.harmonicSubmodule (Fin d) ℝ 1).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ)) =
        MvPolynomial.homogeneousSubmodule (Fin d) ℝ 3 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [MvPolynomial.harmonicSubmodule_eq_of_le_one (d := 1) (by decide)]
  exact ⟨(MvPolynomial.disjoint_ker_laplacian_range_mulLeft_normSq.mono_left
      fun _ hp ↦ (MvPolynomial.mem_harmonicSubmodule_iff.1 hp).2).mono_right
      LinearMap.map_le_range,
    MvPolynomial.harmonicSubmodule_sup_map_mulLeft_normSq 1⟩

/-- Explicit $l = 3$ cokernel decomposition $\mathrm{Sym}^4(\mathbb{R}^d) =
\mathcal{H}_4 \oplus |x|^2 \mathcal{H}_2 \oplus |x|^4 \mathcal{H}_0 \cong
\square^{\vee 4} \oplus \square^{\vee 2} \oplus \mathbf{1}$. -/
theorem kalbRamondCokernel_l3 {d : ℕ} (hd : 1 ≤ d) :
    MvPolynomial.harmonicSubmodule (Fin d) ℝ 4 ⊔
        (MvPolynomial.harmonicSubmodule (Fin d) ℝ 2).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ)) ⊔
        (MvPolynomial.harmonicSubmodule (Fin d) ℝ 0).map
          (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ 2)) =
      MvPolynomial.homogeneousSubmodule (Fin d) ℝ 4 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h4 := MvPolynomial.harmonicSubmodule_sup_map_mulLeft_normSq (σ := Fin d) (K := ℝ) 2
  rw [← (kalbRamondCokernel_l1 hd).2, Submodule.map_sup, ← Submodule.map_comp, ← sup_assoc] at h4
  have hcomp : (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ)).comp
      (LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ)) =
      LinearMap.mulLeft ℝ (MvPolynomial.normSq (Fin d) ℝ ^ 2) := by ext p; simp [sq]
  rwa [hcomp] at h4

/-! ### 3. General potential-gradient conservation law -/

private lemma continuous_partialDeriv {d : ℕ} {f : Space d → ℝ}
    (hf : ContDiff ℝ 1 f) (i : Fin d) : Continuous (partialDeriv d i f) := by
  rw [← show iteratedPartial d ![i] f = partialDeriv d i f by
    simp [iteratedPartial_succ, iteratedPartial_zero]]
  exact (contDiff_iteratedPartial (r := 0) ![i] (by simpa using hf)).continuous

private lemma hasCompactSupport_partialDeriv {d : ℕ} {f : Space d → ℝ}
    (hf : HasCompactSupport f) (i : Fin d) : HasCompactSupport (partialDeriv d i f) := by
  rw [← show iteratedPartial d ![i] f = partialDeriv d i f by
    simp [iteratedPartial_succ, iteratedPartial_zero]]
  exact hasCompactSupport_iteratedPartial ![i] hf

private lemma integral_sum_mul_partialDeriv_eq_neg {d : ℕ} {ι : Type*} [Fintype ι]
    (a : ι → Fin d) {F G : ι → Space d → ℝ}
    (hF : ∀ k, ContDiff ℝ 1 (F k)) (hG : ∀ k, ContDiff ℝ 1 (G k))
    (hG_supp : ∀ k, HasCompactSupport (G k)) :
    (∫ x : Space d, ∑ k : ι, F k x * partialDeriv d (a k) (G k) x) =
      -∫ x : Space d, ∑ k : ι, partialDeriv d (a k) (F k) x * G k x := by
  have hint1 : ∀ k : ι, MeasureTheory.Integrable (fun x ↦ F k x * partialDeriv d (a k) (G k) x) :=
    fun k ↦ ((hF k).continuous.mul
      (continuous_partialDeriv (hG k) (a k))).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hG_supp k) (a k)).mul_left
  have hint2 : ∀ k : ι, MeasureTheory.Integrable (fun x ↦ partialDeriv d (a k) (F k) x * G k x) :=
    fun k ↦ ((continuous_partialDeriv (hF k) (a k)).mul
      (hG k).continuous).integrable_of_hasCompactSupport (hG_supp k).mul_left
  rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint1 k]
  simp_rw [fun k ↦ integral_mul_partialDeriv_eq_neg (a k) (hF k) (hG k) (hG_supp k)]
  rw [Finset.sum_neg_distrib, ← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint2 k]

/-- **Universal potential-gradient conservation law for Kalb–Ramond ($p = 2$)**: for any
multivariate polynomial potential $\varphi \in \mathbb{R}[X_1,\dots,X_d]$ and any compactly
supported $C^1$ antisymmetric 2-form electric field $E$,
$$\int_{\mathbb{R}^d} \sum_{j=1}^d (\partial_j \varphi)(x)\,\rho_j(x)\,dx = 0.$$ -/
theorem kalbRamond_potential_moment_eq_zero {d : ℕ} (φ : MvPolynomial (Fin d) ℝ)
    (E : Space d → Tensor d 2)
    (hE_alt : ∀ x : Space d, E x ∈ altTensor d 2)
    (hE_smooth : ∀ idx : Fin 2 → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin 2 → Fin d, HasCompactSupport (fun x ↦ E x idx)) :
    (∫ x : Space d,
      ∑ j : Fin d, polyToField (MvPolynomial.pderiv j φ) x * kalbRamondGaussLawOp d E x j) = 0 := by
  let P : Fin d → Space d → ℝ := fun j ↦ polyToField (MvPolynomial.pderiv j φ)
  have hP_cd : ∀ j : Fin d, ContDiff ℝ 1 (P j) := fun j ↦ (contDiff_polyToField _).of_le le_top
  have hintegrand : ∀ x : Space d,
      (∑ j : Fin d, P j x * kalbRamondGaussLawOp d E x j) =
        ∑ k : Fin d × Fin d, P k.2 x * partialDeriv d k.1 (fun y ↦ E y ![k.1, k.2]) x := by
    intro x; rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [kalbRamondGaussLawOp_eq_div, Finset.mul_sum]
  simp_rw [show (fun x ↦ ∑ j : Fin d,
      polyToField (MvPolynomial.pderiv j φ) x * kalbRamondGaussLawOp d E x j) =
      fun x ↦ ∑ k : Fin d × Fin d,
        P k.2 x * partialDeriv d k.1 (fun y ↦ E y ![k.1, k.2]) x from funext hintegrand]
  rw [integral_sum_mul_partialDeriv_eq_neg (a := fun k : Fin d × Fin d ↦ k.1)
    (F := fun k ↦ P k.2) (G := fun k y ↦ E y ![k.1, k.2])
    (fun k ↦ hP_cd k.2) (fun _ ↦ hE_smooth _) (fun _ ↦ hE_supp _)]
  have hpointwise : ∀ x : Space d,
      (∑ k : Fin d × Fin d, partialDeriv d k.1 (P k.2) x * E x ![k.1, k.2]) = 0 := by
    intro x; rw [Fintype.sum_prod_type]
    have hP_symm : ∀ i j : Fin d, partialDeriv d i (P j) x = partialDeriv d j (P i) x := by
      intro i j; simp only [P, partialDeriv_polyToField, MvPolynomial.pderiv_comm i j φ]
    have hflip : (∑ i : Fin d, ∑ j : Fin d, partialDeriv d i (P j) x * E x ![i, j]) =
        -(∑ i : Fin d, ∑ j : Fin d, partialDeriv d i (P j) x * E x ![i, j]) := by
      calc (∑ i : Fin d, ∑ j : Fin d, partialDeriv d i (P j) x * E x ![i, j])
          = ∑ j : Fin d, ∑ i : Fin d, partialDeriv d i (P j) x * E x ![i, j] := Finset.sum_comm
        _ = ∑ j : Fin d, ∑ i : Fin d, -(partialDeriv d j (P i) x * E x ![j, i]) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hP_symm i j, altTensor2_swap (hE_alt x) i j]; ring
        _ = -(∑ i : Fin d, ∑ j : Fin d, partialDeriv d i (P j) x * E x ![i, j]) := by
          simp only [Finset.sum_neg_distrib]
    linarith
  simp_rw [hpointwise]; simp

/-! ### 4. Explicit conserved moments for $l = 0, 1, 2, 3$ and general $l$ -/

/-- **General-$l$ totally traceless symmetric conserved moments of Kalb–Ramond ($p = 2$)**:
$Q^{(l)i_0 \dots i_l} = \int \rho^{\langle i_0} x^{i_1} \dots x^{i_l \rangle}\,dx = 0$
(`forme-frattoniche2.tex`, line 423). -/
theorem kalbRamond_conserved_traceless {d l : ℕ}
    {S : Tensor d (l + 1)} (hS : S ∈ tracelessSymTensor d (l + 1))
    (E : Space d → Tensor d 2)
    (hE_alt : ∀ x : Space d, E x ∈ altTensor d 2)
    (hE_smooth : ∀ idx : Fin 2 → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin 2 → Fin d, HasCompactSupport (fun x ↦ E x idx)) :
    (∫ x : Space d,
      ∑ j0 : Fin d, ∑ j : Fin l → Fin d,
        S (Fin.cons j0 j) * coordMonomial j x * kalbRamondGaussLawOp d E x j0) = 0 := by
  have h := pForm_conserved_traceless_moments (q := 0) (l := l) hS E hE_alt hE_smooth hE_supp
    Fin.elim0
  have hcons : ∀ j0 : Fin d, Fin.cons j0 Fin.elim0 = ![j0] := fun j0 ↦ by ext r; fin_cases r; rfl
  simp only [kalbRamondGaussLawOp_apply, ← hcons]
  exact h

/-- **Kalb–Ramond monopole charge ($l = 0$)**: $Q^{(0)j} = \int \rho^j\,dx = 0$. -/
theorem kalbRamond_conserved_l0 {d : ℕ}
    (E : Space d → Tensor d 2)
    (hE_alt : ∀ x : Space d, E x ∈ altTensor d 2)
    (hE_smooth : ∀ idx : Fin 2 → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin 2 → Fin d, HasCompactSupport (fun x ↦ E x idx)) :
    ∀ j : Fin d, (∫ x : Space d, kalbRamondGaussLawOp d E x j) = 0 := by
  intro j
  have h0 := kalbRamond_potential_moment_eq_zero (MvPolynomial.X (R := ℝ) j) E
    hE_alt hE_smooth hE_supp
  have heq : ∀ x : Space d,
      (∑ k : Fin d, polyToField (MvPolynomial.pderiv k (MvPolynomial.X (R := ℝ) j)) x *
        kalbRamondGaussLawOp d E x k) = kalbRamondGaussLawOp d E x j := by
    intro x
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [MvPolynomial.pderiv_X, Ne.symm hk])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  simp_rw [heq] at h0; exact h0

private lemma polyToField_pderiv_X_mul_X {d : ℕ} (i j k : Fin d) (x : Space d) :
    polyToField (MvPolynomial.pderiv k (MvPolynomial.X (R := ℝ) i * MvPolynomial.X (R := ℝ) j)) x =
      (if k = i then x.ofLp j else 0) + (if k = j then x.ofLp i else 0) := by
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, polyToField_apply,
    map_add, map_mul, MvPolynomial.eval_X, apply_ite (MvPolynomial.eval fun r ↦ x.ofLp r),
    map_one, map_zero]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki hkj; simp
  · subst hki; simp [hkj, Ne.symm hkj]
  · subst hkj; simp [hki, Ne.symm hki]
  · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]

/-- **Kalb–Ramond symmetric dipole moment ($l = 1$)**:
$Q^{(1)ij} = \int x^{(i} \rho^{j)}\,dx = 0$. -/
theorem kalbRamond_conserved_l1 {d : ℕ}
    (E : Space d → Tensor d 2)
    (hE_alt : ∀ x : Space d, E x ∈ altTensor d 2)
    (hE_smooth : ∀ idx : Fin 2 → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin 2 → Fin d, HasCompactSupport (fun x ↦ E x idx)) :
    ∀ i j : Fin d,
      (∫ x : Space d,
        (1 / 2 : ℝ) *
          (x.ofLp i * kalbRamondGaussLawOp d E x j +
            x.ofLp j * kalbRamondGaussLawOp d E x i)) = 0 := by
  intro i j
  let φ : MvPolynomial (Fin d) ℝ :=
    (1 / 2 : ℝ) • (MvPolynomial.X (R := ℝ) i * MvPolynomial.X (R := ℝ) j)
  have h0 := kalbRamond_potential_moment_eq_zero φ E hE_alt hE_smooth hE_supp
  have heq : ∀ x : Space d,
      (∑ k : Fin d, polyToField (MvPolynomial.pderiv k φ) x * kalbRamondGaussLawOp d E x k) =
        (1 / 2 : ℝ) *
          (x.ofLp i * kalbRamondGaussLawOp d E x j +
            x.ofLp j * kalbRamondGaussLawOp d E x i) := by
    intro x
    have hp : ∀ k : Fin d, polyToField (MvPolynomial.pderiv k φ) x =
        (1 / 2 : ℝ) * ((if k = i then x.ofLp j else 0) + (if k = j then x.ofLp i else 0)) := by
      intro k; dsimp only [φ]
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, ← MvPolynomial.smul_eq_C_mul,
        polyToField_smul, Pi.smul_apply, smul_eq_mul, polyToField_pderiv_X_mul_X]
    simp_rw [hp, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  simp_rw [heq] at h0; exact h0

private def fin2Equiv (d : ℕ) : (Fin 2 → Fin d) ≃ Fin d × Fin d where
  toFun v := (v 0, v 1)
  invFun p := ![p.1, p.2]
  left_inv v := by ext r; fin_cases r <;> rfl
  right_inv _ := rfl

/-- **Kalb–Ramond quadrupole moments ($l = 2$)**: both the vector quadrupole
$Q^{(2)i} = \int (x^i (\rho \cdot x) + \frac{1}{2}\rho^i |x|^2)\,dx$ and the totally traceless
symmetric rank-3 quadrupole $Q^{(2)ijk} = \int \rho^{\langle i} x^j x^{k\rangle}\,dx$ vanish. -/
theorem kalbRamond_conserved_l2 {d : ℕ}
    (E : Space d → Tensor d 2)
    (hE_alt : ∀ x : Space d, E x ∈ altTensor d 2)
    (hE_smooth : ∀ idx : Fin 2 → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin 2 → Fin d, HasCompactSupport (fun x ↦ E x idx)) :
    (∀ i : Fin d,
      (∫ x : Space d,
        x.ofLp i * (∑ j : Fin d, x.ofLp j * kalbRamondGaussLawOp d E x j) +
          (1 / 2 : ℝ) * (∑ k : Fin d, x.ofLp k ^ 2) * kalbRamondGaussLawOp d E x i) = 0) ∧
    (∀ S ∈ tracelessSymTensor d 3,
      (∫ x : Space d,
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          S ![i, j, k] * kalbRamondGaussLawOp d E x i * x.ofLp j * x.ofLp k) = 0) := by
  refine ⟨fun i ↦ ?_, fun S hS ↦ ?_⟩
  · let φ : MvPolynomial (Fin d) ℝ :=
      (1 / 2 : ℝ) • (MvPolynomial.X (R := ℝ) i * MvPolynomial.normSq (Fin d) ℝ)
    have h0 := kalbRamond_potential_moment_eq_zero φ E hE_alt hE_smooth hE_supp
    have hp : ∀ x : Space d, ∀ m : Fin d,
        polyToField (MvPolynomial.pderiv m φ) x =
          (if m = i then (1 / 2 : ℝ) * ∑ k : Fin d, x.ofLp k ^ 2 else 0) +
            x.ofLp i * x.ofLp m := by
      intro x m; dsimp only [φ]
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul]
      simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_normSq,
        Pi.single_apply, polyToField_apply, map_mul, map_add, MvPolynomial.eval_C,
        MvPolynomial.eval_X, MvPolynomial.eval_normSq, map_ofNat,
        apply_ite (MvPolynomial.eval fun r ↦ x.ofLp r), map_one, map_zero]
      by_cases hmi : m = i
      · subst hmi; simp; ring
      · simp [hmi, Ne.symm hmi]; ring
    have heq : ∀ x : Space d,
        (∑ m : Fin d, polyToField (MvPolynomial.pderiv m φ) x * kalbRamondGaussLawOp d E x m) =
          x.ofLp i * (∑ j : Fin d, x.ofLp j * kalbRamondGaussLawOp d E x j) +
            (1 / 2 : ℝ) * (∑ k : Fin d, x.ofLp k ^ 2) * kalbRamondGaussLawOp d E x i := by
      intro x
      simp_rw [hp x, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, mul_assoc,
        ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    simp_rw [heq] at h0; exact h0
  · have htr := kalbRamond_conserved_traceless (l := 2) hS E hE_alt hE_smooth hE_supp
    have heq : ∀ x : Space d,
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            S ![i, j, k] * kalbRamondGaussLawOp d E x i * x.ofLp j * x.ofLp k) =
          ∑ j0 : Fin d, ∑ u : Fin 2 → Fin d,
            S (Fin.cons j0 u) * coordMonomial u x * kalbRamondGaussLawOp d E x j0 := by
      intro x; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← (fin2Equiv d).symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hcons : Fin.cons i ![j, k] = ![i, j, k] := by ext r; fin_cases r <;> rfl
      have h01 : (![j, k] : Fin 2 → Fin d) 0 = j ∧ (![j, k] : Fin 2 → Fin d) 1 = k := ⟨rfl, rfl⟩
      change S ![i, j, k] * kalbRamondGaussLawOp d E x i * x.ofLp j * x.ofLp k =
        S (Fin.cons i ![j, k]) * coordMonomial ![j, k] x * kalbRamondGaussLawOp d E x i
      simp only [hcons, coordMonomial_apply, Fin.prod_univ_two, h01.1, h01.2]; ring
    simp_rw [heq]; exact htr

/-- **Kalb–Ramond octupole moments ($l = 3$)**: the scalar octupole
$Q^{(3)} = \int (\rho \cdot x)|x|^2\,dx$, the traceless symmetric rank-2 octupole
$Q^{(3)ij} = \int ((\rho \cdot x) x^{\langle i} x^{j\rangle} + \rho^{\langle i} x^{j\rangle}
|x|^2)\,dx$ (in both `tracelessSym2` projector and `tracelessSymTensor d 2` contraction forms),
and the traceless symmetric rank-4 octupole
$Q^{(3)ijkl} = \int \rho^{\langle i} x^j x^k x^{l\rangle}\,dx$ all vanish. -/
theorem kalbRamond_conserved_l3 {d : ℕ}
    (E : Space d → Tensor d 2)
    (hE_alt : ∀ x : Space d, E x ∈ altTensor d 2)
    (hE_smooth : ∀ idx : Fin 2 → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (hE_supp : ∀ idx : Fin 2 → Fin d, HasCompactSupport (fun x ↦ E x idx)) :
    ((∫ x : Space d,
        (∑ j : Fin d, x.ofLp j * kalbRamondGaussLawOp d E x j) *
          (∑ k : Fin d, x.ofLp k ^ 2)) = 0) ∧
    ((∀ i j : Fin d,
        (∫ x : Space d,
          (∑ k : Fin d, x.ofLp k * kalbRamondGaussLawOp d E x k) *
              tracelessSym2 d (fun p ↦ x.ofLp (p 0) * x.ofLp (p 1)) ![i, j] +
            tracelessSym2 d (fun p ↦ kalbRamondGaussLawOp d E x (p 0) * x.ofLp (p 1)) ![i, j] *
              (∑ k : Fin d, x.ofLp k ^ 2)) = 0) ∧
      (∀ S ∈ tracelessSymTensor d 2,
        (∫ x : Space d,
          ∑ i : Fin d, ∑ j : Fin d,
            S ![i, j] *
              ((∑ k : Fin d, x.ofLp k * kalbRamondGaussLawOp d E x k) * x.ofLp i * x.ofLp j +
                kalbRamondGaussLawOp d E x i * x.ofLp j * (∑ k : Fin d, x.ofLp k ^ 2))) = 0)) ∧
    (∀ S ∈ tracelessSymTensor d 4,
      (∫ x : Space d,
        ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          S ![i, j, k, l] * kalbRamondGaussLawOp d E x i * x.ofLp j * x.ofLp k * x.ofLp l) =
        0) := by
  refine ⟨?_, ⟨fun i j ↦ ?_, fun S hS ↦ ?_⟩, fun S hS ↦ ?_⟩
  · let φ : MvPolynomial (Fin d) ℝ := (1 / 4 : ℝ) • MvPolynomial.normSq (Fin d) ℝ ^ 2
    have h0 := kalbRamond_potential_moment_eq_zero φ E hE_alt hE_smooth hE_supp
    have hp : ∀ x : Space d, ∀ j : Fin d,
        polyToField (MvPolynomial.pderiv j φ) x = x.ofLp j * ∑ k : Fin d, x.ofLp k ^ 2 := by
      intro x j
      dsimp only [φ]
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul]
      simp only [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_normSq, polyToField_apply, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_normSq, map_natCast, map_ofNat,
        Nat.add_one_sub_one, pow_one]
      ring
    have heq : ∀ x : Space d,
        (∑ j : Fin d, polyToField (MvPolynomial.pderiv j φ) x * kalbRamondGaussLawOp d E x j) =
          (∑ j : Fin d, x.ofLp j * kalbRamondGaussLawOp d E x j) * (∑ k : Fin d, x.ofLp k ^ 2) := by
      intro x; simp_rw [hp x, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [heq] at h0
    exact h0
  · let c : ℝ := if i = j then ((d : ℝ))⁻¹ else 0
    let φ : MvPolynomial (Fin d) ℝ :=
      (1 / 2 : ℝ) • (MvPolynomial.normSq (Fin d) ℝ *
        (MvPolynomial.X (R := ℝ) i * MvPolynomial.X (R := ℝ) j -
          c • MvPolynomial.normSq (Fin d) ℝ))
    have h0 := kalbRamond_potential_moment_eq_zero φ E hE_alt hE_smooth hE_supp
    have hp : ∀ x : Space d, ∀ k : Fin d,
        polyToField (MvPolynomial.pderiv k φ) x =
          x.ofLp k * (x.ofLp i * x.ofLp j - c * ∑ a : Fin d, x.ofLp a ^ 2) +
            (∑ a : Fin d, x.ofLp a ^ 2) *
              ((1 / 2 : ℝ) *
                  ((if k = i then x.ofLp j else 0) + (if k = j then x.ofLp i else 0)) -
                c * x.ofLp k) := by
      intro x k
      dsimp only [φ]
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul,
        map_sub, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul]
      simp only [polyToField_apply, map_mul, map_add, map_sub, MvPolynomial.eval_C,
        MvPolynomial.pderiv_normSq, MvPolynomial.eval_X, MvPolynomial.eval_normSq, map_ofNat]
      rw [← polyToField_apply, polyToField_pderiv_X_mul_X]
      ring
    have heq : ∀ x : Space d,
        (∑ k : Fin d, polyToField (MvPolynomial.pderiv k φ) x * kalbRamondGaussLawOp d E x k) =
          (∑ k : Fin d, x.ofLp k * kalbRamondGaussLawOp d E x k) *
              tracelessSym2 d (fun p ↦ x.ofLp (p 0) * x.ofLp (p 1)) ![i, j] +
            tracelessSym2 d (fun p ↦ kalbRamondGaussLawOp d E x (p 0) * x.ofLp (p 1)) ![i, j] *
              (∑ k : Fin d, x.ofLp k ^ 2) := by
      intro x
      simp_rw [hp x, add_mul, Finset.sum_add_distrib]
      have h00 : ∀ u v : Fin d, (![u, v] : Fin 2 → Fin d) 0 = u := fun _ _ ↦ rfl
      have h01 : ∀ u v : Fin d, (![u, v] : Fin 2 → Fin d) 1 = v := fun _ _ ↦ rfl
      have h1 :
          (∑ k : Fin d,
              x.ofLp k * (x.ofLp i * x.ofLp j - c * ∑ a : Fin d, x.ofLp a ^ 2) *
                kalbRamondGaussLawOp d E x k) =
            (∑ k : Fin d, x.ofLp k * kalbRamondGaussLawOp d E x k) *
              tracelessSym2 d (fun p ↦ x.ofLp (p 0) * x.ofLp (p 1)) ![i, j] := by
        rw [tracelessSym2_apply, symmetrize_rank2]; simp_rw [h00, h01, ← sq]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hij : i = j <;> simp [c, hij] <;> ring
      have h2 :
          (∑ k : Fin d,
              (∑ a : Fin d, x.ofLp a ^ 2) *
                  ((1 / 2 : ℝ) *
                      ((if k = i then x.ofLp j else 0) + (if k = j then x.ofLp i else 0)) -
                    c * x.ofLp k) *
                kalbRamondGaussLawOp d E x k) =
            tracelessSym2 d (fun p ↦ kalbRamondGaussLawOp d E x (p 0) * x.ofLp (p 1)) ![i, j] *
              (∑ k : Fin d, x.ofLp k ^ 2) := by
        rw [tracelessSym2_apply, symmetrize_rank2]; simp_rw [h00, h01]
        simp only [mul_add, add_mul, sub_mul, mul_sub, mul_assoc, ite_mul, zero_mul, mul_ite,
          mul_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        rw [show (∑ k : Fin d, x.ofLp k * kalbRamondGaussLawOp d E x k) =
            ∑ k : Fin d, kalbRamondGaussLawOp d E x k * x.ofLp k from
          Finset.sum_congr rfl fun k _ ↦ mul_comm _ _]
        by_cases hij : i = j <;> simp [c, hij] <;> ring
      rw [h1, h2]
    simp_rw [heq] at h0; exact h0
  · let φ : MvPolynomial (Fin d) ℝ :=
      (1 / 2 : ℝ) • (MvPolynomial.normSq (Fin d) ℝ * tensorToPoly S)
    have h0 := kalbRamond_potential_moment_eq_zero φ E hE_alt hE_smooth hE_supp
    have hS_sym : S ∈ symTensor d 2 := tracelessSymTensor_le_symTensor d 2 hS
    have hTS : ∀ x : Space d,
        polyToField (tensorToPoly S) x =
          ∑ i : Fin d, ∑ j : Fin d, S ![i, j] * (x.ofLp i * x.ofLp j) := by
      intro x
      rw [polyToField_apply, tensorToPoly_apply, map_sum, ← (fin2Equiv d).symm.sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have h01 : (![i, j] : Fin 2 → Fin d) 0 = i ∧ (![i, j] : Fin 2 → Fin d) 1 = j := ⟨rfl, rfl⟩
      change MvPolynomial.eval (fun r ↦ x.ofLp r)
          (S ![i, j] • ∏ s : Fin 2, MvPolynomial.X (R := ℝ) (![i, j] s)) =
        S ![i, j] * (x.ofLp i * x.ofLp j)
      simp [MvPolynomial.smul_eq_C_mul, Fin.prod_univ_two, h01.1, h01.2]
    have hslice : ∀ x : Space d, ∀ k : Fin d,
        polyToField (tensorToPoly (fun idx' : Fin 1 → Fin d ↦ S (Fin.cons k idx'))) x =
          ∑ j : Fin d, S ![k, j] * x.ofLp j := by
      intro x k
      let e1 : (Fin 1 → Fin d) ≃ Fin d :=
        ⟨fun v ↦ v 0, fun j ↦ ![j], fun v ↦ by ext r; fin_cases r; rfl, fun _ ↦ rfl⟩
      rw [polyToField_apply, tensorToPoly_apply, map_sum, ← e1.symm.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcons : Fin.cons k ![j] = ![k, j] := by ext r; fin_cases r <;> rfl
      change MvPolynomial.eval (fun r ↦ x.ofLp r)
          (S (Fin.cons k ![j]) • ∏ s : Fin 1, MvPolynomial.X (R := ℝ) (![j] s)) =
        S ![k, j] * x.ofLp j
      rw [hcons]; simp [MvPolynomial.smul_eq_C_mul]
    have hp : ∀ x : Space d, ∀ k : Fin d,
        polyToField (MvPolynomial.pderiv k φ) x =
          x.ofLp k * (∑ i : Fin d, ∑ j : Fin d, S ![i, j] * (x.ofLp i * x.ofLp j)) +
            (∑ a : Fin d, x.ofLp a ^ 2) * (∑ j : Fin d, S ![k, j] * x.ofLp j) := by
      intro x k; dsimp only [φ]
      rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul, ← MvPolynomial.smul_eq_C_mul,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_normSq, pderiv_tensorToPoly hS_sym k]
      simp only [polyToField_smul, polyToField_add, polyToField_mul, Pi.smul_apply, Pi.add_apply,
        Pi.mul_apply, smul_eq_mul, normSq_polyToField, hTS x, hslice x k]
      simp only [polyToField_apply, map_ofNat, MvPolynomial.eval_X, Nat.cast_add, Nat.cast_one]
      ring
    have heq : ∀ x : Space d,
        (∑ k : Fin d, polyToField (MvPolynomial.pderiv k φ) x * kalbRamondGaussLawOp d E x k) =
          ∑ i : Fin d, ∑ j : Fin d, S ![i, j] *
            ((∑ k : Fin d, x.ofLp k * kalbRamondGaussLawOp d E x k) * x.ofLp i * x.ofLp j +
              kalbRamondGaussLawOp d E x i * x.ofLp j * (∑ k : Fin d, x.ofLp k ^ 2)) := by
      intro x
      simp_rw [hp x, add_mul, Finset.sum_add_distrib]
      have h1 :
          (∑ k : Fin d,
              x.ofLp k * (∑ i : Fin d, ∑ j : Fin d, S ![i, j] * (x.ofLp i * x.ofLp j)) *
                kalbRamondGaussLawOp d E x k) =
            ∑ i : Fin d, ∑ j : Fin d, S ![i, j] *
              ((∑ k : Fin d, x.ofLp k * kalbRamondGaussLawOp d E x k) * x.ofLp i * x.ofLp j) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have h2 :
          (∑ i : Fin d, (∑ a : Fin d, x.ofLp a ^ 2) * (∑ j : Fin d, S ![i, j] * x.ofLp j) *
              kalbRamondGaussLawOp d E x i) =
            ∑ i : Fin d, ∑ j : Fin d, S ![i, j] *
              (kalbRamondGaussLawOp d E x i * x.ofLp j * (∑ k : Fin d, x.ofLp k ^ 2)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [heq] at h0; exact h0
  · have htr := kalbRamond_conserved_traceless (l := 3) hS E hE_alt hE_smooth hE_supp
    let e3 : (Fin 3 → Fin d) ≃ Fin d × Fin d × Fin d :=
      ⟨fun v ↦ (v 0, v 1, v 2), fun p ↦ ![p.1, p.2.1, p.2.2],
        fun v ↦ by ext r; fin_cases r <;> rfl, fun _ ↦ rfl⟩
    have heq : ∀ x : Space d,
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
            S ![i, j, k, l] * kalbRamondGaussLawOp d E x i * x.ofLp j * x.ofLp k * x.ofLp l) =
          ∑ j0 : Fin d, ∑ u : Fin 3 → Fin d,
            S (Fin.cons j0 u) * coordMonomial u x * kalbRamondGaussLawOp d E x j0 := by
      intro x; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← e3.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hcons : Fin.cons i ![j, k, l] = ![i, j, k, l] := by ext r; fin_cases r <;> rfl
      have h012 : (![j, k, l] : Fin 3 → Fin d) 0 = j ∧ (![j, k, l] : Fin 3 → Fin d) 1 = k ∧
          (![j, k, l] : Fin 3 → Fin d) 2 = l := ⟨rfl, rfl, rfl⟩
      change S ![i, j, k, l] * kalbRamondGaussLawOp d E x i * x.ofLp j * x.ofLp k * x.ofLp l =
        S (Fin.cons i ![j, k, l]) * coordMonomial ![j, k, l] x * kalbRamondGaussLawOp d E x i
      simp only [hcons, coordMonomial_apply, Fin.prod_univ_three, h012.1, h012.2.1, h012.2.2]
      ring
    simp_rw [heq]; exact htr

/-! ### 5. Intrinsic Kalb–Ramond Gauss-law kernel and hyper-fractonicity -/

/-- Every rank-1 tensor on $\mathbb{R}^d$ lies in `altTensor d 1`. -/
theorem mem_altTensor_one {d : ℕ} (T : Tensor d 1) : T ∈ altTensor d 1 := by
  intro σ idx
  rw [Subsingleton.elim σ 1]
  simp

/-- Intrinsic rank-1 `GaussKernel` for Kalb–Ramond ($p = 2$) electrodynamics, specializing
`pFormKernel d 2`. -/
noncomputable def kalbRamondKernel (d : ℕ) :
    GaussKernel d 1 (Module.finrank ℝ (altTensor d 2)) (Module.finrank ℝ (altTensor d 1)) :=
  pFormKernel d 2

theorem kalbRamondKernel_def (d : ℕ) : kalbRamondKernel d = pFormKernel d 2 := by
  unfold kalbRamondKernel; rfl

@[simp]
theorem kalbRamondKernel_apply (d : ℕ) (idx : Fin 1 → Fin d)
    (a : Fin (Module.finrank ℝ (altTensor d 1)))
    (A : Fin (Module.finrank ℝ (altTensor d 2))) :
    kalbRamondKernel d idx a A = pFormKernel d 2 idx a A := by
  unfold kalbRamondKernel; rfl

/-- Exact bridge between `gaussLawOp (kalbRamondKernel d)` and `kalbRamondGaussLawOp d E`. -/
theorem gaussLawOp_kalbRamondKernel_eq {d : ℕ}
    (E : Space d → Tensor d 2) (hE_alt : ∀ x : Space d, E x ∈ altTensor d 2)
    (hE_smooth : ∀ idx : Fin 2 → Fin d, ContDiff ℝ 1 (fun x ↦ E x idx))
    (x : Space d) (a : Fin (Module.finrank ℝ (altTensor d 1))) :
    gaussLawOp (kalbRamondKernel d)
        (fun y ↦ subrepCoordEquiv (altTensor d 2) ⟨E y, hE_alt y⟩) x a =
      subrepCoordEquiv (altTensor d 1)
        ⟨fun idx ↦ kalbRamondGaussLawOp d E x (idx 0), mem_altTensor_one _⟩ a := by
  have hρ_eq :
      pFormGaussLawOp d 2 E x = fun idx : Fin 1 → Fin d ↦ kalbRamondGaussLawOp d E x (idx 0) := by
    ext idx
    have hidx : ![idx 0] = idx := by ext r; fin_cases r; rfl
    rw [kalbRamondGaussLawOp_apply, hidx]
  have hbridge := gaussLawOp_pFormKernel_eq (d := d) (p := 2) (by decide) E hE_alt hE_smooth x a
    (mem_altTensor_one _)
  rw [kalbRamondKernel_def]
  convert hbridge using 2
  exact Subtype.ext hρ_eq.symm

/-- **Hyper-fractonicity of Kalb–Ramond ($p = 2$) electrodynamics**: for every spatial dimension
$d \ge 2$, `kalbRamondKernel d` satisfies `IsHyperFractonic`. -/
theorem isHyperFractonic_kalbRamondKernel {d : ℕ} (hd : 2 ≤ d) :
    IsHyperFractonic (kalbRamondKernel d) := by
  rw [kalbRamondKernel_def]
  exact isHyperFractonic_pFormKernel le_rfl hd

end Papers.arxiv_2410_11678

module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Beatrice Maier, Tim Netzer,
"A Note on the Carathéodory Number of the Joint Numerical Range", arXiv:2409.04444,
https://arxiv.org/abs/2409.04444.
Original paper copyright (c) 2024 Beatrice Maier and Tim Netzer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.JointNumericalRange
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Path-Connected Affine Sections of the Joint Numerical Range

This module formalizes Proposition 2.1 from Section 2 of Beatrice Maier and Tim Netzer,
*"A Note on the Carathéodory Number of the Joint Numerical Range"* (`arXiv:2409.04444`):

- For any bounded self-adjoint operators $T_1, \dots, T_d \in \mathcal{B}(H)_{\mathrm{sa}}$ on
  a complex Hilbert space $H$ and any affine hyperplane $P \subseteq \mathbb{R}^d$, any two
  points of $\mathcal{W}(T_1, \dots, T_d) \cap P$ are joined by a continuous path inside
  $\mathcal{W}(T_1, \dots, T_d) \cap P$; in particular, the intersection is preconnected, and
  path-connected whenever nonempty.
- If moreover $\dim_{\mathbb{C}} H \ge 3$ (cardinal rank `3 ≤ Module.rank ℂ H`, covering both
  finite-dimensional spaces with $\dim H \ge 3$ and all infinite-dimensional Hilbert spaces), the
  same holds for any affine subspace $P \subseteq \mathbb{R}^d$ of codimension $2$.
- Sharpness at complex rank $2$: for the three $2 \times 2$ Pauli operators on
  `EuclideanSpace ℂ (Fin 2)` and the codimension-$2$ line $\{w : w_0 = 0 \land w_1 = 0\}$,
  the intersection equals $\{(0, 0, 1), (0, 0, -1)\}$ and is nonempty yet not path-connected.

## Main declarations (in `Papers.arxiv_2409_04444`)

- `joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_one`,
  `isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_one`,
  `isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_one`:
  affine hyperplane section connectedness (Proposition 2.1, part 1).
- `joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_two`,
  `isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_two`,
  `isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_two`:
  codimension-$2$ affine section connectedness for `3 ≤ Module.rank ℂ H` (Proposition 2.1, part 2).
- `pauliFinTwoMatrices`, `pauliFinTwoMatrices_def`,
  `pauliFinTwoOperators`, `pauliFinTwoOperators_def`,
  `isSelfAdjoint_pauliFinTwoOperators`,
  `hermitianJointNumericalRange_pauliFinTwoOperators`,
  `exists_not_isPathConnected_hermitianJointNumericalRange_inter_fin_two`:
  rank-$2$ Pauli operators and codimension-$2$ non-path-connected section witness.

## Source correspondence

- `Joint_Numerical_Range.tex` (Section 2, Proposition 2.1,
  in `Papers.arxiv_2409_04444`):
  `joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_one`,
  `isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_one`,
  `isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_one`,
  `joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_two`,
  `isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_two`,
  `isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_two`.
-/

@[expose] public section

noncomputable section

open Set ContinuousLinearMap
open scoped InnerProductSpace unitInterval

namespace Papers.arxiv_2409_04444

section SectionHelpers

private lemma exists_linear_eqs_of_finrank_add {d k : ℕ} {P : AffineSubspace ℝ (Fin d → ℝ)}
    (hP_ne : (P : Set (Fin d → ℝ)).Nonempty) (hdim : Module.finrank ℝ P.direction + k = d) :
    ∃ (c : Fin k → Fin d → ℝ) (r : Fin k → ℝ),
      (P : Set (Fin d → ℝ)) =
        {w : Fin d → ℝ | ∀ i : Fin k, ∑ j : Fin d, c i j * w j = r i} := by
  obtain ⟨p₀, hp₀⟩ := hP_ne
  have hdual : Module.finrank ℝ (Submodule.dualAnnihilator P.direction) = k := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq P.direction
    rw [Module.finrank_fin_fun] at h
    omega
  have : Module.Free ℝ (Submodule.dualAnnihilator P.direction) :=
    Module.Free.of_divisionRing ℝ (Submodule.dualAnnihilator P.direction)
  let b := Module.finBasisOfFinrankEq ℝ (Submodule.dualAnnihilator P.direction) hdual
  let φ : Fin k → Module.Dual ℝ (Fin d → ℝ) := fun i ↦ (b i : Module.Dual ℝ (Fin d → ℝ))
  have hdir (v : Fin d → ℝ) : v ∈ P.direction ↔ ∀ i : Fin k, φ i v = 0 := by
    constructor
    · intro hv i
      exact (Submodule.mem_dualAnnihilator (φ i)).mp (b i).2 v hv
    · intro hv
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := P.direction),
        Submodule.mem_dualCoannihilator]
      intro ψ hψ
      have hrep := b.sum_repr ⟨ψ, hψ⟩
      have hcoe :=
        congrArg (fun f : P.direction.dualAnnihilator ↦ (f : Module.Dual ℝ (Fin d → ℝ)) v) hrep
      dsimp only at hcoe
      rw [← hcoe]
      simp only [Submodule.coe_sum, SetLike.val_smul, LinearMap.coe_sum, LinearMap.smul_apply,
        Finset.sum_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [show (b i : Module.Dual ℝ (Fin d → ℝ)) v = φ i v from rfl, hv i, mul_zero]
  refine ⟨fun i j ↦ φ i (Pi.single j 1), fun i ↦ φ i p₀, ?_⟩
  ext w
  have hφ_eval (i : Fin k) (u : Fin d → ℝ) :
      ∑ j : Fin d, φ i (Pi.single j 1) * u j = φ i u := by
    conv_rhs => rw [show u = ∑ j, u j • Pi.single j (1 : ℝ) by ext m; simp [Pi.single_apply]]
    simp [map_sum, map_smul, mul_comm]
  simp_rw [Set.mem_ofPred_eq, hφ_eval, SetLike.mem_coe,
    ← AffineSubspace.vsub_left_mem_direction_iff_mem hp₀, hdir, vsub_eq_sub, map_sub,
    sub_eq_zero]
  exact ⟨fun h i ↦ (h i).symm, fun h i ↦ (h i).symm⟩

private lemma isSelfAdjoint_linearComb_sub_smul_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ} {T : Fin d → (H →L[ℂ] H)}
    (hT : ∀ j, IsSelfAdjoint (T j)) (c : Fin d → ℝ) (r : ℝ) :
    IsSelfAdjoint (∑ j : Fin d, (c j : ℂ) • T j - (r : ℂ) • (1 : H →L[ℂ] H)) := by
  have hsum : IsSelfAdjoint (∑ j : Fin d, (c j : ℂ) • T j) := by
    rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, (hT j).star_eq]
  have hr : IsSelfAdjoint ((r : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
  exact hsum.sub hr

private lemma inner_selfAdjoint_apply_self_eq_re {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (h : H) :
    ⟪h, A h⟫_ℂ = ((⟪A h, h⟫_ℂ).re : ℂ) := by
  have hadj : ⟪h, A h⟫_ℂ = ⟪A h, h⟫_ℂ := by
    calc ⟪h, A h⟫_ℂ = ⟪A.adjoint h, h⟫_ℂ := (adjoint_inner_left A h h).symm
      _ = ⟪A h, h⟫_ℂ := by rw [← star_eq_adjoint, hA.star_eq]
  have him : (⟪A h, h⟫_ℂ).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    calc starRingEnd ℂ ⟪A h, h⟫_ℂ = ⟪h, A h⟫_ℂ := inner_conj_symm h (A h)
      _ = ⟪A h, h⟫_ℂ := hadj
  rw [hadj]
  exact Complex.ext rfl (by simp [him])

private lemma inner_linearComb_sub_smul_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ} {T : Fin d → (H →L[ℂ] H)}
    (hT : ∀ j, IsSelfAdjoint (T j)) (c : Fin d → ℝ) (r : ℝ) {h : H} (hh : ‖h‖ = 1) :
    ⟪h, (∑ j : Fin d, (c j : ℂ) • T j - (r : ℂ) • (1 : H →L[ℂ] H)) h⟫_ℂ =
      ((∑ j : Fin d, c j * (⟪T j h, h⟫_ℂ).re - r : ℝ) : ℂ) := by
  have hhh : ⟪h, h⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hh, RCLike.ofReal_one, one_pow]
  rw [sub_apply, sum_apply, smul_apply, one_def, id_apply, inner_sub_right, inner_sum,
    inner_smul_right, hhh, mul_one]
  simp only [smul_apply, inner_smul_right, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_selfAdjoint_apply_self_eq_re (hT j) h]

private lemma continuous_jnrMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (T : Fin d → (H →L[ℂ] H)) :
    Continuous (fun h : H ↦ fun j : Fin d ↦ (⟪T j h, h⟫_ℂ).re) :=
  continuous_pi fun j ↦ Complex.continuous_re.comp ((T j).continuous.inner continuous_id)

end SectionHelpers

section AffineSections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Path-connectedness of hyperplane sections of the joint numerical range**: for any family
of bounded self-adjoint operators `T : Fin d → (H →L[ℂ] H)` on a complex Hilbert space `H` and
any nonempty affine hyperplane `P ⊆ Fin d → ℝ` (`Module.finrank ℝ P.direction + 1 = d`), any two
points of `hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))` are joined by a continuous
path inside `hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))`. -/
theorem joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_one {d : ℕ}
    (T : Fin d → (H →L[ℂ] H)) (hT : ∀ j, IsSelfAdjoint (T j))
    (P : AffineSubspace ℝ (Fin d → ℝ)) (hP_ne : (P : Set (Fin d → ℝ)).Nonempty)
    (hP : Module.finrank ℝ P.direction + 1 = d) :
    ∀ ⦃p₀ p₁ : Fin d → ℝ⦄,
      p₀ ∈ hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ)) →
      p₁ ∈ hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ)) →
      JoinedIn (hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))) p₀ p₁ := by
  obtain ⟨c, r, hP_eq⟩ := exists_linear_eqs_of_finrank_add hP_ne hP
  let S : H →L[ℂ] H := ∑ j : Fin d, (c 0 j : ℂ) • T j - (r 0 : ℂ) • (1 : H →L[ℂ] H)
  have hS_sa : IsSelfAdjoint S := isSelfAdjoint_linearComb_sub_smul_one hT (c 0) (r 0)
  let Φ : H → (Fin d → ℝ) := fun h j ↦ (⟪T j h, h⟫_ℂ).re
  have hΦ_iff {h : H} (hh : ‖h‖ = 1) : ⟪h, S h⟫_ℂ = 0 ↔ Φ h ∈ (P : Set (Fin d → ℝ)) := by
    rw [inner_linearComb_sub_smul_one hT (c 0) (r 0) hh, Complex.ofReal_eq_zero, sub_eq_zero,
      hP_eq, Set.mem_ofPred_eq, Fin.forall_fin_one]
  intro p₀ p₁ ⟨hp₀W, hp₀P⟩ ⟨hp₁W, hp₁P⟩
  obtain ⟨h₀, hh₀_norm, hh₀_val⟩ := mem_hermitianJointNumericalRange_iff.mp hp₀W
  obtain ⟨h₁, hh₁_norm, hh₁_val⟩ := mem_hermitianJointNumericalRange_iff.mp hp₁W
  have hΦ₀ : Φ h₀ = p₀ := funext hh₀_val
  have hΦ₁ : Φ h₁ = p₁ := funext hh₁_val
  have hh₀_K : h₀ ∈ {h : H | ‖h‖ = 1 ∧ ⟪h, S h⟫_ℂ = 0} :=
    ⟨hh₀_norm, (hΦ_iff hh₀_norm).mpr (hΦ₀ ▸ hp₀P)⟩
  have hh₁_K : h₁ ∈ {h : H | ‖h‖ = 1 ∧ ⟪h, S h⟫_ℂ = 0} :=
    ⟨hh₁_norm, (hΦ_iff hh₁_norm).mpr (hΦ₁ ▸ hp₁P)⟩
  have hjoin := joinedIn_unitSphere_inner_eq_zero_of_isSelfAdjoint hS_sa hh₀_K hh₁_K
  have hmap := hjoin.map (continuous_jnrMap T).continuousOn
  change JoinedIn _ (Φ h₀) (Φ h₁) at hmap
  rw [hΦ₀, hΦ₁] at hmap
  refine hmap.mono ?_
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨mem_hermitianJointNumericalRange_iff.mpr ⟨h, hh.1, fun _ ↦ rfl⟩,
    (hΦ_iff hh.1).mp hh.2⟩

/-- Whenever `hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))` is nonempty for a
hyperplane `P` and self-adjoint operators `T`, it is path-connected. -/
theorem isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_one {d : ℕ}
    (T : Fin d → (H →L[ℂ] H)) (hT : ∀ j, IsSelfAdjoint (T j))
    (P : AffineSubspace ℝ (Fin d → ℝ)) (hP_ne : (P : Set (Fin d → ℝ)).Nonempty)
    (hP : Module.finrank ℝ P.direction + 1 = d)
    (hne : (hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))).Nonempty) :
    IsPathConnected (hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))) :=
  let ⟨p₀, hp₀⟩ := hne
  ⟨p₀, hp₀, fun {_} hp₁ ↦
    joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_one T hT P hP_ne hP hp₀ hp₁⟩

/-- Every hyperplane section `hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))` of
self-adjoint operators `T` is preconnected (including when empty). -/
theorem isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_one {d : ℕ}
    (T : Fin d → (H →L[ℂ] H)) (hT : ∀ j, IsSelfAdjoint (T j))
    (P : AffineSubspace ℝ (Fin d → ℝ)) (hP_ne : (P : Set (Fin d → ℝ)).Nonempty)
    (hP : Module.finrank ℝ P.direction + 1 = d) :
    IsPreconnected (hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))) := by
  rcases (hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))).eq_empty_or_nonempty with
    he | hne
  · rw [he]
    exact isPreconnected_empty
  · exact (isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_one
      T hT P hP_ne hP hne).isConnected.isPreconnected

/-- **Path-connectedness of codimension-$2$ affine sections (`3 ≤ Module.rank ℂ H`)**: when
`3 ≤ Module.rank ℂ H` and `P ⊆ Fin d → ℝ` is a nonempty affine subspace of codimension `2`
(`Module.finrank ℝ P.direction + 2 = d`), any two points of
`hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))` are joined by a continuous path inside
`hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))`. -/
theorem joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_two
    (hH : (3 : Cardinal) ≤ Module.rank ℂ H) {d : ℕ} (T : Fin d → (H →L[ℂ] H))
    (hT : ∀ j, IsSelfAdjoint (T j)) (P : AffineSubspace ℝ (Fin d → ℝ))
    (hP_ne : (P : Set (Fin d → ℝ)).Nonempty) (hP : Module.finrank ℝ P.direction + 2 = d) :
    ∀ ⦃p₀ p₁ : Fin d → ℝ⦄,
      p₀ ∈ hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ)) →
      p₁ ∈ hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ)) →
      JoinedIn (hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))) p₀ p₁ := by
  obtain ⟨c, r, hP_eq⟩ := exists_linear_eqs_of_finrank_add hP_ne hP
  let S₀ : H →L[ℂ] H := ∑ j : Fin d, (c 0 j : ℂ) • T j - (r 0 : ℂ) • (1 : H →L[ℂ] H)
  let S₁ : H →L[ℂ] H := ∑ j : Fin d, (c 1 j : ℂ) • T j - (r 1 : ℂ) • (1 : H →L[ℂ] H)
  let M : H →L[ℂ] H := S₀ + Complex.I • S₁
  let Φ : H → (Fin d → ℝ) := fun h j ↦ (⟪T j h, h⟫_ℂ).re
  have hM_iff {h : H} (hh : ‖h‖ = 1) : ⟪h, M h⟫_ℂ = 0 ↔ Φ h ∈ (P : Set (Fin d → ℝ)) := by
    have hM_eval : ⟪h, M h⟫_ℂ = ⟪h, S₀ h⟫_ℂ + Complex.I * ⟪h, S₁ h⟫_ℂ := by
      simp only [M, add_apply, smul_apply, inner_add_right, inner_smul_right]
    have hS₀_eval : ⟪h, S₀ h⟫_ℂ = ((∑ j : Fin d, c 0 j * Φ h j - r 0 : ℝ) : ℂ) :=
      inner_linearComb_sub_smul_one hT (c 0) (r 0) hh
    have hS₁_eval : ⟪h, S₁ h⟫_ℂ = ((∑ j : Fin d, c 1 j * Φ h j - r 1 : ℝ) : ℂ) :=
      inner_linearComb_sub_smul_one hT (c 1) (r 1) hh
    rw [hM_eval, hS₀_eval, hS₁_eval]
    have hc_iff (a b : ℝ) : (a : ℂ) + Complex.I * (b : ℂ) = 0 ↔ a = 0 ∧ b = 0 := by
      constructor
      · intro hab
        exact ⟨by simpa using congrArg Complex.re hab, by simpa using congrArg Complex.im hab⟩
      · rintro ⟨rfl, rfl⟩
        simp
    rw [hc_iff, sub_eq_zero, sub_eq_zero, hP_eq, Set.mem_ofPred_eq, Fin.forall_fin_two]
  intro p₀ p₁ ⟨hp₀W, hp₀P⟩ ⟨hp₁W, hp₁P⟩
  obtain ⟨h₀, hh₀_norm, hh₀_val⟩ := mem_hermitianJointNumericalRange_iff.mp hp₀W
  obtain ⟨h₁, hh₁_norm, hh₁_val⟩ := mem_hermitianJointNumericalRange_iff.mp hp₁W
  have hΦ₀ : Φ h₀ = p₀ := funext hh₀_val
  have hΦ₁ : Φ h₁ = p₁ := funext hh₁_val
  have hh₀_K : h₀ ∈ {h : H | ‖h‖ = 1 ∧ ⟪h, M h⟫_ℂ = 0} :=
    ⟨hh₀_norm, (hM_iff hh₀_norm).mpr (hΦ₀ ▸ hp₀P)⟩
  have hh₁_K : h₁ ∈ {h : H | ‖h‖ = 1 ∧ ⟪h, M h⟫_ℂ = 0} :=
    ⟨hh₁_norm, (hM_iff hh₁_norm).mpr (hΦ₁ ▸ hp₁P)⟩
  have hjoin := joinedIn_unitSphere_inner_eq_zero_of_rank_ge_three hH hh₀_K hh₁_K
  have hmap := hjoin.map (continuous_jnrMap T).continuousOn
  change JoinedIn _ (Φ h₀) (Φ h₁) at hmap
  rw [hΦ₀, hΦ₁] at hmap
  refine hmap.mono ?_
  rintro _ ⟨h, hh, rfl⟩
  exact ⟨mem_hermitianJointNumericalRange_iff.mpr ⟨h, hh.1, fun _ ↦ rfl⟩,
    (hM_iff hh.1).mp hh.2⟩

/-- Whenever `3 ≤ Module.rank ℂ H`, `P ⊆ Fin d → ℝ` is a nonempty affine subspace of codimension
`2`, and `hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))` is nonempty for self-adjoint
operators `T`, that intersection is path-connected. -/
theorem isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_two
    (hH : (3 : Cardinal) ≤ Module.rank ℂ H) {d : ℕ} (T : Fin d → (H →L[ℂ] H))
    (hT : ∀ j, IsSelfAdjoint (T j)) (P : AffineSubspace ℝ (Fin d → ℝ))
    (hP_ne : (P : Set (Fin d → ℝ)).Nonempty) (hP : Module.finrank ℝ P.direction + 2 = d)
    (hne : (hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))).Nonempty) :
    IsPathConnected (hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))) :=
  let ⟨p₀, hp₀⟩ := hne
  ⟨p₀, hp₀, fun {_} hp₁ ↦
    joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_two hH T hT P hP_ne hP hp₀ hp₁⟩

/-- Whenever `3 ≤ Module.rank ℂ H` and `P ⊆ Fin d → ℝ` is a nonempty affine subspace of codimension
`2`, `hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))` is preconnected for any self-adjoint
operators `T`. -/
theorem isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_two
    (hH : (3 : Cardinal) ≤ Module.rank ℂ H) {d : ℕ} (T : Fin d → (H →L[ℂ] H))
    (hT : ∀ j, IsSelfAdjoint (T j)) (P : AffineSubspace ℝ (Fin d → ℝ))
    (hP_ne : (P : Set (Fin d → ℝ)).Nonempty) (hP : Module.finrank ℝ P.direction + 2 = d) :
    IsPreconnected (hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))) := by
  rcases (hermitianJointNumericalRange T ∩ (P : Set (Fin d → ℝ))).eq_empty_or_nonempty with
    he | hne
  · rw [he]
    exact isPreconnected_empty
  · exact (isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_two
      hH T hT P hP_ne hP hne).isConnected.isPreconnected

end AffineSections

section RankTwoSharpness

/-- The three `2 × 2` complex Pauli matrices `(σ_z, σ_x, σ_y)`. -/
def pauliFinTwoMatrices : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Matrix.of ![![(1 : ℂ), 0], ![0, -1]],
    Matrix.of ![![(0 : ℂ), 1], ![1, 0]],
    Matrix.of ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]]]

/-- Definitional unfolding of `pauliFinTwoMatrices`. -/
theorem pauliFinTwoMatrices_def :
    pauliFinTwoMatrices =
      ![Matrix.of ![![(1 : ℂ), 0], ![0, -1]],
        Matrix.of ![![(0 : ℂ), 1], ![1, 0]],
        Matrix.of ![![(0 : ℂ), -Complex.I], ![Complex.I, 0]]] :=
  rfl

/-- The three `2 × 2` Pauli operators on `EuclideanSpace ℂ (Fin 2)`. -/
def pauliFinTwoOperators :
    Fin 3 → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  fun k ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauliFinTwoMatrices k)

/-- Definitional unfolding of `pauliFinTwoOperators`. -/
theorem pauliFinTwoOperators_def :
    pauliFinTwoOperators =
      fun k ↦ Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauliFinTwoMatrices k) :=
  rfl

/-- Evaluation of `pauliFinTwoOperators` on an index `k : Fin 3`. -/
@[simp, grind =]
theorem pauliFinTwoOperators_apply (k : Fin 3) :
    pauliFinTwoOperators k =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (pauliFinTwoMatrices k) :=
  rfl

/-- Every Pauli operator on `EuclideanSpace ℂ (Fin 2)` is self-adjoint. -/
theorem isSelfAdjoint_pauliFinTwoOperators (k : Fin 3) :
    IsSelfAdjoint (pauliFinTwoOperators k) := by
  rw [pauliFinTwoOperators_apply, IsSelfAdjoint, ← map_star]
  congr 1
  fin_cases k <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliFinTwoMatrices]

/-- The real Hermitian joint numerical range of the three `2 × 2` Pauli operators equals the
unit sphere in `ℝ³`. -/
theorem hermitianJointNumericalRange_pauliFinTwoOperators :
    hermitianJointNumericalRange pauliFinTwoOperators =
      {w : Fin 3 → ℝ | w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1} := by
  rw [pauliFinTwoOperators_def, hermitianJointNumericalRange_toEuclideanCLM,
    pauliFinTwoMatrices_def]
  exact Matrix.hermitianJointNumericalRange_pauli_fin_two

/-- **Sharpness of `3 ≤ Module.rank ℂ H` for codimension-2 sections**: on `EuclideanSpace ℂ (Fin 2)`
(which has complex rank `2`), the three Pauli operators are self-adjoint and the coordinate line
`P = ℝ ∙ ![0, 0, 1]` has codimension `2` in `ℝ³`, yet the nonempty section
`hermitianJointNumericalRange pauliFinTwoOperators ∩ (P : Set (Fin 3 → ℝ))` equals
`{![0, 0, 1], ![0, 0, -1]}` and is not path-connected. -/
theorem exists_not_isPathConnected_hermitianJointNumericalRange_inter_fin_two :
    ∃ (P : AffineSubspace ℝ (Fin 3 → ℝ)),
      (P : Set (Fin 3 → ℝ)).Nonempty ∧
      Module.finrank ℝ P.direction + 2 = 3 ∧
      (hermitianJointNumericalRange pauliFinTwoOperators ∩ (P : Set (Fin 3 → ℝ))).Nonempty ∧
      ¬ IsPathConnected (hermitianJointNumericalRange pauliFinTwoOperators ∩
        (P : Set (Fin 3 → ℝ))) := by
  let v : Fin 3 → ℝ := ![0, 0, 1]
  let P : AffineSubspace ℝ (Fin 3 → ℝ) := AffineSubspace.mk' 0 (Submodule.span ℝ {v})
  have hv_ne : v ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v] using congrFun h0 2)
  have hfin : Module.finrank ℝ P.direction = 1 := by
    rw [AffineSubspace.direction_mk', finrank_span_singleton hv_ne]
  have hmemP (w : Fin 3 → ℝ) : w ∈ (P : Set (Fin 3 → ℝ)) ↔ w 0 = 0 ∧ w 1 = 0 := by
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
      Submodule.mem_span_singleton]
    refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ⟨w 2, ?_⟩⟩
    · rw [← ht]; simp [v]
    · ext i; fin_cases i <;> simp [v, h0, h1]
  have hp_mem : (![0, 0, 1] : Fin 3 → ℝ) ∈
      hermitianJointNumericalRange pauliFinTwoOperators ∩ (P : Set (Fin 3 → ℝ)) := by
    refine ⟨?_, (hmemP _).mpr ⟨rfl, rfl⟩⟩
    rw [hermitianJointNumericalRange_pauliFinTwoOperators]
    norm_num
  have hq_mem : (![0, 0, -1] : Fin 3 → ℝ) ∈
      hermitianJointNumericalRange pauliFinTwoOperators ∩ (P : Set (Fin 3 → ℝ)) := by
    refine ⟨?_, (hmemP _).mpr ⟨rfl, rfl⟩⟩
    rw [hermitianJointNumericalRange_pauliFinTwoOperators]
    norm_num
  refine ⟨P, ⟨0, AffineSubspace.self_mem_mk' _ _⟩, by omega, ⟨![0, 0, 1], hp_mem⟩, fun hpc ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn ![0, 0, 1] hp_mem ![0, 0, -1] hq_mem
  let g : ℝ → ℝ := fun t ↦ (γ (projIcc 0 1 zero_le_one t)) 2
  obtain ⟨t, _, hgt⟩ := intermediate_value_Icc' zero_le_one (f := g) (by fun_prop)
    (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) by simp [g])
  let s : I := projIcc 0 1 zero_le_one t
  obtain ⟨hsW, hsP⟩ := hγ s
  rw [hermitianJointNumericalRange_pauliFinTwoOperators, Set.mem_ofPred_eq] at hsW
  obtain ⟨h0, h1⟩ := (hmemP (γ s)).mp hsP
  have h2 : (γ s) 2 = 0 := hgt
  rw [h0, h1, h2] at hsW
  norm_num at hsW

end RankTwoSharpness

end Papers.arxiv_2409_04444

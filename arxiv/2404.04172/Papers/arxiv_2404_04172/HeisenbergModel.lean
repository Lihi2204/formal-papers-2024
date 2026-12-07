module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04172.Clustering
public import TauCeti.LinearAlgebra.Matrix.Pauli

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Long-Range Heisenberg Spin-1/2 Chains (`Model_2`, `Model_3`) and Joint Non-Vacuity Witness

This module formalizes the spin-1/2 operators from `TauCeti.pauli`, the long-range Heisenberg
spin-1/2 interaction `heisenbergInteraction Λ a α` (`Model_2`, `Model_3` in
`Thermal_area_main.tex`), proofs of `IsKLocal 2` and `HasPowerLawDecay` for
`α > D`, and the joint non-vacuity witness `exists_joint_nonvacuity_witness` demonstrating that
Theorem 1, Theorem 2, and the unconditional thermal area law hold jointly on a non-commuting
`D = 1`, `N = 3` Heisenberg lattice box, using only standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2404.04172».l2_opNorm_eq_of_isHermitian_sq_eq`: `ℓ²` operator norm of a
  Hermitian matrix satisfying `A * A = c^2 • 1`.
- `Papers.«arxiv-2404.04172».spinHalfOp`, `l2_opNorm_spinHalfOp`, `spinHalfSite`,
  `l2_opNorm_spinHalfSite`: spin-1/2 operators `S^a = (1/2) σ^a` and their `ℓ²` norm `1/2`.
- `Papers.«arxiv-2404.04172».siteLT`, `heisenbergInteraction`,
  `heisenbergInteraction_apply_pair`, `isKLocal_heisenbergInteraction`,
  `hasPowerLawDecay_heisenbergInteraction`: lexicographic site ordering, long-range
  Heisenberg interaction, and verification of `2`-locality and power-law decay.
- `Papers.«arxiv-2404.04172».exists_joint_nonvacuity_witness`: non-commuting $D = 1$, $N = 3$
  witness satisfying all hypotheses and conclusions of Theorem 1, Theorem 2, and the
  unconditional thermal area law simultaneously.

## Source correspondence

`Thermal_area_main.tex` (`v3`):
- Long-range Heisenberg spin-1/2 chain (`Model_2` in main text; `Model_3` in SM Section V):
  `spinHalfOp`, `spinHalfSite`, `heisenbergInteraction`, `isKLocal_heisenbergInteraction`,
  `hasPowerLawDecay_heisenbergInteraction`.
- Joint consistency of Theorems 1 & 2 (`clustering`, `main_thm`, `theor2`):
  `exists_joint_nonvacuity_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

open Matrix TauCeti.QuantumSpin
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- `ℓ²` operator norm of a Hermitian matrix on a nonempty finite index type satisfying
`A * A = (c^2 : ℂ) • 1` with `0 ≤ c`. -/
theorem l2_opNorm_eq_of_isHermitian_sq_eq {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {A : Matrix m m ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hsq : A * A = ((c ^ 2 : ℝ) : ℂ) • (1 : Matrix m m ℂ)) :
    ‖A‖ = c := by
  rw [hA.l2_opNorm_eq_norm_eigenvalues]
  have heig (j : m) : |hA.eigenvalues j| = c := by
    let v : m → ℂ := ⇑(hA.eigenvectorBasis j)
    have hv_ne : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero j)
    have hv : A *ᵥ v = (hA.eigenvalues j : ℂ) • v := by
      simpa [RCLike.real_smul_eq_coe_smul] using hA.mulVec_eigenvectorBasis j
    have hv2 : (A * A) *ᵥ v = ((hA.eigenvalues j ^ 2 : ℝ) : ℂ) • v := by
      rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul, ← Complex.ofReal_mul, sq]
    rw [hsq, smul_mulVec, one_mulVec] at hv2
    have hdiff : ((hA.eigenvalues j ^ 2 - c ^ 2 : ℝ) : ℂ) • v = 0 := by
      rw [Complex.ofReal_sub, sub_smul, sub_eq_zero, hv2]
    have hzero : hA.eigenvalues j ^ 2 - c ^ 2 = 0 := by
      rcases smul_eq_zero.mp hdiff with hcz | hv0
      · exact Complex.ofReal_eq_zero.mp hcz
      · exact absurd hv0 hv_ne
    have habs : |hA.eigenvalues j| ^ 2 = c ^ 2 := by rw [sq_abs]; linarith
    exact (sq_eq_sq₀ (abs_nonneg _) hc).mp habs
  have hle : ‖hA.eigenvalues‖ ≤ c :=
    (pi_norm_le_iff_of_nonneg hc).mpr fun j ↦ by simpa [Real.norm_eq_abs] using (heig j).le
  have hge : c ≤ ‖hA.eigenvalues‖ := by
    let j₀ := Classical.arbitrary m
    calc c = |hA.eigenvalues j₀| := (heig j₀).symm
      _ = ‖hA.eigenvalues j₀‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖hA.eigenvalues‖ := norm_le_pi_norm hA.eigenvalues j₀
  exact le_antisymm hle hge

/-- Spin-1/2 operator `S^a = (1 / 2) • σ^a` built from `TauCeti.pauli`. -/
def spinHalfOp (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • TauCeti.pauli (Pi.single a 1)

theorem spinHalfOp_def (a : Fin 3) :
    spinHalfOp a = ((1 / 2 : ℝ) : ℂ) • TauCeti.pauli (Pi.single a 1) := by rfl

theorem isHermitian_spinHalfOp (a : Fin 3) : (spinHalfOp a).IsHermitian := by
  rw [spinHalfOp_def, Matrix.IsHermitian, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, (TauCeti.isHermitian_pauli _).eq]

private lemma pauli_basis_mul_self (a : Fin 3) :
    TauCeti.pauli (Pi.single a 1) * TauCeti.pauli (Pi.single a 1) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [TauCeti.pauli_mul_self]
  have hdot : (Pi.single a (1 : ℝ) ⬝ᵥ Pi.single a (1 : ℝ)) = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [hdot, Complex.ofReal_one, one_smul]

private def singletonSpinEquiv {L : Type*} (i : L) :
    (({i} : Finset L) → Fin 2) ≃ Fin 2 where
  toFun σ := σ ⟨i, Finset.mem_singleton_self i⟩
  invFun s _ := s
  left_inv σ := funext fun ⟨x, hx⟩ ↦ by
    have hxi : x = i := Finset.mem_singleton.mp hx
    subst hxi
    rfl
  right_inv _ := rfl

private lemma singletonSpin_isHermitian {L : Type*} (i : L) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) :
    (M.submatrix (singletonSpinEquiv i) (singletonSpinEquiv i)).IsHermitian := by
  ext σ τ
  exact hM.apply _ _

theorem l2_opNorm_spinHalfOp (a : Fin 3) : ‖spinHalfOp a‖ = 1 / 2 := by
  refine l2_opNorm_eq_of_isHermitian_sq_eq (isHermitian_spinHalfOp a) (by norm_num) ?_
  rw [spinHalfOp_def, smul_mul_smul_comm, pauli_basis_mul_self]
  ext i j
  simp [Matrix.one_apply]
  norm_num

/-- Spin-1/2 operator `S_i^a` embedded into `Matrix (Z → Fin 2) (Z → Fin 2) ℂ`. -/
def spinHalfSite {L : Type*} [DecidableEq L] {Z : Finset L} {i : L} (hi : i ∈ Z) (a : Fin 3) :
    Matrix (Z → Fin 2) (Z → Fin 2) ℂ :=
  TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hi)
    ((spinHalfOp a).submatrix (singletonSpinEquiv i) (singletonSpinEquiv i))

private lemma spinHalfSite_def {L : Type*} [DecidableEq L] {Z : Finset L} {i : L} (hi : i ∈ Z)
    (a : Fin 3) :
    spinHalfSite hi a = TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hi)
      ((spinHalfOp a).submatrix (singletonSpinEquiv i) (singletonSpinEquiv i)) := by rfl

theorem l2_opNorm_spinHalfSite {L : Type*} [DecidableEq L] {Z : Finset L} {i : L} (hi : i ∈ Z)
    (a : Fin 3) : ‖spinHalfSite hi a‖ = 1 / 2 := by
  rw [spinHalfSite_def, l2_opNorm_inclusion_eq]
  refine l2_opNorm_eq_of_isHermitian_sq_eq
    (singletonSpin_isHermitian i (isHermitian_spinHalfOp a)) (c := 1 / 2) (by norm_num) ?_
  rw [Matrix.submatrix_mul_equiv]
  have hsq : spinHalfOp a * spinHalfOp a =
      (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [spinHalfOp_def, smul_mul_smul_comm, pauli_basis_mul_self]
    ext x y; simp [Matrix.one_apply]; norm_num
  rw [hsq, Matrix.submatrix_smul]
  ext σ τ
  simp [Matrix.one_apply]

private lemma isHermitian_spinHalfSite {L : Type*} [DecidableEq L] {Z : Finset L} {i : L}
    (hi : i ∈ Z) (a : Fin 3) : (spinHalfSite hi a).IsHermitian := by
  rw [spinHalfSite_def]
  exact ((singletonSpin_isHermitian i (isHermitian_spinHalfOp a)).isSelfAdjoint.map
    (TauCeti.QuantumSpin.inclusion _ : _ →⋆ₐ[ℂ] _)).isHermitian

private lemma commute_spinHalfSite {L : Type*} [DecidableEq L] {Z : Finset L} {i j : L}
    (hij : i ≠ j) (hi : i ∈ Z) (hj : j ∈ Z) (a b : Fin 3) :
    Commute (spinHalfSite hi a) (spinHalfSite hj b) :=
  TauCeti.QuantumSpin.commute_inclusion_inclusion (Finset.singleton_subset_iff.mpr hi)
    (Finset.singleton_subset_iff.mpr hj) (Finset.disjoint_singleton.mpr hij) _ _

/-- Strict lexicographic ordering `i < j` on `Site D = Fin D → ℤ`. -/
def siteLT {D : ℕ} (i j : Site D) : Prop :=
  ∃ r : Fin D, (∀ s : Fin D, s < r → i s = j s) ∧ i r < j r

private lemma siteLT_irrefl {D : ℕ} (i : Site D) : ¬siteLT i i := by
  rintro ⟨r, _, h⟩; exact lt_irrefl _ h

private lemma siteLT_asym {D : ℕ} {i j : Site D} (h : siteLT i j) : ¬siteLT j i := by
  rintro ⟨r', h1', h2'⟩
  obtain ⟨r, h1, h2⟩ := h
  rcases lt_trichotomy r r' with hrr' | rfl | hrr'
  · have := h1' r hrr'; omega
  · omega
  · have := h1 r' hrr'; omega

private lemma siteLT_total_of_ne {D : ℕ} {i j : Site D} (hne : i ≠ j) :
    siteLT i j ∨ siteLT j i := by
  classical
  have hS : (Finset.univ.filter fun r : Fin D ↦ i r ≠ j r).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; ext r
    by_contra hr
    have : r ∈ Finset.univ.filter fun r : Fin D ↦ i r ≠ j r :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
    rw [hemp] at this; exact Finset.notMem_empty _ this
  let r₀ := (Finset.univ.filter fun r : Fin D ↦ i r ≠ j r).min' hS
  have hr₀_mem := (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
  have hmin : ∀ s : Fin D, s < r₀ → i s = j s := fun s hs ↦ by
    by_contra hne_s
    have hle : r₀ ≤ s := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hne_s⟩)
    exact not_le_of_gt hs hle
  rcases lt_trichotomy (i r₀) (j r₀) with hlt | heq | hgt
  · exact Or.inl ⟨r₀, hmin, hlt⟩
  · exact absurd heq hr₀_mem
  · exact Or.inr ⟨r₀, fun s hs ↦ (hmin s hs).symm, hgt⟩

/-- Long-range Heisenberg spin-1/2 interaction `H = ∑_{i < j ∈ Λ} (a_{i,j} / d_{i,j}^α) S_i · S_j`
(`Model_3` in SM Section V of `Thermal_area_main.tex`, reducing to `Model_2` at `a ≡ 1`). -/
def heisenbergInteraction {D : ℕ} (Λ : Finset (Site D)) (a : Site D → Site D → ℝ) (α : ℝ) :
    TauCeti.QuantumSpin.Interaction ℂ (Site D) (Fin 2) where
  toFun Z := by
    classical
    exact if Z ⊆ Λ ∧ Z.card = 2 then
      ∑ i ∈ Z.attach, ∑ j ∈ Z.attach,
        if siteLT i.1 j.1 then
          ((a i.1 j.1 / (manhattanDist i.1 j.1 : ℝ) ^ α : ℝ) : ℂ) •
            ∑ r : Fin 3, spinHalfSite i.2 r * spinHalfSite j.2 r
        else 0
    else 0
  isHermitian' Z := by
    classical
    split_ifs
    · rw [Matrix.IsHermitian, conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [conjTranspose_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hlt
      · have hij : i.1 ≠ j.1 := fun h ↦ siteLT_irrefl i.1 (h ▸ hlt)
        rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        congr 1
        simp only [conjTranspose_sum, conjTranspose_mul]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [(isHermitian_spinHalfSite j.2 r).eq, (isHermitian_spinHalfSite i.2 r).eq]
        exact (commute_spinHalfSite hij.symm j.2 i.2 r r).eq
      · simp
    · exact isHermitian_zero
  apply_empty' := by simp

theorem heisenbergInteraction_apply_pair {D : ℕ} {Λ : Finset (Site D)}
    (a : Site D → Site D → ℝ) (α : ℝ) {i j : Site D} (hi : i ∈ Λ) (hj : j ∈ Λ)
    (hlt : siteLT i j) :
    heisenbergInteraction Λ a α {i, j} =
      ((a i j / (manhattanDist i j : ℝ) ^ α : ℝ) : ℂ) •
        ∑ r : Fin 3,
          spinHalfSite (Finset.mem_insert_self i {j}) r *
            spinHalfSite (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)) r := by
  classical
  have hij : i ≠ j := fun h ↦ siteLT_irrefl i (h ▸ hlt)
  have hsub : ({i, j} : Finset (Site D)) ⊆ Λ := Finset.insert_subset_iff.mpr ⟨hi, by simpa using hj⟩
  have hcard : ({i, j} : Finset (Site D)).card = 2 := Finset.card_pair hij
  dsimp only [heisenbergInteraction]
  rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_left ⟨hsub, hcard⟩]
  let i' : ({i, j} : Finset (Site D)) := ⟨i, Finset.mem_insert_self i {j}⟩
  let j' : ({i, j} : Finset (Site D)) :=
    ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  rw [Finset.sum_eq_single i', Finset.sum_eq_single j', ite_eq_left hlt]
  · intro y _ hy
    have hy1 : y.1 = i := by
      have := y.2; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_right fun h ↦ hy (Subtype.ext h)
    have hnot : ¬siteLT i'.1 y.1 := by rw [hy1]; exact siteLT_irrefl i
    rw [ite_eq_right hnot]
  · intro h; exact absurd (Finset.mem_attach _ _) h
  · intro x _ hx
    have hx1 : x.1 = j := by
      have := x.2; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.resolve_left fun h ↦ hx (Subtype.ext h)
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hy : y.1 = i ∨ y.1 = j := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using y.2
    have hnot : ¬siteLT x.1 y.1 := by
      rcases hy with hyi | hyj
      · rw [hx1, hyi]; exact siteLT_asym hlt
      · rw [hx1, hyj]; exact siteLT_irrefl j
    rw [ite_eq_right hnot]
  · intro h; exact absurd (Finset.mem_attach _ _) h

/-- Every Heisenberg spin-1/2 interaction `heisenbergInteraction Λ a α` is `2`-local. -/
theorem isKLocal_heisenbergInteraction {D : ℕ} (Λ : Finset (Site D))
    (a : Site D → Site D → ℝ) (α : ℝ) :
    IsKLocal (heisenbergInteraction Λ a α) 2 := by
  classical
  rw [isKLocal_def]
  intro Z hZ
  dsimp only [heisenbergInteraction]
  rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right fun h ↦ by omega]

private lemma norm_heisenbergInteraction_pair_offDiag_le {D : ℕ} {Λ : Finset (Site D)}
    {a : Site D → Site D → ℝ} {c α : ℝ} (hc : ∀ i ∈ Λ, ∀ j ∈ Λ, |a i j| ≤ c)
    {i j : Site D} (hi : i ∈ Λ) (hj : j ∈ Λ) (hij : i ≠ j) :
    ‖heisenbergInteraction Λ a α {i, j}‖ ≤
      (3 / 4 : ℝ) * max c 0 / (manhattanDist i j : ℝ) ^ α := by
  have hd_pos : (0 : ℝ) < manhattanDist i j := by
    exact_mod_cast (manhattanDist_pos_iff i j).mpr hij
  have hsum_spin : ∀ {u v : Site D} (hu' : u ∈ ({u, v} : Finset (Site D)))
      (hv' : v ∈ ({u, v} : Finset (Site D))),
      ‖∑ r : Fin 3, spinHalfSite hu' r * spinHalfSite hv' r‖ ≤ (3 / 4 : ℝ) := by
    intro u v hu' hv'
    calc ‖∑ r : Fin 3, spinHalfSite hu' r * spinHalfSite hv' r‖
        ≤ ∑ r : Fin 3, ‖spinHalfSite hu' r * spinHalfSite hv' r‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin 3, ‖spinHalfSite hu' r‖ * ‖spinHalfSite hv' r‖ :=
          Finset.sum_le_sum fun r _ ↦ norm_mul_le _ _
      _ = ∑ _r : Fin 3, ((1 / 2 : ℝ) * (1 / 2 : ℝ)) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [l2_opNorm_spinHalfSite, l2_opNorm_spinHalfSite]
      _ = 3 / 4 := by simp; norm_num
  have hpair_bound : ∀ u v : Site D, u ∈ Λ → v ∈ Λ → manhattanDist u v = manhattanDist i j →
      ‖((a u v / (manhattanDist u v : ℝ) ^ α : ℝ) : ℂ)‖ * (3 / 4 : ℝ) ≤
        (3 / 4 : ℝ) * max c 0 / (manhattanDist i j : ℝ) ^ α := by
    intro u v hu hv huv
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), huv]
    have hauv : |a u v| ≤ max c 0 := (hc u hu v hv).trans (le_max_left c 0)
    have hdiv : |a u v| / (manhattanDist i j : ℝ) ^ α ≤
        max c 0 / (manhattanDist i j : ℝ) ^ α :=
      div_le_div_of_nonneg_right hauv (Real.rpow_nonneg hd_pos.le α)
    calc (|a u v| / (manhattanDist i j : ℝ) ^ α) * (3 / 4 : ℝ)
        ≤ (max c 0 / (manhattanDist i j : ℝ) ^ α) * (3 / 4 : ℝ) := by gcongr
      _ = (3 / 4 : ℝ) * max c 0 / (manhattanDist i j : ℝ) ^ α := by ring
  rcases siteLT_total_of_ne hij with hlt | hlt
  · rw [heisenbergInteraction_apply_pair a α hi hj hlt, norm_smul]
    calc ‖((a i j / (manhattanDist i j : ℝ) ^ α : ℝ) : ℂ)‖ *
          ‖∑ r : Fin 3, spinHalfSite _ r * spinHalfSite _ r‖
        ≤ ‖((a i j / (manhattanDist i j : ℝ) ^ α : ℝ) : ℂ)‖ * (3 / 4 : ℝ) := by
          gcongr
          exact hsum_spin (Finset.mem_insert_self i {j})
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      _ ≤ _ := hpair_bound i j hi hj rfl
  · rw [Finset.pair_comm i j, heisenbergInteraction_apply_pair a α hj hi hlt, norm_smul]
    calc ‖((a j i / (manhattanDist j i : ℝ) ^ α : ℝ) : ℂ)‖ *
          ‖∑ r : Fin 3, spinHalfSite _ r * spinHalfSite _ r‖
        ≤ ‖((a j i / (manhattanDist j i : ℝ) ^ α : ℝ) : ℂ)‖ * (3 / 4 : ℝ) := by
          gcongr
          exact hsum_spin (Finset.mem_insert_self j {i})
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self i))
      _ ≤ _ := hpair_bound j i hj hi (manhattanDist_comm j i)

private lemma norm_heisenbergInteraction_pair_le {D : ℕ} {Λ : Finset (Site D)}
    {a : Site D → Site D → ℝ} {c α : ℝ} (hc : ∀ i ∈ Λ, ∀ j ∈ Λ, |a i j| ≤ c)
    (hα : 0 ≤ α) {i j : Site D} (hi : i ∈ Λ) (hj : j ∈ Λ) (hij : i ≠ j) :
    ‖heisenbergInteraction Λ a α {i, j}‖ ≤
      (3 / 4 : ℝ) * max c 0 * 2 ^ α / (1 + (manhattanDist i j : ℝ)) ^ α := by
  have h1d : (1 : ℝ) ≤ manhattanDist i j := by
    exact_mod_cast (manhattanDist_pos_iff i j).mpr hij
  have hd_pos : (0 : ℝ) < manhattanDist i j := by linarith
  have h2d : 1 + (manhattanDist i j : ℝ) ≤ 2 * (manhattanDist i j : ℝ) := by linarith
  have hrpow : (1 + (manhattanDist i j : ℝ)) ^ α ≤ (2 * (manhattanDist i j : ℝ)) ^ α :=
    Real.rpow_le_rpow (by positivity) h2d hα
  rw [Real.mul_rpow (by norm_num) hd_pos.le] at hrpow
  refine (norm_heisenbergInteraction_pair_offDiag_le hc hi hj hij).trans ?_
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hd_pos α) (by positivity)]
  calc (3 / 4 : ℝ) * max c 0 * (1 + (manhattanDist i j : ℝ)) ^ α
      ≤ (3 / 4 : ℝ) * max c 0 * (2 ^ α * (manhattanDist i j : ℝ) ^ α) := by gcongr
    _ = (3 / 4 : ℝ) * max c 0 * 2 ^ α * (manhattanDist i j : ℝ) ^ α := by ring

/-- Long-range Heisenberg interactions satisfy `HasPowerLawDecay` whenever `|a i j| ≤ c` on `Λ`
and `α > D`. -/
theorem hasPowerLawDecay_heisenbergInteraction {D : ℕ} (Λ : Finset (Site D))
    {a : Site D → Site D → ℝ} {c α : ℝ} (hc : ∀ i ∈ Λ, ∀ j ∈ Λ, |a i j| ≤ c)
    (hα : (D : ℝ) < α) :
    HasPowerLawDecay (heisenbergInteraction Λ a α) Λ
      ((3 / 4 : ℝ) * max c 0 * 2 ^ α * latticeOneAddInvPowSum D α) α := by
  have hα_nn : 0 ≤ α := (Nat.cast_nonneg D).trans hα.le
  have hu_ge : 1 ≤ latticeOneAddInvPowSum D α := one_le_latticeOneAddInvPowSum hα
  rw [hasPowerLawDecay_def]
  intro i hi j hj
  rw [pairCoupling_def]
  by_cases hij : i = j
  · subst hij
    rw [← Finset.sum_subset (s₁ := (Λ.erase i).image fun j' ↦ ({i, j'} : Finset (Site D)))
      (s₂ := Λ.powerset.filter fun Z ↦ i ∈ Z ∧ i ∈ Z)]
    · rw [Finset.sum_image]
      · simp only [manhattanDist_self, Nat.cast_zero, add_zero, Real.one_rpow, div_one]
        calc ∑ j' ∈ Λ.erase i, ‖heisenbergInteraction Λ a α {i, j'}‖
            ≤ ∑ j' ∈ Λ.erase i,
                (3 / 4 : ℝ) * max c 0 * 2 ^ α / (1 + (manhattanDist i j' : ℝ)) ^ α := by
              refine Finset.sum_le_sum fun j' hj' ↦ ?_
              have hj'm := Finset.mem_erase.mp hj'
              exact norm_heisenbergInteraction_pair_le hc hα_nn hi hj'm.2 hj'm.1.symm
          _ ≤ ∑ j' ∈ Λ,
                (3 / 4 : ℝ) * max c 0 * 2 ^ α / (1 + (manhattanDist i j' : ℝ)) ^ α :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Λ) fun _ _ _ ↦ by
                positivity
          _ = (3 / 4 : ℝ) * max c 0 * 2 ^ α * siteInteractionSum Λ α i := by
              rw [siteInteractionSum_def, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j' _ ↦ ?_
              rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
          _ ≤ (3 / 4 : ℝ) * max c 0 * 2 ^ α * latticeOneAddInvPowSum D α := by
              have hle := (siteInteractionSum_le_maxSiteDecaySum α hi).trans
                (maxSiteDecaySum_le_latticeOneAddInvPowSum Λ hα)
              gcongr
      · intro x hx y hy hxy
        dsimp only at hxy
        have hx' := Finset.mem_erase.mp hx
        have hy' := Finset.mem_erase.mp hy
        have hmx : y ∈ ({i, x} : Finset (Site D)) := hxy ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self y)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmx
        exact (hmx.resolve_left hy'.1).symm
    · intro Z hZ
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hZ
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨hi, by simpa using (Finset.mem_erase.mp hj').2⟩),
        Finset.mem_insert_self i {j'}, Finset.mem_insert_self i {j'}⟩
    · intro Z hZ hZnot
      have hZcard : Z.card ≠ 2 := by
        intro hc2
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
        have hZmem := Finset.mem_filter.mp hZ
        have hsub := Finset.mem_powerset.mp hZmem.1
        have hiZ : i = x ∨ i = y := by simpa using hZmem.2.1
        rcases hiZ with rfl | rfl
        · exact hZnot (Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hxy.symm,
            hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩, rfl⟩)
        · exact hZnot (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxy,
            hsub (Finset.mem_insert_self x {i})⟩, Finset.pair_comm i x⟩)
      have h0 : heisenbergInteraction Λ a α Z = 0 := by
        classical
        dsimp only [heisenbergInteraction]
        rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right fun h ↦ hZcard h.2]
      rw [h0, norm_zero]
  · have hpair_mem : ({i, j} : Finset (Site D)) ∈ Λ.powerset.filter fun Z ↦ i ∈ Z ∧ j ∈ Z :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
        ⟨hi, by simpa using hj⟩), Finset.mem_insert_self i {j},
        Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
    rw [Finset.sum_eq_single ({i, j} : Finset (Site D))]
    · calc ‖heisenbergInteraction Λ a α {i, j}‖
          ≤ (3 / 4 : ℝ) * max c 0 * 2 ^ α / (1 + (manhattanDist i j : ℝ)) ^ α :=
            norm_heisenbergInteraction_pair_le hc hα_nn hi hj hij
        _ ≤ ((3 / 4 : ℝ) * max c 0 * 2 ^ α * latticeOneAddInvPowSum D α) /
              (1 + (manhattanDist i j : ℝ)) ^ α := by
            have h1 : (3 / 4 : ℝ) * max c 0 * 2 ^ α ≤
                (3 / 4 : ℝ) * max c 0 * 2 ^ α * latticeOneAddInvPowSum D α :=
              le_mul_of_one_le_right (by positivity) hu_ge
            gcongr
    · intro Z hZ hZne
      have hZcard : Z.card ≠ 2 := by
        intro hc2
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
        have hZmem := (Finset.mem_filter.mp hZ).2
        have hiZ : i = x ∨ i = y := by simpa using hZmem.1
        have hjZ : j = x ∨ j = y := by simpa using hZmem.2
        rcases hiZ with rfl | rfl <;> rcases hjZ with rfl | rfl
        · exact hij rfl
        · exact hZne rfl
        · exact hZne (Finset.pair_comm j i)
        · exact hij rfl
      have h0 : heisenbergInteraction Λ a α Z = 0 := by
        classical
        dsimp only [heisenbergInteraction]
        rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right fun h ↦ hZcard h.2]
      rw [h0, norm_zero]
    · intro h; exact absurd hpair_mem h

/-- Off-diagonal power-law decay for long-range Heisenberg interactions with `Λ`-independent
constant `(3 / 4) * max c 0` for any `α : ℝ` (including the nonextensive regime
`(D + 1) / 2 < α ≤ D` of Theorem 1). -/
theorem hasOffDiagPowerLawDecay_heisenbergInteraction {D : ℕ} (Λ : Finset (Site D))
    {a : Site D → Site D → ℝ} {c : ℝ} (hc : ∀ i ∈ Λ, ∀ j ∈ Λ, |a i j| ≤ c) (α : ℝ) :
    HasOffDiagPowerLawDecay (heisenbergInteraction Λ a α) Λ ((3 / 4 : ℝ) * max c 0) α := by
  rw [hasOffDiagPowerLawDecay_def]
  intro i hi j hj hij
  rw [pairCoupling_def]
  have hpair_mem : ({i, j} : Finset (Site D)) ∈ Λ.powerset.filter fun Z ↦ i ∈ Z ∧ j ∈ Z :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr
      ⟨hi, by simpa using hj⟩), Finset.mem_insert_self i {j},
      Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩
  rw [Finset.sum_eq_single ({i, j} : Finset (Site D))]
  · exact norm_heisenbergInteraction_pair_offDiag_le hc hi hj hij
  · intro Z hZ hZne
    have hZcard : Z.card ≠ 2 := by
      intro hc2
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc2
      have hZmem := (Finset.mem_filter.mp hZ).2
      have hiZ : i = x ∨ i = y := by simpa using hZmem.1
      have hjZ : j = x ∨ j = y := by simpa using hZmem.2
      rcases hiZ with rfl | rfl <;> rcases hjZ with rfl | rfl
      · exact hij rfl
      · exact hZne rfl
      · exact hZne (Finset.pair_comm j i)
      · exact hij rfl
    have h0 : heisenbergInteraction Λ a α Z = 0 := by
      classical
      dsimp only [heisenbergInteraction]
      rw [TauCeti.QuantumSpin.Interaction.coe_mk, ite_eq_right fun h ↦ hZcard h.2]
    rw [h0, norm_zero]
  · intro h; exact absurd hpair_mem h

private lemma spinHalf_dot_entry (xu xv yu yv : Fin 2) :
    (∑ r : Fin 3, spinHalfOp r xu yu * spinHalfOp r xv yv) =
      if xu = 0 ∧ xv = 0 ∧ yu = 0 ∧ yv = 0 then (1 / 4 : ℂ)
      else if xu = 1 ∧ xv = 1 ∧ yu = 1 ∧ yv = 1 then 1 / 4
      else if xu = 0 ∧ xv = 1 ∧ yu = 0 ∧ yv = 1 then -1 / 4
      else if xu = 1 ∧ xv = 0 ∧ yu = 1 ∧ yv = 0 then -1 / 4
      else if xu = 0 ∧ xv = 1 ∧ yu = 1 ∧ yv = 0 then 1 / 2
      else if xu = 1 ∧ xv = 0 ∧ yu = 0 ∧ yv = 1 then 1 / 2
      else 0 := by
  fin_cases xu <;> fin_cases xv <;> fin_cases yu <;> fin_cases yv <;>
    simp [Fin.sum_univ_three, spinHalfOp_def, TauCeti.pauli_apply, Pi.single_apply,
      div_eq_inv_mul]
  all_goals ring_nf
  all_goals (simp only [Complex.I_sq]; norm_num)

private lemma spinHalfSite_pair_mul_apply {u v : Site 1} (huv : u ≠ v)
    (hu : u ∈ ({u, v} : Finset (Site 1))) (hv : v ∈ ({u, v} : Finset (Site 1)))
    (r : Fin 3) (x y : ({u, v} : Finset (Site 1)) → Fin 2) :
    (spinHalfSite hu r * spinHalfSite hv r) x y =
      spinHalfOp r (x ⟨u, hu⟩) (y ⟨u, hu⟩) * spinHalfOp r (x ⟨v, hv⟩) (y ⟨v, hv⟩) := by
  rw [Matrix.mul_apply]
  let z₀ : ({u, v} : Finset (Site 1)) → Fin 2 :=
    fun w ↦ if w.1 = u then y ⟨u, hu⟩ else x ⟨v, hv⟩
  rw [Finset.sum_eq_single z₀]
  · have h1 : ∀ w : ({u, v} : Finset (Site 1)), (w : Site 1) ∉ ({u} : Finset (Site 1)) →
        x w = z₀ w := fun w hw ↦ by
      have hwv : w.1 = v := by
        have hw' := w.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw' hw
        exact hw'.resolve_left hw
      have hw_eq : w = ⟨v, hv⟩ := Subtype.ext hwv
      simp [z₀, huv.symm, hw_eq]
    have h2 : ∀ w : ({u, v} : Finset (Site 1)), (w : Site 1) ∉ ({v} : Finset (Site 1)) →
        z₀ w = y w := fun w hw ↦ by
      have hwu : w.1 = u := by
        have hw' := w.2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw' hw
        exact hw'.resolve_right hw
      have hw_eq : w = ⟨u, hu⟩ := Subtype.ext hwu
      simp [z₀, hw_eq]
    rw [spinHalfSite_def, spinHalfSite_def, TauCeti.QuantumSpin.inclusion_apply,
      TauCeti.QuantumSpin.inclusion_apply, ite_eq_left h1, ite_eq_left h2]
    change (spinHalfOp r (x ⟨u, hu⟩) (z₀ ⟨u, hu⟩)) *
      (spinHalfOp r (z₀ ⟨v, hv⟩) (y ⟨v, hv⟩)) = _
    simp [z₀, huv.symm]
  · intro z _ hz
    by_contra hne
    have hl := left_ne_zero_of_mul hne
    have hr := right_ne_zero_of_mul hne
    rw [spinHalfSite_def, TauCeti.QuantumSpin.inclusion_apply] at hl hr
    have h1 : ∀ w : ({u, v} : Finset (Site 1)), (w : Site 1) ∉ ({u} : Finset (Site 1)) →
        x w = z w := by
      by_contra h
      rw [ite_eq_right h] at hl
      exact hl rfl
    have h2 : ∀ w : ({u, v} : Finset (Site 1)), (w : Site 1) ∉ ({v} : Finset (Site 1)) →
        z w = y w := by
      by_contra h
      rw [ite_eq_right h] at hr
      exact hr rfl
    apply hz; ext ⟨w, hw⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hwu | hwv
    · have heq1 : (⟨w, hw⟩ : ({u, v} : Finset (Site 1))) = ⟨u, hu⟩ := Subtype.ext hwu
      have hzw := (h2 ⟨u, hu⟩ (by simp [huv])).symm
      rw [heq1, ← hzw]
      simp [z₀]
    · have heq1 : (⟨w, hw⟩ : ({u, v} : Finset (Site 1))) = ⟨v, hv⟩ := Subtype.ext hwv
      have hzw := (h1 ⟨v, hv⟩ (by simp [huv.symm])).symm
      rw [heq1, hzw]
      simp [z₀, huv.symm]
  · intro h; exact absurd (Finset.mem_univ z₀) h

/-- **Joint non-vacuity witness**: a non-commuting $D = 1$, $N = 3$ spin-1/2 long-range
Heisenberg lattice box (`A = {0, 1}`, `B = {2}`, `α = 2`) satisfying ALL hypotheses of
`thermalAreaLaw_twoLocal`, `clustering_highTemp`, and `unconditionalThermalAreaLaw` jointly, with
nonempty boundary `∂A` and non-commuting local terms `[h_{0,1}, h_{1,2}] ≠ 0`. -/
theorem exists_joint_nonvacuity_witness :
    ∃ (Λ A B : Finset (Site 1)) (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
      (Φ : TauCeti.QuantumSpin.Interaction ℂ (Site 1) (Fin 2)) (g α β C : ℝ),
      IsLatticeBox Λ ∧ (boundary Λ A).Nonempty ∧
      IsKLocal Φ 2 ∧ HasPowerLawDecay Φ Λ g α ∧
      0 ≤ g ∧ ((1 : ℝ) + 1) / 2 < α ∧ (1 : ℝ) < α ∧ 0 < β ∧ 0 ≤ C ∧
      β ≤ 1 / (8 * latticeOneAddInvPowSum 1 α * g * 2) ∧
      β ≤ 1 / (8 * maxSiteDecaySum Λ α * g * 2) ∧
      (∃ (Z₁ Z₂ : Finset (Site 1)) (h₁ : Z₁ ⊆ Λ) (h₂ : Z₂ ⊆ Λ),
        TauCeti.QuantumSpin.inclusion h₁ (Φ Z₁) * TauCeti.QuantumSpin.inclusion h₂ (Φ Z₂) ≠
          TauCeti.QuantumSpin.inclusion h₂ (Φ Z₂) * TauCeti.QuantumSpin.inclusion h₁ (Φ Z₁)) ∧
      bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤
        β * ((Fintype.card (Fin 2) : ℝ) ^ 2 * g * C * latticeInvPowSum 1 (2 * α - 1)) *
          ((boundary Λ A).card : ℝ) ∧
      (∀ {X Y : Finset (Site 1)} (hX : X ⊆ Λ) (hY : Y ⊆ Λ), Disjoint X Y →
        ∀ (OX : Matrix (X → Fin 2) (X → Fin 2) ℂ) (OY : Matrix (Y → Fin 2) (Y → Fin 2) ℂ),
          ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
              (inclusion hX OX) (inclusion hY OY)‖ ≤
            clusteringConst α * ‖OX‖ * ‖OY‖ *
              ((X.card : ℝ) * (Y.card : ℝ) * Real.exp ((X.card + Y.card : ℝ) / 2) /
                (setDist X Y : ℝ) ^ α)) ∧
      bipartiteMutualInfo hAB hUnion (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹) ≤
        β * ((Fintype.card (Fin 2) : ℝ) ^ (2 * 2) * g *
            (clusteringConst α * (2 : ℝ) ^ 2 * Real.exp 2) *
            latticeInvPowSum 1 (2 * α - 1)) *
          ((boundary Λ A).card : ℝ) := by
  let s₀ : Site 1 := fun _ ↦ 0
  let s₁ : Site 1 := fun _ ↦ 1
  let s₂ : Site 1 := fun _ ↦ 2
  let Λ : Finset (Site 1) := latticeBox s₀ s₂
  let A : Finset (Site 1) := {s₀, s₁}
  let B : Finset (Site 1) := {s₂}
  have hs01 : s₀ ≠ s₁ := fun h ↦ by have := congrFun h 0; norm_num [s₀, s₁] at this
  have hs02 : s₀ ≠ s₂ := fun h ↦ by have := congrFun h 0; norm_num [s₀, s₂] at this
  have hs12 : s₁ ≠ s₂ := fun h ↦ by have := congrFun h 0; norm_num [s₁, s₂] at this
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_right]
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    simp [A, hs02.symm, hs12.symm]
  have hUnion : A ∪ B = Λ := by
    ext x
    simp only [A, B, Λ, mem_latticeBox, Fin.forall_fin_one, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, s₀, s₁, s₂]
    constructor
    · rintro ((rfl | rfl) | rfl) <;> simp
    · intro ⟨hlo, hhi⟩
      have hx_cases : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by omega
      rcases hx_cases with h | h | h
      · left; left; ext k; fin_cases k; exact h
      · left; right; ext k; fin_cases k; exact h
      · right; ext k; fin_cases k; exact h
  have hBox : IsLatticeBox Λ := isLatticeBox_latticeBox s₀ s₂
  have hs0Λ : s₀ ∈ Λ := hUnion ▸ Finset.mem_union_left B (Finset.mem_insert_self s₀ {s₁})
  have hs1Λ : s₁ ∈ Λ :=
    hUnion ▸ Finset.mem_union_left B (Finset.mem_insert_of_mem (Finset.mem_singleton_self s₁))
  have hs2Λ : s₂ ∈ Λ := hUnion ▸ Finset.mem_union_right A (Finset.mem_singleton_self s₂)
  have hBdry : (boundary Λ A).Nonempty := ⟨s₁, mem_boundary.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self s₁), s₂,
      Finset.mem_sdiff.mpr ⟨hs2Λ, Finset.disjoint_right.mp hAB (Finset.mem_singleton_self s₂)⟩,
      by simp [manhattanDist_def, s₁, s₂]⟩⟩
  let α : ℝ := 2
  let Φ := heisenbergInteraction Λ (fun _ _ ↦ 1) α
  let g : ℝ := (3 / 4 : ℝ) * max 1 0 * 2 ^ α * latticeOneAddInvPowSum 1 α
  have hα1 : ((1 : ℕ) : ℝ) < α := by dsimp [α]; norm_num
  have hα1' : (1 : ℝ) < α := by dsimp [α]; norm_num
  have hα_bd : (((1 : ℕ) : ℝ) + 1) / 2 < α := by dsimp [α]; norm_num
  have hα_bd' : ((1 : ℝ) + 1) / 2 < α := by dsimp [α]; norm_num
  have hk2 : IsKLocal Φ 2 := isKLocal_heisenbergInteraction Λ _ α
  have hDecay : HasPowerLawDecay Φ Λ g α :=
    hasPowerLawDecay_heisenbergInteraction Λ (fun _ _ _ _ ↦ by norm_num) hα1
  have hu_ge : 1 ≤ latticeOneAddInvPowSum 1 α := one_le_latticeOneAddInvPowSum hα1
  have hg_pos : 0 < g := by dsimp [g]; positivity
  let β : ℝ := 1 / (8 * latticeOneAddInvPowSum 1 α * g * 2)
  have hβ_pos : 0 < β := by positivity
  have hβ_max : β ≤ 1 / (8 * maxSiteDecaySum Λ α * g * 2) := by
    have hΛne : Λ.Nonempty := ⟨s₀, hs0Λ⟩
    have hu_pos : 0 < maxSiteDecaySum Λ α := zero_lt_one.trans_le (one_le_maxSiteDecaySum α hΛne)
    have hmax := maxSiteDecaySum_le_latticeOneAddInvPowSum Λ hα1
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  let C : ℝ := clusteringConst α * 4 * Real.exp 2
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (clusteringConst_nonneg α) (by norm_num))
    (Real.exp_pos 2).le
  have hCluster1 : ∀ ⦃i j : Site 1⦄ (hi : i ∈ Λ) (hj : j ∈ Λ), i ≠ j →
      ∀ (Oi : Matrix (({i} : Finset (Site 1)) → Fin 2)
          (({i} : Finset (Site 1)) → Fin 2) ℂ)
        (Oj : Matrix (({j} : Finset (Site 1)) → Fin 2)
          (({j} : Finset (Site 1)) → Fin 2) ℂ),
        ‖corFun Λ (Matrix.gibbsDensity (Φ.localHamiltonian Λ) β⁻¹)
            (TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hi) Oi)
            (TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hj) Oj)‖ ≤
          C / (manhattanDist i j : ℝ) ^ α *
            ‖TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hi) Oi‖ *
            ‖TauCeti.QuantumSpin.inclusion (Finset.singleton_subset_iff.mpr hj) Oj‖ := by
    intro i j hi hj hij Oi Oj
    have hβ_max' : β ≤ 1 / (8 * maxSiteDecaySum Λ α * g * ((2 : ℕ) : ℝ)) := by
      simpa [Nat.cast_ofNat] using hβ_max
    have hcl := clustering_highTemp (Finset.singleton_subset_iff.mpr hi)
      (Finset.singleton_subset_iff.mpr hj) (Finset.disjoint_singleton.mpr hij)
      hk2 hg_pos.le hα1 hβ_pos.le hβ_max' hDecay Oi Oj
    rw [← l2_opNorm_inclusion_eq (Finset.singleton_subset_iff.mpr hi) Oi,
      ← l2_opNorm_inclusion_eq (Finset.singleton_subset_iff.mpr hj) Oj] at hcl
    simp only [Finset.card_singleton, Nat.cast_one, mul_one, one_mul, setDist_singleton] at hcl
    have hexp : Real.exp ((1 + 1 : ℝ) / 2) ≤ 4 * Real.exp 2 := by
      have : Real.exp ((1 + 1 : ℝ) / 2) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      linarith [Real.exp_pos 2]
    have hCnn := clusteringConst_nonneg α
    refine hcl.trans ?_
    have hd_nn : 0 ≤ (manhattanDist i j : ℝ) ^ α := by positivity
    calc clusteringConst α * ‖inclusion _ Oi‖ * ‖inclusion _ Oj‖ *
          (Real.exp (((1 : ℝ) + 1) / (2 : ℕ)) / (manhattanDist i j : ℝ) ^ α)
        ≤ clusteringConst α * ‖inclusion _ Oi‖ * ‖inclusion _ Oj‖ *
            (4 * Real.exp 2 / (manhattanDist i j : ℝ) ^ α) := by
          gcongr
          simpa [Nat.cast_ofNat] using hexp
      _ = C / (manhattanDist i j : ℝ) ^ α * ‖inclusion _ Oi‖ * ‖inclusion _ Oj‖ := by
          dsimp [C]; ring
  have hNonComm : ∃ (Z₁ Z₂ : Finset (Site 1)) (h₁ : Z₁ ⊆ Λ) (h₂ : Z₂ ⊆ Λ),
      TauCeti.QuantumSpin.inclusion h₁ (Φ Z₁) * TauCeti.QuantumSpin.inclusion h₂ (Φ Z₂) ≠
        TauCeti.QuantumSpin.inclusion h₂ (Φ Z₂) * TauCeti.QuantumSpin.inclusion h₁ (Φ Z₁) := by
    let Z₁ : Finset (Site 1) := {s₀, s₁}
    let Z₂ : Finset (Site 1) := {s₁, s₂}
    have hZ₁Λ : Z₁ ⊆ Λ := Finset.insert_subset_iff.mpr ⟨hs0Λ, by simpa using hs1Λ⟩
    have hZ₂Λ : Z₂ ⊆ Λ := Finset.insert_subset_iff.mpr ⟨hs1Λ, by simpa using hs2Λ⟩
    have hlt01 : siteLT s₀ s₁ := ⟨0, fun s hs ↦ by omega, by simp [s₀, s₁]⟩
    have hlt12 : siteLT s₁ s₂ := ⟨0, fun s hs ↦ by omega, by simp [s₁, s₂]⟩
    have hd01 : manhattanDist s₀ s₁ = 1 := by simp [manhattanDist_def, s₀, s₁]
    have hd12 : manhattanDist s₁ s₂ = 1 := by simp [manhattanDist_def, s₁, s₂]
    refine ⟨Z₁, Z₂, hZ₁Λ, hZ₂Λ, fun heq ↦ ?_⟩
    let σ : Λ → Fin 2 := fun x ↦ if x.1 = s₀ then 1 else 0
    let τ : Λ → Fin 2 := fun x ↦ if x.1 = s₂ then 1 else 0
    let μ₀ : Λ → Fin 2 := fun x ↦ if x.1 = s₁ then 1 else 0
    have hinc_pair (u v : Site 1) (hu : u ∈ Λ) (hv : v ∈ Λ) (hlt : siteLT u v)
        (hd : manhattanDist u v = 1) (a b : Λ → Fin 2) :
        (TauCeti.QuantumSpin.inclusion (Finset.insert_subset_iff.mpr ⟨hu, by simpa using hv⟩)
            (Φ {u, v})) a b =
          if ∀ w : Λ, w.1 ≠ u → w.1 ≠ v → a w = b w then
            if a ⟨u, hu⟩ = 0 ∧ a ⟨v, hv⟩ = 0 ∧ b ⟨u, hu⟩ = 0 ∧ b ⟨v, hv⟩ = 0 then (1 / 4 : ℂ)
            else if a ⟨u, hu⟩ = 1 ∧ a ⟨v, hv⟩ = 1 ∧ b ⟨u, hu⟩ = 1 ∧ b ⟨v, hv⟩ = 1 then 1 / 4
            else if a ⟨u, hu⟩ = 0 ∧ a ⟨v, hv⟩ = 1 ∧ b ⟨u, hu⟩ = 0 ∧ b ⟨v, hv⟩ = 1 then -1 / 4
            else if a ⟨u, hu⟩ = 1 ∧ a ⟨v, hv⟩ = 0 ∧ b ⟨u, hu⟩ = 1 ∧ b ⟨v, hv⟩ = 0 then -1 / 4
            else if a ⟨u, hu⟩ = 0 ∧ a ⟨v, hv⟩ = 1 ∧ b ⟨u, hu⟩ = 1 ∧ b ⟨v, hv⟩ = 0 then 1 / 2
            else if a ⟨u, hu⟩ = 1 ∧ a ⟨v, hv⟩ = 0 ∧ b ⟨u, hu⟩ = 0 ∧ b ⟨v, hv⟩ = 1 then 1 / 2
            else 0
          else 0 := by
      have huv : u ≠ v := fun h ↦ siteLT_irrefl u (h ▸ hlt)
      dsimp only [Φ]
      rw [heisenbergInteraction_apply_pair _ _ hu hv hlt, hd]
      simp only [Nat.cast_one, Real.one_rpow, div_one, Complex.ofReal_one, one_smul]
      rw [TauCeti.QuantumSpin.inclusion_apply]
      by_cases hagree : ∀ i : Λ, (i : Site 1) ∉ ({u, v} : Finset (Site 1)) → a i = b i
      · have hagree' : ∀ w : Λ, w.1 ≠ u → w.1 ≠ v → a w = b w :=
          fun w hw1 hw2 ↦ hagree w (by simp [hw1, hw2])
        rw [ite_eq_left hagree, ite_eq_left hagree', Matrix.sum_apply]
        have huvΛ : ({u, v} : Finset (Site 1)) ⊆ Λ :=
          Finset.insert_subset_iff.mpr ⟨hu, by simpa using hv⟩
        have hterm (r : Fin 3) :=
          spinHalfSite_pair_mul_apply huv (Finset.mem_insert_self u {v})
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) r
            (Finset.restrict₂ (π := fun _ ↦ Fin 2) huvΛ a)
            (Finset.restrict₂ (π := fun _ ↦ Fin 2) huvΛ b)
        simp_rw [hterm]
        exact spinHalf_dot_entry (a ⟨u, hu⟩) (a ⟨v, hv⟩) (b ⟨u, hu⟩) (b ⟨v, hv⟩)
      · have hnot : ¬ ∀ w : Λ, w.1 ≠ u → w.1 ≠ v → a w = b w := by
          intro h; apply hagree; intro w hw
          exact h w (fun h1 ↦ hw (Finset.mem_insert.mpr (Or.inl h1)))
            (fun h2 ↦ hw (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h2))))
        rw [ite_eq_right hagree, ite_eq_right hnot]
    let h₁ := TauCeti.QuantumSpin.inclusion hZ₁Λ (Φ Z₁)
    let h₂ := TauCeti.QuantumSpin.inclusion hZ₂Λ (Φ Z₂)
    have h₁₂_val : (h₁ * h₂) σ τ = (1 / 4 : ℂ) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single μ₀]
      · have h1m : h₁ σ μ₀ = 1 / 2 := by
          dsimp [h₁, Z₁]
          rw [hinc_pair s₀ s₁ hs0Λ hs1Λ hlt01 hd01 σ μ₀,
            ite_eq_left (fun w hw0 hw1 ↦ by simp [σ, μ₀, hw0, hw1])]
          simp [σ, μ₀, hs01, hs01.symm]
        have h2m : h₂ μ₀ τ = 1 / 2 := by
          dsimp [h₂, Z₂]
          rw [hinc_pair s₁ s₂ hs1Λ hs2Λ hlt12 hd12 μ₀ τ,
            ite_eq_left (fun w hw1 hw2 ↦ by simp [μ₀, τ, hw1, hw2])]
          simp [μ₀, τ, hs12, hs12.symm]
        rw [h1m, h2m]; norm_num
      · intro μ _ hμ
        by_contra hne
        have hl := left_ne_zero_of_mul hne
        have hr := right_ne_zero_of_mul hne
        dsimp [h₁, Z₁] at hl
        dsimp [h₂, Z₂] at hr
        rw [hinc_pair s₀ s₁ hs0Λ hs1Λ hlt01 hd01 σ μ] at hl
        rw [hinc_pair s₁ s₂ hs1Λ hs2Λ hlt12 hd12 μ τ] at hr
        have hag1 : ∀ w : Λ, w.1 ≠ s₀ → w.1 ≠ s₁ → σ w = μ w := by
          by_contra h
          rw [ite_eq_right h] at hl
          exact hl rfl
        have hag2 : ∀ w : Λ, w.1 ≠ s₁ → w.1 ≠ s₂ → μ w = τ w := by
          by_contra h
          rw [ite_eq_right h] at hr
          exact hr rfl
        rw [ite_eq_left hag1] at hl
        have hμ2 : μ ⟨s₂, hs2Λ⟩ = 0 := (hag1 ⟨s₂, hs2Λ⟩ hs02.symm hs12.symm).symm.trans
          (by simp [σ, hs02.symm])
        have hμ0 : μ ⟨s₀, hs0Λ⟩ = 0 := (hag2 ⟨s₀, hs0Λ⟩ hs01 hs02).trans (by simp [τ, hs02])
        have hμ1 : μ ⟨s₁, hs1Λ⟩ = 1 := by
          generalize hv : μ ⟨s₁, hs1Λ⟩ = v
          fin_cases v
          · simp [σ, hs01.symm, hμ0, hv] at hl
          · rfl
        apply hμ; ext ⟨w, hw⟩
        have hw' : w = s₀ ∨ w = s₁ ∨ w = s₂ := by
          rw [← hUnion] at hw
          simpa [A, B] using hw
        rcases hw' with rfl | rfl | rfl
        · simpa [μ₀, hs01] using hμ0
        · rw [show (⟨s₁, hw⟩ : Λ) = ⟨s₁, hs1Λ⟩ from rfl, hμ1]
          simp [μ₀]
        · simpa [μ₀, hs12.symm] using hμ2
      · intro h; exact absurd (Finset.mem_univ μ₀) h
    have h₂₁_val : (h₂ * h₁) σ τ = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      by_contra hne
      have hl := left_ne_zero_of_mul hne
      have hr := right_ne_zero_of_mul hne
      dsimp [h₂, Z₂] at hl
      dsimp [h₁, Z₁] at hr
      rw [hinc_pair s₁ s₂ hs1Λ hs2Λ hlt12 hd12 σ μ] at hl
      rw [hinc_pair s₀ s₁ hs0Λ hs1Λ hlt01 hd01 μ τ] at hr
      have hag2 : ∀ w : Λ, w.1 ≠ s₁ → w.1 ≠ s₂ → σ w = μ w := by
        by_contra h
        rw [ite_eq_right h] at hl
        exact hl rfl
      have hag1 : ∀ w : Λ, w.1 ≠ s₀ → w.1 ≠ s₁ → μ w = τ w := by
        by_contra h
        rw [ite_eq_right h] at hr
        exact hr rfl
      rw [ite_eq_left hag2] at hl
      have hμ2 : μ ⟨s₂, hs2Λ⟩ = 1 := (hag1 ⟨s₂, hs2Λ⟩ hs02.symm hs12.symm).trans (by simp [τ])
      generalize hv : μ ⟨s₁, hs1Λ⟩ = v
      fin_cases v <;> simp [σ, hs01.symm, hs02.symm, hμ2, hv] at hl
    have hentry := congrFun (congrFun heq σ) τ
    change (h₁ * h₂) σ τ = (h₂ * h₁) σ τ at hentry
    rw [h₁₂_val, h₂₁_val] at hentry
    norm_num at hentry
  have hβ_max_2 : β ≤ 1 / (8 * maxSiteDecaySum Λ α * g * ((2 : ℕ) : ℝ)) := by
    simpa [Nat.cast_ofNat] using hβ_max
  have hβ_u : β ≤ 1 / (8 * latticeOneAddInvPowSum 1 α * g * ((2 : ℕ) : ℝ)) := by
    rw [Nat.cast_ofNat]
  refine ⟨Λ, A, B, hAB, hUnion, Φ, g, α, β, C, hBox, hBdry, hk2, hDecay, hg_pos.le,
    hα_bd', hα1', hβ_pos, hC_nn, by dsimp [β]; exact le_rfl, hβ_max, hNonComm,
    thermalAreaLaw_twoLocal hBox hAB hUnion hk2 hg_pos.le hα_bd hβ_pos hC_nn hDecay hCluster1,
    fun {X Y} hX hY hXY OX OY ↦ ?_, ?_⟩
  · simpa [Nat.cast_ofNat] using clustering_highTemp hX hY hXY hk2 hg_pos.le hα1 hβ_pos.le
      hβ_max_2 hDecay OX OY
  · simpa [Nat.cast_ofNat] using
      unconditionalThermalAreaLaw hBox hAB hUnion hk2 hg_pos.le hα1 hβ_pos hβ_u hDecay

end Papers.arxiv_2404_04172

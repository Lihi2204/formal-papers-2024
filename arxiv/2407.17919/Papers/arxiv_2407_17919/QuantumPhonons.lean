module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Bonetto, "Bounds and Phase
   Transitions for Phonons in Complex Network Structures", arXiv:2407.17919 (v1),
   https://arxiv.org/abs/2407.17919. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17919.LaplacianGraph
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Basic.Complex.Basic
import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Quantization, Decoupling, Diagonalization, and Conserved Modes for Network Phonons

This module formalizes Section 2 and Corollary 3 of Appendix B of Riccardo Bonetto, *Bounds and
Phase Transitions for Phonons in Complex
Network Structures* (`arXiv:2407.17919v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_17919.ringComm`, `IsCanonicalCCR`, `weylPosition`, `weylMomentum`,
  `isCanonicalCCR_weylAlgebra`, `nontrivial_weylAlgebra`: commutator `[x, y] = x * y - y * x`
  and canonical commutation relations `[q_i, p_j] = i δ_{ij}`, `[q_i, q_j] = [p_i, p_j] = 0` in an
  associative unital `ℂ`-algebra, with a nontrivial realization inside `WeylAlgebra ℂ (Fin n)`.
- `Papers.arxiv_2407_17919.phononHamiltonian`, `edgePotentialTerm`,
  `phononHamiltonian_eq_sum_edgeFinset`, `phononHamiltonian_eq_laplacian`: harmonic network phonon
  Hamiltonian `H = (1/2) (∑ p_i² + ∑_{{i,j} ∈ E} (q_i - q_j)²)`, equivalence with the unordered
  `G.edgeFinset` sum, and its combinatorial Laplacian quadratic-form identity.
- `Papers.arxiv_2407_17919.orthTransformOp`, `orthTransformOp_add`, `orthTransformOp_smul`,
  `orthTransformOp_isCanonicalCCR`, `phononHamiltonian_decoupled`,
  `phononHamiltonian_decoupled_canonical`: `ℂ`-linear orthogonal canonical transformations
  `Q = Sᵀ q`, `P = Sᵀ p` preserving the CCR and decoupling `H` into normal modes.
- `Papers.arxiv_2407_17919.modeFrequency`, `totalMomentum`, `annihilationOp`, `creationOp`,
  `numberOp`, `phononHamiltonian_diagonalized_of_orth`, `phononHamiltonian_diagonalized`,
  `creation_annihilation_comm_of_orth`, `creation_annihilation_comm`, `totalMomentum_eq_sum`,
  `totalMomentum_commute_phononHamiltonian`, `phononHamiltonian_cm`: normal-mode frequencies
  `ω_i = √λ_i`, total center-of-mass momentum `P^tot = P_0` and its conservation, bosonic ladder
  operators `a_i, a_i†`, diagonalization of `H`, and center-of-mass specialization.
- `Papers.arxiv_2407_17919.modeObservable`, `modeObservable_commute`,
  `modeObservable_commute_phononHamiltonian`, `modeObservable_eq_original`,
  `isSelfAdjoint_orthTransformOp`, `star_annihilationOp`, `isSelfAdjoint_numberOp`,
  `isSelfAdjoint_phononHamiltonian`, `isSelfAdjoint_modeObservable`,
  `exists_hermitian_canonicalCCR`: commuting Hermitian conserved mode observables
  `H_i = P_i² + λ_i Q_i²`, star-adjoint relations, and nontrivial Hermitian CCR realization.

## Source correspondence

- Section 2, eq. (2): `ringComm`, `IsCanonicalCCR`, `weylPosition`, `weylMomentum`,
  `isCanonicalCCR_weylAlgebra`, `nontrivial_weylAlgebra`, `exists_hermitian_canonicalCCR`.
- Section 2, eqs. (1) & (138): `phononHamiltonian`, `edgePotentialTerm`,
  `phononHamiltonian_eq_sum_edgeFinset`, `phononHamiltonian_eq_laplacian`,
  `isSelfAdjoint_phononHamiltonian`.
- Section 2, Proposition 1 & Remark 2, eqs. (`\eqref{eq:can_tran}`)–(`\eqref{eq:ham_dec}`):
  `orthTransformOp`, `orthTransformOp_add`, `orthTransformOp_smul`,
  `orthTransformOp_isCanonicalCCR`, `isSelfAdjoint_orthTransformOp`,
  `phononHamiltonian_decoupled`, `phononHamiltonian_decoupled_canonical`.
- Section 2, Proposition 2, Corollary 3, Remark 4,
  eqs. (`\eqref{eq:p_and_a}`)–(`\eqref{eq:ham_cm}`): `modeFrequency`, `totalMomentum`,
  `annihilationOp`, `creationOp`, `star_annihilationOp`, `numberOp`, `isSelfAdjoint_numberOp`,
  `phononHamiltonian_diagonalized_of_orth`, `phononHamiltonian_diagonalized`,
  `creation_annihilation_comm_of_orth`, `creation_annihilation_comm`, `totalMomentum_eq_sum`,
  `totalMomentum_commute_phononHamiltonian`, `phononHamiltonian_cm`.
- Appendix B, Corollary 3: `modeObservable`, `isSelfAdjoint_modeObservable`,
  `modeObservable_commute`, `modeObservable_commute_phononHamiltonian`,
  `modeObservable_eq_original`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17919

open scoped Matrix

section CanonicalCommutationRelations

variable {𝒜 : Type*} [Ring 𝒜]

/-- Associative commutator `[x, y] = x * y - y * x` in a ring `𝒜`. -/
def ringComm (x y : 𝒜) : 𝒜 :=
  x * y - y * x

/-- Unfolding lemma for `ringComm`. -/
theorem ringComm_def (x y : 𝒜) : ringComm x y = x * y - y * x :=
  rfl

/-- Every element commutes with itself. -/
@[simp]
theorem ringComm_self (x : 𝒜) : ringComm x x = 0 :=
  sub_self (x * x)

/-- Antisymmetry of the ring commutator. -/
theorem ringComm_neg (x y : 𝒜) : ringComm y x = -ringComm x y := by
  simp [ringComm_def]

/-- Characterization of vanishing commutator in terms of equality of products. -/
theorem ringComm_eq_zero_iff (x y : 𝒜) : ringComm x y = 0 ↔ x * y = y * x :=
  sub_eq_zero

/-- Left additivity of `ringComm`. -/
theorem ringComm_add_left (x y z : 𝒜) :
    ringComm (x + y) z = ringComm x z + ringComm y z := by
  simp only [ringComm_def, add_mul, mul_add]
  abel

/-- Right additivity of `ringComm`. -/
theorem ringComm_add_right (x y z : 𝒜) :
    ringComm x (y + z) = ringComm x y + ringComm x z := by
  simp only [ringComm_def, add_mul, mul_add]
  abel

/-- Finite-sum left distributivity of `ringComm`. -/
theorem ringComm_sum_left {ι : Type*} (s : Finset ι) (f : ι → 𝒜) (y : 𝒜) :
    ringComm (∑ i ∈ s, f i) y = ∑ i ∈ s, ringComm (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ringComm_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ringComm_add_left, ih, Finset.sum_insert ha]

/-- Finite-sum right distributivity of `ringComm`. -/
theorem ringComm_sum_right {ι : Type*} (x : 𝒜) (s : Finset ι) (g : ι → 𝒜) :
    ringComm x (∑ j ∈ s, g j) = ∑ j ∈ s, ringComm x (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ringComm_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ringComm_add_right, ih, Finset.sum_insert ha]

variable [Algebra ℂ 𝒜]

/-- Left `ℂ`-linearity of `ringComm`. -/
theorem ringComm_smul_left (c : ℂ) (x y : 𝒜) :
    ringComm (c • x) y = c • ringComm x y := by
  simp only [ringComm_def, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- Right `ℂ`-linearity of `ringComm`. -/
theorem ringComm_smul_right (c : ℂ) (x y : 𝒜) :
    ringComm x (c • y) = c • ringComm x y := by
  simp only [ringComm_def, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- Canonical commutation relations `[q_i, p_j] = i δ_{ij}`, `[q_i, q_j] = 0`, `[p_i, p_j] = 0`
for `n` bosonic degrees of freedom in an associative unital `ℂ`-algebra `𝒜`. -/
def IsCanonicalCCR {n : ℕ} (q p : Fin n → 𝒜) : Prop :=
  (∀ i j : Fin n, ringComm (q i) (p j) = if i = j then Complex.I • (1 : 𝒜) else 0) ∧
    (∀ i j : Fin n, ringComm (q i) (q j) = 0) ∧
    (∀ i j : Fin n, ringComm (p i) (p j) = 0)

/-- Unfolding lemma for `IsCanonicalCCR`. -/
theorem isCanonicalCCR_def {n : ℕ} (q p : Fin n → 𝒜) :
    IsCanonicalCCR q p =
      ((∀ i j : Fin n, ringComm (q i) (p j) = if i = j then Complex.I • (1 : 𝒜) else 0) ∧
        (∀ i j : Fin n, ringComm (q i) (q j) = 0) ∧
        (∀ i j : Fin n, ringComm (p i) (p j) = 0)) :=
  rfl

/-- Characterization of `IsCanonicalCCR` by its three commutator families. -/
@[simp]
theorem isCanonicalCCR_iff {n : ℕ} (q p : Fin n → 𝒜) :
    IsCanonicalCCR q p ↔
      (∀ i j : Fin n, ringComm (q i) (p j) = if i = j then Complex.I • (1 : 𝒜) else 0) ∧
        (∀ i j : Fin n, ringComm (q i) (q j) = 0) ∧
        (∀ i j : Fin n, ringComm (p i) (p j) = 0) :=
  Iff.rfl

/-- Position-momentum canonical commutator `[q_i, p_j] = i δ_{ij}`. -/
theorem IsCanonicalCCR.q_comm_p {n : ℕ} {q p : Fin n → 𝒜} (h : IsCanonicalCCR q p)
    (i j : Fin n) :
    ringComm (q i) (p j) = if i = j then Complex.I • (1 : 𝒜) else 0 :=
  h.1 i j

/-- Position-position canonical commutator `[q_i, q_j] = 0`. -/
theorem IsCanonicalCCR.q_comm_q {n : ℕ} {q p : Fin n → 𝒜} (h : IsCanonicalCCR q p)
    (i j : Fin n) :
    ringComm (q i) (q j) = 0 :=
  h.2.1 i j

/-- Momentum-momentum canonical commutator `[p_i, p_j] = 0`. -/
theorem IsCanonicalCCR.p_comm_p {n : ℕ} {q p : Fin n → 𝒜} (h : IsCanonicalCCR q p)
    (i j : Fin n) :
    ringComm (p i) (p j) = 0 :=
  h.2.2 i j

/-- Canonical position operator `q_i = X_i` realized in the complex Weyl algebra
`WeylAlgebra ℂ (Fin n)`. -/
noncomputable def weylPosition (n : ℕ) (i : Fin n) : WeylAlgebra ℂ (Fin n) :=
  WeylAlgebra.X ℂ i

/-- Canonical momentum operator `p_i = -i D_i` realized in the complex Weyl algebra
`WeylAlgebra ℂ (Fin n)`. -/
noncomputable def weylMomentum (n : ℕ) (i : Fin n) : WeylAlgebra ℂ (Fin n) :=
  (-Complex.I) • WeylAlgebra.D ℂ i

/-- The Weyl algebra generators `weylPosition n` and `weylMomentum n` satisfy `IsCanonicalCCR`,
establishing non-vacuity of the canonical commutation relations for all `n : ℕ`. -/
theorem isCanonicalCCR_weylAlgebra (n : ℕ) :
    IsCanonicalCCR (weylPosition n) (weylMomentum n) := by
  have hW := WeylAlgebra.isWeylPair_X_D ℂ (Fin n)
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [weylPosition, weylMomentum, ringComm_smul_right, ringComm_def]
    rcases eq_or_ne i j with rfl | hij
    · have hself :
          WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i - WeylAlgebra.D ℂ i * WeylAlgebra.X ℂ i = -1 := by
        have hdx := hW.d_mul_x_self i
        calc
          WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i - WeylAlgebra.D ℂ i * WeylAlgebra.X ℂ i =
              WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i -
                (WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ i + 1) := by
              rw [hdx]
          _ = -1 := by abel
      rw [hself]
      simp [smul_neg, neg_smul]
    · have hne :
          WeylAlgebra.X ℂ i * WeylAlgebra.D ℂ j - WeylAlgebra.D ℂ j * WeylAlgebra.X ℂ i = 0 :=
        sub_eq_zero.mpr (hW.d_mul_x_of_ne hij.symm).symm
      rw [hne, smul_zero, ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
  · rw [weylPosition, weylPosition, ringComm_def]
    exact sub_eq_zero.mpr (hW.x_mul_x i j)
  · rw [weylMomentum, weylMomentum, ringComm_smul_left, ringComm_smul_right, ringComm_def]
    rw [sub_eq_zero.mpr (hW.d_mul_d i j), smul_zero, smul_zero]

/-- `WeylAlgebra ℂ (Fin n)` is a nontrivial algebra (`1 ≠ 0`) for every `n : ℕ`, confirming that
`isCanonicalCCR_weylAlgebra` realizes `IsCanonicalCCR` in a non-zero operator algebra. -/
theorem nontrivial_weylAlgebra (n : ℕ) : Nontrivial (WeylAlgebra ℂ (Fin n)) := by
  have hwp : IsWeylPair (MvPolynomial.weylMulX ℂ (σ := Fin n))
      (MvPolynomial.weylPderiv ℂ (σ := Fin n)) :=
    ⟨MvPolynomial.weylMulX_comm ℂ, MvPolynomial.weylPderiv_comm ℂ,
      fun _ _ hij ↦ MvPolynomial.weylPderiv_mul_weylMulX_of_ne ℂ hij,
      MvPolynomial.weylPderiv_mul_weylMulX_self ℂ⟩
  let φ := WeylAlgebra.lift ℂ ⟨(MvPolynomial.weylMulX ℂ, MvPolynomial.weylPderiv ℂ), hwp⟩
  refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
  have h1 := congr_arg (fun T : Module.End ℂ (MvPolynomial (Fin n) ℂ) ↦ T 1) (congr_arg φ h10)
  simp only [map_one, map_zero, one_apply_eq_self, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

end CanonicalCommutationRelations

section NetworkHamiltonian

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- Harmonic oscillator phonon Hamiltonian on a simple graph `G` with `n` vertices, with the
unordered edge sum written as `(1/2) ∑_{i,j} 1_{G.Adj i j} (q_i - q_j)²`. -/
noncomputable def phononHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q p : Fin n → 𝒜) : 𝒜 :=
  ((1 / 2 : ℝ) : ℂ) •
    (∑ i : Fin n, p i ^ 2 +
      ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (q i - q j) ^ 2 else 0)

/-- Unfolding lemma for `phononHamiltonian`. -/
theorem phononHamiltonian_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q p : Fin n → 𝒜) :
    phononHamiltonian G q p =
      ((1 / 2 : ℝ) : ℂ) •
        (∑ i : Fin n, p i ^ 2 +
          ((1 / 2 : ℝ) : ℂ) •
            ∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (q i - q j) ^ 2 else 0) :=
  rfl

omit [Algebra ℂ 𝒜] in
/-- Unordered edge harmonic potential `(q_i - q_j)²` lifted symmetrically to `Sym2 (Fin n)`. -/
def edgePotentialTerm {n : ℕ} (q : Fin n → 𝒜) (e : Sym2 (Fin n)) : 𝒜 :=
  Sym2.lift ⟨fun i j ↦ (q i - q j) ^ 2, fun i j ↦ by dsimp only; rw [← neg_sub, neg_sq]⟩ e

omit [Algebra ℂ 𝒜] in
/-- Evaluation of `edgePotentialTerm` on an unordered pair `s(i, j)`. -/
@[simp]
theorem edgePotentialTerm_mk {n : ℕ} (q : Fin n → 𝒜) (i j : Fin n) :
    edgePotentialTerm q s(i, j) = (q i - q j) ^ 2 :=
  rfl

/-- Equivalence of `phononHamiltonian` with the literal sum over the unordered edge set
`G.edgeFinset`: `H = (1/2) (∑_i p_i² + ∑_{{i,j} ∈ E} (q_i - q_j)²)`. -/
theorem phononHamiltonian_eq_sum_edgeFinset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q p : Fin n → 𝒜) :
    phononHamiltonian G q p =
      ((1 / 2 : ℝ) : ℂ) •
        (∑ i : Fin n, p i ^ 2 + ∑ e ∈ G.edgeFinset, edgePotentialTerm q e) := by
  rw [phononHamiltonian_def]
  congr 2
  let S_lt := Finset.univ.filter fun x : Fin n × Fin n ↦ G.Adj x.1 x.2 ∧ x.1 < x.2
  let S_gt := Finset.univ.filter fun x : Fin n × Fin n ↦ G.Adj x.1 x.2 ∧ x.2 < x.1
  let S_all := Finset.univ.filter fun x : Fin n × Fin n ↦ G.Adj x.1 x.2
  have hdisj : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact lt_asymm h1.2 h2.2
  have hunion : S_all = S_lt ∪ S_gt := by
    ext x
    simp only [S_all, S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases lt_trichotomy x.1 x.2 with hlt | heq | hgt
    · exact Or.inl ⟨hadj, hlt⟩
    · exact False.elim (G.ne_of_adj hadj heq)
    · exact Or.inr ⟨hadj, hgt⟩
  have hdouble :
      (∑ i : Fin n, ∑ j : Fin n, if G.Adj i j then (q i - q j) ^ 2 else 0) =
        ∑ x ∈ S_all, (q x.1 - q x.2) ^ 2 := by
    rw [← Finset.sum_product', Finset.univ_product_univ, Finset.sum_filter]
  have hswap :
      ∑ x ∈ S_gt, (q x.1 - q x.2) ^ 2 = ∑ x ∈ S_lt, (q x.1 - q x.2) ^ 2 := by
    refine Finset.sum_bij (fun x _ ↦ (x.2, x.1))
      (fun x hx ↦ by
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1.symm, hx.2⟩)
      (fun x₁ _ x₂ _ h ↦ Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h))
      (fun y hy ↦ ⟨(y.2, y.1), by
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨hy.1.symm, hy.2⟩, rfl⟩)
      fun x _ ↦ by dsimp only; rw [← neg_sub, neg_sq]
  have hedge :
      ∑ x ∈ S_lt, (q x.1 - q x.2) ^ 2 = ∑ e ∈ G.edgeFinset, edgePotentialTerm q e := by
    refine Finset.sum_bij (fun x _ ↦ s(x.1, x.2))
      (fun x hx ↦ by
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact G.mem_edgeFinset.mpr hx.1)
      (fun x₁ hx₁ x₂ hx₂ h ↦ by
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · rw [h1, h2] at hx₁
          exact False.elim (lt_asymm hx₁.2 hx₂.2))
      (fun e he ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := G.mem_edgeFinset.mp he
          rcases lt_trichotomy u v with hlt | rfl | hgt
          · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hlt⟩, rfl⟩
          · exact False.elim (G.ne_of_adj hadj rfl)
          · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm, hgt⟩,
              Sym2.eq_swap⟩)
      fun _ _ ↦ rfl
  rw [hdouble, hunion, Finset.sum_union hdisj, hswap, hedge]
  have htwo : ∀ u : 𝒜, ((1 / 2 : ℝ) : ℂ) • (u + u) = u := by
    intro u
    have h2 : u + u = ((2 : ℝ) : ℂ) • u := by
      have hc : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rw [hc, two_smul]
    rw [h2, smul_smul, ← Complex.ofReal_mul]
    norm_num
  exact htwo _

/-- Quadratic-form identity expressing the pair-potential sum in `phononHamiltonian` via the
combinatorial Laplacian `L = Δ - A` whenever the position operators pairwise commute. -/
theorem phononHamiltonian_eq_laplacian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {q p : Fin n → 𝒜} (hq : ∀ i j, ringComm (q i) (q j) = 0) :
    phononHamiltonian G q p =
      ((1 / 2 : ℝ) : ℂ) •
        (∑ i : Fin n, p i ^ 2 +
          ∑ i : Fin n, ∑ j : Fin n, (laplacianMatrix G i j : ℂ) • (q i * q j)) := by
  rw [phononHamiltonian_def]
  congr 2
  have hadj_term :
      ∀ i j : Fin n,
        (if G.Adj i j then (q i - q j) ^ 2 else 0) =
          (adjMatrix G i j : ℂ) • (q i * q i) + (adjMatrix G i j : ℂ) • (q j * q j) -
            (adjMatrix G i j : ℂ) • (q i * q j) - (adjMatrix G i j : ℂ) • (q j * q i) := by
    intro i j
    have hcomm : q j * q i = q i * q j := ((ringComm_eq_zero_iff (q i) (q j)).mp (hq i j)).symm
    have hsq : (q i - q j) ^ 2 = q i * q i + q j * q j - q i * q j - q j * q i := by
      rw [sq, mul_sub, sub_mul, sub_mul, hcomm]
      abel
    by_cases hadj : G.Adj i j
    · simp [hadj, adjMatrix_apply, hsq]
    · simp [hadj, adjMatrix_apply]
  have hadj_symm : ∀ i j : Fin n, adjMatrix G i j = adjMatrix G j i := by
    intro i j
    simp only [adjMatrix_apply]
    by_cases hadj : G.Adj i j
    · simp [hadj, hadj.symm]
    · have hadj' : ¬ G.Adj j i := fun h ↦ hadj h.symm
      simp [hadj, hadj']
  simp_rw [hadj_term, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_deg1 :
      (∑ i : Fin n, ∑ j : Fin n, (adjMatrix G i j : ℂ) • (q i * q i)) =
        ∑ i : Fin n, (vertexDegree G i : ℂ) • (q i * q i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul, vertexDegree_eq_sum_adjMatrix G i, Complex.ofReal_sum]
  have hsum_deg2 :
      (∑ i : Fin n, ∑ j : Fin n, (adjMatrix G i j : ℂ) • (q j * q j)) =
        ∑ i : Fin n, (vertexDegree G i : ℂ) • (q i * q i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [hadj_symm _ j, ← Finset.sum_smul, vertexDegree_eq_sum_adjMatrix G j,
      Complex.ofReal_sum]
  have hsum_cross :
      (∑ i : Fin n, ∑ j : Fin n, (adjMatrix G i j : ℂ) • (q j * q i)) =
        ∑ i : Fin n, ∑ j : Fin n, (adjMatrix G i j : ℂ) • (q i * q j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hadj_symm i j]
  rw [hsum_deg1, hsum_deg2, hsum_cross]
  have hhalf :
      ∀ u v : 𝒜, ((1 / 2 : ℝ) : ℂ) • (u + u - v - v) = u - v := by
    intro u v
    have hsub : u + u - v - v = ((2 : ℝ) : ℂ) • (u - v) := by
      have h2 : ((2 : ℝ) : ℂ) = (2 : ℂ) := by norm_num
      rw [h2, two_smul]
      abel
    rw [hsub, smul_smul, ← Complex.ofReal_mul]
    norm_num
  rw [hhalf]
  have hlap :
      (∑ i : Fin n, ∑ j : Fin n, (laplacianMatrix G i j : ℂ) • (q i * q j)) =
        (∑ i : Fin n, (vertexDegree G i : ℂ) • (q i * q i)) -
          (∑ i : Fin n, ∑ j : Fin n, (adjMatrix G i j : ℂ) • (q i * q j)) := by
    simp_rw [laplacianMatrix_eq_deg_sub_adj G, Matrix.sub_apply, Complex.ofReal_sub, sub_smul,
      Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [degMatrix_def]
    · intro j _ hji
      simp [degMatrix_def, hji.symm]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  exact hlap.symm

end NetworkHamiltonian

section CanonicalTransformation

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- Orthogonal linear canonical transformation `(Sᵀ x)_i = ∑_k S_{ki} x_k` on operator vectors. -/
def orthTransformOp {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → 𝒜) (i : Fin n) : 𝒜 :=
  ∑ k : Fin n, (S k i : ℂ) • x k

/-- Unfolding lemma for `orthTransformOp`. -/
theorem orthTransformOp_def {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → 𝒜) (i : Fin n) :
    orthTransformOp S x i = ∑ k : Fin n, (S k i : ℂ) • x k :=
  rfl

/-- Additivity of `orthTransformOp` in its operator-vector argument. -/
@[simp]
theorem orthTransformOp_add {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → 𝒜)
    (i : Fin n) :
    orthTransformOp S (x + y) i = orthTransformOp S x i + orthTransformOp S y i := by
  simp only [orthTransformOp_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

/-- `ℂ`-scalar linearity of `orthTransformOp` in its operator-vector argument. -/
@[simp]
theorem orthTransformOp_smul {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (c : ℂ) (x : Fin n → 𝒜)
    (i : Fin n) :
    orthTransformOp S (c • x) i = c • orthTransformOp S x i := by
  rw [orthTransformOp_def, orthTransformOp_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply, smul_smul, smul_smul, mul_comm]

/-- An orthogonal matrix `S` (`Sᵀ * S = 1`) induces a canonical transformation preserving
`IsCanonicalCCR`. -/
theorem orthTransformOp_isCanonicalCCR {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : Sᵀ * S = 1) {q p : Fin n → 𝒜} (hccr : IsCanonicalCCR q p) :
    IsCanonicalCCR (orthTransformOp S q) (orthTransformOp S p) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [orthTransformOp_def, ringComm_sum_left, ringComm_sum_right,
      ringComm_smul_left, ringComm_smul_right, hccr.q_comm_p]
    have hstep :
        ∀ l : Fin n,
          (S l j : ℂ) • (∑ k : Fin n, (S k i : ℂ) •
            (if k = l then Complex.I • (1 : 𝒜) else 0)) =
            ((Sᵀ i l * S l j : ℝ) : ℂ) • (Complex.I • (1 : 𝒜)) := by
      intro l
      rw [Finset.sum_eq_single l]
      · simp only [↓reduceIte, smul_smul, Matrix.transpose_apply, Complex.ofReal_mul]
        congr 1
        ring
      · intro k _ hkl
        simp [hkl]
      · intro hl
        exact False.elim (hl (Finset.mem_univ l))
    have houter :
        (∑ l : Fin n, (S l j : ℂ) • ∑ k : Fin n, (S k i : ℂ) •
          (if k = l then Complex.I • (1 : 𝒜) else 0)) =
          ∑ l : Fin n, ((Sᵀ i l * S l j : ℝ) : ℂ) • (Complex.I • (1 : 𝒜)) :=
      Finset.sum_congr rfl fun l _ ↦ hstep l
    rw [houter, ← Finset.sum_smul, ← Complex.ofReal_sum]
    have hentry : (∑ l : Fin n, Sᵀ i l * S l j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
      rw [← hS]
      rfl
    rw [hentry, Matrix.one_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  · simp only [orthTransformOp_def, ringComm_sum_left, ringComm_sum_right,
      ringComm_smul_left, ringComm_smul_right, hccr.q_comm_q, smul_zero, Finset.sum_const_zero]
  · simp only [orthTransformOp_def, ringComm_sum_left, ringComm_sum_right,
      ringComm_smul_left, ringComm_smul_right, hccr.p_comm_p, smul_zero, Finset.sum_const_zero]

private theorem sum_orthTransformOp_sq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hTS : S * Sᵀ = 1) (x : Fin n → 𝒜) :
    ∑ i : Fin n, orthTransformOp S x i ^ 2 = ∑ k : Fin n, x k ^ 2 := by
  simp_rw [orthTransformOp_def, sq, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner :
      ∀ l : Fin n,
        (∑ i : Fin n, ((S k i : ℂ) * (S l i : ℂ)) • (x k * x l)) =
          if l = k then x k * x k else 0 := by
    intro l
    rw [← Finset.sum_smul]
    have hcoeff :
        (∑ i : Fin n, (S k i : ℂ) * (S l i : ℂ)) = (((S * Sᵀ) k l : ℝ) : ℂ) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [hcoeff, hTS, Matrix.one_apply]
    rcases eq_or_ne l k with rfl | hlk
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlk h.symm),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hlk h), Complex.ofReal_zero, zero_smul]
  simp_rw [hinner, Finset.sum_ite_eq' Finset.univ k, Finset.mem_univ, ite_true]

private theorem sum_diag_orthTransformOp_sq {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (μ : Fin n → ℝ) (x : Fin n → 𝒜) :
    ∑ i : Fin n, (μ i : ℂ) • orthTransformOp S x i ^ 2 =
      ∑ k : Fin n, ∑ l : Fin n,
        ((S * Matrix.diagonal μ * Sᵀ) k l : ℂ) • (x k * x l) := by
  simp_rw [orthTransformOp_def, sq, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have hentry :
      (S * Matrix.diagonal μ * Sᵀ) k l = ∑ i : Fin n, S k i * μ i * Sᵀ i l := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_diagonal]
  rw [hentry, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.transpose_apply, Complex.ofReal_mul]
  ring

/-- Orthogonal diagonalization `Sᵀ * L * S = diag(μ)` decouples the phonon Hamiltonian into
independent normal-mode oscillators. -/
theorem phononHamiltonian_decoupled {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {S : Matrix (Fin n) (Fin n) ℝ} (hST : Sᵀ * S = 1)
    {μ : Fin n → ℝ} (hdiag : Sᵀ * laplacianMatrix G * S = Matrix.diagonal μ)
    {q p : Fin n → 𝒜} (hccr : IsCanonicalCCR q p) :
    phononHamiltonian G q p =
      ((1 / 2 : ℝ) : ℂ) •
        ∑ i : Fin n, (orthTransformOp S p i ^ 2 + (μ i : ℂ) • orthTransformOp S q i ^ 2) := by
  have hTS : S * Sᵀ = 1 := _root_.mul_eq_one_comm.mp hST
  have hL_eq : laplacianMatrix G = S * Matrix.diagonal μ * Sᵀ := by
    calc
      laplacianMatrix G = 1 * laplacianMatrix G * 1 := by simp
      _ = (S * Sᵀ) * laplacianMatrix G * (S * Sᵀ) := by rw [hTS]
      _ = S * (Sᵀ * laplacianMatrix G * S) * Sᵀ := by simp [Matrix.mul_assoc]
      _ = S * Matrix.diagonal μ * Sᵀ := by rw [hdiag]
  rw [phononHamiltonian_eq_laplacian G hccr.q_comm_q, Finset.sum_add_distrib,
    sum_orthTransformOp_sq hTS p, sum_diag_orthTransformOp_sq S μ q, ← hL_eq]

/-- Canonical normal-mode decoupling of `phononHamiltonian` on a connected graph using
`laplacianDiagOrth` and `laplacianEigenvalues`. -/
theorem phononHamiltonian_decoupled_canonical {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) {q p : Fin n → 𝒜}
    (hccr : IsCanonicalCCR q p) :
    phononHamiltonian G q p =
      ((1 / 2 : ℝ) : ℂ) •
        ∑ i : Fin n,
          (orthTransformOp (laplacianDiagOrth G hG) p i ^ 2 +
            (laplacianEigenvalues G hG i : ℂ) • orthTransformOp (laplacianDiagOrth G hG) q i ^ 2) :=
  phononHamiltonian_decoupled G
    (laplacianDiagOrth_transpose_mul_self G hG)
    (laplacianDiagOrth_diag G hG)
    hccr

end CanonicalTransformation

section CreationAnnihilation

/-- Normal-mode phonon frequency `ω_i = √λ_i` associated with the `i`-th Laplacian eigenvalue. -/
noncomputable def modeFrequency {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (i : Fin n) : ℝ :=
  Real.sqrt (laplacianEigenvalues G hG i)

/-- Unfolding lemma for `modeFrequency`. -/
theorem modeFrequency_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (i : Fin n) :
    modeFrequency G hG i = Real.sqrt (laplacianEigenvalues G hG i) :=
  rfl

/-- The zero-mode frequency vanishes (`ω_0 = 0`). -/
theorem modeFrequency_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) :
    modeFrequency G hG 0 = 0 := by
  rw [modeFrequency_def, laplacianEigenvalues_zero G hG, Real.sqrt_zero]

/-- Every non-zero-indexed normal-mode frequency of a connected graph is strictly positive. -/
theorem modeFrequency_pos {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {i : Fin n} (hi : i ≠ 0) :
    0 < modeFrequency G hG i :=
  Real.sqrt_pos.mpr (laplacianEigenvalues_pos hG hi)

/-- Squaring a positive-mode frequency recovers the Laplacian eigenvalue `ω_i² = λ_i`. -/
theorem modeFrequency_sq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {i : Fin n} (hi : i ≠ 0) :
    modeFrequency G hG i ^ 2 = laplacianEigenvalues G hG i :=
  Real.sq_sqrt (laplacianEigenvalues_pos hG hi).le

/-- Center-of-mass momentum operator `P^tot = P_0` associated with the zero Laplacian mode. -/
def totalMomentum {n : ℕ} {𝒜 : Type*} [NeZero n] (P : Fin n → 𝒜) : 𝒜 :=
  P 0

/-- Unfolding lemma for `totalMomentum`. -/
theorem totalMomentum_def {n : ℕ} {𝒜 : Type*} [NeZero n] (P : Fin n → 𝒜) :
    totalMomentum P = P 0 :=
  rfl

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- Bosonic phonon annihilation operator `a = (1/√2)(√ω Q + (i/√ω) P)`. -/
noncomputable def annihilationOp (ω : ℝ) (Q P : 𝒜) : 𝒜 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (((Real.sqrt ω : ℝ) : ℂ) • Q + (Complex.I * (((Real.sqrt ω)⁻¹ : ℝ) : ℂ)) • P)

/-- Unfolding lemma for `annihilationOp`. -/
theorem annihilationOp_def (ω : ℝ) (Q P : 𝒜) :
    annihilationOp ω Q P =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (((Real.sqrt ω : ℝ) : ℂ) • Q + (Complex.I * (((Real.sqrt ω)⁻¹ : ℝ) : ℂ)) • P) :=
  rfl

/-- Bosonic phonon creation operator `a† = (1/√2)(√ω Q - (i/√ω) P)`. -/
noncomputable def creationOp (ω : ℝ) (Q P : 𝒜) : 𝒜 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (((Real.sqrt ω : ℝ) : ℂ) • Q - (Complex.I * (((Real.sqrt ω)⁻¹ : ℝ) : ℂ)) • P)

/-- Unfolding lemma for `creationOp`. -/
theorem creationOp_def (ω : ℝ) (Q P : 𝒜) :
    creationOp ω Q P =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (((Real.sqrt ω : ℝ) : ℂ) • Q - (Complex.I * (((Real.sqrt ω)⁻¹ : ℝ) : ℂ)) • P) :=
  rfl

/-- Phonon number operator `N = a† a`. -/
noncomputable def numberOp (ω : ℝ) (Q P : 𝒜) : 𝒜 :=
  creationOp ω Q P * annihilationOp ω Q P

/-- Unfolding lemma for `numberOp`. -/
theorem numberOp_def (ω : ℝ) (Q P : 𝒜) :
    numberOp ω Q P = creationOp ω Q P * annihilationOp ω Q P :=
  rfl

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma sqrt_mul_inv_sqrt {ω : ℝ} (hω : 0 < ω) :
    ((Real.sqrt ω : ℝ) : ℂ) * (((Real.sqrt ω)⁻¹ : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hω), Complex.ofReal_one]

private lemma singleMode_hamiltonian_eq {ω : ℝ} (hω : 0 < ω) {Q P : 𝒜}
    (hQP : ringComm Q P = Complex.I • (1 : 𝒜)) :
    (ω : ℂ) • (numberOp ω Q P + ((1 / 2 : ℝ) : ℂ) • (1 : 𝒜)) =
      ((1 / 2 : ℝ) : ℂ) • (P ^ 2 + ((ω ^ 2 : ℝ) : ℂ) • Q ^ 2) := by
  let s2 : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let sw : ℂ := ((Real.sqrt ω : ℝ) : ℂ)
  let isw : ℂ := (((Real.sqrt ω)⁻¹ : ℝ) : ℂ)
  have hsw2 : sw * sw = (ω : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hω.le]
  have hisw2 : isw * isw = ((ω⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hω.le]
  have hsw_isw : sw * isw = 1 := sqrt_mul_inv_sqrt hω
  have hnum :
      numberOp ω Q P =
        ((1 / 2 : ℝ) : ℂ) • ((ω : ℂ) • Q ^ 2 + ((ω⁻¹ : ℝ) : ℂ) • P ^ 2) -
          ((1 / 2 : ℝ) : ℂ) • (1 : 𝒜) := by
    rw [numberOp_def, creationOp_def, annihilationOp_def]
    change (s2 • (sw • Q - (Complex.I * isw) • P)) * (s2 • (sw • Q + (Complex.I * isw) • P)) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_two_mul_self]
    have hexpand :
        (sw • Q - (Complex.I * isw) • P) * (sw • Q + (Complex.I * isw) • P) =
          (sw * sw) • (Q * Q) + (sw * (Complex.I * isw)) • (Q * P) -
            ((Complex.I * isw) * sw) • (P * Q) -
            ((Complex.I * isw) * (Complex.I * isw)) • (P * P) := by
      rw [sub_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      abel
    have hc1 : sw * (Complex.I * isw) = Complex.I := by
      calc
        sw * (Complex.I * isw) = Complex.I * (sw * isw) := by ring
        _ = Complex.I := by rw [hsw_isw, mul_one]
    have hc2 : (Complex.I * isw) * sw = Complex.I := by
      calc
        (Complex.I * isw) * sw = Complex.I * (sw * isw) := by ring
        _ = Complex.I := by rw [hsw_isw, mul_one]
    have hc3 : (Complex.I * isw) * (Complex.I * isw) = -((ω⁻¹ : ℝ) : ℂ) := by
      calc
        (Complex.I * isw) * (Complex.I * isw) = (Complex.I * Complex.I) * (isw * isw) := by ring
        _ = (-1) * ((ω⁻¹ : ℝ) : ℂ) := by rw [Complex.I_mul_I, hisw2]
        _ = -((ω⁻¹ : ℝ) : ℂ) := by ring
    rw [hexpand, hsw2, hc1, hc2, hc3, ← sq, ← sq, neg_smul, sub_neg_eq_add]
    have hcomm_term : Complex.I • (Q * P) - Complex.I • (P * Q) = -(1 : 𝒜) := by
      rw [← smul_sub, ← ringComm_def, hQP, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hrearr :
        (ω : ℂ) • Q ^ 2 + Complex.I • (Q * P) - Complex.I • (P * Q) + ((ω⁻¹ : ℝ) : ℂ) • P ^ 2 =
          ((ω : ℂ) • Q ^ 2 + ((ω⁻¹ : ℝ) : ℂ) • P ^ 2) +
            (Complex.I • (Q * P) - Complex.I • (P * Q)) := by
      abel
    rw [hrearr, hcomm_term, smul_add, smul_neg, sub_eq_add_neg]
  rw [hnum, sub_add_cancel, smul_comm, smul_add, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ hω.ne', Complex.ofReal_one,
    one_smul, ← sq, add_comm]

/-- Diagonalized normal-mode representation of the phonon Hamiltonian for any orthogonal
diagonalization `Sᵀ * L * S = diag(μ)` with `μ 0 = 0` and strictly positive `μ i` for `i ≠ 0`. -/
theorem phononHamiltonian_diagonalized_of_orth {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] {S : Matrix (Fin n) (Fin n) ℝ} (hST : Sᵀ * S = 1)
    {μ : Fin n → ℝ} (hdiag : Sᵀ * laplacianMatrix G * S = Matrix.diagonal μ)
    (hμ0 : μ 0 = 0) (hμpos : ∀ i : Fin n, i ≠ 0 → 0 < μ i)
    {q p : Fin n → 𝒜} (hccr : IsCanonicalCCR q p) :
    phononHamiltonian G q p =
      ((1 / 2 : ℝ) : ℂ) • (totalMomentum (orthTransformOp S p) ^ 2) +
        ∑ i ∈ Finset.univ.erase (0 : Fin n),
          (Real.sqrt (μ i) : ℂ) •
            (numberOp (Real.sqrt (μ i))
              (orthTransformOp S q i)
              (orthTransformOp S p i) +
              ((1 / 2 : ℝ) : ℂ) • (1 : 𝒜)) := by
  let Q := orthTransformOp S q
  let P := orthTransformOp S p
  have hQP_ccr : IsCanonicalCCR Q P := orthTransformOp_isCanonicalCCR hST hccr
  rw [phononHamiltonian_decoupled G hST hdiag hccr]
  change ((1 / 2 : ℝ) : ℂ) • ∑ i : Fin n, (P i ^ 2 + (μ i : ℂ) • Q i ^ 2) =
    ((1 / 2 : ℝ) : ℂ) • (totalMomentum P ^ 2) +
      ∑ i ∈ Finset.univ.erase (0 : Fin n),
        (Real.sqrt (μ i) : ℂ) •
          (numberOp (Real.sqrt (μ i)) (Q i) (P i) + ((1 / 2 : ℝ) : ℂ) • (1 : 𝒜))
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), smul_add]
  congr 1
  · simp [totalMomentum_def, hμ0]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    have hpos : 0 < μ i := hμpos i hi0
    have hωpos : 0 < Real.sqrt (μ i) := Real.sqrt_pos.mpr hpos
    have hQPi : ringComm (Q i) (P i) = Complex.I • (1 : 𝒜) := by
      simpa using hQP_ccr.q_comm_p i i
    rw [singleMode_hamiltonian_eq hωpos hQPi, Real.sq_sqrt hpos.le]

/-- Diagonalized normal-mode representation of the phonon Hamiltonian on a connected graph in
terms of the center-of-mass momentum `P^tot` and bosonic number operators `N_i = a_i† a_i`. -/
theorem phononHamiltonian_diagonalized {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {q p : Fin n → 𝒜} (hccr : IsCanonicalCCR q p) :
    phononHamiltonian G q p =
      ((1 / 2 : ℝ) : ℂ) • (totalMomentum (orthTransformOp (laplacianDiagOrth G hG) p) ^ 2) +
        ∑ i ∈ Finset.univ.erase (0 : Fin n),
          (modeFrequency G hG i : ℂ) •
            (numberOp (modeFrequency G hG i)
              (orthTransformOp (laplacianDiagOrth G hG) q i)
              (orthTransformOp (laplacianDiagOrth G hG) p i) +
              ((1 / 2 : ℝ) : ℂ) • (1 : 𝒜)) :=
  phononHamiltonian_diagonalized_of_orth G
    (laplacianDiagOrth_transpose_mul_self G hG)
    (laplacianDiagOrth_diag G hG)
    (laplacianEigenvalues_zero G hG)
    (fun _ hi ↦ laplacianEigenvalues_pos hG hi)
    hccr

private lemma singleMode_annihilation_creation_comm {ω : ℝ} (hω : 0 < ω) {Q P : 𝒜}
    (hQP : ringComm Q P = Complex.I • (1 : 𝒜)) :
    ringComm (annihilationOp ω Q P) (creationOp ω Q P) = 1 := by
  have hPQ : ringComm P Q = -Complex.I • (1 : 𝒜) := by
    rw [ringComm_neg, hQP, neg_smul]
  have hsw_isw : ((Real.sqrt ω : ℝ) : ℂ) * (((Real.sqrt ω)⁻¹ : ℝ) : ℂ) = 1 :=
    sqrt_mul_inv_sqrt hω
  simp only [annihilationOp_def, creationOp_def, sub_eq_add_neg, ← neg_smul,
    ringComm_smul_left, ringComm_smul_right, ringComm_add_left, ringComm_add_right,
    ringComm_self, hQP, hPQ, smul_zero, zero_add, add_zero, smul_smul]
  have hscalar :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ω : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (Complex.I * (((Real.sqrt ω)⁻¹ : ℝ) : ℂ) * -Complex.I)) +
          -(Complex.I * (((Real.sqrt ω)⁻¹ : ℝ) : ℂ)) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt ω : ℝ) : ℂ) * Complex.I))) =
        1 := by
    have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) :=
      inv_sqrt_two_mul_self
    calc
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt ω : ℝ) : ℂ) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (Complex.I * (((Real.sqrt ω)⁻¹ : ℝ) : ℂ) * -Complex.I)) +
            -(Complex.I * (((Real.sqrt ω)⁻¹ : ℝ) : ℂ)) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt ω : ℝ) : ℂ) * Complex.I))) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
          ((((Real.sqrt ω : ℝ) : ℂ) * (((Real.sqrt ω)⁻¹ : ℝ) : ℂ)) *
            (-(Complex.I * Complex.I) + -(Complex.I * Complex.I))) := by ring
      _ = ((1 / 2 : ℝ) : ℂ) * (1 * (-(-1) + -(-1))) := by
          rw [hsq2, hsw_isw, Complex.I_mul_I]
      _ = 1 := by norm_num
  rw [← add_smul, ← mul_smul, hscalar, one_smul]

private lemma distinctMode_ladder_comm {ω₁ ω₂ : ℝ} {Q₁ P₁ Q₂ P₂ : 𝒜}
    (hQQ : ringComm Q₁ Q₂ = 0) (hPP : ringComm P₁ P₂ = 0)
    (hQP : ringComm Q₁ P₂ = 0) (hPQ : ringComm P₁ Q₂ = 0) :
    ringComm (annihilationOp ω₁ Q₁ P₁) (creationOp ω₂ Q₂ P₂) = 0 ∧
      ringComm (annihilationOp ω₁ Q₁ P₁) (annihilationOp ω₂ Q₂ P₂) = 0 ∧
      ringComm (creationOp ω₁ Q₁ P₁) (creationOp ω₂ Q₂ P₂) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [annihilationOp_def, creationOp_def, sub_eq_add_neg, ← neg_smul,
      ringComm_smul_left, ringComm_smul_right, ringComm_add_left, ringComm_add_right,
      hQQ, hPP, hQP, hPQ, smul_zero, add_zero]

/-- Bosonic canonical commutation relations `[a_i, a_j†] = δ_{ij}`, `[a_i, a_j] = 0`, and
`[a_i†, a_j†] = 0` for any orthogonal transformation `S` (`Sᵀ * S = 1`) and positive normal-mode
frequencies `ω i > 0`, `ω j > 0`. -/
theorem creation_annihilation_comm_of_orth {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hST : Sᵀ * S = 1) {ω : Fin n → ℝ} {q p : Fin n → 𝒜} (hccr : IsCanonicalCCR q p)
    {i j : Fin n} (hωi : 0 < ω i) (_hωj : 0 < ω j) :
    ringComm
        (annihilationOp (ω i) (orthTransformOp S q i) (orthTransformOp S p i))
        (creationOp (ω j) (orthTransformOp S q j) (orthTransformOp S p j)) =
      (if i = j then (1 : 𝒜) else 0) ∧
    ringComm
        (annihilationOp (ω i) (orthTransformOp S q i) (orthTransformOp S p i))
        (annihilationOp (ω j) (orthTransformOp S q j) (orthTransformOp S p j)) = 0 ∧
    ringComm
        (creationOp (ω i) (orthTransformOp S q i) (orthTransformOp S p i))
        (creationOp (ω j) (orthTransformOp S q j) (orthTransformOp S p j)) = 0 := by
  let Q := orthTransformOp S q
  let P := orthTransformOp S p
  have hQP_ccr : IsCanonicalCCR Q P := orthTransformOp_isCanonicalCCR hST hccr
  rcases eq_or_ne i j with rfl | hij
  · have hQPi : ringComm (Q i) (P i) = Complex.I • (1 : 𝒜) := by
      simpa using hQP_ccr.q_comm_p i i
    refine ⟨?_, ?_, ?_⟩
    · simpa [Q, P] using singleMode_annihilation_creation_comm hωi hQPi
    · exact ringComm_self _
    · exact ringComm_self _
  · have hQP : ringComm (Q i) (P j) = 0 := by
      have h := hQP_ccr.q_comm_p i j
      rwa [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)] at h
    have hPQ : ringComm (P i) (Q j) = 0 := by
      have h := hQP_ccr.q_comm_p j i
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij.symm h)] at h
      rw [ringComm_neg, h, neg_zero]
    obtain ⟨h1, h2, h3⟩ :=
      distinctMode_ladder_comm (ω₁ := ω i) (ω₂ := ω j)
        (hQP_ccr.q_comm_q i j) (hQP_ccr.p_comm_p i j) hQP hPQ
    refine ⟨?_, h2, h3⟩
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
    exact h1

/-- Bosonic canonical commutation relations `[a_i, a_j†] = δ_{ij}`, `[a_i, a_j] = 0`, and
`[a_i†, a_j†] = 0` for all non-zero normal modes `i, j ∈ Finset.univ.erase 0`. -/
theorem creation_annihilation_comm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {q p : Fin n → 𝒜} (hccr : IsCanonicalCCR q p)
    {i j : Fin n} (hi : i ∈ Finset.univ.erase (0 : Fin n))
    (hj : j ∈ Finset.univ.erase (0 : Fin n)) :
    ringComm
        (annihilationOp (modeFrequency G hG i)
          (orthTransformOp (laplacianDiagOrth G hG) q i)
          (orthTransformOp (laplacianDiagOrth G hG) p i))
        (creationOp (modeFrequency G hG j)
          (orthTransformOp (laplacianDiagOrth G hG) q j)
          (orthTransformOp (laplacianDiagOrth G hG) p j)) =
      (if i = j then (1 : 𝒜) else 0) ∧
    ringComm
        (annihilationOp (modeFrequency G hG i)
          (orthTransformOp (laplacianDiagOrth G hG) q i)
          (orthTransformOp (laplacianDiagOrth G hG) p i))
        (annihilationOp (modeFrequency G hG j)
          (orthTransformOp (laplacianDiagOrth G hG) q j)
          (orthTransformOp (laplacianDiagOrth G hG) p j)) = 0 ∧
    ringComm
        (creationOp (modeFrequency G hG i)
          (orthTransformOp (laplacianDiagOrth G hG) q i)
          (orthTransformOp (laplacianDiagOrth G hG) p i))
        (creationOp (modeFrequency G hG j)
          (orthTransformOp (laplacianDiagOrth G hG) q j)
          (orthTransformOp (laplacianDiagOrth G hG) p j)) = 0 :=
  creation_annihilation_comm_of_orth
    (laplacianDiagOrth_transpose_mul_self G hG) hccr
    (modeFrequency_pos G hG (Finset.mem_erase.mp hi).1)
    (modeFrequency_pos G hG (Finset.mem_erase.mp hj).1)

/-- In the canonical eigenbasis `laplacianDiagOrth`, the zero-mode momentum `P^tot = P_0` equals
`(1 / √n) ∑_{j=1}^n p_j`. -/
theorem totalMomentum_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) (p : Fin n → 𝒜) :
    totalMomentum (orthTransformOp (laplacianDiagOrth G hG) p) =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) • ∑ j : Fin n, p j := by
  simp only [totalMomentum_def, orthTransformOp_def, laplacianDiagOrth_col_zero G hG,
    Finset.smul_sum]

/-- The center-of-mass momentum `P^tot = P_0` commutes with the network phonon Hamiltonian and
is therefore a conserved quantity. -/
theorem totalMomentum_commute_phononHamiltonian {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [NeZero n] (hG : G.Connected) {q p : Fin n → 𝒜}
    (hccr : IsCanonicalCCR q p) :
    ringComm (totalMomentum (orthTransformOp (laplacianDiagOrth G hG) p))
      (phononHamiltonian G q p) = 0 := by
  let S := laplacianDiagOrth G hG
  let Q := orthTransformOp S q
  let P := orthTransformOp S p
  have hQP : IsCanonicalCCR Q P :=
    orthTransformOp_isCanonicalCCR (laplacianDiagOrth_transpose_mul_self G hG) hccr
  rw [totalMomentum_def, phononHamiltonian_decoupled_canonical G hG hccr]
  change ringComm (P 0)
    (((1 / 2 : ℝ) : ℂ) • ∑ i : Fin n, (P i ^ 2 + (laplacianEigenvalues G hG i : ℂ) • Q i ^ 2)) =
    0
  rw [ringComm_smul_right, ringComm_sum_right, Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [ringComm_add_right]
  have hP : ringComm (P 0) (P i ^ 2) = 0 := by
    have hcomm : Commute (P 0) (P i) := (ringComm_eq_zero_iff _ _).mp (hQP.p_comm_p 0 i)
    exact (ringComm_eq_zero_iff _ _).mpr (hcomm.pow_right 2)
  have hQ : ringComm (P 0) ((laplacianEigenvalues G hG i : ℂ) • Q i ^ 2) = 0 := by
    rcases eq_or_ne i 0 with rfl | hi0
    · simp [laplacianEigenvalues_zero G hG, ringComm_def]
    · have hQiP0 : ringComm (Q i) (P 0) = 0 := by
        have h := hQP.q_comm_p i 0
        rwa [ite_eq_right_iff.mpr fun h ↦ False.elim (hi0 h)] at h
      have hcomm : Commute (P 0) (Q i) := ((ringComm_eq_zero_iff _ _).mp hQiP0).symm
      exact (ringComm_eq_zero_iff _ _).mpr ((hcomm.pow_right 2).smul_right _)
  rw [hP, hQ, add_zero]

/-- In the center-of-mass reference frame `P^tot = 0`, the phonon Hamiltonian reduces purely to
the sum of normal-mode harmonic oscillator energies. -/
theorem phononHamiltonian_cm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [NeZero n] (hG : G.Connected) {q p : Fin n → 𝒜} (hccr : IsCanonicalCCR q p)
    (hcm : totalMomentum (orthTransformOp (laplacianDiagOrth G hG) p) = 0) :
    phononHamiltonian G q p =
      ∑ i ∈ Finset.univ.erase (0 : Fin n),
        (modeFrequency G hG i : ℂ) •
          (numberOp (modeFrequency G hG i)
            (orthTransformOp (laplacianDiagOrth G hG) q i)
            (orthTransformOp (laplacianDiagOrth G hG) p i) +
            ((1 / 2 : ℝ) : ℂ) • (1 : 𝒜)) := by
  rw [phononHamiltonian_diagonalized G hG hccr, hcm]
  simp

end CreationAnnihilation

section ConservedObservables

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- Normal-mode conserved observable `H_i = P_i² + μ_i Q_i²`. -/
def modeObservable (μ : ℝ) (Q P : 𝒜) : 𝒜 :=
  P ^ 2 + (μ : ℂ) • Q ^ 2

/-- Unfolding lemma for `modeObservable`. -/
theorem modeObservable_def (μ : ℝ) (Q P : 𝒜) :
    modeObservable μ Q P = P ^ 2 + (μ : ℂ) • Q ^ 2 :=
  rfl

/-- All normal-mode observables pairwise commute: `[H_i, H_j] = 0` for all `i, j : Fin n`. -/
theorem modeObservable_commute {n : ℕ} (μ : Fin n → ℝ) {Q P : Fin n → 𝒜}
    (hccr : IsCanonicalCCR Q P) (i j : Fin n) :
    ringComm (modeObservable (μ i) (Q i) (P i)) (modeObservable (μ j) (Q j) (P j)) = 0 := by
  rcases eq_or_ne i j with rfl | hij
  · exact ringComm_self _
  · have hPP : Commute (P i) (P j) := (ringComm_eq_zero_iff _ _).mp (hccr.p_comm_p i j)
    have hQQ : Commute (Q i) (Q j) := (ringComm_eq_zero_iff _ _).mp (hccr.q_comm_q i j)
    have hQP : Commute (Q i) (P j) := by
      have h := hccr.q_comm_p i j
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)] at h
      exact (ringComm_eq_zero_iff _ _).mp h
    have hPQ : Commute (P i) (Q j) := by
      have h := hccr.q_comm_p j i
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij.symm h)] at h
      exact ((ringComm_eq_zero_iff _ _).mp h).symm
    have h1 : Commute (P i ^ 2) (P j ^ 2) := (hPP.pow_left 2).pow_right 2
    have h2 : Commute (P i ^ 2) ((μ j : ℂ) • Q j ^ 2) :=
      ((hPQ.pow_left 2).pow_right 2).smul_right _
    have h3 : Commute ((μ i : ℂ) • Q i ^ 2) (P j ^ 2) :=
      ((hQP.pow_left 2).pow_right 2).smul_left _
    have h4 : Commute ((μ i : ℂ) • Q i ^ 2) ((μ j : ℂ) • Q j ^ 2) :=
      (((hQQ.pow_left 2).pow_right 2).smul_left _).smul_right _
    have hcomm :
        Commute (modeObservable (μ i) (Q i) (P i)) (modeObservable (μ j) (Q j) (P j)) :=
      (h1.add_right h2).add_left (h3.add_right h4)
    exact (ringComm_eq_zero_iff _ _).mpr hcomm

/-- Every normal-mode observable `H_i` commutes with the total phonon Hamiltonian `H`, showing
that `H_i` is a conserved quantity of the network dynamics. -/
theorem modeObservable_commute_phononHamiltonian {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {S : Matrix (Fin n) (Fin n) ℝ} (hST : Sᵀ * S = 1)
    {μ : Fin n → ℝ} (hdiag : Sᵀ * laplacianMatrix G * S = Matrix.diagonal μ)
    {q p : Fin n → 𝒜} (hccr : IsCanonicalCCR q p) (i : Fin n) :
    ringComm (modeObservable (μ i) (orthTransformOp S q i) (orthTransformOp S p i))
      (phononHamiltonian G q p) = 0 := by
  rw [phononHamiltonian_decoupled G hST hdiag hccr]
  simp_rw [← modeObservable_def]
  rw [ringComm_smul_right, ringComm_sum_right]
  have hQPiccr : IsCanonicalCCR (orthTransformOp S q) (orthTransformOp S p) :=
    orthTransformOp_isCanonicalCCR hST hccr
  rw [Finset.sum_eq_zero fun j _ ↦ modeObservable_commute μ hQPiccr i j, smul_zero]

/-- Expression of the conserved mode observable `H_i` in the original position and momentum
coordinates `q` and `p` via the `i`-th orthonormal eigenvector column of `S`. -/
theorem modeObservable_eq_original {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (μ : Fin n → ℝ)
    (q p : Fin n → 𝒜) (i : Fin n) :
    modeObservable (μ i) (orthTransformOp S q i) (orthTransformOp S p i) =
      (∑ k : Fin n, (S k i : ℂ) • p k) ^ 2 + (μ i : ℂ) • (∑ k : Fin n, (S k i : ℂ) • q k) ^ 2 :=
  rfl

end ConservedObservables

section StarObservables

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]

private lemma isSelfAdjoint_real_smul {r : ℝ} {x : 𝒜} (hx : IsSelfAdjoint x) :
    IsSelfAdjoint ((r : ℂ) • x) := by
  rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal, hx.star_eq]

/-- Real orthogonal transformations preserve Hermiticity (`IsSelfAdjoint`) of operator vectors. -/
theorem isSelfAdjoint_orthTransformOp {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    {x : Fin n → 𝒜} (hx : ∀ k, IsSelfAdjoint (x k)) (i : Fin n) :
    IsSelfAdjoint (orthTransformOp S x i) := by
  rw [orthTransformOp_def, isSelfAdjoint_iff, star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (isSelfAdjoint_real_smul (hx k)).star_eq

/-- For Hermitian `Q` and `P`, the star-adjoint of `annihilationOp ω Q P` is `creationOp ω Q P`. -/
theorem star_annihilationOp (ω : ℝ) {Q P : 𝒜} (hQ : IsSelfAdjoint Q) (hP : IsSelfAdjoint P) :
    star (annihilationOp ω Q P) = creationOp ω Q P := by
  rw [annihilationOp_def, creationOp_def, star_smul, star_add, star_smul, star_smul, star_mul,
    Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I, hQ.star_eq, hP.star_eq, mul_neg, mul_comm _ Complex.I, neg_smul,
    sub_eq_add_neg]

/-- For Hermitian `Q` and `P`, the star-adjoint of `creationOp ω Q P` is `annihilationOp ω Q P`. -/
theorem star_creationOp (ω : ℝ) {Q P : 𝒜} (hQ : IsSelfAdjoint Q) (hP : IsSelfAdjoint P) :
    star (creationOp ω Q P) = annihilationOp ω Q P := by
  rw [← star_annihilationOp ω hQ hP, star_star]

/-- For Hermitian `Q` and `P`, the phonon number operator `N = a† a` is Hermitian. -/
theorem isSelfAdjoint_numberOp (ω : ℝ) {Q P : 𝒜} (hQ : IsSelfAdjoint Q) (hP : IsSelfAdjoint P) :
    IsSelfAdjoint (numberOp ω Q P) := by
  rw [numberOp_def, ← star_annihilationOp ω hQ hP, isSelfAdjoint_iff, star_mul, star_star]

/-- When all site positions and momenta are Hermitian, `phononHamiltonian G q p` is Hermitian. -/
theorem isSelfAdjoint_phononHamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {q p : Fin n → 𝒜} (hq : ∀ i, IsSelfAdjoint (q i)) (hp : ∀ i, IsSelfAdjoint (p i)) :
    IsSelfAdjoint (phononHamiltonian G q p) := by
  rw [phononHamiltonian_def]
  refine isSelfAdjoint_real_smul (IsSelfAdjoint.add ?_ (isSelfAdjoint_real_smul ?_))
  · rw [isSelfAdjoint_iff, star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ((hp i).pow 2).star_eq
  · rw [isSelfAdjoint_iff, star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj i j
    · simp only [hadj, ↓reduceIte]
      exact (((hq i).sub (hq j)).pow 2).star_eq
    · simp [hadj]

/-- Every normal-mode observable `H_i = P_i² + μ_i Q_i²` formed from Hermitian `Q_i, P_i` is a
Hermitian operator (`IsSelfAdjoint`). -/
theorem isSelfAdjoint_modeObservable (μ : ℝ) {Q P : 𝒜}
    (hQ : IsSelfAdjoint Q) (hP : IsSelfAdjoint P) :
    IsSelfAdjoint (modeObservable μ Q P) :=
  (hP.pow 2).add (isSelfAdjoint_real_smul (hQ.pow 2))

end StarObservables

section HermitianCCRWitness

open scoped TensorProduct

private noncomputable local instance instStarWeylReal (n : ℕ) :
    StarRing (WeylAlgebra ℝ (Fin n)) where
  star w := (WeylAlgebra.transposeAlgEquiv ℝ (Fin n) w).unop
  star_involutive w := by
    let τ := WeylAlgebra.transposeAlgEquiv ℝ (Fin n)
    let φ : WeylAlgebra ℝ (Fin n) →ₐ[ℝ] WeylAlgebra ℝ (Fin n) :=
      { toFun := fun u ↦ (τ (τ u).unop).unop
        map_one' := by simp
        map_mul' := fun a b ↦ by
          simp only [map_mul, MulOpposite.unop_mul]
        map_zero' := by simp
        map_add' := fun a b ↦ by simp
        commutes' := fun r ↦ by
          change (τ (τ (algebraMap ℝ _ r)).unop).unop = algebraMap ℝ _ r
          rw [AlgEquiv.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
            AlgEquiv.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op] }
    have hφ : φ = AlgHom.id ℝ (WeylAlgebra ℝ (Fin n)) := by
      refine WeylAlgebra.algHom_ext (fun i ↦ ?_) (fun i ↦ ?_)
      · change (τ (τ (WeylAlgebra.X ℝ i)).unop).unop = WeylAlgebra.X ℝ i
        simp [τ, WeylAlgebra.transposeAlgEquiv_X]
      · change (τ (τ (WeylAlgebra.D ℝ i)).unop).unop = WeylAlgebra.D ℝ i
        simp [τ, WeylAlgebra.transposeAlgEquiv_D]
    exact congr_arg (fun f : WeylAlgebra ℝ (Fin n) →ₐ[ℝ] _ ↦ f w) hφ
  star_mul a b := by
    simp only [map_mul, MulOpposite.unop_mul]
  star_add a b := by
    simp only [map_add, MulOpposite.unop_add]

private local instance instStarModuleWeylReal (n : ℕ) :
    StarModule ℝ (WeylAlgebra ℝ (Fin n)) where
  star_smul r a := by
    change (WeylAlgebra.transposeAlgEquiv ℝ (Fin n) (r • a)).unop =
      star r • (WeylAlgebra.transposeAlgEquiv ℝ (Fin n) a).unop
    rw [map_smul, star_trivial, MulOpposite.unop_smul]

private noncomputable local instance instStarRingComplexWeyl (n : ℕ) :
    StarRing (ℂ ⊗[ℝ] WeylAlgebra ℝ (Fin n)) :=
  { (inferInstance : StarAddMonoid (ℂ ⊗[ℝ] WeylAlgebra ℝ (Fin n))) with
    star_mul := fun x y ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul z₁ w₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul z₂ w₂ =>
          simp [Algebra.TensorProduct.tmul_mul_tmul, mul_comm z₁ z₂]
        | add u v hu hv =>
          rw [mul_add, star_add, hu, hv, star_add, add_mul]
      | add u v hu hv =>
        rw [add_mul, star_add, hu, hv, star_add, mul_add] }

private local instance instStarModuleComplexWeyl (n : ℕ) :
    StarModule ℂ (ℂ ⊗[ℝ] WeylAlgebra ℝ (Fin n)) where
  star_smul c x := by
    induction x using TensorProduct.inductionOn with
    | tmul z w =>
      have hsmul : c • (z ⊗ₜ[ℝ] w) = (c * z) ⊗ₜ[ℝ] w := rfl
      have hsmul' : star c • (star z ⊗ₜ[ℝ] star w) = (star c * star z) ⊗ₜ[ℝ] star w := rfl
      rw [hsmul, TensorProduct.star_tmul, TensorProduct.star_tmul, hsmul', star_mul, mul_comm]
    | add u v hu hv =>
      rw [smul_add, star_add, hu, hv, star_add, smul_add]

/-- Non-vacuity witness for the Hermitian canonical commutation relations: for every `n : ℕ`,
there exists a nontrivial associative unital `ℂ`-star-algebra `𝒜` containing `n` self-adjoint
position and momentum operators satisfying `IsCanonicalCCR`. -/
theorem exists_hermitian_canonicalCCR (n : ℕ) :
    ∃ (𝒜 : Type) (_ : Ring 𝒜) (_ : Algebra ℂ 𝒜) (_ : StarRing 𝒜) (_ : StarModule ℂ 𝒜)
      (_ : Nontrivial 𝒜) (q p : Fin n → 𝒜),
      IsCanonicalCCR q p ∧ (∀ i, IsSelfAdjoint (q i)) ∧ (∀ i, IsSelfAdjoint (p i)) := by
  let 𝒜 := ℂ ⊗[ℝ] WeylAlgebra ℝ (Fin n)
  let q : Fin n → 𝒜 := fun i ↦ (1 : ℂ) ⊗ₜ[ℝ] WeylAlgebra.X ℝ i
  let p : Fin n → 𝒜 := fun i ↦ (-Complex.I) ⊗ₜ[ℝ] WeylAlgebra.D ℝ i
  have hnt : Nontrivial 𝒜 := by
    have hwp : IsWeylPair (fun i : Fin n ↦ MvPolynomial.weylMulX ℂ i)
        (fun i : Fin n ↦ MvPolynomial.weylPderiv ℂ i) :=
      ⟨MvPolynomial.weylMulX_comm ℂ, MvPolynomial.weylPderiv_comm ℂ,
        fun _ _ hij ↦ MvPolynomial.weylPderiv_mul_weylMulX_of_ne ℂ hij,
        MvPolynomial.weylPderiv_mul_weylMulX_self ℂ⟩
    let φC : WeylAlgebra ℂ (Fin n) →ₐ[ℂ] Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
      WeylAlgebra.lift ℂ ⟨(MvPolynomial.weylMulX ℂ, MvPolynomial.weylPderiv ℂ), hwp⟩
    have hwpR : IsWeylPair
        (fun i : Fin n ↦ φC (WeylAlgebra.X ℂ i))
        (fun i : Fin n ↦ φC (WeylAlgebra.D ℂ i)) :=
      (WeylAlgebra.isWeylPair_X_D ℂ (Fin n)).map φC.toRingHom
    let φR : WeylAlgebra ℝ (Fin n) →ₐ[ℝ] Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
      WeylAlgebra.lift ℝ ⟨(fun i ↦ φC (WeylAlgebra.X ℂ i), fun i ↦ φC (WeylAlgebra.D ℂ i)), hwpR⟩
    let ψ : 𝒜 →ₐ[ℝ] Module.End ℂ (MvPolynomial (Fin n) ℂ) :=
      Algebra.TensorProduct.lift
        ((Algebra.ofId ℂ (Module.End ℂ (MvPolynomial (Fin n) ℂ))).restrictScalars ℝ) φR
        fun z w ↦ Algebra.commutes z (φR w)
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have h1 := congr_arg (fun T : Module.End ℂ (MvPolynomial (Fin n) ℂ) ↦ T 1) (congr_arg ψ h10)
    simp only [map_one, map_zero, one_apply_eq_self, LinearMap.zero_apply] at h1
    exact one_ne_zero h1
  refine ⟨𝒜, inferInstance, inferInstance, inferInstance, inferInstance, hnt, q, p, ?_, ?_, ?_⟩
  · have hW := WeylAlgebra.isWeylPair_X_D ℝ (Fin n)
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · dsimp only [q, p]
      rw [ringComm_def, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one, ← TensorProduct.tmul_sub]
      rcases eq_or_ne i j with rfl | hij
      · have hself :
            WeylAlgebra.X ℝ i * WeylAlgebra.D ℝ i - WeylAlgebra.D ℝ i * WeylAlgebra.X ℝ i = -1 := by
          rw [hW.d_mul_x_self i]; abel
        rw [hself, TensorProduct.tmul_neg, ← TensorProduct.neg_tmul, neg_neg]
        simp only [↓reduceIte]
        change Complex.I ⊗ₜ[ℝ] 1 = (Complex.I * 1) ⊗ₜ[ℝ] 1
        rw [mul_one]
      · rw [sub_eq_zero.mpr (hW.d_mul_x_of_ne hij.symm).symm, TensorProduct.tmul_zero,
          ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
    · dsimp only [q]
      rw [ringComm_def, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        hW.x_mul_x i j, sub_self]
    · dsimp only [p]
      rw [ringComm_def, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        hW.d_mul_d i j, sub_self]
  · intro i
    rw [isSelfAdjoint_iff]
    dsimp only [q]
    rw [TensorProduct.star_tmul, star_one]
    congr 1
    change (WeylAlgebra.transposeAlgEquiv ℝ (Fin n) (WeylAlgebra.X ℝ i)).unop = WeylAlgebra.X ℝ i
    rw [WeylAlgebra.transposeAlgEquiv_X, MulOpposite.unop_op]
  · intro i
    rw [isSelfAdjoint_iff]
    dsimp only [p]
    rw [TensorProduct.star_tmul, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    have hD : star (WeylAlgebra.D ℝ i) = -WeylAlgebra.D ℝ i := by
      change (WeylAlgebra.transposeAlgEquiv ℝ (Fin n) (WeylAlgebra.D ℝ i)).unop =
        -WeylAlgebra.D ℝ i
      rw [WeylAlgebra.transposeAlgEquiv_D, MulOpposite.unop_neg, MulOpposite.unop_op]
    rw [hD, TensorProduct.tmul_neg, ← TensorProduct.neg_tmul]

end HermitianCCRWitness

end Papers.arxiv_2407_17919

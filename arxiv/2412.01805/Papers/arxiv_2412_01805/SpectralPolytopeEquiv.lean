module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01805.LineupPolytope
public import Papers.arxiv_2412_01805.OrbitalReducedDensity

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Equivalence of the Orbital 1RDM Spectral Set and the Lineup Polytope

Formalization of Sections 2.2, 3.1–3.2, and Figure 2 of Liebert–Castillo–Labbé–Maciazek–Schilling
(`arXiv:2412.01805v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Zero-padded ensemble weights (`zeroPadWeights`)**: embedding a length-`r` weight vector `w`
   into `Fin D → ℝ` (`r ≤ D`), preserving antitonicity, nonnegativity, and pairing sums.
2. **Spectral sets `spectralSet` (`Σ_{N,S}(w)`, `Eq. (21)`) and `orderedSpectralSet`
   (`Σ^↓_{N,S}(w)`, Fig. 2)**: permutation invariance, diagonal canonical representatives,
   `isHermitian_mem_relaxedOrbitalRDMs_iff_eigenvalues₀`, `M`-independence
   (`spectralSet_indep_twoM`), and von Neumann entropy monotonicity (`Eq. (17)`,
   `vonNeumannEntropy_le_of_mem_ensembleSpinStates`).
3. **Central equivalence theorem (`mem_spectralSet_iff_mem_spectralPolytopeVRep`, `§3.1–3.2`)**:
   proving `Σ_{N,S}(w) = spectralPolytopeVRep N twoS d r w` via the diagonal orbital Hamiltonian
   `H(η) = ∑ i, η_i E_{ii}`, the GOK maximum trace identity (`sSup_re_trace_mul_majorized`),
   `U(d)` invariance, and Hahn–Banach support duality.

## Main declarations

* `Papers.arxiv_2412_01805.zeroPadWeights`: zero-padding of `w : Fin r → ℝ` to `Fin D → ℝ`.
* `Papers.arxiv_2412_01805.spectralSet`, `Papers.arxiv_2412_01805.orderedSpectralSet`.
* `Papers.arxiv_2412_01805.isHermitian_mem_relaxedOrbitalRDMs_iff_eigenvalues₀`,
  `Papers.arxiv_2412_01805.mem_spectralSet_iff_diag_mem_relaxedOrbitalRDMs`,
  `Papers.arxiv_2412_01805.spectralSet_indep_twoM`.
* `Papers.arxiv_2412_01805.le_vonNeumannEntropy_of_mem_ensembleSpinStates`,
  `Papers.arxiv_2412_01805.vonNeumannEntropy_le_of_mem_ensembleSpinStates`.
* `Papers.arxiv_2412_01805.sup_relaxedOrbitalRDMs_diag_eq_top_sum`.
* `Papers.arxiv_2412_01805.mem_spectralSet_iff_mem_spectralPolytopeVRep`,
  `Papers.arxiv_2412_01805.mem_orderedSpectralSet_iff_mem_spectralPolytopeVRep`.

## Source correspondence

* `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`), Section 2.2
  (entropy bound `S(Γ) ≥ S(Γ')`, `w-spin-v5quantum.tex:269,279`, Figure 2
  at `w-spin-v5quantum.tex:287`, `\Sigma_{N,S}(\bd w)`), Section 3.1
  (`w-spin-v5quantum.tex:336`, `M`-independence), and Section 3.2.

## Formalization Notes

None in this module; see `ConfigurationPoset.lean`.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2412_01805

open Finset

section ZeroPadWeights

/-- Zero-pad a length-`r` weight vector `w : Fin r → ℝ` to length `D` (`r ≤ D`). -/
def zeroPadWeights {r D : ℕ} (_hr : r ≤ D) (w : Fin r → ℝ) : Fin D → ℝ :=
  fun k ↦ if hk : k.1 < r then w ⟨k.1, hk⟩ else 0

/-- Definitional expansion of `zeroPadWeights`. -/
theorem zeroPadWeights_def {r D : ℕ} (hr : r ≤ D) (w : Fin r → ℝ) :
    zeroPadWeights hr w = fun k ↦ if hk : k.1 < r then w ⟨k.1, hk⟩ else 0 := by
  rfl

/-- Coordinate evaluation of `zeroPadWeights`. -/
@[simp, grind =]
theorem zeroPadWeights_apply {r D : ℕ} (hr : r ≤ D) (w : Fin r → ℝ) (k : Fin D) :
    zeroPadWeights hr w k = if hk : k.1 < r then w ⟨k.1, hk⟩ else 0 := by
  rfl

/-- Evaluation of `zeroPadWeights` on indices `< r`. -/
theorem zeroPadWeights_apply_lt {r D : ℕ} (hr : r ≤ D) (w : Fin r → ℝ) (k : Fin D)
    (hk : k.1 < r) :
    zeroPadWeights hr w k = w ⟨k.1, hk⟩ := by
  rw [zeroPadWeights_apply]
  split_ifs
  rfl

/-- Evaluation of `zeroPadWeights` on indices `≥ r`. -/
theorem zeroPadWeights_apply_ge {r D : ℕ} (hr : r ≤ D) (w : Fin r → ℝ) (k : Fin D)
    (hk : r ≤ k.1) :
    zeroPadWeights hr w k = 0 := by
  rw [zeroPadWeights_apply]
  split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

/-- Zero-padding preserves antitonicity when `w` is nonnegative and antitone. -/
theorem zeroPadWeights_antitone {r D : ℕ} (hr : r ≤ D) {w : Fin r → ℝ} (hw : Antitone w)
    (hw0 : ∀ J : Fin r, 0 ≤ w J) :
    Antitone (zeroPadWeights hr w) := by
  intro i j hij
  rw [zeroPadWeights_apply, zeroPadWeights_apply]
  split_ifs with hj hi
  · exact hw (Fin.le_def.mpr hij)
  · exfalso
    have : i.1 ≤ j.1 := Fin.le_def.mp hij
    omega
  · exact hw0 _
  · exact le_rfl

/-- Zero-padding preserves nonnegativity. -/
theorem zeroPadWeights_nonneg {r D : ℕ} (hr : r ≤ D) {w : Fin r → ℝ}
    (hw0 : ∀ J : Fin r, 0 ≤ w J) (k : Fin D) :
    0 ≤ zeroPadWeights hr w k := by
  rw [zeroPadWeights_apply]
  split_ifs with hk
  · exact hw0 ⟨k.1, hk⟩
  · exact le_rfl

/-- Pairing any `f : Fin D → ℝ` with `zeroPadWeights hr w` restricts the sum to `Fin r`. -/
theorem sum_zeroPadWeights_mul {r D : ℕ} (hr : r ≤ D) (w : Fin r → ℝ) (f : Fin D → ℝ) :
    ∑ k : Fin D, zeroPadWeights hr w k * f k =
      ∑ J : Fin r, w J * f ⟨J.1, lt_of_lt_of_le J.2 hr⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin D)) (fun k ↦ k.1 < r)]
  have hzero :
      ∑ k ∈ Finset.univ.filter (fun k : Fin D ↦ ¬ k.1 < r), zeroPadWeights hr w k * f k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zeroPadWeights_apply_ge hr w k (not_lt.mp (Finset.mem_filter.mp hk).2), zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
    (fun J _ ↦ ⟨⟨J.1, lt_of_lt_of_le J.2 hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2⟩, Fin.ext rfl⟩)
    (fun k hk ↦ by
      have hk_lt : k.1 < r := (Finset.mem_filter.mp hk).2
      rw [zeroPadWeights_apply_lt hr w k hk_lt])

/-- The total weight sum is preserved by `zeroPadWeights`. -/
theorem sum_zeroPadWeights_eq {r D : ℕ} (hr : r ≤ D) (w : Fin r → ℝ) :
    ∑ k : Fin D, zeroPadWeights hr w k = ∑ J : Fin r, w J := by
  simpa only [mul_one] using sum_zeroPadWeights_mul hr w (fun _ ↦ 1)

end ZeroPadWeights

section SpectralSets

/-- The orbital 1RDM spectral set `\Sigma_{N,S}(\bd w)` (`Eq. (21)` / `§2.2`), consisting of all
coordinate permutations of eigenvalues of matrices in
`relaxedOrbitalRDMs ... (zeroPadWeights hr w)`. -/
noncomputable def spectralSet (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (r : ℕ)
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d)) (w : Fin r → ℝ) :
    Set (Fin d → ℝ) :=
  { lam | ∃ γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w),
      ∃ hγ : γ.IsHermitian, ∃ σ : Equiv.Perm (Fin d),
        lam = hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm ∘ σ }

/-- Definitional expansion of `spectralSet`. -/
theorem spectralSet_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (r : ℕ)
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d)) (w : Fin r → ℝ) :
    spectralSet N twoS twoM d hlo hhi hpar r hr w =
      { lam | ∃ γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w),
          ∃ hγ : γ.IsHermitian, ∃ σ : Equiv.Perm (Fin d),
            lam = hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm ∘ σ } := by
  rfl

/-- Membership characterization for `spectralSet`. -/
@[simp, grind =]
theorem mem_spectralSet_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {r : ℕ} {hr : r ≤ Fintype.card (SpinConfigState N twoS d)} {w : Fin r → ℝ}
    {lam : Fin d → ℝ} :
    lam ∈ spectralSet N twoS twoM d hlo hhi hpar r hr w ↔
      ∃ γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w),
        ∃ hγ : γ.IsHermitian, ∃ σ : Equiv.Perm (Fin d),
          lam = hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm ∘ σ :=
  Iff.rfl

/-- The ordered orbital 1RDM spectral set `\Sigma^{\downarrow}_{N,S}(\bd w)` (`§2.2`, Fig. 2). -/
noncomputable def orderedSpectralSet (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (r : ℕ)
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d)) (w : Fin r → ℝ) :
    Set (Fin d → ℝ) :=
  { lam | ∃ γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w),
      ∃ hγ : γ.IsHermitian, lam = hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm }

/-- Definitional expansion of `orderedSpectralSet`. -/
theorem orderedSpectralSet_def (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (r : ℕ)
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d)) (w : Fin r → ℝ) :
    orderedSpectralSet N twoS twoM d hlo hhi hpar r hr w =
      { lam | ∃ γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w),
          ∃ hγ : γ.IsHermitian, lam = hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm } := by
  rfl

/-- Membership characterization for `orderedSpectralSet`. -/
@[simp, grind =]
theorem mem_orderedSpectralSet_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {r : ℕ} {hr : r ≤ Fintype.card (SpinConfigState N twoS d)} {w : Fin r → ℝ}
    {lam : Fin d → ℝ} :
    lam ∈ orderedSpectralSet N twoS twoM d hlo hhi hpar r hr w ↔
      ∃ γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w),
        ∃ hγ : γ.IsHermitian, lam = hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm :=
  Iff.rfl

private lemma isHermitian_diagonal_ofReal {m : Type*} [DecidableEq m] (v : m → ℝ) :
    (Matrix.diagonal fun i ↦ (v i : ℂ)).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp [RCLike.star_def])

private lemma eigenvalues₀_diagonal_fin {d : ℕ} (v : Fin d → ℝ) :
    (isHermitian_diagonal_ofReal v).eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm =
      TauCeti.decSort v := by
  let c : Fin (Fintype.card (Fin d)) ≃ Fin d := finCongr (Fintype.card_fin d)
  let σ := Tuple.sortDesc v
  let b := (EuclideanSpace.basisFun (Fin d) ℂ).reindex (c.trans σ).symm
  have hb : ∀ j : Fin (Fintype.card (Fin d)),
      (Matrix.diagonal fun i ↦ (v i : ℂ)).toEuclideanLin (b j) =
        (((TauCeti.decSort v ∘ c) j : ℝ) : ℂ) • b j := fun j ↦ by
    rw [show b j = EuclideanSpace.single (σ (c j)) (1 : ℂ) by
      simp [b, EuclideanSpace.basisFun_apply], EuclideanSpace.single]
    ext a
    simp only [Matrix.toLpLin_apply, PiLp.ofLp_single, PiLp.toLp_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.diagonal_mulVec_single, mul_one, Pi.single_apply,
      TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply, σ]
    split_ifs <;> simp
  have hanti : Antitone (TauCeti.decSort v ∘ c) := fun i j hij ↦
    TauCeti.decSort_antitone v (Fin.le_def.mpr hij)
  have heig := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonal_ofReal v))
    finrank_euclideanSpace b hanti hb
  change (isHermitian_diagonal_ofReal v).eigenvalues₀ = TauCeti.decSort v ∘ c at heig
  rw [heig]
  ext i
  simp [c]

private lemma eigenvalues₀_comp_symm_antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    Antitone (hA.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm) := fun _ _ hij ↦
  hA.eigenvalues₀_antitone (Fin.le_def.mpr hij)

private lemma exists_unitaryGroup_eq_conj_diagonal_eigenvalues₀ {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      A = U * Matrix.diagonal
        (fun i : Fin d ↦ ((hA.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm) i : ℂ)) *
        star U := by
  let c : Fin (Fintype.card (Fin d)) ≃ Fin d := finCongr (Fintype.card_fin d)
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let π : Equiv.Perm (Fin d) := e.symm.trans c
  let P : Matrix (Fin d) (Fin d) ℂ := π.permMatrix ℂ
  have hP : P ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    refine Matrix.ext fun i j ↦ ?_
    simp [P, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, eq_comm]
  have hP_entry (a b : Fin d) : P a b = if π a = b then (1 : ℂ) else 0 := by
    simp [P, eq_comm]
  have hdiag : Matrix.diagonal (fun i : Fin d ↦ (hA.eigenvalues i : ℂ)) =
      P * Matrix.diagonal (fun i : Fin d ↦ ((hA.eigenvalues₀ ∘ c.symm) i : ℂ)) * star P := by
    refine Matrix.ext fun i j ↦ ?_
    have hval : hA.eigenvalues i = (hA.eigenvalues₀ ∘ c.symm) (π i) := by
      have hk := hA.eigenvalues_apply_equivOfCardEq (e.symm i)
      simp only [Function.comp_apply, π, Equiv.trans_apply, c.symm_apply_apply]
      simpa [e] using hk
    simp only [Matrix.mul_apply, Matrix.star_apply, hP_entry]
    rw [Finset.sum_eq_single (π i)]
    · by_cases hij : i = j
      · subst hij; simp [hval]
      · simp [Matrix.diagonal_apply_ne _ hij, Ne.symm (π.injective.ne hij)]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  refine ⟨hA.eigenvectorUnitary * P, Submonoid.mul_mem _ hA.eigenvectorUnitary.2 hP, ?_⟩
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  conv_lhs => rw [hs]
  rw [Function.comp_def, show (fun i ↦ RCLike.ofReal (hA.eigenvalues i)) =
    fun i ↦ (hA.eigenvalues i : ℂ) from rfl, hdiag, star_mul]
  simp only [Matrix.mul_assoc]
  rfl

private lemma mem_relaxedOrbitalRDMs_iff_of_same_eigenvalues₀ {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ}
    {A B : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (heig : hA.eigenvalues₀ = hB.eigenvalues₀) :
    A ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w ↔
      B ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w := by
  obtain ⟨U, hU, hAU⟩ := exists_unitaryGroup_eq_conj_diagonal_eigenvalues₀ hA
  obtain ⟨V, hV, hBV⟩ := exists_unitaryGroup_eq_conj_diagonal_eigenvalues₀ hB
  let D₀ := Matrix.diagonal
    (fun i : Fin d ↦ ((hA.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm) i : ℂ))
  have hD_A : A = U * D₀ * star U := hAU
  have hD_B : B = V * D₀ * star V := by simpa [D₀, heig] using hBV
  have hiff (M Q : Matrix (Fin d) (Fin d) ℂ) (hQ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ) :
      Q * M * star Q ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w ↔
        M ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar w :=
    unitary_conj_mem_relaxedOrbitalRDMs_iff ⟨Q, hQ⟩ M
  rw [hD_A, hD_B, hiff D₀ U hU, hiff D₀ V hV]

/-- `spectralSet` is invariant under coordinate permutations. -/
theorem comp_perm_mem_spectralSet_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {r : ℕ} {hr : r ≤ Fintype.card (SpinConfigState N twoS d)} {w : Fin r → ℝ}
    (σ : Equiv.Perm (Fin d)) {lam : Fin d → ℝ} :
    lam ∘ σ ∈ spectralSet N twoS twoM d hlo hhi hpar r hr w ↔
      lam ∈ spectralSet N twoS twoM d hlo hhi hpar r hr w := by
  rw [mem_spectralSet_iff, mem_spectralSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, hH, τ, hlam⟩
    refine ⟨γ, hγ, hH, τ * σ⁻¹, ?_⟩
    ext i
    have hi := congr_fun hlam (σ⁻¹ i)
    simpa [Function.comp_apply] using hi
  · rintro ⟨γ, hγ, hH, τ, hlam⟩
    refine ⟨γ, hγ, hH, τ * σ, ?_⟩
    rw [hlam]
    rfl

/-- `TauCeti.decSort lam` lies in `spectralSet` iff `lam` does. -/
theorem decSort_mem_spectralSet_iff {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {r : ℕ} {hr : r ≤ Fintype.card (SpinConfigState N twoS d)} {w : Fin r → ℝ}
    {lam : Fin d → ℝ} :
    TauCeti.decSort lam ∈ spectralSet N twoS twoM d hlo hhi hpar r hr w ↔
      lam ∈ spectralSet N twoS twoM d hlo hhi hpar r hr w := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort lam
  constructor
  · intro hmem
    rw [hσ] at hmem
    exact (comp_perm_mem_spectralSet_iff σ).mp hmem
  · intro hmem
    rw [hσ]
    exact (comp_perm_mem_spectralSet_iff σ).mpr hmem

/-- By `U(d)` invariance, `lam ∈ spectralSet` iff the diagonal matrix with entries
`TauCeti.decSort lam` lies in `relaxedOrbitalRDMs ... (zeroPadWeights hr w)`. -/
theorem mem_spectralSet_iff_diag_mem_relaxedOrbitalRDMs {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {r : ℕ} {hr : r ≤ Fintype.card (SpinConfigState N twoS d)} {w : Fin r → ℝ}
    {lam : Fin d → ℝ} :
    lam ∈ spectralSet N twoS twoM d hlo hhi hpar r hr w ↔
      Matrix.diagonal (fun i : Fin d ↦ ((TauCeti.decSort lam i : ℝ) : ℂ)) ∈
        relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w) := by
  let c : Fin (Fintype.card (Fin d)) ≃ Fin d := finCongr (Fintype.card_fin d)
  let D_lam : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun i ↦ ((TauCeti.decSort lam i : ℝ) : ℂ)
  have hD_herm : D_lam.IsHermitian := isHermitian_diagonal_ofReal _
  have hD_eig : hD_herm.eigenvalues₀ ∘ c.symm = TauCeti.decSort lam := by
    rw [eigenvalues₀_diagonal_fin, TauCeti.decSort_decSort]
  rw [mem_spectralSet_iff]
  constructor
  · rintro ⟨γ, hγ, hH, σ, rfl⟩
    have hcomp : hH.eigenvalues₀ ∘ c.symm = hD_herm.eigenvalues₀ ∘ c.symm := by
      rw [hD_eig,
        show hH.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm ∘ σ =
          (hH.eigenvalues₀ ∘ c.symm) ∘ σ from rfl,
        TauCeti.decSort_comp_perm,
        TauCeti.decSort_eq_self_of_antitone (eigenvalues₀_comp_symm_antitone hH)]
    have heig : hH.eigenvalues₀ = hD_herm.eigenvalues₀ := by
      funext k
      have hk := congr_fun hcomp (c k)
      simpa only [Function.comp_apply, c.symm_apply_apply] using hk
    exact (mem_relaxedOrbitalRDMs_iff_of_same_eigenvalues₀ hH hD_herm heig).mp hγ
  · intro hD_mem
    refine ⟨D_lam, hD_mem, hD_herm, (Tuple.sortDesc lam)⁻¹, ?_⟩
    rw [← Function.comp_assoc, hD_eig, TauCeti.decSort_eq_comp_sortDesc]
    ext i
    simp

/-- For any Hermitian matrix `γ`, `γ ∈ relaxedOrbitalRDMs ... (zeroPadWeights hr w)` iff its
ordered spectrum `hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm` belongs to
`spectralSet ... w`. -/
theorem isHermitian_mem_relaxedOrbitalRDMs_iff_eigenvalues₀ {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {r : ℕ} {hr : r ≤ Fintype.card (SpinConfigState N twoS d)} {w : Fin r → ℝ}
    {γ : Matrix (Fin d) (Fin d) ℂ} (hγ : γ.IsHermitian) :
    γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w) ↔
      hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm ∈
        spectralSet N twoS twoM d hlo hhi hpar r hr w := by
  let c : Fin (Fintype.card (Fin d)) ≃ Fin d := finCongr (Fintype.card_fin d)
  rw [mem_spectralSet_iff_diag_mem_relaxedOrbitalRDMs]
  let D_eig : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal fun i : Fin d ↦ ((TauCeti.decSort (hγ.eigenvalues₀ ∘ c.symm) i : ℝ) : ℂ)
  have hD_herm : D_eig.IsHermitian := isHermitian_diagonal_ofReal _
  have hD_eig : hD_herm.eigenvalues₀ ∘ c.symm = hγ.eigenvalues₀ ∘ c.symm := by
    rw [eigenvalues₀_diagonal_fin, TauCeti.decSort_decSort,
      TauCeti.decSort_eq_self_of_antitone (eigenvalues₀_comp_symm_antitone hγ)]
  have heig : hD_herm.eigenvalues₀ = hγ.eigenvalues₀ := by
    funext k
    have hk := congr_fun hD_eig (c k)
    simpa only [Function.comp_apply, c.symm_apply_apply] using hk
  exact mem_relaxedOrbitalRDMs_iff_of_same_eigenvalues₀ hγ hD_herm heig.symm

/-- General `relaxedOrbitalRDMs` membership characterization via Hermiticity and `spectralSet`. -/
theorem mem_relaxedOrbitalRDMs_iff_eigenvalues₀ {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    {hlo : -(twoS : ℤ) ≤ twoM} {hhi : twoM ≤ (twoS : ℤ)} {hpar : Even ((twoS : ℤ) - twoM)}
    {r : ℕ} {hr : r ≤ Fintype.card (SpinConfigState N twoS d)} {w : Fin r → ℝ}
    {γ : Matrix (Fin d) (Fin d) ℂ} :
    γ ∈ relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w) ↔
      ∃ hγ : γ.IsHermitian,
        hγ.eigenvalues₀ ∘ (finCongr (Fintype.card_fin d)).symm ∈
          spectralSet N twoS twoM d hlo hhi hpar r hr w :=
  ⟨fun h ↦ let hγ := isHermitian_of_mem_relaxedOrbitalRDMs h
      ⟨hγ, (isHermitian_mem_relaxedOrbitalRDMs_iff_eigenvalues₀ hγ).mp h⟩,
    fun ⟨hγ, hspec⟩ ↦ (isHermitian_mem_relaxedOrbitalRDMs_iff_eigenvalues₀ hγ).mpr hspec⟩

/-- `orderedSpectralSet` is the intersection of `spectralSet` with the fundamental antitone cone.
-/
theorem orderedSpectralSet_eq_spectralSet_inter_antitone (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (r : ℕ)
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d)) (w : Fin r → ℝ) :
    orderedSpectralSet N twoS twoM d hlo hhi hpar r hr w =
      spectralSet N twoS twoM d hlo hhi hpar r hr w ∩ { lam | Antitone lam } := by
  ext lam
  rw [mem_orderedSpectralSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, hH, rfl⟩
    exact ⟨(mem_spectralSet_iff).mpr ⟨γ, hγ, hH, 1, rfl⟩, eigenvalues₀_comp_symm_antitone hH⟩
  · rintro ⟨hspec, hanti⟩
    have hdiag := mem_spectralSet_iff_diag_mem_relaxedOrbitalRDMs.mp hspec
    rw [TauCeti.decSort_eq_self_of_antitone hanti] at hdiag
    refine ⟨Matrix.diagonal (fun i : Fin d ↦ (lam i : ℂ)), hdiag,
      isHermitian_diagonal_ofReal lam, ?_⟩
    rw [eigenvalues₀_diagonal_fin, TauCeti.decSort_eq_self_of_antitone hanti]

/-- **`M`-independence of `spectralSet` (`§2.2`, `§3.1`)**: `\Sigma_{N,S}(\bd w)` is independent
of the magnetization `twoM`. -/
theorem spectralSet_indep_twoM (N twoS : ℕ) (twoM twoM' : ℤ) (d : ℕ)
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (hlo' : -(twoS : ℤ) ≤ twoM') (hhi' : twoM' ≤ (twoS : ℤ))
    (hpar' : Even ((twoS : ℤ) - twoM')) (r : ℕ)
    (hr : r ≤ Fintype.card (SpinConfigState N twoS d)) (w : Fin r → ℝ) :
    spectralSet N twoS twoM d hlo hhi hpar r hr w =
      spectralSet N twoS twoM' d hlo' hhi' hpar' r hr w := by
  ext lam
  simp only [mem_spectralSet_iff,
    relaxedOrbitalRDMs_indep_twoM N twoS twoM twoM' d hlo hhi hpar hlo' hhi' hpar']

/-- **Entropy lower bound on `ensembleSpinStates` (`§2.2`, `Eq. (17)`, Fig. 2)**: any ensemble
state `Γ ∈ \bar{\mathcal{E}}^N_{S,M}(\bd w)` has von Neumann entropy at least that of `\bd w`. -/
theorem le_vonNeumannEntropy_of_mem_ensembleSpinStates {N twoS d : ℕ}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ} (hw : ∀ k, 0 ≤ w k)
    {Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ}
    (hΓ : Γ ∈ ensembleSpinStates N twoS d w) :
    ∑ k, Real.negMulLog (w k) ≤ Γ.vonNeumannEntropy := by
  rw [ensembleSpinStates_def] at hΓ
  exact Matrix.le_vonNeumannEntropy_of_mem_majorizedHermitianSet hΓ hw

/-- **Entropy monotonicity under spectral majorization (`w-spin-v5quantum.tex:266`)**: every
`Γ ∈ ensembleSpinStates N twoS d w` has von Neumann entropy at least as large as any
fixed-spectrum state `Γ₀ ∈ pureSpinStates N twoS d w`. -/
theorem vonNeumannEntropy_le_of_mem_ensembleSpinStates {N twoS d : ℕ}
    {w : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ} (hw : ∀ k, 0 ≤ w k)
    {Γ₀ Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ}
    (hΓ₀ : Γ₀ ∈ pureSpinStates N twoS d w) (hΓ : Γ ∈ ensembleSpinStates N twoS d w) :
    Γ₀.vonNeumannEntropy ≤ Γ.vonNeumannEntropy := by
  rw [pureSpinStates_def] at hΓ₀
  rw [Matrix.vonNeumannEntropy_eq_of_mem_isoSpectralHermitianSet hΓ₀]
  exact le_vonNeumannEntropy_of_mem_ensembleSpinStates hw hΓ

end SpectralSets

section EquivalenceTheorem

private lemma re_trace_diagonal_mul_sectorOrbitalRDMLin {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ)) (hpar : Even ((twoS : ℤ) - twoM))
    (η : Fin d → ℝ) (Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ) :
    RCLike.re ((Matrix.diagonal (fun i : Fin d ↦ (η i : ℂ)) *
        sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ).trace) =
      RCLike.re (((∑ i : Fin d, (η i : ℂ) • sectorUGenMat N twoS twoM d hlo hhi hpar i i) *
        Γ).trace) := by
  congr 1
  calc (Matrix.diagonal (fun i : Fin d ↦ (η i : ℂ)) *
          sectorOrbitalRDMLin N twoS twoM d hlo hhi hpar Γ).trace
      = ∑ i : Fin d,
          (η i : ℂ) * (sectorUGenMat N twoS twoM d hlo hhi hpar i i * Γ).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
            sectorOrbitalRDMLin_apply, sectorOrbitalRDM_apply]
    _ = ∑ i : Fin d, ((η i : ℂ) • sectorUGenMat N twoS twoM d hlo hhi hpar i i * Γ).trace := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = ((∑ i : Fin d, (η i : ℂ) • sectorUGenMat N twoS twoM d hlo hhi hpar i i) * Γ).trace := by
          rw [Finset.sum_mul, Matrix.trace_sum]

/-- **Exact support-function formula for diagonal orbital Hamiltonians on `relaxedOrbitalRDMs`**
(`§3.1`, `Eq. (22)` / `h_l = ∑ η_i E_{ii}`): for nonnegative antitone weights `w`, any real vector
`η : Fin d → ℝ`, and `e := Fintype.equivOfCardEq (Fintype.card_fin _)`, the supremum of
`RCLike.re (diag(η) * γ).trace` over `γ ∈ relaxedOrbitalRDMs ... (zeroPadWeights hr w)` equals the
`w`-weighted sum of the top `r` diagonal Hamiltonian eigenvalues. -/
theorem sup_relaxedOrbitalRDMs_diag_eq_top_sum {N twoS : ℕ} (twoM : ℤ) {d r : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J : Fin r, 0 ≤ w J) (η : Fin d → ℝ) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (SpinConfigState N twoS d)))
    sSup ((fun γ : Matrix (Fin d) (Fin d) ℂ ↦
        RCLike.re ((Matrix.diagonal (fun i : Fin d ↦ (η i : ℂ)) * γ).trace)) ''
        relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w)) =
      ∑ J : Fin r, w J *
        TauCeti.decSort
          (fun k : Fin (Fintype.card (SpinConfigState N twoS d)) ↦
            ∑ i : Fin d, η i * (e k).1.1.occVec i)
          ⟨J.1, lt_of_lt_of_le J.2 hr⟩ := by
  intro e
  let H : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ :=
    ∑ i : Fin d, (η i : ℂ) • sectorUGenMat N twoS twoM d hlo hhi hpar i i
  let f : Fin (Fintype.card (SpinConfigState N twoS d)) → ℝ :=
    fun k ↦ ∑ i : Fin d, η i * (e k).1.1.occVec i
  have hH_diag : H = Matrix.diagonal (fun s ↦ (f (e.symm s) : ℂ)) := by
    rw [show H = ∑ i : Fin d, (η i : ℂ) • sectorUGenMat N twoS twoM d hlo hhi hpar i i from rfl,
      sum_smul_sectorUGenMat_diag]
    refine Matrix.ext fun s t ↦ ?_
    by_cases hst : s = t
    · subst hst; simp [f, e.apply_symm_apply]
    · simp [hst]
  have hH_mem : H ∈ Matrix.isoSpectralHermitianSet ℂ (SpinConfigState N twoS d) f := by
    rw [Matrix.mem_isoSpectralHermitianSet_iff_exists_unitaryGroup]
    refine ⟨1, (1 : Matrix.unitaryGroup (SpinConfigState N twoS d) ℂ).2, ?_⟩
    simpa [e] using hH_diag
  rcases (Matrix.mem_isoSpectralHermitianSet_iff.mp hH_mem) with ⟨hH, hH_eig⟩
  have himg :
      (fun γ : Matrix (Fin d) (Fin d) ℂ ↦
          RCLike.re ((Matrix.diagonal (fun i : Fin d ↦ (η i : ℂ)) * γ).trace)) ''
          relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w) =
        (fun Γ : Matrix (SpinConfigState N twoS d) (SpinConfigState N twoS d) ℂ ↦
          RCLike.re ((H * Γ).trace)) ''
          Matrix.majorizedHermitianSet ℂ (SpinConfigState N twoS d) (zeroPadWeights hr w) := by
    rw [relaxedOrbitalRDMs_def, ensembleSpinStates_def, ← Set.image_comp]
    refine Set.image_congr fun Γ _ ↦ ?_
    exact re_trace_diagonal_mul_sectorOrbitalRDMLin hlo hhi hpar η Γ
  rw [himg, hH.sSup_re_trace_mul_majorized (zeroPadWeights_antitone hr hw hw0), hH_eig]
  exact sum_zeroPadWeights_mul hr w (TauCeti.decSort f)

private lemma exists_hermitian_re_trace_eq_strongDual {d : ℕ}
    (l : StrongDual ℝ (Fin d → Fin d → ℂ)) :
    let eMat : Matrix (Fin d) (Fin d) ℂ ≃ₜ (Fin d → Fin d → ℂ) :=
      { toFun := fun M i j ↦ M i j
        invFun := Matrix.of
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j
        continuous_invFun := continuous_matrix fun i j ↦
          (continuous_apply j).comp (continuous_apply i) }
    ∃ A : Matrix (Fin d) (Fin d) ℂ, A.IsHermitian ∧
      ∀ γ : Matrix (Fin d) (Fin d) ℂ, γ.IsHermitian →
        l (eMat γ) = RCLike.re (A * γ).trace := by
  intro eMat
  let E1 (i j : Fin d) : Fin d → Fin d → ℂ := Pi.single i (Pi.single j (1 : ℂ))
  let EI (i j : Fin d) : Fin d → Fin d → ℂ := Pi.single i (Pi.single j Complex.I)
  let B : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j i ↦ ⟨l (E1 i j), -l (EI i j)⟩
  let A : Matrix (Fin d) (Fin d) ℂ := ((1 / 2 : ℝ) : ℂ) • (B + Bᴴ)
  have hB_eq : ∀ M : Matrix (Fin d) (Fin d) ℂ, l (eMat M) = RCLike.re (B * M).trace := by
    intro M
    have hM_exp : eMat M =
        ∑ i : Fin d, ∑ j : Fin d, ((M i j).re • E1 i j + (M i j).im • EI i j) := by
      ext a b
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul]
      rw [Finset.sum_eq_single a
          (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by simp [E1, EI, hia.symm])
          (fun h ↦ absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single b
          (fun j _ hjb ↦ by simp [E1, EI, hjb.symm])
          (fun h ↦ absurd (Finset.mem_univ b) h)]
      simp only [E1, EI, Pi.single_eq_same, mul_one]
      exact (Complex.re_add_im (M a b)).symm
    have hl : l (eMat M) =
        ∑ i : Fin d, ∑ j : Fin d, ((M i j).re * l (E1 i j) + (M i j).im * l (EI i j)) := by
      conv_lhs => rw [hM_exp]
      simp only [map_sum, map_add, map_smul, smul_eq_mul]
    have htr : RCLike.re (B * M).trace =
        ∑ i : Fin d, ∑ j : Fin d, ((M i j).re * l (E1 i j) + (M i j).im * l (EI i j)) := by
      change (∑ j : Fin d, (B * M) j j).re = _
      simp only [Matrix.mul_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, B, Matrix.of_apply]
      ring
    exact hl.trans htr.symm
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  refine ⟨A, hA_herm, fun γ hγ ↦ ?_⟩
  have hskew : ((Bᴴ * γ).trace).re = ((B * γ).trace).re := by
    calc ((Bᴴ * γ).trace).re
        = (star (Bᴴ * γ).trace).re := (Complex.conj_re _).symm
      _ = (((Bᴴ * γ)ᴴ).trace).re := by rw [← Matrix.trace_conjTranspose]
      _ = ((γᴴ * B).trace).re := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = ((γ * B).trace).re := by rw [hγ.eq]
      _ = ((B * γ).trace).re := by rw [Matrix.trace_mul_comm]
  have hhalf : RCLike.re (A * γ).trace = RCLike.re (B * γ).trace := by
    change ((A * γ).trace).re = ((B * γ).trace).re
    rw [show A * γ = ((1 / 2 : ℝ) : ℂ) • (B * γ + Bᴴ * γ) by
      simp only [A, Matrix.smul_mul, Matrix.add_mul]]
    rw [Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re]
    linarith [hskew]
  rw [hhalf, hB_eq]

/-- **Main spectral-polytope equivalence (`§3.1–3.2`, `Eq. (21)` vs. `Eq. (32)` /
`w-spin-v5quantum.tex:427`)**:
the relaxed orbital 1RDM spectral set `\Sigma_{N,S}(\bd w)` coincides identically with the
permutohedral vertex polytope `spectralPolytopeVRep N twoS d r w`. -/
theorem mem_spectralSet_iff_mem_spectralPolytopeVRep {N twoS : ℕ} (twoM : ℤ) {d r : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    (_hd_ne : Nonempty (Fin d)) {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J)
    {lam : Fin d → ℝ} :
    lam ∈ spectralSet N twoS twoM d hlo hhi hpar r hr w ↔
      lam ∈ spectralPolytopeVRep N twoS d r w := by
  let c : Fin (Fintype.card (Fin d)) ≃ Fin d := finCongr (Fintype.card_fin d)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (SpinConfigState N twoS d)))
  rw [mem_spectralSet_iff_diag_mem_relaxedOrbitalRDMs,
    mem_spectralPolytopeVRep_iff_antitone_support e hr hw hw0]
  let γ₀ : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.diagonal (fun i : Fin d ↦ ((TauCeti.decSort lam i : ℝ) : ℂ))
  have hγ₀_herm : γ₀.IsHermitian := isHermitian_diagonal_ofReal _
  have hγ₀_eig : hγ₀_herm.eigenvalues₀ ∘ c.symm = TauCeti.decSort lam := by
    rw [eigenvalues₀_diagonal_fin, TauCeti.decSort_decSort]
  have hdiag_pair (η : Fin d → ℝ) :
      RCLike.re ((Matrix.diagonal (fun i : Fin d ↦ (η i : ℂ)) * γ₀).trace) =
        ∑ i : Fin d, η i * TauCeti.decSort lam i := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  constructor
  · intro hγ₀ η _
    rw [← hdiag_pair η, ← sup_relaxedOrbitalRDMs_diag_eq_top_sum twoM hlo hhi hpar hr hw hw0 η]
    have hcont : Continuous fun γ : Matrix (Fin d) (Fin d) ℂ ↦
        RCLike.re ((Matrix.diagonal (fun i : Fin d ↦ (η i : ℂ)) * γ).trace) :=
      RCLike.continuous_re.comp
        (Continuous.matrix_trace (Continuous.matrix_mul continuous_const continuous_id))
    refine le_csSup
      (((isCompact_relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar
        (zeroPadWeights hr w)).image hcont).bddAbove)
      ⟨γ₀, hγ₀, rfl⟩
  · intro hsup
    let eMat : Matrix (Fin d) (Fin d) ℂ ≃ₜ (Fin d → Fin d → ℂ) :=
      { toFun := fun M i j ↦ M i j
        invFun := Matrix.of
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_apply_apply i j
        continuous_invFun := continuous_matrix fun i j ↦
          (continuous_apply j).comp (continuous_apply i) }
    let eLin : Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℝ] (Fin d → Fin d → ℂ) :=
      { toFun := fun M i j ↦ M i j
        invFun := Matrix.of
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let L := relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar (zeroPadWeights hr w)
    let C : Set (Fin d → Fin d → ℂ) := eMat '' L
    have hC_ne : C.Nonempty := (relaxedOrbitalRDMs_nonempty N twoS twoM d hlo hhi hpar _).image _
    have hC_conv : Convex ℝ C := by
      change Convex ℝ (eLin.toLinearMap '' L)
      exact (convex_relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar _).linear_image _
    have hC_cpt : IsCompact C :=
      (isCompact_relaxedOrbitalRDMs N twoS twoM d hlo hhi hpar _).image eMat.continuous
    have heMat_mem : eMat γ₀ ∈ C := by
      rw [Convex.mem_iff_forall_dual_le_sup_of_isCompact hC_ne hC_conv hC_cpt]
      intro l
      obtain ⟨A, hA, hl_eq⟩ := exists_hermitian_re_trace_eq_strongDual l
      obtain ⟨U, hU, hAU⟩ := exists_unitaryGroup_eq_conj_diagonal_eigenvalues₀ hA
      let η : Fin d → ℝ := hA.eigenvalues₀ ∘ c.symm
      have hη : Antitone η := eigenvalues₀_comp_symm_antitone hA
      have hleft : l (eMat γ₀) ≤ ∑ i : Fin d, η i * TauCeti.decSort lam i := by
        rw [hl_eq γ₀ hγ₀_herm]
        have hbound := hA.re_trace_mul_le_sum_eigenvalues₀_mul_eigenvalues₀ hγ₀_herm
        rw [← Equiv.sum_comp c.symm] at hbound
        have heq_sum : ∑ i : Fin d, hA.eigenvalues₀ (c.symm i) * hγ₀_herm.eigenvalues₀ (c.symm i) =
            ∑ i : Fin d, η i * TauCeti.decSort lam i :=
          Finset.sum_congr rfl fun i _ ↦ by
            change (hA.eigenvalues₀ ∘ c.symm) i * (hγ₀_herm.eigenvalues₀ ∘ c.symm) i = _
            rw [hγ₀_eig]
        exact hbound.trans_eq heq_sum
      have hcyc : ∀ γ : Matrix (Fin d) (Fin d) ℂ,
          RCLike.re (A * γ).trace =
            RCLike.re ((Matrix.diagonal (fun i : Fin d ↦ (η i : ℂ)) * (star U * γ * U)).trace) :=
        fun γ ↦ by
          congr 1
          calc (A * γ).trace
              = (U * (Matrix.diagonal (fun i : Fin d ↦ (η i : ℂ)) * (star U * γ))).trace := by
                  rw [hAU]; simp only [Matrix.mul_assoc]; rfl
            _ = (Matrix.diagonal (fun i : Fin d ↦ (η i : ℂ)) * (star U * γ) * U).trace := by
                  rw [Matrix.trace_mul_comm U]
            _ = (Matrix.diagonal (fun i : Fin d ↦ (η i : ℂ)) * (star U * γ * U)).trace := by
                  simp only [Matrix.mul_assoc]
      have himg_eq : l '' C =
          (fun γ : Matrix (Fin d) (Fin d) ℂ ↦
            RCLike.re ((Matrix.diagonal (fun i : Fin d ↦ (η i : ℂ)) * γ).trace)) '' L := by
        ext x
        constructor
        · rintro ⟨_, ⟨γ, hγL, rfl⟩, rfl⟩
          rw [hl_eq γ (isHermitian_of_mem_relaxedOrbitalRDMs hγL), hcyc γ]
          refine ⟨star U * γ * U, ?_, rfl⟩
          have hinv := (unitary_conj_mem_relaxedOrbitalRDMs_iff ⟨U, hU⟩⁻¹ γ).mpr hγL
          simpa only [Matrix.UnitaryGroup.inv_val, star_star] using hinv
        · rintro ⟨γ, hγL, rfl⟩
          refine ⟨eMat (U * γ * star U), ⟨U * γ * star U,
            (unitary_conj_mem_relaxedOrbitalRDMs_iff ⟨U, hU⟩ γ).mpr hγL, rfl⟩, ?_⟩
          rw [hl_eq _ (isHermitian_of_mem_relaxedOrbitalRDMs
              ((unitary_conj_mem_relaxedOrbitalRDMs_iff ⟨U, hU⟩ γ).mpr hγL)),
            hcyc (U * γ * star U)]
          have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
          have hconj_back : star U * (U * γ * star U) * U = γ := by
            calc star U * (U * γ * star U) * U
                = (star U * U) * γ * (star U * U) := by simp only [Matrix.mul_assoc]
              _ = γ := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
          rw [hconj_back]
      rw [himg_eq, sup_relaxedOrbitalRDMs_diag_eq_top_sum twoM hlo hhi hpar hr hw hw0 η]
      exact hleft.trans (hsup η hη)
    obtain ⟨γ₁, hγ₁L, hγ₁_eq⟩ := heMat_mem
    have hγeq : γ₁ = γ₀ := eMat.injective hγ₁_eq
    rw [hγeq] at hγ₁L
    exact hγ₁L

/-- Ordered spectral polytope equivalence: `lam ∈ orderedSpectralSet` iff `lam` is antitone and
belongs to `spectralPolytopeVRep`. -/
theorem mem_orderedSpectralSet_iff_mem_spectralPolytopeVRep {N twoS : ℕ} (twoM : ℤ) {d r : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    (hd_ne : Nonempty (Fin d)) {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J)
    {lam : Fin d → ℝ} :
    lam ∈ orderedSpectralSet N twoS twoM d hlo hhi hpar r hr w ↔
      lam ∈ spectralPolytopeVRep N twoS d r w ∧ Antitone lam := by
  rw [orderedSpectralSet_eq_spectralSet_inter_antitone, Set.mem_inter_iff,
    mem_spectralSet_iff_mem_spectralPolytopeVRep twoM hlo hhi hpar hr hd_ne hw hw0]
  exact Iff.rfl

/-- `spectralSet` is convex over `ℝ` for nonnegative antitone weights. -/
theorem convex_spectralSet {N twoS : ℕ} (twoM : ℤ) {d r : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    (hd_ne : Nonempty (Fin d)) {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J) :
    Convex ℝ (spectralSet N twoS twoM d hlo hhi hpar r hr w) := by
  have heq : spectralSet N twoS twoM d hlo hhi hpar r hr w = spectralPolytopeVRep N twoS d r w :=
    Set.ext fun _ ↦ mem_spectralSet_iff_mem_spectralPolytopeVRep twoM hlo hhi hpar hr hd_ne hw hw0
  rw [heq]
  exact spectralPolytopeVRep_convex N twoS d r w

/-- `spectralSet` is compact in `Fin d → ℝ` for nonnegative antitone weights. -/
theorem isCompact_spectralSet {N twoS : ℕ} (twoM : ℤ) {d r : ℕ}
    (hlo : -(twoS : ℤ) ≤ twoM) (hhi : twoM ≤ (twoS : ℤ))
    (hpar : Even ((twoS : ℤ) - twoM)) (hr : r ≤ Fintype.card (SpinConfigState N twoS d))
    (hd_ne : Nonempty (Fin d)) {w : Fin r → ℝ} (hw : Antitone w) (hw0 : ∀ J, 0 ≤ w J) :
    IsCompact (spectralSet N twoS twoM d hlo hhi hpar r hr w) := by
  have heq : spectralSet N twoS twoM d hlo hhi hpar r hr w = spectralPolytopeVRep N twoS d r w :=
    Set.ext fun _ ↦ mem_spectralSet_iff_mem_spectralPolytopeVRep twoM hlo hhi hpar hr hd_ne hw hw0
  rw [heq]
  exact spectralPolytopeVRep_isCompact N twoS d r w

end EquivalenceTheorem

end Papers.arxiv_2412_01805

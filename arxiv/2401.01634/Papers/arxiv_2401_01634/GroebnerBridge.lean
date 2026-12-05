module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v1), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01634.NegPolyProjection

import Mathlib.Data.Finset.Sort

/-!
# Straightening-to-Gröbner Bridge, FFLV Bases, and Minimal Gröbner Bases of $I_\lambda$

Proves Theorem 2, the FFLV ideal generator presentation $I^a(\lambda) = \langle
U(\mathfrak{n}^+) f_\alpha^{\lambda(h_\alpha)+1} \rangle$, Definition 4, Steps 1–3, Theorem 5,
and the Introductory Theorem uniformly from a bundled `StraighteningGroebnerPackage`.

## Main declarations

* `Papers.arxiv_2401_01634.fflvDegenerateGenerators`: FFLV generator set
  $\{ U(\mathfrak{n}^+) \cdot f_\alpha^{\lambda(h_\alpha)+1} \}$ of $I^a(\lambda)$.
* `Papers.arxiv_2401_01634.StraighteningGroebnerPackage`: bundled straightening and
  fundamental-weight linear independence data for an adapted triangular root system.
* `Papers.arxiv_2401_01634.StraighteningGroebnerPackage.fflvDegenerateBasis` /
  `fflvOrderedModuleBasis` / `fflvPBWModuleBasis`: Theorem 2 bases of $V^a(\lambda)$ and (for any
  fixed root ordering) of $V(\lambda)$.
* `Papers.arxiv_2401_01634.StraighteningGroebnerPackage.pbwDegenerateIdeal_eq_span_fflv`:
  FFLV ideal generator presentation $I^a(\lambda) = \langle U(\mathfrak{n}^+)
  f_\alpha^{\lambda(h_\alpha)+1} \rangle$.
* `Papers.arxiv_2401_01634.StraighteningGroebnerPackage.isMinimalPBWLeftGrobnerBasis_groebnerSet`:
  Theorem 5 and Introductory Theorem ($M_\lambda$ generates $I_\lambda$, is a minimal left PBW
  Gröbner basis of $I_\lambda$, and induces the FFLV basis of $V(\lambda)$).

## Source correspondence

* Section 1 (Introductory Theorem), Section 2.1 (Theorem 2 and ideal generators of
  $I^a(\lambda)$), Section 2.2 (Definition 4 and Theorem 5), and Section 3 (Steps 1–3) of
  `arXiv:2401.01634v1`, verified under standard Lean axioms.

## Formalization notes

* In Definition 4 (`main.tex:162`), writing $\{e_\alpha, h_\alpha - \lambda(h_\alpha) \mid \alpha
  \in R^+\}$ includes non-simple coroots when $n \ge 2$, whose PBW leading monomials duplicate
  simple coroots and violate minimality (whereas `main.tex:51` uses only simple coroots). We prove
  that `groebnerSet` (using simple coroots) is a minimal left PBW Gröbner basis generating
  $I_\lambda$, while `groebnerSetAllPosCoroots` (using all positive coroots) is a left PBW Gröbner
  basis generating $I_\lambda$.
-/

public section

namespace Papers.arxiv_2401_01634

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
open MvPolynomial (monomial homogeneousComponent IsHomogeneous lcoeff
  homogeneousComponent_isHomogeneous homogeneousComponent_eq_self homogeneousComponent_of_mem
  isHomogeneous_monomial)
open TauCeti (irreducibleQuotient irreducibleQuotientGenerator IsDominantIntegral
  positiveNilradical negativeNilradical borelSubalgebra posRoots support_subset_posRoots)
open TauCeti.UniversalEnvelopingAlgebra (representation pbwFiltration pbwFiltrationPrevious
  pbwFiltration_mono pbwFiltrationPrevious_le mul_mem_pbwFiltration map_representation)
open scoped MonomialOrder

/-- FFLV generator set $\{ U(\mathfrak{n}^+) \cdot f_\alpha^{\lambda(h_\alpha)+1} \}$ of
$I^a(\lambda) \subseteq S(\mathfrak{n}^-)$ (`main.tex:104`). -/
def fflvDegenerateGenerators {K : Type*} {L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    {b : (IsKilling.rootSystem H).Base} {PosRoot : Type*} [Fintype PosRoot] [DecidableEq PosRoot]
    {n : ℕ} (D : TriangularLieData K L H b PosRoot n) (lam : Dual K H) :
    Set (MvPolynomial PosRoot K) :=
  { p | ∃ (α : PosRoot) (k : ℕ) (xs : List (positiveNilradical H b)),
      lam ((IsKilling.rootSystem H).coroot (D.posRootEquiv α : H.root)) = (k : K) ∧
      p = xs.foldr (fun (x : positiveNilradical H b) q ↦ negDeriv D x.val q)
        (MvPolynomial.X α ^ (k + 1)) }

/-- Iterated raising-operator commutator $\partial_{\mathbf{s}} f_{\alpha_{\mathbf{s}}}^{\deg
\mathbf{s}} \in U(\mathfrak{g})$. -/
noncomputable def straighteningElem {K : Type*} {L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    {b : (IsKilling.rootSystem H).Base} {PosRoot : Type*} [Fintype PosRoot] [DecidableEq PosRoot]
    {n : ℕ} (D : TriangularLieData K L H b PosRoot n)
    (startRoot : (PosRoot →₀ ℕ) → PosRoot)
    (diffOps : (PosRoot →₀ ℕ) → List (positiveNilradical H b))
    (s : PosRoot →₀ ℕ) : _root_.UniversalEnvelopingAlgebra K L :=
  (diffOps s).foldr (fun (x : positiveNilradical H b) v ↦ adU x.val v)
    (ι K (D.rootVecF (startRoot s)) ^ expDegree s)

theorem straighteningElem_def {K : Type*} {L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    {b : (IsKilling.rootSystem H).Base} {PosRoot : Type*} [Fintype PosRoot] [DecidableEq PosRoot]
    {n : ℕ} (D : TriangularLieData K L H b PosRoot n)
    (startRoot : (PosRoot →₀ ℕ) → PosRoot)
    (diffOps : (PosRoot →₀ ℕ) → List (positiveNilradical H b))
    (s : PosRoot →₀ ℕ) :
    straighteningElem D startRoot diffOps s =
      (diffOps s).foldr (fun (x : positiveNilradical H b) v ↦ adU x.val v)
        (ι K (D.rootVecF (startRoot s)) ^ expDegree s) :=
  id rfl

/-- Pure-$\mathfrak{n}^-$ polynomial counterpart of `straighteningElem` in
`MvPolynomial PosRoot K`. -/
noncomputable def straighteningPoly {K : Type*} {L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    {b : (IsKilling.rootSystem H).Base} {PosRoot : Type*} [Fintype PosRoot] [DecidableEq PosRoot]
    {n : ℕ} (D : TriangularLieData K L H b PosRoot n)
    (startRoot : (PosRoot →₀ ℕ) → PosRoot)
    (diffOps : (PosRoot →₀ ℕ) → List (positiveNilradical H b))
    (s : PosRoot →₀ ℕ) : MvPolynomial PosRoot K :=
  (diffOps s).foldr (fun (x : positiveNilradical H b) q ↦ negDeriv D x.val q)
    (MvPolynomial.X (startRoot s) ^ expDegree s)

theorem straighteningPoly_def {K : Type*} {L : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
    {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    {b : (IsKilling.rootSystem H).Base} {PosRoot : Type*} [Fintype PosRoot] [DecidableEq PosRoot]
    {n : ℕ} (D : TriangularLieData K L H b PosRoot n)
    (startRoot : (PosRoot →₀ ℕ) → PosRoot)
    (diffOps : (PosRoot →₀ ℕ) → List (positiveNilradical H b))
    (s : PosRoot →₀ ℕ) :
    straighteningPoly D startRoot diffOps s =
      (diffOps s).foldr (fun (x : positiveNilradical H b) q ↦ negDeriv D x.val q)
        (MvPolynomial.X (startRoot s) ^ expDegree s) :=
  id rfl

/-- Complete straightening and fundamental-weight linear-independence package for a finite-rank
triangular Lie algebra, uniformly discharging Theorem 2, Definition 4, Theorem 5, the
Introductory Theorem, and Corollary 6. -/
structure StraighteningGroebnerPackage (K : Type*) (L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (b : (IsKilling.rootSystem H).Base) (PosRoot : Type*) [Fintype PosRoot] [DecidableEq PosRoot]
    (n : ℕ) where
  /-- Adapted triangular root-vector and simple-root parameterization. -/
  lieData : TriangularLieData K L H b PosRoot n
  /-- Good linear order on positive roots. -/
  goodOrder : LinearOrder PosRoot
  /-- Simple root index map `Fin n → PosRoot`. -/
  simplePosRoot : Fin n → PosRoot
  /-- Agreement of `simplePosRoot` with `lieData.simpleEquiv`. -/
  posRootEquiv_simplePosRoot : ∀ i : Fin n,
    (lieData.posRootEquiv (simplePosRoot i) : H.root) = (lieData.simpleEquiv i : H.root)
  /-- FFLV exponent polytope lattice points indexed by fundamental-weight coordinates `m`. -/
  fflvSet : (Fin n → ℕ) → Set (PosRoot →₀ ℕ)
  /-- Minimal FFLV inequality violations indexed by `m`. -/
  minViol : (Fin n → ℕ) → Set (PosRoot →₀ ℕ)
  /-- Starting positive root $\alpha_{\mathbf{s}}$ for the straightening operator of `s`. -/
  startRoot : (PosRoot →₀ ℕ) → PosRoot
  /-- Raising operators in $\mathfrak{n}^+$ forming $\partial_{\mathbf{s}}$. -/
  diffOps : (PosRoot →₀ ℕ) → List (positiveNilradical H b)
  /-- At weight `0`, `fflvSet 0 = {0}`. -/
  fflvSet_zero : fflvSet 0 = {0}
  /-- Minkowski sum decomposition `fflvSet (m₁ + m₂) ⊆ fflvSet m₁ + fflvSet m₂`. -/
  fflvSet_minkowski : ∀ (m₁ m₂ : Fin n → ℕ), ∀ s ∈ fflvSet (m₁ + m₂),
    ∃ a ∈ fflvSet m₁, ∃ c ∈ fflvSet m₂, a + c = s
  /-- `s ∈ fflvSet m` iff no `t ∈ minViol m` divides `s` componentwise. -/
  mem_fflvSet_iff_forall_minViol : ∀ (m : Fin n → ℕ) (s : PosRoot →₀ ℕ),
    s ∈ fflvSet m ↔ ∀ t ∈ minViol m, ¬ (t ≤ s)
  /-- Every minimal violation is nonzero. -/
  ne_zero_of_mem_minViol : ∀ {m : Fin n → ℕ} {s : PosRoot →₀ ℕ}, s ∈ minViol m → s ≠ 0
  /-- Distinct minimal violations are incomparable componentwise. -/
  not_le_of_mem_minViol_of_ne : ∀ {m : Fin n → ℕ} {s t : PosRoot →₀ ℕ},
    s ∈ minViol m → t ∈ minViol m → s ≠ t → ¬ (s ≤ t)
  /-- Simple-root powers `(m i + 1) • single (simplePosRoot i) 1` belong to `minViol m` with
  trivial differential operator `diffOps = []`. -/
  simple_pow_mem_minViol : ∀ (m : Fin n → ℕ) (i : Fin n),
    let s := (m i + 1) • Finsupp.single (simplePosRoot i) 1
    s ∈ minViol m ∧ startRoot s = simplePosRoot i ∧ diffOps s = []
  /-- For `s ∈ minViol m`, `expDegree s = k + 1` where `(∑ m_r ω_r)(h_{startRoot s}) = k`. -/
  coroot_startRoot_of_mem_minViol : ∀ (m : Fin n → ℕ) {s : PosRoot →₀ ℕ},
    s ∈ minViol m → ∃ k : ℕ,
      (∑ r : Fin n, (m r : K) • lieData.fundWeight r)
        ((IsKilling.rootSystem H).coroot (lieData.posRootEquiv (startRoot s) : H.root)) =
        (k : K) ∧ expDegree s = k + 1
  /-- Straightening leading-monomial law: for `s ∈ minViol m`, `straighteningPoly` is nonzero with
  `degRevLex` leading exponent `s` under `dualPosRootLinearOrder goodOrder`. -/
  straightening_leading : ∀ {m : Fin n → ℕ} {s : PosRoot →₀ ℕ},
    s ∈ minViol m →
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder goodOrder
    let _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
    straighteningPoly lieData startRoot diffOps s ≠ 0 ∧
      TauCeti.MonomialOrder.degRevLex.degree
        (straighteningPoly lieData startRoot diffOps s) = s
  /-- Linear independence of the fundamental FFLV PBW monomials in `V(ω_k)`. -/
  fundamental_evalNeg_linearIndependent : ∀ (k : Fin n),
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder goodOrder
    LinearIndependent K (fun s : fflvSet (Pi.single k 1) ↦
      evalNeg b (lieData.fundWeight k) (lieData.negBasis.pbwBasis s.1))

namespace StraighteningGroebnerPackage

variable {K : Type*} {L : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base} {PosRoot : Type*} [Fintype PosRoot] [DecidableEq PosRoot]
  {n : ℕ} (P : StraighteningGroebnerPackage K L H b PosRoot n)

/-- Weight $\sum_{k=1}^n m_k \omega_k \in \mathrm{Dual}\, K\, H$ associated to `m : Fin n → ℕ`. -/
noncomputable def weightOfCoord (m : Fin n → ℕ) : Dual K H :=
  ∑ k : Fin n, (m k : K) • P.lieData.fundWeight k

theorem weightOfCoord_def (m : Fin n → ℕ) :
    P.weightOfCoord m = ∑ k : Fin n, (m k : K) • P.lieData.fundWeight k :=
  id rfl

/-- Every `P.weightOfCoord m` is dominant integral. -/
theorem isDominantIntegral_weightOfCoord (m : Fin n → ℕ) :
    IsDominantIntegral b (P.weightOfCoord m) :=
  P.lieData.isDominantIntegral_sum_fundWeight m

/-- Every generator in `fflvDegenerateGenerators P.lieData lam` belongs to `I^a(lam)` when `lam`
is dominant integral. -/
theorem fflvDegenerateGenerators_subset_pbwDegenerateIdeal {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
    fflvDegenerateGenerators P.lieData lam ⊆ pbwDegenerateIdeal b P.lieData.negBasis lam := by
  intro _
  let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder P.goodOrder
  rintro p ⟨α, k, xs, hk, rfl⟩
  let u₀ : _root_.UniversalEnvelopingAlgebra K L := ι K (P.lieData.rootVecF α) ^ (k + 1)
  have hu₀_id : u₀ ∈ definingIdeal b lam :=
    pow_ι_mem_definingIdeal_of_mem_posRoots b hlam (P.lieData.posRootEquiv α).2
      (P.lieData.rootVecF_mem α) hk
  let u := xs.foldr (fun (x : positiveNilradical H b) v ↦ adU x.val v) u₀
  have hu_id : u ∈ definingIdeal b lam := by
    dsimp only [u]
    induction xs with
    | nil => exact hu₀_id
    | cons x tl ih =>
      rw [List.foldr_cons, adU_apply]
      exact commutator_mem_definingIdeal_of_mem_positiveNilradical b lam x.2 ih
  have hu₀_filt : u₀ ∈ pbwFiltration K L (k + 1) := by
    rw [show u₀ = ι K (P.lieData.triangularBasis (.neg α)) ^ (k + 1) by simp [u₀],
      ← P.lieData.triangularBasis.pbwBasis_single (.neg α) (k + 1),
      mem_pbwFiltration_iff_pbwEquiv P.lieData.triangularBasis,
      P.lieData.triangularBasis.pbwEquiv_apply, P.lieData.triangularBasis.pbwEval_pbwBasis]
    intro γ hγ
    classical
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ), Finsupp.degree_single]
  have hpres : ∀ y ∈ xs.map (fun x : positiveNilradical H b ↦ x.val),
      ∀ i, ¬ IsNegPBWIndex i → ∀ j, IsNegPBWIndex j →
        P.lieData.triangularBasis.repr ⁅y, P.lieData.triangularBasis i⁆ j = 0 := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    exact (repr_bracket_eq_zero_of_adapted (negativeNilradical H b) (borelSubalgebra H b)
      (TauCeti.isCompl_negativeNilradical_borelSubalgebra H b) P.lieData.triangularBasis
      (fun _ hx ↦ P.lieData.triangularBasis_mem_neg hx)
      (fun _ hx ↦ P.lieData.triangularBasis_mem_borel hx)
      ⟨x.val, TauCeti.positiveNilradical_le_borelSubalgebra H b x.2⟩).1
  have ⟨hu_filt, htop⟩ := iterated_adU_top_pure_component P.lieData.triangularBasis hu₀_filt
    (xs.map fun x : positiveNilradical H b ↦ x.val) hpres
  simp only [List.foldr_map] at hu_filt htop
  have hinit := projPure_homogeneousComponent_pbwEquiv_ι_pow (P := IsNegPBWIndex)
    P.lieData.triangularBasis (isNegPBWIndex_neg α) (k + 1)
  simp only [P.lieData.triangularBasis_neg] at hinit
  have hproj := projToNegPoly_homogeneousComponent_mem_pbwDegenerateIdeal P.lieData P.goodOrder
    lam hu_id hu_filt
  have hEq : projToNegPoly (homogeneousComponent (k + 1) (P.lieData.triangularBasis.pbwEquiv u)) =
      xs.foldr (fun (x : positiveNilradical H b) q ↦ negDeriv P.lieData x.val q)
        (MvPolynomial.X α ^ (k + 1)) := by
    rw [← projToNegPoly_projPure, htop, hinit]
    have hpow : (MvPolynomial.X (.neg α : TriangularPBWIndex PosRoot n) :
        MvPolynomial (TriangularPBWIndex PosRoot n) K) ^ (k + 1) =
        liftFromNegPoly (MvPolynomial.X α ^ (k + 1) : MvPolynomial PosRoot K) := by simp
    have hfold : xs.foldr (fun (x : positiveNilradical H b) y ↦
          lieDerivPure IsNegPBWIndex P.lieData.triangularBasis x.val y)
          (liftFromNegPoly (MvPolynomial.X α ^ (k + 1) : MvPolynomial PosRoot K)) =
        liftFromNegPoly (xs.foldr (fun (x : positiveNilradical H b) q ↦
          negDeriv P.lieData x.val q) (MvPolynomial.X α ^ (k + 1))) := by
      have hmap := liftFromNegPoly_foldr_negDeriv P.lieData
        (xs.map fun (x : positiveNilradical H b) ↦ x.val) (MvPolynomial.X α ^ (k + 1))
      simpa only [List.foldr_map] using hmap.symm
    rw [hpow, hfold, projToNegPoly_liftFromNegPoly]
  rwa [← hEq]

/-- Every straightening polynomial `straighteningPoly ... s` (`s ∈ P.minViol m`) lies in
`fflvDegenerateGenerators P.lieData (P.weightOfCoord m)`. -/
theorem straighteningPoly_mem_fflvDegenerateGenerators (m : Fin n → ℕ) {s : PosRoot →₀ ℕ}
    (hs : s ∈ P.minViol m) :
    straighteningPoly P.lieData P.startRoot P.diffOps s ∈
      fflvDegenerateGenerators P.lieData (P.weightOfCoord m) := by
  obtain ⟨k, hk, hdeg⟩ := P.coroot_startRoot_of_mem_minViol m hs
  exact ⟨P.startRoot s, k, P.diffOps s, hk, by rw [straighteningPoly, hdeg]⟩

/-- Polynomial `degRevLex` normal-form reduction onto `P.fflvSet m` modulo
`Ideal.span (fflvDegenerateGenerators P.lieData (P.weightOfCoord m))`. -/
theorem exists_fflv_poly_reduction (m : Fin n → ℕ) (u : PosRoot →₀ ℕ) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
    let _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
    ∃ q : MvPolynomial PosRoot K,
      (∀ α ∈ q.support, α ∈ P.fflvSet m ∧ α ≼[TauCeti.MonomialOrder.degRevLex] u) ∧
      monomial u 1 - q ∈
        Ideal.span (fflvDegenerateGenerators P.lieData (P.weightOfCoord m)) := by
  intro _ _
  set mo := TauCeti.MonomialOrder.degRevLex (σ := PosRoot)
  let J := Ideal.span (fflvDegenerateGenerators P.lieData (P.weightOfCoord m))
  suffices hrec : ∀ (d : mo.syn) (u : PosRoot →₀ ℕ), mo.toSyn u = d →
      ∃ q : MvPolynomial PosRoot K,
        (∀ α ∈ q.support, α ∈ P.fflvSet m ∧ α ≼[mo] u) ∧ monomial u 1 - q ∈ J from
    hrec (mo.toSyn u) u rfl
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro u hd
    by_cases hfflv : u ∈ P.fflvSet m
    · refine ⟨monomial u 1, fun α hα ↦ ?_, by simp⟩
      classical
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)]
      exact ⟨hfflv, le_rfl⟩
    · have hnot := mt (P.mem_fflvSet_iff_forall_minViol m u).mpr hfflv
      push Not at hnot
      obtain ⟨t, ht_min, htu⟩ := hnot
      have ⟨hp_ne, hp_deg⟩ := P.straightening_leading ht_min
      set pt := straighteningPoly P.lieData P.startRoot P.diffOps t
      have hpt_J : pt ∈ J :=
        Ideal.subset_span (P.straighteningPoly_mem_fflvDegenerateGenerators m ht_min)
      have hlc_ne : mo.leadingCoeff pt ≠ 0 := mo.leadingCoeff_ne_zero_iff.mpr hp_ne
      let g : MvPolynomial PosRoot K :=
        monomial (u - t) (mo.leadingCoeff pt)⁻¹ * pt
      have hg_J : g ∈ J := J.mul_mem_left _ hpt_J
      have hg_coeff_u : g.coeff u = 1 := by
        dsimp only [g]
        rw [MvPolynomial.coeff_monomial_mul', ite_eq_left (tsub_le_self : u - t ≤ u),
          tsub_tsub_cancel_of_le htu, ← hp_deg, ← MonomialOrder.leadingCoeff,
          inv_mul_cancel₀ hlc_ne]
      let rem : MvPolynomial PosRoot K := monomial u 1 - g
      have hrem_lt : ∀ β ∈ rem.support, β ≺[mo] u := fun β hβ ↦ by
        have hβu : β ≠ u := fun heq ↦ by
          subst heq
          exact MvPolynomial.mem_support_iff.mp hβ
            (by rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ite_eq_left rfl,
              hg_coeff_u, sub_self])
        have hβg : β ∈ g.support := by
          rw [MvPolynomial.mem_support_iff] at hβ ⊢
          intro hg0; apply hβ
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hβu), hg0,
            sub_self]
        have hdeg_g : mo.degree g = u := by
          have hm_ne : monomial (u - t) (mo.leadingCoeff pt)⁻¹ ≠ 0 := by
            simp [inv_ne_zero hlc_ne]
          classical
          rw [mo.degree_mul hm_ne hp_ne, mo.degree_monomial, ite_eq_right (inv_ne_zero hlc_ne),
            hp_deg, tsub_add_cancel_of_le htu]
        exact lt_of_le_of_ne (hdeg_g ▸ mo.le_degree hβg)
          (fun h ↦ hβu (mo.toSyn.injective h))
      classical
      choose qf hqf_supp hqf_mem using fun (β : rem.support) ↦
        ih (mo.toSyn β.1) (hd ▸ hrem_lt β.1 β.2) β.1 rfl
      let q : MvPolynomial PosRoot K := ∑ β ∈ rem.support.attach, rem.coeff β.1 • qf β
      refine ⟨q, fun α hα ↦ ?_, ?_⟩
      · obtain ⟨β, -, hαβ⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
        obtain ⟨h1, h2⟩ := hqf_supp β α (MvPolynomial.support_smul hαβ)
        exact ⟨h1, le_of_lt (lt_of_le_of_lt h2 (hrem_lt β.1 β.2))⟩
      · have hrem_q : rem - q =
            ∑ β ∈ rem.support.attach, rem.coeff β.1 • (monomial β.1 1 - qf β) := by
          conv_lhs => rw [as_sum_smul_monomial rem, ← Finset.sum_attach]
          dsimp only [q]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun β _ ↦ (smul_sub _ _ _).symm
        rw [show monomial u (1 : K) - q = g + (rem - q) by dsimp [rem]; abel, hrem_q]
        refine J.add_mem hg_J (Ideal.sum_mem J fun β _ ↦ ?_)
        rw [← MvPolynomial.C_mul']
        exact J.mul_mem_left _ (hqf_mem β)

/-- Linear independence of `P.fflvSet (Pi.single k 1)` modulo `I^a(ω_k)` for every `k : Fin n`. -/
theorem fundamental_linearIndependent (k : Fin n) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
    ∀ p ∈ pbwDegenerateIdeal b P.lieData.negBasis (P.lieData.fundWeight k),
      (∀ α ∈ p.support, α ∈ P.fflvSet (Pi.single k 1)) → p = 0 := by
  intro _
  have _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
  have hw_eq : P.weightOfCoord (Pi.single k 1) = P.lieData.fundWeight k := by
    rw [weightOfCoord, Finset.sum_eq_single k
      (fun r _ hr ↦ by simp [Pi.single_eq_of_ne hr])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp
  intro p hp hp_supp
  refine eq_zero_pbwDegenerate_of_linearIndependent_evalNeg b P.lieData.negBasis
    (P.lieData.fundWeight k)
    (fun u ↦ ?_) (P.fundamental_evalNeg_linearIndependent k) hp hp_supp
  obtain ⟨q, hq1, hq2⟩ := P.exists_fflv_poly_reduction (Pi.single k 1) u
  refine ⟨q, fun α hα ↦ (hq1 α hα).1, ?_⟩
  have hsub := Ideal.span_le.mpr
    (P.fflvDegenerateGenerators_subset_pbwDegenerateIdeal
      (P.isDominantIntegral_weightOfCoord (Pi.single k 1))) hq2
  rwa [hw_eq] at hsub

/-- FFLV linear independence modulo `pbwDegenerateIdeal` for every `m : Fin n → ℕ`. -/
theorem linearIndependent_fflv_pbwDegenerate (m : Fin n → ℕ) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
    ∀ p ∈ pbwDegenerateIdeal b P.lieData.negBasis (P.weightOfCoord m),
      (∀ α ∈ p.support, α ∈ P.fflvSet m) → p = 0 := by
  intro _
  have _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
  intro p hp hp_supp
  exact linearIndependent_pbwDegenerate_of_fundamental b P.lieData.negBasis
    TauCeti.MonomialOrder.degRevLex P.lieData.fundWeight P.lieData.isDominantIntegral_fundWeight
    P.fflvSet P.fflvSet_zero
    (fun m' u ↦
      let ⟨q, hq1, hq2⟩ := P.exists_fflv_poly_reduction m' u
      ⟨q, hq1, Ideal.span_le.mpr
        (P.fflvDegenerateGenerators_subset_pbwDegenerateIdeal
          (P.isDominantIntegral_weightOfCoord m')) hq2⟩)
    P.fundamental_linearIndependent P.fflvSet_minkowski m hp hp_supp

/-- **FFLV Ideal Generator Presentation** (`main.tex:104`): $I^a(\lambda) = \langle
U(\mathfrak{n}^+) \cdot f_\alpha^{\lambda(h_\alpha)+1} \rangle$. -/
theorem pbwDegenerateIdeal_eq_span_fflv (m : Fin n → ℕ) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
    pbwDegenerateIdeal b P.lieData.negBasis (P.weightOfCoord m) =
      Ideal.span (fflvDegenerateGenerators P.lieData (P.weightOfCoord m)) := by
  intro _
  have _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
  set J := Ideal.span (fflvDegenerateGenerators P.lieData (P.weightOfCoord m))
  have hJI : J ≤ pbwDegenerateIdeal b P.lieData.negBasis (P.weightOfCoord m) :=
    Ideal.span_le.mpr
      (P.fflvDegenerateGenerators_subset_pbwDegenerateIdeal (P.isDominantIntegral_weightOfCoord m))
  refine le_antisymm (fun p hp ↦ ?_) hJI
  classical
  choose qf hqf_supp hqf_mem using P.exists_fflv_poly_reduction m
  let Q : MvPolynomial PosRoot K := ∑ s ∈ p.support, p.coeff s • qf s
  have hpQ_J : p - Q ∈ J := by
    rw [show p - Q = ∑ s ∈ p.support, p.coeff s • (monomial s 1 - qf s) by
      conv_lhs => rw [as_sum_smul_monomial p]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ ↦ (smul_sub _ _ _).symm]
    exact Ideal.sum_mem J fun s _ ↦ by
      rw [← MvPolynomial.C_mul']; exact J.mul_mem_left _ (hqf_mem s)
  have hQ_supp : ∀ α ∈ Q.support, α ∈ P.fflvSet m := fun α hα ↦ by
    obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hα)
    exact (hqf_supp s α (MvPolynomial.support_smul hs)).1
  have hQ_I : Q ∈ pbwDegenerateIdeal b P.lieData.negBasis (P.weightOfCoord m) := by
    rw [show Q = p - (p - Q) by abel]
    exact Ideal.sub_mem _ hp (hJI hpQ_J)
  have hQ0 : Q = 0 := P.linearIndependent_fflv_pbwDegenerate m Q hQ_I hQ_supp
  simpa [hQ0] using hpQ_J

/-- **Theorem 2 (PBW-degenerate half, `main.tex:96-102`)**: the FFLV monomials form a `K`-basis
of $V^a(\lambda) = S(\mathfrak{n}^-) / I^a(\lambda)$. -/
noncomputable def fflvDegenerateBasis (m : Fin n → ℕ) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
    Basis (P.fflvSet m) K
      (MvPolynomial PosRoot K ⧸
        (pbwDegenerateIdeal b P.lieData.negBasis (P.weightOfCoord m)).restrictScalars K) :=
  let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
  have _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
  basisQuotientPbwDegenerate b P.lieData.negBasis (P.weightOfCoord m) (P.fflvSet m)
    (P.linearIndependent_fflv_pbwDegenerate m)
    (fun u ↦
      let ⟨q, hq1, hq2⟩ := P.exists_fflv_poly_reduction m u
      ⟨q, fun α hα ↦ (hq1 α hα).1,
        (P.pbwDegenerateIdeal_eq_span_fflv m).symm ▸ hq2⟩)

@[simp] theorem fflvDegenerateBasis_apply (m : Fin n → ℕ) (s : P.fflvSet m) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
    P.fflvDegenerateBasis m s =
      ((pbwDegenerateIdeal b P.lieData.negBasis (P.weightOfCoord m)).restrictScalars K).mkQ
        (monomial s.1 1) := by
  intro _
  simp [fflvDegenerateBasis]

/-- Ordered negative-root monomial $\prod_{r=1}^{|R^+|} f_{\mathrm{enum}(r)}^{s(\mathrm{enum}(r))}
\in U(\mathfrak{n}^-)$ for an arbitrary fixed root enumeration `enum`. -/
noncomputable def orderedNegMonomial {k : ℕ} (enum : Fin k ≃ PosRoot) (s : PosRoot →₀ ℕ) :
    _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b) :=
  ((List.finRange k).map fun r ↦ ι K (P.lieData.negBasis (enum r)) ^ s (enum r)).prod

theorem orderedNegMonomial_sub_pbwBasis_mem_pbwFiltrationPrevious
    {k : ℕ} (enum : Fin k ≃ PosRoot) (s : PosRoot →₀ ℕ) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
    P.orderedNegMonomial enum s - P.lieData.negBasis.pbwBasis s ∈
      pbwFiltrationPrevious K (negativeNilradical H b) s.degree := by
  intro _
  have hcard : (Finset.univ : Finset PosRoot).card = k := by
    rw [Finset.card_univ, ← Fintype.card_fin k]
    exact Fintype.card_congr enum.symm
  let iso₀ := (Finset.univ : Finset PosRoot).orderIsoOfFin hcard
  let eUniv : (Finset.univ : Finset PosRoot) ≃ PosRoot :=
    { toFun := Subtype.val
      invFun := fun α ↦ ⟨α, Finset.mem_univ α⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let ordIso : Fin k ≃o PosRoot :=
    { toEquiv := iso₀.toEquiv.trans eUniv
      map_rel_iff' := by intro _ _; exact iso₀.map_rel_iff }
  have hpbw_eq : P.lieData.negBasis.pbwBasis s =
      ((List.finRange k).map fun r ↦ ι K (P.lieData.negBasis (ordIso r)) ^ s (ordIso r)).prod := by
    let bFin : Basis (Fin k) K (negativeNilradical H b) :=
      P.lieData.negBasis.reindex ordIso.toEquiv.symm
    let c : Fin k → ℕ := fun r ↦ s (ordIso r)
    have hmap : bFin.pbwBasis (Finsupp.equivFunOnFinite.symm c) =
        P.lieData.negBasis.pbwBasis s := by
      have hm := Module.Basis.map_pbwBasis bFin P.lieData.negBasis
        (LieHom.id : negativeNilradical H b →ₗ⁅K⁆ negativeNilradical H b)
        ordIso.toOrderEmbedding (fun r ↦ by simp [bFin]) (Finsupp.equivFunOnFinite.symm c)
      rw [TauCeti.UniversalEnvelopingAlgebra.map_id, AlgHom.id_apply] at hm
      rw [hm]
      congr 1; ext α
      let r := ordIso.symm α
      have hr : ordIso r = α := ordIso.apply_symm_apply α
      rw [← hr]
      exact Finsupp.embDomain_apply_self ordIso.toOrderEmbedding.toEmbedding
        (Finsupp.equivFunOnFinite.symm c) r
    rw [← hmap, Module.Basis.pbwBasis_eq_prod_pow_fin bFin c]
    simp [bFin, c]
  let σ : Equiv.Perm (Fin k) := ordIso.toEquiv.trans enum.symm
  have hσ : ∀ r : Fin k, enum (σ r) = ordIso r := fun r ↦ enum.apply_symm_apply (ordIso r)
  have hsum_deg : (∑ r : Fin k, s (enum r)) = s.degree := by
    rw [enum.sum_comp, Finsupp.degree_apply]
    exact (Finset.sum_subset (Finset.subset_univ _)
      fun α _ hnot ↦ Finsupp.notMem_support_iff.mp hnot).symm
  rw [hpbw_eq, ← hsum_deg]
  simpa only [orderedNegMonomial, hσ] using
    pbwMonomial_perm_sub_mem_pbwFiltrationPrevious
      (fun r : Fin k ↦ P.lieData.negBasis (enum r)) (fun r ↦ s (enum r)) σ

/-- **Theorem 2 (Module half for any fixed root ordering, `main.tex:96-102`)**: for any fixed
ordering `enum : Fin k ≃ PosRoot` of the positive roots, the ordered FFLV monomials form a `K`-basis
of $V(\lambda)$. -/
noncomputable def fflvOrderedModuleBasis (m : Fin n → ℕ) {k : ℕ} (enum : Fin k ≃ PosRoot) :
    Basis (P.fflvSet m) K (irreducibleQuotient b (P.weightOfCoord m)) :=
  let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
  have _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
  basisIrreducibleQuotientOfPbwDegenerate b P.lieData.negBasis (P.weightOfCoord m) (P.fflvSet m)
    (P.linearIndependent_fflv_pbwDegenerate m)
    (fun u ↦
      let ⟨q, hq1, hq2⟩ := P.exists_fflv_poly_reduction m u
      ⟨q, fun α hα ↦ (hq1 α hα).1,
        (P.pbwDegenerateIdeal_eq_span_fflv m).symm ▸ hq2⟩)
    (P.orderedNegMonomial enum)
    (P.orderedNegMonomial_sub_pbwBasis_mem_pbwFiltrationPrevious enum)

@[simp] theorem fflvOrderedModuleBasis_apply (m : Fin n → ℕ) {k : ℕ} (enum : Fin k ≃ PosRoot)
    (s : P.fflvSet m) :
    P.fflvOrderedModuleBasis m enum s =
      evalNeg b (P.weightOfCoord m) (P.orderedNegMonomial enum s.1) := by
  simp [fflvOrderedModuleBasis]

/-- **Theorem 2 (PBW-ordered module basis)**: the PBW-ordered FFLV monomials form a `K`-basis of
$V(\lambda)$. -/
noncomputable def fflvPBWModuleBasis (m : Fin n → ℕ) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
    Basis (P.fflvSet m) K (irreducibleQuotient b (P.weightOfCoord m)) :=
  let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
  have _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
  basisIrreducibleQuotientOfPbwDegenerate b P.lieData.negBasis (P.weightOfCoord m) (P.fflvSet m)
    (P.linearIndependent_fflv_pbwDegenerate m)
    (fun u ↦
      let ⟨q, hq1, hq2⟩ := P.exists_fflv_poly_reduction m u
      ⟨q, fun α hα ↦ (hq1 α hα).1,
        (P.pbwDegenerateIdeal_eq_span_fflv m).symm ▸ hq2⟩)
    P.lieData.negBasis.pbwBasis
    (fun _ ↦ by simp)

@[simp] theorem fflvPBWModuleBasis_apply (m : Fin n → ℕ) (s : P.fflvSet m) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
    P.fflvPBWModuleBasis m s =
      evalNeg b (P.weightOfCoord m) (P.lieData.negBasis.pbwBasis s.1) := by
  intro _
  simp [fflvPBWModuleBasis]

/-! #### Definition 4, Steps 1–3, Theorem 5, and Intro Theorem -/

/-- Raising-operator part $\{ e_\alpha \mid \alpha \in R^+ \}$ of $M_\lambda$. -/
noncomputable def groebnerRaiseSet : Set (_root_.UniversalEnvelopingAlgebra K L) :=
  Set.range fun α : PosRoot ↦ ι K (P.lieData.rootVecE α)

theorem groebnerRaiseSet_def :
    P.groebnerRaiseSet = Set.range fun α : PosRoot ↦ ι K (P.lieData.rootVecE α) :=
  id rfl

/-- Simple-coroot Cartan part $\{ h_{\alpha_i} - \lambda(h_{\alpha_i}) \mid 1 \le i \le n \}$ of
$M_\lambda$. -/
noncomputable def groebnerCartanSimpleSet (lam : Dual K H) :
    Set (_root_.UniversalEnvelopingAlgebra K L) :=
  Set.range fun i : Fin n ↦
    ι K (P.lieData.simpleCoroot i : L) -
      algebraMap K (_root_.UniversalEnvelopingAlgebra K L) (lam (P.lieData.simpleCoroot i))

theorem groebnerCartanSimpleSet_def (lam : Dual K H) :
    P.groebnerCartanSimpleSet lam = Set.range fun i : Fin n ↦
      ι K (P.lieData.simpleCoroot i : L) -
        algebraMap K (_root_.UniversalEnvelopingAlgebra K L) (lam (P.lieData.simpleCoroot i)) :=
  id rfl

/-- All-positive-coroot Cartan part $\{ h_\alpha - \lambda(h_\alpha) \mid \alpha \in R^+ \}$
printed in `main.tex:162`. -/
noncomputable def groebnerCartanAllPosSet (lam : Dual K H) :
    Set (_root_.UniversalEnvelopingAlgebra K L) :=
  Set.range fun α : PosRoot ↦
    ι K ((IsKilling.rootSystem H).coroot (P.lieData.posRootEquiv α : H.root) : L) -
      algebraMap K (_root_.UniversalEnvelopingAlgebra K L)
        (lam ((IsKilling.rootSystem H).coroot (P.lieData.posRootEquiv α : H.root)))

theorem groebnerCartanAllPosSet_def (lam : Dual K H) :
    P.groebnerCartanAllPosSet lam = Set.range fun α : PosRoot ↦
      ι K ((IsKilling.rootSystem H).coroot (P.lieData.posRootEquiv α : H.root) : L) -
        algebraMap K (_root_.UniversalEnvelopingAlgebra K L)
          (lam ((IsKilling.rootSystem H).coroot (P.lieData.posRootEquiv α : H.root))) :=
  id rfl

/-- Negative-root straightening part $\{ \partial_{\mathbf{s}} f_{\alpha_{\mathbf{s}}}^{\deg
\mathbf{s}} \mid \mathbf{s} \in \mathrm{minViol}(m) \}$ of $M_\lambda$. -/
noncomputable def groebnerNegSet (m : Fin n → ℕ) :
    Set (_root_.UniversalEnvelopingAlgebra K L) :=
  (straighteningElem P.lieData P.startRoot P.diffOps) '' P.minViol m

theorem groebnerNegSet_def (m : Fin n → ℕ) :
    P.groebnerNegSet m = (straighteningElem P.lieData P.startRoot P.diffOps) '' P.minViol m :=
  id rfl

/-- **Definition 4**: minimal Gröbner basis candidate $M_\lambda$ for
$\lambda = \sum_k m_k \omega_k$. -/
noncomputable def groebnerSet (m : Fin n → ℕ) :
    Set (_root_.UniversalEnvelopingAlgebra K L) :=
  P.groebnerRaiseSet ∪ P.groebnerCartanSimpleSet (P.weightOfCoord m) ∪ P.groebnerNegSet m

theorem groebnerSet_def (m : Fin n → ℕ) :
    P.groebnerSet m =
      P.groebnerRaiseSet ∪ P.groebnerCartanSimpleSet (P.weightOfCoord m) ∪ P.groebnerNegSet m :=
  id rfl

/-- Unpruned positive-coroot variant of $M_\lambda$ (`main.tex:162`). -/
noncomputable def groebnerSetAllPosCoroots (m : Fin n → ℕ) :
    Set (_root_.UniversalEnvelopingAlgebra K L) :=
  P.groebnerRaiseSet ∪ P.groebnerCartanAllPosSet (P.weightOfCoord m) ∪ P.groebnerNegSet m

theorem groebnerSetAllPosCoroots_def (m : Fin n → ℕ) :
    P.groebnerSetAllPosCoroots m =
      P.groebnerRaiseSet ∪ P.groebnerCartanAllPosSet (P.weightOfCoord m) ∪ P.groebnerNegSet m :=
  id rfl

/-- Nonvanishing and `degRevLex` PBW leading exponent of `straighteningElem` on `P.minViol m`. -/
theorem pbwDegree_straighteningElem {m : Fin n → ℕ} {s : PosRoot →₀ ℕ} (hs : s ∈ P.minViol m) :
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder P.goodOrder
    let _ : WellFoundedGT (TriangularPBWIndex PosRoot n) := Finite.to_wellFoundedGT
    straighteningElem P.lieData P.startRoot P.diffOps s ≠ 0 ∧
      pbwDegree TauCeti.MonomialOrder.degRevLex P.lieData.triangularBasis
        (straighteningElem P.lieData P.startRoot P.diffOps s) = embedNegExponents s := by
  intro _ _
  let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
  have _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
  have ⟨hp_ne, hp_deg⟩ := P.straightening_leading hs
  let xsB : List (borelSubalgebra H b) := (P.diffOps s).map fun (x : positiveNilradical H b) ↦
    ⟨x.val, TauCeti.positiveNilradical_le_borelSubalgebra H b x.2⟩
  have hfold_eq : xsB.foldr
      (fun (x : borelSubalgebra H b) q ↦
        lieDerivPure IsNegPBWIndex P.lieData.triangularBasis x.val q)
      (MvPolynomial.X (.neg (P.startRoot s) : TriangularPBWIndex PosRoot n) ^ expDegree s) =
      liftFromNegPoly (straighteningPoly P.lieData P.startRoot P.diffOps s) := by
    have hpow : (MvPolynomial.X (.neg (P.startRoot s) : TriangularPBWIndex PosRoot n) :
        MvPolynomial (TriangularPBWIndex PosRoot n) K) ^ expDegree s =
        liftFromNegPoly
          (MvPolynomial.X (P.startRoot s) ^ expDegree s : MvPolynomial PosRoot K) := by simp
    rw [hpow]
    have hmap := liftFromNegPoly_foldr_negDeriv P.lieData
      ((P.diffOps s).map fun (x : positiveNilradical H b) ↦ x.val)
      (MvPolynomial.X (P.startRoot s) ^ expDegree s)
    simpa only [xsB, List.foldr_map, straighteningPoly] using hmap.symm
  have hp'_ne : xsB.foldr
      (fun (x : borelSubalgebra H b) q ↦
        lieDerivPure IsNegPBWIndex P.lieData.triangularBasis x.val q)
      (MvPolynomial.X (.neg (P.startRoot s) : TriangularPBWIndex PosRoot n) ^ expDegree s) ≠ 0 := by
    rw [hfold_eq]
    exact fun h0 ↦ hp_ne (liftFromNegPoly_injective (by simpa using h0))
  have ⟨hne₁, _, hdeg₁, _, _, _⟩ := pbwDegree_iterated_adU_pbwDegenerate_eq
    (negativeNilradical H b) (borelSubalgebra H b)
    (TauCeti.isCompl_negativeNilradical_borelSubalgebra H b) P.lieData.triangularBasis
    (isNegPBWIndex_lt_of_not P.goodOrder)
    (fun _ hx ↦ P.lieData.triangularBasis_mem_neg hx)
    (fun _ hx ↦ P.lieData.triangularBasis_mem_borel hx)
    xsB (isNegPBWIndex_neg (P.startRoot s)) (expDegree s) hp'_ne
  have hu_eq : xsB.foldr (fun (x : borelSubalgebra H b) v ↦ adU (x : L) v)
      (ι K (P.lieData.triangularBasis (.neg (P.startRoot s))) ^ expDegree s) =
      straighteningElem P.lieData P.startRoot P.diffOps s := by
    simp [xsB, List.foldr_map, straighteningElem]
  rw [hu_eq] at hne₁ hdeg₁
  rw [hfold_eq, (degRevLex_liftFromNegPoly P.goodOrder _).1, hp_deg] at hdeg₁
  exact ⟨hne₁, hdeg₁⟩

/-- Nonvanishing and `degRevLex` PBW leading exponent of a raising generator `ι K (rootVecE α)`. -/
theorem pbwDegree_raise (α : PosRoot) :
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder P.goodOrder
    (ι K (P.lieData.rootVecE α) : _root_.UniversalEnvelopingAlgebra K L) ≠ 0 ∧
      pbwDegree TauCeti.MonomialOrder.degRevLex P.lieData.triangularBasis
        (ι K (P.lieData.rootVecE α)) = Finsupp.single (.pos α) 1 := by
  intro _
  have heq : (ι K (P.lieData.rootVecE α) : _root_.UniversalEnvelopingAlgebra K L) =
      P.lieData.triangularBasis.pbwBasis (Finsupp.single (.pos α) 1) := by
    rw [P.lieData.triangularBasis.pbwBasis_single, pow_one, P.lieData.triangularBasis_pos]
  rw [heq]
  exact ⟨P.lieData.triangularBasis.pbwBasis.ne_zero _, pbwDegree_pbwBasis _ _ _⟩

/-- Nonvanishing and `degRevLex` PBW leading exponent of a simple-coroot generator
`ι K h_i - λ(h_i)`. -/
theorem pbwDegree_cartanSimple (lam : Dual K H) (i : Fin n) :
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder P.goodOrder
    let _ : WellFoundedGT (TriangularPBWIndex PosRoot n) := Finite.to_wellFoundedGT
    let g : _root_.UniversalEnvelopingAlgebra K L :=
      ι K (P.lieData.simpleCoroot i : L) -
        algebraMap K (_root_.UniversalEnvelopingAlgebra K L) (lam (P.lieData.simpleCoroot i))
    g ≠ 0 ∧ pbwDegree TauCeti.MonomialOrder.degRevLex P.lieData.triangularBasis g =
      Finsupp.single (.cartan i) 1 := by
  intro _ _ g
  dsimp only [g]
  set U := _root_.UniversalEnvelopingAlgebra K L
  set mo := TauCeti.MonomialOrder.degRevLex (σ := TriangularPBWIndex PosRoot n)
  let u₁ : U := P.lieData.triangularBasis.pbwBasis (Finsupp.single (.cartan i) 1)
  let u₂ : U := algebraMap K U (lam (P.lieData.simpleCoroot i))
  have hg_eq : (ι K (P.lieData.simpleCoroot i : L) : U) -
      algebraMap K U (lam (P.lieData.simpleCoroot i)) = u₁ - u₂ := by
    simp [u₁, u₂, P.lieData.triangularBasis.pbwBasis_single]
  have hu₂_deg : pbwDegree mo P.lieData.triangularBasis u₂ = 0 := by
    have hu₂_pbw : u₂ = lam (P.lieData.simpleCoroot i) • P.lieData.triangularBasis.pbwBasis 0 := by
      simp [u₂, Algebra.algebraMap_eq_smul_one]
    rw [hu₂_pbw]
    by_cases hc : lam (P.lieData.simpleCoroot i) = 0
    · simp [hc]
    · rw [pbwDegree_smul mo P.lieData.triangularBasis hc, pbwDegree_pbwBasis]
  have hlt : pbwDegree mo P.lieData.triangularBasis u₂ ≺[mo]
      pbwDegree mo P.lieData.triangularBasis u₁ := by
    rw [hu₂_deg, pbwDegree_pbwBasis, TauCeti.MonomialOrder.degRevLex_lt_iff,
      TauCeti.DegRevLex.lt_iff]
    exact Or.inl (by simp)
  have hdeg : pbwDegree mo P.lieData.triangularBasis (u₁ - u₂) = Finsupp.single (.cartan i) 1 := by
    rw [pbwDegree_sub_of_lt mo P.lieData.triangularBasis hlt, pbwDegree_pbwBasis]
  have hlc : pbwLeadingCoeff mo P.lieData.triangularBasis (u₁ - u₂) = 1 := by
    rw [pbwLeadingCoeff_sub_of_lt mo P.lieData.triangularBasis hlt, pbwLeadingCoeff_pbwBasis]
  rw [hg_eq]
  exact ⟨(pbwLeadingCoeff_ne_zero_iff mo P.lieData.triangularBasis).mp (hlc ▸ one_ne_zero), hdeg⟩

/-- **Step 1 (`main.tex:200, 204-210`)**: $M_\lambda$ generates the defining left ideal
$I_\lambda$ (`J_λ = I_λ`). -/
theorem span_groebnerSet_eq_definingIdeal (m : Fin n → ℕ) :
    Submodule.span (_root_.UniversalEnvelopingAlgebra K L) (P.groebnerSet m) =
      definingIdeal b (P.weightOfCoord m) := by
  set U := _root_.UniversalEnvelopingAlgebra K L
  set lam := P.weightOfCoord m
  have hsub : P.groebnerSet m ⊆ definingIdeal b lam := by
    rintro u ((⟨α, rfl⟩ | ⟨i, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact ι_mem_definingIdeal_of_mem_positiveNilradical b lam
        (P.lieData.rootVecE_mem_positiveNilradical α)
    · exact ι_sub_algebraMap_mem_definingIdeal b lam (P.lieData.simpleCoroot i)
    · obtain ⟨k, hk, hdeg⟩ := P.coroot_startRoot_of_mem_minViol m hs
      have hu₀ : (ι K (P.lieData.rootVecF (P.startRoot s)) : U) ^ expDegree s ∈
          definingIdeal b lam := by
        rw [hdeg]
        exact pow_ι_mem_definingIdeal_of_mem_posRoots b (P.isDominantIntegral_weightOfCoord m)
          (P.lieData.posRootEquiv (P.startRoot s)).2
          (P.lieData.rootVecF_mem (P.startRoot s)) hk
      dsimp only [straighteningElem]
      induction P.diffOps s with
      | nil => exact hu₀
      | cons x tl ih =>
        rw [List.foldr_cons, adU_apply]
        exact commutator_mem_definingIdeal_of_mem_positiveNilradical b lam x.2 ih
  refine le_antisymm (Submodule.span_le.mpr hsub) ?_
  classical
  let fRoot : H.root → L := fun γ ↦
    if hγ : γ ∈ posRoots (IsKilling.rootSystem H) b then
      P.lieData.rootVecF (P.lieData.posRootEquiv.symm ⟨γ, hγ⟩)
    else 0
  have hf_mem : ∀ γ ∈ b.support,
      fRoot γ ∈ rootSpace H ((-(γ : Weight K H L) : Weight K H L) : H → K) := fun γ hγ ↦ by
    have hpos := support_subset_posRoots (IsKilling.rootSystem H) b hγ
    dsimp only [fRoot]
    rw [dite_eq_left hpos]
    have heq : (P.lieData.posRootEquiv (P.lieData.posRootEquiv.symm ⟨γ, hpos⟩) : H.root) = γ :=
      congrArg Subtype.val (P.lieData.posRootEquiv.apply_symm_apply _)
    have hw : ((-(γ : Weight K H L) : Weight K H L) : H → K) =
        (-(((P.lieData.posRootEquiv (P.lieData.posRootEquiv.symm ⟨γ, hpos⟩) : H.root) :
          Weight K H L) : H → K)) := by
      ext y
      exact congrArg Neg.neg (congrFun (congrArg DFunLike.coe (congrArg Subtype.val heq.symm)) y)
    rw [hw]
    exact P.lieData.rootVecF_mem (P.lieData.posRootEquiv.symm ⟨γ, hpos⟩)
  have hf_ne : ∀ γ ∈ b.support, fRoot γ ≠ 0 := fun γ hγ ↦ by
    have hpos := support_subset_posRoots (IsKilling.rootSystem H) b hγ
    simp only [fRoot, dite_eq_left hpos]
    exact P.lieData.rootVecF_ne_zero _
  rw [definingIdeal_eq_span_humphreysSimpleGenerators b (P.isDominantIntegral_weightOfCoord m)
    fRoot hf_mem hf_ne, Submodule.span_le]
  intro u hu
  rcases (mem_humphreysSimpleGenerators_iff b lam fRoot).mp hu with
    ⟨x, rfl⟩ | ⟨e, he, rfl⟩ | ⟨γ, hγ, k, hk, rfl⟩
  · have hx := P.lieData.cartanBasis.sum_repr x
    have hx_val : (x : L) =
        ∑ i : Fin n, P.lieData.cartanBasis.repr x i • (P.lieData.simpleCoroot i : L) := by
      have hc := congrArg H.toSubmodule.subtype hx.symm
      simpa only [map_sum, map_smul, Submodule.coe_subtype, P.lieData.cartanBasis_apply] using hc
    have hlam_x : lam x =
        ∑ i : Fin n, P.lieData.cartanBasis.repr x i * lam (P.lieData.simpleCoroot i) := by
      conv_lhs => rw [← hx]
      simp [map_sum, map_smul, smul_eq_mul]
    have hsplit : (ι K (x : L) : U) - algebraMap K U (lam x) =
        ∑ i : Fin n, (algebraMap K U (P.lieData.cartanBasis.repr x i)) •
          ((ι K (P.lieData.simpleCoroot i : L) : U) -
            algebraMap K U (lam (P.lieData.simpleCoroot i))) := by
      rw [hx_val, hlam_x, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Algebra.smul_def, map_mul, smul_eq_mul, mul_sub]
    rw [hsplit]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
  · have he_sum := congrArg (positiveNilradical H b).toSubmodule.subtype
      (P.lieData.posBasis.sum_repr ⟨e, he⟩).symm
    simp only [map_sum, map_smul, Submodule.coe_subtype, P.lieData.coe_posBasis_apply] at he_sum
    rw [he_sum, map_sum]
    exact Submodule.sum_mem _ fun α _ ↦ by
      rw [map_smul, ← algebraMap_smul U]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (Or.inl ⟨α, rfl⟩)))
  · let i := P.lieData.simpleEquiv.symm ⟨γ, hγ⟩
    have hi_eq : (P.lieData.simpleEquiv i : H.root) = γ :=
      congrArg Subtype.val (P.lieData.simpleEquiv.apply_symm_apply ⟨γ, hγ⟩)
    have hpos := support_subset_posRoots (IsKilling.rootSystem H) b hγ
    have hα_eq : P.lieData.posRootEquiv.symm ⟨γ, hpos⟩ = P.simplePosRoot i :=
      P.lieData.posRootEquiv.injective <| Subtype.ext <|
        (congrArg Subtype.val (P.lieData.posRootEquiv.apply_symm_apply _)).trans
          (hi_eq.symm.trans (P.posRootEquiv_simplePosRoot i).symm)
    have hmk : k = m i := by
      have h1 : lam (P.lieData.simpleCoroot i) = (m i : K) :=
        P.lieData.sum_fundWeight_apply_simpleCoroot m i
      have h2 : lam (P.lieData.simpleCoroot i) = (k : K) := by
        rw [P.lieData.simpleCoroot_def, hi_eq]; exact hk
      exact Nat.cast_inj.mp (h2.symm.trans h1)
    subst hmk
    obtain ⟨hmem_min, hstart, hdiff⟩ := P.simple_pow_mem_minViol m i
    let s := (m i + 1) • Finsupp.single (P.simplePosRoot i) 1
    have hdeg_s : expDegree s = m i + 1 := by simp [s]
    have hstr_eq : straighteningElem P.lieData P.startRoot P.diffOps s =
        (ι K (fRoot γ) : U) ^ (m i + 1) := by
      rw [straighteningElem, hdiff, List.foldr_nil, hstart, hdeg_s]
      dsimp only [fRoot]
      rw [dite_eq_left hpos, hα_eq]
    rw [← hstr_eq]
    exact Submodule.subset_span (Or.inr ⟨s, hmem_min, rfl⟩)

/-- Standard monomials of `P.groebnerSet m` are `embedNegExponents '' P.fflvSet m`. -/
theorem pbwStandardMonomials_groebnerSet (m : Fin n → ℕ) :
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder P.goodOrder
    let _ : WellFoundedGT (TriangularPBWIndex PosRoot n) := Finite.to_wellFoundedGT
    pbwStandardMonomials TauCeti.MonomialOrder.degRevLex P.lieData.triangularBasis
      (P.groebnerSet m) = embedNegExponents '' P.fflvSet m := by
  intro _ _
  ext γ
  simp only [mem_pbwStandardMonomials_iff, Set.mem_image]
  refine ⟨fun hstd ↦ ?_, fun ⟨s, hs_fflv, hγ_eq⟩ g hgG hg0 hle ↦ ?_⟩
  · have hpos0 : ∀ α : PosRoot, γ (.pos α) = 0 := fun α ↦ by
      by_contra hne
      have ⟨hg0, hdeg⟩ := P.pbwDegree_raise α
      exact hstd _ (Or.inl (Or.inl ⟨α, rfl⟩)) hg0
        (hdeg ▸ Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hne))
    have hcartan0 : ∀ i : Fin n, γ (.cartan i) = 0 := fun i ↦ by
      by_contra hne
      have ⟨hg0, hdeg⟩ := P.pbwDegree_cartanSimple (P.weightOfCoord m) i
      exact hstd _ (Or.inl (Or.inr ⟨i, rfl⟩)) hg0
        (hdeg ▸ Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hne))
    have hpure : ∀ x ∈ γ.support, IsNegPBWIndex x := fun x hx ↦ by
      cases x with
      | neg α => exact isNegPBWIndex_neg α
      | cartan i => exact absurd (hcartan0 i) (Finsupp.mem_support_iff.mp hx)
      | pos α => exact absurd (hpos0 α) (Finsupp.mem_support_iff.mp hx)
    refine ⟨extractNegExponents γ, (P.mem_fflvSet_iff_forall_minViol m _).mpr fun t ht htle ↦ ?_,
      embed_extract_eq_of_pure hpure⟩
    have ⟨hg0, hdeg⟩ := P.pbwDegree_straighteningElem ht
    exact hstd _ (Or.inr ⟨t, ht, rfl⟩) hg0 <| by
      rw [hdeg, ← embed_extract_eq_of_pure hpure, embedNegExponents_le_iff]
      exact htle
  · subst hγ_eq
    rcases hgG with (⟨α, rfl⟩ | ⟨i, rfl⟩) | ⟨t, ht, rfl⟩
    · have ⟨_, hdeg⟩ := P.pbwDegree_raise α
      have h1 := (hdeg ▸ hle) (.pos α)
      simp at h1
    · have ⟨_, hdeg⟩ := P.pbwDegree_cartanSimple (P.weightOfCoord m) i
      have h1 := (hdeg ▸ hle) (.cartan i)
      simp at h1
    · have ⟨_, hdeg⟩ := P.pbwDegree_straighteningElem ht
      rw [hdeg, embedNegExponents_le_iff] at hle
      exact (P.mem_fflvSet_iff_forall_minViol m s).mp hs_fflv t ht hle

/-- Canonical bijection `s ≃ t` when `t = f '' s` and `g` is a left inverse of `f`. -/
def imageSubsetEquiv {α β : Type*} {f : α → β} {g : β → α}
    (hfg : Function.LeftInverse g f) {s : Set α} {t : Set β} (hst : t = f '' s) :
    s ≃ t where
  toFun x := ⟨f x.1, Eq.mp (congrArg (f x.1 ∈ ·) hst.symm) ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨g y.1, by
    rcases Eq.mp (congrArg (y.1 ∈ ·) hst) y.2 with ⟨x, hx, heq⟩
    rwa [← heq, hfg x]⟩
  left_inv x := Subtype.ext (hfg x.1)
  right_inv y := Subtype.ext (by
    change f (g y.1) = y.1
    rcases Eq.mp (congrArg (y.1 ∈ ·) hst) y.2 with ⟨x, _, heq⟩
    rw [← heq, hfg x])

@[simp] theorem coe_imageSubsetEquiv {α β : Type*} {f : α → β} {g : β → α}
    (hfg : Function.LeftInverse g f) {s : Set α} {t : Set β} (hst : t = f '' s)
    (x : s) : ((imageSubsetEquiv hfg hst x : t) : β) = f x.1 := by
  simp [imageSubsetEquiv]

/-- **Step 2 (`main.tex:201, 213-228`)**: $M_\lambda$ is a left PBW Gröbner basis of $I_\lambda$. -/
theorem isPBWLeftGrobnerBasis_groebnerSet (m : Fin n → ℕ) :
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder P.goodOrder
    let _ : WellFoundedGT (TriangularPBWIndex PosRoot n) := Finite.to_wellFoundedGT
    IsPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex P.lieData.triangularBasis
      (definingIdeal b (P.weightOfCoord m)) (P.groebnerSet m) := by
  intro _ _
  let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
  set mo := TauCeti.MonomialOrder.degRevLex (σ := TriangularPBWIndex PosRoot n)
  have hGI : P.groebnerSet m ⊆ definingIdeal b (P.weightOfCoord m) :=
    (P.span_groebnerSet_eq_definingIdeal m) ▸ Submodule.subset_span
  refine isPBWLeftGrobnerBasis_of_linearIndependent_standard mo P.lieData.triangularBasis
    (isPBWCompatibleOrder_degRevLex P.lieData.triangularBasis) hGI ?_
  let emb : P.fflvSet m ≃ pbwStandardMonomials mo P.lieData.triangularBasis (P.groebnerSet m) :=
    imageSubsetEquiv extractNegExponents_embedNegExponents (P.pbwStandardMonomials_groebnerSet m)
  rw [← linearIndependent_equiv emb]
  have hLI_V := (P.fflvPBWModuleBasis m).linearIndependent
  refine LinearIndependent.of_comp
    (quotientDefiningIdealEquiv b (P.weightOfCoord m)).toLinearEquiv.toLinearMap ?_
  convert hLI_V using 1
  ext s
  simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, LieModuleEquiv.coe_toLinearEquiv,
    emb, coe_imageSubsetEquiv, quotientDefiningIdealEquiv_mk, P.fflvPBWModuleBasis_apply,
    evalNeg_apply]
  rw [← embDomain_negOrderEmb (n := n) P.goodOrder s.1,
    ← Module.Basis.map_pbwBasis P.lieData.negBasis P.lieData.triangularBasis
      (negativeNilradical H b).incl (negOrderEmb P.goodOrder) (fun α ↦ by simp) s.1]

/-- The unpruned positive-coroot set `groebnerSetAllPosCoroots` is also a left PBW Gröbner basis
generating `definingIdeal b (P.weightOfCoord m)`. -/
theorem isPBWLeftGrobnerBasis_groebnerSetAllPosCoroots (m : Fin n → ℕ) :
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder P.goodOrder
    let _ : WellFoundedGT (TriangularPBWIndex PosRoot n) := Finite.to_wellFoundedGT
    Submodule.span (_root_.UniversalEnvelopingAlgebra K L) (P.groebnerSetAllPosCoroots m) =
        definingIdeal b (P.weightOfCoord m) ∧
      IsPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex P.lieData.triangularBasis
        (definingIdeal b (P.weightOfCoord m)) (P.groebnerSetAllPosCoroots m) := by
  intro _ _
  have hsub_G : P.groebnerSet m ⊆ P.groebnerSetAllPosCoroots m := by
    rintro u ((hu | ⟨i, rfl⟩) | hu)
    · exact Or.inl (Or.inl hu)
    · refine Or.inl (Or.inr ⟨P.simplePosRoot i, ?_⟩)
      dsimp only
      rw [P.lieData.simpleCoroot_def, P.posRootEquiv_simplePosRoot i]
    · exact Or.inr hu
  have hsub_I : P.groebnerSetAllPosCoroots m ⊆ definingIdeal b (P.weightOfCoord m) := by
    rintro u ((hu | ⟨α, rfl⟩) | hu)
    · exact (P.span_groebnerSet_eq_definingIdeal m ▸ Submodule.subset_span) (Or.inl (Or.inl hu))
    · exact ι_sub_algebraMap_mem_definingIdeal b (P.weightOfCoord m)
        ((IsKilling.rootSystem H).coroot (P.lieData.posRootEquiv α : H.root))
    · exact (P.span_groebnerSet_eq_definingIdeal m ▸ Submodule.subset_span) (Or.inr hu)
  have hspan : Submodule.span (_root_.UniversalEnvelopingAlgebra K L)
      (P.groebnerSetAllPosCoroots m) = definingIdeal b (P.weightOfCoord m) :=
    le_antisymm (Submodule.span_le.mpr hsub_I)
      ((P.span_groebnerSet_eq_definingIdeal m).symm ▸ Submodule.span_mono hsub_G)
  have hGB₀ := (isPBWLeftGrobnerBasis_def _ _).mp (P.isPBWLeftGrobnerBasis_groebnerSet m)
  exact ⟨hspan, (isPBWLeftGrobnerBasis_def _ _).mpr ⟨hsub_I, fun u hu hu0 ↦
    let ⟨g, hg, hg0, hle⟩ := hGB₀.2 u hu hu0
    ⟨g, hsub_G hg, hg0, hle⟩⟩⟩

/-- **Step 3 & Theorem 5 (`main.tex:172-174, 202, 229-235`)**: $M_\lambda$ is
a minimal left PBW Gröbner basis of $I_\lambda$. -/
theorem isMinimalPBWLeftGrobnerBasis_groebnerSet (m : Fin n → ℕ) :
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder P.goodOrder
    let _ : WellFoundedGT (TriangularPBWIndex PosRoot n) := Finite.to_wellFoundedGT
    IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex P.lieData.triangularBasis
      (definingIdeal b (P.weightOfCoord m)) (P.groebnerSet m) := by
  intro _ _
  rw [isMinimalPBWLeftGrobnerBasis_def]
  refine ⟨P.isPBWLeftGrobnerBasis_groebnerSet m, ?_, ?_⟩
  · rintro g ((⟨α, rfl⟩ | ⟨i, rfl⟩) | ⟨s, hs, rfl⟩)
    · exact (P.pbwDegree_raise α).1
    · exact (P.pbwDegree_cartanSimple (P.weightOfCoord m) i).1
    · exact (P.pbwDegree_straighteningElem hs).1
  · rintro g₁ hg₁ g₂ hg₂ hne hle
    rcases hg₁ with (⟨α₁, rfl⟩ | ⟨i₁, rfl⟩) | ⟨s₁, hs₁, rfl⟩ <;>
      rcases hg₂ with (⟨α₂, rfl⟩ | ⟨i₂, rfl⟩) | ⟨s₂, hs₂, rfl⟩
    · rw [(P.pbwDegree_raise α₁).2, (P.pbwDegree_raise α₂).2] at hle
      have h1 := hle (.pos α₁)
      simp only [Finsupp.single_eq_same, Finsupp.single_apply, TriangularPBWIndex.pos.injEq] at h1
      split_ifs at h1 with heq
      · exact hne (by subst heq; rfl)
      · omega
    · rw [(P.pbwDegree_raise α₁).2,
        (P.pbwDegree_cartanSimple (P.weightOfCoord m) i₂).2] at hle
      have h1 := hle (.pos α₁); simp at h1
    · rw [(P.pbwDegree_raise α₁).2, (P.pbwDegree_straighteningElem hs₂).2] at hle
      have h1 := hle (.pos α₁); simp at h1
    · rw [(P.pbwDegree_cartanSimple (P.weightOfCoord m) i₁).2,
        (P.pbwDegree_raise α₂).2] at hle
      have h1 := hle (.cartan i₁); simp at h1
    · rw [(P.pbwDegree_cartanSimple (P.weightOfCoord m) i₁).2,
        (P.pbwDegree_cartanSimple (P.weightOfCoord m) i₂).2] at hle
      have h1 := hle (.cartan i₁)
      simp only [Finsupp.single_eq_same, Finsupp.single_apply,
        TriangularPBWIndex.cartan.injEq] at h1
      split_ifs at h1 with heq
      · exact hne (by subst heq; rfl)
      · omega
    · rw [(P.pbwDegree_cartanSimple (P.weightOfCoord m) i₁).2,
        (P.pbwDegree_straighteningElem hs₂).2] at hle
      have h1 := hle (.cartan i₁); simp at h1
    · rw [(P.pbwDegree_straighteningElem hs₁).2, (P.pbwDegree_raise α₂).2] at hle
      obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.mpr (P.ne_zero_of_mem_minViol hs₁)
      have h1 := hle (.neg β)
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hβ)
      simp at h1
      omega
    · rw [(P.pbwDegree_straighteningElem hs₁).2,
        (P.pbwDegree_cartanSimple (P.weightOfCoord m) i₂).2] at hle
      obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.mpr (P.ne_zero_of_mem_minViol hs₁)
      have h1 := hle (.neg β)
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hβ)
      simp at h1
      omega
    · rw [(P.pbwDegree_straighteningElem hs₁).2,
        (P.pbwDegree_straighteningElem hs₂).2, embedNegExponents_le_iff] at hle
      have hne_s : s₁ ≠ s₂ := fun heq ↦ hne (congrArg _ heq)
      exact P.not_le_of_mem_minViol_of_ne hs₁ hs₂ hne_s hle

/-- **Introductory Theorem (`main.tex:46-48`)**: the standard monomial basis of $U(\mathfrak{g}) /
I_\lambda$ induced by the minimal Gröbner basis $M_\lambda$ transports via
`quotientDefiningIdealEquiv` to the FFLV basis of $V(\lambda)$. -/
theorem inducedStandardBasis_eq_fflvBasis (m : Fin n → ℕ) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder P.goodOrder
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder P.goodOrder
    let _ : WellFoundedGT (TriangularPBWIndex PosRoot n) := Finite.to_wellFoundedGT
    let mo := TauCeti.MonomialOrder.degRevLex (σ := TriangularPBWIndex PosRoot n)
    let emb : P.fflvSet m ≃ pbwStandardMonomials mo P.lieData.triangularBasis (P.groebnerSet m) :=
      imageSubsetEquiv extractNegExponents_embedNegExponents (P.pbwStandardMonomials_groebnerSet m)
    ∀ s : P.fflvSet m,
      quotientDefiningIdealEquiv b (P.weightOfCoord m)
          (pbwStandardMonomialBasis mo P.lieData.triangularBasis
            (isPBWCompatibleOrder_degRevLex P.lieData.triangularBasis)
            (P.isPBWLeftGrobnerBasis_groebnerSet m) (emb s)) =
        P.fflvPBWModuleBasis m s := by
  intro _ _ _ mo emb s
  rw [pbwStandardMonomialBasis_apply, coe_imageSubsetEquiv, quotientDefiningIdealEquiv_mk,
    P.fflvPBWModuleBasis_apply, evalNeg_apply,
    ← embDomain_negOrderEmb (n := n) P.goodOrder s.1,
    ← Module.Basis.map_pbwBasis P.lieData.negBasis P.lieData.triangularBasis
      (negativeNilradical H b).incl (negOrderEmb P.goodOrder) (fun α ↦ by simp) s.1]

/-- Dominant-integral formulation for an arbitrary weight `lam : Dual K H` satisfying
`IsDominantIntegral b lam`: extracts `m : Fin n → ℕ` with `lam = P.weightOfCoord m` such that
`P.groebnerSet m` generates `definingIdeal b lam`, is a minimal left PBW Gröbner basis of
`definingIdeal b lam`, and has standard monomials `embedNegExponents '' P.fflvSet m`. -/
theorem exists_minimalGrobnerBasis_of_isDominantIntegral {lam : Dual K H}
    (hlam : IsDominantIntegral b lam) :
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder P.goodOrder
    let _ : WellFoundedGT (TriangularPBWIndex PosRoot n) := Finite.to_wellFoundedGT
    ∃ m : Fin n → ℕ,
      lam = P.weightOfCoord m ∧
      Submodule.span (_root_.UniversalEnvelopingAlgebra K L) (P.groebnerSet m) =
        definingIdeal b lam ∧
      IsMinimalPBWLeftGrobnerBasis TauCeti.MonomialOrder.degRevLex P.lieData.triangularBasis
        (definingIdeal b lam) (P.groebnerSet m) ∧
      pbwStandardMonomials TauCeti.MonomialOrder.degRevLex P.lieData.triangularBasis
        (P.groebnerSet m) = embedNegExponents '' P.fflvSet m := by
  intro _ _
  obtain ⟨m, rfl⟩ := (P.lieData.isDominantIntegral_iff_exists_sum_fundWeight lam).mp hlam
  exact ⟨m, rfl, P.span_groebnerSet_eq_definingIdeal m,
    P.isMinimalPBWLeftGrobnerBasis_groebnerSet m, P.pbwStandardMonomials_groebnerSet m⟩

end StraighteningGroebnerPackage

end Papers.arxiv_2401_01634

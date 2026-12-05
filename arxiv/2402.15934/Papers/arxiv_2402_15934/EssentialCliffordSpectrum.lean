module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Cerjan, Vasile Lauric, Terry A.
   Loring, "Multivariable pseudospectrum in C⁎-algebras", arXiv:2402.15934,
   https://arxiv.org/abs/2402.15934, DOI: https://doi.org/10.1016/j.jmaa.2025.129241. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import Papers.arxiv_2402_15934.CliffordSpectrum
public import TauCeti.Analysis.InnerProductSpace.Amplification

/-!
# Hilbert-Space Operator Localizer and Essential Clifford Spectrum

This module continues `Papers.«arxiv-2402.15934».CliffordSpectrum`, formalizing the Hilbert-space
operator localizer on $\bigoplus_{i} H$, the Fredholm definition of the essential Clifford spectrum
$\Lambda^{\mathrm{e}}(\mathbb{A})$, its identification with the Clifford spectrum in the Calkin
algebra $\mathcal{Q}(H)$, compact perturbation invariance, and unitary / isometric conjugation
invariance from Sections 1 and 2 (lines 142–210) of `arXiv:2402.15934`
(`multvariable_PS.tex`). All results in this module are proved
under standard Lean axioms.

## Main declarations

- `piLpSingle`, `piLpStarAlgEquiv`, `norm_piLpStarAlgEquiv`, `isCompactOperator_piLp_iff`:
  isometric unital $*$-algebra equivalence identifying $M_n(\mathcal{B}(H))$ with bounded operators
  on $\bigoplus_{i \in n} H$ (`PiLp 2`), and entrywise characterization of compact operators.
- `operatorLocalizer`, `essentialCliffordSpectrum`,
  `essentialCliffordSpectrum_subset_cliffordSpectrum`,
  `essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk`,
  `essentialCliffordSpectrum_add_of_isCompactOperator`: the Hilbert-space operator localizer,
  the essential Clifford spectrum $\Lambda^{\mathrm{e}}(\mathbb{A})$, Calkin identification, and
  compact perturbation invariance.
- `operator_cliffordSpectrum_conj_unitary`, `essentialCliffordSpectrum_conj_unitary`,
  `cliffordSpectrum_conj_linearIsometryEquiv`,
  `essentialCliffordSpectrum_conj_linearIsometryEquiv`: unitary and linear-isometric conjugation
  invariance of $\Lambda(\mathbb{A})$ and $\Lambda^{\mathrm{e}}(\mathbb{A})$ on Hilbert spaces.

## Source correspondence

- `arXiv:2402.15934` (`multvariable_PS.tex`), Section 1
  (lines 142–146) and Section 2 (lines 167–210):
  - Fredholm essential Clifford spectrum and Calkin quotient identification: `operatorLocalizer`,
    `essentialCliffordSpectrum`, `essentialCliffordSpectrum_subset_cliffordSpectrum`,
    `essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk`,
    `essentialCliffordSpectrum_add_of_isCompactOperator`.
  - Corollary 2.2 (`\label{cor:unitary_invariance}`, lines 200–210):
    `operator_cliffordSpectrum_conj_unitary`, `essentialCliffordSpectrum_conj_unitary`,
    `cliffordSpectrum_conj_linearIsometryEquiv`,
    `essentialCliffordSpectrum_conj_linearIsometryEquiv`.
-/

public noncomputable section

namespace Papers.arxiv_2402_15934

open scoped CStarAlgebra ComplexOrder InnerProductSpace Matrix

/-! ### Direct-Sum Operator Identification for `CStarMatrix` -/

/-- Coordinate inclusion $H \to \bigoplus_{i \in n} H$ as a continuous linear map into `PiLp 2`. -/
def piLpSingle {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (n : Type*) [DecidableEq n] (i : n) : H →L[ℂ] PiLp 2 (fun _ : n ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : n ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : n ↦ H) i

theorem piLpSingle_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (n : Type*) [DecidableEq n] (i : n) :
    piLpSingle (H := H) n i =
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : n ↦ H)).symm.toContinuousLinearMap ∘L
        ContinuousLinearMap.single ℂ (fun _ : n ↦ H) i := by rfl

@[simp]
theorem piLpSingle_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {n : Type*} [DecidableEq n] (i : n) (x : H) :
    piLpSingle n i x = PiLp.single 2 i x := by rfl

section PiLpStarAlgEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : Type*} [Fintype n] [DecidableEq n]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma piLp_sum_eval [NormedSpace ℂ H] (M : CStarMatrix n n (H →L[ℂ] H))
    (w : PiLp 2 (fun _ : n ↦ H)) (k : n) :
    ((∑ i : n, ∑ j : n,
      piLpSingle n i ∘L M i j ∘L PiLp.proj 2 (fun _ : n ↦ H) j) w) k =
        ∑ j : n, M k j (w j) := by
  change PiLp.proj (𝕜 := ℝ) 2 (fun _ : n ↦ H) k
    ((∑ i : n, ∑ j : n,
      piLpSingle n i ∘L M i j ∘L PiLp.proj 2 (fun _ : n ↦ H) j) w) =
        ∑ j : n, M k j (w j)
  rw [sum_apply, map_sum]
  simp_rw [sum_apply, map_sum]
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, piLpSingle_apply, PiLp.single_apply,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Canonical isometric unital $*$-algebra equivalence identifying $M_n(\mathcal{B}(H))$ with
bounded linear operators on the $\ell^2$-direct sum $\bigoplus_{i \in n} H$. -/
def piLpStarAlgEquiv :
    CStarMatrix n n (H →L[ℂ] H) ≃⋆ₐ[ℂ] (PiLp 2 (fun _ : n ↦ H) →L[ℂ] PiLp 2 (fun _ : n ↦ H)) where
  toFun M := ∑ i : n, ∑ j : n,
    piLpSingle n i ∘L M i j ∘L PiLp.proj 2 (fun _ : n ↦ H) j
  invFun T := CStarMatrix.ofMatrix fun i j ↦ T.piLpEntry i j
  left_inv M := by
    refine CStarMatrix.ext fun i j ↦ ContinuousLinearMap.ext fun x ↦ ?_
    change (∑ a : n, ∑ b : n, piLpSingle n a ∘L M a b ∘L
      PiLp.proj 2 (fun _ : n ↦ H) b).piLpEntry i j x = M i j x
    rw [ContinuousLinearMap.piLpEntry_apply, piLp_sum_eval]
    rw [Finset.sum_eq_single j
      (fun b _ hb ↦ by simp only [PiLp.single_apply, hb, ↓reduceIte, map_zero])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [PiLp.single_apply, ↓reduceIte]
  right_inv T := by ext w k; rw [piLp_sum_eval, T.apply_eq_sum_piLpEntry w k]; rfl
  map_mul' M N := by
    ext w k
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, piLp_sum_eval, piLp_sum_eval]
    simp_rw [piLp_sum_eval, CStarMatrix.mul_apply, sum_apply, map_sum, mul_apply_eq_comp]
    exact Finset.sum_comm
  map_add' M N := by
    simp only [CStarMatrix.add_apply, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
      Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [CStarMatrix.smul_apply, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      Finset.smul_sum]
  map_star' M := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]; intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp_rw [piLp_sum_eval, CStarMatrix.star_apply, ContinuousLinearMap.star_eq_adjoint,
      sum_inner, inner_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      ContinuousLinearMap.adjoint_inner_left (M i j) (v j) (u i)

@[simp, grind =]
theorem piLpStarAlgEquiv_apply (M : CStarMatrix n n (H →L[ℂ] H))
    (w : PiLp 2 (fun _ : n ↦ H)) (i : n) :
    piLpStarAlgEquiv (H := H) (n := n) M w i = ∑ j : n, M i j (w j) := piLp_sum_eval M w i

@[simp, grind =]
theorem piLpStarAlgEquiv_symm_apply (T : PiLp 2 (fun _ : n ↦ H) →L[ℂ] PiLp 2 (fun _ : n ↦ H))
    (i j : n) :
    (piLpStarAlgEquiv (H := H) (n := n)).symm T i j = T.piLpEntry i j := by rfl

/-- `piLpStarAlgEquiv` preserves the operator norm: $\|M\|_{\mathcal{B}(H^{\oplus n})} =
\|M\|_{M_n(\mathcal{B}(H))}$. -/
@[simp]
theorem norm_piLpStarAlgEquiv (M : CStarMatrix n n (H →L[ℂ] H)) :
    ‖piLpStarAlgEquiv (H := H) (n := n) M‖ = ‖M‖ :=
  StarAlgEquiv.norm_map (piLpStarAlgEquiv (H := H) (n := n)) M

/-- An operator $T$ on $\bigoplus_{i \in n} H$ is compact if and only if every matrix entry
`(piLpStarAlgEquiv.symm T) i j` is compact on $H$. -/
theorem isCompactOperator_piLp_iff {T : PiLp 2 (fun _ : n ↦ H) →L[ℂ] PiLp 2 (fun _ : n ↦ H)} :
    IsCompactOperator T ↔
      ∀ i j : n, IsCompactOperator ((piLpStarAlgEquiv (H := H) (n := n)).symm T i j) := by
  refine ⟨fun hT i j ↦ ?_, fun h ↦ ?_⟩
  · have hentry : (piLpStarAlgEquiv (H := H) (n := n)).symm T i j =
        PiLp.proj (𝕜 := ℂ) 2 (fun _ : n ↦ H) i ∘L T ∘L piLpSingle n j := by
      ext x; simp
    rw [hentry]
    exact (hT.comp_clm (piLpSingle n j)).clm_comp
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : n ↦ H) i)
  · have hT_eq : T = ∑ i : n, ∑ j : n,
        piLpSingle n i ∘L ((piLpStarAlgEquiv (H := H) (n := n)).symm T i j) ∘L
          PiLp.proj 2 (fun _ : n ↦ H) j :=
      ((piLpStarAlgEquiv (H := H) (n := n)).apply_symm_apply T).symm
    rw [hT_eq]
    change (∑ i : n, ∑ j : n, piLpSingle n i ∘L
      ((piLpStarAlgEquiv (H := H) (n := n)).symm T i j) ∘L PiLp.proj 2 (fun _ : n ↦ H) j) ∈
        compactOperator (RingHom.id ℂ) _ _
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
    exact ((h i j).comp_clm (PiLp.proj 2 (fun _ : n ↦ H) j)).clm_comp (piLpSingle n i)

end PiLpStarAlgEquiv

/-! ### Operator Localizer and Essential Clifford Spectrum -/

section EssentialCliffordSpectrum

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert-space *operator localizer* $L_{\boldsymbol{\lambda}}(\mathbb{A})$ acting on
$H^{\oplus 2^{\lfloor d / 2 \rfloor}}$, obtained from `spectralLocalizer` via `piLpStarAlgEquiv`. -/
def operatorLocalizer {d : ℕ} (A : Fin d → H →L[ℂ] H) (lam : EuclideanSpace ℝ (Fin d)) :
    PiLp 2 (fun _ : Fin (2 ^ (d / 2)) ↦ H) →L[ℂ] PiLp 2 (fun _ : Fin (2 ^ (d / 2)) ↦ H) :=
  piLpStarAlgEquiv (H := H) (n := Fin (2 ^ (d / 2))) (spectralLocalizer A lam)

theorem operatorLocalizer_def {d : ℕ} (A : Fin d → H →L[ℂ] H) (lam : EuclideanSpace ℝ (Fin d)) :
    operatorLocalizer A lam =
      piLpStarAlgEquiv (H := H) (n := Fin (2 ^ (d / 2))) (spectralLocalizer A lam) := by rfl

/-- The *essential Clifford spectrum* $\Lambda^{\mathrm{e}}(\mathbb{A}) \subseteq \mathbb{R}^d$ of a
$d$-tuple $A : \mathrm{Fin}\,d \to \mathcal{B}(H)$, consisting of all $\boldsymbol{\lambda} \in
\mathbb{R}^d$ for which `operatorLocalizer A lam` is not Fredholm. -/
def essentialCliffordSpectrum {d : ℕ} (A : Fin d → H →L[ℂ] H) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {lam | ¬ (operatorLocalizer A lam).IsFredholm}

theorem essentialCliffordSpectrum_def {d : ℕ} (A : Fin d → H →L[ℂ] H) :
    essentialCliffordSpectrum A = {lam | ¬ (operatorLocalizer A lam).IsFredholm} := by rfl

@[simp, grind =]
theorem mem_essentialCliffordSpectrum_iff {d : ℕ} {A : Fin d → H →L[ℂ] H}
    {lam : EuclideanSpace ℝ (Fin d)} :
    lam ∈ essentialCliffordSpectrum A ↔ ¬ (operatorLocalizer A lam).IsFredholm := Iff.rfl

/-- Every point of the essential Clifford spectrum lies in the Clifford spectrum:
$\Lambda^{\mathrm{e}}(\mathbb{A}) \subseteq \Lambda(\mathbb{A})$. -/
theorem essentialCliffordSpectrum_subset_cliffordSpectrum {d : ℕ} (A : Fin d → H →L[ℂ] H) :
    essentialCliffordSpectrum A ⊆ cliffordSpectrum A := by
  intro lam hlam
  rw [mem_cliffordSpectrum_iff]
  intro hu
  have hu' : IsUnit (operatorLocalizer A lam) := by
    rw [operatorLocalizer_def]
    exact hu.map (piLpStarAlgEquiv (H := H) (n := Fin (2 ^ (d / 2)))).toRingEquiv.toMonoidHom
  exact hlam hu'.isBrowder.isFredholm

private def calkinMatrixLift {n : Type*}
    (Q : CStarMatrix n n (CalkinAlgebra ℂ H)) : CStarMatrix n n (H →L[ℂ] H) :=
  CStarMatrix.ofMatrix fun i j ↦ Classical.choose (calkinMk_surjective (Q i j))

private lemma mapStarAlgHom_calkinMatrixLift {n : Type*} [Fintype n] [DecidableEq n]
    (Q : CStarMatrix n n (CalkinAlgebra ℂ H)) :
    mapStarAlgHom (calkinStarAlgHom H) (calkinMatrixLift Q) = Q := by
  ext i j
  rw [mapStarAlgHom_apply]
  change calkinStarAlgHom H (Classical.choose (calkinMk_surjective (Q i j))) = Q i j
  rw [calkinStarAlgHom_apply, Classical.choose_spec (calkinMk_surjective (Q i j))]

private lemma calkinMk_piLpStarAlgEquiv_eq_of_mapStarAlgHom_eq
    {n : Type*} [Fintype n] [DecidableEq n] {M N : CStarMatrix n n (H →L[ℂ] H)}
    (hMN : mapStarAlgHom (calkinStarAlgHom H) M = mapStarAlgHom (calkinStarAlgHom H) N) :
    calkinMk ℂ (PiLp 2 (fun _ : n ↦ H)) (piLpStarAlgEquiv (H := H) (n := n) M) =
      calkinMk ℂ (PiLp 2 (fun _ : n ↦ H)) (piLpStarAlgEquiv (H := H) (n := n) N) := by
  rw [calkinMk_eq_iff, ← map_sub, isCompactOperator_piLp_iff]
  intro i j
  rw [StarAlgEquiv.symm_apply_apply, CStarMatrix.sub_apply, ← calkinMk_eq_iff]
  have hij : mapStarAlgHom (calkinStarAlgHom H) M i j =
      mapStarAlgHom (calkinStarAlgHom H) N i j := by rw [hMN]
  simpa using hij

private lemma calkinLiftEval_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Q : CStarMatrix n n (CalkinAlgebra ℂ H)} {M : CStarMatrix n n (H →L[ℂ] H)}
    (hQM : Q = mapStarAlgHom (calkinStarAlgHom H) M) :
    calkinMk ℂ (PiLp 2 (fun _ : n ↦ H))
        (piLpStarAlgEquiv (H := H) (n := n) (calkinMatrixLift Q)) =
      calkinMk ℂ (PiLp 2 (fun _ : n ↦ H))
        (piLpStarAlgEquiv (H := H) (n := n) M) :=
  calkinMk_piLpStarAlgEquiv_eq_of_mapStarAlgHom_eq
    ((mapStarAlgHom_calkinMatrixLift Q).trans hQM)

private def calkinMatrixStarAlgHom (n : Type*) [Fintype n] [DecidableEq n] :
    CStarMatrix n n (CalkinAlgebra ℂ H) →⋆ₐ[ℂ] CalkinAlgebra ℂ (PiLp 2 (fun _ : n ↦ H)) where
  toFun Q := calkinMk ℂ (PiLp 2 (fun _ : n ↦ H))
    (piLpStarAlgEquiv (H := H) (n := n) (calkinMatrixLift Q))
  map_one' := by rw [calkinLiftEval_eq (M := 1) (map_one _).symm, map_one, map_one]
  map_mul' P Q := by
    rw [calkinLiftEval_eq (M := calkinMatrixLift P * calkinMatrixLift Q)
      (by rw [map_mul, mapStarAlgHom_calkinMatrixLift, mapStarAlgHom_calkinMatrixLift]),
      map_mul, map_mul]
  map_zero' := by rw [calkinLiftEval_eq (M := 0) (map_zero _).symm, map_zero, map_zero]
  map_add' P Q := by
    rw [calkinLiftEval_eq (M := calkinMatrixLift P + calkinMatrixLift Q)
      (by rw [map_add, mapStarAlgHom_calkinMatrixLift, mapStarAlgHom_calkinMatrixLift]),
      map_add, map_add]
  commutes' c := by
    rw [calkinLiftEval_eq (M := algebraMap ℂ _ c) (AlgHomClass.commutes _ c).symm,
      AlgHomClass.commutes, AlgHomClass.commutes]
  map_star' Q := by
    rw [calkinLiftEval_eq (M := star (calkinMatrixLift Q))
      (by rw [map_star, mapStarAlgHom_calkinMatrixLift]), map_star, ← star_calkinMk]

private lemma calkinMatrixStarAlgHom_mapStarAlgHom {n : Type*} [Fintype n] [DecidableEq n]
    (M : CStarMatrix n n (H →L[ℂ] H)) :
    calkinMatrixStarAlgHom (H := H) n (mapStarAlgHom (calkinStarAlgHom H) M) =
      calkinMk ℂ (PiLp 2 (fun _ : n ↦ H)) (piLpStarAlgEquiv (H := H) (n := n) M) :=
  calkinLiftEval_eq rfl

private lemma calkinMatrixStarAlgHom_injective {n : Type*} [Fintype n] [DecidableEq n] :
    Function.Injective (calkinMatrixStarAlgHom (H := H) n) := by
  refine (injective_iff_map_eq_zero (calkinMatrixStarAlgHom (H := H) n)).mpr fun Q hQ ↦ ?_
  rw [← mapStarAlgHom_calkinMatrixLift Q, calkinMatrixStarAlgHom_mapStarAlgHom,
    calkinMk_eq_zero_iff, isCompactOperator_piLp_iff] at hQ
  ext i j
  rw [← mapStarAlgHom_calkinMatrixLift Q, mapStarAlgHom_apply, calkinStarAlgHom_apply,
    CStarMatrix.zero_apply, calkinMk_eq_zero_iff]
  have hij := hQ i j; rwa [StarAlgEquiv.symm_apply_apply] at hij

/-- Calkin identification of the essential Clifford spectrum:
$\Lambda^{\mathrm{e}}(A_1, \dots, A_d) = \Lambda(\pi_{\mathcal{Q}}(A_1), \dots,
\pi_{\mathcal{Q}}(A_d))$. -/
theorem essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk {d : ℕ} (A : Fin d → H →L[ℂ] H) :
    essentialCliffordSpectrum A = cliffordSpectrum (fun j ↦ calkinMk ℂ H (A j)) := by
  let _ : PartialOrder (CalkinAlgebra ℂ H) := CStarAlgebra.spectralOrder (CalkinAlgebra ℂ H)
  let _ : StarOrderedRing (CalkinAlgebra ℂ H) :=
    CStarAlgebra.spectralOrderedRing (CalkinAlgebra ℂ H)
  ext lam
  rw [mem_essentialCliffordSpectrum_iff, mem_cliffordSpectrum_iff, not_iff_not,
    ← isUnit_calkinMk_iff_isFredholm, operatorLocalizer_def,
    ← calkinMatrixStarAlgHom_mapStarAlgHom]
  have hmap :
      mapStarAlgHom (calkinStarAlgHom H) (spectralLocalizer A lam) =
        spectralLocalizer (fun j ↦ calkinMk ℂ H (A j)) lam :=
    (mapStarAlgHom_spectralLocalizer (calkinStarAlgHom H) A lam).trans
      (congrArg (fun B ↦ spectralLocalizer B lam) (funext fun j ↦ calkinStarAlgHom_apply (A j)))
  rw [hmap]
  exact starAlgHom_isUnit_map_iff
    (φ := calkinMatrixStarAlgHom (H := H) (Fin (2 ^ (d / 2))))
    (calkinMatrixStarAlgHom_injective (H := H) (n := Fin (2 ^ (d / 2))))

/-- Compact perturbation invariance of the essential Clifford spectrum: if each $K_j$ is compact,
then $\Lambda^{\mathrm{e}}(A + K) = \Lambda^{\mathrm{e}}(A)$. -/
theorem essentialCliffordSpectrum_add_of_isCompactOperator {d : ℕ} (A : Fin d → H →L[ℂ] H)
    {K : Fin d → H →L[ℂ] H} (hK : ∀ j, IsCompactOperator (K j)) :
    essentialCliffordSpectrum (A + K) = essentialCliffordSpectrum A := by
  rw [essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk,
    essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk]
  congr 1; ext j; rw [Pi.add_apply, map_add, calkinMk_eq_zero_iff.mpr (hK j), add_zero]

/-- Unitary conjugation invariance of the Clifford spectrum on a Hilbert space $H$: for
$U \in \mathrm{unitary}\,\mathcal{B}(H)$, $\Lambda(U A_1 U^*, \dots, U A_d U^*) =
\Lambda(A_1, \dots, A_d)$. -/
theorem operator_cliffordSpectrum_conj_unitary {d : ℕ} (U : unitary (H →L[ℂ] H))
    (A : Fin d → H →L[ℂ] H) :
    cliffordSpectrum (fun j ↦ U.1 * A j * star U.1) = cliffordSpectrum A :=
  cliffordSpectrum_conj_unitary U A

/-- Unitary conjugation invariance of the essential Clifford spectrum on a Hilbert space $H$: for
$U \in \mathrm{unitary}\,\mathcal{B}(H)$, $\Lambda^{\mathrm{e}}(U A_1 U^*, \dots, U A_d U^*) =
\Lambda^{\mathrm{e}}(A_1, \dots, A_d)$. -/
theorem essentialCliffordSpectrum_conj_unitary {d : ℕ} (U : unitary (H →L[ℂ] H))
    (A : Fin d → H →L[ℂ] H) :
    essentialCliffordSpectrum (fun j ↦ U.1 * A j * star U.1) = essentialCliffordSpectrum A := by
  rw [essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk,
    essentialCliffordSpectrum_eq_cliffordSpectrum_calkinMk]
  have hU : calkinMk ℂ H U.1 ∈ unitary (CalkinAlgebra ℂ H) := by
    rw [Unitary.mem_iff, star_calkinMk, ← map_mul, ← map_mul, U.2.1, U.2.2, map_one]
    exact ⟨rfl, rfl⟩
  have hfun : (fun j ↦ calkinMk ℂ H (U.1 * A j * star U.1)) =
      fun j ↦ calkinMk ℂ H U.1 * calkinMk ℂ H (A j) * star (calkinMk ℂ H U.1) := by
    ext j; rw [map_mul, map_mul, star_calkinMk]
  rw [hfun]; exact cliffordSpectrum_conj_of_mem_unitary hU _

private lemma linearIsometryEquiv_mem_unitary (e : H ≃ₗᵢ[ℂ] H) :
    (e.toContinuousLinearEquiv : H →L[ℂ] H) ∈ unitary (H →L[ℂ] H) ∧
      star (e.toContinuousLinearEquiv : H →L[ℂ] H) =
        (e.symm.toContinuousLinearEquiv : H →L[ℂ] H) := by
  have hadj : star (e.toContinuousLinearEquiv : H →L[ℂ] H) =
      (e.symm.toContinuousLinearEquiv : H →L[ℂ] H) := by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    exact (e.inner_map_map (e.symm x) y).symm.trans (by simp)
  refine ⟨?_, hadj⟩; rw [Unitary.mem_iff, hadj]; constructor <;> ext x <;> simp

/-- Invariance of the Clifford spectrum under conjugation by $e : H \simeq_{\ell_i} H$. -/
theorem cliffordSpectrum_conj_linearIsometryEquiv {d : ℕ} (e : H ≃ₗᵢ[ℂ] H)
    (A : Fin d → H →L[ℂ] H) :
    cliffordSpectrum (fun j ↦ (e.toContinuousLinearEquiv : H →L[ℂ] H) ∘L A j ∘L
        (e.symm.toContinuousLinearEquiv : H →L[ℂ] H)) =
      cliffordSpectrum A := by
  obtain ⟨hu, hadj⟩ := linearIsometryEquiv_mem_unitary e
  have hfun : (fun j ↦ (e.toContinuousLinearEquiv : H →L[ℂ] H) ∘L A j ∘L
      (e.symm.toContinuousLinearEquiv : H →L[ℂ] H)) =
        fun j ↦ (e.toContinuousLinearEquiv : H →L[ℂ] H) * A j *
          star (e.toContinuousLinearEquiv : H →L[ℂ] H) := by ext j x; rw [hadj]; rfl
  rw [hfun]; exact cliffordSpectrum_conj_of_mem_unitary hu A

/-- Invariance of the essential Clifford spectrum under conjugation by $e : H \simeq_{\ell_i} H$. -/
theorem essentialCliffordSpectrum_conj_linearIsometryEquiv {d : ℕ} (e : H ≃ₗᵢ[ℂ] H)
    (A : Fin d → H →L[ℂ] H) :
    essentialCliffordSpectrum (fun j ↦ (e.toContinuousLinearEquiv : H →L[ℂ] H) ∘L A j ∘L
        (e.symm.toContinuousLinearEquiv : H →L[ℂ] H)) =
      essentialCliffordSpectrum A := by
  obtain ⟨hu, hadj⟩ := linearIsometryEquiv_mem_unitary e
  have hfun : (fun j ↦ (e.toContinuousLinearEquiv : H →L[ℂ] H) ∘L A j ∘L
      (e.symm.toContinuousLinearEquiv : H →L[ℂ] H)) =
        fun j ↦ (e.toContinuousLinearEquiv : H →L[ℂ] H) * A j *
          star (e.toContinuousLinearEquiv : H →L[ℂ] H) := by ext j x; rw [hadj]; rfl
  rw [hfun]; exact essentialCliffordSpectrum_conj_unitary ⟨_, hu⟩ A

end EssentialCliffordSpectrum

end Papers.arxiv_2402_15934

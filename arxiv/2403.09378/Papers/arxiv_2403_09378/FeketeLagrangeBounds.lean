module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovico Bruni Bruno, Wolfgang Erb, "The
   Fekete problem in segmental polynomial interpolation", arXiv:2403.09378,
   https://arxiv.org/abs/2403.09378, DOI: https://doi.org/10.1007/s10543-024-01047-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoFekete
public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoStability
public import Papers.arxiv_2403_09378.Interpolators

/-!
# Fekete Lagrange Bounds and the Nodal Fekete Problem

Formalizes basis-independence of Fekete determinant maximization, uniform Lagrange basis bounds for
normalized and non-normalized Fekete support families, automatic unisolvence of Fekete maximizers,
and the nodal Fekete problem via Gauss–Lobatto–Legendre (GLL) nodes from Ludovico Bruni Bruno and
Wolfgang Erb, *The Fekete problem in segmental polynomial interpolation* (`arXiv:2403.09378`).

## Main declarations

* `Papers.arxiv_2403_09378.abs_det_vandermondeSupport_le_iff_of_basis`,
  `Papers.arxiv_2403_09378.abs_det_vandermondeSegment_le_iff_of_basis`: basis-independence of
  normalized and non-normalized Vandermonde determinant comparisons.
* `Papers.arxiv_2403_09378.isUnisolvent_of_max_vandermondeSupport`,
  `Papers.arxiv_2403_09378.isPureSegmental_and_isUnisolvent_of_max_vandermondeSegment`:
  automatic unisolvence (and pure-segmental regularity in the unnormalized case) of Fekete
  maximizers.
* `Papers.arxiv_2403_09378.abs_avg_lagrangeSupport_le_one_of_fekete`,
  `Papers.arxiv_2403_09378.norm_lagrangeSupport_eq_one_of_fekete`,
  `Papers.arxiv_2403_09378.abs_integral_lagrangeSegment_le_one_of_fekete`: uniform bounds on
  Fekete Lagrange cardinal functions.
* `Papers.arxiv_2403_09378.abs_det_vandermonde_le_gaussLobatto`,
  `Papers.arxiv_2403_09378.abs_det_vandermonde_eq_gaussLobatto_iff_of_strictMono`,
  `Papers.arxiv_2403_09378.sum_basis_sq_gaussLobatto_le_one`,
  `Papers.arxiv_2403_09378.lebesgueSum_gaussLobatto_le_sqrt`,
  `Papers.arxiv_2403_09378.lebesgueSum_gaussLobatto_le_log`: nodal Fekete optimality, Fejér
  condition, and `\sqrt{r}` and logarithmic Lebesgue estimates for GLL nodes.

## Source correspondence

`main.tex` (`arXiv:2403.09378`):
* Basis-independence (`main.tex:449-450, 499, 607`): `abs_det_vandermondeSupport_le_iff_of_basis`,
  `abs_det_vandermondeSegment_le_iff_of_basis`.
* Regular witness existence and unisolvence (`main.tex:455-503`): `exists_isRegular_nodeSupports`,
  `exists_isRegular_concatSupports`, `isUnisolvent_of_max_vandermondeSupport`,
  `isUnisolvent_of_max_nodal_vandermondeSupport`,
  `isPureSegmental_and_isUnisolvent_of_max_vandermondeSegment`.
* Uniform bound on normalized Fekete Lagrange functions (`\label{lem:boundzeronormaveraged}`,
  `main.tex:455-458`): `abs_avg_lagrangeSupport_le_one_of_fekete`,
  `sSup_abs_avg_lagrangeSupport_eq_one_of_fekete`, `norm_lagrangeSupport_eq_one_of_fekete`.
* Nodal Fekete Lagrange sup-norm bound (`\label{lem:normboundnodal}`, `main.tex:481-485`):
  `norm_lagrangeSupport_nodeSupports_eq_one_of_fekete`.
* Non-normalized Fekete segmental integral bound (`\label{lem:integralsegmentalLagrange}`,
  `main.tex:489-494`): `abs_integral_lagrangeSegment_le_one_of_fekete`.
* Nodal Fekete Lebesgue bound (`\label{lem:estimateFeketeNodes}`, `main.tex:500-503`):
  `sum_abs_eval_lagrangeSupport_le_of_fekete`, `norm_supportProjector_nodeSupports_le_of_fekete`.
* Nodal Fekete problem (`\eqref{eq:detVDMproduct}`, Fejér condition,
  `\eqref{eq:sqrtnodLeb}`, and Sündermann logarithmic bound, `main.tex:505-535`):
  `det_vandermondeSupport_monomial_nodeSupports`,
  `eval_nodal_legendre_gaussLobattoNodes_sub_one`, `abs_det_vandermonde_le_gaussLobatto`,
  `abs_det_vandermonde_eq_gaussLobatto_iff_of_strictMono`,
  `sum_basis_sq_gaussLobatto_le_one`, `lebesgueSum_gaussLobatto_le_sqrt`,
  `lebesgueSum_gaussLobatto_le_log`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Topology

namespace Papers.arxiv_2403_09378

/-! ### 1. Basis-Independence and Automatic Unisolvence of Fekete Maximizers -/

/-- Basis-independence of normalized Vandermonde determinant comparison: `|\det V^B(A_1)| ≤
|\det V^B(A_2)|` holds for one basis `B` of `\mathbb{P}_{r-1}` if and only if it holds for every
other basis `B'`. -/
theorem abs_det_vandermondeSupport_le_iff_of_basis {r : ℕ}
    (B B' : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (A₁ A₂ : Fin r → Support) :
    |(vandermondeSupport B A₁).det| ≤ |(vandermondeSupport B A₂).det| ↔
      |(vandermondeSupport B' A₁).det| ≤ |(vandermondeSupport B' A₂).det| := by
  have hpos : 0 < |(B.toMatrix B').det| :=
    abs_pos.mpr (isUnit_iff_ne_zero.mp (B.isUnit_det B'))
  rw [vandermondeSupport_basis_change B B' A₁, vandermondeSupport_basis_change B B' A₂,
    Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul]
  exact (mul_le_mul_iff_left₀ hpos).symm

/-- Basis-independence of non-normalized Vandermonde determinant comparison:
`|\det \widehat{V}^B(S_1)| ≤ |\det \widehat{V}^B(S_2)|` holds for one basis `B` if and only if it
holds for every other basis `B'`. -/
theorem abs_det_vandermondeSegment_le_iff_of_basis {r : ℕ}
    (B B' : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    (S₁ S₂ : Fin r → Support) :
    |(vandermondeSegment B S₁).det| ≤ |(vandermondeSegment B S₂).det| ↔
      |(vandermondeSegment B' S₁).det| ≤ |(vandermondeSegment B' S₂).det| := by
  have hpos : 0 < |(B.toMatrix B').det| :=
    abs_pos.mpr (isUnit_iff_ne_zero.mp (B.isUnit_det B'))
  rw [vandermondeSegment_basis_change B B' S₁, vandermondeSegment_basis_change B B' S₂,
    Matrix.det_mul, Matrix.det_mul, abs_mul, abs_mul]
  exact (mul_le_mul_iff_left₀ hpos).symm

/-- Equidistant nodes in `[-1, 1]` for any `r ≥ 1`, used to witness non-vanishing Vandermonde
determinants. -/
def equidistantNodes (r : ℕ) (i : Fin r) : ℝ :=
  if r ≤ 1 then 0 else -1 + 2 * (i.1 : ℝ) / ((r : ℝ) - 1)

theorem equidistantNodes_mem_Icc (r : ℕ) (i : Fin r) :
    equidistantNodes r i ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [equidistantNodes]
  split_ifs with hr
  · exact ⟨by norm_num, by norm_num⟩
  · have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
    have hden : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := by positivity
    have hi_le : (i.1 : ℝ) ≤ (r : ℝ) - 1 := by
      have hi' : (i.1 : ℕ) + 1 ≤ r := i.2
      have hcast : ((i.1 : ℕ) : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hi'
      linarith
    constructor
    · have : 0 ≤ 2 * (i.1 : ℝ) / ((r : ℝ) - 1) := by positivity
      linarith
    · have : 2 * (i.1 : ℝ) / ((r : ℝ) - 1) ≤ 2 := by
        rw [div_le_iff₀ hden]
        linarith
      linarith

theorem strictMono_equidistantNodes (r : ℕ) : StrictMono (equidistantNodes r) := by
  intro i j hij
  rw [equidistantNodes, equidistantNodes]
  split_ifs with hr
  · omega
  · have hden : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 2 ≤ r)
      linarith
    have hij' : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
    have hmul : 2 * (i.1 : ℝ) < 2 * (j.1 : ℝ) := by linarith
    have hdiv := div_lt_div_of_pos_right hmul hden
    linarith

/-- For every `1 ≤ r`, there exist `r` pairwise distinct nodes in `[-1, 1]` whose node supports
form a regular (hence unisolvent) family. -/
theorem exists_isRegular_nodeSupports {r : ℕ} (hr : 1 ≤ r) :
    ∃ (ξ : Fin r → ℝ) (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1),
      IsRegular (nodeSupports ξ hξ) ∧ IsUnisolvent (nodeSupports ξ hξ) := by
  refine ⟨equidistantNodes r, equidistantNodes_mem_Icc r, ?_⟩
  have hreg : IsRegular (nodeSupports (equidistantNodes r) (equidistantNodes_mem_Icc r)) :=
    (isRegular_nodeSupports_iff _).mpr (strictMono_equidistantNodes r).injective
  exact ⟨hreg, hreg.isUnisolvent hr⟩

/-- For every `1 ≤ r`, there exists a strictly increasing `(r + 1)`-tuple of endpoints in
`[-1, 1]` whose concatenated segments are pure-segmental, regular, and unisolvent. -/
theorem exists_isRegular_concatSupports {r : ℕ} (hr : 1 ≤ r) :
    ∃ (ξ : Fin (r + 1) → ℝ) (hmem : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) (hmono : Monotone ξ),
      IsPureSegmental (concatSupports ξ hmem hmono) ∧
        IsRegular (concatSupports ξ hmem hmono) ∧
        IsUnisolvent (concatSupports ξ hmem hmono) := by
  have hsm := strictMono_equidistantNodes (r + 1)
  refine ⟨equidistantNodes (r + 1), equidistantNodes_mem_Icc (r + 1), hsm.monotone, ?_⟩
  obtain ⟨hseg, hreg⟩ :=
    isRegular_concatSupports_of_strictMono (equidistantNodes_mem_Icc (r + 1)) hsm
  exact ⟨hseg, hreg, hreg.isUnisolvent hr⟩

/-- Any global maximizer `A` of `|\det V^B(A')|` over all support families of size `r ≥ 1` has
nonzero Vandermonde determinant and is therefore unisolvent. -/
theorem isUnisolvent_of_max_vandermondeSupport {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {A : Fin r → Support}
    (hmax : ∀ A' : Fin r → Support,
      |(vandermondeSupport B A').det| ≤ |(vandermondeSupport B A).det|) :
    IsUnisolvent A := by
  obtain ⟨ξ, hξ, _, hunis⟩ := exists_isRegular_nodeSupports hr
  have hne0 : (vandermondeSupport B (nodeSupports ξ hξ)).det ≠ 0 :=
    (isUnisolvent_iff_det_vandermondeSupport_ne_zero B _).mp hunis
  have hpos : 0 < |(vandermondeSupport B A).det| :=
    lt_of_lt_of_le (abs_pos.mpr hne0) (hmax (nodeSupports ξ hξ))
  exact (isUnisolvent_iff_det_vandermondeSupport_ne_zero B A).mpr (abs_pos.mp hpos)

/-- Any global maximizer `ξ` of `|\det V^B(nodeSupports · _)|` over all `r`-node configurations in
`[-1, 1]` (`r ≥ 1`) is unisolvent (hence pairwise distinct). -/
theorem isUnisolvent_of_max_nodal_vandermondeSupport {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {ξ : Fin r → ℝ} (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : ∀ (ξ' : Fin r → ℝ) (hξ' : ∀ i, ξ' i ∈ Set.Icc (-1 : ℝ) 1),
      |(vandermondeSupport B (nodeSupports ξ' hξ')).det| ≤
        |(vandermondeSupport B (nodeSupports ξ hξ)).det|) :
    IsUnisolvent (nodeSupports ξ hξ) := by
  obtain ⟨ξ₀, hξ₀, _, hunis⟩ := exists_isRegular_nodeSupports hr
  have hne0 : (vandermondeSupport B (nodeSupports ξ₀ hξ₀)).det ≠ 0 :=
    (isUnisolvent_iff_det_vandermondeSupport_ne_zero B _).mp hunis
  have hpos : 0 < |(vandermondeSupport B (nodeSupports ξ hξ)).det| :=
    lt_of_lt_of_le (abs_pos.mpr hne0) (hmax ξ₀ hξ₀)
  exact (isUnisolvent_iff_det_vandermondeSupport_ne_zero B _).mpr (abs_pos.mp hpos)

/-- Any global maximizer `S` of `|\det \widehat{V}^B(S')|` over all support families of size
`r ≥ 1` is automatically pure-segmental and unisolvent. -/
theorem isPureSegmental_and_isUnisolvent_of_max_vandermondeSegment {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {S : Fin r → Support}
    (hmax : ∀ S' : Fin r → Support,
      |(vandermondeSegment B S').det| ≤ |(vandermondeSegment B S).det|) :
    IsPureSegmental S ∧ IsUnisolvent S := by
  obtain ⟨ξ, hmem, hmono, hseg₀, _, hunis₀⟩ := exists_isRegular_concatSupports hr
  have hne0 : (vandermondeSegment B (concatSupports ξ hmem hmono)).det ≠ 0 :=
    (det_vandermondeSegment_ne_zero_iff B _).mpr ⟨hseg₀, hunis₀⟩
  have hpos : 0 < |(vandermondeSegment B S).det| :=
    lt_of_lt_of_le (abs_pos.mpr hne0) (hmax (concatSupports ξ hmem hmono))
  exact (det_vandermondeSegment_ne_zero_iff B S).mp (abs_pos.mp hpos)

/-! ### 2. Lagrange Basis Bounds for Fekete Supports -/

/-- For a normalized Fekete support family `A` (`1 ≤ r`), every Lagrange basis polynomial
`\ell_{a_i}` satisfies `|\mathrm{avg}_a(\ell_{a_i})| ≤ 1` for every support `a ⊆ [-1, 1]`. -/
theorem abs_avg_lagrangeSupport_le_one_of_fekete {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {A : Fin r → Support}
    (hmax : ∀ A' : Fin r → Support,
      |(vandermondeSupport B A').det| ≤ |(vandermondeSupport B A).det|)
    (i : Fin r) (a : Support) :
    |a.avg ((lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))| ≤ 1 := by
  have hunis : IsUnisolvent A := isUnisolvent_of_max_vandermondeSupport hr B hmax
  have hdet_pos : 0 < |(vandermondeSupport B A).det| :=
    abs_pos.mpr ((isUnisolvent_iff_det_vandermondeSupport_ne_zero B A).mp hunis)
  rw [avg_lagrangeSupport_eq_det_div B A i a, abs_div]
  exact div_le_one_of_le₀ (hmax (Function.update A i a)) hdet_pos.le

/-- For a normalized Fekete support family `A` (`1 ≤ r`), the supremum over all supports
`a ⊆ [-1, 1]` of `|\mathrm{avg}_a(\ell_{a_i})|` equals `1`. -/
theorem sSup_abs_avg_lagrangeSupport_eq_one_of_fekete {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {A : Fin r → Support}
    (hmax : ∀ A' : Fin r → Support,
      |(vandermondeSupport B A').det| ≤ |(vandermondeSupport B A).det|)
    (i : Fin r) :
    sSup {v : ℝ |
      ∃ a : Support,
        v = |a.avg ((lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))|} = 1 := by
  have hunis : IsUnisolvent A := isUnisolvent_of_max_vandermondeSupport hr B hmax
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨1, A i, ?_⟩ ?_
    · rw [avg_lagrangeSupport hunis i i]
      simp
    · rintro _ ⟨a, rfl⟩
      exact abs_avg_lagrangeSupport_le_one_of_fekete hr B hmax i a
  · refine le_csSup ⟨1, ?_⟩ ⟨A i, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact abs_avg_lagrangeSupport_le_one_of_fekete hr B hmax i a
    · rw [avg_lagrangeSupport hunis i i]
      simp

/-- For a normalized Fekete support family `A` (`1 ≤ r`), each cardinal Lagrange polynomial
satisfies `\Vert \ell_{a_i} \Vert_{\infty, [-1, 1]} = 1`. -/
theorem norm_lagrangeSupport_eq_one_of_fekete {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {A : Fin r → Support}
    (hmax : ∀ A' : Fin r → Support,
      |(vandermondeSupport B A').det| ≤ |(vandermondeSupport B A).det|)
    (i : Fin r) :
    ‖(lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ = 1 := by
  have hunis : IsUnisolvent A := isUnisolvent_of_max_vandermondeSupport hr B hmax
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs]
    have havg := abs_avg_lagrangeSupport_le_one_of_fekete hr B hmax i (Support.node x.1 x.2)
    simpa [Support.avg_node] using havg
  · have h1 : |(A i).avg ((lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))| = 1 := by
      rw [avg_lagrangeSupport hunis i i]
      simp
    calc (1 : ℝ) = |(A i).avg ((lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))| :=
          h1.symm
      _ ≤ ‖(lagrangeSupport A i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ :=
          (A i).abs_avg_le_norm _

/-- For nodal Fekete points `\xi` (`1 ≤ r`), each Lagrange cardinal polynomial has sup-norm `1` on
`[-1, 1]`. -/
theorem norm_lagrangeSupport_nodeSupports_eq_one_of_fekete {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {ξ : Fin r → ℝ} (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : ∀ (ξ' : Fin r → ℝ) (hξ' : ∀ i, ξ' i ∈ Set.Icc (-1 : ℝ) 1),
      |(vandermondeSupport B (nodeSupports ξ' hξ')).det| ≤
        |(vandermondeSupport B (nodeSupports ξ hξ)).det|)
    (i : Fin r) :
    ‖(lagrangeSupport (nodeSupports ξ hξ) i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ = 1 := by
  have hunis : IsUnisolvent (nodeSupports ξ hξ) :=
    isUnisolvent_of_max_nodal_vandermondeSupport hr B hξ hmax
  have hdet_pos : 0 < |(vandermondeSupport B (nodeSupports ξ hξ)).det| :=
    abs_pos.mpr ((isUnisolvent_iff_det_vandermondeSupport_ne_zero B _).mp hunis)
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
    rw [Real.norm_eq_abs]
    let ξ' := Function.update ξ i x.1
    have hξ' : ∀ j, ξ' j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [ξ', x.2]
      · simp [ξ', hji, hξ j]
    have hupd : nodeSupports ξ' hξ' =
        Function.update (nodeSupports ξ hξ) i (Support.node x.1 x.2) := by
      funext j
      ext <;> by_cases hji : j = i
      · subst hji; simp [ξ']
      · simp [ξ', hji]
      · subst hji; simp [ξ']
      · simp [ξ', hji]
    have havg := avg_lagrangeSupport_eq_det_div B (nodeSupports ξ hξ) i (Support.node x.1 x.2)
    rw [Support.avg_node, ← hupd] at havg
    have hdiv :
        |(lagrangeSupport (nodeSupports ξ hξ) i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1) x| =
          |(vandermondeSupport B (nodeSupports ξ' hξ')).det| /
            |(vandermondeSupport B (nodeSupports ξ hξ)).det| := by
      simpa [abs_div] using congrArg abs havg
    rw [hdiv]
    exact div_le_one_of_le₀ (hmax ξ' hξ') hdet_pos.le
  · have h1 : |(lagrangeSupport (nodeSupports ξ hξ) i).eval (ξ i)| = 1 := by
      have ha := avg_lagrangeSupport hunis i i
      simpa [nodeSupports_apply, Support.avg_node] using congrArg abs ha
    calc (1 : ℝ) =
        ‖(lagrangeSupport (nodeSupports ξ hξ) i).toContinuousMapOn
          (Set.Icc (-1 : ℝ) 1) ⟨ξ i, hξ i⟩‖ := by simpa [Real.norm_eq_abs] using h1.symm
      _ ≤ ‖(lagrangeSupport (nodeSupports ξ hξ) i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ :=
          ContinuousMap.norm_coe_le_norm _ _

/-- For a non-normalized segmental Fekete family `S` (`1 ≤ r`), `S` is pure-segmental and
unisolvent, and every segment `s ⊆ [-1, 1]` satisfies
`|\int_s \widehat{\ell}_{s_i}(x)\, \mathrm{d}x| ≤ 1`. -/
theorem abs_integral_lagrangeSegment_le_one_of_fekete {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {S : Fin r → Support}
    (hmax : ∀ S' : Fin r → Support,
      |(vandermondeSegment B S').det| ≤ |(vandermondeSegment B S).det|)
    (i : Fin r) (s : Support) :
    IsPureSegmental S ∧ IsUnisolvent S ∧
      |∫ x in s.left..s.right, (lagrangeSegment S i).eval x| ≤ 1 := by
  obtain ⟨hseg, hunis⟩ := isPureSegmental_and_isUnisolvent_of_max_vandermondeSegment hr B hmax
  have hdet_pos : 0 < |(vandermondeSegment B S).det| :=
    abs_pos.mpr ((det_vandermondeSegment_ne_zero_iff B S).mpr ⟨hseg, hunis⟩)
  refine ⟨hseg, hunis, ?_⟩
  rw [integral_lagrangeSegment_eq_det_div B S i s, abs_div]
  exact div_le_one_of_le₀ (hmax (Function.update S i s)) hdet_pos.le

/-! ### 3. The Nodal Fekete Problem and Gauss–Lobatto–Legendre Nodes -/

/-- For nodal Fekete points `\xi` (`1 ≤ r`), the Lebesgue sum at every `x ∈ [-1, 1]` is bounded by
`r`. -/
theorem sum_abs_eval_lagrangeSupport_le_of_fekete {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {ξ : Fin r → ℝ} (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : ∀ (ξ' : Fin r → ℝ) (hξ' : ∀ i, ξ' i ∈ Set.Icc (-1 : ℝ) 1),
      |(vandermondeSupport B (nodeSupports ξ' hξ')).det| ≤
        |(vandermondeSupport B (nodeSupports ξ hξ)).det|)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i : Fin r, |(lagrangeSupport (nodeSupports ξ hξ) i).eval x| ≤ r := by
  have hterm : ∀ i : Fin r, |(lagrangeSupport (nodeSupports ξ hξ) i).eval x| ≤ 1 := fun i ↦ by
    have hnorm := norm_lagrangeSupport_nodeSupports_eq_one_of_fekete hr B hξ hmax i
    have hcoe := ContinuousMap.norm_coe_le_norm
      ((lagrangeSupport (nodeSupports ξ hξ) i).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨x, hx⟩
    rw [hnorm, Real.norm_eq_abs] at hcoe
    simpa using hcoe
  calc ∑ i : Fin r, |(lagrangeSupport (nodeSupports ξ hξ) i).eval x|
      ≤ ∑ _i : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = r := by simp

/-- For nodal Fekete points `\xi` (`1 ≤ r`), the interpolation operator norm satisfies
`\Vert \Pi_r(\mathcal{X}^{\mathrm{Fek}}) \Vert_{\mathrm{op}} ≤ r`. -/
theorem norm_supportProjector_nodeSupports_le_of_fekete {r : ℕ} (hr : 1 ≤ r)
    (B : Module.Basis (Fin r) ℝ (Polynomial.degreeLE ℝ (r - 1 : ℕ)))
    {ξ : Fin r → ℝ} (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1)
    (hmax : ∀ (ξ' : Fin r → ℝ) (hξ' : ∀ i, ξ' i ∈ Set.Icc (-1 : ℝ) 1),
      |(vandermondeSupport B (nodeSupports ξ' hξ')).det| ≤
        |(vandermondeSupport B (nodeSupports ξ hξ)).det|) :
    ‖supportProjector (nodeSupports ξ hξ)‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, supportProjector_apply]
  calc |∑ i : Fin r, (nodeSupports ξ hξ i).avg f * (lagrangeSupport (nodeSupports ξ hξ) i).eval x.1|
      ≤ ∑ i : Fin r,
          |(nodeSupports ξ hξ i).avg f * (lagrangeSupport (nodeSupports ξ hξ) i).eval x.1| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin r, |(nodeSupports ξ hξ i).avg f| *
          |(lagrangeSupport (nodeSupports ξ hξ) i).eval x.1| := by
        refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin r, ‖f‖ * |(lagrangeSupport (nodeSupports ξ hξ) i).eval x.1| := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          ((nodeSupports ξ hξ i).abs_avg_le_norm f) (abs_nonneg _)
    _ = ‖f‖ * ∑ i : Fin r, |(lagrangeSupport (nodeSupports ξ hξ) i).eval x.1| := by
        rw [← Finset.mul_sum]
    _ ≤ ‖f‖ * (r : ℝ) :=
        mul_le_mul_of_nonneg_left
          (sum_abs_eval_lagrangeSupport_le_of_fekete hr B hξ hmax x.2) (norm_nonneg f)
    _ = (r : ℝ) * ‖f‖ := mul_comm _ _

/-- Product formula for the monomial nodal Vandermonde determinant:
`\det V^{\mathfrak{M}}(\mathcal{X}) = \prod_{i < j} (\xi_j - \xi_i)`. -/
theorem det_vandermondeSupport_monomial_nodeSupports {r : ℕ} (hr : 1 ≤ r) (ξ : Fin r → ℝ)
    (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) :
    (vandermondeSupport (monomialBasis hr) (nodeSupports ξ hξ)).det =
      ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (ξ j - ξ i) := by
  rw [vandermondeSupport_monomial_nodeSupports hr ξ hξ, Matrix.det_vandermonde]

/-- For `2 ≤ r`, the `r`-point Gauss–Lobatto–Legendre nodes are roots of `(1 - X^2) P_{r-1}'`. -/
theorem eval_nodal_legendre_gaussLobattoNodes_sub_one {r : ℕ} (hr : 2 ≤ r)
    (j : Fin ((r - 1) + 1)) :
    ((1 - Polynomial.X ^ 2) * (Polynomial.legendre (r - 1)).derivative).eval
      (Quadrature.gaussLobattoNodes (r - 1) j) = 0 :=
  Quadrature.eval_nodal_legendre_gaussLobattoNodes (by omega) j

/-- Solution to the nodal Fekete problem: for `2 ≤ r` and any `r`-tuple `\xi` in `[-1, 1]`,
`|\prod_{i < j} (\xi_j - \xi_i)|` is bounded above by the value at the GLL nodes. -/
theorem abs_det_vandermonde_le_gaussLobatto {r : ℕ} (hr : 2 ≤ r)
    {ξ : Fin ((r - 1) + 1) → ℝ} (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) :
    |(Matrix.vandermonde ξ).det| ≤
      |(Matrix.vandermonde (Quadrature.gaussLobattoNodes (r - 1))).det| :=
  Quadrature.abs_det_vandermonde_le_gaussLobattoNodes (by omega) hξ

/-- Uniqueness of the nodal Fekete maximizer among strictly increasing tuples `\xi` in `[-1, 1]`
for `2 ≤ r`: equality holds if and only if `\xi` equals the Gauss–Lobatto–Legendre nodes. -/
theorem abs_det_vandermonde_eq_gaussLobatto_iff_of_strictMono {r : ℕ} (hr : 2 ≤ r)
    {ξ : Fin ((r - 1) + 1) → ℝ} (hmono : StrictMono ξ)
    (hξ : ∀ i, ξ i ∈ Set.Icc (-1 : ℝ) 1) :
    |(Matrix.vandermonde ξ).det| =
        |(Matrix.vandermonde (Quadrature.gaussLobattoNodes (r - 1))).det| ↔
      ξ = Quadrature.gaussLobattoNodes (r - 1) :=
  Quadrature.abs_det_vandermonde_eq_gaussLobattoNodes_iff_of_strictMono (by omega) hmono hξ

/-- Fejér's condition for GLL nodes: `\sum_{j=0}^{r-1} \ell_{\xi_j}(x)^2 ≤ 1` on `[-1, 1]`. -/
theorem sum_basis_sq_gaussLobatto_le_one {r : ℕ} (hr : 2 ≤ r) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j : Fin ((r - 1) + 1),
      ((Lagrange.basis Finset.univ (Quadrature.gaussLobattoNodes (r - 1)) j).eval x) ^ 2 ≤ 1 :=
  Quadrature.sum_basis_sq_gaussLobattoNodes_le_one (by omega) hx

/-- Fejér's `\sqrt{r}` Lebesgue constant estimate for GLL nodes on `[-1, 1]`, via Cauchy–Schwarz
and Fejér's condition. -/
theorem lebesgueSum_gaussLobatto_le_sqrt {r : ℕ} (hr : 2 ≤ r) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Lagrange.lebesgueSum (Quadrature.gaussLobattoNodes (r - 1)) x ≤
      Real.sqrt ((r - 1 : ℕ) + 1) := by
  let p := r - 1
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin (p + 1)))
    (fun _ ↦ (1 : ℝ))
    (fun j ↦ |(Lagrange.basis Finset.univ (Quadrature.gaussLobattoNodes p) j).eval x|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hfejer := sum_basis_sq_gaussLobatto_le_one hr hx
  have hsq_le :
      (Lagrange.lebesgueSum (Quadrature.gaussLobattoNodes p) x) ^ 2 ≤ ((p : ℝ) + 1) := by
    rw [Lagrange.lebesgueSum_apply]
    calc (∑ j : Fin (p + 1),
            |(Lagrange.basis Finset.univ (Quadrature.gaussLobattoNodes p) j).eval x|) ^ 2
        ≤ ((p + 1 : ℕ) : ℝ) * ∑ j : Fin (p + 1),
            ((Lagrange.basis Finset.univ (Quadrature.gaussLobattoNodes p) j).eval x) ^ 2 := hcs
      _ ≤ ((p + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hfejer (by positivity)
      _ = (p : ℝ) + 1 := by push_cast; ring
  have hle_sqrt := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq (Lagrange.lebesgueSum_nonneg _ _)] at hle_sqrt

/-- Sündermann's logarithmic Lebesgue bound for GLL nodes (`2 ≤ r`). -/
theorem lebesgueSum_gaussLobatto_le_log {r : ℕ} (hr : 2 ≤ r) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Lagrange.lebesgueSum (Quadrature.gaussLobattoNodes (r - 1)) x ≤
      Quadrature.gaussLobattoLebesgueConst * (1 + Real.log (r - 1 : ℕ)) :=
  Quadrature.lebesgueSum_gaussLobattoNodes_le (by omega) hx

end Papers.arxiv_2403_09378

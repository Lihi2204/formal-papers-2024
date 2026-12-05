module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michela Mancini, John A. Christian, "On the
   Intersection of Two Conics", arXiv:2403.08953, https://arxiv.org/abs/2403.08953v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08953.QuarticFormula
public import Papers.arxiv_2403_08953.SingleTangencyFallback

/-!
# Conic Intersection Algorithms and Self-Polar Edge-Case Counterexamples

Formalization of Appendix A (`\label{alg:method2}`, lines 698--713; `\label{alg:cap}`,
lines 716--742) of Mancini and Christian, *On the Intersection of Two Conics*,
`arXiv:2403.08953`, under standard Lean axioms.

## Main declarations

* Algorithm 1 (canonical parabola + Ferrari quartic solver): `canonicalMethodFinset`,
  `canonicalMethodFinset_def`, `coe_canonicalMethodFinset_eq_inter`,
  `canonicalMethodFinset_card_le_four`, `alg_method2_complete`.
* Algorithm 2 (self-polar triangle diagonal & single-tangency branches): `algCapDiagFinset`,
  `algCapDiagFinset_def`, `coe_algCapDiagFinset_eq_inter`, `algCapDiagFinset_card_le_four`,
  `algCapSingleTangencyFinset`, `algCapSingleTangencyFinset_def`,
  `coe_algCapSingleTangencyFinset_eq_inter`, `algCapSingleTangencyFinset_card_le_three`,
  `exists_unitPoint_noThreeCollinear4`, `alg_cap_sound_and_complete`.
* Rational counterexamples to unguarded steps in `\label{alg:cap}`:
  `erratum_alg2_line721_single_tangency`, `erratum_alg2_line733_collinear_unit_point`,
  `erratum_alg2_line737_double_tangency_delta_zero`.

## Source correspondence

Corresponds to `template.tex`, Appendix A
(`\label{sec:pseudocodes}`, lines 695--742) for `arXiv:2403.08953v1`:

* `\label{alg:method2}` (lines 698--713): `canonicalMethodFinset`,
  `coe_canonicalMethodFinset_eq_inter`, `canonicalMethodFinset_card_le_four`,
  `alg_method2_complete`. Note that line 704 prints `\lambda_{1,2,3}` in place of
  `\lambda_{0,1,2}` (cf. line 724 and Eq. `\eqref{eq:lambdas}`), and line 707 passes Eq.
  `\eqref{eq:quartic}` directly to Appendix B (which assumes $a \neq 0$); `canonicalMethodFinset`
  guards the degree-`< 4` case $c_2' = 0$ (i.e. $p_1 \in C_2$) by inserting $[p_1]$ alongside the
  roots of `canonicalQuarticPoly C₂'`.
* `\label{alg:cap}` (lines 716--742):
  - Single-tangency branch (lines 721--732): `algCapSingleTangencyFinset`,
    `coe_algCapSingleTangencyFinset_eq_inter`, `algCapSingleTangencyFinset_card_le_three`.
  - Diagonal branch (lines 733--740): `algCapDiagFinset`, `coe_algCapDiagFinset_eq_inter`,
    `algCapDiagFinset_card_le_four`.
  - Combined soundness theorem: `alg_cap_sound_and_complete`.

## Formalization Notes

Errata notes and three compiled counterexamples over $\mathbb{Q}$ for `arXiv:2403.08953v1`,
Appendix A:

1. **Algorithm 1 line 704 & line 707**: line 704 writes `\lambda_{1,2,3}`
   for `\lambda_{0,1,2}`; line 707 applies Appendix B (requiring $a \neq 0$) without guarding
   $c_2' = 0$ ($p_1 \in C_2$, degree $< 4$).
2. **Algorithm 2 line 721**: under single tangency, `C₂⁻¹ * C₁` fails to be
   diagonalizable (`erratum_alg2_line721_single_tangency` on $C_1 = 2(x^2 - y z)$ and
   $C_2 = 10 x^2 - 6 x z - 8 y z + 4 z^2$): every nonzero eigenvector is a multiple of
   $[0, 1, 0]$ (on $C_1 \cap C_2$) or $[1, 3, 0]$ (on neither conic), so no two projectively
   distinct eigenvectors lie on $C_1 \cap C_2$ and no three eigenvectors are linearly independent.
3. **Algorithm 2 line 733**: fixing $p_3 = [1, 1, 1]^\top$ can violate general
   position (`erratum_alg2_line733_collinear_unit_point` on $4 x^2 - 4 y^2 + 16 y z - 4 z^2 = 0$
   and $4 x^2 - 4 y^2 + 20 y z - 4 z^2 = 0$): for every common self-polar triangle
   $(q_0, q_1, q_2)$, `¬ NoThreeCollinear4 q₀ q₁ q₂ ![1, 1, 1]` and
   `(frameHomography q₀ q₁ q₂ ![1, 1, 1]).det = 0`.
4. **Algorithm 2 line 737**: double tangency admits non-diagonalizing or
   $\Delta = 0$ frames (`erratum_alg2_line737_double_tangency_delta_zero` on
   $\mathrm{diag}(1, 1, -1)$ and $\mathrm{diag}(1, 2, -1)$): the common self-polar triangle
   $(e_0, e_2, e_1)$ has no vertex on $C_1$ or $C_2$ and passes `NoThreeCollinear4` with
   $p_3 = [1, 1, 1]^\top$, yet $\Delta = c_1' a_2' - a_1' c_2' = 0$ and both intersection points
   $[\pm 1, 0, 1]$ have $z' = 0$ in this frame, unreachable by $[\pm s_x, \pm s_y, 1]^\top$.
-/

@[expose] public section

open Matrix Polynomial
open scoped Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_08953

/-! ### Algorithm 1: Canonical Parabola and Ferrari Quartic Solver -/

section CanonicalAlgorithm

/-- Finite set of complex projective intersection points of a nonsingular symmetric conic `C₁`
with a conic `C₂` computed from three projectively distinct points `p₁, p₂, p₃` on `C₁`.

Constructs `H := canonicalParabolaFrame C₁ p₁ p₂ p₃` and `C₂' := Hᵀ * C₂ * H`. Note that in
the canonical coordinate construction, the homography scalars are `(λ₀, λ₁, λ₂)` (correcting
the `λ₁,₂,₃` indexing typo in the source pseudocode). When `conicCoeffC C₂' = 0` (equivalently
`p₁ ∈ C₂`, where `canonicalQuarticPoly C₂'` has degree strictly less than `4` and the quartic
solver assuming nonzero leading coefficient does not apply), the point `[p₁]` at infinity is
inserted alongside the affine intersections coming from the roots of `canonicalQuarticPoly C₂'`;
otherwise all four Ferrari--Cardano roots `ferrariRoots` of `canonicalQuarticPoly C₂'` are mapped
back via `canonicalIntersectionPoint H`. -/
noncomputable def canonicalMethodFinset {C₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) ℂ)
    {p₁ p₂ p₃ : Fin 3 → ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₂ hp₂)
    (h₁₃ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₃ hp₃)
    (h₂₃ : Projectivization.mk ℂ p₂ hp₂ ≠ Projectivization.mk ℂ p₃ hp₃) :
    Finset (ℙ ℂ (Fin 3 → ℂ)) :=
  let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
  let C₂' := Hᵀ * C₂ * H
  let hH := canonicalParabolaFrame_det_ne_zero (by norm_num) hC₁sym hC₁det hp₁ hp₂ hp₃
    h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  let _ := Classical.decEq ℂ
  let _ := Classical.decEq (ℙ ℂ (Fin 3 → ℂ))
  if conicCoeffC C₂' = 0 then
    insert (Projectivization.mk ℂ p₁ hp₁)
      ((canonicalQuarticPoly C₂').roots.toFinset.image fun x' ↦
        Projectivization.mk ℂ (canonicalIntersectionPoint H x')
          (canonicalIntersectionPoint_ne_zero hH x'))
  else
    (Finset.univ : Finset (Fin 4)).image fun i ↦
      Projectivization.mk ℂ
        (canonicalIntersectionPoint H
          (ferrariRoots (conicCoeffC C₂') (conicCoeffB C₂')
            (conicCoeffA C₂' + conicCoeffE C₂') (conicCoeffD C₂') (conicCoeffF C₂') i))
        (canonicalIntersectionPoint_ne_zero hH _)

/-- Explicit unfolding of `canonicalMethodFinset`. -/
theorem canonicalMethodFinset_def {C₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) ℂ)
    {p₁ p₂ p₃ : Fin 3 → ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₂ hp₂)
    (h₁₃ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₃ hp₃)
    (h₂₃ : Projectivization.mk ℂ p₂ hp₂ ≠ Projectivization.mk ℂ p₃ hp₃) :
    canonicalMethodFinset hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ =
      let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
      let C₂' := Hᵀ * C₂ * H
      let hH := canonicalParabolaFrame_det_ne_zero (by norm_num) hC₁sym hC₁det hp₁ hp₂ hp₃
        h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
      let _ := Classical.decEq ℂ
      let _ := Classical.decEq (ℙ ℂ (Fin 3 → ℂ))
      if conicCoeffC C₂' = 0 then
        insert (Projectivization.mk ℂ p₁ hp₁)
          ((canonicalQuarticPoly C₂').roots.toFinset.image fun x' ↦
            Projectivization.mk ℂ (canonicalIntersectionPoint H x')
              (canonicalIntersectionPoint_ne_zero hH x'))
      else
        (Finset.univ : Finset (Fin 4)).image fun i ↦
          Projectivization.mk ℂ
            (canonicalIntersectionPoint H
              (ferrariRoots (conicCoeffC C₂') (conicCoeffB C₂')
                (conicCoeffA C₂' + conicCoeffE C₂') (conicCoeffD C₂') (conicCoeffF C₂') i))
            (canonicalIntersectionPoint_ne_zero hH _) := rfl

/-- Soundness and exactness of `canonicalMethodFinset`: for any nonsingular symmetric `C₁` and
symmetric `C₂` not a scalar multiple of `C₁`, the coerced finset equals
`ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂`. -/
theorem coe_canonicalMethodFinset_eq_inter {C₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) {C₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₂sym : C₂.IsSymm) (hnot : ∀ α : ℂ, C₂ ≠ α • C₁)
    {p₁ p₂ p₃ : Fin 3 → ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₂ hp₂)
    (h₁₃ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₃ hp₃)
    (h₂₃ : Projectivization.mk ℂ p₂ hp₂ ≠ Projectivization.mk ℂ p₃ hp₃) :
    (canonicalMethodFinset hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ :
        Set (ℙ ℂ (Fin 3 → ℂ))) =
      ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ := by
  classical
  let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
  let C₂' := Hᵀ * C₂ * H
  have hPne : canonicalQuarticPoly C₂' ≠ 0 :=
    canonicalQuarticPoly_ne_zero_of_not_smul (by norm_num) hC₁sym hC₁det hC₂sym hnot
      hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  have hp1_iff : conicCoeffC C₂' = 0 ↔ EuclideanGeometry.IsOnConic C₂ p₁ :=
    conicCoeffC_canonical_eq_zero_iff (by norm_num) hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
      h₁₂ h₁₃ h₂₃
  rw [canonicalMethodFinset_def]
  dsimp only
  split_ifs with hc
  · have hp1_on : EuclideanGeometry.IsOnConic C₂ p₁ := hp1_iff.mp hc
    ext q
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image,
      Multiset.mem_toFinset, mem_roots', ne_eq, IsRoot.def]
    rw [mem_projectiveConicSet_inter_canonical_iff (by norm_num) hC₁sym hC₁det C₂ hp₁ hp₂ hp₃
      h₁ h₂ h₃ h₁₂ h₁₃ h₂₃]
    exact ⟨fun h ↦ h.elim (fun hr ↦ Or.inr ⟨hp1_on, hr⟩)
        (fun ⟨x', ⟨_, hev⟩, hr⟩ ↦ Or.inl ⟨x', hev, hr.symm⟩),
      fun h ↦ h.elim (fun ⟨x', hev, hr⟩ ↦ Or.inr ⟨x', ⟨hPne, hev⟩, hr.symm⟩)
        (fun ⟨_, hr⟩ ↦ Or.inl hr)⟩
  · have hp1_off : ¬ EuclideanGeometry.IsOnConic C₂ p₁ := fun hon ↦ hc (hp1_iff.mpr hon)
    ext q
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    rw [mem_projectiveConicSet_inter_canonical_iff (by norm_num) hC₁sym hC₁det C₂ hp₁ hp₂ hp₃
      h₁ h₂ h₃ h₁₂ h₁₃ h₂₃]
    have heval_iff : ∀ x' : ℂ, (canonicalQuarticPoly C₂').eval x' = 0 ↔
        ∃ i : Fin 4, x' = ferrariRoots (conicCoeffC C₂') (conicCoeffB C₂')
          (conicCoeffA C₂' + conicCoeffE C₂') (conicCoeffD C₂') (conicCoeffF C₂') i :=
      fun x' ↦ by
        rw [canonicalQuarticPoly_eq_poly]
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
        exact eval_eq_zero_iff_mem_ferrariRoots hc _ _ _ _ x'
    constructor
    · rintro ⟨i, rfl⟩
      exact Or.inl ⟨_, (heval_iff _).mpr ⟨i, rfl⟩, rfl⟩
    · rintro (⟨x', hx', rfl⟩ | ⟨hon, _⟩)
      · obtain ⟨i, rfl⟩ := (heval_iff x').mp hx'
        exact ⟨i, rfl⟩
      · exact absurd hon hp1_off

/-- `canonicalMethodFinset` always has cardinality at most `4`. -/
theorem canonicalMethodFinset_card_le_four {C₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) ℂ)
    {p₁ p₂ p₃ : Fin 3 → ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₂ hp₂)
    (h₁₃ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₃ hp₃)
    (h₂₃ : Projectivization.mk ℂ p₂ hp₂ ≠ Projectivization.mk ℂ p₃ hp₃) :
    (canonicalMethodFinset hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃).card ≤ 4 := by
  classical
  rw [canonicalMethodFinset_def]
  dsimp only
  split_ifs with hc
  · have hlt : (canonicalQuarticPoly
        ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
          canonicalParabolaFrame C₁ p₁ p₂ p₃)).natDegree < 4 :=
      (canonicalQuarticPoly_natDegree_lt_four_iff_coeffC _).mpr hc
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans ?_)
    exact (Polynomial.card_roots' _).trans (by omega)
  · exact (Finset.card_image_le (s := (Finset.univ : Finset (Fin 4)))).trans (by simp)

/-- Completeness of the canonical parabola method over $\mathbb{C}$: for any nonsingular
symmetric `C₁` and symmetric `C₂` not a scalar multiple of `C₁`, there exists a finset `S`
of cardinality at most `4` (constructed via `exists_three_points_on_conic_of_isAlgClosed` and
`canonicalMethodFinset`) equal to `ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂`. -/
theorem alg_method2_complete {C₁ C₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (hC₂sym : C₂.IsSymm)
    (hnot : ∀ α : ℂ, C₂ ≠ α • C₁) :
    ∃ S : Finset (ℙ ℂ (Fin 3 → ℂ)), S.card ≤ 4 ∧
      (S : Set (ℙ ℂ (Fin 3 → ℂ))) = ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ := by
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
    exists_three_points_on_conic_of_isAlgClosed (by norm_num) hC₁sym hC₁det
  exact ⟨canonicalMethodFinset hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃,
    canonicalMethodFinset_card_le_four hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃,
    coe_canonicalMethodFinset_eq_inter hC₁sym hC₁det hC₂sym hnot hp₁ hp₂ hp₃ h₁ h₂ h₃
      h₁₂ h₁₃ h₂₃⟩

end CanonicalAlgorithm

/-! ### Algorithm 2: Self-Polar Triangle and Single-Tangency Solver -/

section SelfPolarAlgorithm

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]; push_cast
    rw [show (2 : ℂ) * (Complex.log z / 2) = Complex.log z by ring1, Complex.exp_log hz]

/-- Four-point complex intersection finset in the simultaneous diagonal frame of a common
self-polar triangle `(p₀, p₁, p₂)` with unit point `p₃` satisfying `NoThreeCollinear4`. -/
noncomputable def algCapDiagFinset (C₁ C₂ : Matrix (Fin 3) (Fin 3) ℂ)
    (p₀ p₁ p₂ p₃ : Fin 3 → ℂ) (hntc : NoThreeCollinear4 p₀ p₁ p₂ p₃) :
    Finset (ℙ ℂ (Fin 3 → ℂ)) :=
  let H := frameHomography p₀ p₁ p₂ p₃
  let C₁' := Hᵀ * C₁ * H
  let C₂' := Hᵀ * C₂ * H
  let Δ := C₂' 0 0 * C₁' 1 1 - C₁' 0 0 * C₂' 1 1
  let sx := Complex.sqrt ((C₁' 2 2 * C₂' 1 1 - C₂' 2 2 * C₁' 1 1) / Δ)
  let sy := Complex.sqrt ((C₂' 2 2 * C₁' 0 0 - C₁' 2 2 * C₂' 0 0) / Δ)
  let _ := Classical.decEq (ℙ ℂ (Fin 3 → ℂ))
  { Projectivization.mk ℂ (H.mulVec ![sx, sy, 1])
      ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)),
    Projectivization.mk ℂ (H.mulVec ![-sx, -sy, 1])
      ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)),
    Projectivization.mk ℂ (H.mulVec ![sx, -sy, 1])
      ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)),
    Projectivization.mk ℂ (H.mulVec ![-sx, sy, 1])
      ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)) }

/-- Explicit unfolding of `algCapDiagFinset`. -/
theorem algCapDiagFinset_def (C₁ C₂ : Matrix (Fin 3) (Fin 3) ℂ)
    (p₀ p₁ p₂ p₃ : Fin 3 → ℂ) (hntc : NoThreeCollinear4 p₀ p₁ p₂ p₃) :
    algCapDiagFinset C₁ C₂ p₀ p₁ p₂ p₃ hntc =
      let H := frameHomography p₀ p₁ p₂ p₃
      let C₁' := Hᵀ * C₁ * H
      let C₂' := Hᵀ * C₂ * H
      let Δ := C₂' 0 0 * C₁' 1 1 - C₁' 0 0 * C₂' 1 1
      let sx := Complex.sqrt ((C₁' 2 2 * C₂' 1 1 - C₂' 2 2 * C₁' 1 1) / Δ)
      let sy := Complex.sqrt ((C₂' 2 2 * C₁' 0 0 - C₁' 2 2 * C₂' 0 0) / Δ)
      let _ := Classical.decEq (ℙ ℂ (Fin 3 → ℂ))
      { Projectivization.mk ℂ (H.mulVec ![sx, sy, 1])
          ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)),
        Projectivization.mk ℂ (H.mulVec ![-sx, -sy, 1])
          ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)),
        Projectivization.mk ℂ (H.mulVec ![sx, -sy, 1])
          ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)),
        Projectivization.mk ℂ (H.mulVec ![-sx, sy, 1])
          ((frameHomography_mulVec_ne_zero_iff hntc _).mpr (by simp)) } := rfl

/-- Soundness and exactness of `algCapDiagFinset` when `(p₀, p₁, p₂)` is a common self-polar
triangle for symmetric `C₁, C₂`, `NoThreeCollinear4 p₀ p₁ p₂ p₃` holds, and `Δ ≠ 0`. -/
theorem coe_algCapDiagFinset_eq_inter {C₁ C₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁ : C₁.IsSymm) (hC₂ : C₂.IsSymm) {p₀ p₁ p₂ p₃ : Fin 3 → ℂ}
    (hntc : NoThreeCollinear4 p₀ p₁ p₂ p₃)
    (hsp₁ : IsSelfPolarTriangle C₁ p₀ p₁ p₂) (hsp₂ : IsSelfPolarTriangle C₂ p₀ p₁ p₂)
    (hΔ : ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₂ * frameHomography p₀ p₁ p₂ p₃) 0 0 *
        ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₁ * frameHomography p₀ p₁ p₂ p₃) 1 1 -
      ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₁ * frameHomography p₀ p₁ p₂ p₃) 0 0 *
        ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₂ * frameHomography p₀ p₁ p₂ p₃) 1 1 ≠ 0) :
    (algCapDiagFinset C₁ C₂ p₀ p₁ p₂ p₃ hntc : Set (ℙ ℂ (Fin 3 → ℂ))) =
      ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ := by
  let H := frameHomography p₀ p₁ p₂ p₃
  let C₁' := Hᵀ * C₁ * H
  let C₂' := Hᵀ * C₂ * H
  let Δ := C₂' 0 0 * C₁' 1 1 - C₁' 0 0 * C₂' 1 1
  let sx := Complex.sqrt ((C₁' 2 2 * C₂' 1 1 - C₂' 2 2 * C₁' 1 1) / Δ)
  let sy := Complex.sqrt ((C₂' 2 2 * C₁' 0 0 - C₁' 2 2 * C₂' 0 0) / Δ)
  have hsx : sx ^ 2 = (C₁' 2 2 * C₂' 1 1 - C₂' 2 2 * C₁' 1 1) / Δ := complex_sqrt_sq _
  have hsy : sy ^ 2 = (C₂' 2 2 * C₁' 0 0 - C₁' 2 2 * C₂' 0 0) / Δ := complex_sqrt_sq _
  have hD₁ : C₁' = Matrix.diagonal ![C₁' 0 0, C₁' 1 1, C₁' 2 2] := by
    dsimp only [C₁', H]
    rw [(isSelfPolarTriangle_iff_frameHomography_diagonal hC₁ hntc).mp hsp₁]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hD₂ : C₂' = Matrix.diagonal ![C₂' 0 0, C₂' 1 1, C₂' 2 2] := by
    dsimp only [C₂', H]
    rw [(isSelfPolarTriangle_iff_frameHomography_diagonal hC₂ hntc).mp hsp₂]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hHdet : H.det ≠ 0 := frameHomography_det_ne_zero hntc
  have hHinv : H⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hHdet
  rw [algCapDiagFinset_def]
  dsimp only
  ext p
  let q := Projectivization.mk ℂ (H⁻¹.mulVec p.rep) (by
    rw [ne_eq, mulVec_eq_zero_iff_of_det_ne_zero hHinv]; exact p.rep_ne_zero)
  have hmem1 : p ∈ ProjectiveConicSet C₁ ↔ q ∈ ProjectiveConicSet C₁' := by
    rw [mem_projectiveConicSet_iff, mem_projectiveConicSet_iff,
      ← isOnConic_frameHomography_inv_iff C₁ hntc p.rep]
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (H⁻¹.mulVec p.rep) _
    rw [← hu, Units.smul_def]; exact (EuclideanGeometry.isOnConic_smul_iff u.ne_zero).symm
  have hmem2 : p ∈ ProjectiveConicSet C₂ ↔ q ∈ ProjectiveConicSet C₂' := by
    rw [mem_projectiveConicSet_iff, mem_projectiveConicSet_iff,
      ← isOnConic_frameHomography_inv_iff C₂ hntc p.rep]
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (H⁻¹.mulVec p.rep) _
    rw [← hu, Units.smul_def]; exact (EuclideanGeometry.isOnConic_smul_iff u.ne_zero).symm
  have hq_iff : q ∈ ProjectiveConicSet C₁' ∩ ProjectiveConicSet C₂' ↔
      q = Projectivization.mk ℂ ![sx, sy, 1] (by simp) ∨
      q = Projectivization.mk ℂ ![-sx, -sy, 1] (by simp) ∨
      q = Projectivization.mk ℂ ![sx, -sy, 1] (by simp) ∨
      q = Projectivization.mk ℂ ![-sx, sy, 1] (by simp) := by
    rw [hD₁, hD₂]; exact projectiveConicSet_diagonal_pair_iff_sqrt hΔ hsx hsy q
  have hH_eq : ∀ {v : Fin 3 → ℂ} (hv : v ≠ 0) (hv' : H.mulVec v ≠ 0),
      p = Projectivization.mk ℂ (H.mulVec v) hv' ↔ q = Projectivization.mk ℂ v hv := by
    intro v hv hv'
    constructor
    · intro hpv
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ p.rep_ne_zero hv').mp
        (p.mk_rep.trans hpv)
      refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ hv).mpr ⟨c, ?_⟩
      calc (c : ℂ) • v = (c : ℂ) • (H⁻¹.mulVec (H.mulVec v)) := by
            rw [frameHomography_inv_mulVec_mulVec hntc]
        _ = H⁻¹.mulVec ((c : ℂ) • H.mulVec v) := by rw [mulVec_smul]
        _ = H⁻¹.mulVec p.rep := by rw [← Units.smul_def, hc]
    · intro hqv
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ q.rep_ne_zero hv).mp
        (q.mk_rep.trans hqv)
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (H⁻¹.mulVec p.rep) _
      rw [← p.mk_rep]
      refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨u⁻¹ * c, ?_⟩
      have hmul : H.mulVec ((c : ℂ) • v) = (u : ℂ) • p.rep := by
        rw [← Units.smul_def, hc, ← hu, Units.smul_def, mulVec_smul,
          frameHomography_mulVec_inv_mulVec hntc]
      rw [Units.smul_def, Units.val_mul, mul_smul, ← mulVec_smul, ← Units.smul_def, hmul,
        Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, inv_mul_cancel₀ u.ne_zero, one_smul]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_inter_iff, hmem1, hmem2]
  rw [show (q ∈ ProjectiveConicSet C₁' ∧ q ∈ ProjectiveConicSet C₂') ↔
    q ∈ ProjectiveConicSet C₁' ∩ ProjectiveConicSet C₂' from Iff.rfl, hq_iff,
    hH_eq (v := ![sx, sy, 1]) (by simp) _, hH_eq (v := ![-sx, -sy, 1]) (by simp) _,
    hH_eq (v := ![sx, -sy, 1]) (by simp) _, hH_eq (v := ![-sx, sy, 1]) (by simp) _]

/-- `algCapDiagFinset` always has cardinality at most `4`. -/
theorem algCapDiagFinset_card_le_four (C₁ C₂ : Matrix (Fin 3) (Fin 3) ℂ)
    (p₀ p₁ p₂ p₃ : Fin 3 → ℂ) (hntc : NoThreeCollinear4 p₀ p₁ p₂ p₃) :
    (algCapDiagFinset C₁ C₂ p₀ p₁ p₂ p₃ hntc).card ≤ 4 := by
  classical
  rw [algCapDiagFinset_def]
  dsimp only
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))

/-- Three-point complex intersection finset for the single-tangency fallback branch: returns
`{[p₁], [H [x₊', x₊'^2, 1]ᵀ], [H [x₋', x₋'^2, 1]ᵀ]}` where `H := canonicalParabolaFrame C₁ p₁ p₂ p₃`
and `x±'` are `singleTangencyPlusRoot` / `singleTangencyMinusRoot` of `C₂' := Hᵀ * C₂ * H`. -/
noncomputable def algCapSingleTangencyFinset {C₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) ℂ)
    {p₁ p₂ p₃ : Fin 3 → ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₂ hp₂)
    (h₁₃ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₃ hp₃)
    (h₂₃ : Projectivization.mk ℂ p₂ hp₂ ≠ Projectivization.mk ℂ p₃ hp₃) :
    Finset (ℙ ℂ (Fin 3 → ℂ)) :=
  let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
  let C₂' := Hᵀ * C₂ * H
  let hH := canonicalParabolaFrame_det_ne_zero (by norm_num) hC₁sym hC₁det hp₁ hp₂ hp₃
    h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  let _ := Classical.decEq (ℙ ℂ (Fin 3 → ℂ))
  { Projectivization.mk ℂ p₁ hp₁,
    Projectivization.mk ℂ (canonicalIntersectionPoint H (singleTangencyPlusRoot C₂'))
      (canonicalIntersectionPoint_ne_zero hH _),
    Projectivization.mk ℂ (canonicalIntersectionPoint H (singleTangencyMinusRoot C₂'))
      (canonicalIntersectionPoint_ne_zero hH _) }

/-- Explicit unfolding of `algCapSingleTangencyFinset`. -/
theorem algCapSingleTangencyFinset_def {C₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) ℂ)
    {p₁ p₂ p₃ : Fin 3 → ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₂ hp₂)
    (h₁₃ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₃ hp₃)
    (h₂₃ : Projectivization.mk ℂ p₂ hp₂ ≠ Projectivization.mk ℂ p₃ hp₃) :
    algCapSingleTangencyFinset hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ =
      let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
      let C₂' := Hᵀ * C₂ * H
      let hH := canonicalParabolaFrame_det_ne_zero (by norm_num) hC₁sym hC₁det hp₁ hp₂ hp₃
        h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
      let _ := Classical.decEq (ℙ ℂ (Fin 3 → ℂ))
      { Projectivization.mk ℂ p₁ hp₁,
        Projectivization.mk ℂ (canonicalIntersectionPoint H (singleTangencyPlusRoot C₂'))
          (canonicalIntersectionPoint_ne_zero hH _),
        Projectivization.mk ℂ (canonicalIntersectionPoint H (singleTangencyMinusRoot C₂'))
          (canonicalIntersectionPoint_ne_zero hH _) } := rfl

/-- Soundness and exactness of `algCapSingleTangencyFinset`: when `C₁, C₂` are symmetric and
tangent at `p₁` (`polarLine C₂ p₁ = α • polarLine C₁ p₁`) with `a₂' + e₂' ≠ 0`, the coerced
finset equals `ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂`. -/
theorem coe_algCapSingleTangencyFinset_eq_inter {C₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) {C₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₂sym : C₂.IsSymm) {p₁ p₂ p₃ : Fin 3 → ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₂ hp₂)
    (h₁₃ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₃ hp₃)
    (h₂₃ : Projectivization.mk ℂ p₂ hp₂ ≠ Projectivization.mk ℂ p₃ hp₃)
    (hp1_C₂ : EuclideanGeometry.IsOnConic C₂ p₁) {α : ℂ}
    (htan : polarLine C₂ p₁ = α • polarLine C₁ p₁)
    (hae : conicCoeffA ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) +
      conicCoeffE ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) ≠ 0) :
    (algCapSingleTangencyFinset hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ :
        Set (ℙ ℂ (Fin 3 → ℂ))) =
      ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ := by
  rw [algCapSingleTangencyFinset_def]
  dsimp only
  ext q
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hmem := mem_projectiveConicSet_inter_singleTangency_complex_iff hC₁sym hC₁det hC₂sym
    hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hp1_C₂ htan hae q
  exact hmem.symm

/-- `algCapSingleTangencyFinset` always has cardinality at most `3`. -/
theorem algCapSingleTangencyFinset_card_le_three {C₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) ℂ)
    {p₁ p₂ p₃ : Fin 3 → ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₂ hp₂)
    (h₁₃ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₃ hp₃)
    (h₂₃ : Projectivization.mk ℂ p₂ hp₂ ≠ Projectivization.mk ℂ p₃ hp₃) :
    (algCapSingleTangencyFinset hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃).card ≤ 3 := by
  classical
  rw [algCapSingleTangencyFinset_def]
  dsimp only
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (by simp)))

/-- Any non-collinear triangle `(p₀, p₁, p₂)` extends to a `NoThreeCollinear4` projective frame
with unit point `p₀ + p₁ + p₂` over any field. -/
theorem exists_unitPoint_noThreeCollinear4 {K : Type*} [Field K] {p₀ p₁ p₂ : Fin 3 → K}
    (hdet : Matrix.det ![p₀, p₁, p₂] ≠ 0) :
    ∃ p₃ : Fin 3 → K, NoThreeCollinear4 p₀ p₁ p₂ p₃ := by
  refine ⟨p₀ + p₁ + p₂, noThreeCollinear4_iff.mpr ⟨hdet, ?_, ?_, ?_⟩⟩
  · rw [show Matrix.det ![p₀, p₁, p₀ + p₁ + p₂] = Matrix.det ![p₀, p₁, p₂] by
      rw [det_vec3, det_vec3]; simp only [Pi.add_apply]; ring]
    exact hdet
  · rw [show Matrix.det ![p₀, p₂, p₀ + p₁ + p₂] = -Matrix.det ![p₀, p₁, p₂] by
      rw [det_vec3, det_vec3]; simp only [Pi.add_apply]; ring]
    exact neg_ne_zero.mpr hdet
  · rw [show Matrix.det ![p₁, p₂, p₀ + p₁ + p₂] = Matrix.det ![p₀, p₁, p₂] by
      rw [det_vec3, det_vec3]; simp only [Pi.add_apply]; ring]
    exact hdet

/-- End-to-end soundness and completeness of the self-polar triangle intersection algorithm:
for symmetric nonsingular `C₁` and symmetric `C₂` distinct from scalar multiples of `C₁`:
1. Whenever a common self-polar triangle `(p₀, p₁, p₂)` and unit point `p₃` satisfy
   `NoThreeCollinear4` and `Δ ≠ 0`, `algCapDiagFinset` has cardinality `≤ 4` and equals
   `ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂`.
2. Whenever `C₁, C₂` are tangent at `p₁` with `a₂' + e₂' ≠ 0`, `algCapSingleTangencyFinset` has
   cardinality `≤ 3` and equals `ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂`.
3. In all cases, `ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂` is finite (realized by a finset
   of cardinality `≤ 4`). -/
theorem alg_cap_sound_and_complete {C₁ C₂ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (hC₂sym : C₂.IsSymm)
    (hnot : ∀ α : ℂ, C₂ ≠ α • C₁) :
    (∀ {p₀ p₁ p₂ p₃ : Fin 3 → ℂ} (hntc : NoThreeCollinear4 p₀ p₁ p₂ p₃),
      IsSelfPolarTriangle C₁ p₀ p₁ p₂ → IsSelfPolarTriangle C₂ p₀ p₁ p₂ →
      ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₂ * frameHomography p₀ p₁ p₂ p₃) 0 0 *
        ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₁ * frameHomography p₀ p₁ p₂ p₃) 1 1 -
      ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₁ * frameHomography p₀ p₁ p₂ p₃) 0 0 *
        ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₂ * frameHomography p₀ p₁ p₂ p₃) 1 1 ≠ 0 →
      (algCapDiagFinset C₁ C₂ p₀ p₁ p₂ p₃ hntc).card ≤ 4 ∧
        (algCapDiagFinset C₁ C₂ p₀ p₁ p₂ p₃ hntc : Set (ℙ ℂ (Fin 3 → ℂ))) =
          ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂) ∧
    (∀ {p₁ p₂ p₃ : Fin 3 → ℂ} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
      (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
      (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
      (h₁₂ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₂ hp₂)
      (h₁₃ : Projectivization.mk ℂ p₁ hp₁ ≠ Projectivization.mk ℂ p₃ hp₃)
      (h₂₃ : Projectivization.mk ℂ p₂ hp₂ ≠ Projectivization.mk ℂ p₃ hp₃),
      EuclideanGeometry.IsOnConic C₂ p₁ →
      (∃ α : ℂ, polarLine C₂ p₁ = α • polarLine C₁ p₁) →
      conicCoeffA ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
          canonicalParabolaFrame C₁ p₁ p₂ p₃) +
        conicCoeffE ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
          canonicalParabolaFrame C₁ p₁ p₂ p₃) ≠ 0 →
      (algCapSingleTangencyFinset hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃).card ≤ 3 ∧
        (algCapSingleTangencyFinset hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ :
          Set (ℙ ℂ (Fin 3 → ℂ))) = ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂) ∧
    (∃ S : Finset (ℙ ℂ (Fin 3 → ℂ)), S.card ≤ 4 ∧
      (S : Set (ℙ ℂ (Fin 3 → ℂ))) = ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂) := by
  refine ⟨fun hntc hsp₁ hsp₂ hΔ ↦ ?_, fun hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hp1_C₂ ⟨_, htan⟩ hae ↦
    ?_, alg_method2_complete hC₁sym hC₁det hC₂sym hnot⟩
  · exact ⟨algCapDiagFinset_card_le_four C₁ C₂ _ _ _ _ hntc,
      coe_algCapDiagFinset_eq_inter hC₁sym hC₂sym hntc hsp₁ hsp₂ hΔ⟩
  · exact ⟨algCapSingleTangencyFinset_card_le_three hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
        h₁₂ h₁₃ h₂₃,
      coe_algCapSingleTangencyFinset_eq_inter hC₁sym hC₁det hC₂sym hp₁ hp₂ hp₃ h₁ h₂ h₃
        h₁₂ h₁₃ h₂₃ hp1_C₂ htan hae⟩

end SelfPolarAlgorithm

/-! ### Rational Counterexamples to Unguarded Algorithm 2 Steps -/

section Counterexamples

private lemma cross_ne_zero_of_entry {u v : Fin 3 → ℚ} {i : Fin 3} (h : (u ⨯₃ v) i ≠ 0) :
    u ⨯₃ v ≠ 0 := fun hz ↦ h (congrFun hz i)

/-- Counterexample showing that under single tangency $C_2^{-1} C_1$ can fail to yield two
distinct intersection eigenvectors or three linearly independent eigenvectors:
$C_1 = 2(x^2 - y z)$ and $C_2 = 10 x^2 - 6 x z - 8 y z + 4 z^2$ are symmetric and nonsingular,
tangent at $[0, 1, 0]$, intersect at three projectively distinct points
$[0, 1, 0], [1, 1, 1], [2, 4, 1]$, yet every nonzero eigenvector of $C_2^{-1} C_1$ is a scalar
multiple of $[0, 1, 0]$ or $[1, 3, 0]$ (the latter lying on neither conic). Consequently, no two
projectively distinct eigenvectors of $C_2^{-1} C_1$ lie on $C_1 \cap C_2$, and any three
eigenvectors of $C_2^{-1} C_1$ are linearly dependent (`det = 0`). -/
theorem erratum_alg2_line721_single_tangency :
    let C₁ : Matrix (Fin 3) (Fin 3) ℚ := canonicalParabolaMatrix
    let C₂ : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 10 0 0 (-6) (-8) 4
    let q₁ : Fin 3 → ℚ := ![0, 1, 0]
    let q₂ : Fin 3 → ℚ := ![1, 1, 1]
    let q₃ : Fin 3 → ℚ := ![2, 4, 1]
    C₁.IsSymm ∧ C₁.det ≠ 0 ∧ C₂.IsSymm ∧ C₂.det ≠ 0 ∧
      Projectivization.mk ℚ q₁ (by simp [q₁]) ≠ Projectivization.mk ℚ q₂ (by simp [q₂]) ∧
      Projectivization.mk ℚ q₁ (by simp [q₁]) ≠ Projectivization.mk ℚ q₃ (by simp [q₃]) ∧
      Projectivization.mk ℚ q₂ (by simp [q₂]) ≠ Projectivization.mk ℚ q₃ (by simp [q₃]) ∧
      (∀ q : ℙ ℚ (Fin 3 → ℚ), q ∈ ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ ↔
        q = Projectivization.mk ℚ q₂ (by simp [q₂]) ∨
        q = Projectivization.mk ℚ q₃ (by simp [q₃]) ∨
        q = Projectivization.mk ℚ q₁ (by simp [q₁])) ∧
      polarLine C₂ q₁ = (4 : ℚ) • polarLine C₁ q₁ ∧
      (∀ v : Fin 3 → ℚ, v ≠ 0 → (∃ μ : ℚ, (C₂⁻¹ * C₁).mulVec v = μ • v) →
        (∃ c : ℚ, v = c • ![0, 1, 0]) ∨ (∃ c : ℚ, v = c • ![1, 3, 0])) ∧
      ¬ EuclideanGeometry.IsOnConic C₁ ![1, 3, 0] ∧
      ¬ EuclideanGeometry.IsOnConic C₂ ![1, 3, 0] ∧
      (¬ ∃ (u v : Fin 3 → ℚ) (hu : u ≠ 0) (hv : v ≠ 0),
        (∃ μ₁ : ℚ, (C₂⁻¹ * C₁).mulVec u = μ₁ • u) ∧
        (∃ μ₂ : ℚ, (C₂⁻¹ * C₁).mulVec v = μ₂ • v) ∧
        EuclideanGeometry.IsOnConic C₁ u ∧ EuclideanGeometry.IsOnConic C₂ u ∧
        EuclideanGeometry.IsOnConic C₁ v ∧ EuclideanGeometry.IsOnConic C₂ v ∧
        Projectivization.mk ℚ u hu ≠ Projectivization.mk ℚ v hv) ∧
      (∀ p₀ p₁ p₂ : Fin 3 → ℚ,
        (∃ μ₀ : ℚ, (C₂⁻¹ * C₁).mulVec p₀ = μ₀ • p₀) →
        (∃ μ₁ : ℚ, (C₂⁻¹ * C₁).mulVec p₁ = μ₁ • p₁) →
        (∃ μ₂ : ℚ, (C₂⁻¹ * C₁).mulVec p₂ = μ₂ • p₂) →
        Matrix.det ![p₀, p₁, p₂] = 0) := by
  intro C₁ C₂ q₁ q₂ q₃
  obtain ⟨hC₁sym, hC₁det, hC₂sym, hC₂det, _, _, htan, _, _, hinter, _⟩ :=
    singleTangency_witness_rat
  have h12 : Projectivization.mk ℚ q₁ (by simp [q₁]) ≠
      Projectivization.mk ℚ q₂ (by simp [q₂]) :=
    (mk_ne_mk_iff_cross_ne_zero _ _).mpr (cross_ne_zero_of_entry (i := 0) (by
      simp [q₁, q₂, cross_apply]))
  have h13 : Projectivization.mk ℚ q₁ (by simp [q₁]) ≠
      Projectivization.mk ℚ q₃ (by simp [q₃]) :=
    (mk_ne_mk_iff_cross_ne_zero _ _).mpr (cross_ne_zero_of_entry (i := 0) (by
      simp [q₁, q₃, cross_apply]))
  have h23 : Projectivization.mk ℚ q₂ (by simp [q₂]) ≠
      Projectivization.mk ℚ q₃ (by simp [q₃]) :=
    (mk_ne_mk_iff_cross_ne_zero _ _).mpr (cross_ne_zero_of_entry (i := 0) (by
      simp [q₂, q₃, cross_apply]; norm_num))
  have heig : ∀ v : Fin 3 → ℚ, (∃ μ : ℚ, (C₂⁻¹ * C₁).mulVec v = μ • v) →
      (∃ c : ℚ, v = c • ![0, 1, 0]) ∨ (∃ c : ℚ, v = c • ![1, 3, 0]) := by
    intro v ⟨μ, hμ⟩
    have hc := congrArg C₂.mulVec hμ
    rw [mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv C₂ (isUnit_iff_ne_zero.mpr hC₂det), Matrix.one_mul, mulVec_smul] at hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    simp only [C₁, C₂, canonicalParabolaMatrix_def, conicMatrix_def, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, Pi.smul_apply, smul_eq_mul]
      at h0 h1 h2
    have h1' : (4 * μ - 1) * v 2 = 0 := by linarith
    have hv2 : v 2 = 0 := by
      rcases mul_eq_zero.mp h1' with hmu | hz
      · have hμ4 : μ = 1 / 4 := by linarith
        rw [hμ4] at h0 h2
        linarith
      · exact hz
    rw [hv2] at h0 h2
    have h0' : (5 * μ - 1) * v 0 = 0 := by linarith
    rcases mul_eq_zero.mp h0' with hmu | hx0
    · have hμ5 : μ = 1 / 5 := by linarith
      rw [hμ5] at h2
      have hy : v 1 = 3 * v 0 := by linarith
      exact Or.inr ⟨v 0, by ext i; fin_cases i <;> simp [hv2, hy]; ring⟩
    · exact Or.inl ⟨v 1, by ext i; fin_cases i <;> simp [hv2, hx0]⟩
  have h130_1 : ¬ EuclideanGeometry.IsOnConic C₁ ![1, 3, 0] := by
    rw [isOnConic_canonicalParabolaMatrix_iff_eq (by norm_num)]; norm_num
  have h130_2 : ¬ EuclideanGeometry.IsOnConic C₂ ![1, 3, 0] := by
    rw [isOnConic_conicMatrix_iff (by norm_num)]; norm_num
  have hno_pair : ¬ ∃ (u v : Fin 3 → ℚ) (hu : u ≠ 0) (hv : v ≠ 0),
      (∃ μ₁ : ℚ, (C₂⁻¹ * C₁).mulVec u = μ₁ • u) ∧
      (∃ μ₂ : ℚ, (C₂⁻¹ * C₁).mulVec v = μ₂ • v) ∧
      EuclideanGeometry.IsOnConic C₁ u ∧ EuclideanGeometry.IsOnConic C₂ u ∧
      EuclideanGeometry.IsOnConic C₁ v ∧ EuclideanGeometry.IsOnConic C₂ v ∧
      Projectivization.mk ℚ u hu ≠ Projectivization.mk ℚ v hv := by
    rintro ⟨u, v, hu, hv, hue, hve, hu1, _, hv1, _, hne⟩
    have hray : ∀ {w : Fin 3 → ℚ}, w ≠ 0 → (∃ μ : ℚ, (C₂⁻¹ * C₁).mulVec w = μ • w) →
        EuclideanGeometry.IsOnConic C₁ w → ∃ c : ℚ, c ≠ 0 ∧ w = c • ![0, 1, 0] := by
      intro w hw hwe hw1
      rcases heig w hwe with ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨c, fun hc0 ↦ hw (by rw [hc, hc0, zero_smul]), hc⟩
      · have hc0 : c ≠ 0 := fun h0 ↦ hw (by rw [hc, h0, zero_smul])
        rw [hc, EuclideanGeometry.isOnConic_smul_iff hc0] at hw1
        exact absurd hw1 h130_1
    obtain ⟨cu, hcu, hwu⟩ := hray hu hue hu1
    obtain ⟨cv, hcv, hwv⟩ := hray hv hve hv1
    apply hne
    rw [Projectivization.mk_eq_mk_iff]
    refine ⟨Units.mk0 (cu / cv) (div_ne_zero hcu hcv), ?_⟩
    rw [Units.smul_def, Units.val_mk0, hwv, hwu, smul_smul, div_mul_cancel₀ _ hcv]
  have hdet0 : ∀ p₀ p₁ p₂ : Fin 3 → ℚ,
      (∃ μ₀ : ℚ, (C₂⁻¹ * C₁).mulVec p₀ = μ₀ • p₀) →
      (∃ μ₁ : ℚ, (C₂⁻¹ * C₁).mulVec p₁ = μ₁ • p₁) →
      (∃ μ₂ : ℚ, (C₂⁻¹ * C₁).mulVec p₂ = μ₂ • p₂) →
      Matrix.det ![p₀, p₁, p₂] = 0 := by
    intro p₀ p₁ p₂ hp0 hp1 hp2
    have hz : ∀ p : Fin 3 → ℚ, (∃ μ : ℚ, (C₂⁻¹ * C₁).mulVec p = μ • p) → p 2 = 0 := fun p hp ↦ by
      rcases heig p hp with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> simp
    rw [det_vec3, hz p₀ hp0, hz p₁ hp1, hz p₂ hp2]
    ring
  exact ⟨hC₁sym, hC₁det, hC₂sym, hC₂det, h12, h13, h23, hinter, htan,
    fun v _ hv ↦ heig v hv, h130_1, h130_2, hno_pair, hdet0⟩

/-- Counterexample showing that fixing the unit point $p_3 = [1, 1, 1]^\top$ can violate general
position for every common self-polar triangle: $C_1 = 4 x^2 - 4 y^2 + 16 y z - 4 z^2$ and
$C_2 = 4 x^2 - 4 y^2 + 20 y z - 4 z^2$ are symmetric, nonsingular ($\det C_1 = -192$,
$\det C_2 = -336$), distinct up to scaling, intersect at four projectively distinct points
$[1, 1, 0], [-1, 1, 0], [1, 0, 1], [-1, 0, 1]$, and admit the common self-polar triangle
`([1, 0, 0], [0, 1, 1], [0, 1, -1])` (eigenvectors of $C_2^{-1} C_1$ with eigenvalues
`1, 2/3, 6/7`, no vertex on either conic). Yet for *every* common self-polar triangle
`(q₀, q₁, q₂)`, `[1, 1, 1]` is collinear with two vertices, so
`¬ NoThreeCollinear4 q₀ q₁ q₂ ![1, 1, 1]` and `(frameHomography q₀ q₁ q₂ ![1, 1, 1]).det = 0`. -/
theorem erratum_alg2_line733_collinear_unit_point :
    let C₁ : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 4 0 (-4) 0 16 (-4)
    let C₂ : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 4 0 (-4) 0 20 (-4)
    let p₀ : Fin 3 → ℚ := ![1, 0, 0]
    let p₁ : Fin 3 → ℚ := ![0, 1, 1]
    let p₂ : Fin 3 → ℚ := ![0, 1, -1]
    let s : Fin 4 → Fin 3 → ℚ := ![![1, 1, 0], ![-1, 1, 0], ![1, 0, 1], ![-1, 0, 1]]
    C₁.IsSymm ∧ C₁.det = -192 ∧ C₁.det ≠ 0 ∧
      C₂.IsSymm ∧ C₂.det = -336 ∧ C₂.det ≠ 0 ∧ (∀ α : ℚ, C₁ ≠ α • C₂) ∧
      (∀ i : Fin 4, s i ≠ 0) ∧
      (∀ i : Fin 4, EuclideanGeometry.IsOnConic C₁ (s i) ∧
        EuclideanGeometry.IsOnConic C₂ (s i)) ∧
      (∀ i j : Fin 4, i ≠ j →
        Projectivization.mk ℚ (s i) (by fin_cases i <;> simp [s]) ≠
          Projectivization.mk ℚ (s j) (by fin_cases j <;> simp [s])) ∧
      IsSelfPolarTriangle C₁ p₀ p₁ p₂ ∧ IsSelfPolarTriangle C₂ p₀ p₁ p₂ ∧
      (C₂⁻¹ * C₁).mulVec p₀ = (1 : ℚ) • p₀ ∧
      (C₂⁻¹ * C₁).mulVec p₁ = (2 / 3 : ℚ) • p₁ ∧
      (C₂⁻¹ * C₁).mulVec p₂ = (6 / 7 : ℚ) • p₂ ∧
      (¬ EuclideanGeometry.IsOnConic C₁ p₀ ∧ ¬ EuclideanGeometry.IsOnConic C₁ p₁ ∧
        ¬ EuclideanGeometry.IsOnConic C₁ p₂) ∧
      (¬ EuclideanGeometry.IsOnConic C₂ p₀ ∧ ¬ EuclideanGeometry.IsOnConic C₂ p₁ ∧
        ¬ EuclideanGeometry.IsOnConic C₂ p₂) ∧
      (∀ q₀ q₁ q₂ : Fin 3 → ℚ, IsSelfPolarTriangle C₁ q₀ q₁ q₂ →
        IsSelfPolarTriangle C₂ q₀ q₁ q₂ →
        ¬ NoThreeCollinear4 q₀ q₁ q₂ ![1, 1, 1] ∧
          (frameHomography q₀ q₁ q₂ ![1, 1, 1]).det = 0) := by
  intro C₁ C₂ p₀ p₁ p₂ s
  have hC₁sym : C₁.IsSymm := conicMatrix_isSymm _ _ _ _ _ _
  have hC₂sym : C₂.IsSymm := conicMatrix_isSymm _ _ _ _ _ _
  have hdet₁_eq : C₁.det = -192 := by dsimp only [C₁]; rw [conicMatrix_def, det_fin_three]; norm_num
  have hdet₂_eq : C₂.det = -336 := by dsimp only [C₂]; rw [conicMatrix_def, det_fin_three]; norm_num
  have hC₁det : C₁.det ≠ 0 := by rw [hdet₁_eq]; norm_num
  have hC₂det : C₂.det ≠ 0 := by rw [hdet₂_eq]; norm_num
  have hnot : ∀ α : ℚ, C₁ ≠ α • C₂ := fun α h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    have h12 := congrFun (congrFun h 1) 2
    simp only [C₁, C₂, conicMatrix_def, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val] at h00 h12
    linarith
  have hs_ne : ∀ i : Fin 4, s i ≠ 0 := fun i ↦ by fin_cases i <;> simp [s]
  have hs_con : ∀ i : Fin 4,
      EuclideanGeometry.IsOnConic C₁ (s i) ∧ EuclideanGeometry.IsOnConic C₂ (s i) := fun i ↦ by
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    fin_cases i <;>
      (dsimp only [C₁, C₂, s]; rw [isOnConic_conicMatrix_iff h2, isOnConic_conicMatrix_iff h2];
        norm_num)
  have hs_dist : ∀ i j : Fin 4, i ≠ j →
      Projectivization.mk ℚ (s i) (hs_ne i) ≠ Projectivization.mk ℚ (s j) (hs_ne j) := by
    intro i j hij
    rw [mk_ne_mk_iff_cross_ne_zero]
    intro h0
    have h00 := congrFun h0 0
    have h01 := congrFun h0 1
    have h02 := congrFun h0 2
    fin_cases i <;> fin_cases j <;> simp_all [s, cross_apply] <;> linarith
  have hmul0 : C₁.mulVec p₀ = (1 : ℚ) • C₂.mulVec p₀ := by
    ext i; fin_cases i <;>
      simp [C₁, C₂, p₀, conicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hmul1 : C₁.mulVec p₁ = (2 / 3 : ℚ) • C₂.mulVec p₁ := by
    ext i; fin_cases i <;>
      simp [C₁, C₂, p₁, conicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hmul2 : C₁.mulVec p₂ = (6 / 7 : ℚ) • C₂.mulVec p₂ := by
    ext i; fin_cases i <;>
      simp [C₁, C₂, p₂, conicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have heig_of : ∀ {p : Fin 3 → ℚ} {μ : ℚ}, C₁.mulVec p = μ • C₂.mulVec p →
      (C₂⁻¹ * C₁).mulVec p = μ • p := by
    intro p μ h
    calc (C₂⁻¹ * C₁).mulVec p = C₂⁻¹.mulVec (C₁.mulVec p) := by rw [mulVec_mulVec]
      _ = C₂⁻¹.mulVec (μ • C₂.mulVec p) := by rw [h]
      _ = μ • (C₂⁻¹ * C₂).mulVec p := by rw [mulVec_smul, mulVec_mulVec]
      _ = μ • p := by
        rw [Matrix.nonsing_inv_mul C₂ (isUnit_iff_ne_zero.mpr hC₂det), one_mulVec]
  have he0 : (C₂⁻¹ * C₁).mulVec p₀ = (1 : ℚ) • p₀ := heig_of hmul0
  have he1 : (C₂⁻¹ * C₁).mulVec p₁ = (2 / 3 : ℚ) • p₁ := heig_of hmul1
  have he2 : (C₂⁻¹ * C₁).mulVec p₂ = (6 / 7 : ℚ) • p₂ := heig_of hmul2
  have hdetp : Matrix.det ![p₀, p₁, p₂] ≠ 0 := by rw [det_vec3]; norm_num [p₀, p₁, p₂]
  obtain ⟨hsp₁, hsp₂⟩ := isSelfPolarTriangle_of_eigenvectors_distinct hC₁sym hC₂sym hC₂det hdetp
    (by norm_num) (by norm_num) (by norm_num) he0 he1 he2
  have hnot₁ := not_isOnConic_of_isSelfPolarTriangle hC₁sym hC₁det hsp₁
  have hnot₂ := not_isOnConic_of_isSelfPolarTriangle hC₂sym hC₂det hsp₂
  have hfail : ∀ q₀ q₁ q₂ : Fin 3 → ℚ, IsSelfPolarTriangle C₁ q₀ q₁ q₂ →
      IsSelfPolarTriangle C₂ q₀ q₁ q₂ →
      ¬ NoThreeCollinear4 q₀ q₁ q₂ ![1, 1, 1] ∧
        (frameHomography q₀ q₁ q₂ ![1, 1, 1]).det = 0 := by
    intro q₀ q₁ q₂ hq₁ hq₂
    let p : Fin 3 → Fin 3 → ℚ := ![p₀, p₁, p₂]
    let q : Fin 3 → Fin 3 → ℚ := ![q₀, q₁, q₂]
    obtain ⟨σ, c, _, hqeq⟩ := common_selfPolar_triangle_unique (by norm_num) hC₁sym hC₂sym hC₂det
      hnot hs_ne (fun i ↦ (hs_con i).1) (fun i ↦ (hs_con i).2) hs_dist
      (p := p) (q := q) hsp₁ hsp₂ hq₁ hq₂
    have hdet_01 : ∀ (c₁ c₂ : ℚ) {a b : Fin 3}, (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) →
        Matrix.det ![c₁ • p a, c₂ • p b, ![1, 1, 1]] = 0 := by
      intro c₁ c₂ a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (rw [det_vec3]; simp [p, p₀, p₁])
    have hno4 : ¬ NoThreeCollinear4 q₀ q₁ q₂ ![1, 1, 1] := by
      intro hntc
      have hq0 : q₀ = c 0 • p (σ 0) := hqeq 0
      have hq1 : q₁ = c 1 • p (σ 1) := hqeq 1
      have hq2 : q₂ = c 2 • p (σ 2) := hqeq 2
      have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
      have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
      have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
      have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by
        fin_cases x <;> simp
      have h2eq : σ (σ⁻¹ 2) = 2 := σ.apply_symm_apply 2
      rcases hfin3 (σ⁻¹ 2) with hk | hk | hk <;> rw [hk] at h2eq
      · have h1_ne : σ 1 ≠ 2 := h2eq ▸ h01.symm
        have h2_ne : σ 2 ≠ 2 := h2eq ▸ h02.symm
        have hpair : (σ 1 = 0 ∧ σ 2 = 1) ∨ (σ 1 = 1 ∧ σ 2 = 0) := by
          rcases hfin3 (σ 1) with ha | ha | ha <;> rcases hfin3 (σ 2) with hb | hb | hb <;>
            simp_all
        exact hntc.2.2.2 (by rw [hq1, hq2]; exact hdet_01 _ _ hpair)
      · have h0_ne : σ 0 ≠ 2 := h2eq ▸ h01
        have h2_ne : σ 2 ≠ 2 := h2eq ▸ h12.symm
        have hpair : (σ 0 = 0 ∧ σ 2 = 1) ∨ (σ 0 = 1 ∧ σ 2 = 0) := by
          rcases hfin3 (σ 0) with ha | ha | ha <;> rcases hfin3 (σ 2) with hb | hb | hb <;>
            simp_all
        exact hntc.2.2.1 (by rw [hq0, hq2]; exact hdet_01 _ _ hpair)
      · have h0_ne : σ 0 ≠ 2 := h2eq ▸ h02
        have h1_ne : σ 1 ≠ 2 := h2eq ▸ h12
        have hpair : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
          rcases hfin3 (σ 0) with ha | ha | ha <;> rcases hfin3 (σ 1) with hb | hb | hb <;>
            simp_all
        exact hntc.2.1 (by rw [hq0, hq1]; exact hdet_01 _ _ hpair)
    have hdetH0 : (frameHomography q₀ q₁ q₂ ![1, 1, 1]).det = 0 := by
      rw [noThreeCollinear4_iff_homographyScalars_ne_zero] at hno4
      push Not at hno4
      have h := hno4 hq₁.det_ne_zero
      rw [frameHomography_det]
      by_cases h0 : homographyScalars q₀ q₁ q₂ ![1, 1, 1] 0 = 0
      · simp [h0]
      · by_cases h1 : homographyScalars q₀ q₁ q₂ ![1, 1, 1] 1 = 0
        · simp [h1]
        · simp [h h0 h1]
    exact ⟨hno4, hdetH0⟩
  exact ⟨hC₁sym, hdet₁_eq, hC₁det, hC₂sym, hdet₂_eq, hC₂det, hnot, hs_ne, hs_con, hs_dist,
    hsp₁, hsp₂, he0, he1, he2, hnot₁, hnot₂, hfail⟩

/-- Counterexample showing that under double tangency, a common self-polar triangle can yield
$\Delta = 0$ with all intersections at $z' = 0$: $C_1 = \mathrm{diag}(1, 1, -1)$ and
$C_2 = \mathrm{diag}(1, 2, -1)$ are doubly tangent at $[\pm 1, 0, 1]$. The eigenvectors
`(e₀, e₂, e₁)` of $C_2^{-1} C_1$ form a common self-polar triangle with no vertex on either conic
and satisfy `NoThreeCollinear4 e₀ e₂ e₁ ![1, 1, 1]`, yet in the resulting diagonalized frame
$\Delta = c_1' a_2' - a_1' c_2' = 0$, and both common points $[\pm 1, 0, 1]$ map via $H^{-1}$ to
vectors with third coordinate $0$, so no affine point $H [\pm s_x, \pm s_y, 1]^\top$ can recover
them. -/
theorem erratum_alg2_line737_double_tangency_delta_zero :
    let C₁ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, 1, -1]
    let C₂ : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal ![1, 2, -1]
    let p₀ : Fin 3 → ℚ := ![1, 0, 0]
    let p₁ : Fin 3 → ℚ := ![0, 0, 1]
    let p₂ : Fin 3 → ℚ := ![0, 1, 0]
    let p₃ : Fin 3 → ℚ := ![1, 1, 1]
    let H := frameHomography p₀ p₁ p₂ p₃
    let C₁' := Hᵀ * C₁ * H
    let C₂' := Hᵀ * C₂ * H
    C₁.IsSymm ∧ C₁.det ≠ 0 ∧ C₂.IsSymm ∧ C₂.det ≠ 0 ∧ (∀ α : ℚ, C₁ ≠ α • C₂) ∧
      EuclideanGeometry.IsOnConic C₁ ![1, 0, 1] ∧
      EuclideanGeometry.IsOnConic C₂ ![1, 0, 1] ∧
      EuclideanGeometry.IsOnConic C₁ ![-1, 0, 1] ∧
      EuclideanGeometry.IsOnConic C₂ ![-1, 0, 1] ∧
      polarLine C₂ ![1, 0, 1] = (1 : ℚ) • polarLine C₁ ![1, 0, 1] ∧
      polarLine C₂ ![-1, 0, 1] = (1 : ℚ) • polarLine C₁ ![-1, 0, 1] ∧
      (C₂⁻¹ * C₁).mulVec p₀ = (1 : ℚ) • p₀ ∧
      (C₂⁻¹ * C₁).mulVec p₁ = (1 : ℚ) • p₁ ∧
      (C₂⁻¹ * C₁).mulVec p₂ = (1 / 2 : ℚ) • p₂ ∧
      IsSelfPolarTriangle C₁ p₀ p₁ p₂ ∧ IsSelfPolarTriangle C₂ p₀ p₁ p₂ ∧
      (¬ EuclideanGeometry.IsOnConic C₁ p₀ ∧ ¬ EuclideanGeometry.IsOnConic C₁ p₁ ∧
        ¬ EuclideanGeometry.IsOnConic C₁ p₂) ∧
      (¬ EuclideanGeometry.IsOnConic C₂ p₀ ∧ ¬ EuclideanGeometry.IsOnConic C₂ p₁ ∧
        ¬ EuclideanGeometry.IsOnConic C₂ p₂) ∧
      NoThreeCollinear4 p₀ p₁ p₂ p₃ ∧
      C₂' 0 0 * C₁' 1 1 - C₁' 0 0 * C₂' 1 1 = 0 ∧
      (H⁻¹.mulVec ![1, 0, 1]) 2 = 0 ∧ (H⁻¹.mulVec ![-1, 0, 1]) 2 = 0 ∧
      (∀ (x' y' : ℚ) (hnz : H.mulVec ![x', y', 1] ≠ 0),
        Projectivization.mk ℚ (H.mulVec ![x', y', 1]) hnz ≠
          Projectivization.mk ℚ ![1, 0, 1] (by simp) ∧
        Projectivization.mk ℚ (H.mulVec ![x', y', 1]) hnz ≠
          Projectivization.mk ℚ ![-1, 0, 1] (by simp)) := by
  intro C₁ C₂ p₀ p₁ p₂ p₃ H C₁' C₂'
  have hC₁sym : C₁.IsSymm := Matrix.isSymm_diagonal _
  have hC₂sym : C₂.IsSymm := Matrix.isSymm_diagonal _
  have hC₁det : C₁.det ≠ 0 := by rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hC₂det : C₂.det ≠ 0 := by rw [Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hnot : ∀ α : ℚ, C₁ ≠ α • C₂ := fun α h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    have h11 := congrFun (congrFun h 1) 1
    simp [C₁, C₂] at h00 h11
    linarith
  have hon1a : EuclideanGeometry.IsOnConic C₁ ![1, 0, 1] := by
    simp [C₁, EuclideanGeometry.isOnConic_iff, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  have hon2a : EuclideanGeometry.IsOnConic C₂ ![1, 0, 1] := by
    simp [C₂, EuclideanGeometry.isOnConic_iff, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  have hon1b : EuclideanGeometry.IsOnConic C₁ ![-1, 0, 1] := by
    simp [C₁, EuclideanGeometry.isOnConic_iff, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  have hon2b : EuclideanGeometry.IsOnConic C₂ ![-1, 0, 1] := by
    simp [C₂, EuclideanGeometry.isOnConic_iff, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  have htan1 : polarLine C₂ ![1, 0, 1] = (1 : ℚ) • polarLine C₁ ![1, 0, 1] := by
    ext i; fin_cases i <;> simp [C₁, C₂, polarLine_def, mulVec_diagonal]
  have htan2 : polarLine C₂ ![-1, 0, 1] = (1 : ℚ) • polarLine C₁ ![-1, 0, 1] := by
    ext i; fin_cases i <;> simp [C₁, C₂, polarLine_def, mulVec_diagonal]
  have heig_of : ∀ {p : Fin 3 → ℚ} {μ : ℚ}, C₁.mulVec p = μ • C₂.mulVec p →
      (C₂⁻¹ * C₁).mulVec p = μ • p := by
    intro p μ h
    calc (C₂⁻¹ * C₁).mulVec p = C₂⁻¹.mulVec (C₁.mulVec p) := by rw [mulVec_mulVec]
      _ = C₂⁻¹.mulVec (μ • C₂.mulVec p) := by rw [h]
      _ = μ • (C₂⁻¹ * C₂).mulVec p := by rw [mulVec_smul, mulVec_mulVec]
      _ = μ • p := by
        rw [Matrix.nonsing_inv_mul C₂ (isUnit_iff_ne_zero.mpr hC₂det), one_mulVec]
  have he0 : (C₂⁻¹ * C₁).mulVec p₀ = (1 : ℚ) • p₀ := heig_of (by
    ext i; fin_cases i <;> simp [C₁, C₂, p₀, mulVec_diagonal])
  have he1 : (C₂⁻¹ * C₁).mulVec p₁ = (1 : ℚ) • p₁ := heig_of (by
    ext i; fin_cases i <;> simp [C₁, C₂, p₁, mulVec_diagonal])
  have he2 : (C₂⁻¹ * C₁).mulVec p₂ = (1 / 2 : ℚ) • p₂ := heig_of (by
    ext i; fin_cases i <;> simp [C₁, C₂, p₂, mulVec_diagonal])
  have hdetp : Matrix.det ![p₀, p₁, p₂] ≠ 0 := by rw [det_vec3]; norm_num [p₀, p₁, p₂]
  have hsp1 : IsSelfPolarTriangle C₁ p₀ p₁ p₂ := by
    rw [isSelfPolarTriangle_iff]
    refine ⟨hdetp, ?_, ?_, ?_⟩ <;>
      simp [C₁, p₀, p₁, p₂, polarLine_def, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  have hsp2 : IsSelfPolarTriangle C₂ p₀ p₁ p₂ := by
    rw [isSelfPolarTriangle_iff]
    refine ⟨hdetp, ?_, ?_, ?_⟩ <;>
      simp [C₂, p₀, p₁, p₂, polarLine_def, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
  have hnot1 := not_isOnConic_of_isSelfPolarTriangle hC₁sym hC₁det hsp1
  have hnot2 := not_isOnConic_of_isSelfPolarTriangle hC₂sym hC₂det hsp2
  have hntc : NoThreeCollinear4 p₀ p₁ p₂ p₃ := by
    rw [noThreeCollinear4_iff, det_vec3, det_vec3, det_vec3, det_vec3]
    norm_num [p₀, p₁, p₂, p₃]
  have hlam : homographyScalars p₀ p₁ p₂ p₃ = ![1, 1, 1] := by
    refine (eq_homographyScalars_of_mulVec_eq hdetp ?_).symm
    rw [mulVec_transpose_of_cols]; ext i; fin_cases i <;> simp [p₀, p₁, p₂, p₃]
  have hHeq : ∀ x : Fin 3 → ℚ, H.mulVec x = ![x 0, x 2, x 1] := fun x ↦ by
    dsimp only [H]
    rw [frameHomography_mulVec, hlam]
    ext i; fin_cases i <;> simp [p₀, p₁, p₂]
  have hΔ : C₂' 0 0 * C₁' 1 1 - C₁' 0 0 * C₂' 1 1 = 0 := by
    have hent : ∀ (M : Matrix (Fin 3) (Fin 3) ℚ) (e : Fin 3 → ℚ) (i : Fin 3),
        (∀ j, e j = if j = i then 1 else 0) →
        (Hᵀ * M * H) i i = dotProduct (H.mulVec e) (M.mulVec (H.mulVec e)) := by
      intro M e i he
      have he_eq : e = Pi.single i 1 := by
        ext j; rw [he j, Pi.single_apply]
      rw [he_eq]
      fin_cases i <;>
        simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    have hc10 : C₁' 0 0 = 1 := by
      dsimp only [C₁']
      rw [hent C₁ ![1, 0, 0] 0 (fun j ↦ by fin_cases j <;> rfl), hHeq]
      simp [C₁, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    have hc11 : C₁' 1 1 = -1 := by
      dsimp only [C₁']
      rw [hent C₁ ![0, 1, 0] 1 (fun j ↦ by fin_cases j <;> rfl), hHeq]
      simp [C₁, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    have hc20 : C₂' 0 0 = 1 := by
      dsimp only [C₂']
      rw [hent C₂ ![1, 0, 0] 0 (fun j ↦ by fin_cases j <;> rfl), hHeq]
      simp [C₂, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    have hc21 : C₂' 1 1 = -1 := by
      dsimp only [C₂']
      rw [hent C₂ ![0, 1, 0] 1 (fun j ↦ by fin_cases j <;> rfl), hHeq]
      simp [C₂, mulVec_diagonal, dotProduct, Fin.sum_univ_three]
    rw [hc10, hc11, hc20, hc21]
    ring
  have hinv_a : H⁻¹.mulVec ![1, 0, 1] = ![1, 1, 0] := by
    have h1 : H.mulVec ![1, 1, 0] = ![1, 0, 1] := by rw [hHeq]; rfl
    rw [← h1]
    exact frameHomography_inv_mulVec_mulVec hntc ![1, 1, 0]
  have hinv_b : H⁻¹.mulVec ![-1, 0, 1] = ![-1, 1, 0] := by
    have h1 : H.mulVec ![-1, 1, 0] = ![-1, 0, 1] := by rw [hHeq]; rfl
    rw [← h1]
    exact frameHomography_inv_mulVec_mulVec hntc ![-1, 1, 0]
  have hz_a : (H⁻¹.mulVec ![1, 0, 1]) 2 = 0 := by rw [hinv_a]; rfl
  have hz_b : (H⁻¹.mulVec ![-1, 0, 1]) 2 = 0 := by rw [hinv_b]; rfl
  have hmiss : ∀ (x' y' : ℚ) (hnz : H.mulVec ![x', y', 1] ≠ 0),
      Projectivization.mk ℚ (H.mulVec ![x', y', 1]) hnz ≠
        Projectivization.mk ℚ ![1, 0, 1] (by simp) ∧
      Projectivization.mk ℚ (H.mulVec ![x', y', 1]) hnz ≠
        Projectivization.mk ℚ ![-1, 0, 1] (by simp) := by
    intro x' y' hnz
    constructor <;>
    · intro hmk
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ hnz _).mp hmk
      have happly := congrArg H⁻¹.mulVec hc
      rw [Units.smul_def, mulVec_smul, frameHomography_inv_mulVec_mulVec hntc] at happly
      first | rw [hinv_a] at happly | rw [hinv_b] at happly
      have h2 := congrFun happly 2
      simp at h2
  exact ⟨hC₁sym, hC₁det, hC₂sym, hC₂det, hnot, hon1a, hon2a, hon1b, hon2b, htan1, htan2,
    he0, he1, he2, hsp1, hsp2, hnot1, hnot2, hntc, hΔ, hz_a, hz_b, hmiss⟩

end Counterexamples

end Papers.arxiv_2403_08953

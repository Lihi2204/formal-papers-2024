module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v1), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01302.VirasoroStabilisers
public import Papers.arxiv_2410_01302.VirasoroOrbitClassification

import Mathlib.Algebra.Group.Conj

/-!
# Table A.1 Summary of Virasoro Coadjoint Orbits and Stabilisers

Formalization of the complete Table A.1 and Appendix A.7 summary theorem
(`main.tex` lines 5169–5421) of Blau and Youmans (`arXiv:2410.01302v1`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `periodic_exoticParPot`: $2\pi$-periodicity of the canonical exotic parabolic potential
  $L_{s,n} = L_{s,1,n}$.
- `table_A1_orbit_representatives`: full 8-part summary of Table A.1 covering all seven rows
  (degenerate $(0, n)$, elliptic $(\alpha, 0)$ and $(\alpha, n)$, standard hyperbolic $(\ell, 0)$,
  exotic hyperbolic $(\ell, n)$, standard parabolic $(+, 0)$, and exotic parabolic $(\pm, n)$)
  with $\mathrm{SL}(2,\mathbb{R})$ and $\mathrm{PSL}(2,\mathbb{R})$ monodromies, exact Hill
  winding numbers, infinitesimal stabilisers and zero counts, explicit canonical group stabiliser
  isomorphisms ($\mathrm{PSL}^{(n)}(2,\mathbb{R})$, $S^1$,
  $\mathbb{R} \times \mathbb{Z}/n\mathbb{Z}$) and orbit quotient bijections, exotic same-orbit
  equivalences, global completeness and pairwise disjointness across all smooth $2\pi$-periodic
  Hill potentials, and non-existence of $(0, 0)$ and $(-, 0)$ orbits.
-/

public section

namespace Papers.arxiv_2410_01302

open Matrix.SpecialLinearGroup (ellipticModel hyperbolicModel parabolicLowerModel
  IsDegenerateSL2 IsEllipticSL2 IsHyperbolicSL2 IsParabolicSL2)
open scoped ContDiff MatrixGroups

/-! ### Private Monodromy and Periodicity Helpers -/

private lemma neg_one_pow_sl2_mul_cases (n : ℕ) (M : SL(2, ℝ)) :
    (-1 : SL(2, ℝ)) ^ n * M = M ∨ (-1 : SL(2, ℝ)) ^ n * M = -M := by
  rcases Nat.even_or_odd n with he | ho
  · exact Or.inl (by rw [he.neg_one_pow, one_mul])
  · exact Or.inr (by rw [ho.neg_one_pow, neg_one_mul])

private lemma psl_neg_one_pow_mul_eq (n : ℕ) (M : SL(2, ℝ)) :
    (((-1 : SL(2, ℝ)) ^ n * M : SL(2, ℝ)) : PSL(2, ℝ)) = (M : PSL(2, ℝ)) := by
  rcases neg_one_pow_sl2_mul_cases n M with h | h
  · rw [h]
  · rw [h, Matrix.ProjectiveSpecialLinearGroup.mk_neg]

private lemma psl_neg_one_pow_eq_one (n : ℕ) :
    (((-1 : SL(2, ℝ)) ^ n : SL(2, ℝ)) : PSL(2, ℝ)) = 1 := by
  simp

private lemma isDegenerateSL2_neg_one_pow (n : ℕ) :
    IsDegenerateSL2 ((-1 : SL(2, ℝ)) ^ n) := by
  rw [Matrix.SpecialLinearGroup.isDegenerateSL2_iff]
  rcases Nat.even_or_odd n with he | ho
  · exact Or.inl he.neg_one_pow
  · exact Or.inr ho.neg_one_pow

private lemma isEllipticSL2_neg_one_pow_ellipticModel (n₀ : ℕ) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsEllipticSL2 ((-1 : SL(2, ℝ)) ^ n₀ * ellipticModel α) := by
  rw [Matrix.SpecialLinearGroup.isEllipticSL2_iff_exists_isConj_ellipticModel]
  refine ⟨α, hα, ?_⟩
  rcases neg_one_pow_sl2_mul_cases n₀ (ellipticModel α) with h | h <;> rw [h]
  exacts [Or.inl (IsConj.refl _), Or.inr (IsConj.refl _)]

private lemma isHyperbolicSL2_neg_one_pow_hyperbolicModel (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsHyperbolicSL2 ((-1 : SL(2, ℝ)) ^ n * hyperbolicModel ℓ) := by
  rw [Matrix.SpecialLinearGroup.isHyperbolicSL2_iff_exists_isConj_hyperbolicModel]
  refine ⟨ℓ, hℓ, ?_⟩
  rcases neg_one_pow_sl2_mul_cases n (hyperbolicModel ℓ) with h | h <;> rw [h]
  exacts [Or.inl (IsConj.refl _), Or.inr (IsConj.refl _)]

private lemma isParabolicSL2_neg_one_pow_parabolicLowerModel (n : ℕ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    IsParabolicSL2 ((-1 : SL(2, ℝ)) ^ n * parabolicLowerModel s) := by
  rw [Matrix.SpecialLinearGroup.isParabolicSL2_iff_isConj_parabolicLowerModel]
  rcases hs with rfl | rfl <;>
    rcases neg_one_pow_sl2_mul_cases n (parabolicLowerModel _) with h | h <;> rw [h]
  · exact Or.inl (IsConj.refl _)
  · exact Or.inr (Or.inl (IsConj.refl _))
  · exact Or.inr (Or.inr (Or.inl (IsConj.refl _)))
  · exact Or.inr (Or.inr (Or.inr (IsConj.refl _)))

private lemma exoticParPot_eq_deformed_one (s : ℝ) (n : ℕ) :
    exoticParPot s n = exoticParPotDeformed s 1 n :=
  funext fun φ ↦ by simp [exoticParPot_apply, exoticParPotDeformed_apply]

/-- The canonical exotic parabolic potential $L_{s,n} = L_{s,1,n}$ is $2\pi$-periodic. -/
theorem periodic_exoticParPot (s : ℝ) (n : ℕ) :
    Function.Periodic (exoticParPot s n) (2 * Real.pi) := by
  rw [exoticParPot_eq_deformed_one]
  exact periodic_exoticParPotDeformed s 1 n

/-! ### Complete Table A.1 and Appendix A.7 Classification Summary -/

/-- Complete Table A.1 and Appendix A.7 Virasoro coadjoint orbit classification summary:
all seven rows (degenerate $(0, n)$, elliptic $(\alpha, 0)$ and $(\alpha, n)$, standard hyperbolic
$(\ell, 0)$, exotic hyperbolic $(\ell, n)$, standard parabolic $(+, 0)$, and exotic parabolic
$(\pm, n)$) together with their $\mathrm{SL}(2,\mathbb{R})$ and $\mathrm{PSL}(2,\mathbb{R})$
monodromies, exact Hill winding numbers, infinitesimal stabilisers and zero counts, canonical group
stabiliser isomorphisms ($\mathrm{PSL}^{(n)}(2,\mathbb{R})$, $S^1$,
$\mathbb{R} \times \mathbb{Z}/n\mathbb{Z}$), orbit quotient bijections
$\mathrm{Diff}^+(S^1) / \mathrm{Stab}_{S^1}(L) \simeq \mathcal{O}_L$, exotic same-orbit
equivalences, global completeness and pairwise disjointness across all smooth $2\pi$-periodic Hill
potentials, and non-existence of $(0, 0)$ and $(-, 0)$ orbits. -/
theorem table_A1_orbit_representatives :
    -- 1. Row 1 — Degenerate (0, n) (n ≥ 1)
    ((∀ (n : ℕ) (hn : 1 ≤ n),
      (degBasis n hn).monodromyMatrix (2 * Real.pi) = (-1 : SL(2, ℝ)) ^ n ∧
      IsDegenerateSL2 ((degBasis n hn).monodromyMatrix (2 * Real.pi)) ∧
      ((degBasis n hn).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) = 1 ∧
      hillWindingNumber (degBasis n hn) = n ∧
      (∀ φ, virasoroInf (fun _ ↦ 1) (fun _ ↦ (n : ℝ) ^ 2 / 4) φ = 0) ∧
      (∀ φ, virasoroInf (fun x ↦ Real.cos ((n : ℝ) * x)) (fun _ ↦ (n : ℝ) ^ 2 / 4) φ = 0) ∧
      (∀ φ, virasoroInf (fun x ↦ Real.sin ((n : ℝ) * x)) (fun _ ↦ (n : ℝ) ^ 2 / 4) φ = 0) ∧
      Function.Bijective (virasoroStabCircle_deg_equiv n hn) ∧
      (∀ x y, virasoroStabCircle_deg_equiv n hn (x * y) =
        virasoroStabCircle_deg_equiv n hn x * virasoroStabCircle_deg_equiv n hn y) ∧
      Function.Surjective (pslCoverProj n hn) ∧
      Function.Bijective (pslCoverProj_ker_equiv n hn) ∧
      (∀ x y, pslCoverProj_ker_equiv n hn (x * y) =
        pslCoverProj_ker_equiv n hn x * pslCoverProj_ker_equiv n hn y) ∧
      Function.Bijective
        (coadjointOrbit_equiv_circleDiff_quotient (fun _ ↦ (n : ℝ) ^ 2 / 4) (fun _ ↦ rfl))) ∧
      Function.Bijective virasoroStabCircle_deg_one_equiv ∧
      (∀ x y, virasoroStabCircle_deg_one_equiv (x * y) =
        virasoroStabCircle_deg_one_equiv x * virasoroStabCircle_deg_one_equiv y) ∧
      Function.Bijective pslCoverOneEquivPSL ∧
      (∀ x y, pslCoverOneEquivPSL (x * y) =
        pslCoverOneEquivPSL x * pslCoverOneEquivPSL y)) ∧
    -- 2. Rows 2 & 3 — Elliptic (α, n₀) (α ∈ (0, 1), n₀ ∈ ℕ)
    (∀ (α : ℝ) (n₀ : ℕ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < α + n₀),
      (ellBasis α n₀ hc).monodromyMatrix (2 * Real.pi) =
        (-1 : SL(2, ℝ)) ^ n₀ * ellipticModel α ∧
      IsEllipticSL2 ((ellBasis α n₀ hc).monodromyMatrix (2 * Real.pi)) ∧
      ((ellBasis α n₀ hc).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
        (ellipticModel α : PSL(2, ℝ)) ∧
      hillWindingNumber (ellBasis α n₀ hc) = n₀ ∧
      (∀ φ, vElliptic (ellBasis α n₀ hc) φ = 1 / (α + n₀)) ∧
      (∀ φ, virasoroInf (vElliptic (ellBasis α n₀ hc))
        (fun _ ↦ (α + n₀) ^ 2 / 4) φ = 0) ∧
      Function.Bijective (virasoroStabCircle_ell_equiv α n₀ hα) ∧
      (∀ x y, virasoroStabCircle_ell_equiv α n₀ hα (x * y) =
        virasoroStabCircle_ell_equiv α n₀ hα x * virasoroStabCircle_ell_equiv α n₀ hα y) ∧
      Function.Bijective
        (coadjointOrbit_equiv_circleDiff_quotient (fun _ ↦ (α + n₀) ^ 2 / 4) (fun _ ↦ rfl))) ∧
    -- 3. Row 4 — Standard Hyperbolic (ℓ, 0) (ℓ > 0)
    (∀ (ℓ : ℝ) (hℓ : 0 < ℓ),
      (hypStdBasis ℓ hℓ).monodromyMatrix (2 * Real.pi) = hyperbolicModel ℓ ∧
      IsHyperbolicSL2 ((hypStdBasis ℓ hℓ).monodromyMatrix (2 * Real.pi)) ∧
      hillWindingNumber (hypStdBasis ℓ hℓ) = 0 ∧
      (∀ φ, vHyperbolic (hypStdBasis ℓ hℓ) φ = 1 / ℓ) ∧
      (∀ φ, virasoroInf (vHyperbolic (hypStdBasis ℓ hℓ)) (fun _ ↦ -(ℓ ^ 2 / 4)) φ = 0) ∧
      Function.Bijective (virasoroStabCircle_hypStd_equiv ℓ hℓ) ∧
      (∀ x y, virasoroStabCircle_hypStd_equiv ℓ hℓ (x * y) =
        virasoroStabCircle_hypStd_equiv ℓ hℓ x * virasoroStabCircle_hypStd_equiv ℓ hℓ y) ∧
      Function.Bijective
        (coadjointOrbit_equiv_circleDiff_quotient (fun _ ↦ -(ℓ ^ 2 / 4)) (fun _ ↦ rfl))) ∧
    -- 4. Row 5 — Exotic Hyperbolic (ℓ, n) (ℓ > 0, n ≥ 1)
    (∀ (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ),
      ContDiff ℝ ∞ (smoothExoticHypPot ℓ n) ∧
      Function.Periodic (smoothExoticHypPot ℓ n) (2 * Real.pi / n) ∧
      (smoothExoticHypBasis ℓ n hn hℓ).monodromyMatrix (2 * Real.pi) =
        (-1 : SL(2, ℝ)) ^ n * hyperbolicModel ℓ ∧
      IsHyperbolicSL2 ((smoothExoticHypBasis ℓ n hn hℓ).monodromyMatrix (2 * Real.pi)) ∧
      ((smoothExoticHypBasis ℓ n hn hℓ).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
        (hyperbolicModel ℓ : PSL(2, ℝ)) ∧
      hillWindingNumber (smoothExoticHypBasis ℓ n hn hℓ) = n ∧
      Function.Periodic (vHyperbolic (smoothExoticHypBasis ℓ n hn hℓ)) (2 * Real.pi) ∧
      ({φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) |
        vHyperbolic (smoothExoticHypBasis ℓ n hn hℓ) φ = 0}).ncard = 2 * n ∧
      (∀ φ, virasoroInf (vHyperbolic (smoothExoticHypBasis ℓ n hn hℓ))
        (smoothExoticHypPot ℓ n) φ = 0) ∧
      (∀ L₀ : ℝ, (fun _ ↦ L₀) ∉ coadjointOrbit (smoothExoticHypPot ℓ n)) ∧
      (ℓ < n → exoticHypPotPaper ℓ n ∈ coadjointOrbit (smoothExoticHypPot ℓ n)) ∧
      Function.Bijective (virasoroStabCircle_exoticHyp_equiv ℓ n hn hℓ) ∧
      (∀ x y, virasoroStabCircle_exoticHyp_equiv ℓ n hn hℓ (x * y) =
        virasoroStabCircle_exoticHyp_equiv ℓ n hn hℓ x *
          virasoroStabCircle_exoticHyp_equiv ℓ n hn hℓ y) ∧
      Function.Bijective
        (coadjointOrbit_equiv_circleDiff_quotient (smoothExoticHypPot ℓ n)
          (periodic_smoothExoticHypPot ℓ hn hℓ))) ∧
    -- 5. Row 6 — Standard Parabolic (+, 0)
    (parStdBasis.monodromyMatrix (2 * Real.pi) = parabolicLowerModel 1 ∧
      IsParabolicSL2 (parStdBasis.monodromyMatrix (2 * Real.pi)) ∧
      hillWindingNumber parStdBasis = 0 ∧
      (∀ φ, vParabolic parStdBasis φ = 2 * Real.pi) ∧
      (∀ φ, virasoroInf (vParabolic parStdBasis) (fun _ ↦ 0) φ = 0) ∧
      Function.Bijective virasoroStabCircle_parStd_equiv ∧
      (∀ x y, virasoroStabCircle_parStd_equiv (x * y) =
        virasoroStabCircle_parStd_equiv x * virasoroStabCircle_parStd_equiv y) ∧
      Function.Bijective
        (coadjointOrbit_equiv_circleDiff_quotient (fun _ ↦ (0 : ℝ)) (fun _ ↦ rfl))) ∧
    -- 6. Row 7 — Exotic Parabolic (±, n) (s ∈ {1, -1}, n ≥ 1)
    (∀ (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (hs : s = 1 ∨ s = -1) (hst : -(Real.pi * n) < s * 1),
      ContDiff ℝ ∞ (exoticParPot s n) ∧
      Function.Periodic (exoticParPot s n) (2 * Real.pi / n) ∧
      (exoticParBasis s 1 n hn hst).monodromyMatrix (2 * Real.pi) =
        (-1 : SL(2, ℝ)) ^ n * parabolicLowerModel s ∧
      IsParabolicSL2 ((exoticParBasis s 1 n hn hst).monodromyMatrix (2 * Real.pi)) ∧
      ((exoticParBasis s 1 n hn hst).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) =
        (parabolicLowerModel s : PSL(2, ℝ)) ∧
      hillWindingNumber (exoticParBasis s 1 n hn hst) = n ∧
      Function.Periodic (exoticParStab s n) (2 * Real.pi / n) ∧
      Function.Periodic (exoticParStab s n) (2 * Real.pi) ∧
      ({φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | exoticParStab s n φ = 0}).ncard = n ∧
      (∀ φ, virasoroInf (exoticParStab s n) (exoticParPot s n) φ = 0) ∧
      (∀ L₀ : ℝ, (fun _ ↦ L₀) ∉ coadjointOrbit (exoticParPot s n)) ∧
      (∀ t > 0, -(Real.pi * n) < s * t →
        exoticParPotDeformed s t n ∈ coadjointOrbit (exoticParPot s n)) ∧
      Function.Bijective (virasoroStabCircle_exoticPar_equiv s n hn hs) ∧
      (∀ x y, virasoroStabCircle_exoticPar_equiv s n hn hs (x * y) =
        virasoroStabCircle_exoticPar_equiv s n hn hs x *
          virasoroStabCircle_exoticPar_equiv s n hn hs y) ∧
      Function.Bijective
        (coadjointOrbit_equiv_circleDiff_quotient (exoticParPot s n)
          (periodic_exoticParPot s n))) ∧
    -- 7. Global completeness & pairwise disjointness (App. A.7)
    ((∀ L : ℝ → ℝ, ContDiff ℝ ∞ L → Function.Periodic L (2 * Real.pi) →
        ∃! τ : OrbitType, L ∈ coadjointOrbit (orbitRep τ)) ∧
      (∀ τ₁ τ₂ : OrbitType,
        coadjointOrbit (orbitRep τ₁) = coadjointOrbit (orbitRep τ₂) ↔ τ₁ = τ₂)) ∧
    -- 8. Non-existence of (0, 0) and (-, 0) orbits
    ((∀ {L : ℝ → ℝ} (Ψ : ODE.HillBasis L), Function.Periodic L (2 * Real.pi) →
        IsDegenerateSL2 (Ψ.monodromyMatrix (2 * Real.pi)) → 1 ≤ hillWindingNumber Ψ) ∧
      (∀ {L : ℝ → ℝ} (Ψ : ODE.HillBasis L), Function.Periodic L (2 * Real.pi) →
        IsConj (Ψ.monodromyMatrix (2 * Real.pi) : PSL(2, ℝ))
          (parabolicLowerModel (-1) : PSL(2, ℝ)) → 1 ≤ hillWindingNumber Ψ)) := by
  refine ⟨⟨fun n hn ↦ ?_,
      virasoroStabCircle_deg_one_equiv.bijective,
      virasoroStabCircle_deg_one_equiv.map_mul,
      pslCoverOneEquivPSL.bijective,
      pslCoverOneEquivPSL.map_mul⟩,
    fun α n₀ hα hc ↦ ?_,
    fun ℓ hℓ ↦ ?_,
    fun ℓ n hn hℓ ↦ ?_,
    ?_,
    fun s n hn hs hst ↦ ?_,
    ⟨fun L hcd hper ↦ virasoro_orbit_classification_existsUnique L hcd hper,
      fun _ _ ↦ virasoro_orbit_classification_disjoint⟩,
    ⟨fun Ψ hper hdeg ↦ hillWindingNumber_pos_of_isDegenerateSL2 Ψ hper hdeg,
      fun Ψ hper hpar ↦ not_parabolic_neg_winding_zero Ψ hper hpar⟩⟩
  · -- Row 1: Degenerate (0, n)
    refine ⟨monodromyMatrix_degBasis n hn, ?_, ?_, hillWindingNumber_degBasis n hn,
      virasoroInf_degBasis_one n, virasoroInf_degBasis_cos n, virasoroInf_degBasis_sin n,
      (virasoroStabCircle_deg_equiv n hn).bijective,
      (virasoroStabCircle_deg_equiv n hn).map_mul,
      pslCoverProj_surjective n hn,
      (pslCoverProj_ker_equiv n hn).bijective,
      (pslCoverProj_ker_equiv n hn).map_mul,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
    · rw [monodromyMatrix_degBasis]; exact isDegenerateSL2_neg_one_pow n
    · rw [monodromyMatrix_degBasis]; exact psl_neg_one_pow_eq_one n
  · -- Rows 2 & 3: Elliptic (α, n₀)
    refine ⟨monodromyMatrix_ellBasis α n₀ hc, ?_, ?_, hillWindingNumber_ellBasis α n₀ hα hc,
      vElliptic_ellBasis α n₀ hc, virasoroInf_vElliptic (ellBasis α n₀ hc),
      (virasoroStabCircle_ell_equiv α n₀ hα).bijective,
      (virasoroStabCircle_ell_equiv α n₀ hα).map_mul,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
    · rw [monodromyMatrix_ellBasis]; exact isEllipticSL2_neg_one_pow_ellipticModel n₀ hα
    · rw [monodromyMatrix_ellBasis]; exact psl_neg_one_pow_mul_eq n₀ _
  · -- Row 4: Standard Hyperbolic (ℓ, 0)
    refine ⟨monodromyMatrix_hypStdBasis ℓ hℓ, ?_, hillWindingNumber_hypStdBasis ℓ hℓ,
      vHyperbolic_hypStdBasis ℓ hℓ, virasoroInf_vHyperbolic (hypStdBasis ℓ hℓ),
      (virasoroStabCircle_hypStd_equiv ℓ hℓ).bijective,
      (virasoroStabCircle_hypStd_equiv ℓ hℓ).map_mul,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
    rw [monodromyMatrix_hypStdBasis]
    simpa using isHyperbolicSL2_neg_one_pow_hyperbolicModel 0 hℓ
  · -- Row 5: Exotic Hyperbolic (ℓ, n)
    refine ⟨contDiff_smoothExoticHypPot ℓ n hn hℓ,
      periodic_smoothExoticHypPot_div ℓ hn hℓ,
      monodromyMatrix_smoothExoticHypBasis ℓ n hn hℓ, ?_,
      psl_monodromyMatrix_smoothExoticHypBasis ℓ n hn hℓ,
      hillWindingNumber_smoothExoticHypBasis ℓ n hn hℓ,
      periodic_vHyperbolic_smoothExoticHypBasis ℓ n hn hℓ,
      vHyperbolic_smoothExoticHypBasis_zeros_ncard ℓ n hn hℓ,
      virasoroInf_vHyperbolic_smoothExoticHypBasis ℓ n hn hℓ,
      smoothExoticHyp_not_const_in_coadjointOrbit hn hℓ,
      fun hℓn ↦ exoticHypPotPaper_mem_coadjointOrbit_smoothExoticHypPot hn hℓ hℓn,
      (virasoroStabCircle_exoticHyp_equiv ℓ n hn hℓ).bijective,
      (virasoroStabCircle_exoticHyp_equiv ℓ n hn hℓ).map_mul,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
    rw [monodromyMatrix_smoothExoticHypBasis]
    exact isHyperbolicSL2_neg_one_pow_hyperbolicModel n hℓ
  · -- Row 6: Standard Parabolic (+, 0)
    refine ⟨monodromyMatrix_parStdBasis, ?_, hillWindingNumber_parStdBasis,
      vParabolic_parStdBasis, virasoroInf_vParabolic parStdBasis,
      virasoroStabCircle_parStd_equiv.bijective,
      virasoroStabCircle_parStd_equiv.map_mul,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩
    rw [monodromyMatrix_parStdBasis]
    simpa using isParabolicSL2_neg_one_pow_parabolicLowerModel 0 (Or.inl rfl)
  · -- Row 7: Exotic Parabolic (±, n)
    have hs' : -(Real.pi * n) < s := by simpa using hst
    have hmul : (n : ℝ) * (2 * Real.pi / n) = 2 * Real.pi :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
    refine ⟨by rw [exoticParPot_eq_deformed_one]; exact contDiff_exoticParPotDeformed hn hst,
      by rw [exoticParPot_eq_deformed_one]; exact periodic_exoticParPotDeformed_div s 1 hn,
      by simpa using monodromyMatrix_exoticParBasis s 1 n hn hst,
      by rw [monodromyMatrix_exoticParBasis, mul_one]
         exact isParabolicSL2_neg_one_pow_parabolicLowerModel n hs,
      by simpa using psl_monodromyMatrix_exoticParBasis s 1 n hn hst,
      hillWindingNumber_exoticParBasis s 1 n hn hst,
      periodic_exoticParStab_div s hn,
      hmul ▸ by simpa only [nsmul_eq_mul] using (periodic_exoticParStab_div s hn).nsmul n,
      exoticParStab_zeros_ncard hn hs',
      virasoroInf_exoticParStab s n hn hs',
      exoticPar_not_const_in_coadjointOrbit hn hs,
      fun t ht hst' ↦ exoticParPotDeformed_mem_coadjointOrbit_exoticParPot hn hs ht hst',
      (virasoroStabCircle_exoticPar_equiv s n hn hs).bijective,
      (virasoroStabCircle_exoticPar_equiv s n hn hs).map_mul,
      (coadjointOrbit_equiv_circleDiff_quotient _ _).bijective⟩

end Papers.arxiv_2410_01302

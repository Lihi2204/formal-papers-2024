module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haritha T, Chithra A, "On the resistance
   regular graphs", arXiv:2405.18177, https://arxiv.org/abs/2405.18177. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18177.Defs

import Mathlib.Algebra.Order.Chebyshev
import Papers.arxiv_2405_18177.LaplacianSpectrum
import Papers.arxiv_2405_18177.ResistanceEnergy
import Papers.arxiv_2405_18177.SpectralInertia

/-!
# Second Resistance Degree and Spectral Bounds for Resistance Energy

Formalizes the second-degree identity `∑ i, T_i = ∑ i, R_i^2`, the resistance-degree ratio
`α(G)` and Theorem `ti` (`α(G) ≤ ρ_1(G)` and `2 α(G) ≤ E_R(G)`), and the repair and
counterexamples for Theorem `4.2ineq` from Section 4 (*Resistance Energy*) of Haritha T and
Chithra A, "On the resistance regular graphs" (`arXiv:2405.18177`).

## Main declarations

- **Second resistance degree and `α(G)`**: `sum_secondResDegree_eq_sum_sq_resDegree`, `resAlpha`,
  `resAlpha_def`, `resAlpha_nonneg`, `resAlpha_le_resSpectralRadius`,
  `resAlpha_eq_resSpectralRadius_iff`, `two_mul_resAlpha_le_resEnergy`,
  `two_mul_resAlpha_eq_resEnergy_iff`.
- **Repaired upper bound `4.2ineq` and counterexamples**: `resEnergy_le_resAlpha_add_sqrt`,
  `resEnergy_eq_resAlpha_add_sqrt_iff`, `ineq4_2_literal_counterexample`,
  `ineq4_2_proof_step_counterexample`.

## Source correspondence

- `resreg.tex:456-459`: `sum_secondResDegree_eq_sum_sq_resDegree`.
- `resreg.tex:470-499` (`\label{ti}` and corollary): `resAlpha`,
  `resAlpha_le_resSpectralRadius`, `resAlpha_eq_resSpectralRadius_iff`,
  `two_mul_resAlpha_le_resEnergy`, `two_mul_resAlpha_eq_resEnergy_iff`.
- `resreg.tex:501-551` (`\label{4.2ineq}`, repair & counterexamples):
  `resEnergy_le_resAlpha_add_sqrt`, `resEnergy_eq_resAlpha_add_sqrt_iff`,
  `ineq4_2_literal_counterexample`, `ineq4_2_proof_step_counterexample`.
-/

public section

namespace Papers.arxiv_2405_18177

open ElectricalNetwork SimpleGraph
open scoped Matrix

section SecondDegreeAndAlpha

/-- **Proposition (`resreg.tex:456-459`)**: the sum of second resistance degrees equals the sum
of squared resistance degrees: `∑ i, T_i = ∑ i, R_i^2`. -/
theorem sum_secondResDegree_eq_sum_sq_resDegree {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∑ i : V, secondResDegree G i = ∑ i : V, (resDegree G i) ^ 2 := by
  simp_rw [secondResDegree_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [resDist_symm _ _ j]
  rw [← Finset.sum_mul, ← resDegree_def, sq]

/-- Resistance degree ratio `α(G) = √((∑ i, T_i^2) / (∑ i, R_i^2))` (`resreg.tex:506`). -/
noncomputable def resAlpha {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  Real.sqrt ((∑ i : V, (secondResDegree G i) ^ 2) / (∑ i : V, (resDegree G i) ^ 2))

theorem resAlpha_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    resAlpha G =
      Real.sqrt ((∑ i : V, (secondResDegree G i) ^ 2) / (∑ i : V, (resDegree G i) ^ 2)) := by
  rfl

theorem resAlpha_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) : 0 ≤ resAlpha G :=
  Real.sqrt_nonneg _

private lemma sum_sq_secondResDegree_eq_eigen {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    let hH := isHermitian_resMatrix G
    let q := hH.eigenvectorBasis
    let wE : EuclideanSpace ℝ V := WithLp.toLp 2 (resDegree G)
    (∑ v : V, (q.repr wE v) ^ 2 = ∑ i : V, (resDegree G i) ^ 2) ∧
      (∑ v : V, hH.eigenvalues v ^ 2 * (q.repr wE v) ^ 2 =
        ∑ i : V, (secondResDegree G i) ^ 2) := by
  intro hH q wE
  classical
  let tE := Matrix.toEuclideanLin (resMatrix G) wE
  have htE_apply : ∀ i : V, tE i = secondResDegree G i := fun i ↦ by
    simp [tE, Matrix.toLpLin_apply, wE, secondResDegree_eq_mulVec]
  have hrepr : ∀ v : V, q.repr tE v = hH.eigenvalues v * q.repr wE v := fun v ↦ by
    simp only [q.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hmul : tE.ofLp ⬝ᵥ (q v).ofLp = wE.ofLp ⬝ᵥ (resMatrix G *ᵥ (q v).ofLp) := by
      change (resMatrix G *ᵥ wE.ofLp) ⬝ᵥ (q v).ofLp = wE.ofLp ⬝ᵥ (resMatrix G *ᵥ (q v).ofLp)
      conv_rhs => rw [Matrix.dotProduct_mulVec, ← (isSymm_resMatrix G).eq, Matrix.vecMul_transpose]
    change tE.ofLp ⬝ᵥ (q v).ofLp = hH.eigenvalues v * (wE.ofLp ⬝ᵥ (q v).ofLp)
    rw [hmul, hH.mulVec_eigenvectorBasis v, dotProduct_smul, smul_eq_mul]
  constructor
  · have hnorm : ‖wE‖ ^ 2 = ∑ i : V, (resDegree G i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [wE, Real.norm_eq_abs, sq_abs]
    rw [← hnorm, ← LinearIsometryEquiv.norm_map q.repr wE, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  · have hnorm : ‖tE‖ ^ 2 = ∑ i : V, (secondResDegree G i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [htE_apply i, Real.norm_eq_abs, sq_abs]
    rw [← hnorm, ← LinearIsometryEquiv.norm_map q.repr tE, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, hrepr, mul_pow]

/-- **Theorem `ti` (`resreg.tex:470-492`, inequality)**: for connected `G` on `n ≥ 2` vertices,
`α(G) ≤ ρ_1(G)`. -/
theorem resAlpha_le_resSpectralRadius {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    resAlpha G ≤ resSpectralRadius G := by
  classical
  obtain ⟨h1, h2⟩ := sum_sq_secondResDegree_eq_eigen G
  let hH := isHermitian_resMatrix G
  let q := hH.eigenvectorBasis
  let wE : EuclideanSpace ℝ V := WithLp.toLp 2 (resDegree G)
  have hsum_pos : 0 < ∑ i : V, (resDegree G i) ^ 2 := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    exact lt_of_lt_of_le (sq_pos_of_pos (resDegree_pos hG v₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (resDegree G i)) (Finset.mem_univ v₀))
  have hle : ∑ i : V, (secondResDegree G i) ^ 2 ≤
      resSpectralRadius G ^ 2 * ∑ i : V, (resDegree G i) ^ 2 := by
    rw [← h2, ← h1, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have habs : |hH.eigenvalues v| ≤ resSpectralRadius G :=
      resSpectralRadius_def G ▸ (isSymm_resMatrix G).abs_eigenvalue_le_realSpectralRadius v
    rw [← sq_abs, ← sq_abs (resSpectralRadius G)]
    exact pow_le_pow_left₀ (abs_nonneg _) (habs.trans (le_abs_self _)) 2
  rw [resAlpha_def]
  exact Real.sqrt_le_iff.mpr ⟨(resSpectralRadius_pos hG).le,
    (div_le_iff₀ hsum_pos).mpr hle⟩

/-- **Theorem `ti` (`resreg.tex:470-492`, equality)**: `α(G) = ρ_1(G)` iff `G` is pseudo
resistance regular. -/
theorem resAlpha_eq_resSpectralRadius_iff {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    resAlpha G = resSpectralRadius G ↔ IsPseudoResRegular G := by
  classical
  have hsum_pos : 0 < ∑ i : V, (resDegree G i) ^ 2 := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    exact lt_of_lt_of_le (sq_pos_of_pos (resDegree_pos hG v₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (resDegree G i)) (Finset.mem_univ v₀))
  constructor
  · intro heq
    by_cases hn2 : Fintype.card V = 2
    · refine IsResRegular.isPseudoResRegular hG ?_
      rw [isResRegular_iff_all_eq]; intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · have hd : ∀ a b : V, a ≠ b → resDegree G a = resDist G a b := fun a b hab ↦ by
          have hp : ({a, b} : Finset V) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [Finset.card_pair hab, hn2])
          rw [resDegree_def, ← hp, Finset.sum_pair hab, resDist_self, zero_add]
        rw [hd i j hij, hd j i (Ne.symm hij), resDist_symm]
    · have hn3 : 3 ≤ Fintype.card V := by have := Fintype.one_lt_card (α := V); omega
      have hsq : ∑ i : V, (secondResDegree G i) ^ 2 =
          resSpectralRadius G ^ 2 * ∑ i : V, (resDegree G i) ^ 2 := by
        have h1 := congrArg (· ^ 2) heq
        rw [resAlpha_def, Real.sq_sqrt (div_nonneg
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_pos.le)] at h1
        exact (div_eq_iff hsum_pos.ne').mp h1
      obtain ⟨h1, h2⟩ := sum_sq_secondResDegree_eq_eigen G
      let hH := isHermitian_resMatrix G
      let q := hH.eigenvectorBasis
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      let v0 := e ⟨0, Fintype.card_pos⟩
      let wE : EuclideanSpace ℝ V := WithLp.toLp 2 (resDegree G)
      have hdiff0 : ∑ v : V, (resSpectralRadius G ^ 2 - hH.eigenvalues v ^ 2) *
          (q.repr wE v) ^ 2 = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [h1, h2, hsq, sub_self]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ by
        have habs : |hH.eigenvalues v| ≤ resSpectralRadius G :=
          resSpectralRadius_def G ▸ (isSymm_resMatrix G).abs_eigenvalue_le_realSpectralRadius v
        have hsqv : hH.eigenvalues v ^ 2 ≤ resSpectralRadius G ^ 2 := by
          rw [← sq_abs (hH.eigenvalues v), ← sq_abs (resSpectralRadius G)]
          exact pow_le_pow_left₀ (abs_nonneg _) (habs.trans (le_abs_self _)) 2
        exact mul_nonneg (sub_nonneg.mpr hsqv) (sq_nonneg _)).mp hdiff0
      have hcoeff0 : ∀ v : V, v ≠ v0 → q.repr wE v = 0 := fun v hv ↦ by
        have hne : e.symm v ≠ ⟨0, Nat.lt_of_lt_of_le (by omega) hn3⟩ := fun h ↦
          hv (e.symm.injective (h.trans (Equiv.symm_apply_apply e ⟨0, _⟩).symm))
        have hsq_lt : hH.eigenvalues v ^ 2 < resSpectralRadius G ^ 2 := by
          rw [resMatrix_eigenvalues_eq, ← sq_abs (resEigenvalues G (e.symm v)),
            ← sq_abs (resSpectralRadius G), abs_of_pos (resSpectralRadius_pos hG)]
          exact pow_lt_pow_left₀ (abs_resEigenvalues_lt_resSpectralRadius_of_three_le hn3 hG hne)
            (abs_nonneg _) (by omega)
        rcases mul_eq_zero.mp (hterm0 v (Finset.mem_univ v)) with h | h
        · linarith
        · exact eq_zero_of_pow_eq_zero h
      have hw_eq : wE = q.repr wE v0 • q v0 := by
        calc wE = ∑ v : V, q.repr wE v • q v := (q.sum_repr wE).symm
          _ = q.repr wE v0 • q v0 := Finset.sum_eq_single v0
              (fun v _ hv ↦ by simp [hcoeff0 v hv]) (fun h ↦ absurd (Finset.mem_univ v0) h)
      have hv0_eig : resMatrix G *ᵥ ⇑(q v0) = resSpectralRadius G • ⇑(q v0) := by
        have h1' : resEigenvalues G ⟨0, Fintype.card_pos⟩ = resSpectralRadius G :=
          (resSpectralRadius_eq_resEigenvalues_zero G).symm
        have h2' : hH.eigenvalues v0 = resSpectralRadius G := by
          rw [resMatrix_eigenvalues_eq]
          dsimp [v0]
          rw [Equiv.symm_apply_apply]
          exact h1'
        exact h2' ▸ hH.mulVec_eigenvectorBasis v0
      have hmul : resMatrix G *ᵥ resDegree G = resSpectralRadius G • resDegree G := by
        have hw' : resDegree G = q.repr wE v0 • ⇑(q v0) := congrArg WithLp.ofLp hw_eq
        conv_lhs => rw [hw']
        rw [Matrix.mulVec_smul, hv0_eig, smul_comm, ← hw']
      refine (isPseudoResRegular_def G).mpr ⟨resSpectralRadius G, ?_⟩
      rw [isPseudoResRegularOf_iff]
      intro i
      rw [avgResDegree_def, secondResDegree_eq_mulVec, hmul, Pi.smul_apply, smul_eq_mul,
        mul_div_cancel_right₀ _ (resDegree_pos hG i).ne']
  · intro hpr
    obtain ⟨k, hk⟩ := (isPseudoResRegular_def G).mp hpr
    have hrr := hk.isResRegularOf hG
    have hk_eq : k = resSpectralRadius G := hrr.resSpectralRadius_eq.symm
    have hT : ∀ i : V, secondResDegree G i = resSpectralRadius G * resDegree G i := fun i ↦ by
      have hi := (isPseudoResRegularOf_iff G k).mp hk i
      rw [avgResDegree_def, div_eq_iff (resDegree_pos hG i).ne', hk_eq] at hi
      exact hi
    simp_rw [resAlpha_def, hT, mul_pow, ← Finset.mul_sum,
      mul_div_cancel_right₀ _ hsum_pos.ne', Real.sqrt_sq (resSpectralRadius_pos hG).le]

/-- **Corollary (`resreg.tex:495-499`, inequality)**: `2 * α(G) ≤ E_R(G)`. -/
theorem two_mul_resAlpha_le_resEnergy {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    2 * resAlpha G ≤ resEnergy G := by
  rw [resEnergy_eq_two_mul_resSpectralRadius hG]
  exact mul_le_mul_of_nonneg_left (resAlpha_le_resSpectralRadius hG) (by norm_num)

/-- **Corollary (`resreg.tex:495-499`, equality)**: `2 * α(G) = E_R(G)` iff `G` is pseudo
resistance regular. -/
theorem two_mul_resAlpha_eq_resEnergy_iff {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    2 * resAlpha G = resEnergy G ↔ IsPseudoResRegular G := by
  rw [resEnergy_eq_two_mul_resSpectralRadius hG, mul_right_inj' (by norm_num),
    resAlpha_eq_resSpectralRadius_iff hG]

private lemma sum_sq_resDist_le_sq_sum {V : Type*} [Fintype V] (G : SimpleGraph V) (i : V) :
    ∑ j : V, (resDist G i j) ^ 2 ≤ (resDegree G i) ^ 2 := by
  rw [resDegree_def, sq]
  have hmul : (∑ j : V, resDist G i j) * (∑ j : V, resDist G i j) =
      ∑ j : V, resDist G i j * ∑ k : V, resDist G i k := Finset.sum_mul _ _ _
  rw [hmul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun k _ ↦ resDist_nonneg G i k) (Finset.mem_univ j))
    (resDist_nonneg G i j)

private lemma resSqSum_div_card_le_resAlpha_sq {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    resSqSum G / (Fintype.card V : ℝ) ≤ (resAlpha G) ^ 2 := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hS_le : resSqSum G ≤ ∑ i : V, (resDegree G i) ^ 2 := by
    rw [resSqSum_eq_sum_sq_resDist]
    exact Finset.sum_le_sum fun i _ ↦ sum_sq_resDist_le_sq_sum G i
  have hsum_pos : 0 < ∑ i : V, (resDegree G i) ^ 2 := by
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    exact lt_of_lt_of_le (sq_pos_of_pos (resDegree_pos hG v₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (resDegree G i)) (Finset.mem_univ v₀))
  have hcs : (∑ i : V, (resDegree G i) ^ 2) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ i : V, (secondResDegree G i) ^ 2 := by
    rw [← sum_secondResDegree_eq_sum_sq_resDegree G]
    simpa using _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := secondResDegree G)
  have hsq_nonneg : 0 ≤ (∑ i : V, (secondResDegree G i) ^ 2) /
      (∑ i : V, (resDegree G i) ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_pos.le
  rw [resAlpha_def, Real.sq_sqrt hsq_nonneg]
  calc resSqSum G / (Fintype.card V : ℝ)
      ≤ (∑ i : V, (resDegree G i) ^ 2) / (Fintype.card V : ℝ) :=
        div_le_div_of_nonneg_right hS_le hn_pos.le
    _ ≤ (∑ i : V, (secondResDegree G i) ^ 2) / (∑ i : V, (resDegree G i) ^ 2) := by
        rw [div_le_div_iff₀ hn_pos hsum_pos]; linarith

private lemma resSpectralRadius_sq_le_resSqSum {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) :
    (resSpectralRadius G) ^ 2 ≤ resSqSum G := by
  rw [resSpectralRadius_eq_resEigenvalues_zero, resSqSum_def]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (resEigenvalues G k))
    (Finset.mem_univ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)))

private lemma decreasing_sqrt_bound {n S x y : ℝ} (hn : 2 ≤ n) (hS_le : S ≤ n * x ^ 2)
    (hx_nonneg : 0 ≤ x) (hxy : x ≤ y) (hy_le : y ^ 2 ≤ S) :
    y + Real.sqrt ((n - 1) * (S - y ^ 2)) ≤ x + Real.sqrt ((n - 1) * (S - x ^ 2)) ∧
      (y + Real.sqrt ((n - 1) * (S - y ^ 2)) = x + Real.sqrt ((n - 1) * (S - x ^ 2)) →
        x = y) := by
  have hx2_le_y2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx_nonneg hxy 2
  have hx_le_S : x ^ 2 ≤ S := hx2_le_y2.trans hy_le
  set a := Real.sqrt ((n - 1) * (S - x ^ 2))
  set b := Real.sqrt ((n - 1) * (S - y ^ 2))
  have ha_sq : a ^ 2 = (n - 1) * (S - x ^ 2) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (sub_nonneg.mpr hx_le_S))
  have hb_sq : b ^ 2 = (n - 1) * (S - y ^ 2) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (sub_nonneg.mpr hy_le))
  have ha_le : a ≤ (n - 1) * x := by
    have hsq : a ^ 2 ≤ ((n - 1) * x) ^ 2 := by rw [ha_sq]; nlinarith [hn]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (by linarith) hx_nonneg)).2
  have hb_le : b ≤ (n - 1) * y := by
    have hS_ley : S ≤ n * y ^ 2 := by nlinarith [hn, hS_le, hx_nonneg, hxy]
    have hsq : b ^ 2 ≤ ((n - 1) * y) ^ 2 := by rw [hb_sq]; nlinarith [hn, hS_ley]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (by linarith) (hx_nonneg.trans hxy))).2
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact ⟨le_rfl, fun _ ↦ rfl⟩
  · have ha_pos : 0 < a := Real.sqrt_pos.mpr
      (mul_pos (by linarith) (sub_pos.mpr (lt_of_lt_of_le
        (pow_lt_pow_left₀ hlt hx_nonneg (by norm_num)) hy_le)))
    have hab_pos : 0 < a + b := add_pos_of_pos_of_nonneg ha_pos (Real.sqrt_nonneg _)
    have hS_lt : S < n * y ^ 2 :=
      lt_of_le_of_lt hS_le (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hlt hx_nonneg (by norm_num)) (by linarith))
    have hb_lt : b < (n - 1) * y := by
      have hsq : b ^ 2 < ((n - 1) * y) ^ 2 := by rw [hb_sq]; nlinarith [hn, hS_lt]
      have habs := sq_lt_sq.mp hsq
      rw [abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (mul_nonneg (by linarith) (hx_nonneg.trans hxy))] at habs
      exact habs
    have hprod : (a + b) * (y - x) < (a - b) * (a + b) := by
      have h1 : a + b < (n - 1) * (x + y) := by linarith
      have h2 : (a + b) * (y - x) < (n - 1) * (x + y) * (y - x) :=
        mul_lt_mul_of_pos_right h1 (sub_pos.mpr hlt)
      have h3 : (n - 1) * (x + y) * (y - x) = (a - b) * (a + b) := by
        calc (n - 1) * (x + y) * (y - x)
            = (n - 1) * (S - x ^ 2) - (n - 1) * (S - y ^ 2) := by ring
          _ = a ^ 2 - b ^ 2 := by rw [ha_sq, hb_sq]
          _ = (a - b) * (a + b) := by ring
      linarith
    have hy_x : y - x < a - b := by
      nlinarith [hab_pos]
    exact ⟨by linarith, fun h ↦ absurd h (by linarith)⟩

private lemma resEnergy_sub_resSpectralRadius_erase {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    let k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    let s : Finset (Fin (Fintype.card V)) := Finset.univ.erase k0
    (s.card : ℝ) = (Fintype.card V : ℝ) - 1 ∧
      resEnergy G - resSpectralRadius G = ∑ k ∈ s, |resEigenvalues G k| ∧
      resSqSum G - (resSpectralRadius G) ^ 2 = ∑ k ∈ s, |resEigenvalues G k| ^ 2 ∧
      (resEnergy G - resSpectralRadius G) ^ 2 ≤
        ((Fintype.card V : ℝ) - 1) * (resSqSum G - (resSpectralRadius G) ^ 2) := by
  intro k0 s
  have hs_card : (s.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hE_sub : resEnergy G - resSpectralRadius G = ∑ k ∈ s, |resEigenvalues G k| := by
    rw [resEnergy_def, ← Finset.add_sum_erase Finset.univ (fun k ↦ |resEigenvalues G k|)
      (Finset.mem_univ k0), abs_of_pos (resEigenvalues_zero_pos hG),
      ← resSpectralRadius_eq_resEigenvalues_zero]
    ring
  have hS_sub : resSqSum G - (resSpectralRadius G) ^ 2 = ∑ k ∈ s, |resEigenvalues G k| ^ 2 := by
    rw [resSqSum_def, ← Finset.add_sum_erase Finset.univ (fun k ↦ (resEigenvalues G k) ^ 2)
      (Finset.mem_univ k0), ← resSpectralRadius_eq_resEigenvalues_zero]
    simp_rw [sq_abs]; ring
  have hcs : (resEnergy G - resSpectralRadius G) ^ 2 ≤
      ((Fintype.card V : ℝ) - 1) * (resSqSum G - (resSpectralRadius G) ^ 2) := by
    rw [hE_sub, hS_sub, ← hs_card]
    exact _root_.sq_sum_le_card_mul_sum_sq
  exact ⟨hs_card, hE_sub, hS_sub, hcs⟩

/-- **Theorem `4.2ineq` (`resreg.tex:501-508`, repaired inequality)**: for connected `G` on
`n ≥ 2` vertices, `E_R(G) ≤ α(G) + √((n - 1)(S(G) - α(G)^2))`. -/
theorem resEnergy_le_resAlpha_add_sqrt {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    resEnergy G ≤
      resAlpha G + Real.sqrt (((Fintype.card V : ℝ) - 1) * (resSqSum G - (resAlpha G) ^ 2)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn2_nat : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hn2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn2_nat
  obtain ⟨-, -, -, hcs⟩ := resEnergy_sub_resSpectralRadius_erase hG
  have hstep1 : resEnergy G ≤
      resSpectralRadius G + Real.sqrt ((n - 1) * (resSqSum G - (resSpectralRadius G) ^ 2)) := by
    linarith [Real.le_sqrt_of_sq_le hcs]
  have hS_le : resSqSum G ≤ n * (resAlpha G) ^ 2 := by
    rw [mul_comm]
    exact (div_le_iff₀ (by linarith)).mp (resSqSum_div_card_le_resAlpha_sq hG)
  have hstep2 := (decreasing_sqrt_bound hn2 hS_le (resAlpha_nonneg G)
    (resAlpha_le_resSpectralRadius hG) (resSpectralRadius_sq_le_resSqSum G)).1
  exact hstep1.trans hstep2

/-- **Theorem `4.2ineq` (`resreg.tex:501-508`, repaired equality)**:
`E_R(G) = α(G) + √((n - 1)(S(G) - α(G)^2))` iff `G = ⊤`. -/
theorem resEnergy_eq_resAlpha_add_sqrt_iff {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    resEnergy G =
        resAlpha G + Real.sqrt (((Fintype.card V : ℝ) - 1) * (resSqSum G - (resAlpha G) ^ 2)) ↔
      G = ⊤ := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn2_nat : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hn2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn2_nat
  constructor
  · intro heq
    set k0 : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    set s : Finset (Fin (Fintype.card V)) := Finset.univ.erase k0
    obtain ⟨hs_card, hE_sub, hS_sub, hcs⟩ := resEnergy_sub_resSpectralRadius_erase hG
    have hstep1 : resEnergy G ≤
        resSpectralRadius G + Real.sqrt ((n - 1) * (resSqSum G - (resSpectralRadius G) ^ 2)) := by
      linarith [Real.le_sqrt_of_sq_le hcs]
    have hS_le : resSqSum G ≤ n * (resAlpha G) ^ 2 := by
      rw [mul_comm]
      exact (div_le_iff₀ (by linarith)).mp (resSqSum_div_card_le_resAlpha_sq hG)
    have hdec := decreasing_sqrt_bound hn2 hS_le (resAlpha_nonneg G)
      (resAlpha_le_resSpectralRadius hG) (resSpectralRadius_sq_le_resSqSum G)
    have hstep1_eq : resEnergy G =
        resSpectralRadius G + Real.sqrt ((n - 1) * (resSqSum G - (resSpectralRadius G) ^ 2)) := by
      linarith [hdec.1]
    have hcs_eq : (∑ k ∈ s, |resEigenvalues G k|) ^ 2 =
        (s.card : ℝ) * ∑ k ∈ s, |resEigenvalues G k| ^ 2 := by
      rw [← hE_sub, ← hS_sub, hs_card]
      have hsub_eq : resEnergy G - resSpectralRadius G =
          Real.sqrt ((n - 1) * (resSqSum G - (resSpectralRadius G) ^ 2)) := by linarith
      rw [hsub_eq, Real.sq_sqrt (mul_nonneg (by linarith) (sub_nonneg.mpr
        (resSpectralRadius_sq_le_resSqSum G)))]
    let μ : ℝ := (∑ k ∈ s, |resEigenvalues G k|) / (s.card : ℝ)
    have hs_pos : (0 : ℝ) < s.card := by rw [hs_card]; linarith
    have hvar : ∑ k ∈ s, (|resEigenvalues G k| - μ) ^ 2 = 0 := by
      have hexp : ∑ k ∈ s, (|resEigenvalues G k| - μ) ^ 2 =
          (∑ k ∈ s, |resEigenvalues G k| ^ 2) - 2 * μ * (∑ k ∈ s, |resEigenvalues G k|) +
            (s.card : ℝ) * μ ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [hexp]; dsimp [μ]; field_simp [hs_pos.ne']; linarith [hcs_eq]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hvar
    have hconst : ∀ k : Fin (Fintype.card V), k ≠ k0 → resEigenvalues G k = -μ := fun k hk ↦ by
      have hk_mem : k ∈ s := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
      have hzero : |resEigenvalues G k| - μ = 0 := eq_zero_of_pow_eq_zero (hterm k hk_mem)
      have hneg : resEigenvalues G k < 0 := resEigenvalues_neg_of_ne_zero hG hk
      linarith [abs_of_neg hneg]
    have hsub : (resSpectrum G).toFinset ⊆ ({resEigenvalues G k0, -μ} : Finset ℝ) := by
      intro x hx
      rw [Multiset.mem_toFinset, resSpectrum_def, Multiset.mem_map] at hx
      obtain ⟨k, -, rfl⟩ := hx
      by_cases hk : k = k0
      · rw [hk]; exact Finset.mem_insert_self _ _
      · simp [hconst k hk]
    have hcard_le : (resSpectrum G).toFinset.card ≤ 2 :=
      (Finset.card_le_card hsub).trans Finset.card_le_two
    exact eq_top_of_card_resSpectrum_le_two hG hcard_le
  · rintro rfl
    have hn_ne : n ≠ 0 := by linarith
    have hreg := isResRegularOf_top (V := V)
    have hE : resEnergy (⊤ : SimpleGraph V) = 4 * (n - 1) / n := by
      rw [hreg.resEnergy_eq hG]; ring
    have hα : resAlpha (⊤ : SimpleGraph V) = 2 * (n - 1) / n := by
      have hT : ∀ i : V, secondResDegree (⊤ : SimpleGraph V) i = (2 * (n - 1) / n) ^ 2 :=
        fun i ↦ by
          have hp := (isPseudoResRegularOf_iff _ _).mp (hreg.isPseudoResRegularOf hG) i
          rw [avgResDegree_def, (isResRegularOf_iff _ _).mp hreg i] at hp
          have hpos : (0 : ℝ) < 2 * (n - 1) / n := div_pos (by linarith) (by linarith)
          rw [div_eq_iff hpos.ne'] at hp
          rw [sq, hp]
      rw [resAlpha_def]; simp_rw [hT, (isResRegularOf_iff _ _).mp hreg _]
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
      change Real.sqrt (n * ((2 * (n - 1) / n) ^ 2) ^ 2 / (n * (2 * (n - 1) / n) ^ 2)) =
        2 * (n - 1) / n
      rw [show n * ((2 * (n - 1) / n) ^ 2) ^ 2 / (n * (2 * (n - 1) / n) ^ 2) =
          (2 * (n - 1) / n) ^ 2 by field_simp [hn_ne, show n - 1 ≠ 0 by linarith],
        Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
    have hS : resSqSum (⊤ : SimpleGraph V) = 4 * (n - 1) / n := by
      rw [resSqSum_eq_sum_sq_resDist]
      have hrow : ∀ i : V, ∑ j : V, (resDist (⊤ : SimpleGraph V) i j) ^ 2 =
          (n - 1) * (2 / n) ^ 2 := fun i ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), resDist_self, sq, mul_zero,
          zero_add]
        have hc : ∑ j ∈ Finset.univ.erase i, (resDist (⊤ : SimpleGraph V) i j) ^ 2 =
            ∑ _j ∈ Finset.univ.erase i, (2 / n) ^ 2 :=
          Finset.sum_congr rfl fun j hj ↦ by rw [resDist_top_of_ne (Finset.ne_of_mem_erase hj).symm]
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change n * ((n - 1) * (2 / n) ^ 2) = 4 * (n - 1) / n
      field_simp [hn_ne]; ring
    have hsqrt_arg : (n - 1) * (resSqSum (⊤ : SimpleGraph V) - (resAlpha (⊤ : SimpleGraph V)) ^ 2) =
        (2 * (n - 1) / n) ^ 2 := by
      rw [hS, hα]; field_simp [hn_ne]; ring
    rw [hE, hsqrt_arg, hα, Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]
    ring

/-- **Theorem `4.2ineq` (`resreg.tex:504`, literal counterexample)**: `K_3` is complete
yet fails the literal `S(G) - α(G)` formula in (`4.2ineq`). -/
theorem ineq4_2_literal_counterexample :
    let G : SimpleGraph (Fin 3) := ⊤
    G = ⊤ ∧ resEnergy G ≠
      resAlpha G + Real.sqrt (((Fintype.card (Fin 3) : ℝ) - 1) * (resSqSum G - resAlpha G)) := by
  dsimp only
  refine ⟨rfl, ?_⟩
  have hE : resEnergy (⊤ : SimpleGraph (Fin 3)) = 8 / 3 := by
    rw [resEnergy_completeGraph (by omega)]; norm_num
  have hreg : IsResRegularOf (⊤ : SimpleGraph (Fin 3)) (4 / 3) := by
    have h := isResRegularOf_top (V := Fin 3)
    rwa [Fintype.card_fin, Nat.cast_ofNat,
      show (2 : ℝ) * ((3 : ℝ) - 1) / (3 : ℝ) = 4 / 3 by norm_num] at h
  have hG : (⊤ : SimpleGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hα : resAlpha (⊤ : SimpleGraph (Fin 3)) = 4 / 3 := by
    rw [(resAlpha_eq_resSpectralRadius_iff hG).mpr
      ((isResRegular_def _).mpr ⟨4 / 3, hreg⟩ |>.isPseudoResRegular hG),
      hreg.resSpectralRadius_eq]
  have hS : resSqSum (⊤ : SimpleGraph (Fin 3)) = 8 / 3 := by
    rw [resSqSum_eq_sum_sq_resDist]
    simp_rw [Fin.sum_univ_three, resDist_self]
    have h01 := resDist_top_of_ne (by decide : (0 : Fin 3) ≠ 1)
    have h02 := resDist_top_of_ne (by decide : (0 : Fin 3) ≠ 2)
    have h10 := resDist_top_of_ne (by decide : (1 : Fin 3) ≠ 0)
    have h12 := resDist_top_of_ne (by decide : (1 : Fin 3) ≠ 2)
    have h20 := resDist_top_of_ne (by decide : (2 : Fin 3) ≠ 0)
    have h21 := resDist_top_of_ne (by decide : (2 : Fin 3) ≠ 1)
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h01 h02 h10 h12 h20 h21
    rw [h01, h02, h10, h12, h20, h21]; norm_num
  rw [hE, hα, hS, Fintype.card_fin]
  intro heq
  have hsq : Real.sqrt (((3 : ℝ) - 1) * (8 / 3 - 4 / 3)) = 4 / 3 := by linarith
  have h2 := congrArg (· ^ 2) hsq
  rw [Real.sq_sqrt (by norm_num)] at h2
  norm_num at h2

/-- **Theorem `4.2ineq` (`resreg.tex:530`, proof-step counterexample)**: on `K_2`,
`∑ i, T_i^2 = 2 < 4 = S(K_2)^2`. -/
theorem ineq4_2_proof_step_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    G.Connected ∧
      ∑ i : Fin 2, (secondResDegree G i) ^ 2 = 2 ∧
      (resSqSum G) ^ 2 = 4 ∧
      ¬ ((resSqSum G) ^ 2 ≤ ∑ i : Fin 2, (secondResDegree G i) ^ 2) := by
  dsimp only
  have hG : (⊤ : SimpleGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have h01 := resDist_top_of_ne (by decide : (0 : Fin 2) ≠ 1)
  have h10 := resDist_top_of_ne (by decide : (1 : Fin 2) ≠ 0)
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h01 h10
  have hR : ∀ i : Fin 2, resDegree (⊤ : SimpleGraph (Fin 2)) i = 1 := fun i ↦ by
    fin_cases i <;> simp [resDegree_def, Fin.sum_univ_two, h01, h10]
  have hT : ∀ i : Fin 2, secondResDegree (⊤ : SimpleGraph (Fin 2)) i = 1 := fun i ↦ by
    fin_cases i <;> simp [secondResDegree_def, Fin.sum_univ_two, h01, h10, hR]
  have hsumT : ∑ i : Fin 2, (secondResDegree (⊤ : SimpleGraph (Fin 2)) i) ^ 2 = 2 := by
    simp [hT]
  have hS : resSqSum (⊤ : SimpleGraph (Fin 2)) = 2 := by
    rw [resSqSum_eq_sum_sq_resDist]
    simp [h01, h10]; norm_num
  refine ⟨hG, hsumT, by rw [hS]; norm_num, ?_⟩
  rw [hsumT, hS]; norm_num

end SecondDegreeAndAlpha

end Papers.arxiv_2405_18177

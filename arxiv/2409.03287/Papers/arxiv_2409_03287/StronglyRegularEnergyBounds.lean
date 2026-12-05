module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, B. R. Rakshith, Sayinath
   Udupa N. V., "On the $\mathcal{ABS}$ spectrum and energy of graphs", arXiv:2409.03287v1,
   https://arxiv.org/abs/2409.03287v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Papers.arxiv_2409_03287.Defs

import PaperLib.Combinatorics.SimpleGraph.DiamCritical
import Papers.arxiv_2409_03287.EigenvalueCharacterization
import Papers.arxiv_2409_03287.EnergyBounds
import Papers.arxiv_2409_03287.SpectralMatrixTools
import Papers.arxiv_2409_03287.SpectralRadiusBounds

/-!
# Strongly Regular Graph Upper Bound on $\mathcal{ABS}$ Energy

Formalization (under standard Lean axioms) of the strongly regular graph upper bound on
$\mathcal{ABS}$ energy and its sharp equality characterization (Theorem 4.2, Section 4) from
Shetty, Rakshith, and Sayinath Udupa, "On the $\mathcal{ABS}$ spectrum and energy of graphs"
(`arXiv:2409.03287`).

## Main declarations and source correspondence

- **Theorem 4.2 (Section 4)**: `absEnergy_le_srg_bound`, `absEnergy_eq_srg_bound_iff`.

## Formalization notes

See `README.md#formalization-notes` for Theorem 4.2: the non-complete strongly regular
equality case requires connectedness ($0 < \mu$) and $\lambda = \mu$ (so that $|r| = |s|$ for the
restricted adjacency eigenvalues $r > 0 > s$).
-/

@[expose] public section

open scoped Matrix Polynomial Finset

namespace Papers.arxiv_2409_03287

open scoped Papers.arxiv_2409_03287
open SimpleGraph Matrix

section EnergyStronglyRegularBounds

private lemma absEnergy_eq_zero_of_iso_pK2UnionqK1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p q : ℕ}
    (iso : G ≃g pK2UnionqK1 p q) :
    absEnergy G = 0 := by
  convert (Iso.absEnergy_eq iso).trans (absEnergy_pK2UnionqK1 p q)

private lemma two_mul_sub_harmonicIndex_le_two_mul_absIndex {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) ≤ 2 * absIndex G := by
  have hle : (G.edgeFinset.card : ℝ) - harmonicIndex G ≤ absIndex G := by
    rw [harmonicIndex_eq_sum_edgeFinset, absIndex_eq_sum_edgeFinset, sub_le_iff_le_add,
      ← Finset.sum_add_distrib]
    have hconst : (G.edgeFinset.card : ℝ) = ∑ _e ∈ G.edgeFinset, (1 : ℝ) := by
      simp [nsmul_eq_mul]
    rw [hconst]
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := (G.mem_edgeFinset.trans G.mem_edgeSet).mp he
      have hdu1 := one_le_degree_of_adj huv
      have hdv1 := one_le_degree_of_adj huv.symm
      have hdeg2 : (2 : ℝ) ≤ (G.degree u : ℝ) + (G.degree v : ℝ) := by
        exact_mod_cast (show 2 ≤ G.degree u + G.degree v by omega)
      simp only [Sym2.lift_mk]
      have hsq := absWeight_sq_eq_one_sub_harmonicWeight hdeg2
      have hw_nn := absWeight_nonneg (G.degree u : ℝ) (G.degree v : ℝ)
      have hw_le1 := absWeight_le_one (x := (G.degree u : ℝ)) (y := (G.degree v : ℝ)) (by linarith)
      have hsq_le : absWeight (G.degree u : ℝ) (G.degree v : ℝ) ^ 2 ≤
          absWeight (G.degree u : ℝ) (G.degree v : ℝ) := by
        rw [sq]; exact mul_le_of_le_one_left hw_nn hw_le1
      linarith
  linarith

private lemma srg_aux_function_anti {n M a b : ℝ} (hn2 : 2 ≤ n) (hM : 0 < M)
    (ha_lo : Real.sqrt (M / n) ≤ a) (hab : a ≤ b) (hb_hi : b ≤ Real.sqrt M) :
    b + Real.sqrt ((n - 1) * (M - b ^ 2)) ≤ a + Real.sqrt ((n - 1) * (M - a ^ 2)) ∧
      (a < b → b + Real.sqrt ((n - 1) * (M - b ^ 2)) < a + Real.sqrt ((n - 1) * (M - a ^ 2))) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨le_rfl, fun h ↦ absurd rfl h.ne⟩
  · have hn1_pos : 0 < n - 1 := by linarith
    have ha_nn : 0 ≤ a := (Real.sqrt_nonneg _).trans ha_lo
    have hb_nn : 0 ≤ b := ha_nn.trans hab
    have ha_sq_ge : M / n ≤ a ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha_lo 2
      rwa [Real.sq_sqrt (div_nonneg hM.le (by linarith))] at h
    have hM_le_na : M ≤ n * a ^ 2 := by
      have h := (div_le_iff₀ (by linarith : 0 < n)).mp ha_sq_ge
      linarith
    have hb_sq_le : b ^ 2 ≤ M := by
      have h := pow_le_pow_left₀ hb_nn hb_hi 2
      rwa [Real.sq_sqrt hM.le] at h
    have ha_lt_b_sq : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hlt ha_nn two_ne_zero
    have ha_sq_lt_M : a ^ 2 < M := ha_lt_b_sq.trans_le hb_sq_le
    set A : ℝ := Real.sqrt ((n - 1) * (M - a ^ 2))
    set B : ℝ := Real.sqrt ((n - 1) * (M - b ^ 2))
    have hA_pos : 0 < A := Real.sqrt_pos.mpr (mul_pos hn1_pos (by linarith))
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hAB_pos : 0 < A + B := by linarith
    have hA_sq : A ^ 2 = (n - 1) * (M - a ^ 2) := Real.sq_sqrt (mul_nonneg hn1_pos.le (by linarith))
    have hB_sq : B ^ 2 = (n - 1) * (M - b ^ 2) := Real.sq_sqrt (mul_nonneg hn1_pos.le (by linarith))
    have hA_le : A ≤ (n - 1) * a := by
      have hsq : A ^ 2 ≤ ((n - 1) * a) ^ 2 := by rw [hA_sq]; nlinarith
      nlinarith [mul_nonneg hn1_pos.le ha_nn]
    have hM_lt_nb : M < n * b ^ 2 := by nlinarith
    have hB_lt : B < (n - 1) * b := by
      have hsq : B ^ 2 < ((n - 1) * b) ^ 2 := by rw [hB_sq]; nlinarith
      nlinarith [mul_nonneg hn1_pos.le hb_nn]
    have hdiff_id : (A + B) * ((A - B) - (b - a)) =
        (b - a) * ((n - 1) * (a + b) - (A + B)) := by
      linear_combination hA_sq - hB_sq
    have hrhs_pos : 0 < (b - a) * ((n - 1) * (a + b) - (A + B)) :=
      mul_pos (by linarith) (by linarith)
    have hfac : 0 < (A - B) - (b - a) := pos_of_mul_pos_right (hdiff_id ▸ hrhs_pos) hAB_pos.le
    exact ⟨by linarith, fun _ ↦ by linarith⟩

private lemma absEnergy_le_eval_at_absSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    absEnergy G ≤
      absSpectralRadius G +
        Real.sqrt (((Fintype.card V : ℝ) - 1) *
          (2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) - absSpectralRadius G ^ 2)) := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let S : Finset (Fin (Fintype.card V)) := Finset.univ.erase i₀
  have hS_sq : ∑ i ∈ S, |absEigenvalues G i| ^ 2 =
      2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) - absSpectralRadius G ^ 2 := by
    simp_rw [sq_abs]
    have h := Finset.add_sum_erase Finset.univ (fun i ↦ absEigenvalues G i ^ 2) (Finset.mem_univ i₀)
    rw [← absSpectralRadius_eq_absEigenvalues_zero] at h
    linarith [sum_absEigenvalues_sq_eq G]
  have hE_split : absEnergy G =
      absSpectralRadius G + ∑ i ∈ S, |absEigenvalues G i| := by
    rw [absEnergy_eq_sum_absEigenvalues, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← absSpectralRadius_eq_absEigenvalues_zero, abs_of_nonneg (absSpectralRadius_nonneg G)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
    (fun i : Fin (Fintype.card V) ↦ |absEigenvalues G i|)
  have hS_card : (∑ _i ∈ S, (1 : ℝ) ^ 2) = (Fintype.card V : ℝ) - 1 := by
    simp [S, Finset.card_erase_of_mem (Finset.mem_univ i₀), Nat.cast_sub Fintype.card_pos]
  simp only [one_mul, hS_card, hS_sq] at hcs
  have hsqrt_le : ∑ i ∈ S, |absEigenvalues G i| ≤
      Real.sqrt (((Fintype.card V : ℝ) - 1) *
        (2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) - absSpectralRadius G ^ 2)) := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    exact Real.sqrt_le_sqrt hcs
  linarith

private lemma count_sum_finset {α ι : Type*} [DecidableEq α] (s : Finset ι)
    (m : ι → Multiset α) (x : α) :
    (∑ i ∈ s, m i).count x = ∑ i ∈ s, (m i).count x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Multiset.count_add, ih, Finset.sum_insert hi]

private lemma mem_roots_charpoly_smul_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    θ ∈ G.spectrumMultiset ↔ c * θ ∈ (c • G.adjMatrix ℝ).charpoly.roots := by
  have hmon : (c • G.adjMatrix ℝ).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [G.mem_spectrumMultiset_iff_exists_eigenvector,
    Polynomial.mem_roots hmon, Polynomial.IsRoot, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv_ne, hv_mem⟩
    refine ⟨v, hv_ne, ?_⟩
    ext x
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Pi.sub_apply, Matrix.mulVec_diagonal,
      Matrix.smul_mulVec, (G.mem_eigenspace_iff θ v).mp hv_mem, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    ring
  · rintro ⟨v, hv_ne, hv_zero⟩
    refine ⟨v, hv_ne, (G.mem_eigenspace_iff θ v).mpr ?_⟩
    have h1 : (c * θ) • v = (c • G.adjMatrix ℝ) *ᵥ v := by
      apply sub_eq_zero.mp
      ext x
      have hx := congrFun hv_zero x
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hx
    have h2 : c • (G.adjMatrix ℝ *ᵥ v) = c • (θ • v) := by
      rw [← Matrix.smul_mulVec, ← h1, smul_smul]
    exact smul_right_injective _ hc.ne' h2

private lemma absEnergy_srg_graph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k μ : ℕ}
    (hG : G.IsSRGWith (Fintype.card V) k μ μ) (hμ : 0 < μ) (hkn : k + 1 < Fintype.card V) :
    absEnergy G =
      2 * absIndex G / (Fintype.card V : ℝ) +
        Real.sqrt (((Fintype.card V : ℝ) - 1) *
          (2 * (G.edgeFinset.card : ℝ) - 2 * harmonicIndex G -
            4 * absIndex G ^ 2 / (Fintype.card V : ℝ) ^ 2)) := by
  have hk_pos : 0 < k := hG.k_pos hμ hkn
  have hμk : μ + 1 < k := hG.add_one_lt_k hμ hkn
  have hn3 : 3 ≤ Fintype.card V := by omega
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn3
    linarith
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  let c : ℝ := absWeight (k : ℝ) (k : ℝ)
  have hc_pos : 0 < c := absWeight_pos (by linarith)
  have hc_sq : c ^ 2 = ((k : ℝ) - 1) / (k : ℝ) := by
    dsimp only [c]
    rw [absWeight_self, Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
  have hreg : G.IsRegularOfDegree k := hG.regular
  have hedge : (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) / 2 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hreg _, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have hreal : ((Fintype.card V * k : ℕ) : ℝ) = ((2 * G.edgeFinset.card : ℕ) : ℝ) :=
      congrArg Nat.cast hsum
    push_cast at hreal
    linarith
  have hharm : harmonicIndex G = (Fintype.card V : ℝ) / 2 := by
    rw [harmonicIndex_eq_of_isRegularOfDegree G hreg, hedge, harmonicWeight_self]
    field_simp [show (k : ℝ) ≠ 0 by linarith]
  have habs_idx : absIndex G = (Fintype.card V : ℝ) * (k : ℝ) * c / 2 := by
    rw [absIndex_eq_of_isRegularOfDegree G hreg, hedge]
    dsimp [c]
    ring
  obtain ⟨hs_neg, hr_sq⟩ := isSRGWith_eq_params_eigenvalues hG hμ hkn
  let r : ℝ := srgEigPos k μ μ
  let s : ℝ := srgEigNeg k μ μ
  have hr_pos : 0 < r := by
    dsimp only [r]
    rw [srgEigPos_def, sub_self, zero_add]
    exact div_pos (Real.sqrt_pos.mpr (hG.srgDiscriminant_pos hμ hkn)) zero_lt_two
  have hthree := hG.hasThreeEigenvalues hμ hkn
  have hspec_eq : G.spectrumMultiset =
      Multiset.replicate 1 (k : ℝ) +
        Multiset.replicate (G.eigenvalueMultiplicity r) r +
        Multiset.replicate (G.eigenvalueMultiplicity s) s := by
    rw [G.spectrumMultiset_def, hthree.charpoly_eq]
    change ((Polynomial.X - Polynomial.C (k : ℝ)) *
        (Polynomial.X - Polynomial.C r) ^ G.eigenvalueMultiplicity r *
        (Polynomial.X - Polynomial.C s) ^ G.eigenvalueMultiplicity s).roots = _
    have h1 : Polynomial.X - Polynomial.C (k : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h2 : (Polynomial.X - Polynomial.C r) ^ G.eigenvalueMultiplicity r ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have h3 : (Polynomial.X - Polynomial.C s) ^ G.eigenvalueMultiplicity s ≠ 0 :=
      pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      Polynomial.roots_mul (mul_ne_zero h1 h2),
      Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton,
      Multiset.nsmul_singleton, ← Multiset.replicate_one]
  have hG_energy_mult : G.energy = (G.spectrumMultiset.map abs).sum := by
    rw [G.energy_def, G.spectrumMultiset_def, G.roots_charpoly_adjMatrix_real, Multiset.map_map,
      ← Finset.sum_eq_multiset_sum]
    rfl
  have hG_energy : G.energy = (k : ℝ) + ((Fintype.card V : ℝ) - 1) * r := by
    rw [hG_energy_mult, hspec_eq]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      nsmul_eq_mul, Nat.cast_one, one_mul]
    rw [abs_of_nonneg (by linarith), abs_of_pos hr_pos,
      show |s| = r by rw [show s = -r from hs_neg, abs_neg, abs_of_pos hr_pos]]
    have hmult := hG.sum_eigenvalueMultiplicity hμ hkn
    have hmult_real : (1 : ℝ) + (G.eigenvalueMultiplicity r : ℝ) +
        (G.eigenvalueMultiplicity s : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hmult
    have hmult_r : (G.eigenvalueMultiplicity r : ℝ) * r +
        (G.eigenvalueMultiplicity s : ℝ) * r = ((Fintype.card V : ℝ) - 1) * r := by
      rw [← add_mul, show (G.eigenvalueMultiplicity r : ℝ) + (G.eigenvalueMultiplicity s : ℝ) =
        (Fintype.card V : ℝ) - 1 by linarith]
    linarith
  have habs_energy : absEnergy G =
      (k : ℝ) * c + ((Fintype.card V : ℝ) - 1) * (c * r) := by
    rw [absEnergy_eq_of_isRegularOfDegree G hreg, hG_energy]
    dsimp [c]
    ring
  have hrhs_first : 2 * absIndex G / (Fintype.card V : ℝ) = (k : ℝ) * c := by
    rw [habs_idx]
    field_simp [hn_pos.ne']
  have hrhs_rad : ((Fintype.card V : ℝ) - 1) *
      (2 * (G.edgeFinset.card : ℝ) - 2 * harmonicIndex G -
        4 * absIndex G ^ 2 / (Fintype.card V : ℝ) ^ 2) =
      (((Fintype.card V : ℝ) - 1) * (c * r)) ^ 2 := by
    rw [hedge, hharm,
      show 4 * absIndex G ^ 2 / (Fintype.card V : ℝ) ^ 2 =
        (2 * absIndex G / (Fintype.card V : ℝ)) ^ 2 by ring,
      hrhs_first]
    have h_inner : 2 * ((Fintype.card V : ℝ) * (k : ℝ) / 2) - 2 * ((Fintype.card V : ℝ) / 2) -
        ((k : ℝ) * c) ^ 2 = (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) * c ^ 2 := by
      rw [mul_pow, hc_sq]
      field_simp [show (k : ℝ) ≠ 0 by linarith]
    rw [h_inner, mul_pow, mul_pow, show r ^ 2 =
      (k : ℝ) * ((Fintype.card V : ℝ) - (k : ℝ)) / ((Fintype.card V : ℝ) - 1) from hr_sq]
    field_simp [hn1_pos.ne']
  rw [habs_energy, hrhs_first, hrhs_rad,
    Real.sqrt_sq (mul_nonneg hn1_pos.le (mul_nonneg hc_pos.le hr_pos.le))]

/-- **Theorem 4.2 (upper bound)**: if $m = H(G)$ or $2(m - H(G)) \ge n$, then
$$\mathcal{E}_{\mathcal{ABS}}(G) \le \frac{2\mathcal{ABS}(G)}{n} +
  \sqrt{(n - 1)\left(2m - 2H(G) - \frac{4\mathcal{ABS}(G)^2}{n^2}\right)}.$$ -/
theorem absEnergy_le_srg_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcond : (G.edgeFinset.card : ℝ) = harmonicIndex G ∨
      (Fintype.card V : ℝ) ≤ 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G)) :
    absEnergy G ≤
      2 * absIndex G / (Fintype.card V : ℝ) +
        Real.sqrt (((Fintype.card V : ℝ) - 1) *
          (2 * (G.edgeFinset.card : ℝ) - 2 * harmonicIndex G -
            4 * absIndex G ^ 2 / (Fintype.card V : ℝ) ^ 2)) := by
  by_cases hmH : (G.edgeFinset.card : ℝ) = harmonicIndex G
  · have hsq0 : ∑ i : Fin (Fintype.card V), absEigenvalues G i ^ 2 = 0 := by
      rw [sum_absEigenvalues_sq_eq, hmH, sub_self, mul_zero]
    have hall0 : ∀ i : Fin (Fintype.card V), absEigenvalues G i = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        sq_nonneg _).mp hsq0 i (Finset.mem_univ i))
    obtain ⟨p, q, _, ⟨iso⟩⟩ := (all_absEigenvalues_eq_iff G).mp
      fun i j ↦ (hall0 i).trans (hall0 j).symm
    obtain ⟨habs0, _⟩ := absIndex_and_card_edges_of_iso_pK2UnionqK1 G iso
    rw [absEnergy_eq_zero_of_iso_pK2UnionqK1 G iso, habs0, hmH]
    simp
  · have hn_le_M : (Fintype.card V : ℝ) ≤ 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) :=
      hcond.resolve_left hmH
    have hn3 : 3 ≤ Fintype.card V := by
      by_contra hlt3
      exact hmH (card_edges_eq_harmonicIndex_of_card_le_two G (by omega))
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
    have hn2_real : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 2 ≤ Fintype.card V)
    set M : ℝ := 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G)
    have hM_pos : 0 < M := by linarith
    set a : ℝ := 2 * absIndex G / (Fintype.card V : ℝ)
    set ρ : ℝ := absSpectralRadius G
    have hρ_nn : 0 ≤ ρ := absSpectralRadius_nonneg G
    have ha_le_ρ : a ≤ ρ := two_mul_absIndex_div_card_le_absSpectralRadius G
    have hρ_le_sqrtM : ρ ≤ Real.sqrt M := by
      rw [← Real.sqrt_sq hρ_nn]
      refine Real.sqrt_le_sqrt ?_
      have h0 : absEigenvalues G ⟨0, Fintype.card_pos⟩ ^ 2 ≤
          ∑ i : Fin (Fintype.card V), absEigenvalues G i ^ 2 :=
        Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ _)
      rw [← absSpectralRadius_eq_absEigenvalues_zero, sum_absEigenvalues_sq_eq] at h0
      exact h0
    have hsqrt_le_a : Real.sqrt (M / (Fintype.card V : ℝ)) ≤ a := by
      have h1 : 1 ≤ M / (Fintype.card V : ℝ) := (one_le_div hn_pos).mpr hn_le_M
      have h2 : M / (Fintype.card V : ℝ) ≤ a := by
        dsimp [a, M]
        exact div_le_div_of_nonneg_right (two_mul_sub_harmonicIndex_le_two_mul_absIndex G) hn_pos.le
      rw [← Real.sqrt_sq ((zero_le_one.trans h1).trans h2)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hanti := (srg_aux_function_anti hn2_real hM_pos hsqrt_le_a ha_le_ρ hρ_le_sqrtM).1
    have hE_le := absEnergy_le_eval_at_absSpectralRadius G
    have hrhs_eq : a + Real.sqrt (((Fintype.card V : ℝ) - 1) * (M - a ^ 2)) =
        2 * absIndex G / (Fintype.card V : ℝ) +
          Real.sqrt (((Fintype.card V : ℝ) - 1) *
            (2 * (G.edgeFinset.card : ℝ) - 2 * harmonicIndex G -
              4 * absIndex G ^ 2 / (Fintype.card V : ℝ) ^ 2)) := by
      dsimp [a, M]; congr 2; ring
    linarith

/-- **Theorem 4.2 (equality characterization)**: under $m = H(G)$ or $2(m - H(G)) \ge n$, equality
in the upper bound holds if and only if $G \cong p K_2 \cup q K_1$ with $2p + q = |V|$,
$G \cong K_{|V|}$, or $G$ is a non-complete strongly regular graph with parameters
$(|V|, k, \mu, \mu)$ ($0 < \mu$ and $k + 1 < |V|$). -/
theorem absEnergy_eq_srg_bound_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcond : (G.edgeFinset.card : ℝ) = harmonicIndex G ∨
      (Fintype.card V : ℝ) ≤ 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G)) :
    absEnergy G =
        2 * absIndex G / (Fintype.card V : ℝ) +
          Real.sqrt (((Fintype.card V : ℝ) - 1) *
            (2 * (G.edgeFinset.card : ℝ) - 2 * harmonicIndex G -
              4 * absIndex G ^ 2 / (Fintype.card V : ℝ) ^ 2)) ↔
      (∃ p q : ℕ, 2 * p + q = Fintype.card V ∧ Nonempty (G ≃g pK2UnionqK1 p q)) ∨
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) ∨
        ∃ k μ : ℕ, 0 < μ ∧ k + 1 < Fintype.card V ∧ G.IsSRGWith (Fintype.card V) k μ μ := by
  classical
  constructor
  · intro heq
    by_cases hmH : (G.edgeFinset.card : ℝ) = harmonicIndex G
    · left
      have hsq0 : ∑ i : Fin (Fintype.card V), absEigenvalues G i ^ 2 = 0 := by
        rw [sum_absEigenvalues_sq_eq, hmH, sub_self, mul_zero]
      have hall0 : ∀ i : Fin (Fintype.card V), absEigenvalues G i = 0 := fun i ↦
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          sq_nonneg _).mp hsq0 i (Finset.mem_univ i))
      exact (all_absEigenvalues_eq_iff G).mp fun i j ↦ (hall0 i).trans (hall0 j).symm
    · have hn_le_M : (Fintype.card V : ℝ) ≤ 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) :=
        hcond.resolve_left hmH
      have hn3 : 3 ≤ Fintype.card V := by
        by_contra hlt3
        exact hmH (card_edges_eq_harmonicIndex_of_card_le_two G (by omega))
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
      have hn2_real : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 2 ≤ Fintype.card V)
      set M : ℝ := 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G)
      have hM_pos : 0 < M := by linarith
      set a : ℝ := 2 * absIndex G / (Fintype.card V : ℝ)
      set ρ : ℝ := absSpectralRadius G
      have hρ_nn : 0 ≤ ρ := absSpectralRadius_nonneg G
      have ha_le_ρ : a ≤ ρ := two_mul_absIndex_div_card_le_absSpectralRadius G
      have hρ_le_sqrtM : ρ ≤ Real.sqrt M := by
        rw [← Real.sqrt_sq hρ_nn]
        refine Real.sqrt_le_sqrt ?_
        have h0 : absEigenvalues G ⟨0, Fintype.card_pos⟩ ^ 2 ≤
            ∑ i : Fin (Fintype.card V), absEigenvalues G i ^ 2 :=
          Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ _)
        rw [← absSpectralRadius_eq_absEigenvalues_zero, sum_absEigenvalues_sq_eq] at h0
        exact h0
      have hsqrt_le_a : Real.sqrt (M / (Fintype.card V : ℝ)) ≤ a := by
        have h1 : 1 ≤ M / (Fintype.card V : ℝ) := (one_le_div hn_pos).mpr hn_le_M
        have h2 : M / (Fintype.card V : ℝ) ≤ a := by
          dsimp [a, M]
          exact div_le_div_of_nonneg_right
            (two_mul_sub_harmonicIndex_le_two_mul_absIndex G) hn_pos.le
        rw [← Real.sqrt_sq ((zero_le_one.trans h1).trans h2)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      obtain ⟨_, hanti_lt⟩ :=
        srg_aux_function_anti hn2_real hM_pos hsqrt_le_a ha_le_ρ hρ_le_sqrtM
      have hE_le := absEnergy_le_eval_at_absSpectralRadius G
      have hrhs_eq : a + Real.sqrt (((Fintype.card V : ℝ) - 1) * (M - a ^ 2)) =
          2 * absIndex G / (Fintype.card V : ℝ) +
            Real.sqrt (((Fintype.card V : ℝ) - 1) *
              (2 * (G.edgeFinset.card : ℝ) - 2 * harmonicIndex G -
                4 * absIndex G ^ 2 / (Fintype.card V : ℝ) ^ 2)) := by
        dsimp [a, M]; congr 2; ring
      have hρ_eq_a : ρ = a := le_antisymm
        (by by_contra hgt; push Not at hgt; have := hanti_lt hgt; linarith) ha_le_ρ
      have hE_eq_ρ : absEnergy G = ρ + Real.sqrt (((Fintype.card V : ℝ) - 1) * (M - ρ ^ 2)) := by
        linarith
      have hreg_or_pk2 := (two_mul_absIndex_div_card_eq_absSpectralRadius_iff G).mp hρ_eq_a
      have hreg : G.IsRegular := by
        rcases hreg_or_pk2 with hreg | ⟨_, _, _, ⟨iso⟩⟩
        · exact hreg
        · exact absurd (absIndex_and_card_edges_of_iso_pK2UnionqK1 G iso).2 hmH
      obtain ⟨d, hd⟩ := hreg
      have hd2 : 2 ≤ d := by
        by_contra hlt2
        have hreg1 : ∀ v : V, G.degree v ≤ 1 := fun v ↦ by rw [hd v]; omega
        have hcard_eq : (G.edgeFinset.card : ℝ) = harmonicIndex G := by
          rw [harmonicIndex_eq_sum_edgeFinset]
          have hterm : ∀ e ∈ G.edgeFinset,
              Sym2.lift ⟨fun u v ↦ harmonicWeight (G.degree u) (G.degree v),
                fun _ _ ↦ harmonicWeight_comm _ _⟩ e = 1 := fun e he ↦ by
            induction e using Sym2.ind with | _ u v =>
              have huv : G.Adj u v := (G.mem_edgeFinset.trans G.mem_edgeSet).mp he
              have := one_le_degree_of_adj huv; have := one_le_degree_of_adj huv.symm
              have := hreg1 u; have := hreg1 v
              change harmonicWeight (G.degree u) (G.degree v) = 1
              rw [(by omega : G.degree u = 1), (by omega : G.degree v = 1), harmonicWeight_def]
              norm_num
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact hmH hcard_eq
      let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
      let S : Finset (Fin (Fintype.card V)) := Finset.univ.erase i₀
      have hS_sq : ∑ i ∈ S, |absEigenvalues G i| ^ 2 = M - ρ ^ 2 := by
        simp_rw [sq_abs]
        have h := Finset.add_sum_erase Finset.univ (fun i ↦ absEigenvalues G i ^ 2)
          (Finset.mem_univ i₀)
        rw [← absSpectralRadius_eq_absEigenvalues_zero] at h
        linarith [sum_absEigenvalues_sq_eq G]
      have hE_split : absEnergy G = ρ + ∑ i ∈ S, |absEigenvalues G i| := by
        rw [absEnergy_eq_sum_absEigenvalues,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
          ← absSpectralRadius_eq_absEigenvalues_zero, abs_of_nonneg (absSpectralRadius_nonneg G)]
      have hS_card : S.card = Fintype.card V - 1 := by
        simp [S, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
      have hS_card_real : (S.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
        rw [hS_card, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      have hvar : (∑ i ∈ S, |absEigenvalues G i|) ^ 2 =
          (S.card : ℝ) * ∑ i ∈ S, |absEigenvalues G i| ^ 2 := by
        have h1 : ∑ i ∈ S, |absEigenvalues G i| =
            Real.sqrt (((Fintype.card V : ℝ) - 1) * (M - ρ ^ 2)) := by linarith
        have h := congrArg (· ^ 2) h1
        have hMρ_nn : 0 ≤ M - ρ ^ 2 := by
          rw [← hS_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [Real.sq_sqrt (mul_nonneg (by linarith) hMρ_nn), ← hS_card_real, ← hS_sq] at h
        exact h
      have htail := variance_sum_eq_zero_imp_eq S
        (fun i : Fin (Fintype.card V) ↦ |absEigenvalues G i|) (by omega) hvar
      set s_val : ℝ := |absEigenvalues G ⟨1, by omega⟩|
      have htail_abs : ∀ i : Fin (Fintype.card V), 0 < i.1 → |absEigenvalues G i| = s_val := by
        intro i hi
        have hiS : i ∈ S :=
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.ne_of_gt hi), Finset.mem_univ i⟩
        have h1S : (⟨1, by omega⟩ : Fin (Fintype.card V)) ∈ S :=
          Finset.mem_erase.mpr ⟨by simp [i₀], Finset.mem_univ _⟩
        exact (htail i hiS).trans (htail ⟨1, by omega⟩ h1S).symm
      have hρ_pos : 0 < ρ := by
        have h2 : 0 < Real.sqrt (M / (Fintype.card V : ℝ)) :=
          Real.sqrt_pos.mpr (div_pos hM_pos hn_pos)
        linarith
      have hs_lt_ρ : s_val < ρ := by
        by_contra hge; push Not at hge
        have hs_eq : s_val = ρ := le_antisymm
          (by simpa [s_val] using abs_absEigenvalues_le_absSpectralRadius G ⟨1, by omega⟩) hge
        have hall0 := all_absEigenvalues_eq_zero_of_forall_abs_eq G fun i ↦ by
          rcases Nat.eq_zero_or_pos i.1 with hz | hp
          · have : i = i₀ := Fin.ext hz
            rw [this, ← absSpectralRadius_eq_absEigenvalues_zero, abs_of_nonneg hρ_pos.le]
          · rw [htail_abs i hp, hs_eq]
        have h0 := hall0 i₀
        rw [← absSpectralRadius_eq_absEigenvalues_zero] at h0
        linarith
      have hsub3 : absEigenvalueFinset G ⊆ {ρ, s_val, -s_val} := by
        intro x hx
        obtain ⟨i, rfl⟩ := (mem_absEigenvalueFinset_iff_exists _).mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases Nat.eq_zero_or_pos i.1 with hz | hp
        · left; have : i = i₀ := Fin.ext hz
          rw [this, ← absSpectralRadius_eq_absEigenvalues_zero]
        · right; exact (abs_eq (abs_nonneg _)).mp (htail_abs i hp)
      have hcard_le3 : (absEigenvalueFinset G).card ≤ 3 :=
        (Finset.card_le_card hsub3).trans
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
      let c : ℝ := absWeight (d : ℝ) (d : ℝ)
      have hc_pos : 0 < c := absWeight_pos (by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
        linarith)
      have hρ_eq_cd : ρ = c * (d : ℝ) := by
        rw [hρ_eq_a]
        dsimp [a]
        rw [absIndex_eq_of_isRegularOfDegree G hd]
        have hsum := G.sum_degrees_eq_twice_card_edges
        simp only [hd _, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
        have hreal : ((Fintype.card V * d : ℕ) : ℝ) = ((2 * G.edgeFinset.card : ℕ) : ℝ) :=
          congrArg Nat.cast hsum
        push_cast at hreal
        have hedge_eq : (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) / 2 := by
          linarith
        rw [hedge_eq]
        dsimp [c]
        field_simp [hn_pos.ne']
      have hconn : G.Connected := by
        by_contra hnconn
        have hreach : ¬ ∀ u v : V, G.Reachable u v := fun hall ↦ hnconn ⟨hall⟩
        push Not at hreach
        obtain ⟨u, v, huv⟩ := hreach
        let c₁ : G.ConnectedComponent := G.connectedComponentMk u
        let c₂ : G.ConnectedComponent := G.connectedComponentMk v
        have hc12 : c₁ ≠ c₂ := fun h ↦ huv (SimpleGraph.ConnectedComponent.eq.mp h)
        have hc_rad : ∀ cmp : G.ConnectedComponent,
            ρ ∈ (absMatrix cmp.toSimpleGraph).charpoly.roots := fun cmp ↦ by
          have hcomp_ne : Nonempty cmp := ⟨⟨cmp.out, Quot.out_eq cmp⟩⟩
          have hmon : (absMatrix cmp.toSimpleGraph).charpoly ≠ 0 :=
            (Matrix.charpoly_monic _).ne_zero
          rw [Polynomial.mem_roots hmon, Polynomial.IsRoot, Matrix.eval_charpoly,
            ← Matrix.exists_mulVec_eq_zero_iff]
          refine ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 hcomp_ne.some), ?_⟩
          ext x
          have hmul : (absMatrix cmp.toSimpleGraph *ᵥ fun _ : cmp ↦ (1 : ℝ)) x = ρ := by
            rw [Matrix.mulVec, dotProduct, absMatrix_def]
            simp only [mul_one, weightedAdjMatrix_apply]
            have hrow_sum : ∑ y : cmp,
                (if cmp.toSimpleGraph.Adj x y then absWeight (d : ℝ) (d : ℝ) else 0) =
                (d : ℝ) * c := by
              have hdeg : cmp.toSimpleGraph.degree x = d := by
                rw [ConnectedComponent.degree_toSimpleGraph_eq, hd x.1]
              have hfilt : (∑ y : cmp,
                  if cmp.toSimpleGraph.Adj x y then absWeight (d : ℝ) (d : ℝ) else 0) =
                  ∑ _y ∈ cmp.toSimpleGraph.neighborFinset x, absWeight (d : ℝ) (d : ℝ) := by
                rw [cmp.toSimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
              rw [hfilt, Finset.sum_const, cmp.toSimpleGraph.card_neighborFinset_eq_degree,
                hdeg, nsmul_eq_mul]
            have hcongr : ∑ y : cmp,
                (if cmp.toSimpleGraph.Adj x y then
                  absWeight (cmp.toSimpleGraph.degree x) (cmp.toSimpleGraph.degree y) else 0) =
                ∑ y : cmp, (if cmp.toSimpleGraph.Adj x y then absWeight (d : ℝ) (d : ℝ) else 0) :=
              Finset.sum_congr rfl fun y _ ↦ by
                rw [ConnectedComponent.degree_toSimpleGraph_eq,
                  ConnectedComponent.degree_toSimpleGraph_eq, hd x.1, hd y.1]
            rw [hcongr, hrow_sum, hρ_eq_cd, mul_comm]
          simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal,
            Pi.sub_apply, mul_one, hmul, sub_self, Pi.zero_apply]
        have hcnt_ge2 : 2 ≤ (absMatrix G).charpoly.roots.count ρ := by
          rw [roots_charpoly_absMatrix_eq_sum_connectedComponents G, count_sum_finset]
          have h1 := Multiset.count_pos.mpr (hc_rad c₁)
          have h2 := Multiset.count_pos.mpr (hc_rad c₂)
          have hpair : (absMatrix c₁.toSimpleGraph).charpoly.roots.count ρ +
              (absMatrix c₂.toSimpleGraph).charpoly.roots.count ρ ≤
              ∑ cmp : G.ConnectedComponent,
                (absMatrix cmp.toSimpleGraph).charpoly.roots.count ρ := by
            calc
              (absMatrix c₁.toSimpleGraph).charpoly.roots.count ρ +
                  (absMatrix c₂.toSimpleGraph).charpoly.roots.count ρ
                = ∑ cmp ∈ ({c₁, c₂} : Finset G.ConnectedComponent),
                    (absMatrix cmp.toSimpleGraph).charpoly.roots.count ρ := by
                  rw [Finset.sum_pair hc12]
              _ ≤ ∑ cmp : G.ConnectedComponent,
                    (absMatrix cmp.toSimpleGraph).charpoly.roots.count ρ :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          omega
        have hcnt_eq1 : (absMatrix G).charpoly.roots.count ρ = 1 := by
          rw [roots_charpoly_absMatrix, Multiset.count_map]
          have hset_eq : Finset.univ.filter (fun j : Fin (Fintype.card V) ↦
              ρ = absEigenvalues G j) = {i₀} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            rcases Nat.eq_zero_or_pos j.1 with hz | hp
            · have hj : j = i₀ := Fin.ext hz
              subst hj
              exact ⟨fun _ ↦ rfl, fun _ ↦ absSpectralRadius_eq_absEigenvalues_zero G⟩
            · have hlt : absEigenvalues G j < ρ :=
                (le_abs_self _).trans_lt (by rw [htail_abs j hp]; exact hs_lt_ρ)
              exact ⟨fun h ↦ by linarith,
                fun h ↦ absurd (congrArg Fin.val h) (by dsimp [i₀]; omega)⟩
          rw [← Finset.filter_val, ← Finset.card_def, hset_eq, Finset.card_singleton]
        omega
      rcases eq_or_lt_of_le hcard_le3 with hcard3 | hlt3
      · right; right
        have hmat_eq : absMatrix G = c • G.adjMatrix ℝ :=
          absMatrix_eq_smul_adjMatrix_of_isRegularOfDegree G hd
        have hchar_scale : ∀ θ : ℝ,
            θ ∈ G.spectrumMultiset ↔ c * θ ∈ (absMatrix G).charpoly.roots := by
          intro θ
          rw [hmat_eq]
          exact mem_roots_charpoly_smul_iff G hc_pos θ
        have hfin_eq : absEigenvalueFinset G = G.spectrumMultiset.toFinset.image (c * ·) := by
          ext x
          simp only [mem_absEigenvalueFinset_iff, Finset.mem_image, Multiset.mem_toFinset]
          constructor
          · intro hx
            refine ⟨c⁻¹ * x, (hchar_scale (c⁻¹ * x)).mpr ?_, mul_inv_cancel_left₀ hc_pos.ne' x⟩
            rwa [mul_inv_cancel_left₀ hc_pos.ne']
          · rintro ⟨θ, hθ, rfl⟩
            exact (hchar_scale θ).mp hθ
        have hspec_card3 : G.spectrumMultiset.toFinset.card = 3 := by
          rw [hfin_eq, Finset.card_image_of_injective _ (mul_right_injective₀ hc_pos.ne')] at hcard3
          exact hcard3
        let S_fin : Finset ℝ := G.spectrumMultiset.toFinset
        have hS_card3 : S_fin.card = 3 := hspec_card3
        have hS_ne : S_fin.Nonempty := Finset.card_pos.mp (by omega)
        let θ₀ : ℝ := S_fin.max' hS_ne
        let θ₂ : ℝ := S_fin.min' hS_ne
        have hθ₀_mem : θ₀ ∈ S_fin := Finset.max'_mem S_fin hS_ne
        have hθ₂_mem : θ₂ ∈ S_fin := Finset.min'_mem S_fin hS_ne
        have hθ₂_lt_θ₀ : θ₂ < θ₀ := by
          refine lt_of_le_of_ne (Finset.min'_le S_fin θ₀ hθ₀_mem) fun heq ↦ ?_
          have hsub1 : S_fin ⊆ {θ₀} := fun x hx ↦ Finset.mem_singleton.mpr
            (le_antisymm (Finset.le_max' S_fin x hx) (heq ▸ Finset.min'_le S_fin x hx))
          have hle1 := Finset.card_le_card hsub1
          simp only [Finset.card_singleton] at hle1
          change S_fin.card ≤ 1 at hle1
          omega
        let S_mid : Finset ℝ := (S_fin.erase θ₀).erase θ₂
        have hmid_card : S_mid.card = 1 := by
          rw [Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨hθ₂_lt_θ₀.ne, hθ₂_mem⟩),
            Finset.card_erase_of_mem hθ₀_mem]
          omega
        obtain ⟨θ₁, hθ₁_eq⟩ := Finset.card_eq_one.mp hmid_card
        have hθ₁_mem_mid : θ₁ ∈ S_mid := hθ₁_eq ▸ Finset.mem_singleton_self θ₁
        have h1 := Finset.mem_erase.mp hθ₁_mem_mid
        have h2 := Finset.mem_erase.mp h1.2
        have hthree : G.HasThreeEigenvalues θ₀ θ₁ θ₂ :=
          ⟨hconn,
           lt_of_le_of_ne (Finset.min'_le S_fin θ₁ h2.2) h1.1.symm,
           lt_of_le_of_ne (Finset.le_max' S_fin θ₁ h2.2) h2.1,
           fun θ hθ ↦ by
             have hm : θ ∈ S_fin := Multiset.mem_toFinset.mpr hθ
             by_cases h0 : θ = θ₀
             · exact Or.inl h0
             · by_cases h2' : θ = θ₂
               · exact Or.inr (Or.inr h2')
               · have hmid_m : θ ∈ S_mid :=
                   Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h0, hm⟩⟩
                 rw [hθ₁_eq, Finset.mem_singleton] at hmid_m
                 exact Or.inr (Or.inl hmid_m),
           Multiset.mem_toFinset.mp hθ₀_mem,
           Multiset.mem_toFinset.mp h2.2,
           Multiset.mem_toFinset.mp hθ₂_mem⟩
        obtain ⟨hntop, k, ℓ, μ, hG⟩ :=
          (connected_regular_isSRG_iff_hasThreeEigenvalues hconn ⟨d, hd⟩).mpr
            ⟨θ₀, θ₁, θ₂, hthree⟩
        have hμ_pos : 0 < μ := by
          by_contra hμ0; push Not at hμ0
          have hμ_eq0 : μ = 0 := Nat.eq_zero_of_le_zero hμ0
          have hex_na : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
            by_contra hall_adj; push Not at hall_adj
            exact hntop (by ext u v; exact ⟨fun h ↦ h.ne, hall_adj u v⟩)
          obtain ⟨u₀, v₀, huv₀, hnuv₀⟩ := hex_na
          obtain ⟨w⟩ := hconn u₀ v₀
          have hwalk_adj : ∀ a b : V, G.Walk a b → G.Adj a b ∨ a = b := by
            intro a b q
            induction q with
            | nil => exact Or.inr rfl
            | @cons x y z hxy _ ih =>
              rcases ih with hyz | rfl
              · by_cases hxz : x = z
                · exact Or.inr hxz
                · by_cases hadj_xz : G.Adj x z
                  · exact Or.inl hadj_xz
                  · exfalso
                    have hcn := hG.of_not_adj hxz hadj_xz
                    rw [hμ_eq0, Fintype.card_eq_zero_iff] at hcn
                    exact hcn.false ⟨y, hxy, hyz.symm⟩
              · exact Or.inl hxy
          rcases hwalk_adj u₀ v₀ w with hadj | heq_uv
          · exact hnuv₀ hadj
          · exact huv₀ heq_uv
        have hkn : k + 1 < Fintype.card V := by
          have hex_na : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
            by_contra hall_adj; push Not at hall_adj
            exact hntop (by ext u v; exact ⟨fun h ↦ h.ne, hall_adj u v⟩)
          obtain ⟨u₀, v₀, huv₀, hnuv₀⟩ := hex_na
          have hsub : G.neighborFinset u₀ ⊆ (Finset.univ.erase u₀).erase v₀ := fun x hx ↦ by
            rw [Finset.mem_erase, Finset.mem_erase]
            rw [SimpleGraph.mem_neighborFinset] at hx
            exact ⟨fun hxv ↦ hnuv₀ (hxv ▸ hx), hx.ne', Finset.mem_univ x⟩
          have hcard_le := Finset.card_le_card hsub
          rw [G.card_neighborFinset_eq_degree, hG.regular u₀,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv₀.symm, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard_le
          omega
        have hdk : d = k := by
          obtain ⟨v₀⟩ := ‹Nonempty V›
          exact (hd v₀).symm.trans (hG.regular v₀)
        subst hdk
        have hthree_srg := hG.hasThreeEigenvalues hμ_pos hkn
        have hpos_mem : c * srgEigPos d ℓ μ ∈ absEigenvalueFinset G :=
          (mem_absEigenvalueFinset_iff _).mpr ((hchar_scale _).mp hthree_srg.mem_θ₁)
        have hneg_mem : c * srgEigNeg d ℓ μ ∈ absEigenvalueFinset G :=
          (mem_absEigenvalueFinset_iff _).mpr ((hchar_scale _).mp hthree_srg.mem_θ₂)
        have hpos_lt : c * srgEigPos d ℓ μ < ρ := by
          rw [hρ_eq_cd]
          exact mul_lt_mul_of_pos_left hthree_srg.lt_right hc_pos
        have hneg_lt : c * srgEigNeg d ℓ μ < ρ := by
          rw [hρ_eq_cd]
          exact mul_lt_mul_of_pos_left (hthree_srg.lt_left.trans hthree_srg.lt_right) hc_pos
        obtain ⟨ip, hip⟩ := (mem_absEigenvalueFinset_iff_exists G).mp hpos_mem
        obtain ⟨in_, hin⟩ := (mem_absEigenvalueFinset_iff_exists G).mp hneg_mem
        have hip_pos : 0 < ip.1 := Nat.pos_of_ne_zero fun hz ↦ by
          have : ip = i₀ := Fin.ext hz
          rw [this, ← absSpectralRadius_eq_absEigenvalues_zero] at hip
          linarith
        have hin_pos : 0 < in_.1 := Nat.pos_of_ne_zero fun hz ↦ by
          have : in_ = i₀ := Fin.ext hz
          rw [this, ← absSpectralRadius_eq_absEigenvalues_zero] at hin
          linarith
        have habs_p : |c * srgEigPos d ℓ μ| = s_val := hip ▸ htail_abs ip hip_pos
        have habs_n : |c * srgEigNeg d ℓ μ| = s_val := hin ▸ htail_abs in_ hin_pos
        rw [abs_mul, abs_of_pos hc_pos] at habs_p habs_n
        have habs_eq : |srgEigPos d ℓ μ| = |srgEigNeg d ℓ μ| :=
          mul_left_cancel₀ hc_pos.ne' (habs_p.trans habs_n.symm)
        rcases abs_eq_abs.mp habs_eq with heq_rs | hneg_rs
        · linarith [hthree_srg.lt_left]
        · have hsum_rs := srgEigPos_add_srgEigNeg d ℓ μ
          rw [hneg_rs, neg_add_cancel] at hsum_rs
          have hℓμ : ℓ = μ := Nat.cast_injective (by linarith : (ℓ : ℝ) = (μ : ℝ))
          subst hℓμ
          exact ⟨d, ℓ, hμ_pos, hkn, hG⟩
      · right; left
        have hcard2 : (absEigenvalueFinset G).card = 2 := by
          by_contra hne2
          have hle1 : (absEigenvalueFinset G).card ≤ 1 := by omega
          have hρ_mem : ρ ∈ absEigenvalueFinset G :=
            (mem_absEigenvalueFinset_iff_exists G).mpr
              ⟨i₀, (absSpectralRadius_eq_absEigenvalues_zero G).symm⟩
          have hsub1 : absEigenvalueFinset G = {ρ} := Finset.eq_singleton_iff_unique_mem.mpr
            ⟨hρ_mem, fun x hx ↦ (Finset.card_le_one.mp hle1) x hx ρ hρ_mem⟩
          have hall_eq : ∀ i : Fin (Fintype.card V), absEigenvalues G i = ρ := fun i ↦ by
            have hi := (mem_absEigenvalueFinset_iff_exists G).mpr ⟨i, rfl⟩
            rwa [hsub1, Finset.mem_singleton] at hi
          have hsum := sum_absEigenvalues_eq_zero G
          simp [hall_eq, nsmul_eq_mul] at hsum
          nlinarith
        exact (card_absEigenvalueFinset_eq_two_iff G hconn hn3).mp hcard2
  · rintro (⟨p, q, _, ⟨iso⟩⟩ | ⟨⟨iso⟩⟩ | ⟨k, μ, hμ, hkn, hG⟩)
    · obtain ⟨habs0, hmH⟩ := absIndex_and_card_edges_of_iso_pK2UnionqK1 G iso
      rw [absEnergy_eq_zero_of_iso_pK2UnionqK1 G iso, habs0, hmH]
      simp
    · rcases le_or_gt (Fintype.card V) 2 with hle2 | hn3
      · have hmH := card_edges_eq_harmonicIndex_of_card_le_two G hle2
        have hsq0 : ∑ i : Fin (Fintype.card V), absEigenvalues G i ^ 2 = 0 := by
          rw [sum_absEigenvalues_sq_eq, hmH, sub_self, mul_zero]
        have hall0 : ∀ i : Fin (Fintype.card V), absEigenvalues G i = 0 := fun i ↦
          sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            sq_nonneg _).mp hsq0 i (Finset.mem_univ i))
        obtain ⟨p, q, _, ⟨iso_pk⟩⟩ := (all_absEigenvalues_eq_iff G).mp
          fun i j ↦ (hall0 i).trans (hall0 j).symm
        obtain ⟨habs0, _⟩ := absIndex_and_card_edges_of_iso_pK2UnionqK1 G iso_pk
        rw [absEnergy_eq_zero_of_iso_pK2UnionqK1 G iso_pk, habs0, hmH]
        simp
      · rw [Iso.absEnergy_eq iso, absEnergy_top (by omega),
          Iso.absIndex_eq iso, absIndex_top (by omega),
          Iso.harmonicIndex_eq iso, harmonicIndex_top (by omega),
          show G.edgeFinset.card = (⊤ : SimpleGraph (Fin (Fintype.card V))).edgeFinset.card from
            (Set.toFinset_card G.edgeSet).trans
              ((Fintype.card_congr iso.mapEdgeSet).trans (Set.toFinset_card _).symm),
          card_edgeFinset_top]
        have hn3_real : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn3
        have hn_pos : (0 : ℝ) < Fintype.card V := by linarith
        have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
        set c : ℝ := Real.sqrt (((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1))
        have hc_sq : c ^ 2 = ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) :=
          Real.sq_sqrt (div_nonneg (by linarith) hn1_pos.le)
        have hfirst : 2 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 * c) /
            (Fintype.card V : ℝ) = ((Fintype.card V : ℝ) - 1) * c := by
          field_simp [hn_pos.ne']
        have hrad : ((Fintype.card V : ℝ) - 1) *
            (2 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) -
              2 * ((Fintype.card V : ℝ) / 2) -
              4 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 * c) ^ 2 /
                (Fintype.card V : ℝ) ^ 2) =
            (((Fintype.card V : ℝ) - 1) * c) ^ 2 := by
          have h_inner : 2 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) -
              2 * ((Fintype.card V : ℝ) / 2) -
              4 * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 * c) ^ 2 /
                (Fintype.card V : ℝ) ^ 2 = ((Fintype.card V : ℝ) - 1) * c ^ 2 := by
            rw [mul_pow, hc_sq]
            field_simp [hn_pos.ne', hn1_pos.ne']
            ring
          rw [h_inner]
          ring
        rw [hfirst, hrad, Real.sqrt_sq (mul_nonneg hn1_pos.le (Real.sqrt_nonneg _))]
        ring
    · exact absEnergy_srg_graph G hG hμ hkn

end EnergyStronglyRegularBounds

end Papers.arxiv_2409_03287

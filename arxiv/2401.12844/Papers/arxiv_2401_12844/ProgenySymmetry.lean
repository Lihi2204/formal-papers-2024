module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12844.Defs
public import Papers.arxiv_2401_12844.LagrangeFormula
public import Papers.arxiv_2401_12844.ProgenyClosedForm

import Papers.arxiv_2401_12844.BranchingSolution
import Papers.arxiv_2401_12844.GeneratingPDEConverse
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Coordinate Symmetry and Zero-Time Specialization of Branching Progeny

Auxiliary summability estimates, zero-time specialization of the closed-form total-progeny
expansion, coordinate-vanishing, and coordinate-symmetry of total progeny probabilities for the
multitype Poisson branching process associated with the multicomponent multiplicative Smoluchowski
system.

## Main declarations

* `Papers.«arxiv-2401.12844».summable_clusterSize_pow_mul_exp_neg`: exponential-decay summability of
  polynomial moments $\lvert \mathbf{n} \rvert^k e^{-\varepsilon \lvert \mathbf{n} \rvert}$ on
  $\mathbb{N}_0^m$.
* `Papers.«arxiv-2401.12844».coagProgenyClosedForm_zero_time`: evaluation of the closed-form
  progeny expression at $t = 0$ as the indicator of $\mathbf{e}_i$.
* `Papers.«arxiv-2401.12844».coagProgenyProb_eq_zero_of_coord_eq_zero`: vanishing of
  $\mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$ when $n_i = 0$.
* `Papers.«arxiv-2401.12844».coagProgenyProb_symm_coord`: coordinate symmetry identity
  $n_j p_i \mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n}) =
  n_i p_j \mathbb{P}_t(\mathbf{T}^{(j)} = \mathbf{n})$ for symmetric kernels $A$.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 3.4 (`\label{sec:proof_of_corollaries}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix Nat Topology

namespace Papers.arxiv_2401_12844

section ProgenySymmetry

private lemma summable_pi_fin_prod {m : ℕ} (f : Fin m → ℕ → ℝ) (hf_nn : ∀ i n, 0 ≤ f i n)
    (hf : ∀ i, Summable (f i)) :
    Summable (fun n : Fin m → ℕ ↦ ∏ i : Fin m, f i (n i)) := by
  induction m with
  | zero => exact (hasSum_unique _).summable
  | succ m ih =>
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    rw [← e.summable_iff]
    have hprod := (hf 0).mul_of_nonneg
      (ih (fun i ↦ f i.succ) (fun i ↦ hf_nn i.succ) (fun i ↦ hf i.succ))
      (hf_nn 0) (fun _ ↦ Finset.prod_nonneg fun i _ ↦ hf_nn i.succ _)
    refine hprod.congr fun ⟨k, n'⟩ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Fin.prod_univ_succ]
    rfl

/-- Polynomial-times-exponential weights
$\mathbf{n} \mapsto \lvert \mathbf{n} \rvert^k e^{-\varepsilon \lvert \mathbf{n} \rvert}$ are
summable over $\mathbb{N}_0^m$ for every $\varepsilon > 0$ and $k \in \mathbb{N}$. -/
theorem summable_clusterSize_pow_mul_exp_neg {m : ℕ} (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun n : Fin m → ℕ ↦
      (clusterSize n : ℝ) ^ k * Real.exp (-ε * (clusterSize n : ℝ))) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (hasSum_unique _).summable
  · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    have hcoord : ∀ j : Fin m, Summable (fun n : Fin m → ℕ ↦
        (n j : ℝ) ^ k * Real.exp (-ε * (clusterSize n : ℝ))) := by
      intro j
      let f : Fin m → ℕ → ℝ := fun l c ↦
        if l = j then (c : ℝ) ^ k * Real.exp (-ε * (c : ℝ)) else Real.exp (-ε * (c : ℝ))
      have hf_nn : ∀ l c, 0 ≤ f l c := fun l c ↦ by
        dsimp only [f]; split_ifs <;> positivity
      have hf_sum : ∀ l, Summable (f l) := fun l ↦ by
        dsimp only [f]
        split_ifs
        · exact Real.summable_pow_mul_exp_neg_nat_mul k hε
        · simpa using Real.summable_pow_mul_exp_neg_nat_mul 0 hε
      refine (summable_pi_fin_prod f hf_nn hf_sum).congr fun n ↦ ?_
      have hprod_exp : Real.exp (-ε * (n j : ℝ)) *
          (∏ l ∈ Finset.univ.erase j, Real.exp (-ε * (n l : ℝ))) =
          Real.exp (-ε * (clusterSize n : ℝ)) := by
        rw [Finset.mul_prod_erase Finset.univ (fun l ↦ Real.exp (-ε * (n l : ℝ)))
          (Finset.mem_univ j), ← Real.exp_sum, ← Finset.mul_sum, clusterSize_apply, Nat.cast_sum]
      calc
        ∏ l : Fin m, f l (n l)
          = f j (n j) * ∏ l ∈ Finset.univ.erase j, f l (n l) :=
              (Finset.mul_prod_erase Finset.univ (fun l ↦ f l (n l)) (Finset.mem_univ j)).symm
        _ = ((n j : ℝ) ^ k * Real.exp (-ε * (n j : ℝ))) *
              ∏ l ∈ Finset.univ.erase j, Real.exp (-ε * (n l : ℝ)) := by
              congr 1
              · simp [f]
              · refine Finset.prod_congr rfl fun l hl ↦ ?_
                simp [f, (Finset.mem_erase.mp hl).1]
        _ = (n j : ℝ) ^ k *
              (Real.exp (-ε * (n j : ℝ)) *
                ∏ l ∈ Finset.univ.erase j, Real.exp (-ε * (n l : ℝ))) := by ring
        _ = (n j : ℝ) ^ k * Real.exp (-ε * (clusterSize n : ℝ)) := by rw [hprod_exp]
    have hsum_all : Summable (fun n : Fin m → ℕ ↦
        (m : ℝ) ^ k * ∑ j : Fin m, (n j : ℝ) ^ k * Real.exp (-ε * (clusterSize n : ℝ))) :=
      (summable_sum fun j _ ↦ hcoord j).mul_left ((m : ℝ) ^ k)
    refine hsum_all.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ n Finset.univ_nonempty
    have hcs_le : (clusterSize n : ℝ) ≤ (m : ℝ) * (n j₀ : ℝ) := by
      rw [clusterSize_apply, Nat.cast_sum]
      calc
        ∑ j : Fin m, (n j : ℝ) ≤ ∑ _j : Fin m, (n j₀ : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ Nat.cast_le.mpr (hj₀ j (Finset.mem_univ j))
        _ = (m : ℝ) * (n j₀ : ℝ) := by simp
    have hpow_le : (clusterSize n : ℝ) ^ k ≤ (m : ℝ) ^ k * ∑ j : Fin m, (n j : ℝ) ^ k := by
      calc
        (clusterSize n : ℝ) ^ k ≤ ((m : ℝ) * (n j₀ : ℝ)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcs_le k
        _ = (m : ℝ) ^ k * (n j₀ : ℝ) ^ k := mul_pow _ _ _
        _ ≤ (m : ℝ) ^ k * ∑ j : Fin m, (n j : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j ↦ (n j : ℝ) ^ k)
              (fun j _ ↦ pow_nonneg (Nat.cast_nonneg _) k) (Finset.mem_univ j₀))
            (by positivity)
    calc
      (clusterSize n : ℝ) ^ k * Real.exp (-ε * (clusterSize n : ℝ))
        ≤ ((m : ℝ) ^ k * ∑ j : Fin m, (n j : ℝ) ^ k) *
            Real.exp (-ε * (clusterSize n : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = (m : ℝ) ^ k * ∑ j : Fin m, (n j : ℝ) ^ k * Real.exp (-ε * (clusterSize n : ℝ)) := by
          rw [mul_assoc, Finset.sum_mul]

private lemma coagJacSubsetCoeff_zero_time {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (I : Finset (Fin m)) :
    coagJacSubsetCoeff A p 0 I = if I = ∅ then 1 else 0 := by
  classical
  rw [coagJacSubsetCoeff_def]
  by_cases hI : I = ∅
  · subst hI
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simp
    · intro σ _ hσ
      refine ite_eq_right_iff.mpr fun hall ↦ ?_
      exfalso
      apply hσ
      exact Equiv.ext fun k ↦ by simpa using hall k (Finset.notMem_empty k)
    · intro hmem
      exact (hmem (Finset.mem_univ 1)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hI h).elim)]
    obtain ⟨k₀, hk₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    split_ifs
    · rw [Finset.prod_eq_zero hk₀ (by simp), mul_zero]
    · rfl

/-- At $t = 0$, the closed-form total-progeny expression reduces to the indicator of the unit
basis vector $\mathbf{e}_i$. -/
theorem coagProgenyClosedForm_zero_time {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (i : Fin m) (n : Fin m → ℕ) :
    coagProgenyClosedForm A p 0 i n = if n = Pi.single i 1 then 1 else 0 := by
  classical
  rw [coagProgenyClosedForm_def]
  have hzero : ∀ I : Finset (Fin m), I ≠ ∅ →
      (if ∀ l : Fin m, (if l = i then 1 else 0) + (if l ∈ I then 1 else 0) ≤ n l then
        coagJacSubsetCoeff A p 0 I * ∏ l : Fin m,
          let d := n l - ((if l = i then 1 else 0) + (if l ∈ I then 1 else 0))
          Real.exp (-(0 * coagColRate A p n l)) * (0 * coagColRate A p n l) ^ d / (d ! : ℝ)
      else 0) = 0 := by
    intro I hI
    split_ifs
    · rw [coagJacSubsetCoeff_zero_time, ite_eq_right_iff.mpr (fun h ↦ (hI h).elim), zero_mul]
    · rfl
  rw [Finset.sum_eq_single (∅ : Finset (Fin m)) (fun I _ hI ↦ hzero I hI)
    (fun h ↦ (h (Finset.mem_univ ∅)).elim)]
  rw [coagJacSubsetCoeff_zero_time]
  simp only [↓reduceIte, one_mul, Finset.notMem_empty, add_zero, zero_mul, neg_zero, exp_zero]
  by_cases hn : n = Pi.single i 1
  · subst hn
    have hcond : ∀ l : Fin m, (if l = i then 1 else 0) ≤ (Pi.single i 1 : Fin m → ℕ) l := by
      intro l
      by_cases hli : l = i
      · subst hli; simp
      · simp [hli]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hcond).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    refine Finset.prod_eq_one fun l _ ↦ ?_
    have hsub : (Pi.single i 1 : Fin m → ℕ) l - (if l = i then 1 else 0) = 0 := by
      by_cases hli : l = i
      · subst hli; simp
      · simp [hli]
    simp [hsub]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim)]
    split_ifs with hcond
    · have hex : ∃ l₀ : Fin m, (if l₀ = i then 1 else 0) < n l₀ := by
        by_contra! hall
        apply hn
        ext l
        have hle := hall l
        have hge := hcond l
        by_cases hli : l = i
        · subst hli; simp only [↓reduceIte] at hle hge; simp [le_antisymm hle hge]
        · simp only [hli, ↓reduceIte] at hle hge; simp [hli, Nat.eq_zero_of_le_zero hle]
      obtain ⟨l₀, hl₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ l₀) ?_
      have hd_pos : 0 < n l₀ - (if l₀ = i then 1 else 0) := Nat.sub_pos_of_lt hl₀
      rw [zero_pow hd_pos.ne', zero_div]
    · rfl

/-- Any multi-index missing the starting type $i$ ($n_i = 0$) has zero total progeny probability
$\mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n}) = 0$. -/
theorem coagProgenyProb_eq_zero_of_coord_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    {i : Fin m} {n : Fin m → ℕ} (hn : n i = 0) :
    coagProgenyProb A p t i n = 0 := by
  rw [coagProgenyProb_eq_closedForm ht hA hp, coagProgenyClosedForm_def]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  refine ite_eq_right_iff.mpr fun hcond ↦ ?_
  have hi := hcond i
  simp only [↓reduceIte, hn] at hi
  omega

/-- Coordinate symmetry identity for total progeny probabilities when $A$ is symmetric and
entrywise nonnegative, $p \ge 0$, and $t \in (0, T_c)$:
$$n_j p_i \mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n}) =
  n_i p_j \mathbb{P}_t(\mathbf{T}^{(j)} = \mathbf{n}).$$ -/
theorem coagProgenyProb_symm_coord {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (criticalGelationTime A p)) (i j : Fin m) (n : Fin m → ℕ) :
    (n j : ℝ) * p i * coagProgenyProb A p t i n =
      (n i : ℝ) * p j * coagProgenyProb A p t j n := by
  have hx_deriv : ∀ (a b : Fin m) (x : Fin m → ℝ), (∀ k : Fin m, 1 ≤ x k) →
      HasDerivAt (fun r : ℝ ↦ coagBranchingGF A p t (Function.update x b r) a)
        (-(∑' k : Fin m → ℕ, (k b : ℝ) * (p a * coagProgenyProb A p t a k) *
          Real.exp (-dotProduct x fun l ↦ (k l : ℝ)))) (x b) := by
    intro a b x hx
    let w : ℝ → (Fin m → ℕ) → ℝ := fun s k ↦ p a * coagProgenyProb A p s a k
    let U : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioi (1 / 2 : ℝ)
    have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
    have hxU : x ∈ U := fun k _ ↦ lt_of_lt_of_le (by norm_num) (hx k)
    let M : (Fin m → ℕ) → ℝ := fun k ↦
      (clusterSize k : ℝ) * p a * Real.exp (-(1 / 2 : ℝ) * (clusterSize k : ℝ))
    have hM : Summable M :=
      ((summable_clusterSize_pow_mul_exp_neg (m := m) 1 (by norm_num : (0 : ℝ) < 1 / 2)).mul_left
        (p a)).congr fun k ↦ by dsimp only [M]; ring
    have hexp_le : ∀ (y : Fin m → ℝ), y ∈ U → ∀ k : Fin m → ℕ,
        Real.exp (-dotProduct y fun l ↦ (k l : ℝ)) ≤
          Real.exp (-(1 / 2 : ℝ) * (clusterSize k : ℝ)) := by
      intro y hy k
      refine Real.exp_le_exp.mpr ?_
      rw [neg_mul, neg_le_neg_iff, dotProduct, clusterSize_apply, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hy l (Set.mem_univ l)).le (Nat.cast_nonneg _)
    have hbound : ∀ k, ∀ y ∈ U,
        (clusterSize k : ℝ) * |w t k| * Real.exp (-dotProduct y fun l ↦ (k l : ℝ)) ≤ M k := by
      intro k y hy
      have hw_le : |w t k| ≤ p a := by
        dsimp only [w]
        rw [abs_mul, abs_of_nonneg (hp_nn a),
          abs_of_nonneg (coagProgenyProb_nonneg A p t a k)]
        exact mul_le_of_le_one_right (hp_nn a) (coagProgenyProb_le_one A p t a k)
      calc
        (clusterSize k : ℝ) * |w t k| * Real.exp (-dotProduct y fun l ↦ (k l : ℝ))
          ≤ (clusterSize k : ℝ) * p a * Real.exp (-(1 / 2 : ℝ) * (clusterSize k : ℝ)) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hw_le (Nat.cast_nonneg _))
              (hexp_le y hy k) (Real.exp_pos _).le
              (mul_nonneg (Nat.cast_nonneg _) (hp_nn a))
        _ = M k := rfl
    have hsum : Summable (fun k : Fin m → ℕ ↦
        w t k * Real.exp (-dotProduct x fun l ↦ (k l : ℝ))) := by
      refine (summable_clusterSize_pow_mul_exp_neg (m := m) 0
        (by norm_num : (0 : ℝ) < 1 / 2) |>.mul_left (p a)).of_norm_bounded fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hw_le : |w t k| ≤ p a := by
        dsimp only [w]
        rw [abs_mul, abs_of_nonneg (hp_nn a),
          abs_of_nonneg (coagProgenyProb_nonneg A p t a k)]
        exact mul_le_of_le_one_right (hp_nn a) (coagProgenyProb_le_one A p t a k)
      calc
        |w t k| * Real.exp (-dotProduct x fun l ↦ (k l : ℝ))
          ≤ p a * Real.exp (-(1 / 2 : ℝ) * (clusterSize k : ℝ)) :=
            mul_le_mul hw_le (hexp_le x hxU k) (Real.exp_pos _).le (hp_nn a)
        _ = p a * ((clusterSize k : ℝ) ^ 0 * Real.exp (-(1 / 2 : ℝ) * (clusterSize k : ℝ))) := by
            simp
    have hf := hasFDerivAt_coagGF t hU hxU hM hbound hsum
    have hupd : HasDerivAt (fun r : ℝ ↦ Function.update x b r) (Pi.single b 1) (x b) := by
      have hf' : HasFDerivAt (fun r : ℝ ↦ Function.update x b r)
          (ContinuousLinearMap.pi fun b' ↦
            ContinuousLinearMap.toSpanSingleton ℝ ((Pi.single b (1 : ℝ) : Fin m → ℝ) b'))
          (x b) := by
        rw [hasFDerivAt_pi]
        intro b'
        by_cases hbb : b' = b
        · subst hbb
          simpa using (hasDerivAt_id' (x b')).hasFDerivAt
        · simpa [Function.update_of_ne hbb, Pi.single_eq_of_ne hbb] using
            (hasDerivAt_const (x b) (x b')).hasFDerivAt
      simpa using hf'.hasDerivAt
    have hcomp := hf.comp_hasDerivAt_of_eq (x b) hupd (Function.update_eq_self b x).symm
    have hgf_eq : ∀ y : Fin m → ℝ, coagGF w t y = coagBranchingGF A p t y a := by
      intro y
      rw [coagGF_apply, coagBranchingGF_apply, coagProgenyPGF_def, multitypeProgenyPGF_def,
        ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      have hexp : Real.exp (-dotProduct y fun l ↦ (k l : ℝ)) =
          ∏ l : Fin m, (Real.exp (-y l)) ^ (k l) := by
        rw [dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hexp]
      dsimp only [w]
      rw [coagProgenyProb_def]
      ring
    have hcomp_gf : HasDerivAt (fun r : ℝ ↦ coagBranchingGF A p t (Function.update x b r) a)
        ((∑ l : Fin m, (-coagGFVec w t x l) •
          (ContinuousLinearMap.proj (R := ℝ) l : (Fin m → ℝ) →L[ℝ] ℝ)) (Pi.single b 1))
        (x b) :=
      hcomp.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r ↦ (hgf_eq (Function.update x b r)).symm)
    refine hcomp_gf.congr_deriv ?_
    simp [Pi.single_apply, coagGFVec_apply, w]
  let diff : (Fin m → ℕ) → ℝ := fun k ↦
    (k j : ℝ) * p i * coagProgenyProb A p t i k - (k i : ℝ) * p j * coagProgenyProb A p t j k
  have hsum1 : Summable (fun k : Fin m → ℕ ↦
      |diff k| * Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun l ↦ (k l : ℝ))) := by
    have hexp_eq : ∀ k : Fin m → ℕ,
        Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun l ↦ (k l : ℝ)) =
          Real.exp (-1 * (clusterSize k : ℝ)) := by
      intro k
      congr 1
      simp [dotProduct, clusterSize_apply, Nat.cast_sum]
    refine ((summable_clusterSize_pow_mul_exp_neg (m := m) 1 zero_lt_one).mul_left
      (p i + p j)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hdiff_le : |diff k| ≤ (p i + p j) * (clusterSize k : ℝ) := by
      have hi_le : (k i : ℝ) ≤ (clusterSize k : ℝ) := by
        rw [clusterSize_apply, Nat.cast_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)
      have hj_le : (k j : ℝ) ≤ (clusterSize k : ℝ) := by
        rw [clusterSize_apply, Nat.cast_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)
      calc
        |diff k|
          ≤ |(k j : ℝ) * p i * coagProgenyProb A p t i k| +
              |(k i : ℝ) * p j * coagProgenyProb A p t j k| := abs_sub _ _
        _ = (k j : ℝ) * p i * coagProgenyProb A p t i k +
              (k i : ℝ) * p j * coagProgenyProb A p t j k := by
            rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp_nn i))
                (coagProgenyProb_nonneg A p t i k)),
              abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hp_nn j))
                (coagProgenyProb_nonneg A p t j k))]
        _ ≤ (clusterSize k : ℝ) * p i * 1 + (clusterSize k : ℝ) * p j * 1 :=
            add_le_add
              (mul_le_mul (mul_le_mul_of_nonneg_right hj_le (hp_nn i))
                (coagProgenyProb_le_one A p t i k) (coagProgenyProb_nonneg A p t i k)
                (mul_nonneg (Nat.cast_nonneg _) (hp_nn i)))
              (mul_le_mul (mul_le_mul_of_nonneg_right hi_le (hp_nn j))
                (coagProgenyProb_le_one A p t j k) (coagProgenyProb_nonneg A p t j k)
                (mul_nonneg (Nat.cast_nonneg _) (hp_nn j)))
        _ = (p i + p j) * (clusterSize k : ℝ) := by ring
    rw [hexp_eq]
    calc
      |diff k| * Real.exp (-1 * (clusterSize k : ℝ))
        ≤ ((p i + p j) * (clusterSize k : ℝ)) * Real.exp (-1 * (clusterSize k : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiff_le (Real.exp_pos _).le
      _ = (p i + p j) * ((clusterSize k : ℝ) ^ 1 * Real.exp (-1 * (clusterSize k : ℝ))) := by
          ring
  have hzero : ∀ x : Fin m → ℝ, (∀ l : Fin m, 1 ≤ x l) →
      (∑' k : Fin m → ℕ, diff k * Real.exp (-dotProduct x fun l ↦ (k l : ℝ))) = 0 := by
    intro x hx
    have hx_pos : ∀ l : Fin m, 0 < x l := fun l ↦ zero_lt_one.trans_le (hx l)
    obtain ⟨d, hd₁, hd₂⟩ :=
      hasDerivAt_coagBranchingGF_symm hA_symm hA_nn hp_nn ht (fun l ↦ (hx_pos l).le) i j
    have heq_d :
        (∑' k : Fin m → ℕ, (k j : ℝ) * (p i * coagProgenyProb A p t i k) *
          Real.exp (-dotProduct x fun l ↦ (k l : ℝ))) =
        (∑' k : Fin m → ℕ, (k i : ℝ) * (p j * coagProgenyProb A p t j k) *
          Real.exp (-dotProduct x fun l ↦ (k l : ℝ))) := by
      have h1 := (hx_deriv i j x hx).unique hd₁
      have h2 := (hx_deriv j i x hx).unique hd₂
      linarith
    have hsum_x : ∀ (a b : Fin m), Summable (fun k : Fin m → ℕ ↦
        (k b : ℝ) * (p a * coagProgenyProb A p t a k) *
          Real.exp (-dotProduct x fun l ↦ (k l : ℝ))) := by
      intro a b
      refine (summable_clusterSize_pow_mul_exp_neg (m := m) 1 zero_lt_one |>.mul_left
        (p a)).of_norm_bounded fun k ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast,
        abs_of_nonneg (mul_nonneg (hp_nn a) (coagProgenyProb_nonneg A p t a k)),
        abs_of_pos (Real.exp_pos _)]
      have hb_le : (k b : ℝ) ≤ (clusterSize k : ℝ) := by
        rw [clusterSize_apply, Nat.cast_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ b)
      have hexp_le : Real.exp (-dotProduct x fun l ↦ (k l : ℝ)) ≤
          Real.exp (-1 * (clusterSize k : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_mul, neg_le_neg_iff, dotProduct, clusterSize_apply, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hx l) (Nat.cast_nonneg _)
      have hpa_le : p a * coagProgenyProb A p t a k ≤ p a * 1 :=
        (mul_le_of_le_one_right (hp_nn a) (coagProgenyProb_le_one A p t a k)).trans_eq
          (mul_one (p a)).symm
      calc
        (k b : ℝ) * (p a * coagProgenyProb A p t a k) *
            Real.exp (-dotProduct x fun l ↦ (k l : ℝ))
          ≤ ((clusterSize k : ℝ) * (p a * 1)) * Real.exp (-1 * (clusterSize k : ℝ)) :=
            mul_le_mul
              (mul_le_mul hb_le hpa_le
                (mul_nonneg (hp_nn a) (coagProgenyProb_nonneg A p t a k)) (Nat.cast_nonneg _))
              hexp_le (Real.exp_pos _).le
              (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hp_nn a) zero_le_one))
        _ = p a * ((clusterSize k : ℝ) ^ 1 * Real.exp (-1 * (clusterSize k : ℝ))) := by ring
    have hsub := (hsum_x i j).tsum_sub (hsum_x j i)
    rw [heq_d, sub_self] at hsub
    refine Eq.trans ?_ hsub
    refine tsum_congr fun k ↦ ?_
    dsimp only [diff]
    ring
  exact sub_eq_zero.mp (eq_zero_of_tsum_exp_neg_dotProduct_eq_zero hsum1 hzero n)

end ProgenySymmetry

end Papers.arxiv_2401_12844

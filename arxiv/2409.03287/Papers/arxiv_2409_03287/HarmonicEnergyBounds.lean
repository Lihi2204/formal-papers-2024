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

public import Papers.arxiv_2409_03287.Defs

import Papers.arxiv_2409_03287.EigenvalueCharacterization
import Papers.arxiv_2409_03287.EnergyBounds
import Papers.arxiv_2409_03287.SpectralMatrixTools
import Papers.arxiv_2409_03287.SpectralRadiusBounds

/-!
# Harmonic-Index Bounds on $\mathcal{ABS}$ Energy (Theorem 4.1)

Formalization (under standard Lean axioms) of the lower and upper harmonic-index bounds on the
$\mathcal{ABS}$ energy $\mathcal{E}_{\mathcal{ABS}}(G)$ and their extremal graph characterizations
(Theorem 4.1(i)–(ii), Section 4) from Swathi Shetty, B. R. Rakshith, and Sayinath Udupa N.,
"On the $\mathcal{ABS}$ spectrum and energy of graphs" (`arXiv:2409.03287`).

## Main declarations and source correspondence

- **Theorem 4.1(i) (Section 4)**:
  `two_mul_sqrt_sub_harmonicIndex_le_absEnergy`,
  `absEnergy_eq_two_mul_sqrt_sub_harmonicIndex_iff`.
- **Theorem 4.1(ii) (Section 4)**:
  `absEnergy_le_sqrt_two_mul_card_mul_sub_harmonicIndex`,
  `absEnergy_eq_sqrt_two_mul_card_mul_sub_harmonicIndex_iff`.
-/

@[expose] public section

open scoped Matrix Polynomial Finset

namespace Papers.arxiv_2409_03287

open scoped Papers.arxiv_2409_03287
open SimpleGraph Matrix

private lemma count_sum_finset {α ι : Type*} [DecidableEq α] (s : Finset ι)
    (m : ι → Multiset α) (x : α) :
    (∑ i ∈ s, m i).count x = ∑ i ∈ s, (m i).count x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Multiset.count_add, ih, Finset.sum_insert hi]

private lemma sq_sum_eq_sum_sq_add_two_mul_sum_lt {n : ℕ} (s : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i ∈ s, f i) ^ 2 =
      (∑ i ∈ s, f i ^ 2) +
        2 * ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), f i * f j := by
  rw [sq, Finset.sum_mul_sum]
  have htri : ∑ i ∈ s, ∑ j ∈ s, f i * f j =
      (∑ i ∈ s, f i ^ 2) +
        (∑ i ∈ s, ∑ j ∈ s, (if i < j then f i * f j else 0)) +
        (∑ i ∈ s, ∑ j ∈ s, (if j < i then f i * f j else 0)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hdiag : f i ^ 2 = ∑ j ∈ s, if j = i then f i * f j else 0 := by
      rw [Finset.sum_ite_eq', ite_eq_left hi, sq]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.ne', hij.asymm]
    · simp
    · simp [hji, hji.ne, hji.asymm]
  have hswap : ∑ i ∈ s, ∑ j ∈ s, (if j < i then f i * f j else 0) =
      ∑ i ∈ s, ∑ j ∈ s, (if i < j then f i * f j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  rw [htri, hswap]
  simp_rw [← Finset.sum_filter]
  ring

/-- **Theorem 4.1(i) (lower bound)**: for any finite simple graph `G` (generalizing the
$n \ge 2$ hypothesis of Theorem 4.1), $2\sqrt{m - H(G)} \le \mathcal{E}_{\mathcal{ABS}}(G)$. -/
theorem two_mul_sqrt_sub_harmonicIndex_le_absEnergy
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * Real.sqrt ((G.edgeFinset.card : ℝ) - harmonicIndex G) ≤ absEnergy G := by
  have hdiff_nn : 0 ≤ (G.edgeFinset.card : ℝ) - harmonicIndex G :=
    sub_nonneg.mpr (harmonicIndex_le_card_edges G)
  have hsq_exp := sq_sum_eq_sum_sq_add_two_mul_sum_lt Finset.univ
    (fun i : Fin (Fintype.card V) ↦ |absEigenvalues G i|)
  simp_rw [sq_abs] at hsq_exp
  rw [← absEnergy_eq_sum_absEigenvalues, sum_absEigenvalues_sq_eq] at hsq_exp
  have htri : |∑ i : Fin (Fintype.card V),
      ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), absEigenvalues G i * absEigenvalues G j| ≤
      ∑ i : Fin (Fintype.card V),
        ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), |absEigenvalues G i| * |absEigenvalues G j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
  rw [sum_lt_absEigenvalues_mul_eq, abs_of_nonpos (by linarith), neg_sub] at htri
  have hsq_le : (2 * Real.sqrt ((G.edgeFinset.card : ℝ) - harmonicIndex G)) ^ 2 ≤
      absEnergy G ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hdiff_nn]
    linarith
  nlinarith [absEnergy_nonneg G, Real.sqrt_nonneg ((G.edgeFinset.card : ℝ) - harmonicIndex G)]

private lemma absEnergy_eq_two_mul_sqrt_iff_eigenvalues
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    absEnergy G = 2 * Real.sqrt ((G.edgeFinset.card : ℝ) - harmonicIndex G) ↔
      absEigenvalues G ⟨Fintype.card V - 1, by omega⟩ =
          -absEigenvalues G ⟨0, by omega⟩ ∧
        ∀ i : Fin (Fintype.card V), 0 < i.1 → i.1 < Fintype.card V - 1 →
          absEigenvalues G i = 0 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have hdiff_nn : 0 ≤ (G.edgeFinset.card : ℝ) - harmonicIndex G :=
    sub_nonneg.mpr (harmonicIndex_le_card_edges G)
  constructor
  · intro heq
    have hE_sq : absEnergy G ^ 2 = 4 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) := by
      have h := congrArg (· ^ 2) heq
      rw [mul_pow, Real.sq_sqrt hdiff_nn] at h
      linarith
    let P : Finset (Fin (Fintype.card V)) :=
      Finset.univ.filter fun i ↦ 0 ≤ absEigenvalues G i
    let N : Finset (Fin (Fintype.card V)) :=
      Finset.univ.filter fun i ↦ absEigenvalues G i < 0
    have hnotP : Finset.univ.filter (fun i ↦ ¬ 0 ≤ absEigenvalues G i) = N := by
      ext i; simp [N]
    have hsum_split : ∑ i ∈ P, absEigenvalues G i + ∑ i ∈ N, absEigenvalues G i = 0 := by
      rw [← hnotP,
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 ≤ absEigenvalues G i)]
      exact sum_absEigenvalues_eq_zero G
    have hE_split : absEnergy G =
        (∑ i ∈ P, absEigenvalues G i) - (∑ i ∈ N, absEigenvalues G i) := by
      rw [absEnergy_eq_sum_absEigenvalues,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 ≤ absEigenvalues G i), hnotP]
      have hP : ∑ i ∈ P, |absEigenvalues G i| = ∑ i ∈ P, absEigenvalues G i :=
        Finset.sum_congr rfl fun i hi ↦ abs_of_nonneg (Finset.mem_filter.mp hi).2
      have hN : ∑ i ∈ N, |absEigenvalues G i| = -(∑ i ∈ N, absEigenvalues G i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ abs_of_neg (Finset.mem_filter.mp hi).2
      rw [hP, hN, sub_eq_add_neg]
    have hsumP_eq : ∑ i ∈ P, absEigenvalues G i = absEnergy G / 2 := by linarith
    have hsumN_eq : ∑ i ∈ N, (-absEigenvalues G i) = absEnergy G / 2 := by
      rw [Finset.sum_neg_distrib]; linarith
    have hsq_split : ∑ i ∈ P, absEigenvalues G i ^ 2 + ∑ i ∈ N, (-absEigenvalues G i) ^ 2 =
        2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) := by
      simp_rw [neg_sq]
      rw [← hnotP,
        Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 ≤ absEigenvalues G i),
        sum_absEigenvalues_sq_eq]
    have hP_exp := sq_sum_eq_sum_sq_add_two_mul_sum_lt P (absEigenvalues G)
    have hN_exp := sq_sum_eq_sum_sq_add_two_mul_sum_lt N (fun i ↦ -absEigenvalues G i)
    have hP_cross_nn : 0 ≤ ∑ i ∈ P, ∑ j ∈ P.filter (fun j ↦ i < j),
        absEigenvalues G i * absEigenvalues G j :=
      Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
        mul_nonneg (Finset.mem_filter.mp hi).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hN_cross_nn : 0 ≤ ∑ i ∈ N, ∑ j ∈ N.filter (fun j ↦ i < j),
        (-absEigenvalues G i) * (-absEigenvalues G j) :=
      Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦
        mul_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le)
          (neg_nonneg.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.le)
    have hsq_half : (absEnergy G / 2) ^ 2 + (absEnergy G / 2) ^ 2 =
        2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) := by linear_combination hE_sq / 2
    rw [hsumP_eq] at hP_exp
    rw [hsumN_eq] at hN_exp
    have hP_cross0 : ∑ i ∈ P, ∑ j ∈ P.filter (fun j ↦ i < j),
        absEigenvalues G i * absEigenvalues G j = 0 := by linarith
    have hN_cross0 : ∑ i ∈ N, ∑ j ∈ N.filter (fun j ↦ i < j),
        (-absEigenvalues G i) * (-absEigenvalues G j) = 0 := by linarith
    have hi₀_mem : i₀ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
      (absSpectralRadius_eq_absEigenvalues_zero G).symm ▸ absSpectralRadius_nonneg G⟩
    have hle_zero : ∀ i : Fin (Fintype.card V), 0 < i.1 → absEigenvalues G i ≤ 0 := by
      intro i hi
      by_contra hpos; push Not at hpos
      have hi_mem : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos.le⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦
        Finset.sum_nonneg fun b hb ↦ mul_nonneg (Finset.mem_filter.mp ha).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2).mp hP_cross0 i₀ hi₀_mem
      have hterm2 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦
        mul_nonneg (Finset.mem_filter.mp hi₀_mem).2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2).mp hterm i
        (Finset.mem_filter.mpr ⟨hi_mem, hi⟩)
      have hle_i₀ : absEigenvalues G i ≤ absEigenvalues G i₀ :=
        absEigenvalues_antitone G (Fin.zero_le i)
      nlinarith
    have hge_zero : ∀ i : Fin (Fintype.card V),
        i.1 < Fintype.card V - 1 → 0 ≤ absEigenvalues G i := by
      intro i hi
      by_contra hneg; push Not at hneg
      have hi_mem : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hneg⟩
      have hlast_le : absEigenvalues G last ≤ absEigenvalues G i :=
        absEigenvalues_antitone G (Nat.le_sub_one_of_lt i.isLt)
      have hlast_mem : last ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ last, by linarith⟩
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a ha ↦
        Finset.sum_nonneg fun b hb ↦ mul_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp ha).2.le)
          (neg_nonneg.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.le)).mp
        hN_cross0 i hi_mem
      have hterm2 := (Finset.sum_eq_zero_iff_of_nonneg fun b hb ↦
        mul_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp hi_mem).2.le)
          (neg_nonneg.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2.le)).mp
        hterm last (Finset.mem_filter.mpr ⟨hlast_mem, hi⟩)
      nlinarith
    have hmid : ∀ i : Fin (Fintype.card V), 0 < i.1 → i.1 < Fintype.card V - 1 →
        absEigenvalues G i = 0 := fun i hi0 hil ↦
      le_antisymm (hle_zero i hi0) (hge_zero i hil)
    have hsum0 := sum_absEigenvalues_eq_zero G
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hsum0
    have hlast_in : last ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp [i₀, last] at this; omega,
        Finset.mem_univ last⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase i₀) _ hlast_in] at hsum0
    have hrest0 : ∑ i ∈ (Finset.univ.erase i₀).erase last, absEigenvalues G i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have h1 := Finset.mem_erase.mp hi
      have h2 := Finset.mem_erase.mp h1.2
      exact hmid i (Nat.pos_of_ne_zero fun hz ↦ h2.1 (Fin.ext hz))
        (lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) fun hl ↦ h1.1 (Fin.ext hl))
    rw [hrest0, add_zero] at hsum0
    exact ⟨by dsimp [i₀, last] at hsum0 ⊢; linarith, hmid⟩
  · rintro ⟨hlast, hmid⟩
    have hlast_in : last ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp [i₀, last] at this; omega,
        Finset.mem_univ last⟩
    have hE : absEnergy G = 2 * absSpectralRadius G := by
      rw [absEnergy_eq_sum_absEigenvalues,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hlast_in]
      have hrest0 : ∑ i ∈ (Finset.univ.erase i₀).erase last, |absEigenvalues G i| = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have h1 := Finset.mem_erase.mp hi
        have h2 := Finset.mem_erase.mp h1.2
        rw [hmid i (Nat.pos_of_ne_zero fun hz ↦ h2.1 (Fin.ext hz))
          (lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) fun hl ↦ h1.1 (Fin.ext hl)), abs_zero]
      rw [hrest0, add_zero]
      have hlast' : absEigenvalues G last = -absEigenvalues G i₀ := hlast
      rw [hlast', abs_neg, show absEigenvalues G i₀ = absSpectralRadius G from
        (absSpectralRadius_eq_absEigenvalues_zero G).symm,
        abs_of_nonneg (absSpectralRadius_nonneg G)]
      ring
    have hsq : 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) = 2 * absSpectralRadius G ^ 2 := by
      rw [← sum_absEigenvalues_sq_eq G,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase (Finset.univ.erase i₀) _ hlast_in]
      have hrest0 : ∑ i ∈ (Finset.univ.erase i₀).erase last, absEigenvalues G i ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have h1 := Finset.mem_erase.mp hi
        have h2 := Finset.mem_erase.mp h1.2
        rw [hmid i (Nat.pos_of_ne_zero fun hz ↦ h2.1 (Fin.ext hz))
          (lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) fun hl ↦ h1.1 (Fin.ext hl)), sq, mul_zero]
      rw [hrest0, add_zero]
      have hlast' : absEigenvalues G last = -absEigenvalues G i₀ := hlast
      rw [hlast', neg_sq, show absEigenvalues G i₀ = absSpectralRadius G from
        (absSpectralRadius_eq_absEigenvalues_zero G).symm]
      ring
    have hdiff_eq :
        (G.edgeFinset.card : ℝ) - harmonicIndex G = absSpectralRadius G ^ 2 := by linarith
    rw [hE, hdiff_eq, Real.sqrt_sq (absSpectralRadius_nonneg G)]

private def pK2UnionqK1IsoPBipartiteZero (n₁ n₂ q r : ℕ) :
    pK2UnionqK1 q r ≃g pBipartiteUnionqK2UnionrK1 0 n₁ n₂ q r where
  toFun := Sum.inr
  invFun
    | .inl ⟨i, _⟩ => Fin.elim0 i
    | .inr y => y
  left_inv _ := rfl
  right_inv
    | .inl ⟨i, _⟩ => Fin.elim0 i
    | .inr _ => rfl
  map_rel_iff' := by
    intro a b
    exact pBipartiteUnionqK2UnionrK1_adj_inr_inr 0 n₁ n₂ q r a b

private noncomputable def connectedCardTwoIsoTop {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hconn : H.Connected) (hcard : Fintype.card W = 2) :
    H ≃g (⊤ : SimpleGraph (Fin 2)) := by
  classical
  let e : W ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  have htop : H = ⊤ := by
    ext u v
    rw [top_adj]
    refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ ?_⟩
    obtain ⟨w⟩ := hconn u v
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ z _ huz hzw =>
      have hz_eq : z = v := by
        by_contra hzv
        have hcard3 : ({u, z, v} : Finset W).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hzv]
          · simp [huz.ne, huv]
        have hle := Finset.card_le_univ ({u, z, v} : Finset W)
        omega
      exact hz_eq ▸ huz
  subst htop
  exact ⟨e, fun {a b} ↦ by simp [e.injective.ne_iff]⟩

private noncomputable def connectedCardOneIsoBot {W : Type*} [Fintype W]
    (H : SimpleGraph W) (hcard : Fintype.card W = 1) :
    H ≃g (⊥ : SimpleGraph (Fin 1)) := by
  have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact ⟨Fintype.equivFinOfCardEq hcard, fun {a b} ↦ by rw [Subsingleton.elim a b]; simp⟩

private lemma assemblePBipartiteUnionqK2UnionrK1 {V : Type*} [Fintype V]
    (G : SimpleGraph V)
    {n₁ n₂ : ℕ} (c₀ : G.ConnectedComponent)
    [∀ c : G.ConnectedComponent, Fintype c]
    (iso₀ : c₀.toSimpleGraph ≃g completeBipartiteGraph (Fin n₁) (Fin n₂))
    (hother : ∀ c : G.ConnectedComponent, c ≠ c₀ → Fintype.card c = 1 ∨ Fintype.card c = 2) :
    ∃ q r : ℕ, 1 * (n₁ + n₂) + 2 * q + r = Fintype.card V ∧
      Nonempty (G ≃g pBipartiteUnionqK2UnionrK1 1 n₁ n₂ q r) := by
  classical
  let C₂ : Finset G.ConnectedComponent :=
    Finset.univ.filter fun c ↦ c ≠ c₀ ∧ Fintype.card c = 2
  let C₁ : Finset G.ConnectedComponent :=
    Finset.univ.filter fun c ↦ c ≠ c₀ ∧ Fintype.card c = 1
  let q := C₂.card
  let r := C₁.card
  let e₂ : C₂ ≃ Fin q := C₂.equivFin
  let e₁ : C₁ ≃ Fin r := C₁.equivFin
  have hmem_other : ∀ {c : G.ConnectedComponent} (hne : c ≠ c₀) (hnot2 : c ∉ C₂), c ∈ C₁ := by
    intro c hne hnot2
    rcases hother c hne with hc1 | hc2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne, hc1⟩
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne, hc2⟩) hnot2
  let iso₂ (c : C₂) : c.1.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)) :=
    connectedCardTwoIsoTop c.1.toSimpleGraph c.1.connected_toSimpleGraph
      (Finset.mem_filter.mp c.2).2.2
  let iso₁ (c : C₁) : c.1.toSimpleGraph ≃g (⊥ : SimpleGraph (Fin 1)) :=
    connectedCardOneIsoBot c.1.toSimpleGraph (Finset.mem_filter.mp c.2).2.2
  let toFun : (Σ c : G.ConnectedComponent, c) →
      (Σ _ : Fin 1, Fin n₁ ⊕ Fin n₂) ⊕ ((Σ _ : Fin q, Fin 2) ⊕ Fin r)
    | ⟨c, x⟩ =>
      if hc₀ : c = c₀ then
        .inl ⟨0, iso₀ (hc₀ ▸ x)⟩
      else if hc₂ : c ∈ C₂ then
        .inr (.inl ⟨e₂ ⟨c, hc₂⟩, iso₂ ⟨c, hc₂⟩ x⟩)
      else
        .inr (.inr (e₁ ⟨c, hmem_other hc₀ hc₂⟩))
  have hto_c₀ : ∀ x : c₀, toFun ⟨c₀, x⟩ = .inl ⟨0, iso₀ x⟩ := fun x ↦ by
    simp [toFun]
  have hto_C₂ : ∀ (c : G.ConnectedComponent) (hc₂ : c ∈ C₂) (x : c),
      toFun ⟨c, x⟩ = .inr (.inl ⟨e₂ ⟨c, hc₂⟩, iso₂ ⟨c, hc₂⟩ x⟩) := fun c hc₂ x ↦ by
    have hc₀ : c ≠ c₀ := (Finset.mem_filter.mp hc₂).2.1
    simp [toFun, hc₀, hc₂]
  have hto_C₁ : ∀ (c : G.ConnectedComponent) (hc₀ : c ≠ c₀) (hc₂ : c ∉ C₂) (x : c),
      toFun ⟨c, x⟩ = .inr (.inr (e₁ ⟨c, hmem_other hc₀ hc₂⟩)) := fun c hc₀ hc₂ x ↦ by
    simp [toFun, hc₀, hc₂]
  let invFun : (Σ _ : Fin 1, Fin n₁ ⊕ Fin n₂) ⊕ ((Σ _ : Fin q, Fin 2) ⊕ Fin r) →
      (Σ c : G.ConnectedComponent, c)
    | .inl ⟨_, y⟩ => ⟨c₀, iso₀.symm y⟩
    | .inr (.inl ⟨i, b⟩) => ⟨(e₂.symm i).1, (iso₂ (e₂.symm i)).symm b⟩
    | .inr (.inr j) => ⟨(e₁.symm j).1, (iso₁ (e₁.symm j)).symm 0⟩
  have hleft : ∀ p : Σ c : G.ConnectedComponent, c, invFun (toFun p) = p := by
    rintro ⟨c, x⟩
    by_cases hc₀ : c = c₀
    · subst hc₀; rw [hto_c₀]; simp [invFun]
    · by_cases hc₂ : c ∈ C₂
      · rw [hto_C₂ c hc₂]
        let mk₂ : C₂ → Fin 2 → Σ d : G.ConnectedComponent, d := fun k b ↦ ⟨k.1, (iso₂ k).symm b⟩
        change mk₂ (e₂.symm (e₂ ⟨c, hc₂⟩)) ((iso₂ ⟨c, hc₂⟩) x) = ⟨c, x⟩
        rw [e₂.symm_apply_apply]
        simp [mk₂]
      · rw [hto_C₁ c hc₀ hc₂]
        have hc₁ : c ∈ C₁ := hmem_other hc₀ hc₂
        have hsub : Subsingleton c :=
          Fintype.card_le_one_iff_subsingleton.mp (by have := (Finset.mem_filter.mp hc₁).2.2; omega)
        let mk₁ : C₁ → Σ d : G.ConnectedComponent, d := fun k ↦ ⟨k.1, (iso₁ k).symm 0⟩
        change mk₁ (e₁.symm (e₁ ⟨c, hc₁⟩)) = ⟨c, x⟩
        rw [e₁.symm_apply_apply]
        exact congrArg (Sigma.mk c) (hsub.elim _ x)
  have hright : ∀ z, toFun (invFun z) = z := by
    rintro (⟨i, y⟩ | ⟨i, b⟩ | j)
    · rw [Fin.eq_zero i]; dsimp only [invFun]; rw [hto_c₀]; simp
    · dsimp only [invFun]; rw [hto_C₂ _ (e₂.symm i).2]; simp
    · have hne : (e₁.symm j).1 ≠ c₀ := (Finset.mem_filter.mp (e₁.symm j).2).2.1
      have hnot2 : (e₁.symm j).1 ∉ C₂ := by
        intro h2
        have := (Finset.mem_filter.mp h2).2.2
        have := (Finset.mem_filter.mp (e₁.symm j).2).2.2
        omega
      dsimp only [invFun]; rw [hto_C₁ _ hne hnot2]; simp
  let equivSum : (Σ c : G.ConnectedComponent, c) ≃
      (Σ _ : Fin 1, Fin n₁ ⊕ Fin n₂) ⊕ ((Σ _ : Fin q, Fin 2) ⊕ Fin r) :=
    ⟨toFun, invFun, hleft, hright⟩
  let sigmaG := SimpleGraph.sigmaGraph fun c : G.ConnectedComponent ↦ c.toSimpleGraph
  have hfst_ne : ∀ {ca cb : G.ConnectedComponent} (xa : ca) (xb : cb),
      ca ≠ cb → ¬ sigmaG.Adj ⟨ca, xa⟩ ⟨cb, xb⟩ := fun {ca cb} xa xb hne ↦
    @sigmaGraph_adj_of_fst_ne _ _ (fun c : G.ConnectedComponent ↦ c.toSimpleGraph)
      ⟨ca, xa⟩ ⟨cb, xb⟩ hne
  have hadj_iff : ∀ a b : Σ c : G.ConnectedComponent, c,
      sigmaG.Adj a b ↔
        (pBipartiteUnionqK2UnionrK1 1 n₁ n₂ q r).Adj (equivSum a) (equivSum b) := by
    rintro ⟨ca, xa⟩ ⟨cb, xb⟩
    change sigmaG.Adj ⟨ca, xa⟩ ⟨cb, xb⟩ ↔
      (pBipartiteUnionqK2UnionrK1 1 n₁ n₂ q r).Adj (toFun ⟨ca, xa⟩) (toFun ⟨cb, xb⟩)
    by_cases hca₀ : ca = c₀ <;> by_cases hcb₀ : cb = c₀
    · subst hca₀ hcb₀
      rw [hto_c₀, hto_c₀]
      simp only [pBipartiteUnionqK2UnionrK1_adj_inl_inl, true_and, sigmaG, sigmaGraph_adj_mk_mk]
      exact iso₀.map_rel_iff.symm
    · subst hca₀
      by_cases hcb₂ : cb ∈ C₂
      · rw [hto_c₀, hto_C₂ cb hcb₂]; simp [hfst_ne xa xb (Ne.symm hcb₀)]
      · rw [hto_c₀, hto_C₁ cb hcb₀ hcb₂]; simp [hfst_ne xa xb (Ne.symm hcb₀)]
    · subst hcb₀
      by_cases hca₂ : ca ∈ C₂
      · rw [hto_C₂ ca hca₂, hto_c₀]; simp [hfst_ne xa xb hca₀]
      · rw [hto_C₁ ca hca₀ hca₂, hto_c₀]; simp [hfst_ne xa xb hca₀]
    · by_cases hca₂ : ca ∈ C₂ <;> by_cases hcb₂ : cb ∈ C₂
      · rw [hto_C₂ ca hca₂, hto_C₂ cb hcb₂]
        by_cases hcab : ca = cb
        · subst hcab
          simp only [pBipartiteUnionqK2UnionrK1_adj_inr_inr, pK2UnionqK1_adj_inl_inl,
            sigmaG, sigmaGraph_adj_mk_mk, true_and]
          exact (iso₂ ⟨ca, hca₂⟩).map_rel_iff.symm
        · have hne_e : e₂ ⟨ca, hca₂⟩ ≠ e₂ ⟨cb, hcb₂⟩ := fun h ↦
            hcab (congrArg Subtype.val (e₂.injective h))
          refine ⟨fun h ↦ absurd h (hfst_ne xa xb hcab), fun h ↦ ?_⟩
          simp only [pBipartiteUnionqK2UnionrK1_adj_inr_inr, pK2UnionqK1_adj_inl_inl] at h
          exact absurd h.1 hne_e
      · rw [hto_C₂ ca hca₂, hto_C₁ cb hcb₀ hcb₂]
        simp [hfst_ne xa xb (fun h ↦ hcb₂ (h ▸ hca₂))]
      · rw [hto_C₁ ca hca₀ hca₂, hto_C₂ cb hcb₂]
        simp [hfst_ne xa xb (fun h ↦ hca₂ (h.symm ▸ hcb₂))]
      · rw [hto_C₁ ca hca₀ hca₂, hto_C₁ cb hcb₀ hcb₂]
        by_cases hcab : ca = cb
        · subst hcab
          have hc₁ : ca ∈ C₁ := hmem_other hca₀ hca₂
          have hsub : Subsingleton ca := Fintype.card_le_one_iff_subsingleton.mp
            (by have := (Finset.mem_filter.mp hc₁).2.2; omega)
          rw [hsub.elim xa xb]
          simp [sigmaG]
        · simp [hfst_ne xa xb hcab]
  let isoSigma : sigmaG ≃g pBipartiteUnionqK2UnionrK1 1 n₁ n₂ q r :=
    ⟨equivSum, fun {a b} ↦ (hadj_iff a b).symm⟩
  let isoFull : G ≃g pBipartiteUnionqK2UnionrK1 1 n₁ n₂ q r :=
    G.connectedComponentSigmaIso.trans isoSigma
  have hcard := Fintype.card_congr isoFull.toEquiv
  simp only [Fintype.card_sum, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_comm _ 2] at hcard
  exact ⟨q, r, by omega, ⟨isoFull⟩⟩

private lemma absEnergy_eq_of_iso_pBipartiteUnionqK2UnionrK1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p n₁ n₂ q r : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (iso : G ≃g pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r) :
    absEnergy G = (p : ℝ) * (2 * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) *
      (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))))) := by
  convert (Iso.absEnergy_eq iso).trans (absEnergy_pBipartiteUnionqK2UnionrK1 hn₁ hn₂ p q r)

private lemma absEnergy_eq_zero_of_iso_pK2UnionqK1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p q : ℕ}
    (iso : G ≃g pK2UnionqK1 p q) :
    absEnergy G = 0 := by
  convert (Iso.absEnergy_eq iso).trans (absEnergy_pK2UnionqK1 p q)

/-- **Theorem 4.1(i) (equality characterization)**: for a finite simple graph `G` with at least `2`
vertices, $\mathcal{E}_{\mathcal{ABS}}(G) = 2\sqrt{m - H(G)}$ holds if and only if
$G \cong p K_{n_1, n_2} \cup q K_2 \cup r K_1$ with $n_1 + n_2 > 2$, $p \le 1$, and
$p(n_1 + n_2) + 2q + r = |V|$. -/
theorem absEnergy_eq_two_mul_sqrt_sub_harmonicIndex_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    absEnergy G = 2 * Real.sqrt ((G.edgeFinset.card : ℝ) - harmonicIndex G) ↔
      ∃ p n₁ n₂ q r : ℕ, 1 ≤ n₁ ∧ 1 ≤ n₂ ∧ 2 < n₁ + n₂ ∧ p ≤ 1 ∧
        p * (n₁ + n₂) + 2 * q + r = Fintype.card V ∧
        Nonempty (G ≃g pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  constructor
  · intro heq
    obtain ⟨hlast, hmid⟩ := (absEnergy_eq_two_mul_sqrt_iff_eigenvalues G hn).mp heq
    rcases eq_or_lt_of_le (absSpectralRadius_nonneg G) with hρ0 | hρ_pos
    · have hall0 : ∀ i : Fin (Fintype.card V), absEigenvalues G i = 0 := fun i ↦ by
        have := i.isLt
        rcases Nat.eq_zero_or_pos i.1 with hz | hp
        · have : i = i₀ := Fin.ext hz
          rw [this, ← absSpectralRadius_eq_absEigenvalues_zero, ← hρ0]
        · rcases lt_or_ge i.1 (Fintype.card V - 1) with hil | hge
          · exact hmid i hp hil
          · have : i = last := Fin.ext (by dsimp [last]; omega)
            rw [this, hlast, ← absSpectralRadius_eq_absEigenvalues_zero, ← hρ0, neg_zero]
      obtain ⟨q, r, hqr, ⟨iso⟩⟩ := (all_absEigenvalues_eq_iff G).mp
        fun i j ↦ (hall0 i).trans (hall0 j).symm
      exact ⟨0, 2, 1, q, r, by omega, by omega, by omega, by omega, by omega,
        ⟨iso.trans (pK2UnionqK1IsoPBipartiteZero 2 1 q r)⟩⟩
    · set R : ℝ := absSpectralRadius G
      have hη0_eq : absEigenvalues G i₀ = R := (absSpectralRadius_eq_absEigenvalues_zero G).symm
      have hlast_eq : absEigenvalues G last = -R := by rw [hlast, hη0_eq]
      have hlast_in : last ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨fun h ↦ by have := congrArg Fin.val h; simp [i₀, last] at this; omega,
          Finset.mem_univ last⟩
      have hroots_G : (absMatrix G).charpoly.roots =
          {R} + {-R} + Multiset.replicate (Fintype.card V - 2) 0 := by
        rw [roots_charpoly_absMatrix,
          ← Finset.insert_erase (Finset.mem_univ i₀),
          Finset.insert_val_of_notMem (Finset.notMem_erase _ _),
          ← Finset.insert_erase hlast_in,
          Finset.insert_val_of_notMem (Finset.notMem_erase _ _),
          Multiset.map_cons, Multiset.map_cons, hη0_eq, hlast_eq]
        have hrest_map : ((Finset.univ.erase i₀).erase last).val.map (absEigenvalues G) =
            Multiset.replicate (Fintype.card V - 2) 0 := by
          have hcard_rest : ((Finset.univ.erase i₀).erase last).val.card = Fintype.card V - 2 := by
            rw [Finset.card_val, Finset.card_erase_of_mem hlast_in,
              Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
            omega
          rw [Multiset.eq_replicate]
          refine ⟨by rw [Multiset.card_map, hcard_rest], fun x hx ↦ ?_⟩
          obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
          have h1 := Finset.mem_erase.mp (Finset.mem_val.mp hi)
          have h2 := Finset.mem_erase.mp h1.2
          exact hmid i (Nat.pos_of_ne_zero fun hz ↦ h2.1 (Fin.ext hz))
            (lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) fun hl ↦ h1.1 (Fin.ext hl))
        rw [hrest_map]
        repeat rw [← Multiset.singleton_add]
        rw [← add_assoc]
      have hsum_roots := roots_charpoly_absMatrix_eq_sum_connectedComponents G
      rw [hroots_G] at hsum_roots
      have hex_c₀ : ∃ c₀ : G.ConnectedComponent,
          R ∈ (absMatrix c₀.toSimpleGraph).charpoly.roots := by
        have hmem : R ∈ ∑ c : G.ConnectedComponent,
            (absMatrix c.toSimpleGraph).charpoly.roots := by
          rw [← hsum_roots]; simp
        exact (Multiset.mem_sum.mp hmem).imp fun _ h ↦ h.2
      obtain ⟨c₀, hc₀_mem⟩ := hex_c₀
      have hc₀_uniq : ∀ c : G.ConnectedComponent,
          R ∈ (absMatrix c.toSimpleGraph).charpoly.roots → c = c₀ := by
        intro c hc
        by_contra hne
        have hcnt_G :
            (({R} + {-R} + Multiset.replicate (Fintype.card V - 2) 0 : Multiset ℝ).count R) =
              1 := by
          simp only [Multiset.count_add, Multiset.count_singleton, (by linarith : R ≠ -R),
            ↓reduceIte, Multiset.count_replicate, (by linarith : (0 : ℝ) ≠ R), add_zero]
        rw [hsum_roots, count_sum_finset] at hcnt_G
        have h1 := Multiset.count_pos.mpr hc
        have h2 := Multiset.count_pos.mpr hc₀_mem
        have hpair : (absMatrix c₀.toSimpleGraph).charpoly.roots.count R +
            (absMatrix c.toSimpleGraph).charpoly.roots.count R ≤
            ∑ d : G.ConnectedComponent, (absMatrix d.toSimpleGraph).charpoly.roots.count R := by
          calc
            (absMatrix c₀.toSimpleGraph).charpoly.roots.count R +
                (absMatrix c.toSimpleGraph).charpoly.roots.count R
              = ∑ d ∈ ({c₀, c} : Finset G.ConnectedComponent),
                  (absMatrix d.toSimpleGraph).charpoly.roots.count R := by
                rw [Finset.sum_pair (Ne.symm hne)]
            _ ≤ ∑ d : G.ConnectedComponent,
                  (absMatrix d.toSimpleGraph).charpoly.roots.count R :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        omega
      have hc_le_G : ∀ c : G.ConnectedComponent,
          (absMatrix c.toSimpleGraph).charpoly.roots ≤
            {R} + {-R} + Multiset.replicate (Fintype.card V - 2) 0 := fun c ↦ by
        rw [hsum_roots, ← Finset.add_sum_erase Finset.univ
          (fun d : G.ConnectedComponent ↦ (absMatrix d.toSimpleGraph).charpoly.roots)
          (Finset.mem_univ c)]
        exact Multiset.le_iff_count.mpr fun x ↦ by rw [Multiset.count_add]; omega
      have hother : ∀ c : G.ConnectedComponent, c ≠ c₀ →
          Fintype.card c = 1 ∨ Fintype.card c = 2 := by
        intro c hne
        have hc_ne : Nonempty c := ⟨⟨c.out, Quot.out_eq c⟩⟩
        have hnotR : R ∉ (absMatrix c.toSimpleGraph).charpoly.roots := fun h ↦ hne (hc₀_uniq c h)
        have hsub_neg : ∀ x ∈ (absMatrix c.toSimpleGraph).charpoly.roots, x = -R ∨ x = 0 := by
          intro x hx
          have hx' := Multiset.mem_of_le (hc_le_G c) hx
          simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hx'
          rcases hx' with (rfl | rfl) | ⟨_, rfl⟩
          · exact absurd hx hnotR
          · exact Or.inl rfl
          · exact Or.inr rfl
        have hall0_c : ∀ j : Fin (Fintype.card c), absEigenvalues c.toSimpleGraph j = 0 := by
          by_contra hnot0; push Not at hnot0
          obtain ⟨j₀, hj₀⟩ := hnot0
          have hj₀_mem : absEigenvalues c.toSimpleGraph j₀ ∈
              (absMatrix c.toSimpleGraph).charpoly.roots := by
            rw [roots_charpoly_absMatrix]
            exact Multiset.mem_map.mpr ⟨j₀, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
          have hj₀_neg : absEigenvalues c.toSimpleGraph j₀ = -R :=
            (hsub_neg _ hj₀_mem).resolve_right hj₀
          have hsum_c := sum_absEigenvalues_eq_zero c.toSimpleGraph
          have hle_c : ∀ j : Fin (Fintype.card c),
              absEigenvalues c.toSimpleGraph j ≤ 0 := fun j ↦ by
            have hj_mem : absEigenvalues c.toSimpleGraph j ∈
                (absMatrix c.toSimpleGraph).charpoly.roots := by
              rw [roots_charpoly_absMatrix]
              exact Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
            rcases hsub_neg _ hj_mem with h | h <;> linarith
          have hterm_le : -absEigenvalues c.toSimpleGraph j₀ ≤
              ∑ j : Fin (Fintype.card c), -absEigenvalues c.toSimpleGraph j :=
            Finset.single_le_sum
              (f := fun j : Fin (Fintype.card c) ↦ -absEigenvalues c.toSimpleGraph j)
              (fun j _ ↦ by have := hle_c j; linarith) (Finset.mem_univ j₀)
          rw [Finset.sum_neg_distrib, hsum_c, neg_zero] at hterm_le
          linarith
        obtain ⟨pc, qc, hpqc, ⟨isoc⟩⟩ := (all_absEigenvalues_eq_iff c.toSimpleGraph).mp
          fun i j ↦ (hall0_c i).trans (hall0_c j).symm
        have hconn_c := c.connected_toSimpleGraph
        rw [Iso.connected_iff isoc] at hconn_c
        rcases Nat.eq_zero_or_pos pc with rfl | hpc
        · left
          have hq1 : qc = 1 := by
            by_contra hq_ne
            have hq2 : 2 ≤ qc := by
              have : 0 < qc := by have := Fintype.card_pos (α := c); omega
              omega
            obtain ⟨w⟩ := hconn_c (.inr ⟨0, by omega⟩) (.inr ⟨1, by omega⟩)
            cases w with
            | @cons _ v _ hadj _ =>
              rcases v with ⟨i, _⟩ | j
              · exact Fin.elim0 i
              · simp at hadj
          omega
        · right
          have hp1 : pc = 1 := by
            by_contra hp_ne
            have hp2 : 2 ≤ pc := by omega
            obtain ⟨w⟩ := hconn_c (.inl ⟨⟨0, by omega⟩, 0⟩) (.inl ⟨⟨1, by omega⟩, 0⟩)
            have hwalk : ∀ a b : (Σ _ : Fin pc, Fin 2) ⊕ Fin qc,
                (pK2UnionqK1 pc qc).Walk a b →
                (∃ y, a = .inl ⟨⟨0, by omega⟩, y⟩) → (∃ y, b = .inl ⟨⟨0, by omega⟩, y⟩) := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons u v z huv _ ih =>
                rintro ⟨y, rfl⟩
                apply ih
                rcases v with ⟨iv, yv⟩ | jv
                · simp only [pK2UnionqK1_adj_inl_inl] at huv
                  exact ⟨yv, by rw [← huv.1]⟩
                · simp at huv
            obtain ⟨y, hy⟩ := hwalk _ _ w ⟨0, rfl⟩
            simp at hy
          have hq0 : qc = 0 := by
            by_contra hq_ne
            have hq1 : 1 ≤ qc := Nat.pos_of_ne_zero hq_ne
            obtain ⟨w⟩ := hconn_c (.inl ⟨⟨0, hpc⟩, 0⟩) (.inr ⟨0, hq1⟩)
            have hwalk : ∀ a b : (Σ _ : Fin pc, Fin 2) ⊕ Fin qc,
                (pK2UnionqK1 pc qc).Walk a b → (∃ x, a = .inl x) → (∃ x, b = .inl x) := by
              intro a b q
              induction q with
              | nil => exact id
              | @cons u v z huv _ ih =>
                rintro ⟨x, rfl⟩
                apply ih
                rcases v with xv | jv
                · exact ⟨xv, rfl⟩
                · simp at huv
            obtain ⟨x, hx⟩ := hwalk _ _ w ⟨⟨⟨0, hpc⟩, 0⟩, rfl⟩
            simp at hx
          omega
      have hc₀_ne : Nonempty c₀ := ⟨⟨c₀.out, Quot.out_eq c₀⟩⟩
      have hc₀_gt2 : 2 < Fintype.card c₀ := by
        by_contra hle2
        have hcard_eq := card_edges_eq_harmonicIndex_of_card_le_two c₀.toSimpleGraph (by omega)
        have hsq0 := sum_absEigenvalues_sq_eq c₀.toSimpleGraph
        rw [hcard_eq, sub_self, mul_zero] at hsq0
        have hall0 : ∀ j : Fin (Fintype.card c₀), absEigenvalues c₀.toSimpleGraph j = 0 :=
          fun j ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
            sq_nonneg _).mp hsq0 j (Finset.mem_univ j))
        rw [roots_charpoly_absMatrix] at hc₀_mem
        obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hc₀_mem
        rw [hall0 j] at hj
        linarith
      have hnegR_mem : -R ∈ (absMatrix c₀.toSimpleGraph).charpoly.roots := by
        by_contra hnot_negR
        have hsum_c₀ : (absMatrix c₀.toSimpleGraph).charpoly.roots.sum = 0 := by
          rw [roots_charpoly_absMatrix]
          exact sum_absEigenvalues_eq_zero c₀.toSimpleGraph
        have hle_c₀ : ∀ x ∈ (absMatrix c₀.toSimpleGraph).charpoly.roots, 0 ≤ x := by
          intro x hx
          have hx' := Multiset.mem_of_le (hc_le_G c₀) hx
          simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hx'
          rcases hx' with (rfl | rfl) | ⟨_, rfl⟩
          · exact hρ_pos.le
          · exact absurd hx hnot_negR
          · exact le_rfl
        have hpos_sum : 0 < (absMatrix c₀.toSimpleGraph).charpoly.roots.sum := by
          rw [← Multiset.cons_erase hc₀_mem, Multiset.sum_cons]
          have herase_nn : 0 ≤ ((absMatrix c₀.toSimpleGraph).charpoly.roots.erase R).sum :=
            Multiset.sum_nonneg fun x hx ↦ hle_c₀ x (Multiset.mem_of_mem_erase hx)
          linarith
        linarith
      have hzero_mem : (0 : ℝ) ∈ (absMatrix c₀.toSimpleGraph).charpoly.roots := by
        by_contra hnot0
        have hsub_pair : (absMatrix c₀.toSimpleGraph).charpoly.roots ≤ {R} + {-R} := by
          rw [Multiset.le_iff_count]
          intro x
          have hcnt_le := (Multiset.le_iff_count.mp (hc_le_G c₀)) x
          by_cases hx0 : x = 0
          · subst hx0
            simp [Multiset.count_eq_zero.mpr hnot0]
          · simp only [Multiset.count_add, Multiset.count_replicate, Ne.symm hx0, ↓reduceIte,
              add_zero] at hcnt_le
            rw [Multiset.count_add]
            exact hcnt_le
        have hcard_le2 := Multiset.card_le_card hsub_pair
        rw [roots_charpoly_absMatrix, Multiset.card_map, Finset.card_val, Finset.card_univ,
          Fintype.card_fin] at hcard_le2
        simp at hcard_le2
        omega
      have hc₀_finset : absEigenvalueFinset c₀.toSimpleGraph = {R, -R, 0} := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rw [mem_absEigenvalueFinset_iff] at hx
          have hx' := Multiset.mem_of_le (hc_le_G c₀) hx
          simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate,
            Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
          rcases hx' with (rfl | rfl) | ⟨_, rfl⟩ <;> simp
        · have hsub3 : ({R, -R, 0} : Finset ℝ) ⊆ absEigenvalueFinset c₀.toSimpleGraph := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rw [mem_absEigenvalueFinset_iff]
            rcases hx with rfl | rfl | rfl <;> assumption
          have hcard3 : ({R, -R, 0} : Finset ℝ).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [(by linarith : -R ≠ 0)]
            · simp [(by linarith : R ≠ -R), hρ_pos.ne']
          exact hcard3 ▸ Finset.card_le_card hsub3
      have hc₀_card3 : (absEigenvalueFinset c₀.toSimpleGraph).card = 3 := by
        rw [hc₀_finset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp [(by linarith : -R ≠ 0)]
        · simp [(by linarith : R ≠ -R), hρ_pos.ne']
      have hc₀_bip : c₀.toSimpleGraph.IsBipartite := by
        rw [isBipartite_iff_roots_charpoly_symm_of_pos c₀.toSimpleGraph (absMatrix c₀.toSimpleGraph)
          (isSymm_absMatrix _) (fun u v ↦ by
            simp only [absMatrix_apply]; split_ifs <;> [exact absWeight_nonneg _ _; exact le_rfl])
          (fun u v ↦ by
            simp only [absMatrix_apply]
            constructor
            · intro hp; split_ifs at hp with huv
              · exact huv
              · linarith
            · intro huv; simp only [huv, ↓reduceIte]
              exact absWeight_pos (by
                have h1 := one_le_degree_of_adj huv
                have h2 := one_le_degree_of_adj huv.symm
                by_contra hle2; push Not at hle2
                have hle2_nat : c₀.toSimpleGraph.degree u + c₀.toSimpleGraph.degree v ≤ 2 := by
                  exact_mod_cast hle2
                have huniq : ∀ {a b d : c₀}, c₀.toSimpleGraph.Adj a b →
                    c₀.toSimpleGraph.degree a = 1 → c₀.toSimpleGraph.Adj a d → d = b :=
                  fun {a b d} hab hda had ↦ by
                    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
                      (c₀.toSimpleGraph.card_neighborFinset_eq_degree a ▸ hda)
                    exact (Finset.mem_singleton.mp
                      (hz ▸ (c₀.toSimpleGraph.mem_neighborFinset a d).mpr had)).trans
                      (Finset.mem_singleton.mp
                        (hz ▸ (c₀.toSimpleGraph.mem_neighborFinset a b).mpr hab)).symm
                have hwalk : ∀ x y : c₀, c₀.toSimpleGraph.Walk x y →
                    (x = u ∨ x = v) → (y = u ∨ y = v) := fun x y q ↦ by
                  induction q with
                  | nil => exact id
                  | @cons a b d hab _ ih =>
                    intro ha; apply ih
                    rcases ha with rfl | rfl
                    · exact Or.inr (huniq huv (by omega) hab)
                    · exact Or.inl (huniq huv.symm (by omega) hab)
                have hsub : (Finset.univ : Finset c₀) ⊆ {u, v} := fun z _ ↦ by
                  obtain ⟨w⟩ := c₀.connected_toSimpleGraph u z
                  simp only [Finset.mem_insert, Finset.mem_singleton]
                  exact hwalk u z w (Or.inl rfl)
                have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
                simp only [Finset.card_univ] at hle
                omega))]
        rw [Multiset.ext]
        intro x
        have hcnt_neg_x :
            Multiset.count x (Multiset.map Neg.neg (absMatrix c₀.toSimpleGraph).charpoly.roots) =
              Multiset.count (-x) (absMatrix c₀.toSimpleGraph).charpoly.roots := by
          have hc := Multiset.count_map_eq_count' Neg.neg
            (absMatrix c₀.toSimpleGraph).charpoly.roots neg_injective (-x)
          simpa only [neg_neg] using hc
        rw [hcnt_neg_x]
        have hcnt_R : (absMatrix c₀.toSimpleGraph).charpoly.roots.count R = 1 := by
          apply le_antisymm
          · have h := (Multiset.le_iff_count.mp (hc_le_G c₀)) R
            simp only [Multiset.count_add, Multiset.count_singleton, (by linarith : R ≠ -R),
              ↓reduceIte, Multiset.count_replicate, (by linarith : (0 : ℝ) ≠ R), add_zero] at h
            exact h
          · exact Multiset.count_pos.mpr hc₀_mem
        have hcnt_negR : (absMatrix c₀.toSimpleGraph).charpoly.roots.count (-R) = 1 := by
          apply le_antisymm
          · have h := (Multiset.le_iff_count.mp (hc_le_G c₀)) (-R)
            simp only [Multiset.count_add, Multiset.count_singleton, (by linarith : -R ≠ R),
              ↓reduceIte, Multiset.count_replicate, (by linarith : (0 : ℝ) ≠ -R), add_zero] at h
            exact h
          · exact Multiset.count_pos.mpr hnegR_mem
        by_cases hxR : x = R
        · subst hxR; exact hcnt_negR.trans hcnt_R.symm
        · by_cases hxnegR : x = -R
          · subst hxnegR; rw [neg_neg]; exact hcnt_R.trans hcnt_negR.symm
          · by_cases hx0 : x = 0
            · subst hx0; rw [neg_zero]
            · have hnotx : x ∉ (absMatrix c₀.toSimpleGraph).charpoly.roots := fun hm ↦ by
                have hm' : x ∈ absEigenvalueFinset c₀.toSimpleGraph :=
                  (mem_absEigenvalueFinset_iff _).mpr hm
                rw [hc₀_finset] at hm'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
                tauto
              have hnotneg : -x ∉ (absMatrix c₀.toSimpleGraph).charpoly.roots := fun hm ↦ by
                have hm' : -x ∈ absEigenvalueFinset c₀.toSimpleGraph :=
                  (mem_absEigenvalueFinset_iff _).mpr hm
                rw [hc₀_finset] at hm'
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
                rcases hm' with h | h | h
                · exact hxnegR (by linarith)
                · exact hxR (by linarith)
                · exact hx0 (by linarith)
              rw [Multiset.count_eq_zero.mpr hnotneg, Multiset.count_eq_zero.mpr hnotx]
      obtain ⟨n₁, n₂, hn₁, hn₂, hn_sum, ⟨iso₀⟩⟩ :=
        (connected_isBipartite_card_absEigenvalueFinset_eq_three_iff c₀.toSimpleGraph
          c₀.connected_toSimpleGraph hc₀_bip hc₀_gt2).mp hc₀_card3
      obtain ⟨q, r, hcard_eq, ⟨isoFull⟩⟩ :=
        assemblePBipartiteUnionqK2UnionrK1 G c₀ iso₀ hother
      exact ⟨1, n₁, n₂, q, r, hn₁, hn₂, by omega, le_rfl, hcard_eq, ⟨isoFull⟩⟩
  · rintro ⟨p, n₁, n₂, q, r, hn₁, hn₂, hn12, hp1, hcard_eq, ⟨iso⟩⟩
    have hedge_eq : G.edgeFinset.card = (pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r).edgeFinset.card :=
      (Set.toFinset_card G.edgeSet).trans
        ((Fintype.card_congr iso.mapEdgeSet).trans (Set.toFinset_card _).symm)
    rw [absEnergy_eq_of_iso_pBipartiteUnionqK2UnionrK1 G hn₁ hn₂ iso,
      Iso.harmonicIndex_eq iso, hedge_eq]
    have hsq_eq : 2 * (((pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r).edgeFinset.card : ℝ) -
        harmonicIndex (pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r)) =
        (p : ℝ) ^ 2 * (2 * ((n₁ : ℝ) * (n₂ : ℝ) *
          (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))))) := by
      rw [← sum_absEigenvalues_sq_eq]
      have h1 : ∑ i : Fin (Fintype.card _),
          absEigenvalues (pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r) i ^ 2 =
          ((absMatrix (pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r)).charpoly.roots.map
            (· ^ 2)).sum := by
        rw [roots_charpoly_absMatrix, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
        rfl
      rw [h1]
      have hroots_sum : (absMatrix (pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r)).charpoly.roots =
          (absMatrix (disjointCopies p (completeBipartiteGraph (Fin n₁) (Fin n₂)))).charpoly.roots +
            (absMatrix (pK2UnionqK1 q r)).charpoly.roots := by
        convert roots_charpoly_absMatrix_sum
          (disjointCopies p (completeBipartiteGraph (Fin n₁) (Fin n₂))) (pK2UnionqK1 q r)
      have hroots_pqr : (absMatrix (pK2UnionqK1 q r)).charpoly.roots =
          Multiset.replicate (2 * q + r) 0 := by
        convert roots_charpoly_absMatrix_pK2UnionqK1 q r
      rw [hroots_sum, roots_charpoly_absMatrix_disjointCopies,
        roots_charpoly_absMatrix_completeBipartiteGraph hn₁ hn₂, hroots_pqr]
      have hp_sq : (p : ℝ) ^ 2 = (p : ℝ) := by
        rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> norm_num
      have hr_nn : 0 ≤ (n₁ : ℝ) * (n₂ : ℝ) *
          (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))) := by
        have h3 : (3 : ℝ) ≤ (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast (show 3 ≤ n₁ + n₂ by omega)
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (by linarith) (by linarith))
      simp [two_mul, Real.sq_sqrt hr_nn, hp_sq, Multiset.map_nsmul, Multiset.sum_nsmul,
        nsmul_eq_mul]
      ring
    have hdiff_eq : ((pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r).edgeFinset.card : ℝ) -
        harmonicIndex (pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r) =
        ((p : ℝ) * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) *
          (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by
        have h3 : (3 : ℝ) ≤ (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast (show 3 ≤ n₁ + n₂ by omega)
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (by linarith) (by linarith)))]
      linarith
    rw [hdiff_eq, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
    ring

/-- **Theorem 4.1(ii) (upper bound)**: for any finite simple graph `G` (generalizing the
$n \ge 2$ hypothesis of Theorem 4.1), $\mathcal{E}_{\mathcal{ABS}}(G) \le \sqrt{2n(m - H(G))}$. -/
theorem absEnergy_le_sqrt_two_mul_card_mul_sub_harmonicIndex
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    absEnergy G ≤
      Real.sqrt (2 * (Fintype.card V : ℝ) * ((G.edgeFinset.card : ℝ) - harmonicIndex G)) := by
  rw [← Real.sqrt_sq (absEnergy_nonneg G)]
  refine Real.sqrt_le_sqrt ?_
  rw [absEnergy_eq_sum_absEigenvalues]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ))
    (fun i : Fin (Fintype.card V) ↦ |absEigenvalues G i|)
  simp_rw [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sq_abs] at hcs
  rw [sum_absEigenvalues_sq_eq] at hcs
  linarith

/-- **Theorem 4.1(ii) (equality characterization)**: for a finite simple graph `G` with at least `2`
vertices, $\mathcal{E}_{\mathcal{ABS}}(G) = \sqrt{2n(m - H(G))}$ holds if and only if
$G \cong p K_2 \cup q K_1$ with $2p + q = |V|$. -/
theorem absEnergy_eq_sqrt_two_mul_card_mul_sub_harmonicIndex_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    absEnergy G =
        Real.sqrt (2 * (Fintype.card V : ℝ) * ((G.edgeFinset.card : ℝ) - harmonicIndex G)) ↔
      ∃ p q : ℕ, 2 * p + q = Fintype.card V ∧ Nonempty (G ≃g pK2UnionqK1 p q) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hdiff_nn : 0 ≤ (G.edgeFinset.card : ℝ) - harmonicIndex G :=
    sub_nonneg.mpr (harmonicIndex_le_card_edges G)
  constructor
  · intro heq
    have hsq_eq : (∑ i : Fin (Fintype.card V), |absEigenvalues G i|) ^ 2 =
        (Fintype.card V : ℝ) * ∑ i : Fin (Fintype.card V), |absEigenvalues G i| ^ 2 := by
      have h := congrArg (· ^ 2) heq
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hn_pos.le) hdiff_nn),
        absEnergy_eq_sum_absEigenvalues] at h
      simp_rw [sq_abs]
      rw [sum_absEigenvalues_sq_eq]
      linarith
    have hconst := variance_sum_eq_zero_imp_eq Finset.univ
      (fun i : Fin (Fintype.card V) ↦ |absEigenvalues G i|)
      (by simp; omega) (by simpa using hsq_eq)
    have hall_abs : ∀ i : Fin (Fintype.card V),
        |absEigenvalues G i| = absSpectralRadius G := fun i ↦ by
      have hi := hconst i (Finset.mem_univ i)
      have h0 := hconst ⟨0, Fintype.card_pos⟩ (Finset.mem_univ _)
      rw [hi, ← h0, ← absSpectralRadius_eq_absEigenvalues_zero,
        abs_of_nonneg (absSpectralRadius_nonneg G)]
    have hall0 := all_absEigenvalues_eq_zero_of_forall_abs_eq G hall_abs
    exact (all_absEigenvalues_eq_iff G).mp fun i j ↦ (hall0 i).trans (hall0 j).symm
  · rintro ⟨p, q, _, ⟨iso⟩⟩
    obtain ⟨_, hmH⟩ := absIndex_and_card_edges_of_iso_pK2UnionqK1 G iso
    rw [absEnergy_eq_zero_of_iso_pK2UnionqK1 G iso, hmH, sub_self, mul_zero, Real.sqrt_zero]

end Papers.arxiv_2409_03287

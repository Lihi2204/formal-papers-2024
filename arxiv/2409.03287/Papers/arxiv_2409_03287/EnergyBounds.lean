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
import Papers.arxiv_2409_03287.SpectralMatrixTools
import Papers.arxiv_2409_03287.SpectralRadiusBounds

/-!
# Harmonic-Index Bounds on the $\mathcal{ABS}$ Spectral Radius

Formalization (under standard Lean axioms) of the harmonic-index spectral radius bounds and
equality characterizations (Section 3, Theorem 3.2) together with shared spectral moment and
variance helpers from Swathi Shetty, B. R. Rakshith, and Sayinath Udupa N.,
"On the $\mathcal{ABS}$ spectrum and energy of graphs" (`arXiv:2409.03287`).

## Main declarations

- `absSpectralRadius_bounds_of_one_le_minDegree`: lower and upper harmonic-index bounds on
  $\eta_1(G)$ for graphs without isolated vertices.
- `absSpectralRadius_eq_left_bound_iff`: characterization of equality in the lower bound.
- `absSpectralRadius_eq_right_bound_iff`: characterization of equality in the upper bound.

## Source correspondence

Corresponds to `abse.tex`, Section 3 (`\label{sec4}`):
- Theorem 3.2 (`\label{lbe1}`): `absSpectralRadius_bounds_of_one_le_minDegree`,
  `absSpectralRadius_eq_left_bound_iff`, and `absSpectralRadius_eq_right_bound_iff`.

## Formalization notes

See `README.md#formalization-notes` for Theorem 3.2 (upper equality also holds for $K_n$).
-/

@[expose] public section

open scoped Matrix Polynomial Finset

namespace Papers.arxiv_2409_03287

open scoped Papers.arxiv_2409_03287
open SimpleGraph Matrix

/-! ### 0. Shared Spectral, Moment, Variance, and Component Helpers -/

section SharedHelpers

lemma harmonicIndex_le_card_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    harmonicIndex G ≤ (G.edgeFinset.card : ℝ) := by
  classical
  have hsq := sum_absEigenvalues_sq_eq G
  have hnn : 0 ≤ ∑ i : Fin (Fintype.card V), absEigenvalues G i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  linarith

lemma absSpectralRadius_eq_absEigenvalues_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    absSpectralRadius G = absEigenvalues G ⟨0, Fintype.card_pos⟩ := by
  rw [absSpectralRadius_def, weightedSpectralRadius_def, absEigenvalues_def]

lemma degree_lt_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) : G.degree u < Fintype.card V := by
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_univ]
  exact Finset.card_lt_card ⟨Finset.subset_univ _, fun hsub ↦
    G.ne_of_adj ((G.mem_neighborFinset u u).mp (hsub (Finset.mem_univ u))) rfl⟩

lemma one_le_degree_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩

lemma card_edges_eq_harmonicIndex_of_card_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V ≤ 2) :
    (G.edgeFinset.card : ℝ) = harmonicIndex G := by
  rw [harmonicIndex_eq_sum_edgeFinset]
  have hterm : ∀ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v ↦ harmonicWeight (G.degree u) (G.degree v),
        fun _ _ ↦ harmonicWeight_comm _ _⟩ e = 1 := fun e he ↦ by
    induction e using Sym2.ind with | _ u v =>
      have huv : G.Adj u v := (G.mem_edgeFinset.trans G.mem_edgeSet).mp he
      have hdu1 := one_le_degree_of_adj huv
      have hdv1 := one_le_degree_of_adj huv.symm
      have hdu2 := degree_lt_card G u
      have hdv2 := degree_lt_card G v
      have hdu : G.degree u = 1 := by omega
      have hdv : G.degree v = 1 := by omega
      change harmonicWeight (G.degree u) (G.degree v) = 1
      rw [hdu, hdv, harmonicWeight_def]
      norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma isIrreducible_absMatrix_of_connected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    (absMatrix G).IsIrreducible := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine isIrreducible_weightedAdjMatrix_of_connected hconn absWeight_nonneg
    fun u v hadj ↦ absWeight_pos ?_
  by_contra hle2; push Not at hle2
  have h1 : (1 : ℝ) ≤ G.degree u := by exact_mod_cast one_le_degree_of_adj hadj
  have h2 : (1 : ℝ) ≤ G.degree v := by exact_mod_cast one_le_degree_of_adj hadj.symm
  have hdu1 : G.degree u = 1 := by exact_mod_cast (by linarith : (G.degree u : ℝ) = 1)
  have hdv1 : G.degree v = 1 := by exact_mod_cast (by linarith : (G.degree v : ℝ) = 1)
  classical
  have huniq : ∀ {c y w : V}, G.Adj c y → G.degree c = 1 → G.Adj c w → w = y :=
    fun {c y w} hcy hdc hcw ↦ by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (G.card_neighborFinset_eq_degree c ▸ hdc)
      exact (Finset.mem_singleton.mp (ha ▸ (G.mem_neighborFinset c w).mpr hcw)).trans
        (Finset.mem_singleton.mp (ha ▸ (G.mem_neighborFinset c y).mpr hcy)).symm
  have hwalk : ∀ x y : V, G.Walk x y → (x = u ∨ x = v) → (y = u ∨ y = v) := fun x y q ↦ by
    induction q with
    | nil => exact id
    | @cons a b d hab _ ih =>
      intro ha; apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (huniq hadj hdu1 hab)
      · exact Or.inl (huniq hadj.symm hdv1 hab)
  have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun z _ ↦ by
    obtain ⟨w⟩ := hconn u z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hwalk u z w (Or.inl rfl)
  have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
  simp only [Finset.card_univ] at hle
  omega

private lemma count_sum_finset {α ι : Type*} [DecidableEq α] (s : Finset ι)
    (m : ι → Multiset α) (x : α) :
    (∑ i ∈ s, m i).count x = ∑ i ∈ s, (m i).count x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Multiset.count_add, ih, Finset.sum_insert hi]

lemma variance_sum_eq_zero_imp_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : 0 < s.card)
    (hvar : (∑ i ∈ s, f i) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2) :
    ∀ i ∈ s, f i = (∑ j ∈ s, f j) / (s.card : ℝ) := by
  have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs
  set S : ℝ := ∑ j ∈ s, f j
  set μ : ℝ := S / (s.card : ℝ)
  have hsum_sq : ∑ i ∈ s, (f i - μ) ^ 2 = 0 := by
    have hexp : ∑ i ∈ s, (f i - μ) ^ 2 =
        (∑ i ∈ s, f i ^ 2) - 2 * μ * S + (s.card : ℝ) * μ ^ 2 := by
      have hmid : ∑ x ∈ s, 2 * f x * μ = 2 * μ * S := by
        dsimp [S]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ by ring
      simp_rw [sub_sq]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        hmid]
    rw [hexp]
    dsimp [μ]
    field_simp [hs_pos.ne']
    linarith [show S ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 from hvar]
  intro i hi
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (f j - μ)).mp hsum_sq i hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma absEigenvalue_component_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent)
    [Fintype c] [DecidableRel c.toSimpleGraph.Adj] (i : Fin (Fintype.card c)) :
    absEigenvalues c.toSimpleGraph i ∈ absEigenvalueFinset G := by
  classical
  rw [mem_absEigenvalueFinset_iff, roots_charpoly_absMatrix_eq_sum_connectedComponents G,
    Multiset.mem_sum]
  refine ⟨c, Finset.mem_univ c, ?_⟩
  have hmem : absEigenvalues c.toSimpleGraph i ∈ (absMatrix c.toSimpleGraph).charpoly.roots := by
    rw [roots_charpoly_absMatrix]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
  convert hmem

lemma card_edgeFinset_top (n : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : (⊤ : SimpleGraph (Fin 0)).edgeFinset = ∅ := by
      ext e; induction e using Sym2.ind with | _ a _ => exact Fin.elim0 a
    simp [hempty]
  · have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by simp
    have hsum := (⊤ : SimpleGraph (Fin n)).sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hreal : ((n * (n - 1) : ℕ) : ℝ) =
        ((2 * (⊤ : SimpleGraph (Fin n)).edgeFinset.card : ℕ) : ℝ) :=
      congrArg Nat.cast hsum
    rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hreal
    linarith

lemma harmonicIndex_top {n : ℕ} (hn : 2 ≤ n) :
    harmonicIndex (⊤ : SimpleGraph (Fin n)) = (n : ℝ) / 2 := by
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := fun v ↦ by simp
  rw [harmonicIndex_eq_of_isRegularOfDegree _ hreg, card_edgeFinset_top, harmonicWeight_self,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp [hn1]

lemma absIndex_top {n : ℕ} (hn : 1 ≤ n) :
    absIndex (⊤ : SimpleGraph (Fin n)) =
      (n : ℝ) * ((n : ℝ) - 1) / 2 * Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
  have hreg : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := fun v ↦ by simp
  rw [absIndex_eq_of_isRegularOfDegree _ hreg, card_edgeFinset_top, absWeight_self,
    Nat.cast_sub hn, Nat.cast_one]
  congr 3
  ring

lemma absIndex_and_card_edges_of_iso_pK2UnionqK1 {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p q : ℕ}
    (iso : G ≃g pK2UnionqK1 p q) :
    absIndex G = 0 ∧ (G.edgeFinset.card : ℝ) = harmonicIndex G := by
  have habs0 : absIndex G = 0 := by
    rw [Iso.absIndex_eq iso, absIndex_def, degreeTopologicalIndex_def]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_)
    split_ifs with huv
    · have h0 := congrFun (congrFun (absMatrix_pK2UnionqK1 p q) u) v
      simp only [absMatrix_apply, huv, ↓reduceIte, Matrix.zero_apply] at h0
      exact h0
    · rfl
  have hsq0 : 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) = 0 := by
    classical
    rw [← sum_absEigenvalues_sq_eq G]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := congrFun (Iso.absEigenvalues_eq iso) i
    dsimp only [Function.comp_apply] at hi
    have h0 : absEigenvalues G i = 0 := by
      rw [hi]
      convert absEigenvalues_pK2UnionqK1 p q _
    rw [h0, sq, mul_zero]
  exact ⟨habs0, by linarith⟩

lemma all_absEigenvalues_eq_zero_of_forall_abs_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hall : ∀ i : Fin (Fintype.card V), |absEigenvalues G i| = absSpectralRadius G) :
    ∀ i : Fin (Fintype.card V), absEigenvalues G i = 0 := by
  classical
  set ρ := absSpectralRadius G
  have hρ_nn : 0 ≤ ρ := absSpectralRadius_nonneg G
  rcases eq_or_lt_of_le hρ_nn with hρ0 | hρ_pos
  · intro i; exact abs_eq_zero.mp ((hall i).trans hρ0.symm)
  · exfalso
    let c : G.ConnectedComponent := G.connectedComponentMk ‹Nonempty V›.some
    have hc_ne : Nonempty c := ⟨⟨c.out, Quot.out_eq c⟩⟩
    rcases le_or_gt (Fintype.card c) 2 with hc2 | hc3
    · have hcard_eq := card_edges_eq_harmonicIndex_of_card_le_two c.toSimpleGraph hc2
      have hsq := sum_absEigenvalues_sq_eq c.toSimpleGraph
      rw [hcard_eq, sub_self, mul_zero] at hsq
      have h0 : absEigenvalues c.toSimpleGraph ⟨0, Fintype.card_pos⟩ = 0 :=
        sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          sq_nonneg (absEigenvalues c.toSimpleGraph j)).mp hsq _ (Finset.mem_univ _))
      obtain ⟨i, hi⟩ := (mem_absEigenvalueFinset_iff_exists G).mp
        (absEigenvalue_component_mem G c ⟨0, Fintype.card_pos⟩)
      have habs := hall i
      rw [hi, h0, abs_zero] at habs
      linarith
    · have hc_mem : ∀ j : Fin (Fintype.card c),
          absEigenvalues c.toSimpleGraph j = ρ ∨ absEigenvalues c.toSimpleGraph j = -ρ := fun j ↦ by
        obtain ⟨i, hi⟩ := (mem_absEigenvalueFinset_iff_exists G).mp
          (absEigenvalue_component_mem G c j)
        have habs : |absEigenvalues c.toSimpleGraph j| = ρ := by rw [← hi]; exact hall i
        exact (abs_eq hρ_nn).mp habs
      have hc_sub : absEigenvalueFinset c.toSimpleGraph ⊆ {ρ, -ρ} := by
        intro x hx
        obtain ⟨j, rfl⟩ := (mem_absEigenvalueFinset_iff_exists _).mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hc_mem j
      have hc_both : absEigenvalueFinset c.toSimpleGraph = {ρ, -ρ} := by
        apply Finset.eq_of_subset_of_card_le hc_sub
        rw [Finset.card_pair (by linarith)]
        have hpos_mem : ρ ∈ absEigenvalueFinset c.toSimpleGraph := by
          rw [mem_absEigenvalueFinset_iff_exists]
          rcases hc_mem ⟨0, by omega⟩ with h0 | h0
          · exact ⟨⟨0, by omega⟩, h0⟩
          · exfalso
            have hsum := sum_absEigenvalues_eq_zero c.toSimpleGraph
            have hle : ∑ j : Fin (Fintype.card c), absEigenvalues c.toSimpleGraph j ≤
                (Fintype.card c : ℝ) * (-ρ) := by
              have hcongr : (Fintype.card c : ℝ) * (-ρ) =
                  ∑ _j : Fin (Fintype.card c), (-ρ) := by simp [nsmul_eq_mul]
              rw [hcongr]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hj := absEigenvalues_antitone c.toSimpleGraph
                (Fin.mk_le_mk.mpr (Nat.zero_le j.1) : (⟨0, by omega⟩ : Fin (Fintype.card c)) ≤ j)
              linarith
            have hc_pos : (0 : ℝ) < Fintype.card c := Nat.cast_pos.mpr (by omega)
            have hneg_prod : (Fintype.card c : ℝ) * (-ρ) < 0 := by nlinarith
            linarith
        have hneg_mem : -ρ ∈ absEigenvalueFinset c.toSimpleGraph := by
          rw [mem_absEigenvalueFinset_iff_exists]
          by_contra hno; push Not at hno
          have hall_ρ : ∀ j : Fin (Fintype.card c), absEigenvalues c.toSimpleGraph j = ρ :=
            fun j ↦ (hc_mem j).resolve_right (hno j)
          have hsum := sum_absEigenvalues_eq_zero c.toSimpleGraph
          simp [hall_ρ, nsmul_eq_mul] at hsum
          linarith
        refine Finset.one_lt_card.mpr ⟨ρ, hpos_mem, -ρ, hneg_mem, by linarith⟩
      have hcard2 : (absEigenvalueFinset c.toSimpleGraph).card = 2 := by
        rw [hc_both, Finset.card_pair (by linarith)]
      obtain ⟨iso⟩ := (card_absEigenvalueFinset_eq_two_iff c.toSimpleGraph
        c.connected_toSimpleGraph hc3).mp hcard2
      have htop0 := congrFun (Iso.absEigenvalues_eq iso) ⟨0, by omega⟩
      have htop1 := congrFun (Iso.absEigenvalues_eq iso) ⟨1, by omega⟩
      dsimp only [Function.comp_apply] at htop0 htop1
      have hidx0 : finCongr (Fintype.card_congr iso.toEquiv) ⟨0, by omega⟩ =
          ⟨0, by simp; omega⟩ := by ext; simp
      have hidx1 : finCongr (Fintype.card_congr iso.toEquiv) ⟨1, by omega⟩ =
          ⟨1, by simp; omega⟩ := by ext; simp
      rw [hidx0, absEigenvalues_top_zero (by omega)] at htop0
      rw [hidx1, absEigenvalues_top_of_pos (by simp)] at htop1
      obtain ⟨i0, hi0⟩ := (mem_absEigenvalueFinset_iff_exists G).mp
        (absEigenvalue_component_mem G c ⟨0, by omega⟩)
      obtain ⟨i1, hi1⟩ := (mem_absEigenvalueFinset_iff_exists G).mp
        (absEigenvalue_component_mem G c ⟨1, by omega⟩)
      have ha0 := hall i0; have ha1 := hall i1
      rw [hi0, htop0] at ha0; rw [hi1, htop1] at ha1
      set s : ℝ := Real.sqrt (((Fintype.card c : ℝ) - 2) / ((Fintype.card c : ℝ) - 1))
      have hc3_real : (3 : ℝ) ≤ Fintype.card c := by exact_mod_cast hc3
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
      rw [abs_of_nonneg (mul_nonneg (by linarith) hs_pos.le)] at ha0
      rw [abs_neg, abs_of_nonneg hs_pos.le] at ha1
      nlinarith

lemma connected_of_unique_pos_absSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htail_lt : ∀ i : Fin (Fintype.card V), 0 < i.1 → absEigenvalues G i < absSpectralRadius G)
    (hall_pos_eq : ∀ x ∈ absEigenvalueFinset G, 0 < x → x = absSpectralRadius G)
    (hc_ge3 : ∀ (c : G.ConnectedComponent) [Fintype c], 3 ≤ Fintype.card c) :
    G.Connected := by
  classical
  by_contra hnconn
  have hreach : ¬ ∀ u v : V, G.Reachable u v := fun hall ↦ hnconn ⟨hall⟩
  push Not at hreach
  obtain ⟨u, v, huv⟩ := hreach
  let c₁ : G.ConnectedComponent := G.connectedComponentMk u
  let c₂ : G.ConnectedComponent := G.connectedComponentMk v
  have hc12 : c₁ ≠ c₂ := fun h ↦ huv (SimpleGraph.ConnectedComponent.eq.mp h)
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hc_rad : ∀ c : G.ConnectedComponent,
      absSpectralRadius G ∈ (absMatrix c.toSimpleGraph).charpoly.roots := fun c ↦ by
    have hc_ne : Nonempty c := ⟨⟨c.out, Quot.out_eq c⟩⟩
    have hirr := isIrreducible_absMatrix_of_connected c.connected_toSimpleGraph (hc_ge3 c)
    have hpos := weightedSpectralRadius_pos_of_isIrreducible absWeight_comm hirr
    change 0 < absSpectralRadius c.toSimpleGraph at hpos
    have h_eq : absSpectralRadius c.toSimpleGraph = absSpectralRadius G := by
      have hmem := absEigenvalue_component_mem G c ⟨0, Fintype.card_pos⟩
      rw [← absSpectralRadius_eq_absEigenvalues_zero c.toSimpleGraph] at hmem
      exact hall_pos_eq _ hmem hpos
    rw [← h_eq, absSpectralRadius_eq_absEigenvalues_zero c.toSimpleGraph, roots_charpoly_absMatrix]
    exact Multiset.mem_map.mpr ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  have hcnt_ge2 : 2 ≤ (absMatrix G).charpoly.roots.count (absSpectralRadius G) := by
    rw [roots_charpoly_absMatrix_eq_sum_connectedComponents G, count_sum_finset]
    have h1 := Multiset.count_pos.mpr (hc_rad c₁)
    have h2 := Multiset.count_pos.mpr (hc_rad c₂)
    have hpair : (absMatrix c₁.toSimpleGraph).charpoly.roots.count (absSpectralRadius G) +
        (absMatrix c₂.toSimpleGraph).charpoly.roots.count (absSpectralRadius G) ≤
        ∑ c : G.ConnectedComponent,
          (absMatrix c.toSimpleGraph).charpoly.roots.count (absSpectralRadius G) := by
      calc
        (absMatrix c₁.toSimpleGraph).charpoly.roots.count (absSpectralRadius G) +
            (absMatrix c₂.toSimpleGraph).charpoly.roots.count (absSpectralRadius G)
          = ∑ c ∈ ({c₁, c₂} : Finset G.ConnectedComponent),
              (absMatrix c.toSimpleGraph).charpoly.roots.count (absSpectralRadius G) := by
            rw [Finset.sum_pair hc12]
        _ ≤ ∑ c : G.ConnectedComponent,
              (absMatrix c.toSimpleGraph).charpoly.roots.count (absSpectralRadius G) :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hcnt_eq1 : (absMatrix G).charpoly.roots.count (absSpectralRadius G) = 1 := by
    rw [roots_charpoly_absMatrix, Multiset.count_map]
    have hset_eq : Finset.univ.filter (fun j : Fin (Fintype.card V) ↦
        absSpectralRadius G = absEigenvalues G j) = {i₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases Nat.eq_zero_or_pos j.1 with hz | hp
      · have hj : j = i₀ := Fin.ext hz
        subst hj
        exact ⟨fun _ ↦ rfl, fun _ ↦ absSpectralRadius_eq_absEigenvalues_zero G⟩
      · have hlt := htail_lt j hp
        exact ⟨fun h ↦ by linarith, fun h ↦ absurd (congrArg Fin.val h) (by dsimp [i₀]; omega)⟩
    rw [← Finset.filter_val, ← Finset.card_def, hset_eq, Finset.card_singleton]
  omega

private lemma exists_iso_pK2UnionqK1_zero_of_one_le_minDegree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 1 ≤ G.minDegree)
    (hall : ∀ i j : Fin (Fintype.card V), absEigenvalues G i = absEigenvalues G j) :
    Even (Fintype.card V) ∧ Nonempty (G ≃g pK2UnionqK1 (Fintype.card V / 2) 0) := by
  obtain ⟨p, q, hpq, ⟨iso⟩⟩ := (all_absEigenvalues_eq_iff G).mp hall
  have hq0 : q = 0 := by
    by_contra hq
    have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    let w : (Σ _ : Fin p, Fin 2) ⊕ Fin q := .inr ⟨0, hq_pos⟩
    let v : V := iso.symm w
    have hdeg0 : G.degree v = 0 := by
      rw [iso.symm.degree_eq w]
      classical
      rw [← (pK2UnionqK1 p q).card_neighborFinset_eq_degree, Finset.card_eq_zero]
      ext z; rcases z with z | z <;> simp [w]
    have hle := hδ.trans (G.minDegree_le_degree v)
    omega
  subst hq0
  have heven : Even (Fintype.card V) := ⟨p, by omega⟩
  have hp_eq : Fintype.card V / 2 = p := by omega
  rw [hp_eq]
  exact ⟨heven, ⟨iso⟩⟩

end SharedHelpers

/-! ### 1. Harmonic-Index Bounds on $\eta_1(G)$ -/

section SpectralRadiusHarmonicBounds

/-- For a nonempty finite simple graph `G` with no isolated vertices (`1 ≤ G.minDegree`),
$$\sqrt{\frac{2(|E(G)| - H(G))}{|V|}} \le \eta_1(G) \le
  \sqrt{\frac{2(|V| - 1)}{|V|}(|E(G)| - H(G))}.$$ -/
theorem absSpectralRadius_bounds_of_one_le_minDegree
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    Real.sqrt (2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) / (Fintype.card V : ℝ)) ≤
        absSpectralRadius G ∧
      absSpectralRadius G ≤
        Real.sqrt (2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
          ((G.edgeFinset.card : ℝ) - harmonicIndex G)) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard2 : 2 ≤ Fintype.card V := by
    have := degree_lt_card G v₀; have := G.minDegree_le_degree v₀; omega
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hρ_nn : 0 ≤ absSpectralRadius G := absSpectralRadius_nonneg G
  have hsq := sum_absEigenvalues_sq_eq G
  constructor
  · rw [← Real.sqrt_sq hρ_nn]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hn_pos]
    have hsum_le : ∑ i : Fin (Fintype.card V), absEigenvalues G i ^ 2 ≤
        (Fintype.card V : ℝ) * absSpectralRadius G ^ 2 := by
      have hconst : (Fintype.card V : ℝ) * absSpectralRadius G ^ 2 =
          ∑ _i : Fin (Fintype.card V), absSpectralRadius G ^ 2 := by simp [nsmul_eq_mul]
      rw [hconst]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simpa only [sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_absEigenvalues_le_absSpectralRadius G i) 2
    linarith
  · rw [← Real.sqrt_sq hρ_nn]
    refine Real.sqrt_le_sqrt ?_
    let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    let S : Finset (Fin (Fintype.card V)) := Finset.univ.erase i₀
    have hS_sum : ∑ i ∈ S, absEigenvalues G i = -absSpectralRadius G := by
      have h := Finset.add_sum_erase Finset.univ (absEigenvalues G) (Finset.mem_univ i₀)
      rw [← absSpectralRadius_eq_absEigenvalues_zero] at h
      linarith [sum_absEigenvalues_eq_zero G]
    have hS_sq : ∑ i ∈ S, absEigenvalues G i ^ 2 =
        2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) - absSpectralRadius G ^ 2 := by
      have h := Finset.add_sum_erase Finset.univ (fun i ↦ absEigenvalues G i ^ 2)
        (Finset.mem_univ i₀)
      rw [← absSpectralRadius_eq_absEigenvalues_zero] at h
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (absEigenvalues G)
    have hS_card : (∑ _i ∈ S, (1 : ℝ) ^ 2) = (Fintype.card V : ℝ) - 1 := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ i₀), Nat.cast_sub Fintype.card_pos]
    simp only [one_mul, hS_sum, neg_sq, hS_card, hS_sq] at hcs
    rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
    nlinarith

/-- For a nonempty finite simple graph `G` with `1 ≤ G.minDegree`,
$\eta_1(G) = \sqrt{\frac{2(|E(G)| - H(G))}{|V|}}$ holds if and only if $|V|$ is even and
$G \cong \frac{|V|}{2} K_2$. -/
theorem absSpectralRadius_eq_left_bound_iff
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    absSpectralRadius G =
        Real.sqrt (2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) / (Fintype.card V : ℝ)) ↔
      Even (Fintype.card V) ∧ Nonempty (G ≃g pK2UnionqK1 (Fintype.card V / 2) 0) := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff_nn : 0 ≤ (G.edgeFinset.card : ℝ) - harmonicIndex G :=
    sub_nonneg.mpr (harmonicIndex_le_card_edges G)
  constructor
  · intro heq
    have hsq_eq : (Fintype.card V : ℝ) * absSpectralRadius G ^ 2 =
        2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) := by
      have h := congrArg (· ^ 2) heq
      rw [Real.sq_sqrt (div_nonneg (by linarith) hn_pos.le), eq_div_iff hn_pos.ne'] at h
      linarith
    rw [← sum_absEigenvalues_sq_eq G] at hsq_eq
    have hconst : (Fintype.card V : ℝ) * absSpectralRadius G ^ 2 =
        ∑ _i : Fin (Fintype.card V), absSpectralRadius G ^ 2 := by simp [nsmul_eq_mul]
    rw [hconst] at hsq_eq
    have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) ↦ by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (abs_absEigenvalues_le_absSpectralRadius G i) 2).mp hsq_eq.symm
    have hall_abs : ∀ i : Fin (Fintype.card V),
        |absEigenvalues G i| = absSpectralRadius G := fun i ↦ by
      have hi := hterm_eq i (Finset.mem_univ i)
      exact (sq_eq_sq₀ (abs_nonneg _) (absSpectralRadius_nonneg G)).mp
        (by simpa [sq_abs] using hi)
    have hall0 := all_absEigenvalues_eq_zero_of_forall_abs_eq G hall_abs
    exact exists_iso_pK2UnionqK1_zero_of_one_le_minDegree G hδ
      fun i j ↦ (hall0 i).trans (hall0 j).symm
  · rintro ⟨_, ⟨iso⟩⟩
    obtain ⟨_, hmH⟩ := absIndex_and_card_edges_of_iso_pK2UnionqK1 G iso
    have : Nonempty ((Σ _ : Fin (Fintype.card V / 2), Fin 2) ⊕ Fin 0) :=
      ⟨iso ‹Nonempty V›.some⟩
    have hρ0 : absSpectralRadius G = 0 := by
      rw [Iso.absSpectralRadius_eq iso]
      convert absSpectralRadius_pK2UnionqK1 (Fintype.card V / 2) 0
    rw [hρ0, hmH, sub_self, mul_zero, zero_div, Real.sqrt_zero]

/-- For a nonempty finite simple graph `G` with `1 ≤ G.minDegree`,
$\eta_1(G) = \sqrt{\frac{2(|V| - 1)}{|V|}(|E(G)| - H(G))}$ holds if and only if either $|V|$ is
even and $G \cong \frac{|V|}{2} K_2$, or $G \cong K_{|V|}$. -/
theorem absSpectralRadius_eq_right_bound_iff
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    absSpectralRadius G =
        Real.sqrt (2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
          ((G.edgeFinset.card : ℝ) - harmonicIndex G)) ↔
      (Even (Fintype.card V) ∧ Nonempty (G ≃g pK2UnionqK1 (Fintype.card V / 2) 0)) ∨
        Nonempty (G ≃g (⊤ : SimpleGraph (Fin (Fintype.card V)))) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hcard2 : 2 ≤ Fintype.card V := by
    have := degree_lt_card G v₀; have := G.minDegree_le_degree v₀; omega
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hdiff_nn : 0 ≤ (G.edgeFinset.card : ℝ) - harmonicIndex G :=
    sub_nonneg.mpr (harmonicIndex_le_card_edges G)
  constructor
  · intro heq
    classical
    rcases eq_or_lt_of_le hcard2 with hn2 | hn3
    · right
      have hreg : ∀ v : V, G.degree v = Fintype.card V - 1 := fun v ↦ by
        have := degree_lt_card G v; have := hδ.trans (G.minDegree_le_degree v); omega
      have htop : G = ⊤ := by
        ext u v; rw [top_adj]
        refine ⟨fun hadj ↦ hadj.ne, fun huv ↦ ?_⟩
        have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := fun w hw ↦
          Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u w).mp hw).ne', Finset.mem_univ w⟩
        have hcard_eq : (G.neighborFinset u).card = (Finset.univ.erase u).card := by
          rw [G.card_neighborFinset_eq_degree, hreg u,
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        exact (G.mem_neighborFinset u v).mp ((Finset.eq_of_subset_of_card_le hsub hcard_eq.ge) ▸
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)
      subst htop; exact ⟨SimpleGraph.Iso.completeGraph (Fintype.equivFin V)⟩
    · have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
        have : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn3
        linarith
      have hsq_eq : (Fintype.card V : ℝ) * absSpectralRadius G ^ 2 =
          2 * ((Fintype.card V : ℝ) - 1) * ((G.edgeFinset.card : ℝ) - harmonicIndex G) := by
        have h := congrArg (· ^ 2) heq
        rw [Real.sq_sqrt (div_mul_eq_mul_div (2 * ((Fintype.card V : ℝ) - 1)) _ _ ▸
          div_nonneg (mul_nonneg (mul_nonneg zero_le_two hn1_pos.le) hdiff_nn) hn_pos.le),
          div_mul_eq_mul_div, eq_div_iff hn_pos.ne'] at h
        linarith
      let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
      let S : Finset (Fin (Fintype.card V)) := Finset.univ.erase i₀
      have hS_sum : ∑ i ∈ S, absEigenvalues G i = -absSpectralRadius G := by
        have h := Finset.add_sum_erase Finset.univ (absEigenvalues G) (Finset.mem_univ i₀)
        rw [← absSpectralRadius_eq_absEigenvalues_zero] at h
        linarith [sum_absEigenvalues_eq_zero G]
      have hS_sq : ∑ i ∈ S, absEigenvalues G i ^ 2 =
          2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) - absSpectralRadius G ^ 2 := by
        have h := Finset.add_sum_erase Finset.univ (fun i ↦ absEigenvalues G i ^ 2)
          (Finset.mem_univ i₀)
        rw [← absSpectralRadius_eq_absEigenvalues_zero] at h
        linarith [sum_absEigenvalues_sq_eq G]
      have hS_card : S.card = Fintype.card V - 1 := by
        simp [S, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
      have hS_card_real : (S.card : ℝ) = (Fintype.card V : ℝ) - 1 := by
        rw [hS_card, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      have hvar : (∑ i ∈ S, absEigenvalues G i) ^ 2 =
          (S.card : ℝ) * ∑ i ∈ S, absEigenvalues G i ^ 2 := by
        rw [hS_sum, neg_sq, hS_card_real, hS_sq]
        nlinarith
      have htail := variance_sum_eq_zero_imp_eq S (absEigenvalues G) (by omega) hvar
      have htail_val : ∀ i : Fin (Fintype.card V), 0 < i.1 →
          absEigenvalues G i = -absSpectralRadius G / ((Fintype.card V : ℝ) - 1) := by
        intro i hi
        have hiS : i ∈ S :=
          Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.ne_of_gt hi), Finset.mem_univ i⟩
        have h := htail i hiS
        rwa [hS_sum, hS_card_real] at h
      rcases eq_or_lt_of_le (absSpectralRadius_nonneg G) with hρ0 | hρ_pos
      · left
        refine exists_iso_pK2UnionqK1_zero_of_one_le_minDegree G hδ fun i j ↦ ?_
        have hi0 : absEigenvalues G i = 0 := by
          rcases Nat.eq_zero_or_pos i.1 with hz | hp
          · have : i = i₀ := Fin.ext hz
            rw [this, ← absSpectralRadius_eq_absEigenvalues_zero, ← hρ0]
          · rw [htail_val i hp, ← hρ0]; simp
        have hj0 : absEigenvalues G j = 0 := by
          rcases Nat.eq_zero_or_pos j.1 with hz | hp
          · have : j = i₀ := Fin.ext hz
            rw [this, ← absSpectralRadius_eq_absEigenvalues_zero, ← hρ0]
          · rw [htail_val j hp, ← hρ0]; simp
        exact hi0.trans hj0.symm
      · right
        set μ : ℝ := -absSpectralRadius G / ((Fintype.card V : ℝ) - 1)
        have hμ_lt : μ < 0 := div_neg_of_neg_of_pos (by linarith) hn1_pos
        have hset : absEigenvalueFinset G = {absSpectralRadius G, μ} := by
          ext x
          rw [mem_absEigenvalueFinset_iff_exists, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩
            rcases Nat.eq_zero_or_pos i.1 with hz | hp
            · left; have : i = i₀ := Fin.ext hz
              rw [this, ← absSpectralRadius_eq_absEigenvalues_zero]
            · right; exact htail_val i hp
          · rintro (rfl | rfl)
            · exact ⟨i₀, (absSpectralRadius_eq_absEigenvalues_zero G).symm⟩
            · exact ⟨⟨1, by omega⟩, htail_val ⟨1, by omega⟩ Nat.one_pos⟩
        have hconn : G.Connected :=
          connected_of_unique_pos_absSpectralRadius G
            (fun i hi ↦ by rw [htail_val i hi]; linarith)
            (fun x hx hxpos ↦ by
              rw [hset, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · rfl
              · linarith)
            (fun c _ ↦ by
              by_contra hlt3
              have hcard_eq := card_edges_eq_harmonicIndex_of_card_le_two c.toSimpleGraph (by omega)
              have hsq0 := sum_absEigenvalues_sq_eq c.toSimpleGraph
              rw [hcard_eq, sub_self, mul_zero] at hsq0
              have hc_ne : Nonempty c := ⟨⟨c.out, Quot.out_eq c⟩⟩
              have h0 : absEigenvalues c.toSimpleGraph ⟨0, Fintype.card_pos⟩ = 0 :=
                sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
                  sq_nonneg _).mp hsq0 _ (Finset.mem_univ _))
              have h0_mem : (0 : ℝ) ∈ absEigenvalueFinset G :=
                h0 ▸ absEigenvalue_component_mem G c ⟨0, Fintype.card_pos⟩
              rw [hset, Finset.mem_insert, Finset.mem_singleton] at h0_mem
              rcases h0_mem with h0 | h0 <;> linarith)
        exact (card_absEigenvalueFinset_eq_two_iff G hconn hn3).mp
          (by rw [hset, Finset.card_pair (by linarith)])
  · intro h
    rcases h with hleft | hright
    · obtain ⟨_, ⟨iso⟩⟩ := hleft
      obtain ⟨_, hmH⟩ := absIndex_and_card_edges_of_iso_pK2UnionqK1 G iso
      have : Nonempty ((Σ _ : Fin (Fintype.card V / 2), Fin 2) ⊕ Fin 0) :=
        ⟨iso ‹Nonempty V›.some⟩
      have hρ0 : absSpectralRadius G = 0 := by
        rw [Iso.absSpectralRadius_eq iso]
        convert absSpectralRadius_pK2UnionqK1 (Fintype.card V / 2) 0
      rw [hρ0, hmH, sub_self, mul_zero, Real.sqrt_zero]
    · obtain ⟨iso⟩ := hright
      have hedge_eq :
          G.edgeFinset.card = (⊤ : SimpleGraph (Fin (Fintype.card V))).edgeFinset.card :=
        (Set.toFinset_card G.edgeSet).trans
          ((Fintype.card_congr iso.mapEdgeSet).trans (Set.toFinset_card _).symm)
      have : Nonempty (Fin (Fintype.card V)) := ⟨⟨0, by omega⟩⟩
      rw [Iso.absSpectralRadius_eq iso, absSpectralRadius_top (by omega),
        Iso.harmonicIndex_eq iso, hedge_eq,
        card_edgeFinset_top, harmonicIndex_top hcard2]
      have hn2_real : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard2
      have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
      have hn_pos' : (0 : ℝ) < Fintype.card V := by linarith
      have h_alg : 2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) *
          ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 - (Fintype.card V : ℝ) / 2) =
          (((Fintype.card V : ℝ) - 1) *
            Real.sqrt (((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hn1_pos.le)]
        field_simp [hn_pos'.ne', hn1_pos.ne']
        ring
      rw [h_alg, Real.sqrt_sq (mul_nonneg hn1_pos.le (Real.sqrt_nonneg _))]

end SpectralRadiusHarmonicBounds

end Papers.arxiv_2409_03287

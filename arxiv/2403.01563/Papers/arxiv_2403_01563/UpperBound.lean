module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01563.QuasicliqueDefs
public import Papers.arxiv_2403_01563.Concentration
public import Papers.arxiv_2403_01563.UpperBoundErrata

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2403_01563.ExtensionProperty
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Upper Bound, Alteration, and Boundary Analysis for `arXiv:2403.01563v1`

Formalizes Section 5 of *The $k$-representation number of the random graph* (`arXiv:2403.01563v1`)
and re-exports `UpperBoundErrata` under standard Lean axioms:

- Discrepancy counts `badEdgesCount` ($X$), `badNonEdgesCount` ($Y$), `heavyNonEdgesCount` ($Z$).
- `proposition5_1_approximation` (`Section5.tex:40-123`): approximate $k$-cover for
  $0 < \varepsilon < 1/2$ across $(\log \log n)^{1/\varepsilon} \le k \le \log n$.
- `lemma3_8_upper_bound` (`Section3.tex:90-96`, `Section5.tex:124-164`): true $k$-cover bound
  by alteration for $0 < \varepsilon < 1/2$.
- Re-exported from `UpperBoundErrata`: `kCoverNumber_completeBipartiteGraph_ge`,
  `lemma3_8_false_of_half_le_eps`, `clique_cover_bound_of_isAlphaTGood_half`, and
  `upper_bound_of_half_le_eps`.

## Formalization notes

- Lemma 3.8 and Section 5 omit $\varepsilon < 1/2$; for $\varepsilon \ge 1/2$, `IsAlphaTGood`
  holds vacuously and fails on $K_{m, m}$ (`lemma3_8_false_of_half_le_eps`).
- `Section5.tex:117,150` write $k \le (\log n)^{1/2}$ instead of standing $k \le \log n$.
- `Section5.tex:99` writes $|\mathcal{C}(f)| < (1+\alpha)\mathbb{E}[|\mathcal{C}(f)|]$ for $\ge$.
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped BigOperators unitInterval

/-! ### 1. Discrepancy Counts $X(\mathcal{C})$, $Y(\mathcal{C})$, and $Z(\mathcal{C})$ -/

private lemma card_coverSubmultiset_val {V : Type*} [DecidableEq V]
    (𝒞 : Finset (Finset V)) (W : Finset V) :
    (coverSubmultiset 𝒞.val W).card = (𝒞.filter fun C ↦ W ⊆ C).card := by
  rw [card_coverSubmultiset]; rfl

private lemma natCard_powersetCard_two_filter {V : Type*} [Fintype V]
    (P : Finset V → Prop) [DecidablePred P] :
    Nat.card {e : Finset V // e.card = 2 ∧ P e} =
      ((Finset.univ.powersetCard 2).filter P).card := by
  classical rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun ⟨e, he⟩ ↦ ⟨e, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨subset_univ e, he.1⟩, he.2⟩⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨e, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2,
        (Finset.mem_filter.mp he).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma natCard_subset_univ_eq {V : Type*} [Fintype V] (P : Finset V → Prop) :
    Nat.card {e : Finset V // e ⊆ Finset.univ ∧ P e} = Nat.card {e : Finset V // P e} :=
  Nat.card_congr
    { toFun := fun ⟨e, _, h⟩ ↦ ⟨e, h⟩, invFun := fun ⟨e, h⟩ ↦ ⟨e, subset_univ e, h⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma card_filter_powersetCard_two_eq_zero_iff {V : Type*} [Fintype V]
    (P : Finset V → Prop) [DecidablePred P] :
    ((Finset.univ.powersetCard 2).filter P).card = 0 ↔
      ∀ e : Finset V, e.card = 2 → ¬ P e := by
  classical rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h e he2 ↦ h (Finset.mem_powersetCard.mpr ⟨subset_univ e, he2⟩),
    fun h e he ↦ h e (Finset.mem_powersetCard.mp he).2⟩

/-- Number of edges $e \in E(G)$ covered fewer than $k$ times by `𝒞` (`X(𝒞)` in
`Section5.tex:35`). -/
noncomputable def badEdgesCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (𝒞 : Finset (Finset V)) : ℕ :=
  Nat.card {e : Finset V // e ⊆ Finset.univ ∧
    e.card = 2 ∧ inducedEdges G e = 1 ∧ (coverSubmultiset 𝒞.val e).card < k}

lemma badEdgesCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (𝒞 : Finset (Finset V)) :
    badEdgesCount G k 𝒞 = Nat.card {e : Finset V // e ⊆ Finset.univ ∧
      e.card = 2 ∧ inducedEdges G e = 1 ∧ (coverSubmultiset 𝒞.val e).card < k} := by rfl

/-- Characterization of `badEdgesCount` as a `Finset.filter` over `powersetCard 2`. -/
theorem badEdgesCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (𝒞 : Finset (Finset V)) :
    badEdgesCount G k 𝒞 = ((Finset.univ.powersetCard 2).filter fun e ↦
      inducedEdges G e = 1 ∧ (𝒞.filter fun C ↦ e ⊆ C).card < k).card := by
  rw [badEdgesCount_def, natCard_subset_univ_eq, natCard_powersetCard_two_filter]
  simp only [card_coverSubmultiset_val]

@[simp]
theorem badEdgesCount_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (𝒞 : Finset (Finset V)) :
    badEdgesCount G 0 𝒞 = 0 := by classical rw [badEdgesCount_eq_card_filter]; simp

theorem badEdgesCount_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (𝒞 : Finset (Finset V)) :
    badEdgesCount G k 𝒞 = 0 ↔
      ∀ e : Finset V, e.card = 2 → inducedEdges G e = 1 →
        k ≤ (coverSubmultiset 𝒞.val e).card := by
  classical
  rw [badEdgesCount_eq_card_filter, card_filter_powersetCard_two_eq_zero_iff]
  simp only [not_and, not_lt, card_coverSubmultiset_val]

/-- Number of non-edges $f \in E(\overline{G})$ covered at least $k$ times by `𝒞` (`Y(𝒞)` in
`Section5.tex:37`). -/
noncomputable def badNonEdgesCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (𝒞 : Finset (Finset V)) : ℕ :=
  Nat.card {f : Finset V // f ⊆ Finset.univ ∧
    f.card = 2 ∧ inducedEdges G f = 0 ∧ k ≤ (coverSubmultiset 𝒞.val f).card}

lemma badNonEdgesCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (𝒞 : Finset (Finset V)) :
    badNonEdgesCount G k 𝒞 = Nat.card {f : Finset V // f ⊆ Finset.univ ∧
      f.card = 2 ∧ inducedEdges G f = 0 ∧ k ≤ (coverSubmultiset 𝒞.val f).card} := by rfl

/-- Characterization of `badNonEdgesCount` as a `Finset.filter` over `powersetCard 2`. -/
theorem badNonEdgesCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (𝒞 : Finset (Finset V)) :
    badNonEdgesCount G k 𝒞 = ((Finset.univ.powersetCard 2).filter fun f ↦
      inducedEdges G f = 0 ∧ k ≤ (𝒞.filter fun C ↦ f ⊆ C).card).card := by
  rw [badNonEdgesCount_def, natCard_subset_univ_eq, natCard_powersetCard_two_filter]
  simp only [card_coverSubmultiset_val]

@[simp]
theorem badNonEdgesCount_empty_succ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    badNonEdgesCount G (k + 1) ∅ = 0 := by
  classical rw [badNonEdgesCount_eq_card_filter]; simp

theorem badNonEdgesCount_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (𝒞 : Finset (Finset V)) :
    badNonEdgesCount G k 𝒞 = 0 ↔
      ∀ f : Finset V, f.card = 2 → inducedEdges G f = 0 →
        (coverSubmultiset 𝒞.val f).card < k := by
  classical
  rw [badNonEdgesCount_eq_card_filter, card_filter_powersetCard_two_eq_zero_iff]
  simp only [not_and, not_le, card_coverSubmultiset_val]

/-- Number of non-edges $f \in E(\overline{G})$ covered more than $k \log n$ times by `𝒞`
(`Z(𝒞)` in `Section5.tex:38`). -/
noncomputable def heavyNonEdgesCount {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (𝒞 : Finset (Finset V)) : ℕ :=
  Nat.card {f : Finset V //
    f.card = 2 ∧ inducedEdges G f = 0 ∧
      (k : ℝ) * Real.log (Fintype.card V) < ((coverSubmultiset 𝒞.val f).card : ℝ)}

lemma heavyNonEdgesCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (𝒞 : Finset (Finset V)) :
    heavyNonEdgesCount G k 𝒞 = Nat.card {f : Finset V // f.card = 2 ∧ inducedEdges G f = 0 ∧
      (k : ℝ) * Real.log (Fintype.card V) < ((coverSubmultiset 𝒞.val f).card : ℝ)} := by rfl

/-- Characterization of `heavyNonEdgesCount` as a `Finset.filter` over `powersetCard 2`. -/
theorem heavyNonEdgesCount_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (𝒞 : Finset (Finset V)) :
    heavyNonEdgesCount G k 𝒞 = ((Finset.univ.powersetCard 2).filter fun f ↦ inducedEdges G f = 0 ∧
      (k : ℝ) * Real.log (Fintype.card V) < ((𝒞.filter fun C ↦ f ⊆ C).card : ℝ)).card := by
  rw [heavyNonEdgesCount_def, natCard_powersetCard_two_filter]
  simp only [card_coverSubmultiset_val]

@[simp]
theorem heavyNonEdgesCount_empty {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (k : ℕ) : heavyNonEdgesCount G k ∅ = 0 := by
  classical
  rw [heavyNonEdgesCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ ⟨_, hlt⟩
  have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero] at hlt
  linarith only [hlt, mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg h1)]

theorem heavyNonEdgesCount_eq_zero_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (𝒞 : Finset (Finset V)) :
    heavyNonEdgesCount G k 𝒞 = 0 ↔
      ∀ f : Finset V, f.card = 2 → inducedEdges G f = 0 →
        ((coverSubmultiset 𝒞.val f).card : ℝ) ≤ (k : ℝ) * Real.log (Fintype.card V) := by
  classical
  rw [heavyNonEdgesCount_eq_card_filter, card_filter_powersetCard_two_eq_zero_iff]
  simp only [not_and, not_lt, card_coverSubmultiset_val]

/-! ### 2. Combinatorial Ratios, Asymptotics, and Lower Bounds on $N_1$ -/

private lemma tendsto_log_log_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma eventually_log_rpow_le_mul_rpow (p c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (Real.log n) ^ p ≤ c * (n : ℝ) ^ r := by
  have ho := isLittleO_log_rpow_rpow_atTop p hr
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (ho.bound hc),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    Filter.eventually_ge_atTop 1] with n hbn hlog _
  have hlog' : 1 ≤ Real.log n := hlog
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) p),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) r)] at hbn

private lemma mul_choose_eq_real (a b : ℕ) (hb : 1 ≤ b) :
    (b : ℝ) * (a.choose b : ℝ) = (a : ℝ) * ((a - 1).choose (b - 1) : ℝ) := by
  rcases a with _ | a' <;> rcases b with _ | b' <;> try omega
  · simp
  · exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq a' b').symm :
      (b' + 1) * (a' + 1).choose (b' + 1) = (a' + 1) * a'.choose b')

private lemma choose_two_le_sq_div_two (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have h : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, mul_comm]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
  have hr : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
    exact_mod_cast h.le.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
  linarith only [hr, show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring]

private lemma expectedQuasicliques_eq_mul_edge {n t T : ℕ} (ht : 2 ≤ t) (htn : t ≤ n)
    (hT : 1 ≤ T) :
    expectedQuasicliques n t T = expectedQuasicliquesEdge n t T *
      (((n : ℝ) * ((n : ℝ) - 1)) / ((t : ℝ) * ((t : ℝ) - 1))) *
      ((t.choose 2 : ℝ) / (2 * (T : ℝ))) := by
  change expectedQuasicliquesContaining n t T 0 0 = expectedQuasicliquesContaining n t T 2 1 *
    (((n : ℝ) * ((n : ℝ) - 1)) / ((t : ℝ) * ((t : ℝ) - 1))) * ((t.choose 2 : ℝ) / (2 * (T : ℝ)))
  rw [expectedQuasicliquesContaining_def, expectedQuasicliquesContaining_def,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  simp only [Nat.sub_zero, show Nat.choose 0 2 = 0 by norm_num, show Nat.choose 2 2 = 1 by norm_num,
    Nat.cast_zero, Nat.cast_one, zero_sub]
  have hch_n2 : ((t : ℝ) - 1) * ((n - 1).choose (t - 1) : ℝ) =
      ((n : ℝ) - 1) * ((n - 2).choose (t - 2) : ℝ) := by
    have h1 := mul_choose_eq_real (n - 1) (t - 1) (by omega)
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ t), Nat.sub_sub,
      Nat.cast_one] at h1
  have hch_n : ((t : ℝ) * ((t : ℝ) - 1)) * (n.choose t : ℝ) =
      ((n : ℝ) * ((n : ℝ) - 1)) * ((n - 2).choose (t - 2) : ℝ) := by
    linear_combination ((t : ℝ) - 1) * mul_choose_eq_real n t (by omega) + (n : ℝ) * hch_n2
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < t).ne'
  have ht1 : (t : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ t by exact_mod_cast ht]
  have hch_n_div : (n.choose t : ℝ) = ((n - 2).choose (t - 2) : ℝ) *
      (((n : ℝ) * ((n : ℝ) - 1)) / ((t : ℝ) * ((t : ℝ) - 1))) := by
    rw [mul_div_assoc', eq_div_iff (mul_ne_zero ht0 ht1)]; linarith [hch_n]
  have hch_T_div : ((t.choose 2).choose T : ℝ) =
      ((t.choose 2 - 1).choose (T - 1) : ℝ) * ((t.choose 2 : ℝ) / (T : ℝ)) := by
    rw [mul_div_assoc', eq_div_iff (by exact_mod_cast hT : (0 : ℝ) < T).ne']
    linarith [mul_choose_eq_real (t.choose 2) T hT]
  have hpow : (2 : ℝ) ^ (-(t.choose 2 : ℝ)) =
      (1 / 2 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) - (t.choose 2 : ℝ)) := by
    rw [show (1 : ℝ) - (t.choose 2 : ℝ) = 1 + -(t.choose 2 : ℝ) by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]; ring
  rw [hpow, hch_n_div, hch_T_div]; ring

private lemma mul_expectedQuasicliquesNonEdge_eq {n t T : ℕ} (ht : 2 ≤ t) (hn : 2 ≤ n)
    (hT : 1 ≤ T) (hTs : T ≤ t.choose 2) :
    (T : ℝ) * expectedQuasicliquesNonEdge n t T =
      ((t.choose 2 : ℝ) - (T : ℝ)) * expectedQuasicliquesEdge n t T := by
  change (T : ℝ) * expectedQuasicliquesContaining n t T 2 0 =
    ((t.choose 2 : ℝ) - (T : ℝ)) * expectedQuasicliquesContaining n t T 2 1
  rw [expectedQuasicliquesContaining_def, expectedQuasicliquesContaining_def,
    ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  simp only [Nat.sub_zero, show Nat.choose 2 2 = 1 by norm_num]
  have hch_nat : T * (t.choose 2 - 1).choose T =
      (t.choose 2 - T) * (t.choose 2 - 1).choose (T - 1) := by
    rcases eq_or_lt_of_le hTs with rfl | hTlt
    · simp [Nat.choose_eq_zero_of_lt (by omega : t.choose 2 - 1 < t.choose 2)]
    · have h2 := Nat.choose_succ_right_eq (t.choose 2 - 1) (T - 1)
      rw [show T - 1 + 1 = T by omega, show t.choose 2 - 1 - (T - 1) = t.choose 2 - T by omega]
        at h2; linarith
  have hch_real : (T : ℝ) * ((t.choose 2 - 1).choose T : ℝ) =
      ((t.choose 2 : ℝ) - (T : ℝ)) * ((t.choose 2 - 1).choose (T - 1) : ℝ) := by
    have hcast : ((T * (t.choose 2 - 1).choose T : ℕ) : ℝ) =
        (((t.choose 2 - T) * (t.choose 2 - 1).choose (T - 1) : ℕ) : ℝ) := by exact_mod_cast hch_nat
    push_cast [Nat.cast_sub hTs] at hcast; exact hcast
  linear_combination ((n - 2).choose (t - 2) : ℝ) *
    (2 : ℝ) ^ (((1 : ℕ) : ℝ) - (t.choose 2 : ℝ)) * hch_real

private lemma div_pow_le_choose_of_two_mul {a b : ℕ} (hb : 1 ≤ b) (hba : 2 * b ≤ a) :
    ((a : ℝ) / (4 * (b : ℝ))) ^ b ≤ (a.choose b : ℝ) := by
  have hpos_b : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have ha1 : (a : ℝ) / 2 ≤ ((a + 1 - b : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : b ≤ a + 1)]; push_cast
    linarith [show 2 * (b : ℝ) ≤ (a : ℝ) by exact_mod_cast hba]
  have hbase : (a : ℝ) / (4 * (b : ℝ)) ≤ ((a + 1 - b : ℕ) : ℝ) / (b : ℝ) :=
    (show (a : ℝ) / (4 * (b : ℝ)) = ((a : ℝ) / 2) / (2 * (b : ℝ)) by ring).trans_le
      ((div_le_div_of_nonneg_left (by positivity) hpos_b (by linarith)).trans
        (div_le_div_of_nonneg_right ha1 hpos_b.le))
  calc ((a : ℝ) / (4 * (b : ℝ))) ^ b
      ≤ (((a + 1 - b : ℕ) : ℝ) / (b : ℝ)) ^ b := pow_le_pow_left₀ (by positivity) hbase b
    _ = ((a + 1 - b : ℕ) : ℝ) ^ b / (b : ℝ) ^ b := div_pow _ _ _
    _ ≤ ((a + 1 - b : ℕ) : ℝ) ^ b / (Nat.factorial b : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos b)
          (by exact_mod_cast Nat.factorial_le_pow b)
    _ ≤ (a.choose b : ℝ) := Nat.pow_le_choose (α := ℝ) b a

private lemma expectedQuasicliquesEdge_gt_n_pow_four {n t T : ℕ} {α : ℝ}
    (hn : 4 ≤ n) (ht20 : 20 ≤ t) (ht_sq : (t : ℝ) ≤ 4 * constC * (Real.log n) ^ 2)
    (hsqrt : 32 * constC * (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / 2)
    (ht_floor : (t : ℝ) ≤ constC * α ^ (-2 : ℤ) * Real.log n)
    (hT_eq : T = quasicliqueEdges α t) (hlog_large : 100 ≤ Real.log n) :
    (n : ℝ) ^ 4 < expectedQuasicliquesEdge n t T := by
  let s : ℕ := t.choose 2
  have hs6 : 15 ≤ s :=
    le_trans (by decide : 15 ≤ (6 : ℕ).choose 2) (Nat.choose_le_choose 2 (by omega))
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hs_le_t2 : (s : ℝ) ≤ (t : ℝ) ^ 2 / 2 := choose_two_le_sq_div_two t
  have hT_gt : (1 / 2 + α) * (s : ℝ) - 1 < (T : ℝ) := by
    rw [hT_eq, quasicliqueEdges_def]; exact Nat.sub_one_lt_floor _
  have hT_le : (T : ℝ) ≤ (1 / 2 + α) * (s : ℝ) := by
    rw [hT_eq, quasicliqueEdges_def]
    exact Nat.floor_le (mul_nonneg (by linarith only [hα_pos]) hs_pos.le)
  have hs15r : (15 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs6
  have hT_ge1 : 1 ≤ T := by
    exact_mod_cast (by nlinarith only [hs15r, hT_gt, hα_pos] : (1 : ℝ) < (T : ℝ)).le
  have hT_le_s : T ≤ s := by
    exact_mod_cast (by nlinarith only [hT_le, hα_le, hs_pos] : (T : ℝ) ≤ s)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h2t_le_n : 2 * t ≤ n := by
    have h := Real.rpow_le_self_of_one_le hn_ge1 (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact_mod_cast (by linarith only [ht_sq, hsqrt, h] : 2 * (t : ℝ) ≤ n)
  have hmul : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hpow_choose_n : Real.exp ((1 / 3 : ℝ) * (t : ℝ) * Real.log n) ≤
      ((n - 2).choose (t - 2) : ℝ) := by
    have hn2_ge : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; push_cast
      linarith only [show (4 : ℝ) ≤ n by exact_mod_cast hn]
    have hchoose_base : (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) / (4 * ((t - 2 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) (by exact_mod_cast (by omega : 0 < t - 2)))]
      have h4t : 4 * ((t - 2 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        linarith only [ht_sq, hsqrt, show ((t - 2 : ℕ) : ℝ) ≤ t by exact_mod_cast Nat.sub_le t 2]
      nlinarith only [Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ), hmul, hn2_ge, h4t]
    have hchoose_n : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (t - 2) ≤ ((n - 2).choose (t - 2) : ℝ) :=
      (pow_le_pow_left₀ (Real.rpow_nonneg hn_pos.le _) hchoose_base (t - 2)).trans
        (div_pow_le_choose_of_two_mul (a := n - 2) (b := t - 2) (by omega) (by omega))
    have hexp_n : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ (t - 2) =
        Real.exp ((1 / 2 : ℝ) * ((t - 2 : ℕ) : ℝ) * Real.log n) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]
      congr 1; ring
    have htm2_ge : (2 / 3 : ℝ) * (t : ℝ) ≤ ((t - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ t)]; push_cast
      linarith only [show (6 : ℝ) ≤ t by exact_mod_cast (by omega : 6 ≤ t)]
    exact ((Real.exp_le_exp.mpr (by nlinarith only [htm2_ge, Real.log_nonneg hn_ge1])).trans_eq
      hexp_n.symm).trans hchoose_n
  set m : ℝ := max (1 / (s : ℝ)) α
  have hbin_ent : (2 : ℝ) ^ ((s : ℝ) * (-4 * m ^ 2)) ≤
      (2 : ℝ) ^ ((s : ℝ) * (Real.binEntropy ((T : ℝ) / (s : ℝ)) / Real.log 2 - 1)) := by
    have hdiff : |(T : ℝ) / (s : ℝ) - 1 / 2| ≤ m := by
      have hdiv_le : (T : ℝ) / (s : ℝ) ≤ 1 / 2 + α := (div_le_iff₀ hs_pos).mpr hT_le
      have hdiv_gt : 1 / 2 - 1 / (s : ℝ) < (T : ℝ) / (s : ℝ) := by
        rw [lt_div_iff₀ hs_pos, sub_mul, one_div_mul_cancel hs_pos.ne']
        nlinarith only [hT_gt, hs_pos, hα_pos]
      rw [abs_le]
      exact ⟨by linarith only [hdiv_gt, le_max_left (1 / (s : ℝ)) α],
        by linarith only [hdiv_le, le_max_right (1 / (s : ℝ)) α]⟩
    set β' : ℝ := |(T : ℝ) / (s : ℝ) - 1 / 2|
    have hβ'1 : β' ≤ 1 / 2 :=
      hdiff.trans (max_le ((div_le_iff₀ hs_pos).mpr (by linarith only [hs15r])) hα_le)
    have hsymm : Real.binEntropy ((T : ℝ) / (s : ℝ)) = Real.binEntropy (1 / 2 + β') := by
      rcases le_total ((T : ℝ) / (s : ℝ)) (1 / 2) with hle | hge
      · rw [show 1 / 2 + β' = 1 - (T : ℝ) / (s : ℝ) by
            dsimp [β']; rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring, Real.binEntropy_one_sub]
      · rw [show 1 / 2 + β' = (T : ℝ) / (s : ℝ) by
            dsimp [β']; rw [abs_of_nonneg (sub_nonneg.mpr hge)]; ring]
    rw [hsymm]
    have hexp_le : -4 * m ^ 2 ≤ Real.binEntropy (1 / 2 + β') / Real.log 2 - 1 := by
      linarith only [fact7_4_binEntropy_sub_one_ge (abs_nonneg _) hβ'1,
        show β' ^ 2 ≤ m ^ 2 by nlinarith only [abs_nonneg ((T : ℝ) / (s : ℝ) - 1 / 2), hdiff]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_left hexp_le hs_pos.le)
  have hchoose_s_lb : (1 / (2 * ((s : ℝ) + 1))) * (2 : ℝ) ^ ((s : ℝ) * (-4 * m ^ 2)) ≤
      ((s - 1).choose (T - 1) : ℝ) * (2 : ℝ) ^ (1 - (s : ℝ)) := by
    have hch_ratio : ((s - 1).choose (T - 1) : ℝ) * (2 : ℝ) ^ (1 - (s : ℝ)) =
        2 * ((T : ℝ) / (s : ℝ)) * ((s.choose T : ℝ) / (2 : ℝ) ^ s) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast]
      field_simp [hs_pos.ne']; linarith only [mul_choose_eq_real s T hT_ge1]
    rw [hch_ratio]
    have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith only [hs_pos]
    have h1 := le_trans (mul_le_mul_of_nonneg_left hbin_ent (div_nonneg zero_le_one hs1_pos.le))
      (fact7_3_choose_entropy (s := s) (j := T) (by omega) hT_le_s)
    have h2T_ge : (1 / 2 : ℝ) ≤ 2 * ((T : ℝ) / (s : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hs_pos]; nlinarith only [hT_gt, hα_pos, hs15r]
    rw [show (1 / (2 * ((s : ℝ) + 1))) * (2 : ℝ) ^ ((s : ℝ) * (-4 * m ^ 2)) =
        (1 / 2 : ℝ) * ((1 / ((s : ℝ) + 1)) * (2 : ℝ) ^ ((s : ℝ) * (-4 * m ^ 2))) by
        field_simp [hs1_pos.ne']]
    exact mul_le_mul h2T_ge h1 (by positivity) (by positivity)
  have h2pow_lb : Real.exp (-4 * Real.log 2 - (1 / 50 : ℝ) * (t : ℝ) * Real.log n) ≤
      (2 : ℝ) ^ ((s : ℝ) * (-4 * m ^ 2)) := by
    have hm_sq : m ^ 2 ≤ (1 / (s : ℝ)) ^ 2 + α ^ 2 := by
      rcases le_total (1 / (s : ℝ)) α with h | h <;>
        [rw [show m = α from max_eq_right h]; rw [show m = 1 / (s : ℝ) from max_eq_left h]] <;>
        nlinarith only [sq_nonneg (1 / (s : ℝ)), sq_nonneg α]
    have h1s : (s : ℝ) * (4 * (1 / (s : ℝ)) ^ 2) ≤ 4 := by
      rw [show (s : ℝ) * (4 * (1 / (s : ℝ)) ^ 2) = 4 / (s : ℝ) by field_simp [hs_pos.ne']]
      exact div_le_self (by norm_num) (by exact_mod_cast (by omega : 1 ≤ s))
    have hα2t : α ^ 2 * (t : ℝ) ≤ constC * Real.log n :=
      (mul_le_mul_of_nonneg_left ht_floor (sq_nonneg α)).trans_eq
        (by rw [zpow_neg, zpow_two, ← sq]; field_simp [hα_pos.ne'])
    have h2 : (s : ℝ) * (4 * α ^ 2) ≤ 2 * constC * (t : ℝ) * Real.log n := by
      have hmul := mul_le_mul_of_nonneg_left hα2t (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht_pos.le)
      nlinarith only [hs_le_t2, hmul, sq_nonneg α]
    have hmax_sq : (s : ℝ) * (4 * m ^ 2) ≤ 4 + 2 * constC * (t : ℝ) * Real.log n := by
      linarith only [h1s, h2, mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm_sq (by norm_num : (0 : ℝ) ≤ 4)) hs_pos.le]
    have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by
      linarith only [hmax_sq] : -(4 + 2 * constC * (t : ℝ) * Real.log n) ≤ (s : ℝ) * (-4 * m ^ 2))
    refine le_trans (le_of_eq ?_) hmono
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      show Real.log 2 * -(4 + 2 * constC * (t : ℝ) * Real.log n) =
        -4 * Real.log 2 - 2 * (constC * Real.log 2) * (t : ℝ) * Real.log n by ring,
      constC_mul_log_two]; congr 1; ring
  have hN1_eq : expectedQuasicliquesEdge n t T = ((n - 2).choose (t - 2) : ℝ) *
      (((s - 1).choose (T - 1) : ℝ) * (2 : ℝ) ^ (1 - (s : ℝ))) := by
    change expectedQuasicliquesContaining n t T 2 1 = _
    rw [expectedQuasicliquesContaining_def, ite_eq_right_iff.mpr (by omega)]
    simp only [show Nat.choose 2 2 = 1 by norm_num, Nat.cast_one]
    change _ = ((n - 2).choose (t - 2) : ℝ) *
      (((t.choose 2 - 1).choose (T - 1) : ℝ) * (2 : ℝ) ^ (1 - (t.choose 2 : ℝ))); ring
  have hs1_le_n2 : 2 * ((s : ℝ) + 1) ≤ (n : ℝ) ^ 2 := by
    have h1 : (t : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by linarith only [ht_sq, hsqrt]
    have h2 : (t : ℝ) ^ 2 ≤ (n : ℝ) := by
      nlinarith only [h1, hmul, (Nat.cast_nonneg t : (0 : ℝ) ≤ (t : ℝ)),
        Real.rpow_nonneg hn_pos.le (1 / 2 : ℝ)]
    nlinarith only [h2, show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn, hs_le_t2]
  have hprod_ge : Real.exp ((1 / 3 : ℝ) * (t : ℝ) * Real.log n - 4 * Real.log 2 -
      (1 / 50 : ℝ) * (t : ℝ) * Real.log n) / (n : ℝ) ^ 2 ≤ expectedQuasicliquesEdge n t T := by
    rw [hN1_eq]
    have hs1_pos : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by linarith only [hs_pos]
    have hsec := (mul_le_mul (one_div_le_one_div_of_le hs1_pos hs1_le_n2) h2pow_lb
      (Real.exp_pos _).le (div_nonneg zero_le_one hs1_pos.le)).trans hchoose_s_lb
    rw [show Real.exp ((1 / 3 : ℝ) * (t : ℝ) * Real.log n - 4 * Real.log 2 -
          (1 / 50 : ℝ) * (t : ℝ) * Real.log n) / (n : ℝ) ^ 2 =
        Real.exp ((1 / 3 : ℝ) * (t : ℝ) * Real.log n) * ((1 / (n : ℝ) ^ 2) *
          Real.exp (-4 * Real.log 2 - (1 / 50 : ℝ) * (t : ℝ) * Real.log n)) by
      rw [div_eq_mul_inv, one_div ((n : ℝ) ^ 2), mul_left_comm (Real.exp _), ← Real.exp_add,
        mul_comm ((n : ℝ) ^ 2)⁻¹]; congr 2; ring]
    exact mul_le_mul hpow_choose_n hsec (by positivity) (Nat.cast_nonneg _)
  have hn6_lt : (n : ℝ) ^ 6 < Real.exp ((1 / 3 : ℝ) * (t : ℝ) * Real.log n - 4 * Real.log 2 -
      (1 / 50 : ℝ) * (t : ℝ) * Real.log n) := by
    rw [show (n : ℝ) ^ 6 = Real.exp (6 * Real.log n) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]; simp, Real.exp_lt_exp]
    have hlog2_lt : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
      (by linarith only [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    nlinarith only [show (20 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht20, hlog_large, hlog2_lt]
  exact ((lt_div_iff₀ (sq_pos_of_pos hn_pos)).mpr (by
    linarith only [hn6_lt, show (n : ℝ) ^ 4 * (n : ℝ) ^ 2 = (n : ℝ) ^ 6 by ring])).trans_le hprod_ge

/-! ### 3. Independent Bernoulli Subset Sampling Helpers -/

private noncomputable def randSubset {V : Type*} (𝒬 : Finset (Finset V))
    (ω : 𝒬 → ℕ) : Finset (Finset V) := by
  classical exact (Finset.univ.filter fun Q : 𝒬 ↦ ω Q = 1).image Subtype.val

private lemma randSubset_subset {V : Type*} (𝒬 : Finset (Finset V)) (ω : 𝒬 → ℕ) :
    randSubset 𝒬 ω ⊆ 𝒬 := by
  classical
  intro C hC; dsimp [randSubset] at hC
  rcases Finset.mem_image.mp hC with ⟨Q, _, rfl⟩; exact Q.2

private lemma card_randSubset_eq {V : Type*} (𝒬 : Finset (Finset V)) (ω : 𝒬 → ℕ) :
    (randSubset 𝒬 ω).card = ((Finset.univ : Finset 𝒬).filter fun Q ↦ ω Q = 1).card := by
  classical exact Finset.card_image_of_injective _ Subtype.val_injective

private lemma card_filter_randSubset_eq {V : Type*} [DecidableEq V] (𝒬 : Finset (Finset V))
    (ω : 𝒬 → ℕ) (U : Finset V) :
    ((randSubset 𝒬 ω).filter fun C ↦ U ⊆ C).card =
      ((Finset.univ.filter fun Q : 𝒬 ↦ U ⊆ Q.1).filter fun Q ↦ ω Q = 1).card := by
  classical
  rw [show (randSubset 𝒬 ω).filter (fun C ↦ U ⊆ C) =
        ((Finset.univ.filter fun Q : 𝒬 ↦ U ⊆ Q.1).filter fun Q ↦ ω Q = 1).image Subtype.val
      from by
        ext C
        simp only [randSubset, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨Q, hQ, hC⟩, hU⟩ ↦ ⟨Q, ⟨hC.symm ▸ hU, hQ⟩, hC⟩,
          fun ⟨Q, ⟨hU, hQ⟩, hC⟩ ↦ ⟨⟨Q, hQ, hC⟩, hC ▸ hU⟩⟩,
    Finset.card_image_of_injective _ Subtype.val_injective]

private lemma card_filter_quasicliques_coe_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℝ) (t : ℕ) (U : Finset V) :
    (Finset.univ.filter fun Q : (quasicliques G α t) ↦ U ⊆ Q.1).card =
      (quasicliquesContaining G α t U).card := by
  refine Finset.card_bij (fun Q _ ↦ Q.1)
    (fun Q hQ ↦ mem_quasicliquesContaining_iff.mpr ⟨Q.2, (Finset.mem_filter.mp hQ).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun Q hQ ↦ ?_
  rcases mem_quasicliquesContaining_iff.mp hQ with ⟨hQ1, hU⟩
  exact ⟨⟨Q, hQ1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩, rfl⟩

private lemma hasLaw_indicator_pi_bernoulli {ι : Type*} [Fintype ι] (q : unitInterval) (i : ι) :
    HasLaw (fun ω : ι → ℕ ↦ if ω i = 1 then (1 : ℕ) else 0)
      Ber((1 : ℕ), 0, q) (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, q)) := by
  have hev := hasLaw_eval_pi_bernoulliMeasure (ι := ι) q i
  let g : ℕ → ℕ := fun k ↦ if k = 1 then 1 else 0
  have hg_meas : Measurable g := measurable_of_countable g
  refine ⟨(hg_meas.comp hev.aemeasurable.measurable_mk).aemeasurable.congr ?_, ?_⟩
  · filter_upwards [hev.aemeasurable.ae_eq_mk] with ω hω
    change g (hev.aemeasurable.mk _ ω) = g (ω i); rw [← hω]
  · change Measure.map (g ∘ fun ω : ι → ℕ ↦ ω i) _ = _
    rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hev.aemeasurable, hev.map_eq]
    refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
    rw [map_measureReal_apply hg_meas (measurableSet_singleton k)]
    have h11 : Ber((1 : ℕ), 0, q).real {1} = (q : ℝ) :=
      bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl (by simp)
    match k with
    | 0 =>
      rw [bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton 0) (by simp) rfl,
        show g ⁻¹' {0} = ({1} : Set ℕ)ᶜ by ext m; simp [g],
        measureReal_compl (measurableSet_singleton 1), probReal_univ, h11]
    | 1 => rw [h11, show g ⁻¹' {1} = {1} by ext m; simp [g], h11]
    | k + 2 =>
      rw [bernoulliMeasure_real_apply_of_notMem_of_notMem q (measurableSet_singleton (k + 2))
          (by simp) (by simp),
        show g ⁻¹' {k + 2} = ∅ by ext m; by_cases hm : m = 1 <;> simp [g, hm],
        measureReal_empty]

private lemma hasLaw_card_filter_pi_bernoulli {ι : Type*} [Fintype ι] (q : unitInterval)
    (S : Finset ι) :
    HasLaw (fun ω : ι → ℕ ↦ (S.filter fun i ↦ ω i = 1).card)
      Bin(S.card, q) (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, q)) := by
  have hind0 := (iIndepFun_eval_pi_bernoulliMeasure (ι := ι) q).comp
    (fun _ k ↦ if k = 1 then (1 : ℕ) else 0) (fun _ ↦ measurable_of_countable _)
  have hlaw := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (hind0.precomp Subtype.val_injective : iIndepFun (fun (i : S) (ω : ι → ℕ) ↦
      if ω i.1 = 1 then (1 : ℕ) else 0) (Measure.pi fun _ : ι ↦ Ber((1 : ℕ), 0, q)))
    fun i ↦ hasLaw_indicator_pi_bernoulli q i.1
  rw [Fintype.card_coe] at hlaw
  rwa [show (fun ω : ι → ℕ ↦ (S.filter fun i ↦ ω i = 1).card) =
    fun ω : ι → ℕ ↦ ∑ i : S, if ω i.1 = 1 then (1 : ℕ) else 0 from
    funext fun ω ↦ by rw [Finset.card_filter, ← Finset.sum_coe_sort S]]

private lemma measurable_pi_bernoulli_card_filter {ι : Type*} (S : Finset ι) :
    Measurable (fun ω : ι → ℕ ↦ (S.filter fun i ↦ ω i = 1).card) := by
  rw [show (fun ω : ι → ℕ ↦ (S.filter fun i ↦ ω i = 1).card) =
      fun ω ↦ ∑ i ∈ S, if ω i = 1 then (1 : ℕ) else 0 from funext fun ω ↦ Finset.card_filter _ _]
  exact Finset.measurable_fun_sum S fun i _ ↦
    (measurable_of_countable (fun k : ℕ ↦ if k = 1 then (1 : ℕ) else 0)).comp
      (measurable_pi_apply i)

private lemma randSubset_filter_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℝ) (t : ℕ) (U : Finset V) :
    (fun ω : quasicliques G α t → ℕ ↦
        ((randSubset (quasicliques G α t) ω).filter fun C ↦ U ⊆ C).card) =
      fun ω ↦ ((Finset.univ.filter fun Q : quasicliques G α t ↦ U ⊆ Q.1).filter
        fun Q ↦ ω Q = 1).card :=
  funext fun ω ↦ card_filter_randSubset_eq _ ω U

private lemma hasLaw_randSubset_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℝ) (t : ℕ) (q_unit : unitInterval) (U : Finset V) :
    HasLaw (fun ω : quasicliques G α t → ℕ ↦ ((randSubset (quasicliques G α t) ω).filter
      fun C ↦ U ⊆ C).card) Bin((quasicliquesContaining G α t U).card, q_unit)
      (Measure.pi fun _ : quasicliques G α t ↦ Ber((1 : ℕ), 0, q_unit)) := by
  rw [randSubset_filter_card, ← card_filter_quasicliques_coe_eq G α t U]
  exact hasLaw_card_filter_pi_bernoulli q_unit _

private lemma measurable_randSubset_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (α : ℝ) (t : ℕ) (U : Finset V) :
    Measurable (fun ω : quasicliques G α t → ℕ ↦
      ((randSubset (quasicliques G α t) ω).filter fun C ↦ U ⊆ C).card) := by
  rw [randSubset_filter_card]; exact measurable_pi_bernoulli_card_filter _

private lemma markov_card_filter_quarter {ι κ : Type*} (P : Measure (ι → ℕ))
    [IsProbabilityMeasure P] (E : Finset κ) (Q : κ → (ι → ℕ) → Prop)
    [∀ e ω, Decidable (Q e ω)] (hm : ∀ e ∈ E, MeasurableSet {ω : ι → ℕ | Q e ω})
    {c : ℝ} (hc : 0 < c) (hlt : ∑ e ∈ E, P.real {ω | Q e ω} < c / 4) :
    P.real {ω | c ≤ ((E.filter fun e ↦ Q e ω).card : ℝ)} < 1 / 4 := by
  classical
  have hfun : (fun ω : ι → ℕ ↦ ((E.filter fun e ↦ Q e ω).card : ℝ)) =
      fun ω ↦ ∑ e ∈ E, ({ω' : ι → ℕ | Q e ω'}).indicator (1 : (ι → ℕ) → ℝ) ω := by
    ext ω; rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : Q e ω <;> simp [h]
  have hint_sum : Integrable (fun ω ↦ ((E.filter fun e ↦ Q e ω).card : ℝ)) P := by
    rw [hfun]
    exact integrable_finsetSum E fun e he ↦ (integrable_const (1 : ℝ)).indicator (hm e he)
  have hint : ∫ ω, ((E.filter fun e ↦ Q e ω).card : ℝ) ∂P = ∑ e ∈ E, P.real {ω | Q e ω} := by
    rw [hfun, integral_finsetSum]
    · exact Finset.sum_congr rfl fun e he ↦ integral_indicator_one (hm e he)
    · exact fun e he ↦ (integrable_const (1 : ℝ)).indicator (hm e he)
  have hm_ge := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hint_sum c
  rw [hint] at hm_ge; nlinarith

private lemma markov_powersetCard_quarter {V : Type*} [Fintype V] {ι : Type*}
    (P : Measure (ι → ℕ)) [IsProbabilityMeasure P] (E : Finset (Finset V))
    (hE : E ⊆ Finset.univ.powersetCard 2) (Q : Finset V → (ι → ℕ) → Prop)
    [∀ e ω, Decidable (Q e ω)] (hm : ∀ e ∈ E, MeasurableSet {ω : ι → ℕ | Q e ω})
    {b : ℝ} (hb : 0 < b) (hpt : ∀ e ∈ E, P.real {ω | Q e ω} < 2 * b)
    (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ)) :
    P.real {ω | 4 * (Fintype.card V : ℝ) ^ 2 * b ≤ ((E.filter fun e ↦ Q e ω).card : ℝ)} <
      1 / 4 := by
  refine markov_card_filter_quarter P E Q hm
    (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hn_pos)) hb) ?_
  rcases E.eq_empty_or_nonempty with rfl | hE_ne
  · rw [Finset.sum_empty]
    exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hn_pos)) hb) (by norm_num)
  · have hE_card : (E.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 2 := by
      have h1 := Finset.card_le_card hE; rw [Finset.card_powersetCard, Finset.card_univ] at h1
      exact (Nat.cast_le.mpr h1).trans (choose_two_le_sq_div_two (Fintype.card V))
    exact (Finset.sum_lt_sum_of_nonempty hE_ne hpt).trans_le (by
      rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith only [hE_card, hb])

private lemma prob_exists_of_four_lt_quarter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (A B C D : Set Ω)
    (hA : P.real A < 1 / 4) (hB : P.real B < 1 / 4) (hC : P.real C < 1 / 4)
    (hD : P.real D < 1 / 4) : ∃ ω : Ω, ω ∉ A ∧ ω ∉ B ∧ ω ∉ C ∧ ω ∉ D := by
  by_contra hall; push Not at hall
  have huniv : Set.univ ⊆ A ∪ (B ∪ (C ∪ D)) := fun ω _ ↦
    or_iff_not_imp_left.mpr fun h1 ↦ or_iff_not_imp_left.mpr fun h2 ↦
      or_iff_not_imp_left.mpr fun h3 ↦ hall ω h1 h2 h3
  have h1 : (1 : ℝ) ≤ P.real (A ∪ (B ∪ (C ∪ D))) := by
    rw [← probReal_univ (μ := P)]; exact measureReal_mono huniv (measure_ne_top _ _)
  linarith only [h1, measureReal_union_le (μ := P) A (B ∪ (C ∪ D)),
    measureReal_union_le (μ := P) B (C ∪ D), measureReal_union_le (μ := P) C D, hA, hB, hC, hD]

/-! ### 4. Proposition 5.1, Alteration Construction, and Lemma 3.8 -/

private lemma M_lower_bound {n k : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hk_ge1 : 1 ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ Real.log n) (hlog_pos : 0 < Real.log n) :
    (n : ℝ) ^ 2 / (constC ^ 2 * (Real.log n) ^ 3) ≤
      (n : ℝ) ^ 2 / (constC ^ 2 * (k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2) := by
  have hk_pow : (k : ℝ) ^ (1 - 4 * ε) ≤ Real.log n :=
    ((Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith only [hε0])).trans_eq
      (Real.rpow_one _)).trans hk_hi
  refine div_le_div_of_nonneg_left (sq_nonneg _)
    (mul_pos (mul_pos (pow_pos constC_pos 2) (Real.rpow_pos_of_pos (by linarith) _))
      (pow_pos hlog_pos 2)) ?_
  nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk_pow
    (sq_nonneg (Real.log n))) (sq_nonneg constC)]

private lemma upperBound_threshold (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n →
      10000 ≤ Real.log n ∧ 100 ≤ Real.log (Real.log n) ∧ 100 ≤ constC * Real.log n ∧
      100 ≤ (Real.log (Real.log n)) ^ (((1 / 2 : ℝ) - ε) / ε) ∧
      32 * constC * (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) * Real.log (Real.log n) + Real.log 10 ≤ constA * (Real.log n) ^ (2 * ε) ∧
      100 ≤ n ∧
      constC ^ 2 * (Real.log n) ^ 3 * (48 * Real.log 8 + 1) ≤ (3 / 4 : ℝ) * (n : ℝ) ^ 2 := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h3 : ∀ᶠ n : ℕ in atTop, 100 ≤ constC * Real.log n := by
    filter_upwards [hlog_atTop.eventually_ge_atTop (100 / constC)] with n hn
    linarith only [mul_le_mul_of_nonneg_left hn constC_pos.le, mul_div_cancel₀ 100 constC_pos.ne']
  have h5 : ∀ᶠ n : ℕ in atTop, 32 * constC * (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    filter_upwards [eventually_log_rpow_le_mul_rpow 2 (1 / (32 * constC)) (1 / 2)
      (div_pos one_pos (mul_pos (by norm_num) constC_pos)) (by norm_num)] with n hn
    rw [Real.rpow_two] at hn
    have hm := mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) constC_pos.le)
    rwa [← mul_assoc, mul_one_div_cancel (mul_ne_zero (by norm_num) constC_pos.ne'), one_mul] at hm
  have h6 : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (Real.log n) + Real.log 10 ≤ constA * (Real.log n) ^ (2 * ε) := by
    have ha : ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) * Real.log (Real.log n) ≤ (constA / 2) * (Real.log n) ^ (2 * ε) := by
      have ho := isLittleO_log_rpow_rpow_atTop 1 (by linarith only [hε0] : 0 < 2 * ε)
      filter_upwards [hlog_atTop.eventually (ho.bound constA_pos),
        tendsto_log_log_atTop.eventually_ge_atTop 1, hlog_atTop.eventually_ge_atTop 1] with n
        hbn hll hln
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith only [hll]) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith only [hln]) _), Real.rpow_one] at hbn
      linarith only [hbn]
    have hb : ∀ᶠ n : ℕ in atTop, Real.log 10 ≤ (constA / 2) * (Real.log n) ^ (2 * ε) := by
      filter_upwards [((tendsto_rpow_atTop (by linarith only [hε0] : 0 < 2 * ε)).comp
        hlog_atTop).eventually_ge_atTop (2 * Real.log 10 / constA)] with n hn
      have hm := mul_le_mul_of_nonneg_left (hn : _ ≤ (Real.log n) ^ (2 * ε))
        (div_nonneg constA_pos.le (by norm_num : (0 : ℝ) ≤ 2))
      rwa [show (constA / 2) * (2 * Real.log 10 / constA) = Real.log 10 by
        field_simp [constA_pos.ne']] at hm
    filter_upwards [ha, hb] with n hna hnb; linarith only [hna, hnb]
  have h8 : ∀ᶠ n : ℕ in atTop,
      constC ^ 2 * (Real.log n) ^ 3 * (48 * Real.log 8 + 1) ≤ (3 / 4 : ℝ) * (n : ℝ) ^ 2 := by
    let D : ℝ := constC ^ 2 * (48 * Real.log 8 + 1)
    have hD_pos : 0 < D := mul_pos (pow_pos constC_pos 2)
      (by linarith only [Real.log_pos (by norm_num : (1 : ℝ) < 8)])
    filter_upwards [eventually_log_rpow_le_mul_rpow 3 ((3 / 4 : ℝ) / D) 2
      (div_pos (by norm_num) hD_pos) (by norm_num)] with n hn
    rw [show (Real.log n) ^ (3 : ℝ) = (Real.log n) ^ 3 from Real.rpow_natCast _ 3,
      Real.rpow_two] at hn
    have hm := mul_le_mul_of_nonneg_left hn hD_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ hD_pos.ne'] at hm
    linarith only [hm, show constC ^ 2 * (Real.log n) ^ 3 * (48 * Real.log 8 + 1) =
      D * (Real.log n) ^ 3 by dsimp [D]; ring]
  have h4 : ∀ᶠ n : ℕ in atTop, 100 ≤ (Real.log (Real.log n)) ^ (((1 / 2 : ℝ) - ε) / ε) :=
    ((tendsto_rpow_atTop (div_pos (by linarith only [hε1] : 0 < (1 / 2 : ℝ) - ε) hε0)).comp
      tendsto_log_log_atTop).eventually_ge_atTop 100
  exact Filter.eventually_atTop.mp
    ((hlog_atTop.eventually_ge_atTop 10000).and ((tendsto_log_log_atTop.eventually_ge_atTop 100).and
      (h3.and (h4.and (h5.and (h6.and ((Filter.eventually_ge_atTop 100).and h8)))))))

private lemma prop5_1_probX {V : Type*} [Fintype V] (G : SimpleGraph V) (k t : ℕ)
    {ε α : ℝ} (hα_pos : 0 < α) (hα_le_100 : α ≤ 1 / 100) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hα2k : α ^ 2 * (k : ℝ) = (k : ℝ) ^ (2 * ε)) (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ))
    (herr_le : (Fintype.card V : ℝ) ^ (-constA * α ^ 2) ≤ α / 10)
    (hN1_pos : 0 < expectedQuasicliquesEdge (Fintype.card V) t (quasicliqueEdges α t))
    (q_unit : unitInterval)
    (hq_eq : (q_unit : ℝ) =
      (k : ℝ) * (1 + α) / expectedQuasicliquesEdge (Fintype.card V) t (quasicliqueEdges α t))
    (hgood_e : ∀ U : Finset V, U.card = 2 → inducedEdges G U = 1 →
      InPM ((quasicliquesContaining G α t U).card : ℝ)
        (expectedQuasicliquesEdge (Fintype.card V) t (quasicliqueEdges α t))
        ((Fintype.card V : ℝ) ^ (-constA * α ^ 2) *
          expectedQuasicliquesEdge (Fintype.card V) t (quasicliqueEdges α t))) :
    (Measure.pi fun _ : quasicliques G α t ↦ Ber((1 : ℕ), 0, q_unit)).real
      {ω | 4 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ (2 * ε) / 27)) ≤
        (badEdgesCount G k (randSubset (quasicliques G α t) ω) : ℝ)} < 1 / 4 := by
  classical
  set n : ℕ := Fintype.card V; set N₁ : ℝ := expectedQuasicliquesEdge n t (quasicliqueEdges α t)
  set q : ℝ := (q_unit : ℝ); let 𝒬 : Finset (Finset V) := quasicliques G α t
  let P : Measure (𝒬 → ℕ) := Measure.pi fun _ : 𝒬 ↦ Ber((1 : ℕ), 0, q_unit)
  let E_edges := (Finset.univ.powersetCard 2).filter fun e ↦ inducedEdges G e = 1
  have hq_pos : 0 < q := by rw [hq_eq]; exact div_pos (mul_pos hk_pos (by linarith)) hN1_pos
  rw [show {ω : 𝒬 → ℕ | 4 * (n : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ (2 * ε) / 27)) ≤
        (badEdgesCount G k (randSubset 𝒬 ω) : ℝ)} =
      {ω : 𝒬 → ℕ | 4 * (n : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ (2 * ε) / 27)) ≤
        ((E_edges.filter fun e ↦ ((randSubset 𝒬 ω).filter fun C ↦ e ⊆ C).card < k).card : ℝ)}
    from by ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, badEdgesCount_eq_card_filter,
      Finset.filter_filter]]
  refine markov_powersetCard_quarter P E_edges (Finset.filter_subset _ _)
    (fun e ω ↦ ((randSubset 𝒬 ω).filter fun C ↦ e ⊆ C).card < k) (fun e _ ↦
      (measurable_randSubset_filter G α t e) (MeasurableSet.of_discrete (s := {m : ℕ | m < k})))
    (Real.exp_pos _) (fun e he ↦ ?_) hn_pos
  rcases Finset.mem_filter.mp he with ⟨he_p, he1⟩
  have hge_e := (inPM_iff.mp (hgood_e e (Finset.mem_powersetCard.mp he_p).2 he1)).1
  set μ_e : ℝ := q * ((quasicliquesContaining G α t e).card : ℝ)
  have hμ_ge_half : (1 + α / 2) * (k : ℝ) ≤ μ_e := by
    have h1 : (1 - α / 10) * N₁ ≤ ((quasicliquesContaining G α t e).card : ℝ) := by
      linarith only [hge_e, mul_le_mul_of_nonneg_right herr_le hN1_pos.le]
    have heq : q * ((1 - α / 10) * N₁) = (1 - α / 10) * (1 + α) * (k : ℝ) := by
      rw [hq_eq]; field_simp [hN1_pos.ne']
    nlinarith only [mul_le_mul_of_nonneg_left h1 hq_pos.le, heq, mul_le_mul_of_nonneg_right
      (by nlinarith only [hα_pos, hα_le_100] : (1 + α / 2) ≤ (1 - α / 10) * (1 + α)) hk_pos.le]
  have hk_le_ch : (k : ℝ) ≤ (1 - α / 3) * μ_e :=
    (le_mul_of_one_le_left hk_pos.le (by nlinarith only [hα_pos, hα_le_100] :
      1 ≤ (1 - α / 3) * (1 + α / 2))).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hμ_ge_half (by linarith only [hα_le_100]))
  have hsub_ev : {ω | ((randSubset 𝒬 ω).filter fun C ↦ e ⊆ C).card < k} ⊆
      {ω | (α / 3) * μ_e ≤ |(((randSubset 𝒬 ω).filter fun C ↦ e ⊆ C).card : ℝ) - μ_e|} :=
    fun ω hω ↦ by
      have hωr : (((randSubset 𝒬 ω).filter fun C ↦ e ⊆ C).card : ℝ) < k := by exact_mod_cast hω
      rw [Set.mem_ofPred_eq, le_abs]; right; linarith only [hωr, hk_le_ch]
  have hch := binomial_chernoff_two_sided (hasLaw_randSubset_filter G α t q_unit e)
    (by linarith only [hα_pos] : 0 < α / 3) (by linarith only [hα_le_100] : α / 3 < 1)
  have hexp_le : -((k : ℝ) ^ (2 * ε) / 27) ≥ -((α / 3) ^ 2 * μ_e / 3) := by
    have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith only [hμ_ge_half, hα_pos, hk_pos] : (k : ℝ) ≤ μ_e) (sq_nonneg (α / 3)))
      (by norm_num : (0 : ℝ) ≤ 3)
    linarith only [hmul, show (α / 3) ^ 2 * (k : ℝ) / 3 = (k : ℝ) ^ (2 * ε) / 27 by
      linear_combination hα2k / 27]
  exact ((measureReal_mono hsub_ev (measure_ne_top _ _)).trans_lt hch).trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))

private lemma prop5_1_muF_bounds {V : Type*} [Fintype V] (G : SimpleGraph V) (k t : ℕ)
    {α : ℝ} (ht2 : 2 ≤ t) (htn : t ≤ Fintype.card V) (hα_pos : 0 < α) (hα_le_100 : α ≤ 1 / 100)
    (hk_pos : (0 : ℝ) < (k : ℝ)) (hs_pos : (0 : ℝ) < (t.choose 2 : ℝ))
    (hT_ge1 : 1 ≤ quasicliqueEdges α t)
    (hT_le : (quasicliqueEdges α t : ℝ) ≤ (1 / 2 + α) * (t.choose 2 : ℝ))
    (hT_ge_99 : (1 / 2 + (99 / 100 : ℝ) * α) * (t.choose 2 : ℝ) ≤ (quasicliqueEdges α t : ℝ))
    (herr_le : (Fintype.card V : ℝ) ^ (-constA * α ^ 2) ≤ α / 10)
    (hN1_pos : 0 < expectedQuasicliquesEdge (Fintype.card V) t (quasicliqueEdges α t)) (q : ℝ)
    (hq_eq : q =
      (k : ℝ) * (1 + α) / expectedQuasicliquesEdge (Fintype.card V) t (quasicliqueEdges α t))
    (hgood_f : ∀ U : Finset V, U.card = 2 → inducedEdges G U = 0 →
      InPM ((quasicliquesContaining G α t U).card : ℝ)
        (expectedQuasicliquesNonEdge (Fintype.card V) t (quasicliqueEdges α t))
        ((Fintype.card V : ℝ) ^ (-constA * α ^ 2) *
          expectedQuasicliquesNonEdge (Fintype.card V) t (quasicliqueEdges α t))) :
    ∀ f : Finset V, f.card = 2 → inducedEdges G f = 0 →
      (1 / 2 : ℝ) * (k : ℝ) ≤ q * ((quasicliquesContaining G α t f).card : ℝ) ∧
        q * ((quasicliquesContaining G α t f).card : ℝ) ≤ (1 - 2 * α) * (k : ℝ) := by
  set n : ℕ := Fintype.card V; set s : ℕ := t.choose 2; set T : ℕ := quasicliqueEdges α t
  set N₁ : ℝ := expectedQuasicliquesEdge n t T; set N₂ : ℝ := expectedQuasicliquesNonEdge n t T
  have hT_le_s : T ≤ s := by
    exact_mod_cast (by nlinarith only [hT_le, hα_le_100, hs_pos] : (T : ℝ) ≤ s)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_ge1
  have hq_pos : 0 < q := by rw [hq_eq]; exact div_pos (mul_pos hk_pos (by linarith)) hN1_pos
  have hN2_rel : (T : ℝ) * N₂ = ((s : ℝ) - (T : ℝ)) * N₁ :=
    mul_expectedQuasicliquesNonEdge_eq ht2 (by omega) hT_ge1 hT_le_s
  have hN2_nonneg : 0 ≤ N₂ := nonneg_of_mul_nonneg_right (by
    rw [hN2_rel]; exact mul_nonneg (by nlinarith only [hT_le, hα_le_100, hs_pos]) hN1_pos.le) hT_pos
  have hqN2 : q * N₂ = (k : ℝ) * (1 + α) * (((s : ℝ) - (T : ℝ)) / (T : ℝ)) := by
    rw [hq_eq]; field_simp [hN1_pos.ne', hT_pos.ne']; rw [mul_comm N₂ (T : ℝ), hN2_rel]; ring
  have hratio_lo : (9 / 10 : ℝ) ≤ ((s : ℝ) - (T : ℝ)) / (T : ℝ) := by
    rw [le_div_iff₀ hT_pos]; nlinarith only [hT_le, hα_le_100, hs_pos]
  have hden_pos : 0 < 1 / 2 + (99 / 100 : ℝ) * α := by linarith only [hα_pos]
  have hratio_hi : ((s : ℝ) - (T : ℝ)) / (T : ℝ) ≤
      (1 / 2 - (99 / 100 : ℝ) * α) / (1 / 2 + (99 / 100 : ℝ) * α) := by
    rw [div_le_div_iff₀ hT_pos hden_pos]
    have h1 := mul_le_mul_of_nonneg_right (by linarith only [hT_ge_99] :
      (s : ℝ) - (T : ℝ) ≤ (1 / 2 - (99 / 100 : ℝ) * α) * (s : ℝ)) hden_pos.le
    linarith only [h1, mul_le_mul_of_nonneg_left hT_ge_99 (by linarith only [hα_le_100] :
      0 ≤ 1 / 2 - (99 / 100 : ℝ) * α)]
  intro f hf2 hf0; have hpm_f := inPM_iff.mp (hgood_f f hf2 hf0)
  constructor
  · have hq1 := mul_le_mul_of_nonneg_left (by
      linarith only [hpm_f.1, mul_le_mul_of_nonneg_right herr_le hN2_nonneg] :
      (1 - α / 10) * N₂ ≤ ((quasicliquesContaining G α t f).card : ℝ)) hq_pos.le
    rw [show q * ((1 - α / 10) * N₂) = (1 - α / 10) * (q * N₂) by ring, hqN2] at hq1
    have hmul := mul_le_mul_of_nonneg_left hratio_lo
      (by nlinarith only [hα_pos, hα_le_100] : 0 ≤ (1 - α / 10) * (1 + α))
    exact (mul_le_mul_of_nonneg_right ((by nlinarith only [hα_pos, hα_le_100] :
      (1 / 2 : ℝ) ≤ (1 - α / 10) * (1 + α) * (9 / 10 : ℝ)).trans hmul) hk_pos.le).trans
      (by linarith only [hq1])
  · have hcmp : (1 + α / 10) * (1 + α) *
        ((1 / 2 - (99 / 100 : ℝ) * α) / (1 / 2 + (99 / 100 : ℝ) * α)) ≤ 1 - 2 * α := by
      rw [mul_div_assoc', div_le_iff₀ hden_pos]
      have hnum := mul_le_mul_of_nonneg_right (by nlinarith only [hα_pos, hα_le_100] :
        (1 + α / 10) * (1 + α) ≤ 1 + (12 / 10 : ℝ) * α)
        (by linarith only [hα_le_100] : 0 ≤ 1 / 2 - (99 / 100 : ℝ) * α)
      nlinarith only [hnum, hα_pos, hα_le_100]
    have hmul := (mul_le_mul_of_nonneg_left hratio_hi (by positivity)).trans hcmp
    have hq1 := mul_le_mul_of_nonneg_left (by
      linarith only [hpm_f.2, mul_le_mul_of_nonneg_right herr_le hN2_nonneg] :
      ((quasicliquesContaining G α t f).card : ℝ) ≤ (1 + α / 10) * N₂) hq_pos.le
    rw [show q * ((1 + α / 10) * N₂) = (1 + α / 10) * (q * N₂) by ring, hqN2] at hq1
    exact hq1.trans (by linarith only [mul_le_mul_of_nonneg_right hmul hk_pos.le])

private lemma prop5_1_probY_and_Z {V : Type*} [Fintype V] (G : SimpleGraph V) (k t : ℕ)
    {ε α : ℝ} (hn4 : 4 ≤ Fintype.card V) (hk3 : 3 ≤ k) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hlog_n : 10000 ≤ Real.log (Fintype.card V)) (hα_pos : 0 < α) (hα_le_100 : α ≤ 1 / 100)
    (hα2k : α ^ 2 * (k : ℝ) = (k : ℝ) ^ (2 * ε)) (q_unit : unitInterval)
    (hμf_bounds : ∀ f : Finset V, f.card = 2 → inducedEdges G f = 0 →
      (1 / 2 : ℝ) * (k : ℝ) ≤ (q_unit : ℝ) * ((quasicliquesContaining G α t f).card : ℝ) ∧
        (q_unit : ℝ) * ((quasicliquesContaining G α t f).card : ℝ) ≤ (1 - 2 * α) * (k : ℝ)) :
    (Measure.pi fun _ : quasicliques G α t ↦ Ber((1 : ℕ), 0, q_unit)).real
        {ω | 4 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ (2 * ε) / 6)) ≤
          (badNonEdgesCount G k (randSubset (quasicliques G α t) ω) : ℝ)} < 1 / 4 ∧
      (Measure.pi fun _ : quasicliques G α t ↦ Ber((1 : ℕ), 0, q_unit)).real
        {ω | (1 : ℝ) ≤ (heavyNonEdgesCount G k (randSubset (quasicliques G α t) ω) : ℝ)} <
          1 / 4 := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := by linarith only [hlog_n]
  let 𝒬 := quasicliques G α t
  let P : Measure (𝒬 → ℕ) := Measure.pi fun _ : 𝒬 ↦ Ber((1 : ℕ), 0, q_unit)
  let E_ne := (Finset.univ.powersetCard 2).filter fun f ↦ inducedEdges G f = 0
  constructor
  · rw [show {ω : 𝒬 → ℕ | 4 * (n : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ (2 * ε) / 6)) ≤
          (badNonEdgesCount G k (randSubset 𝒬 ω) : ℝ)} =
        {ω : 𝒬 → ℕ | 4 * (n : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ (2 * ε) / 6)) ≤
          ((E_ne.filter fun f ↦ k ≤ ((randSubset 𝒬 ω).filter fun C ↦ f ⊆ C).card).card : ℝ)}
      from by ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, badNonEdgesCount_eq_card_filter,
        Finset.filter_filter]]
    refine markov_powersetCard_quarter P E_ne (Finset.filter_subset _ _)
      (fun f ω ↦ k ≤ ((randSubset 𝒬 ω).filter fun C ↦ f ⊆ C).card) (fun f _ ↦
        (measurable_randSubset_filter G α t f) (MeasurableSet.of_discrete (s := {m : ℕ | k ≤ m})))
      (Real.exp_pos _) (fun f hf ↦ ?_) hn_pos
    rcases Finset.mem_filter.mp hf with ⟨hf_p, hf0⟩
    obtain ⟨hμ_lo, hμ_hi⟩ := hμf_bounds f (Finset.mem_powersetCard.mp hf_p).2 hf0
    set μ_f : ℝ := (q_unit : ℝ) * ((quasicliquesContaining G α t f).card : ℝ)
    have h1a_le : (1 + α) * μ_f ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_left hμ_hi (by linarith only [hα_pos])).trans (by
        nlinarith only [mul_le_mul_of_nonneg_right
          (by nlinarith only [hα_pos, hα_le_100] : (1 + α) * (1 - 2 * α) ≤ 1) hk_pos.le])
    have hsub_ev : {ω | k ≤ ((randSubset 𝒬 ω).filter fun C ↦ f ⊆ C).card} ⊆
        {ω | α * μ_f ≤ |(((randSubset 𝒬 ω).filter fun C ↦ f ⊆ C).card : ℝ) - μ_f|} :=
      fun ω hω ↦ by
        have hωr : (k : ℝ) ≤ (((randSubset 𝒬 ω).filter fun C ↦ f ⊆ C).card : ℝ) := by
          exact_mod_cast hω
        rw [Set.mem_ofPred_eq, le_abs]; left; linarith only [hωr, h1a_le]
    have hch := binomial_chernoff_two_sided (hasLaw_randSubset_filter G α t q_unit f) hα_pos
      (by linarith only [hα_le_100])
    have hexp_le : -((k : ℝ) ^ (2 * ε) / 6) ≥ -(α ^ 2 * μ_f / 3) := by
      have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_lo (sq_nonneg α))
        (by norm_num : (0 : ℝ) ≤ 3)
      linarith only [hmul, show α ^ 2 * ((1 / 2 : ℝ) * (k : ℝ)) / 3 = (k : ℝ) ^ (2 * ε) / 6 by
        linear_combination hα2k / 6]
    exact ((measureReal_mono hsub_ev (measure_ne_top _ _)).trans_lt hch).trans_le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))
  · rw [show {ω : 𝒬 → ℕ | (1 : ℝ) ≤ (heavyNonEdgesCount G k (randSubset 𝒬 ω) : ℝ)} =
        {ω : 𝒬 → ℕ | (1 : ℝ) ≤ ((E_ne.filter fun f ↦ (k : ℝ) * Real.log n <
          (((randSubset 𝒬 ω).filter fun C ↦ f ⊆ C).card : ℝ)).card : ℝ)}
      from by ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, heavyNonEdgesCount_eq_card_filter,
        Finset.filter_filter]]
    refine markov_card_filter_quarter P E_ne
      (fun f ω ↦ (k : ℝ) * Real.log n < (((randSubset 𝒬 ω).filter fun C ↦ f ⊆ C).card : ℝ))
      (fun f _ ↦ (measurable_randSubset_filter G α t f) (MeasurableSet.of_discrete
        (s := {m : ℕ | (k : ℝ) * Real.log n < (m : ℝ)}))) zero_lt_one ?_
    have hpt : ∀ f ∈ E_ne,
        P.real {ω | (k : ℝ) * Real.log n < (((randSubset 𝒬 ω).filter fun C ↦ f ⊆ C).card : ℝ)} ≤
          1 / (n : ℝ) ^ 3 := by
      intro f hf; rcases Finset.mem_filter.mp hf with ⟨hf_p, hf0⟩
      have hμ_hi := (hμf_bounds f (Finset.mem_powersetCard.mp hf_p).2 hf0).2
      have h7 : 7 * ((q_unit : ℝ) * ((quasicliquesContaining G α t f).card : ℝ)) <
          (k : ℝ) * Real.log n := by nlinarith only [hμ_hi, hα_pos, hk_pos, hlog_n]
      have hexp : Real.exp (-((k : ℝ) * Real.log n)) ≤ 1 / (n : ℝ) ^ 3 := by
        rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hn_pos.le, Real.rpow_def_of_pos hn_pos,
          Real.exp_le_exp, Nat.cast_ofNat]
        nlinarith only [show (3 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk3, hlog_pos]
      exact (binomial_chernoff_large_dev (hasLaw_randSubset_filter G α t q_unit f) h7).le.trans hexp
    have hEf_card : (E_ne.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
      have h1 := Finset.card_filter_le (Finset.univ.powersetCard 2) fun f ↦ inducedEdges G f = 0
      rw [Finset.card_powersetCard, Finset.card_univ] at h1
      exact (Nat.cast_le.mpr h1).trans (choose_two_le_sq_div_two n)
    have hsum_le : ∑ f ∈ E_ne, P.real {ω | (k : ℝ) * Real.log n <
        (((randSubset 𝒬 ω).filter fun C ↦ f ⊆ C).card : ℝ)} ≤ 1 / (2 * (n : ℝ)) := by
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hEf_card (by positivity)).trans_eq
        (by field_simp [hn_pos.ne'])
    have hn_inv : 1 / (2 * (n : ℝ)) < 1 / 4 :=
      div_lt_div_of_pos_left zero_lt_one (by norm_num)
        (by linarith only [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4])
    linarith only [hsum_le, hn_inv]

private lemma prop5_1_muC_inPM {n k t : ℕ} {ε α : ℝ}
    (hn100 : 100 ≤ n) (ht20 : 20 ≤ t) (ht_le_n : t ≤ n)
    (hk_ge1 : (1 : ℝ) ≤ (k : ℝ)) (hlog_pos : 0 < Real.log n)
    (hα_pos : 0 < α) (hα_le_100 : α ≤ 1 / 100) (hα_zpow : α ^ (-2 : ℤ) = (k : ℝ) ^ (1 - 2 * ε))
    (hs_pos : (0 : ℝ) < (t.choose 2 : ℝ)) (hT_ge1 : 1 ≤ quasicliqueEdges α t)
    (hT_le : (quasicliqueEdges α t : ℝ) ≤ (1 / 2 + α) * (t.choose 2 : ℝ))
    (hT_ge_99 : (1 / 2 + (99 / 100 : ℝ) * α) * (t.choose 2 : ℝ) ≤ (quasicliqueEdges α t : ℝ))
    (ht_ge_99 : (99 / 100 : ℝ) * (constC * α ^ (-2 : ℤ) * Real.log n) ≤ (t : ℝ))
    (ht1_ge_98 : (98 / 100 : ℝ) * (constC * α ^ (-2 : ℤ) * Real.log n) ≤ (t : ℝ) - 1)
    (ht_floor_le : (t : ℝ) ≤ constC * α ^ (-2 : ℤ) * Real.log n)
    (ht_real_ge100 : 100 ≤ constC * α ^ (-2 : ℤ) * Real.log n)
    (hN1_pos : 0 < expectedQuasicliquesEdge n t (quasicliqueEdges α t))
    (herr_le : (n : ℝ) ^ (-constA * α ^ 2) ≤ α / 10) (q_card : ℝ)
    (hgood_0 : InPM q_card (expectedQuasicliques n t (quasicliqueEdges α t))
      ((n : ℝ) ^ (-constA * α ^ 2) * expectedQuasicliques n t (quasicliqueEdges α t))) :
    let M : ℝ := (n : ℝ) ^ 2 / (constC ^ 2 * (k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)
    InPM (((k : ℝ) * (1 + α) / expectedQuasicliquesEdge n t (quasicliqueEdges α t)) * q_card)
      M (M / 4) := by
  set M : ℝ := (n : ℝ) ^ 2 / (constC ^ 2 * (k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)
  set T : ℕ := quasicliqueEdges α t; set s : ℕ := t.choose 2
  set N₀ : ℝ := expectedQuasicliques n t T; set N₁ : ℝ := expectedQuasicliquesEdge n t T
  set q : ℝ := (k : ℝ) * (1 + α) / N₁; set t_real : ℝ := constC * α ^ (-2 : ℤ) * Real.log n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_ge1]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT_ge1
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have ht1_pos : (0 : ℝ) < (t : ℝ) - 1 := by
    linarith only [show (20 : ℝ) ≤ t by exact_mod_cast ht20]
  have hM_pos : 0 < M := div_pos (sq_pos_of_pos hn_pos)
    (mul_pos (mul_pos (pow_pos constC_pos 2) (Real.rpow_pos_of_pos hk_pos _)) (pow_pos hlog_pos 2))
  have hq_pos : 0 < q := div_pos (mul_pos hk_pos (by linarith only [hα_pos])) hN1_pos
  have ht_real_sq_M : t_real ^ 2 * M = (k : ℝ) * (n : ℝ) ^ 2 := by
    have hk2_eq : ((k : ℝ) ^ (1 - 2 * ε)) ^ 2 = (k : ℝ) * (k : ℝ) ^ (1 - 4 * ε) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hk_pos.le]
      nth_rw 2 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hk_pos]; congr 1; ring
    rw [show t_real = constC * (k : ℝ) ^ (1 - 2 * ε) * Real.log n by dsimp [t_real]; rw [hα_zpow]]
    dsimp [M]; rw [mul_pow, mul_pow, hk2_eq]
    field_simp [constC_pos.ne', (Real.rpow_pos_of_pos hk_pos _).ne', hlog_pos.ne']
  have hqN0 : q * N₀ =
      ((k : ℝ) * ((1 + α) * ((s : ℝ) / (2 * (T : ℝ)))) * ((n : ℝ) * ((n : ℝ) - 1))) /
        ((t : ℝ) * ((t : ℝ) - 1)) := by
    dsimp [q, N₀, s]
    rw [expectedQuasicliques_eq_mul_edge (by omega : 2 ≤ t) ht_le_n hT_ge1,
      show expectedQuasicliquesEdge n t T = N₁ from rfl]
    field_simp [hN1_pos.ne', hT_pos.ne', ht_pos.ne', ht1_pos.ne']
  have hsT_lo : (99 / 100 : ℝ) ≤ (1 + α) * ((s : ℝ) / (2 * (T : ℝ))) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (T : ℝ))]
    nlinarith only [hT_le, hα_pos, hα_le_100, hs_pos]
  have hsT_hi : (1 + α) * ((s : ℝ) / (2 * (T : ℝ))) ≤ 101 / 100 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (T : ℝ))]
    have h2Ts : (s : ℝ) ≤ 2 * (T : ℝ) := by nlinarith only [hT_ge_99, hα_pos, hs_pos]
    nlinarith only [h2Ts, hα_le_100, hs_pos]
  have hnm1_lo : (99 / 100 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 1 := by
    linarith only [show (100 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn100]
  have hden_pos : 0 < (t : ℝ) * ((t : ℝ) - 1) := mul_pos ht_pos ht1_pos
  have hqN0_lo : (99 / 100 : ℝ) * (99 / 100 : ℝ) * M ≤ q * N₀ := by
    have h1 := mul_le_mul (by nlinarith only [hsT_lo, hk_pos] :
        (99 / 100 : ℝ) * (k : ℝ) ≤ (k : ℝ) * ((1 + α) * ((s : ℝ) / (2 * (T : ℝ)))))
      (by nlinarith only [hnm1_lo, hn_pos] : (99 / 100 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1))
      (by positivity) (by positivity)
    rw [hqN0, le_div_iff₀ hden_pos]
    nlinarith only [mul_le_mul_of_nonneg_left (by nlinarith only [ht_floor_le, ht_pos, ht1_pos] :
      (t : ℝ) * ((t : ℝ) - 1) ≤ t_real ^ 2) (by positivity : 0 ≤ (99 / 100 : ℝ) ^ 2 * M),
      ht_real_sq_M, h1]
  have hqN0_hi : q * N₀ ≤ (101 / 100 : ℝ) * (105 / 100 : ℝ) * M := by
    have h1 := mul_le_mul (by nlinarith only [hsT_hi, hk_pos] :
        (k : ℝ) * ((1 + α) * ((s : ℝ) / (2 * (T : ℝ)))) ≤ (101 / 100 : ℝ) * (k : ℝ))
      (by nlinarith only [hn_pos] : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2)
      (mul_nonneg hn_pos.le (by linarith only [hnm1_lo, hn_pos])) (by positivity)
    have h2 : t_real ^ 2 ≤ (105 / 100 : ℝ) * ((t : ℝ) * ((t : ℝ) - 1)) := by
      nlinarith only [ht_ge_99, ht1_ge_98, ht_real_ge100]
    rw [hqN0, div_le_iff₀ hden_pos]
    nlinarith only [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (101 / 100 : ℝ) * M),
      ht_real_sq_M, h1]
  have hN0_nn : 0 ≤ N₀ := nonneg_of_mul_nonneg_right (le_trans (by positivity) hqN0_lo) hq_pos
  have herr_100 : (n : ℝ) ^ (-constA * α ^ 2) ≤ 1 / 100 := by linarith only [herr_le, hα_le_100]
  have h𝒬_lo : (99 / 100 : ℝ) * (q * N₀) ≤ q * q_card := by
    nlinarith only [(inPM_iff.mp hgood_0).1, mul_le_mul_of_nonneg_right herr_100 hN0_nn, hq_pos]
  have h𝒬_hi : q * q_card ≤ (101 / 100 : ℝ) * (q * N₀) := by
    nlinarith only [(inPM_iff.mp hgood_0).2, mul_le_mul_of_nonneg_right herr_100 hN0_nn, hq_pos]
  rw [inPM_iff]; constructor <;> nlinarith only [hqN0_lo, hqN0_hi, h𝒬_lo, h𝒬_hi, hM_pos]

/-- Proposition 5.1 (`\label{thm: upperboundapproximation}`, `Section5.tex:40-123`): for every
$0 < \varepsilon < 1/2$, sufficiently large $(\alpha, t)$-good graphs admit an approximate $k$-cover
$\mathcal{C} \subseteq \mathcal{Q}_G^{\alpha, t}$ satisfying (5.10)–(5.13) across the full range
$(\log \log n)^{1/\varepsilon} \le k \le \log n$. -/
theorem proposition5_1_approximation (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ),
      n₁ ≤ Fintype.card V →
      (Real.log (Real.log (Fintype.card V))) ^ (1 / ε) ≤ (k : ℝ) →
      (k : ℝ) ≤ Real.log (Fintype.card V) →
      IsAlphaTGood G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
        ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      ∃ 𝒞 ⊆ quasicliques G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
          ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊,
        (badEdgesCount G k 𝒞 : ℝ) <
          4 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ (2 * ε) / 27)) ∧
        (badNonEdgesCount G k 𝒞 : ℝ) <
          4 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ (2 * ε) / 6)) ∧
        heavyNonEdgesCount G k 𝒞 = 0 ∧
        InPM (𝒞.card : ℝ)
          ((Fintype.card V : ℝ) ^ 2 /
            (constC ^ 2 * (k : ℝ) ^ (1 - 4 * ε) * (Real.log (Fintype.card V)) ^ 2))
          ((2 / 3 : ℝ) * ((Fintype.card V : ℝ) ^ 2 /
            (constC ^ 2 * (k : ℝ) ^ (1 - 4 * ε) * (Real.log (Fintype.card V)) ^ 2))) := by
  classical
  obtain ⟨n₁, hn₁⟩ := upperBound_threshold ε hε0 hε1
  refine ⟨n₁, fun {V} _ G k hn hk_lo hk_hi hgood ↦ ?_⟩
  set n : ℕ := Fintype.card V; set α : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ) + ε)
  set t : ℕ := ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊
  obtain ⟨hlog_n, hlog_log, hC_log, hll_pow, hsqrt, hconstA_bd, hn100, hM_bd⟩ := hn₁ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log n := by linarith only [hlog_n]
  have hll_pos : 0 < Real.log (Real.log n) := by linarith only [hlog_log]
  have hk_ge100 : (100 : ℝ) ≤ (k : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le
      (by linarith only [hlog_log] : 1 ≤ Real.log (Real.log n))
      (by rw [le_div_iff₀ hε0]; linarith only [hε1] : (2 : ℝ) ≤ 1 / ε)
    have h2 := Real.rpow_le_rpow (by norm_num) hlog_log (by norm_num : (0 : ℝ) ≤ 2)
    linarith only [show (100 : ℝ) ≤ (100 : ℝ) ^ (2 : ℝ) by norm_num, h2, h1, hk_lo]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_ge100]
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by linarith only [hk_ge100]
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hk_pos _
  have hα_le_100 : α ≤ 1 / 100 := by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hll_pos _) hk_lo
      (by linarith only [hε1] : -(1 / 2 : ℝ) + ε ≤ 0)
    rw [← Real.rpow_mul hll_pos.le,
      show (1 / ε) * (-(1 / 2 : ℝ) + ε) = -(((1 / 2 : ℝ) - ε) / ε) by
        field_simp [hε0.ne']; ring, Real.rpow_neg hll_pos.le] at h1
    linarith only [h1, inv_anti₀ (by norm_num) hll_pow, show (100 : ℝ)⁻¹ = 1 / 100 by norm_num]
  have hα_zpow : α ^ (-2 : ℤ) = (k : ℝ) ^ (1 - 2 * ε) := by
    rw [← Real.rpow_intCast α (-2), show α = (k : ℝ) ^ (-(1 / 2 : ℝ) + ε) from rfl,
      ← Real.rpow_mul hk_pos.le]; congr 1; norm_num; ring
  have hα_inv_ge1 : 1 ≤ α ^ (-2 : ℤ) := by
    rw [hα_zpow]; exact Real.one_le_rpow hk_ge1 (by linarith only [hε1])
  have hα_inv_le_k : α ^ (-2 : ℤ) ≤ (k : ℝ) := by
    rw [hα_zpow]
    exact (Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith only [hε0])).trans_eq
      (Real.rpow_one _)
  have hα2k : α ^ 2 * (k : ℝ) = (k : ℝ) ^ (2 * ε) := by
    rw [show α = (k : ℝ) ^ (-(1 / 2 : ℝ) + ε) from rfl, ← Real.rpow_two, ← Real.rpow_mul hk_pos.le]
    nth_rw 2 [← Real.rpow_one (k : ℝ)]; rw [← Real.rpow_add hk_pos]; congr 1; ring
  set t_real : ℝ := constC * α ^ (-2 : ℤ) * Real.log n
  have ht_real_ge100 : 100 ≤ t_real := by
    nlinarith only [mul_le_mul_of_nonneg_left hα_inv_ge1 constC_pos.le, hC_log, hlog_pos]
  have ht_floor_le : (t : ℝ) ≤ t_real := Nat.floor_le (by linarith only [ht_real_ge100])
  have ht_gt_sub : t_real - 1 < (t : ℝ) := Nat.sub_one_lt_floor _
  have ht20 : 20 ≤ t := by
    exact_mod_cast (by linarith only [ht_real_ge100, ht_gt_sub] : (20 : ℝ) ≤ t)
  have ht_le_4sq : (t : ℝ) ≤ 4 * constC * (Real.log n) ^ 2 := by
    have h2 := mul_le_mul_of_nonneg_left (hα_inv_le_k.trans hk_hi) constC_pos.le
    nlinarith only [ht_floor_le, h2, hlog_pos, mul_pos constC_pos (pow_pos hlog_pos 2)]
  have ht_le_n : t ≤ n := by
    have h := Real.rpow_le_self_of_one_le
      (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    exact_mod_cast (by linarith only [ht_le_4sq, hsqrt, h] : (t : ℝ) ≤ n)
  let s : ℕ := t.choose 2; let T : ℕ := quasicliqueEdges α t
  have hs15 : 15 ≤ s :=
    le_trans (by decide : 15 ≤ (6 : ℕ).choose 2) (Nat.choose_le_choose 2 (by omega))
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_eq_mul : (s : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
    have h2 : (2 : ℝ) * (s : ℝ) = (t : ℝ) * ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by dsimp [s]; rw [Nat.choose_two_right, mul_comm]; exact
        Nat.div_mul_cancel (Nat.even_mul_pred_self t).two_dvd : 2 * s = t * (t - 1))
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at h2; linarith only [h2]
  have hs_alpha_ge : 1 ≤ (α / 100) * (s : ℝ) := by
    have ht_lo : (98 / 100 : ℝ) * (constC * Real.log n) ≤ (t : ℝ) - 1 := by
      nlinarith only [ht_gt_sub, ht_real_ge100,
        mul_le_mul_of_nonneg_left hα_inv_ge1 constC_pos.le, hlog_pos]
    have hα_inv1 : 1 ≤ α⁻¹ := (one_le_inv₀ hα_pos).mpr (by linarith only [hα_le_100])
    have hcancel : α * t_real = constC * α⁻¹ * Real.log n := by
      dsimp [t_real]; rw [zpow_neg, zpow_two, ← sq]; field_simp [hα_pos.ne']
    have hta : (99 / 100 : ℝ) * (constC * Real.log n) ≤ α * (t : ℝ) := by
      nlinarith only [mul_le_mul_of_nonneg_left (by linarith only [ht_gt_sub, ht_real_ge100] :
        (99 / 100 : ℝ) * t_real ≤ (t : ℝ)) hα_pos.le, hcancel, hα_inv1, hC_log]
    nlinarith only [show (s : ℝ) * α = ((t : ℝ) - 1) * (α * (t : ℝ)) / 2 by rw [hs_eq_mul]; ring,
      ht_lo, hta, hC_log]
  have hT_le : (T : ℝ) ≤ (1 / 2 + α) * (s : ℝ) := by
    rw [show T = quasicliqueEdges α t from rfl, quasicliqueEdges_def]
    exact Nat.floor_le (mul_nonneg (by linarith only [hα_pos]) hs_pos.le)
  have hT_ge_99 : (1 / 2 + (99 / 100 : ℝ) * α) * (s : ℝ) ≤ (T : ℝ) := by
    rw [show T = quasicliqueEdges α t from rfl, quasicliqueEdges_def]
    linarith only [Nat.sub_one_lt_floor ((1 / 2 + α) * (s : ℝ)), hs_alpha_ge]
  have hT_ge1 : 1 ≤ T := by
    exact_mod_cast (by nlinarith only [hT_ge_99, show (15 : ℝ) ≤ s by exact_mod_cast hs15,
      hα_pos] : (1 : ℝ) < T).le
  have herr_le : (n : ℝ) ^ (-constA * α ^ 2) ≤ α / 10 := by
    have hα2_ge : (Real.log n) ^ (-(1 - 2 * ε)) ≤ α ^ 2 := by
      rw [show α = (k : ℝ) ^ (-(1 / 2 : ℝ) + ε) from rfl, ← Real.rpow_two,
        ← Real.rpow_mul hk_pos.le, show (-(1 / 2 : ℝ) + ε) * 2 = -(1 - 2 * ε) by ring]
      exact Real.rpow_le_rpow_of_nonpos hk_pos hk_hi (by linarith only [hε1])
    have hα2_log : (Real.log n) ^ (2 * ε) ≤ α ^ 2 * Real.log n := by
      have hm := mul_le_mul_of_nonneg_right hα2_ge hlog_pos.le
      rwa [← Real.rpow_add_one hlog_pos.ne', show -(1 - 2 * ε) + 1 = 2 * ε by ring] at hm
    have hlog_α : -(1 / 2 : ℝ) * Real.log (Real.log n) ≤ Real.log α := by
      rw [show α = (k : ℝ) ^ (-(1 / 2 : ℝ) + ε) from rfl, Real.log_rpow hk_pos]
      nlinarith only [Real.log_le_log hk_pos hk_hi, Real.log_nonneg hk_ge1, hε0, hε1]
    rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n),
      show α / 10 = Real.exp (Real.log α - Real.log 10) by
        rw [Real.exp_sub, Real.exp_log hα_pos, Real.exp_log (by norm_num)], Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hα2_log constA_pos.le, hconstA_bd, hlog_α]
  set N₁ : ℝ := expectedQuasicliquesEdge n t T
  have hN1_gt : (n : ℝ) ^ 4 < N₁ := expectedQuasicliquesEdge_gt_n_pow_four (by omega) ht20
    ht_le_4sq hsqrt hα_pos (by linarith only [hα_le_100]) ht_floor_le rfl
    (by linarith only [hlog_n])
  have hN1_pos : 0 < N₁ := lt_trans (pow_pos hn_pos 4) hN1_gt
  set q : ℝ := (k : ℝ) * (1 + α) / N₁
  have hq_pos : 0 < q := div_pos (mul_pos hk_pos (by linarith only [hα_pos])) hN1_pos
  have hq_lt : q < 1 := by
    rw [div_lt_one hN1_pos]
    have hk_n : (k : ℝ) ≤ (n : ℝ) := by linarith only [hk_hi, Real.log_le_sub_one_of_pos hn_pos]
    have h64 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4)
      (by exact_mod_cast (by omega : 4 ≤ n) : (4 : ℝ) ≤ (n : ℝ)) 3
    nlinarith only [hk_n, hα_le_100, hk_pos, h64, hn_pos, hN1_gt]
  let q_unit : unitInterval := ⟨q, hq_pos.le, hq_lt.le⟩
  let 𝒬 := quasicliques G α t
  let P : Measure (𝒬 → ℕ) := Measure.pi fun _ : 𝒬 ↦ Ber((1 : ℕ), 0, q_unit)
  let 𝒞 : (𝒬 → ℕ) → Finset (Finset V) := fun ω ↦ randSubset 𝒬 ω
  rcases isAlphaTGood_iff.mp hgood with ⟨hgood_e, hgood_f, hgood_0⟩
  have hprobX := prop5_1_probX G k t hα_pos hα_le_100 hk_pos hα2k hn_pos herr_le hN1_pos q_unit
    rfl hgood_e
  have hμf := prop5_1_muF_bounds G k t (by omega) ht_le_n hα_pos hα_le_100 hk_pos hs_pos hT_ge1
    hT_le hT_ge_99 herr_le hN1_pos q rfl hgood_f
  obtain ⟨hprobY, hprobZ⟩ := prop5_1_probY_and_Z G k t (by omega)
    (by exact_mod_cast (by linarith only [hk_ge100] : (3 : ℝ) ≤ k)) hk_pos hlog_n hα_pos
    hα_le_100 hα2k q_unit hμf
  set M : ℝ := (n : ℝ) ^ 2 / (constC ^ 2 * (k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)
  have hM_pos : 0 < M := div_pos (sq_pos_of_pos hn_pos)
    (mul_pos (mul_pos (pow_pos constC_pos 2) (Real.rpow_pos_of_pos hk_pos _)) (pow_pos hlog_pos 2))
  have hμC_inPM := prop5_1_muC_inPM hn100 ht20 ht_le_n hk_ge1 hlog_pos hα_pos hα_le_100 hα_zpow
    hs_pos hT_ge1 hT_le hT_ge_99 (by linarith only [ht_gt_sub, ht_real_ge100])
    (by linarith only [ht_gt_sub, ht_real_ge100]) ht_floor_le ht_real_ge100 hN1_pos herr_le
    (𝒬.card : ℝ) hgood_0
  have hlaw_C : HasLaw (fun ω : 𝒬 → ℕ ↦ (𝒞 ω).card) Bin(𝒬.card, q_unit) P := by
    have hl := hasLaw_card_filter_pi_bernoulli q_unit (Finset.univ : Finset 𝒬)
    rw [Finset.card_univ, Fintype.card_coe] at hl
    rwa [show (fun ω : 𝒬 → ℕ ↦ (𝒞 ω).card) = fun ω ↦
      ((Finset.univ : Finset 𝒬).filter fun Q ↦ ω Q = 1).card from funext fun ω ↦
        card_randSubset_eq 𝒬 ω]
  have hprobC : P.real {ω | (1 / 4 : ℝ) * (q * (𝒬.card : ℝ)) ≤
      |((𝒞 ω).card : ℝ) - q * (𝒬.card : ℝ)|} < 1 / 4 := by
    have hch := binomial_chernoff_two_sided hlaw_C (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    have hmul : 48 * Real.log 8 + 1 ≤
        (3 / 4 : ℝ) * ((n : ℝ) ^ 2 / (constC ^ 2 * (Real.log n) ^ 3)) := by
      rw [mul_div_assoc', le_div_iff₀ (mul_pos (pow_pos constC_pos 2) (pow_pos hlog_pos 3)),
        mul_comm]
      exact hM_bd
    have hμ_lb : 48 * Real.log 8 < q * (𝒬.card : ℝ) := by
      linarith only [hmul, M_lower_bound hε0 hk_ge1 hk_hi hlog_pos, (inPM_iff.mp hμC_inPM).1]
    have h2 := Real.exp_lt_exp.mpr
      (by linarith only [hμ_lb] : -((1 / 4 : ℝ) ^ 2 * (q * (𝒬.card : ℝ)) / 3) < -Real.log 8)
    rw [Real.exp_neg (Real.log 8), Real.exp_log (by norm_num : (0 : ℝ) < 8)] at h2
    exact hch.trans (by linarith only [h2])
  obtain ⟨ω, hωX, hωY, hωZ, hωC⟩ :=
    prob_exists_of_four_lt_quarter P _ _ _ _ hprobX hprobY hprobZ hprobC
  refine ⟨𝒞 ω, randSubset_subset 𝒬 ω, lt_of_not_ge hωX, lt_of_not_ge hωY, ?_, ?_⟩
  · exact Nat.lt_one_iff.mp (by
      exact_mod_cast lt_of_not_ge (show ¬ (1 : ℝ) ≤ (heavyNonEdgesCount G k (𝒞 ω) : ℝ) from hωZ))
  · have hltC := abs_sub_lt_iff.mp (lt_of_not_ge (show
      ¬ (1 / 4 : ℝ) * (q * (𝒬.card : ℝ)) ≤ |((𝒞 ω).card : ℝ) - q * (𝒬.card : ℝ)| from hωC))
    rcases inPM_iff.mp hμC_inPM with ⟨hμ_lo, hμ_hi⟩
    rw [inPM_iff]; constructor <;> nlinarith only [hltC.1, hltC.2, hμ_lo, hμ_hi, hM_pos]

private lemma alteration_kCover_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (hk_lo : (Real.log (Real.log (Fintype.card V))) ^ (1 / ε) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ Real.log (Fintype.card V))
    (hll_bd : 280 + 27 * |Real.log (24 * constC ^ 4)| ≤ Real.log (Real.log (Fintype.card V)))
    (hc2_log6 : 1 ≤ constC ^ 2 * (Real.log (Fintype.card V)) ^ 6)
    (hlog100 : 100 ≤ Real.log (Fintype.card V)) (𝒞 : Finset (Finset V))
    (h𝒞_sub : 𝒞 ⊆ quasicliques G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
      ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊)
    (hX_lt : (badEdgesCount G k 𝒞 : ℝ) <
      4 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ (2 * ε) / 27)))
    (hY_lt : (badNonEdgesCount G k 𝒞 : ℝ) <
      4 * (Fintype.card V : ℝ) ^ 2 * Real.exp (-((k : ℝ) ^ (2 * ε) / 6)))
    (hZ_zero : heavyNonEdgesCount G k 𝒞 = 0)
    (hC_inPM : InPM (𝒞.card : ℝ)
      ((Fintype.card V : ℝ) ^ 2 /
        (constC ^ 2 * (k : ℝ) ^ (1 - 4 * ε) * (Real.log (Fintype.card V)) ^ 2))
      ((2 / 3 : ℝ) * ((Fintype.card V : ℝ) ^ 2 /
        (constC ^ 2 * (k : ℝ) ^ (1 - 4 * ε) * (Real.log (Fintype.card V)) ^ 2)))) :
    (kCoverNumber G k : ℝ) ≤
      (2 / constC ^ 2) * (Fintype.card V : ℝ) ^ 2 /
        ((k : ℝ) ^ (1 - 4 * ε) * (Real.log (Fintype.card V)) ^ 2) := by
  classical
  set n : ℕ := Fintype.card V; set α : ℝ := (k : ℝ) ^ (-(1 / 2 : ℝ) + ε)
  set t : ℕ := ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊
  have hlog_pos : 0 < Real.log n := by linarith only [hlog100]
  have hll_ge : 280 ≤ Real.log (Real.log n) := by
    linarith only [hll_bd, abs_nonneg (Real.log (24 * constC ^ 4))]
  have hll_pos : 0 < Real.log (Real.log n) := by linarith only [hll_ge]
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hll_ge]) (div_pos one_pos hε0).le
    rw [Real.rpow_zero] at h1; exact h1.trans hk_lo
  have hk1 : 1 ≤ k := by exact_mod_cast hk_ge1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_ge1]
  let badF := (Finset.univ.powersetCard 2).filter fun f ↦
    inducedEdges G f = 0 ∧ k ≤ (𝒞.filter fun C ↦ f ⊆ C).card
  let rem := badF.biUnion fun f ↦ 𝒞.filter fun C ↦ f ⊆ C
  let 𝒞₁ := 𝒞 \ rem
  let badE₁ := (Finset.univ.powersetCard 2).filter fun e ↦
    inducedEdges G e = 1 ∧ (𝒞₁.filter fun C ↦ e ⊆ C).card < k
  let 𝒞tilde : Multiset (Finset V) := 𝒞₁.val + k • badE₁.val
  have hcov : IsKCover G k 𝒞tilde := by
    rw [isKCover_iff]; intro u v huv
    have hsub_eq : ∀ (𝒟 : Finset (Finset V)),
        pairCoverCount 𝒟.val u v = (𝒟.filter fun C ↦ {u, v} ⊆ C).card := fun 𝒟 ↦ by
      rw [pairCoverCount_eq_card_filter]; congr 1; ext C; simp [Finset.insert_subset_iff]
    constructor
    · intro hadj
      rw [show 𝒞tilde = 𝒞₁.val + k • badE₁.val from rfl, pairCoverCount_add, pairCoverCount_nsmul]
      have he1 : inducedEdges G {u, v} = 1 := by
        rw [inducedEdges_pair G huv, ite_eq_left_iff.mpr (fun h ↦ (h hadj).elim)]
      by_cases hek : k ≤ (𝒞₁.filter fun C ↦ {u, v} ⊆ C).card
      · rw [hsub_eq 𝒞₁]; omega
      · have he_mem : {u, v} ∈ badE₁ := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩,
            he1, Nat.lt_of_not_ge hek⟩
        have hpos : 1 ≤ pairCoverCount badE₁.val u v := by
          rw [hsub_eq badE₁]
          exact Finset.card_pos.mpr ⟨{u, v}, Finset.mem_filter.mpr ⟨he_mem, Subset.rfl⟩⟩
        exact (Nat.le_mul_of_pos_right k hpos).trans (Nat.le_add_left _ _)
    · intro hnadj
      rw [show 𝒞tilde = 𝒞₁.val + k • badE₁.val from rfl, pairCoverCount_add, pairCoverCount_nsmul]
      have he0 : inducedEdges G {u, v} = 0 := by
        rw [inducedEdges_pair G huv, ite_eq_right_iff.mpr (fun h ↦ (hnadj h).elim)]
      have hzero : pairCoverCount badE₁.val u v = 0 := by
        rw [hsub_eq badE₁, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e he hsub; rcases Finset.mem_filter.mp he with ⟨he_p, he1, _⟩
        have heq := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair huv, (Finset.mem_powersetCard.mp he_p).2])
        rw [heq, he1] at he0; omega
      rw [hzero, mul_zero, add_zero, hsub_eq 𝒞₁]
      by_cases hfk : k ≤ (𝒞.filter fun C ↦ {u, v} ⊆ C).card
      · have hf_mem : {u, v} ∈ badF := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩, he0, hfk⟩
        have hemp : (𝒞₁.filter fun C ↦ {u, v} ⊆ C) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun C hC ↦ by
            rcases Finset.mem_filter.mp hC with ⟨hC1, hfC⟩; have hCs := Finset.mem_sdiff.mp hC1
            exact hCs.2 (Finset.mem_biUnion.mpr ⟨_, hf_mem, Finset.mem_filter.mpr ⟨hCs.1, hfC⟩⟩)
        rw [hemp, Finset.card_empty]; omega
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans_lt
          (Nat.lt_of_not_ge hfk)
  have hrem_card : (rem.card : ℝ) ≤ (badNonEdgesCount G k 𝒞 : ℝ) * ((k : ℝ) * Real.log n) := by
    have hZ := (heavyNonEdgesCount_eq_zero_iff G k 𝒞).mp hZ_zero
    calc (rem.card : ℝ) ≤ ∑ f ∈ badF, ((𝒞.filter fun C ↦ f ⊆ C).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ badF, ((k : ℝ) * Real.log n) := Finset.sum_le_sum fun f hf ↦ by
          rcases Finset.mem_filter.mp hf with ⟨hf_p, hf0, _⟩
          simpa [card_coverSubmultiset_val] using hZ f (Finset.mem_powersetCard.mp hf_p).2 hf0
      _ = (badNonEdgesCount G k 𝒞 : ℝ) * ((k : ℝ) * Real.log n) := by
          rw [Finset.sum_const, nsmul_eq_mul, (badNonEdgesCount_eq_card_filter G k 𝒞).symm]
  have hbadE1_card :
      (badE₁.card : ℝ) ≤ (badEdgesCount G k 𝒞 : ℝ) + (rem.card : ℝ) * (t : ℝ) ^ 2 := by
    have hsub : badE₁ ⊆ ((Finset.univ.powersetCard 2).filter fun e ↦
        inducedEdges G e = 1 ∧ (𝒞.filter fun C ↦ e ⊆ C).card < k) ∪
        (rem.biUnion fun C ↦ C.powersetCard 2) := by
      intro e he; rcases Finset.mem_filter.mp he with ⟨he_p, he1, hec1⟩
      by_cases hec : (𝒞.filter fun C ↦ e ⊆ C).card < k
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he_p, he1, hec⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
        have hcard_ss := (Finset.card_le_card (fun C hC ↦
          if hCr : C ∈ rem then Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hC, hCr⟩) else
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨(Finset.mem_filter.mp hC).1, hCr⟩, (Finset.mem_filter.mp hC).2⟩) :
          𝒞.filter (fun C ↦ e ⊆ C) ⊆
            (𝒞₁.filter fun C ↦ e ⊆ C) ∪ ((𝒞.filter fun C ↦ e ⊆ C) ∩ rem))).trans
          (Finset.card_union_le _ _)
        obtain ⟨C, hC⟩ :=
          Finset.card_pos.mp (by omega : 0 < ((𝒞.filter fun C ↦ e ⊆ C) ∩ rem).card)
        rcases Finset.mem_inter.mp hC with ⟨hCf, hCrem⟩
        exact ⟨C, hCrem, Finset.mem_powersetCard.mpr
          ⟨(Finset.mem_filter.mp hCf).2, (Finset.mem_powersetCard.mp he_p).2⟩⟩
    have h1r : (badE₁.card : ℝ) ≤ (badEdgesCount G k 𝒞 : ℝ) +
        ∑ C ∈ rem, ((C.powersetCard 2).card : ℝ) := by
      rw [badEdgesCount_eq_card_filter]
      exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hsum_le : ∑ C ∈ rem, ((C.powersetCard 2).card : ℝ) ≤ (rem.card : ℝ) * (t : ℝ) ^ 2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun C hC ↦ ?_
      rcases Finset.mem_biUnion.mp hC with ⟨_, _, hCf⟩
      rw [Finset.card_powersetCard,
        (mem_quasicliques_iff.mp (h𝒞_sub (Finset.mem_filter.mp hCf).1)).1]
      linarith only [choose_two_le_sq_div_two t, sq_nonneg (t : ℝ)]
    linarith only [h1r, hsum_le]
  set M : ℝ := (n : ℝ) ^ 2 / (constC ^ 2 * (k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2)
  have ht_le_sq : (t : ℝ) ≤ constC * (Real.log n) ^ 2 := by
    have hα_inv_le : α ^ (-2 : ℤ) ≤ Real.log n := by
      rw [← Real.rpow_intCast α (-2), show α = (k : ℝ) ^ (-(1 / 2 : ℝ) + ε) from rfl,
        ← Real.rpow_mul hk_pos.le, show (-(1 / 2 : ℝ) + ε) * ((-2 : ℤ) : ℝ) = 1 - 2 * ε by
          norm_num; ring]
      exact ((Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith only [hε0])).trans_eq
        (Real.rpow_one _)).trans hk_hi
    have hfl : (t : ℝ) ≤ constC * α ^ (-2 : ℤ) * Real.log n := Nat.floor_le (mul_nonneg
      (mul_nonneg constC_pos.le (zpow_nonneg (Real.rpow_nonneg hk_pos.le _) _)) hlog_pos.le)
    nlinarith only [hfl, mul_le_mul_of_nonneg_left hα_inv_le constC_pos.le, hlog_pos]
  have hkE1_le : (k : ℝ) * (badE₁.card : ℝ) ≤ (1 / 3 : ℝ) * M := by
    have hexp_cmp := Real.exp_le_exp.mpr (by
      linarith only [Real.rpow_nonneg hk_pos.le (2 * ε)] :
      -((k : ℝ) ^ (2 * ε) / 6) ≤ -((k : ℝ) ^ (2 * ε) / 27))
    have hk2e : (Real.log (Real.log n)) ^ 2 ≤ (k : ℝ) ^ (2 * ε) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hll_pos.le _) hk_lo
        (by linarith only [hε0] : 0 ≤ 2 * ε)
      rwa [← Real.rpow_mul hll_pos.le, show (1 / ε) * (2 * ε) = (2 : ℝ) by field_simp [hε0.ne'],
        Real.rpow_two] at h1
    have hquad : 24 * constC ^ 4 * (Real.log n) ^ 10 *
        Real.exp (-((Real.log (Real.log n)) ^ 2 / 27)) ≤ 1 := by
      have hlog24 : Real.log (24 * constC ^ 4) + 10 * Real.log (Real.log n) ≤
          (Real.log (Real.log n)) ^ 2 / 27 := by
        nlinarith only [hll_bd, le_abs_self (Real.log (24 * constC ^ 4)), hll_ge]
      rw [← Real.exp_log (mul_pos (by norm_num) (pow_pos constC_pos 4)),
        show (Real.log n) ^ 10 = Real.exp (10 * Real.log (Real.log n)) by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlog_pos, mul_comm]; simp,
        ← Real.exp_add, ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
      linarith only [hlog24]
    have hE1_bound : (k : ℝ) * (badE₁.card : ℝ) ≤ 8 * constC ^ 2 * (Real.log n) ^ 7 *
        (n : ℝ) ^ 2 * Real.exp (-((Real.log (Real.log n)) ^ 2 / 27)) := by
      have ht2 : (t : ℝ) ^ 2 ≤ constC ^ 2 * (Real.log n) ^ 4 := by
        nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le_sq 2]
      have hktl : (k : ℝ) ^ 2 * (t : ℝ) ^ 2 * Real.log n ≤ constC ^ 2 * (Real.log n) ^ 7 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hk_pos.le hk_hi 2) ht2
          (sq_nonneg _) (sq_nonneg _)) hlog_pos.le).trans_eq (by ring)
      have hY_le := mul_le_mul hktl
        (hY_lt.le.trans (mul_le_mul_of_nonneg_left hexp_cmp (by positivity)))
        (Nat.cast_nonneg _) (by positivity)
      have hk_bd : (k : ℝ) ≤ constC ^ 2 * (Real.log n) ^ 7 :=
        hk_hi.trans ((le_mul_of_one_le_right hlog_pos.le hc2_log6).trans_eq (by ring))
      have hX_le := mul_le_mul hk_bd hX_lt.le (Nat.cast_nonneg _) (by positivity)
      have hcomb : (k : ℝ) * (badE₁.card : ℝ) ≤ (k : ℝ) * (badEdgesCount G k 𝒞 : ℝ) +
          (k : ℝ) ^ 2 * (t : ℝ) ^ 2 * Real.log n * (badNonEdgesCount G k 𝒞 : ℝ) := by
        have hrem_t2 := mul_le_mul_of_nonneg_right hrem_card (sq_nonneg (t : ℝ))
        nlinarith only [mul_le_mul_of_nonneg_left hbadE1_card hk_pos.le,
          mul_le_mul_of_nonneg_left hrem_t2 hk_pos.le]
      exact (by linarith only [hcomb, hX_le, hY_le] : (k : ℝ) * (badE₁.card : ℝ) ≤
        8 * constC ^ 2 * (Real.log n) ^ 7 * (n : ℝ) ^ 2 *
          Real.exp (-((k : ℝ) ^ (2 * ε) / 27))).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hk2e])) (by positivity))
    have hden_pos : 0 < 3 * constC ^ 2 * (Real.log n) ^ 3 :=
      mul_pos (mul_pos (by norm_num) (pow_pos constC_pos 2)) (pow_pos hlog_pos 3)
    have hdiv_M : (k : ℝ) * (badE₁.card : ℝ) ≤
        (1 / 3 : ℝ) * ((n : ℝ) ^ 2 / (constC ^ 2 * (Real.log n) ^ 3)) := by
      rw [show (1 / 3 : ℝ) * ((n : ℝ) ^ 2 / (constC ^ 2 * (Real.log n) ^ 3)) =
          (n : ℝ) ^ 2 / (3 * constC ^ 2 * (Real.log n) ^ 3) by ring, le_div_iff₀ hden_pos]
      linarith only [mul_le_mul_of_nonneg_right hE1_bound hden_pos.le,
        mul_le_mul_of_nonneg_right hquad (sq_nonneg (n : ℝ))]
    linarith only [hdiv_M, M_lower_bound hε0 hk_ge1 hk_hi hlog_pos]
  have htilde_card : (𝒞tilde.card : ℝ) ≤ (2 : ℝ) * M := by
    have hnat : 𝒞tilde.card ≤ 𝒞.card + k * badE₁.card := by
      rw [show 𝒞tilde.card = 𝒞₁.card + k * badE₁.card by simp [𝒞tilde]]
      exact Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _
    linarith only [show (𝒞tilde.card : ℝ) ≤ (𝒞.card : ℝ) + (k : ℝ) * (badE₁.card : ℝ) by
      exact_mod_cast hnat, (inPM_iff.mp hC_inPM).2, hkE1_le]
  linarith only [show (kCoverNumber G k : ℝ) ≤ (𝒞tilde.card : ℝ) by
      exact_mod_cast hcov.kCoverNumber_le, htilde_card, show (2 : ℝ) * M =
    (2 / constC ^ 2) * (n : ℝ) ^ 2 / ((k : ℝ) ^ (1 - 4 * ε) * (Real.log n) ^ 2) by
    dsimp [M]; ring]

/-- Lemma 3.8 (`\label{thm: upperbound}`, `Section3.tex:90-96` and `Section5.tex:124-164`, with
the standing hypothesis $\varepsilon < 1 / 2$): for $0 < \varepsilon < 1/2$, sufficiently large
$(\alpha, t)$-good graphs satisfy $\Phi_k(G) \le c_2 n^2 / (k^{1 - 4\varepsilon} \log^2 n)$. -/
theorem lemma3_8_upper_bound :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∃ n₁ : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ),
        n₁ ≤ Fintype.card V →
        (Real.log (Real.log (Fintype.card V))) ^ (1 / ε) ≤ (k : ℝ) →
        (k : ℝ) ≤ Real.log (Fintype.card V) →
        IsAlphaTGood G ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε))
          ⌊constC * ((k : ℝ) ^ (-(1 / 2 : ℝ) + ε)) ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
          (kCoverNumber G k : ℝ) ≤
            c₂ * (Fintype.card V : ℝ) ^ 2 /
              ((k : ℝ) ^ (1 - 4 * ε) * (Real.log (Fintype.card V)) ^ 2) := by
  refine ⟨2 / constC ^ 2, div_pos (by norm_num) (pow_pos constC_pos 2), fun ε hε0 hε1 ↦ ?_⟩
  obtain ⟨n_prop, hprop⟩ := proposition5_1_approximation ε hε0 hε1
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev2 : ∀ᶠ n : ℕ in atTop, 1 ≤ constC ^ 2 * (Real.log n) ^ 6 := by
    filter_upwards [((tendsto_pow_atTop (by norm_num : 6 ≠ 0)).comp hlog_atTop).eventually_ge_atTop
      (1 / constC ^ 2)] with n hn
    have hm := mul_le_mul_of_nonneg_left (hn : _ ≤ (Real.log n) ^ 6) (sq_nonneg constC)
    rwa [mul_one_div_cancel (pow_ne_zero 2 constC_pos.ne')] at hm
  obtain ⟨n_asymp, hn_asymp⟩ := Filter.eventually_atTop.mp
    ((tendsto_log_log_atTop.eventually_ge_atTop (280 + 27 * |Real.log (24 * constC ^ 4)|)).and
      (hev2.and (hlog_atTop.eventually_ge_atTop 100)))
  refine ⟨max n_prop n_asymp, fun {V} _ G k hn hk_lo hk_hi hgood ↦ ?_⟩
  obtain ⟨hll_bd, hc2_log6, hlog100⟩ := hn_asymp (Fintype.card V) ((le_max_right _ _).trans hn)
  obtain ⟨𝒞, h𝒞_sub, hX_lt, hY_lt, hZ_zero, hC_inPM⟩ :=
    hprop G k ((le_max_left _ _).trans hn) hk_lo hk_hi hgood
  exact alteration_kCover_bound G k hε0 hk_lo hk_hi hll_bd hc2_log6 hlog100
    𝒞 h𝒞_sub hX_lt hY_lt hZ_zero hC_inPM

end Papers.arxiv_2403_01563

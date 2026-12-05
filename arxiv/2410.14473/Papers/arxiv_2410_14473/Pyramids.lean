module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu,
   "Super-regular polytopes in cyclotomic hypercubes", arXiv:2410.14473 (arXiv:2410.14473v1),
   https://arxiv.org/abs/2410.14473. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2410_14473.PointToVertexMoments
public import Papers.arxiv_2410_14473.SuperRegularPolytopes

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Super-Regular Pyramids with Apex in $\mathscr{B}(p, N)$ and Joint Non-Vacuity Witness

Super-regularity of $K$-pyramids whose base vertices lie in $\mathcal{V}(p, N)$ and whose apex
$\alpha$ lies in the cyclotomic hypercube $\mathscr{B}(p, N)$, including near-right-angled
almost-isosceles lateral faces with edge lengths near $1/2, 1/2, 1/\sqrt{2}$ when $\alpha$ is
close to the origin, together with a concrete intended-domain joint non-vacuity witness on
$\mathscr{B}(7, 2)$.

## Main declarations

- `Papers.«arxiv-2410.14473».almost_all_pyramids_superRegular`: for every $\varepsilon > 0$ and
  $K \ge 2$, for all sufficiently large primes $p \ge p_0$, all $N \ge 1$, and all apices
  $\alpha \in \mathscr{B}(p, N)$, at least a $1 - \varepsilon$ proportion of bases
  $(\beta_1, \dots, \beta_K) \in \mathcal{V}(p, N)^K$ form pyramids with all base edges within
  $\varepsilon$ of $1/\sqrt{2}$ and all lateral edges pairwise within $\varepsilon$.
- `Papers.«arxiv-2410.14473».almost_all_pyramids_near_origin`: when the apex $\alpha$ also
  satisfies $\mathfrak{d}_{p, N}(0, \alpha) \le \delta$, at least a $1 - \varepsilon$ proportion of
  bases in $\mathcal{V}(p, N)^K$ have base edges within $\varepsilon$ of $1/\sqrt{2}$, lateral
  edges within $\varepsilon$ of $1/2$, and lateral apex angles with $|\cos| \le \varepsilon$.
- `Papers.«arxiv-2410.14473».nonvacuity_witness_fin_seven`: concrete intended-domain joint
  non-vacuity witness on $\mathscr{B}(7, 2)$ ($p = 7$, $N = 2$, $K = 3$).

## Source correspondence

Formalizes Subsection 1.1 (`\label{CorollaryPyramids}`) and its proof synthesis in Subsection 5.5
of `arXiv:2410.14473v1`.
-/

public section

namespace Papers.arxiv_2410_14473

open scoped BigOperators

/-! ### Private Chebyshev and product-coordinate concentration helpers -/

private lemma odd_prime_three_le {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  obtain ⟨k, hk⟩ := hodd
  have := hp.two_le
  omega

private lemma three_le_prime_odd {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : Odd p := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · omega
  · exact hodd

private lemma inv_sub_sq_bound {p : ℕ} (hp3 : 3 ≤ p) :
    5 / 9 ≤ 1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have h1 : 1 / (p : ℝ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2 : 1 / (p : ℝ) ^ 2 ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

private lemma filter_complement_ratio {α : Type*} (S : Finset α) (P : α → Prop)
    [DecidablePred P] (hS : 0 < (S.card : ℝ)) {c : ℝ}
    (hc : ((S.filter (fun x ↦ ¬ P x)).card : ℝ) / (S.card : ℝ) ≤ c) :
    1 - c ≤ ((S.filter P).card : ℝ) / (S.card : ℝ) := by
  have hadd :
      ((S.filter P).card : ℝ) + ((S.filter (fun x ↦ ¬ P x)).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not P
  rw [le_div_iff₀ hS]
  have hmul : ((S.filter (fun x ↦ ¬ P x)).card : ℝ) ≤ c * (S.card : ℝ) :=
    (div_le_iff₀ hS).mp hc
  linarith

private lemma chebyshev_sq_filter_bound {α : Type*} (S : Finset α) (f : α → ℝ) (a r M : ℝ)
    (hS : 0 < (S.card : ℝ)) (ha : 0 < a) (hr : 0 < r) (hf : ∀ x ∈ S, 0 ≤ f x)
    (hM : (S.card : ℝ)⁻¹ * ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 ≤ M) :
    ((S.filter (fun x ↦ ¬ |f x - Real.sqrt a| ≤ r)).card : ℝ) / (S.card : ℝ) ≤
      M / (a * r ^ 2) := by
  set bad := S.filter (fun x ↦ ¬ |f x - Real.sqrt a| ≤ r)
  have hterm : ∀ x ∈ bad, a * r ^ 2 ≤ ((f x) ^ 2 - a) ^ 2 := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    have hnot : r < |f x - Real.sqrt a| := lt_of_not_ge hx.2
    have hfx : 0 ≤ f x := hf x hx.1
    have hsqa : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
    have hsum_nn : 0 ≤ f x + Real.sqrt a := by linarith [Real.sqrt_nonneg a]
    have hfac : |f x - Real.sqrt a| * (f x + Real.sqrt a) = |(f x) ^ 2 - a| := by
      rw [← abs_of_nonneg hsum_nn, ← abs_mul]
      congr 1
      nlinarith [hsqa]
    have hlin : Real.sqrt a * r ≤ |(f x) ^ 2 - a| := by
      rw [← hfac]
      have hr1 : r ≤ |f x - Real.sqrt a| := hnot.le
      have hr2 : Real.sqrt a ≤ f x + Real.sqrt a := by linarith
      calc Real.sqrt a * r
          ≤ Real.sqrt a * |f x - Real.sqrt a| :=
            mul_le_mul_of_nonneg_left hr1 (Real.sqrt_nonneg a)
        _ ≤ (f x + Real.sqrt a) * |f x - Real.sqrt a| :=
            mul_le_mul_of_nonneg_right hr2 (abs_nonneg _)
        _ = |f x - Real.sqrt a| * (f x + Real.sqrt a) := by ring
    have hsq_le : (Real.sqrt a * r) ^ 2 ≤ ((f x) ^ 2 - a) ^ 2 := by
      rw [← sq_abs ((f x) ^ 2 - a)]
      exact sq_le_sq' (by linarith [mul_nonneg (Real.sqrt_nonneg a) hr.le]) hlin
    calc a * r ^ 2 = (Real.sqrt a * r) ^ 2 := by rw [mul_pow, hsqa]
      _ ≤ ((f x) ^ 2 - a) ^ 2 := hsq_le
  have hsum : (bad.card : ℝ) * (a * r ^ 2) ≤ ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 := by
    calc (bad.card : ℝ) * (a * r ^ 2)
        = ∑ _x ∈ bad, (a * r ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, ((f x) ^ 2 - a) ^ 2 := Finset.sum_le_sum hterm
      _ ≤ ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
  have hsum_le : ∑ x ∈ S, ((f x) ^ 2 - a) ^ 2 ≤ M * (S.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hM hS.le
    rw [mul_inv_cancel_left₀ hS.ne'] at h1
    linarith
  have hmul : (bad.card : ℝ) * (a * r ^ 2) ≤ M * (S.card : ℝ) := hsum.trans hsum_le
  have har : 0 < a * r ^ 2 := by positivity
  rw [div_le_div_iff₀ hS har]
  nlinarith

private lemma rpow_mul_neg_sq {p : ℕ} (hp : p.Prime) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) :
    0 < (p : ℝ) ^ (-η) ∧
      0 < (p : ℝ) ^ (1 - 2 * η) ∧
      (p : ℝ) * ((p : ℝ) ^ (-η)) ^ 2 = (p : ℝ) ^ (1 - 2 * η) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hU : 1 < (p : ℝ) ^ η := Real.one_lt_rpow hp1 hη0
  have hU_pos : 0 < (p : ℝ) ^ (-η) := by
    rw [Real.rpow_neg hp_pos.le]
    exact inv_pos.mpr (zero_lt_one.trans hU)
  have hpow1 : 1 < (p : ℝ) ^ (1 - 2 * η) := Real.one_lt_rpow hp1 (by linarith)
  have hpow_pos : 0 < (p : ℝ) ^ (1 - 2 * η) := zero_lt_one.trans hpow1
  have heq : (p : ℝ) * ((p : ℝ) ^ (-η)) ^ 2 = (p : ℝ) ^ (1 - 2 * η) := by
    calc (p : ℝ) * ((p : ℝ) ^ (-η)) ^ 2
        = (p : ℝ) ^ (1 : ℝ) * ((p : ℝ) ^ (-η) * (p : ℝ) ^ (-η)) := by
          rw [Real.rpow_one, sq]
      _ = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-η + -η) := by rw [← Real.rpow_add hp_pos]
      _ = (p : ℝ) ^ ((1 : ℝ) + (-η + -η)) := by rw [← Real.rpow_add hp_pos]
      _ = (p : ℝ) ^ (1 - 2 * η) := by ring_nf
  exact ⟨hU_pos, hpow_pos, heq⟩

private lemma rpow_neg_le_div_inv {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k) {c : ℝ}
    (hc : 0 < c) (hbound : (c⁻¹) ^ k ≤ (p : ℝ)) :
    (p : ℝ) ^ (-(1 / (k : ℝ))) ≤ c := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_ne : k ≠ 0 := by omega
  have hpow_eq : ((p : ℝ) ^ (1 / (k : ℝ))) ^ k = (p : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    have hmul : (1 / (k : ℝ)) * (k : ℝ) = 1 := by field_simp [hk_pos.ne']
    rw [hmul, Real.rpow_one]
  have hbase : c⁻¹ ≤ (p : ℝ) ^ (1 / (k : ℝ)) := by
    rw [← hpow_eq] at hbound
    exact (pow_le_pow_iff_left₀ (by positivity) (Real.rpow_nonneg hp_pos.le _) hk_ne).mp hbound
  have h1k : 0 < (p : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_pos_of_pos hp_pos _
  rw [Real.rpow_neg hp_pos.le, inv_le_comm₀ h1k hc]
  exact hbase

private lemma card_piFinset_coord_bad {K : ℕ} (hK : 1 ≤ K) {α : Type*}
    (V : Finset α) (P : α → Prop) [DecidablePred P] (j : Fin K) :
    ((Fintype.piFinset fun _ : Fin K ↦ V).filter (fun f ↦ ¬ P (f j))).card * V.card =
      (V.filter (fun x ↦ ¬ P x)).card * V.card ^ K := by
  classical
  let rest := Fintype.piFinset fun _ : {i : Fin K // i ≠ j} ↦ V
  let fwd : (Fin K → α) → α × ({i : Fin K // i ≠ j} → α) := fun f ↦ (f j, fun i ↦ f i.1)
  let bwd : α × ({i : Fin K // i ≠ j} → α) → (Fin K → α) :=
    fun p i ↦ if h : i = j then p.1 else p.2 ⟨i, h⟩
  have hcard_bij :
      ((Fintype.piFinset fun _ : Fin K ↦ V).filter (fun f ↦ ¬ P (f j))).card =
        ((V.filter (fun x ↦ ¬ P x)) ×ˢ rest).card := by
    refine Finset.card_nbij' fwd bwd ?_ ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hf
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset]
      exact ⟨⟨hf.1 j, hf.2⟩, fun i ↦ hf.1 i.1⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Fintype.mem_piFinset] at hp
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ ?_, ?_⟩
      · dsimp only [bwd]; split_ifs
        · exact hp.1.1
        · exact hp.2 _
      · dsimp only [bwd]; simp [hp.1.2]
    · intro f _
      ext i
      dsimp only [fwd, bwd]
      split_ifs with h
      · rw [h]
      · rfl
    · intro p _
      ext1
      · dsimp only [fwd, bwd]; simp
      · ext i; dsimp only [fwd, bwd]; simp [i.2]
  have hrest_card : rest.card = V.card ^ (K - 1) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
  calc ((Fintype.piFinset fun _ : Fin K ↦ V).filter (fun f ↦ ¬ P (f j))).card * V.card
      = (V.filter (fun x ↦ ¬ P x)).card * rest.card * V.card := by
        rw [hcard_bij, Finset.card_product]
    _ = (V.filter (fun x ↦ ¬ P x)).card * (V.card ^ (K - 1) * V.card) := by
        rw [hrest_card]; ring
    _ = (V.filter (fun x ↦ ¬ P x)).card * V.card ^ K := by
        rw [← pow_succ, Nat.sub_add_cancel hK]

private lemma piFinset_all_coord_bad_ratio {K : ℕ} (hK : 1 ≤ K) {α : Type*}
    (V : Finset α) (P : α → Prop) [DecidablePred P] (hV : 0 < V.card) {c : ℝ}
    (hc : ((V.filter (fun x ↦ ¬ P x)).card : ℝ) / (V.card : ℝ) ≤ c) :
    (((Fintype.piFinset fun _ : Fin K ↦ V).filter (fun f ↦ ¬ ∀ j : Fin K, P (f j))).card : ℝ) /
      ((V.card : ℝ) ^ K) ≤ (K : ℝ) * c := by
  have hcard_nat :
      ((Fintype.piFinset fun _ : Fin K ↦ V).filter (fun f ↦ ¬ ∀ j : Fin K, P (f j))).card ≤
        ∑ j : Fin K, ((Fintype.piFinset fun _ : Fin K ↦ V).filter (fun f ↦ ¬ P (f j))).card := by
    classical
    set VK := Fintype.piFinset fun _ : Fin K ↦ V
    have hsub : VK.filter (fun f ↦ ¬ ∀ j : Fin K, P (f j)) ⊆
        Finset.univ.biUnion (fun j : Fin K ↦ VK.filter (fun f ↦ ¬ P (f j))) := by
      intro f hf
      have hf' := Finset.mem_filter.mp hf
      have hnot := hf'.2
      push Not at hnot
      rcases hnot with ⟨j, hj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hf'.1, hj⟩⟩
    have hb : (VK.filter (fun f ↦ ¬ ∀ j : Fin K, P (f j))).card ≤
        (Finset.univ.biUnion (fun j : Fin K ↦ VK.filter (fun f ↦ ¬ P (f j)))).card :=
      Finset.card_le_card hsub
    have hb2 : (Finset.univ.biUnion (fun j : Fin K ↦ VK.filter (fun f ↦ ¬ P (f j)))).card ≤
        ∑ j : Fin K, (VK.filter (fun f ↦ ¬ P (f j))).card :=
      Finset.card_biUnion_le
    convert hb.trans hb2 using 2
  set VK := Fintype.piFinset fun _ : Fin K ↦ V
  have hterm : ∀ j : Fin K,
      ((VK.filter (fun f ↦ ¬ P (f j))).card : ℝ) / ((V.card : ℝ) ^ K) ≤ c := fun j ↦ by
    have hVR : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV
    have hVKR : (0 : ℝ) < (V.card : ℝ) ^ K := by positivity
    have hce : ((VK.filter (fun f ↦ ¬ P (f j))).card : ℝ) * (V.card : ℝ) =
        ((V.filter (fun x ↦ ¬ P x)).card : ℝ) * (V.card : ℝ) ^ K := by
      exact_mod_cast card_piFinset_coord_bad hK V P j
    calc ((VK.filter (fun f ↦ ¬ P (f j))).card : ℝ) / ((V.card : ℝ) ^ K)
        = ((V.filter (fun x ↦ ¬ P x)).card : ℝ) / (V.card : ℝ) := by
          rw [div_eq_div_iff hVKR.ne' hVR.ne']; exact hce
      _ ≤ c := hc
  have hcardR :
      ((VK.filter (fun f ↦ ¬ ∀ j : Fin K, P (f j))).card : ℝ) ≤
        ∑ j : Fin K, ((VK.filter (fun f ↦ ¬ P (f j))).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hVKR : (0 : ℝ) < (V.card : ℝ) ^ K := by
    have : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hV
    positivity
  calc ((VK.filter (fun f ↦ ¬ ∀ j : Fin K, P (f j))).card : ℝ) / ((V.card : ℝ) ^ K)
      ≤ (∑ j : Fin K, ((VK.filter (fun f ↦ ¬ P (f j))).card : ℝ)) / ((V.card : ℝ) ^ K) :=
        div_le_div_of_nonneg_right hcardR hVKR.le
    _ = ∑ j : Fin K, ((VK.filter (fun f ↦ ¬ P (f j))).card : ℝ) / ((V.card : ℝ) ^ K) :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _j : Fin K, c := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (K : ℝ) * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma avgSqDistToVertices_lower {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : ℕ} (hN : 1 ≤ N)
    (α : cyclotomicSubfield p) :
    5 / 36 ≤ avgSqDistToVertices hp N α := by
  have hp3 : 3 ≤ p := odd_prime_three_le hp hodd
  have h59 := inv_sub_sq_bound hp3
  rw [avgSqDistToVertices_eq hp hN α]
  have hform : (1 / 4 : ℝ) * (1 - 1 / (p : ℝ) - 1 / (p : ℝ) ^ 2) =
      1 / 4 - 1 / (4 * (p : ℝ)) - 1 / (4 * (p : ℝ) ^ 2) := by ring
  linarith [sq_nonneg (normalizedDist hp N 0 α)]

private lemma bad_normalizedDist_vertex_ratio_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : ℕ} (hN : 1 ≤ N)
    {α : cyclotomicSubfield p} (hα : α ∈ cyclotomicBox p N) :
    (((cyclotomicVertices p N).filter (fun x ↦
        ¬ |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| ≤
          (p : ℝ) ^ (-η))).card : ℝ) / ((cyclotomicVertices p N).card : ℝ) ≤
      22 / (p : ℝ) ^ (1 - 2 * η) := by
  have hV_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) := by
    rw [card_cyclotomicVertices hp hN]; positivity
  have hA : 5 / 36 ≤ avgSqDistToVertices hp N α := avgSqDistToVertices_lower hp hodd hN α
  have hA_pos : 0 < avgSqDistToVertices hp N α := by linarith
  obtain ⟨hr_pos, hpow_pos, hr_eq⟩ := rpow_mul_neg_sq hp hη0 hη1
  have hM : ((cyclotomicVertices p N).card : ℝ)⁻¹ *
      ∑ x ∈ cyclotomicVertices p N,
        ((normalizedDist hp N α x) ^ 2 - avgSqDistToVertices hp N α) ^ 2 ≤ 3 / (p : ℝ) := by
    rw [← secondMomentToVertices_def hp N α]
    exact (secondMomentToVertices_le hp hodd hN hα).2
  have hcheb := chebyshev_sq_filter_bound (cyclotomicVertices p N) (normalizedDist hp N α)
    (avgSqDistToVertices hp N α) ((p : ℝ) ^ (-η)) (3 / (p : ℝ)) hV_pos hA_pos hr_pos
    (fun x _ ↦ normalizedDist_nonneg hp N α x) hM
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hden : (5 / 36 : ℝ) * ((p : ℝ) ^ (-η)) ^ 2 ≤
      avgSqDistToVertices hp N α * ((p : ℝ) ^ (-η)) ^ 2 :=
    mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  have hden_pos : 0 < (5 / 36 : ℝ) * ((p : ℝ) ^ (-η)) ^ 2 := by positivity
  calc (((cyclotomicVertices p N).filter (fun x ↦
          ¬ |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-η))).card : ℝ) / ((cyclotomicVertices p N).card : ℝ)
      ≤ (3 / (p : ℝ)) / (avgSqDistToVertices hp N α * ((p : ℝ) ^ (-η)) ^ 2) := hcheb
    _ ≤ (3 / (p : ℝ)) / ((5 / 36 : ℝ) * ((p : ℝ) ^ (-η)) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden
    _ = (108 / 5 : ℝ) / (p : ℝ) ^ (1 - 2 * η) := by
        rw [div_div, div_eq_div_iff (by positivity) hpow_pos.ne', ← hr_eq]
        ring
    _ ≤ 22 / (p : ℝ) ^ (1 - 2 * η) :=
        div_le_div_of_nonneg_right (by norm_num) hpow_pos.le

private lemma secondMomentToVertices_zero_add_sq_le {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    {N : ℕ} (hN : 1 ≤ N) :
    ((cyclotomicVertices p N).card : ℝ)⁻¹ *
        ∑ β ∈ cyclotomicVertices p N, ((normalizedDist hp N 0 β) ^ 2 - 1 / 4) ^ 2 ≤
      1 / (4 * (p : ℝ) ^ 2) := by
  let V := cyclotomicVertices p N
  let A₀ := avgSqDistToVertices hp N 0
  have hcard_ne : (V.card : ℝ) ≠ 0 := by
    rw [card_cyclotomicVertices hp hN]; positivity
  have hsum_zero : ∑ β ∈ V, ((normalizedDist hp N 0 β) ^ 2 - A₀) = 0 := by
    have hAdef : A₀ = (V.card : ℝ)⁻¹ * ∑ β ∈ V, (normalizedDist hp N 0 β) ^ 2 :=
      avgSqDistToVertices_def hp N 0
    have hmul : ∑ β ∈ V, (normalizedDist hp N 0 β) ^ 2 = (V.card : ℝ) * A₀ := by
      rw [hAdef, mul_inv_cancel_left₀ hcard_ne]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hmul, sub_self]
  have hvar_split :
      (V.card : ℝ)⁻¹ * ∑ β ∈ V, ((normalizedDist hp N 0 β) ^ 2 - 1 / 4) ^ 2 =
        secondMomentToVertices hp N 0 + (A₀ - 1 / 4) ^ 2 := by
    have hexp : ∀ β : cyclotomicSubfield p,
        ((normalizedDist hp N 0 β) ^ 2 - 1 / 4) ^ 2 =
          ((normalizedDist hp N 0 β) ^ 2 - A₀) ^ 2 +
            2 * (A₀ - 1 / 4) * ((normalizedDist hp N 0 β) ^ 2 - A₀) + (A₀ - 1 / 4) ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
      hsum_zero, mul_zero, add_zero]
    rw [mul_add, ← secondMomentToVertices_def hp N 0, inv_mul_cancel_left₀ hcard_ne]
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast odd_prime_three_le hp hodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hE0 : (euclideanNorm hp 0) ^ 2 = 0 := by
    rw [euclideanNorm_sq]; simp
  have hT0 : (Algebra.trace ℚ (cyclotomicSubfield p) 0 : ℝ) = 0 := by
    rw [map_zero, Rat.cast_zero]
  have hD4 : (2 * (N : ℝ) * (p : ℝ) * Real.sqrt ((p : ℝ) - 1)) ^ 4 =
      16 * (N : ℝ) ^ 4 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, show (Real.sqrt ((p : ℝ) - 1)) ^ 4 =
      ((Real.sqrt ((p : ℝ) - 1)) ^ 2) ^ 2 by ring, Real.sq_sqrt hp1_pos.le]
    ring
  have hM0 : secondMomentToVertices hp N 0 =
      ((p : ℝ) ^ 4 - (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + (p : ℝ) + 2) /
        (8 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2) := by
    rw [secondMomentToVertices_eq hp hN 0, hE0, hT0, hD4]
    field_simp [hN_pos.ne', hp_pos.ne', hp1_pos.ne']
    ring
  have hA0 : A₀ - 1 / 4 = -((p : ℝ) + 1) / (4 * (p : ℝ) ^ 2) := by
    dsimp [A₀]
    rw [avgSqDistToVertices_eq hp hN 0, normalizedDist_self]
    field_simp [hp_pos.ne']
    ring
  rw [hvar_split, hM0, hA0]
  have hden : 0 < 16 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2 := by positivity
  rw [← sub_nonneg]
  have hid :
      1 / (4 * (p : ℝ) ^ 2) -
          (((p : ℝ) ^ 4 - (p : ℝ) ^ 3 - 3 * (p : ℝ) ^ 2 + (p : ℝ) + 2) /
            (8 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2) +
            (-((p : ℝ) + 1) / (4 * (p : ℝ) ^ 2)) ^ 2) =
        ((p : ℝ) ^ 4 - 6 * (p : ℝ) ^ 3 + 12 * (p : ℝ) ^ 2 - 2 * (p : ℝ) - 5) /
          (16 * (p : ℝ) ^ 4 * ((p : ℝ) - 1) ^ 2) := by
    field_simp [hp_pos.ne', hp1_pos.ne']
    ring
  rw [hid]
  refine div_nonneg ?_ hden.le
  set q : ℝ := (p : ℝ) - 3
  have hq : 0 ≤ q := by linarith
  have hpoly : (p : ℝ) ^ 4 - 6 * (p : ℝ) ^ 3 + 12 * (p : ℝ) ^ 2 - 2 * (p : ℝ) - 5 =
      q ^ 4 + 6 * q ^ 3 + 12 * q ^ 2 + 16 * q + 16 := by
    have hpq : (p : ℝ) = q + 3 := by ring
    rw [hpq]
    ring
  rw [hpoly]
  positivity

private lemma bad_zero_vertex_near_half_ratio_le {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2)
    {p : ℕ} (hp : p.Prime) (hodd : Odd p) {N : ℕ} (hN : 1 ≤ N) :
    (((cyclotomicVertices p N).filter (fun β ↦
        ¬ ((1 / 2 : ℝ) - (p : ℝ) ^ (-η) ≤ normalizedDist hp N 0 β ∧
          normalizedDist hp N 0 β ≤ 1 / 2))).card : ℝ) /
        ((cyclotomicVertices p N).card : ℝ) ≤ 22 / (p : ℝ) ^ (1 - 2 * η) := by
  have hV_pos : (0 : ℝ) < ((cyclotomicVertices p N).card : ℝ) := by
    rw [card_cyclotomicVertices hp hN]; positivity
  obtain ⟨hr_pos, hpow_pos, hr_eq⟩ := rpow_mul_neg_sq hp hη0 hη1
  have hcheb := chebyshev_sq_filter_bound (cyclotomicVertices p N) (normalizedDist hp N 0)
    (1 / 4) ((p : ℝ) ^ (-η)) (1 / (4 * (p : ℝ) ^ 2)) hV_pos (by norm_num) hr_pos
    (fun β _ ↦ normalizedDist_nonneg hp N 0 β) (secondMomentToVertices_zero_add_sq_le hp hodd hN)
  have heq :
      (cyclotomicVertices p N).filter (fun β ↦
        ¬ ((1 / 2 : ℝ) - (p : ℝ) ^ (-η) ≤ normalizedDist hp N 0 β ∧
          normalizedDist hp N 0 β ≤ 1 / 2)) =
      (cyclotomicVertices p N).filter (fun β ↦
        ¬ |normalizedDist hp N 0 β - Real.sqrt (1 / 4 : ℝ)| ≤ (p : ℝ) ^ (-η)) := by
    ext β
    simp only [Finset.mem_filter, abs_sub_le_iff]
    have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
    constructor
    · rintro ⟨hβ, hnot⟩
      refine ⟨hβ, fun h ↦ hnot ⟨by linarith [h.2], ?_⟩⟩
      exact normalizedDist_zero_le_half_of_mem_box hp N
        (cyclotomicVertices_subset_cyclotomicBox p N hβ)
    · rintro ⟨hβ, hnot⟩
      exact ⟨hβ, fun h ↦ hnot ⟨by linarith [h.2], by linarith [h.1]⟩⟩
  rw [heq]
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast odd_prime_three_le hp hodd
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  calc (((cyclotomicVertices p N).filter (fun β ↦
          ¬ |normalizedDist hp N 0 β - Real.sqrt (1 / 4 : ℝ)| ≤ (p : ℝ) ^ (-η))).card : ℝ) /
          ((cyclotomicVertices p N).card : ℝ)
      ≤ (1 / (4 * (p : ℝ) ^ 2)) / ((1 / 4 : ℝ) * ((p : ℝ) ^ (-η)) ^ 2) := hcheb
    _ = 1 / ((p : ℝ) * (p : ℝ) ^ (1 - 2 * η)) := by
        rw [div_div, div_eq_div_iff (by positivity) (by positivity), ← hr_eq]
        ring
    _ ≤ 22 / (p : ℝ) ^ (1 - 2 * η) := by
        rw [div_le_div_iff₀ (by positivity) hpow_pos]
        nlinarith [hpow_pos]

private lemma abs_cos_lateralAngle_le_of_edges {ε η₀ ε₁ dαj dαk djk : ℝ}
    (hη₀_pos : 0 < η₀) (hη₀_ε64 : η₀ ≤ ε / 64)
    (hε₁_pos : 0 < ε₁) (hε₁_ε32 : ε₁ ≤ ε / 32)
    (hdαj_nn : 0 ≤ dαj) (hdαj_le1 : dαj ≤ 1) (hdαj_ge14 : 1 / 4 ≤ dαj)
    (hdαj_diff : |dαj - 1 / 2| ≤ η₀)
    (hdαk_le1 : dαk ≤ 1) (hdαk_ge14 : 1 / 4 ≤ dαk)
    (hdαk_diff : |dαk - 1 / 2| ≤ η₀)
    (hdjk_nn : 0 ≤ djk) (hdjk_le1 : djk ≤ 1) (hdjk_diff : |djk - 1 / Real.sqrt 2| ≤ ε₁) :
    |(dαj ^ 2 + dαk ^ 2 - djk ^ 2) / (2 * dαj * dαk)| ≤ ε := by
  have hlat : ∀ {d : ℝ}, 0 ≤ d → d ≤ 1 → |d - 1 / 2| ≤ η₀ → |d ^ 2 - 1 / 4| ≤ 2 * η₀ :=
    fun {d} _ hd1 hdiff ↦ by
      have hfac : d ^ 2 - 1 / 4 = (d - 1 / 2) * (d + 1 / 2) := by ring
      have hsum_nn : 0 ≤ d + 1 / 2 := by linarith
      rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
      linarith [mul_le_mul hdiff (by linarith : d + 1 / 2 ≤ 2) hsum_nn hη₀_pos.le]
  have hlat_j : |dαj ^ 2 - 1 / 4| ≤ 2 * η₀ := hlat hdαj_nn hdαj_le1 hdαj_diff
  have hlat_k : |dαk ^ 2 - 1 / 4| ≤ 2 * η₀ := hlat (by linarith) hdαk_le1 hdαk_diff
  have hbase_jk : |djk ^ 2 - 1 / 2| ≤ 2 * ε₁ := by
    have h1s2 : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
    have hfac : djk ^ 2 - 1 / 2 = (djk - 1 / Real.sqrt 2) * (djk + 1 / Real.sqrt 2) := by
      have hs2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      nlinarith
    have hsum_nn : 0 ≤ djk + 1 / Real.sqrt 2 := by positivity
    have hsum_le : djk + 1 / Real.sqrt 2 ≤ 2 := by linarith
    rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
    calc |djk - 1 / Real.sqrt 2| * (djk + 1 / Real.sqrt 2)
        ≤ ε₁ * 2 := mul_le_mul hdjk_diff hsum_le hsum_nn hε₁_pos.le
      _ = 2 * ε₁ := by ring
  have hnum_le : |dαj ^ 2 + dαk ^ 2 - djk ^ 2| ≤ 4 * η₀ + 2 * ε₁ := by
    have hnum_eq : dαj ^ 2 + dαk ^ 2 - djk ^ 2 =
        (dαj ^ 2 - 1 / 4) + (dαk ^ 2 - 1 / 4) - (djk ^ 2 - 1 / 2) := by ring
    rw [hnum_eq]
    have ht1 := abs_sub_le ((dαj ^ 2 - 1 / 4) + (dαk ^ 2 - 1 / 4)) 0 (djk ^ 2 - 1 / 2)
    rw [sub_zero, zero_sub, abs_neg] at ht1
    have ht2 := abs_add_le (dαj ^ 2 - 1 / 4) (dαk ^ 2 - 1 / 4)
    linarith
  have hden_ge : 1 / 8 ≤ 2 * dαj * dαk := by
    have hprod : (1 / 4 : ℝ) * (1 / 4) ≤ dαj * dαk :=
      mul_le_mul hdαj_ge14 hdαk_ge14 (by norm_num) hdαj_nn
    linarith
  have hden_pos : 0 < 2 * dαj * dαk := by linarith
  rw [abs_div, abs_of_pos hden_pos]
  calc |dαj ^ 2 + dαk ^ 2 - djk ^ 2| / (2 * dαj * dαk)
      ≤ (4 * η₀ + 2 * ε₁) / (1 / 8) :=
        div_le_div₀ (by positivity) hnum_le (by norm_num) hden_ge
    _ = 32 * η₀ + 16 * ε₁ := by ring
    _ ≤ 32 * (ε / 64) + 16 * (ε / 32) := by linarith
    _ = ε := by ring

/-! ### Super-regular pyramids with apex in $\mathscr{B}(p, N)$ -/

/-- Almost all pyramids with apex $\alpha \in \mathscr{B}(p, N)$ and $K$-polytopal base
$(\beta_1, \dots, \beta_K) \in \mathcal{V}(p, N)^K$ have super-regular bases (all pairwise base
distances within $\varepsilon$ of $1/\sqrt{2}$) and nearly equal lateral edge lengths
($|\mathfrak{d}_{p, N}(\alpha, \beta_j) - \mathfrak{d}_{p, N}(\alpha, \beta_k)| \le \varepsilon$).
-/
theorem almost_all_pyramids_superRegular {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 2 ≤ K) :
    ∃ p₀ : ℕ, p₀.Prime ∧
      ∀ {p : ℕ} (hp : p.Prime), p₀ ≤ p → ∀ {N : ℕ}, 1 ≤ N →
        ∀ {α : cyclotomicSubfield p}, α ∈ cyclotomicBox p N →
          1 - ε ≤
            (((Fintype.piFinset fun _ : Fin K ↦ cyclotomicVertices p N).filter (fun β ↦
              (∀ j k : Fin K, j < k →
                |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ ε) ∧
              (∀ j k : Fin K,
                |normalizedDist hp N α (β j) - normalizedDist hp N α (β k)| ≤ ε))).card : ℝ) /
              (((cyclotomicVertices p N).card : ℝ) ^ K) := by
  classical
  obtain ⟨C₁, C₂, hC₁, hC₂, hKeps⟩ := prop_good_polytopes_ge
  let ε₀ : ℝ := min ε (1 / 2)
  have hε₀0 : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀1 : ε₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  let m1 : ℕ := Nat.ceil (C₁ / ε₀) + 1
  let m2 : ℕ := Nat.ceil (2 * C₂ * (K : ℝ) ^ 2 / (ε * ε₀ ^ 2))
  let m3 : ℕ := Nat.ceil ((2 / ε) ^ 4)
  let m4 : ℕ := Nat.ceil ((44 * (K : ℝ) / ε) ^ 2)
  let M : ℕ := max 3 (max m1 (max m2 (max m3 m4)))
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes M
  refine ⟨p₀, hp₀_prime, fun {p} hp hp_ge_p₀ {N} hN {α} hα ↦ ?_⟩
  have hp_ge : M ≤ p := hp₀_ge.trans hp_ge_p₀
  have hp3 : 3 ≤ p := by dsimp [M] at hp_ge; omega
  have hodd : Odd p := three_le_prime_odd hp hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt_C₁ : C₁ / ε₀ < (p : ℝ) := by
    have hnat : m1 ≤ p := by dsimp [M] at hp_ge; omega
    have hR : (Nat.ceil (C₁ / ε₀) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (C₁ / ε₀)]
  have hp_C₂ : 2 * C₂ * (K : ℝ) ^ 2 / (ε * ε₀ ^ 2) ≤ (p : ℝ) := by
    have hnat : m2 ≤ p := by dsimp [M] at hp_ge; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
  have hp_2ε : (2 / ε) ^ 4 ≤ (p : ℝ) := by
    have hnat : m3 ≤ p := by dsimp [M] at hp_ge; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
  have hp_44K : (44 * (K : ℝ) / ε) ^ 2 ≤ (p : ℝ) := by
    have hnat : m4 ≤ p := by dsimp [M] at hp_ge; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
  have hbase_good := hKeps hε₀0 hε₀1 hN hK hp hp_gt_C₁
  set V := cyclotomicVertices p N
  set VK := Fintype.piFinset fun _ : Fin K ↦ V
  have hV_pos : 0 < V.card := by rw [card_cyclotomicVertices hp hN]; positivity
  have hVK_card : (VK.card : ℝ) = (V.card : ℝ) ^ K := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  have hVK_pos : 0 < (V.card : ℝ) ^ K := by
    rw [card_cyclotomicVertices hp hN]; positivity
  let BaseGood : (Fin K → cyclotomicSubfield p) → Prop :=
    fun β ↦ ∀ j k : Fin K, j < k → |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ ε₀
  have hbase_bad : ((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) / ((V.card : ℝ) ^ K) ≤ ε / 2 := by
    have hden_pos : 0 < ε * ε₀ ^ 2 := by positivity
    have hmul : 2 * C₂ * (K : ℝ) ^ 2 ≤ (p : ℝ) * (ε * ε₀ ^ 2) :=
      (div_le_iff₀ hden_pos).mp hp_C₂
    have hC₂_le : C₂ * (K : ℝ) ^ 2 / (ε₀ ^ 2 * (p : ℝ)) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hadd :
        ((VK.filter BaseGood).card : ℝ) + ((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) =
          (V.card : ℝ) ^ K := by
      rw [← hVK_card]
      exact_mod_cast Finset.card_filter_add_card_filter_not BaseGood
    have hbg' : 1 - C₂ * (K : ℝ) ^ 2 / (ε₀ ^ 2 * (p : ℝ)) ≤
        ((VK.filter BaseGood).card : ℝ) / ((V.card : ℝ) ^ K) := by
      convert hbase_good using 2
    have hneg_le : ((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) / ((V.card : ℝ) ^ K) ≤
        C₂ * (K : ℝ) ^ 2 / (ε₀ ^ 2 * (p : ℝ)) := by
      rw [div_le_iff₀ hVK_pos]
      have h1 := (le_div_iff₀ hVK_pos).mp hbg'
      linarith
    exact hneg_le.trans hC₂_le
  have h14 : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ε / 2 := by
    rw [show -(1 / 4 : ℝ) = -(1 / ((4 : ℕ) : ℝ)) by norm_num]
    exact rpow_neg_le_div_inv hp 4 (by norm_num) (by positivity) (by simpa [inv_div] using hp_2ε)
  have h12 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε / (44 * (K : ℝ)) := by
    rw [show -(1 / 2 : ℝ) = -(1 / ((2 : ℕ) : ℝ)) by norm_num]
    exact rpow_neg_le_div_inv hp 2 (by norm_num) (by positivity) (by simpa [inv_div] using hp_44K)
  have hbad_lat1 :
      ((V.filter (fun x ↦
          ¬ |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-(1 / 4 : ℝ)))).card : ℝ) / (V.card : ℝ) ≤
        ε / (2 * (K : ℝ)) := by
    have h4 := bad_normalizedDist_vertex_ratio_le (η := 1 / 4) (by norm_num) (by norm_num)
      hp hodd hN hα
    have h22 : 22 / (p : ℝ) ^ (1 - 2 * (1 / 4 : ℝ)) ≤ ε / (2 * (K : ℝ)) := by
      rw [show 1 - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, div_eq_mul_inv,
        ← Real.rpow_neg hp_pos.le]
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      calc 22 * (p : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ 22 * (ε / (44 * (K : ℝ))) := mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ = ε / (2 * (K : ℝ)) := by field_simp [hK_pos.ne']; ring
    exact (by convert h4.trans h22 using 2)
  have hbad_lat :
      ((VK.filter (fun β ↦ ¬ ∀ j : Fin K,
          |normalizedDist hp N α (β j) - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-(1 / 4 : ℝ)))).card : ℝ) / ((V.card : ℝ) ^ K) ≤
        ε / 2 := by
    have h1 := piFinset_all_coord_bad_ratio (by omega : 1 ≤ K) V
      (fun x ↦ |normalizedDist hp N α x - Real.sqrt (avgSqDistToVertices hp N α)| ≤
        (p : ℝ) ^ (-(1 / 4 : ℝ))) hV_pos (by convert hbad_lat1 using 2)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hid : (K : ℝ) * (ε / (2 * (K : ℝ))) = ε / 2 := by
      field_simp [hK_pos.ne']
    exact (by convert h1.trans_eq hid using 2)
  let Good := fun β : Fin K → cyclotomicSubfield p ↦
    (∀ j k : Fin K, j < k → |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ ε) ∧
    (∀ j k : Fin K, |normalizedDist hp N α (β j) - normalizedDist hp N α (β k)| ≤ ε)
  have hsub_bad : VK.filter (fun β ↦ ¬ Good β) ⊆
      VK.filter (fun β ↦ ¬ BaseGood β) ∪
        VK.filter (fun β ↦ ¬ ∀ j : Fin K,
          |normalizedDist hp N α (β j) - Real.sqrt (avgSqDistToVertices hp N α)| ≤
            (p : ℝ) ^ (-(1 / 4 : ℝ))) := by
    intro β hβ
    rw [Finset.mem_filter] at hβ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hnot
    rcases not_or.mp hnot with ⟨hn1, hn2⟩
    have hb1 : BaseGood β := by
      by_contra hc
      exact hn1 ⟨hβ.1, hc⟩
    have hb2 : ∀ j : Fin K,
        |normalizedDist hp N α (β j) - Real.sqrt (avgSqDistToVertices hp N α)| ≤
          (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
      by_contra hc
      exact hn2 ⟨hβ.1, hc⟩
    refine hβ.2 ⟨fun j k hjk ↦ (hb1 j k hjk).trans hε₀_le, fun j k ↦ ?_⟩
    have htri := abs_sub_le (normalizedDist hp N α (β j))
      (Real.sqrt (avgSqDistToVertices hp N α)) (normalizedDist hp N α (β k))
    rw [abs_sub_comm (Real.sqrt (avgSqDistToVertices hp N α)) (normalizedDist hp N α (β k))] at htri
    linarith [hb2 j, hb2 k]
  have htotal_bad :
      ((VK.filter (fun β ↦ ¬ Good β)).card : ℝ) / (VK.card : ℝ) ≤ ε := by
    rw [hVK_card]
    have hcard_le :
        ((VK.filter (fun β ↦ ¬ Good β)).card : ℝ) ≤
          ((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) +
          ((VK.filter (fun β ↦ ¬ ∀ j : Fin K,
            |normalizedDist hp N α (β j) - Real.sqrt (avgSqDistToVertices hp N α)| ≤
              (p : ℝ) ^ (-(1 / 4 : ℝ)))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_bad).trans (Finset.card_union_le _ _)
    calc ((VK.filter (fun β ↦ ¬ Good β)).card : ℝ) / ((V.card : ℝ) ^ K)
        ≤ (((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) +
            ((VK.filter (fun β ↦ ¬ ∀ j : Fin K,
              |normalizedDist hp N α (β j) - Real.sqrt (avgSqDistToVertices hp N α)| ≤
                (p : ℝ) ^ (-(1 / 4 : ℝ)))).card : ℝ)) / ((V.card : ℝ) ^ K) :=
          div_le_div_of_nonneg_right hcard_le hVK_pos.le
      _ = ((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) / ((V.card : ℝ) ^ K) +
            ((VK.filter (fun β ↦ ¬ ∀ j : Fin K,
              |normalizedDist hp N α (β j) - Real.sqrt (avgSqDistToVertices hp N α)| ≤
                (p : ℝ) ^ (-(1 / 4 : ℝ)))).card : ℝ) / ((V.card : ℝ) ^ K) :=
          add_div _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hbase_bad hbad_lat
      _ = ε := by ring
  have hcomp := filter_complement_ratio VK Good (by rw [hVK_card]; exact hVK_pos) htotal_bad
  rw [hVK_card] at hcomp
  convert hcomp using 2

/-- Almost all pyramids with base in $\mathcal{V}(p, N)^K$ and apex $\alpha \in \mathscr{B}(p, N)$
sufficiently close to the origin have super-regular bases (edges within $\varepsilon$ of
$1/\sqrt{2}$), lateral edges within $\varepsilon$ of $1/2$, and lateral face apex angles near
$\pi / 2$ ($|\cos(\widehat{\beta_j \alpha \beta_k})| \le \varepsilon$). -/
theorem almost_all_pyramids_near_origin {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 2 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p₀ : ℕ, p₀.Prime ∧
      ∀ {p : ℕ} (hp : p.Prime), p₀ ≤ p → ∀ {N : ℕ}, 1 ≤ N →
        ∀ {α : cyclotomicSubfield p}, α ∈ cyclotomicBox p N →
          normalizedDist hp N 0 α ≤ δ →
            1 - ε ≤
              (((Fintype.piFinset fun _ : Fin K ↦ cyclotomicVertices p N).filter (fun β ↦
                (∀ j k : Fin K, j < k →
                  |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ ε) ∧
                (∀ j : Fin K, |normalizedDist hp N α (β j) - 1 / 2| ≤ ε ∧ β j ≠ α) ∧
                (∀ j k : Fin K, j < k →
                  |Real.cos (triangleAngle hp α (β j) (β k))| ≤ ε))).card : ℝ) /
                (((cyclotomicVertices p N).card : ℝ) ^ K) := by
  classical
  obtain ⟨C₁, C₂, hC₁, hC₂, hKeps⟩ := prop_good_polytopes_ge
  let η₀ : ℝ := min (ε / 64) (1 / 4)
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by norm_num)
  have hη₀_ε64 : η₀ ≤ ε / 64 := min_le_left _ _
  have hη₀_14 : η₀ ≤ 1 / 4 := min_le_right _ _
  have hη₀_ε : η₀ ≤ ε := hη₀_ε64.trans (by linarith)
  let δ : ℝ := η₀ / 2
  have hδ_pos : 0 < δ := by positivity
  let ε₁ : ℝ := min (ε / 32) (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_lt1 : ε₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε₁_ε32 : ε₁ ≤ ε / 32 := min_le_left _ _
  have hε₁_ε : ε₁ ≤ ε := hε₁_ε32.trans (by linarith)
  let m1 : ℕ := Nat.ceil (C₁ / ε₁) + 1
  let m2 : ℕ := Nat.ceil (2 * C₂ * (K : ℝ) ^ 2 / (ε * ε₁ ^ 2))
  let m3 : ℕ := Nat.ceil ((2 / η₀) ^ 4)
  let m4 : ℕ := Nat.ceil ((44 * (K : ℝ) / ε) ^ 2)
  let M : ℕ := max 3 (max m1 (max m2 (max m3 m4)))
  obtain ⟨p₀, hp₀_ge, hp₀_prime⟩ := Nat.exists_infinite_primes M
  refine ⟨δ, hδ_pos, p₀, hp₀_prime, fun {p} hp hp_ge_p₀ {N} hN {α} hα hδα ↦ ?_⟩
  have hp_ge : M ≤ p := hp₀_ge.trans hp_ge_p₀
  have hp3 : 3 ≤ p := by dsimp [M] at hp_ge; omega
  have hodd : Odd p := three_le_prime_odd hp hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_gt_C₁ : C₁ / ε₁ < (p : ℝ) := by
    have hnat : m1 ≤ p := by dsimp [M] at hp_ge; omega
    have hR : (Nat.ceil (C₁ / ε₁) : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil (C₁ / ε₁)]
  have hp_C₂ : 2 * C₂ * (K : ℝ) ^ 2 / (ε * ε₁ ^ 2) ≤ (p : ℝ) := by
    have hnat : m2 ≤ p := by dsimp [M] at hp_ge; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
  have hp_η₀ : (2 / η₀) ^ 4 ≤ (p : ℝ) := by
    have hnat : m3 ≤ p := by dsimp [M] at hp_ge; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
  have hp_44K : (44 * (K : ℝ) / ε) ^ 2 ≤ (p : ℝ) := by
    have hnat : m4 ≤ p := by dsimp [M] at hp_ge; omega
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hnat)
  have hbase_good := hKeps hε₁_pos hε₁_lt1 hN hK hp hp_gt_C₁
  set V := cyclotomicVertices p N
  set VK := Fintype.piFinset fun _ : Fin K ↦ V
  have hV_pos : 0 < V.card := by rw [card_cyclotomicVertices hp hN]; positivity
  have hVK_card : (VK.card : ℝ) = (V.card : ℝ) ^ K := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  have hVK_pos : 0 < (V.card : ℝ) ^ K := by
    rw [card_cyclotomicVertices hp hN]; positivity
  let BaseGood : (Fin K → cyclotomicSubfield p) → Prop :=
    fun β ↦ ∀ j k : Fin K, j < k → |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ ε₁
  have hbase_bad : ((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) / ((V.card : ℝ) ^ K) ≤ ε / 2 := by
    have hden_pos : 0 < ε * ε₁ ^ 2 := by positivity
    have hmul : 2 * C₂ * (K : ℝ) ^ 2 ≤ (p : ℝ) * (ε * ε₁ ^ 2) :=
      (div_le_iff₀ hden_pos).mp hp_C₂
    have hC₂_le : C₂ * (K : ℝ) ^ 2 / (ε₁ ^ 2 * (p : ℝ)) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hadd :
        ((VK.filter BaseGood).card : ℝ) + ((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) =
          (V.card : ℝ) ^ K := by
      rw [← hVK_card]
      exact_mod_cast Finset.card_filter_add_card_filter_not BaseGood
    have hbg' : 1 - C₂ * (K : ℝ) ^ 2 / (ε₁ ^ 2 * (p : ℝ)) ≤
        ((VK.filter BaseGood).card : ℝ) / ((V.card : ℝ) ^ K) := by
      convert hbase_good using 2
    have hneg_le : ((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) / ((V.card : ℝ) ^ K) ≤
        C₂ * (K : ℝ) ^ 2 / (ε₁ ^ 2 * (p : ℝ)) := by
      rw [div_le_iff₀ hVK_pos]
      have h1 := (le_div_iff₀ hVK_pos).mp hbg'
      linarith
    exact hneg_le.trans hC₂_le
  have h14 : (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ η₀ / 2 := by
    rw [show -(1 / 4 : ℝ) = -(1 / ((4 : ℕ) : ℝ)) by norm_num]
    exact rpow_neg_le_div_inv hp 4 (by norm_num) (by positivity) (by simpa [inv_div] using hp_η₀)
  have h12 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ε / (44 * (K : ℝ)) := by
    rw [show -(1 / 2 : ℝ) = -(1 / ((2 : ℕ) : ℝ)) by norm_num]
    exact rpow_neg_le_div_inv hp 2 (by norm_num) (by positivity) (by simpa [inv_div] using hp_44K)
  have hbad_zero1 :
      ((V.filter (fun x ↦
          ¬ ((1 / 2 : ℝ) - (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ normalizedDist hp N 0 x ∧
            normalizedDist hp N 0 x ≤ 1 / 2))).card : ℝ) / (V.card : ℝ) ≤
        ε / (2 * (K : ℝ)) := by
    have h4 := bad_zero_vertex_near_half_ratio_le (η := 1 / 4) (by norm_num) (by norm_num)
      hp hodd hN
    have h22 : 22 / (p : ℝ) ^ (1 - 2 * (1 / 4 : ℝ)) ≤ ε / (2 * (K : ℝ)) := by
      rw [show 1 - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, div_eq_mul_inv,
        ← Real.rpow_neg hp_pos.le]
      have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
      calc 22 * (p : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ 22 * (ε / (44 * (K : ℝ))) := mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ = ε / (2 * (K : ℝ)) := by field_simp [hK_pos.ne']; ring
    exact (by convert h4.trans h22 using 2)
  have hbad_zero :
      ((VK.filter (fun β ↦ ¬ ∀ j : Fin K,
          (1 / 2 : ℝ) - (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ normalizedDist hp N 0 (β j) ∧
            normalizedDist hp N 0 (β j) ≤ 1 / 2)).card : ℝ) / ((V.card : ℝ) ^ K) ≤
        ε / 2 := by
    have h1 := piFinset_all_coord_bad_ratio (by omega : 1 ≤ K) V
      (fun x ↦ (1 / 2 : ℝ) - (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ normalizedDist hp N 0 x ∧
        normalizedDist hp N 0 x ≤ 1 / 2) hV_pos (by convert hbad_zero1 using 2)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hid : (K : ℝ) * (ε / (2 * (K : ℝ))) = ε / 2 := by
      field_simp [hK_pos.ne']
    exact (by convert h1.trans_eq hid using 2)
  let Good := fun β : Fin K → cyclotomicSubfield p ↦
    (∀ j k : Fin K, j < k → |normalizedDist hp N (β j) (β k) - 1 / Real.sqrt 2| ≤ ε) ∧
    (∀ j : Fin K, |normalizedDist hp N α (β j) - 1 / 2| ≤ ε ∧ β j ≠ α) ∧
    (∀ j k : Fin K, j < k → |Real.cos (triangleAngle hp α (β j) (β k))| ≤ ε)
  have hsub_bad : VK.filter (fun β ↦ ¬ Good β) ⊆
      VK.filter (fun β ↦ ¬ BaseGood β) ∪
        VK.filter (fun β ↦ ¬ ∀ j : Fin K,
          (1 / 2 : ℝ) - (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ normalizedDist hp N 0 (β j) ∧
            normalizedDist hp N 0 (β j) ≤ 1 / 2) := by
    intro β hβ
    rw [Finset.mem_filter] at hβ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hnot
    rcases not_or.mp hnot with ⟨hn1, hn2⟩
    have hβV : ∀ j : Fin K, β j ∈ V := Fintype.mem_piFinset.mp hβ.1
    have hb1 : BaseGood β := by
      by_contra hc
      exact hn1 ⟨hβ.1, hc⟩
    have hb2 : ∀ j : Fin K,
        (1 / 2 : ℝ) - (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ normalizedDist hp N 0 (β j) ∧
          normalizedDist hp N 0 (β j) ≤ 1 / 2 := by
      by_contra hc
      exact hn2 ⟨hβ.1, hc⟩
    have hlat : ∀ j : Fin K,
        |normalizedDist hp N α (β j) - 1 / 2| ≤ η₀ ∧ 1 / 4 ≤ normalizedDist hp N α (β j) ∧
          β j ≠ α := fun j ↦ by
      have htri1 : normalizedDist hp N 0 (β j) ≤
          normalizedDist hp N 0 α + normalizedDist hp N α (β j) :=
        normalizedDist_triangle hp N 0 α (β j)
      have htri2 : normalizedDist hp N α (β j) ≤
          normalizedDist hp N α 0 + normalizedDist hp N 0 (β j) :=
        normalizedDist_triangle hp N α 0 (β j)
      rw [normalizedDist_comm hp N α 0] at htri2
      have hdiff : |normalizedDist hp N α (β j) - normalizedDist hp N 0 (β j)| ≤ δ :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hpow14_nn : 0 ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hp_pos.le _
      have h0diff : |normalizedDist hp N 0 (β j) - 1 / 2| ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) :=
        abs_le.mpr ⟨by linarith [(hb2 j).1], by linarith [(hb2 j).2]⟩
      have hη_bound : |normalizedDist hp N α (β j) - 1 / 2| ≤ η₀ := by
        have htri :=
          abs_sub_le (normalizedDist hp N α (β j)) (normalizedDist hp N 0 (β j)) (1 / 2)
        dsimp only [δ] at hdiff
        linarith
      have hge14 : 1 / 4 ≤ normalizedDist hp N α (β j) := by
        linarith [(abs_le.mp hη_bound).1]
      have hne : β j ≠ α := by
        intro heq
        rw [heq, normalizedDist_self] at hge14
        linarith
      exact ⟨hη_bound, hge14, hne⟩
    refine hβ.2 ⟨fun j k hjk ↦ (hb1 j k hjk).trans hε₁_ε,
      fun j ↦ ⟨(hlat j).1.trans hη₀_ε, (hlat j).2.2⟩, fun j k hjk ↦ ?_⟩
    rw [cos_triangleAngle_eq_normalizedDist hp hN (hlat j).2.2 (hlat k).2.2]
    exact abs_cos_lateralAngle_le_of_edges hη₀_pos hη₀_ε64 hε₁_pos hε₁_ε32
      (normalizedDist_nonneg hp N α (β j))
      (normalizedDist_le_one_of_mem_box hp N hα
        (cyclotomicVertices_subset_cyclotomicBox p N (hβV j)))
      (hlat j).2.1 (hlat j).1
      (normalizedDist_le_one_of_mem_box hp N hα
        (cyclotomicVertices_subset_cyclotomicBox p N (hβV k)))
      (hlat k).2.1 (hlat k).1
      (normalizedDist_nonneg hp N (β j) (β k))
      (normalizedDist_le_one_of_mem_box hp N
        (cyclotomicVertices_subset_cyclotomicBox p N (hβV j))
        (cyclotomicVertices_subset_cyclotomicBox p N (hβV k)))
      (hb1 j k hjk)
  have htotal_bad :
      ((VK.filter (fun β ↦ ¬ Good β)).card : ℝ) / (VK.card : ℝ) ≤ ε := by
    rw [hVK_card]
    have hcard_le :
        ((VK.filter (fun β ↦ ¬ Good β)).card : ℝ) ≤
          ((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) +
          ((VK.filter (fun β ↦ ¬ ∀ j : Fin K,
            (1 / 2 : ℝ) - (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ normalizedDist hp N 0 (β j) ∧
              normalizedDist hp N 0 (β j) ≤ 1 / 2)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_bad).trans (Finset.card_union_le _ _)
    calc ((VK.filter (fun β ↦ ¬ Good β)).card : ℝ) / ((V.card : ℝ) ^ K)
        ≤ (((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) +
            ((VK.filter (fun β ↦ ¬ ∀ j : Fin K,
              (1 / 2 : ℝ) - (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ normalizedDist hp N 0 (β j) ∧
                normalizedDist hp N 0 (β j) ≤ 1 / 2)).card : ℝ)) / ((V.card : ℝ) ^ K) :=
          div_le_div_of_nonneg_right hcard_le hVK_pos.le
      _ = ((VK.filter (fun β ↦ ¬ BaseGood β)).card : ℝ) / ((V.card : ℝ) ^ K) +
            ((VK.filter (fun β ↦ ¬ ∀ j : Fin K,
              (1 / 2 : ℝ) - (p : ℝ) ^ (-(1 / 4 : ℝ)) ≤ normalizedDist hp N 0 (β j) ∧
                normalizedDist hp N 0 (β j) ≤ 1 / 2)).card : ℝ) / ((V.card : ℝ) ^ K) :=
          add_div _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add hbase_bad hbad_zero
      _ = ε := by ring
  have hcomp := filter_complement_ratio VK Good (by rw [hVK_card]; exact hVK_pos) htotal_bad
  rw [hVK_card] at hcomp
  convert hcomp using 2

/-! ### Concrete intended-domain joint non-vacuity witness -/

/-- Concrete intended-domain joint non-vacuity witness on $\mathscr{B}(7, 2)$: exhibits
`α = fromIntCoords 7 (fun j ↦ if j.1 = 0 then 1 else 0)` and the alternating vertex
`α₀ = fromIntCoords 7 (fun j ↦ if Even j.1 then 2 else -2)` inside `cyclotomicBox 7 2`
together with `η = 2 / 5`, `γ = 2 / 5 - Real.log 2 / Real.log 7`, `K = 3`, and `T = 2`,
verifying that all hypotheses of the point-to-vertex concentration theorem, isosceles triangle
theorem, near-right central angle theorem, vertex-to-vertex concentration theorem, and
quantitative $K$-polytope super-regularity theorem hold jointly on a non-degenerate cyclotomic
box. -/
theorem nonvacuity_witness_fin_seven :
    let hp : Nat.Prime 7 := by decide
    let α : cyclotomicSubfield 7 := fromIntCoords 7 (fun j ↦ if j.1 = 0 then 1 else 0)
    let α₀ : cyclotomicSubfield 7 := fromIntCoords 7 (fun j ↦ if Even j.1 then 2 else -2)
    let η : ℝ := 2 / 5
    let γ : ℝ := 2 / 5 - Real.log 2 / Real.log 7
    Odd 7 ∧ 3 ≤ 7 ∧ 1 ≤ 2 ∧
      α ∈ cyclotomicBox 7 2 ∧ α ≠ 0 ∧ 0 < normalizedDist hp 2 0 α ∧
      α₀ ∈ cyclotomicBox 7 2 ∧ α₀ ≠ 0 ∧ normalizedDist hp 2 0 α₀ = 1 / 2 ∧
      0 < η ∧ η < 1 / 2 ∧ (2 : ℝ) ^ (1 / η) ≤ (7 : ℝ) ∧
      0 < γ ∧ γ ≤ η - Real.log 2 / Real.log (7 : ℝ) ∧
      (7 : ℝ) ^ (γ - η) ≤ normalizedDist hp 2 0 α₀ ∧
      (∃ C₅ C₆ : ℝ, 0 < C₅ ∧ 0 < C₆ ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) ≤ C₅ * (7 : ℝ) ∧ 2 ≤ (3 : ℕ) ∧
        1 - C₆ * (3 : ℝ) * ((3 : ℝ) - 1) * (2 : ℝ) ^ 2 / (7 : ℝ) ≤
          (((Fintype.piFinset fun _ : Fin 3 ↦ cyclotomicVertices 7 2).filter (fun β ↦
            ∀ j k : Fin 3, j < k →
              |normalizedDist hp 2 (β j) (β k) - 1 / Real.sqrt 2| ≤ 1 / 2)).card : ℝ) /
            (((cyclotomicVertices 7 2).card : ℝ) ^ 3)) := by
  have hp : Nat.Prime 7 := by decide
  have hodd : Odd 7 := by decide
  let α : cyclotomicSubfield 7 := fromIntCoords 7 (fun j ↦ if j.1 = 0 then 1 else 0)
  let α₀ : cyclotomicSubfield 7 := fromIntCoords 7 (fun j ↦ if Even j.1 then 2 else -2)
  have hα_mem : α ∈ cyclotomicBox 7 2 := by
    rw [cyclotomicBox_def]
    refine Finset.mem_image.mpr ⟨fun j ↦ if j.1 = 0 then 1 else 0, ?_, rfl⟩
    rw [boxCoords_def, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    split_ifs <;> omega
  have hα_ne : α ≠ 0 := by
    intro h0
    have hinj : (fun j : Fin 6 ↦ if j.1 = 0 then (1 : ℤ) else 0) = 0 :=
      fromIntCoords_injective hp (h0.trans (fromIntCoords_zero 7).symm)
    have hval := congrFun hinj ⟨0, by decide⟩
    simp at hval
  have hα_pos : 0 < normalizedDist hp 2 0 α := by
    have hne : normalizedDist hp 2 0 α ≠ 0 := by
      rw [ne_eq, normalizedDist_eq_zero_iff hp (by decide : 1 ≤ 2)]
      exact hα_ne.symm
    exact lt_of_le_of_ne (normalizedDist_nonneg hp 2 0 α) hne.symm
  have hα₀_mem : α₀ ∈ cyclotomicBox 7 2 := by
    rw [cyclotomicBox_def]
    refine Finset.mem_image.mpr ⟨fun j ↦ if Even j.1 then 2 else -2, ?_, rfl⟩
    rw [boxCoords_def, Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    split_ifs <;> omega
  have hα₀_dist : normalizedDist hp 2 0 α₀ = 1 / 2 := by
    have he0 : Even (0 : ℕ) := by decide
    have he1 : ¬ Even (1 : ℕ) := by decide
    have he2 : Even (2 : ℕ) := by decide
    have he3 : ¬ Even (3 : ℕ) := by decide
    have he4 : Even (4 : ℕ) := by decide
    have he5 : ¬ Even (5 : ℕ) := by decide
    have htr : Algebra.trace ℚ (cyclotomicSubfield 7) α₀ = 0 := by
      rw [trace_eq_neg_sum_coords hp, neg_eq_zero]
      simp_rw [α₀, coords_fromIntCoords hp]
      have hsum : ∑ j : Fin 6, ((if Even j.1 then (2 : ℤ) else -2 : ℤ) : ℚ) = 0 := by
        rw [Fin.sum_univ_six]
        norm_num [he0, he1, he2, he3, he4, he5]
      exact hsum
    have hE : (euclideanNorm hp α₀) ^ 2 = 24 := by
      rw [euclideanNorm_sq]
      simp_rw [α₀, coords_fromIntCoords hp]
      have hsum : ∑ j : Fin 6, (((if Even j.1 then (2 : ℤ) else -2 : ℤ) : ℚ) : ℝ) ^ 2 = 24 := by
        rw [Fin.sum_univ_six]
        norm_num [he0, he1, he2, he3, he4, he5]
      exact hsum
    have hsq : (normalizedDist hp 2 0 α₀) ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [normalizedDist_sq_eq_coords hp 2 0 α₀, sub_zero, hE, htr]
      norm_num
    have hnn := normalizedDist_nonneg hp 2 0 α₀
    nlinarith
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0
    rw [h0, normalizedDist_self] at hα₀_dist
    norm_num at hα₀_dist
  have hpow27 : (2 : ℝ) ^ (1 / (2 / 5 : ℝ)) ≤ (7 : ℝ) := by
    have hsq : ((2 : ℝ) ^ (1 / (2 / 5 : ℝ))) ^ 2 ≤ (7 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show (1 / (2 / 5 : ℝ)) * (2 : ℕ) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (by norm_num : 2 ≠ 0)).mp hsq
  have hγ_pos : 0 < (2 / 5 : ℝ) - Real.log 2 / Real.log 7 := by
    have hlog7 : 0 < Real.log 7 := Real.log_pos (by norm_num)
    have h5 : (2 : ℝ) ^ (5 : ℕ) < (7 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog_lt := Real.log_lt_log (by positivity) h5
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hlog_lt
    have hdiv : Real.log 2 / Real.log 7 < 2 / 5 := by
      rw [div_lt_iff₀ hlog7]
      linarith
    linarith
  have hpow_γ : (7 : ℝ) ^ ((2 / 5 - Real.log 2 / Real.log 7) - 2 / 5) ≤
      normalizedDist hp 2 0 α₀ := by
    rw [hα₀_dist, show (2 / 5 - Real.log 2 / Real.log 7) - 2 / 5 = -(Real.log 2 / Real.log 7)
      by ring, Real.rpow_neg (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7)]
    have hlog7 : Real.log 7 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [mul_div_cancel₀ _ hlog7, Real.exp_log two_pos]
    norm_num
  have hKVV_7 := almost_all_polytopes_superRegular_inv_explicit hp (by decide : 3 ≤ 7)
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (T := 2) (by norm_num) (by norm_num)
  exact ⟨hodd, by decide, by decide, hα_mem, hα_ne, hα_pos, hα₀_mem, hα₀_ne, hα₀_dist,
    by norm_num, by norm_num, hpow27, hγ_pos, le_rfl, hpow_γ,
    3 / 4, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide, hKVV_7⟩

end Papers.arxiv_2410_14473

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiarash Banihashem, MohammadTaghi
   Hajiaghayi, Dariusz R. Kowalski, Jan Olkowski, Max Springer, "Dynamic Metric Embedding into
   $\ell_p$ Space", arXiv:2406.17210, https://arxiv.org/abs/2406.17210. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17210.Defs
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static Distance-Preserving Cuts and Bartal Weak Decompositions

This module formalizes Section 4.1 (`sec:dis_pres`, `main.tex:519-671`) and its Appendix B.1 proofs
(`main.tex:833-867`) of Banihashem et al., *"Dynamic Metric Embedding into $\ell_p$ Space"*
(`arXiv:2406.17210`).

## Main definitions

* `truncGeomPMF`: finite truncated geometric distribution on `Fin (K + 1)` with exact tail and
  interval bounds (reused in both static Bartal decompositions and dynamic decompositions).
* `clusterCutPMF`: independent uniform `Bernoulli(1/2)` compression of a random cluster partition
  into a random cut `(S, V \ S)` (Algorithm 2 / Lemma 4.6).

## Main results

* `bartal_weak_decomposition`: Theorem 4.5 (`thm:bartal`, `main.tex:602-609`), unconditional
  existence of an `(O(log n / R), R)`-weak decomposition such that pairs at distance `< R / (2n)`
  always lie in the same cluster.
* `clusterCut_isDistancePreservingCut`: Lemma 4.6 (`lem:clu-to-cut`, `main.tex:659-670`), random
  `Bernoulli(1/2)` cluster compression produces a `(β, R, ε)`-distance preserving cut.
* `exists_distancePreservingCut`: Lemma 4.2 (`main.tex:564-568`), existence of an
  `(O(log n / R), R, R / (2n))`-distance preserving cut for every `0 < R`.
-/

public section

namespace Papers.arxiv_2406_17210

open scoped BigOperators ENNReal

/-! ### Truncated Geometric Distribution on `Fin (K + 1)` -/

private theorem truncGeom_sum_real (K : ℕ) (q : ℝ) :
    (∑ k : Fin (K + 1), if k.val < K then (1 - q) ^ k.val * q else (1 - q) ^ K) = 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (if (Fin.last (K + 1)).val < K + 1 then (1 - q) ^ (Fin.last (K + 1)).val * q
        else (1 - q) ^ (K + 1)) = (1 - q) ^ (K + 1) := by
      simp
    rw [hlast]
    have hfront : (∑ i : Fin (K + 1),
        if (Fin.castSucc i).val < K + 1 then (1 - q) ^ (Fin.castSucc i).val * q
        else (1 - q) ^ (K + 1)) =
        (∑ i : Fin (K + 1),
          if i.val < K then (1 - q) ^ i.val * q else (1 - q) ^ K) - (1 - q) ^ (K + 1) := by
      have hdiff : ∀ i : Fin (K + 1),
          (if (Fin.castSucc i).val < K + 1 then (1 - q) ^ (Fin.castSucc i).val * q
            else (1 - q) ^ (K + 1)) +
          (if i.val < K then 0 else (1 - q) ^ (K + 1)) =
          if i.val < K then (1 - q) ^ i.val * q else (1 - q) ^ K := by
        intro i
        have hi : i.val < K + 1 := i.isLt
        rw [Fin.val_castSucc]
        simp only [hi, ↓reduceIte]
        split_ifs with h1
        · ring
        · have heq : i.val = K := by omega
          rw [heq]; ring
      have hsum : (∑ i : Fin (K + 1),
            if (Fin.castSucc i).val < K + 1 then (1 - q) ^ (Fin.castSucc i).val * q
            else (1 - q) ^ (K + 1)) +
          (∑ i : Fin (K + 1), if i.val < K then (0 : ℝ) else (1 - q) ^ (K + 1)) =
          ∑ i : Fin (K + 1), if i.val < K then (1 - q) ^ i.val * q else (1 - q) ^ K := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hdiff i
      have htail : (∑ i : Fin (K + 1), if i.val < K then (0 : ℝ) else (1 - q) ^ (K + 1)) =
          (1 - q) ^ (K + 1) := by
        rw [Finset.sum_eq_single (Fin.last K)]
        · simp
        · intro i _ hne
          have hlt : i.val < K := by
            have := i.isLt
            have : i.val ≠ K := fun h ↦ hne (Fin.ext h)
            omega
          simp [hlt]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    rw [hfront, ih]
    ring

/-- The truncated geometric distribution on `Fin (K + 1)` with step parameter `q ∈ [0, 1]`:
`P(X = k) = (1 - q)^k * q` for `k < K` and `P(X = K) = (1 - q)^K`. -/
noncomputable def truncGeomPMF (K : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF (Fin (K + 1)) :=
  ⟨fun k ↦ ENNReal.ofReal (if k.val < K then (1 - q) ^ k.val * q else (1 - q) ^ K), by
    have hnonneg : ∀ k : Fin (K + 1),
        0 ≤ (if k.val < K then (1 - q) ^ k.val * q else (1 - q) ^ K) := by
      intro k
      split_ifs
      · exact mul_nonneg (pow_nonneg (by linarith) _) hq0
      · exact pow_nonneg (by linarith) _
    have hsum_eq : (∑ k : Fin (K + 1),
        ENNReal.ofReal (if k.val < K then (1 - q) ^ k.val * q else (1 - q) ^ K)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnonneg k, truncGeom_sum_real,
        ENNReal.ofReal_one]
    rw [← hsum_eq]
    exact hasSum_fintype _⟩

theorem truncGeomPMF_toReal (K : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : Fin (K + 1)) :
    (truncGeomPMF K q hq0 hq1 k).toReal =
      if k.val < K then (1 - q) ^ k.val * q else (1 - q) ^ K := by
  unfold truncGeomPMF
  refine ENNReal.toReal_ofReal ?_
  split_ifs
  · exact mul_nonneg (pow_nonneg (by linarith) _) hq0
  · exact pow_nonneg (by linarith) _

theorem truncGeomPMF_tail_eq (K : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {j : ℕ} (hj : j ≤ K) :
    pmfProb (truncGeomPMF K q hq0 hq1) (fun k ↦ j ≤ k.val) = (1 - q) ^ j := by
  rw [pmfProb_eq_sum_ite]
  simp_rw [truncGeomPMF_toReal]
  induction j with
  | zero =>
    simpa using truncGeom_sum_real K q
  | succ j ih =>
    have hjK : j < K := by omega
    have hsplit : (∑ k : Fin (K + 1),
          if j ≤ k.val then (if k.val < K then (1 - q) ^ k.val * q else (1 - q) ^ K) else 0) =
        (1 - q) ^ j * q +
        ∑ k : Fin (K + 1),
          if j + 1 ≤ k.val then
            (if k.val < K then (1 - q) ^ k.val * q else (1 - q) ^ K) else 0 := by
      have hterm : ∀ k : Fin (K + 1),
          (if j ≤ k.val then (if k.val < K then (1 - q) ^ k.val * q else (1 - q) ^ K) else 0) =
          (if k.val = j then (1 - q) ^ j * q else 0) +
          (if j + 1 ≤ k.val then
            (if k.val < K then (1 - q) ^ k.val * q else (1 - q) ^ K) else 0) := by
        intro k
        by_cases hk : k.val = j
        · rw [hk]
          simp [hjK]
        · by_cases hge : j + 1 ≤ k.val
          · have h1 : j ≤ k.val := by omega
            simp only [h1, hk, hge, ↓reduceIte, zero_add]
          · have h1 : ¬ j ≤ k.val := by omega
            simp only [h1, hk, hge, ↓reduceIte, add_zero]
      have hsum : (∑ k : Fin (K + 1),
            if j ≤ k.val then (if k.val < K then (1 - q) ^ k.val * q else (1 - q) ^ K) else 0) =
          (∑ k : Fin (K + 1), if k.val = j then (1 - q) ^ j * q else 0) +
          (∑ k : Fin (K + 1),
            if j + 1 ≤ k.val then
              (if k.val < K then (1 - q) ^ k.val * q else (1 - q) ^ K) else 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hterm k
      rw [hsum]
      congr 1
      rw [Finset.sum_eq_single (⟨j, by omega⟩ : Fin (K + 1))]
      · simp
      · intro k _ hne
        have : k.val ≠ j := fun h ↦ hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hprev := ih (by omega)
    rw [hsplit] at hprev
    have hpow : (1 - q) ^ (j + 1) = (1 - q) ^ j - (1 - q) ^ j * q := by
      rw [pow_succ]; ring
    linarith

theorem truncGeomPMF_top_eq (K : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    pmfProb (truncGeomPMF K q hq0 hq1) (fun k ↦ k.val = K) = (1 - q) ^ K := by
  have heq : (fun k : Fin (K + 1) ↦ k.val = K) = (fun k : Fin (K + 1) ↦ K ≤ k.val) := by
    funext k
    exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [heq]
  exact truncGeomPMF_tail_eq K q hq0 hq1 le_rfl

theorem truncGeomPMF_interval_eq (K : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {j m : ℕ} (hj : j ≤ K) :
    pmfProb (truncGeomPMF K q hq0 hq1) (fun k ↦ j ≤ k.val ∧ k.val < min K (j + m)) =
      (1 - q) ^ j - (1 - q) ^ (min K (j + m)) := by
  have h1 := truncGeomPMF_tail_eq K q hq0 hq1 hj
  have h2 := truncGeomPMF_tail_eq K q hq0 hq1 (min_le_left K (j + m))
  rw [pmfProb_eq_sum_ite] at h1 h2 ⊢
  have hsplit : (∑ k : Fin (K + 1), if j ≤ k.val then (truncGeomPMF K q hq0 hq1 k).toReal else 0) =
      (∑ k : Fin (K + 1),
        if j ≤ k.val ∧ k.val < min K (j + m) then (truncGeomPMF K q hq0 hq1 k).toReal else 0) +
      (∑ k : Fin (K + 1),
        if min K (j + m) ≤ k.val then (truncGeomPMF K q hq0 hq1 k).toReal else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hjle : j ≤ min K (j + m) := le_min hj (Nat.le_add_right j m)
    by_cases hlt : k.val < min K (j + m)
    · have hnot : ¬ min K (j + m) ≤ k.val := by omega
      by_cases hjk : j ≤ k.val <;> simp [hlt, hnot, hjk]
    · have hge : min K (j + m) ≤ k.val := by omega
      have hjk : j ≤ k.val := hjle.trans hge
      simp [hlt, hge, hjk]
  linarith

theorem truncGeomPMF_interval_le (K : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {j m : ℕ} (hj : j ≤ K) :
    pmfProb (truncGeomPMF K q hq0 hq1) (fun k ↦ j ≤ k.val ∧ k.val < min K (j + m)) ≤
      (1 - q) ^ j * (q * (m : ℝ)) := by
  rw [truncGeomPMF_interval_eq K q hq0 hq1 hj]
  have hmin_le : min K (j + m) ≤ j + m := min_le_right K (j + m)
  have hpow_le : (1 - q) ^ (j + m) ≤ (1 - q) ^ (min K (j + m)) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hmin_le
  have hbern : 1 - (m : ℝ) * q ≤ (1 - q) ^ m := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -q) m
    rw [← sub_eq_add_neg] at h
    linarith
  have hdiff : (1 - q) ^ j - (1 - q) ^ (j + m) = (1 - q) ^ j * (1 - (1 - q) ^ m) := by
    rw [pow_add]; ring
  have h1 : 1 - (1 - q) ^ m ≤ q * (m : ℝ) := by linarith
  have h2 : (1 - q) ^ j * (1 - (1 - q) ^ m) ≤ (1 - q) ^ j * (q * (m : ℝ)) :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) j)
  linarith

theorem one_sub_pow_le_exp (K : ℕ) {q : ℝ} (hq1 : q ≤ 1) :
    (1 - q) ^ K ≤ Real.exp (-((K : ℝ) * q)) := by
  have hstep : 1 - q ≤ Real.exp (-q) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-q)
  calc
    (1 - q) ^ K ≤ (Real.exp (-q)) ^ K := pow_le_pow_left₀ (by linarith) hstep K
    _ = Real.exp ((K : ℝ) * (-q)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-((K : ℝ) * q)) := by ring_nf

/-! ### Theorem 4.5 (Bartal's Low-Diameter Weak Decomposition) -/

/-- Tie-breaking strict linear order maximizing shifted distance `ω x * s - d' x u`, breaking
ties by smallest enumeration index `enum x`. -/
private def mpxBetter {V : Type*} {n K : ℕ} (enum : V ≃ Fin n) (d' : V → V → ℝ) (s : ℝ)
    (ω : V → Fin (K + 1)) (u x y : V) : Prop :=
  (ω y).val * s - d' y u < (ω x).val * s - d' x u ∨
    ((ω y).val * s - d' y u = (ω x).val * s - d' x u ∧ (enum x).val < (enum y).val)

private theorem mpxBetter_irrefl {V : Type*} {n K : ℕ} (enum : V ≃ Fin n) (d' : V → V → ℝ) (s : ℝ)
    (ω : V → Fin (K + 1)) (u x : V) : ¬ mpxBetter enum d' s ω u x x := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private theorem mpxBetter_trans {V : Type*} {n K : ℕ} (enum : V ≃ Fin n) (d' : V → V → ℝ) (s : ℝ)
    (ω : V → Fin (K + 1)) (u : V) {x y z : V}
    (hxy : mpxBetter enum d' s ω u x y) (hyz : mpxBetter enum d' s ω u y z) :
    mpxBetter enum d' s ω u x z := by
  rcases hxy with h1 | ⟨he1, hl1⟩
  · rcases hyz with h2 | ⟨he2, _⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (by linarith)
  · rcases hyz with h2 | ⟨he2, hl2⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨he2.trans he1, hl1.trans hl2⟩

private theorem mpxBetter_total {V : Type*} {n K : ℕ} (enum : V ≃ Fin n) (d' : V → V → ℝ) (s : ℝ)
    (ω : V → Fin (K + 1)) (u : V) {x y : V} (hne : x ≠ y) :
    mpxBetter enum d' s ω u x y ∨ mpxBetter enum d' s ω u y x := by
  rcases lt_trichotomy ((ω y).val * s - d' y u) ((ω x).val * s - d' x u) with h | h | h
  · exact Or.inl (Or.inl h)
  · have hne' : (enum x).val ≠ (enum y).val := fun heq ↦ hne (enum.injective (Fin.ext heq))
    rcases lt_or_gt_of_ne hne' with hl | hl
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inr ⟨h.symm, hl⟩)
  · exact Or.inr (Or.inl h)

private theorem exists_unique_mpxMax {V : Type*} [Finite V] [Nonempty V] {n K : ℕ}
    (enum : V ≃ Fin n) (d' : V → V → ℝ) (s : ℝ) (ω : V → Fin (K + 1)) (u : V) :
    ∃ x : V, ∀ y : V, y ≠ x → mpxBetter enum d' s ω u x y := by
  classical
  let := Fintype.ofFinite V
  have hgen : ∀ S : Finset V, S.Nonempty →
      ∃ x ∈ S, ∀ y ∈ S, y ≠ x → mpxBetter enum d' s ω u x y := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert a S ha ih =>
      intro _
      by_cases hS : S.Nonempty
      · obtain ⟨x, hxS, hxMax⟩ := ih hS
        have hne : a ≠ x := fun h ↦ ha (h ▸ hxS)
        rcases mpxBetter_total enum d' s ω u hne with hax | hxa
        · refine ⟨a, Finset.mem_insert_self a S, fun y hy hya ↦ ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact absurd rfl hya
          · by_cases hyx : y = x
            · subst hyx; exact hax
            · exact mpxBetter_trans enum d' s ω u hax (hxMax y hyS hyx)
        · refine ⟨x, Finset.mem_insert_of_mem hxS, fun y hy hyx ↦ ?_⟩
          rcases Finset.mem_insert.mp hy with rfl | hyS
          · exact hxa
          · exact hxMax y hyS hyx
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        exact ⟨a, Finset.mem_singleton_self a, fun y hy hya ↦
          absurd (Finset.mem_singleton.mp hy) hya⟩
  obtain ⟨x, -, hx⟩ := hgen Finset.univ Finset.univ_nonempty
  exact ⟨x, fun y hy ↦ hx y (Finset.mem_univ y) hy⟩

private noncomputable def mpxCenter {V : Type*} [Fintype V] [Nonempty V] {n K : ℕ}
    (enum : V ≃ Fin n) (d' : V → V → ℝ) (s : ℝ) (ω : V → Fin (K + 1)) (u : V) : V :=
  (exists_unique_mpxMax enum d' s ω u).choose

private theorem mpxCenter_spec {V : Type*} [Fintype V] [Nonempty V] {n K : ℕ}
    (enum : V ≃ Fin n) (d' : V → V → ℝ) (s : ℝ) (ω : V → Fin (K + 1)) (u y : V)
    (hne : y ≠ mpxCenter enum d' s ω u) :
    mpxBetter enum d' s ω u (mpxCenter enum d' s ω u) y :=
  (exists_unique_mpxMax enum d' s ω u).choose_spec y hne

private theorem mpxCenter_eq_iff {V : Type*} [Fintype V] [Nonempty V] {n K : ℕ}
    (enum : V ≃ Fin n) (d' : V → V → ℝ) (s : ℝ) (ω : V → Fin (K + 1)) (u x : V) :
    mpxCenter enum d' s ω u = x ↔ ∀ y : V, y ≠ x → mpxBetter enum d' s ω u x y := by
  constructor
  · rintro rfl; exact mpxCenter_spec enum d' s ω u
  · intro hx
    by_contra hne
    have h1 := mpxCenter_spec enum d' s ω u x (Ne.symm hne)
    have h2 := hx (mpxCenter enum d' s ω u) hne
    exact mpxBetter_irrefl enum d' s ω u x (mpxBetter_trans enum d' s ω u h2 h1)

private theorem mpxCenter_mono_update {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {n K : ℕ} (enum : V ≃ Fin n) (d' : V → V → ℝ) {s : ℝ} (hs : 0 < s)
    (ω : V → Fin (K + 1)) (u x : V) {k₁ k₂ : Fin (K + 1)} (hle : k₁.val ≤ k₂.val)
    (hw : mpxCenter enum d' s (Function.update ω x k₁) u = x) :
    mpxCenter enum d' s (Function.update ω x k₂) u = x := by
  rw [mpxCenter_eq_iff] at hw ⊢
  intro y hy
  have h1 := hw y hy
  have hk : (k₁.val : ℝ) * s ≤ (k₂.val : ℝ) * s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hs.le
  rcases h1 with hlt | ⟨heq, hidx⟩
  · left
    simp only [Function.update_self, Function.update_of_ne hy] at hlt ⊢
    linarith
  · simp only [Function.update_self, Function.update_of_ne hy] at heq
    by_cases hlt' : (k₁.val : ℝ) * s < (k₂.val : ℝ) * s
    · left
      simp only [Function.update_self, Function.update_of_ne hy]
      linarith
    · right
      simp only [Function.update_self, Function.update_of_ne hy]
      exact ⟨by linarith, hidx⟩

/-- Theorem 4.5 (`thm:bartal`, `main.tex:602-609`): for every connected weighted graph `W` on
`n ≥ 2` vertices and every `R > 0`, there exists a `(β, R)`-weak decomposition `(μ, C)` with
`β = 38 * Real.log n / R = O(log n / R)` such that any pair `u, v` with `wdist W u v < R / (2n)`
lies in the same cluster deterministically for every outcome. -/
theorem bartal_weak_decomposition {V : Type*} [Fintype V] (W : SimpleGraph.WeightedGraph V)
    (hn : 2 ≤ Fintype.card V) {R : ℝ} (hR : 0 < R) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : PMF Ω) (C : Ω → V → Fin (Fintype.card V)),
      IsWeakDecomposition W.graph W.weight (38 * Real.log (Fintype.card V) / R) R μ C ∧
      (∀ ω ∈ μ.support, ∀ u v : V, wdist W u v < R / (2 * (Fintype.card V : ℝ)) →
        C ω u = C ω v) := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := by omega
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  let enum : V ≃ Fin n := Fintype.equivFin V
  let ε : ℝ := R / (2 * (n : ℝ))
  have hε_pos : 0 < ε := by positivity
  let w' : Sym2 V → ℝ := strictThresholdWeight W.weight ε
  let d' : V → V → ℝ := fun u v ↦ SimpleGraph.vertexDist W.graph w' u v
  have hw'_nonneg : ∀ ⦃a b : V⦄, W.graph.Adj a b → 0 ≤ w' s(a, b) :=
    strictThresholdWeight_nonneg W.weight_nonneg ε
  have hd'_comm : ∀ u v : V, d' u v = d' v u := fun u v ↦ SimpleGraph.vertexDist_comm u v
  have hd'_self : ∀ u : V, d' u u = 0 := fun u ↦ SimpleGraph.vertexDist_self hw'_nonneg u
  have hd'_nonneg : ∀ u v : V, 0 ≤ d' u v := fun u v ↦ SimpleGraph.vertexDist_nonneg hw'_nonneg u v
  have hd'_tri : ∀ u v z : V, d' u z ≤ d' u v + d' v z :=
    fun u v z ↦ SimpleGraph.vertexDist_triangle hw'_nonneg (W.connected u v) (W.connected v z)
  let K : ℕ := 4 * n
  let s : ℝ := R / (16 * (n : ℝ))
  have hs_pos : 0 < s := by positivity
  let q : ℝ := Real.log (2 * (n : ℝ) ^ 2) / (4 * (n : ℝ))
  have hlog2n2_pos : 0 < Real.log (2 * (n : ℝ) ^ 2) :=
    Real.log_pos (by nlinarith)
  have hlog2n2_le : Real.log (2 * (n : ℝ) ^ 2) ≤ 4 * (n : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hnR_pos
    have hexp : Real.log (2 * (n : ℝ) ^ 2) = Real.log 2 + 2 * Real.log (n : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      ring
    linarith
  have hq0 : 0 ≤ q := div_nonneg hlog2n2_pos.le (by positivity)
  have hq1 : q ≤ 1 := (div_le_one (by positivity)).mpr hlog2n2_le
  let Ω : Type := Fin n → Fin (K + 1)
  let μ : PMF Ω := Cslib.Probability.PMF.pi (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1)
  let ωV : Ω → V → Fin (K + 1) := fun ω v ↦ ω (enum v)
  let isBad : Ω → Prop := fun ω ↦ ∃ i : Fin n, (ω i).val = K
  -- Canonical zero-distance representative picking minimal `enum` index in `{x | d' x u = 0}`.
  let zeroRep : V → V := fun u ↦
    let S := Finset.univ.filter fun x : V ↦ d' x u = 0
    have hne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hd'_self u⟩⟩
    enum.symm ((S.image enum).min' (hne.image enum))
  have hzeroRep_d' : ∀ u : V, d' (zeroRep u) u = 0 := by
    intro u
    set S := Finset.univ.filter fun x : V ↦ d' x u = 0
    have hne : S.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hd'_self u⟩⟩
    have hmem := Finset.min'_mem (S.image enum) (hne.image enum)
    rcases Finset.mem_image.mp hmem with ⟨x, hxS, hxEq⟩
    have : zeroRep u = x := by
      dsimp only [zeroRep]
      rw [← hxEq, Equiv.symm_apply_apply]
    rw [this]
    exact (Finset.mem_filter.mp hxS).2
  have hzeroRep_eq : ∀ u v : V, d' u v = 0 → zeroRep u = zeroRep v := by
    intro u v huv
    have hS : (Finset.univ.filter fun x : V ↦ d' x u = 0) =
        (Finset.univ.filter fun x : V ↦ d' x v = 0) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hxu
        exact le_antisymm ((hd'_tri x u v).trans (by linarith)) (hd'_nonneg x v)
      · intro hxv
        exact le_antisymm ((hd'_tri x v u).trans (by rw [hd'_comm v u]; linarith)) (hd'_nonneg x u)
    dsimp only [zeroRep]
    simp_rw [hS]
  let C₀ : Ω → V → V := fun ω u ↦ if isBad ω then zeroRep u else mpxCenter enum d' s (ωV ω) u
  let C : Ω → V → Fin n := fun ω u ↦ enum (C₀ ω u)
  have hC_eq_iff : ∀ ω u v, C ω u = C ω v ↔ C₀ ω u = C₀ ω v :=
    fun ω u v ↦ enum.injective.eq_iff
  have hC_ne_iff : ∀ ω u v, C ω u ≠ C ω v ↔ C₀ ω u ≠ C₀ ω v :=
    fun ω u v ↦ not_congr (hC_eq_iff ω u v)
  have hC_zero : ∀ ω u v, d' u v = 0 → C ω u = C ω v := by
    intro ω u v huv
    rw [hC_eq_iff]
    dsimp only [C₀]
    split_ifs with hb
    · exact hzeroRep_eq u v huv
    · have hd_eq : ∀ x : V, d' x u = d' x v := fun x ↦ le_antisymm
        ((hd'_tri x v u).trans (by rw [hd'_comm v u]; linarith))
        ((hd'_tri x u v).trans (by linarith))
      rw [mpxCenter_eq_iff]
      intro y hy
      have hm := mpxCenter_spec enum d' s (ωV ω) v y hy
      rcases hm with h1 | ⟨h1, h2⟩
      · left; simpa only [hd_eq] using h1
      · right; exact ⟨by simpa only [hd_eq] using h1, h2⟩
  refine ⟨Ω, inferInstance, μ, C, (isWeakDecomposition_iff _ _ _ _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · -- Part 1: Separation probability bound `≤ (38 * log n / R) * d_G(u, v)`.
    intro u v
    by_cases hd0 : d' u v = 0
    · have hp0 : pmfProb μ (fun ω ↦ C ω u ≠ C ω v) = 0 :=
        pmfProb_eq_zero_of_forall_not μ fun ω _ ↦ not_not_intro (hC_zero ω u v hd0)
      rw [hp0]
      have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
      have hdG : 0 ≤ SimpleGraph.vertexDist W.graph W.weight u v :=
        SimpleGraph.vertexDist_nonneg W.weight_nonneg u v
      positivity
    · have hdpos : 0 < d' u v := lt_of_le_of_ne (hd'_nonneg u v) (Ne.symm hd0)
      have hd_ge_eps : ε ≤ d' u v :=
        strictThresholdWeight_pos_ge W.weight_nonneg (W.connected u v) hdpos
      have hd'_le_dG : d' u v ≤ SimpleGraph.vertexDist W.graph W.weight u v :=
        vertexDist_strictThresholdWeight_le W.weight_nonneg ε (W.connected u v)
      -- Bound `P(isBad) ≤ 1 / (2n) ≤ d'(u, v) / R`.
      have hbad : pmfProb μ isBad ≤ (1 / R) * d' u v := by
        have h1 : pmfProb μ isBad ≤ ∑ i : Fin n, pmfProb μ (fun ω ↦ (ω i).val = K) :=
          (pmfProb_mono μ (fun ω ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩)).trans
            (pmfProb_exists_finset_le μ Finset.univ (fun i ω ↦ (ω i).val = K))
        have hcoord : ∀ i : Fin n, pmfProb μ (fun ω ↦ (ω i).val = K) = (1 - q) ^ K := by
          intro i
          have hmap : μ.map (fun ω : Ω ↦ ω i) = truncGeomPMF K q hq0 hq1 :=
            Cslib.Probability.PMF.pi_map_eval _ i
          calc
            pmfProb μ (fun ω ↦ (ω i).val = K)
                = pmfProb (μ.map (fun ω : Ω ↦ ω i)) (fun k ↦ k.val = K) :=
                  (pmfProb_map μ (fun ω : Ω ↦ ω i) (fun k ↦ k.val = K)).symm
            _ = pmfProb (truncGeomPMF K q hq0 hq1) (fun k ↦ k.val = K) := by rw [hmap]
            _ = (1 - q) ^ K := truncGeomPMF_top_eq K q hq0 hq1
        have hexp : (1 - q) ^ K ≤ 1 / (2 * (n : ℝ) ^ 2) := by
          have hK : (K : ℝ) * q = Real.log (2 * (n : ℝ) ^ 2) := by
            simp only [K, q, Nat.cast_mul, Nat.cast_ofNat]
            field_simp
          calc
            (1 - q) ^ K ≤ Real.exp (-((K : ℝ) * q)) := one_sub_pow_le_exp K hq1
            _ = Real.exp (-Real.log (2 * (n : ℝ) ^ 2)) := by rw [hK]
            _ = (Real.exp (Real.log (2 * (n : ℝ) ^ 2)))⁻¹ := Real.exp_neg _
            _ = (2 * (n : ℝ) ^ 2)⁻¹ := by rw [Real.exp_log (by positivity)]
            _ = 1 / (2 * (n : ℝ) ^ 2) := (one_div _).symm
        have hsum_le : pmfProb μ isBad ≤ 1 / (2 * (n : ℝ)) := by
          calc
            pmfProb μ isBad ≤ ∑ i : Fin n, pmfProb μ (fun ω ↦ (ω i).val = K) := h1
            _ = (n : ℝ) * (1 - q) ^ K := by simp [hcoord]
            _ ≤ (n : ℝ) * (1 / (2 * (n : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left hexp hnR_pos.le
            _ = 1 / (2 * (n : ℝ)) := by field_simp
        have hstep : 1 / (2 * (n : ℝ)) = (1 / R) * ε := by
          dsimp only [ε]; field_simp
        calc
          pmfProb μ isBad ≤ (1 / R) * ε := hstep ▸ hsum_le
          _ ≤ (1 / R) * d' u v := mul_le_mul_of_nonneg_left hd_ge_eps (by positivity)
      -- Bound `P(C u ≠ C v ∧ ¬ isBad) ≤ (12 * log(2 n^2) / R) * d'(u, v)`.
      let m : ℕ := Nat.floor (2 * d' u v / s) + 1
      have hm_gt : 2 * d' u v < (m : ℝ) * s := by
        have hlt : 2 * d' u v / s < (m : ℝ) := by
          have := Nat.lt_floor_add_one (2 * d' u v / s)
          exact_mod_cast this
        exact (div_lt_iff₀ hs_pos).mp hlt
      have hm_le : (m : ℝ) ≤ 3 * d' u v / s := by
        have hfl : (Nat.floor (2 * d' u v / s) : ℝ) ≤ 2 * d' u v / s :=
          Nat.floor_le (by positivity)
        have h1le : (1 : ℝ) ≤ d' u v / s := by
          rw [le_div_iff₀ hs_pos, one_mul]
          have hs_le : s ≤ ε := by
            dsimp only [s, ε]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          exact hs_le.trans hd_ge_eps
        have hmcast : (m : ℝ) = (Nat.floor (2 * d' u v / s) : ℝ) + 1 := by
          simp only [m, Nat.cast_add, Nat.cast_one]
        have hsum3 : 2 * d' u v / s + d' u v / s = 3 * d' u v / s := by ring
        linarith
      have hgood_center : ∀ x : V,
          pmfProb μ (fun ω ↦ ¬ isBad ω ∧ mpxCenter enum d' s (ωV ω) u = x ∧
            mpxCenter enum d' s (ωV ω) v ≠ x) ≤
          (q * (m : ℝ)) * pmfProb μ (fun ω ↦ mpxCenter enum d' s (ωV ω) u = x) := by
        intro x
        let ix : Fin n := enum x
        have hpi : μ = (Cslib.Probability.PMF.pi
              (Function.update (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1) ix
                (PMF.pure ⟨0, Nat.zero_lt_succ K⟩))).bind
            (fun base ↦ (truncGeomPMF K q hq0 hq1).map (fun k ↦ Function.update base ix k)) := by
          ext ω
          rw [PMF.bind_apply]
          simp_rw [PMF.map_apply]
          change Cslib.Probability.PMF.pi (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1) ω = _
          rw [Cslib.Probability.PMF.pi_apply]
          let base₀ : Ω := Function.update ω ix ⟨0, Nat.zero_lt_succ K⟩
          rw [tsum_fintype, Finset.sum_eq_single base₀]
          · rw [tsum_fintype, Finset.sum_eq_single (ω ix)]
            · have hup : ω = Function.update base₀ ix (ω ix) := by
                funext j
                by_cases hj : j = ix
                · subst hj; simp [base₀]
                · simp [base₀, hj]
              simp only [show (ω = Function.update base₀ ix (ω ix)) ↔ True from iff_true_intro hup,
                ↓reduceIte, Cslib.Probability.PMF.pi_apply]
              rw [← Finset.mul_prod_erase Finset.univ
                (fun i : Fin n ↦ Function.update (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1) ix
                  (PMF.pure ⟨0, Nat.zero_lt_succ K⟩) i (base₀ i)) (Finset.mem_univ ix)]
              rw [← Finset.mul_prod_erase Finset.univ
                (fun i : Fin n ↦ truncGeomPMF K q hq0 hq1 (ω i)) (Finset.mem_univ ix)]
              have hix : Function.update (fun _ : Fin n ↦ truncGeomPMF K q hq0 hq1) ix
                  (PMF.pure ⟨0, Nat.zero_lt_succ K⟩) ix (base₀ ix) = 1 := by
                simp [base₀]
              rw [hix, one_mul, mul_comm]
              congr 1
              refine Finset.prod_congr rfl fun j hj ↦ ?_
              have hne : j ≠ ix := Finset.ne_of_mem_erase hj
              simp [base₀, hne]
            · intro k _ hk
              split_ifs with h
              · exact absurd (by have := congrFun h ix; simpa [base₀] using this.symm) hk
              · rfl
            · intro h; exact absurd (Finset.mem_univ (ω ix)) h
          · intro base _ hne
            by_cases h0 : base ix = ⟨0, Nat.zero_lt_succ K⟩
            · refine mul_eq_zero_of_right _ ?_
              rw [tsum_fintype]
              refine Finset.sum_eq_zero fun k _ ↦ ?_
              split_ifs with heq
              · exfalso
                apply hne
                funext j
                by_cases hj : j = ix
                · subst hj; simp [base₀, h0]
                · have := congrFun heq j
                  simp only [base₀, Function.update_of_ne hj] at this ⊢
                  exact this.symm
              · rfl
            · refine mul_eq_zero_of_left ?_ _
              rw [Cslib.Probability.PMF.pi_apply]
              refine Finset.prod_eq_zero (Finset.mem_univ ix) ?_
              have h0' : base ix ≠ 0 := h0
              simp [PMF.pure_apply, h0']
          · intro h; exact absurd (Finset.mem_univ base₀) h
        rw [hpi, pmfProb_bind, pmfProb_bind, ← pmfExpect_const_mul]
        refine pmfExpect_mono _ fun base ↦ ?_
        rw [pmfProb_map, pmfProb_map]
        let wins : Fin (K + 1) → Prop :=
          fun k ↦ mpxCenter enum d' s (ωV (Function.update base ix k)) u = x
        by_cases hwin : ∃ k : Fin (K + 1), wins k
        · let S := Finset.univ.filter fun k : Fin (K + 1) ↦ wins k
          have hSne : S.Nonempty := by
            obtain ⟨k, hk⟩ := hwin
            exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
          let k₀ : Fin (K + 1) := S.min' hSne
          have hk₀_win : wins k₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
          have hk₀_iff : ∀ k : Fin (K + 1), wins k ↔ k₀.val ≤ k.val := by
            intro k
            constructor
            · intro hk
              exact Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
            · intro hle
              have hup : ωV (Function.update base ix k) =
                  Function.update (ωV base) x k := by
                funext y
                by_cases hy : y = x
                · subst hy; simp [ωV, ix]
                · have hne : enum y ≠ ix := fun h ↦ hy (enum.injective h)
                  simp [ωV, hne, hy]
              have hup0 : ωV (Function.update base ix k₀) =
                  Function.update (ωV base) x k₀ := by
                funext y
                by_cases hy : y = x
                · subst hy; simp [ωV, ix]
                · have hne : enum y ≠ ix := fun h ↦ hy (enum.injective h)
                  simp [ωV, hne, hy]
              dsimp only [wins] at hk₀_win ⊢
              rw [hup]
              rw [hup0] at hk₀_win
              exact mpxCenter_mono_update enum d' hs_pos (ωV base) u x hle hk₀_win
          have htail : pmfProb (truncGeomPMF K q hq0 hq1) wins = (1 - q) ^ k₀.val := by
            have heq : wins = fun k : Fin (K + 1) ↦ k₀.val ≤ k.val :=
              funext fun k ↦ propext (hk₀_iff k)
            rw [heq]
            exact truncGeomPMF_tail_eq K q hq0 hq1 (Nat.lt_succ_iff.mp k₀.isLt)
          rw [htail]
          have himp : ∀ k : Fin (K + 1),
              (¬ isBad (Function.update base ix k) ∧
                mpxCenter enum d' s (ωV (Function.update base ix k)) u = x ∧
                mpxCenter enum d' s (ωV (Function.update base ix k)) v ≠ x) →
              k₀.val ≤ k.val ∧ k.val < min K (k₀.val + m) := by
            intro k ⟨hnb, hwu, hnv⟩
            have hge : k₀.val ≤ k.val := (hk₀_iff k).mp hwu
            have hltK : k.val < K := by
              have hneK : k.val ≠ K := fun h ↦ hnb ⟨ix, by simp [h]⟩
              omega
            refine ⟨hge, lt_min hltK ?_⟩
            by_contra hnot
            push Not at hnot
            apply hnv
            rw [mpxCenter_eq_iff]
            intro y hy
            have h0 := (mpxCenter_eq_iff enum d' s (ωV (Function.update base ix k₀)) u x).mp
              hk₀_win y hy
            have hne_ix : enum y ≠ ix := fun h ↦ hy (enum.injective h)
            have hbase_le : (base (enum y)).val * s - d' y u ≤ k₀.val * s - d' x u := by
              rcases h0 with hlt | ⟨heq, _⟩
              · simp only [ωV, ix, Function.update_self, Function.update_of_ne hne_ix] at hlt
                exact hlt.le
              · simp only [ωV, ix, Function.update_self, Function.update_of_ne hne_ix] at heq
                exact heq.le
            have hdiff_y : d' y u ≤ d' y v + d' u v := by
              have := hd'_tri y v u; rw [hd'_comm v u] at this; exact this
            have hdiff_x : d' x v ≤ d' x u + d' u v := hd'_tri x u v
            have hk_ge : ((k₀.val : ℝ) + (m : ℝ)) * s ≤ (k.val : ℝ) * s := by
              have hcast : (k₀.val : ℝ) + (m : ℝ) ≤ (k.val : ℝ) := by exact_mod_cast hnot
              exact mul_le_mul_of_nonneg_right hcast hs_pos.le
            left
            simp only [ωV, ix, Function.update_self, Function.update_of_ne hne_ix]
            linarith
          calc
            pmfProb (truncGeomPMF K q hq0 hq1) (fun k ↦
                ¬ isBad (Function.update base ix k) ∧
                  mpxCenter enum d' s (ωV (Function.update base ix k)) u = x ∧
                  mpxCenter enum d' s (ωV (Function.update base ix k)) v ≠ x)
                ≤ pmfProb (truncGeomPMF K q hq0 hq1)
                    (fun k ↦ k₀.val ≤ k.val ∧ k.val < min K (k₀.val + m)) :=
                  pmfProb_mono _ himp
            _ ≤ (1 - q) ^ k₀.val * (q * (m : ℝ)) :=
                  truncGeomPMF_interval_le K q hq0 hq1 (Nat.lt_succ_iff.mp k₀.isLt)
            _ = q * (m : ℝ) * (1 - q) ^ k₀.val := by ring
        · push Not at hwin
          have hp0 : pmfProb (truncGeomPMF K q hq0 hq1) (fun k ↦
              ¬ isBad (Function.update base ix k) ∧
                mpxCenter enum d' s (ωV (Function.update base ix k)) u = x ∧
                mpxCenter enum d' s (ωV (Function.update base ix k)) v ≠ x) = 0 :=
            pmfProb_eq_zero_of_forall_not _ fun k _ ⟨_, hw, _⟩ ↦ hwin k hw
          rw [hp0]
          exact mul_nonneg (mul_nonneg hq0 (Nat.cast_nonneg m)) (pmfProb_nonneg _ _)
      have hgood : pmfProb μ (fun ω ↦ ¬ isBad ω ∧ C ω u ≠ C ω v) ≤
          (12 * Real.log (2 * (n : ℝ) ^ 2) / R) * d' u v := by
        have himp : ∀ ω : Ω, ¬ isBad ω ∧ C ω u ≠ C ω v →
            ∃ x ∈ (Finset.univ : Finset V), ¬ isBad ω ∧ mpxCenter enum d' s (ωV ω) u = x ∧
              mpxCenter enum d' s (ωV ω) v ≠ x := by
          intro ω ⟨hnb, hne⟩
          refine ⟨mpxCenter enum d' s (ωV ω) u, Finset.mem_univ _, hnb, rfl, ?_⟩
          rw [hC_ne_iff] at hne
          dsimp only [C₀] at hne
          simp only [hnb, ↓reduceIte] at hne
          exact Ne.symm hne
        have hsum_centers :
            (∑ x : V, pmfProb μ (fun ω ↦ mpxCenter enum d' s (ωV ω) u = x)) = 1 := by
          simp_rw [pmfProb_eq_sum_ite]
          rw [Finset.sum_comm]
          have hinner : ∀ ω : Ω,
              (∑ x : V, if mpxCenter enum d' s (ωV ω) u = x then (μ ω).toReal else 0) =
                (μ ω).toReal := fun ω ↦ by simp
          simp_rw [hinner]
          exact Cslib.Probability.PMF.sum_toReal μ
        have hqm : q * (m : ℝ) ≤ (12 * Real.log (2 * (n : ℝ) ^ 2) / R) * d' u v := by
          have h1 : q * (m : ℝ) ≤ q * (3 * d' u v / s) :=
            mul_le_mul_of_nonneg_left hm_le hq0
          have h2 : q * (3 * d' u v / s) = (12 * Real.log (2 * (n : ℝ) ^ 2) / R) * d' u v := by
            dsimp only [q, s]
            field_simp
            ring
          linarith
        calc
          pmfProb μ (fun ω ↦ ¬ isBad ω ∧ C ω u ≠ C ω v)
              ≤ pmfProb μ (fun ω ↦ ∃ x ∈ (Finset.univ : Finset V),
                  ¬ isBad ω ∧ mpxCenter enum d' s (ωV ω) u = x ∧
                    mpxCenter enum d' s (ωV ω) v ≠ x) := pmfProb_mono μ himp
          _ ≤ ∑ x : V, pmfProb μ (fun ω ↦ ¬ isBad ω ∧ mpxCenter enum d' s (ωV ω) u = x ∧
                mpxCenter enum d' s (ωV ω) v ≠ x) := pmfProb_exists_finset_le μ Finset.univ _
          _ ≤ ∑ x : V, (q * (m : ℝ)) * pmfProb μ (fun ω ↦ mpxCenter enum d' s (ωV ω) u = x) :=
                Finset.sum_le_sum fun x _ ↦ hgood_center x
          _ = (q * (m : ℝ)) * ∑ x : V, pmfProb μ (fun ω ↦ mpxCenter enum d' s (ωV ω) u = x) := by
                rw [← Finset.mul_sum]
          _ = q * (m : ℝ) := by rw [hsum_centers, mul_one]
          _ ≤ (12 * Real.log (2 * (n : ℝ) ^ 2) / R) * d' u v := hqm
      have htot : pmfProb μ (fun ω ↦ C ω u ≠ C ω v) ≤
          pmfProb μ isBad + pmfProb μ (fun ω ↦ ¬ isBad ω ∧ C ω u ≠ C ω v) := by
        have h1 : pmfProb μ (fun ω ↦ C ω u ≠ C ω v) ≤
            pmfProb μ (fun ω ↦ isBad ω ∨ (¬ isBad ω ∧ C ω u ≠ C ω v)) :=
          pmfProb_mono μ fun ω hne ↦ by
            by_cases hb : isBad ω
            · exact Or.inl hb
            · exact Or.inr ⟨hb, hne⟩
        exact h1.trans (pmfProb_or_le μ _ _)
      have hconst : 12 * Real.log (2 * (n : ℝ) ^ 2) + 1 ≤ 38 * Real.log (n : ℝ) := by
        have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) hnR
        have hhalf_lt : (1 / 2 : ℝ) < Real.log 2 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
            rw [← Real.exp_nat_mul]
            have : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
            rw [this]
            linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hexp : Real.log (2 * (n : ℝ) ^ 2) = Real.log 2 + 2 * Real.log (n : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          ring
        linarith
      have hbeta_nonneg : 0 ≤ 38 * Real.log (n : ℝ) / R := by
        have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
        positivity
      calc
        pmfProb μ (fun ω ↦ C ω u ≠ C ω v)
            ≤ (1 / R) * d' u v + (12 * Real.log (2 * (n : ℝ) ^ 2) / R) * d' u v := by linarith
        _ = ((12 * Real.log (2 * (n : ℝ) ^ 2) + 1) / R) * d' u v := by ring
        _ ≤ (38 * Real.log (n : ℝ) / R) * d' u v := by
            have hdiv : (12 * Real.log (2 * (n : ℝ) ^ 2) + 1) / R ≤ 38 * Real.log (n : ℝ) / R :=
              div_le_div_of_nonneg_right hconst hR.le
            exact mul_le_mul_of_nonneg_right hdiv (hd'_nonneg u v)
        _ ≤ (38 * Real.log (n : ℝ) / R) * SimpleGraph.vertexDist W.graph W.weight u v :=
            mul_le_mul_of_nonneg_left hd'_le_dG hbeta_nonneg
  · -- Part 2: Weak diameter `≤ R` deterministically for every `ω`.
    intro ω _
    rw [isRPartition_iff]
    intro u v hCeq
    have hd'_le : d' u v ≤ R / 2 := by
      rw [hC_eq_iff] at hCeq
      dsimp only [C₀] at hCeq
      split_ifs at hCeq with hb
      · have h1 := hzeroRep_d' u
        have h2 := hzeroRep_d' v
        rw [hCeq] at h1
        have h0 : d' u v = 0 := le_antisymm
          ((hd'_tri u (zeroRep v) v).trans (by rw [hd'_comm u (zeroRep v)]; linarith))
          (hd'_nonneg u v)
        linarith
      · set x := mpxCenter enum d' s (ωV ω) u
        have hx_u : d' x u ≤ R / 4 := by
          by_cases hux : u = x
          · rw [hux, hd'_self]; linarith
          · have hbet := mpxCenter_spec enum d' s (ωV ω) u u hux
            have hscore : (ωV ω u).val * s - d' u u ≤ (ωV ω x).val * s - d' x u := by
              rcases hbet with h | ⟨h, _⟩ <;> linarith
            rw [hd'_self, sub_zero] at hscore
            have hK : ((ωV ω x).val : ℝ) ≤ (K : ℝ) := by
              exact_mod_cast Nat.lt_succ_iff.mp (ωV ω x).isLt
            have hKs : (K : ℝ) * s = R / 4 := by
              dsimp only [K, s]
              push_cast
              field_simp
              ring
            have h0 : (0 : ℝ) ≤ (ωV ω u).val * s := by positivity
            nlinarith
        have hx_v : d' x v ≤ R / 4 := by
          have hxv_eq : mpxCenter enum d' s (ωV ω) v = x := hCeq.symm
          by_cases hvx : v = x
          · rw [hvx, hd'_self]; linarith
          · have hbet := (mpxCenter_eq_iff enum d' s (ωV ω) v x).mp hxv_eq v hvx
            have hscore : (ωV ω v).val * s - d' v v ≤ (ωV ω x).val * s - d' x v := by
              rcases hbet with h | ⟨h, _⟩ <;> linarith
            rw [hd'_self, sub_zero] at hscore
            have hK : ((ωV ω x).val : ℝ) ≤ (K : ℝ) := by
              exact_mod_cast Nat.lt_succ_iff.mp (ωV ω x).isLt
            have hKs : (K : ℝ) * s = R / 4 := by
              dsimp only [K, s]
              push_cast
              field_simp
              ring
            have h0 : (0 : ℝ) ≤ (ωV ω v).val * s := by positivity
            nlinarith
        have htri := hd'_tri u x v
        rw [hd'_comm u x] at htri
        linarith
    have hadd := vertexDist_le_strictThresholdWeight_add W.weight_nonneg hε_pos.le (W.connected u v)
    have heps_bound : ((n : ℝ) - 1) * ε ≤ R / 2 := by
      dsimp only [ε]
      have : ((n : ℝ) - 1) * (R / (2 * (n : ℝ))) = R / 2 - R / (2 * (n : ℝ)) := by field_simp
      linarith [div_pos hR (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
    linarith
  · -- Part 3: Pairs with `wdist W u v < R / (2n)` lie in the same cluster deterministically.
    intro ω _ u v hlt
    rw [wdist_eq_vertexDist] at hlt
    have hd0 : d' u v = 0 :=
      vertexDist_strictThresholdWeight_eq_zero_of_lt W.weight_nonneg (W.connected u v) hlt
    exact hC_zero ω u v hd0

/-! ### Lemma 4.6 (`lem:clu-to-cut`) and Lemma 4.2 -/

private theorem uniformBool_ne_prob {κ : Type*} [Fintype κ] [DecidableEq κ] {i j : κ}
    (hne : i ≠ j) :
    pmfProb (Cslib.Probability.PMF.uniformOfFintype (κ → Bool)) (fun f ↦ f i ≠ f j) = 1 / 2 := by
  have h1 : pmfProb (Cslib.Probability.PMF.uniformOfFintype (κ → Bool)) (fun f ↦ f i ≠ f j) =
      pmfProb (Cslib.Probability.PMF.uniformOfFintype (κ → Bool)) (fun f ↦ f i = f j) := by
    rw [pmfProb_eq_sum_ite, pmfProb_eq_sum_ite]
    let flip : (κ → Bool) ≃ (κ → Bool) :=
      { toFun := fun f ↦ Function.update f i (!f i)
        invFun := fun f ↦ Function.update f i (!f i)
        left_inv := fun f ↦ by
          funext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        right_inv := fun f ↦ by
          funext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk] }
    refine Fintype.sum_equiv flip _ _ fun f ↦ ?_
    have hiff : (f i ≠ f j) ↔ (flip f i = flip f j) := by
      simp only [flip, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne.symm]
      cases f i <;> cases f j <;> decide
    by_cases h : f i ≠ f j
    · simp [h, hiff.mp h, Cslib.Probability.PMF.uniformOfFintype_apply]
    · simp [h, mt hiff.mpr h]
  have hadd := pmfProb_add_compl (Cslib.Probability.PMF.uniformOfFintype (κ → Bool))
    (fun f ↦ f i ≠ f j)
  have hnot : (fun f : κ → Bool ↦ ¬ (f i ≠ f j)) = (fun f : κ → Bool ↦ f i = f j) :=
    funext fun f ↦ propext not_not
  rw [hnot] at hadd
  linarith

/-- Algorithm 2 / Lemma 4.6 (`lem:clu-to-cut`, `main.tex:643-670`): product distribution combining
a random cluster partition `(μ, C)` with i.i.d. uniform `Bernoulli(1/2)` cluster bits. -/
noncomputable def clusterCutPMF {Ω κ : Type*} [Fintype κ] [DecidableEq κ] (μ : PMF Ω) :
    PMF (Ω × (κ → Bool)) :=
  μ.bind fun ω ↦ (Cslib.Probability.PMF.uniformOfFintype (κ → Bool)).map fun x ↦ (ω, x)

/-- Induced random cut `S(ω, x)(v) = x(C ω v)` merging clusters assigned `true`. -/
def clusterCut {V Ω κ : Type*} (C : Ω → V → κ) (ωx : Ω × (κ → Bool)) (v : V) : Bool :=
  ωx.2 (C ωx.1 v)

theorem clusterCut_eq_of_cluster_eq {V Ω κ : Type*} {C₁ C₂ : Ω → V → κ}
    {ωx : Ω × (κ → Bool)} {v : V} (h : C₁ ωx.1 v = C₂ ωx.1 v) :
    clusterCut C₁ ωx v = clusterCut C₂ ωx v := by
  dsimp only [clusterCut]
  rw [h]

theorem clusterCutPMF_fst_mem_support {Ω κ : Type*} [Fintype κ] [DecidableEq κ]
    (μ : PMF Ω) {ωx : Ω × (κ → Bool)} (hωx : ωx ∈ (clusterCutPMF (κ := κ) μ).support) :
    ωx.1 ∈ μ.support := by
  rw [PMF.mem_support_iff] at hωx ⊢
  intro h0
  apply hωx
  dsimp only [clusterCutPMF]
  rw [PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun ω ↦ ?_
  by_cases heq : ω = ωx.1
  · rw [heq, h0, zero_mul]
  · refine mul_eq_zero_of_right _ ?_
    rw [PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    have hne : ωx ≠ (ω, x) := fun h ↦ heq (congrArg Prod.fst h).symm
    simp [hne]

theorem clusterCut_prob_eq_half {V Ω κ : Type*} [Finite Ω] [Fintype κ] [DecidableEq κ]
    (μ : PMF Ω) (C : Ω → V → κ) (u v : V) :
    pmfProb (clusterCutPMF (κ := κ) μ) (fun ωx ↦ cutEvent (clusterCut C ωx) u v) =
      (1 / 2 : ℝ) * pmfProb μ (fun ω ↦ C ω u ≠ C ω v) := by
  classical
  let := Fintype.ofFinite Ω
  unfold clusterCutPMF
  rw [pmfProb_bind]
  have hinner : ∀ ω : Ω,
      pmfProb ((Cslib.Probability.PMF.uniformOfFintype (κ → Bool)).map fun x ↦ (ω, x))
        (fun ωx ↦ cutEvent (clusterCut C ωx) u v) =
      if C ω u ≠ C ω v then (1 / 2 : ℝ) else 0 := by
    intro ω
    rw [pmfProb_map]
    by_cases hne : C ω u ≠ C ω v
    · simp only [show (C ω u ≠ C ω v) ↔ True from iff_true_intro hne, ↓reduceIte]
      exact uniformBool_ne_prob hne
    · have heq : C ω u = C ω v := not_not.mp hne
      simp only [show (C ω u ≠ C ω v) ↔ False from iff_false_intro hne, ↓reduceIte]
      exact pmfProb_eq_zero_of_forall_not _ fun _ _ hc ↦ hc (by simp [clusterCut, heq])
  simp_rw [hinner]
  exact pmfExpect_ite_const μ (fun ω ↦ C ω u ≠ C ω v) (1 / 2 : ℝ)

/-- Lemma 4.6 (`lem:clu-to-cut`, `main.tex:659-670`, proof `L847-867`): assigning i.i.d.
`Bernoulli(1/2)` bits to the clusters of a `(β, R)`-weak decomposition satisfying
`d_G(u, v) < ε → C(u) = C(v)` yields a `(β, R, ε)`-distance preserving cut. -/
theorem clusterCut_isDistancePreservingCut {V Ω κ : Type*} [Finite Ω] [Fintype κ] [DecidableEq κ]
    {G : SimpleGraph V} {w : Sym2 V → ℝ} {β R ε : ℝ}
    {μ : PMF Ω} {C : Ω → V → κ}
    (hweak : IsWeakDecomposition G w β R μ C)
    (hclose : ∀ u v : V, SimpleGraph.vertexDist G w u v < ε →
      pmfProb μ (fun ω ↦ C ω u ≠ C ω v) = 0) :
    IsDistancePreservingCut G w β R ε (clusterCutPMF (κ := κ) μ) (clusterCut C) := by
  obtain ⟨hprob, hdiam⟩ := (isWeakDecomposition_iff _ _ _ _ _ _).mp hweak
  rw [isDistancePreservingCut_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    rw [clusterCut_prob_eq_half]
    have hle := hprob u v
    have hnn := pmfProb_nonneg μ (fun ω ↦ C ω u ≠ C ω v)
    linarith
  · intro u v hlt
    rw [clusterCut_prob_eq_half, hclose u v hlt, mul_zero]
  · intro u v hgt
    rw [clusterCut_prob_eq_half]
    have h1 : pmfProb μ (fun ω ↦ C ω u ≠ C ω v) = 1 := by
      refine pmfProb_eq_one_of_forall μ fun ω hω heq ↦ ?_
      have hle := (isRPartition_iff _ _ _ _).mp (hdiam ω hω) u v heq
      linarith
    rw [h1, mul_one]

/-- Lemma 4.2 (`main.tex:564-568`): for every connected weighted graph `W` on `n ≥ 2` vertices and
every `R > 0`, there exists a `(β, R, ε)`-distance preserving cut with `β = 38 * log n / R`
(`O(log n / R)`) and `ε = R / (2n)` (`Ω(R / n)`). -/
theorem exists_distancePreservingCut {V : Type*} [Fintype V] (W : SimpleGraph.WeightedGraph V)
    (hn : 2 ≤ Fintype.card V) {R : ℝ} (hR : 0 < R) :
    ∃ (Ω : Type) (_ : Fintype Ω) (μ : PMF Ω) (S : Ω → V → Bool),
      IsDistancePreservingCut W.graph W.weight
        (38 * Real.log (Fintype.card V) / R) R (R / (2 * (Fintype.card V : ℝ))) μ S := by
  classical
  obtain ⟨Ω₀, hfin₀, μ₀, C, hweak, hclose⟩ := bartal_weak_decomposition W hn hR
  refine ⟨Ω₀ × (Fin (Fintype.card V) → Bool), inferInstance,
    clusterCutPMF (κ := Fin (Fintype.card V)) μ₀, clusterCut C, ?_⟩
  refine clusterCut_isDistancePreservingCut hweak fun u v hlt ↦ ?_
  rw [← wdist_eq_vertexDist] at hlt
  exact pmfProb_eq_zero_of_forall_not μ₀ fun ω hω ↦ not_not_intro (hclose ω hω u v hlt)

end Papers.arxiv_2406_17210

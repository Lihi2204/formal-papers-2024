module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghoon Kim, Tomotaka Kuwahara, Keiji
   Saito, "Thermal Area Law in Long-Range Interacting Systems", arXiv:2404.04172 (v3),
   https://arxiv.org/abs/2404.04172, DOI: https://doi.org/10.1103/PhysRevLett.134.020402.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04172.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval

/-!
# Lattice Sums and Boundary Decay Bounds on $\mathbb{Z}^D$

This module proves summability of the $\ell_1$ lattice power sums $\sum_{v \in \mathbb{Z}^D}
(1 + \|v\|_1)^{-p}$ and $\sum_{v \in \mathbb{Z}^D \setminus \{0\}} \|v\|_1^{-p}$ for $p > D$
via dyadic-shell decomposition, bounds the finite-volume site decay sum `maxSiteDecaySum`, and
proves the boundary area-law geometric sum bound
$$
\sum_{i \in A} \sum_{j \in B} d_{i,j}^{-2\alpha} \le C(\alpha, D)\,|\partial A|
$$
for any bipartition $A \sqcup B = \Lambda$ of a $D$-dimensional rectangular lattice box $\Lambda$
when $\alpha > (D + 1) / 2$.

## Main declarations

- `Papers.«arxiv-2404.04172».latticeOneAddInvPowSum`, `summable_one_add_manhattanDist_rpow`:
  infinite-lattice site decay sum $u_\infty(\alpha, D) = \sum_{v \in \mathbb{Z}^D}
  (1 + \|v\|_1)^{-\alpha}$ and its convergence for $\alpha > D$.
- `Papers.«arxiv-2404.04172».latticeInvPowSum`, `summable_manhattanDist_rpow`: punctured
  lattice power sum $\sum_{v \neq 0} \|v\|_1^{-p}$ and its convergence for $p > D$.
- `Papers.«arxiv-2404.04172».maxSiteDecaySum_le_latticeOneAddInvPowSum`: uniform bound
  $u(\Lambda, \alpha) \le u_\infty(\alpha, D)$.
- `Papers.«arxiv-2404.04172».sum_boundary_inv_pow_le`: boundary geometric sum bound for
  $\alpha > (D + 1) / 2$ on any finite lattice box.

## Source correspondence

`Thermal_area_main.tex` (`v3`):
- Convergence of $u = \sum_j (1 + d_{i,j})^{-\alpha}$ for $\alpha > D$ (Theorem 2 `theor2` and
  Lemma `productlemma`): `summable_one_add_manhattanDist_rpow`,
  `maxSiteDecaySum_le_latticeOneAddInvPowSum`.
- Boundary interaction sum $\sum_{i \in A} \sum_{j \in B} d_{i,j}^{-2\alpha} \le C |\partial A|$
  for $2\alpha > D + 1$ (main text & SM Section II, proving the bound via Manhattan geodesics in
  place of citing [26]): `sum_boundary_inv_pow_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_04172

/-! ### Section 1: Dyadic Shells and Lattice Power-Sum Convergence -/

section LatticeSummability

private def shellSet (D r : ℕ) : Finset (Site D) :=
  let R : ℤ := (2 : ℤ) ^ (r + 1)
  (Fintype.piFinset fun _ : Fin D ↦ Finset.Icc (-R) R).filter fun v ↦
    2 ^ r ≤ 1 + manhattanDist 0 v ∧ 1 + manhattanDist 0 v < 2 ^ (r + 1)

private lemma mem_shellSet_of_log {D : ℕ} (v : Site D) :
    v ∈ shellSet D (Nat.log 2 (1 + manhattanDist 0 v)) := by
  set r := Nat.log 2 (1 + manhattanDist 0 v)
  have hm_pos : 1 + manhattanDist 0 v ≠ 0 := by omega
  have hlo : 2 ^ r ≤ 1 + manhattanDist 0 v := Nat.pow_log_le_self 2 hm_pos
  have hhi : 1 + manhattanDist 0 v < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have hbox : ∀ k : Fin D, -(2 : ℤ) ^ (r + 1) ≤ v k ∧ v k ≤ (2 : ℤ) ^ (r + 1) := by
    intro k
    have hk : (v k).natAbs ≤ manhattanDist 0 v := by
      rw [manhattanDist_def]
      calc (v k).natAbs
          = (0 - v k).natAbs := by simp
        _ ≤ ∑ j : Fin D, (0 - v j).natAbs :=
            Finset.single_le_sum (f := fun j ↦ (0 - v j).natAbs)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
    have hlt : ((v k).natAbs : ℤ) < (2 : ℤ) ^ (r + 1) := by
      have : (v k).natAbs < 2 ^ (r + 1) := by omega
      exact_mod_cast this
    omega
  simp only [shellSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  exact ⟨fun k ↦ hbox k, hlo, hhi⟩

private lemma card_shellSet_le (D r : ℕ) :
    (shellSet D r).card ≤ 5 ^ D * (2 ^ D) ^ r := by
  let R : ℤ := (2 : ℤ) ^ (r + 1)
  have hsub : (shellSet D r).card ≤
      (Fintype.piFinset fun _ : Fin D ↦ Finset.Icc (-R) R).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hIcc : (Finset.Icc (-R) R).card ≤ 5 * 2 ^ r := by
    rw [Int.card_Icc]
    have hR : R = 2 * (2 : ℤ) ^ r := by dsimp [R]; ring
    rw [hR, Int.toNat_le]
    have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ r := by exact_mod_cast (Nat.one_le_two_pow (n := r))
    push_cast
    linarith
  have hpi : (Fintype.piFinset fun _ : Fin D ↦ Finset.Icc (-R) R).card =
      ((Finset.Icc (-R) R).card) ^ D := by
    simp [Fintype.card_piFinset]
  calc (shellSet D r).card
      ≤ ((Finset.Icc (-R) R).card) ^ D := hsub.trans_eq hpi
    _ ≤ (5 * 2 ^ r) ^ D := Nat.pow_le_pow_left hIcc D
    _ = 5 ^ D * (2 ^ D) ^ r := by rw [mul_pow, pow_right_comm]

private lemma sum_shellSet_le (D r : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ∑ v ∈ shellSet D r, (1 + (manhattanDist 0 v : ℝ)) ^ (-p) ≤
      (5 : ℝ) ^ D * ((2 : ℝ) ^ ((D : ℝ) - p)) ^ r := by
  have hterm : ∀ v ∈ shellSet D r,
      (1 + (manhattanDist 0 v : ℝ)) ^ (-p) ≤ ((2 : ℝ) ^ (-p)) ^ r := by
    intro v hv
    simp only [shellSet, Finset.mem_filter] at hv
    have h1 : (2 ^ r : ℝ) ≤ 1 + (manhattanDist 0 v : ℝ) := by exact_mod_cast hv.2.1
    have hrpow : (1 + (manhattanDist 0 v : ℝ)) ^ (-p) ≤ ((2 : ℝ) ^ r) ^ (-p) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by simpa using h1) hp)
    refine hrpow.trans_eq ?_
    rw [← Real.rpow_natCast (2 : ℝ) r, ← Real.rpow_mul (by positivity), mul_comm,
      Real.rpow_mul (by positivity), Real.rpow_natCast]
  calc ∑ v ∈ shellSet D r, (1 + (manhattanDist 0 v : ℝ)) ^ (-p)
      ≤ ∑ _ ∈ shellSet D r, ((2 : ℝ) ^ (-p)) ^ r := Finset.sum_le_sum hterm
    _ = ((shellSet D r).card : ℝ) * ((2 : ℝ) ^ (-p)) ^ r := by simp
    _ ≤ ((5 ^ D * (2 ^ D) ^ r : ℕ) : ℝ) * ((2 : ℝ) ^ (-p)) ^ r := by
        gcongr
        exact_mod_cast card_shellSet_le D r
    _ = (5 : ℝ) ^ D * ((2 : ℝ) ^ ((D : ℝ) - p)) ^ r := by
        push_cast
        have h2 : (2 : ℝ) ^ ((D : ℝ) - p) = (2 : ℝ) ^ D * (2 : ℝ) ^ (-p) := by
          rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_natCast]
        rw [h2, mul_pow]
        ring

private lemma sum_biUnion_range_le {α : Type*} [DecidableEq α] (s : ℕ → Finset α)
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (N : ℕ) :
    ∑ a ∈ (Finset.range N).biUnion s, f a ≤ ∑ r ∈ Finset.range N, ∑ a ∈ s r, f a := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
    have hunion : ∑ a ∈ s k ∪ (Finset.range k).biUnion s, f a ≤
        ∑ a ∈ s k, f a + ∑ a ∈ (Finset.range k).biUnion s, f a := by
      have hle : ∑ a ∈ s k ∪ (Finset.range k).biUnion s, f a +
          ∑ a ∈ s k ∩ (Finset.range k).biUnion s, f a =
          ∑ a ∈ s k, f a + ∑ a ∈ (Finset.range k).biUnion s, f a :=
        Finset.sum_union_inter
      have hnn : 0 ≤ ∑ a ∈ s k ∩ (Finset.range k).biUnion s, f a :=
        Finset.sum_nonneg fun a _ ↦ hf a
      linarith
    linarith

/-- Infinite-lattice site decay sum $u_\infty(D, p) := \sum_{v \in \mathbb{Z}^D}
(1 + \|v\|_1)^{-p}$. -/
def latticeOneAddInvPowSum (D : ℕ) (p : ℝ) : ℝ :=
  ∑' v : Site D, (1 + (manhattanDist 0 v : ℝ)) ^ (-p)

theorem latticeOneAddInvPowSum_def (D : ℕ) (p : ℝ) :
    latticeOneAddInvPowSum D p =
      ∑' v : Site D, (1 + (manhattanDist 0 v : ℝ)) ^ (-p) := by rfl

/-- Convergence of $\sum_{v \in \mathbb{Z}^D} (1 + \|v\|_1)^{-p}$ for every $p > D$. -/
theorem summable_one_add_manhattanDist_rpow {D : ℕ} {p : ℝ} (hp : (D : ℝ) < p) :
    Summable fun v : Site D ↦ (1 + (manhattanDist 0 v : ℝ)) ^ (-p) := by
  have hp0 : 0 ≤ p := (Nat.cast_nonneg D).trans hp.le
  set q : ℝ := (2 : ℝ) ^ ((D : ℝ) - p)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hp)
  have hgeom : Summable fun r : ℕ ↦ (5 : ℝ) ^ D * q ^ r :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left ((5 : ℝ) ^ D)
  refine @summable_of_sum_le (Site D) (fun v ↦ (1 + (manhattanDist 0 v : ℝ)) ^ (-p))
    (∑' r : ℕ, (5 : ℝ) ^ D * q ^ r) (fun v ↦ by positivity) fun s ↦ ?_
  let N : ℕ := 1 + s.sup fun v ↦ Nat.log 2 (1 + manhattanDist 0 v)
  have hcov : s ⊆ (Finset.range N).biUnion (shellSet D) := by
    intro v hv
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 (1 + manhattanDist 0 v), ?_, mem_shellSet_of_log v⟩
    rw [Finset.mem_range]
    have hle := Finset.le_sup (f := fun w ↦ Nat.log 2 (1 + manhattanDist 0 w)) hv
    omega
  calc ∑ v ∈ s, (1 + (manhattanDist 0 v : ℝ)) ^ (-p)
      ≤ ∑ v ∈ (Finset.range N).biUnion (shellSet D),
          (1 + (manhattanDist 0 v : ℝ)) ^ (-p) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
    _ ≤ ∑ r ∈ Finset.range N, ∑ v ∈ shellSet D r,
          (1 + (manhattanDist 0 v : ℝ)) ^ (-p) :=
        sum_biUnion_range_le (shellSet D) _ (fun _ ↦ by positivity) N
    _ ≤ ∑ r ∈ Finset.range N, (5 : ℝ) ^ D * q ^ r :=
        Finset.sum_le_sum fun r _ ↦ sum_shellSet_le D r hp0
    _ ≤ ∑' r : ℕ, (5 : ℝ) ^ D * q ^ r :=
        hgeom.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)

theorem one_le_latticeOneAddInvPowSum {D : ℕ} {p : ℝ} (hp : (D : ℝ) < p) :
    1 ≤ latticeOneAddInvPowSum D p := by
  rw [latticeOneAddInvPowSum_def]
  have h0 : (1 : ℝ) = (1 + (manhattanDist (0 : Site D) 0 : ℝ)) ^ (-p) := by simp
  conv_lhs => rw [h0]
  exact (summable_one_add_manhattanDist_rpow hp).le_tsum 0 fun _ _ ↦ by positivity

/-- Punctured lattice power sum $\sum_{v \in \mathbb{Z}^D \setminus \{0\}} \|v\|_1^{-p}$. -/
def latticeInvPowSum (D : ℕ) (p : ℝ) : ℝ :=
  ∑' v : Site D, if v = 0 then (0 : ℝ) else (manhattanDist 0 v : ℝ) ^ (-p)

theorem latticeInvPowSum_def (D : ℕ) (p : ℝ) :
    latticeInvPowSum D p =
      ∑' v : Site D, if v = 0 then (0 : ℝ) else (manhattanDist 0 v : ℝ) ^ (-p) := by rfl

/-- Convergence of $\sum_{v \in \mathbb{Z}^D \setminus \{0\}} \|v\|_1^{-p}$ for $p > D$. -/
theorem summable_manhattanDist_rpow {D : ℕ} {p : ℝ} (hp : (D : ℝ) < p) :
    Summable fun v : Site D ↦ if v = 0 then (0 : ℝ) else (manhattanDist 0 v : ℝ) ^ (-p) := by
  have hp0 : 0 ≤ p := (Nat.cast_nonneg D).trans hp.le
  refine Summable.of_nonneg_of_le (fun v ↦ by split_ifs <;> positivity) (fun v ↦ ?_)
    ((summable_one_add_manhattanDist_rpow hp).mul_left ((2 : ℝ) ^ p))
  by_cases hv : v = 0
  · simp only [hv, ↓reduceIte]; positivity
  · simp only [hv, ↓reduceIte]
    have hpos : 1 ≤ manhattanDist (0 : Site D) v :=
      (manhattanDist_pos_iff (0 : Site D) v).mpr (Ne.symm hv)
    have hle : 1 + (manhattanDist (0 : Site D) v : ℝ) ≤ 2 * (manhattanDist (0 : Site D) v : ℝ) := by
      have : (1 : ℝ) ≤ manhattanDist (0 : Site D) v := by exact_mod_cast hpos
      linarith
    have hdm : 0 < (manhattanDist (0 : Site D) v : ℝ) := by exact_mod_cast hpos
    have hrpow : (2 * (manhattanDist (0 : Site D) v : ℝ)) ^ (-p) ≤
        (1 + (manhattanDist (0 : Site D) v : ℝ)) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (neg_nonpos.mpr hp0)
    calc ((manhattanDist 0 v : ℝ)) ^ (-p)
        = (2 : ℝ) ^ p * ((2 : ℝ) ^ (-p) * (manhattanDist (0 : Site D) v : ℝ) ^ (-p)) := by
          rw [← mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
      _ = (2 : ℝ) ^ p * (2 * (manhattanDist (0 : Site D) v : ℝ)) ^ (-p) := by
          rw [Real.mul_rpow (by positivity) hdm.le]
      _ ≤ (2 : ℝ) ^ p * (1 + (manhattanDist (0 : Site D) v : ℝ)) ^ (-p) := by
          exact mul_le_mul_of_nonneg_left hrpow (by positivity)

theorem latticeInvPowSum_nonneg (D : ℕ) (p : ℝ) : 0 ≤ latticeInvPowSum D p := by
  rw [latticeInvPowSum_def]
  exact tsum_nonneg fun v ↦ by split_ifs <;> positivity

/-- Every finite-box site decay sum is uniformly bounded by the infinite-lattice sum:
`maxSiteDecaySum Λ α ≤ latticeOneAddInvPowSum D α` whenever `α > D`. -/
theorem maxSiteDecaySum_le_latticeOneAddInvPowSum {D : ℕ} (Λ : Finset (Site D)) {α : ℝ}
    (hα : (D : ℝ) < α) :
    maxSiteDecaySum Λ α ≤ latticeOneAddInvPowSum D α := by
  by_cases hΛ : Λ.Nonempty
  · rw [maxSiteDecaySum_def, dite_eq_left_of_eq_true (eq_true hΛ)]
    refine Finset.sup'_le hΛ _ fun i _ ↦ ?_
    rw [siteInteractionSum_def, latticeOneAddInvPowSum_def]
    let e : Site D ≃ Site D := Equiv.subRight i
    have hinj : Function.Injective fun j : Site D ↦ j - i := e.injective
    have heq : ∑ j ∈ Λ, (1 + (manhattanDist i j : ℝ)) ^ (-α) =
        ∑ v ∈ Λ.image (fun j ↦ j - i), (1 + (manhattanDist 0 v : ℝ)) ^ (-α) := by
      rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [manhattanDist_zero_sub]
    rw [heq]
    exact (summable_one_add_manhattanDist_rpow hα).sum_le_tsum _ fun _ _ ↦ by positivity
  · rw [maxSiteDecaySum_def, dite_eq_right_of_eq_false (eq_false hΛ)]
    exact (zero_le_one.trans (one_le_latticeOneAddInvPowSum hα))

end LatticeSummability

/-! ### Section 2: Coordinatewise Manhattan Paths and Boundary Area Bound -/

section BoundaryAreaSum

private def coordUnitStep {D : ℕ} (r : Fin D) (z : ℤ) : List (Site D) :=
  List.replicate z.natAbs (if 0 ≤ z then Pi.single r 1 else -Pi.single r 1)

private def manhattanStepList (D : ℕ) (v : Site D) : List (Site D) :=
  (List.ofFn fun r ↦ coordUnitStep r (v r)).flatten

private def pathPrefix {D : ℕ} (v : Site D) (m : ℕ) : Site D :=
  ((manhattanStepList D v).take m).sum

private lemma coordUnitStep_length {D : ℕ} (r : Fin D) (z : ℤ) :
    (coordUnitStep (D := D) r z).length = z.natAbs := by
  simp [coordUnitStep]

private lemma manhattanStepList_length {D : ℕ} (v : Site D) :
    (manhattanStepList D v).length = manhattanDist 0 v := by
  rw [manhattanStepList, List.length_flatten, List.map_ofFn, List.sum_ofFn, manhattanDist_def]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [coordUnitStep_length]

private lemma coordUnitStep_sum {D : ℕ} (r : Fin D) (z : ℤ) :
    (coordUnitStep (D := D) r z).sum = z • Pi.single r 1 := by
  rw [coordUnitStep, List.sum_replicate]
  split_ifs with hz
  · rw [← natCast_zsmul, Int.natAbs_of_nonneg hz]
  · have hz' : z ≤ 0 := le_of_not_ge hz
    rw [← natCast_zsmul, smul_neg, ← neg_smul, Int.ofNat_natAbs_of_nonpos hz', neg_neg]

private lemma manhattanStepList_sum {D : ℕ} (v : Site D) :
    (manhattanStepList D v).sum = v := by
  rw [manhattanStepList, List.sum_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, coordUnitStep_sum]
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

private lemma mem_manhattanStepList_exists {D : ℕ} {v e : Site D}
    (he : e ∈ manhattanStepList D v) :
    ∃ r : Fin D, (v r).natAbs ≠ 0 ∧
      e = if 0 ≤ v r then Pi.single r 1 else -Pi.single r 1 := by
  rw [manhattanStepList, List.mem_flatten] at he
  obtain ⟨l, hl, hel⟩ := he
  rw [List.mem_ofFn] at hl
  obtain ⟨r, rfl⟩ := hl
  rw [coordUnitStep, List.mem_replicate] at hel
  exact ⟨r, hel.1, hel.2⟩

private lemma mem_manhattanStepList_dist {D : ℕ} {v e : Site D}
    (he : e ∈ manhattanStepList D v) : manhattanDist 0 e = 1 := by
  obtain ⟨r, _, rfl⟩ := mem_manhattanStepList_exists he
  have he_single : (∑ x : Fin D, (0 - if x = r then (1 : ℤ) else 0).natAbs) = 1 := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hbr
      simp [hbr]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  split_ifs <;> simpa [manhattanDist_def, Pi.single_apply] using he_single

private lemma mem_manhattanStepList_coord_nonneg {D : ℕ} {v e : Site D} {k : Fin D}
    (he : e ∈ manhattanStepList D v) (hv : 0 ≤ v k) : 0 ≤ e k := by
  obtain ⟨r, _, rfl⟩ := mem_manhattanStepList_exists he
  by_cases hrk : r = k
  · subst hrk
    simp [hv]
  · split_ifs <;> simp [Ne.symm hrk]

private lemma mem_manhattanStepList_coord_nonpos {D : ℕ} {v e : Site D} {k : Fin D}
    (he : e ∈ manhattanStepList D v) (hv : v k ≤ 0) : e k ≤ 0 := by
  obtain ⟨r, hne, rfl⟩ := mem_manhattanStepList_exists he
  by_cases hrk : r = k
  · subst hrk
    have hneg : ¬ 0 ≤ v r := fun h0 ↦ hne (by rw [le_antisymm hv h0]; simp)
    simp [hneg]
  · split_ifs <;> simp [Ne.symm hrk]

private lemma list_sum_coord_nonneg {D : ℕ} {k : Fin D} (l : List (Site D))
    (hnn : ∀ e ∈ l, (0 : ℤ) ≤ e k) : 0 ≤ (l.sum) k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, Pi.add_apply]
    have ha := hnn a List.mem_cons_self
    have ht := ih fun e he ↦ hnn e (List.mem_cons_of_mem a he)
    omega

private lemma list_sum_coord_nonpos {D : ℕ} {k : Fin D} (l : List (Site D))
    (hnp : ∀ e ∈ l, e k ≤ (0 : ℤ)) : (l.sum) k ≤ 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, Pi.add_apply]
    have ha := hnp a List.mem_cons_self
    have ht := ih fun e he ↦ hnp e (List.mem_cons_of_mem a he)
    omega

private lemma pathPrefix_mem_box {D : ℕ} {lo hi i v : Site D}
    (hiBox : i ∈ latticeBox lo hi) (hivBox : i + v ∈ latticeBox lo hi) (m : ℕ) :
    i + pathPrefix v m ∈ latticeBox lo hi := by
  rw [mem_latticeBox] at hiBox hivBox ⊢
  intro k
  have hsum : ((manhattanStepList D v).take m).sum =
      (manhattanStepList D v).sum - ((manhattanStepList D v).drop m).sum := by
    have h := congrArg List.sum (List.take_append_drop m (manhattanStepList D v))
    rw [List.sum_append] at h
    exact eq_sub_of_add_eq h
  change lo k ≤ i k + ((manhattanStepList D v).take m).sum k ∧
    i k + ((manhattanStepList D v).take m).sum k ≤ hi k
  have hdrop_mem : ∀ e ∈ (manhattanStepList D v).drop m, e ∈ manhattanStepList D v :=
    fun _ he ↦ List.mem_of_mem_drop he
  have htake_mem : ∀ e ∈ (manhattanStepList D v).take m, e ∈ manhattanStepList D v :=
    fun _ he ↦ List.mem_of_mem_take he
  have hi_k := hiBox k
  have hiv_k : lo k ≤ i k + v k ∧ i k + v k ≤ hi k := hivBox k
  by_cases hv : 0 ≤ v k
  · have h0 : 0 ≤ ((manhattanStepList D v).take m).sum k :=
      list_sum_coord_nonneg _ fun e he ↦ mem_manhattanStepList_coord_nonneg (htake_mem e he) hv
    have hdrop0 : 0 ≤ ((manhattanStepList D v).drop m).sum k :=
      list_sum_coord_nonneg _ fun e he ↦ mem_manhattanStepList_coord_nonneg (hdrop_mem e he) hv
    have hle : ((manhattanStepList D v).take m).sum k ≤ v k := by
      have h := congrArg (fun x : Site D ↦ x k) hsum
      rw [manhattanStepList_sum, Pi.sub_apply] at h
      omega
    omega
  · have hv' : v k ≤ 0 := le_of_not_ge hv
    have h0 : ((manhattanStepList D v).take m).sum k ≤ 0 :=
      list_sum_coord_nonpos _ fun e he ↦ mem_manhattanStepList_coord_nonpos (htake_mem e he) hv'
    have hdrop0 : ((manhattanStepList D v).drop m).sum k ≤ 0 :=
      list_sum_coord_nonpos _ fun e he ↦ mem_manhattanStepList_coord_nonpos (hdrop_mem e he) hv'
    have hle : v k ≤ ((manhattanStepList D v).take m).sum k := by
      have h := congrArg (fun x : Site D ↦ x k) hsum
      rw [manhattanStepList_sum, Pi.sub_apply] at h
      omega
    omega

private lemma manhattanDist_add_left {D : ℕ} (a b : Site D) :
    manhattanDist a (a + b) = manhattanDist 0 b := by
  rw [manhattanDist_def, manhattanDist_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Pi.add_apply, Pi.zero_apply, zero_sub]
    rw [sub_add_cancel_left]

private lemma pathPrefix_step_dist {D : ℕ} {v : Site D} {m : ℕ}
    (hm : m < manhattanDist 0 v) :
    ∀ i : Site D, manhattanDist (i + pathPrefix v m) (i + pathPrefix v (m + 1)) = 1 := by
  intro i
  have hm_len : m < (manhattanStepList D v).length := hm.trans_eq (manhattanStepList_length v).symm
  have htake : (manhattanStepList D v).take (m + 1) =
      (manhattanStepList D v).take m ++ [(manhattanStepList D v)[m]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hm_len, Option.toList_some]
  have hstep : pathPrefix v (m + 1) = pathPrefix v m + (manhattanStepList D v)[m] := by
    rw [pathPrefix, htake, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    rfl
  rw [hstep, ← add_assoc, manhattanDist_add_left]
  exact mem_manhattanStepList_dist (List.getElem_mem hm_len)

private lemma exists_boundary_step {D : ℕ} {lo hi : Site D} {A B : Finset (Site D)}
    (hAB : Disjoint A B) (hUnion : A ∪ B = latticeBox lo hi)
    {i v : Site D} (hiA : i ∈ A) (hivB : i + v ∈ B) :
    ∃ m < manhattanDist 0 v, i + pathPrefix v m ∈ boundary (latticeBox lo hi) A := by
  have hiBox : i ∈ latticeBox lo hi := hUnion ▸ Finset.mem_union_left B hiA
  have hivBox : i + v ∈ latticeBox lo hi := hUnion ▸ Finset.mem_union_right A hivB
  let P : ℕ → Prop := fun m ↦ i + pathPrefix v m ∈ A
  have hP0 : P 0 := by simp [P, pathPrefix, hiA]
  have hPL : ¬ P (manhattanDist 0 v) := by
    have hL : pathPrefix v (manhattanDist 0 v) = v := by
      simp [pathPrefix, ← manhattanStepList_length, manhattanStepList_sum]
    simpa [P, hL] using Finset.disjoint_right.mp hAB hivB
  have hEx : ∀ n : ℕ, ¬ P n → ∃ m ≤ n, P m ∧ ¬ P (m + 1) := by
    intro n hn
    induction n with
    | zero => exact absurd hP0 hn
    | succ k ih =>
      by_cases hk : P k
      · exact ⟨k, Nat.le_succ k, hk, hn⟩
      · obtain ⟨m, hm, hPm, hPm1⟩ := ih hk
        exact ⟨m, hm.trans (Nat.le_succ k), hPm, hPm1⟩
  obtain ⟨m, hmle, hPm, hPm1⟩ := hEx (manhattanDist 0 v) hPL
  have hmlt : m < manhattanDist 0 v := by
    rcases eq_or_lt_of_le hmle with heq | hlt
    · exact absurd (heq ▸ hPm) hPL
    · exact hlt
  refine ⟨m, hmlt, mem_boundary.mpr ⟨hPm, i + pathPrefix v (m + 1), ?_, ?_⟩⟩
  · exact Finset.mem_sdiff.mpr ⟨pathPrefix_mem_box hiBox hivBox (m + 1), hPm1⟩
  · exact pathPrefix_step_dist hmlt i

private lemma card_shift_boundary_le {D : ℕ} {lo hi : Site D} {A B : Finset (Site D)}
    (hAB : Disjoint A B) (hUnion : A ∪ B = latticeBox lo hi) (v : Site D) :
    (A.filter fun i ↦ i + v ∈ B).card ≤
      manhattanDist 0 v * (boundary (latticeBox lo hi) A).card := by
  classical
  let S := A.filter fun i ↦ i + v ∈ B
  let f : Site D → ℕ × Site D := fun i ↦
    if h : i ∈ S then
      let hm := exists_boundary_step hAB hUnion (Finset.mem_filter.mp h).1
        (Finset.mem_filter.mp h).2
      (Classical.choose hm, i + pathPrefix v (Classical.choose hm))
    else (0, 0)
  have hf_mem : ∀ i ∈ S, f i ∈ (Finset.range (manhattanDist 0 v)) ×ˢ
      boundary (latticeBox lo hi) A := by
    intro i hi
    have hm := exists_boundary_step hAB hUnion (Finset.mem_filter.mp hi).1
      (Finset.mem_filter.mp hi).2
    have hspec := Classical.choose_spec hm
    simp only [f, dite_eq_left_of_eq_true (eq_true hi), Finset.mem_product, Finset.mem_range]
    exact ⟨hspec.1, hspec.2⟩
  have hf_inj : Set.InjOn f (S : Set (Site D)) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hi₁' : i₁ ∈ S := hi₁
    have hi₂' : i₂ ∈ S := hi₂
    simp only [f, dite_eq_left_of_eq_true (eq_true hi₁'),
      dite_eq_left_of_eq_true (eq_true hi₂'), Prod.mk.injEq] at heq
    obtain ⟨hm_eq, hpt_eq⟩ := heq
    rw [hm_eq] at hpt_eq
    exact add_right_cancel hpt_eq
  calc S.card
      ≤ ((Finset.range (manhattanDist 0 v)) ×ˢ boundary (latticeBox lo hi) A).card :=
        Finset.card_le_card_of_injOn f hf_mem hf_inj
    _ = manhattanDist 0 v * (boundary (latticeBox lo hi) A).card := by
        simp [Finset.card_product]

/-- **Boundary geometric sum bound**: for any finite rectangular $D$-dimensional lattice box `Λ`,
any bipartition `A ⊔ B = Λ`, and any exponent $\alpha > (D + 1) / 2$,
$$
\sum_{i \in A} \sum_{j \in B} d_{i,j}^{-2\alpha} \le C(\alpha, D)\, |\partial A|,
$$
with explicit constant
$C(\alpha, D) = \sum_{v \in \mathbb{Z}^D \setminus \{0\}} \|v\|_1^{-(2\alpha - 1)}$.
-/
theorem sum_boundary_inv_pow_le {D : ℕ} {Λ A B : Finset (Site D)}
    (hBox : IsLatticeBox Λ) (hAB : Disjoint A B) (hUnion : A ∪ B = Λ)
    {α : ℝ} (hα : ((D : ℝ) + 1) / 2 < α) :
    ∑ i ∈ A, ∑ j ∈ B, (manhattanDist i j : ℝ) ^ (-2 * α) ≤
      latticeInvPowSum D (2 * α - 1) * ((boundary Λ A).card : ℝ) := by
  rw [isLatticeBox_def] at hBox
  obtain ⟨lo, hi, rfl⟩ := hBox
  have hp : (D : ℝ) < 2 * α - 1 := by linarith
  have hs : Summable fun v : Site D ↦
      if v = 0 then (0 : ℝ) else (manhattanDist 0 v : ℝ) ^ (-(2 * α - 1)) :=
    summable_manhattanDist_rpow hp
  let V : Finset (Site D) := (A ×ˢ B).image fun p ↦ p.2 - p.1
  have hsum_eq :
      ∑ i ∈ A, ∑ j ∈ B, (manhattanDist i j : ℝ) ^ (-2 * α) =
        ∑ v ∈ V, ((A.filter fun i ↦ i + v ∈ B).card : ℝ) *
          (manhattanDist 0 v : ℝ) ^ (-2 * α) := by
    rw [← Finset.sum_product']
    have hfiber :
        ∑ x ∈ A ×ˢ B, (manhattanDist x.1 x.2 : ℝ) ^ (-2 * α) =
          ∑ v ∈ V, ∑ x ∈ (A ×ˢ B).filter (fun p ↦ p.2 - p.1 = v),
            (manhattanDist x.1 x.2 : ℝ) ^ (-2 * α) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hp ↦ Finset.mem_image_of_mem _ hp) _).symm
    rw [hfiber]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcard : ((A ×ˢ B).filter (fun p ↦ p.2 - p.1 = v)).card =
        (A.filter fun i ↦ i + v ∈ B).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
        refine ⟨hp.1.1, ?_⟩
        have hj : i + v = j := by rw [← hp.2]; abel
        simpa [hj] using hp.1.2
      · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ (hi_eq : i₁ = i₂)
        simp only [Finset.mem_filter] at hp₁ hp₂
        ext k
        · exact congrFun hi_eq k
        · have hj₁ : j₁ = v + i₁ := sub_eq_iff_eq_add.mp hp₁.2
          have hj₂ : j₂ = v + i₂ := sub_eq_iff_eq_add.mp hp₂.2
          rw [hj₁, hj₂, hi_eq]
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_product] at hi ⊢
        refine ⟨(i, i + v), ⟨⟨hi.1, hi.2⟩, ?_⟩, rfl⟩
        exact add_sub_cancel_left i v
    have hconst : ∀ x ∈ (A ×ˢ B).filter (fun p ↦ p.2 - p.1 = v),
        (manhattanDist x.1 x.2 : ℝ) ^ (-2 * α) = (manhattanDist 0 v : ℝ) ^ (-2 * α) := by
      intro ⟨i, j⟩ hp
      have hsub : j - i = v := (Finset.mem_filter.mp hp).2
      rw [← hsub, manhattanDist_zero_sub]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hsum_eq]
  have hV_term : ∀ v ∈ V,
      ((A.filter fun i ↦ i + v ∈ B).card : ℝ) * (manhattanDist 0 v : ℝ) ^ (-2 * α) ≤
        ((boundary (latticeBox lo hi) A).card : ℝ) *
          (if v = 0 then (0 : ℝ) else (manhattanDist 0 v : ℝ) ^ (-(2 * α - 1))) := by
    intro v hv
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hiA, hjB⟩ := Finset.mem_product.mp hij
    have hvne : j - i ≠ 0 := fun h0 ↦ by
      have heq : i = j := (sub_eq_zero.mp h0).symm
      exact Finset.disjoint_left.mp hAB hiA (heq ▸ hjB)
    simp only [hvne, ↓reduceIte]
    have hdpos : (0 : ℝ) < manhattanDist 0 (j - i) := by
      exact_mod_cast (manhattanDist_pos_iff (0 : Site D) (j - i)).mpr (Ne.symm hvne)
    have hcard : ((A.filter fun x ↦ x + (j - i) ∈ B).card : ℝ) ≤
        (manhattanDist 0 (j - i) : ℝ) * ((boundary (latticeBox lo hi) A).card : ℝ) := by
      exact_mod_cast card_shift_boundary_le hAB hUnion (j - i)
    calc ((A.filter fun x ↦ x + (j - i) ∈ B).card : ℝ) *
            (manhattanDist 0 (j - i) : ℝ) ^ (-2 * α)
        ≤ ((manhattanDist 0 (j - i) : ℝ) * ((boundary (latticeBox lo hi) A).card : ℝ)) *
            (manhattanDist 0 (j - i) : ℝ) ^ (-2 * α) := by
          gcongr
      _ = ((boundary (latticeBox lo hi) A).card : ℝ) *
            ((manhattanDist 0 (j - i) : ℝ) ^ (1 : ℝ) *
              (manhattanDist 0 (j - i) : ℝ) ^ (-2 * α)) := by
          rw [Real.rpow_one]; ring
      _ = ((boundary (latticeBox lo hi) A).card : ℝ) *
            (manhattanDist 0 (j - i) : ℝ) ^ (-(2 * α - 1)) := by
          rw [← Real.rpow_add hdpos]
          congr 2
          ring
  calc ∑ v ∈ V, ((A.filter fun i ↦ i + v ∈ B).card : ℝ) * (manhattanDist 0 v : ℝ) ^ (-2 * α)
      ≤ ∑ v ∈ V, ((boundary (latticeBox lo hi) A).card : ℝ) *
          (if v = 0 then (0 : ℝ) else (manhattanDist 0 v : ℝ) ^ (-(2 * α - 1))) :=
        Finset.sum_le_sum hV_term
    _ = ((boundary (latticeBox lo hi) A).card : ℝ) *
          ∑ v ∈ V, (if v = 0 then (0 : ℝ) else (manhattanDist 0 v : ℝ) ^ (-(2 * α - 1))) := by
        rw [Finset.mul_sum]
    _ ≤ ((boundary (latticeBox lo hi) A).card : ℝ) * latticeInvPowSum D (2 * α - 1) := by
        gcongr
        rw [latticeInvPowSum_def]
        exact hs.sum_le_tsum V fun _ _ ↦ by split_ifs <;> positivity
    _ = latticeInvPowSum D (2 * α - 1) * ((boundary (latticeBox lo hi) A).card : ℝ) := by
        ring

end BoundaryAreaSum

end Papers.arxiv_2404_04172

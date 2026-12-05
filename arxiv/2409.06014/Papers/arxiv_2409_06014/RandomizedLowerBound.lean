module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Zhiyi Huang, "Robust Max
   Selection", arXiv:2409.06014, https://arxiv.org/abs/2409.06014. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06014.Defs
public import Papers.arxiv_2409_06014.SetSize

import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Max Selection: Randomized Lower Bound (Section 4.1)

This module formalizes Section 4.1 ("Randomized Algorithm — Lower bound") of Trung Dang and
Zhiyi Huang, *"Robust Max Selection"* (`arXiv:2409.06014`).

## Main definitions

* `permuteGraph`, `permuteInstance`: relabeling a comparison graph or valid instance by a
  permutation `π : Equiv.Perm (Fin n)`.
* `hardInstance n k hkn π`, `criticalSet n k π`: the uniformly randomly permuted hard cyclic
  instance and its set `C` of `2 * k + 1` critical elements.
* `seenVerts t G`: the set `T` of elements participating in at least one comparison query made
  by deterministic decision tree `t` on `G`.
* `DetAlg.truncate`: truncation of a decision tree to its first `i` queries (for the martingale
  filtration `{Y_i}`).

## Main results

* `prob_max_mem_eq_expect_inter_critical`: by cyclic automorphism symmetry on `C`, the
  average probability that `t` outputs the uncorrupted maximum equals `𝔼[|S ∩ C|] / (2k + 1)`.
* `expect_inter_critical_le` (**Lemma 8**, `lem:tech-lem-1-randomized`, `main.tex:344-346`):
  `𝔼[|S ∩ C|] ≤ 𝔼[|C ∩ T|] / 2 + (2k + 1) / 2`.
* `expect_unseen_density_eq` and `expect_critical_inter_seen_le` (**Lemma 9**,
  `lem:tech-lem-2-randomized`, `main.tex:364-366`): exact martingale invariance
  `𝔼[|C \ T| / (n - |T|)] = (2k + 1) / n` and `𝔼[|C ∩ T|] ≤ (2k + 1) / 2`.
* `randomized_query_lower_bound` (**Theorem 7**, `thm:randomized-lb`, `main.tex:332-334`):
  assuming `4 * (2 * k + 1) ≤ n`, no randomized algorithm using at most `n / 4` queries can
  output a set of `2 * k + 1` elements containing the uncorrupted maximum with probability
  strictly greater than `3 / 4` on every valid instance (using Yao's minimax principle from
  `Cslib.RandomizedCost.Solves.exists_distributionalError_le`).
-/

public section

namespace Papers.arxiv_2409_06014

open Cslib Cslib.Probability

/-! ### Permuted Hard Instance and Critical Set -/

/-- Relabel comparison graph `G` by permutation `π`: `u` is larger than `v` in
`permuteGraph G π` iff `π u` is larger than `π v` in `G`. -/
def permuteGraph {n : ℕ} (G : CompGraph n) (π : Equiv.Perm (Fin n)) : CompGraph n :=
  fun p ↦ decide (G.gt (π p.snd) (π p.fst))

theorem permuteGraph_gt_iff {n : ℕ} (G : CompGraph n) (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    (permuteGraph G π).gt u v ↔ G.gt (π u) (π v) := by
  by_cases hlt : u < v
  · rw [CompGraph.gt_of_lt_iff _ hlt]
    simp only [permuteGraph, decide_eq_false_iff_not]
    exact G.not_gt_iff_gt_of_ne (fun h ↦ ne_of_gt hlt (π.injective h))
  · by_cases hgt : v < u
    · rw [CompGraph.gt_of_gt_iff _ hgt]
      simp [permuteGraph]
    · have heq : u = v := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst heq
      simp [CompGraph.gt_irrefl]

theorem permuteGraph_trans {n : ℕ} (G : CompGraph n) (σ π : Equiv.Perm (Fin n)) :
    permuteGraph (permuteGraph G π) σ = permuteGraph G (σ.trans π) := by
  refine CompGraph.ext_gt fun u v ↦ ?_
  simp [permuteGraph_gt_iff, Equiv.trans_apply]

/-- Relabel a valid `Instance n k` by permutation `π`. -/
def permuteInstance {n k : ℕ} (I : Instance n k) (π : Equiv.Perm (Fin n)) : Instance n k where
  graph := permuteGraph I.graph π
  corrupted := I.corrupted.map π.symm.toEmbedding
  card_corrupted := by rw [Finset.card_map, I.card_corrupted]
  uncorrupted_trans := by
    intro u hu v hv w hw huv hvw
    have hmem : ∀ x, x ∉ I.corrupted.map π.symm.toEmbedding → π x ∉ I.corrupted := by
      intro x hx hcor
      apply hx
      exact Finset.mem_map.mpr ⟨π x, hcor, π.symm_apply_apply x⟩
    rw [permuteGraph_gt_iff] at huv hvw ⊢
    exact I.uncorrupted_trans (π u) (hmem u hu) (π v) (hmem v hv) (π w) (hmem w hw) huv hvw

theorem permuteInstance_max {n k : ℕ} (I : Instance n k) (hkn : k < n)
    (π : Equiv.Perm (Fin n)) :
    (permuteInstance I π).max hkn = π.symm (I.max hkn) := by
  symm
  refine Instance.eq_max_of_gt_uncorrupted _ hkn ?_ ?_
  · intro hmem
    obtain ⟨c, hc, heq⟩ := Finset.mem_map.mp hmem
    have hceq : c = I.max hkn := π.symm.injective heq
    exact I.max_not_mem_corrupted hkn (hceq ▸ hc)
  · intro u hu hne
    rw [permuteInstance, permuteGraph_gt_iff, π.apply_symm_apply]
    have hu' : π u ∉ I.corrupted := by
      intro hcor
      exact hu (Finset.mem_map.mpr ⟨π u, hcor, π.symm_apply_apply u⟩)
    have hne' : π u ≠ I.max hkn := fun h ↦ hne (by rw [← h, π.symm_apply_apply])
    exact I.max_gt_uncorrupted hkn hu' hne'

/-- The hard instance obtained by applying permutation `π` to the canonical cyclic instance
(`main.tex:338`). -/
def hardInstance (n k : ℕ) (hkn : k < n) (π : Equiv.Perm (Fin n)) : Instance n k :=
  permuteInstance (cyclicHardInstance n k hkn ⟨0, by omega⟩ (by dsimp; omega)) π

theorem hardInstance_graph {n k : ℕ} (hkn : k < n) (π : Equiv.Perm (Fin n)) :
    (hardInstance n k hkn π).graph = permuteGraph (cyclicHardGraph n k) π := by
  simp [hardInstance, permuteInstance, cyclicHardInstance_graph]

/-- The set `C(π)` of `2 * k + 1` critical elements under permutation `π`. -/
def criticalSet (n k : ℕ) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun u : Fin n ↦ (π u).val < 2 * k + 1

theorem mem_criticalSet_iff {n k : ℕ} {π : Equiv.Perm (Fin n)} {u : Fin n} :
    u ∈ criticalSet n k π ↔ (π u).val < 2 * k + 1 := by
  simp [criticalSet]

theorem card_criticalSet {n k : ℕ} (hkn : 2 * k + 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    (criticalSet n k π).card = 2 * k + 1 := by
  rw [← Finset.card_range (2 * k + 1)]
  refine Finset.card_bij (fun u _ ↦ (π u).val) ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_range.mpr (mem_criticalSet_iff.mp hu)
  · intro u₁ _ u₂ _ h
    exact π.injective (Fin.ext h)
  · intro j hj
    have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hkn
    refine ⟨π.symm ⟨j, hjn⟩, mem_criticalSet_iff.mpr ?_, ?_⟩
    · simp [Finset.mem_range.mp hj]
    · simp

/-! ### Automorphism Symmetry on the Critical Cycle -/

/-- Cyclic rotation by `r` on the top `2 * k + 1` elements, fixing all other elements. -/
private def rotPerm (n k : ℕ) (hkn : 2 * k + 1 ≤ n) (r : Fin (2 * k + 1)) :
    Equiv.Perm (Fin n) where
  toFun x :=
    if hx : x.val < 2 * k + 1 then
      ⟨(x.val + r.val) % (2 * k + 1), lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩
    else x
  invFun x :=
    if hx : x.val < 2 * k + 1 then
      ⟨(x.val + (2 * k + 1) - r.val) % (2 * k + 1),
        lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hkn⟩
    else x
  left_inv x := by
    by_cases hx : x.val < 2 * k + 1
    · have hmod : (x.val + r.val) % (2 * k + 1) < 2 * k + 1 := Nat.mod_lt _ (by omega)
      simp only [hx, ↓reduceDIte, hmod]
      refine Fin.ext ?_
      dsimp only
      have h1 : (x.val + r.val) % (2 * k + 1) + ((2 * k + 1) - r.val) =
          (x.val + r.val) % (2 * k + 1) + (2 * k + 1) - r.val := by omega
      rw [← h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : x.val + r.val + ((2 * k + 1) - r.val) = x.val + (2 * k + 1) := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · simp [hx]
  right_inv x := by
    by_cases hx : x.val < 2 * k + 1
    · have hmod : (x.val + (2 * k + 1) - r.val) % (2 * k + 1) < 2 * k + 1 :=
        Nat.mod_lt _ (by omega)
      simp only [hx, ↓reduceDIte, hmod]
      refine Fin.ext ?_
      dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : x.val + (2 * k + 1) - r.val + r.val = x.val + (2 * k + 1) := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · simp [hx]

private theorem cyclicHardGraph_gt_top_iff {n k : ℕ} (hkn : 2 * k + 1 ≤ n)
    {u v : Fin n} (hu : u.val < 2 * k + 1) (hv : v.val < 2 * k + 1) :
    (cyclicHardGraph n k).gt u v ↔
      1 ≤ (v.val + (2 * k + 1) - u.val) % (2 * k + 1) ∧
      (v.val + (2 * k + 1) - u.val) % (2 * k + 1) ≤ k := by
  set m := 2 * k + 1
  have hmin : min n (2 * k + 1) = m := min_eq_right hkn
  by_cases hlt : u < v
  · rw [CompGraph.gt_of_lt_iff _ hlt,
      cyclicHardGraph_apply_top ⟨u, v, hlt⟩ (by rw [hmin]; exact hv), hmin]
    simp only [decide_eq_false_iff_not, not_lt]
    have hmod : (v.val + m - u.val) % m = v.val - u.val := by
      have h1 : v.val + m - u.val = (v.val - u.val) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have huv : u.val < v.val := hlt
    omega
  · by_cases hgt : v < u
    · rw [CompGraph.gt_of_gt_iff _ hgt,
        cyclicHardGraph_apply_top ⟨v, u, hgt⟩ (by rw [hmin]; exact hu), hmin]
      simp only [decide_eq_true_eq]
      have hmod : (v.val + m - u.val) % m = m - (u.val - v.val) := by
        have h1 : v.val + m - u.val = m - (u.val - v.val) := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have hvu : v.val < u.val := hgt
      omega
    · have heq : u = v := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      subst heq
      simp [CompGraph.gt_irrefl]

private theorem mod_sub_add_cancel {m u v r : ℕ} (hm : 0 < m) (hu : u < m) :
    ((v + r) % m + m - (u + r) % m) % m = (v + m - u) % m := by
  set a := (u + r) % m
  set b := (v + r) % m
  have ha : a < m := Nat.mod_lt _ hm
  have hb : b < m := Nat.mod_lt _ hm
  have h1 : (a + (b + m - a)) % m = b := by
    have : a + (b + m - a) = b + m := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  have h2 : (a + (v + m - u)) % m = b := by
    have ha_eq : a % m = (u + r) % m := Nat.mod_eq_of_lt ha
    rw [Nat.add_mod, ha_eq, ← Nat.add_mod]
    have : u + r + (v + m - u) = (v + r) + m := by omega
    rw [this, Nat.add_mod_right]
  have h3 : (a + (b + m - a) % m) % m = (a + (v + m - u) % m) % m := by
    calc (a + (b + m - a) % m) % m
        = (a % m + (b + m - a) % m % m) % m := Nat.add_mod _ _ _
      _ = (a % m + (b + m - a) % m) % m := by rw [Nat.mod_mod (b + m - a) m]
      _ = (a + (b + m - a)) % m := (Nat.add_mod _ _ _).symm
      _ = (a + (v + m - u)) % m := by rw [h1, h2]
      _ = (a % m + (v + m - u) % m) % m := Nat.add_mod _ _ _
      _ = (a % m + (v + m - u) % m % m) % m := by rw [Nat.mod_mod (v + m - u) m]
      _ = (a + (v + m - u) % m) % m := (Nat.add_mod _ _ _).symm
  set x := (b + m - a) % m
  set y := (v + m - u) % m
  have hx : x < m := Nat.mod_lt _ hm
  have hy : y < m := Nat.mod_lt _ hm
  have hmod_ge : ∀ z < m, ¬ a + z < m → (a + z) % m = a + z - m := by
    intro z hz hge
    have hsub : a + z = (a + z - m) + m := by omega
    conv_lhs => rw [hsub]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  by_cases hax : a + x < m <;> by_cases hay : a + y < m
  · rw [Nat.mod_eq_of_lt hax, Nat.mod_eq_of_lt hay] at h3; omega
  · rw [Nat.mod_eq_of_lt hax, hmod_ge y hy hay] at h3; omega
  · rw [hmod_ge x hx hax, Nat.mod_eq_of_lt hay] at h3; omega
  · rw [hmod_ge x hx hax, hmod_ge y hy hay] at h3; omega

private theorem permuteGraph_cyclicHardGraph_rotPerm {n k : ℕ} (hkn : 2 * k + 1 ≤ n)
    (r : Fin (2 * k + 1)) :
    permuteGraph (cyclicHardGraph n k) (rotPerm n k hkn r) = cyclicHardGraph n k := by
  have hmin : min n (2 * k + 1) = 2 * k + 1 := min_eq_right hkn
  refine CompGraph.ext_gt fun u v ↦ ?_
  rw [permuteGraph_gt_iff]
  by_cases hum : u.val < 2 * k + 1 <;> by_cases hvm : v.val < 2 * k + 1
  · have hur : (rotPerm n k hkn r u).val < 2 * k + 1 := by
      simp only [rotPerm, Equiv.coe_fn_mk, hum, ↓reduceDIte]
      exact Nat.mod_lt _ (by omega)
    have hvr : (rotPerm n k hkn r v).val < 2 * k + 1 := by
      simp only [rotPerm, Equiv.coe_fn_mk, hvm, ↓reduceDIte]
      exact Nat.mod_lt _ (by omega)
    rw [cyclicHardGraph_gt_top_iff hkn hur hvr, cyclicHardGraph_gt_top_iff hkn hum hvm]
    have hdiff : ((rotPerm n k hkn r v).val + (2 * k + 1) - (rotPerm n k hkn r u).val) %
          (2 * k + 1) =
        (v.val + (2 * k + 1) - u.val) % (2 * k + 1) := by
      simp only [rotPerm, Equiv.coe_fn_mk, hum, hvm, ↓reduceDIte]
      exact mod_sub_add_cancel (by omega) hum
    rw [hdiff]
  · have hur : (rotPerm n k hkn r u).val < 2 * k + 1 := by
      simp only [rotPerm, Equiv.coe_fn_mk, hum, ↓reduceDIte]
      exact Nat.mod_lt _ (by omega)
    have hvr : rotPerm n k hkn r v = v := by
      simp only [rotPerm, Equiv.coe_fn_mk, hvm, ↓reduceDIte]
    rw [hvr]
    have hlt1 : rotPerm n k hkn r u < v := by change (rotPerm n k hkn r u).val < v.val; omega
    have hlt2 : u < v := by change u.val < v.val; omega
    rw [CompGraph.gt_of_lt_iff _ hlt1, CompGraph.gt_of_lt_iff _ hlt2,
      cyclicHardGraph_apply_bot ⟨rotPerm n k hkn r u, v, hlt1⟩ (by dsimp; rw [hmin]; omega),
      cyclicHardGraph_apply_bot ⟨u, v, hlt2⟩ (by dsimp; rw [hmin]; omega)]
  · have hur : rotPerm n k hkn r u = u := by
      simp only [rotPerm, Equiv.coe_fn_mk, hum, ↓reduceDIte]
    have hvr : (rotPerm n k hkn r v).val < 2 * k + 1 := by
      simp only [rotPerm, Equiv.coe_fn_mk, hvm, ↓reduceDIte]
      exact Nat.mod_lt _ (by omega)
    rw [hur]
    have hgt1 : rotPerm n k hkn r v < u := by change (rotPerm n k hkn r v).val < u.val; omega
    have hgt2 : v < u := by change v.val < u.val; omega
    rw [CompGraph.gt_of_gt_iff _ hgt1, CompGraph.gt_of_gt_iff _ hgt2,
      cyclicHardGraph_apply_bot ⟨rotPerm n k hkn r v, u, hgt1⟩ (by dsimp; rw [hmin]; omega),
      cyclicHardGraph_apply_bot ⟨v, u, hgt2⟩ (by dsimp; rw [hmin]; omega)]
  · have hur : rotPerm n k hkn r u = u := by
      simp only [rotPerm, Equiv.coe_fn_mk, hum, ↓reduceDIte]
    have hvr : rotPerm n k hkn r v = v := by
      simp only [rotPerm, Equiv.coe_fn_mk, hvm, ↓reduceDIte]
    rw [hur, hvr]

/-- Averaged over uniformly random permutations `π`, the probability that a deterministic
decision tree `t` includes the uncorrupted maximum equals `𝔼[|t.eval G_π ∩ C(π)|] / (2k + 1)`
(`main.tex:340`). -/
theorem sum_max_mem_eq_sum_inter_critical {n k : ℕ} (hkn : 2 * k + 1 ≤ n) (t : DetAlg n) :
    ((2 * k + 1 : ℕ) : ℝ) *
      ∑ π : Equiv.Perm (Fin n),
        (if (hardInstance n k (by omega) π).max (by omega) ∈
            t.eval (hardInstance n k (by omega) π).graph then (1 : ℝ) else 0) =
      ∑ π : Equiv.Perm (Fin n),
        ((t.eval (hardInstance n k (by omega) π).graph ∩ criticalSet n k π).card : ℝ) := by
  have hmax : ∀ π : Equiv.Perm (Fin n),
      (hardInstance n k (by omega) π).max (by omega) = π.symm ⟨0, by omega⟩ := by
    intro π
    rw [hardInstance, permuteInstance_max, cyclicHardInstance_max]
  have hgraph : ∀ π : Equiv.Perm (Fin n),
      (hardInstance n k (by omega) π).graph = permuteGraph (cyclicHardGraph n k) π :=
    fun π ↦ hardInstance_graph (by omega) π
  -- For each rotation r : Fin (2k + 1), reindex π ↦ π.trans (rotPerm r).
  have hrot : ∀ r : Fin (2 * k + 1),
      ∑ π : Equiv.Perm (Fin n),
        (if π.symm ⟨0, by omega⟩ ∈ t.eval (permuteGraph (cyclicHardGraph n k) π)
          then (1 : ℝ) else 0) =
      ∑ π : Equiv.Perm (Fin n),
        (if π.symm ((rotPerm n k hkn r).symm ⟨0, by omega⟩) ∈
            t.eval (permuteGraph (cyclicHardGraph n k) π)
          then (1 : ℝ) else 0) := by
    intro r
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      Equiv.mulLeft (rotPerm n k hkn r)
    have hcomp := Equiv.sum_comp e (fun π ↦
      if π.symm ⟨0, by omega⟩ ∈ t.eval (permuteGraph (cyclicHardGraph n k) π)
        then (1 : ℝ) else 0)
    rw [← hcomp]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    have he_eq : e π = π.trans (rotPerm n k hkn r) := by
      ext x
      simp [e, Equiv.Perm.mul_apply, Equiv.trans_apply]
    have hg : permuteGraph (cyclicHardGraph n k) (e π) =
        permuteGraph (cyclicHardGraph n k) π := by
      rw [he_eq, ← permuteGraph_trans, permuteGraph_cyclicHardGraph_rotPerm hkn r]
    have hsymm : (e π).symm ⟨0, by omega⟩ =
        π.symm ((rotPerm n k hkn r).symm ⟨0, by omega⟩) := by
      rw [he_eq, Equiv.symm_trans_apply]
    rw [hg, hsymm]
  -- Sum hrot over all r : Fin (2 * k + 1).
  calc ((2 * k + 1 : ℕ) : ℝ) *
        ∑ π : Equiv.Perm (Fin n),
          (if (hardInstance n k (by omega) π).max (by omega) ∈
              t.eval (hardInstance n k (by omega) π).graph then (1 : ℝ) else 0)
      = ∑ _r : Fin (2 * k + 1), ∑ π : Equiv.Perm (Fin n),
          (if π.symm ⟨0, by omega⟩ ∈ t.eval (permuteGraph (cyclicHardGraph n k) π)
            then (1 : ℝ) else 0) := by
        simp [hmax, hgraph]
    _ = ∑ r : Fin (2 * k + 1), ∑ π : Equiv.Perm (Fin n),
          (if π.symm ((rotPerm n k hkn r).symm ⟨0, by omega⟩) ∈
              t.eval (permuteGraph (cyclicHardGraph n k) π)
            then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun r _ ↦ hrot r
    _ = ∑ π : Equiv.Perm (Fin n), ∑ r : Fin (2 * k + 1),
          (if π.symm ((rotPerm n k hkn r).symm ⟨0, by omega⟩) ∈
              t.eval (permuteGraph (cyclicHardGraph n k) π)
            then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ π : Equiv.Perm (Fin n),
          ((t.eval (hardInstance n k (by omega) π).graph ∩ criticalSet n k π).card : ℝ) := by
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [hgraph]
        set S := t.eval (permuteGraph (cyclicHardGraph n k) π)
        -- The map r ↦ π.symm ((rotPerm r).symm 0) is a bijection Fin (2k+1) ≃ criticalSet n k π.
        have hbij : Finset.univ.image
            (fun r : Fin (2 * k + 1) ↦ π.symm ((rotPerm n k hkn r).symm ⟨0, by omega⟩)) =
            criticalSet n k π := by
          ext u
          simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_criticalSet_iff]
          constructor
          · rintro ⟨r, rfl⟩
            simp only [π.apply_symm_apply, rotPerm, Equiv.coe_fn_symm_mk]
            have h0 : (0 : ℕ) < 2 * k + 1 := by omega
            simp only [h0, ↓reduceDIte]
            exact Nat.mod_lt _ (by omega)
          · intro hu
            set rval := (2 * k + 1 - (π u).val) % (2 * k + 1)
            refine ⟨⟨rval, Nat.mod_lt _ (by omega)⟩, ?_⟩
            apply π.injective
            rw [π.apply_symm_apply]
            simp only [rotPerm, Equiv.coe_fn_symm_mk]
            have h0 : (0 : ℕ) < 2 * k + 1 := by omega
            simp only [h0, ↓reduceDIte]
            apply Fin.ext
            dsimp only
            by_cases h0u : (π u).val = 0
            · have hr0 : rval = 0 := by simp [rval, h0u]
              simp [hr0, h0u]
            · have hr : rval = 2 * k + 1 - (π u).val :=
                Nat.mod_eq_of_lt (by omega)
              rw [hr]
              have hsub : 0 + (2 * k + 1) - (2 * k + 1 - (π u).val) = (π u).val := by omega
              rw [hsub, Nat.mod_eq_of_lt hu]
        have hinj : Function.Injective
            (fun r : Fin (2 * k + 1) ↦ π.symm ((rotPerm n k hkn r).symm ⟨0, by omega⟩)) := by
          intro r1 r2 heq
          have h1 := π.symm.injective heq
          have h2 : (rotPerm n k hkn r1).symm ⟨0, by omega⟩ =
              (rotPerm n k hkn r2).symm ⟨0, by omega⟩ := h1
          have h3 := congrArg Fin.val h2
          simp only [rotPerm, Equiv.coe_fn_symm_mk, show (0 : ℕ) < 2 * k + 1 by omega,
            ↓reduceDIte, Nat.zero_add] at h3
          by_cases hr1 : r1.val = 0 <;> by_cases hr2 : r2.val = 0
          · exact Fin.ext (by omega)
          · rw [hr1, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h3
            omega
          · rw [hr2, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h3
            omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
            exact Fin.ext (by omega)
        have hsum_eq : ∑ r : Fin (2 * k + 1),
            (if π.symm ((rotPerm n k hkn r).symm ⟨0, by omega⟩) ∈ S then (1 : ℝ) else 0) =
            ∑ u ∈ criticalSet n k π, (if u ∈ S then (1 : ℝ) else 0) := by
          rw [← hbij, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
        rw [hsum_eq, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2
        ext u
        simp [and_comm]

/-! ### Seen Vertices and `Perm(seenᶜ)`-Invariance Averaging -/

/-- The set `T` of elements participating in at least one comparison query made by `t` on `G`. -/
def seenVerts {n : ℕ} (t : DetAlg n) (G : CompGraph n) : Finset (Fin n) :=
  (t.queries G).biUnion Pair.endpoints

theorem card_seenVerts_le {n : ℕ} (t : DetAlg n) (G : CompGraph n) :
    (seenVerts t G).card ≤ 2 * t.depth := by
  calc (seenVerts t G).card
      ≤ ∑ p ∈ t.queries G, p.endpoints.card := Finset.card_biUnion_le
    _ = ∑ _p ∈ t.queries G, 2 := Finset.sum_congr rfl fun p _ ↦ p.card_endpoints
    _ = (t.queries G).card * 2 := by simp
    _ ≤ t.depth * 2 := Nat.mul_le_mul_right 2 (DecisionTree.card_queries_le_depth t G)
    _ = 2 * t.depth := Nat.mul_comm _ _

theorem seenVerts_leaf {n : ℕ} (S : Finset (Fin n)) (G : CompGraph n) :
    seenVerts (DecisionTree.leaf S) G = ∅ := by
  simp [seenVerts, DecisionTree.queries_leaf]

theorem seenVerts_node {n : ℕ} (p : Pair n) (t₀ t₁ : DetAlg n) (G : CompGraph n) :
    seenVerts (DecisionTree.node p t₀ t₁) G =
      p.endpoints ∪ cond (G p) (seenVerts t₁ G) (seenVerts t₀ G) := by
  simp only [seenVerts, DecisionTree.queries_node, Finset.biUnion_insert]
  cases G p <;> rfl

/-- Truncation of a deterministic decision tree to its first `i` query levels (replacing any
node at depth `i` with an empty-set leaf), capturing the `i`-th step `T_i` of the filtration. -/
def DetAlg.truncate {n : ℕ} : DetAlg n → ℕ → DetAlg n
  | DecisionTree.leaf S, _ => DecisionTree.leaf S
  | DecisionTree.node _ _ _, 0 => DecisionTree.leaf ∅
  | DecisionTree.node p t₀ t₁, i + 1 =>
      DecisionTree.node p (DetAlg.truncate t₀ i) (DetAlg.truncate t₁ i)

theorem DetAlg.depth_truncate_le {n : ℕ} :
    ∀ (t : DetAlg n) (i : ℕ), (t.truncate i).depth ≤ min t.depth i
  | DecisionTree.leaf _, _ => by simp [DetAlg.truncate, DecisionTree.depth_leaf]
  | DecisionTree.node _ _ _, 0 => by simp [DetAlg.truncate, DecisionTree.depth_leaf]
  | DecisionTree.node p t₀ t₁, i + 1 => by
    simp only [DetAlg.truncate, DecisionTree.depth_node]
    have h0 := DetAlg.depth_truncate_le t₀ i
    have h1 := DetAlg.depth_truncate_le t₁ i
    omega

theorem DetAlg.truncate_eq_self {n : ℕ} :
    ∀ (t : DetAlg n) {i : ℕ}, t.depth ≤ i → t.truncate i = t
  | DecisionTree.leaf _, _, _ => rfl
  | DecisionTree.node _ _ _, 0, h => by simp [DecisionTree.depth_node] at h
  | DecisionTree.node p t₀ t₁, i + 1, h => by
    simp only [DecisionTree.depth_node] at h
    simp only [DetAlg.truncate]
    rw [DetAlg.truncate_eq_self t₀ (by omega), DetAlg.truncate_eq_self t₁ (by omega)]

/-- A set `E` of permutations is `FixesSeenInvariant seen E` if right-composing by any
permutation fixing `seen` pointwise preserves membership in `E`. -/
private def FixesSeenInvariant {n : ℕ} (seen : Finset (Fin n))
    (E : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ π ∈ E, ∀ σ : Equiv.Perm (Fin n), (∀ u ∈ seen, σ u = u) → σ.trans π ∈ E

/-- Core symmetry averaging lemma: for any `Perm(seenᶜ)`-invariant set `E` of permutations and
any unseen vertex `u ∉ seen`, the sum over `π ∈ E` of `1[u ∈ C(π)]` equals the sum over
`π ∈ E` of `|C(π) \ seen| / (n - |seen|)`. -/
private theorem sum_indicator_mem_critical_of_invariant {n k : ℕ}
    {seen : Finset (Fin n)} {E : Finset (Equiv.Perm (Fin n))}
    (hinv : FixesSeenInvariant seen E) (hseen : seen.card < n)
    {u : Fin n} (hu : u ∉ seen) :
    ∑ π ∈ E, (if u ∈ criticalSet n k π then (1 : ℝ) else 0) =
      ∑ π ∈ E, (((criticalSet n k π \ seen).card : ℝ) / ((n - seen.card : ℕ) : ℝ)) := by
  have hden_pos : (0 : ℝ) < ((n - seen.card : ℕ) : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  have hswap_eq : ∀ v ∈ seenᶜ,
      ∑ π ∈ E, (if u ∈ criticalSet n k π then (1 : ℝ) else 0) =
      ∑ π ∈ E, (if v ∈ criticalSet n k π then (1 : ℝ) else 0) := by
    intro v hv
    have hv_not : v ∉ seen := Finset.mem_compl.mp hv
    let σ : Equiv.Perm (Fin n) := Equiv.swap u v
    have hσ_fix : ∀ w ∈ seen, σ w = w := by
      intro w hw
      have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
      have hwv : w ≠ v := fun h ↦ hv_not (h ▸ hw)
      exact Equiv.swap_apply_of_ne_of_ne hwu hwv
    refine Finset.sum_bij (fun π _ ↦ σ.trans π) ?_ ?_ ?_ ?_
    · intro π hπ
      exact hinv π hπ σ hσ_fix
    · intro π₁ _ π₂ _ heq
      refine Equiv.ext fun x ↦ ?_
      have := congrArg (fun f : Equiv.Perm (Fin n) ↦ f (σ x)) heq
      simpa [σ, Equiv.trans_apply] using this
    · intro π hπ
      refine ⟨σ.trans π, hinv π hπ σ hσ_fix, ?_⟩
      ext x
      simp [σ, Equiv.trans_apply]
    · intro π _
      have hmem : v ∈ criticalSet n k (σ.trans π) ↔ u ∈ criticalSet n k π := by
        simp [mem_criticalSet_iff, σ, Equiv.trans_apply]
      simp [hmem]
  have hcard_compl : (seenᶜ : Finset (Fin n)).card = n - seen.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hsum_all : ((n - seen.card : ℕ) : ℝ) *
      ∑ π ∈ E, (if u ∈ criticalSet n k π then (1 : ℝ) else 0) =
      ∑ π ∈ E, ((criticalSet n k π \ seen).card : ℝ) := by
    calc ((n - seen.card : ℕ) : ℝ) *
          ∑ π ∈ E, (if u ∈ criticalSet n k π then (1 : ℝ) else 0)
        = ∑ _v ∈ seenᶜ, ∑ π ∈ E, (if u ∈ criticalSet n k π then (1 : ℝ) else 0) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_compl]
      _ = ∑ v ∈ seenᶜ, ∑ π ∈ E, (if v ∈ criticalSet n k π then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun v hv ↦ hswap_eq v hv
      _ = ∑ π ∈ E, ∑ v ∈ seenᶜ, (if v ∈ criticalSet n k π then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ π ∈ E, ((criticalSet n k π \ seen).card : ℝ) := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext v
          simp [and_comm]
  rw [← Finset.sum_div]
  exact eq_div_of_mul_eq (ne_of_gt hden_pos) (by linarith)

/-! ### Lemma 9 (`lem:tech-lem-2-randomized`) and Martingale Invariance -/

private theorem sum_unseen_density_subtree {n k : ℕ} :
    ∀ (t : DetAlg n) (seen : Finset (Fin n)) (E : Finset (Equiv.Perm (Fin n))),
      FixesSeenInvariant seen E →
      seen.card + 2 * t.depth < n →
      ∑ π ∈ E,
        (((criticalSet n k π \ (seen ∪ seenVerts t (permuteGraph (cyclicHardGraph n k) π))).card
          : ℝ) /
          ((n - (seen ∪ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℕ) : ℝ)) =
      ∑ π ∈ E, (((criticalSet n k π \ seen).card : ℝ) / ((n - seen.card : ℕ) : ℝ))
  | DecisionTree.leaf S, seen, E, _, _ => by
    simp [seenVerts_leaf]
  | DecisionTree.node p t₀ t₁, seen, E, hinv, hlt => by
    set G₀ := cyclicHardGraph n k
    set seen' := seen ∪ p.endpoints
    have hseen'_card : seen'.card ≤ seen.card + 2 := by
      calc seen'.card ≤ seen.card + p.endpoints.card := Finset.card_union_le _ _
        _ = seen.card + 2 := by rw [p.card_endpoints]
    simp only [DecisionTree.depth_node] at hlt
    have hlt0 : seen'.card + 2 * t₀.depth < n := by omega
    have hlt1 : seen'.card + 2 * t₁.depth < n := by omega
    have hseen'_lt : seen'.card < n := by omega
    have hseen_lt : seen.card < n := by omega
    set E₀ := E.filter fun π ↦ permuteGraph G₀ π p = false
    set E₁ := E.filter fun π ↦ permuteGraph G₀ π p = true
    have hinv0 : FixesSeenInvariant seen' E₀ := by
      intro π hπ σ hσ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨hinv π hπ.1 σ fun u hu ↦ hσ u (Finset.mem_union_left _ hu), ?_⟩
      have hpf : σ p.fst = p.fst :=
        hσ p.fst (Finset.mem_union_right _ (Pair.mem_endpoints_iff.mpr (Or.inl rfl)))
      have hps : σ p.snd = p.snd :=
        hσ p.snd (Finset.mem_union_right _ (Pair.mem_endpoints_iff.mpr (Or.inr rfl)))
      simpa [permuteGraph, Equiv.trans_apply, hpf, hps] using hπ.2
    have hinv1 : FixesSeenInvariant seen' E₁ := by
      intro π hπ σ hσ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨hinv π hπ.1 σ fun u hu ↦ hσ u (Finset.mem_union_left _ hu), ?_⟩
      have hpf : σ p.fst = p.fst :=
        hσ p.fst (Finset.mem_union_right _ (Pair.mem_endpoints_iff.mpr (Or.inl rfl)))
      have hps : σ p.snd = p.snd :=
        hσ p.snd (Finset.mem_union_right _ (Pair.mem_endpoints_iff.mpr (Or.inr rfl)))
      simpa [permuteGraph, Equiv.trans_apply, hpf, hps] using hπ.2
    have hsplit_E : E = E₀ ∪ E₁ := by
      ext π
      simp only [E₀, E₁, Finset.mem_union, Finset.mem_filter]
      cases permuteGraph G₀ π p <;> simp
    have hdisj_E : Disjoint E₀ E₁ := by
      rw [Finset.disjoint_left]
      intro π h0 h1
      have := (Finset.mem_filter.mp h0).2
      have := (Finset.mem_filter.mp h1).2
      simp_all
    have hih0 := sum_unseen_density_subtree (k := k) t₀ seen' E₀ hinv0 hlt0
    have hih1 := sum_unseen_density_subtree (k := k) t₁ seen' E₁ hinv1 hlt1
    have hsum_node :
        ∑ π ∈ E,
          (((criticalSet n k π \
              (seen ∪ seenVerts (DecisionTree.node p t₀ t₁) (permuteGraph G₀ π))).card : ℝ) /
            ((n - (seen ∪ seenVerts (DecisionTree.node p t₀ t₁)
              (permuteGraph G₀ π)).card : ℕ) : ℝ)) =
        ∑ π ∈ E, (((criticalSet n k π \ seen').card : ℝ) / ((n - seen'.card : ℕ) : ℝ)) := by
      rw [hsplit_E, Finset.sum_union hdisj_E, Finset.sum_union hdisj_E]
      congr 1
      · rw [← hih0]
        refine Finset.sum_congr rfl fun π hπ ↦ ?_
        have hp0 : permuteGraph G₀ π p = false := (Finset.mem_filter.mp hπ).2
        simp [seenVerts_node, hp0, seen', G₀, Finset.union_assoc]
      · rw [← hih1]
        refine Finset.sum_congr rfl fun π hπ ↦ ?_
        have hp1 : permuteGraph G₀ π p = true := (Finset.mem_filter.mp hπ).2
        simp [seenVerts_node, hp1, seen', G₀, Finset.union_assoc]
    rw [hsum_node]
    -- One martingale step: 𝔼[|C \ seen'| / (n - |seen'|) | E] = 𝔼[|C \ seen| / (n - |seen|) | E].
    have hden'_pos : (0 : ℝ) < ((n - seen'.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard_compl' : (seen'ᶜ : Finset (Fin n)).card = n - seen'.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hstep : ∑ π ∈ E, ((criticalSet n k π \ seen').card : ℝ) =
        ((n - seen'.card : ℕ) : ℝ) *
          ∑ π ∈ E, (((criticalSet n k π \ seen).card : ℝ) / ((n - seen.card : ℕ) : ℝ)) := by
      calc ∑ π ∈ E, ((criticalSet n k π \ seen').card : ℝ)
          = ∑ π ∈ E, ∑ u ∈ seen'ᶜ, (if u ∈ criticalSet n k π then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun π _ ↦ ?_
            rw [← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2
            ext u
            simp [and_comm]
        _ = ∑ u ∈ seen'ᶜ, ∑ π ∈ E, (if u ∈ criticalSet n k π then (1 : ℝ) else 0) :=
            Finset.sum_comm
        _ = ∑ _u ∈ seen'ᶜ,
              ∑ π ∈ E, (((criticalSet n k π \ seen).card : ℝ) / ((n - seen.card : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have hu_not : u ∉ seen := fun hs ↦
              (Finset.mem_compl.mp hu) (Finset.mem_union_left _ hs)
            exact sum_indicator_mem_critical_of_invariant hinv hseen_lt hu_not
        _ = ((n - seen'.card : ℕ) : ℝ) *
              ∑ π ∈ E, (((criticalSet n k π \ seen).card : ℝ) / ((n - seen.card : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_compl']
    rw [← Finset.sum_div, hstep, mul_div_cancel_left₀ _ (ne_of_gt hden'_pos)]

/-- Exact martingale expectation identity (`main.tex:371`): for any deterministic algorithm `t`
with `2 * t.depth < n`, the expected fraction `|C \ T| / (n - |T|)` of unseen critical
elements equals `(2 * k + 1) / n`. -/
theorem expect_unseen_density_eq {n k : ℕ} (hkn : 2 * k + 1 ≤ n) (t : DetAlg n)
    (hdepth : 2 * t.depth < n) :
    (∑ π : Equiv.Perm (Fin n),
      (((criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) /
        ((n - (seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℕ) : ℝ))) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hinv : FixesSeenInvariant (∅ : Finset (Fin n)) Finset.univ := by
    intro _ _ _ _
    exact Finset.mem_univ _
  have h := sum_unseen_density_subtree (k := k) t ∅ Finset.univ hinv (by simpa using hdepth)
  simp only [Finset.empty_union, Finset.sdiff_empty, Finset.card_empty, Nat.sub_zero] at h
  have hcard : ∀ π : Equiv.Perm (Fin n), (criticalSet n k π).card = 2 * k + 1 :=
    card_criticalSet hkn
  simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [h, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Step-by-step martingale constancy for the truncated query process `Y_i` (`main.tex:369-376`):
for every `0 ≤ i` with `2 * i < n`, `𝔼[Y_i] = (2 * k + 1) / n`. -/
theorem expect_unseen_density_truncate_eq {n k : ℕ} (hkn : 2 * k + 1 ≤ n) (t : DetAlg n)
    {i : ℕ} (hi : 2 * i < n) :
    (∑ π : Equiv.Perm (Fin n),
      (((criticalSet n k π \
          seenVerts (t.truncate i) (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) /
        ((n - (seenVerts (t.truncate i) (permuteGraph (cyclicHardGraph n k) π)).card : ℕ) : ℝ))) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hdepth : 2 * (t.truncate i).depth < n := by
    have := DetAlg.depth_truncate_le t i
    omega
  exact expect_unseen_density_eq hkn (t.truncate i) hdepth

/-- **Lemma 9** (`lem:tech-lem-2-randomized`, `main.tex:364-366`): for any deterministic
algorithm `t` making at most `n / 4` queries (so `|T| ≤ n / 2`), the expected number of
queried critical elements satisfies `𝔼[|C ∩ T|] ≤ (2 * k + 1) / 2`. -/
theorem expect_critical_inter_seen_le {n k : ℕ} (h4 : 4 * (2 * k + 1) ≤ n) (t : DetAlg n)
    (hdepth : t.depth ≤ n / 4) :
    (∑ π : Equiv.Perm (Fin n),
      ((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      ((2 * k + 1 : ℕ) : ℝ) / 2 := by
  have hkn : 2 * k + 1 ≤ n := by omega
  have h2d : 2 * t.depth < n := by omega
  have hmart := expect_unseen_density_eq hkn t h2d
  have hN_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Pointwise: |C \ T| = (n - |T|) * (|C \ T| / (n - |T|)) ≥ (n / 2) * (|C \ T| / (n - |T|)).
  have hpt : ∀ π : Equiv.Perm (Fin n),
      ((n : ℝ) / 2) *
        (((criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) /
          ((n - (seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℕ) : ℝ)) ≤
      ((criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) := by
    intro π
    set T := seenVerts t (permuteGraph (cyclicHardGraph n k) π)
    have hT_le : T.card ≤ n / 2 := by
      have : T.card ≤ 2 * t.depth := card_seenVerts_le t (permuteGraph (cyclicHardGraph n k) π)
      omega
    have hrem_ge : (n : ℝ) / 2 ≤ ((n - T.card : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - T.card) := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n - T.card : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hrem_pos : (0 : ℝ) < ((n - T.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_div_assoc', div_le_iff₀ hrem_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) (criticalSet n k π \ T).card]
  have hsum_sdiff :
      ((2 * k + 1 : ℕ) : ℝ) / 2 ≤
        (∑ π : Equiv.Perm (Fin n),
          ((criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    have hsum_le := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) ↦ hpt π
    rw [← Finset.mul_sum] at hsum_le
    have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt hN_pos)
    rw [mul_div_assoc, hmart] at hdiv
    have hsimp : ((n : ℝ) / 2) * (((2 * k + 1 : ℕ) : ℝ) / (n : ℝ)) =
        ((2 * k + 1 : ℕ) : ℝ) / 2 := by
      field_simp
    linarith
  -- Now |C ∩ T| + |C \ T| = |C| = 2 * k + 1.
  have hpart : ∀ π : Equiv.Perm (Fin n),
      ((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) +
      ((criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) := by
    intro π
    have hnat : (criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card +
        (criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card =
        (criticalSet n k π).card :=
      Finset.card_inter_add_card_sdiff _ _
    rw [card_criticalSet hkn π] at hnat
    exact_mod_cast hnat
  have hsum_part :
      (∑ π : Equiv.Perm (Fin n),
        ((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) +
      (∑ π : Equiv.Perm (Fin n),
        ((criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) := by
    rw [← add_div, ← Finset.sum_add_distrib]
    have : ∑ π : Equiv.Perm (Fin n),
        (((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) +
          ((criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ)) =
        ∑ _π : Equiv.Perm (Fin n), ((2 * k + 1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun π _ ↦ hpart π
    rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (ne_of_gt hN_pos)]
  linarith

/-! ### Lemma 8 (`lem:tech-lem-1-randomized`) -/

private theorem sum_unseen_output_subtree {n k : ℕ} :
    ∀ (t : DetAlg n) (seen : Finset (Fin n)) (E : Finset (Equiv.Perm (Fin n))),
      FixesSeenInvariant seen E →
      seen.card + 2 * t.depth < n →
      ∑ π ∈ E,
        (((t.eval (permuteGraph (cyclicHardGraph n k) π) ∩ criticalSet n k π) \
          (seen ∪ seenVerts t (permuteGraph (cyclicHardGraph n k) π))).card : ℝ) =
      ∑ π ∈ E,
        ((t.eval (permuteGraph (cyclicHardGraph n k) π) \
          (seen ∪ seenVerts t (permuteGraph (cyclicHardGraph n k) π))).card : ℝ) *
        (((criticalSet n k π \
          (seen ∪ seenVerts t (permuteGraph (cyclicHardGraph n k) π))).card : ℝ) /
          ((n - (seen ∪ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℕ) : ℝ))
  | DecisionTree.leaf S, seen, E, hinv, hlt => by
    simp only [DecisionTree.eval_leaf, seenVerts_leaf, Finset.union_empty]
    have hseen_lt : seen.card < n := by
      simp only [DecisionTree.depth_leaf] at hlt
      omega
    calc ∑ π ∈ E, (((S ∩ criticalSet n k π) \ seen).card : ℝ)
        = ∑ π ∈ E, ∑ u ∈ S \ seen, (if u ∈ criticalSet n k π then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2
          ext u
          simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter]
          tauto
      _ = ∑ u ∈ S \ seen, ∑ π ∈ E, (if u ∈ criticalSet n k π then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ _u ∈ S \ seen,
            ∑ π ∈ E, (((criticalSet n k π \ seen).card : ℝ) / ((n - seen.card : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun u hu ↦
            sum_indicator_mem_critical_of_invariant hinv hseen_lt (Finset.mem_sdiff.mp hu).2
      _ = ((S \ seen).card : ℝ) *
            ∑ π ∈ E, (((criticalSet n k π \ seen).card : ℝ) / ((n - seen.card : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ π ∈ E, ((S \ seen).card : ℝ) *
            (((criticalSet n k π \ seen).card : ℝ) / ((n - seen.card : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
  | DecisionTree.node p t₀ t₁, seen, E, hinv, hlt => by
    set G₀ := cyclicHardGraph n k
    set seen' := seen ∪ p.endpoints
    have hseen'_card : seen'.card ≤ seen.card + 2 := by
      calc seen'.card ≤ seen.card + p.endpoints.card := Finset.card_union_le _ _
        _ = seen.card + 2 := by rw [p.card_endpoints]
    simp only [DecisionTree.depth_node] at hlt
    have hlt0 : seen'.card + 2 * t₀.depth < n := by omega
    have hlt1 : seen'.card + 2 * t₁.depth < n := by omega
    set E₀ := E.filter fun π ↦ permuteGraph G₀ π p = false
    set E₁ := E.filter fun π ↦ permuteGraph G₀ π p = true
    have hinv0 : FixesSeenInvariant seen' E₀ := by
      intro π hπ σ hσ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨hinv π hπ.1 σ fun u hu ↦ hσ u (Finset.mem_union_left _ hu), ?_⟩
      have hpf : σ p.fst = p.fst :=
        hσ p.fst (Finset.mem_union_right _ (Pair.mem_endpoints_iff.mpr (Or.inl rfl)))
      have hps : σ p.snd = p.snd :=
        hσ p.snd (Finset.mem_union_right _ (Pair.mem_endpoints_iff.mpr (Or.inr rfl)))
      simpa [permuteGraph, Equiv.trans_apply, hpf, hps] using hπ.2
    have hinv1 : FixesSeenInvariant seen' E₁ := by
      intro π hπ σ hσ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨hinv π hπ.1 σ fun u hu ↦ hσ u (Finset.mem_union_left _ hu), ?_⟩
      have hpf : σ p.fst = p.fst :=
        hσ p.fst (Finset.mem_union_right _ (Pair.mem_endpoints_iff.mpr (Or.inl rfl)))
      have hps : σ p.snd = p.snd :=
        hσ p.snd (Finset.mem_union_right _ (Pair.mem_endpoints_iff.mpr (Or.inr rfl)))
      simpa [permuteGraph, Equiv.trans_apply, hpf, hps] using hπ.2
    have hsplit_E : E = E₀ ∪ E₁ := by
      ext π
      simp only [E₀, E₁, Finset.mem_union, Finset.mem_filter]
      cases permuteGraph G₀ π p <;> simp
    have hdisj_E : Disjoint E₀ E₁ := by
      rw [Finset.disjoint_left]
      intro π h0 h1
      have := (Finset.mem_filter.mp h0).2
      have := (Finset.mem_filter.mp h1).2
      simp_all
    have hih0 := sum_unseen_output_subtree (k := k) t₀ seen' E₀ hinv0 hlt0
    have hih1 := sum_unseen_output_subtree (k := k) t₁ seen' E₁ hinv1 hlt1
    rw [hsplit_E, Finset.sum_union hdisj_E, Finset.sum_union hdisj_E]
    congr 1
    · trans ∑ π ∈ E₀,
          (((t₀.eval (permuteGraph G₀ π) ∩ criticalSet n k π) \
            (seen' ∪ seenVerts t₀ (permuteGraph G₀ π))).card : ℝ)
      · refine Finset.sum_congr rfl fun π hπ ↦ ?_
        have hp0 : permuteGraph G₀ π p = false := (Finset.mem_filter.mp hπ).2
        simp [DecisionTree.eval_node, seenVerts_node, hp0, seen', Finset.union_assoc]
      · rw [hih0]
        refine Finset.sum_congr rfl fun π hπ ↦ ?_
        have hp0 : permuteGraph G₀ π p = false := (Finset.mem_filter.mp hπ).2
        simp [DecisionTree.eval_node, seenVerts_node, hp0, seen', G₀, Finset.union_assoc]
    · trans ∑ π ∈ E₁,
          (((t₁.eval (permuteGraph G₀ π) ∩ criticalSet n k π) \
            (seen' ∪ seenVerts t₁ (permuteGraph G₀ π))).card : ℝ)
      · refine Finset.sum_congr rfl fun π hπ ↦ ?_
        have hp1 : permuteGraph G₀ π p = true := (Finset.mem_filter.mp hπ).2
        simp [DecisionTree.eval_node, seenVerts_node, hp1, seen', Finset.union_assoc]
      · rw [hih1]
        refine Finset.sum_congr rfl fun π hπ ↦ ?_
        have hp1 : permuteGraph G₀ π p = true := (Finset.mem_filter.mp hπ).2
        simp [DecisionTree.eval_node, seenVerts_node, hp1, seen', G₀, Finset.union_assoc]

/-- **Lemma 8** (`lem:tech-lem-1-randomized`, `main.tex:344-346`): assuming `4 * (2 * k + 1) ≤ n`,
for any deterministic algorithm `t` outputting sets of size at most `2 * k + 1` and making at
most `n / 4` queries,
`𝔼[|S ∩ C|] ≤ 𝔼[|C ∩ T|] / 2 + (2 * k + 1) / 2`. -/
theorem expect_inter_critical_le {n k : ℕ} (h4 : 4 * (2 * k + 1) ≤ n) (t : DetAlg n)
    (hsize : t.OutputsSizeLe (2 * k + 1)) (hdepth : t.depth ≤ n / 4) :
    (∑ π : Equiv.Perm (Fin n),
      ((t.eval (permuteGraph (cyclicHardGraph n k) π) ∩ criticalSet n k π).card : ℝ)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      ((∑ π : Equiv.Perm (Fin n),
        ((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) / 2 +
      ((2 * k + 1 : ℕ) : ℝ) / 2 := by
  have hkn : 2 * k + 1 ≤ n := by omega
  have h2d : 2 * t.depth < n := by omega
  have hN_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hinv : FixesSeenInvariant (∅ : Finset (Fin n)) Finset.univ := fun _ _ _ _ ↦ Finset.mem_univ _
  have hunseen := sum_unseen_output_subtree (k := k) t ∅ Finset.univ hinv (by simpa using h2d)
  simp only [Finset.empty_union] at hunseen
  -- Bound the unseen term by (1/2) * ∑ |C \ T|.
  have hbound_unseen :
      ∑ π : Equiv.Perm (Fin n),
        (((t.eval (permuteGraph (cyclicHardGraph n k) π) ∩ criticalSet n k π) \
          seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) ≤
      (1 / 2 : ℝ) * ∑ π : Equiv.Perm (Fin n),
        ((criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) := by
    rw [hunseen, Finset.mul_sum]
    refine Finset.sum_le_sum fun π _ ↦ ?_
    set Gπ := permuteGraph (cyclicHardGraph n k) π
    set S := t.eval Gπ
    set T := seenVerts t Gπ
    have hST_le : ((S \ T).card : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      have : (S \ T).card ≤ 2 * k + 1 :=
        le_trans (Finset.card_le_card Finset.sdiff_subset) (hsize Gπ)
      exact_mod_cast this
    have hT_le : T.card ≤ n / 2 := by
      have : T.card ≤ 2 * t.depth := card_seenVerts_le t Gπ
      omega
    have hrem_pos : (0 : ℝ) < ((n - T.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio : ((S \ T).card : ℝ) / ((n - T.card : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hrem_pos (by norm_num : (0 : ℝ) < 2)]
      have hnat : 2 * (2 * k + 1) ≤ n - T.card := by omega
      have hcast : 2 * ((2 * k + 1 : ℕ) : ℝ) ≤ ((n - T.card : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hnonneg : (0 : ℝ) ≤ ((criticalSet n k π \ T).card : ℝ) := Nat.cast_nonneg _
    calc ((S \ T).card : ℝ) * (((criticalSet n k π \ T).card : ℝ) / ((n - T.card : ℕ) : ℝ))
        = (((S \ T).card : ℝ) / ((n - T.card : ℕ) : ℝ)) * ((criticalSet n k π \ T).card : ℝ) := by
          ring
      _ ≤ (1 / 2 : ℝ) * ((criticalSet n k π \ T).card : ℝ) :=
          mul_le_mul_of_nonneg_right hratio hnonneg
  -- Split |S ∩ C| = |(S ∩ C) ∩ T| + |(S ∩ C) \ T| ≤ |C ∩ T| + |(S ∩ C) \ T|.
  have hsplit_pt : ∀ π : Equiv.Perm (Fin n),
      ((t.eval (permuteGraph (cyclicHardGraph n k) π) ∩ criticalSet n k π).card : ℝ) ≤
      ((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) +
      (((t.eval (permuteGraph (cyclicHardGraph n k) π) ∩ criticalSet n k π) \
        seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) := by
    intro π
    set S := t.eval (permuteGraph (cyclicHardGraph n k) π)
    set C := criticalSet n k π
    set T := seenVerts t (permuteGraph (cyclicHardGraph n k) π)
    have hnat : (S ∩ C).card = ((S ∩ C) ∩ T).card + ((S ∩ C) \ T).card :=
      (Finset.card_inter_add_card_sdiff (S ∩ C) T).symm
    have hle : ((S ∩ C) ∩ T).card ≤ (C ∩ T).card :=
      Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_inter] at hx ⊢
        exact ⟨hx.1.2, hx.2⟩
    have hnat_le : (S ∩ C).card ≤ (C ∩ T).card + ((S ∩ C) \ T).card := by omega
    exact_mod_cast hnat_le
  have hsum_le :
      ∑ π : Equiv.Perm (Fin n),
        ((t.eval (permuteGraph (cyclicHardGraph n k) π) ∩ criticalSet n k π).card : ℝ) ≤
      ∑ π : Equiv.Perm (Fin n),
        ((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) +
      (1 / 2 : ℝ) * ∑ π : Equiv.Perm (Fin n),
        ((criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) := by
    have h1 := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) ↦ hsplit_pt π
    rw [Finset.sum_add_distrib] at h1
    linarith
  -- Substitute |C \ T| = (2 * k + 1) - |C ∩ T|.
  have hsum_sdiff_eq :
      ∑ π : Equiv.Perm (Fin n),
        ((criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) -
      ∑ π : Equiv.Perm (Fin n),
        ((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) := by
    have hpart : ∀ π : Equiv.Perm (Fin n),
        ((criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) =
        ((2 * k + 1 : ℕ) : ℝ) -
        ((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) := by
      intro π
      have hnat : (criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card +
          (criticalSet n k π \ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card =
          2 * k + 1 := by
        rw [Finset.card_inter_add_card_sdiff, card_criticalSet hkn π]
      have hcast : ((criticalSet n k π ∩
            seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) +
          ((criticalSet n k π \
            seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) =
          ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rw [Finset.sum_congr rfl fun π _ ↦ hpart π, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [hsum_sdiff_eq] at hsum_le
  have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt hN_pos)
  have hne : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := ne_of_gt hN_pos
  calc (∑ π : Equiv.Perm (Fin n),
        ((t.eval (permuteGraph (cyclicHardGraph n k) π) ∩ criticalSet n k π).card : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      ≤ (∑ π : Equiv.Perm (Fin n),
          ((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ) +
        (1 / 2 : ℝ) * ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((2 * k + 1 : ℕ) : ℝ) -
          ∑ π : Equiv.Perm (Fin n),
            ((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ))) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := hdiv
    _ = ((∑ π : Equiv.Perm (Fin n),
          ((criticalSet n k π ∩ seenVerts t (permuteGraph (cyclicHardGraph n k) π)).card : ℝ)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) / 2 +
        ((2 * k + 1 : ℕ) : ℝ) / 2 := by
        field_simp
        ring

/-! ### Theorem 7 (`thm:randomized-lb`) via Yao's Minimax Principle -/

/-- Deterministic distributional lower bound: on the uniformly randomly permuted hard instance
(with `4 * (2 * k + 1) ≤ n`), any deterministic algorithm of depth `≤ n / 4` outputting sets
of size `≤ 2 * k + 1` includes the uncorrupted maximum with probability at most `3 / 4`. -/
theorem det_hard_dist_success_le {n k : ℕ} (h4 : 4 * (2 * k + 1) ≤ n) (t : DetAlg n)
    (hsize : t.OutputsSizeLe (2 * k + 1)) (hdepth : t.depth ≤ n / 4) :
    (∑ π : Equiv.Perm (Fin n),
      (if (hardInstance n k (by omega) π).max (by omega) ∈
          t.eval (hardInstance n k (by omega) π).graph then (1 : ℝ) else 0)) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 3 / 4 := by
  have hkn : 2 * k + 1 ≤ n := by omega
  have h1 := expect_inter_critical_le h4 t hsize hdepth
  have h2 := expect_critical_inter_seen_le h4 t hdepth
  have hsym := sum_max_mem_eq_sum_inter_critical hkn t
  have h2k_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcomb :
      (∑ π : Equiv.Perm (Fin n),
        ((t.eval (permuteGraph (cyclicHardGraph n k) π) ∩ criticalSet n k π).card : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤
      (3 / 4 : ℝ) * ((2 * k + 1 : ℕ) : ℝ) := by
    linarith
  have hsym_div :
      ((2 * k + 1 : ℕ) : ℝ) *
        ((∑ π : Equiv.Perm (Fin n),
          (if (hardInstance n k (by omega) π).max (by omega) ∈
              t.eval (hardInstance n k (by omega) π).graph then (1 : ℝ) else 0)) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) =
      (∑ π : Equiv.Perm (Fin n),
        ((t.eval (permuteGraph (cyclicHardGraph n k) π) ∩ criticalSet n k π).card : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    rw [← mul_div_assoc, hsym]
    simp only [hardInstance_graph]
  nlinarith

/-- The hard distribution `ν : PMF (Instance n k)` over uniformly randomly permuted cyclic
instances. -/
noncomputable def hardInstanceDist (n k : ℕ) (hkn : k < n) : PMF (Instance n k) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (hardInstance n k hkn)

/-- Distributional error of any deterministic algorithm `t` of depth `≤ n / 4` and output size
`≤ 2 * k + 1` on `hardInstanceDist` is at least `1 / 4`. -/
theorem det_distributionalError_ge {n k : ℕ} (h4 : 4 * (2 * k + 1) ≤ n) (t : DetAlg n)
    (hsize : t.OutputsSizeLe (2 * k + 1)) (hdepth : t.depth ≤ n / 4) :
    (1 / 4 : ℝ) ≤ (robustMaxCost n k).distributionalError t
      (hardInstanceDist n k (by omega)) (fun I S ↦ I.max (by omega) ∈ S) := by
  classical
  set ν := hardInstanceDist n k (by omega)
  set E : Set (Instance n k) := {I | I.max (by omega) ∈ t.eval I.graph}
  have herr_def :
      (robustMaxCost n k).distributionalError t ν (fun I S ↦ I.max (by omega) ∈ S) =
        (ν.toOuterMeasure Eᶜ).toReal := rfl
  rw [herr_def]
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl ν E
  suffices hsucc : (ν.toOuterMeasure E).toReal ≤ 3 / 4 by linarith
  have hpre : (ν.toOuterMeasure E).toReal =
      ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
        {π | hardInstance n k (by omega) π ∈ E}).toReal := by
    rw [show ν = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (hardInstance n k (by omega))
      from rfl]
    rw [PMF.toOuterMeasure_map_apply]
    rfl
  rw [hpre, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_eq :
      ((Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        π ∈ {π | hardInstance n k (by omega) π ∈ E}).card : ℝ) =
      ∑ π : Equiv.Perm (Fin n),
        (if (hardInstance n k (by omega) π).max (by omega) ∈
            t.eval (hardInstance n k (by omega) π).graph then (1 : ℝ) else 0) := by
    rw [← Finset.sum_filter]
    simp [E]
  rw [hcard_eq]
  exact det_hard_dist_success_le h4 t hsize hdepth

/-- **Theorem 7** (`thm:randomized-lb`, `main.tex:332-334`): assuming `2k + 1 ≤ n / 4` (stated
without integer-division truncation as `4 * (2 * k + 1) ≤ n`), no randomized algorithm using
at most `n / 4` comparison queries can output a set of `2k + 1` (or at most `2k + 1`) elements
containing the uncorrupted maximum with probability strictly greater than `3 / 4` on every
valid instance. -/
theorem randomized_query_lower_bound {n k : ℕ} (h4 : 4 * (2 * k + 1) ≤ n) (μ : RandAlg n)
    (hsize : μ.OutputsSizeLe (2 * k + 1)) (hdepth : μ.DepthLe (n / 4)) :
    ∃ I : Instance n k, μ.successProb I (by omega) ≤ 3 / 4 := by
  by_contra hall
  push Not at hall
  -- Choose the maximum failure probability ε over the finite set of permuted hard instances.
  let f : Equiv.Perm (Fin n) → ℝ := fun π ↦ μ.failProb (hardInstance n k (by omega) π) (by omega)
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := Finset.univ_nonempty
  obtain ⟨π₀, _, hmax_fail⟩ := Finset.exists_max_image Finset.univ f hne
  set ε := f π₀
  have hε_lt : ε < 1 / 4 := by
    have hsucc := hall (hardInstance n k (by omega) π₀)
    have hadd := μ.successProb_add_failProb (hardInstance n k (by omega) π₀) (by omega)
    dsimp only [ε, f]
    linarith
  set A : Set (Instance n k) := Set.range (hardInstance n k (by omega))
  have hsolves : (robustMaxCost n k).Solves μ ε (fun I S ↦ I.max (by omega) ∈ S) A := by
    intro I hI
    obtain ⟨π, rfl⟩ := hI
    rw [← μ.failProb_eq_errorProb (hardInstance n k (by omega) π) (by omega)]
    exact hmax_fail π (Finset.mem_univ π)
  have hsupp : ∀ I ∈ (hardInstanceDist n k (by omega)).support, I ∈ A := by
    intro I hI
    rw [hardInstanceDist, PMF.mem_support_map_iff] at hI
    obtain ⟨π, _, rfl⟩ := hI
    exact ⟨π, rfl⟩
  obtain ⟨t, ht_supp, ht_err⟩ :=
    Cslib.RandomizedCost.Solves.exists_distributionalError_le hsolves
      (hardInstanceDist n k (by omega)) hsupp
  have hlb := det_distributionalError_ge h4 t (hsize t ht_supp) (hdepth t ht_supp)
  linarith

/-- Corollary of Theorem 7 phrased via `Cslib.RandomizedCost.Solves`: under `4 * (2 * k + 1) ≤ n`,
no randomized algorithm of depth `≤ n / 4` outputting sets of size `2 * k + 1` solves Robust
Max Selection with error probability strictly less than `1 / 4`. -/
theorem not_solves_randomized_lt_quarter {n k : ℕ} (h4 : 4 * (2 * k + 1) ≤ n) (μ : RandAlg n)
    (hsize : μ.OutputsSize (2 * k + 1)) (hdepth : μ.DepthLe (n / 4)) {ε : ℝ} (hε : ε < 1 / 4) :
    ¬ (robustMaxCost n k).Solves μ ε (fun I S ↦ I.max (by omega) ∈ S) Set.univ := by
  intro hsolves
  obtain ⟨I, hI⟩ := randomized_query_lower_bound h4 μ
    (fun t ht G ↦ le_of_eq (hsize t ht G)) hdepth
  have herr := hsolves I (Set.mem_univ I)
  rw [← μ.failProb_eq_errorProb I (by omega)] at herr
  have hadd := μ.successProb_add_failProb I (by omega)
  linarith

/-- Concrete non-vacuity witness for Theorem 7 on `(n = 12, k = 1)`: `4 * (2 * 1 + 1) = 12 ≤ 12`
and the zero-query constant algorithm outputting `{0, 1, 2}` has depth `0 ≤ 3` and fails with
probability `1` on an explicit valid `Instance 12 1`. -/
theorem randomized_lb_nonvacuity_witness :
    ∃ (μ : RandAlg 12) (I : Instance 12 1),
      μ.OutputsSize 3 ∧ μ.DepthLe (12 / 4) ∧ μ.successProb I (by omega) ≤ 3 / 4 := by
  let S₀ : Finset (Fin 12) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  let μ : RandAlg 12 := PMF.pure (DecisionTree.leaf S₀)
  have hsize : μ.OutputsSize 3 := by
    intro t ht G
    have hteq : t = DecisionTree.leaf S₀ := by
      rw [PMF.support_pure, Set.mem_singleton_iff] at ht
      exact ht
    subst hteq
    simp [DecisionTree.eval_leaf, S₀]
  have hdepth : μ.DepthLe (12 / 4) := by
    intro t ht
    have hteq : t = DecisionTree.leaf S₀ := by
      rw [PMF.support_pure, Set.mem_singleton_iff] at ht
      exact ht
    subst hteq
    simp [DecisionTree.depth_leaf]
  obtain ⟨I, hI⟩ := randomized_query_lower_bound (n := 12) (k := 1) (by omega) μ
    (fun t ht G ↦ le_of_eq (hsize t ht G)) hdepth
  exact ⟨μ, I, hsize, hdepth, hI⟩

end Papers.arxiv_2409_06014

end

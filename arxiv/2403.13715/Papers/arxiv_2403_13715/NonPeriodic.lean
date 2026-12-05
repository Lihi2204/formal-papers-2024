module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Maini, "Multi-EGS-groups: exponent of
   congruence quotients", arXiv:2403.13715, https://arxiv.org/abs/2403.13715, DOI:
   https://doi.org/10.1007/s00605-024-02045-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Torsion
public import Papers.arxiv_2403_13715.MultiEgs
import Mathlib.Tactic.Group

/-!
# Periodicity Characterization and Congruence Exponents of Non-Periodic Multi-EGS-Groups

This module formalizes the periodicity characterization of multi-EGS-groups (Lemma 3.13 of
Thillaisundaram and Uria-Albizuri, cited at line 195) and all of Section 2 (*Non-periodic
multi-EGS-groups*, lines 294–441) of Elena Maini, *Multi-EGS-groups: exponent of congruence
quotients* (`arXiv:2403.13715`, `main.tex`), in Lean with standard
axioms on `TreeAut (Fin p)`:

1. **Zero-sum hyperplane (`zeroSumHyperplane`)**:
   $V = \{f \in (\mathbb{F}_p)^{p-1} \mid \sum_i f_i = 0\} \le (\mathbb{F}_p)^{p-1}$.
2. **GGS conjugate generators (`ggsConj`), Equation `\label{Z1}`, and $\mathrm{St}_K(1)$
   normal-form decompositions**:
   Conjugates $c_i = a^i c a^{-i}$, periodicity mod $p$, section formulas, normal
   forms in `multiEgsGroup E` and `ggsGroup e`, and first-level stabilizer generation.
3. **Periodicity characterization of multi-EGS-groups and GGS-groups**:
   For prime $p$, `multiEgsGroup E` is periodic (`IsMulTorsion`) — and equivalently a $p$-group
   (`IsPGroup p`) — iff $\forall j,\; E_j \le V$, and `ggsGroup e` ($e \ne 0$) is periodic iff
   $\sum_i e_i = 0$.
4. **Congruence quotient exponents in the non-periodic case**:
   Order bound $p^n \le \mathrm{ord}_{G_n}(a^x c_j)$ and exact exponents
   $\exp(G_n) = p^n$ and $\exp(K_n) = p^n$.

## Main declarations

- `zeroSumHyperplane`, `mem_zeroSumHyperplane_iff`
- `ggsConj`, `ggsConj_zmod_eq`, `conj_rootedCycle_zpow_ggsConj`,
  `restrictLetter_ggsConj_self`, `restrictLetter_ggsConj_of_ne`
- `exists_eq_rootedCycleZMod_mul_prod_of_mem_multiEgsGroup`,
  `levelStabilizer_one_multiEgsGroup_eq_closure`,
  `levelStabilizer_one_ggsGroup_eq_closure_ggsConj`,
  `exists_eq_prod_ggsConj_of_mem_levelStabilizer_one_ggsGroup`
- `isPGroup_multiEgsGroup_of_le_zeroSumHyperplane`,
  `isMulTorsion_multiEgsGroup_of_le_zeroSumHyperplane`,
  `not_isOfFinOrder_of_sum_ne_zero`, `isMulTorsion_ggsGroup_iff`,
  `isMulTorsion_multiEgsGroup_iff`, `isPGroup_multiEgsGroup_iff`
- `orderOf_congruenceQuotient_rootedCycle_pow_mul_ggsConj_ge_of_sum_ne_zero`,
  `orderOf_congruenceQuotient_rootedCycle_pow_mul_ggsConj_ge`,
  `exponent_congruenceQuotient_of_isGgsGroup_of_not_isMulTorsion`,
  `exponent_congruenceQuotient_of_isMultiEgsGroup_of_not_isMulTorsion`

## Source correspondence

Anchored to `main.tex`:

- Section 1, hyperplane $V$ and `\cite{EGS}` Lemma 3.13 (l. 195): `zeroSumHyperplane`,
  `mem_zeroSumHyperplane_iff`, `isPGroup_multiEgsGroup_of_le_zeroSumHyperplane`,
  `isMulTorsion_multiEgsGroup_of_le_zeroSumHyperplane`,
  `isMulTorsion_ggsGroup_iff`, `isMulTorsion_multiEgsGroup_iff`,
  `isPGroup_multiEgsGroup_iff`.
- Section 2, conjugates $c_i$, Equation `\label{Z1}` (ll. 356–368), and $\mathrm{St}_K(1)$
  generation (ll. 482–493, 541–544): `ggsConj`, `ggsConj_zmod_eq`,
  `conj_rootedCycle_zpow_ggsConj`, `restrictLetter_ggsConj_self`,
  `restrictLetter_ggsConj_of_ne`,
  `exists_eq_rootedCycleZMod_mul_prod_of_mem_multiEgsGroup`,
  `levelStabilizer_one_multiEgsGroup_eq_closure`,
  `levelStabilizer_one_ggsGroup_eq_closure_ggsConj`,
  `exists_eq_prod_ggsConj_of_mem_levelStabilizer_one_ggsGroup`.
- Section 2, Lemma `\label{P}` (ll. 371–399):
  `orderOf_congruenceQuotient_rootedCycle_pow_mul_ggsConj_ge_of_sum_ne_zero`,
  `not_isOfFinOrder_of_sum_ne_zero`,
  `orderOf_congruenceQuotient_rootedCycle_pow_mul_ggsConj_ge`.
- Section 2, Proposition `\label{CC}` (ll. 403–410) and Theorem `\label{THMmain_nonperiodic}`
  (ll. 414–441): `exponent_congruenceQuotient_of_isGgsGroup_of_not_isMulTorsion`,
  `exponent_congruenceQuotient_of_isMultiEgsGroup_of_not_isMulTorsion`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_13715

open TreeAut

open scoped Fin.CommRing

/-! ### 1. Zero-Sum Hyperplane $V \le (\mathbb{F}_p)^{p-1}$ -/

/-- Zero-sum hyperplane $V = \{f \in (\mathbb{Z}/p\mathbb{Z})^{p-1} \mid \sum_i f_i = 0\}$ over
`ZMod p`. -/
@[nolint unusedArguments]
def zeroSumHyperplane (p : ℕ) [NeZero p] : Submodule (ZMod p) (Fin (p - 1) → ZMod p) where
  carrier := {f | ∑ i : Fin (p - 1), f i = 0}
  add_mem' {f g} hf hg := by
    change ∑ i : Fin (p - 1), f i = 0 at hf
    change ∑ i : Fin (p - 1), g i = 0 at hg
    change ∑ i : Fin (p - 1), (f i + g i) = 0
    rw [Finset.sum_add_distrib, hf, hg, add_zero]
  zero_mem' := by simp
  smul_mem' c {f} hf := by
    change ∑ i : Fin (p - 1), f i = 0 at hf
    change ∑ i : Fin (p - 1), c * f i = 0
    rw [← Finset.mul_sum, hf, mul_zero]

/-- Definitional unfolding of the carrier of `zeroSumHyperplane p`. -/
theorem zeroSumHyperplane_def (p : ℕ) [NeZero p] :
    (zeroSumHyperplane p : Set (Fin (p - 1) → ZMod p)) = {f | ∑ i : Fin (p - 1), f i = 0} := rfl

@[simp, grind =]
theorem mem_zeroSumHyperplane_iff {p : ℕ} [NeZero p] {f : Fin (p - 1) → ZMod p} :
    f ∈ zeroSumHyperplane p ↔ ∑ i : Fin (p - 1), f i = 0 := Iff.rfl

/-! ### 2. GGS Conjugate Generators $c_i$ and $\mathrm{St}_K(1)$ Decompositions -/

private abbrev DeltaEntry (p : ℕ) : Type := Fin p × Fin p × (Fin (p - 1) → ZMod p)

section GgsConjAndNormalForm

variable {p : ℕ} [NeZero p]

/-- Conjugate $c_i = a^i c a^{-i} \in \mathrm{Aut}((\mathrm{Fin}\,p)^*)$ of the GGS directed
generator $c = \mathrm{directedAutomorphism}(\mathrm{lastRay}\,p, e)$ by `rootedCycle p ^ i`. -/
def ggsConj (e : Fin (p - 1) → ZMod p) (i : ℤ) : TreeAut (Fin p) :=
  rootedCycle p ^ i * directedAutomorphism (lastRay p) e * (rootedCycle p ^ i)⁻¹

/-- Definitional unfolding of `ggsConj e i`. -/
theorem ggsConj_def (e : Fin (p - 1) → ZMod p) (i : ℤ) :
    ggsConj e i =
      rootedCycle p ^ i * directedAutomorphism (lastRay p) e * (rootedCycle p ^ i)⁻¹ := rfl

@[simp, grind =]
theorem ggsConj_zero (e : Fin (p - 1) → ZMod p) :
    ggsConj e 0 = directedAutomorphism (lastRay p) e := by simp [ggsConj_def]

/-- `ggsConj e i` depends on `i : ℤ` only through its residue class modulo `p`. -/
theorem ggsConj_zmod_eq (e : Fin (p - 1) → ZMod p) {i j : ℤ} (hij : i ≡ j [ZMOD p]) :
    ggsConj e i = ggsConj e j := by
  have hcast : (i : ZMod p) = (j : ZMod p) := (ZMod.intCast_eq_intCast_iff i j p).mpr hij
  have hpow : rootedCycle p ^ i = rootedCycle p ^ j := by
    rw [← rootedCycleZMod_intCast i, ← rootedCycleZMod_intCast j, hcast]
  rw [ggsConj_def, ggsConj_def, hpow]

@[simp, grind =]
theorem firstLevelPerm_ggsConj (e : Fin (p - 1) → ZMod p) (i : ℤ) :
    (ggsConj e i).firstLevelPerm = 1 := by
  rw [ggsConj_def, firstLevelPerm_conj_rootedCycle_zpow_directedAutomorphism]

/-- Every conjugate generator `ggsConj e i` belongs to `ggsGroup e`. -/
@[simp]
theorem ggsConj_mem_ggsGroup (e : Fin (p - 1) → ZMod p) (i : ℤ) :
    ggsConj e i ∈ ggsGroup e := by
  rw [ggsConj_def]
  exact (ggsGroup e).mul_mem
    ((ggsGroup e).mul_mem ((ggsGroup e).zpow_mem (rootedCycle_mem_ggsGroup e) i)
      (directedAutomorphism_lastRay_mem_ggsGroup e))
    ((ggsGroup e).inv_mem ((ggsGroup e).zpow_mem (rootedCycle_mem_ggsGroup e) i))

/-- Every conjugate generator `ggsConj e i` belongs to the first-level stabilizer of
`ggsGroup e`. -/
theorem ggsConj_mem_levelStabilizer_one (e : Fin (p - 1) → ZMod p) (i : ℤ) :
    ggsConj e i ∈ levelStabilizer (ggsGroup e) 1 :=
  mem_levelStabilizer_one_iff.mpr ⟨ggsConj_mem_ggsGroup e i, firstLevelPerm_ggsConj e i⟩

/-- Every conjugate generator `ggsConj e i` has $p$-th power equal to $1$. -/
@[simp]
theorem ggsConj_pow_self (e : Fin (p - 1) → ZMod p) (i : ℤ) : ggsConj e i ^ p = 1 := by
  rw [ggsConj_def]
  change MulAut.conj (rootedCycle p ^ i) (directedAutomorphism (lastRay p) e) ^ p = 1
  rw [← map_pow, directedAutomorphism_pow_self, map_one]

/-- Conjugating `ggsConj e i` by `rootedCycle p ^ k` shifts the index to `i + k`. -/
theorem conj_rootedCycle_zpow_ggsConj (e : Fin (p - 1) → ZMod p) (i k : ℤ) :
    rootedCycle p ^ k * ggsConj e i * (rootedCycle p ^ k)⁻¹ = ggsConj e (i + k) := by
  rw [ggsConj_def, ggsConj_def, add_comm i k, zpow_add]; group

/-- First-level section of `ggsConj e i` at the active coordinate `lastRay p + (i : Fin p)` equals
`directedAutomorphism (lastRay p) e`. -/
theorem restrictLetter_ggsConj_self (e : Fin (p - 1) → ZMod p) (i : ℤ) :
    (ggsConj e i).restrictLetter (lastRay p + (i : Fin p)) =
      directedAutomorphism (lastRay p) e := by
  rw [ggsConj_def]
  exact restrictLetter_conj_rootedCycle_zpow_directedAutomorphism_self i (lastRay p) e

/-- Off `lastRay p + (i : Fin p)`, the first-level section of `ggsConj e i` at `x` is
`rootedCycleZMod (e (cyclicShiftIdx hx))`. -/
theorem restrictLetter_ggsConj_of_ne (e : Fin (p - 1) → ZMod p) (i : ℤ) {x : Fin p}
    (hx : x ≠ lastRay p + (i : Fin p)) :
    (ggsConj e i).restrictLetter x = rootedCycleZMod (e (cyclicShiftIdx hx)) := by
  rw [ggsConj_def]
  exact restrictLetter_conj_rootedCycle_zpow_directedAutomorphism_of_ne i hx e

/-- Every product `rootedCycle p ^ x * ggsConj e j` belongs to `ggsGroup e`. -/
theorem rootedCycle_pow_mul_ggsConj_mem_ggsGroup (e : Fin (p - 1) → ZMod p) (x : ℕ) (j : ℤ) :
    rootedCycle p ^ x * ggsConj e j ∈ ggsGroup e :=
  (ggsGroup e).mul_mem ((ggsGroup e).pow_mem (rootedCycle_mem_ggsGroup e) x)
    (ggsConj_mem_ggsGroup e j)

private def evalDelta (d : DeltaEntry p) : TreeAut (Fin p) :=
  rootedCycle p ^ d.1.val * directedAutomorphism d.2.1 d.2.2 * (rootedCycle p ^ d.1.val)⁻¹

private theorem firstLevelPerm_prod_evalDelta (ds : List (DeltaEntry p)) :
    (ds.map evalDelta).prod.firstLevelPerm = 1 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons, List.prod_cons, firstLevelPerm_mul, evalDelta,
      firstLevelPerm_conj_rootedCycle_pow_directedAutomorphism, ih, one_mul]

private theorem prod_evalDelta_mem_levelStabilizer_one (ds : List (DeltaEntry p)) :
    (ds.map evalDelta).prod ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1 :=
  mem_levelStabilizer_one_iff.mpr ⟨Subgroup.mem_top _, firstLevelPerm_prod_evalDelta ds⟩

private theorem rootedCycle_zpow_mul_pow_eq (m : ℤ) (k : Fin p) :
    rootedCycle p ^ m * rootedCycle p ^ k.val = rootedCycle p ^ (k + (m : Fin p)).val := by
  have hfin : finCycle p ^ m * finCycle p ^ k.val = finCycle p ^ (k + (m : Fin p)).val := by
    ext x; simp [Fin.cast_val_eq_self, add_assoc]
  rw [rootedCycle_zpow, rootedCycle_pow, rootedCycle_pow, wreathMk_mul, hfin]; congr 1

private theorem conj_rootedCycle_zpow_evalDelta (m : ℤ) (d : DeltaEntry p) :
    rootedCycle p ^ m * evalDelta d * (rootedCycle p ^ m)⁻¹ =
      evalDelta (d.1 + (m : Fin p), d.2.1, d.2.2) := by
  have hmul := rootedCycle_zpow_mul_pow_eq m d.1
  have hinv : (rootedCycle p ^ d.1.val)⁻¹ * (rootedCycle p ^ m)⁻¹ =
      (rootedCycle p ^ (d.1 + (m : Fin p)).val)⁻¹ := by rw [← mul_inv_rev, hmul]
  calc
    rootedCycle p ^ m * evalDelta d * (rootedCycle p ^ m)⁻¹
        = (rootedCycle p ^ m * rootedCycle p ^ d.1.val) * directedAutomorphism d.2.1 d.2.2 *
            ((rootedCycle p ^ d.1.val)⁻¹ * (rootedCycle p ^ m)⁻¹) := by simp only [evalDelta]; group
    _ = evalDelta (d.1 + (m : Fin p), d.2.1, d.2.2) := by simp only [evalDelta, hmul, hinv]

private def shiftDelta (m : ℤ) (ds : List (DeltaEntry p)) : List (DeltaEntry p) :=
  ds.map fun d ↦ (d.1 + (m : Fin p), d.2.1, d.2.2)

private theorem mem_shiftDelta_subspace {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (m : ℤ) {ds : List (DeltaEntry p)} (hds : ∀ d ∈ ds, d.2.2 ∈ E d.2.1) :
    ∀ d ∈ shiftDelta m ds, d.2.2 ∈ E d.2.1 := fun d hd ↦ by
  obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd; exact hds d₀ hd₀

private theorem prod_evalDelta_mul_rootedCycleZMod (ds : List (DeltaEntry p)) (a : ZMod p) :
    (ds.map evalDelta).prod * rootedCycleZMod a =
      rootedCycleZMod a * ((shiftDelta (-(a.val : ℤ)) ds).map evalDelta).prod := by
  have hconj : rootedCycle p ^ (-(a.val : ℤ)) * (ds.map evalDelta).prod *
      (rootedCycle p ^ (-(a.val : ℤ)))⁻¹ = ((shiftDelta (-(a.val : ℤ)) ds).map evalDelta).prod := by
    change MulAut.conj (rootedCycle p ^ (-(a.val : ℤ))) (ds.map evalDelta).prod = _
    rw [map_list_prod, List.map_map, shiftDelta, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun d _ ↦ conj_rootedCycle_zpow_evalDelta _ d)
  have ha : rootedCycleZMod a = rootedCycle p ^ (a.val : ℤ) := by
    rw [rootedCycleZMod_def, zpow_natCast]
  rw [← hconj, zpow_neg, ← ha]; group

private theorem inv_prod_evalDelta (ds : List (DeltaEntry p)) :
    (ds.map evalDelta).prod⁻¹ =
      ((ds.reverse.map fun d ↦ (d.1, d.2.1, -d.2.2)).map evalDelta).prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hinv : (evalDelta d)⁻¹ = evalDelta (d.1, d.2.1, -d.2.2) := by
      dsimp only [evalDelta]; rw [directedAutomorphism_neg]; group
    rw [List.map_cons, List.prod_cons, mul_inv_rev, ih, hinv, List.reverse_cons, List.map_append,
      List.map_singleton, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton]

private theorem zmod_eq_zero_of_finCycle_pow_eq_one {s : ZMod p} (hs : finCycle p ^ s.val = 1) :
    s = 0 := by
  have h0 := congrFun (congrArg DFunLike.coe hs) 0
  rw [finCycle_pow_apply, zero_add, Equiv.Perm.one_apply] at h0
  have hv := congrArg Fin.val h0
  rw [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt s.val_lt] at hv
  exact (ZMod.val_eq_zero s).mp hv

/-- Normal-form decomposition in `multiEgsGroup E`: every $g \in \mathrm{multiEgsGroup}(E)$ can be
written as $a^s \cdot \prod (a^{k_r} b_{j_r}(v_r) a^{-k_r})$ with $s \in \mathbb{Z}/p\mathbb{Z}$,
$k_r, j_r \in \mathrm{Fin}\,p$, and $v_r \in E_{j_r}$. -/
theorem exists_eq_rootedCycleZMod_mul_prod_of_mem_multiEgsGroup
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)} {g : TreeAut (Fin p)}
    (hg : g ∈ multiEgsGroup E) :
    ∃ (s : ZMod p) (ds : List (Fin p × Fin p × (Fin (p - 1) → ZMod p))),
      (∀ d ∈ ds, d.2.2 ∈ E d.2.1) ∧
        g = rootedCycleZMod s *
          (ds.map fun d ↦
            rootedCycle p ^ d.1.val * directedAutomorphism d.2.1 d.2.2 *
              (rootedCycle p ^ d.1.val)⁻¹).prod := by
  change ∃ (s : ZMod p) (ds : List (DeltaEntry p)),
    (∀ d ∈ ds, d.2.2 ∈ E d.2.1) ∧ g = rootedCycleZMod s * (ds.map evalDelta).prod
  rw [multiEgsGroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨1, [], by simp, by simp⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_directedSubgroup_iff.mp hj
      exact ⟨0, [(0, j, v)], fun d hd ↦ (List.mem_singleton.mp hd) ▸ hv, by simp [evalDelta]⟩
  | one => exact ⟨0, [], by simp, by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨s₁, ds₁, hds₁, rfl⟩ := ihx
    obtain ⟨s₂, ds₂, hds₂, rfl⟩ := ihy
    refine ⟨s₁ + s₂, shiftDelta (-(s₂.val : ℤ)) ds₁ ++ ds₂, fun d hd ↦ ?_, ?_⟩
    · exact (List.mem_append.mp hd).elim (mem_shiftDelta_subspace _ hds₁ d) (hds₂ d)
    · rw [List.map_append, List.prod_append, mul_assoc, ← mul_assoc (ds₁.map evalDelta).prod,
        prod_evalDelta_mul_rootedCycleZMod]
      simp only [← mul_assoc, ← rootedCycleZMod_add]
  | inv x _ ih =>
    obtain ⟨s, ds, hds, rfl⟩ := ih
    let dsInv := ds.reverse.map fun d ↦ (d.1, d.2.1, -d.2.2)
    have hdsInv : ∀ d ∈ dsInv, d.2.2 ∈ E d.2.1 := fun d hd ↦ by
      obtain ⟨d₀, hd₀, rfl⟩ := List.mem_map.mp hd
      exact (E d₀.2.1).neg_mem (hds d₀ (List.mem_reverse.mp hd₀))
    refine ⟨-s, shiftDelta (-((-s).val : ℤ)) dsInv, mem_shiftDelta_subspace _ hdsInv, ?_⟩
    rw [mul_inv_rev, inv_prod_evalDelta, ← rootedCycleZMod_neg, prod_evalDelta_mul_rootedCycleZMod]

/-- The first-level stabilizer $\mathrm{St}_K(1)$ of `multiEgsGroup E` is generated by all
`rootedCycle p`-conjugates $a^k b_j(v) a^{-k}$ with $k, j \in \mathrm{Fin}\,p$ and $v \in E_j$. -/
theorem levelStabilizer_one_multiEgsGroup_eq_closure
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    levelStabilizer (multiEgsGroup E) 1 =
      Subgroup.closure
        {g | ∃ (k : Fin p) (j : Fin p) (v : Fin (p - 1) → ZMod p),
          v ∈ E j ∧
            g = rootedCycle p ^ k.val * directedAutomorphism j v * (rootedCycle p ^ k.val)⁻¹} := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.closure_le _ |>.mpr ?_)
  · obtain ⟨hgK, hg1⟩ := mem_levelStabilizer_one_iff.mp hg
    obtain ⟨s, ds, hds, rfl⟩ := exists_eq_rootedCycleZMod_mul_prod_of_mem_multiEgsGroup hgK
    change (rootedCycleZMod s * (ds.map evalDelta).prod).firstLevelPerm = 1 at hg1
    rw [firstLevelPerm_mul, firstLevelPerm_prod_evalDelta, mul_one,
      firstLevelPerm_rootedCycleZMod] at hg1
    rw [zmod_eq_zero_of_finCycle_pow_eq_one hg1, rootedCycleZMod_zero, one_mul]
    refine Subgroup.list_prod_mem _ fun x hx ↦ ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact Subgroup.subset_closure ⟨d.1, d.2.1, d.2.2, hds d hd, rfl⟩
  · rintro g ⟨k, j, v, hv, rfl⟩
    exact mem_levelStabilizer_one_iff.mpr
      ⟨(multiEgsGroup E).mul_mem
        ((multiEgsGroup E).mul_mem ((multiEgsGroup E).pow_mem (rootedCycle_mem_multiEgsGroup E) _)
          (directedAutomorphism_mem_multiEgsGroup hv))
        ((multiEgsGroup E).inv_mem ((multiEgsGroup E).pow_mem (rootedCycle_mem_multiEgsGroup E) _)),
        firstLevelPerm_conj_rootedCycle_pow_directedAutomorphism k.val j v⟩

private theorem ggsConj_eq_fin_mod (e : Fin (p - 1) → ZMod p) (z : ℤ) :
    ∃ j : Fin p, ggsConj e z = ggsConj e j.val := by
  refine ⟨⟨(z : ZMod p).val, (z : ZMod p).val_lt⟩, ?_⟩
  have hpow : rootedCycle p ^ z = rootedCycle p ^ (((z : ZMod p).val : ℕ) : ℤ) := by
    rw [← rootedCycleZMod_intCast, rootedCycleZMod_def, zpow_natCast]
  rw [ggsConj_def, ggsConj_def, hpow]

/-- Every element $h \in \mathrm{St}_G(1)$ of `ggsGroup e` can be written as a product of
generators `ggsConj e j.val` with $j \in \mathrm{Fin}\,p$. -/
theorem exists_eq_prod_ggsConj_of_mem_levelStabilizer_one_ggsGroup
    {e : Fin (p - 1) → ZMod p} {h : TreeAut (Fin p)}
    (hh : h ∈ levelStabilizer (ggsGroup e) 1) :
    ∃ js : List (Fin p), h = (js.map fun j : Fin p ↦ ggsConj e j.val).prod := by
  obtain ⟨hhG, hh1⟩ := mem_levelStabilizer_one_iff.mp hh
  rw [← multiGgsGroup_span_singleton, multiGgsGroup_def] at hhG
  obtain ⟨s, ds, hds, rfl⟩ := exists_eq_rootedCycleZMod_mul_prod_of_mem_multiEgsGroup hhG
  change (rootedCycleZMod s * (ds.map evalDelta).prod).firstLevelPerm = 1 at hh1
  rw [firstLevelPerm_mul, firstLevelPerm_prod_evalDelta, mul_one,
    firstLevelPerm_rootedCycleZMod] at hh1
  rw [zmod_eq_zero_of_finCycle_pow_eq_one hh1, rootedCycleZMod_zero, one_mul]
  change ∃ js : List (Fin p), (ds.map evalDelta).prod = _; clear hh hhG hh1
  induction ds with
  | nil => exact ⟨[], rfl⟩
  | cons d rest ih =>
    obtain ⟨js_rest, hrest⟩ := ih fun d' hd' ↦ hds d' (List.mem_cons_of_mem d hd')
    have hd_mem := hds d List.mem_cons_self
    by_cases hj : d.2.1 = lastRay p
    · simp only [hj, ↓reduceIte, Submodule.mem_span_singleton] at hd_mem
      obtain ⟨c, hc⟩ := hd_mem
      have hd_eq : evalDelta d =
          ((List.replicate c.val d.1).map fun j : Fin p ↦ ggsConj e j.val).prod := by
        rw [List.map_replicate, List.prod_replicate, evalDelta, hj, ← hc,
          directedAutomorphism_smul, ggsConj_def, zpow_natCast]
        exact map_pow (MulAut.conj (rootedCycle p ^ d.1.val)) _ c.val
      exact ⟨List.replicate c.val d.1 ++ js_rest,
        by rw [List.map_cons, List.prod_cons, hd_eq, hrest, List.map_append, List.prod_append]⟩
    · simp only [hj, ↓reduceIte, Submodule.mem_bot] at hd_mem
      exact ⟨js_rest, by rw [List.map_cons, List.prod_cons]; simp [evalDelta, hd_mem, hrest]⟩

/-- The first-level stabilizer $\mathrm{St}_G(1)$ of `ggsGroup e` equals the subgroup generated by
`{ggsConj e j.val | j : Fin p}`. -/
theorem levelStabilizer_one_ggsGroup_eq_closure_ggsConj (e : Fin (p - 1) → ZMod p) :
    levelStabilizer (ggsGroup e) 1 =
      Subgroup.closure {g | ∃ j : Fin p, g = ggsConj e j.val} := by
  refine le_antisymm (fun h hh ↦ ?_) (Subgroup.closure_le _ |>.mpr ?_)
  · obtain ⟨js, rfl⟩ := exists_eq_prod_ggsConj_of_mem_levelStabilizer_one_ggsGroup hh
    refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
    exact Subgroup.subset_closure ⟨j, rfl⟩
  · rintro g ⟨j, rfl⟩
    exact ggsConj_mem_levelStabilizer_one e j.val

end GgsConjAndNormalForm

/-! ### 3. Sufficiency of Zero-Sum Condition for Periodicity (`IsPGroup p`) -/

private theorem restrictLetter_pow_of_mem_levelStabilizer_one {p : ℕ} {g : TreeAut (Fin p)}
    (hg : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1) (k : ℕ) (x : Fin p) :
    (g ^ k).restrictLetter x = g.restrictLetter x ^ k := by
  have hg1 : g.firstLevelPerm = 1 := (mem_levelStabilizer_one_iff.mp hg).2
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, restrictLetter_mul, hg1, Equiv.Perm.one_apply, ih, pow_succ]

private theorem exists_pow_pow_eq_one_of_restrictLetter {p : ℕ} {g : TreeAut (Fin p)}
    (hg : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1)
    (hsec : ∀ x : Fin p, ∃ r : ℕ, g.restrictLetter x ^ p ^ r = 1) :
    ∃ R : ℕ, g ^ p ^ R = 1 := by
  choose r hr using hsec
  refine ⟨Finset.univ.sup r, ?_⟩
  have hpow1 : (g ^ p ^ Finset.univ.sup r).firstLevelPerm = 1 := by
    rw [firstLevelPerm_pow, (mem_levelStabilizer_one_iff.mp hg).2, one_pow]
  rw [← wreathMk_firstLevelPerm_restrictLetter (g ^ p ^ Finset.univ.sup r), hpow1]
  suffices hfun : (g ^ p ^ Finset.univ.sup r).restrictLetter = 1 by rw [hfun, wreathMk_one]
  funext x
  rw [Pi.one_apply, restrictLetter_pow_of_mem_levelStabilizer_one hg,
    ← Nat.add_sub_of_le (Finset.le_sup (Finset.mem_univ x)), pow_add, pow_mul, hr x, one_pow]

private theorem perm_finRange_of_injective {p : ℕ} {f : Fin p → Fin p} (hf : Function.Injective f) :
    ((List.finRange p).reverse.map f).Perm (List.finRange p) := by
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  have hnodup := (List.nodup_reverse.mpr (List.nodup_finRange p)).map hf
  refine (List.perm_ext_iff_of_nodup hnodup (List.nodup_finRange p)).mpr fun y ↦ ?_
  simp only [List.mem_finRange, iff_true, List.mem_map, List.mem_reverse]
  obtain ⟨k, rfl⟩ := hbij.2 y
  exact ⟨k, trivial, rfl⟩

section SufficiencyHelpers

variable {p : ℕ} [NeZero p]

private theorem sum_dite_cyclicShiftIdx (c : Fin p) (v : Fin (p - 1) → ZMod p) :
    (∑ x : Fin p, if hx : x = c then (0 : ZMod p) else v (cyclicShiftIdx hx)) =
      ∑ i : Fin (p - 1), v i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  simp only [↓reduceDIte, zero_add]
  refine Finset.sum_bij (fun x hx ↦ cyclicShiftIdx (Finset.ne_of_mem_erase hx))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun x hx ↦ by simp [Finset.ne_of_mem_erase hx])
  · intro x₁ hx₁ x₂ hx₂ heq
    have hpos₁ : 0 < (x₁ - c).val := Nat.pos_of_ne_zero fun hv ↦
      sub_ne_zero.mpr (Finset.ne_of_mem_erase hx₁) (Fin.ext hv)
    have hpos₂ : 0 < (x₂ - c).val := Nat.pos_of_ne_zero fun hv ↦
      sub_ne_zero.mpr (Finset.ne_of_mem_erase hx₂) (Fin.ext hv)
    have hval := congrArg Fin.val heq
    rw [val_cyclicShiftIdx, val_cyclicShiftIdx] at hval
    have hsub_eq : (x₁ - c).val = (x₂ - c).val := by omega
    exact sub_left_inj.mp (Fin.ext hsub_eq)
  · intro b _
    let δ : Fin p := ⟨b.val + 1, by omega⟩
    have hne : c + δ ≠ c := fun h ↦ Nat.succ_ne_zero b.val (congrArg Fin.val (add_eq_left.mp h))
    refine ⟨c + δ, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, Fin.ext ?_⟩
    rw [val_cyclicShiftIdx, add_sub_cancel_left]
    change (b.val + 1) - 1 = b.val; omega

private def sectionDecomp (x : Fin p) :
    List (DeltaEntry p) → ZMod p × List (DeltaEntry p)
  | [] => (0, [])
  | d :: rest =>
    let res := sectionDecomp x rest
    if hx : x = d.2.1 + d.1 then (res.1, (-(res.1.val : Fin p), d.2.1, d.2.2) :: res.2)
    else (d.2.2 (cyclicShiftIdx hx) + res.1, res.2)

private theorem restrictLetter_prod_evalDelta_eq_sectionDecomp (x : Fin p)
    (ds : List (DeltaEntry p)) :
    (ds.map evalDelta).prod.restrictLetter x =
      rootedCycleZMod (sectionDecomp x ds).1 * ((sectionDecomp x ds).2.map evalDelta).prod := by
  induction ds with
  | nil => simp [sectionDecomp]
  | cons d rest ih =>
    rw [List.map_cons, List.prod_cons, restrictLetter_mul, firstLevelPerm_prod_evalDelta,
      Equiv.Perm.one_apply, ih]
    dsimp only [sectionDecomp]
    split_ifs with hx
    · have hsec : (evalDelta d).restrictLetter x = evalDelta (0, d.2.1, d.2.2) := by
        have hx' : x = d.2.1 + (d.1.val : Fin p) := by rwa [Fin.cast_val_eq_self]
        rw [hx', evalDelta, restrictLetter_conj_rootedCycle_pow_directedAutomorphism_self]
        simp [evalDelta]
      have hcomm :
          evalDelta (0, d.2.1, d.2.2) * rootedCycleZMod (sectionDecomp x rest).1 =
            rootedCycleZMod (sectionDecomp x rest).1 *
              evalDelta (-((sectionDecomp x rest).1.val : Fin p), d.2.1, d.2.2) := by
        simpa [shiftDelta] using prod_evalDelta_mul_rootedCycleZMod (p := p) [(0, d.2.1, d.2.2)]
          (sectionDecomp x rest).1
      rw [hsec, List.map_cons, List.prod_cons, ← mul_assoc, hcomm, mul_assoc]
    · have hx' : x ≠ d.2.1 + (d.1.val : Fin p) := by rwa [Fin.cast_val_eq_self]
      have hidx : cyclicShiftIdx hx' = cyclicShiftIdx hx := by ext; simp [Fin.cast_val_eq_self]
      rw [evalDelta, restrictLetter_conj_rootedCycle_pow_directedAutomorphism_of_ne d.1.val hx',
        hidx, rootedCycleZMod_add, mul_assoc]

private theorem mem_sectionDecomp_subspace
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)} (x : Fin p)
    {ds : List (DeltaEntry p)} (hds : ∀ d ∈ ds, d.2.2 ∈ E d.2.1) :
    ∀ d ∈ (sectionDecomp x ds).2, d.2.2 ∈ E d.2.1 := by
  induction ds with
  | nil => simp [sectionDecomp]
  | cons d rest ih =>
    intro d' hd'
    dsimp only [sectionDecomp] at hd'
    split_ifs at hd' with hx
    · rcases List.mem_cons.mp hd' with rfl | hd'
      · exact hds d List.mem_cons_self
      · exact ih (fun y hy ↦ hds y (List.mem_cons_of_mem d hy)) d' hd'
    · exact ih (fun y hy ↦ hds y (List.mem_cons_of_mem d hy)) d' hd'

private theorem length_sectionDecomp_eq_countP (x : Fin p) (ds : List (DeltaEntry p)) :
    (sectionDecomp x ds).2.length = ds.countP (fun d ↦ decide (x = d.2.1 + d.1)) := by
  induction ds with
  | nil => simp [sectionDecomp]
  | cons d rest ih =>
    dsimp only [sectionDecomp]; rw [List.countP_cons, ← ih]
    by_cases hx : x = d.2.1 + d.1 <;> simp [hx]

private theorem length_sectionDecomp_le (x : Fin p) (ds : List (DeltaEntry p)) :
    (sectionDecomp x ds).2.length ≤ ds.length :=
  length_sectionDecomp_eq_countP x ds ▸ List.countP_le_length

private theorem forall_eq_of_length_sectionDecomp_eq {x : Fin p} {ds : List (DeltaEntry p)}
    (hlen : (sectionDecomp x ds).2.length = ds.length) : ∀ d ∈ ds, x = d.2.1 + d.1 := by
  rw [length_sectionDecomp_eq_countP, List.countP_eq_length] at hlen
  exact fun d hd ↦ of_decide_eq_true (hlen d hd)

private theorem sectionDecomp_of_forall_eq {x : Fin p} {ds : List (DeltaEntry p)}
    (hall : ∀ d ∈ ds, x = d.2.1 + d.1) :
    sectionDecomp x ds = (0, ds.map fun d ↦ (0, d.2.1, d.2.2)) := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    dsimp only [sectionDecomp]; rw [ih fun d' hd' ↦ hall d' (List.mem_cons_of_mem d hd')]
    simp [hall d List.mem_cons_self]

private theorem sectionDecomp_snd_eq_nil_of_forall_ne {x : Fin p} {ds : List (DeltaEntry p)}
    (hne : ∀ d ∈ ds, x ≠ d.2.1 + d.1) : (sectionDecomp x ds).2 = [] := by
  rw [← List.length_eq_zero_iff, length_sectionDecomp_eq_countP, List.countP_eq_zero]
  exact fun d hd ↦ by simp [hne d hd]

private theorem sum_length_sectionDecomp (ds : List (DeltaEntry p)) :
    (∑ x : Fin p, (sectionDecomp x ds).2.length) = ds.length := by
  induction ds with
  | nil => simp [sectionDecomp]
  | cons d rest ih =>
    have hstep : ∀ x : Fin p, (sectionDecomp x (d :: rest)).2.length =
        (if x = d.2.1 + d.1 then 1 else 0) + (sectionDecomp x rest).2.length := fun x ↦ by
      dsimp only [sectionDecomp]; split_ifs <;> simp [Nat.add_comm]
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ih,
      List.length_cons, Nat.add_comm]

private theorem sum_fst_sectionDecomp_eq_zero
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (hE : ∀ j : Fin p, E j ≤ zeroSumHyperplane p)
    {ds : List (DeltaEntry p)} (hds : ∀ d ∈ ds, d.2.2 ∈ E d.2.1) :
    (∑ x : Fin p, (sectionDecomp x ds).1) = 0 := by
  induction ds with
  | nil => simp [sectionDecomp]
  | cons d rest ih =>
    have hstep : ∀ x : Fin p, (sectionDecomp x (d :: rest)).1 =
        (if hx : x = d.2.1 + d.1 then (0 : ZMod p) else d.2.2 (cyclicShiftIdx hx)) +
          (sectionDecomp x rest).1 := fun x ↦ by
      dsimp only [sectionDecomp]; split_ifs <;> simp
    have hd0 : ∑ i : Fin (p - 1), d.2.2 i = 0 :=
      mem_zeroSumHyperplane_iff.mp (hE d.2.1 (hds d List.mem_cons_self))
    simp_rw [hstep, Finset.sum_add_distrib, sum_dite_cyclicShiftIdx, hd0, zero_add]
    exact ih fun y hy ↦ hds y (List.mem_cons_of_mem d hy)

private theorem exists_prod_sectionDecomp_eq
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    {ds : List (DeltaEntry p)} (hds : ∀ d ∈ ds, d.2.2 ∈ E d.2.1) (ys : List (Fin p)) :
    ∃ cs : List (DeltaEntry p),
      cs.length = (ys.map fun y ↦ (sectionDecomp y ds).2.length).sum ∧
      (∀ d ∈ cs, d.2.2 ∈ E d.2.1) ∧
      (ys.map fun y ↦ (ds.map evalDelta).prod.restrictLetter y).prod =
        rootedCycleZMod (ys.map fun y ↦ (sectionDecomp y ds).1).sum * (cs.map evalDelta).prod := by
  induction ys with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons y rest ih =>
    obtain ⟨cs, hlen, hmem, hprod⟩ := ih
    let sRest := (rest.map fun z ↦ (sectionDecomp z ds).1).sum
    refine ⟨shiftDelta (-(sRest.val : ℤ)) (sectionDecomp y ds).2 ++ cs, ?_, fun d hd ↦ ?_, ?_⟩
    · simp [shiftDelta, hlen]
    · rcases List.mem_append.mp hd with hd₁ | hd₂
      · exact mem_shiftDelta_subspace _ (mem_sectionDecomp_subspace y hds) d hd₁
      · exact hmem d hd₂
    · rw [List.map_cons, List.prod_cons, hprod, restrictLetter_prod_evalDelta_eq_sectionDecomp,
        List.map_cons, List.sum_cons, List.map_append, List.prod_append, mul_assoc,
        ← mul_assoc ((sectionDecomp y ds).2.map evalDelta).prod,
        prod_evalDelta_mul_rootedCycleZMod]
      simp only [sRest, ← mul_assoc, ← rootedCycleZMod_add]

end SufficiencyHelpers

section SufficiencyPrime

variable {p : ℕ} [Fact p.Prime]

private theorem affineMulShift_injective (x : Fin p) {s : ZMod p} (hs : s ≠ 0) :
    Function.Injective (fun k : Fin p ↦ x + ((k.1 * s.val : ℕ) : Fin p)) := by
  intro k₁ k₂ hk
  have hmod : (k₁.1 * s.val) % p = (k₂.1 * s.val) % p := by
    simpa only [Fin.val_natCast] using congrArg Fin.val (add_left_cancel hk)
  have hz : ((k₁.1 * s.val : ℕ) : ZMod p) = ((k₂.1 * s.val : ℕ) : ZMod p) := by
    simpa only [ZMod.natCast_mod] using congrArg (Nat.cast (R := ZMod p)) hmod
  rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val] at hz
  have hk_val := congrArg ZMod.val (mul_right_cancel₀ hs hz)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt k₁.2, Nat.mod_eq_of_lt k₂.2] at hk_val
  exact Fin.ext hk_val

private theorem pow_pow_eq_one_normalForm
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (hE : ∀ j : Fin p, E j ≤ zeroSumHyperplane p) :
    ∀ (m : ℕ) (s : ZMod p) (ds : List (DeltaEntry p)),
      ds.length = m → (∀ d ∈ ds, d.2.2 ∈ E d.2.1) →
        ∃ r : ℕ, (rootedCycleZMod s * (ds.map evalDelta).prod) ^ p ^ r = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hStepA : ∀ (ds : List (DeltaEntry p)),
        ds.length = m → (∀ d ∈ ds, d.2.2 ∈ E d.2.1) →
          ∃ r : ℕ, (ds.map evalDelta).prod ^ p ^ r = 1 := by
      intro ds hlen hds
      rcases ds with _ | ⟨d₀, ds_tail⟩
      · exact ⟨0, by simp⟩
      · set ds := d₀ :: ds_tail
        have hP_st := prod_evalDelta_mem_levelStabilizer_one ds
        by_cases hall_lt : ∀ x : Fin p, (sectionDecomp x ds).2.length < m
        · refine exists_pow_pow_eq_one_of_restrictLetter hP_st fun x ↦ ?_
          rw [restrictLetter_prod_evalDelta_eq_sectionDecomp]
          exact ih _ (hall_lt x) _ _ rfl (mem_sectionDecomp_subspace x hds)
        · push Not at hall_lt
          obtain ⟨x₀, hx₀_ge⟩ := hall_lt
          have hall_x₀ : ∀ d ∈ ds, x₀ = d.2.1 + d.1 :=
            forall_eq_of_length_sectionDecomp_eq
              (le_antisymm (length_sectionDecomp_le x₀ ds) (hlen ▸ hx₀_ge))
          refine exists_pow_pow_eq_one_of_restrictLetter hP_st fun x ↦ ?_
          by_cases hxx₀ : x = x₀
          · subst hxx₀
            rw [restrictLetter_prod_evalDelta_eq_sectionDecomp, sectionDecomp_of_forall_eq hall_x₀,
              rootedCycleZMod_zero, one_mul]
            set ds' : List (DeltaEntry p) := ds.map fun d ↦ (0, d.2.1, d.2.2)
            by_cases hsame_j : ∀ d ∈ ds, d.2.1 = d₀.2.1
            · refine ⟨1, ?_⟩
              rw [pow_one]
              refine pow_self_eq_one_of_mem_directedSubgroup
                (Subgroup.list_prod_mem (directedSubgroup d₀.2.1 ⊤) fun g hg ↦ ?_)
              obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hg
              obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
              exact mem_directedSubgroup_iff.mpr
                ⟨d.2.2, Submodule.mem_top, by simp [evalDelta, hsame_j d hd]⟩
            · push Not at hsame_j
              obtain ⟨d₁, hd₁, hd₁_ne⟩ := hsame_j
              have hds'_mem : ∀ d' ∈ ds', d'.2.2 ∈ E d'.2.1 := fun d' hd' ↦ by
                obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hd'
                exact hds d hd
              refine exists_pow_pow_eq_one_of_restrictLetter
                (prod_evalDelta_mem_levelStabilizer_one ds') fun y ↦ ?_
              have hy_lt : (sectionDecomp y ds').2.length < m := by
                have hlen' : ds'.length = m := by rw [List.length_map, hlen]
                refine lt_of_le_of_ne (hlen' ▸ length_sectionDecomp_le y ds') fun heq ↦ ?_
                have hall_y := forall_eq_of_length_sectionDecomp_eq (hlen' ▸ heq)
                have hy₀ := hall_y (0, d₀.2.1, d₀.2.2)
                  (List.mem_map.mpr ⟨d₀, List.mem_cons_self, rfl⟩)
                have hy₁ := hall_y (0, d₁.2.1, d₁.2.2) (List.mem_map.mpr ⟨d₁, hd₁, rfl⟩)
                rw [add_zero] at hy₀ hy₁
                exact hd₁_ne (hy₁.symm.trans hy₀)
              rw [restrictLetter_prod_evalDelta_eq_sectionDecomp]
              exact ih _ hy_lt _ _ rfl (mem_sectionDecomp_subspace y hds'_mem)
          · refine ⟨1, ?_⟩
            have hnil : (sectionDecomp x ds).2 = [] :=
              sectionDecomp_snd_eq_nil_of_forall_ne fun d hd heq ↦
                hxx₀ (heq.trans (hall_x₀ d hd).symm)
            rw [restrictLetter_prod_evalDelta_eq_sectionDecomp, hnil, List.map_nil, List.prod_nil,
              mul_one, pow_one, rootedCycleZMod_pow_self]
    intro s ds hlen hds
    by_cases hs : s = 0
    · subst hs; rw [rootedCycleZMod_zero, one_mul]; exact hStepA ds hlen hds
    · have hP_st := prod_evalDelta_mem_levelStabilizer_one ds
      have hgp_st : (rootedCycleZMod s * (ds.map evalDelta).prod) ^ p ∈
          levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1 := by
        rw [rootedCycleZMod_def]
        exact rootedCycle_pow_mul_pow_self_mem_levelStabilizer_one hP_st s.val
      suffices hex : ∃ R : ℕ, ((rootedCycleZMod s * (ds.map evalDelta).prod) ^ p) ^ p ^ R = 1 by
        obtain ⟨R, hR⟩ := hex
        exact ⟨R + 1, by rw [pow_succ', pow_mul, hR]⟩
      refine exists_pow_pow_eq_one_of_restrictLetter hgp_st fun x ↦ ?_
      let ys : List (Fin p) :=
        (List.finRange p).reverse.map fun k : Fin p ↦ x + ((k.1 * s.val : ℕ) : Fin p)
      have hperm : ys.Perm (List.finRange p) :=
        perm_finRange_of_injective (affineMulShift_injective x hs)
      obtain ⟨cs, hcs_len, hcs_mem, hcs_prod⟩ := exists_prod_sectionDecomp_eq hds ys
      have hsum_zero : (ys.map fun y ↦ (sectionDecomp y ds).1).sum = 0 := by
        rw [(hperm.map fun y ↦ (sectionDecomp y ds).1).sum_eq, ← Fin.sum_univ_def]
        exact sum_fst_sectionDecomp_eq_zero hE hds
      have hcs_m : cs.length = m := by
        rw [hcs_len, (hperm.map fun y ↦ (sectionDecomp y ds).2.length).sum_eq, ← Fin.sum_univ_def,
          sum_length_sectionDecomp, hlen]
      have hsec_eq :
          ((rootedCycleZMod s * (ds.map evalDelta).prod) ^ p).restrictLetter x =
            (cs.map evalDelta).prod := by
        rw [rootedCycleZMod_def, restrictLetter_rootedCycle_pow_mul_pow_self hP_st s.val x]
        have hmap :
            ((List.finRange p).reverse.map fun k : Fin p ↦
              (ds.map evalDelta).prod.restrictLetter (x + ((k.1 * s.val : ℕ) : Fin p))) =
              ys.map fun y ↦ (ds.map evalDelta).prod.restrictLetter y := by
          simp only [ys, List.map_map, Function.comp_def]
        rw [hmap, hcs_prod, hsum_zero, rootedCycleZMod_zero, one_mul]
      rw [hsec_eq]
      exact hStepA cs hcs_m hcs_mem

/-- Sufficiency direction of the periodicity criterion: for prime $p$, if every subspace $E_j$ is
contained in `zeroSumHyperplane p`, then `multiEgsGroup E` is a $p$-group. -/
theorem isPGroup_multiEgsGroup_of_le_zeroSumHyperplane
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (hE : ∀ j : Fin p, E j ≤ zeroSumHyperplane p) :
    IsPGroup p (multiEgsGroup E) := fun g ↦ by
  obtain ⟨s, ds, hds, hg⟩ := exists_eq_rootedCycleZMod_mul_prod_of_mem_multiEgsGroup g.2
  obtain ⟨r, hr⟩ := pow_pow_eq_one_normalForm hE ds.length s ds rfl hds
  exact ⟨r, Subtype.ext (by change g.1 ^ p ^ r = 1; rw [hg]; exact hr)⟩

/-- If every subspace $E_j$ is contained in `zeroSumHyperplane p` over a prime $p$, then
`multiEgsGroup E` is periodic (`IsMulTorsion`). -/
theorem isMulTorsion_multiEgsGroup_of_le_zeroSumHyperplane
    {E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    (hE : ∀ j : Fin p, E j ≤ zeroSumHyperplane p) :
    IsMulTorsion (multiEgsGroup E) :=
  (isPGroup_multiEgsGroup_of_le_zeroSumHyperplane hE).isOfFinOrder (Fact.out : p.Prime).ne_zero

end SufficiencyPrime

/-! ### 4. Section 2: Non-Periodic GGS-Groups and Multi-EGS-Groups -/

section NonPeriodicMain

variable {p : ℕ} [Fact p.Prime]

private theorem prod_restrictLetter_ggsConj_of_notMem (e : Fin (p - 1) → ZMod p) (j : ℤ)
    {ys : List (Fin p)} (hys : lastRay p + (j : Fin p) ∉ ys) :
    (ys.map fun y ↦ (ggsConj e j).restrictLetter y).prod =
      rootedCycleZMod
        ((ys.map fun y ↦
          if hy : y = lastRay p + (j : Fin p) then (0 : ZMod p)
          else e (cyclicShiftIdx hy)).sum) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hy_ne : y ≠ lastRay p + (j : Fin p) := fun h ↦ hys (h ▸ List.mem_cons_self)
    rw [List.map_cons, List.prod_cons, ih fun h ↦ hys (List.mem_cons_of_mem y h),
      restrictLetter_ggsConj_of_ne e j hy_ne, List.map_cons, List.sum_cons]
    simp only [hy_ne, ↓reduceDIte, rootedCycleZMod_add]

private theorem restrictLetter_zero_rootedCycle_pow_mul_ggsConj_pow_self
    {e : Fin (p - 1) → ZMod p} (hs : ∑ i : Fin (p - 1), e i ≠ 0) (j : ℤ) :
    ∃ s : Fin p,
      ((rootedCycle p ^ (∑ i : Fin (p - 1), e i).val * ggsConj e j) ^ p).restrictLetter 0 =
        rootedCycle p ^ (∑ i : Fin (p - 1), e i).val * ggsConj e s.val := by
  set sumE := ∑ i : Fin (p - 1), e i
  have hc_st : ggsConj e j ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1 :=
    levelStabilizer_mono le_top 1 (ggsConj_mem_levelStabilizer_one e j)
  rw [restrictLetter_rootedCycle_pow_mul_pow_self hc_st sumE.val 0]
  let ys : List (Fin p) :=
    (List.finRange p).reverse.map fun k : Fin p ↦ 0 + ((k.1 * sumE.val : ℕ) : Fin p)
  have hperm : ys.Perm (List.finRange p) :=
    perm_finRange_of_injective (affineMulShift_injective 0 hs)
  have hnodup : ys.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange p)
  let y₀ : Fin p := lastRay p + (j : Fin p)
  obtain ⟨ys₁, ys₂, hys_eq⟩ := List.mem_iff_append.mp (hperm.mem_iff.mpr (List.mem_finRange y₀))
  rw [hys_eq, List.nodup_append] at hnodup
  obtain ⟨_, hnodup_cons, hdisj⟩ := hnodup
  have hy₀_not₁ : y₀ ∉ ys₁ := fun h₁ ↦ hdisj y₀ h₁ y₀ List.mem_cons_self rfl
  have hy₀_not₂ : y₀ ∉ ys₂ := (List.nodup_cons.mp hnodup_cons).1
  let w : Fin p → ZMod p := fun y ↦ if hy : y = y₀ then 0 else e (cyclicShiftIdx hy)
  let f₁ : ZMod p := (ys₁.map w).sum
  let f₂ : ZMod p := (ys₂.map w).sum
  have hf_sum : f₁ + f₂ = sumE := by
    have hw₀ : w y₀ = 0 := by simp [w]
    have htot : (ys.map w).sum = f₁ + f₂ := by
      rw [hys_eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hw₀, zero_add]
    rw [← htot, (hperm.map w).sum_eq, ← Fin.sum_univ_def]
    exact sum_dite_cyclicShiftIdx y₀ e
  obtain ⟨s, hs_eq⟩ := ggsConj_eq_fin_mod e (-(f₂.val : ℤ))
  refine ⟨s, ?_⟩
  have hrew :
      ((List.finRange p).reverse.map fun k : Fin p ↦
        (ggsConj e j).restrictLetter (0 + ((k.1 * sumE.val : ℕ) : Fin p))).prod =
        (ys.map fun y ↦ (ggsConj e j).restrictLetter y).prod := by
    simp only [ys, List.map_map, Function.comp_def]
  rw [hrew, hys_eq, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
    prod_restrictLetter_ggsConj_of_notMem e j hy₀_not₁,
    prod_restrictLetter_ggsConj_of_notMem e j hy₀_not₂, restrictLetter_ggsConj_self e j]
  change rootedCycleZMod f₁ * (directedAutomorphism (lastRay p) e * rootedCycleZMod f₂) =
    rootedCycle p ^ sumE.val * ggsConj e s.val
  have hconj : directedAutomorphism (lastRay p) e * rootedCycleZMod f₂ =
      rootedCycleZMod f₂ * ggsConj e (-(f₂.val : ℤ)) := by
    have hf₂_zpow : rootedCycleZMod f₂ = rootedCycle p ^ (f₂.val : ℤ) := by
      rw [rootedCycleZMod_def, zpow_natCast]
    rw [ggsConj_def, zpow_neg, hf₂_zpow]; group
  rw [hconj, ← mul_assoc, ← rootedCycleZMod_add, hf_sum, rootedCycleZMod_def, hs_eq]

private theorem orderOf_congruenceQuotient_rootedCycle_pow_mul_ggsConj_fin_ge
    {e : Fin (p - 1) → ZMod p} (hs : ∑ i : Fin (p - 1), e i ≠ 0) (j : Fin p) {n : ℕ}
    (hn : 1 ≤ n) :
    p ^ n ≤ orderOf (congruenceQuotientMk (ggsGroup e) n
      ⟨rootedCycle p ^ (∑ i : Fin (p - 1), e i).val * ggsConj e j.val,
        rootedCycle_pow_mul_ggsConj_mem_ggsGroup e _ j.val⟩) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k generalizing j with
  | zero =>
    change p ^ 1 ≤ _
    set x := (∑ i : Fin (p - 1), e i).val
    let q₁ := congruenceQuotientMk (ggsGroup e) 1
      ⟨rootedCycle p ^ x * ggsConj e j.val, rootedCycle_pow_mul_ggsConj_mem_ggsGroup e x j.val⟩
    have hq₁_pow : q₁ ^ p = 1 := by
      have hexp := Monoid.pow_exponent_eq_one q₁
      rwa [exponent_congruenceQuotient_ggsGroup_one e] at hexp
    have hq₁_ne : q₁ ≠ 1 := by
      rw [Ne, congruenceQuotientMk_eq_one_iff, mem_levelStabilizer_one_iff]
      rintro ⟨-, hperm⟩
      change (rootedCycle p ^ x * ggsConj e j.val).firstLevelPerm = 1 at hperm
      rw [firstLevelPerm_mul, firstLevelPerm_ggsConj, mul_one, firstLevelPerm_pow,
        firstLevelPerm_rootedCycle, ← orderOf_dvd_iff_pow_eq_one, orderOf_finCycle] at hperm
      exact hs ((ZMod.val_eq_zero _).mp
        (Nat.eq_zero_of_dvd_of_lt hperm (∑ i : Fin (p - 1), e i).val_lt))
    rw [pow_one, orderOf_eq_prime hq₁_pow hq₁_ne]
  | succ k ih =>
    set m := 1 + k
    set x := (∑ i : Fin (p - 1), e i).val
    set u := rootedCycle p ^ x * ggsConj e j.val
    have huG : u ∈ ggsGroup e := rootedCycle_pow_mul_ggsConj_mem_ggsGroup e x j.val
    let q := congruenceQuotientMk (ggsGroup e) (m + 1) ⟨u, huG⟩
    have hup_st : u ^ p ∈ levelStabilizer (ggsGroup e) 1 := by
      have htop := rootedCycle_pow_mul_pow_self_mem_levelStabilizer_one
        (levelStabilizer_mono le_top 1 (ggsConj_mem_levelStabilizer_one e j.val)) x
      exact mem_levelStabilizer_one_iff.mpr
        ⟨(ggsGroup e).pow_mem huG p, (mem_levelStabilizer_one_iff.mp htop).2⟩
    obtain ⟨s, hsec⟩ := restrictLetter_zero_rootedCycle_pow_mul_ggsConj_pow_self hs j.val
    let usSub : ggsGroup e :=
      ⟨rootedCycle p ^ x * ggsConj e s.val, rootedCycle_pow_mul_ggsConj_mem_ggsGroup e x s.val⟩
    have hord_le : orderOf (congruenceQuotientMk (ggsGroup e) m usSub) ≤ p ^ m :=
      (Nat.le_of_dvd (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
        (Monoid.order_dvd_exponent _)).trans (exponent_congruenceQuotient_ggsGroup_le_pow e m)
    have hord_eq : orderOf (congruenceQuotientMk (ggsGroup e) m
        ⟨(u ^ p).restrictLetter 0, (isSelfSimilar_ggsGroup e) (u ^ p) hup_st.1 [0]⟩) = p ^ m := by
      rw [show (⟨(u ^ p).restrictLetter 0, (isSelfSimilar_ggsGroup e) (u ^ p) hup_st.1 [0]⟩ :
        ggsGroup e) = usSub from Subtype.ext hsec]
      exact le_antisymm hord_le (ih s (Nat.le_add_right 1 k))
    have hdvd_qp : p ^ m ∣ orderOf (q ^ p) := by
      have hdvd :=
        (isSelfSimilar_ggsGroup e).orderOf_congruenceQuotient_restrictLetter_dvd hup_st 0 m
      have hqp_eq : congruenceQuotientMk (ggsGroup e) (m + 1) ⟨u ^ p, hup_st.1⟩ = q ^ p :=
        (map_pow (congruenceQuotientMk (ggsGroup e) (m + 1)) ⟨u, huG⟩ p).symm
      rwa [hord_eq, hqp_eq] at hdvd
    have hp_dvd_qp : p ∣ orderOf (q ^ p) := (dvd_pow_self p (by omega)).trans hdvd_qp
    have hqp_dvd_q : orderOf (q ^ p) ∣ orderOf q :=
      orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])
    obtain ⟨t, ht⟩ := hp_dvd_qp.trans hqp_dvd_q
    have hqp_dvd_t : orderOf (q ^ p) ∣ t :=
      orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, ← ht, pow_orderOf_eq_one])
    have hdvd_succ : p ^ (m + 1) ∣ orderOf q := by
      rw [pow_succ', ht]; exact Nat.mul_dvd_mul_left p (hdvd_qp.trans hqp_dvd_t)
    exact Nat.le_of_dvd (orderOf_pos q) hdvd_succ

/-- If $\sum_i e_i \ne 0$, then for every $j \in \mathbb{Z}$ and $n \ge 1$, the class of
`rootedCycle p ^ (∑ i, e i).val * ggsConj e j` in `CongruenceQuotient (ggsGroup e) n` has order at
least $p^n$. -/
theorem orderOf_congruenceQuotient_rootedCycle_pow_mul_ggsConj_ge_of_sum_ne_zero
    {e : Fin (p - 1) → ZMod p} (hs : ∑ i : Fin (p - 1), e i ≠ 0) (j : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    p ^ n ≤ orderOf (congruenceQuotientMk (ggsGroup e) n
      ⟨rootedCycle p ^ (∑ i : Fin (p - 1), e i).val * ggsConj e j,
        rootedCycle_pow_mul_ggsConj_mem_ggsGroup e _ j⟩) := by
  obtain ⟨j', hj'⟩ := ggsConj_eq_fin_mod e j
  rw [show (⟨rootedCycle p ^ (∑ i : Fin (p - 1), e i).val * ggsConj e j,
      rootedCycle_pow_mul_ggsConj_mem_ggsGroup e _ j⟩ : ggsGroup e) =
    ⟨rootedCycle p ^ (∑ i : Fin (p - 1), e i).val * ggsConj e j'.val,
      rootedCycle_pow_mul_ggsConj_mem_ggsGroup e _ j'.val⟩ from
    Subtype.ext (congrArg (rootedCycle p ^ (∑ i : Fin (p - 1), e i).val * ·) hj')]
  exact orderOf_congruenceQuotient_rootedCycle_pow_mul_ggsConj_fin_ge hs j' hn

/-- Whenever $\sum_i e_i \ne 0$ over a prime $p$, every element
`rootedCycle p ^ (∑ i, e i).val * ggsConj e j` has infinite order in `TreeAut (Fin p)`. -/
theorem not_isOfFinOrder_of_sum_ne_zero {e : Fin (p - 1) → ZMod p}
    (hs : ∑ i : Fin (p - 1), e i ≠ 0) (j : ℤ) :
    ¬ IsOfFinOrder (rootedCycle p ^ (∑ i : Fin (p - 1), e i).val * ggsConj e j) := by
  intro hfin
  obtain ⟨m, hm_pos, hm_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  let q := congruenceQuotientMk (ggsGroup e) m
    ⟨rootedCycle p ^ (∑ i : Fin (p - 1), e i).val * ggsConj e j,
      rootedCycle_pow_mul_ggsConj_mem_ggsGroup e _ j⟩
  have hge := orderOf_congruenceQuotient_rootedCycle_pow_mul_ggsConj_ge_of_sum_ne_zero hs j hm_pos
  have hqm : q ^ m = 1 :=
    congruenceQuotientMk_pow_eq_one_iff.mpr (hm_pow.symm ▸ (levelStabilizer (ggsGroup e) m).one_mem)
  have hle : orderOf q ≤ m := Nat.le_of_dvd hm_pos (orderOf_dvd_of_pow_eq_one hqm)
  exact Nat.not_lt.mpr
    ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le m).trans (hge.trans hle)) Nat.lt_two_pow_self

private theorem not_isMulTorsion_ggsGroup_of_sum_ne_zero {e : Fin (p - 1) → ZMod p}
    (hs : ∑ i : Fin (p - 1), e i ≠ 0) : ¬ IsMulTorsion (ggsGroup e) := fun htor ↦
  not_isOfFinOrder_of_sum_ne_zero hs 0
    ((ggsGroup e).subtype.isOfFinOrder (htor ⟨_, rootedCycle_pow_mul_ggsConj_mem_ggsGroup e _ 0⟩))

/-- Periodicity characterization for GGS-groups: for prime $p$ and $e \ne 0$, `ggsGroup e` is
periodic (`IsMulTorsion`) if and only if $\sum_i e_i = 0$. -/
theorem isMulTorsion_ggsGroup_iff {e : Fin (p - 1) → ZMod p} (he : e ≠ 0) :
    IsMulTorsion (ggsGroup e) ↔ ∑ i : Fin (p - 1), e i = 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hs : ∑ i : Fin (2 - 1), e i ≠ 0 := fun hsum ↦ he <| funext fun i ↦ by
      change ∑ k : Fin 1, e k = 0 at hsum; rw [Fin.sum_univ_one] at hsum
      rw [show i = (0 : Fin 1) from Fin.ext (by omega), hsum, Pi.zero_apply]
    exact iff_of_false (not_isMulTorsion_ggsGroup_of_sum_ne_zero hs) hs
  · refine ⟨fun htor ↦ by_contra fun hs ↦ not_isMulTorsion_ggsGroup_of_sum_ne_zero hs htor,
      fun hs ↦ ?_⟩
    rw [← multiGgsGroup_span_singleton, multiGgsGroup_def]
    refine isMulTorsion_multiEgsGroup_of_le_zeroSumHyperplane fun j ↦ ?_
    split_ifs
    · rwa [Submodule.span_singleton_le_iff_mem, mem_zeroSumHyperplane_iff]
    · exact bot_le

/-- Periodicity characterization of `multiEgsGroup E`: for prime $p$, `multiEgsGroup E` is periodic
(`IsMulTorsion`) if and only if $E_j \le \mathrm{zeroSumHyperplane}(p)$ for every $j$. -/
theorem isMulTorsion_multiEgsGroup_iff
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    IsMulTorsion (multiEgsGroup E) ↔ ∀ j : Fin p, E j ≤ zeroSumHyperplane p := by
  refine ⟨fun htor j v hv ↦ ?_, isMulTorsion_multiEgsGroup_of_le_zeroSumHyperplane⟩
  rw [mem_zeroSumHyperplane_iff]; by_contra hs
  let H := Subgroup.closure ({rootedCycle p, directedAutomorphism j v} : Set (TreeAut (Fin p)))
  have hHK : H ≤ multiEgsGroup E := Subgroup.closure_le _ |>.mpr fun g hg ↦ by
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact rootedCycle_mem_multiEgsGroup E
    · exact Set.mem_singleton_iff.mp hg' ▸ directedAutomorphism_mem_multiEgsGroup hv
  let eEquiv : H ≃* ggsGroup v :=
    ((MulAut.conj (mapList (finCycle p ^ (lastRay p - j).val))).subgroupMap H).trans
      (MulEquiv.subgroupCongr (map_conj_rayShift_closure_eq_ggsGroup j v))
  refine not_isMulTorsion_ggsGroup_of_sum_ne_zero hs fun g ↦ ?_
  let hK : multiEgsGroup E := ⟨(eEquiv.symm g).1, hHK (eEquiv.symm g).2⟩
  simpa using eEquiv.toMonoidHom.isOfFinOrder
    (Submonoid.isOfFinOrder_coe.mp ((multiEgsGroup E).subtype.isOfFinOrder (htor hK)))

/-- For prime $p$, `multiEgsGroup E` is a $p$-group (`IsPGroup p`) if and only if
$E_j \le \mathrm{zeroSumHyperplane}(p)$ for every $j$. -/
theorem isPGroup_multiEgsGroup_iff
    (E : Fin p → Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    IsPGroup p (multiEgsGroup E) ↔ ∀ j : Fin p, E j ≤ zeroSumHyperplane p :=
  ⟨fun hP ↦ (isMulTorsion_multiEgsGroup_iff E).mp
      (hP.isOfFinOrder (Fact.out : p.Prime).ne_zero),
    isPGroup_multiEgsGroup_of_le_zeroSumHyperplane⟩

/-- For a non-periodic GGS-group `ggsGroup e` ($e \ne 0$, $\neg\mathrm{IsMulTorsion}$), letting
$x \in \{0, \dots, p - 1\}$ represent $\sum_i e_i$ in $\mathbb{F}_p$, every element $a^x c_j$ with
$j < p$ has order at least $p^n$ in the depth-$n$ congruence quotient ($n \ge 1$). -/
theorem orderOf_congruenceQuotient_rootedCycle_pow_mul_ggsConj_ge
    {e : Fin (p - 1) → ZMod p} (he : e ≠ 0) (hnp : ¬ IsMulTorsion (ggsGroup e)) {x : ℕ}
    (hx_lt : x < p) (hx_mod : (x : ZMod p) = ∑ i : Fin (p - 1), e i) {j : ℕ} (hj : j < p)
    {n : ℕ} (hn : 1 ≤ n) :
    p ^ n ≤ orderOf (congruenceQuotientMk (ggsGroup e) n
      ⟨rootedCycle p ^ x * ggsConj e j, rootedCycle_pow_mul_ggsConj_mem_ggsGroup e x j⟩) := by
  have hs : ∑ i : Fin (p - 1), e i ≠ 0 := mt (isMulTorsion_ggsGroup_iff he).mpr hnp
  have hx_eq : x = (∑ i : Fin (p - 1), e i).val := by
    have hval := congrArg ZMod.val hx_mod; rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt] at hval
  let jFin : Fin p := ⟨j, hj⟩
  rw [show (⟨rootedCycle p ^ x * ggsConj e j,
      rootedCycle_pow_mul_ggsConj_mem_ggsGroup e x j⟩ : ggsGroup e) =
    ⟨rootedCycle p ^ (∑ i : Fin (p - 1), e i).val * ggsConj e jFin.val,
      rootedCycle_pow_mul_ggsConj_mem_ggsGroup e _ jFin.val⟩ from Subtype.ext (by rw [hx_eq])]
  exact orderOf_congruenceQuotient_rootedCycle_pow_mul_ggsConj_fin_ge hs jFin hn

/-- Every non-periodic GGS-group $G$ over a prime $p$ satisfies $\exp(G_n) = p^n$ for all
$n \ge 1$. -/
theorem exponent_congruenceQuotient_of_isGgsGroup_of_not_isMulTorsion
    {G : Subgroup (TreeAut (Fin p))} (hG : IsGgsGroup G) (hnp : ¬ IsMulTorsion G) {n : ℕ}
    (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient G n) = p ^ n := by
  obtain ⟨e, he, rfl⟩ := isGgsGroup_iff_exists_ne_zero.mp hG
  refine le_antisymm (exponent_congruenceQuotient_ggsGroup_le_pow e n) ?_
  exact (orderOf_congruenceQuotient_rootedCycle_pow_mul_ggsConj_ge he hnp
    (∑ i : Fin (p - 1), e i).val_lt (ZMod.natCast_zmod_val _) (Fact.out : p.Prime).pos hn).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite)
      (Monoid.order_dvd_exponent _))

/-- Every non-periodic multi-EGS-group $K$ over a prime $p$ satisfies $\exp(K_n) = p^n$ for all
$n \ge 1$. -/
theorem exponent_congruenceQuotient_of_isMultiEgsGroup_of_not_isMulTorsion
    {K : Subgroup (TreeAut (Fin p))} (hK : IsMultiEgsGroup K) (hnp : ¬ IsMulTorsion K) {n : ℕ}
    (hn : 1 ≤ n) :
    Monoid.exponent (CongruenceQuotient K n) = p ^ n := by
  refine le_antisymm (hK.exponent_congruenceQuotient_le_pow n) ?_
  obtain ⟨E, -, hKE⟩ := isMultiEgsGroup_iff.mp hK
  have hnot_le : ¬ ∀ j : Fin p, E j ≤ zeroSumHyperplane p :=
    mt (isMulTorsion_multiEgsGroup_iff E).mpr (hKE ▸ hnp)
  push Not at hnot_le
  obtain ⟨j, hj⟩ := hnot_le
  obtain ⟨e, heE, he_not⟩ := IsConcreteLE.not_le_iff_exists.mp hj
  have hs : ∑ i : Fin (p - 1), e i ≠ 0 := by rwa [mem_zeroSumHyperplane_iff] at he_not
  have he_ne : e ≠ 0 := fun h0 ↦ hs (by rw [h0]; simp)
  have hexp_ggs := exponent_congruenceQuotient_of_isGgsGroup_of_not_isMulTorsion
    (isGgsGroup_iff_exists_ne_zero.mpr ⟨e, he_ne, rfl⟩)
    (mt (isMulTorsion_ggsGroup_iff he_ne).mp hs) hn
  let H := Subgroup.closure ({rootedCycle p, directedAutomorphism j e} : Set (TreeAut (Fin p)))
  have hHK : H ≤ K := by
    rw [hKE, Subgroup.closure_le]; intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact rootedCycle_mem_multiEgsGroup E
    · exact Set.mem_singleton_iff.mp hg' ▸ directedAutomorphism_mem_multiEgsGroup heE
  rw [← hexp_ggs, ← exponent_congruenceQuotient_closure_directedAutomorphism_eq_ggsGroup j e n]
  exact exponent_congruenceQuotient_le_of_le hHK n

end NonPeriodicMain

end Papers.arxiv_2403_13715

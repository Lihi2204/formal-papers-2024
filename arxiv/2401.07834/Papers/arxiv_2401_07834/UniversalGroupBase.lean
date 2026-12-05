module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, William Cocke, Andrew
   Misseldine, Geetha Venkataraman, "Exponent-Critical Groups", arXiv:2401.07834,
   https://arxiv.org/abs/2401.07834, DOI: https://doi.org/10.1515/jgth-2024-0177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.Frattini
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2401_07834.RightCommutator

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.IsCommutative
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Group

/-!
# Construction and Basic Structure of the Universal $p$-Group $U = W \rtimes \langle b_0 \rangle$

This module constructs the base abelian group $W$, its prime-order automorphism $\phi$, the
universal semidirect product $U = W \rtimes \langle b_0 \rangle$, its central subgroup $D$ of
order $p$, the normal-subgroup family $\mathcal{N}$, and the basic structural invariants of $U$
(derived subgroup, maximal abelian subgroup $M = \langle b_0^p \rangle W$, and Frattini subgroup
$\Phi(U)$) for Simon R. Blackburn, William Cocke, Andrew Misseldine, and Geetha Venkataraman,
*Exponent-Critical Groups* (`arXiv:2401.07834`).

## Main declarations

* `Papers.arxiv_2401_07834.UniversalBaseW`, `Papers.arxiv_2401_07834.wGenA`,
  `Papers.arxiv_2401_07834.universalEndPhi`, `Papers.arxiv_2401_07834.universalAutPhi`,
  `Papers.arxiv_2401_07834.orderOf_universalAutPhi`: base abelian group $W$ and its order-$p$
  automorphism $\phi$.
* `Papers.arxiv_2401_07834.UniversalGroupU`, `Papers.arxiv_2401_07834.uGenA`,
  `Papers.arxiv_2401_07834.uGenB`, `Papers.arxiv_2401_07834.uGenD`,
  `Papers.arxiv_2401_07834.universalSubgroupD`,
  `Papers.arxiv_2401_07834.universalNormalSetN`: semidirect product
  $U = W \rtimes \langle b_0 \rangle$, central subgroup $D$, and normal-subgroup family
  $\mathcal{N}$.
* `Papers.arxiv_2401_07834.uGenA_eq_iterRightComm`,
  `Papers.arxiv_2401_07834.closure_uGenA_zero_uGenB`,
  `Papers.arxiv_2401_07834.isPGroup_universalGroupU`,
  `Papers.arxiv_2401_07834.natCard_universalGroupU`,
  `Papers.arxiv_2401_07834.derivedLength_universalGroupU`,
  `Papers.arxiv_2401_07834.universalMaximalM`,
  `Papers.arxiv_2401_07834.isCoatom_universalMaximalM`,
  `Papers.arxiv_2401_07834.exponent_universalMaximalM`,
  `Papers.arxiv_2401_07834.commutator_universalGroupU_eq_closure_uGenA`,
  `Papers.arxiv_2401_07834.exponent_commutator_universalGroupU`,
  `Papers.arxiv_2401_07834.natCard_commutator_universalGroupU`,
  `Papers.arxiv_2401_07834.frattini_universalGroupU_eq_closure`,
  `Papers.arxiv_2401_07834.exponent_frattini_universalGroupU`,
  `Papers.arxiv_2401_07834.rank_universalGroupU`.

## Source correspondence

* `main.tex`:
  * `\label{def:W_U}` (Definition 1.3): `Papers.arxiv_2401_07834.UniversalBaseW`,
    `Papers.arxiv_2401_07834.wGenA`, `Papers.arxiv_2401_07834.universalEndPhi`,
    `Papers.arxiv_2401_07834.universalAutPhi`, `Papers.arxiv_2401_07834.UniversalGroupU`,
    `Papers.arxiv_2401_07834.uGenA`, `Papers.arxiv_2401_07834.uGenB`,
    `Papers.arxiv_2401_07834.uGenD`, `Papers.arxiv_2401_07834.universalSubgroupD`,
    `Papers.arxiv_2401_07834.universalNormalSetN`.
  * `\label{lem:automorphism}` (Lemma 4.5): `Papers.arxiv_2401_07834.orderOf_universalAutPhi`.
  * `\label{lem:basic_U_facts}` (Lemma 4.6, parts (i), (ii), (iv), (v), (vi)):
    `Papers.arxiv_2401_07834.uGenA_eq_iterRightComm`,
    `Papers.arxiv_2401_07834.closure_uGenA_zero_uGenB`,
    `Papers.arxiv_2401_07834.natCard_universalGroupU`,
    `Papers.arxiv_2401_07834.isSolvable_universalGroupU`,
    `Papers.arxiv_2401_07834.derivedLength_universalGroupU`,
    `Papers.arxiv_2401_07834.universalMaximalM`,
    `Papers.arxiv_2401_07834.isCoatom_universalMaximalM`,
    `Papers.arxiv_2401_07834.exponent_universalMaximalM`,
    `Papers.arxiv_2401_07834.commutator_universalGroupU_eq_closure_uGenA`,
    `Papers.arxiv_2401_07834.commutator_universalGroupU_eq_closure_iterRightComm`,
    `Papers.arxiv_2401_07834.exponent_commutator_universalGroupU`,
    `Papers.arxiv_2401_07834.natCard_commutator_universalGroupU`,
    `Papers.arxiv_2401_07834.frattini_universalGroupU_eq_closure`,
    `Papers.arxiv_2401_07834.exponent_frattini_universalGroupU`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2401_07834

open scoped commutatorElement IsMulCommutative

/-! ### 1. The Base Group $W$, Automorphism $\phi$, Semidirect Product $U$, and Set $\mathcal{N}$ -/

section UniversalBaseBasic

/-- Coordinate modulus of `UniversalBaseW`: $p^m$ at $0$ and $p^{m-1}$ at $1 \le i < p$. -/
def universalBaseModulus (p m : ℕ) (i : Fin p) : ℕ :=
  if i.val = 0 then p ^ m else p ^ (m - 1)

/-- Definitional expansion of `universalBaseModulus`. -/
theorem universalBaseModulus_def (p m : ℕ) (i : Fin p) :
    universalBaseModulus p m i = if i.val = 0 then p ^ m else p ^ (m - 1) := by rfl

@[simp, grind =] theorem universalBaseModulus_zero (p m : ℕ) {h0 : 0 < p} :
    universalBaseModulus p m ⟨0, h0⟩ = p ^ m := by simp [universalBaseModulus_def]

theorem universalBaseModulus_of_pos {p m : ℕ} {i : Fin p} (hi : 1 ≤ i.val) :
    universalBaseModulus p m i = p ^ (m - 1) := by
  have hne : i.val ≠ 0 := by omega
  simp [universalBaseModulus_def, hne]

/-- The finite abelian base group $W = \prod_{i < p} \langle a_i \rangle$. -/
abbrev UniversalBaseW (p m : ℕ) : Type :=
  ∀ i : Fin p, Multiplicative (ZMod (universalBaseModulus p m i))

/-- Canonical $i$-th basis generator $a_i \in W$ (`UniversalBaseW p m`). -/
def wGenA (p m : ℕ) (i : Fin p) : UniversalBaseW p m :=
  Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (universalBaseModulus p m i)))

/-- Definitional expansion of `wGenA`. -/
theorem wGenA_def (p m : ℕ) (i : Fin p) : wGenA p m i =
    Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (universalBaseModulus p m i))) := by rfl

@[simp, grind =] theorem wGenA_apply_self (p m : ℕ) (i : Fin p) :
    wGenA p m i i = Multiplicative.ofAdd (1 : ZMod (universalBaseModulus p m i)) := by
  simp [wGenA_def]

theorem wGenA_apply_ne (p m : ℕ) {i j : Fin p} (hij : j ≠ i) : wGenA p m i j = 1 := by
  simp [wGenA_def, hij]

private lemma pow_mod_eq_pow_of_pow_eq_one {M : Type*} [Monoid M] {x : M} {n : ℕ}
    (hx : x ^ n = 1) (a : ℕ) : x ^ (a % n) = x ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a n, pow_add, pow_mul, hx, one_pow, one_mul]

private lemma ofAdd_one_pow_eq {n : ℕ} (k : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ k = Multiplicative.ofAdd (k : ZMod n) := by
  rw [← ofAdd_nsmul, nsmul_one]

@[simp, grind =] theorem wGenA_pow_modulus (p m : ℕ) (i : Fin p) :
    wGenA p m i ^ universalBaseModulus p m i = 1 := by
  ext j; by_cases hij : j = i
  · subst hij; simp [wGenA_def, ofAdd_one_pow_eq]
  · simp [wGenA_def, hij]

end UniversalBaseBasic

section UniversalConstruction

section

variable (p m : ℕ) [hp : Fact p.Prime]

/-- Every coordinate modulus of `UniversalBaseW` is nonzero when `p` is prime. -/
instance instNeZeroUniversalBaseModulus (i : Fin p) : NeZero (universalBaseModulus p m i) := by
  rw [universalBaseModulus_def]; split_ifs <;> exact ⟨pow_ne_zero _ hp.out.ne_zero⟩

/-- When `p` is prime, every power `p ^ k` is nonzero. -/
local instance instNeZeroPrimePow (k : ℕ) : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩

/-- Every element of `UniversalBaseW p m` is canonically the product of powers of `wGenA p m i`. -/
theorem universalBaseW_eq_prod_wGenA (w : UniversalBaseW p m) :
    (∏ i : Fin p, wGenA p m i ^ (Multiplicative.toAdd (w i)).val) = w := by
  ext j; rw [Finset.prod_apply, Finset.prod_eq_single j]
  · rw [Pi.pow_apply, wGenA_apply_self, ofAdd_one_pow_eq, ZMod.natCast_zmod_val, ofAdd_toAdd]
  · intro i _ hij; simp [wGenA_def, hij.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Subgroup closure of the canonical generators `wGenA p m i` is `⊤`. -/
theorem closure_range_wGenA : Subgroup.closure (Set.range (wGenA p m)) = ⊤ := by
  rw [eq_top_iff]; intro w _; rw [← universalBaseW_eq_prod_wGenA p m w]
  exact Subgroup.prod_mem _ fun i _ ↦
    Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self i)) _

end

section
variable {p m : ℕ} [Fact p.Prime]

/-- Two group homomorphisms out of `UniversalBaseW p m` are equal if they agree on all `wGenA`. -/
theorem universalBaseW_hom_ext {G : Type*} [Group G]
    {f g : UniversalBaseW p m →* G} (h : ∀ i : Fin p, f (wGenA p m i) = g (wGenA p m i)) :
    f = g := by
  have hle : (⊤ : Subgroup (UniversalBaseW p m)) ≤ f.eqLocus g := by
    rw [← closure_range_wGenA p m, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact h i
  ext w; exact hle (Subgroup.mem_top w)

end

private lemma orderOf_ofAdd_one_prime_pow (p k : ℕ) [hp : Fact p.Prime] :
    orderOf (Multiplicative.ofAdd (1 : ZMod (p ^ k))) = p ^ k := by
  rcases eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, orderOf_eq_one_iff]; exact Subsingleton.elim _ _
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine orderOf_eq_prime_pow (hp := hp) (fun hpow ↦ ?_) ?_
    · rw [ofAdd_one_pow_eq] at hpow
      exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.out.pos r)
        (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self r))
        ((ZMod.natCast_eq_zero_iff (p ^ r) (p ^ (r + 1))).mp (Multiplicative.ofAdd.injective hpow))
    · rw [ofAdd_one_pow_eq, ZMod.natCast_self, ofAdd_zero]

private lemma orderOf_ofAdd_one_eq (p : ℕ) [Fact p.Prime] {n k : ℕ} (hn : n = p ^ k) :
    orderOf (Multiplicative.ofAdd (1 : ZMod n)) = n := by
  subst hn; exact orderOf_ofAdd_one_prime_pow p k

private lemma orderOf_wGenA_eq_modulus (p m : ℕ) [Fact p.Prime] (i : Fin p) :
    orderOf (wGenA p m i) = universalBaseModulus p m i := by
  let emb : Multiplicative (ZMod (universalBaseModulus p m i)) →* UniversalBaseW p m :=
    { toFun := Pi.mulSingle (M := fun j ↦ Multiplicative (ZMod (universalBaseModulus p m j))) i
      map_one' := Pi.mulSingle_one i
      map_mul' := fun x y ↦ by
        ext j; by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.mulSingle_eq_of_ne hj] }
  rw [show wGenA p m i = emb (Multiplicative.ofAdd 1) from rfl,
    orderOf_injective emb (fun _ _ h ↦ Pi.mulSingle_injective i h)]
  rcases eq_zero_or_pos i.val with hi0 | hipos
  · exact orderOf_ofAdd_one_eq p (by simp [universalBaseModulus_def, hi0] : _ = p ^ m)
  · exact orderOf_ofAdd_one_eq p (universalBaseModulus_of_pos hipos)

/-- The generator $a_0$ of `UniversalBaseW p m` has order $p^m$. -/
theorem orderOf_wGenA_zero (p m : ℕ) [hp : Fact p.Prime] :
    orderOf (wGenA p m ⟨0, hp.out.pos⟩) = p ^ m := by
  rw [orderOf_wGenA_eq_modulus, universalBaseModulus_zero]

/-- For $1 \le i < p$, the generator $a_i$ of `UniversalBaseW p m` has order $p^{m-1}$. -/
theorem orderOf_wGenA_of_pos (p m : ℕ) [Fact p.Prime] {i : Fin p} (hi : 1 ≤ i.val) :
    orderOf (wGenA p m i) = p ^ (m - 1) := by
  rw [orderOf_wGenA_eq_modulus, universalBaseModulus_of_pos hi]

/-- Cardinality of `UniversalBaseW p m`: $|W| = p^{m + (m - 1)(p - 1)}$. -/
theorem natCard_universalBaseW (p m : ℕ) [hp : Fact p.Prime] :
    Nat.card (UniversalBaseW p m) = p ^ (m + (m - 1) * (p - 1)) := by
  rw [Nat.card_pi]
  let i0 : Fin p := ⟨0, hp.out.pos⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  have hfac (i : Fin p) :
      Nat.card (Multiplicative (ZMod (universalBaseModulus p m i))) =
        universalBaseModulus p m i := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hfac i0, universalBaseModulus_zero]
  have hrest : (∏ x ∈ Finset.univ.erase i0,
      Nat.card (Multiplicative (ZMod (universalBaseModulus p m x)))) = (p ^ (m - 1)) ^ (p - 1) := by
    trans (∏ _x ∈ Finset.univ.erase i0, p ^ (m - 1))
    · refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hx0 : x.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h0)
      rw [hfac x, universalBaseModulus_of_pos (by omega)]
    · rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
  rw [hrest, ← pow_mul, ← pow_add]

section
variable {p m : ℕ} [Fact p.Prime]

/-- Universal property of `UniversalBaseW p m`: given any commutative group `H` and family
`g : Fin p → H` satisfying `g i ^ universalBaseModulus p m i = 1`, there is a group homomorphism
`UniversalBaseW p m →* H` sending `wGenA p m i ↦ g i`. -/
def universalBaseWLift {H : Type*} [Group H] [IsMulCommutative H]
    (g : Fin p → H) (hg : ∀ i : Fin p, g i ^ universalBaseModulus p m i = 1) :
    UniversalBaseW p m →* H where
  toFun w := ∏ i : Fin p, g i ^ (Multiplicative.toAdd (w i)).val
  map_one' := by simp
  map_mul' w₁ w₂ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change g i ^ (Multiplicative.toAdd (w₁ i) + Multiplicative.toAdd (w₂ i)).val = _
    rw [ZMod.val_add, pow_mod_eq_pow_of_pow_eq_one (hg i), pow_add]

@[simp, grind =]
theorem universalBaseWLift_wGenA {H : Type*} [Group H]
    [IsMulCommutative H] (g : Fin p → H)
    (hg : ∀ i : Fin p, g i ^ universalBaseModulus p m i = 1) (i : Fin p) :
    universalBaseWLift g hg (wGenA p m i) = g i := by
  change (∏ j : Fin p, g j ^ (Multiplicative.toAdd (wGenA p m i j)).val) = g i
  rw [Finset.prod_eq_single i]
  · rw [wGenA_apply_self, toAdd_ofAdd]
    rcases le_or_gt (universalBaseModulus p m i) 1 with hle | hgt
    · have hpos := Nat.pos_of_ne_zero (NeZero.ne (universalBaseModulus p m i))
      have heq1 : universalBaseModulus p m i = 1 := by omega
      have hlt := ZMod.val_lt (1 : ZMod (universalBaseModulus p m i))
      rw [show (1 : ZMod (universalBaseModulus p m i)).val = 0 by omega, pow_zero]
      simpa [heq1] using (hg i).symm
    · have : Fact (1 < universalBaseModulus p m i) := ⟨hgt⟩
      rw [ZMod.val_one, pow_one]
  · intro j _ hji; rw [wGenA_apply_ne p m hji, toAdd_one, ZMod.val_zero, pow_zero]
  · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem

end

/-- Target image of `wGenA p m i` under the automorphism $\phi : W \to W$. -/
def universalPhiTarget (p m : ℕ) (i : Fin p) : UniversalBaseW p m :=
  if h : i.val + 1 < p then wGenA p m i * wGenA p m ⟨i.val + 1, h⟩
  else wGenA p m i * ∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ 1 ≤ j.val),
    wGenA p m j ^ (-(Nat.choose p j.val : ℤ))

/-- Every `universalPhiTarget p m i` has power `1` at `universalBaseModulus p m i`. -/
theorem universalPhiTarget_pow_modulus (p m : ℕ) [hp : Fact p.Prime] (i : Fin p) :
    universalPhiTarget p m i ^ universalBaseModulus p m i = 1 := by
  dsimp only [universalPhiTarget]; split_ifs with h
  · rw [mul_pow, wGenA_pow_modulus, one_mul]
    have hmod_s := universalBaseModulus_of_pos (p := p) (m := m)
      (i := ⟨i.val + 1, h⟩) (Nat.le_add_left 1 i.val)
    rcases eq_zero_or_pos i.val with hi0 | hipos
    · obtain ⟨q, hq⟩ := pow_dvd_pow p (Nat.sub_le m 1)
      rw [show universalBaseModulus p m i = p ^ m by simp [universalBaseModulus_def, hi0],
        hq, pow_mul, ← hmod_s, wGenA_pow_modulus, one_pow]
    · rw [universalBaseModulus_of_pos hipos, ← hmod_s, wGenA_pow_modulus]
  · have hipos : 1 ≤ i.val := by have := i.isLt; have := hp.out.two_le; omega
    rw [mul_pow, wGenA_pow_modulus, one_mul, universalBaseModulus_of_pos hipos, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hmod_j := universalBaseModulus_of_pos (p := p) (m := m) (Finset.mem_filter.mp hj).2
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hmod_j,
      wGenA_pow_modulus, one_zpow]

/-- The group endomorphism $\phi : W \to W$ sending $a_i \mapsto a_i a_{i+1}$ for
$0 \le i \le p - 2$ and $a_{p-1} \mapsto a_{p-1} \prod_{j=1}^{p-1} a_j^{-\binom{p}{j}}$. -/
def universalEndPhi (p m : ℕ) [Fact p.Prime] : UniversalBaseW p m →* UniversalBaseW p m :=
  universalBaseWLift (universalPhiTarget p m) (universalPhiTarget_pow_modulus p m)

/-- Definitional expansion of `universalEndPhi`. -/
theorem universalEndPhi_def (p m : ℕ) [Fact p.Prime] : universalEndPhi p m =
    universalBaseWLift (universalPhiTarget p m) (universalPhiTarget_pow_modulus p m) := by rfl

@[simp, grind =]
theorem universalEndPhi_wGenA_of_lt (p m : ℕ) [Fact p.Prime] {i : Fin p} (hi : i.val + 1 < p) :
    universalEndPhi p m (wGenA p m i) = wGenA p m i * wGenA p m ⟨i.val + 1, hi⟩ := by
  rw [universalEndPhi_def, universalBaseWLift_wGenA]
  simp only [universalPhiTarget, hi, ↓reduceDIte]

@[simp, grind =]
theorem universalEndPhi_wGenA_last (p m : ℕ) [hp : Fact p.Prime] :
    universalEndPhi p m (wGenA p m ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩) =
      wGenA p m ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩ *
        ∏ j ∈ Finset.univ.filter (fun j : Fin p ↦ 1 ≤ j.val),
          wGenA p m j ^ (-(Nat.choose p j.val : ℤ)) := by
  have hnot : ¬ (p - 1) + 1 < p := by have := hp.out.pos; omega
  rw [universalEndPhi_def, universalBaseWLift_wGenA]
  simp only [universalPhiTarget, hnot, ↓reduceDIte]

private def wGenANat (p m : ℕ) (j : ℕ) : UniversalBaseW p m :=
  if h : j < p then wGenA p m ⟨j, h⟩ else 1

private lemma universalEndPhi_wGenANat_of_lt (p m : ℕ) [Fact p.Prime] {j : ℕ} (hj : j + 1 < p) :
    universalEndPhi p m (wGenANat p m j) = wGenANat p m j * wGenANat p m (j + 1) := by
  have hj0 : j < p := Nat.lt_of_succ_lt hj
  simp only [wGenANat, hj0, hj, ↓reduceDIte]
  exact universalEndPhi_wGenA_of_lt p m (i := ⟨j, hj0⟩) hj

private lemma iterate_universalEndPhi_eq_prod_range (p m : ℕ) [hp : Fact p.Prime] {i : ℕ}
    (hi : i < p) :
    (universalEndPhi p m)^[i] (wGenA p m ⟨0, hp.out.pos⟩) =
      ∏ j ∈ Finset.range (i + 1), wGenANat p m j ^ Nat.choose i j := by
  induction i with
  | zero => simp [wGenANat, hp.out.pos]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hi), map_prod]
    have hmap : (∏ j ∈ Finset.range (i + 1), universalEndPhi p m (wGenANat p m j ^ i.choose j)) =
        (∏ j ∈ Finset.range (i + 1), wGenANat p m j ^ i.choose j) *
          ∏ j ∈ Finset.range (i + 1), wGenANat p m (j + 1) ^ i.choose j := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j + 1 < p := by have := Finset.mem_range.mp hj; omega
      rw [map_pow, universalEndPhi_wGenANat_of_lt p m hj_lt, mul_pow]
    rw [hmap, Finset.prod_range_succ' _ i, Nat.choose_zero_right, pow_one,
      Finset.prod_range_succ _ i, Nat.choose_self, pow_one]
    let A := ∏ k ∈ Finset.range i, wGenANat p m (k + 1) ^ i.choose (k + 1)
    let B := ∏ x ∈ Finset.range i, wGenANat p m (x + 1) ^ i.choose x
    have hAB : A * B * wGenANat p m (i + 1) =
        ∏ k ∈ Finset.range (i + 1), wGenANat p m (k + 1) ^ (i + 1).choose (k + 1) := by
      rw [Finset.prod_range_succ _ i, Nat.choose_self, pow_one]; congr 1
      dsimp only [A, B]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun x _ ↦ by
        rw [← pow_add, Nat.add_comm (i.choose (x + 1)) (i.choose x), ← Nat.choose_succ_succ]
    change (A * wGenANat p m 0) * (B * wGenANat p m (i + 1)) = _
    calc (A * wGenANat p m 0) * (B * wGenANat p m (i + 1))
        = (A * B * wGenANat p m (i + 1)) * wGenANat p m 0 := by ac_rfl
      _ = ∏ j ∈ Finset.range (i + 2), wGenANat p m j ^ (i + 1).choose j := by
          rw [hAB, Finset.prod_range_succ' _ (i + 1), Nat.choose_zero_right, pow_one]

/-- Iterate expansion $\phi^i(a_0) = \prod_{j < p} a_j^{\binom{i}{j}}$ for $0 \le i < p$. -/
theorem iterate_universalEndPhi_wGenA_zero (p m : ℕ) [hp : Fact p.Prime] {i : ℕ} (hi : i < p) :
    (universalEndPhi p m)^[i] (wGenA p m ⟨0, hp.out.pos⟩) =
      ∏ j : Fin p, wGenA p m j ^ Nat.choose i j.val := by
  rw [iterate_universalEndPhi_eq_prod_range p m hi]
  have hrhs : (∏ j : Fin p, wGenA p m j ^ Nat.choose i j.val) =
      ∏ j ∈ Finset.range p, wGenANat p m j ^ Nat.choose i j := by
    rw [← Fin.prod_univ_eq_prod_range (fun j ↦ wGenANat p m j ^ Nat.choose i j) p]
    exact Finset.prod_congr rfl fun j _ ↦ by simp only [wGenANat, j.isLt, ↓reduceDIte]
  rw [hrhs]
  exact Finset.prod_subset (Finset.range_mono (by omega)) fun j _ hj ↦ by
    rw [Nat.choose_eq_zero_of_lt (by simp at hj; omega), pow_zero]

/-- The $p$-th iterate of `universalEndPhi` fixes $a_0$: $\phi^p(a_0) = a_0$. -/
theorem iterate_prime_universalEndPhi_wGenA_zero (p m : ℕ) [hp : Fact p.Prime] :
    (universalEndPhi p m)^[p] (wGenA p m ⟨0, hp.out.pos⟩) = wGenA p m ⟨0, hp.out.pos⟩ := by
  have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.one_le
  have hp2 : (p - 2) + 1 = p - 1 := by have := hp.out.two_le; omega
  have hstep : (universalEndPhi p m)^[p] = (universalEndPhi p m)^[(p - 1) + 1] := by rw [hp1]
  rw [hstep, Function.iterate_succ_apply',
    iterate_universalEndPhi_eq_prod_range p m (Nat.sub_lt hp.out.pos Nat.one_pos),
    Finset.prod_range_succ' _ (p - 1), map_mul, Nat.choose_zero_right, pow_one,
    ← hp2, Finset.prod_range_succ _ (p - 2), map_mul, hp2, Nat.choose_self, pow_one]
  have hlast : universalEndPhi p m (wGenANat p m (p - 1)) = wGenANat p m (p - 1) *
      (∏ k ∈ Finset.range (p - 1), wGenANat p m (k + 1) ^ p.choose (k + 1))⁻¹ := by
    have hlt : p - 1 < p := Nat.sub_lt hp.out.pos Nat.one_pos
    simp only [wGenANat, hlt, ↓reduceDIte, universalEndPhi_wGenA_last]
    congr 1; rw [← Finset.prod_inv_distrib]
    refine Finset.prod_bij (fun j _ ↦ j.val - 1) ?_ ?_ ?_ ?_
    · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt; simp; omega
    · intro j₁ hj₁ j₂ hj₂ hEq
      have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
      exact Fin.ext (by omega)
    · intro k hk
      have hklt : k < p - 1 := Finset.mem_range.mp hk; have := hp.out.pos
      exact ⟨⟨k + 1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left 1 k⟩, by simp⟩
    · intro j hj
      have hj1 : 1 ≤ j.val := (Finset.mem_filter.mp hj).2
      change _ = (wGenANat p m ((j.val - 1) + 1) ^ p.choose ((j.val - 1) + 1))⁻¹
      rw [Nat.sub_add_cancel hj1]; simp only [wGenANat, j.isLt, ↓reduceDIte, zpow_neg, zpow_natCast]
  have hmid : universalEndPhi p m
      (∏ k ∈ Finset.range (p - 2), wGenANat p m (k + 1) ^ (p - 1).choose (k + 1)) =
      (∏ k ∈ Finset.range (p - 2), wGenANat p m (k + 1) ^ (p - 1).choose (k + 1)) *
        ∏ k ∈ Finset.range (p - 2), wGenANat p m (k + 2) ^ (p - 1).choose (k + 1) := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hklt : (k + 1) + 1 < p := by have := Finset.mem_range.mp hk; omega
    rw [map_pow, universalEndPhi_wGenANat_of_lt p m hklt, mul_pow]
  rw [universalEndPhi_wGenANat_of_lt p m hp.out.one_lt, hlast, hmid]
  let P1 := ∏ k ∈ Finset.range (p - 1), wGenANat p m (k + 1) ^ (p - 1).choose (k + 1)
  let P2 := ∏ k ∈ Finset.range (p - 1), wGenANat p m (k + 1) ^ (p - 1).choose k
  let P := ∏ k ∈ Finset.range (p - 1), wGenANat p m (k + 1) ^ p.choose (k + 1)
  have hP1 : (∏ k ∈ Finset.range (p - 2), wGenANat p m (k + 1) ^ (p - 1).choose (k + 1)) *
      wGenANat p m (p - 1) = P1 := by
    dsimp [P1]; rw [← hp2, Finset.prod_range_succ _ (p - 2), hp2, Nat.choose_self, pow_one]
  have hP2 : wGenANat p m 1 *
      (∏ k ∈ Finset.range (p - 2), wGenANat p m (k + 2) ^ (p - 1).choose (k + 1)) = P2 := by
    dsimp [P2]
    rw [← hp2, Finset.prod_range_succ' _ (p - 2), Nat.choose_zero_right, pow_one, mul_comm]
  have hP12 : P1 * P2 = P := by
    dsimp [P1, P2, P]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by
      rw [← pow_add, Nat.add_comm ((p - 1).choose (k + 1)) ((p - 1).choose k),
        ← Nat.choose_succ_succ, Nat.succ_eq_add_one, hp1]
  let A := ∏ k ∈ Finset.range (p - 2), wGenANat p m (k + 1) ^ (p - 1).choose (k + 1)
  let B := ∏ k ∈ Finset.range (p - 2), wGenANat p m (k + 2) ^ (p - 1).choose (k + 1)
  change (A * B) * (wGenANat p m (p - 1) * P⁻¹) * (wGenANat p m 0 * wGenANat p m 1) = _
  calc (A * B) * (wGenANat p m (p - 1) * P⁻¹) * (wGenANat p m 0 * wGenANat p m 1)
      = wGenANat p m 0 * ((A * wGenANat p m (p - 1)) * (wGenANat p m 1 * B)) * P⁻¹ := by ac_rfl
    _ = wGenANat p m 0 * (P * P⁻¹) := by rw [hP1, hP2, hP12, mul_assoc]
    _ = wGenA p m ⟨0, hp.out.pos⟩ := by rw [mul_inv_cancel, mul_one]; simp [wGenANat, hp.out.pos]

/-- Every generator $a_i$ belongs to the subgroup generated by $\{\phi^j(a_0) \mid j < p\}$. -/
theorem wGenA_mem_closure_iterate_universalEndPhi (p m : ℕ) [hp : Fact p.Prime] (i : Fin p) :
    wGenA p m i ∈
      Subgroup.closure {(universalEndPhi p m)^[j] (wGenA p m ⟨0, hp.out.pos⟩) | j < p} := by
  let H := Subgroup.closure {(universalEndPhi p m)^[j] (wGenA p m ⟨0, hp.out.pos⟩) | j < p}
  suffices ∀ n : ℕ, (hn : n < p) → wGenA p m ⟨n, hn⟩ ∈ H from this i.val i.isLt
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hiter_mem : (universalEndPhi p m)^[n] (wGenA p m ⟨0, hp.out.pos⟩) ∈ H :=
      Subgroup.subset_closure ⟨n, hn, rfl⟩
    rw [iterate_universalEndPhi_wGenA_zero p m hn,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨n, hn⟩), Nat.choose_self, pow_one]
      at hiter_mem
    have herase_mem : (∏ x ∈ Finset.univ.erase ⟨n, hn⟩, wGenA p m x ^ Nat.choose n x.val) ∈ H := by
      refine Subgroup.prod_mem H fun x hx ↦ ?_
      rcases lt_or_gt_of_ne (fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)) with hlt | hgt
      · exact Subgroup.pow_mem H (ih x.val hlt x.isLt) _
      · rw [Nat.choose_eq_zero_of_lt hgt, pow_zero]; exact H.one_mem
    simpa [mul_comm] using H.mul_mem hiter_mem (H.inv_mem herase_mem)

private def iterateMonoidHom {M : Type*} [MulOneClass M] (f : M →* M) : ℕ → (M →* M)
  | 0 => MonoidHom.id M
  | k + 1 => f.comp (iterateMonoidHom f k)

private lemma coe_iterateMonoidHom {M : Type*} [MulOneClass M] (f : M →* M) (k : ℕ) :
    (iterateMonoidHom f k : M → M) = (f : M → M)^[k] := by
  induction k with
  | zero => rfl
  | succ k ih => ext x; rw [Function.iterate_succ_apply', ← ih]; rfl

@[simp]
theorem iterate_prime_universalEndPhi (p m : ℕ) [hp : Fact p.Prime] :
    (universalEndPhi p m)^[p] = id := by
  let ψ := iterateMonoidHom (universalEndPhi p m) p
  have hψ (x : UniversalBaseW p m) : ψ x = (universalEndPhi p m)^[p] x :=
    congrFun (coe_iterateMonoidHom (universalEndPhi p m) p) x
  have heq : ψ = MonoidHom.id _ := by
    let S : Set (UniversalBaseW p m) :=
      {(universalEndPhi p m)^[j] (wGenA p m ⟨0, hp.out.pos⟩) | j < p}
    have hfix : ∀ x ∈ Subgroup.closure S, ψ x = x := fun x hx ↦
      Subgroup.closure_induction (by
        rintro _ ⟨j, _, rfl⟩
        rw [hψ, ← Function.iterate_add_apply, Nat.add_comm,
          Function.iterate_add_apply, iterate_prime_universalEndPhi_wGenA_zero])
        (map_one ψ) (fun a b _ _ ha hb ↦ by rw [map_mul, ha, hb])
        (fun a _ ha ↦ by rw [map_inv, ha]) hx
    exact universalBaseW_hom_ext fun i ↦
      hfix (wGenA p m i) (wGenA_mem_closure_iterate_universalEndPhi p m i)
  rw [← coe_iterateMonoidHom (universalEndPhi p m) p]; change ⇑ψ = id; rw [heq]; rfl

/-- The automorphism $\phi \in \mathrm{Aut}(W)$ of `UniversalBaseW p m`. -/
def universalAutPhi (p m : ℕ) [hp : Fact p.Prime] : MulAut (UniversalBaseW p m) where
  toFun := universalEndPhi p m
  invFun := (universalEndPhi p m)^[p - 1]
  left_inv w := by
    have h := (Function.iterate_succ_apply (universalEndPhi p m) (p - 1) w).symm
    rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_le,
      iterate_prime_universalEndPhi, id_eq] at h
  right_inv w := by
    have h := (Function.iterate_succ_apply' (universalEndPhi p m) (p - 1) w).symm
    rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hp.out.one_le,
      iterate_prime_universalEndPhi, id_eq] at h
  map_mul' := map_mul (universalEndPhi p m)

@[simp, grind =] theorem universalAutPhi_apply (p m : ℕ) [Fact p.Prime] (w : UniversalBaseW p m) :
    universalAutPhi p m w = universalEndPhi p m w := by rfl

@[simp, grind =] theorem universalAutPhi_pow_prime (p m : ℕ) [Fact p.Prime] :
    universalAutPhi p m ^ p = 1 := by
  refine MulEquiv.ext fun w ↦ ?_
  have hpow : ∀ k : ℕ, ∀ u, (universalAutPhi p m ^ k) u = (universalEndPhi p m)^[k] u := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro u
      rw [pow_succ', MulAut.mul_apply, ih, universalAutPhi_apply, Function.iterate_succ_apply']
  rw [hpow p w, iterate_prime_universalEndPhi, id_eq, MulAut.one_apply]

theorem universalAutPhi_apply_zero (p m : ℕ) [hp : Fact p.Prime] (w : UniversalBaseW p m) :
    universalAutPhi p m w ⟨0, hp.out.pos⟩ = w ⟨0, hp.out.pos⟩ := by
  let ev0 :
      UniversalBaseW p m →* Multiplicative (ZMod (universalBaseModulus p m ⟨0, hp.out.pos⟩)) :=
    Pi.evalMonoidHom (fun i ↦ Multiplicative (ZMod (universalBaseModulus p m i))) ⟨0, hp.out.pos⟩
  have heq : ev0.comp (universalEndPhi p m) = ev0 := by
    refine universalBaseW_hom_ext fun i ↦ ?_
    change ev0 (universalEndPhi p m (wGenA p m i)) = ev0 (wGenA p m i)
    by_cases hi : i.val + 1 < p
    · rw [universalEndPhi_wGenA_of_lt p m hi, map_mul]
      have hne : (⟨0, hp.out.pos⟩ : Fin p) ≠ ⟨i.val + 1, hi⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp at this
      change _ * wGenA p m ⟨i.val + 1, hi⟩ ⟨0, hp.out.pos⟩ = _
      rw [wGenA_apply_ne p m hne, mul_one]
    · have hi_last : i = ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩ := by
        apply Fin.ext; dsimp only; have := i.isLt; have := hp.out.pos; omega
      rw [hi_last, universalEndPhi_wGenA_last, map_mul, map_prod]
      have hprod1 : (∏ x ∈ Finset.univ.filter (fun j : Fin p ↦ 1 ≤ j.val),
          ev0 (wGenA p m x ^ (-(Nat.choose p x.val : ℤ)))) = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        have hx1 : 1 ≤ x.val := (Finset.mem_filter.mp hx).2
        have hne : (⟨0, hp.out.pos⟩ : Fin p) ≠ x :=
          fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
        rw [map_zpow]; change (wGenA p m x ⟨0, hp.out.pos⟩) ^ _ = 1
        rw [wGenA_apply_ne p m hne, one_zpow]
      rw [hprod1, mul_one]
  exact DFunLike.congr_fun heq w

/-- For $2 \le m$, the automorphism $\phi$ of $W$ has prime order $p$. -/
theorem orderOf_universalAutPhi {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    orderOf (universalAutPhi p m) = p := by
  refine orderOf_eq_prime (universalAutPhi_pow_prime p m) fun h1 ↦ ?_
  have ha0 : universalAutPhi p m (wGenA p m ⟨0, hp.out.pos⟩) = wGenA p m ⟨0, hp.out.pos⟩ := by
    rw [h1, MulAut.one_apply]
  rw [universalAutPhi_apply, universalEndPhi_wGenA_of_lt p m hp.out.one_lt] at ha0
  have ha1 : wGenA p m ⟨1, hp.out.one_lt⟩ = 1 := mul_left_cancel (ha0.trans (mul_one _).symm)
  have hord := orderOf_wGenA_of_pos p m (i := ⟨1, hp.out.one_lt⟩) le_rfl
  rw [ha1, orderOf_one] at hord
  have := one_lt_pow₀ hp.out.one_lt (by omega : m - 1 ≠ 0); omega

/-- Action homomorphism $\langle b_0 \rangle \to \mathrm{Aut}(W)$ sending `ofAdd 1` to
$\phi^{-1}$. -/
def universalActHom (p m : ℕ) [Fact p.Prime] :
    Multiplicative (ZMod (p ^ (m - 1))) →* MulAut (UniversalBaseW p m) where
  toFun r := (universalAutPhi p m)⁻¹ ^ (Multiplicative.toAdd r).val
  map_one' := by simp
  map_mul' r₁ r₂ := by
    rcases eq_zero_or_pos (m - 1) with hm0 | hm1
    · have hp1 : p ^ (m - 1) = 1 := by rw [hm0, pow_zero]
      have hv (r : Multiplicative (ZMod (p ^ (m - 1)))) : (Multiplicative.toAdd r).val = 0 := by
        have hlt := (ZMod.val_lt (Multiplicative.toAdd r)).trans_eq hp1; omega
      change (universalAutPhi p m)⁻¹ ^ (Multiplicative.toAdd (r₁ * r₂)).val =
        (universalAutPhi p m)⁻¹ ^ (Multiplicative.toAdd r₁).val *
          (universalAutPhi p m)⁻¹ ^ (Multiplicative.toAdd r₂).val
      rw [hv (r₁ * r₂), hv r₁, hv r₂]; simp
    · change (universalAutPhi p m)⁻¹ ^ (Multiplicative.toAdd r₁ + Multiplicative.toAdd r₂).val = _
      have hpow : ((universalAutPhi p m)⁻¹) ^ (p ^ (m - 1)) = 1 := by
        obtain ⟨q, hq⟩ := dvd_pow_self p (by omega : m - 1 ≠ 0)
        rw [hq, pow_mul, inv_pow, universalAutPhi_pow_prime, inv_one, one_pow]
      rw [ZMod.val_add, pow_mod_eq_pow_of_pow_eq_one hpow, pow_add]

/-- Evaluation of `universalActHom`. -/
theorem universalActHom_apply (p m : ℕ) [Fact p.Prime]
    (r : Multiplicative (ZMod (p ^ (m - 1)))) :
    universalActHom p m r = (universalAutPhi p m)⁻¹ ^ (Multiplicative.toAdd r).val := by rfl

@[simp, grind =]
theorem universalActHom_ofAdd_one {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    universalActHom p m (Multiplicative.ofAdd (1 : ZMod (p ^ (m - 1)))) =
      (universalAutPhi p m)⁻¹ := by
  have : Fact (1 < p ^ (m - 1)) := ⟨one_lt_pow₀ hp.out.one_lt (by omega)⟩
  change (universalAutPhi p m)⁻¹ ^ (1 : ZMod (p ^ (m - 1))).val = _; rw [ZMod.val_one, pow_one]

@[simp, grind =]
theorem universalActHom_pow_prime (p m : ℕ) [Fact p.Prime]
    (r : Multiplicative (ZMod (p ^ (m - 1)))) :
    universalActHom p m (r ^ p) = 1 := by
  rw [map_pow]; change ((universalAutPhi p m)⁻¹ ^ (Multiplicative.toAdd r).val) ^ p = 1
  rw [← pow_mul, mul_comm, pow_mul, inv_pow, universalAutPhi_pow_prime, inv_one, one_pow]

theorem universalActHom_apply_zero (p m : ℕ) [hp : Fact p.Prime]
    (r : Multiplicative (ZMod (p ^ (m - 1)))) (w : UniversalBaseW p m) :
    universalActHom p m r w ⟨0, hp.out.pos⟩ = w ⟨0, hp.out.pos⟩ := by
  suffices ∀ k : ℕ, (((universalAutPhi p m)⁻¹ ^ k) w) ⟨0, hp.out.pos⟩ = w ⟨0, hp.out.pos⟩ from
    this (Multiplicative.toAdd r).val
  intro k; induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply]
    have hinv (u : UniversalBaseW p m) :
        (universalAutPhi p m)⁻¹ u ⟨0, hp.out.pos⟩ = u ⟨0, hp.out.pos⟩ := by
      have h := universalAutPhi_apply_zero p m ((universalAutPhi p m)⁻¹ u)
      rw [MulAut.apply_inv_self] at h; exact h.symm
    rw [hinv, ih]

/-- The universal semidirect product $U = W \rtimes \langle b_0 \rangle$. -/
abbrev UniversalGroupU (p m : ℕ) [Fact p.Prime] : Type :=
  UniversalBaseW p m ⋊[universalActHom p m] Multiplicative (ZMod (p ^ (m - 1)))

/-- `UniversalGroupU p m` is a `Fintype`. -/
instance instFintypeUniversalGroupU (p m : ℕ) [Fact p.Prime] : Fintype (UniversalGroupU p m) :=
  Fintype.ofEquiv _ SemidirectProduct.equivProd.symm

/-- Canonical generator $a_i \in U$ (`SemidirectProduct.inl (wGenA p m i)`). -/
def uGenA (p m : ℕ) [Fact p.Prime] (i : Fin p) : UniversalGroupU p m :=
  SemidirectProduct.inl (wGenA p m i)

/-- Definitional expansion of `uGenA`. -/
theorem uGenA_def (p m : ℕ) [Fact p.Prime] (i : Fin p) :
    uGenA p m i = SemidirectProduct.inl (wGenA p m i) := by rfl

/-- Canonical generator $b_0 \in U$ (`SemidirectProduct.inr (Multiplicative.ofAdd 1)`). -/
def uGenB (p m : ℕ) [Fact p.Prime] : UniversalGroupU p m :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (p ^ (m - 1))))

/-- Definitional expansion of `uGenB`. -/
theorem uGenB_def (p m : ℕ) [Fact p.Prime] :
    uGenB p m = SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod (p ^ (m - 1)))) := by rfl

/-- Right conjugation by $b_0$ in $U$ implements $\phi$:
$b_0^{-1} \mathrm{inl}(w) b_0 = \mathrm{inl}(\phi(w))$ for $2 \le m$. -/
@[simp, grind =]
theorem conj_uGenB_inl {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) (w : UniversalBaseW p m) :
    (uGenB p m)⁻¹ * SemidirectProduct.inl w * uGenB p m =
      SemidirectProduct.inl (universalAutPhi p m w) := by
  rw [uGenB_def, ← map_inv, ← SemidirectProduct.inl_aut_inv, universalActHom_ofAdd_one hm, inv_inv]

/-- Right commutator of $\mathrm{inl}(w)$ with $b_0$ in $U$:
$[\mathrm{inl}(w), b_0] = \mathrm{inl}(w^{-1} \phi(w))$ for $2 \le m$. -/
theorem rightComm_inl_uGenB {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) (w : UniversalBaseW p m) :
    rightComm (SemidirectProduct.inl w : UniversalGroupU p m) (uGenB p m) =
      SemidirectProduct.inl (w⁻¹ * universalAutPhi p m w) := by
  calc rightComm (SemidirectProduct.inl w : UniversalGroupU p m) (uGenB p m)
      = (SemidirectProduct.inl w)⁻¹ * ((uGenB p m)⁻¹ * SemidirectProduct.inl w * uGenB p m) := by
        rw [rightComm_def]; group
    _ = SemidirectProduct.inl (w⁻¹ * universalAutPhi p m w) := by
        rw [conj_uGenB_inl hm, ← map_inv, ← map_mul]

/-- Order of $a_0 \in U$ is $p^m$. -/
theorem orderOf_uGenA_zero (p m : ℕ) [hp : Fact p.Prime] :
    orderOf (uGenA p m ⟨0, hp.out.pos⟩) = p ^ m := by
  rw [uGenA_def, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
    orderOf_wGenA_zero]

/-- Order of $a_i \in U$ for $1 \le i < p$ is $p^{m-1}$. -/
theorem orderOf_uGenA_of_pos {p m : ℕ} [Fact p.Prime] {i : Fin p} (hi : 1 ≤ i.val) :
    orderOf (uGenA p m i) = p ^ (m - 1) := by
  rw [uGenA_def, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
    orderOf_wGenA_of_pos p m hi]

/-- Order of $b_0 \in U$ is $p^{m-1}$. -/
theorem orderOf_uGenB (p m : ℕ) [Fact p.Prime] : orderOf (uGenB p m) = p ^ (m - 1) := by
  rw [uGenB_def, orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective,
    orderOf_ofAdd_one_prime_pow]

theorem uGenA_zero_pow_eq_one (p m : ℕ) [hp : Fact p.Prime] :
    uGenA p m ⟨0, hp.out.pos⟩ ^ (p ^ m) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (by rw [orderOf_uGenA_zero p m])

@[simp, grind =]
theorem uGenA_pow_eq_one_of_pos {p m : ℕ} [Fact p.Prime] {i : Fin p} (hi : 1 ≤ i.val) :
    uGenA p m i ^ (p ^ (m - 1)) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (by rw [orderOf_uGenA_of_pos hi])

@[simp, grind =] theorem uGenB_pow_eq_one (p m : ℕ) [Fact p.Prime] :
    uGenB p m ^ (p ^ (m - 1)) = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (by rw [orderOf_uGenB p m])

/-- Generator $a_0^{p^{m-1}} a_{p-1}^{p^{m-2}}$ of the central subgroup $D \le U$. -/
def uGenD (p m : ℕ) [hp : Fact p.Prime] : UniversalGroupU p m :=
  uGenA p m ⟨0, hp.out.pos⟩ ^ (p ^ (m - 1)) *
    uGenA p m ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩ ^ (p ^ (m - 2))

/-- Definitional expansion of `uGenD`. -/
theorem uGenD_def (p m : ℕ) [hp : Fact p.Prime] : uGenD p m =
    uGenA p m ⟨0, hp.out.pos⟩ ^ (p ^ (m - 1)) *
      uGenA p m ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩ ^ (p ^ (m - 2)) := by rfl

/-- The central normal subgroup $D = \langle a_0^{p^{m-1}} a_{p-1}^{p^{m-2}} \rangle \le U$. -/
def universalSubgroupD (p m : ℕ) [Fact p.Prime] : Subgroup (UniversalGroupU p m) :=
  Subgroup.zpowers (uGenD p m)

/-- Definitional expansion of `universalSubgroupD`. -/
theorem universalSubgroupD_def (p m : ℕ) [Fact p.Prime] :
    universalSubgroupD p m = Subgroup.zpowers (uGenD p m) := by rfl

@[simp, grind =]
theorem universalSubgroupD_le_iff {p m : ℕ} [Fact p.Prime]
    {H : Subgroup (UniversalGroupU p m)} :
    universalSubgroupD p m ≤ H ↔ uGenD p m ∈ H := Subgroup.zpowers_le

/-- The generator `uGenD p m` belongs to the center of `UniversalGroupU p m`. -/
theorem uGenD_mem_center (p m : ℕ) [hp : Fact p.Prime] :
    uGenD p m ∈ Subgroup.center (UniversalGroupU p m) := by
  let wD : UniversalBaseW p m :=
    wGenA p m ⟨0, hp.out.pos⟩ ^ (p ^ (m - 1)) *
      wGenA p m ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩ ^ (p ^ (m - 2))
  have hwD_inl : uGenD p m = SemidirectProduct.inl wD := by simp [uGenD_def, uGenA_def, wD]
  rw [hwD_inl, Subgroup.mem_center_iff]; intro g
  rcases lt_or_ge m 2 with hm_lt | hm
  · have hsub : Subsingleton (Multiplicative (ZMod (p ^ (m - 1)))) := by
      rw [show m - 1 = 0 by omega, pow_zero]; infer_instance
    refine SemidirectProduct.ext ?_ (by simp [Subsingleton.elim g.right 1])
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply]
    rw [Subsingleton.elim g.right 1, map_one, MulAut.one_apply, mul_comm]
  · have hfix_phi : universalAutPhi p m wD = wD := by
      dsimp only [wD]
      rw [universalAutPhi_apply, map_mul, map_pow, map_pow,
        universalEndPhi_wGenA_of_lt p m hp.out.one_lt, mul_pow]
      have ha1 : wGenA p m ⟨1, hp.out.one_lt⟩ ^ (p ^ (m - 1)) = 1 := by
        have h := wGenA_pow_modulus p m ⟨1, hp.out.one_lt⟩
        rwa [universalBaseModulus_of_pos (i := ⟨1, hp.out.one_lt⟩) le_rfl] at h
      rw [ha1, mul_one, universalEndPhi_wGenA_last, mul_pow, ← Finset.prod_pow]
      have hprod1 : (∏ x ∈ Finset.univ.filter (fun j : Fin p ↦ 1 ≤ j.val),
          (wGenA p m x ^ (-(Nat.choose p x.val : ℤ))) ^ (p ^ (m - 2))) = 1 := by
        refine Finset.prod_eq_one fun x hx ↦ ?_
        have hx1 : 1 ≤ x.val := (Finset.mem_filter.mp hx).2
        obtain ⟨q, hq⟩ := hp.out.dvd_choose_self (by omega) x.isLt
        have hexp : Nat.choose p x.val * p ^ (m - 2) = p ^ (m - 1) * q := by
          calc Nat.choose p x.val * p ^ (m - 2) = (p ^ (m - 2) * p) * q := by rw [hq]; ring
            _ = p ^ (m - 1) * q := by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
        have hxpow : wGenA p m x ^ (p ^ (m - 1)) = 1 := by
          have h := wGenA_pow_modulus p m x; rwa [universalBaseModulus_of_pos hx1] at h
        rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul, hexp, pow_mul, hxpow, one_pow, inv_one]
      rw [hprod1, mul_one]
    have hfix_act : universalActHom p m g.right wD = wD := by
      suffices ∀ k : ℕ, ((universalAutPhi p m)⁻¹ ^ k) wD = wD from
        this (Multiplicative.toAdd g.right).val
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', MulAut.mul_apply, ih]
        change (universalAutPhi p m).symm wD = wD
        rw [MulEquiv.symm_apply_eq]; exact hfix_phi.symm
    exact SemidirectProduct.ext (by simp [hfix_act, mul_comm]) (by simp)

/-- The subgroup $D$ lies in the center of $U$: $D \le Z(U)$. -/
theorem universalSubgroupD_le_center (p m : ℕ) [Fact p.Prime] :
    universalSubgroupD p m ≤ Subgroup.center (UniversalGroupU p m) :=
  universalSubgroupD_le_iff.mpr (uGenD_mem_center p m)

/-- The subgroup $D$ is normal in $U$. -/
instance instNormalUniversalSubgroupD (p m : ℕ) [Fact p.Prime] : (universalSubgroupD p m).Normal :=
  Subgroup.normal_of_le_center (universalSubgroupD_le_center p m)

/-- For $2 \le m$, the generator `uGenD p m` has prime order $p$. -/
theorem orderOf_uGenD {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    orderOf (uGenD p m) = p := by
  let i0 : Fin p := ⟨0, hp.out.pos⟩
  let iL : Fin p := ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩
  refine orderOf_eq_prime ?_ ?_
  · have hcomm : Commute (uGenA p m i0 ^ (p ^ (m - 1))) (uGenA p m iL ^ (p ^ (m - 2))) := by
      simp only [uGenA_def, ← map_pow]; exact (Commute.all _ _).map SemidirectProduct.inl
    have hL1 : 1 ≤ iL.val := by have := hp.out.two_le; dsimp [iL]; omega
    rw [uGenD_def, hcomm.mul_pow, ← pow_mul, ← pow_mul,
      show p ^ (m - 1) * p = p ^ m by rw [← pow_succ, show m - 1 + 1 = m by omega],
      show p ^ (m - 2) * p = p ^ (m - 1) by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega],
      uGenA_zero_pow_eq_one, uGenA_pow_eq_one_of_pos hL1, one_mul]
  · intro h1
    have hleft : (uGenD p m).left i0 = 1 := by rw [h1]; rfl
    have hne : i0 ≠ iL := fun h ↦ by
      have hv := congrArg Fin.val h; have := hp.out.two_le; dsimp [i0, iL] at hv; omega
    have huD : (uGenD p m).left = wGenA p m i0 ^ (p ^ (m - 1)) * wGenA p m iL ^ (p ^ (m - 2)) := by
      simp [uGenD_def, uGenA_def, ← map_pow, ← map_mul, i0, iL]
    rw [huD, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, wGenA_apply_self,
      wGenA_apply_ne p m hne, one_pow, mul_one, ofAdd_one_pow_eq] at hleft
    exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.out.pos (m - 1))
      (Nat.pow_lt_pow_right hp.out.one_lt (by omega))
      ((ZMod.natCast_eq_zero_iff (p ^ (m - 1)) (p ^ m)).mp (Multiplicative.ofAdd.injective hleft))

/-- For $2 \le m$, $|D| = p$. -/
theorem natCard_universalSubgroupD {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    Nat.card (universalSubgroupD p m) = p := by
  rw [universalSubgroupD_def, Nat.card_zpowers, orderOf_uGenD hm]

/-- The family $\mathcal{N}$ of normal subgroups $N \trianglelefteq U$ satisfying
$D \le N \le \Phi(U)$, $N \cap \langle a_0 \rangle = \{1\}$, and $U' \not\le N$. -/
def universalNormalSetN (p m : ℕ) [hp : Fact p.Prime] : Set (Subgroup (UniversalGroupU p m)) :=
  {N | N.Normal ∧ universalSubgroupD p m ≤ N ∧ N ≤ frattini (UniversalGroupU p m) ∧
    N ⊓ Subgroup.zpowers (uGenA p m ⟨0, hp.out.pos⟩) = ⊥ ∧
    ¬ _root_.commutator (UniversalGroupU p m) ≤ N}

/-- Definitional expansion of `universalNormalSetN`. -/
theorem universalNormalSetN_def (p m : ℕ) [hp : Fact p.Prime] : universalNormalSetN p m =
    {N | N.Normal ∧ universalSubgroupD p m ≤ N ∧ N ≤ frattini (UniversalGroupU p m) ∧
      N ⊓ Subgroup.zpowers (uGenA p m ⟨0, hp.out.pos⟩) = ⊥ ∧
      ¬ _root_.commutator (UniversalGroupU p m) ≤ N} := by rfl

@[simp, grind =]
theorem mem_universalNormalSetN_iff {p m : ℕ} [hp : Fact p.Prime]
    {N : Subgroup (UniversalGroupU p m)} :
    N ∈ universalNormalSetN p m ↔
      N.Normal ∧ universalSubgroupD p m ≤ N ∧ N ≤ frattini (UniversalGroupU p m) ∧
        N ⊓ Subgroup.zpowers (uGenA p m ⟨0, hp.out.pos⟩) = ⊥ ∧
        ¬ _root_.commutator (UniversalGroupU p m) ≤ N := Iff.rfl

end UniversalConstruction

/-! ### 2. Derived Subgroup, Maximal Subgroup $M$, and Frattini Subgroup $\Phi(U)$ -/

section BasicUFacts

/-- Each generator $a_i$ ($0 \le i < p$) equals the iterated commutator $[a_0, _i b_0]$ for
$2 \le m$. -/
theorem uGenA_eq_iterRightComm {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) (i : Fin p) :
    uGenA p m i = iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) i.val := by
  suffices ∀ n : ℕ, (hn : n < p) →
      uGenA p m ⟨n, hn⟩ = iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) n from
    this i.val i.isLt
  intro n; induction n with
  | zero => intro _; rw [iterRightComm_zero]
  | succ n ih =>
    intro hn
    rw [iterRightComm_succ, ← ih (Nat.lt_of_succ_lt hn), uGenA_def (p := p) (m := m) ⟨n, _⟩,
      rightComm_inl_uGenB hm, universalAutPhi_apply, universalEndPhi_wGenA_of_lt p m hn,
      inv_mul_cancel_left, ← uGenA_def]

/-- For $2 \le m$, $U$ is $2$-generated by $\{a_0, b_0\}$. -/
theorem closure_uGenA_zero_uGenB {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    Subgroup.closure ({uGenA p m ⟨0, hp.out.pos⟩, uGenB p m} : Set (UniversalGroupU p m)) = ⊤ := by
  let H := Subgroup.closure ({uGenA p m ⟨0, hp.out.pos⟩, uGenB p m} : Set (UniversalGroupU p m))
  have ha0 : uGenA p m ⟨0, hp.out.pos⟩ ∈ H := Subgroup.subset_closure (by simp)
  have hb0 : uGenB p m ∈ H := Subgroup.subset_closure (by simp)
  have hiter : ∀ k : ℕ, iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) k ∈ H := by
    intro k; induction k with
    | zero => rw [iterRightComm_zero]; exact ha0
    | succ k ih =>
      rw [iterRightComm_succ, rightComm_def]
      exact H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem ih) (H.inv_mem hb0)) ih) hb0
  have hinl : ∀ w : UniversalBaseW p m, SemidirectProduct.inl w ∈ H := fun w ↦ by
    change w ∈ H.comap SemidirectProduct.inl
    rw [← universalBaseW_eq_prod_wGenA p m w]
    refine Subgroup.prod_mem (H.comap SemidirectProduct.inl) fun i _ ↦ ?_
    refine Subgroup.pow_mem (H.comap SemidirectProduct.inl) ?_ _
    change uGenA p m i ∈ H
    rw [uGenA_eq_iterRightComm hm i]; exact hiter i.val
  have hinr : ∀ r : Multiplicative (ZMod (p ^ (m - 1))), SemidirectProduct.inr r ∈ H := fun r ↦ by
    have hr : r = (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd r).val := by
      rw [ofAdd_one_pow_eq, ZMod.natCast_zmod_val, ofAdd_toAdd]
    rw [hr, map_pow, ← uGenB_def]; exact H.pow_mem hb0 _
  rw [eq_top_iff]; intro g _
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  exact H.mul_mem (hinl g.left) (hinr g.right)

/-- `UniversalGroupU p m` is a finite $p$-group. -/
theorem isPGroup_universalGroupU (p m : ℕ) [Fact p.Prime] : IsPGroup p (UniversalGroupU p m) := by
  refine IsPGroup.of_card (n := m + (m - 1) * (p - 1) + (m - 1)) ?_
  rw [SemidirectProduct.card, natCard_universalBaseW, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, ← pow_add]

/-- For $2 \le m$, $|U| = p^{(m - 1)(p + 1) + 1}$. -/
theorem natCard_universalGroupU {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    Nat.card (UniversalGroupU p m) = p ^ ((m - 1) * (p + 1) + 1) := by
  rw [SemidirectProduct.card, natCard_universalBaseW, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod, ← pow_add]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  rw [hq]; simp only [Nat.add_sub_cancel]; ring

/-- Abelianization projection $U \to \langle a_0 \rangle \times \langle b_0 \rangle$. -/
def universalAbProj (p m : ℕ) [hp : Fact p.Prime] :
    UniversalGroupU p m →*
      Multiplicative (ZMod (universalBaseModulus p m ⟨0, hp.out.pos⟩)) ×
        Multiplicative (ZMod (p ^ (m - 1))) where
  toFun x := (x.left ⟨0, hp.out.pos⟩, x.right)
  map_one' := rfl
  map_mul' x y := Prod.ext
    (by simp only [SemidirectProduct.mul_left, Pi.mul_apply, universalActHom_apply_zero,
      Prod.fst_mul])
    rfl

/-- Evaluation of `universalAbProj`. -/
theorem universalAbProj_apply (p m : ℕ) [hp : Fact p.Prime] (x : UniversalGroupU p m) :
    universalAbProj p m x = (x.left ⟨0, hp.out.pos⟩, x.right) := by rfl

private lemma universalAbProj_surjective (p m : ℕ) [hp : Fact p.Prime] :
    Function.Surjective (universalAbProj p m) := by
  rintro ⟨a, b⟩
  let u : UniversalGroupU p m :=
    ⟨Pi.mulSingle (M := fun i ↦ Multiplicative (ZMod (universalBaseModulus p m i)))
      ⟨0, hp.out.pos⟩ a, b⟩
  refine ⟨u, Prod.ext ?_ rfl⟩
  exact Pi.mulSingle_eq_same
    (M := fun i ↦ Multiplicative (ZMod (universalBaseModulus p m i))) ⟨0, hp.out.pos⟩ a

private lemma ker_universalAbProj_le_closure (p m : ℕ) [hp : Fact p.Prime] :
    (universalAbProj p m).ker ≤
      Subgroup.closure {uGenA p m i | (i : Fin p) (_ : 1 ≤ i.val)} := by
  let C := Subgroup.closure {uGenA p m i | (i : Fin p) (_ : 1 ≤ i.val)}
  intro x hx
  obtain ⟨hx0, hxr⟩ : x.left ⟨0, hp.out.pos⟩ = 1 ∧ x.right = 1 := Prod.mk.inj hx
  rw [← SemidirectProduct.inl_left_mul_inr_right x, hxr, map_one, mul_one]
  change x.left ∈ C.comap SemidirectProduct.inl
  rw [← universalBaseW_eq_prod_wGenA p m x.left]
  refine Subgroup.prod_mem (C.comap SemidirectProduct.inl) fun i _ ↦ ?_
  rcases eq_zero_or_pos i.val with hi0 | hipos
  · have hi : i = ⟨0, hp.out.pos⟩ := Fin.ext hi0
    rw [hi, hx0, toAdd_one, ZMod.val_zero, pow_zero]; exact Subgroup.one_mem _
  · exact Subgroup.pow_mem (C.comap SemidirectProduct.inl)
      (Subgroup.subset_closure ⟨i, hipos, rfl⟩) _

/-- For $2 \le m$, the derived subgroup $U'$ is generated by $\{a_1, \ldots, a_{p-1}\}$. -/
theorem commutator_universalGroupU_eq_closure_uGenA {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    _root_.commutator (UniversalGroupU p m) =
      Subgroup.closure {uGenA p m i | (i : Fin p) (_ : 1 ≤ i.val)} := by
  refine le_antisymm
    ((Group.Abelianization.commutator_le_ker (universalAbProj p m)).trans
      (ker_universalAbProj_le_closure p m)) ?_
  rw [Subgroup.closure_le]
  rintro _ ⟨i, hi, rfl⟩
  rw [uGenA_eq_iterRightComm hm i]; exact iterRightComm_mem_commutator _ _ hi

/-- Kernel of `universalAbProj` equals `commutator (UniversalGroupU p m)`. -/
theorem ker_universalAbProj_eq_commutator {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    (universalAbProj p m).ker = _root_.commutator (UniversalGroupU p m) := by
  refine le_antisymm ?_ (Group.Abelianization.commutator_le_ker (universalAbProj p m))
  rw [commutator_universalGroupU_eq_closure_uGenA hm]
  exact ker_universalAbProj_le_closure p m

/-- Iterated-commutator generating description of $U'$ for $2 \le m$. -/
theorem commutator_universalGroupU_eq_closure_iterRightComm {p m : ℕ} [hp : Fact p.Prime]
    (hm : 2 ≤ m) :
    _root_.commutator (UniversalGroupU p m) =
      Subgroup.closure {iterRightComm (uGenA p m ⟨0, hp.out.pos⟩) (uGenB p m) i |
        (i : ℕ) (_ : 1 ≤ i ∧ i ≤ p - 1)} := by
  rw [commutator_universalGroupU_eq_closure_uGenA hm]
  congr 1; ext g; constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.val, ⟨hi, by have := i.isLt; omega⟩, (uGenA_eq_iterRightComm hm i).symm⟩
  · rintro ⟨i, ⟨hi1, hip⟩, rfl⟩
    have hilt : i < p := by have := hp.out.pos; omega
    exact ⟨⟨i, hilt⟩, hi1, uGenA_eq_iterRightComm hm ⟨i, hilt⟩⟩

/-- The derived subgroup $U'$ is contained in `SemidirectProduct.inl.range`. -/
theorem commutator_universalGroupU_le_range_inl {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    _root_.commutator (UniversalGroupU p m) ≤ SemidirectProduct.inl.range := by
  rw [commutator_universalGroupU_eq_closure_uGenA hm, Subgroup.closure_le]
  rintro _ ⟨i, _, rfl⟩; exact ⟨wGenA p m i, rfl⟩

/-- For $2 \le m$, the derived subgroup $U'$ is commutative. -/
theorem isMulCommutative_commutator_universalGroupU {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    IsMulCommutative (_root_.commutator (UniversalGroupU p m)) := by
  refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
  obtain ⟨wa, hwa⟩ := commutator_universalGroupU_le_range_inl hm a.2
  obtain ⟨wb, hwb⟩ := commutator_universalGroupU_le_range_inl hm b.2
  change (a : UniversalGroupU p m) * b = b * a
  rw [← hwa, ← hwb, ← map_mul, ← map_mul, mul_comm]

/-- For $2 \le m$, $U$ is metabelian. -/
theorem isMetabelian_universalGroupU {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    Group.IsMetabelian (UniversalGroupU p m) :=
  Group.isMetabelian_iff_isMulCommutative_commutator.mpr
    (isMulCommutative_commutator_universalGroupU hm)

/-- For $2 \le m$, $U$ is solvable. -/
theorem isSolvable_universalGroupU {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    Group.IsSolvable (UniversalGroupU p m) := by
  have : Group.IsMetabelian (UniversalGroupU p m) := isMetabelian_universalGroupU hm
  infer_instance

/-- For $2 \le m$, $U$ has derived length $2$. -/
theorem derivedLength_universalGroupU {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    Group.derivedLength (UniversalGroupU p m) = 2 := by
  have : Group.IsMetabelian (UniversalGroupU p m) := isMetabelian_universalGroupU hm
  have : Group.IsSolvable (UniversalGroupU p m) := isSolvable_universalGroupU hm
  have hle : Group.derivedLength (UniversalGroupU p m) ≤ 2 :=
    (Group.derivedLength_le_two_iff_isMetabelian (G := UniversalGroupU p m)).mpr inferInstance
  have hgt : 1 < Group.derivedLength (UniversalGroupU p m) := by
    rw [Group.lt_derivedLength_iff (G := UniversalGroupU p m), Subgroup.derivedSeries_one]
    intro hbot
    have ha1_mem : uGenA p m ⟨1, hp.out.one_lt⟩ ∈ _root_.commutator (UniversalGroupU p m) := by
      rw [commutator_universalGroupU_eq_closure_uGenA hm]
      exact Subgroup.subset_closure ⟨⟨1, hp.out.one_lt⟩, le_rfl, rfl⟩
    rw [hbot, Subgroup.mem_bot] at ha1_mem
    have hord := orderOf_uGenA_of_pos (p := p) (m := m) (i := ⟨1, hp.out.one_lt⟩) le_rfl
    rw [ha1_mem, orderOf_one] at hord
    have := one_lt_pow₀ hp.out.one_lt (by omega : m - 1 ≠ 0); omega
  omega

/-- For $2 \le m$, $\exp(U') = p^{m-1}$. -/
theorem exponent_commutator_universalGroupU {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    Monoid.exponent (_root_.commutator (UniversalGroupU p m)) = p ^ (m - 1) := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext ?_
    have hxker : (x : UniversalGroupU p m) ∈ (universalAbProj p m).ker := by
      rw [ker_universalAbProj_eq_commutator hm]; exact x.2
    obtain ⟨hx0, hxr⟩ : (x : UniversalGroupU p m).left ⟨0, hp.out.pos⟩ = 1 ∧
        (x : UniversalGroupU p m).right = 1 := Prod.mk.inj hxker
    have hxinl : (x : UniversalGroupU p m) =
        SemidirectProduct.inl (x : UniversalGroupU p m).left := by
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right (x : UniversalGroupU p m)]
      rw [hxr, map_one, mul_one]
    change (x : UniversalGroupU p m) ^ (p ^ (m - 1)) = 1
    rw [hxinl, ← map_pow]
    suffices (x : UniversalGroupU p m).left ^ (p ^ (m - 1)) = 1 by rw [this, map_one]
    ext j; rw [Pi.pow_apply, Pi.one_apply]
    rcases eq_zero_or_pos j.val with hj0 | hjpos
    · have hj : j = ⟨0, hp.out.pos⟩ := Fin.ext hj0
      rw [hj, hx0, one_pow]
    · have hpow := pow_card_eq_one' (x := (x : UniversalGroupU p m).left j)
      have hcard : Nat.card (Multiplicative (ZMod (universalBaseModulus p m j))) = p ^ (m - 1) := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, universalBaseModulus_of_pos hjpos]
      rwa [hcard] at hpow
  · have ha1_mem : uGenA p m ⟨1, hp.out.one_lt⟩ ∈ _root_.commutator (UniversalGroupU p m) := by
      rw [commutator_universalGroupU_eq_closure_uGenA hm]
      exact Subgroup.subset_closure ⟨⟨1, hp.out.one_lt⟩, le_rfl, rfl⟩
    let a1Sub : _root_.commutator (UniversalGroupU p m) := ⟨uGenA p m ⟨1, hp.out.one_lt⟩, ha1_mem⟩
    have hord : orderOf a1Sub = p ^ (m - 1) := by
      rw [Subgroup.orderOf_mk, orderOf_uGenA_of_pos le_rfl]
    have hdvd := Monoid.order_dvd_exponent a1Sub
    rwa [hord] at hdvd

/-- For $2 \le m$, $|U'| = p^{(m - 1)(p - 1)}$. -/
theorem natCard_commutator_universalGroupU {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    Nat.card (_root_.commutator (UniversalGroupU p m)) = p ^ ((m - 1) * (p - 1)) := by
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (universalAbProj p m).ker
  have hq : Nat.card (UniversalGroupU p m ⧸ (universalAbProj p m).ker) = p ^ m * p ^ (m - 1) := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
      (universalAbProj_surjective p m)).toEquiv, Nat.card_prod,
      Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, Nat.card_zmod, universalBaseModulus_zero]
  rw [hq, ker_universalAbProj_eq_commutator hm, SemidirectProduct.card, natCard_universalBaseW,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hlag
  have hlhs : p ^ (m + (m - 1) * (p - 1)) * p ^ (m - 1) =
      (p ^ m * p ^ (m - 1)) * p ^ ((m - 1) * (p - 1)) := by rw [pow_add]; ring
  rw [hlhs] at hlag
  exact (Nat.mul_left_cancel (mul_pos (pow_pos hp.out.pos m) (pow_pos hp.out.pos (m - 1)))
    hlag).symm

/-- The canonical abelian maximal subgroup $M = \langle b_0^p \rangle W$ of $U$. -/
def universalMaximalM (p m : ℕ) [Fact p.Prime] : Subgroup (UniversalGroupU p m) :=
  Subgroup.zpowers (uGenB p m ^ p) ⊔ SemidirectProduct.inl.range

/-- Definitional expansion of `universalMaximalM`. -/
theorem universalMaximalM_def (p m : ℕ) [Fact p.Prime] :
    universalMaximalM p m = Subgroup.zpowers (uGenB p m ^ p) ⊔ SemidirectProduct.inl.range := by rfl

/-- Characterization of `universalMaximalM` as the preimage of $\langle b_0^p \rangle$. -/
theorem universalMaximalM_eq_comap (p m : ℕ) [Fact p.Prime] :
    universalMaximalM p m = (Subgroup.zpowers
      ((Multiplicative.ofAdd (1 : ZMod (p ^ (m - 1)))) ^ p)).comap
        SemidirectProduct.rightHom := by
  apply le_antisymm
  · rw [universalMaximalM_def, sup_le_iff]
    refine ⟨Subgroup.zpowers_le.mpr ?_, ?_⟩
    · rw [Subgroup.mem_comap, map_pow, uGenB_def, SemidirectProduct.rightHom_inr]
      exact Subgroup.mem_zpowers _
    · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
      intro x hx; simp [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
  · intro x hx
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hx
    change ((Multiplicative.ofAdd 1) ^ p) ^ z = x.right at hz
    rw [← SemidirectProduct.inl_left_mul_inr_right x, ← hz, map_zpow, map_pow, ← uGenB_def,
      universalMaximalM_def]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right ⟨x.left, rfl⟩)
      (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers _ z))

/-- `universalMaximalM p m` is normal in `UniversalGroupU p m`. -/
instance instNormalUniversalMaximalM (p m : ℕ) [Fact p.Prime] :
    (universalMaximalM p m).Normal := by
  rw [universalMaximalM_eq_comap]; infer_instance

private lemma universalActHom_eq_one_of_mem_universalMaximalM (p m : ℕ) [Fact p.Prime]
    {x : UniversalGroupU p m} (hx : x ∈ universalMaximalM p m) :
    universalActHom p m x.right = 1 := by
  rw [universalMaximalM_eq_comap] at hx
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hx
  change ((Multiplicative.ofAdd 1) ^ p) ^ z = x.right at hz
  rw [← hz, map_zpow, universalActHom_pow_prime, one_zpow]

/-- `universalMaximalM p m` is commutative. -/
instance instIsMulCommutativeUniversalMaximalM (p m : ℕ) [Fact p.Prime] :
    IsMulCommutative (universalMaximalM p m) := by
  refine ⟨⟨fun a b ↦ Subtype.ext (SemidirectProduct.ext ?_ (by simp [mul_comm]))⟩⟩
  simp [universalActHom_eq_one_of_mem_universalMaximalM p m a.2,
    universalActHom_eq_one_of_mem_universalMaximalM p m b.2, mul_comm]

/-- For $2 \le m$, $M = \langle b_0^p \rangle W$ is a maximal proper subgroup of $U$. -/
theorem isCoatom_universalMaximalM {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    IsCoatom (universalMaximalM p m) := by
  refine Subgroup.isCoatom_of_index_prime ?_
  rw [universalMaximalM_eq_comap,
    Subgroup.index_comap_of_surjective _ SemidirectProduct.rightHom_surjective]
  let g0 : Multiplicative (ZMod (p ^ (m - 1))) := Multiplicative.ofAdd 1
  let H := Subgroup.zpowers (g0 ^ p)
  have hord : orderOf (g0 ^ p) = p ^ (m - 2) := by
    rw [orderOf_pow' g0 hp.out.ne_zero, orderOf_ofAdd_one_prime_pow p (m - 1),
      Nat.gcd_eq_right (dvd_pow_self p (by omega : m - 1 ≠ 0)),
      show p ^ (m - 1) = p ^ (m - 2) * p by rw [← pow_succ, show m - 2 + 1 = m - 1 by omega],
      Nat.mul_div_cancel _ hp.out.pos]
  have hlag := H.index_mul_card
  rw [Nat.card_zpowers, hord, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hlag
  have hlag' : H.index * p ^ (m - 2) = p * p ^ (m - 2) :=
    hlag.trans (by rw [mul_comm, ← pow_succ, show m - 2 + 1 = m - 1 by omega])
  have hidx : H.index = p := Nat.mul_right_cancel (pow_pos hp.out.pos (m - 2)) hlag'
  change H.index.Prime; rw [hidx]; exact hp.out

private lemma pow_universalMaximalM (p m : ℕ) [Fact p.Prime] {x : UniversalGroupU p m}
    (hx : x ∈ universalMaximalM p m) (k : ℕ) :
    (x ^ k).left = x.left ^ k ∧ (x ^ k).right = x.right ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hact : universalActHom p m (x ^ k).right = 1 :=
      universalActHom_eq_one_of_mem_universalMaximalM p m ((universalMaximalM p m).pow_mem hx k)
    refine ⟨?_, ?_⟩
    · rw [pow_succ, SemidirectProduct.mul_left, hact, MulAut.one_apply, ih.1, pow_succ]
    · rw [pow_succ, SemidirectProduct.mul_right, ih.2, pow_succ]

/-- Exponent of $M = \langle b_0^p \rangle W$ is $p^m$. -/
theorem exponent_universalMaximalM (p m : ℕ) [hp : Fact p.Prime] :
    Monoid.exponent (universalMaximalM p m) = p ^ m := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext ?_
    obtain ⟨hl, hr⟩ := pow_universalMaximalM p m x.2 (p ^ m)
    refine SemidirectProduct.ext ?_ ?_
    · change ((x : UniversalGroupU p m) ^ (p ^ m)).left = 1
      rw [hl]; ext j; rw [Pi.pow_apply, Pi.one_apply]
      rcases eq_zero_or_pos j.val with hj0 | hjpos
      · have hj : j = ⟨0, hp.out.pos⟩ := Fin.ext hj0
        have hpow := pow_card_eq_one' (x := (x : UniversalGroupU p m).left j)
        have hcard : Nat.card (Multiplicative (ZMod (universalBaseModulus p m j))) = p ^ m := by
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hj, universalBaseModulus_zero]
        rwa [hcard] at hpow
      · obtain ⟨q, hq⟩ := pow_dvd_pow p (Nat.sub_le m 1)
        have hpow := pow_card_eq_one' (x := (x : UniversalGroupU p m).left j)
        have hcard :
            Nat.card (Multiplicative (ZMod (universalBaseModulus p m j))) = p ^ (m - 1) := by
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, universalBaseModulus_of_pos hjpos]
        rw [hcard] at hpow
        rw [hq, pow_mul, hpow, one_pow]
    · change ((x : UniversalGroupU p m) ^ (p ^ m)).right = 1
      obtain ⟨q, hq⟩ := pow_dvd_pow p (Nat.sub_le m 1)
      have hpow := pow_card_eq_one' (x := (x : UniversalGroupU p m).right)
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hpow
      rw [hr, hq, pow_mul, hpow, one_pow]
  · have ha0_mem : uGenA p m ⟨0, hp.out.pos⟩ ∈ universalMaximalM p m :=
      Subgroup.mem_sup_right ⟨wGenA p m ⟨0, hp.out.pos⟩, rfl⟩
    have hord : orderOf (⟨uGenA p m ⟨0, hp.out.pos⟩, ha0_mem⟩ : universalMaximalM p m) = p ^ m := by
      rw [Subgroup.orderOf_mk, orderOf_uGenA_zero]
    rw [← hord]; exact Monoid.order_dvd_exponent _

/-- Modulo-$p$ reduction homomorphism on `Multiplicative (ZMod n)` when `p ∣ n`. -/
def zmodModPHom (p : ℕ) {n : ℕ} (hdvd : p ∣ n) :
    Multiplicative (ZMod n) →* Multiplicative (ZMod p) where
  toFun x := Multiplicative.ofAdd (ZMod.castHom hdvd (ZMod p) (Multiplicative.toAdd x))
  map_one' := by simp
  map_mul' x y := by
    change Multiplicative.ofAdd (ZMod.castHom hdvd (ZMod p)
      (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
    rw [map_add, ofAdd_add]

/-- Evaluation of `zmodModPHom`. -/
@[simp, grind =]
theorem zmodModPHom_apply (p : ℕ) {n : ℕ} (hdvd : p ∣ n) (x : Multiplicative (ZMod n)) :
    zmodModPHom p hdvd x =
      Multiplicative.ofAdd (ZMod.castHom hdvd (ZMod p) (Multiplicative.toAdd x)) := by rfl

/-- Frattini-quotient projection $U \to (\mathbb{Z}/p\mathbb{Z})^2$ for $2 \le m$. -/
def universalModPHom {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    UniversalGroupU p m →* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
  let h0 : p ∣ universalBaseModulus p m ⟨0, hp.out.pos⟩ := by
    rw [universalBaseModulus_zero]; exact dvd_pow_self p (by omega)
  let h1 : p ∣ p ^ (m - 1) := dvd_pow_self p (by omega : m - 1 ≠ 0)
  (MonoidHom.prodMap (zmodModPHom p h0) (zmodModPHom p h1)).comp (universalAbProj p m)

/-- Membership criterion for the kernel of `universalModPHom`. -/
theorem mem_ker_universalModPHom_iff {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m)
    {x : UniversalGroupU p m} :
    x ∈ (universalModPHom hm).ker ↔
      p ∣ (Multiplicative.toAdd (x.left ⟨0, hp.out.pos⟩)).val ∧
        p ∣ (Multiplicative.toAdd x.right).val := by
  have hcast {n : ℕ} [NeZero n] (hdvd : p ∣ n) (z : Multiplicative (ZMod n)) :
      zmodModPHom p hdvd z = 1 ↔ p ∣ (Multiplicative.toAdd z).val := by
    change Multiplicative.ofAdd (ZMod.castHom hdvd (ZMod p) (Multiplicative.toAdd z)) = 1 ↔ _
    rw [ofAdd_eq_one]
    conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd z)]
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
  rw [MonoidHom.mem_ker, Prod.ext_iff]
  exact and_congr (hcast _ (x.left ⟨0, hp.out.pos⟩)) (hcast _ x.right)

private lemma frattini_le_ker_universalModPHom {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    frattini (UniversalGroupU p m) ≤ (universalModPHom hm).ker := by
  rw [(isPGroup_universalGroupU p m).frattini_le_iff]
  let f := universalModPHom (p := p) (m := m) hm
  let e := QuotientGroup.rangeKerLift f
  have hinj := QuotientGroup.rangeKerLift_injective f
  refine ⟨⟨⟨fun a b ↦ hinj (by rw [map_mul, map_mul, mul_comm])⟩⟩, fun q ↦ hinj ?_⟩
  rw [map_pow, map_one]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · have hpow := pow_card_eq_one' (x := (e q).1.1)
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hpow
  · have hpow := pow_card_eq_one' (x := (e q).1.2)
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hpow

private lemma ker_universalModPHom_le_closure {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    (universalModPHom hm).ker ≤
      Subgroup.closure ({uGenA p m ⟨0, hp.out.pos⟩ ^ p, uGenB p m ^ p} ∪
        {uGenA p m i | (i : Fin p) (_ : 1 ≤ i.val)}) := by
  let F := Subgroup.closure ({uGenA p m ⟨0, hp.out.pos⟩ ^ p, uGenB p m ^ p} ∪
    {uGenA p m i | (i : Fin p) (_ : 1 ≤ i.val)})
  intro x hx
  obtain ⟨⟨q0, hq0⟩, ⟨qr, hqr⟩⟩ := (mem_ker_universalModPHom_iff hm).mp hx
  have hxinl : SemidirectProduct.inl x.left ∈ F := by
    change x.left ∈ F.comap SemidirectProduct.inl
    rw [← universalBaseW_eq_prod_wGenA p m x.left]
    refine Subgroup.prod_mem (F.comap SemidirectProduct.inl) fun i _ ↦ ?_
    rcases eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = ⟨0, hp.out.pos⟩ := Fin.ext hi0
      rw [hi, hq0, pow_mul]
      refine Subgroup.pow_mem (F.comap SemidirectProduct.inl) ?_ q0
      rw [Subgroup.mem_comap, map_pow, ← uGenA_def]
      exact Subgroup.subset_closure (Or.inl (Set.mem_insert _ _))
    · refine Subgroup.pow_mem (F.comap SemidirectProduct.inl) ?_ _
      exact Subgroup.subset_closure (Or.inr ⟨i, hipos, rfl⟩)
  have hxinr : SemidirectProduct.inr x.right ∈ F := by
    have hr : x.right = (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd x.right).val := by
      rw [ofAdd_one_pow_eq, ZMod.natCast_zmod_val, ofAdd_toAdd]
    rw [hr, hqr, pow_mul, map_pow, map_pow, ← uGenB_def]
    exact F.pow_mem (Subgroup.subset_closure (Or.inl (by simp))) qr
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact F.mul_mem hxinl hxinr

/-- For $2 \le m$, $\Phi(U) = \langle a_0^p, a_1, \ldots, a_{p-1}, b_0^p \rangle$. -/
theorem frattini_universalGroupU_eq_closure {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    frattini (UniversalGroupU p m) =
      Subgroup.closure ({uGenA p m ⟨0, hp.out.pos⟩ ^ p, uGenB p m ^ p} ∪
        {uGenA p m i | (i : Fin p) (_ : 1 ≤ i.val)}) := by
  have hU := isPGroup_universalGroupU p m
  apply le_antisymm
    ((frattini_le_ker_universalModPHom hm).trans (ker_universalModPHom_le_closure hm))
  rw [Subgroup.closure_le]
  rintro g (hg | ⟨i, hi, rfl⟩)
  · rcases Set.mem_insert_iff.mp hg with rfl | hb
    · have hmem := Subgroup.pow_mem_agemo (p := p) (k := 1)
        (Subgroup.mem_top (uGenA p m ⟨0, hp.out.pos⟩))
      rw [pow_one] at hmem; exact hU.top_agemo_one_le_frattini hmem
    · rw [Set.mem_singleton_iff.mp hb]
      have hmem := Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top (uGenB p m))
      rw [pow_one] at hmem; exact hU.top_agemo_one_le_frattini hmem
  · refine hU.commutator_le_frattini ?_
    rw [commutator_universalGroupU_eq_closure_uGenA hm]
    exact Subgroup.subset_closure ⟨i, hi, rfl⟩

/-- Kernel of `universalModPHom` equals `frattini (UniversalGroupU p m)`. -/
theorem ker_universalModPHom_eq_frattini {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    (universalModPHom hm).ker = frattini (UniversalGroupU p m) :=
  le_antisymm
    ((frattini_universalGroupU_eq_closure (p := p) (m := m) hm) ▸
      ker_universalModPHom_le_closure hm)
    (frattini_le_ker_universalModPHom hm)

/-- For $2 \le m$, $\Phi(U) \le M$. -/
theorem frattini_universalGroupU_le_universalMaximalM {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    frattini (UniversalGroupU p m) ≤ universalMaximalM p m :=
  frattini_le_coatom (isCoatom_universalMaximalM hm)

/-- For $2 \le m$, $\langle a_0, \Phi(U) \rangle = M$. -/
theorem closure_insert_uGenA_zero_frattini {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    Subgroup.closure (insert (uGenA p m ⟨0, hp.out.pos⟩)
      (frattini (UniversalGroupU p m) : Set (UniversalGroupU p m))) = universalMaximalM p m := by
  let L := Subgroup.closure (insert (uGenA p m ⟨0, hp.out.pos⟩)
    (frattini (UniversalGroupU p m) : Set (UniversalGroupU p m)))
  apply le_antisymm
  · rw [Subgroup.closure_le, Set.insert_subset_iff]
    exact ⟨Subgroup.mem_sup_right ⟨wGenA p m ⟨0, hp.out.pos⟩, rfl⟩,
      frattini_universalGroupU_le_universalMaximalM hm⟩
  · have hfrat_sub : (frattini (UniversalGroupU p m) : Set (UniversalGroupU p m)) ⊆
        (L : Set (UniversalGroupU p m)) :=
      fun x hx ↦ Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
    rw [universalMaximalM_def, sup_le_iff]
    refine ⟨Subgroup.zpowers_le.mpr (hfrat_sub ?_), ?_⟩
    · rw [frattini_universalGroupU_eq_closure hm]
      exact Subgroup.subset_closure (Or.inl (by simp))
    · rintro _ ⟨w, rfl⟩
      change w ∈ L.comap SemidirectProduct.inl
      rw [← universalBaseW_eq_prod_wGenA p m w]
      refine Subgroup.prod_mem (L.comap SemidirectProduct.inl) fun i _ ↦
        Subgroup.pow_mem _ ?_ _
      rcases eq_zero_or_pos i.val with hi0 | hipos
      · have hi : i = ⟨0, hp.out.pos⟩ := Fin.ext hi0
        rw [hi]
        exact Subgroup.subset_closure (Set.mem_insert _ _)
      · refine hfrat_sub ?_
        rw [frattini_universalGroupU_eq_closure hm]
        exact Subgroup.subset_closure (Or.inr ⟨i, hipos, rfl⟩)

/-- For $2 \le m$, $\exp(\Phi(U)) = p^{m-1}$. -/
theorem exponent_frattini_universalGroupU {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    Monoid.exponent (frattini (UniversalGroupU p m)) = p ^ (m - 1) := by
  refine Nat.dvd_antisymm ?_ ?_
  · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext ?_
    have hxM := frattini_universalGroupU_le_universalMaximalM hm x.2
    obtain ⟨hl, hr⟩ := pow_universalMaximalM p m hxM (p ^ (m - 1))
    have hxker : (x : UniversalGroupU p m) ∈ (universalModPHom hm).ker := by
      rw [ker_universalModPHom_eq_frattini hm]; exact x.2
    obtain ⟨⟨q0, hq0⟩, _⟩ := (mem_ker_universalModPHom_iff hm).mp hxker
    refine SemidirectProduct.ext ?_ ?_
    · change ((x : UniversalGroupU p m) ^ (p ^ (m - 1))).left = 1
      rw [hl]; ext j; rw [Pi.pow_apply, Pi.one_apply]
      rcases eq_zero_or_pos j.val with hj0 | hjpos
      · have hj : j = ⟨0, hp.out.pos⟩ := Fin.ext hj0
        rw [hj]
        have hz : (x : UniversalGroupU p m).left ⟨0, hp.out.pos⟩ =
            (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd
              ((x : UniversalGroupU p m).left ⟨0, hp.out.pos⟩)).val := by
          rw [ofAdd_one_pow_eq, ZMod.natCast_zmod_val, ofAdd_toAdd]
        rw [hz, hq0, ← pow_mul, show p * q0 * p ^ (m - 1) = p ^ m * q0 by
          calc p * q0 * p ^ (m - 1) = (p ^ (m - 1) * p) * q0 := by ring
            _ = p ^ m * q0 := by rw [← pow_succ, show m - 1 + 1 = m by omega],
          pow_mul, ofAdd_one_pow_eq, universalBaseModulus_zero, ZMod.natCast_self,
          ofAdd_zero, one_pow]
      · have hpow := pow_card_eq_one' (x := (x : UniversalGroupU p m).left j)
        have hcard :
            Nat.card (Multiplicative (ZMod (universalBaseModulus p m j))) = p ^ (m - 1) := by
          rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, universalBaseModulus_of_pos hjpos]
        rwa [hcard] at hpow
    · change ((x : UniversalGroupU p m) ^ (p ^ (m - 1))).right = 1
      have hpow := pow_card_eq_one' (x := (x : UniversalGroupU p m).right)
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hpow
      rw [hr, hpow]
  · have ha1_mem : uGenA p m ⟨1, hp.out.one_lt⟩ ∈ frattini (UniversalGroupU p m) := by
      rw [frattini_universalGroupU_eq_closure hm]
      exact Subgroup.subset_closure (Or.inr ⟨⟨1, hp.out.one_lt⟩, le_rfl, rfl⟩)
    let a1Sub : frattini (UniversalGroupU p m) := ⟨uGenA p m ⟨1, hp.out.one_lt⟩, ha1_mem⟩
    have hord : orderOf a1Sub = p ^ (m - 1) := by
      rw [Subgroup.orderOf_mk, orderOf_uGenA_of_pos le_rfl]
    have hdvd := Monoid.order_dvd_exponent a1Sub
    rwa [hord] at hdvd

/-- For $2 \le m$, `Group.rank (UniversalGroupU p m) = 2`. -/
theorem rank_universalGroupU {p m : ℕ} [hp : Fact p.Prime] (hm : 2 ≤ m) :
    Group.rank (UniversalGroupU p m) = 2 := by
  classical
  have hle : Group.rank (UniversalGroupU p m) ≤ 2 := by
    let S : Finset (UniversalGroupU p m) := {uGenA p m ⟨0, hp.out.pos⟩, uGenB p m}
    have hcl : Subgroup.closure (S : Set (UniversalGroupU p m)) = ⊤ := by
      rw [Finset.coe_insert, Finset.coe_singleton]
      exact closure_uGenA_zero_uGenB hm
    exact (Group.rank_le hcl).trans Finset.card_le_two
  have hncyc : ¬ IsCyclic (UniversalGroupU p m) := fun hcyc ↦ by
    have : IsMulCommutative (UniversalGroupU p m) := ⟨⟨hcyc.commGroup.mul_comm⟩⟩
    have : Group.IsSolvable (UniversalGroupU p m) := isSolvable_universalGroupU hm
    have h0 := (Group.derivedLength_le_one_iff_isMulCommutative (G := UniversalGroupU p m)).mpr
      inferInstance
    rw [derivedLength_universalGroupU hm] at h0; omega
  rw [Group.isCyclic_iff_rank_le_one] at hncyc; omega

end BasicUFacts

end Papers.arxiv_2401_07834


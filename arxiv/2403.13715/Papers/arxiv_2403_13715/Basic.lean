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

public import PaperLib.GroupTheory.GroupAction.BranchGroup.CongruenceQuotient
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# Rooted Cycle Automorphisms and Directed Automorphisms on the $p$-adic Tree

This module formalizes the tree-automorphism foundations from Section 1 (and Equation `\label{Z1}`
from Section 2) of Elena Maini, *Multi-EGS-groups: exponent of congruence quotients*
(`arXiv:2403.13715`, `main.tex`), under standard Lean axioms on
the canonical $p$-ary rooted tree `TreeAut (Fin p)`:

1. **Cyclic shift and rigid rooted cycle automorphism (`lastRay`, `finCycle`, `rootedCycle`,
   `rootedCycleZMod`)**:
   The final ray letter `lastRay p`, the cyclic shift `finCycle p` on `Fin p`, the rigid rooted
   $p$-cycle `rootedCycle p` ($a \in \mathrm{Aut}\mathcal{T}$), its $\mathbb{F}_p$-indexed powers
   `rootedCycleZMod` and homomorphism `rootedCycleZModHom`, section conjugation identities, and
   $p$-th power section product formulas.
2. **Directed automorphisms along rays $P_j$ and subgroups $B^{(j)}$ (`cyclicShiftIdx`,
   `directedAutomaton`, `directedAutomorphism`, `directedSubgroup`)**:
   Off-ray coordinate indexing `cyclicShiftIdx`, the invertible Mealy automaton
   `directedAutomaton j e` defining `directedAutomorphism j e` along ray $P_j$, the uniqueness
   criterion `eq_directedAutomorphism_iff`, additive homomorphism `directedAutomorphismHom j`,
   conjugation formulas by powers of `rootedCycle p`, and the elementary abelian
   $p$-subgroups `directedSubgroup j W` ($B^{(j)} \simeq E^{(j)}$).

Multi-EGS-groups, multi-GGS-groups, GGS-groups, the Gupta–Sidki group, diagonal ray-shift
conjugation, and the Sylow iterated wreath upper bound are developed in
`Papers.arxiv_2403_13715.MultiEgs`.

## Composition convention

`TreeAut (Fin p)` uses standard left-action composition `(g * h) u = g (h u)` (`wreathMk_mul`),
whereas Maini writes right-action composition `(f g)(u) = g(f(u))` and `x^y = y^{-1} x y`. Because
reversing multiplication turns right conjugation `g^a = a^{-1} ·_R g ·_R a` into left conjugation
`MulAut.conj a g = a * g * a⁻¹`, both conventions define the exact same permutations on words in
`List (Fin p)`: `rootedCycle p`, `directedAutomorphism j e`, and `directedSubgroup j W` coincide
as subsets of $\mathrm{Aut}((\mathrm{Fin}\,p)^*)$, and `rootedCycle p * g * (rootedCycle p)⁻¹`
shifts first-level sections by `x ↦ g.restrictLetter (x - 1)` just as in `\label{EQconjugatebya}`.

## Main declarations

- `lastRay`, `finCycle`, `rootedCycle`, `rootedCycleZMod`,
  `rootedCycleZModHom`
- `restrictLetter_conj_rootedCycle`, `restrictLetter_conj_rootedCycle_pow`,
  `restrictLetter_conj_rootedCycle_zpow`,
  `restrictLetter_mul_rootedCycle_inv_pow_self`,
  `restrictLetter_rootedCycle_pow_mul_pow_self`
- `cyclicShiftIdx`, `directedAutomaton`, `directedAutomorphism`,
  `eq_directedAutomorphism_iff`, `directedAutomorphismHom`,
  `conj_rootedCycle_pow_directedAutomorphism`, `directedSubgroup`,
  `directedSubgroupMulEquiv`

## Source correspondence

Anchored to `main.tex`:

- Section 1, rooted cycle $a$ and Equations `\label{EQconjugatebya}`, `\label{EQpth_powers}`
  (ll. 99–121): `lastRay`, `finCycle`, `rootedCycle`,
  `rootedCycleZMod`, `rootedCycleZModHom`,
  `restrictLetter_conj_rootedCycle`, `restrictLetter_conj_rootedCycle_pow`,
  `restrictLetter_mul_rootedCycle_inv_pow_self`,
  `restrictLetter_rootedCycle_pow_mul_pow_self`.
- Section 1, directed automorphisms along $P_j$ and subgroups $B^{(j)}$ (ll. 125–151):
  `cyclicShiftIdx`, `directedAutomaton`, `directedAutomorphism`,
  `eq_directedAutomorphism_iff`, `directedAutomorphismHom`,
  `directedSubgroup`, `directedSubgroupMulEquiv`.
- Section 2, Equation `\label{Z1}` (ll. 356–368):
  `conj_rootedCycle_pow_directedAutomorphism`,
  `restrictLetter_conj_rootedCycle_pow_directedAutomorphism_self`,
  `restrictLetter_conj_rootedCycle_pow_directedAutomorphism_of_ne`,
  `truncHom_two_conj_rootedCycle_pow_directedAutomorphism`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_13715

open TreeAut

open scoped Fin.CommRing

/-! ### 1. Cyclic Shift and Rooted Cycle Automorphism -/

section RootedCycleExplicit

variable (p : ℕ) [NeZero p]

/-- The final alphabet letter `p - 1` in `Fin p`, corresponding to the $p$-th ray label in
$1$-indexed notation $\{1, \dots, p\}$. -/
def lastRay : Fin p :=
  ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩

/-- Definitional unfolding of `lastRay p`. -/
theorem lastRay_def : lastRay p = ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ := rfl

@[simp, grind =]
theorem val_lastRay : (lastRay p).val = p - 1 := rfl

/-- In the additive group `Fin p`, `lastRay p` equals `-1` for every `p ≥ 1`. -/
theorem lastRay_eq_neg_one : lastRay p = -1 := by
  apply eq_neg_of_add_eq_zero_left
  rcases eq_or_ne p 1 with rfl | hp1
  · exact Subsingleton.elim _ _
  · have hp2 : 2 ≤ p := by
      have hp0 : 0 < p := NeZero.pos p
      omega
    ext
    rw [Fin.val_add, val_lastRay, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt hp2,
      Nat.sub_add_cancel (by omega), Nat.mod_self]

@[simp, grind =]
theorem lastRay_add_one : lastRay p + 1 = 0 := by
  rw [lastRay_eq_neg_one, neg_add_cancel]

/-- Cyclic shift permutation `x ↦ x + 1` on `Fin p`, corresponding to the $p$-cycle
$(1\;2\;\dots\;p) \in \mathrm{Sym}(p)$. -/
def finCycle : Equiv.Perm (Fin p) where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := add_sub_cancel_right x 1
  right_inv x := sub_add_cancel x 1

/-- Definitional unfolding of `finCycle p`. -/
theorem finCycle_def :
    finCycle p =
      { toFun := fun x ↦ x + 1
        invFun := fun x ↦ x - 1
        left_inv := fun x ↦ add_sub_cancel_right x 1
        right_inv := fun x ↦ sub_add_cancel x 1 } := rfl

/-- Rigid rooted $p$-cycle automorphism $a \in \mathrm{Aut}((\mathrm{Fin}\,p)^*)$, permuting the
first-level subtrees by `finCycle p` with trivial first-level sections. -/
def rootedCycle : TreeAut (Fin p) :=
  wreathMk (finCycle p) 1

/-- Definitional unfolding of `rootedCycle p` as `wreathMk (finCycle p) 1`. -/
theorem rootedCycle_def : rootedCycle p = wreathMk (finCycle p) 1 := rfl

@[simp, grind =]
theorem firstLevelPerm_rootedCycle : (rootedCycle p).firstLevelPerm = finCycle p :=
  firstLevelPerm_wreathMk (finCycle p) 1

end RootedCycleExplicit

section RootedCycleImplicit

variable {p : ℕ} [NeZero p]

@[simp, grind =]
theorem finCycle_apply (x : Fin p) : finCycle p x = x + 1 := rfl

@[simp, grind =]
theorem finCycle_symm_apply (x : Fin p) : (finCycle p).symm x = x - 1 := rfl

@[simp, grind =]
theorem finCycle_inv_apply (x : Fin p) : (finCycle p)⁻¹ x = x - 1 := rfl

/-- Iterating `finCycle p` $k$ times (`k : ℕ`) adds `(k : Fin p)`. -/
@[simp, grind =]
theorem finCycle_pow_apply (k : ℕ) (x : Fin p) : (finCycle p ^ k) x = x + (k : Fin p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, finCycle_apply, Nat.cast_succ, add_assoc]

/-- Iterating `finCycle p` by an integer exponent `k : ℤ` adds `(k : Fin p)`. -/
@[simp, grind =]
theorem finCycle_zpow_apply (k : ℤ) (x : Fin p) : (finCycle p ^ k) x = x + (k : Fin p) := by
  cases k with
  | ofNat n =>
    change (finCycle p ^ (n : ℤ)) x = x + ((n : ℤ) : Fin p)
    rw [zpow_natCast, finCycle_pow_apply, Int.cast_natCast]
  | negSucc n =>
    apply (finCycle p ^ (n + 1)).injective
    have hinv : (finCycle p ^ (n + 1)) ((finCycle p ^ Int.negSucc n) x) = x := by
      rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add,
        show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, zpow_zero, Equiv.Perm.one_apply]
    rw [hinv, finCycle_pow_apply, add_assoc]
    have hzero : (Int.negSucc n : Fin p) + ((n + 1 : ℕ) : Fin p) = 0 := by
      rw [← Int.cast_natCast, ← Int.cast_add,
        show Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 by omega, Int.cast_zero]
    rw [hzero, add_zero]

@[simp, grind =]
theorem restrictLetter_rootedCycle (x : Fin p) : (rootedCycle p).restrictLetter x = 1 :=
  restrictLetter_wreathMk (finCycle p) 1 x

/-- Natural powers of `rootedCycle p` act rigidly by `finCycle p ^ k` at the root. -/
theorem rootedCycle_pow (k : ℕ) : rootedCycle p ^ k = wreathMk (finCycle p ^ k) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, rootedCycle_def, wreathMk_mul, ← pow_succ']
    congr 1

/-- Integer powers of `rootedCycle p` act rigidly by `finCycle p ^ k` at the root. -/
theorem rootedCycle_zpow (k : ℤ) : rootedCycle p ^ k = wreathMk (finCycle p ^ k) 1 := by
  cases k with
  | ofNat n =>
    change rootedCycle p ^ (n : ℤ) = wreathMk (finCycle p ^ (n : ℤ)) 1
    rw [zpow_natCast, rootedCycle_pow, zpow_natCast]
  | negSucc n =>
    rw [zpow_negSucc, rootedCycle_pow, wreathMk_inv, zpow_negSucc]
    rfl

@[simp, grind =]
theorem restrictLetter_rootedCycle_pow (k : ℕ) (x : Fin p) :
    (rootedCycle p ^ k).restrictLetter x = 1 := by
  rw [rootedCycle_pow, restrictLetter_wreathMk, Pi.one_apply]

@[simp, grind =]
theorem restrictLetter_rootedCycle_zpow (k : ℤ) (x : Fin p) :
    (rootedCycle p ^ k).restrictLetter x = 1 := by
  rw [rootedCycle_zpow, restrictLetter_wreathMk, Pi.one_apply]

@[grind =]
theorem restrictLetter_rootedCycle_inv (x : Fin p) :
    (rootedCycle p)⁻¹.restrictLetter x = 1 := by
  have h := restrictLetter_rootedCycle_zpow (p := p) (-1 : ℤ) x
  rwa [zpow_neg_one] at h

end RootedCycleImplicit

section RootedCycleSelfPow

variable (p : ℕ) [NeZero p]

/-- The $p$-th power of `finCycle p` is the identity permutation. -/
@[simp]
theorem finCycle_pow_self : finCycle p ^ p = 1 := by
  ext x
  rw [finCycle_pow_apply, Fin.natCast_self, add_zero, Equiv.Perm.one_apply]

/-- The $p$-th power of `rootedCycle p` is the identity tree automorphism. -/
@[simp]
theorem rootedCycle_pow_self : rootedCycle p ^ p = 1 := by
  rw [rootedCycle_pow, finCycle_pow_self, wreathMk_one]

end RootedCycleSelfPow

section RootedCycleZMod

variable {p : ℕ} [NeZero p]

private theorem rootedCycle_pow_mod (k : ℕ) : rootedCycle p ^ (k % p) = rootedCycle p ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k p]
  rw [pow_add, pow_mul, rootedCycle_pow_self, one_pow, one_mul]

/-- Power $a^e \in \mathrm{Aut}((\mathrm{Fin}\,p)^*)$ of `rootedCycle p` indexed by an element
$e \in \mathbb{F}_p = \mathrm{ZMod}\,p$. -/
def rootedCycleZMod (e : ZMod p) : TreeAut (Fin p) :=
  rootedCycle p ^ e.val

/-- Definitional unfolding of `rootedCycleZMod e`. -/
theorem rootedCycleZMod_def (e : ZMod p) : rootedCycleZMod e = rootedCycle p ^ e.val := rfl

/-- Coercing `k : ℕ` into `ZMod p` gives `rootedCycle p ^ k`. -/
theorem rootedCycleZMod_natCast (k : ℕ) :
    rootedCycleZMod (k : ZMod p) = rootedCycle p ^ k := by
  rw [rootedCycleZMod_def, ZMod.val_natCast, rootedCycle_pow_mod]

@[simp, grind =]
theorem rootedCycleZMod_zero : rootedCycleZMod (0 : ZMod p) = 1 := by
  simpa using rootedCycleZMod_natCast (p := p) 0

@[simp, grind =]
theorem rootedCycleZMod_one : rootedCycleZMod (1 : ZMod p) = rootedCycle p := by
  simpa using rootedCycleZMod_natCast (p := p) 1

@[simp, grind =]
theorem rootedCycleZMod_add (e₁ e₂ : ZMod p) :
    rootedCycleZMod (e₁ + e₂) = rootedCycleZMod e₁ * rootedCycleZMod e₂ := by
  rw [rootedCycleZMod_def, rootedCycleZMod_def, rootedCycleZMod_def, ZMod.val_add,
    rootedCycle_pow_mod, pow_add]

end RootedCycleZMod

section RootedCycleZModHomExplicit

variable (p : ℕ) [NeZero p]

/-- Group homomorphism $\mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z}) \to
\mathrm{Aut}((\mathrm{Fin}\,p)^*)$ sending $e \mapsto a^e$. -/
def rootedCycleZModHom : Multiplicative (ZMod p) →* TreeAut (Fin p) where
  toFun x := rootedCycleZMod x.toAdd
  map_one' := rootedCycleZMod_zero
  map_mul' x y := rootedCycleZMod_add x.toAdd y.toAdd

/-- Definitional unfolding of `rootedCycleZModHom p`. -/
theorem rootedCycleZModHom_def (x : Multiplicative (ZMod p)) :
    rootedCycleZModHom p x = rootedCycleZMod x.toAdd := rfl

end RootedCycleZModHomExplicit

section RootedCycleSections

variable {p : ℕ} [NeZero p]

@[simp, grind =]
theorem rootedCycleZModHom_apply (x : Multiplicative (ZMod p)) :
    rootedCycleZModHom p x = rootedCycleZMod x.toAdd := rfl

@[simp, grind =]
theorem rootedCycleZMod_neg (e : ZMod p) :
    rootedCycleZMod (-e) = (rootedCycleZMod e)⁻¹ :=
  map_inv (rootedCycleZModHom p) (Multiplicative.ofAdd e)

theorem rootedCycleZMod_sub (e₁ e₂ : ZMod p) :
    rootedCycleZMod (e₁ - e₂) = rootedCycleZMod e₁ * (rootedCycleZMod e₂)⁻¹ :=
  map_div (rootedCycleZModHom p) (Multiplicative.ofAdd e₁) (Multiplicative.ofAdd e₂)

/-- Coercing `k : ℤ` into `ZMod p` gives `rootedCycle p ^ k`. -/
theorem rootedCycleZMod_intCast (k : ℤ) :
    rootedCycleZMod (k : ZMod p) = rootedCycle p ^ k := by
  have h := map_zpow (rootedCycleZModHom p) (Multiplicative.ofAdd (1 : ZMod p)) k
  have h1 : (Multiplicative.ofAdd (1 : ZMod p) ^ k).toAdd = (k : ZMod p) := by
    change k • (1 : ZMod p) = (k : ZMod p)
    rw [zsmul_one]
  rw [rootedCycleZModHom_apply, h1, rootedCycleZModHom_apply, toAdd_ofAdd,
    rootedCycleZMod_one] at h
  exact h

/-- Natural powers of `rootedCycleZMod e` multiply the exponent in `ZMod p`. -/
theorem rootedCycleZMod_pow (e : ZMod p) (k : ℕ) :
    rootedCycleZMod e ^ k = rootedCycleZMod ((k : ZMod p) * e) := by
  have h := (map_pow (rootedCycleZModHom p) (Multiplicative.ofAdd e) k).symm
  have hk : (Multiplicative.ofAdd e ^ k).toAdd = (k : ZMod p) * e := by
    change k • e = (k : ZMod p) * e
    rw [nsmul_eq_mul]
  rw [rootedCycleZModHom_apply, toAdd_ofAdd, rootedCycleZModHom_apply, hk] at h
  exact h

/-- Integer powers of `rootedCycleZMod e` multiply the exponent in `ZMod p`. -/
theorem rootedCycleZMod_zpow (e : ZMod p) (k : ℤ) :
    rootedCycleZMod e ^ k = rootedCycleZMod ((k : ZMod p) * e) := by
  have h := (map_zpow (rootedCycleZModHom p) (Multiplicative.ofAdd e) k).symm
  have hk : (Multiplicative.ofAdd e ^ k).toAdd = (k : ZMod p) * e := by
    change k • e = (k : ZMod p) * e
    rw [zsmul_eq_mul]
  rw [rootedCycleZModHom_apply, toAdd_ofAdd, rootedCycleZModHom_apply, hk] at h
  exact h

@[simp]
theorem rootedCycleZMod_pow_self (e : ZMod p) : rootedCycleZMod e ^ p = 1 := by
  rw [rootedCycleZMod_pow, CharP.cast_eq_zero, zero_mul, rootedCycleZMod_zero]

@[simp, grind =]
theorem firstLevelPerm_rootedCycleZMod (e : ZMod p) :
    (rootedCycleZMod e).firstLevelPerm = finCycle p ^ e.val := by
  rw [rootedCycleZMod_def, firstLevelPerm_pow, firstLevelPerm_rootedCycle]

@[simp, grind =]
theorem restrictLetter_rootedCycleZMod (e : ZMod p) (x : Fin p) :
    (rootedCycleZMod e).restrictLetter x = 1 :=
  restrictLetter_rootedCycle_pow e.val x

/-- Conjugating any $g \in \mathrm{Aut}((\mathrm{Fin}\,p)^*)$ by `rootedCycle p ^ k` (`k : ℤ`)
shifts its single-letter sections by `x ↦ g.restrictLetter (x - k)`. -/
theorem restrictLetter_conj_rootedCycle_zpow (g : TreeAut (Fin p)) (k : ℤ) (x : Fin p) :
    (rootedCycle p ^ k * g * (rootedCycle p ^ k)⁻¹).restrictLetter x =
      g.restrictLetter (x - (k : Fin p)) := by
  rw [← zpow_neg, restrictLetter_mul, restrictLetter_rootedCycle_zpow, mul_one, restrictLetter_mul,
    restrictLetter_rootedCycle_zpow, one_mul, firstLevelPerm_zpow, firstLevelPerm_rootedCycle,
    finCycle_zpow_apply, Int.cast_neg, sub_eq_add_neg]

/-- Conjugating any $g \in \mathrm{Aut}((\mathrm{Fin}\,p)^*)$ by `rootedCycle p ^ k` (`k : ℕ`)
shifts its single-letter sections by `x ↦ g.restrictLetter (x - k)`. -/
theorem restrictLetter_conj_rootedCycle_pow (g : TreeAut (Fin p)) (k : ℕ) (x : Fin p) :
    (rootedCycle p ^ k * g * (rootedCycle p ^ k)⁻¹).restrictLetter x =
      g.restrictLetter (x - (k : Fin p)) := by
  simpa using restrictLetter_conj_rootedCycle_zpow g (k : ℤ) x

/-- Conjugating any $g \in \mathrm{Aut}((\mathrm{Fin}\,p)^*)$ by `rootedCycle p` shifts its
first-level sections cyclically:
$(a g a^{-1})|_x = g|_{x - 1}$. -/
theorem restrictLetter_conj_rootedCycle (g : TreeAut (Fin p)) (x : Fin p) :
    (rootedCycle p * g * (rootedCycle p)⁻¹).restrictLetter x = g.restrictLetter (x - 1) := by
  have h := restrictLetter_conj_rootedCycle_pow g 1 x
  rwa [pow_one, Nat.cast_one] at h

end RootedCycleSections

private theorem wreathMk_pow_apply {X : Type*} (τ : Equiv.Perm X) (f : X → TreeAut X) :
    ∀ m : ℕ,
      (wreathMk τ f) ^ m =
        wreathMk (τ ^ m)
          (fun x ↦ ((List.range m).reverse.map fun k ↦ f ((τ ^ k) x)).prod)
  | 0 => by
    simp only [pow_zero, List.range_zero, List.reverse_nil, List.map_nil, List.prod_nil]
    exact wreathMk_one.symm
  | m + 1 => by
    rw [pow_succ', wreathMk_pow_apply τ f m, wreathMk_mul, pow_succ']
    congr 1
    funext x
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons]

section RootedCyclePowers

variable {p : ℕ} [NeZero p]

/-- For $g \in \mathrm{St}(1)$ and $s \in \mathbb{N}$, $(a^s g)^p$ fixes the first level. -/
theorem rootedCycle_pow_mul_pow_self_mem_levelStabilizer_one {g : TreeAut (Fin p)}
    (hg : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1) (s : ℕ) :
    (rootedCycle p ^ s * g) ^ p ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1 := by
  have hg1 : g.firstLevelPerm = 1 := (mem_levelStabilizer_one_iff.mp hg).2
  rw [mem_levelStabilizer_one_iff]
  refine ⟨Subgroup.mem_top _, ?_⟩
  rw [firstLevelPerm_pow, firstLevelPerm_mul, hg1, mul_one, firstLevelPerm_pow,
    firstLevelPerm_rootedCycle, ← pow_mul, mul_comm s p, pow_mul, finCycle_pow_self, one_pow]

/-- For $g \in \mathrm{St}(1)$, $(g a^{-1})^p$ fixes the first level. -/
theorem mul_rootedCycle_inv_pow_self_mem_levelStabilizer_one {g : TreeAut (Fin p)}
    (hg : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1) :
    (g * (rootedCycle p)⁻¹) ^ p ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1 := by
  have hg1 : g.firstLevelPerm = 1 := (mem_levelStabilizer_one_iff.mp hg).2
  rw [mem_levelStabilizer_one_iff]
  refine ⟨Subgroup.mem_top _, ?_⟩
  rw [firstLevelPerm_pow, firstLevelPerm_mul, hg1, one_mul, firstLevelPerm_inv,
    firstLevelPerm_rootedCycle, inv_pow, finCycle_pow_self, inv_one]

/-- Section formula for $p$-th powers `(rootedCycle p ^ s * g) ^ p`:
for $g \in \mathrm{St}(1)$, the section at $x \in \mathrm{Fin}\,p$ is the descending product
$\prod_{k = p - 1}^{0} g|_{x + k s}$. -/
theorem restrictLetter_rootedCycle_pow_mul_pow_self {g : TreeAut (Fin p)}
    (hg : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1) (s : ℕ) (x : Fin p) :
    ((rootedCycle p ^ s * g) ^ p).restrictLetter x =
      ((List.finRange p).reverse.map fun k : Fin p ↦
        g.restrictLetter (x + ((k.1 * s : ℕ) : Fin p))).prod := by
  have hg1 : g.firstLevelPerm = 1 := (mem_levelStabilizer_one_iff.mp hg).2
  have hmul : rootedCycle p ^ s * g = wreathMk (finCycle p ^ s) g.restrictLetter := by
    conv_lhs => rw [← wreathMk_firstLevelPerm_restrictLetter g, hg1, rootedCycle_pow]
    rw [wreathMk_mul]
    simp
  rw [hmul, wreathMk_pow_apply, restrictLetter_wreathMk]
  have hrange : List.range p = (List.finRange p).map Fin.val :=
    (List.map_coe_finRange_eq_range (n := p)).symm
  rw [hrange, ← List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  simp only [Function.comp_apply, ← pow_mul, finCycle_pow_apply]
  rw [mul_comm s k.1]

/-- Specialization of `restrictLetter_rootedCycle_pow_mul_pow_self` at $s = 1$: $((a g)^p)|_x =
g|_{x + (p - 1)} \cdots g|_{x + 1} g|_x$. -/
theorem restrictLetter_rootedCycle_mul_pow_self {g : TreeAut (Fin p)}
    (hg : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1) (x : Fin p) :
    ((rootedCycle p * g) ^ p).restrictLetter x =
      ((List.finRange p).reverse.map fun k : Fin p ↦ g.restrictLetter (x + k)).prod := by
  have h := restrictLetter_rootedCycle_pow_mul_pow_self hg 1 x
  rw [pow_one] at h
  rw [h]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  rw [mul_one, Fin.cast_val_eq_self]

/-- Section formula for $p$-th powers `(g * (rootedCycle p)⁻¹) ^ p`:
for $g \in \mathrm{St}(1)$, the section at $x \in \mathrm{Fin}\,p$ is the ascending product
$g|_x g|_{x + 1} \cdots g|_{x + (p - 1)}$. -/
theorem restrictLetter_mul_rootedCycle_inv_pow_self {g : TreeAut (Fin p)}
    (hg : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1) (x : Fin p) :
    ((g * (rootedCycle p)⁻¹) ^ p).restrictLetter x =
      ((List.finRange p).map fun k : Fin p ↦ g.restrictLetter (x + k)).prod := by
  have hg1 : g.firstLevelPerm = 1 := (mem_levelStabilizer_one_iff.mp hg).2
  have haux : ∀ m : ℕ,
      (g * (rootedCycle p)⁻¹) ^ m * rootedCycle p ^ m ∈
        levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1 ∧
      ∀ y : Fin p,
        ((g * (rootedCycle p)⁻¹) ^ m * rootedCycle p ^ m).restrictLetter y =
          ((List.range m).map fun k : ℕ ↦ g.restrictLetter (y + (k : Fin p))).prod := by
    intro m
    induction m with
    | zero =>
      refine ⟨(levelStabilizer _ 1).one_mem, fun y ↦ ?_⟩
      simp
    | succ m ih =>
      set P := (g * (rootedCycle p)⁻¹) ^ m * rootedCycle p ^ m
      set Q := (rootedCycle p ^ (m : ℤ))⁻¹ * g * rootedCycle p ^ (m : ℤ)
      have heq : (g * (rootedCycle p)⁻¹) ^ (m + 1) * rootedCycle p ^ (m + 1) = P * Q := by
        simp only [P, Q, zpow_natCast]
        rw [pow_succ (g * (rootedCycle p)⁻¹) m, pow_succ' (rootedCycle p) m]
        group
      have hQ1 : Q.firstLevelPerm = 1 := by simp [Q, hg1]
      have hP1 : P.firstLevelPerm = 1 := (mem_levelStabilizer_one_iff.mp ih.1).2
      rw [heq]
      refine ⟨mem_levelStabilizer_one_iff.mpr ⟨Subgroup.mem_top _, by simp [hP1, hQ1]⟩, fun y ↦ ?_⟩
      rw [restrictLetter_mul, hQ1, Equiv.Perm.one_apply, ih.2 y, List.range_succ, List.map_append,
        List.map_singleton, List.prod_append, List.prod_singleton]
      congr 1
      have hQsec := restrictLetter_conj_rootedCycle_zpow g (-(m : ℤ)) y
      rw [Int.cast_neg, sub_neg_eq_add, Int.cast_natCast] at hQsec
      rw [← hQsec]
      simp [Q]
  have hp := (haux p).2 x
  rw [rootedCycle_pow_self, mul_one] at hp
  rw [hp, ← List.map_coe_finRange_eq_range (n := p), List.map_map]
  congr 1
  refine List.map_congr_left fun k _ ↦ ?_
  simp

end RootedCyclePowers

section RootedCyclePrimeExplicit

variable (p : ℕ) [Fact p.Prime]

private theorem finCycle_ne_one_aux : finCycle p ≠ 1 := by
  intro h
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h0 : (finCycle p 0).val = ((1 : Equiv.Perm (Fin p)) 0).val :=
    congrArg (fun σ : Equiv.Perm (Fin p) ↦ (σ 0).val) h
  rw [finCycle_apply, zero_add, Equiv.Perm.one_apply, Fin.val_one', Fin.val_zero,
    Nat.mod_eq_of_lt hp2] at h0
  exact one_ne_zero h0

/-- For prime $p$, the cyclic shift `finCycle p` has order $p$. -/
@[simp]
theorem orderOf_finCycle : orderOf (finCycle p) = p :=
  orderOf_eq_prime (finCycle_pow_self p) (finCycle_ne_one_aux p)

/-- For prime $p$, the rooted cycle automorphism `rootedCycle p` has order $p$. -/
@[simp]
theorem orderOf_rootedCycle : orderOf (rootedCycle p) = p :=
  orderOf_eq_prime (rootedCycle_pow_self p) fun h ↦
    finCycle_ne_one_aux p (by simpa using congrArg firstLevelPerm h)

/-- For prime $p$, the map `e ↦ rootedCycleZMod e` is injective on `ZMod p`. -/
theorem rootedCycleZMod_injective : Function.Injective (rootedCycleZMod (p := p)) := by
  intro e₁ e₂ h
  have hsub : rootedCycleZMod (e₁ - e₂) = 1 := by
    rw [rootedCycleZMod_sub, h, mul_inv_cancel]
  rw [rootedCycleZMod_def, ← orderOf_dvd_iff_pow_eq_one, orderOf_rootedCycle] at hsub
  exact sub_eq_zero.mp
    ((ZMod.val_eq_zero (e₁ - e₂)).mp (Nat.eq_zero_of_dvd_of_lt hsub (e₁ - e₂).val_lt))

end RootedCyclePrimeExplicit

section RootedCyclePrimeImplicit

variable {p : ℕ} [Fact p.Prime]

/-- For prime $p$, `rootedCycle p` does not belong to the first-level stabilizer of any subgroup
$G \le \mathrm{Aut}((\mathrm{Fin}\,p)^*)$. -/
theorem rootedCycle_notMem_levelStabilizer_one {G : Subgroup (TreeAut (Fin p))} :
    rootedCycle p ∉ levelStabilizer G 1 := by
  rw [mem_levelStabilizer_one_iff, firstLevelPerm_rootedCycle]
  exact fun h ↦ finCycle_ne_one_aux p h.2

/-- For prime $p$, `rootedCycleZMod e = 1` holds if and only if `e = 0`. -/
@[simp, grind =]
theorem rootedCycleZMod_eq_one_iff {e : ZMod p} : rootedCycleZMod e = 1 ↔ e = 0 :=
  ⟨fun h ↦ rootedCycleZMod_injective p (h.trans rootedCycleZMod_zero.symm),
    fun h ↦ h ▸ rootedCycleZMod_zero⟩

end RootedCyclePrimeImplicit

/-! ### 2. Directed Automorphisms Along $P_j$ and Subgroups $B^{(j)}$ -/

section CyclicShiftIdx

/-- Cyclic coordinate index in `Fin (p - 1)` attached to an off-ray letter `x ≠ j` in `Fin p`,
sending `j + 1, j + 2, …, j + (p - 1)` to `0, 1, …, p - 2` respectively. -/
def cyclicShiftIdx {p : ℕ} {x j : Fin p} (hx : x ≠ j) : Fin (p - 1) :=
  ⟨(x - j).val - 1, by
    let _ : NeZero p := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt)⟩
    have hsub : x - j ≠ 0 := sub_ne_zero.mpr hx
    have hpos : 0 < (x - j).val := Nat.pos_of_ne_zero fun hv ↦ hsub (Fin.ext hv)
    have hlt : (x - j).val < p := (x - j).isLt
    omega⟩

@[simp, grind =]
theorem val_cyclicShiftIdx {p : ℕ} {x j : Fin p} (hx : x ≠ j) :
    (cyclicShiftIdx hx).val = (x - j).val - 1 := rfl

/-- Translation invariance of `cyclicShiftIdx` under adding `k : Fin p` to both `x` and `j`. -/
@[simp]
theorem cyclicShiftIdx_add_right {p : ℕ} {x j : Fin p} (k : Fin p) (hx : x ≠ j) :
    cyclicShiftIdx (show x + k ≠ j + k from by
      let _ : NeZero p := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt)⟩
      exact fun h ↦ hx (add_right_cancel h)) = cyclicShiftIdx hx := by
  let _ : NeZero p := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt x.isLt)⟩
  ext
  simp [add_sub_add_right_eq_sub]

end CyclicShiftIdx

section DirectedAutomorphismsNeZero

variable {p : ℕ} [NeZero p]

/-- Relative to `lastRay p`, `cyclicShiftIdx hx` for `x ≠ lastRay p` is simply `⟨x.val, _⟩`. -/
@[simp]
theorem cyclicShiftIdx_lastRay {x : Fin p} (hx : x ≠ lastRay p) :
    cyclicShiftIdx hx =
      ⟨x.val, by
        have hne : x.val ≠ p - 1 := fun h ↦ hx (Fin.ext h)
        have hlt : x.val < p := x.isLt
        omega⟩ := by
  have hne : x.val ≠ p - 1 := fun h ↦ hx (Fin.ext h)
  have hlt : x.val < p - 1 := by
    have := x.isLt
    omega
  have hp2 : 2 ≤ p := by omega
  ext
  rw [val_cyclicShiftIdx, lastRay_eq_neg_one, sub_neg_eq_add, Fin.val_add, Fin.val_one',
    Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt (by omega)]
  change (x.val + 1) - 1 = x.val
  omega

private theorem add_natCast_succ_ne_self (j : Fin p) (i : Fin (p - 1)) :
    j + ((i.val + 1 : ℕ) : Fin p) ≠ j := by
  intro h
  have hzero : ((i.val + 1 : ℕ) : Fin p) = 0 := add_eq_left.mp h
  have hlt : i.val + 1 < p := by omega
  have hval := congrArg Fin.val hzero
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hlt, Fin.val_zero] at hval
  omega

private theorem cyclicShiftIdx_add_natCast_succ (j : Fin p) (i : Fin (p - 1)) :
    cyclicShiftIdx (add_natCast_succ_ne_self j i) = i := by
  have hlt : i.val + 1 < p := by omega
  ext
  rw [val_cyclicShiftIdx, add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt hlt]
  omega

/-- Invertible Mealy automaton on state set `Option (ZMod p)` generating the directed automorphism
along ray $P_j$ with defining vector $e \in (\mathbb{F}_p)^{p-1}$ from state `none`, and
`rootedCycleZMod a` from state `some a`. -/
def directedAutomaton (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    MealyAutomaton (Option (ZMod p)) (Fin p) where
  output
    | none => 1
    | some a => finCycle p ^ a.val
  step
    | none, x => if hx : x = j then none else some (e (cyclicShiftIdx hx))
    | some _, _ => some 0

private theorem toTreeAut_directedAutomaton_some_zero (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    (directedAutomaton j e).toTreeAut (some 0) = 1 := by
  ext1 w
  induction w with
  | nil => simp
  | cons x u ih =>
    rw [MealyAutomaton.toTreeAut_cons, one_apply]
    have hout : (directedAutomaton j e).output (some 0) = 1 := by simp [directedAutomaton]
    have hstep : (directedAutomaton j e).step (some 0) x = some 0 := rfl
    rw [hout, hstep, Equiv.Perm.one_apply, ih, one_apply]

private theorem toTreeAut_directedAutomaton_some (j : Fin p) (e : Fin (p - 1) → ZMod p)
    (a : ZMod p) :
    (directedAutomaton j e).toTreeAut (some a) = rootedCycleZMod a := by
  rw [MealyAutomaton.toTreeAut_eq_wreathMk, rootedCycleZMod_def, rootedCycle_pow]
  congr 1
  funext x
  exact toTreeAut_directedAutomaton_some_zero j e

/-- Directed automorphism $b \in \mathrm{St}(1)$ along the constant ray $P_j = (j, j, \dots)$ with
defining vector $e \in (\mathbb{F}_p)^{p-1}$, satisfying $b|_j = b$ and
$b|_x = a^{e_{\mathrm{cyclicShiftIdx}(x \ne j)}}$ for $x \ne j$. -/
def directedAutomorphism (j : Fin p) (e : Fin (p - 1) → ZMod p) : TreeAut (Fin p) :=
  (directedAutomaton j e).toTreeAut none

/-- Definitional unfolding of `directedAutomorphism j e`. -/
theorem directedAutomorphism_def (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    directedAutomorphism j e = (directedAutomaton j e).toTreeAut none := rfl

@[simp, grind =]
theorem firstLevelPerm_directedAutomorphism (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    (directedAutomorphism j e).firstLevelPerm = 1 := by
  rw [directedAutomorphism_def, MealyAutomaton.firstLevelPerm_toTreeAut]
  rfl

/-- Every directed automorphism fixes the first level of the tree. -/
theorem directedAutomorphism_mem_levelStabilizer_one (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    directedAutomorphism j e ∈ levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1 :=
  mem_levelStabilizer_one_iff.mpr ⟨Subgroup.mem_top _, firstLevelPerm_directedAutomorphism j e⟩

@[simp, grind =]
theorem restrictLetter_directedAutomorphism_self (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    (directedAutomorphism j e).restrictLetter j = directedAutomorphism j e := by
  rw [directedAutomorphism_def, MealyAutomaton.restrictLetter_toTreeAut]
  simp [directedAutomaton]

/-- Off the directing letter $j$, the first-level section of `directedAutomorphism j e` at $x \ne j$
is `rootedCycleZMod (e (cyclicShiftIdx hx))`. -/
theorem restrictLetter_directedAutomorphism_of_ne {x j : Fin p} (hx : x ≠ j)
    (e : Fin (p - 1) → ZMod p) :
    (directedAutomorphism j e).restrictLetter x = rootedCycleZMod (e (cyclicShiftIdx hx)) := by
  rw [directedAutomorphism_def, MealyAutomaton.restrictLetter_toTreeAut]
  have hstep : (directedAutomaton j e).step none x = some (e (cyclicShiftIdx hx)) := by
    simp [directedAutomaton, hx]
  rw [hstep, toTreeAut_directedAutomaton_some]

/-- For a directed automorphism along `lastRay p` ($P_p$), the section at $x$ with $x < p - 1$ is
$a^{e_x}$. -/
theorem restrictLetter_directedAutomorphism_lastRay_of_lt {x : Fin p} (hx : x.val < p - 1)
    (e : Fin (p - 1) → ZMod p) :
    (directedAutomorphism (lastRay p) e).restrictLetter x = rootedCycleZMod (e ⟨x.val, hx⟩) := by
  have hne : x ≠ lastRay p := fun h ↦ by
    rw [h, val_lastRay] at hx
    exact lt_irrefl _ hx
  rw [restrictLetter_directedAutomorphism_of_ne hne, cyclicShiftIdx_lastRay hne]

/-- Uniqueness characterization of `directedAutomorphism j e` by its root permutation and
single-letter sections. -/
theorem eq_directedAutomorphism_iff {g : TreeAut (Fin p)} {j : Fin p}
    {e : Fin (p - 1) → ZMod p} :
    g = directedAutomorphism j e ↔
      g.firstLevelPerm = 1 ∧ g.restrictLetter j = g ∧
        ∀ (x : Fin p) (hx : x ≠ j),
          g.restrictLetter x = rootedCycleZMod (e (cyclicShiftIdx hx)) := by
  refine ⟨?_, fun ⟨h1, hj, hne⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨firstLevelPerm_directedAutomorphism j e,
      restrictLetter_directedAutomorphism_self j e,
      fun x hx ↦ restrictLetter_directedAutomorphism_of_ne hx e⟩
  · ext1 w
    induction w with
    | nil => simp
    | cons x u ih =>
      rw [apply_cons, apply_cons, h1, firstLevelPerm_directedAutomorphism, Equiv.Perm.one_apply]
      congr 1
      by_cases hxj : x = j
      · subst hxj
        rw [hj, restrictLetter_directedAutomorphism_self, ih]
      · rw [hne x hxj, restrictLetter_directedAutomorphism_of_ne hxj]

@[simp, grind =]
theorem directedAutomorphism_zero (j : Fin p) :
    directedAutomorphism j (0 : Fin (p - 1) → ZMod p) = 1 := by
  symm
  rw [eq_directedAutomorphism_iff]
  refine ⟨firstLevelPerm_one, one_restrictLetter j, fun x hx ↦ ?_⟩
  rw [one_restrictLetter, Pi.zero_apply, rootedCycleZMod_zero]

@[simp, grind =]
theorem directedAutomorphism_add (j : Fin p) (e₁ e₂ : Fin (p - 1) → ZMod p) :
    directedAutomorphism j (e₁ + e₂) =
      directedAutomorphism j e₁ * directedAutomorphism j e₂ := by
  symm
  rw [eq_directedAutomorphism_iff]
  refine ⟨by simp, by simp, fun x hx ↦ ?_⟩
  rw [restrictLetter_mul, firstLevelPerm_directedAutomorphism, Equiv.Perm.one_apply,
    restrictLetter_directedAutomorphism_of_ne hx, restrictLetter_directedAutomorphism_of_ne hx,
    Pi.add_apply, rootedCycleZMod_add]

/-- Group homomorphism $\mathrm{Multiplicative}((\mathbb{F}_p)^{p-1}) \to
\mathrm{Aut}((\mathrm{Fin}\,p)^*)$ sending a defining vector $e$ to `directedAutomorphism j e`. -/
def directedAutomorphismHom (j : Fin p) :
    Multiplicative (Fin (p - 1) → ZMod p) →* TreeAut (Fin p) where
  toFun x := directedAutomorphism j x.toAdd
  map_one' := directedAutomorphism_zero j
  map_mul' x y := directedAutomorphism_add j x.toAdd y.toAdd

/-- Definitional unfolding of `directedAutomorphismHom j`. -/
theorem directedAutomorphismHom_def (j : Fin p) (x : Multiplicative (Fin (p - 1) → ZMod p)) :
    directedAutomorphismHom j x = directedAutomorphism j x.toAdd := rfl

@[simp, grind =]
theorem directedAutomorphismHom_apply (j : Fin p) (x : Multiplicative (Fin (p - 1) → ZMod p)) :
    directedAutomorphismHom j x = directedAutomorphism j x.toAdd := rfl

@[simp, grind =]
theorem directedAutomorphism_neg (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    directedAutomorphism j (-e) = (directedAutomorphism j e)⁻¹ :=
  map_inv (directedAutomorphismHom j) (Multiplicative.ofAdd e)

theorem directedAutomorphism_sub (j : Fin p) (e₁ e₂ : Fin (p - 1) → ZMod p) :
    directedAutomorphism j (e₁ - e₂) =
      directedAutomorphism j e₁ * (directedAutomorphism j e₂)⁻¹ :=
  map_div (directedAutomorphismHom j) (Multiplicative.ofAdd e₁) (Multiplicative.ofAdd e₂)

/-- Natural scalar multiples of defining vectors correspond to natural powers of
`directedAutomorphism j e`. -/
theorem directedAutomorphism_nsmul (j : Fin p) (k : ℕ) (e : Fin (p - 1) → ZMod p) :
    directedAutomorphism j (k • e) = directedAutomorphism j e ^ k :=
  map_pow (directedAutomorphismHom j) (Multiplicative.ofAdd e) k

/-- Integer scalar multiples of defining vectors correspond to integer powers of
`directedAutomorphism j e`. -/
theorem directedAutomorphism_zsmul (j : Fin p) (k : ℤ) (e : Fin (p - 1) → ZMod p) :
    directedAutomorphism j (k • e) = directedAutomorphism j e ^ k :=
  map_zpow (directedAutomorphismHom j) (Multiplicative.ofAdd e) k

/-- Scalar multiplication by `c : ZMod p` raises `directedAutomorphism j e` to `c.val`. -/
theorem directedAutomorphism_smul (j : Fin p) (c : ZMod p) (e : Fin (p - 1) → ZMod p) :
    directedAutomorphism j (c • e) = directedAutomorphism j e ^ c.val := by
  have hc : c • e = c.val • e := by
    ext i
    simp [nsmul_eq_mul]
  rw [hc, directedAutomorphism_nsmul]

/-- Every directed automorphism has $p$-th power equal to $1$. -/
@[simp]
theorem directedAutomorphism_pow_self (j : Fin p) (e : Fin (p - 1) → ZMod p) :
    directedAutomorphism j e ^ p = 1 := by
  have hp0 : p • e = 0 := by
    ext i
    simp [nsmul_eq_mul]
  rw [← directedAutomorphism_nsmul, hp0, directedAutomorphism_zero]

@[grind =]
theorem firstLevelPerm_conj_rootedCycle_zpow_directedAutomorphism (k : ℤ) (j : Fin p)
    (e : Fin (p - 1) → ZMod p) :
    (rootedCycle p ^ k * directedAutomorphism j e * (rootedCycle p ^ k)⁻¹).firstLevelPerm = 1 := by
  simp

@[grind =]
theorem firstLevelPerm_conj_rootedCycle_pow_directedAutomorphism (k : ℕ) (j : Fin p)
    (e : Fin (p - 1) → ZMod p) :
    (rootedCycle p ^ k * directedAutomorphism j e * (rootedCycle p ^ k)⁻¹).firstLevelPerm = 1 := by
  simp

/-- Section of $a^k b a^{-k}$ (`k : ℤ`) at the shifted index `j + k` equals $b$. -/
@[grind =]
theorem restrictLetter_conj_rootedCycle_zpow_directedAutomorphism_self (k : ℤ) (j : Fin p)
    (e : Fin (p - 1) → ZMod p) :
    (rootedCycle p ^ k * directedAutomorphism j e * (rootedCycle p ^ k)⁻¹).restrictLetter
        (j + (k : Fin p)) = directedAutomorphism j e := by
  rw [restrictLetter_conj_rootedCycle_zpow, add_sub_cancel_right,
    restrictLetter_directedAutomorphism_self]

/-- Section of $a^k b a^{-k}$ (`k : ℕ`) at the shifted index `j + k` equals $b$. -/
@[grind =]
theorem restrictLetter_conj_rootedCycle_pow_directedAutomorphism_self (k : ℕ) (j : Fin p)
    (e : Fin (p - 1) → ZMod p) :
    (rootedCycle p ^ k * directedAutomorphism j e * (rootedCycle p ^ k)⁻¹).restrictLetter
        (j + (k : Fin p)) = directedAutomorphism j e := by
  have h := restrictLetter_conj_rootedCycle_zpow_directedAutomorphism_self (k : ℤ) j e
  simpa using h

/-- Off the shifted index `j + k`, the section of $a^k b a^{-k}$ (`k : ℤ`) at `x ≠ j + k` is
`rootedCycleZMod (e (cyclicShiftIdx hx))`. -/
theorem restrictLetter_conj_rootedCycle_zpow_directedAutomorphism_of_ne (k : ℤ) {x j : Fin p}
    (hx : x ≠ j + (k : Fin p)) (e : Fin (p - 1) → ZMod p) :
    (rootedCycle p ^ k * directedAutomorphism j e * (rootedCycle p ^ k)⁻¹).restrictLetter x =
      rootedCycleZMod (e (cyclicShiftIdx hx)) := by
  have hx' : x - (k : Fin p) ≠ j := fun h ↦ hx (eq_add_of_sub_eq h)
  rw [restrictLetter_conj_rootedCycle_zpow, restrictLetter_directedAutomorphism_of_ne hx']
  have hidx : cyclicShiftIdx hx' = cyclicShiftIdx hx := by
    rw [← cyclicShiftIdx_add_right (k : Fin p) hx']
    congr 1
    exact sub_add_cancel x (k : Fin p)
  rw [hidx]

/-- Off the shifted index `j + k`, the section of $a^k b a^{-k}$ (`k : ℕ`) at `x ≠ j + k` is
`rootedCycleZMod (e (cyclicShiftIdx hx))`. -/
theorem restrictLetter_conj_rootedCycle_pow_directedAutomorphism_of_ne (k : ℕ) {x j : Fin p}
    (hx : x ≠ j + (k : Fin p)) (e : Fin (p - 1) → ZMod p) :
    (rootedCycle p ^ k * directedAutomorphism j e * (rootedCycle p ^ k)⁻¹).restrictLetter x =
      rootedCycleZMod (e (cyclicShiftIdx hx)) :=
  restrictLetter_conj_rootedCycle_zpow_directedAutomorphism_of_ne (k : ℤ) hx e

/-- Wreath decomposition of the conjugate $a^k b a^{-k}$ (`k : ℤ`) of `directedAutomorphism j e`
by `rootedCycle p ^ k`. -/
theorem conj_rootedCycle_zpow_directedAutomorphism (k : ℤ) (j : Fin p)
    (e : Fin (p - 1) → ZMod p) :
    rootedCycle p ^ k * directedAutomorphism j e * (rootedCycle p ^ k)⁻¹ =
      wreathMk 1 (fun x ↦
        if hx : x = j + (k : Fin p) then directedAutomorphism j e
        else rootedCycleZMod (e (cyclicShiftIdx hx))) := by
  conv_lhs =>
    rw [← wreathMk_firstLevelPerm_restrictLetter
      (rootedCycle p ^ k * directedAutomorphism j e * (rootedCycle p ^ k)⁻¹)]
  rw [firstLevelPerm_conj_rootedCycle_zpow_directedAutomorphism]
  congr 1
  funext x
  split_ifs with hx
  · subst hx
    exact restrictLetter_conj_rootedCycle_zpow_directedAutomorphism_self k j e
  · exact restrictLetter_conj_rootedCycle_zpow_directedAutomorphism_of_ne k hx e

/-- Wreath decomposition of the conjugate $a^k b a^{-k}$ (`k : ℕ`) of `directedAutomorphism j e`
by `rootedCycle p ^ k`. -/
theorem conj_rootedCycle_pow_directedAutomorphism (k : ℕ) (j : Fin p)
    (e : Fin (p - 1) → ZMod p) :
    rootedCycle p ^ k * directedAutomorphism j e * (rootedCycle p ^ k)⁻¹ =
      wreathMk 1 (fun x ↦
        if hx : x = j + (k : Fin p) then directedAutomorphism j e
        else rootedCycleZMod (e (cyclicShiftIdx hx))) := by
  have h := conj_rootedCycle_zpow_directedAutomorphism (k : ℤ) j e
  simpa using h

/-- At depth $2$, conjugating `directedAutomorphism j e` by `rootedCycle p ^ k` agrees with
`directedAutomorphism (j + k) e` modulo $\mathrm{St}(2)$. -/
theorem truncHom_two_conj_rootedCycle_pow_directedAutomorphism (k : ℕ) (j : Fin p)
    (e : Fin (p - 1) → ZMod p) :
    truncHom 2 (rootedCycle p ^ k * directedAutomorphism j e * (rootedCycle p ^ k)⁻¹) =
      truncHom 2 (directedAutomorphism (j + (k : Fin p)) e) := by
  symm
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, ← levelStabilizer_top_eq_ker,
    show (2 : ℕ) = 1 + 1 from rfl, mem_levelStabilizer_top_add_iff 1 1]
  refine ⟨mem_levelStabilizer_one_iff.mpr ⟨Subgroup.mem_top _, by simp⟩, fun v ↦ ?_⟩
  obtain ⟨x, u, rfl⟩ := List.Vector.exists_eq_cons v
  rw [Subsingleton.elim u .nil]
  change ((directedAutomorphism (j + (k : Fin p)) e *
      (rootedCycle p ^ k * directedAutomorphism j e * (rootedCycle p ^ k)⁻¹)⁻¹).restrictLetter x) ∈
    levelStabilizer ⊤ 1
  rw [mem_levelStabilizer_one_iff]
  refine ⟨Subgroup.mem_top _, ?_⟩
  rw [restrictLetter_mul, restrictLetter_inv]
  have h1 :
      (rootedCycle p ^ k * directedAutomorphism j e *
        (rootedCycle p ^ k)⁻¹)⁻¹.firstLevelPerm = 1 := by simp
  rw [h1, Equiv.Perm.one_apply]
  by_cases hx : x = j + (k : Fin p)
  · subst hx
    rw [restrictLetter_directedAutomorphism_self,
      restrictLetter_conj_rootedCycle_pow_directedAutomorphism_self, firstLevelPerm_mul,
      firstLevelPerm_inv, firstLevelPerm_directedAutomorphism,
      firstLevelPerm_directedAutomorphism, inv_one, one_mul]
  · rw [restrictLetter_directedAutomorphism_of_ne hx,
      restrictLetter_conj_rootedCycle_pow_directedAutomorphism_of_ne k hx, mul_inv_cancel,
      firstLevelPerm_one]

/-- Subgroup $B^{(j)} \le \mathrm{Aut}((\mathrm{Fin}\,p)^*)$ of all directed automorphisms along
ray $P_j$ whose defining vector belongs to a subspace $W \le (\mathbb{F}_p)^{p-1}$. -/
def directedSubgroup (j : Fin p) (W : Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    Subgroup (TreeAut (Fin p)) :=
  W.toAddSubgroup.toSubgroup.map (directedAutomorphismHom j)

/-- Definitional unfolding of `directedSubgroup j W`. -/
theorem directedSubgroup_def (j : Fin p) (W : Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    directedSubgroup j W = W.toAddSubgroup.toSubgroup.map (directedAutomorphismHom j) := rfl

@[simp, grind =]
theorem mem_directedSubgroup_iff {j : Fin p} {W : Submodule (ZMod p) (Fin (p - 1) → ZMod p)}
    {g : TreeAut (Fin p)} :
    g ∈ directedSubgroup j W ↔ ∃ e ∈ W, directedAutomorphism j e = g := by
  rw [directedSubgroup_def, Subgroup.mem_map]
  exact ⟨fun ⟨x, hx, hxg⟩ ↦ ⟨x.toAdd, hx, hxg⟩,
    fun ⟨e, he, heg⟩ ↦ ⟨Multiplicative.ofAdd e, he, heg⟩⟩

@[simp, grind =]
theorem directedSubgroup_bot (j : Fin p) :
    directedSubgroup j (⊥ : Submodule (ZMod p) (Fin (p - 1) → ZMod p)) = ⊥ := by
  ext g
  simp [eq_comm]

/-- `directedSubgroup j W` is monotone in the defining submodule `W`. -/
theorem directedSubgroup_mono {j : Fin p}
    {W₁ W₂ : Submodule (ZMod p) (Fin (p - 1) → ZMod p)} (hW : W₁ ≤ W₂) :
    directedSubgroup j W₁ ≤ directedSubgroup j W₂ := by
  intro g hg
  obtain ⟨e, he, rfl⟩ := mem_directedSubgroup_iff.mp hg
  exact mem_directedSubgroup_iff.mpr ⟨e, hW he, rfl⟩

/-- Every directed subgroup $B^{(j)}$ is abelian (`IsMulCommutative`). -/
instance instIsMulCommutativeDirectedSubgroup (j : Fin p)
    (W : Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    IsMulCommutative (directedSubgroup j W) :=
  ⟨⟨fun a b ↦ Subtype.ext <| by
    obtain ⟨e₁, -, ha⟩ := mem_directedSubgroup_iff.mp a.2
    obtain ⟨e₂, -, hb⟩ := mem_directedSubgroup_iff.mp b.2
    change a.1 * b.1 = b.1 * a.1
    rw [← ha, ← hb, ← directedAutomorphism_add, add_comm, directedAutomorphism_add]⟩⟩

/-- Every element of `directedSubgroup j W` has $p$-th power equal to $1$. -/
theorem pow_self_eq_one_of_mem_directedSubgroup {j : Fin p}
    {W : Submodule (ZMod p) (Fin (p - 1) → ZMod p)} {g : TreeAut (Fin p)}
    (hg : g ∈ directedSubgroup j W) : g ^ p = 1 := by
  obtain ⟨e, -, rfl⟩ := mem_directedSubgroup_iff.mp hg
  exact directedAutomorphism_pow_self j e

end DirectedAutomorphismsNeZero

section DirectedAutomorphismsPrime

variable {p : ℕ} [Fact p.Prime]

/-- For prime $p$, `directedAutomorphism j e = 1` holds if and only if `e = 0`. -/
@[simp, grind =]
theorem directedAutomorphism_eq_one_iff {j : Fin p} {e : Fin (p - 1) → ZMod p} :
    directedAutomorphism j e = 1 ↔ e = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ h ▸ directedAutomorphism_zero j⟩
  have hx :=
    congrArg (fun g : TreeAut (Fin p) ↦ g.restrictLetter (j + ((i.val + 1 : ℕ) : Fin p))) h
  rw [restrictLetter_directedAutomorphism_of_ne (add_natCast_succ_ne_self j i),
    cyclicShiftIdx_add_natCast_succ, one_restrictLetter, rootedCycleZMod_eq_one_iff] at hx
  exact hx

/-- For prime $p$, `directedAutomorphism j` is injective on defining vectors. -/
theorem directedAutomorphism_injective (j : Fin p) :
    Function.Injective (directedAutomorphism (p := p) j) := by
  intro e₁ e₂ h
  have hsub : directedAutomorphism j (e₁ - e₂) = 1 := by
    rw [directedAutomorphism_sub, h, mul_inv_cancel]
  exact sub_eq_zero.mp (directedAutomorphism_eq_one_iff.mp hsub)

/-- Natural group isomorphism $\mathrm{Multiplicative}(W) \xrightarrow{\sim} B^{(j)}$ between a
vector subspace $W \le (\mathbb{F}_p)^{p-1}$ and `directedSubgroup j W` for prime $p$. -/
noncomputable def directedSubgroupMulEquiv (j : Fin p)
    (W : Submodule (ZMod p) (Fin (p - 1) → ZMod p)) :
    Multiplicative W ≃* directedSubgroup j W :=
  let φ : Multiplicative W →* TreeAut (Fin p) :=
    (directedAutomorphismHom j).comp
      { toFun := fun w ↦ Multiplicative.ofAdd w.toAdd.1
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
  have hφ_inj : Function.Injective φ := fun _ _ hw ↦
    Multiplicative.toAdd.injective (Subtype.ext (directedAutomorphism_injective j hw))
  have hrange : φ.range = directedSubgroup j W := by
    ext g
    rw [MonoidHom.mem_range, mem_directedSubgroup_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.toAdd.1, w.toAdd.2, hw⟩,
      fun ⟨e, he, heg⟩ ↦ ⟨Multiplicative.ofAdd ⟨e, he⟩, heg⟩⟩
  (MonoidHom.ofInjective hφ_inj).trans (MulEquiv.subgroupCongr hrange)

@[simp, grind =]
theorem coe_directedSubgroupMulEquiv_apply (j : Fin p)
    (W : Submodule (ZMod p) (Fin (p - 1) → ZMod p)) (w : Multiplicative W) :
    (directedSubgroupMulEquiv j W w : TreeAut (Fin p)) = directedAutomorphism j w.toAdd.1 := rfl

end DirectedAutomorphismsPrime

end Papers.arxiv_2403_13715

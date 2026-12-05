module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Graves, "Pirashvili--Richter-type
   theorems for the reflexive and dihedral homology theories", arXiv:2401.12884,
   https://arxiv.org/abs/2401.12884, DOI: https://doi.org/10.5802/crmath.698. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplexCategory.PirashviliRichter
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Groups and Groupoids for Reflexive and Dihedral Pirashvili--Richter Theorems

This module formalizes Section 2.1, Lemma 2.2, Section 2.4, and Lemma 7.2 of Graves
(`arXiv:2401.12884`):
* The reflexive, cyclic, dihedral, symmetric, and hyperoctahedral groups and their actions on
  `[n] = Fin (n + 1)`.
* Lemma 2.2 (`dihedralSubgroupEquiv`): the elements `R = (t₂, ..., t₂; r_{n+1})` and
  `T = (1, ..., 1; t_{n+1})` generate a subgroup of `H_{n+1}` isomorphic to `D_{n+1}`.
* The skeletal groupoids `GroupoidD` (`D`) and `GroupoidR` (`R`) embedded in
  `HyperoctahedralGroupoid` (`H`), together with the basepoint-fixing groupoid `H⁺`.
* Lemma 7.2 (`groupoidHFactorization`): the exact category factorization `H = D ∘ H⁺`.
-/

public section

namespace Papers.arxiv_2401_12884

open CategoryTheory PaperLib

/-! ### 1. Finite Permutations, Groups, and Actions (Section 2.1) -/

private lemma fin_rev_eq_last_sub {n : ℕ} (x : Fin (n + 1)) :
    Fin.rev x = Fin.last n - x := by
  rw [eq_sub_iff_add_eq]; apply Fin.ext
  have hx := x.isLt
  rw [Fin.val_add, Fin.val_rev, Fin.val_last, Nat.mod_eq_of_lt (by omega)]; omega

/-- Order-reversing involution `i ↦ n - i` on `Fin (n + 1)`. -/
@[expose] def finRevPerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

@[simp] theorem finRevPerm_apply (n : ℕ) (i : Fin (n + 1)) :
    finRevPerm n i = Fin.rev i := rfl

@[simp] theorem finRevPerm_sq (n : ℕ) : finRevPerm n * finRevPerm n = 1 := by
  ext i; simp

@[simp] theorem finRevPerm_inv (n : ℕ) : (finRevPerm n)⁻¹ = finRevPerm n :=
  inv_eq_of_mul_eq_one_left (finRevPerm_sq n)

/-- Cyclic shift permutation `i ↦ i + 1` on `Fin (n + 1)`. -/
@[expose] def finAddOnePerm (n : ℕ) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.addLeft (1 : Fin (n + 1))

@[simp] theorem finAddOnePerm_apply (n : ℕ) (i : Fin (n + 1)) :
    finAddOnePerm n i = 1 + i := rfl

theorem finAddOnePerm_pow_apply (n m : ℕ) (i : Fin (n + 1)) :
    (finAddOnePerm n ^ m) i = Fin.ofNat (n + 1) m + i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finAddOnePerm_apply, ih, ← add_assoc]
    congr 1; apply Fin.ext
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat]
    have hv1 : (1 : Fin (n + 1)).val = 1 % (n + 1) := by
      cases n with
      | zero => simp
      | succ k => simp
    rw [hv1, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_comm 1 m]

@[simp] theorem finAddOnePerm_pow_succ (n : ℕ) : finAddOnePerm n ^ (n + 1) = 1 := by
  ext i; rw [finAddOnePerm_pow_apply]
  have h0 : Fin.ofNat (n + 1) (n + 1) = 0 := by
    apply Fin.ext; rw [Fin.val_ofNat, Nat.mod_self, Fin.val_zero]
  rw [h0, zero_add, Equiv.Perm.one_apply]

theorem finRevPerm_mul_finAddOnePerm_mul_finRevPerm (n : ℕ) :
    finRevPerm n * finAddOnePerm n * finRevPerm n = (finAddOnePerm n)⁻¹ := by
  ext i
  have hinv : (finAddOnePerm n)⁻¹ i = i - 1 := by
    apply Equiv.Perm.inv_eq_iff_eq.mpr; simp [finAddOnePerm_apply]
  simp only [Equiv.Perm.mul_apply, finRevPerm_apply, finAddOnePerm_apply]
  rw [hinv, fin_rev_eq_last_sub, fin_rev_eq_last_sub]; abel_nf

private lemma pow_mod_eq {G : Type*} [Group G] {g : G} {m : ℕ} (hm : g ^ m = 1) (a : ℕ) :
    g ^ (a % m) = g ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a m, pow_add, pow_mul, hm, one_pow, one_mul]

private lemma pow_zmod_add {G : Type*} [Group G] {g : G} {n : ℕ} (hn : g ^ (n + 1) = 1)
    (a b : ZMod (n + 1)) : g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ZMod.val_add, pow_mod_eq hn]

private lemma pow_zmod_inv {G : Type*} [Group G] {g : G} {n : ℕ} (hn : g ^ (n + 1) = 1)
    (k : ZMod (n + 1)) : (g ^ k.val)⁻¹ = g ^ (-k).val := by
  rw [inv_eq_iff_mul_eq_one, ← pow_add, ← pow_mod_eq hn, ← ZMod.val_add, add_neg_cancel,
    ZMod.val_zero, pow_zero]

private lemma pow_zmod_sub {G : Type*} [Group G] {g : G} {n : ℕ} (hn : g ^ (n + 1) = 1)
    (a b : ZMod (n + 1)) : g ^ (b - a).val = (g ^ a.val)⁻¹ * g ^ b.val := by
  rw [pow_zmod_inv hn, ← pow_add, sub_eq_neg_add, ZMod.val_add, pow_mod_eq hn]

/-- The reflexive group `R_{n+1} ≅ C₂` acting on `Fin (n + 1)` by order reversal. -/
abbrev ReflexiveGroup (_n : ℕ) : Type := Multiplicative (ZMod 2)

/-- Action of `ReflexiveGroup n` on `Fin (n + 1)` sending generator `r_{n+1}` to `Fin.rev`. -/
def reflexiveAction (n : ℕ) : ReflexiveGroup n →* Equiv.Perm (Fin (n + 1)) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else finRevPerm n
  map_one' := by simp
  map_mul' g h := by
    have h1 : (1 : ZMod 2) + 1 = 0 := by decide
    have hg : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by
      generalize Multiplicative.toAdd g = x; revert x; decide
    have hh : Multiplicative.toAdd h = 0 ∨ Multiplicative.toAdd h = 1 := by
      generalize Multiplicative.toAdd h = x; revert x; decide
    rw [toAdd_mul]
    rcases hg with hg | hg <;> rcases hh with hh | hh <;>
      simp [hg, hh, h1, finRevPerm_sq]

/-- Action of the cyclic group `C_{n+1}` on `Fin (n + 1)` sending `t_{n+1}` to `i ↦ i + 1`. -/
def cyclicAction (n : ℕ) : Multiplicative (ZMod (n + 1)) →* Equiv.Perm (Fin (n + 1)) where
  toFun k := finAddOnePerm n ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul]
    exact pow_zmod_add (finAddOnePerm_pow_succ n) _ _

/-- Action of the dihedral group `D_{n+1}` on `Fin (n + 1)`. -/
def dihedralAction (n : ℕ) : DihedralGroup (n + 1) →* Equiv.Perm (Fin (n + 1)) where
  toFun
    | .r k => finAddOnePerm n ^ k.val
    | .sr k => finRevPerm n * finAddOnePerm n ^ k.val
  map_one' := by change finAddOnePerm n ^ (0 : ZMod (n + 1)).val = 1; simp
  map_mul' x y := by
    have hconj (m : ℕ) :
        finRevPerm n * finAddOnePerm n ^ m * finRevPerm n = (finAddOnePerm n ^ m)⁻¹ := by
      induction m with
      | zero => simp
      | succ m ih =>
        calc finRevPerm n * finAddOnePerm n ^ (m + 1) * finRevPerm n
            = (finRevPerm n * finAddOnePerm n ^ m * finRevPerm n) *
                (finRevPerm n * finAddOnePerm n * finRevPerm n) := by
                rw [pow_succ]; simp only [mul_assoc]
                rw [← mul_assoc (finRevPerm n) (finRevPerm n), finRevPerm_sq, one_mul]
          _ = (finAddOnePerm n ^ m)⁻¹ * (finAddOnePerm n)⁻¹ := by
                rw [ih, finRevPerm_mul_finAddOnePerm_mul_finRevPerm]
          _ = (finAddOnePerm n * finAddOnePerm n ^ m)⁻¹ := (mul_inv_rev _ _).symm
          _ = (finAddOnePerm n ^ (m + 1))⁻¹ := by rw [← pow_succ']
    have hswap (m : ℕ) :
        finAddOnePerm n ^ m * finRevPerm n = finRevPerm n * (finAddOnePerm n ^ m)⁻¹ := by
      calc finAddOnePerm n ^ m * finRevPerm n
          = (finRevPerm n * finRevPerm n) * finAddOnePerm n ^ m * finRevPerm n := by
              rw [finRevPerm_sq, one_mul]
        _ = finRevPerm n * (finRevPerm n * finAddOnePerm n ^ m * finRevPerm n) := by
              simp only [mul_assoc]
        _ = finRevPerm n * (finAddOnePerm n ^ m)⁻¹ := by rw [hconj]
    cases x with
    | r a => cases y with
      | r b => exact pow_zmod_add (finAddOnePerm_pow_succ n) a b
      | sr b =>
        change finRevPerm n * finAddOnePerm n ^ (b - a).val =
          finAddOnePerm n ^ a.val * (finRevPerm n * finAddOnePerm n ^ b.val)
        rw [← mul_assoc, hswap, mul_assoc, ← pow_zmod_sub (finAddOnePerm_pow_succ n) a b]
    | sr a => cases y with
      | r b =>
        change finRevPerm n * finAddOnePerm n ^ (a + b).val =
          (finRevPerm n * finAddOnePerm n ^ a.val) * finAddOnePerm n ^ b.val
        rw [mul_assoc, pow_zmod_add (finAddOnePerm_pow_succ n) a b]
      | sr b =>
        change finAddOnePerm n ^ (b - a).val =
          (finRevPerm n * finAddOnePerm n ^ a.val) * (finRevPerm n * finAddOnePerm n ^ b.val)
        calc finAddOnePerm n ^ (b - a).val
            = (finAddOnePerm n ^ a.val)⁻¹ * finAddOnePerm n ^ b.val :=
                pow_zmod_sub (finAddOnePerm_pow_succ n) a b
          _ = finRevPerm n * (finAddOnePerm n ^ a.val * finRevPerm n) *
                finAddOnePerm n ^ b.val := by
                rw [hswap, ← mul_assoc (finRevPerm n), finRevPerm_sq, one_mul]
          _ = (finRevPerm n * finAddOnePerm n ^ a.val) *
                (finRevPerm n * finAddOnePerm n ^ b.val) := by simp only [mul_assoc]

/-! ### 2. The Dihedral Subgroup Inside the Hyperoctahedral Group (Lemma 2.2) -/

/-- Generator `R = (t₂, ..., t₂; r_{n+1}) ∈ H_{n+1}` reversing order and flipping all signs. -/
@[expose] def reflGen (n : ℕ) : Hyperoctahedral (n + 1) :=
  ⟨fun _ => Equiv.swap false true, finRevPerm n⟩

/-- Generator `T = (1, ..., 1; t_{n+1}) ∈ H_{n+1}` shifting cyclically with trivial signs. -/
@[expose] def cycleGen (n : ℕ) : Hyperoctahedral (n + 1) :=
  Hyperoctahedral.inclPerm (n + 1) (finAddOnePerm n)

@[simp] theorem reflGen_left (n : ℕ) (i : Fin (n + 1)) :
    (reflGen n).left i = Equiv.swap false true := rfl
@[simp] theorem reflGen_right (n : ℕ) : (reflGen n).right = finRevPerm n := rfl
@[simp] theorem cycleGen_left (n : ℕ) : (cycleGen n).left = 1 :=
  Hyperoctahedral.left_inclPerm _
@[simp] theorem cycleGen_right (n : ℕ) : (cycleGen n).right = finAddOnePerm n :=
  Hyperoctahedral.right_inclPerm _

@[simp] theorem reflGen_sq (n : ℕ) : reflGen n * reflGen n = 1 := by
  apply SemidirectProduct.ext
  · funext i; rw [TauCeti.PermutationWreathProduct.mul_left]
    simp [Equiv.swap_mul_self]
  · simp

@[simp] theorem reflGen_inv (n : ℕ) : (reflGen n)⁻¹ = reflGen n :=
  inv_eq_of_mul_eq_one_left (reflGen_sq n)

@[simp] theorem cycleGen_pow_eq (n m : ℕ) :
    cycleGen n ^ m = Hyperoctahedral.inclPerm (n + 1) (finAddOnePerm n ^ m) := by
  rw [cycleGen, ← MonoidHom.map_pow]

theorem cycleGen_pow_succ (n : ℕ) : cycleGen n ^ (n + 1) = 1 := by
  rw [cycleGen_pow_eq, finAddOnePerm_pow_succ, MonoidHom.map_one]

theorem reflGen_mul_cycleGen_mul_reflGen (n : ℕ) :
    reflGen n * cycleGen n * reflGen n = (cycleGen n)⁻¹ := by
  rw [cycleGen, ← MonoidHom.map_inv]
  apply SemidirectProduct.ext
  · funext i
    rw [TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left]
    simp [Equiv.swap_mul_self]
  · simp [finRevPerm_mul_finAddOnePerm_mul_finRevPerm]

/-- The dihedral subgroup `D_{n+1} ≤ H_{n+1}` generated by `reflGen n` and `cycleGen n`. -/
def dihedralSubgroup (n : ℕ) : Subgroup (Hyperoctahedral (n + 1)) :=
  Subgroup.closure {reflGen n, cycleGen n}

/-- The reflexive subgroup `R_{n+1} ≤ H_{n+1}` generated by `reflGen n`. -/
def reflexiveSubgroup (n : ℕ) : Subgroup (Hyperoctahedral (n + 1)) :=
  Subgroup.closure {reflGen n}

theorem reflexiveSubgroup_le_dihedralSubgroup (n : ℕ) :
    reflexiveSubgroup n ≤ dihedralSubgroup n :=
  Subgroup.closure_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

theorem reflGen_mem_dihedralSubgroup (n : ℕ) : reflGen n ∈ dihedralSubgroup n :=
  Subgroup.subset_closure (by simp)

theorem cycleGen_mem_dihedralSubgroup (n : ℕ) : cycleGen n ∈ dihedralSubgroup n :=
  Subgroup.subset_closure (by simp)

theorem reflGen_mem_reflexiveSubgroup (n : ℕ) : reflGen n ∈ reflexiveSubgroup n :=
  Subgroup.subset_closure rfl

private lemma cycleGen_pow_inv (n : ℕ) (k : ZMod (n + 1)) :
    (cycleGen n ^ k.val)⁻¹ = cycleGen n ^ (-k).val :=
  pow_zmod_inv (cycleGen_pow_succ n) k

private lemma reflGen_mul_cycleGen_pow_mul_reflGen (n m : ℕ) :
    reflGen n * cycleGen n ^ m * reflGen n = (cycleGen n ^ m)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc reflGen n * cycleGen n ^ (m + 1) * reflGen n
        = (reflGen n * cycleGen n ^ m * reflGen n) *
            (reflGen n * cycleGen n * reflGen n) := by
            rw [pow_succ]; simp only [mul_assoc]
            rw [← mul_assoc (reflGen n) (reflGen n), reflGen_sq, one_mul]
      _ = (cycleGen n ^ m)⁻¹ * (cycleGen n)⁻¹ := by
            rw [ih, reflGen_mul_cycleGen_mul_reflGen]
      _ = (cycleGen n * cycleGen n ^ m)⁻¹ := (mul_inv_rev _ _).symm
      _ = (cycleGen n ^ (m + 1))⁻¹ := by rw [← pow_succ']

theorem cycleGen_pow_mul_reflGen (n m : ℕ) :
    cycleGen n ^ m * reflGen n = reflGen n * (cycleGen n ^ m)⁻¹ := by
  calc cycleGen n ^ m * reflGen n
      = (reflGen n * reflGen n) * cycleGen n ^ m * reflGen n := by rw [reflGen_sq, one_mul]
    _ = reflGen n * (reflGen n * cycleGen n ^ m * reflGen n) := by simp only [mul_assoc]
    _ = reflGen n * (cycleGen n ^ m)⁻¹ := by rw [reflGen_mul_cycleGen_pow_mul_reflGen]

/-- Group homomorphism `D_{n+1} →* H_{n+1}` sending `.r k ↦ T^k` and `.sr k ↦ R * T^k`. -/
@[expose] def dihedralToHyperoctahedral (n : ℕ) :
    DihedralGroup (n + 1) →* Hyperoctahedral (n + 1) where
  toFun
    | .r k => cycleGen n ^ k.val
    | .sr k => reflGen n * cycleGen n ^ k.val
  map_one' := by change cycleGen n ^ (0 : ZMod (n + 1)).val = 1; simp
  map_mul' x y := by
    cases x with
    | r a => cases y with
      | r b => exact pow_zmod_add (cycleGen_pow_succ n) a b
      | sr b =>
        change reflGen n * cycleGen n ^ (b - a).val =
          cycleGen n ^ a.val * (reflGen n * cycleGen n ^ b.val)
        rw [← mul_assoc, cycleGen_pow_mul_reflGen, mul_assoc,
          ← pow_zmod_sub (cycleGen_pow_succ n) a b]
    | sr a => cases y with
      | r b =>
        change reflGen n * cycleGen n ^ (a + b).val =
          (reflGen n * cycleGen n ^ a.val) * cycleGen n ^ b.val
        rw [mul_assoc, pow_zmod_add (cycleGen_pow_succ n) a b]
      | sr b =>
        change cycleGen n ^ (b - a).val =
          (reflGen n * cycleGen n ^ a.val) * (reflGen n * cycleGen n ^ b.val)
        calc cycleGen n ^ (b - a).val
            = (cycleGen n ^ a.val)⁻¹ * cycleGen n ^ b.val :=
                pow_zmod_sub (cycleGen_pow_succ n) a b
          _ = reflGen n * (cycleGen n ^ a.val * reflGen n) * cycleGen n ^ b.val := by
              rw [cycleGen_pow_mul_reflGen, ← mul_assoc (reflGen n), reflGen_sq, one_mul]
          _ = (reflGen n * cycleGen n ^ a.val) * (reflGen n * cycleGen n ^ b.val) := by
              simp only [mul_assoc]

@[simp] theorem dihedralToHyperoctahedral_r (n : ℕ) (k : ZMod (n + 1)) :
    dihedralToHyperoctahedral n (.r k) = cycleGen n ^ k.val := rfl

@[simp] theorem dihedralToHyperoctahedral_sr (n : ℕ) (k : ZMod (n + 1)) :
    dihedralToHyperoctahedral n (.sr k) = reflGen n * cycleGen n ^ k.val := rfl

theorem dihedralToHyperoctahedral_injective (n : ℕ) :
    Function.Injective (dihedralToHyperoctahedral n) := by
  have hne : Equiv.swap false true ≠ (1 : Equiv.Perm Bool) := by decide
  have hr_eq {a b : ZMod (n + 1)} (h : cycleGen n ^ a.val = cycleGen n ^ b.val) : a = b := by
    have hr := congrArg (fun g : Hyperoctahedral (n + 1) => g.right 0) h
    rw [cycleGen_pow_eq, cycleGen_pow_eq, Hyperoctahedral.right_inclPerm,
      Hyperoctahedral.right_inclPerm, finAddOnePerm_pow_apply, finAddOnePerm_pow_apply,
      add_zero, add_zero] at hr
    have hv := congrArg Fin.val hr
    have ha : a.val < n + 1 := ZMod.val_lt a
    have hb : b.val < n + 1 := ZMod.val_lt b
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
    exact ZMod.val_injective (n + 1) hv
  have hsr_left (b : ZMod (n + 1)) :
      (reflGen n * cycleGen n ^ b.val).left 0 = Equiv.swap false true := by
    rw [TauCeti.PermutationWreathProduct.mul_left, cycleGen_pow_eq,
      Hyperoctahedral.left_inclPerm, Pi.one_apply, mul_one, reflGen_left]
  intro x y h
  cases x with
  | r a => cases y with
    | r b => exact congrArg DihedralGroup.r (hr_eq h)
    | sr b =>
      exfalso
      have hl := congrArg (fun g : Hyperoctahedral (n + 1) => g.left 0) h
      have hrl : (cycleGen n ^ a.val).left 0 = 1 := by
        rw [cycleGen_pow_eq, Hyperoctahedral.left_inclPerm]; rfl
      change (cycleGen n ^ a.val).left 0 = (reflGen n * cycleGen n ^ b.val).left 0 at hl
      rw [hrl, hsr_left] at hl; exact hne hl.symm
  | sr a => cases y with
    | r b =>
      exfalso
      have hl := congrArg (fun g : Hyperoctahedral (n + 1) => g.left 0) h
      have hrl : (cycleGen n ^ b.val).left 0 = 1 := by
        rw [cycleGen_pow_eq, Hyperoctahedral.left_inclPerm]; rfl
      change (reflGen n * cycleGen n ^ a.val).left 0 = (cycleGen n ^ b.val).left 0 at hl
      rw [hsr_left, hrl] at hl; exact hne hl
    | sr b =>
      exact congrArg DihedralGroup.sr (hr_eq (mul_left_cancel h))

theorem range_dihedralToHyperoctahedral (n : ℕ) :
    (dihedralToHyperoctahedral n).range = dihedralSubgroup n := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    cases x with
    | r k => exact pow_mem (cycleGen_mem_dihedralSubgroup n) _
    | sr k =>
      exact mul_mem (reflGen_mem_dihedralSubgroup n)
        (pow_mem (cycleGen_mem_dihedralSubgroup n) _)
  · rw [dihedralSubgroup, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact ⟨.sr 0, by simp⟩
    · exact ⟨.r 1, by
        cases n with
        | zero =>
          have h1 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
          have hfa : finAddOnePerm 0 = 1 := by ext i; revert i; decide
          have hc : cycleGen 0 = 1 := by rw [cycleGen, hfa, MonoidHom.map_one]
          simp [h1, hc]
        | succ m =>
          have hv : (1 : ZMod (m + 2)).val = 1 := @ZMod.val_one (m + 2) ⟨by omega⟩
          simp [hv]⟩

/-- The subgroup of `H_{n+1}` generated by `R` and `T` is isomorphic to the dihedral group
`D_{n+1}`. -/
noncomputable def dihedralSubgroupEquiv (n : ℕ) : DihedralGroup (n + 1) ≃* dihedralSubgroup n :=
  (MonoidHom.ofInjective (dihedralToHyperoctahedral_injective n)).trans
    (MulEquiv.subgroupCongr (range_dihedralToHyperoctahedral n))

@[simp] theorem coe_dihedralSubgroupEquiv_apply (n : ℕ) (x : DihedralGroup (n + 1)) :
    (dihedralSubgroupEquiv n x : Hyperoctahedral (n + 1)) = dihedralToHyperoctahedral n x := by
  simp only [dihedralSubgroupEquiv, MulEquiv.coe_trans, Function.comp_apply]
  exact MonoidHom.ofInjective_apply (dihedralToHyperoctahedral_injective n)

theorem mem_dihedralSubgroup_iff {n : ℕ} {d : Hyperoctahedral (n + 1)} :
    d ∈ dihedralSubgroup n ↔ ∃ x : DihedralGroup (n + 1), dihedralToHyperoctahedral n x = d := by
  rw [← range_dihedralToHyperoctahedral n]; rfl

theorem eq_one_of_mem_dihedralSubgroup_inter_pos {n : ℕ} {d : Hyperoctahedral (n + 1)}
    (hd : d ∈ dihedralSubgroup n) (hp : d ∈ HyperoctahedralPosSubgroup n) : d = 1 := by
  rw [mem_dihedralSubgroup_iff] at hd
  rcases hd with ⟨x, rfl⟩
  rw [mem_hyperoctahedralPosSubgroup_iff] at hp
  have hne : Equiv.swap false true ≠ (1 : Equiv.Perm Bool) := by decide
  cases x with
  | r k =>
    have h0 : (cycleGen n ^ k.val).right 0 = 0 := hp.1
    rw [cycleGen_pow_eq, Hyperoctahedral.right_inclPerm, finAddOnePerm_pow_apply] at h0
    have hv := congrArg Fin.val h0
    simp only [Fin.val_zero] at hv
    have hk_lt : k.val < n + 1 := ZMod.val_lt k
    have h0' : (Fin.ofNat (n + 1) k.val + 0).val = k.val := by
      rw [add_zero, Fin.val_ofNat, Nat.mod_eq_of_lt hk_lt]
    rw [h0'] at hv
    have hk : k = 0 := ZMod.val_injective (n + 1) hv
    subst hk; simp
  | sr k =>
    exfalso
    have hl := hp.2
    rw [dihedralToHyperoctahedral_sr, TauCeti.PermutationWreathProduct.mul_left,
      cycleGen_pow_eq, Hyperoctahedral.left_inclPerm, Pi.one_apply, mul_one, reflGen_left] at hl
    exact hne hl

private def reflexiveToHyperoctahedral (n : ℕ) :
    ReflexiveGroup n →* Hyperoctahedral (n + 1) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else reflGen n
  map_one' := by simp
  map_mul' a b := by
    have h1 : (1 : ZMod 2) + 1 = 0 := by decide
    have ha : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
      generalize Multiplicative.toAdd a = x; revert x; decide
    have hb : Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 := by
      generalize Multiplicative.toAdd b = x; revert x; decide
    rw [toAdd_mul]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [ha, hb, h1, reflGen_sq]

/-- Group isomorphism `ReflexiveGroup n ≃* reflexiveSubgroup n`. -/
noncomputable def reflexiveSubgroupEquiv (n : ℕ) :
    ReflexiveGroup n ≃* reflexiveSubgroup n :=
  have hinj : Function.Injective (reflexiveToHyperoctahedral n) := fun a b hab => by
    have hne : Equiv.swap false true ≠ (1 : Equiv.Perm Bool) := by decide
    have ha : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
      generalize Multiplicative.toAdd a = x; revert x; decide
    have hb : Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 := by
      generalize Multiplicative.toAdd b = x; revert x; decide
    apply Multiplicative.toAdd.injective
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]
    · exfalso
      simp only [reflexiveToHyperoctahedral, MonoidHom.coe_mk, OneHom.coe_mk, ha, hb,
        ↓reduceIte] at hab
      have hne1 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [hne1, ↓reduceIte] at hab
      have hl := congrArg (fun g : Hyperoctahedral (n + 1) => g.left 0) hab
      change (1 : Hyperoctahedral (n + 1)).left 0 = (reflGen n).left 0 at hl
      rw [SemidirectProduct.one_left, Pi.one_apply, reflGen_left] at hl
      exact hne hl.symm
    · exfalso
      simp only [reflexiveToHyperoctahedral, MonoidHom.coe_mk, OneHom.coe_mk, ha, hb,
        ↓reduceIte] at hab
      have hne1 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [hne1, ↓reduceIte] at hab
      have hl := congrArg (fun g : Hyperoctahedral (n + 1) => g.left 0) hab
      change (reflGen n).left 0 = (1 : Hyperoctahedral (n + 1)).left 0 at hl
      rw [reflGen_left, SemidirectProduct.one_left, Pi.one_apply] at hl
      exact hne hl
    · rw [ha, hb]
  have hrng : (reflexiveToHyperoctahedral n).range = reflexiveSubgroup n := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      dsimp only [reflexiveToHyperoctahedral, MonoidHom.coe_mk, OneHom.coe_mk]
      split_ifs
      · exact one_mem _
      · exact reflGen_mem_reflexiveSubgroup n
    · rw [reflexiveSubgroup, Subgroup.closure_le]
      rintro g rfl; exact ⟨Multiplicative.ofAdd 1, by simp [reflexiveToHyperoctahedral]⟩
  (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrng)

/-! ### 3. Skeletal Groupoids `D` and `R`, and Decomposition `H = D ∘ H⁺` (Lemma 7.2) -/

/-- The skeletal dihedral subgroupoid `D` of `H` (`GroupoidD`). -/
@[ext] structure GroupoidD : Type where
  /-- Constructor `ℕ → GroupoidD`. -/
  mk ::
  /-- Dimension `n` (indexing `dihedralSubgroup n`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace GroupoidD

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl
@[simp] theorem mk_len (x : GroupoidD) : mk x.len = x := rfl

instance groupoid : Groupoid.{0} GroupoidD where
  Hom X Y := NatGroupoidHom (fun n => dihedralSubgroup n) X.len Y.len
  id X := NatGroupoidHom.id X.len
  comp f g := NatGroupoidHom.comp f g
  id_comp := NatGroupoidHom.id_comp
  comp_id := NatGroupoidHom.comp_id
  assoc := NatGroupoidHom.assoc
  inv f := NatGroupoidHom.inv f
  inv_comp := NatGroupoidHom.inv_comp
  comp_inv := NatGroupoidHom.comp_inv

/-- Construct a self-morphism `mk n ⟶ mk n` from `d ∈ dihedralSubgroup n`. -/
@[expose] def mkHom {n : ℕ} (d : dihedralSubgroup n) : mk n ⟶ mk n := ⟨rfl, d⟩
@[simp] theorem mkHom_id (n : ℕ) : mkHom (1 : dihedralSubgroup n) = 𝟙 (mk n) := rfl
@[simp] theorem mkHom_comp {n : ℕ} (d₁ d₂ : dihedralSubgroup n) :
    mkHom d₁ ≫ mkHom d₂ = mkHom (d₂ * d₁) := rfl
@[simp] theorem mkHom_inv {n : ℕ} (d : dihedralSubgroup n) :
    CategoryTheory.inv (mkHom d) = mkHom d⁻¹ := by
  apply IsIso.inv_eq_of_hom_inv_id; simp

/-- Faithful inclusion `D ⥤ H` (`GroupoidD.toHyp`). -/
@[expose] def toHyp : GroupoidD ⥤ HyperoctahedralGroupoid where
  obj X := HyperoctahedralGroupoid.mk X.len
  map f := ⟨f.eqLen, (f.val : Hyperoctahedral (_ + 1))⟩
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    cases f with | mk hf a => cases g with | mk hg b =>
    cases X with | mk x => cases Y with | mk y => cases Z with | mk z =>
    dsimp only at hf hg; cases hf; cases hg; rfl

@[simp] theorem toHyp_obj (X : GroupoidD) : toHyp.obj X = HyperoctahedralGroupoid.mk X.len := rfl
@[simp] theorem toHyp_map_mkHom {n : ℕ} (d : dihedralSubgroup n) :
    (toHyp.map (mkHom d) : HyperoctahedralGroupoid.mk n ⟶ HyperoctahedralGroupoid.mk n) =
      HyperoctahedralGroupoid.mkHom (d : Hyperoctahedral (n + 1)) := rfl

instance instFaithfulToHyp : toHyp.Faithful where
  map_injective {X Y} f g h := by
    cases f with | mk hf a => cases g with | mk hg b =>
    cases X with | mk x => cases Y with | mk y =>
    dsimp only at hf hg; cases hf
    have hve := congrArg NatGroupoidHom.val h
    apply NatGroupoidHom.ext; exact Subtype.ext hve

end GroupoidD

/-- The skeletal reflexive subgroupoid `R` of `H` (`GroupoidR`). -/
@[ext] structure GroupoidR : Type where
  /-- Constructor `ℕ → GroupoidR`. -/
  mk ::
  /-- Dimension `n` (indexing `reflexiveSubgroup n`). -/
  len : ℕ
  deriving DecidableEq, Inhabited

namespace GroupoidR

@[simp] theorem len_mk (n : ℕ) : (mk n).len = n := rfl
@[simp] theorem mk_len (x : GroupoidR) : mk x.len = x := rfl

instance groupoid : Groupoid.{0} GroupoidR where
  Hom X Y := NatGroupoidHom (fun n => reflexiveSubgroup n) X.len Y.len
  id X := NatGroupoidHom.id X.len
  comp f g := NatGroupoidHom.comp f g
  id_comp := NatGroupoidHom.id_comp
  comp_id := NatGroupoidHom.comp_id
  assoc := NatGroupoidHom.assoc
  inv f := NatGroupoidHom.inv f
  inv_comp := NatGroupoidHom.inv_comp
  comp_inv := NatGroupoidHom.comp_inv

/-- Construct a self-morphism `mk n ⟶ mk n` from `r ∈ reflexiveSubgroup n`. -/
@[expose] def mkHom {n : ℕ} (r : reflexiveSubgroup n) : mk n ⟶ mk n := ⟨rfl, r⟩
@[simp] theorem mkHom_id (n : ℕ) : mkHom (1 : reflexiveSubgroup n) = 𝟙 (mk n) := rfl
@[simp] theorem mkHom_comp {n : ℕ} (r₁ r₂ : reflexiveSubgroup n) :
    mkHom r₁ ≫ mkHom r₂ = mkHom (r₂ * r₁) := rfl

/-- Faithful inclusion `R ⥤ H` (`GroupoidR.toHyp`). -/
@[expose] def toHyp : GroupoidR ⥤ HyperoctahedralGroupoid where
  obj X := HyperoctahedralGroupoid.mk X.len
  map f := ⟨f.eqLen, (f.val : Hyperoctahedral (_ + 1))⟩
  map_id _ := rfl
  map_comp {X Y Z} f g := by
    cases f with | mk hf a => cases g with | mk hg b =>
    cases X with | mk x => cases Y with | mk y => cases Z with | mk z =>
    dsimp only at hf hg; cases hf; cases hg; rfl

@[simp] theorem toHyp_obj (X : GroupoidR) : toHyp.obj X = HyperoctahedralGroupoid.mk X.len := rfl

instance instFaithfulToHyp : toHyp.Faithful where
  map_injective {X Y} f g h := by
    cases f with | mk hf a => cases g with | mk hg b =>
    cases X with | mk x => cases Y with | mk y =>
    dsimp only at hf hg; cases hf
    have hve := congrArg NatGroupoidHom.val h
    apply NatGroupoidHom.ext; exact Subtype.ext hve

end GroupoidR

/-- Dihedral factor `d ∈ dihedralSubgroup n` in `g = d * h⁺`. -/
noncomputable def hypDPart {n : ℕ} (g : Hyperoctahedral (n + 1)) : dihedralSubgroup n :=
  if g.left (g.right 0) = 1 then
    ⟨cycleGen n ^ (g.right 0).val, pow_mem (cycleGen_mem_dihedralSubgroup n) _⟩
  else
    ⟨reflGen n * cycleGen n ^ (n - (g.right 0).val), mul_mem (reflGen_mem_dihedralSubgroup n)
      (pow_mem (cycleGen_mem_dihedralSubgroup n) _)⟩

/-- Basepoint-fixing factor `h⁺ ∈ HyperoctahedralPosSubgroup n` in `g = d * h⁺`. -/
noncomputable def hypPosPart {n : ℕ} (g : Hyperoctahedral (n + 1)) :
    HyperoctahedralPosSubgroup n :=
  ⟨((hypDPart g : Hyperoctahedral (n + 1)))⁻¹ * g, by
    rw [mem_hyperoctahedralPosSubgroup_iff]
    have hk_eq : Fin.ofNat (n + 1) (g.right 0).val = g.right 0 := by
      apply Fin.ext
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (g.right 0).isLt]
    have hbool (e : Equiv.Perm Bool) : e = 1 ∨ e = Equiv.swap false true := by
      revert e; decide
    have hswap_sq : Equiv.swap false true * Equiv.swap false true = 1 := by decide
    by_cases h1 : g.left (g.right 0) = 1
    · have hd : (hypDPart g : Hyperoctahedral (n + 1)) = cycleGen n ^ (g.right 0).val := by
        dsimp only [hypDPart]; split_ifs <;> [rfl; contradiction]
      rw [hd, cycleGen_pow_eq]
      have hinv : (Hyperoctahedral.inclPerm (n + 1) (finAddOnePerm n ^ (g.right 0).val))⁻¹ =
          Hyperoctahedral.inclPerm (n + 1) (finAddOnePerm n ^ (g.right 0).val)⁻¹ :=
        (MonoidHom.map_inv _ _).symm
      rw [hinv]
      refine ⟨?_, ?_⟩
      · simp only [SemidirectProduct.mul_right, Hyperoctahedral.right_inclPerm,
          Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, finAddOnePerm_pow_apply, add_zero, hk_eq]
      · rw [TauCeti.PermutationWreathProduct.mul_left, Hyperoctahedral.left_inclPerm, Pi.one_apply,
          one_mul, Equiv.Perm.smul_def, Hyperoctahedral.right_inclPerm, inv_inv,
          finAddOnePerm_pow_apply, add_zero, hk_eq]; exact h1
    · have hswap : g.left (g.right 0) = Equiv.swap false true :=
        (hbool _).resolve_left h1
      have hd : (hypDPart g : Hyperoctahedral (n + 1)) =
          reflGen n * cycleGen n ^ (n - (g.right 0).val) := by
        dsimp only [hypDPart]; split_ifs <;> [contradiction; rfl]
      have hdin : (hypDPart g : Hyperoctahedral (n + 1))⁻¹ =
          (cycleGen n ^ (n - (g.right 0).val))⁻¹ * reflGen n := by
        rw [hd, mul_inv_rev, reflGen_inv]
      have hleft_d : (cycleGen n ^ (n - (g.right 0).val))⁻¹ * reflGen n =
          Hyperoctahedral.inclPerm (n + 1) (finAddOnePerm n ^ (n - (g.right 0).val))⁻¹ *
            reflGen n := by
        rw [cycleGen_pow_eq, MonoidHom.map_inv]
      rw [hdin, hleft_d]
      have hrev_val : finRevPerm n (g.right 0) =
          (finAddOnePerm n ^ (n - (g.right 0).val)) 0 := by
        rw [finAddOnePerm_pow_apply, add_zero]
        apply Fin.ext
        have hlt := (g.right 0).isLt
        rw [finRevPerm_apply, Fin.val_rev, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      refine ⟨?_, ?_⟩
      · simp only [SemidirectProduct.mul_right, Hyperoctahedral.right_inclPerm, reflGen_right,
          Equiv.Perm.mul_apply]
        exact Equiv.Perm.inv_eq_iff_eq.mpr hrev_val
      · rw [mul_assoc, TauCeti.PermutationWreathProduct.mul_left, Hyperoctahedral.left_inclPerm,
          Pi.one_apply, one_mul, Equiv.Perm.smul_def, Hyperoctahedral.right_inclPerm, inv_inv,
          TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def, reflGen_right,
          finRevPerm_inv, ← hrev_val, reflGen_left,
          ← Equiv.Perm.mul_apply (finRevPerm n) (finRevPerm n), finRevPerm_sq,
          Equiv.Perm.one_apply, hswap, hswap_sq]⟩

@[simp] theorem hypDPart_mul_hypPosPart {n : ℕ} (g : Hyperoctahedral (n + 1)) :
    (hypDPart g : Hyperoctahedral (n + 1)) * (hypPosPart g : Hyperoctahedral (n + 1)) = g := by
  change (hypDPart g : Hyperoctahedral (n + 1)) *
    ((hypDPart g : Hyperoctahedral (n + 1))⁻¹ * g) = g
  rw [mul_inv_cancel_left]

theorem inclPerm_cycleSubPerm_eq_cycleGen_pow (n : ℕ) (k : ZMod (n + 1)) :
    Hyperoctahedral.inclPerm (n + 1) (cycleSubPerm n k) = cycleGen n ^ (-k).val := by
  rw [cycleGen_pow_eq]; congr 1; ext j
  have h : Fin.ofNat (n + 1) (-k).val = finOfZMod n (-k) :=
    Fin.ext (by rw [Fin.val_ofNat, finOfZMod_val, Nat.mod_eq_of_lt (ZMod.val_lt (-k))])
  rw [cycleSubPerm_apply, finAddOnePerm_pow_apply, h, finOfZMod_neg]; congr 1; abel

/-- **Group-level unique factorization** (`H_{n+1} = D_{n+1} ⋅ H⁺_{n+1}`): every element
`g ∈ H_{n+1}` factors uniquely as `d * h⁺` with `d ∈ dihedralSubgroup n` and
`h⁺ ∈ HyperoctahedralPosSubgroup n`. -/
theorem existsUnique_dihedral_mul_hyperoctahedralPos {n : ℕ} (g : Hyperoctahedral (n + 1)) :
    ∃! p : dihedralSubgroup n × HyperoctahedralPosSubgroup n,
      (p.1 : Hyperoctahedral (n + 1)) * (p.2 : Hyperoctahedral (n + 1)) = g := by
  refine ⟨(hypDPart g, hypPosPart g), hypDPart_mul_hypPosPart g, ?_⟩
  · rintro ⟨d, h⟩ hd
    have hdh : (d : Hyperoctahedral (n + 1)) * (h : Hyperoctahedral (n + 1)) =
        (hypDPart g : Hyperoctahedral (n + 1)) * (hypPosPart g : Hyperoctahedral (n + 1)) := by
      rw [hd]; change _ = (hypDPart g : Hyperoctahedral (n + 1)) *
        ((hypDPart g : Hyperoctahedral (n + 1))⁻¹ * g); rw [mul_inv_cancel_left]
    have hinter : ((hypDPart g : Hyperoctahedral (n + 1))⁻¹ * (d : Hyperoctahedral (n + 1))) =
        (hypPosPart g : Hyperoctahedral (n + 1)) * (h : Hyperoctahedral (n + 1))⁻¹ := by
      calc (hypDPart g : Hyperoctahedral (n + 1))⁻¹ * (d : Hyperoctahedral (n + 1))
          = (hypDPart g : Hyperoctahedral (n + 1))⁻¹ *
              (((d : Hyperoctahedral (n + 1)) * (h : Hyperoctahedral (n + 1))) *
              (h : Hyperoctahedral (n + 1))⁻¹) := by
              rw [mul_inv_cancel_right]
        _ = (hypDPart g : Hyperoctahedral (n + 1))⁻¹ *
              ((hypDPart g : Hyperoctahedral (n + 1)) *
                (hypPosPart g : Hyperoctahedral (n + 1))) *
              (h : Hyperoctahedral (n + 1))⁻¹ := by rw [hdh]; simp only [mul_assoc]
        _ = (hypPosPart g : Hyperoctahedral (n + 1)) * (h : Hyperoctahedral (n + 1))⁻¹ := by
              rw [← mul_assoc ((hypDPart g : Hyperoctahedral (n + 1))⁻¹), inv_mul_cancel, one_mul]
    have h1 : (hypDPart g : Hyperoctahedral (n + 1))⁻¹ * (d : Hyperoctahedral (n + 1)) = 1 :=
      eq_one_of_mem_dihedralSubgroup_inter_pos
        (mul_mem (inv_mem (hypDPart g).prop) d.prop)
        (hinter ▸ mul_mem (hypPosPart g).prop (inv_mem h.prop))
    have hd_eq : d = hypDPart g := Subtype.ext (inv_mul_eq_one.mp h1).symm
    subst hd_eq
    refine Prod.ext rfl (Subtype.ext ?_)
    have h2 : (hypPosPart g : Hyperoctahedral (n + 1)) * (h : Hyperoctahedral (n + 1))⁻¹ = 1 :=
      hinter.symm.trans h1
    exact (mul_inv_eq_one.mp h2).symm

private lemma hypPosToHyp_obj (X : HyperoctahedralPosGroupoid) :
    hyperoctahedralPosToHyperoctahedral.obj X = HyperoctahedralGroupoid.mk X.len := rfl

private noncomputable def groupoidHHomEquiv (X Y : HyperoctahedralGroupoid) :
    (X ⟶ Y) ≃ Σ Z : HyperoctahedralGroupoid,
      (HyperoctahedralPosGroupoid.mk X.len ⟶ HyperoctahedralPosGroupoid.mk Z.len) ×
        (GroupoidD.mk Z.len ⟶ GroupoidD.mk Y.len) where
  toFun f := ⟨X, (⟨rfl, hypPosPart f.val⟩, ⟨f.eqLen, hypDPart f.val⟩)⟩
  invFun p :=
    (eqToHom (hypPosToHyp_obj (HyperoctahedralPosGroupoid.mk X.len)).symm ≫
        hyperoctahedralPosToHyperoctahedral.map p.2.1 ≫
        eqToHom (hypPosToHyp_obj (HyperoctahedralPosGroupoid.mk p.1.len))) ≫
      (eqToHom (GroupoidD.toHyp_obj (GroupoidD.mk p.1.len)).symm ≫
        GroupoidD.toHyp.map p.2.2 ≫
        eqToHom (GroupoidD.toHyp_obj (GroupoidD.mk Y.len)))
  left_inv f := by
    cases f with | mk hf g => cases X with | mk x => cases Y with | mk y =>
    dsimp only at hf; cases hf; dsimp only at *
    change (𝟙 (HyperoctahedralGroupoid.mk x) ≫
        HyperoctahedralGroupoid.mkHom (hypPosPart g : Hyperoctahedral (x + 1)) ≫
        𝟙 (HyperoctahedralGroupoid.mk x)) ≫
      (𝟙 (HyperoctahedralGroupoid.mk x) ≫
        HyperoctahedralGroupoid.mkHom (hypDPart g : Hyperoctahedral (x + 1)) ≫
        𝟙 (HyperoctahedralGroupoid.mk x)) = HyperoctahedralGroupoid.mkHom g
    simp only [Category.id_comp, Category.comp_id, HyperoctahedralGroupoid.mkHom_comp]
    congr 1
    change (hypDPart g : Hyperoctahedral (x + 1)) *
      ((hypDPart g : Hyperoctahedral (x + 1))⁻¹ * g) = g
    rw [mul_inv_cancel_left]
  right_inv p := by
    rcases p with ⟨Z, b, a⟩
    cases X with | mk x => cases Y with | mk y => cases Z with | mk z =>
    rcases b with ⟨hb, h⟩; cases a with | mk ha d =>
    dsimp only at hb ha; cases hb; cases ha; dsimp only at *
    have hcomp : ((𝟙 (HyperoctahedralGroupoid.mk x) ≫
          HyperoctahedralGroupoid.mkHom (h : Hyperoctahedral (x + 1)) ≫
          𝟙 (HyperoctahedralGroupoid.mk x)) ≫
        (𝟙 (HyperoctahedralGroupoid.mk x) ≫
          HyperoctahedralGroupoid.mkHom (d : Hyperoctahedral (x + 1)) ≫
          𝟙 (HyperoctahedralGroupoid.mk x))) =
        HyperoctahedralGroupoid.mkHom
          ((d : Hyperoctahedral (x + 1)) * (h : Hyperoctahedral (x + 1))) := by
      simp
    let prodVal := (d : Hyperoctahedral (x + 1)) * (h : Hyperoctahedral (x + 1))
    have hself : ((hypDPart prodVal, hypPosPart prodVal).1 : Hyperoctahedral (x + 1)) *
        ((hypDPart prodVal, hypPosPart prodVal).2 : Hyperoctahedral (x + 1)) = prodVal := by
      change (hypDPart prodVal : Hyperoctahedral (x + 1)) *
        ((hypDPart prodVal : Hyperoctahedral (x + 1))⁻¹ * prodVal) = prodVal
      rw [mul_inv_cancel_left]
    have hprod : ((d, h).1 : Hyperoctahedral (x + 1)) *
        ((d, h).2 : Hyperoctahedral (x + 1)) = prodVal := rfl
    have huniq := (existsUnique_dihedral_mul_hyperoctahedralPos prodVal).unique hself hprod
    have heq1 := congrArg Prod.fst huniq
    have heq2 := congrArg Prod.snd huniq
    dsimp only at heq1 heq2
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · apply NatGroupoidHom.ext
      change hypPosPart _ = h
      convert heq2 using 2; exact congrArg NatGroupoidHom.val hcomp
    · apply NatGroupoidHom.ext
      change hypDPart _ = d
      convert heq1 using 2; exact congrArg NatGroupoidHom.val hcomp

/-- Unique category factorization `H = D ∘ H⁺` of the hyperoctahedral groupoid. -/
noncomputable def groupoidHFactorization :
    FunctorHomology.CategoryFactorization
      GroupoidD.toHyp hyperoctahedralPosToHyperoctahedral where
  toA := ⟨fun X => GroupoidD.mk X.len, fun a => HyperoctahedralGroupoid.mk a.len,
    fun _ => rfl, fun _ => rfl⟩
  toB := ⟨fun X => HyperoctahedralPosGroupoid.mk X.len, fun b => HyperoctahedralGroupoid.mk b.len,
    fun _ => rfl, fun _ => rfl⟩
  i_obj_toA _ := rfl
  j_obj_toB _ := rfl
  homEquiv X Y := groupoidHHomEquiv X Y
  homEquiv_symm_eq p := by rcases p with ⟨Z, b, a⟩; rfl

end Papers.arxiv_2401_12884

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Allen, José J. La Luz, Stephen
   Majewicz, Marcos Zyman, "Pseudocentralizers and the Chermak Delgado Measure of the Mod
   $p^{n}$ Heisenberg Group", arXiv:2405.07080, https://arxiv.org/abs/2405.07080. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07080.Heisenberg
public import Mathlib.Data.Nat.Factorization.Basic

import Mathlib.Data.Set.Card


/-!
# Representation of Pseudocentralizers and Supercommuting Generators in $\mathcal{H}(p^n)$

Formalization of Sections 5.2 and 6.1 of Allen–La Luz–Majewicz–Zyman (`arXiv:2405.07080`),
through the $\mu$-commutativity criterion preceding `Theorem main1`:

- **Equivalence modulo the center (`equivModCenter`, `~ₕ`)**: `x * y⁻¹ ∈ Z(ℋ(r))`, component
  criterion `x.x = y.x ∧ x.y = y.y`, and invariance of commutators, centralizers,
  pseudocentralizers, and $P_\ell$-layers (`l:EquivCentPseudo`).
- **Non-degenerate elements (`IsNonDegenerate`)**: centralizer power characterization (`nonDeg`)
  and explicit layer parameterization (`specificPForm`).
- **The $p$-adic invariants $\nu(h)$, $\nu(S)$, and reduced element ${}_\nu h$ (`nuElt`, `nuSet`,
  `nuRed`)**: basic properties (`l:PropNu`), quotient reduction `nuReduceHom` (`{a}_h`),
  centralizer epimorphism `alphaHom` (`surjective`), and `l:BetaEquiv` — including both the
  odd-prime kernel statement (`betaEquiv_odd_prime`, repairing `p = 2`) and all-prime versions
  (`betaEquiv_all_primes`, `betaEquiv_ker_mkVec`).
- **Pseudocentralizer and centralizer normal forms (`representation1`, `r:Centralizer`)**.
- **Special generating sets, supercommuting, proper commutativity, and $\mu$ (`IsSpecialGenSet`,
  `exists_specialGenSet`, `IsSupercommuting`, `propCommute`, `super`, `phiVal`,
  `CommutesProperly`, `l:Properly`, `muPair`, `l:MU`)**.

All declarations live inside `namespace Papers.arxiv_2405_07080`.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2405_07080

open Subgroup TauCeti

section EquivModCenter

variable {r : ℕ}

/-- **Notation `n:EquivCenter`**: equivalence modulo the center of `ModHeisenberg r`, defined
by `x * y⁻¹ ∈ center (ModHeisenberg r)`. -/
def equivModCenter (x y : ModHeisenberg r) : Prop := x * y⁻¹ ∈ center (ModHeisenberg r)

/-- Scoped infix notation `~ₕ` for equivalence modulo the center (`equivModCenter`). -/
scoped infixl:50 " ~ₕ " => equivModCenter

theorem equivModCenter_def (x y : ModHeisenberg r) :
    (x ~ₕ y) ↔ x * y⁻¹ ∈ center (ModHeisenberg r) := Iff.rfl

@[simp]
theorem equivModCenter_refl (x : ModHeisenberg r) : x ~ₕ x := by
  rw [equivModCenter_def, mul_inv_cancel]; exact one_mem _

theorem equivModCenter_symm {x y : ModHeisenberg r} (h : x ~ₕ y) : y ~ₕ x := by
  rw [equivModCenter_def] at h ⊢; simpa [mul_inv_rev] using inv_mem h

theorem equivModCenter_trans {x y z : ModHeisenberg r} (hxy : x ~ₕ y) (hyz : y ~ₕ z) : x ~ₕ z := by
  rw [equivModCenter_def] at hxy hyz ⊢; simpa [mul_assoc] using mul_mem hxy hyz

theorem equivalence_equivModCenter : Equivalence (equivModCenter (r := r)) :=
  ⟨equivModCenter_refl, equivModCenter_symm, equivModCenter_trans⟩

theorem equivModCenter_one_iff {x : ModHeisenberg r} :
    (x ~ₕ 1) ↔ x ∈ center (ModHeisenberg r) := by simp [equivModCenter_def]

theorem exists_mul_center_of_equivModCenter {x y : ModHeisenberg r} (h : x ~ₕ y) :
    ∃ c ∈ center (ModHeisenberg r), x = c * y := ⟨x * y⁻¹, h, by group⟩

theorem exists_center_mul_of_equivModCenter {x y : ModHeisenberg r} (h : x ~ₕ y) :
    ∃ c ∈ center (ModHeisenberg r), x = y * c :=
  ⟨x * y⁻¹, h, by rw [Subgroup.mem_center_iff.mp h y]; group⟩

/-- `x ~ₕ y` holds iff the first and third components of `x` and `y` agree. -/
theorem equivModCenter_iff_eq_xy {x y : ModHeisenberg r} :
    (x ~ₕ y) ↔ x.x = y.x ∧ x.y = y.y := by
  rw [equivModCenter_def, mem_center_iff]
  simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, HeisenbergGroup.inv_x,
    HeisenbergGroup.inv_y, ← sub_eq_add_neg, sub_eq_zero]

theorem equivModCenter_mkVec (a₁ a₂ b₂ a₃ : ZMod r) :
    mkVec a₁ a₂ a₃ ~ₕ mkVec a₁ b₂ a₃ := equivModCenter_iff_eq_xy.mpr ⟨rfl, rfl⟩

theorem equivModCenter_mul_right {x y : ModHeisenberg r} (h : x ~ₕ y) (z : ModHeisenberg r) :
    x * z ~ₕ y * z := by
  obtain ⟨c, hc, rfl⟩ := exists_mul_center_of_equivModCenter h
  rw [equivModCenter_def, show c * y * z * (y * z)⁻¹ = c by group]; exact hc

theorem equivModCenter_mul_left (z : ModHeisenberg r) {x y : ModHeisenberg r} (h : x ~ₕ y) :
    z * x ~ₕ z * y := by
  obtain ⟨c, hc, rfl⟩ := exists_center_mul_of_equivModCenter h
  rw [equivModCenter_def]
  have hz : z * (y * c) * (z * y)⁻¹ = c := by
    rw [← mul_assoc z y c, Subgroup.mem_center_iff.mp hc (z * y)]; group
  rwa [hz]

theorem equivModCenter_mul {x₁ y₁ x₂ y₂ : ModHeisenberg r} (h₁ : x₁ ~ₕ y₁) (h₂ : x₂ ~ₕ y₂) :
    x₁ * x₂ ~ₕ y₁ * y₂ :=
  equivModCenter_trans (equivModCenter_mul_right h₁ x₂) (equivModCenter_mul_left y₁ h₂)

theorem equivModCenter_inv {x y : ModHeisenberg r} (h : x ~ₕ y) : x⁻¹ ~ₕ y⁻¹ := by
  obtain ⟨c, hc, rfl⟩ := exists_mul_center_of_equivModCenter h
  rw [equivModCenter_def, mul_inv_rev, inv_inv]
  have hEq : y⁻¹ * c⁻¹ * y = c⁻¹ := by
    calc y⁻¹ * c⁻¹ * y = y⁻¹ * (c⁻¹ * y) := mul_assoc _ _ _
      _ = y⁻¹ * (y * c⁻¹) := by rw [Subgroup.mem_center_iff.mp (inv_mem hc) y]
      _ = c⁻¹ := by group
  rw [hEq]; exact inv_mem hc

theorem equivModCenter_pow {x y : ModHeisenberg r} (h : x ~ₕ y) (k : ℕ) : x ^ k ~ₕ y ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [pow_succ] using equivModCenter_mul ih h

theorem equivModCenter_zpow {x y : ModHeisenberg r} (h : x ~ₕ y) (k : ℤ) : x ^ k ~ₕ y ^ k := by
  cases k with
  | ofNat n => simpa using equivModCenter_pow h n
  | negSucc n => simpa only [zpow_negSucc] using equivModCenter_inv (equivModCenter_pow h (n + 1))

theorem mem_center_iff_of_equivModCenter {x y : ModHeisenberg r} (h : x ~ₕ y) :
    x ∈ center (ModHeisenberg r) ↔ y ∈ center (ModHeisenberg r) := by
  obtain ⟨c, hc, rfl⟩ := exists_mul_center_of_equivModCenter h
  exact ⟨fun hcy ↦ by simpa using mul_mem (inv_mem hc) hcy, fun hy ↦ mul_mem hc hy⟩

/-- **Lemma `l:EquivCentPseudo` (commutator, right)**: if `x ~ₕ y`, then `[w, x] = [w, y]`. -/
theorem paperComm_eq_right_of_equivModCenter (w : ModHeisenberg r) {x y : ModHeisenberg r}
    (h : x ~ₕ y) : paperComm w x = paperComm w y := by
  obtain ⟨c, hc, rfl⟩ := exists_mul_center_of_equivModCenter h
  rw [paperComm_mul_right, show paperComm w c = 1 by
    rw [paperComm_eq_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp hc w, mul_one]

/-- **Lemma `l:EquivCentPseudo` (commutator, left)**: if `x ~ₕ y`, then `[x, w] = [y, w]`. -/
theorem paperComm_eq_left_of_equivModCenter {x y : ModHeisenberg r} (h : x ~ₕ y)
    (w : ModHeisenberg r) : paperComm x w = paperComm y w := by
  obtain ⟨c, hc, rfl⟩ := exists_mul_center_of_equivModCenter h
  rw [paperComm_mul_left, show paperComm c w = 1 by
    rw [paperComm_eq_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp hc w).symm, one_mul]

/-- **Lemma `l:EquivCentPseudo` (centralizer)**: if `x ~ₕ y`, then `C(x) = C(y)`. -/
theorem centralizer_singleton_eq_of_equivModCenter {x y : ModHeisenberg r} (h : x ~ₕ y) :
    centralizer ({x} : Set (ModHeisenberg r)) = centralizer ({y} : Set (ModHeisenberg r)) := by
  ext w; simp only [mem_centralizer_singleton_iff_comm_comp2_eq_zero,
    paperComm_eq_left_of_equivModCenter h w]

/-- **Lemma `l:EquivCentPseudo` (pseudocentralizer)**: if `x ~ₕ y` in `ModHeisenberg (p ^ n)`,
then `P(x) = P(y)`. -/
theorem pseudocentralizer_singleton_eq_of_equivModCenter {p n : ℕ} {x y : ModHeisenberg (p ^ n)}
    (h : x ~ₕ y) :
    Subgroup.pseudocentralizer (heisenbergProj p n) ({x} : Set (ModHeisenberg (p ^ n))) =
      Subgroup.pseudocentralizer (heisenbergProj p n) ({y} : Set (ModHeisenberg (p ^ n))) := by
  ext w; simp only [Subgroup.mem_pseudocentralizer_iff_commutator_mem_ker,
    Set.mem_singleton_iff, forall_eq]
  change paperComm x w ∈ (heisenbergProj p n).ker ↔ paperComm y w ∈ (heisenbergProj p n).ker
  rw [paperComm_eq_left_of_equivModCenter h w]

theorem pLayer_eq_of_equivModCenter {p n : ℕ} {x y : ModHeisenberg (p ^ n)} (h : x ~ₕ y)
    (l : ℕ) : pLayer p n x l = pLayer p n y l := by
  ext w; simp only [mem_pLayer_iff, paperComm_eq_left_of_equivModCenter h w]

end EquivModCenter

section NonDegenerate

/-- **Definition (`non-degenerate`)**: an element `x = (x₁, x₂, x₃) ∈ ℋ(p^n)` is non-degenerate
if `p ∤ x₁` or `p ∤ x₃` (in terms of canonical `0 ≤ x_i.val < p^n` representatives). -/
def IsNonDegenerate {p n : ℕ} (x : ModHeisenberg (p ^ n)) : Prop := ¬ p ∣ x.x.val ∨ ¬ p ∣ x.y.val

theorem isNonDegenerate_def {p n : ℕ} (x : ModHeisenberg (p ^ n)) :
    IsNonDegenerate x ↔ ¬ p ∣ x.x.val ∨ ¬ p ∣ x.y.val := Iff.rfl

theorem isNonDegenerate_iff_isUnit {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (x : ModHeisenberg (p ^ n)) : IsNonDegenerate x ↔ IsUnit x.x ∨ IsUnit x.y := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hcomp : ∀ u : ZMod (p ^ n), ¬ p ∣ u.val ↔ IsUnit u := fun u ↦ by
    conv_rhs => rw [← u.natCast_zmod_val]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hn).symm
  rw [isNonDegenerate_def, hcomp, hcomp]

theorem isNonDegenerate_iff_zmodPartK_eq_zero {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (x : ModHeisenberg (p ^ n)) : IsNonDegenerate x ↔ zmodPartK x.x = 0 ∨ zmodPartK x.y = 0 := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hcomp : ∀ u : ZMod (p ^ n), ¬ p ∣ u.val ↔ zmodPartK u = 0 := fun u ↦ by
    by_cases hu : u = 0
    · rw [hu, (zmodPartK_eq_n_iff hp).mpr rfl]
      simp only [ZMod.val_zero, dvd_zero, not_true_eq_false]
      exact ⟨False.elim, fun h ↦ absurd h (by omega)⟩
    · have hu0 : u.val ≠ 0 := fun h ↦ hu (by rw [← u.natCast_zmod_val, h, Nat.cast_zero])
      rw [zmodPartK_of_ne_zero hu]
      have hd := hp.pow_dvd_iff_le_factorization hu0 (k := 1); rw [pow_one] at hd
      rw [hd, not_le, Nat.lt_one_iff]
  rw [isNonDegenerate_def, hcomp, hcomp]

theorem not_mem_center_of_isNonDegenerate {p n : ℕ}
    {x : ModHeisenberg (p ^ n)} (hx : IsNonDegenerate x) : x ∉ center (ModHeisenberg (p ^ n)) := by
  rw [mem_center_iff]; rintro ⟨hx0, hy0⟩
  rcases hx with hnx | hny <;> [exact hnx (by simp [hx0]); exact hny (by simp [hy0])]

theorem isNonDegenerate_of_equivModCenter {p n : ℕ}
    {x y : ModHeisenberg (p ^ n)} (h : x ~ₕ y) : IsNonDegenerate x ↔ IsNonDegenerate y := by
  obtain ⟨hx, hy⟩ := equivModCenter_iff_eq_xy.mp h
  simp only [IsNonDegenerate, hx, hy]

/-- **Lemma `nonDeg`**: if `x ∈ ℋ(p^n)` (`p` prime, `n ≥ 1`) is non-degenerate, then
`y ∈ C(x)` iff there exists a unique `0 ≤ k < p^n` such that `y ~ₕ x ^ k`. -/
theorem mem_centralizer_singleton_iff_existsUnique_pow_equivModCenter {p n : ℕ}
    (hp : p.Prime) (hn : 1 ≤ n) {x y : ModHeisenberg (p ^ n)} (hx : IsNonDegenerate x) :
    y ∈ centralizer ({x} : Set (ModHeisenberg (p ^ n))) ↔
      ∃! k : ℕ, k < p ^ n ∧ (y ~ₕ x ^ k) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  rw [isNonDegenerate_iff_isUnit hp hn] at hx
  constructor
  · intro hy
    rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hy
    have heq : x.x * y.y = x.y * y.x := sub_eq_zero.mp hy
    have hunit : ∀ a b c d : ZMod (p ^ n), a * d = b * c → IsUnit a →
        ∃ k : ℕ, k < p ^ n ∧ c = (k : ZMod (p ^ n)) * a ∧ d = (k : ZMod (p ^ n)) * b := by
      rintro _ b c d had ⟨ua, rfl⟩
      let l : ZMod (p ^ n) := (ua⁻¹ : (ZMod (p ^ n))ˣ)
      have hl : l * (ua : ZMod (p ^ n)) = 1 := ua.inv_mul
      let k := (l * c).val; have hk : (k : ZMod (p ^ n)) = l * c := ZMod.natCast_zmod_val _
      refine ⟨k, ZMod.val_lt _, ?_, ?_⟩
      · rw [hk, mul_assoc, mul_comm c _, ← mul_assoc, hl, one_mul]
      · calc d = (l * (ua : ZMod (p ^ n))) * d := by rw [hl, one_mul]
          _ = l * ((ua : ZMod (p ^ n)) * d) := mul_assoc _ _ _
          _ = l * (b * c) := by rw [had]
          _ = (l * c) * b := by ring
          _ = (k : ZMod (p ^ n)) * b := by rw [hk]
    have hex : ∃ k : ℕ, k < p ^ n ∧ (y ~ₕ x ^ k) := by
      rcases hx with hux | huy
      · obtain ⟨k, hk_lt, hkx, hky⟩ := hunit x.x x.y y.x y.y heq hux
        exact ⟨k, hk_lt,
          equivModCenter_iff_eq_xy.mpr (by rw [pow_eq_mkVec]; exact ⟨hkx, hky⟩)⟩
      · obtain ⟨k, hk_lt, hky, hkx⟩ := hunit x.y x.x y.y y.x heq.symm huy
        exact ⟨k, hk_lt,
          equivModCenter_iff_eq_xy.mpr (by rw [pow_eq_mkVec]; exact ⟨hkx, hky⟩)⟩
    obtain ⟨k, hk_lt, hky⟩ := hex
    refine ⟨k, ⟨hk_lt, hky⟩, fun k' ⟨hk'_lt, hk'y⟩ ↦ ?_⟩
    have hpow := equivModCenter_trans (equivModCenter_symm hk'y) hky
    rw [equivModCenter_iff_eq_xy, pow_eq_mkVec, pow_eq_mkVec] at hpow
    have hcast : (k' : ZMod (p ^ n)) = (k : ZMod (p ^ n)) := by
      rcases hx with hux | huy
      · exact hux.mul_left_inj.mp hpow.1
      · exact huy.mul_left_inj.mp hpow.2
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hk'_lt,
      ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt] at hval
  · rintro ⟨k, ⟨_, hky⟩, -⟩
    have hC := centralizer_singleton_eq_of_equivModCenter hky
    have hself : x ∈ centralizer ({x ^ k} : Set (ModHeisenberg (p ^ n))) := by
      rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero]
      have hcomm := paperComm_pow_left x x k
      rw [paperComm_eq_mkVec] at hcomm ⊢; simpa [sub_self] using hcomm
    rw [← hC, mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hself
    rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
    change y.x * x.y - y.y * x.x = 0 at hself
    change x.x * y.y - x.y * y.x = 0; linear_combination -hself

/-- **Corollary `specificPForm` (part 1, `r₁ ≠ 0`)**: explicit normal form of elements in
`P_ℓ(h)` for non-degenerate `h` when `h.x ≠ 0`. -/
theorem mem_pLayer_nonDegenerate_x {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h x : ModHeisenberg (p ^ n)} (hh : IsNonDegenerate h) (hx0 : h.x ≠ 0)
    {l : ℕ} (hxP : x ∈ pLayer p n h l) :
    ∃ w hhat : ℕ, w < p ^ n ∧ hhat < p ^ n ∧
      x = mkVec ((w : ZMod (p ^ n)) *
          ((zmodPartR h.x : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ zmodPartK h.x))
        (hhat : ZMod (p ^ n))
        ((w : ZMod (p ^ n)) *
          ((zmodPartR h.y : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ zmodPartK h.y) +
          (zmodPartR h.x : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
          (p : ZMod (p ^ n)) ^ (n - zmodPartK h.x - 1)) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  obtain ⟨a, haC, rfl⟩ := exists_centralizer_add_of_mem_pLayer_x hp hn hx0 hxP
  obtain ⟨w, ⟨hw_lt, haw⟩, -⟩ :=
    (mem_centralizer_singleton_iff_existsUnique_pow_equivModCenter hp hn hh).mp haC
  rw [equivModCenter_iff_eq_xy, pow_eq_mkVec] at haw
  refine ⟨w, a.z.val, hw_lt, ZMod.val_lt _, ?_⟩
  ext <;> simp [← zmod_factored hp h.x, ← zmod_factored hp h.y, haw.1, haw.2]

/-- **Corollary `specificPForm` (part 2, `r₃ ≠ 0`)**: explicit normal form of elements in
`P_ℓ(h)` for non-degenerate `h` when `h.y ≠ 0`. -/
theorem mem_pLayer_nonDegenerate_y {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h x : ModHeisenberg (p ^ n)} (hh : IsNonDegenerate h) (hy0 : h.y ≠ 0)
    {l : ℕ} (hxP : x ∈ pLayer p n h l) :
    ∃ w hhat : ℕ, w < p ^ n ∧ hhat < p ^ n ∧
      x = mkVec ((w : ZMod (p ^ n)) *
          ((zmodPartR h.x : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ zmodPartK h.x) -
          (zmodPartR h.y : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
          (p : ZMod (p ^ n)) ^ (n - zmodPartK h.y - 1))
        (hhat : ZMod (p ^ n))
        ((w : ZMod (p ^ n)) *
          ((zmodPartR h.y : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ zmodPartK h.y)) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  obtain ⟨a, haC, rfl⟩ := exists_centralizer_sub_of_mem_pLayer_y hp hn hy0 hxP
  obtain ⟨w, ⟨hw_lt, haw⟩, -⟩ :=
    (mem_centralizer_singleton_iff_existsUnique_pow_equivModCenter hp hn hh).mp haC
  rw [equivModCenter_iff_eq_xy, pow_eq_mkVec] at haw
  refine ⟨w, a.z.val, hw_lt, ZMod.val_lt _, ?_⟩
  ext <;> simp [← zmod_factored hp h.x, ← zmod_factored hp h.y, haw.1, haw.2]

end NonDegenerate

section NuAndReduction

/-- **Definition `d:EtaNu` (1)**: `ν(h) = min k₁ k₃` for `h ∈ ℋ(p^n)`. -/
def nuElt {p n : ℕ} (h : ModHeisenberg (p ^ n)) : ℕ := min (zmodPartK h.x) (zmodPartK h.y)

theorem nuElt_def {p n : ℕ} (h : ModHeisenberg (p ^ n)) :
    nuElt h = min (zmodPartK h.x) (zmodPartK h.y) := rfl

theorem nuElt_le_left {p n : ℕ} (h : ModHeisenberg (p ^ n)) : nuElt h ≤ zmodPartK h.x :=
  min_le_left _ _

theorem nuElt_le_right {p n : ℕ} (h : ModHeisenberg (p ^ n)) : nuElt h ≤ zmodPartK h.y :=
  min_le_right _ _

private lemma zmodPartK_le_any {p n : ℕ} (u : ZMod (p ^ n)) : zmodPartK u ≤ n := by
  by_cases hp : p.Prime
  · exact zmodPartK_le hp u
  · by_cases hu : u = 0
    · rw [hu, zmodPartK_zero]
    · rw [zmodPartK_of_ne_zero hu, Nat.factorization_eq_zero_of_not_prime u.val hp]
      exact Nat.zero_le n

theorem nuElt_le_n {p n : ℕ} (h : ModHeisenberg (p ^ n)) : nuElt h ≤ n :=
  (nuElt_le_left h).trans (zmodPartK_le_any h.x)

theorem nuElt_eq_of_equivModCenter {p n : ℕ} {x y : ModHeisenberg (p ^ n)}
    (h : x ~ₕ y) : nuElt x = nuElt y := by
  obtain ⟨hx, hy⟩ := equivModCenter_iff_eq_xy.mp h; simp only [nuElt, hx, hy]

/-- **Definition `d:EtaNu` (2)**: `ν(S) = min_{h ∈ S} ν(h)` for nonempty `S ⊆ ℋ(p^n)` (and `n`
when `S = ∅`). -/
noncomputable def nuSet {p n : ℕ} (S : Set (ModHeisenberg (p ^ n))) : ℕ :=
  sInf (insert n (nuElt '' S))

theorem nuSet_def {p n : ℕ} (S : Set (ModHeisenberg (p ^ n))) :
    nuSet S = sInf (insert n (nuElt '' S)) := rfl

@[simp]
theorem nuSet_empty (p n : ℕ) : nuSet (∅ : Set (ModHeisenberg (p ^ n))) = n := by simp [nuSet]

theorem nuSet_nonempty {p n : ℕ} {S : Set (ModHeisenberg (p ^ n))} (hS : S.Nonempty) :
    nuSet S = sInf (nuElt '' S) := by
  refine le_antisymm (le_csInf (Set.Nonempty.image nuElt hS) fun _ ⟨x, hx, heq⟩ ↦
      heq ▸ Nat.sInf_le (Set.mem_insert_of_mem _ ⟨x, hx, rfl⟩))
    (le_csInf (Set.insert_nonempty n _) ?_)
  rintro m (rfl | hm)
  · obtain ⟨h, hh⟩ := hS
    exact (Nat.sInf_le (⟨h, hh, rfl⟩ : nuElt h ∈ nuElt '' S)).trans (nuElt_le_n h)
  · exact Nat.sInf_le hm

theorem nuSet_le_nuElt {p n : ℕ} {S : Set (ModHeisenberg (p ^ n))} {h : ModHeisenberg (p ^ n)}
    (hh : h ∈ S) : nuSet S ≤ nuElt h := Nat.sInf_le (Set.mem_insert_of_mem _ ⟨h, hh, rfl⟩)

theorem exists_mem_nuElt_eq_nuSet {p n : ℕ} {S : Set (ModHeisenberg (p ^ n))}
    (hS : S.Nonempty) : ∃ h ∈ S, nuElt h = nuSet S := by
  rw [nuSet_nonempty hS]
  exact (Set.mem_image nuElt S _).mp (Nat.sInf_mem (Set.Nonempty.image _ hS))

@[simp]
theorem nuSet_pair_eq_min {p n : ℕ} (h₁ h₂ : ModHeisenberg (p ^ n)) :
    nuSet ({h₁, h₂} : Set (ModHeisenberg (p ^ n))) = min (nuElt h₁) (nuElt h₂) := by
  refine le_antisymm (le_min (nuSet_le_nuElt (by simp)) (nuSet_le_nuElt (by simp))) ?_
  obtain ⟨h, hh, heq⟩ := exists_mem_nuElt_eq_nuSet (⟨h₁, by simp⟩ : ({h₁, h₂} : Set _).Nonempty)
  rw [← heq]
  rcases Set.mem_insert_iff.mp hh with rfl | hh2
  · exact min_le_left _ _
  · rw [Set.mem_singleton_iff.mp hh2]; exact min_le_right _ _

/-- **Definition `d:EtaNu` (3)**: reduced element
`{}_ν h = (r₁ p^{k₁ - ν(h)}, 0, r₃ p^{k₃ - ν(h)}) ∈ ℋ(p^n)`. -/
def nuRed {p n : ℕ} (h : ModHeisenberg (p ^ n)) : ModHeisenberg (p ^ n) :=
  mkVec ((zmodPartR h.x : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (zmodPartK h.x - nuElt h)) 0
    ((zmodPartR h.y : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (zmodPartK h.y - nuElt h))

theorem nuRed_def {p n : ℕ} (h : ModHeisenberg (p ^ n)) :
    nuRed h = mkVec
      ((zmodPartR h.x : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (zmodPartK h.x - nuElt h)) 0
      ((zmodPartR h.y : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (zmodPartK h.y - nuElt h)) := rfl

private lemma pow_nuElt_mul_nuRed_x {p n : ℕ} (hp : p.Prime) (h : ModHeisenberg (p ^ n)) :
    ((p ^ nuElt h : ℕ) : ZMod (p ^ n)) * (nuRed h).x = h.x := by
  push_cast; rw [nuRed_def]
  change (p : ZMod (p ^ n)) ^ nuElt h *
    ((zmodPartR h.x : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (zmodPartK h.x - nuElt h)) = h.x
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (nuElt_le_left h), ← zmod_factored hp h.x]

private lemma pow_nuElt_mul_nuRed_y {p n : ℕ} (hp : p.Prime) (h : ModHeisenberg (p ^ n)) :
    ((p ^ nuElt h : ℕ) : ZMod (p ^ n)) * (nuRed h).y = h.y := by
  push_cast; rw [nuRed_def]
  change (p : ZMod (p ^ n)) ^ nuElt h *
    ((zmodPartR h.y : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (zmodPartK h.y - nuElt h)) = h.y
  rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (nuElt_le_right h), ← zmod_factored hp h.y]

theorem nuRed_eq_of_equivModCenter {p n : ℕ} {x y : ModHeisenberg (p ^ n)}
    (h : x ~ₕ y) : nuRed x = nuRed y := by
  obtain ⟨hx, hy⟩ := equivModCenter_iff_eq_xy.mp h; simp only [nuRed, nuElt, hx, hy]

/-- `(nuRed h) ^ (p ^ nuElt h) ~ₕ h` in `ModHeisenberg (p ^ n)`. -/
theorem nuRed_pow_nuElt_equivModCenter {p n : ℕ} (hp : p.Prime)
    (h : ModHeisenberg (p ^ n)) : nuRed h ^ p ^ nuElt h ~ₕ h := by
  rw [equivModCenter_iff_eq_xy, pow_eq_mkVec]
  exact ⟨pow_nuElt_mul_nuRed_x hp h, pow_nuElt_mul_nuRed_y hp h⟩

/-- **Lemma `l:PropNu` (1)**: for non-central `h ∈ ℋ(p^n)`, `ν(h) < n`. -/
theorem nuElt_lt_of_not_mem_center {p n : ℕ} (hp : p.Prime)
    {h : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n))) : nuElt h < n := by
  rw [mem_center_iff, not_and_or] at hnc
  rcases hnc with hx | hy
  · exact lt_of_le_of_lt (nuElt_le_left h) (zmodPartK_lt hp hx)
  · exact lt_of_le_of_lt (nuElt_le_right h) (zmodPartK_lt hp hy)

theorem nuSet_lt_of_subset_nonCentral {p n : ℕ} (hp : p.Prime)
    {S : Set (ModHeisenberg (p ^ n))} (hS : S.Nonempty)
    (hnc : S ⊆ nonCentral (⊤ : Set (ModHeisenberg (p ^ n)))) : nuSet S < n := by
  obtain ⟨h, hh, heq⟩ := exists_mem_nuElt_eq_nuSet hS
  rw [← heq]; exact nuElt_lt_of_not_mem_center hp (hnc hh).2

/-- **Lemma `l:PropNu` (2)**: if `h` is degenerate (`n ≥ 1`), then `0 < ν(h)`. -/
theorem nuElt_pos_of_not_isNonDegenerate {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h : ModHeisenberg (p ^ n)} (hdeg : ¬ IsNonDegenerate h) : 0 < nuElt h := by
  rw [isNonDegenerate_iff_zmodPartK_eq_zero hp hn, not_or] at hdeg
  exact lt_min (Nat.pos_of_ne_zero hdeg.1) (Nat.pos_of_ne_zero hdeg.2)

/-- **Lemma `l:PropNu` (3)**: if `h` is non-degenerate (`n ≥ 1`), then `ν(h) = 0`. -/
theorem nuElt_eq_zero_of_isNonDegenerate {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h : ModHeisenberg (p ^ n)} (hnd : IsNonDegenerate h) : nuElt h = 0 := by
  rw [isNonDegenerate_iff_zmodPartK_eq_zero hp hn] at hnd
  rcases hnd with hx | hy
  · exact Nat.eq_zero_of_le_zero ((nuElt_le_left h).trans hx.le)
  · exact Nat.eq_zero_of_le_zero ((nuElt_le_right h).trans hy.le)

/-- **Lemma `l:PropNu` (4)**: `{}_ν h ∈ C(h)`. -/
theorem nuRed_mem_centralizer {p n : ℕ} (hp : p.Prime) (h : ModHeisenberg (p ^ n)) :
    nuRed h ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))) := by
  rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
  change h.x * (nuRed h).y - h.y * (nuRed h).x = 0
  have hexp : zmodPartK h.x + (zmodPartK h.y - nuElt h) =
      zmodPartK h.y + (zmodPartK h.x - nuElt h) := by
    have h1 := nuElt_le_left h; have h2 := nuElt_le_right h; omega
  conv_lhs => rw [zmod_factored hp h.x, zmod_factored hp h.y]
  change ((zmodPartR h.x : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ zmodPartK h.x) *
      ((zmodPartR h.y : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (zmodPartK h.y - nuElt h)) -
      ((zmodPartR h.y : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ zmodPartK h.y) *
      ((zmodPartR h.x : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (zmodPartK h.x - nuElt h)) = 0
  rw [mul_mul_mul_comm, mul_mul_mul_comm (zmodPartR h.y : ZMod (p ^ n)), ← pow_add, ← pow_add,
    hexp, mul_comm (zmodPartR h.y : ZMod (p ^ n)), sub_self]

/-- For non-central `h ∈ ℋ(p^n)` (`n ≥ 1`), `{}_ν h` is non-degenerate. -/
theorem isNonDegenerate_nuRed {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n))) :
    IsNonDegenerate (nuRed h) := by
  have hnot := mem_center_iff.not.mp hnc |> not_and_or.mp
  rw [isNonDegenerate_iff_isUnit hp hn]
  by_cases hle : zmodPartK h.x ≤ zmodPartK h.y
  · have hx0 : h.x ≠ 0 := hnot.elim id fun hy hx0 ↦
      absurd ((zmodPartK_eq_n_iff hp).mpr hx0) (lt_of_le_of_lt hle (zmodPartK_lt hp hy)).ne
    left; change IsUnit ((zmodPartR h.x : ZMod (p ^ n)) * _ ^ (zmodPartK h.x - nuElt h))
    rw [nuElt_def, min_eq_left hle, Nat.sub_self, pow_zero, mul_one]
    exact isUnit_zmodPartR hp hn hx0
  · have hlt : zmodPartK h.y < zmodPartK h.x := lt_of_not_ge hle
    have hy0 : h.y ≠ 0 := fun hy0 ↦ by
      have := zmodPartK_le hp h.x; have := (zmodPartK_eq_n_iff hp).mpr hy0; omega
    right; change IsUnit ((zmodPartR h.y : ZMod (p ^ n)) * _ ^ (zmodPartK h.y - nuElt h))
    rw [nuElt_def, min_eq_right hlt.le, Nat.sub_self, pow_zero, mul_one]
    exact isUnit_zmodPartR hp hn hy0

theorem nuElt_nuRed {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n))) :
    nuElt (nuRed h) = 0 := nuElt_eq_zero_of_isNonDegenerate hp hn (isNonDegenerate_nuRed hp hn hnc)

/-- **Notation `n:Brace`**: the canonical reduction homomorphism
`{·}_h : ℋ(p^n) →* ℋ(p^{n - ν(h)})`. -/
def nuReduceHom {p n : ℕ} (h : ModHeisenberg (p ^ n)) :
    ModHeisenberg (p ^ n) →* ModHeisenberg (p ^ (n - nuElt h)) :=
  HeisenbergGroup.map (ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h))) _)

theorem nuReduceHom_apply {p n : ℕ} (h a : ModHeisenberg (p ^ n)) :
    nuReduceHom h a =
      ⟨ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h))) _ a.x,
       ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h))) _ a.y,
       ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h))) _ a.z⟩ :=
  HeisenbergGroup.map_apply _ a

theorem mem_ker_nuReduceHom_iff {p n : ℕ} (hp : p.Prime) (h a : ModHeisenberg (p ^ n)) :
    a ∈ (nuReduceHom h).ker ↔
      p ^ (n - nuElt h) ∣ a.x.val ∧ p ^ (n - nuElt h) ∣ a.y.val ∧ p ^ (n - nuElt h) ∣ a.z.val := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : NeZero (p ^ (n - nuElt h)) := ⟨(pow_pos hp.pos _).ne'⟩
  have hcast : ∀ u : ZMod (p ^ n), ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h)))
      (ZMod (p ^ (n - nuElt h))) u = 0 ↔ p ^ (n - nuElt h) ∣ u.val := fun u ↦ by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
  rw [MonoidHom.mem_ker, nuReduceHom_apply, HeisenbergGroup.ext_iff]
  simp only [HeisenbergGroup.one_x, HeisenbergGroup.one_y, HeisenbergGroup.one_z, hcast]

private lemma castHom_sub_nuElt_eq_zero_iff {p n : ℕ} (hp : p.Prime)
    (h : ModHeisenberg (p ^ n)) (u : ZMod (p ^ n)) :
    ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h)))
        (ZMod (p ^ (n - nuElt h))) u = 0 ↔ ((p ^ nuElt h : ℕ) : ZMod (p ^ n)) * u = 0 := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : NeZero (p ^ (n - nuElt h)) := ⟨(pow_pos hp.pos _).ne'⟩
  have hpow : p ^ n = p ^ nuElt h * p ^ (n - nuElt h) := by
    rw [← pow_add, Nat.add_sub_of_le (nuElt_le_n h)]
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff,
    show ((p ^ nuElt h : ℕ) : ZMod (p ^ n)) * u = ((p ^ nuElt h * u.val : ℕ) : ZMod (p ^ n)) by
      push_cast; rw [ZMod.natCast_zmod_val], ZMod.natCast_eq_zero_iff]
  calc p ^ (n - nuElt h) ∣ u.val
      ↔ p ^ nuElt h * p ^ (n - nuElt h) ∣ p ^ nuElt h * u.val :=
        (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)).symm
    _ ↔ p ^ n ∣ p ^ nuElt h * u.val := by rw [← hpow]

/-- For any `z ∈ C(h)`, `{z}_h ∈ C({{}_ν h}_h)`. -/
theorem nuReduceHom_mem_centralizer {p n : ℕ} (hp : p.Prime)
    {h z : ModHeisenberg (p ^ n)} (hz : z ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n)))) :
    nuReduceHom h z ∈
      centralizer ({nuReduceHom h (nuRed h)} : Set (ModHeisenberg (p ^ (n - nuElt h)))) := by
  rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hz ⊢
  change (nuReduceHom h (nuRed h)).x * (nuReduceHom h z).y -
    (nuReduceHom h (nuRed h)).y * (nuReduceHom h z).x = 0
  simp only [nuReduceHom_apply]
  rw [← map_mul, ← map_mul, ← map_sub, castHom_sub_nuElt_eq_zero_iff hp h]
  change ((p ^ nuElt h : ℕ) : ZMod (p ^ n)) * ((nuRed h).x * z.y - (nuRed h).y * z.x) = 0
  rw [mul_sub, ← mul_assoc, ← mul_assoc, pow_nuElt_mul_nuRed_x hp h, pow_nuElt_mul_nuRed_y hp h]
  exact hz

/-- The centralizer homomorphism `α : C(h) →* C({{}_ν h}_h)` from Lemma `surjective`. -/
def alphaHom {p n : ℕ} (hp : p.Prime) (h : ModHeisenberg (p ^ n)) :
    ↥(centralizer ({h} : Set (ModHeisenberg (p ^ n)))) →*
      ↥(centralizer ({nuReduceHom h (nuRed h)} : Set (ModHeisenberg (p ^ (n - nuElt h))))) where
  toFun z := ⟨nuReduceHom h z.1, nuReduceHom_mem_centralizer hp z.2⟩
  map_one' := Subtype.ext (map_one (nuReduceHom h))
  map_mul' a b := Subtype.ext (map_mul (nuReduceHom h) a.1 b.1)

@[simp]
theorem alphaHom_apply {p n : ℕ} (hp : p.Prime) (h : ModHeisenberg (p ^ n))
    (z : ↥(centralizer ({h} : Set (ModHeisenberg (p ^ n))))) :
    (alphaHom hp h z).1 = nuReduceHom h z.1 := rfl

/-- **Lemma `surjective`**: `α : C(h) →* C({{}_ν h}_h)` is surjective. -/
theorem alphaHom_surjective {p n : ℕ} (hp : p.Prime) (h : ModHeisenberg (p ^ n)) :
    Function.Surjective (alphaHom hp h) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : NeZero (p ^ (n - nuElt h)) := ⟨(pow_pos hp.pos _).ne'⟩
  rintro ⟨w, hw⟩
  let a : ModHeisenberg (p ^ n) :=
    mkVec (w.x.val : ZMod (p ^ n)) (w.z.val : ZMod (p ^ n)) (w.y.val : ZMod (p ^ n))
  have hcast : ∀ u : ZMod (p ^ (n - nuElt h)),
      ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h))) (ZMod (p ^ (n - nuElt h)))
        (u.val : ZMod (p ^ n)) = u := fun u ↦ by
    rw [ZMod.castHom_apply, ZMod.cast_natCast (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h))),
      ZMod.natCast_zmod_val]
  have ha_red : nuReduceHom h a = w := by rw [nuReduceHom_apply]; ext <;> exact hcast _
  have haC : a ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))) := by
    rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec] at hw ⊢
    change h.x * a.y - h.y * a.x = 0
    have hw' : ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h)))
        (ZMod (p ^ (n - nuElt h))) ((nuRed h).x * a.y - (nuRed h).y * a.x) = 0 := by
      rw [map_sub, map_mul, map_mul]
      simpa only [nuReduceHom_apply] using (by rw [ha_red]; exact hw :
        (nuReduceHom h (nuRed h)).x * (nuReduceHom h a).y -
          (nuReduceHom h (nuRed h)).y * (nuReduceHom h a).x = 0)
    rw [castHom_sub_nuElt_eq_zero_iff hp h, mul_sub, ← mul_assoc, ← mul_assoc,
      pow_nuElt_mul_nuRed_x hp h, pow_nuElt_mul_nuRed_y hp h] at hw'; exact hw'
  exact ⟨⟨a, haC⟩, Subtype.ext ha_red⟩

/-- For non-central `h ∈ ℋ(p^n)` (`n ≥ 1`), `{ {}_ν h }_h` is non-degenerate in
`ℋ(p^{n - ν(h)})`. -/
theorem isNonDegenerate_nuReduceHom_nuRed {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n))) :
    IsNonDegenerate (nuReduceHom h (nuRed h)) := by
  have hnu_lt := nuElt_lt_of_not_mem_center hp hnc
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : NeZero (p ^ (n - nuElt h)) := ⟨(pow_pos hp.pos _).ne'⟩
  rw [isNonDegenerate_iff_isUnit hp (show 1 ≤ n - nuElt h by omega)]
  rcases (isNonDegenerate_iff_isUnit hp hn _).mp (isNonDegenerate_nuRed hp hn hnc) with hux | huy
  · left; rw [nuReduceHom_apply]; exact RingHom.isUnit_map _ hux
  · right; rw [nuReduceHom_apply]; exact RingHom.isUnit_map _ huy

end NuAndReduction

section BetaEquivAndRepresentation

/-- Auxiliary lemma: `(mkVec (r₁' : ZMod (p^n)) 0 (r₃' : ZMod (p^n))) ^ p ^ (n - nuElt h)`
always belongs to `C(h)` for all primes `p` and all `r₁' r₃' : ℕ`. -/
theorem pow_mkVec_sub_nuElt_mem_centralizer {p n : ℕ} (hp : p.Prime)
    (h : ModHeisenberg (p ^ n)) (r₁' r₃' : ℕ) :
    (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h) ∈
      centralizer ({h} : Set (ModHeisenberg (p ^ n))) := by
  have hzero_pn : (p : ZMod (p ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hnu := nuElt_le_n h
  have hkill : ∀ {u : ZMod (p ^ n)}, nuElt h ≤ zmodPartK u →
      (p : ZMod (p ^ n)) ^ (n - nuElt h) * u = 0 := fun {u} hku ↦ by
    conv_lhs => rhs; rw [zmod_factored hp u]
    rw [mul_left_comm, ← pow_add, show n - nuElt h + zmodPartK u = n + (zmodPartK u - nuElt h)
      by omega, pow_add, hzero_pn, zero_mul, mul_zero]
  rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_pow_right, paperComm_eq_mkVec]
  change ((p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n)) *
    (h.x * (r₃' : ZMod (p ^ n)) - h.y * (r₁' : ZMod (p ^ n))) = 0
  have h1 := hkill (nuElt_le_left h); have h2 := hkill (nuElt_le_right h)
  push_cast; linear_combination (r₃' : ZMod (p ^ n)) * h1 - (r₁' : ZMod (p ^ n)) * h2

private lemma pow_dvd_choose_two_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) :
    p ^ m ∣ (p ^ m).choose 2 := by
  rw [Nat.choose_two_right]; obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow
  rw [Nat.mul_div_assoc _ ⟨k, by rw [hk, Nat.add_sub_cancel]⟩]; exact dvd_mul_right _ _

/-- **Lemma `l:BetaEquiv` (all primes, modulo center)**: if `x, y ∈ C(h)` and
`{x}_h ~ₕ {y}_h` in `ℋ(p^{n - ν(h)})`, then there exist `0 ≤ r₁', r₃' < p^{ν(h)}` such that
`g := (r₁', 0, r₃')^{p^{n - ν(h)}} ∈ C(h)` and `x ~ₕ y * g`. (When `p = 2`, `g` need not lie in
`ker α`, though `mkVec (r₁' * p^{n - ν(h)}) 0 (r₃' * p^{n - ν(h)})` always lies in
`C(h) ∩ ker α`; see `betaEquiv_ker_mkVec` and `betaEquiv_odd_prime`.) -/
theorem betaEquiv_all_primes {p n : ℕ} (hp : p.Prime) {h x y : ModHeisenberg (p ^ n)}
    (hxC : x ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))))
    (hyC : y ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))))
    (heq : (alphaHom hp h ⟨x, hxC⟩).1 ~ₕ (alphaHom hp h ⟨y, hyC⟩).1) :
    ∃ r₁' r₃' : ℕ, r₁' < p ^ nuElt h ∧ r₃' < p ^ nuElt h ∧
      (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h) ∈
        centralizer ({h} : Set (ModHeisenberg (p ^ n))) ∧
      (x ~ₕ y * (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : NeZero (p ^ (n - nuElt h)) := ⟨(pow_pos hp.pos _).ne'⟩
  have hpow : p ^ n = p ^ (n - nuElt h) * p ^ nuElt h := by
    rw [← pow_add, Nat.sub_add_cancel (nuElt_le_n h)]
  have hdvd : p ^ (n - nuElt h) ∣ (x.x - y.x).val ∧ p ^ (n - nuElt h) ∣ (x.y - y.y).val := by
    rw [equivModCenter_iff_eq_xy] at heq; simp only [alphaHom_apply, nuReduceHom_apply] at heq
    have hcast : ∀ a b : ZMod (p ^ n),
        ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h))) (ZMod (p ^ (n - nuElt h))) a =
          ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h))) (ZMod (p ^ (n - nuElt h))) b →
        p ^ (n - nuElt h) ∣ (a - b).val := fun a b hab ↦ by
      have h0 : ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h)))
          (ZMod (p ^ (n - nuElt h))) (a - b) = 0 := by rw [map_sub, sub_eq_zero]; exact hab
      rwa [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h0
    exact ⟨hcast _ _ heq.1, hcast _ _ heq.2⟩
  let r₁' := (x.x - y.x).val / p ^ (n - nuElt h); let r₃' := (x.y - y.y).val / p ^ (n - nuElt h)
  refine ⟨r₁', r₃', Nat.div_lt_of_lt_mul (hpow ▸ ZMod.val_lt _),
    Nat.div_lt_of_lt_mul (hpow ▸ ZMod.val_lt _),
    pow_mkVec_sub_nuElt_mem_centralizer hp h r₁' r₃', ?_⟩
  have hx_eq : ((p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n)) * (r₁' : ZMod (p ^ n)) = x.x - y.x := by
    rw [← Nat.cast_mul, mul_comm, Nat.div_mul_cancel hdvd.1, ZMod.natCast_zmod_val]
  have hy_eq : ((p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n)) * (r₃' : ZMod (p ^ n)) = x.y - y.y := by
    rw [← Nat.cast_mul, mul_comm, Nat.div_mul_cancel hdvd.2, ZMod.natCast_zmod_val]
  rw [equivModCenter_iff_eq_xy, HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, pow_eq_mkVec]
  exact ⟨by change x.x = y.x + _ * _; rw [hx_eq]; ring,
    by change x.y = y.y + _ * _; rw [hy_eq]; ring⟩

/-- **Lemma `l:BetaEquiv` (all primes, kernel form)**: for all primes `p`, if `x, y ∈ C(h)` and
`α(x) ~ₕ α(y)`, then there exist `0 ≤ r₁', r₃' < p^{ν(h)}` such that
`g := mkVec (r₁' * p^{n - ν(h)}) 0 (r₃' * p^{n - ν(h)})` lies in `C(h) ∩ ker α` and
`x ~ₕ y * g`. -/
theorem betaEquiv_ker_mkVec {p n : ℕ} (hp : p.Prime) {h x y : ModHeisenberg (p ^ n)}
    (hxC : x ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))))
    (hyC : y ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))))
    (heq : (alphaHom hp h ⟨x, hxC⟩).1 ~ₕ (alphaHom hp h ⟨y, hyC⟩).1) :
    ∃ r₁' r₃' : ℕ, r₁' < p ^ nuElt h ∧ r₃' < p ^ nuElt h ∧
      ∃ hgC : mkVec ((r₁' * p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n)) 0
          ((r₃' * p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n)) ∈
          centralizer ({h} : Set (ModHeisenberg (p ^ n))),
        (⟨_, hgC⟩ ∈ (alphaHom hp h).ker) ∧
        (x ~ₕ y * mkVec ((r₁' * p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n)) 0
          ((r₃' * p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n))) := by
  have : NeZero (p ^ (n - nuElt h)) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨r₁', r₃', hr₁, hr₃, hgC, hxy⟩ := betaEquiv_all_primes hp hxC hyC heq
  let gpow := (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)
  let g : ModHeisenberg (p ^ n) := mkVec ((r₁' * p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n)) 0
    ((r₃' * p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n))
  have hg_eq : g ~ₕ gpow := by
    rw [equivModCenter_iff_eq_xy]; dsimp only [g, gpow]
    rw [pow_eq_mkVec]; exact ⟨by push_cast; ring, by push_cast; ring⟩
  have hgC' : g ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))) := by
    rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero] at hgC ⊢
    rwa [paperComm_eq_right_of_equivModCenter h hg_eq]
  refine ⟨r₁', r₃', hr₁, hr₃, hgC', ?_,
    equivModCenter_trans hxy (equivModCenter_mul_left y (equivModCenter_symm hg_eq))⟩
  rw [MonoidHom.mem_ker]; apply Subtype.ext; change nuReduceHom h g = 1; rw [nuReduceHom_apply]
  have hcast : ∀ m : ℕ, ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h)))
      (ZMod (p ^ (n - nuElt h))) ((m * p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n)) = 0 := fun m ↦ by
    rw [ZMod.castHom_apply, ZMod.cast_natCast (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h))),
      ZMod.natCast_eq_zero_iff]; exact dvd_mul_left _ _
  dsimp only [g]; ext <;> [exact hcast r₁'; exact hcast r₃'; simp]

/-- **Lemma `l:BetaEquiv` (odd primes)**: when `p ≠ 2`, if `x, y ∈ C(h)` and `α(x) ~ₕ α(y)`,
then there exist `0 ≤ r₁', r₃' < p^{ν(h)}` such that `g := (r₁', 0, r₃')^{p^{n - ν(h)}}`
belongs to `C(h) ∩ ker α` and `x ~ₕ y * g`. -/
theorem betaEquiv_odd_prime {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {h x y : ModHeisenberg (p ^ n)}
    (hxC : x ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))))
    (hyC : y ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))))
    (heq : (alphaHom hp h ⟨x, hxC⟩).1 ~ₕ (alphaHom hp h ⟨y, hyC⟩).1) :
    ∃ r₁' r₃' : ℕ, r₁' < p ^ nuElt h ∧ r₃' < p ^ nuElt h ∧
      ∃ hgC : (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h) ∈
          centralizer ({h} : Set (ModHeisenberg (p ^ n))),
        (⟨_, hgC⟩ ∈ (alphaHom hp h).ker) ∧
        (x ~ₕ y * (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)) := by
  have : NeZero (p ^ (n - nuElt h)) := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨r₁', r₃', hr₁, hr₃, hgC, hxy⟩ := betaEquiv_all_primes hp hxC hyC heq
  refine ⟨r₁', r₃', hr₁, hr₃, hgC, ?_, hxy⟩
  rw [MonoidHom.mem_ker]; apply Subtype.ext
  change nuReduceHom h
    ((mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)) = 1
  rw [map_pow, nuReduceHom_apply, pow_eq_mkVec]
  have hcast : ∀ m : ℕ, ZMod.castHom (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h)))
      (ZMod (p ^ (n - nuElt h))) (m : ZMod (p ^ n)) = (m : ZMod (p ^ (n - nuElt h))) := fun m ↦ by
    rw [ZMod.castHom_apply, ZMod.cast_natCast (Nat.pow_dvd_pow p (Nat.sub_le n (nuElt h)))]
  have hch : (((p ^ (n - nuElt h)).choose 2 : ℕ) : ZMod (p ^ (n - nuElt h))) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact pow_dvd_choose_two_of_ne_two hp hp2 (n - nuElt h)
  ext <;> simp [hcast, map_zero, hch]

private lemma paperComm_mul_left_z {r : ℕ} (a b c : ModHeisenberg r) :
    (paperComm a b * c).z = (paperComm a b).z + c.z := by rw [paperComm_eq_mkVec]; simp

private lemma paperComm_pow_nuRed_z {p n : ℕ} (hp : p.Prime)
    (h : ModHeisenberg (p ^ n)) (w : ℕ) : (paperComm h (nuRed h ^ w)).z = 0 := by
  rw [← mem_centralizer_singleton_iff_comm_comp2_eq_zero]
  exact (centralizer ({h} : Set (ModHeisenberg (p ^ n)))).pow_mem (nuRed_mem_centralizer hp h) w

private lemma paperComm_pow_mkVec_z {p n : ℕ} (hp : p.Prime)
    (h : ModHeisenberg (p ^ n)) (r₁' r₃' : ℕ) :
    (paperComm h ((mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h))).z =
      0 := by
  rw [← mem_centralizer_singleton_iff_comm_comp2_eq_zero]
  exact pow_mkVec_sub_nuElt_mem_centralizer hp h r₁' r₃'

private lemma paperComm_shift_term {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {u : ZMod (p ^ n)} (hu : u ≠ 0) (l : ℕ) :
    u * ((zmodPartR u : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
      (p : ZMod (p ^ n)) ^ (n - 1 - zmodPartK u)) =
      ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
  have hk_lt := zmodPartK_lt hp hu
  have hr_mul := ZMod.mul_inv_of_unit _ (isUnit_zmodPartR hp hn hu)
  conv_lhs => arg 1; rw [zmod_factored hp u]
  calc ((zmodPartR u : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ zmodPartK u) * _
      = ((zmodPartR u : ZMod (p ^ n)) * (zmodPartR u : ZMod (p ^ n))⁻¹) *
          (l : ZMod (p ^ n)) * ((p : ZMod (p ^ n)) ^ zmodPartK u *
            (p : ZMod (p ^ n)) ^ (n - 1 - zmodPartK u)) := by ring
    _ = ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
          rw [hr_mul, ← pow_add, show zmodPartK u + (n - 1 - zmodPartK u) = n - 1 by omega]
          push_cast; ring

private lemma paperComm_shift_x {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h : ModHeisenberg (p ^ n)} (hx0 : h.x ≠ 0) (l : ℕ) :
    (paperComm h (mkVec 0 0 ((zmodPartR h.x : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
      (p : ZMod (p ^ n)) ^ (n - 1 - zmodPartK h.x)))).z =
      ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
  rw [paperComm_eq_mkVec]; change h.x * _ - h.y * 0 = _
  rw [mul_zero, sub_zero]; exact paperComm_shift_term hp hn hx0 l

private lemma paperComm_shift_y {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h : ModHeisenberg (p ^ n)} (hy0 : h.y ≠ 0) (l : ℕ) :
    (paperComm h (mkVec (-(zmodPartR h.y : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
      (p : ZMod (p ^ n)) ^ (n - 1 - zmodPartK h.y)) 0 0)).z =
      ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
  rw [paperComm_eq_mkVec]; change h.x * 0 - h.y * _ = _
  rw [mul_zero, zero_sub, show -(h.y * _) = h.y *
    ((zmodPartR h.y : ZMod (p ^ n))⁻¹ * (l : ZMod (p ^ n)) *
      (p : ZMod (p ^ n)) ^ (n - 1 - zmodPartK h.y)) by ring]
  exact paperComm_shift_term hp hn hy0 l

/-- Forward characterization helper for `representation1`: every element of `C(h)` has the
normal form `nuRed h ^ w * (r₁', 0, r₃') ^ p ^ (n - ν(h))` modulo the center. -/
theorem mem_centralizer_singleton_iff_nuRed {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h z : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n))) :
    z ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))) ↔
      ∃ w r₁' r₃' : ℕ, w < p ^ (n - nuElt h) ∧ r₁' < p ^ nuElt h ∧ r₃' < p ^ nuElt h ∧
        (z ~ₕ nuRed h ^ w *
          (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)) := by
  have hnu_lt := nuElt_lt_of_not_mem_center hp hnc
  constructor
  · intro hzC
    obtain ⟨w, ⟨hw_lt, haw⟩, -⟩ := (mem_centralizer_singleton_iff_existsUnique_pow_equivModCenter
      hp (by omega : 1 ≤ n - nuElt h) (isNonDegenerate_nuReduceHom_nuRed hp hn hnc)).mp
      (alphaHom hp h ⟨z, hzC⟩).2
    have hpow_mem : nuRed h ^ w ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))) :=
      (centralizer _).pow_mem (nuRed_mem_centralizer hp h) w
    have haw' : (alphaHom hp h ⟨z, hzC⟩).1 ~ₕ (alphaHom hp h ⟨nuRed h ^ w, hpow_mem⟩).1 := by
      simpa only [alphaHom_apply, map_pow] using haw
    obtain ⟨r₁', r₃', hr₁, hr₃, _, hz_eq⟩ := betaEquiv_all_primes hp hzC hpow_mem haw'
    exact ⟨w, r₁', r₃', hw_lt, hr₁, hr₃, hz_eq⟩
  · rintro ⟨w, r₁', r₃', _, _, _, hz_eq⟩
    have hprod := mul_mem ((centralizer _).pow_mem (nuRed_mem_centralizer hp h) w)
      (pow_mkVec_sub_nuElt_mem_centralizer hp h r₁' r₃')
    rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero] at hprod ⊢
    rwa [paperComm_eq_right_of_equivModCenter h hz_eq]

private lemma equivModCenter_mul_mid {r : ℕ} (a b s : ModHeisenberg r) :
    (a * b) * s ~ₕ (a * s) * b := by
  rw [equivModCenter_iff_eq_xy]; simp only [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y]
  exact ⟨by ring, by ring⟩

/-- **Lemma `representation1` (part 1, `r₁ ≠ 0`)**: characterization of `z ∈ P(h)` when
`h.x ≠ 0`. -/
theorem mem_pseudocentralizer_singleton_iff_x {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h z : ModHeisenberg (p ^ n)} (hx0 : h.x ≠ 0) :
    z ∈ Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set (ModHeisenberg (p ^ n))) ↔
      ∃ w₁ l₁ r₁₁' r₁₃' : ℕ, w₁ < p ^ (n - nuElt h) ∧ l₁ < p ∧
        r₁₁' < p ^ nuElt h ∧ r₁₃' < p ^ nuElt h ∧
        (z ~ₕ nuRed h ^ w₁ *
          mkVec 0 0 ((zmodPartR h.x : ZMod (p ^ n))⁻¹ * (l₁ : ZMod (p ^ n)) *
            (p : ZMod (p ^ n)) ^ (n - 1 - zmodPartK h.x)) *
          (mkVec (r₁₁' : ZMod (p ^ n)) 0 (r₁₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)) := by
  have hnc : h ∉ center (ModHeisenberg (p ^ n)) := fun hc ↦ hx0 (mem_center_iff.mp hc).1
  constructor
  · intro hzP
    obtain ⟨l₁, hl₁_lt, hl₁_eq⟩ := (mem_pseudocentralizer_singleton_heisenberg_iff hp h z).mp hzP
    obtain ⟨a, haC, haz⟩ := exists_centralizer_add_of_mem_pLayer_x hp hn hx0 hl₁_eq
    obtain ⟨w₁, r₁₁', r₁₃', hw₁, hr₁₁, hr₁₃, ha_eq⟩ :=
      (mem_centralizer_singleton_iff_nuRed hp hn hnc).mp haC
    refine ⟨w₁, l₁, r₁₁', r₁₃', hw₁, hl₁_lt, hr₁₁, hr₁₃, ?_⟩
    let s : ModHeisenberg (p ^ n) := mkVec 0 0
      ((zmodPartR h.x : ZMod (p ^ n))⁻¹ * (l₁ : ZMod (p ^ n)) *
        (p : ZMod (p ^ n)) ^ (n - 1 - zmodPartK h.x))
    have hzs : z ~ₕ a * s := by
      rw [equivModCenter_iff_eq_xy, haz]
      simp [s, HeisenbergGroup.mul_x, HeisenbergGroup.mul_y,
        show n - zmodPartK h.x - 1 = n - 1 - zmodPartK h.x by omega]
    exact equivModCenter_trans hzs (equivModCenter_trans (equivModCenter_mul_right ha_eq s)
      (equivModCenter_mul_mid _ _ s))
  · rintro ⟨w₁, l₁, r₁₁', r₁₃', _, hl₁_lt, _, _, hz_eq⟩
    rw [mem_pseudocentralizer_singleton_heisenberg_iff hp]; refine ⟨l₁, hl₁_lt, ?_⟩
    rw [paperComm_eq_right_of_equivModCenter h hz_eq, paperComm_mul_right, paperComm_mul_right,
      paperComm_mul_left_z, paperComm_mul_left_z, paperComm_pow_nuRed_z hp h w₁,
      paperComm_pow_mkVec_z hp h r₁₁' r₁₃', paperComm_shift_x hp hn hx0 l₁]; ring

/-- **Lemma `representation1` (part 2, `r₃ ≠ 0`)**: characterization of `z ∈ P(h)` when
`h.y ≠ 0`. -/
theorem mem_pseudocentralizer_singleton_iff_y {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h z : ModHeisenberg (p ^ n)} (hy0 : h.y ≠ 0) :
    z ∈ Subgroup.pseudocentralizer (heisenbergProj p n) ({h} : Set (ModHeisenberg (p ^ n))) ↔
      ∃ w₂ l₂ r₂₁' r₂₃' : ℕ, w₂ < p ^ (n - nuElt h) ∧ l₂ < p ∧
        r₂₁' < p ^ nuElt h ∧ r₂₃' < p ^ nuElt h ∧
        (z ~ₕ nuRed h ^ w₂ *
          mkVec (-(zmodPartR h.y : ZMod (p ^ n))⁻¹ * (l₂ : ZMod (p ^ n)) *
            (p : ZMod (p ^ n)) ^ (n - 1 - zmodPartK h.y)) 0 0 *
          (mkVec (r₂₁' : ZMod (p ^ n)) 0 (r₂₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)) := by
  have hnc : h ∉ center (ModHeisenberg (p ^ n)) := fun hc ↦ hy0 (mem_center_iff.mp hc).2
  constructor
  · intro hzP
    obtain ⟨l₂, hl₂_lt, hl₂_eq⟩ := (mem_pseudocentralizer_singleton_heisenberg_iff hp h z).mp hzP
    obtain ⟨a, haC, haz⟩ := exists_centralizer_sub_of_mem_pLayer_y hp hn hy0 hl₂_eq
    obtain ⟨w₂, r₂₁', r₂₃', hw₂, hr₂₁, hr₂₃, ha_eq⟩ :=
      (mem_centralizer_singleton_iff_nuRed hp hn hnc).mp haC
    refine ⟨w₂, l₂, r₂₁', r₂₃', hw₂, hl₂_lt, hr₂₁, hr₂₃, ?_⟩
    let s : ModHeisenberg (p ^ n) := mkVec
      (-(zmodPartR h.y : ZMod (p ^ n))⁻¹ * (l₂ : ZMod (p ^ n)) *
        (p : ZMod (p ^ n)) ^ (n - 1 - zmodPartK h.y)) 0 0
    have hzs : z ~ₕ a * s := by
      rw [equivModCenter_iff_eq_xy, haz]
      simp [s, HeisenbergGroup.mul_x, HeisenbergGroup.mul_y,
        show n - zmodPartK h.y - 1 = n - 1 - zmodPartK h.y by omega]; ring
    exact equivModCenter_trans hzs (equivModCenter_trans (equivModCenter_mul_right ha_eq s)
      (equivModCenter_mul_mid _ _ s))
  · rintro ⟨w₂, l₂, r₂₁', r₂₃', _, hl₂_lt, _, _, hz_eq⟩
    rw [mem_pseudocentralizer_singleton_heisenberg_iff hp]; refine ⟨l₂, hl₂_lt, ?_⟩
    rw [paperComm_eq_right_of_equivModCenter h hz_eq, paperComm_mul_right, paperComm_mul_right,
      paperComm_mul_left_z, paperComm_mul_left_z, paperComm_pow_nuRed_z hp h w₂,
      paperComm_pow_mkVec_z hp h r₂₁' r₂₃', paperComm_shift_y hp hn hy0 l₂]; ring

private lemma cast_mul_pow_pred_eq_zero_iff {p n l : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hl : l < p) : ((l * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 ↔ l = 0 := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  rw [ZMod.natCast_eq_zero_iff,
    show p ^ n = p * p ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn],
    Nat.mul_dvd_mul_iff_right (pow_pos hp.pos _)]
  exact ⟨fun hdvd ↦ Nat.eq_zero_of_dvd_of_lt hdvd hl, fun h0 ↦ by simp [h0]⟩

/-- **Remark `r:Centralizer` (part 1, `r₁ ≠ 0`)**: in the normal form of `representation1`,
`z ∈ C(h)` iff `l₁ = 0`. -/
theorem mem_centralizer_iff_layer_eq_zero_x {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h z : ModHeisenberg (p ^ n)} (hx0 : h.x ≠ 0)
    {w₁ l₁ r₁₁' r₁₃' : ℕ} (hl₁ : l₁ < p)
    (hz : z ~ₕ nuRed h ^ w₁ *
      mkVec 0 0 ((zmodPartR h.x : ZMod (p ^ n))⁻¹ * (l₁ : ZMod (p ^ n)) *
        (p : ZMod (p ^ n)) ^ (n - 1 - zmodPartK h.x)) *
      (mkVec (r₁₁' : ZMod (p ^ n)) 0 (r₁₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)) :
    z ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))) ↔ l₁ = 0 := by
  rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero,
    paperComm_eq_right_of_equivModCenter h hz, paperComm_mul_right, paperComm_mul_right,
    paperComm_mul_left_z, paperComm_mul_left_z, paperComm_pow_nuRed_z hp h w₁,
    paperComm_pow_mkVec_z hp h r₁₁' r₁₃', paperComm_shift_x hp hn hx0 l₁, zero_add, add_zero]
  exact cast_mul_pow_pred_eq_zero_iff hp hn hl₁

/-- **Remark `r:Centralizer` (part 2, `r₃ ≠ 0`)**: in the normal form of `representation1`,
`z ∈ C(h)` iff `l₂ = 0`. -/
theorem mem_centralizer_iff_layer_eq_zero_y {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h z : ModHeisenberg (p ^ n)} (hy0 : h.y ≠ 0)
    {w₂ l₂ r₂₁' r₂₃' : ℕ} (hl₂ : l₂ < p)
    (hz : z ~ₕ nuRed h ^ w₂ *
      mkVec (-(zmodPartR h.y : ZMod (p ^ n))⁻¹ * (l₂ : ZMod (p ^ n)) *
        (p : ZMod (p ^ n)) ^ (n - 1 - zmodPartK h.y)) 0 0 *
      (mkVec (r₂₁' : ZMod (p ^ n)) 0 (r₂₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)) :
    z ∈ centralizer ({h} : Set (ModHeisenberg (p ^ n))) ↔ l₂ = 0 := by
  rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero,
    paperComm_eq_right_of_equivModCenter h hz, paperComm_mul_right, paperComm_mul_right,
    paperComm_mul_left_z, paperComm_mul_left_z, paperComm_pow_nuRed_z hp h w₂,
    paperComm_pow_mkVec_z hp h r₂₁' r₂₃', paperComm_shift_y hp hn hy0 l₂, zero_add, add_zero]
  exact cast_mul_pow_pred_eq_zero_iff hp hn hl₂

end BetaEquivAndRepresentation

section SpecialAndSupercommuting

/-- Generating set `S` is **special at `h₁`** when `closure S = H`, `h₁ ∈ S†`, `ν(h₁) = ν(S†)`,
and no `h₂ ∈ S† - {h₁}` satisfies `h₂ ~ₕ h₁ ^ w`. -/
def IsSpecialGenSetAt {p n : ℕ} (H : Subgroup (ModHeisenberg (p ^ n)))
    (S : Set (ModHeisenberg (p ^ n))) (h₁ : ModHeisenberg (p ^ n)) : Prop :=
  Subgroup.closure S = H ∧ h₁ ∈ nonCentral S ∧ nuElt h₁ = nuSet (nonCentral S) ∧
    ∀ h₂ ∈ nonCentral S, h₂ ≠ h₁ → ∀ w : ℕ, ¬ (h₂ ~ₕ h₁ ^ w)

/-- **Definition (`special generating set`)**: `closure S = H` and either `S† = ∅` or `S` is
special at some `h₁ ∈ S†`. -/
def IsSpecialGenSet {p n : ℕ} (H : Subgroup (ModHeisenberg (p ^ n)))
    (S : Set (ModHeisenberg (p ^ n))) : Prop :=
  Subgroup.closure S = H ∧ (nonCentral S = ∅ ∨ ∃ h₁ ∈ nonCentral S,
    nuElt h₁ = nuSet (nonCentral S) ∧ ∀ h₂ ∈ nonCentral S, h₂ ≠ h₁ → ∀ w : ℕ, ¬ (h₂ ~ₕ h₁ ^ w))

theorem IsSpecialGenSetAt.isSpecialGenSet {p n : ℕ} {H : Subgroup (ModHeisenberg (p ^ n))}
    {S : Set (ModHeisenberg (p ^ n))} {h₁ : ModHeisenberg (p ^ n)}
    (h : IsSpecialGenSetAt H S h₁) : IsSpecialGenSet H S :=
  ⟨h.1, Or.inr ⟨h₁, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Every subgroup `H ≤ ℋ(p^n)` (`p` prime) admits a special generating set. -/
theorem exists_specialGenSet {p n : ℕ} (hp : p.Prime)
    (H : Subgroup (ModHeisenberg (p ^ n))) :
    ∃ S : Set (ModHeisenberg (p ^ n)), IsSpecialGenSet H S := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  let P : ℕ → Prop := fun k ↦ ∃ S : Set (ModHeisenberg (p ^ n)),
    Subgroup.closure S = H ∧ (nonCentral S).ncard = k
  have hex : ∃ k, P k := ⟨(nonCentral (H : Set (ModHeisenberg (p ^ n)))).ncard,
    (H : Set (ModHeisenberg (p ^ n))), Subgroup.closure_eq H, rfl⟩
  obtain ⟨S, hS_gen, hS_card⟩ := Nat.find_spec hex
  refine ⟨S, hS_gen, ?_⟩
  by_cases hne : (nonCentral S).Nonempty
  · right; obtain ⟨h₁, hh₁, hnu₁⟩ := exists_mem_nuElt_eq_nuSet hne
    refine ⟨h₁, hh₁, hnu₁, fun h₂ hh₂ h21 w heq ↦ ?_⟩
    let c := h₂ * (h₁ ^ w)⁻¹; let S₁ := (S \ {h₂}) ∪ {c}
    have hS₁_gen : Subgroup.closure S₁ = H := by
      refine le_antisymm ?_ ?_
      · rw [Subgroup.closure_le]; rintro x (⟨hxS, _⟩ | rfl)
        · exact hS_gen ▸ Subgroup.subset_closure hxS
        · exact H.mul_mem (hS_gen ▸ Subgroup.subset_closure hh₂.1)
            (H.inv_mem (H.pow_mem (hS_gen ▸ Subgroup.subset_closure hh₁.1) w))
      · rw [← hS_gen, Subgroup.closure_le]; intro x hxS
        by_cases hx2 : x = h₂
        · rw [hx2, show h₂ = c * h₁ ^ w by simp [c]]
          exact (Subgroup.closure S₁).mul_mem (Subgroup.subset_closure (Or.inr rfl))
            ((Subgroup.closure S₁).pow_mem
              (Subgroup.subset_closure (Or.inl ⟨hh₁.1, h21.symm⟩)) w)
        · exact Subgroup.subset_closure (Or.inl ⟨hxS, hx2⟩)
    have hnc₁ : nonCentral S₁ = nonCentral S \ {h₂} := by
      ext x; simp only [mem_nonCentral_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff, S₁]
      exact ⟨fun ⟨hx, hncx⟩ ↦ hx.elim (fun ⟨hxS, hx2⟩ ↦ ⟨⟨hxS, hncx⟩, hx2⟩)
          (fun hxc ↦ absurd (hxc ▸ heq) hncx),
        fun ⟨⟨hxS, hncx⟩, hx2⟩ ↦ ⟨Or.inl ⟨hxS, hx2⟩, hncx⟩⟩
    exact absurd ⟨S₁, hS₁_gen, rfl⟩ (Nat.find_min hex (hS_card ▸ hnc₁ ▸
      Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr hh₂) (Set.toFinite _)))
  · left; exact Set.not_nonempty_iff_eq_empty.mp hne

/-- **Definition `d:Supercommuting`**: `h₂` is supercommuting with `h₁` if
`h₂ ~ₕ (r₁', 0, r₃')^{p^{n - ν(h₁)}}` for some `0 ≤ r₁', r₃' < p^{ν(h₁)}` with `r₁' + r₃' > 0`. -/
def IsSupercommuting {p n : ℕ} (h₁ h₂ : ModHeisenberg (p ^ n)) : Prop :=
  ∃ r₁' r₃' : ℕ, r₁' < p ^ nuElt h₁ ∧ r₃' < p ^ nuElt h₁ ∧ 0 < r₁' + r₃' ∧
    (h₂ ~ₕ (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h₁))

private lemma zmod_mul_pow_sub_eq_mul {p n k a b : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (ha : a < p ^ k) (hb : b < p ^ k)
    (hab : ((p ^ (n - k) : ℕ) : ZMod (p ^ n)) * (a : ZMod (p ^ n)) =
      ((p ^ (n - k) : ℕ) : ZMod (p ^ n)) * (b : ZMod (p ^ n))) : a = b := by
  have hpow : p ^ (n - k) * p ^ k = p ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
  have hval := congrArg ZMod.val hab
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ha (pow_pos hp.pos _)) hpow.le),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb (pow_pos hp.pos _)) hpow.le)]
    at hval
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hval

theorem isSupercommuting_unique_params {p n : ℕ} (hp : p.Prime)
    {h₁ h₂ : ModHeisenberg (p ^ n)} {r₁' r₃' s₁' s₃' : ℕ}
    (hr₁ : r₁' < p ^ nuElt h₁) (hr₃ : r₃' < p ^ nuElt h₁)
    (hs₁ : s₁' < p ^ nuElt h₁) (hs₃ : s₃' < p ^ nuElt h₁)
    (hr : h₂ ~ₕ (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h₁))
    (hs : h₂ ~ₕ (mkVec (s₁' : ZMod (p ^ n)) 0 (s₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h₁)) :
    r₁' = s₁' ∧ r₃' = s₃' := by
  have heq := equivModCenter_trans (equivModCenter_symm hr) hs
  rw [equivModCenter_iff_eq_xy, pow_eq_mkVec, pow_eq_mkVec] at heq
  exact ⟨zmod_mul_pow_sub_eq_mul hp (nuElt_le_n h₁) hr₁ hs₁ heq.1,
    zmod_mul_pow_sub_eq_mul hp (nuElt_le_n h₁) hr₃ hs₃ heq.2⟩

/-- **Remark `r:Supercommuting`**: if `h₁ ∉ Z(ℋ(p^n))` and `h₂` is supercommuting with `h₁`,
then `h₂ ∉ Z(ℋ(p^n))` and `h₁` commutes with `h₂`. -/
theorem not_mem_center_and_commute_of_isSupercommuting {p n : ℕ} (hp : p.Prime)
    {h₁ h₂ : ModHeisenberg (p ^ n)} (hnc : h₁ ∉ center (ModHeisenberg (p ^ n)))
    (hsup : IsSupercommuting h₁ h₂) : h₂ ∉ center (ModHeisenberg (p ^ n)) ∧ Commute h₁ h₂ := by
  obtain ⟨r₁', r₃', hr₁, hr₃, hpos, heq⟩ := hsup
  have hnu := (nuElt_lt_of_not_mem_center hp hnc).le
  refine ⟨fun hc ↦ ?_, ?_⟩
  · rw [mem_center_iff] at hc; rw [equivModCenter_iff_eq_xy, pow_eq_mkVec] at heq
    by_cases h1 : 0 < r₁'
    · have := zmod_mul_pow_sub_eq_mul hp hnu hr₁ (pow_pos hp.pos _)
        (by simpa [hc.1] using heq.1.symm); omega
    · have := zmod_mul_pow_sub_eq_mul hp hnu hr₃ (pow_pos hp.pos _)
        (by simpa [hc.2] using heq.2.symm); omega
  · have hgC := pow_mkVec_sub_nuElt_mem_centralizer hp h₁ r₁' r₃'
    rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero,
      ← paperComm_eq_right_of_equivModCenter h₁ heq,
      ← mem_centralizer_singleton_iff_comm_comp2_eq_zero] at hgC
    exact Subgroup.mem_centralizer_iff.mp hgC h₁ rfl

/-- **Lemma `propCommute`** (generalized): if `h ∈ ℋ(p^n)` (`n ≥ 1`) is non-degenerate, then
no element `h₂ ∈ ℋ(p^n)` is supercommuting with `h`. In particular, this applies when `h` is
a minimal-`ν` element of `S†` for a special generating set `S`. -/
theorem not_isSupercommuting_of_isNonDegenerate {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h : ModHeisenberg (p ^ n)} (hnd : IsNonDegenerate h) (h₂ : ModHeisenberg (p ^ n)) :
    ¬ IsSupercommuting h h₂ := by
  rintro ⟨r₁', r₃', hr₁, hr₃, hpos, _⟩
  rw [nuElt_eq_zero_of_isNonDegenerate hp hn hnd, pow_zero] at hr₁ hr₃; omega

private lemma pow_dvd_val_mul_zmod {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (v u : ZMod (p ^ n)) (hu : p ^ k ∣ u.val) : p ^ k ∣ (v * u).val := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  rw [ZMod.val_mul]; exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p hkn)).mpr (dvd_mul_of_dvd_right hu _)

private lemma pow_dvd_val_sub_zmod {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (a b : ZMod (p ^ n)) (ha : p ^ k ∣ a.val) (hb : p ^ k ∣ b.val) : p ^ k ∣ (a - b).val := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hsum : (b.val + (a - b).val) % p ^ n = a.val := by rw [← ZMod.val_add, add_sub_cancel]
  exact (Nat.dvd_add_right hb).mp ((Nat.dvd_mod_iff (Nat.pow_dvd_pow p hkn)).mp (hsum ▸ ha))

private lemma pow_dvd_of_eq_mul_unit {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    {u x a : ZMod (p ^ n)} (hu : IsUnit u) (hx : p ^ k ∣ x.val) (hxa : x = a * u) :
    p ^ k ∣ a.val := by
  obtain ⟨uu, rfl⟩ := hu
  have hmul := pow_dvd_val_mul_zmod hp hkn (uu⁻¹ : (ZMod (p ^ n))ˣ) x hx
  have ha : ((uu⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * x = a := by
    rw [hxa, mul_comm a (uu : ZMod (p ^ n)), ← mul_assoc]
    have h1 : ((uu⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (uu : ZMod (p ^ n)) = 1 := uu.inv_mul
    rw [h1, one_mul]
  rwa [ha] at hmul

private lemma nuRed_unit_and_dvd {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h h₁ : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n)))
    (hle_nu₁ : nuElt h ≤ nuElt h₁) :
    (IsUnit (nuRed h).x ∧ (nuRed h).x = (zmodPartR h.x : ZMod (p ^ n)) ∧ p ^ nuElt h ∣ h₁.x.val) ∨
      (IsUnit (nuRed h).y ∧ (nuRed h).y = (zmodPartR h.y : ZMod (p ^ n)) ∧
        p ^ nuElt h ∣ h₁.y.val) := by
  have hnot := mem_center_iff.not.mp hnc |> not_and_or.mp
  by_cases hle : zmodPartK h.x ≤ zmodPartK h.y
  · have hx0 : h.x ≠ 0 := hnot.elim id fun hy hx0 ↦
      absurd ((zmodPartK_eq_n_iff hp).mpr hx0) (lt_of_le_of_lt hle (zmodPartK_lt hp hy)).ne
    have hrx : (nuRed h).x = (zmodPartR h.x : ZMod (p ^ n)) := by
      rw [nuRed_def, nuElt_def, min_eq_left hle, Nat.sub_self, pow_zero, mul_one]
    exact Or.inl ⟨hrx ▸ isUnit_zmodPartR hp hn hx0, hrx,
      pow_dvd_val_of_zmodPartK_ge hp (hle_nu₁.trans (nuElt_le_left h₁))⟩
  · have hlt : zmodPartK h.y < zmodPartK h.x := lt_of_not_ge hle
    have hy0 : h.y ≠ 0 := fun hy0 ↦ by
      have := zmodPartK_le hp h.x; have := (zmodPartK_eq_n_iff hp).mpr hy0; omega
    have hry : (nuRed h).y = (zmodPartR h.y : ZMod (p ^ n)) := by
      rw [nuRed_def, nuElt_def, min_eq_right hlt.le, Nat.sub_self, pow_zero, mul_one]
    exact Or.inr ⟨hry ▸ isUnit_zmodPartR hp hn hy0, hry,
      pow_dvd_val_of_zmodPartK_ge hp (hle_nu₁.trans (nuElt_le_right h₁))⟩

private lemma pow_nuElt_dvd_of_coord {p n k w₁ r' : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (u x₁ : ZMod (p ^ n)) (hu : IsUnit u) (hx₁ : p ^ k ∣ x₁.val) (hw₁ : w₁ < p ^ (n - k))
    (heq : x₁ = (w₁ : ZMod (p ^ n)) * u + ((r' * p ^ (n - k) : ℕ) : ZMod (p ^ n))) :
    p ^ k ∣ w₁ := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  let m := min k (n - k); have hmn : m ≤ n := (min_le_left _ _).trans hkn
  have hr'_m : p ^ m ∣ ((r' * p ^ (n - k) : ℕ) : ZMod (p ^ n)).val := by
    rw [ZMod.val_natCast]; exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p hmn)).mpr
      (dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (min_le_right _ _)) r')
  have hw_m := pow_dvd_of_eq_mul_unit hp hmn hu (pow_dvd_val_sub_zmod hp hmn _ _
    ((Nat.pow_dvd_pow p (min_le_left _ _)).trans hx₁) hr'_m) (eq_sub_of_add_eq heq.symm).symm
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hw₁ (Nat.pow_le_pow_right hp.pos
    (Nat.sub_le n k)))] at hw_m
  rcases le_total k (n - k) with hle | hle
  · simpa [m, min_eq_left hle] using hw_m
  · exact (Nat.eq_zero_of_dvd_of_lt (by simpa [m, min_eq_right hle] using hw_m) hw₁).symm ▸
      dvd_zero _

private lemma nuElt_dvd_of_nuRed_pow_coord {p n w₁ r₁' r₃' : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {h h₁ : ModHeisenberg (p ^ n)} (hnc : h ∉ center (ModHeisenberg (p ^ n)))
    (hle_nu₁ : nuElt h ≤ nuElt h₁) (hw₁ : w₁ < p ^ (n - nuElt h))
    (heq : h₁ ~ₕ nuRed h ^ w₁ *
      (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)) :
    p ^ nuElt h ∣ w₁ := by
  have hnu_lt := nuElt_lt_of_not_mem_center hp hnc
  have heq_xy := equivModCenter_iff_eq_xy.mp heq
  rw [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, pow_eq_mkVec, pow_eq_mkVec] at heq_xy
  rcases nuRed_unit_and_dvd hp hn hnc hle_nu₁ with ⟨hux, _, hkx⟩ | ⟨huy, _, hky⟩
  · exact pow_nuElt_dvd_of_coord hp hnu_lt.le _ _ hux hkx hw₁
      (by simpa [Nat.cast_mul, mul_comm] using heq_xy.1)
  · exact pow_nuElt_dvd_of_coord hp hnu_lt.le _ _ huy hky hw₁
      (by simpa [Nat.cast_mul, mul_comm] using heq_xy.2)

private lemma two_mul_le_add_factorization {p n k r' : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (hr' : r' ≠ 0) (hdvd : p ^ k ∣ r' * p ^ (n - k)) : 2 * k ≤ n + r'.factorization p := by
  have hdvd' : p ^ k ∣ p ^ (n - k + r'.factorization p) * (r' / p ^ r'.factorization p) := by
    have heq : r' * p ^ (n - k) =
        p ^ (n - k + r'.factorization p) * (r' / p ^ r'.factorization p) := by
      (conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self r' p]); rw [pow_add]; ring
    rwa [← heq]
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hr')).pow_left _).dvd_of_dvd_mul_right
      hdvd')
  omega

/-- **Lemma `super` (1)** (repaired with the intended condition that `h` is the special
generator of `S`, `hspec`): if `h₁ ∈ S† - {h}` commutes with `h`, then
`h₁ ~ₕ h ^ w * (r₁', 0, r₃') ^ p ^ (n - ν(h))` with `0 < r₁' + r₃'`, `r₁', r₃' < p ^ ν(h)`
(hence `< p ^ ν(h₁)`), and `2 ν(h) ≤ n + s_i` whenever `r_i' ≠ 0`. -/
theorem super_one {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {S : Set (ModHeisenberg (p ^ n))} {h h₁ : ModHeisenberg (p ^ n)}
    (hh : h ∈ nonCentral S) (hnu : nuElt h = nuSet (nonCentral S))
    (hspec : ∀ h₂ ∈ nonCentral S, h₂ ≠ h → ∀ u : ℕ, ¬ (h₂ ~ₕ h ^ u))
    (hh₁ : h₁ ∈ nonCentral S) (hne : h₁ ≠ h) (hcomm : Commute h₁ h) :
    ∃ w r₁' r₃' : ℕ, r₁' < p ^ nuElt h ∧ r₃' < p ^ nuElt h ∧
      r₁' < p ^ nuElt h₁ ∧ r₃' < p ^ nuElt h₁ ∧ 0 < r₁' + r₃' ∧
      (h₁ ~ₕ h ^ w *
        (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)) ∧
      (r₁' ≠ 0 → 2 * nuElt h ≤ n + r₁'.factorization p) ∧
      (r₃' ≠ 0 → 2 * nuElt h ≤ n + r₃'.factorization p) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hnu_lt := nuElt_lt_of_not_mem_center hp hh.2
  have hle_nu₁ : nuElt h ≤ nuElt h₁ := hnu ▸ nuSet_le_nuElt hh₁
  have hpow_le := Nat.pow_le_pow_right hp.pos hle_nu₁
  obtain ⟨w₁, r₁', r₃', hw₁, hr₁, hr₃, heq⟩ :=
    (mem_centralizer_singleton_iff_nuRed hp hn (z := h₁) hh.2).mp
      (Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
        rw [Set.mem_singleton_iff.mp hm]; exact hcomm.symm)
  obtain ⟨w, rfl⟩ := nuElt_dvd_of_nuRed_pow_coord hp hn hh.2 hle_nu₁ hw₁ heq
  have hred_pow : nuRed h ^ (p ^ nuElt h * w) ~ₕ h ^ w := by
    rw [pow_mul]; exact equivModCenter_pow (nuRed_pow_nuElt_equivModCenter hp h) w
  have heq' := equivModCenter_trans heq (equivModCenter_mul_right hred_pow _)
  have hpos : 0 < r₁' + r₃' := by
    by_contra h0; have hr0 : r₁' = 0 ∧ r₃' = 0 := by omega
    have hmk1 : mkVec (0 : ZMod (p ^ n)) 0 0 = 1 := by ext <;> rfl
    rw [hr0.1, hr0.2, Nat.cast_zero, hmk1, one_pow, mul_one] at heq'; exact hspec h₁ hh₁ hne w heq'
  have hpow_pn : p ^ (n - nuElt h) * p ^ nuElt h = p ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hnu_lt.le]
  have heq_xy := equivModCenter_iff_eq_xy.mp heq
  rw [HeisenbergGroup.mul_x, HeisenbergGroup.mul_y, pow_eq_mkVec, pow_eq_mkVec] at heq_xy
  have hcoord : ∀ {r' : ℕ} (hr' : r' < p ^ nuElt h) (u x₁ : ZMod (p ^ n)), p ^ nuElt h ∣ x₁.val →
      x₁ = ((p ^ nuElt h * w : ℕ) : ZMod (p ^ n)) * u +
        ((r' * p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n)) →
      p ^ nuElt h ∣ r' * p ^ (n - nuElt h) := fun {r'} hr' u x₁ hx₁ hxeq ↦ by
    have hlt_pn := lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hr' (pow_pos hp.pos _))
      (by rw [mul_comm, hpow_pn])
    have hsub : ((r' * p ^ (n - nuElt h) : ℕ) : ZMod (p ^ n)) =
        x₁ - u * ((p ^ nuElt h * w : ℕ) : ZMod (p ^ n)) := by linear_combination -hxeq
    have hw_val : p ^ nuElt h ∣ ((p ^ nuElt h * w : ℕ) : ZMod (p ^ n)).val := by
      rw [ZMod.val_natCast]; exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p hnu_lt.le)).mpr
        (dvd_mul_right _ _)
    have h3 := pow_dvd_val_sub_zmod hp hnu_lt.le _ _ hx₁
      (pow_dvd_val_mul_zmod hp hnu_lt.le u _ hw_val)
    rwa [← hsub, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_pn] at h3
  have hdvd_r₁ := hcoord hr₁ (nuRed h).x h₁.x
    (pow_dvd_val_of_zmodPartK_ge hp (hle_nu₁.trans (nuElt_le_left h₁)))
    (by simpa [Nat.cast_mul, mul_comm] using heq_xy.1)
  have hdvd_r₃ := hcoord hr₃ (nuRed h).y h₁.y
    (pow_dvd_val_of_zmodPartK_ge hp (hle_nu₁.trans (nuElt_le_right h₁)))
    (by simpa [Nat.cast_mul, mul_comm] using heq_xy.2)
  exact ⟨w, r₁', r₃', hr₁, hr₃, lt_of_lt_of_le hr₁ hpow_le, lt_of_lt_of_le hr₃ hpow_le, hpos, heq',
    fun hr10 ↦ two_mul_le_add_factorization hp hnu_lt.le hr10 hdvd_r₁,
    fun hr30 ↦ two_mul_le_add_factorization hp hnu_lt.le hr30 hdvd_r₃⟩

private lemma nuElt_le_zmodPartK_mul_pow {p n k r' : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    (hr' : r' < p ^ k) (hs : r' ≠ 0 → 2 * k ≤ n + r'.factorization p) :
    k ≤ zmodPartK ((r' * p ^ (n - k) : ℕ) : ZMod (p ^ n)) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hlt : r' * p ^ (n - k) < p ^ n := lt_of_lt_of_eq
    (Nat.mul_lt_mul_of_pos_right hr' (pow_pos hp.pos _))
    (by rw [mul_comm, ← pow_add, Nat.sub_add_cancel hkn])
  by_cases hr0 : r' = 0
  · rw [hr0, zero_mul, Nat.cast_zero, (zmodPartK_eq_n_iff hp).mpr rfl]; exact hkn
  · have hnz : ((r' * p ^ (n - k) : ℕ) : ZMod (p ^ n)) ≠ 0 := by
      intro h0; have := congrArg ZMod.val h0
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at this
      have := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (pow_pos hp.pos (n - k)); omega
    rw [zmodPartK_of_ne_zero hnz, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
      Nat.factorization_mul hr0 (pow_pos hp.pos _).ne', Finsupp.add_apply,
      hp.factorization_pow, Finsupp.single_eq_same]; have := hs hr0; omega

/-- **Lemma `super` (2)**: for any special generating set `S` of `H` with `S† ≠ ∅` and any
`h ∈ S†` with `ν(h) = ν(S†)`, there exists a special generating set `T` for `H` (special at `h`)
with `h ∈ T†`, `ν(h) = ν(T†)`, and all elements of `T† - {h}` commuting with `h` being
supercommuting with `h`. -/
theorem super_two {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) {h : ModHeisenberg (p ^ n)} (hh : h ∈ nonCentral S)
    (hnu : nuElt h = nuSet (nonCentral S)) :
    ∃ T : Set (ModHeisenberg (p ^ n)), IsSpecialGenSet H T ∧
      h ∈ nonCentral T ∧ nuElt h = nuSet (nonCentral T) ∧
      (∀ h₂ ∈ nonCentral T, h₂ ≠ h → ∀ u : ℕ, ¬ (h₂ ~ₕ h ^ u)) ∧
      (∀ h₁ ∈ nonCentral T, h₁ ≠ h → Commute h₁ h → IsSupercommuting h h₁) := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hnu_lt := nuElt_lt_of_not_mem_center hp hh.2
  let S' : Set (ModHeisenberg (p ^ n)) :=
    {x ∈ S | x ∈ center (ModHeisenberg (p ^ n)) ∨ x = h ∨ ∀ w : ℕ, ¬ (x ~ₕ h ^ w)} ∪
      {c | ∃ x ∈ nonCentral S, x ≠ h ∧ ∃ w : ℕ, (x ~ₕ h ^ w) ∧ c = x * (h ^ w)⁻¹}
  have hS'_at : IsSpecialGenSetAt H S' h := by
    have hS'_gen : Subgroup.closure S' = H := le_antisymm
      ((Subgroup.closure_le _).mpr fun y hy ↦ hy.elim
        (fun ⟨hyS, _⟩ ↦ hS.1 ▸ Subgroup.subset_closure hyS)
        fun ⟨_, hxnc, _, w, _, heqy⟩ ↦ heqy ▸ H.mul_mem (hS.1 ▸ Subgroup.subset_closure hxnc.1)
          (H.inv_mem (H.pow_mem (hS.1 ▸ Subgroup.subset_closure hh.1) w)))
      (by rw [← hS.1, Subgroup.closure_le]; intro x hxS
          by_cases hc : x ∈ center (ModHeisenberg (p ^ n)) ∨ x = h ∨ ∀ w : ℕ, ¬ (x ~ₕ h ^ w)
          · exact Subgroup.subset_closure (Or.inl ⟨hxS, hc⟩)
          · push Not at hc; rcases hc with ⟨hncx, hne, ⟨w, hw⟩⟩
            rw [show x = (x * (h ^ w)⁻¹) * h ^ w by group]
            exact (Subgroup.closure S').mul_mem
              (Subgroup.subset_closure (Or.inr ⟨x, ⟨hxS, hncx⟩, hne, w, hw, rfl⟩))
              ((Subgroup.closure S').pow_mem
                (Subgroup.subset_closure (Or.inl ⟨hh.1, Or.inr (Or.inl rfl)⟩)) w))
    have hnc_sub : nonCentral S' ⊆ nonCentral S := fun x ↦ by
      rintro ⟨(⟨hxS, _⟩ | ⟨y, _, _, w, hyeq, rfl⟩), hncx⟩; exacts [⟨hxS, hncx⟩, absurd hyeq hncx]
    have hh' : h ∈ nonCentral S' := ⟨Or.inl ⟨hh.1, Or.inr (Or.inl rfl)⟩, hh.2⟩
    have hnu' : nuElt h = nuSet (nonCentral S') := le_antisymm (by
      rw [nuSet_nonempty ⟨h, hh'⟩]
      exact le_csInf (Set.Nonempty.image nuElt ⟨h, hh'⟩) fun _ ⟨x, hx, heq⟩ ↦
        heq ▸ hnu ▸ nuSet_le_nuElt (hnc_sub hx)) (nuSet_le_nuElt hh')
    refine ⟨hS'_gen, hh', hnu', ?_⟩
    rintro h₂ ⟨(⟨_, hc⟩ | ⟨y, _, _, w, hyeq, rfl⟩), hnc₂⟩ hne₂ u heq
    · rcases hc with hZ | rfl | hno <;> [exact hnc₂ hZ; exact hne₂ rfl; exact hno u heq]
    · exact hnc₂ hyeq
  let bad : Set (ModHeisenberg (p ^ n)) → Set (ModHeisenberg (p ^ n)) :=
    fun T ↦ {x ∈ nonCentral T | x ≠ h ∧ Commute x h ∧ ¬ IsSupercommuting h x}
  have hex : ∃ k, ∃ T : Set (ModHeisenberg (p ^ n)), IsSpecialGenSetAt H T h ∧ (bad T).ncard = k :=
    ⟨(bad S').ncard, S', hS'_at, rfl⟩
  obtain ⟨T, hT_at, hT_card⟩ := Nat.find_spec hex
  refine ⟨T, hT_at.isSpecialGenSet, hT_at.2.1, hT_at.2.2.1, hT_at.2.2.2, ?_⟩
  by_contra hnot; push Not at hnot; obtain ⟨h₁, hh₁, hne, hcomm, hnsup⟩ := hnot
  obtain ⟨w, r₁', r₃', hr₁, hr₃, _, _, hpos, heq, hs₁, hs₃⟩ :=
    super_one hp hn hT_at.2.1 hT_at.2.2.1 hT_at.2.2.2 hh₁ hne hcomm
  let g := (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h)
  let g' := (h ^ w)⁻¹ * h₁; let T₁ := (T \ {h₁}) ∪ {g'}
  have hg'_eq : g' ~ₕ g := by simpa [g', g] using equivModCenter_mul_left (h ^ w)⁻¹ heq
  have hg'_sup : IsSupercommuting h g' := ⟨r₁', r₃', hr₁, hr₃, hpos, hg'_eq⟩
  have hT₁_gen : Subgroup.closure T₁ = H := le_antisymm
    ((Subgroup.closure_le _).mpr fun x hx ↦ hx.elim
      (fun ⟨hxT, _⟩ ↦ hT_at.1 ▸ Subgroup.subset_closure hxT)
      fun hxg ↦ Set.mem_singleton_iff.mp hxg ▸ H.mul_mem
        (H.inv_mem (H.pow_mem (hT_at.1 ▸ Subgroup.subset_closure hT_at.2.1.1) w))
        (hT_at.1 ▸ Subgroup.subset_closure hh₁.1))
    (by rw [← hT_at.1, Subgroup.closure_le]; intro x hxT
        by_cases hx1 : x = h₁
        · rw [hx1, show h₁ = h ^ w * g' by simp [g']]
          exact (Subgroup.closure T₁).mul_mem ((Subgroup.closure T₁).pow_mem
            (Subgroup.subset_closure (Or.inl ⟨hT_at.2.1.1, hne.symm⟩)) w)
            (Subgroup.subset_closure (Or.inr rfl))
        · exact Subgroup.subset_closure (Or.inl ⟨hxT, hx1⟩))
  have hhT₁ : h ∈ nonCentral T₁ := ⟨Or.inl ⟨hT_at.2.1.1, hne.symm⟩, hT_at.2.1.2⟩
  have hnu_g' : nuElt h ≤ nuElt g' := by
    rw [nuElt_eq_of_equivModCenter hg'_eq]
    refine le_min ?_ ?_
    · change nuElt h ≤ zmodPartK g.x; dsimp only [g]; rw [pow_eq_mkVec]
      exact (nuElt_le_zmodPartK_mul_pow hp hnu_lt.le hr₁ hs₁).trans (by simp [mul_comm])
    · change nuElt h ≤ zmodPartK g.y; dsimp only [g]; rw [pow_eq_mkVec]
      exact (nuElt_le_zmodPartK_mul_pow hp hnu_lt.le hr₃ hs₃).trans (by simp [mul_comm])
  have hnuT₁ : nuElt h = nuSet (nonCentral T₁) := le_antisymm (by
    rw [nuSet_nonempty ⟨h, hhT₁⟩]
    exact le_csInf (Set.Nonempty.image nuElt ⟨h, hhT₁⟩) fun _ ⟨x, hx, heq'⟩ ↦
      heq' ▸ hx.1.elim (fun ⟨hxT, _⟩ ↦ hT_at.2.2.1 ▸ nuSet_le_nuElt ⟨hxT, hx.2⟩)
        (fun hxg ↦ Set.mem_singleton_iff.mp hxg ▸ hnu_g')) (nuSet_le_nuElt hhT₁)
  have hspecT₁ : ∀ h₂ ∈ nonCentral T₁, h₂ ≠ h → ∀ u : ℕ, ¬ (h₂ ~ₕ h ^ u) := fun h₂ hh₂ h2ne u hu ↦
    hh₂.1.elim (fun ⟨hxT, _⟩ ↦ hT_at.2.2.2 h₂ ⟨hxT, hh₂.2⟩ h2ne u hu) fun hxg ↦
      hT_at.2.2.2 h₁ hh₁ hne (w + u) (by
        rw [Set.mem_singleton_iff.mp hxg] at hu
        rw [show h₁ = h ^ w * g' by simp [g'], pow_add]; exact equivModCenter_mul_left _ hu)
  have hbad_sub : bad T₁ ⊆ bad T \ {h₁} := fun x hx ↦
    hx.1.1.elim (fun ⟨hxT, hx1⟩ ↦ ⟨⟨⟨hxT, hx.1.2⟩, hx.2⟩, hx1⟩) fun hxg ↦
      absurd hg'_sup (Set.mem_singleton_iff.mp hxg ▸ hx.2.2.2)
  exact absurd ⟨T₁, ⟨hT₁_gen, hhT₁, hnuT₁, hspecT₁⟩, rfl⟩
    (Nat.find_min hex (hT_card ▸ lt_of_le_of_lt (Set.ncard_le_ncard hbad_sub (Set.toFinite _))
      (Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr ⟨hh₁, hne, hcomm, hnsup⟩)
        (Set.toFinite _))))

/-- **Notation `n:Phi`**: the `p`-adic valuation capped at `n` modulo `p^n`, taking `n` when
`p^n ∣ x` and `x.factorization p` otherwise. -/
def phiVal (p n x : ℕ) : ℕ := if x % p ^ n = 0 then n else x.factorization p

theorem phiVal_def (p n x : ℕ) :
    phiVal p n x = if x % p ^ n = 0 then n else x.factorization p := rfl

@[simp]
theorem phiVal_zero (p n : ℕ) : phiVal p n 0 = n := by simp [phiVal]

theorem phiVal_eq_zmodPartK {p n : ℕ} (hp : p.Prime) (x : ℕ) :
    phiVal p n x = zmodPartK (x : ZMod (p ^ n)) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  by_cases hmod : x % p ^ n = 0
  · have hx0 : (x : ZMod (p ^ n)) = 0 :=
      (ZMod.natCast_eq_zero_iff x (p ^ n)).mpr (Nat.dvd_of_mod_eq_zero hmod)
    simp [phiVal, hmod, (zmodPartK_eq_n_iff hp).mpr hx0]
  · have hnz : (x : ZMod (p ^ n)) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact fun h ↦ hmod (Nat.mod_eq_zero_of_dvd h)
    have hxnz : x ≠ 0 := fun h0 ↦ hmod (by simp [h0])
    simp only [phiVal, hmod, ↓reduceIte, zmodPartK_of_ne_zero hnz, ZMod.val_natCast]
    set r := x % p ^ n
    have hk_lt : r.factorization p < n := by
      by_contra hle; exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hmod)
        ((hp.pow_dvd_iff_le_factorization hmod).mpr (le_of_not_gt hle)))
        (Nat.mod_lt x (pow_pos hp.pos n)).not_ge
    have hdiv := (Nat.mod_add_div x (p ^ n)).symm
    have hle1 := (hp.pow_dvd_iff_le_factorization hxnz).mp (by
      rw [hdiv]; exact dvd_add (Nat.ordProj_dvd r p)
        (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hk_lt.le) _))
    have hlt2 : x.factorization p < r.factorization p + 1 := by
      by_contra hge
      have hd := (hp.pow_dvd_iff_le_factorization hxnz).mpr (le_of_not_gt hge)
      rw [hdiv] at hd; have hle := (hp.pow_dvd_iff_le_factorization hmod).mp
        ((Nat.dvd_add_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow p hk_lt) _)).mp hd); omega
    omega

/-- **Definition `d:Proper`**: `h₂` **commutes properly** with `h₁` when `h₂` is
supercommuting with `h₁` via `(r₁', r₃')` and `φ([(r₁', 0, r₃'), {}_ν h₁]|₂) < ν(h₁)`. -/
def CommutesProperly {p n : ℕ} (h₁ h₂ : ModHeisenberg (p ^ n)) : Prop :=
  ∃ r₁' r₃' : ℕ, r₁' < p ^ nuElt h₁ ∧ r₃' < p ^ nuElt h₁ ∧ 0 < r₁' + r₃' ∧
    (h₂ ~ₕ (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h₁)) ∧
    zmodPartK (paperComm (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) (nuRed h₁)).z <
      nuElt h₁

/-- `h₂` **commutes improperly** with `h₁` if it is supercommuting with `h₁` and does not
commute properly with `h₁`. -/
def CommutesImproperly {p n : ℕ} (h₁ h₂ : ModHeisenberg (p ^ n)) : Prop :=
  IsSupercommuting h₁ h₂ ∧ ¬ CommutesProperly h₁ h₂

theorem commutesProperly_iff_phiVal {p n : ℕ} (hp : p.Prime) (h₁ h₂ : ModHeisenberg (p ^ n)) :
    CommutesProperly h₁ h₂ ↔
      ∃ r₁' r₃' : ℕ, r₁' < p ^ nuElt h₁ ∧ r₃' < p ^ nuElt h₁ ∧ 0 < r₁' + r₃' ∧
        (h₂ ~ₕ (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h₁)) ∧
        phiVal p n (paperComm (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n)))
          (nuRed h₁)).z.val < nuElt h₁ := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hval : ∀ u : ZMod (p ^ n), phiVal p n u.val = zmodPartK u := fun u ↦ by
    rw [phiVal_eq_zmodPartK hp u.val, ZMod.natCast_zmod_val]
  simp only [CommutesProperly, hval]

/-- **Lemma `l:Properly`** (repaired with `IsSpecialGenSetAt H S h₁`, i.e., `h₁` is the
special generator of `S`): any `h₂ ∈ S† - {h₁}` supercommuting with `h₁` commutes properly
with `h₁`. -/
theorem commutesProperly_of_isSpecialGenSetAt {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S : Set (ModHeisenberg (p ^ n))}
    {h₁ h₂ : ModHeisenberg (p ^ n)} (hS : IsSpecialGenSetAt H S h₁)
    (hh₂ : h₂ ∈ nonCentral S) (hne : h₂ ≠ h₁) (hsup : IsSupercommuting h₁ h₂) :
    CommutesProperly h₁ h₂ := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hnu_lt := nuElt_lt_of_not_mem_center hp hS.2.1.2
  obtain ⟨r₁', r₃', hr₁, hr₃, hpos, heq⟩ := hsup
  refine ⟨r₁', r₃', hr₁, hr₃, hpos, heq, ?_⟩
  by_contra hge
  have hcomm_red : h₂ ∈ centralizer ({nuRed h₁} : Set (ModHeisenberg (p ^ n))) := by
    rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero,
      paperComm_eq_right_of_equivModCenter (nuRed h₁) heq]
    have hcomm_sym : (paperComm (nuRed h₁)
        ((mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h₁))).z =
        -(paperComm ((mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) ^ p ^ (n - nuElt h₁))
          (nuRed h₁)).z := by rw [paperComm_eq_mkVec, paperComm_eq_mkVec]; ring
    rw [hcomm_sym, paperComm_pow_left]
    obtain ⟨m, hm⟩ := pow_dvd_val_of_zmodPartK_ge hp (le_of_not_gt hge)
    have hmul_eq : ((p ^ (n - nuElt h₁) : ℕ) : ZMod (p ^ n)) *
        ((paperComm (mkVec (r₁' : ZMod (p ^ n)) 0 (r₃' : ZMod (p ^ n))) (nuRed h₁)).z.val :
          ZMod (p ^ n)) = 0 := by
      rw [hm, ← Nat.cast_mul, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hnu_lt.le,
        ZMod.natCast_eq_zero_iff]; exact dvd_mul_right _ _
    simp only [ZMod.natCast_zmod_val] at hmul_eq
    change -(((p ^ (n - nuElt h₁) : ℕ) : ZMod (p ^ n)) * _) = 0; rw [hmul_eq, neg_zero]
  obtain ⟨w, ⟨hw_lt, hw_eq⟩, -⟩ := (mem_centralizer_singleton_iff_existsUnique_pow_equivModCenter
    hp hn (isNonDegenerate_nuRed hp hn hS.2.1.2)).mp hcomm_red
  have hxy := equivModCenter_iff_eq_xy.mp hw_eq
  rw [pow_eq_mkVec] at hxy
  have hdvd_w : p ^ nuElt h₁ ∣ w := by
    have hstep : ∀ {u x₂ : ZMod (p ^ n)}, IsUnit u → p ^ nuElt h₁ ∣ x₂.val →
        x₂ = (w : ZMod (p ^ n)) * u → p ^ nuElt h₁ ∣ w := fun hu hx₂ hxeq ↦ by
      have hw_m := pow_dvd_of_eq_mul_unit hp hnu_lt.le hu hx₂ hxeq
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hw_lt] at hw_m
    rcases nuRed_unit_and_dvd hp hn hS.2.1.2 (hS.2.2.1 ▸ nuSet_le_nuElt hh₂) with
      ⟨hux, _, hkx⟩ | ⟨huy, _, hky⟩
    · exact hstep hux hkx hxy.1
    · exact hstep huy hky hxy.2
  obtain ⟨q, rfl⟩ := hdvd_w
  exact hS.2.2.2 h₂ hh₂ hne q (equivModCenter_trans hw_eq (by
    rw [pow_mul]; exact equivModCenter_pow (nuRed_pow_nuElt_equivModCenter hp h₁) q))

theorem not_commutesImproperly_of_isSpecialGenSetAt {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S : Set (ModHeisenberg (p ^ n))}
    {h₁ h₂ : ModHeisenberg (p ^ n)} (hS : IsSpecialGenSetAt H S h₁)
    (hh₂ : h₂ ∈ nonCentral S) (hne : h₂ ≠ h₁) : ¬ CommutesImproperly h₁ h₂ :=
  fun ⟨hsup, hnprop⟩ ↦ hnprop (commutesProperly_of_isSpecialGenSetAt hp hn hS hh₂ hne hsup)

/-- **Definition `d:Mu`**: `μ(h₁, h₂) = min (k₁₃ + k₂₁) (k₁₁ + k₂₃) - min ν(h₁) ν(h₂)`. -/
def muPair {p n : ℕ} (h₁ h₂ : ModHeisenberg (p ^ n)) : ℕ :=
  min (zmodPartK h₁.y + zmodPartK h₂.x) (zmodPartK h₁.x + zmodPartK h₂.y) -
    min (nuElt h₁) (nuElt h₂)

theorem muPair_def {p n : ℕ} (h₁ h₂ : ModHeisenberg (p ^ n)) :
    muPair h₁ h₂ = min (zmodPartK h₁.y + zmodPartK h₂.x) (zmodPartK h₁.x + zmodPartK h₂.y) -
      min (nuElt h₁) (nuElt h₂) := rfl

theorem muPair_comm {p n : ℕ} (h₁ h₂ : ModHeisenberg (p ^ n)) : muPair h₁ h₂ = muPair h₂ h₁ := by
  simp only [muPair, min_comm (nuElt h₁) (nuElt h₂), add_comm]; rw [min_comm]

theorem min_nuElt_le_min_sum {p n : ℕ} (h₁ h₂ : ModHeisenberg (p ^ n)) :
    min (nuElt h₁) (nuElt h₂) ≤
      min (zmodPartK h₁.y + zmodPartK h₂.x) (zmodPartK h₁.x + zmodPartK h₂.y) :=
  le_min ((min_le_left _ _).trans ((nuElt_le_right h₁).trans (Nat.le_add_right _ _)))
    ((min_le_left _ _).trans ((nuElt_le_left h₁).trans (Nat.le_add_right _ _)))

theorem muPair_le_min_sum {p n : ℕ} (h₁ h₂ : ModHeisenberg (p ^ n)) :
    muPair h₁ h₂ ≤ min (zmodPartK h₁.y + zmodPartK h₂.x) (zmodPartK h₁.x + zmodPartK h₂.y) :=
  Nat.sub_le _ _

theorem muPair_eq_of_equivModCenter {p n : ℕ}
    {x₁ y₁ x₂ y₂ : ModHeisenberg (p ^ n)} (h₁ : x₁ ~ₕ y₁) (h₂ : x₂ ~ₕ y₂) :
    muPair x₁ x₂ = muPair y₁ y₂ := by
  obtain ⟨hx₁, hy₁⟩ := equivModCenter_iff_eq_xy.mp h₁
  obtain ⟨hx₂, hy₂⟩ := equivModCenter_iff_eq_xy.mp h₂
  simp only [muPair, nuElt, hx₁, hy₁, hx₂, hy₂]

/-- **Lemma `l:MU`**: if `μ(h₁, h₂) ≥ n`, then `h₁` and `h₂` commute. -/
theorem commute_of_le_muPair {p n : ℕ} (hp : p.Prime) {h₁ h₂ : ModHeisenberg (p ^ n)}
    (hmu : n ≤ muPair h₁ h₂) : Commute h₁ h₂ := by
  have hmin := hmu.trans (muPair_le_min_sum h₁ h₂)
  have hpow0 : ∀ a b : ZMod (p ^ n), n ≤ zmodPartK a + zmodPartK b → a * b = 0 := fun a b hab ↦ by
    have hz : (p : ZMod (p ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hpk : (p : ZMod (p ^ n)) ^ (zmodPartK a + zmodPartK b) = 0 := by
      rw [← Nat.add_sub_of_le hab, pow_add, hz, zero_mul]
    rw [zmod_factored hp a, zmod_factored hp b, mul_mul_mul_comm, ← pow_add, hpk, mul_zero]
  have hmem : h₂ ∈ centralizer ({h₁} : Set (ModHeisenberg (p ^ n))) := by
    rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
    change h₁.x * h₂.y - h₁.y * h₂.x = 0
    rw [hpow0 h₁.x h₂.y (hmin.trans (min_le_right _ _)),
      hpow0 h₁.y h₂.x (hmin.trans (min_le_left _ _)), sub_zero]
  exact Subgroup.mem_centralizer_iff.mp hmem h₁ rfl

end SpecialAndSupercommuting

end Papers.arxiv_2405_07080

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Hridesh Kumar, "Local
   permutation polynomials and their companions", arXiv:2408.03382,
   https://arxiv.org/abs/2408.03382, DOI: https://doi.org/10.1016/j.ffa.2025.102717. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03382.BivariateLPP
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin

/-!
# Klenian Permutation Group Polynomials and Their Companions

This module formalizes the Klenian permutation group polynomials of Hasan–Kumar
(`arXiv:2408.03382`) and resolves the existence of companions in characteristic two:
- `klenianCoordEquiv`, `klenianAlphaFin`, `klenianBetaFin`, `klenianAlpha`, `klenianBeta`,
  `klenianGroup`, and `klenianGroup_spec`: Lemma 2.2, including explicit
  disjoint-cycle decompositions (`klenianAlphaFin_eq_prod_cycles`, `klenianBetaFin_eq_prod_cycles`)
  and existence of `e`-Klenian polynomials (`exists_klenianPoly`);
- `not_hasCompanion_zeroKlenian`: Theorem 4.5, proving that `0`-Klenian
  polynomials over `F_{2^m}` (`m ≥ 1`) have no companion;
- `hasCompanion_klenian`: Theorem 4.6, proving that `e`-Klenian polynomials
  over `F_{2^m}` (`1 ≤ e < m`) admit a companion.
-/

namespace Papers.arxiv_2408_03382

public section

section FinShift

/-- Modular addition by `k` as a permutation of `Fin n` for `n > 0`. -/
private def finShift {n : ℕ} (hn : 0 < n) (k : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩
  invFun i := ⟨(i.val + (n - k % n)) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    dsimp only
    have hmod : k % n < n := Nat.mod_lt k hn
    calc ((i.val + k) % n + (n - k % n)) % n
        = (i.val + k + (n - k % n)) % n := by rw [Nat.mod_add_mod]
      _ = (i.val + (k % n + (n - k % n)) + (k / n) * n) % n := by
          congr 1
          have hdiv := Nat.div_add_mod k n
          rw [Nat.mul_comm] at hdiv
          omega
      _ = (i.val + n) % n := by
          rw [Nat.add_mul_mod_self_right]
          congr 1
          omega
      _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp only
    have hmod : k % n < n := Nat.mod_lt k hn
    calc ((i.val + (n - k % n)) % n + k) % n
        = (i.val + (n - k % n) + k) % n := by rw [Nat.mod_add_mod]
      _ = (i.val + ((n - k % n) + k % n) + (k / n) * n) % n := by
          congr 1
          have hdiv := Nat.div_add_mod k n
          rw [Nat.mul_comm] at hdiv
          omega
      _ = (i.val + n) % n := by
          rw [Nat.add_mul_mod_self_right]
          congr 1
          omega
      _ = i.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private lemma finShift_apply {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin n) :
    finShift hn k i = ⟨(i.val + k) % n, Nat.mod_lt _ hn⟩ := rfl

private lemma finShift_zero {n : ℕ} (hn : 0 < n) : finShift hn 0 = 1 := by
  ext i
  simp [finShift_apply, Nat.mod_eq_of_lt i.isLt]

private lemma finShift_mul {n : ℕ} (hn : 0 < n) (k₁ k₂ : ℕ) :
    finShift hn k₁ * finShift hn k₂ = finShift hn (k₁ + k₂) := by
  ext i
  simp only [Equiv.Perm.mul_apply, finShift_apply]
  rw [Nat.mod_add_mod]
  congr 1
  omega

private lemma finShift_pow {n : ℕ} (hn : 0 < n) (k m : ℕ) :
    (finShift hn k) ^ m = finShift hn (k * m) := by
  induction m with
  | zero => simp [finShift_zero]
  | succ m ih =>
    rw [pow_succ, ih, finShift_mul, Nat.mul_succ]

private lemma finShift_mod {n : ℕ} (hn : 0 < n) (k : ℕ) :
    finShift hn (k % n) = finShift hn k := by
  ext i
  simp only [finShift_apply]
  rw [Nat.add_mod_mod]

/-- Componentwise modular shift `(i, j) ↦ ((i + u) % ℓ, (j + v) % t)` on `Fin ℓ × Fin t`. -/
private def prodShift {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (u v : ℕ) :
    Equiv.Perm (Fin ℓ × Fin t) :=
  Equiv.prodCongr (finShift hℓ u) (finShift ht v)

private lemma prodShift_apply {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (u v : ℕ)
    (p : Fin ℓ × Fin t) :
    prodShift hℓ ht u v p =
      (⟨(p.1.val + u) % ℓ, Nat.mod_lt _ hℓ⟩, ⟨(p.2.val + v) % t, Nat.mod_lt _ ht⟩) := rfl

private lemma prodShift_zero {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    prodShift hℓ ht 0 0 = 1 := by
  ext ⟨i, j⟩ <;> simp [prodShift_apply, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt]

private lemma prodShift_mul {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (u₁ v₁ u₂ v₂ : ℕ) :
    prodShift hℓ ht u₁ v₁ * prodShift hℓ ht u₂ v₂ = prodShift hℓ ht (u₁ + u₂) (v₁ + v₂) := by
  ext ⟨i, j⟩ <;>
    simp only [Equiv.Perm.mul_apply, prodShift_apply, Nat.mod_add_mod, Nat.add_assoc,
      Nat.add_comm u₂ u₁, Nat.add_comm v₂ v₁]

private lemma prodShift_pow {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (u v m : ℕ) :
    (prodShift hℓ ht u v) ^ m = prodShift hℓ ht (u * m) (v * m) := by
  induction m with
  | zero => simp [prodShift_zero]
  | succ m ih =>
    rw [pow_succ, ih, prodShift_mul, Nat.mul_succ, Nat.mul_succ]

private lemma prodShift_mod {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (u v : ℕ) :
    prodShift hℓ ht (u % ℓ) (v % t) = prodShift hℓ ht u v := by
  ext ⟨i, j⟩ <;> simp only [prodShift_apply, Nat.add_mod_mod]

private lemma prodShift_eq_of_apply {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t)
    {u₁ u₂ : Fin ℓ} {v₁ v₂ : Fin t}
    (h : prodShift hℓ ht u₁.val v₁.val = prodShift hℓ ht u₂.val v₂.val) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have h0 := Equiv.Perm.congr_fun h (⟨0, hℓ⟩, ⟨0, ht⟩)
  simp only [prodShift_apply, zero_add, Nat.mod_eq_of_lt u₁.isLt, Nat.mod_eq_of_lt u₂.isLt,
    Nat.mod_eq_of_lt v₁.isLt, Nat.mod_eq_of_lt v₂.isLt, Prod.mk.injEq] at h0
  exact ⟨Fin.ext (congrArg Fin.val h0.1), Fin.ext (congrArg Fin.val h0.2)⟩

private lemma prodShift_no_fixedPt {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t)
    {u : Fin ℓ} {v : Fin t} (hne : prodShift hℓ ht u.val v.val ≠ 1)
    (p : Fin ℓ × Fin t) : prodShift hℓ ht u.val v.val p ≠ p := by
  rcases p with ⟨i, j⟩
  intro hfix
  simp only [prodShift_apply, Prod.mk.injEq, Fin.ext_iff] at hfix
  have hu : u.val = 0 := by
    have hme : i.val + u.val ≡ i.val + 0 [MOD ℓ] := by
      change (i.val + u.val) % ℓ = (i.val + 0) % ℓ
      rw [hfix.1, add_zero, Nat.mod_eq_of_lt i.isLt]
    have h0 := Nat.ModEq.add_left_cancel' i.val hme
    simpa [Nat.ModEq, Nat.mod_eq_of_lt u.isLt] using h0
  have hv : v.val = 0 := by
    have hme : j.val + v.val ≡ j.val + 0 [MOD t] := by
      change (j.val + v.val) % t = (j.val + 0) % t
      rw [hfix.2, add_zero, Nat.mod_eq_of_lt j.isLt]
    have h0 := Nat.ModEq.add_left_cancel' j.val hme
    simpa [Nat.ModEq, Nat.mod_eq_of_lt v.isLt] using h0
  apply hne
  rw [hu, hv, prodShift_zero]

end FinShift

section KlenianGroup

/-- Coordinate equivalence `Fin ℓ × Fin t ≃ Fin (ℓ * t)` sending `(i, j) ↦ i + j * ℓ`,
matching the indexing `c_{i + j ℓ}` in Lemma 2.2 and Theorem 4.6. -/
def klenianCoordEquiv {ℓ t : ℕ} (hℓ : 0 < ℓ) (_ht : 0 < t) :
    Fin ℓ × Fin t ≃ Fin (ℓ * t) where
  toFun p :=
    ⟨p.1.val + p.2.val * ℓ, by
      have h1 : p.2.val + 1 ≤ t := p.2.isLt
      have h2 : (p.2.val + 1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ h1
      calc p.1.val + p.2.val * ℓ < ℓ + p.2.val * ℓ := Nat.add_lt_add_right p.1.isLt _
        _ = (p.2.val + 1) * ℓ := by ring
        _ ≤ t * ℓ := h2
        _ = ℓ * t := Nat.mul_comm t ℓ⟩
  invFun x :=
    (⟨x.val % ℓ, Nat.mod_lt _ hℓ⟩, ⟨x.val / ℓ, Nat.div_lt_of_lt_mul x.isLt⟩)
  left_inv p := by
    ext
    · dsimp only
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
    · dsimp only
      rw [Nat.add_mul_div_right _ _ hℓ, Nat.div_eq_of_lt p.1.isLt, zero_add]
  right_inv x := by
    ext
    dsimp only
    have h := Nat.div_add_mod x.val ℓ
    linarith

@[simp]
lemma klenianCoordEquiv_apply_val {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (p : Fin ℓ × Fin t) :
    (klenianCoordEquiv hℓ ht p).val = p.1.val + p.2.val * ℓ := by rfl

@[simp]
lemma klenianCoordEquiv_symm_fst_val {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (x : Fin (ℓ * t)) :
    ((klenianCoordEquiv hℓ ht).symm x).1.val = x.val % ℓ := by rfl

@[simp]
lemma klenianCoordEquiv_symm_snd_val {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (x : Fin (ℓ * t)) :
    ((klenianCoordEquiv hℓ ht).symm x).2.val = x.val / ℓ := by rfl

/-- The generator `α` on `Fin (ℓ * t)` acting in coordinates as `(i, j) ↦ ((i + 1) % ℓ, j)`. -/
def klenianAlphaFin {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) : Equiv.Perm (Fin (ℓ * t)) :=
  (klenianCoordEquiv hℓ ht).permCongr (prodShift hℓ ht 1 0)

/-- The generator `β` on `Fin (ℓ * t)` acting in coordinates as `(i, j) ↦ (i, (j + 1) % t)`. -/
def klenianBetaFin {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) : Equiv.Perm (Fin (ℓ * t)) :=
  (klenianCoordEquiv hℓ ht).permCongr (prodShift hℓ ht 0 1)

lemma klenianAlphaFin_apply_coord {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (i : Fin ℓ) (j : Fin t) :
    klenianAlphaFin hℓ ht (klenianCoordEquiv hℓ ht (i, j)) =
      klenianCoordEquiv hℓ ht (⟨(i.val + 1) % ℓ, Nat.mod_lt _ hℓ⟩, j) := by
  simp [klenianAlphaFin, Equiv.permCongr_apply, prodShift_apply, Nat.mod_eq_of_lt j.isLt]

lemma klenianBetaFin_apply_coord {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) (i : Fin ℓ) (j : Fin t) :
    klenianBetaFin hℓ ht (klenianCoordEquiv hℓ ht (i, j)) =
      klenianCoordEquiv hℓ ht (i, ⟨(j.val + 1) % t, Nat.mod_lt _ ht⟩) := by
  simp [klenianBetaFin, Equiv.permCongr_apply, prodShift_apply, Nat.mod_eq_of_lt i.isLt]

private lemma formPerm_ofFn_apply_fin {α : Type*} [DecidableEq α] {n : ℕ} (hn : 0 < n)
    {v : Fin n → α} (hv : Function.Injective v) (s : Fin n) :
    (List.ofFn v).formPerm (v s) = v ⟨(s.val + 1) % n, Nat.mod_lt _ hn⟩ := by
  have hnd : (List.ofFn v).Nodup := List.nodup_ofFn.mpr hv
  have hlen : (List.ofFn v).length = n := List.length_ofFn
  have hget : (List.ofFn v)[s.val]'(by omega) = v s := by simp
  have hfp := List.formPerm_apply_getElem _ hnd s.val (by omega)
  rw [hget] at hfp
  rw [hfp]
  simp only [hlen, List.getElem_ofFn]

/-- Explicit disjoint-cycle decomposition of `klenianAlphaFin`:
`α = C_{0,α} ⋯ C_{t-1,α}` where `C_{j,α} = (jℓ, jℓ + 1, …, (j + 1)ℓ - 1)`. -/
theorem klenianAlphaFin_eq_prod_cycles {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    klenianAlphaFin hℓ ht =
      ((List.finRange t).map fun j : Fin t ↦
        (List.ofFn fun i : Fin ℓ ↦
          (⟨j.val * ℓ + i.val, by
            have h1 : (j.val + 1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ j.isLt
            calc j.val * ℓ + i.val < j.val * ℓ + ℓ := Nat.add_lt_add_left i.isLt _
              _ = (j.val + 1) * ℓ := by ring
              _ ≤ t * ℓ := h1
              _ = ℓ * t := Nat.mul_comm t ℓ⟩ : Fin (ℓ * t))).formPerm).prod := by
  let cyc : Fin t → Equiv.Perm (Fin (ℓ * t)) := fun j ↦
    (List.ofFn fun i : Fin ℓ ↦ klenianCoordEquiv hℓ ht (i, j)).formPerm
  have hcyc_eq : ∀ j : Fin t,
      cyc j =
        (List.ofFn fun i : Fin ℓ ↦
          (⟨j.val * ℓ + i.val, by
            have h1 : (j.val + 1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ j.isLt
            calc j.val * ℓ + i.val < j.val * ℓ + ℓ := Nat.add_lt_add_left i.isLt _
              _ = (j.val + 1) * ℓ := by ring
              _ ≤ t * ℓ := h1
              _ = ℓ * t := Nat.mul_comm t ℓ⟩ : Fin (ℓ * t))).formPerm := by
    intro j
    dsimp only [cyc]
    congr 1
    congr 1
    funext i
    ext
    simp [Nat.add_comm]
  have hcyc_apply : ∀ (j : Fin t) (x : Fin (ℓ * t)),
      cyc j x = if ((klenianCoordEquiv hℓ ht).symm x).2 = j then
        klenianAlphaFin hℓ ht x else x := by
    intro j x
    set p := (klenianCoordEquiv hℓ ht).symm x
    have hx : x = klenianCoordEquiv hℓ ht p := ((klenianCoordEquiv hℓ ht).apply_symm_apply x).symm
    have hv_inj : Function.Injective (fun i : Fin ℓ ↦ klenianCoordEquiv hℓ ht (i, j)) := by
      intro i₁ i₂ hEq
      have h := (klenianCoordEquiv hℓ ht).injective hEq
      exact congrArg Prod.fst h
    by_cases hpj : p.2 = j
    · simp only [hpj, ↓reduceIte]
      have hx' : x = klenianCoordEquiv hℓ ht (p.1, j) := by
        rw [hx, ← hpj]
      rw [hx']
      dsimp only [cyc]
      rw [formPerm_ofFn_apply_fin hℓ hv_inj p.1, klenianAlphaFin_apply_coord]
    · simp only [hpj, ↓reduceIte]
      apply List.formPerm_apply_of_notMem
      rw [List.mem_ofFn]
      rintro ⟨i, hi⟩
      rw [hx] at hi
      have h := (klenianCoordEquiv hℓ ht).injective hi
      exact hpj (congrArg Prod.snd h).symm
  have hgen : ∀ (L : List (Fin t)), L.Nodup → ∀ x : Fin (ℓ * t),
      (L.map cyc).prod x =
        if ((klenianCoordEquiv hℓ ht).symm x).2 ∈ L then klenianAlphaFin hℓ ht x else x := by
    intro L hnd
    induction L with
    | nil => intro x; simp
    | cons a tl ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, htl⟩
      intro x
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih htl, List.mem_cons]
      by_cases hmem : ((klenianCoordEquiv hℓ ht).symm x).2 ∈ tl
      · simp only [hmem, ↓reduceIte, or_true]
        rw [hcyc_apply]
        have hsnd : ((klenianCoordEquiv hℓ ht).symm (klenianAlphaFin hℓ ht x)).2 =
            ((klenianCoordEquiv hℓ ht).symm x).2 := by
          set p := (klenianCoordEquiv hℓ ht).symm x
          have hx : x = klenianCoordEquiv hℓ ht p :=
            ((klenianCoordEquiv hℓ ht).apply_symm_apply x).symm
          conv_lhs => rw [hx]
          rw [klenianAlphaFin_apply_coord, Equiv.symm_apply_apply]
        rw [hsnd]
        have hne : ((klenianCoordEquiv hℓ ht).symm x).2 ≠ a := fun hEq ↦ ha (hEq ▸ hmem)
        simp [hne]
      · simp only [hmem, ↓reduceIte, or_false]
        exact hcyc_apply a x
  have hmap : ((List.finRange t).map cyc).prod =
      ((List.finRange t).map fun j : Fin t ↦
        (List.ofFn fun i : Fin ℓ ↦
          (⟨j.val * ℓ + i.val, by
            have h1 : (j.val + 1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ j.isLt
            calc j.val * ℓ + i.val < j.val * ℓ + ℓ := Nat.add_lt_add_left i.isLt _
              _ = (j.val + 1) * ℓ := by ring
              _ ≤ t * ℓ := h1
              _ = ℓ * t := Nat.mul_comm t ℓ⟩ : Fin (ℓ * t))).formPerm).prod := by
    congr 1
    exact List.map_congr_left fun j _ ↦ hcyc_eq j
  rw [← hmap]
  ext x
  have hx := hgen (List.finRange t) (List.nodup_finRange t) x
  have hmem : ((klenianCoordEquiv hℓ ht).symm x).2 ∈ List.finRange t := List.mem_finRange _
  simp only [hmem, ↓reduceIte] at hx
  exact congrArg Fin.val hx.symm

/-- Explicit disjoint-cycle decomposition of `klenianBetaFin`:
`β = C_{0,β} ⋯ C_{ℓ-1,β}` where `C_{i,β} = (i, i + ℓ, …, i + (t - 1)ℓ)`. -/
theorem klenianBetaFin_eq_prod_cycles {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t) :
    klenianBetaFin hℓ ht =
      ((List.finRange ℓ).map fun i : Fin ℓ ↦
        (List.ofFn fun j : Fin t ↦
          (⟨i.val + j.val * ℓ, by
            have h1 : (j.val + 1) * ℓ ≤ t * ℓ := Nat.mul_le_mul_right ℓ j.isLt
            calc i.val + j.val * ℓ < ℓ + j.val * ℓ := Nat.add_lt_add_right i.isLt _
              _ = (j.val + 1) * ℓ := by ring
              _ ≤ t * ℓ := h1
              _ = ℓ * t := Nat.mul_comm t ℓ⟩ : Fin (ℓ * t))).formPerm).prod := by
  let cyc : Fin ℓ → Equiv.Perm (Fin (ℓ * t)) := fun i ↦
    (List.ofFn fun j : Fin t ↦ klenianCoordEquiv hℓ ht (i, j)).formPerm
  have hcyc_apply : ∀ (i : Fin ℓ) (x : Fin (ℓ * t)),
      cyc i x = if ((klenianCoordEquiv hℓ ht).symm x).1 = i then
        klenianBetaFin hℓ ht x else x := by
    intro i x
    set p := (klenianCoordEquiv hℓ ht).symm x
    have hx : x = klenianCoordEquiv hℓ ht p := ((klenianCoordEquiv hℓ ht).apply_symm_apply x).symm
    have hv_inj : Function.Injective (fun j : Fin t ↦ klenianCoordEquiv hℓ ht (i, j)) := by
      intro j₁ j₂ hEq
      have h := (klenianCoordEquiv hℓ ht).injective hEq
      exact congrArg Prod.snd h
    by_cases hpi : p.1 = i
    · simp only [hpi, ↓reduceIte]
      have hx' : x = klenianCoordEquiv hℓ ht (i, p.2) := by
        rw [hx, ← hpi]
      rw [hx']
      dsimp only [cyc]
      rw [formPerm_ofFn_apply_fin ht hv_inj p.2, klenianBetaFin_apply_coord]
    · simp only [hpi, ↓reduceIte]
      apply List.formPerm_apply_of_notMem
      rw [List.mem_ofFn]
      rintro ⟨j, hj⟩
      rw [hx] at hj
      have h := (klenianCoordEquiv hℓ ht).injective hj
      exact hpi (congrArg Prod.fst h).symm
  have hgen : ∀ (L : List (Fin ℓ)), L.Nodup → ∀ x : Fin (ℓ * t),
      (L.map cyc).prod x =
        if ((klenianCoordEquiv hℓ ht).symm x).1 ∈ L then klenianBetaFin hℓ ht x else x := by
    intro L hnd
    induction L with
    | nil => intro x; simp
    | cons a tl ih =>
      rcases List.nodup_cons.mp hnd with ⟨ha, htl⟩
      intro x
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ih htl, List.mem_cons]
      by_cases hmem : ((klenianCoordEquiv hℓ ht).symm x).1 ∈ tl
      · simp only [hmem, ↓reduceIte, or_true]
        rw [hcyc_apply]
        have hfst : ((klenianCoordEquiv hℓ ht).symm (klenianBetaFin hℓ ht x)).1 =
            ((klenianCoordEquiv hℓ ht).symm x).1 := by
          set p := (klenianCoordEquiv hℓ ht).symm x
          have hx : x = klenianCoordEquiv hℓ ht p :=
            ((klenianCoordEquiv hℓ ht).apply_symm_apply x).symm
          conv_lhs => rw [hx]
          rw [klenianBetaFin_apply_coord, Equiv.symm_apply_apply]
        rw [hfst]
        have hne : ((klenianCoordEquiv hℓ ht).symm x).1 ≠ a := fun hEq ↦ ha (hEq ▸ hmem)
        simp [hne]
      · simp only [hmem, ↓reduceIte, or_false]
        exact hcyc_apply a x
  change klenianBetaFin hℓ ht = ((List.finRange ℓ).map cyc).prod
  ext x
  have hx := hgen (List.finRange ℓ) (List.nodup_finRange ℓ) x
  have hmem : ((klenianCoordEquiv hℓ ht).symm x).1 ∈ List.finRange ℓ := List.mem_finRange _
  simp only [hmem, ↓reduceIte] at hx
  exact congrArg Fin.val hx.symm

/-- Transport equivalence `Fin (p^e * p^(r - e)) ≃ F` from an enumeration `c : Fin |F| ≃ F`. -/
private def klenianFinEquiv {F : Type*} [Fintype F] {p r e : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ r) (he : e < r) :
    Fin (p ^ e * p ^ (r - e)) ≃ F :=
  (finCongr (by rw [← pow_add, Nat.add_sub_of_le (le_of_lt he), hq])).trans c

/-- Combined coordinate equivalence `Fin (p^e) × Fin (p^(r - e)) ≃ F`. -/
private def klenianFieldCoord {F : Type*} [Fintype F] {p r e : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ r) (hp : p.Prime) (he : e < r) :
    Fin (p ^ e) × Fin (p ^ (r - e)) ≃ F :=
  (klenianCoordEquiv (pow_pos hp.pos e) (pow_pos hp.pos (r - e))).trans (klenianFinEquiv c hq he)

/-- The `e`-Klenian generator `α ∈ Equiv.Perm F` from Lemma 2.2. -/
def klenianAlpha {F : Type*} [Fintype F] {p r e : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ r) (hp : p.Prime) (he : e < r) :
    Equiv.Perm F :=
  (klenianFinEquiv c hq he).permCongr
    (klenianAlphaFin (pow_pos hp.pos e) (pow_pos hp.pos (r - e)))

/-- The `e`-Klenian generator `β ∈ Equiv.Perm F` from Lemma 2.2. -/
def klenianBeta {F : Type*} [Fintype F] {p r e : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ r) (hp : p.Prime) (he : e < r) :
    Equiv.Perm F :=
  (klenianFinEquiv c hq he).permCongr
    (klenianBetaFin (pow_pos hp.pos e) (pow_pos hp.pos (r - e)))

/-- The `e`-Klenian subgroup `G = ⟨α, β⟩ ≤ Equiv.Perm F` of Lemma 2.2. -/
def klenianGroup {F : Type*} [Fintype F] {p r e : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ r) (hp : p.Prime) (he : e < r) :
    Subgroup (Equiv.Perm F) :=
  Subgroup.closure {klenianAlpha c hq hp he, klenianBeta c hq hp he}

private lemma permCongr_one {α β : Type*} (e : α ≃ β) : e.permCongr 1 = 1 := by
  ext x; simp [Equiv.permCongr_apply]

private lemma permCongr_mul {α β : Type*} (e : α ≃ β) (σ τ : Equiv.Perm α) :
    e.permCongr (σ * τ) = e.permCongr σ * e.permCongr τ := by
  ext x; simp [Equiv.permCongr_apply]

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (σ : Equiv.Perm α) (n : ℕ) :
    e.permCongr (σ ^ n) = (e.permCongr σ) ^ n := by
  induction n with
  | zero => simp [permCongr_one]
  | succ n ih => rw [pow_succ, pow_succ, permCongr_mul, ih]

private lemma klenianAlpha_eq_permCongr {F : Type*} [Fintype F] {p r e : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ r) (hp : p.Prime) (he : e < r) :
    klenianAlpha c hq hp he =
      (klenianFieldCoord c hq hp he).permCongr
        (prodShift (pow_pos hp.pos e) (pow_pos hp.pos (r - e)) 1 0) := by
  ext x
  simp [klenianAlpha, klenianAlphaFin, klenianFieldCoord, Equiv.permCongr_apply]

private lemma klenianBeta_eq_permCongr {F : Type*} [Fintype F] {p r e : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ r) (hp : p.Prime) (he : e < r) :
    klenianBeta c hq hp he =
      (klenianFieldCoord c hq hp he).permCongr
        (prodShift (pow_pos hp.pos e) (pow_pos hp.pos (r - e)) 0 1) := by
  ext x
  simp [klenianBeta, klenianBetaFin, klenianFieldCoord, Equiv.permCongr_apply]

private lemma klenian_pow_mul_pow {F : Type*} [Fintype F] {p r e : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ r) (hp : p.Prime) (he : e < r)
    (u v : ℕ) :
    klenianAlpha c hq hp he ^ u * klenianBeta c hq hp he ^ v =
      (klenianFieldCoord c hq hp he).permCongr
        (prodShift (pow_pos hp.pos e) (pow_pos hp.pos (r - e)) u v) := by
  rw [klenianAlpha_eq_permCongr, klenianBeta_eq_permCongr, ← permCongr_pow, ← permCongr_pow,
    ← permCongr_mul, prodShift_pow, prodShift_pow, prodShift_mul]
  simp

/-- Lemma 2.2 (`\label{JJ_tpl}`, citing Gutierrez–Urroz): the `e`-Klenian subgroup `G = ⟨α, β⟩`
consists precisely of `α^u β^v` (`0 ≤ u < p^e`, `0 ≤ v < p^(r - e)`), has cardinality `|F|`,
is fixed-point-free, and is abelian. -/
theorem klenianGroup_spec {F : Type*} [Fintype F] {p r e : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ r) (hp : p.Prime) (he : e < r) :
    (∀ g, g ∈ klenianGroup c hq hp he ↔
        ∃ (u : Fin (p ^ e)) (v : Fin (p ^ (r - e))),
          g = klenianAlpha c hq hp he ^ u.val * klenianBeta c hq hp he ^ v.val) ∧
      Nat.card (klenianGroup c hq hp he) = Fintype.card F ∧
      HasNoNonIdFixedPoints (klenianGroup c hq hp he) ∧
      (∀ g₁ ∈ klenianGroup c hq hp he, ∀ g₂ ∈ klenianGroup c hq hp he, g₁ * g₂ = g₂ * g₁) := by
  classical
  set hℓ : 0 < p ^ e := pow_pos hp.pos e
  set ht : 0 < p ^ (r - e) := pow_pos hp.pos (r - e)
  set α := klenianAlpha c hq hp he
  set β := klenianBeta c hq hp he
  set eC := klenianFieldCoord c hq hp he
  have hmem_iff : ∀ g, g ∈ klenianGroup c hq hp he ↔
      ∃ (u : Fin (p ^ e)) (v : Fin (p ^ (r - e))), g = α ^ u.val * β ^ v.val := by
    let H : Subgroup (Equiv.Perm F) :=
      { carrier := {g | ∃ (u : Fin (p ^ e)) (v : Fin (p ^ (r - e))), g = α ^ u.val * β ^ v.val}
        one_mem' := ⟨⟨0, hℓ⟩, ⟨0, ht⟩, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
          refine ⟨⟨(u₁.val + u₂.val) % p ^ e, Nat.mod_lt _ hℓ⟩,
            ⟨(v₁.val + v₂.val) % p ^ (r - e), Nat.mod_lt _ ht⟩, ?_⟩
          rw [klenian_pow_mul_pow, klenian_pow_mul_pow, klenian_pow_mul_pow, ← permCongr_mul,
            prodShift_mul, prodShift_mod]
        inv_mem' := by
          rintro _ ⟨u, v, rfl⟩
          refine ⟨⟨(p ^ e - u.val) % p ^ e, Nat.mod_lt _ hℓ⟩,
            ⟨(p ^ (r - e) - v.val) % p ^ (r - e), Nat.mod_lt _ ht⟩, ?_⟩
          rw [inv_eq_iff_mul_eq_one, klenian_pow_mul_pow, klenian_pow_mul_pow, ← permCongr_mul,
            prodShift_mul, ← prodShift_mod, ← permCongr_one eC]
          congr 1
          have hu : (u.val + (p ^ e - u.val) % p ^ e) % p ^ e = 0 := by
            rw [Nat.add_mod_mod, Nat.add_sub_of_le (le_of_lt u.isLt), Nat.mod_self]
          have hv : (v.val + (p ^ (r - e) - v.val) % p ^ (r - e)) % p ^ (r - e) = 0 := by
            rw [Nat.add_mod_mod, Nat.add_sub_of_le (le_of_lt v.isLt), Nat.mod_self]
          rw [hu, hv, prodShift_zero] }
    have hα_mem : α ∈ H := by
      refine ⟨⟨1 % p ^ e, Nat.mod_lt _ hℓ⟩, ⟨0, ht⟩, ?_⟩
      dsimp only [α]
      rw [klenian_pow_mul_pow, klenianAlpha_eq_permCongr]
      congr 1
      simpa using (prodShift_mod hℓ ht 1 0).symm
    have hβ_mem : β ∈ H := by
      refine ⟨⟨0, hℓ⟩, ⟨1 % p ^ (r - e), Nat.mod_lt _ ht⟩, ?_⟩
      dsimp only [β]
      rw [klenian_pow_mul_pow, klenianBeta_eq_permCongr]
      congr 1
      simpa using (prodShift_mod hℓ ht 0 1).symm
    intro g
    constructor
    · intro hg
      have hle : klenianGroup c hq hp he ≤ H := by
        rw [klenianGroup, Subgroup.closure_le]
        rintro x (rfl | rfl)
        · exact hα_mem
        · exact hβ_mem
      exact hle hg
    · rintro ⟨u, v, rfl⟩
      have hα_in : α ∈ klenianGroup c hq hp he :=
        Subgroup.subset_closure (by simp [α])
      have hβ_in : β ∈ klenianGroup c hq hp he :=
        Subgroup.subset_closure (by simp [β])
      exact (klenianGroup c hq hp he).mul_mem
        ((klenianGroup c hq hp he).pow_mem hα_in u.val)
        ((klenianGroup c hq hp he).pow_mem hβ_in v.val)
  have hcard : Nat.card (klenianGroup c hq hp he) = Fintype.card F := by
    let φ : Fin (p ^ e) × Fin (p ^ (r - e)) → klenianGroup c hq hp he :=
      fun uv ↦ ⟨α ^ uv.1.val * β ^ uv.2.val, (hmem_iff _).mpr ⟨uv.1, uv.2, rfl⟩⟩
    have hφ_bij : Function.Bijective φ := by
      constructor
      · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hEq
        have hEq' : α ^ u₁.val * β ^ v₁.val = α ^ u₂.val * β ^ v₂.val :=
          congrArg Subtype.val hEq
        rw [klenian_pow_mul_pow, klenian_pow_mul_pow] at hEq'
        have hps := eC.permCongr.injective hEq'
        rcases prodShift_eq_of_apply hℓ ht hps with ⟨rfl, rfl⟩
        rfl
      · rintro ⟨g, hg⟩
        rcases (hmem_iff g).mp hg with ⟨u, v, rfl⟩
        exact ⟨(u, v), rfl⟩
    rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hφ_bij, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, ← pow_add, Nat.add_sub_of_le (le_of_lt he), hq]
  have hfp : HasNoNonIdFixedPoints (klenianGroup c hq hp he) := by
    rw [hasNoNonIdFixedPoints_iff]
    intro g hg hne x hfix
    rcases (hmem_iff g).mp hg with ⟨u, v, rfl⟩
    rw [klenian_pow_mul_pow] at hne hfix
    have hps_ne : prodShift hℓ ht u.val v.val ≠ 1 := by
      intro h1
      apply hne
      rw [h1, permCongr_one]
    have hfix' : prodShift hℓ ht u.val v.val (eC.symm x) = eC.symm x := by
      apply eC.injective
      simpa [Equiv.permCongr_apply] using hfix
    exact prodShift_no_fixedPt hℓ ht hps_ne (eC.symm x) hfix'
  have hab : ∀ g₁ ∈ klenianGroup c hq hp he, ∀ g₂ ∈ klenianGroup c hq hp he,
      g₁ * g₂ = g₂ * g₁ := by
    intro g₁ hg₁ g₂ hg₂
    rcases (hmem_iff g₁).mp hg₁ with ⟨u₁, v₁, rfl⟩
    rcases (hmem_iff g₂).mp hg₂ with ⟨u₂, v₂, rfl⟩
    rw [klenian_pow_mul_pow, klenian_pow_mul_pow, ← permCongr_mul, ← permCongr_mul,
      prodShift_mul, prodShift_mul, add_comm u₁.val u₂.val, add_comm v₁.val v₂.val]
  exact ⟨hmem_iff, hcard, hfp, hab⟩

/-- A bivariate polynomial `f ∈ F[X, Y]` is an `e`-Klenian polynomial if it is a permutation group
polynomial corresponding to `klenianGroup c hq hp he`. -/
def IsKlenianPoly {F : Type*} [Field F] [Fintype F] {p r e : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ r) (hp : p.Prime) (he : e < r)
    (f : MvPolynomial (Fin 2) F) : Prop :=
  IsPermGroupPolyFor c (klenianGroup c hq hp he) f

lemma isKlenianPoly_iff {F : Type*} [Field F] [Fintype F] {p r e : ℕ}
    {c : Fin (Fintype.card F) ≃ F} {hq : Fintype.card F = p ^ r} {hp : p.Prime} {he : e < r}
    {f : MvPolynomial (Fin 2) F} :
    IsKlenianPoly c hq hp he f ↔ IsPermGroupPolyFor c (klenianGroup c hq hp he) f := by rfl

/-- Existence of an `e`-Klenian polynomial over any finite field `F` of order `p^r` (`e < r`). -/
theorem exists_klenianPoly {F : Type*} [Field F] [Fintype F] {p r e : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = p ^ r) (hp : p.Prime) (he : e < r) :
    ∃ f : MvPolynomial (Fin 2) F, IsKlenianPoly c hq hp he f := by
  have hspec := klenianGroup_spec c hq hp he
  exact exists_permGroupPolyFor c (klenianGroup c hq hp he) hspec.2.1 hspec.2.2.1

end KlenianGroup

section Theorem44

/-- Canonical equivalence `ZMod n ≃ Fin n` for `NeZero n`. -/
private def zmodFinEquiv (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := (i.val : ZMod n)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- The addition table of `ZMod q` has no transversal when `q > 0` is even: no permutation of
`ZMod q` intersects every right translation `x ↦ x + a` simply. -/
private lemma not_exists_perm_intersectsSimply_addRight {q : ℕ} (hq : 0 < q) (heven : Even q) :
    ¬ ∃ σ : Equiv.Perm (ZMod q), ∀ a : ZMod q, IntersectsSimply σ (Equiv.addRight a) := by
  rcases heven with ⟨k, rfl⟩
  have hk : 0 < k := by omega
  have : NeZero (k + k) := ⟨by omega⟩
  rintro ⟨σ, hσ⟩
  let d : ZMod (k + k) → ZMod (k + k) := fun x ↦ σ x - x
  have hd_bij : Function.Bijective d := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ hEq
      rcases intersectsSimply_iff_existsUnique.mp (hσ (d x₁)) with ⟨x₀, _, huniq⟩
      have h1 : σ x₁ = Equiv.addRight (d x₁) x₁ := by
        simp [d]
      have h2 : σ x₂ = Equiv.addRight (d x₁) x₂ := by
        change σ x₂ = x₂ + d x₁
        rw [hEq]
        simp [d]
      exact (huniq x₁ h1).trans (huniq x₂ h2).symm
    · intro a
      rcases intersectsSimply_iff_existsUnique.mp (hσ a) with ⟨x, hx, _⟩
      refine ⟨x, ?_⟩
      change σ x = x + a at hx
      simp [d, hx]
  let e_d : Equiv.Perm (ZMod (k + k)) := Equiv.ofBijective d hd_bij
  have hsum_σ : ∑ x : ZMod (k + k), σ x = ∑ x : ZMod (k + k), x :=
    Equiv.sum_comp σ (fun x : ZMod (k + k) ↦ x)
  have hsum_d : ∑ x : ZMod (k + k), d x = ∑ x : ZMod (k + k), x :=
    Equiv.sum_comp e_d (fun x : ZMod (k + k) ↦ x)
  have hsum_zero : ∑ x : ZMod (k + k), x = 0 := by
    calc ∑ x : ZMod (k + k), x
        = ∑ x : ZMod (k + k), (σ x - x) := hsum_d.symm
      _ = (∑ x : ZMod (k + k), σ x) - ∑ x : ZMod (k + k), x :=
          Finset.sum_sub_distrib _ _
      _ = 0 := by rw [hsum_σ, sub_self]
  have hsum_nat :
      (∑ x : ZMod (k + k), x) = ((∑ i ∈ Finset.range (k + k), i : ℕ) : ZMod (k + k)) := by
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (i : ZMod (k + k)))]
    exact (Equiv.sum_comp (zmodFinEquiv (k + k)).symm (fun x : ZMod (k + k) ↦ x)).symm
  rw [hsum_nat, Finset.sum_range_id] at hsum_zero
  have hval : (k + k) * (k + k - 1) / 2 = k * (k + k - 1) := by
    have : (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) := by ring
    rw [this, Nat.mul_div_right _ (by omega)]
  rw [hval, ZMod.natCast_eq_zero_iff] at hsum_zero
  rcases hsum_zero with ⟨q', hq'⟩
  have hodd : k + k - 1 = 2 * q' := by
    have hmul : k * (k + k - 1) = k * (2 * q') := by linarith
    exact Nat.eq_of_mul_eq_mul_left hk hmul
  omega

/-- Theorem 4.5: a `0`-Klenian polynomial over a finite field of order `2^m`
(`m ≥ 1`) has no companion. -/
theorem not_hasCompanion_zeroKlenian {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) (hq : Fintype.card F = 2 ^ m)
    (c : Fin (Fintype.card F) ≃ F) (f : MvPolynomial (Fin 2) F)
    (hf : IsKlenianPoly c hq Nat.prime_two (by omega : 0 < m) f) :
    ¬ HasCompanion f := by
  intro hcomp
  rcases hasCompanion_iff.mp hcomp with ⟨g, hfg⟩
  rcases isPermGroupPolyFor_iff.mp (isKlenianPoly_iff.mp hf) with
    ⟨hlpp_f, β, _, hass_f, hrange_f⟩
  have hlpp_g : IsLocalPermPoly g := (areOrthogonalLPPs_iff.mp (isCompanion_iff.mp hfg)).2.1
  let γ := (lppEquivPermPolyTuple c ⟨g, hlpp_g⟩).1
  have hass_g : AssociatedTuple c g γ := lppEquivPermPolyTuple_associated c ⟨g, hlpp_g⟩
  have hinter_all :=
    (areOrthogonalLPPs_iff_intersectsSimply hlpp_f hlpp_g hass_f hass_g).mp
      (isCompanion_iff.mp hfg)
  let k₀ : Fin (Fintype.card F) := ⟨0, Fintype.card_pos⟩
  have hγ₀ : ∀ τ ∈ klenianGroup c hq Nat.prime_two (by omega : 0 < m),
      IntersectsSimply (γ k₀) τ := by
    intro τ hτ
    have hmem : τ ∈ Set.range β := by rw [hrange_f]; exact hτ
    rcases hmem with ⟨i, rfl⟩
    have hi := hinter_all i k₀
    rw [intersectsSimply_iff_existsUnique] at hi ⊢
    simpa [eq_comm] using hi
  have hq_pos : 0 < 2 ^ m := pow_pos (by omega) m
  have : NeZero (2 ^ m) := ⟨by omega⟩
  have hm0 : 2 ^ (m - 0) = 2 ^ m := by simp
  let eFin : Fin (2 ^ m) ≃ Fin (2 ^ 0) × Fin (2 ^ (m - 0)) :=
    { toFun := fun j ↦ (⟨0, by norm_num⟩, finCongr hm0.symm j)
      invFun := fun p ↦ finCongr hm0 p.2
      left_inv := fun j ↦ by simp
      right_inv := fun p ↦ by
        ext
        · exact (Nat.lt_one_iff.mp p.1.isLt).symm
        · simp }
  let eZ : ZMod (2 ^ m) ≃ F :=
    (zmodFinEquiv (2 ^ m)).trans (eFin.trans (klenianFieldCoord c hq Nat.prime_two (by omega)))
  have hshift : ∀ a : ZMod (2 ^ m),
      eZ.permCongr (Equiv.addRight a) =
        klenianBeta c hq Nat.prime_two (by omega : 0 < m) ^ a.val := by
    intro a
    rw [klenianBeta_eq_permCongr, ← permCongr_pow, prodShift_pow]
    ext x
    set z : ZMod (2 ^ m) := eZ.symm x
    have hx : x = eZ z := (eZ.apply_symm_apply x).symm
    rw [hx]
    have hback : eZ.symm (klenianFieldCoord c hq Nat.prime_two (by omega : 0 < m)
        (eFin (zmodFinEquiv (2 ^ m) z))) = z := eZ.symm_apply_apply z
    simp only [Equiv.permCongr_apply, eZ, Equiv.trans_apply] at hback ⊢
    rw [hback]
    congr 1
    simp only [eFin, Equiv.coe_fn_mk, Equiv.symm_apply_apply, prodShift_apply, zero_mul, one_mul,
      add_zero, Nat.mod_eq_of_lt (by norm_num : 0 < 2 ^ 0), Prod.mk.injEq, true_and]
    ext
    simp only [finCongr_apply, Fin.val_cast, zmodFinEquiv, Equiv.coe_fn_mk,
      Equiv.coe_addRight, ZMod.val_add, hm0]
  have hσ_inter : ∀ a : ZMod (2 ^ m),
      IntersectsSimply (eZ.symm.permCongr (γ k₀)) (Equiv.addRight a) := by
    intro a
    rw [← intersectsSimply_permCongr_iff eZ]
    have h1 : eZ.permCongr (eZ.symm.permCongr (γ k₀)) = γ k₀ := by
      ext x; simp [Equiv.permCongr_apply]
    rw [h1, hshift a]
    apply hγ₀
    have hβ_in : klenianBeta c hq Nat.prime_two (by omega : 0 < m) ∈
        klenianGroup c hq Nat.prime_two (by omega : 0 < m) :=
      Subgroup.subset_closure (by simp)
    exact (klenianGroup c hq Nat.prime_two (by omega : 0 < m)).pow_mem hβ_in a.val
  have heven : Even (2 ^ m) := by
    refine ⟨2 ^ (m - 1), ?_⟩
    have hsplit : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    omega
  exact not_exists_perm_intersectsSimply_addRight hq_pos heven ⟨eZ.symm.permCongr (γ k₀), hσ_inter⟩

end Theorem44

section Theorem45

/-- Core construction for Theorem 4.6: when `ℓ ∣ t` and `Nat.Coprime (ℓ + 1) t`,
there is a permutation `h` on `Fin ℓ × Fin t` intersecting every coordinate shift
`(i, j) ↦ ((i + u) % ℓ, (j + v) % t)` simply. -/
private lemma exists_perm_intersectsSimply_prodShift {ℓ t : ℕ} (hℓ : 0 < ℓ) (ht : 0 < t)
    (hdvd : ℓ ∣ t) (hcop : Nat.Coprime (ℓ + 1) t) :
    ∃ h : Equiv.Perm (Fin ℓ × Fin t),
      ∀ (u : Fin ℓ) (v : Fin t), IntersectsSimply h (prodShift hℓ ht u.val v.val) := by
  set d := t / ℓ
  have hℓd : ℓ * d = t := Nat.mul_div_cancel' hdvd
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd ht hdvd) hℓ
  let hFun : Fin ℓ × Fin t → Fin ℓ × Fin t := fun p ↦
    let s := p.2.val / d
    let pi := (p.1.val + s) % ℓ
    (⟨pi, Nat.mod_lt _ hℓ⟩, ⟨(p.2.val * (ℓ + 1) + pi) % t, Nat.mod_lt _ ht⟩)
  have hFun_inj : Function.Injective hFun := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    simp only [hFun, Prod.mk.injEq, Fin.ext_iff] at hEq
    rcases hEq with ⟨hpi, hq2⟩
    have hme1 : j₁.val * (ℓ + 1) + (i₁.val + j₁.val / d) % ℓ ≡
        j₂.val * (ℓ + 1) + (i₁.val + j₁.val / d) % ℓ [MOD t] := by
      change (j₁.val * (ℓ + 1) + (i₁.val + j₁.val / d) % ℓ) % t =
        (j₂.val * (ℓ + 1) + (i₁.val + j₁.val / d) % ℓ) % t
      rw [hq2, hpi]
    have hme2 : j₁.val * (ℓ + 1) ≡ j₂.val * (ℓ + 1) [MOD t] :=
      Nat.ModEq.add_right_cancel' _ hme1
    have hme3 : j₁.val ≡ j₂.val [MOD t] :=
      Nat.ModEq.cancel_right_of_coprime hcop.symm hme2
    have hj_val : j₁.val = j₂.val := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] using hme3
    have hj : j₁ = j₂ := Fin.ext hj_val
    subst hj
    have hme_i : i₁.val + j₁.val / d ≡ i₂.val + j₁.val / d [MOD ℓ] := hpi
    have hme_i' : i₁.val ≡ i₂.val [MOD ℓ] := Nat.ModEq.add_right_cancel' _ hme_i
    have hi_val : i₁.val = i₂.val := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] using hme_i'
    exact Prod.ext (Fin.ext hi_val) rfl
  let h : Equiv.Perm (Fin ℓ × Fin t) :=
    Equiv.ofBijective hFun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hFun_inj, rfl⟩)
  refine ⟨h, fun u v ↦ ?_⟩
  rw [intersectsSimply_iff_existsUnique]
  have hv_div_lt : v.val / ℓ < d := by
    have hv' : v.val < d * ℓ := by rw [Nat.mul_comm, hℓd]; exact v.isLt
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hv')
  let i₀ : Fin ℓ := ⟨(v.val % ℓ + (ℓ - u.val)) % ℓ, Nat.mod_lt _ hℓ⟩
  let j₀ : Fin t :=
    ⟨u.val * d + v.val / ℓ, by
      have hu1 : (u.val + 1) * d ≤ ℓ * d := Nat.mul_le_mul_right d u.isLt
      calc u.val * d + v.val / ℓ < u.val * d + d := Nat.add_lt_add_left hv_div_lt _
        _ = (u.val + 1) * d := by ring
        _ ≤ ℓ * d := hu1
        _ = t := hℓd⟩
  have hi₀_add : (i₀.val + u.val) % ℓ = v.val % ℓ := by
    dsimp only [i₀]
    rw [Nat.mod_add_mod]
    have h1 : v.val % ℓ + (ℓ - u.val) + u.val = v.val % ℓ + ℓ := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_mod]
  have hj₀_div : j₀.val / d = u.val := by
    dsimp only [j₀]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd_pos, Nat.div_eq_of_lt hv_div_lt, zero_add]
  refine ⟨(i₀, j₀), ?_, ?_⟩
  · change hFun (i₀, j₀) = prodShift hℓ ht u.val v.val (i₀, j₀)
    simp only [hFun, prodShift_apply, hj₀_div, Prod.mk.injEq, Fin.ext_iff, true_and]
    rw [hi₀_add]
    have hmul : j₀.val * ℓ + v.val % ℓ = v.val + u.val * t := by
      dsimp only [j₀]
      have hdiv := Nat.div_add_mod v.val ℓ
      calc (u.val * d + v.val / ℓ) * ℓ + v.val % ℓ
          = ℓ * (v.val / ℓ) + v.val % ℓ + u.val * (ℓ * d) := by ring
        _ = v.val + u.val * t := by rw [hdiv, hℓd]
    have hsum : j₀.val * (ℓ + 1) + v.val % ℓ = (j₀.val + v.val) + u.val * t := by
      linarith
    rw [hsum, Nat.add_mul_mod_self_right]
  · rintro ⟨i, j⟩ hEq
    change hFun (i, j) = prodShift hℓ ht u.val v.val (i, j) at hEq
    simp only [hFun, prodShift_apply, Prod.mk.injEq, Fin.ext_iff] at hEq
    rcases hEq with ⟨h1, h2⟩
    have hs_lt : j.val / d < ℓ := by
      have hj' : j.val < ℓ * d := by rw [hℓd]; exact j.isLt
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj')
    have hs_eq : j.val / d = u.val := by
      have hme : i.val + j.val / d ≡ i.val + u.val [MOD ℓ] := h1
      have hme' : j.val / d ≡ u.val [MOD ℓ] := Nat.ModEq.add_left_cancel' i.val hme
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hs_lt, Nat.mod_eq_of_lt u.isLt] using hme'
    rw [hs_eq] at h2
    have hme_t : j.val + (j.val * ℓ + (i.val + u.val) % ℓ) ≡ j.val + v.val [MOD t] := by
      change (j.val + (j.val * ℓ + (i.val + u.val) % ℓ)) % t = (j.val + v.val) % t
      have hrw : j.val + (j.val * ℓ + (i.val + u.val) % ℓ) =
          j.val * (ℓ + 1) + (i.val + u.val) % ℓ := by ring
      rw [hrw, h2]
    have hme_t' : j.val * ℓ + (i.val + u.val) % ℓ ≡ v.val [MOD t] :=
      Nat.ModEq.add_left_cancel' j.val hme_t
    have hme_ℓ : j.val * ℓ + (i.val + u.val) % ℓ ≡ v.val [MOD ℓ] :=
      Nat.ModEq.of_dvd hdvd hme_t'
    have hpi_eq : (i.val + u.val) % ℓ = v.val % ℓ := by
      change (j.val * ℓ + (i.val + u.val) % ℓ) % ℓ = v.val % ℓ at hme_ℓ
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod] at hme_ℓ
      exact hme_ℓ
    have hi_eq : i = i₀ := by
      have hme_i : i.val + u.val ≡ i₀.val + u.val [MOD ℓ] := by
        change (i.val + u.val) % ℓ = (i₀.val + u.val) % ℓ
        rw [hpi_eq, hi₀_add]
      have hme_i' : i.val ≡ i₀.val [MOD ℓ] := Nat.ModEq.add_right_cancel' u.val hme_i
      exact Fin.ext (by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt i₀.isLt] using hme_i')
    have hme_jℓ : j.val * ℓ ≡ (v.val / ℓ) * ℓ [MOD t] := by
      have hdiv := Nat.div_add_mod v.val ℓ
      have hme_v : j.val * ℓ + v.val % ℓ ≡ (v.val / ℓ) * ℓ + v.val % ℓ [MOD t] := by
        rw [show (v.val / ℓ) * ℓ + v.val % ℓ = v.val by linarith, ← hpi_eq]
        exact hme_t'
      exact Nat.ModEq.add_right_cancel' (v.val % ℓ) hme_v
    have hj_mod : j.val % d = v.val / ℓ := by
      have hmul_eq : (j.val * ℓ) % (d * ℓ) = ((v.val / ℓ) * ℓ) % (d * ℓ) := by
        rw [Nat.mul_comm d ℓ, hℓd]
        exact hme_jℓ
      rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right] at hmul_eq
      have hcancel := Nat.eq_of_mul_eq_mul_right hℓ hmul_eq
      rwa [Nat.mod_eq_of_lt hv_div_lt] at hcancel
    have hj_eq : j = j₀ := by
      apply Fin.ext
      dsimp only [j₀]
      have hdiv_j := Nat.div_add_mod j.val d
      rw [hs_eq, hj_mod] at hdiv_j
      linarith
    exact Prod.ext hi_eq hj_eq

private lemma coprime_two_pow_add_one_two_pow {a b : ℕ} (ha : 1 ≤ a) :
    Nat.Coprime (2 ^ a + 1) (2 ^ b) := by
  apply Nat.Coprime.pow_right
  have heven : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  rcases heven with ⟨k, hk⟩
  rw [hk, Nat.coprime_two_right, Nat.odd_iff]
  omega

/-- Theorem 4.6: every `e`-Klenian polynomial over a finite field of order `2^m`
with `1 ≤ e < m` has a companion. -/
theorem hasCompanion_klenian {F : Type*} [Field F] [Fintype F]
    {m e : ℕ} (he1 : 1 ≤ e) (hem : e < m) (hq : Fintype.card F = 2 ^ m)
    (c : Fin (Fintype.card F) ≃ F) (f : MvPolynomial (Fin 2) F)
    (hf : IsKlenianPoly c hq Nat.prime_two hem f) :
    HasCompanion f := by
  set hℓ : 0 < 2 ^ e := pow_pos (by omega) e
  set ht : 0 < 2 ^ (m - e) := pow_pos (by omega) (m - e)
  have hprod_exists : ∃ h : Equiv.Perm (Fin (2 ^ e) × Fin (2 ^ (m - e))),
      ∀ (u : Fin (2 ^ e)) (v : Fin (2 ^ (m - e))),
        IntersectsSimply h (prodShift hℓ ht u.val v.val) := by
    by_cases hle : e ≤ m - e
    · exact exists_perm_intersectsSimply_prodShift hℓ ht
        (Nat.pow_dvd_pow 2 hle) (coprime_two_pow_add_one_two_pow he1)
    · have hlt : m - e ≤ e := by omega
      have hme1 : 1 ≤ m - e := by omega
      rcases exists_perm_intersectsSimply_prodShift ht hℓ
          (Nat.pow_dvd_pow 2 hlt) (coprime_two_pow_add_one_two_pow hme1) with ⟨h', hh'⟩
      let sw : Fin (2 ^ (m - e)) × Fin (2 ^ e) ≃ Fin (2 ^ e) × Fin (2 ^ (m - e)) :=
        Equiv.prodComm _ _
      refine ⟨sw.permCongr h', fun u v ↦ ?_⟩
      have hsw : sw.permCongr (prodShift ht hℓ v.val u.val) = prodShift hℓ ht u.val v.val := by
        ext ⟨i, j⟩ <;> simp [sw, Equiv.permCongr_apply, prodShift_apply]
      rw [← hsw, intersectsSimply_permCongr_iff]
      exact hh' v u
  rcases hprod_exists with ⟨hProd, hhProd⟩
  let eC := klenianFieldCoord c hq Nat.prime_two hem
  refine hasCompanion_of_perm_intersectsSimply (isKlenianPoly_iff.mp hf) (eC.permCongr hProd) ?_
  intro g hg
  rcases (klenianGroup_spec c hq Nat.prime_two hem).1 g |>.mp hg with ⟨u, v, rfl⟩
  rw [klenian_pow_mul_pow, intersectsSimply_permCongr_iff]
  exact hhProd u v

end Theorem45

end

end Papers.arxiv_2408_03382

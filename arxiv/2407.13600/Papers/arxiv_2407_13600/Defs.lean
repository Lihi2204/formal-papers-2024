module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Spherically
   orderable groups", arXiv:2407.13600, https://arxiv.org/abs/2407.13600. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.LeftOrderable
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Definitions of $n$-Spherical Orders and Spherical Spectra of Groups

This module defines $n$-spherical ($n$-ball / $n$-circular) order relations on sets for $n \ge 2$,
their dual orders, canonical $n$-spherical orders induced by strict linear orders, bi-invariant
$n$-spherical orders on groups (both multiplicative and additive), and the spherical orderability
spectrum $\mathrm{Sp}_{\mathrm{so}}(G)$ together with total, almost total, and empty/finite
spherical orderability classes.

## Main declarations

- `Papers.arxiv_2407_13600.IsSphericalOrder`: axioms (nso1)–(nso4) for an $n$-ary relation
  $K_n$ on a type $X$ with $2 \le n$.
- `Papers.arxiv_2407_13600.IsSphericalOrder.perm_iff_sign_eq_one`: characterization of
  $K_n(x \circ \sigma)$ for injective tuples $x$ by $\mathrm{sign}(\sigma) = 1$.
- `Papers.arxiv_2407_13600.dualSphericalOrder`,
  `Papers.arxiv_2407_13600.IsSphericalOrder.dual`: the dual $n$-spherical order $\overline{K_n}$.
- `Papers.arxiv_2407_13600.IsSphericalOrder.comp_injective`: restriction of an $n$-spherical
  order along an injective map.
- `Papers.arxiv_2407_13600.linearSphericalOrder`,
  `Papers.arxiv_2407_13600.isSphericalOrder_linearSphericalOrder`: canonical $n$-spherical order
  induced by a linear order.
- `Papers.arxiv_2407_13600.IsBiInvariantSphericalOrder`,
  `Papers.arxiv_2407_13600.IsAddBiInvariantSphericalOrder`,
  `Papers.arxiv_2407_13600.IsNSphericallyOrderable`,
  `Papers.arxiv_2407_13600.IsAddNSphericallyOrderable`: bi-invariant $n$-spherical orders and
  $n$-spherical orderability of groups.
- `Papers.arxiv_2407_13600.sphericalSpectrum`,
  `Papers.arxiv_2407_13600.addSphericalSpectrum`,
  `Papers.arxiv_2407_13600.IsSphericallyOrderable`,
  `Papers.arxiv_2407_13600.IsTotallySphericallyOrderable`,
  `Papers.arxiv_2407_13600.IsAlmostTotallySphericallyOrderable`,
  `Papers.arxiv_2407_13600.IsNotSphericallyOrderable`,
  `Papers.arxiv_2407_13600.IsAlmostNotSphericallyOrderable`: spherical orderability spectrum and
  its classification predicates.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2407.13600`, Section 2,
lines 79–178):
- Definition of $n$-spherical order (`lines 79–99`): `IsSphericalOrder`.
- Dual $n$-spherical order $\overline{K_n}$ (`lines 116–120`): `dualSphericalOrder`,
  `IsSphericalOrder.dual`.
- Definition of $n$-spherically ordered / orderable groups, spherical spectrum
  $\mathrm{Sp}_{\mathrm{so}}(G)$, and (almost) totally / not $s$-orderable groups
  (`lines 123–170`): `IsBiInvariantSphericalOrder`, `IsNSphericallyOrderable`,
  `sphericalSpectrum`, `IsSphericallyOrderable`, `IsTotallySphericallyOrderable`,
  `IsAlmostTotallySphericallyOrderable`, `IsNotSphericallyOrderable`,
  `IsAlmostNotSphericallyOrderable`.
- Remark `\label{rem_spher0}` (restriction to substructures, `lines 171–178`):
  `IsSphericalOrder.comp_injective`.

## Formalization notes

See `Papers/arxiv_2407_13600/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2407_13600

/-! ### $n$-spherical order relations -/

/-- An $n$-ary relation `K : (Fin n → X) → Prop` (for `2 ≤ n`) is an **$n$-spherical order**
(also called $n$-ball or $n$-circular order) if:
1. `(nso1)` `K` is invariant under even permutations of coordinates;
2. `(nso2)` for `i < j`, `K x ∧ K (x ∘ Equiv.swap i j)` holds iff `x` has a repeated coordinate;
3. `(nso3)` if `K x`, then for every `t : X` there is `i : Fin n` with `K (Function.update x i t)`;
4. `(nso4)` for `i < j`, either `K x` or `K (x ∘ Equiv.swap i j)` holds. -/
structure IsSphericalOrder {X : Type*} {n : ℕ} (hn : 2 ≤ n) (K : (Fin n → X) → Prop) : Prop where
  perm_even : ∀ (σ : Equiv.Perm (Fin n)), Equiv.Perm.sign σ = 1 → ∀ x : Fin n → X, K x → K (x ∘ σ)
  swap_iff_not_injective : ∀ {i j : Fin n}, i < j → ∀ x : Fin n → X,
    (K x ∧ K (x ∘ Equiv.swap i j)) ↔ ¬ Function.Injective x
  exists_update : ∀ x : Fin n → X, K x → ∀ t : X, ∃ i : Fin n, K (Function.update x i t)
  mem_or_swap : ∀ {i j : Fin n}, i < j → ∀ x : Fin n → X, K x ∨ K (x ∘ Equiv.swap i j)

private lemma update_comp_swap_of_eq {X : Type*} {n : ℕ} {x : Fin n → X} {a b : Fin n}
    (hab_eq : x a = x b) (hab_ne : a ≠ b) (t : X) :
    (Function.update x a t) ∘ Equiv.swap a b = Function.update x b t := by
  ext k
  simp only [Function.comp_apply]
  by_cases hka : k = a
  · subst hka
    rw [Equiv.swap_apply_left, Function.update_of_ne hab_ne.symm, Function.update_of_ne hab_ne,
      hab_eq]
  · by_cases hkb : k = b
    · subst hkb
      rw [Equiv.swap_apply_right, Function.update_self, Function.update_self]
    · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Function.update_of_ne hka,
        Function.update_of_ne hkb]

section BasicSphericalOrder

variable {X : Type*} {n : ℕ} {hn : 2 ≤ n} {K : (Fin n → X) → Prop}

/-- Any tuple with repeated coordinates belongs to an $n$-spherical order `K`. -/
theorem IsSphericalOrder.not_injective_mem (hK : IsSphericalOrder hn K) {x : Fin n → X}
    (hx : ¬ Function.Injective x) : K x := by
  have hi : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  exact ((hK.swap_iff_not_injective hi x).mpr hx).1

/-- For an injective tuple `x` and `i ≠ j`, `K x` and `K (x ∘ Equiv.swap i j)` cannot both hold. -/
theorem IsSphericalOrder.not_swap_of_injective (hK : IsSphericalOrder hn K) {i j : Fin n}
    (hij : i ≠ j) {x : Fin n → X} (hx : Function.Injective x) (hKx : K x) :
    ¬ K (x ∘ Equiv.swap i j) := by
  intro hswap
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ((hK.swap_iff_not_injective hlt x).mp ⟨hKx, hswap⟩) hx
  · have hswap' : x ∘ Equiv.swap j i = x ∘ Equiv.swap i j := by
      rw [Equiv.swap_comm]
    exact ((hK.swap_iff_not_injective hgt x).mp ⟨hKx, hswap' ▸ hswap⟩) hx

/-- For `i ≠ j` and any `x`, either `K x` or `K (x ∘ Equiv.swap i j)` holds. -/
theorem IsSphericalOrder.mem_or_swap_ne (hK : IsSphericalOrder hn K) {i j : Fin n}
    (hij : i ≠ j) (x : Fin n → X) : K x ∨ K (x ∘ Equiv.swap i j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hK.mem_or_swap hlt x
  · simpa only [Equiv.swap_comm] using hK.mem_or_swap hgt x

/-- In an $n$-spherical order `K`, for any injective tuple `x` and permutation `σ`,
`K (x ∘ σ)` holds if and only if `K x` and `σ` being even have the same truth value. -/
theorem IsSphericalOrder.perm_iff_sign_eq_one (hK : IsSphericalOrder hn K) {x : Fin n → X}
    (hx : Function.Injective x) (σ : Equiv.Perm (Fin n)) :
    K (x ∘ σ) ↔ (K x ↔ Equiv.Perm.sign σ = 1) := by
  have hi : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.zero_lt_one
  let s : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  have hs : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hi.ne
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · refine ⟨fun hKσ ↦ ⟨fun _ ↦ hsign, fun _ ↦ ?_⟩, fun h ↦ hK.perm_even σ hsign x (h.mpr hsign)⟩
    have hinv : Equiv.Perm.sign σ⁻¹ = 1 := by simp [hsign]
    have h1 := hK.perm_even σ⁻¹ hinv (x ∘ σ) hKσ
    have heq : (x ∘ σ) ∘ ⇑σ⁻¹ = x := by
      ext k; simp [Function.comp_apply]
    rwa [heq] at h1
  · have hsign_ne : Equiv.Perm.sign σ ≠ 1 := by rw [hsign]; decide
    refine ⟨fun hKσ ↦ ⟨fun hKx ↦ ?_, fun h1 ↦ absurd h1 hsign_ne⟩, fun h ↦ ?_⟩
    · exfalso
      have hinv : Equiv.Perm.sign (σ⁻¹ * s) = 1 := by simp [hsign, hs]
      have h1 := hK.perm_even (σ⁻¹ * s) hinv (x ∘ σ) hKσ
      have heq2 : (x ∘ σ) ∘ ⇑(σ⁻¹ * s) = x ∘ s := by
        ext k; simp [Function.comp_apply]
      rw [heq2] at h1
      exact hK.not_swap_of_injective hi.ne hx hKx h1
    · have hnKx : ¬ K x := fun hKx ↦ hsign_ne (h.mp hKx)
      have hKs : K (x ∘ s) := (hK.mem_or_swap hi x).resolve_left hnKx
      have hinv : Equiv.Perm.sign (s⁻¹ * σ) = 1 := by simp [hsign, hs]
      have h1 := hK.perm_even (s⁻¹ * σ) hinv (x ∘ s) hKs
      have heq2 : (x ∘ s) ∘ ⇑(s⁻¹ * σ) = x ∘ σ := by
        ext k; simp [Function.comp_apply]
      rwa [heq2] at h1

/-- If `x` is injective and `K x`, then `K (x ∘ σ)` fails for every odd permutation `σ`. -/
theorem IsSphericalOrder.not_perm_of_sign_eq_neg_one (hK : IsSphericalOrder hn K) {x : Fin n → X}
    (hx : Function.Injective x) (hKx : K x) {σ : Equiv.Perm (Fin n)}
    (hσ : Equiv.Perm.sign σ = -1) : ¬ K (x ∘ σ) := by
  rw [hK.perm_iff_sign_eq_one hx σ]
  intro h
  have h1 : Equiv.Perm.sign σ = 1 := h.mp hKx
  rw [hσ] at h1
  exact absurd h1 (by decide)

/-- Footnote 1 (`main.tex:84`): for `1 ≤ n`, the cyclic coordinate shift `finRotate n` is an even
permutation if and only if `n` is odd. -/
theorem sign_finRotate_eq_one_iff_odd {n : ℕ} (hn1 : 1 ≤ n) :
    Equiv.Perm.sign (finRotate n) = 1 ↔ Odd n := by
  rw [sign_finRotate]
  rcases Nat.even_or_odd (n - 1) with hev | hodd
  · rw [hev.neg_one_pow]
    simp only [true_iff]
    obtain ⟨k, hk⟩ := hev
    exact ⟨k, by omega⟩
  · rw [hodd.neg_one_pow]
    refine ⟨fun h ↦ absurd h (by decide), fun h_n_odd ↦ ?_⟩
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨m, hm⟩ := h_n_odd
    omega

/-- Footnote 1 (`main.tex:84`): when `n` is odd, every $n$-spherical order is invariant under
the cyclic coordinate shift `finRotate n`. -/
theorem IsSphericalOrder.perm_finRotate_of_odd (hK : IsSphericalOrder hn K) (hodd : Odd n)
    (x : Fin n → X) (hx : K x) : K (x ∘ finRotate n) :=
  hK.perm_even (finRotate n) ((sign_finRotate_eq_one_iff_odd (by omega)).mpr hodd) x hx

/-- Footnote 1 (`main.tex:84`): for an injective $n$-tuple `x`, `K (x ∘ finRotate n)` agrees with
`K x` if and only if `n` is odd. -/
theorem IsSphericalOrder.finRotate_iff_odd (hK : IsSphericalOrder hn K) {x : Fin n → X}
    (hx : Function.Injective x) :
    K (x ∘ finRotate n) ↔ (K x ↔ Odd n) := by
  rw [hK.perm_iff_sign_eq_one hx (finRotate n), sign_finRotate_eq_one_iff_odd (by omega)]

/-- Restriction of an $n$-spherical order `K` on `X` along an injective map `f : Y → X`. -/
theorem IsSphericalOrder.comp_injective (hK : IsSphericalOrder hn K) {Y : Type*} {f : Y → X}
    (hf : Function.Injective f) : IsSphericalOrder hn (fun y : Fin n → Y ↦ K (f ∘ y)) where
  perm_even σ hσ y hy := by
    have : f ∘ (y ∘ σ) = (f ∘ y) ∘ σ := rfl
    rw [this]
    exact hK.perm_even σ hσ (f ∘ y) hy
  swap_iff_not_injective {i j} hij y := by
    have heq : f ∘ (y ∘ Equiv.swap i j) = (f ∘ y) ∘ Equiv.swap i j := rfl
    rw [heq, hK.swap_iff_not_injective hij (f ∘ y), hf.of_comp_iff]
  exists_update y hy t := by
    obtain ⟨i, hi⟩ := hK.exists_update (f ∘ y) hy (f t)
    refine ⟨i, ?_⟩
    have : f ∘ Function.update y i t = Function.update (f ∘ y) i (f t) :=
      Function.comp_update f y i t
    rwa [this]
  mem_or_swap {i j} hij y := by
    have heq : f ∘ (y ∘ Equiv.swap i j) = (f ∘ y) ∘ Equiv.swap i j := rfl
    rw [heq]
    exact hK.mem_or_swap hij (f ∘ y)

/-! ### Dual $n$-spherical order -/

/-- The **dual $n$-spherical order** $\overline{K_n}$ on `X`, consisting of all tuples outside
`K` together with all tuples having repeated coordinates. -/
def dualSphericalOrder {X : Type*} {n : ℕ} (K : (Fin n → X) → Prop) (x : Fin n → X) : Prop :=
  ¬ K x ∨ ¬ Function.Injective x

/-- Definitional unfolding of `dualSphericalOrder`. -/
theorem dualSphericalOrder_def {X : Type*} {n : ℕ} (K : (Fin n → X) → Prop) (x : Fin n → X) :
    dualSphericalOrder K x = (¬ K x ∨ ¬ Function.Injective x) := rfl

/-- Characterization of `dualSphericalOrder`. -/
@[simp, grind =]
theorem dualSphericalOrder_iff {X : Type*} {n : ℕ} {K : (Fin n → X) → Prop} {x : Fin n → X} :
    dualSphericalOrder K x ↔ ¬ K x ∨ ¬ Function.Injective x := Iff.rfl

private lemma dual_mem_or_swap {X : Type*} {n : ℕ} {hn : 2 ≤ n} {K : (Fin n → X) → Prop}
    (hK : IsSphericalOrder hn K) {i j : Fin n} (hij : i ≠ j) (x : Fin n → X) :
    dualSphericalOrder K x ∨ dualSphericalOrder K (x ∘ Equiv.swap i j) := by
  simp only [dualSphericalOrder_iff]
  by_cases hinj : Function.Injective x
  · by_cases hKx : K x
    · right; left; exact hK.not_swap_of_injective hij hinj hKx
    · left; left; exact hKx
  · left; right; exact hinj

/-- The dual $\overline{K_n}$ of an $n$-spherical order $K_n$ is again an $n$-spherical order. -/
theorem IsSphericalOrder.dual (hK : IsSphericalOrder hn K) :
    IsSphericalOrder hn (dualSphericalOrder K) where
  perm_even σ hσ x hx := by
    simp only [dualSphericalOrder_iff] at hx ⊢
    rcases hx with hnK | hninj
    · left
      intro hKσ
      have hinv : Equiv.Perm.sign σ⁻¹ = 1 := by simp [hσ]
      have h1 := hK.perm_even σ⁻¹ hinv (x ∘ σ) hKσ
      have heq : (x ∘ σ) ∘ ⇑σ⁻¹ = x := by
        ext k; simp [Function.comp_apply]
      rw [heq] at h1
      exact hnK h1
    · right
      intro hinj
      exact hninj (hinj.of_comp_right σ.surjective)
  swap_iff_not_injective {i j} hij x := by
    simp only [dualSphericalOrder_iff]
    constructor
    · rintro ⟨h1, h2⟩ hinj
      have h1' : ¬ K x := h1.resolve_right (not_not.mpr hinj)
      have h2' : ¬ K (x ∘ Equiv.swap i j) :=
        h2.resolve_right (not_not.mpr (hinj.comp (Equiv.injective _)))
      rcases hK.mem_or_swap hij x with hKx | hKswap
      · exact h1' hKx
      · exact h2' hKswap
    · intro hninj
      exact ⟨Or.inr hninj, Or.inr fun hinj ↦ hninj (hinj.of_comp_right (Equiv.surjective _))⟩
  exists_update x hx t := by
    by_cases hinj : Function.Injective x
    · have hnKx : ¬ K x := hx.resolve_right (not_not.mpr hinj)
      by_cases ht : t ∈ Set.range x
      · obtain ⟨k, rfl⟩ := ht
        obtain ⟨i, hik⟩ : ∃ i : Fin n, i ≠ k := by
          by_cases hk0 : k = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by simp [hk0]⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm hk0⟩
        refine ⟨i, Or.inr fun hinj' ↦ hik (hinj' ?_)⟩
        simp [Function.update_of_ne hik.symm]
      · have hupd_inj : ∀ i : Fin n, Function.Injective (Function.update x i t) := by
          intro i a b hab
          by_cases hai : a = i <;> by_cases hbi : b = i
          · exact hai.trans hbi.symm
          · rw [hai, Function.update_self, Function.update_of_ne hbi] at hab
            exact absurd ⟨b, hab.symm⟩ ht
          · rw [hbi, Function.update_self, Function.update_of_ne hai] at hab
            exact absurd ⟨a, hab⟩ ht
          · rw [Function.update_of_ne hai, Function.update_of_ne hbi] at hab
            exact hinj hab
        by_contra hall
        push Not at hall
        have hK0 : K (Function.update x ⟨0, by omega⟩ t) :=
          not_not.mp (not_or.mp (hall ⟨0, by omega⟩)).1
        obtain ⟨j, hKj⟩ :=
          hK.exists_update (Function.update x ⟨0, by omega⟩ t) hK0 (x ⟨0, by omega⟩)
        by_cases hj0 : j = ⟨0, by omega⟩
        · subst hj0
          rw [Function.update_idem, Function.update_eq_self] at hKj
          exact hnKx hKj
        · have hKj_orig : K (Function.update x j t) :=
            not_not.mp (not_or.mp (hall j)).1
          have h0j : (⟨0, by omega⟩ : Fin n) ≠ j := Ne.symm hj0
          have heq : Function.update (Function.update x ⟨0, by omega⟩ t) j (x ⟨0, by omega⟩) =
              (Function.update x j t) ∘ Equiv.swap ⟨0, by omega⟩ j := by
            ext k
            simp only [Function.comp_apply, Function.update_apply, Equiv.swap_apply_def]
            split_ifs <;> simp_all
          rw [heq] at hKj
          exact hK.not_swap_of_injective h0j (hupd_inj j) hKj_orig hKj
    · obtain ⟨a, b, hab_eq, hab_ne⟩ : ∃ a b : Fin n, x a = x b ∧ a ≠ b := by
        by_contra hall
        push Not at hall
        exact hinj fun a b hab ↦ hall a b hab
      have hmem_or := dual_mem_or_swap hK hab_ne (Function.update x a t)
      rw [update_comp_swap_of_eq hab_eq hab_ne t] at hmem_or
      rcases hmem_or with ha | hb
      · exact ⟨a, ha⟩
      · exact ⟨b, hb⟩
  mem_or_swap hij x := dual_mem_or_swap hK hij.ne x

/-- Taking the dual $n$-spherical order twice recovers the original $n$-spherical order. -/
theorem IsSphericalOrder.dual_dual (hK : IsSphericalOrder hn K) :
    dualSphericalOrder (dualSphericalOrder K) = K := by
  ext x
  simp only [dualSphericalOrder_iff]
  by_cases hinj : Function.Injective x
  · simp [hinj]
  · exact ⟨fun _ ↦ hK.not_injective_mem hinj, fun _ ↦ Or.inr hinj⟩

end BasicSphericalOrder

/-! ### Canonical $n$-spherical order induced by a linear order -/

/-- The canonical $n$-spherical order `linearSphericalOrder n X` induced by a linear order on `X`,
consisting of all non-injective $n$-tuples together with all even permutations of strictly
increasing $n$-tuples. -/
def linearSphericalOrder (n : ℕ) (X : Type*) [LinearOrder X] (x : Fin n → X) : Prop :=
  ¬ Function.Injective x ∨ ∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ StrictMono (x ∘ σ)

/-- Definitional unfolding of `linearSphericalOrder`. -/
theorem linearSphericalOrder_def (n : ℕ) (X : Type*) [LinearOrder X] (x : Fin n → X) :
    linearSphericalOrder n X x = (¬ Function.Injective x ∨
      ∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ StrictMono (x ∘ σ)) := rfl

/-- Characterization of `linearSphericalOrder`. -/
@[simp, grind =]
theorem linearSphericalOrder_iff {n : ℕ} {X : Type*} [LinearOrder X] {x : Fin n → X} :
    linearSphericalOrder n X x ↔ ¬ Function.Injective x ∨
      ∃ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ = 1 ∧ StrictMono (x ∘ σ) := Iff.rfl

private lemma exists_perm_strictMono_of_injective {n : ℕ} {X : Type*} [LinearOrder X]
    {x : Fin n → X} (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (x ∘ σ) := by
  let s : Finset X := Finset.univ.image x
  have hcard : s.card = n := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  let e : Fin n ≃o s := s.orderIsoOfFin hcard
  let f : Fin n → Fin n := fun i ↦ Classical.choose (Finset.mem_image.mp (e i).2)
  have hf_spec : ∀ i : Fin n, x (f i) = (e i).1 := fun i ↦
    (Classical.choose_spec (Finset.mem_image.mp (e i).2)).2
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply e.injective
    ext
    rw [← hf_spec i, ← hf_spec j, hij]
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨σ, fun i j hij ↦ ?_⟩
  change x (f i) < x (f j)
  rw [hf_spec i, hf_spec j]
  exact e.strictMono hij

private lemma strictMono_comp_perm_eq {n : ℕ} {X : Type*} [LinearOrder X]
    {x : Fin n → X} {σ τ : Equiv.Perm (Fin n)}
    (hσ : StrictMono (x ∘ σ)) (hτ : StrictMono (x ∘ τ)) : σ = τ := by
  let e : Fin n ≃o Fin n :=
    { toEquiv := τ.trans σ.symm
      map_rel_iff' := fun {a b} ↦ by
        change σ.symm (τ a) ≤ σ.symm (τ b) ↔ a ≤ b
        rw [← hσ.le_iff_le]
        simpa [Function.comp_apply] using hτ.le_iff_le }
  have he : e = OrderIso.refl (Fin n) := Subsingleton.elim e (OrderIso.refl (Fin n))
  refine Equiv.ext fun i ↦ ?_
  have hi : σ.symm (τ i) = i := congrArg (fun f : Fin n ≃o Fin n ↦ f i) he
  exact σ.eq_symm_apply.mp hi.symm

private lemma exists_update_strictMono {n : ℕ} {X : Type*} [LinearOrder X] (hn : 2 ≤ n)
    {y : Fin n → X} (hy : StrictMono y) {t : X} (ht : t ∉ Set.range y) :
    ∃ r : Fin n, StrictMono (Function.update y r t) := by
  have : NeZero n := ⟨by omega⟩
  by_cases h0 : t < y 0
  · refine ⟨0, fun a b hab ↦ ?_⟩
    by_cases ha0 : a = 0
    · rw [ha0, Function.update_self, Function.update_of_ne (ne_of_gt (ha0 ▸ hab))]
      exact h0.trans_le (hy.monotone (Fin.zero_le b))
    · rw [Function.update_of_ne ha0,
        Function.update_of_ne (lt_of_le_of_lt (Fin.zero_le a) hab).ne']
      exact hy hab
  · push Not at h0
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ y i < t)
    have hSne : S.Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      exact lt_of_le_of_ne h0 (fun heq ↦ ht ⟨0, heq⟩)
    let r : Fin n := S.max' hSne
    have hr_lt : y r < t := (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hgt_r : ∀ k : Fin n, r < k → t < y k := by
      intro k hrk
      by_contra hle
      push Not at hle
      have hne : y k ≠ t := fun heq ↦ ht ⟨k, heq⟩
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hle hne⟩
      exact not_lt_of_ge (S.le_max' k hkS) hrk
    refine ⟨r, fun a b hab ↦ ?_⟩
    by_cases har : a = r
    · subst har
      rw [Function.update_self, Function.update_of_ne hab.ne']
      exact hgt_r b hab
    · by_cases hbr : b = r
      · subst hbr
        rw [Function.update_of_ne hab.ne, Function.update_self]
        exact (hy hab).trans hr_lt
      · rw [Function.update_of_ne har, Function.update_of_ne hbr]
        exact hy hab

private lemma linearSphericalOrder_mem_or_swap {n : ℕ} {X : Type*} [LinearOrder X]
    {i j : Fin n} (hij : i ≠ j) (x : Fin n → X) :
    linearSphericalOrder n X x ∨ linearSphericalOrder n X (x ∘ Equiv.swap i j) := by
  simp only [linearSphericalOrder_iff]
  by_cases hinj : Function.Injective x
  · obtain ⟨σ, hm⟩ := exists_perm_strictMono_of_injective hinj
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
    · exact Or.inl (Or.inr ⟨σ, hsign, hm⟩)
    · refine Or.inr (Or.inr ⟨Equiv.swap i j * σ, by simp [Equiv.Perm.sign_swap hij, hsign], ?_⟩)
      have heq : (x ∘ Equiv.swap i j) ∘ (Equiv.swap i j * σ) = x ∘ σ := by
        ext k; simp [Equiv.Perm.coe_mul, Function.comp_apply]
      rwa [heq]
  · exact Or.inl (Or.inl hinj)

/-- For every `2 ≤ n` and any linear order on `X`, `linearSphericalOrder n X` is an
$n$-spherical order. -/
theorem isSphericalOrder_linearSphericalOrder {n : ℕ} (hn : 2 ≤ n) (X : Type*) [LinearOrder X] :
    IsSphericalOrder hn (linearSphericalOrder n X) where
  perm_even σ hσ x hx := by
    simp only [linearSphericalOrder_iff] at hx ⊢
    rcases hx with hninj | ⟨τ, hτ, hmono⟩
    · exact Or.inl fun hinj ↦ hninj (hinj.of_comp_right σ.surjective)
    · refine Or.inr ⟨σ⁻¹ * τ, by simp [hσ, hτ], ?_⟩
      have heq : (x ∘ σ) ∘ (σ⁻¹ * τ) = x ∘ τ := by
        ext k; simp [Equiv.Perm.coe_mul, Function.comp_apply]
      rwa [heq]
  swap_iff_not_injective {i j} hij x := by
    simp only [linearSphericalOrder_iff]
    constructor
    · rintro ⟨h1, h2⟩ hinj
      obtain ⟨σ₁, hσ₁, hm₁⟩ := h1.resolve_left (not_not.mpr hinj)
      obtain ⟨σ₂, hσ₂, hm₂⟩ := h2.resolve_left (not_not.mpr (hinj.comp (Equiv.injective _)))
      have heq : σ₁ = Equiv.swap i j * σ₂ := strictMono_comp_perm_eq hm₁ hm₂
      have hsign : Equiv.Perm.sign σ₁ = Equiv.Perm.sign (Equiv.swap i j * σ₂) := by rw [heq]
      simp only [hσ₁, map_mul, Equiv.Perm.sign_swap hij.ne, hσ₂, mul_one] at hsign
      exact absurd hsign (by decide)
    · intro hninj
      exact ⟨Or.inl hninj, Or.inl fun hinj ↦ hninj (hinj.of_comp_right (Equiv.surjective _))⟩
  exists_update x hx t := by
    by_cases hinj : Function.Injective x
    · obtain ⟨σ, hσ, hmono⟩ := hx.resolve_left (not_not.mpr hinj)
      by_cases ht : t ∈ Set.range x
      · obtain ⟨k, rfl⟩ := ht
        obtain ⟨i, hik⟩ : ∃ i : Fin n, i ≠ k := by
          by_cases hk0 : k = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by simp [hk0]⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm hk0⟩
        refine ⟨i, Or.inl fun hinj' ↦ hik (hinj' ?_)⟩
        simp [Function.update_of_ne hik.symm]
      · have ht' : t ∉ Set.range (x ∘ σ) := by
          rintro ⟨k, hk⟩
          exact ht ⟨σ k, hk⟩
        obtain ⟨r, hr⟩ := exists_update_strictMono hn hmono ht'
        refine ⟨σ r, Or.inr ⟨σ, hσ, ?_⟩⟩
        have heq : (Function.update x (σ r) t) ∘ σ = Function.update (x ∘ σ) r t := by
          ext k
          simp only [Function.comp_apply]
          by_cases hkr : k = r
          · subst hkr; simp
          · simp [Function.update_of_ne hkr, Function.update_of_ne (σ.injective.ne hkr)]
        rwa [heq]
    · obtain ⟨a, b, hab_eq, hab_ne⟩ : ∃ a b : Fin n, x a = x b ∧ a ≠ b := by
        by_contra hall
        push Not at hall
        exact hinj fun a b hab ↦ hall a b hab
      have hmem_or := linearSphericalOrder_mem_or_swap hab_ne (Function.update x a t)
      rw [update_comp_swap_of_eq hab_eq hab_ne t] at hmem_or
      rcases hmem_or with ha | hb
      · exact ⟨a, ha⟩
      · exact ⟨b, hb⟩
  mem_or_swap hij x := linearSphericalOrder_mem_or_swap hij.ne x

/-! ### Left-, right-, and bi-invariant $n$-spherical orders and spherical spectra of groups -/

/-- A relation `K : (Fin n → G) → Prop` on a group `G` (for `2 ≤ n`) is a **left-invariant
$n$-spherical order** (`main.tex:153–157`) if `IsSphericalOrder hn K` holds and `K` is preserved
under left multiplication by every `y : G`. -/
structure IsLeftSphericalOrder {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n)
    (K : (Fin n → G) → Prop) : Prop where
  isSphericalOrder : IsSphericalOrder hn K
  mul_left : ∀ (x : Fin n → G) (y : G), K x → K (fun i ↦ y * x i)

/-- Additive counterpart of `IsLeftSphericalOrder`. -/
structure IsAddLeftSphericalOrder {G : Type*} [AddGroup G] {n : ℕ} (hn : 2 ≤ n)
    (K : (Fin n → G) → Prop) : Prop where
  isSphericalOrder : IsSphericalOrder hn K
  add_left : ∀ (x : Fin n → G) (y : G), K x → K (fun i ↦ y + x i)

attribute [to_additive existing IsAddLeftSphericalOrder] IsLeftSphericalOrder

/-- A relation `K : (Fin n → G) → Prop` on a group `G` (for `2 ≤ n`) is a **right-invariant
$n$-spherical order** (`main.tex:153–157`) if `IsSphericalOrder hn K` holds and `K` is preserved
under right multiplication by every `y : G`. -/
structure IsRightSphericalOrder {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n)
    (K : (Fin n → G) → Prop) : Prop where
  isSphericalOrder : IsSphericalOrder hn K
  mul_right : ∀ (x : Fin n → G) (y : G), K x → K (fun i ↦ x i * y)

/-- Additive counterpart of `IsRightSphericalOrder`. -/
structure IsAddRightSphericalOrder {G : Type*} [AddGroup G] {n : ℕ} (hn : 2 ≤ n)
    (K : (Fin n → G) → Prop) : Prop where
  isSphericalOrder : IsSphericalOrder hn K
  add_right : ∀ (x : Fin n → G) (y : G), K x → K (fun i ↦ x i + y)

attribute [to_additive existing IsAddRightSphericalOrder] IsRightSphericalOrder

/-- A group `G` is **left-$n$-spherically orderable** (`main.tex:153–157`) if it admits a
left-invariant $n$-spherical order. -/
@[to_additive IsAddLeftNSphericallyOrderable
  /-- An additive group `G` is **left-$n$-spherically orderable** if it admits a left-invariant
  $n$-spherical order. -/]
def IsLeftNSphericallyOrderable (n : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ (hn : 2 ≤ n) (K : (Fin n → G) → Prop), IsLeftSphericalOrder hn K

/-- A group `G` is **right-$n$-spherically orderable** (`main.tex:153–157`) if it admits a
right-invariant $n$-spherical order. -/
@[to_additive IsAddRightNSphericallyOrderable
  /-- An additive group `G` is **right-$n$-spherically orderable** if it admits a right-invariant
  $n$-spherical order. -/]
def IsRightNSphericallyOrderable (n : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ (hn : 2 ≤ n) (K : (Fin n → G) → Prop), IsRightSphericalOrder hn K

/-- A relation `K : (Fin n → G) → Prop` on a group `G` (for `2 ≤ n`) is a **bi-invariant
$n$-spherical order** if `IsSphericalOrder hn K` holds and `K` is preserved under both left
and right translation by every `y : G`. -/
structure IsBiInvariantSphericalOrder {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n)
    (K : (Fin n → G) → Prop) : Prop where
  isSphericalOrder : IsSphericalOrder hn K
  mul_right : ∀ (x : Fin n → G) (y : G), K x → K (fun i ↦ x i * y)
  mul_left : ∀ (x : Fin n → G) (y : G), K x → K (fun i ↦ y * x i)

/-- A relation `K : (Fin n → G) → Prop` on an additive group `G` (for `2 ≤ n`) is a
**bi-invariant $n$-spherical order** if `IsSphericalOrder hn K` holds and `K` is preserved
under both left and right addition by every `y : G`. -/
structure IsAddBiInvariantSphericalOrder {G : Type*} [AddGroup G] {n : ℕ} (hn : 2 ≤ n)
    (K : (Fin n → G) → Prop) : Prop where
  isSphericalOrder : IsSphericalOrder hn K
  add_right : ∀ (x : Fin n → G) (y : G), K x → K (fun i ↦ x i + y)
  add_left : ∀ (x : Fin n → G) (y : G), K x → K (fun i ↦ y + x i)

attribute [to_additive existing IsAddBiInvariantSphericalOrder] IsBiInvariantSphericalOrder

/-- `IsBiInvariantSphericalOrder` is equivalent to simultaneous left- and right-invariance. -/
@[to_additive isAddBiInvariantSphericalOrder_iff_left_and_right
  /-- `IsAddBiInvariantSphericalOrder` is equivalent to simultaneous left- and
  right-invariance. -/]
theorem isBiInvariantSphericalOrder_iff_left_and_right {G : Type*} [Group G] {n : ℕ}
    {hn : 2 ≤ n} {K : (Fin n → G) → Prop} :
    IsBiInvariantSphericalOrder hn K ↔ IsLeftSphericalOrder hn K ∧ IsRightSphericalOrder hn K :=
  ⟨fun h ↦ ⟨⟨h.isSphericalOrder, h.mul_left⟩, ⟨h.isSphericalOrder, h.mul_right⟩⟩,
    fun ⟨hl, hr⟩ ↦ ⟨hl.isSphericalOrder, hr.mul_right, hl.mul_left⟩⟩

/-- A group `G` is **$n$-spherically orderable** (`n ≥ 2`) if it admits a bi-invariant
$n$-spherical order. -/
@[to_additive IsAddNSphericallyOrderable
  /-- An additive group `G` is **$n$-spherically orderable** (`n ≥ 2`) if it admits a
  bi-invariant $n$-spherical order. -/]
def IsNSphericallyOrderable (n : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ (hn : 2 ≤ n) (K : (Fin n → G) → Prop), IsBiInvariantSphericalOrder hn K

/-- Definitional unfolding of `IsNSphericallyOrderable`. -/
@[to_additive isAddNSphericallyOrderable_def
  /-- Definitional unfolding of `IsAddNSphericallyOrderable`. -/]
theorem isNSphericallyOrderable_def (n : ℕ) (G : Type*) [Group G] :
    IsNSphericallyOrderable n G =
      ∃ (hn : 2 ≤ n) (K : (Fin n → G) → Prop), IsBiInvariantSphericalOrder hn K := rfl

/-- Characterization of `IsNSphericallyOrderable`. -/
@[to_additive (attr := simp, grind =) isAddNSphericallyOrderable_iff
  /-- Characterization of `IsAddNSphericallyOrderable`. -/]
theorem isNSphericallyOrderable_iff {n : ℕ} {G : Type*} [Group G] :
    IsNSphericallyOrderable n G ↔
      ∃ (hn : 2 ≤ n) (K : (Fin n → G) → Prop), IsBiInvariantSphericalOrder hn K := Iff.rfl

/-- Any $n$-spherically orderable group has `2 ≤ n`. -/
@[to_additive
  /-- Any $n$-spherically orderable additive group has `2 ≤ n`. -/]
theorem IsNSphericallyOrderable.two_le {n : ℕ} {G : Type*} [Group G]
    (h : IsNSphericallyOrderable n G) : 2 ≤ n := h.1

/-- The **spectrum of spherical orderability** $\mathrm{Sp}_{\mathrm{so}}(G)$ of a group `G`,
defined as `{n : ℕ | 2 ≤ n ∧ IsNSphericallyOrderable n G}`. -/
@[to_additive addSphericalSpectrum
  /-- The **spectrum of spherical orderability** $\mathrm{Sp}_{\mathrm{so}}(G)$ of an additive
  group `G`, defined as `{n : ℕ | 2 ≤ n ∧ IsAddNSphericallyOrderable n G}`. -/]
def sphericalSpectrum (G : Type*) [Group G] : Set ℕ :=
  {n : ℕ | IsNSphericallyOrderable n G}

/-- Definitional unfolding of `sphericalSpectrum`. -/
@[to_additive addSphericalSpectrum_def /-- Definitional unfolding of `addSphericalSpectrum`. -/]
theorem sphericalSpectrum_def (G : Type*) [Group G] :
    sphericalSpectrum G = {n : ℕ | IsNSphericallyOrderable n G} := rfl

/-- Membership characterization for `sphericalSpectrum`. -/
@[to_additive (attr := simp, grind =) mem_addSphericalSpectrum_iff
  /-- Membership characterization for `addSphericalSpectrum`. -/]
theorem mem_sphericalSpectrum_iff {n : ℕ} {G : Type*} [Group G] :
    n ∈ sphericalSpectrum G ↔ IsNSphericallyOrderable n G := Iff.rfl

/-- Every element of `sphericalSpectrum G` is at least `2`. -/
@[to_additive two_le_of_mem_addSphericalSpectrum
  /-- Every element of `addSphericalSpectrum G` is at least `2`. -/]
theorem two_le_of_mem_sphericalSpectrum {n : ℕ} {G : Type*} [Group G]
    (hn : n ∈ sphericalSpectrum G) : 2 ≤ n := hn.1

/-- Bridge between `addSphericalSpectrum G` and `sphericalSpectrum (Multiplicative G)`. -/
theorem addSphericalSpectrum_eq (G : Type*) [AddGroup G] :
    addSphericalSpectrum G = sphericalSpectrum (Multiplicative G) := by
  ext n
  simp only [mem_addSphericalSpectrum_iff, mem_sphericalSpectrum_iff,
    isAddNSphericallyOrderable_iff, isNSphericallyOrderable_iff]
  refine ⟨fun ⟨hn, K, hK⟩ ↦ ⟨hn, fun x ↦ K (fun i ↦ Multiplicative.toAdd (x i)),
    ⟨hK.isSphericalOrder.comp_injective Multiplicative.toAdd.injective,
      fun x y hx ↦ hK.add_right _ (Multiplicative.toAdd y) hx,
      fun x y hx ↦ hK.add_left _ (Multiplicative.toAdd y) hx⟩⟩,
    fun ⟨hn, K, hK⟩ ↦ ⟨hn, fun x ↦ K (fun i ↦ Multiplicative.ofAdd (x i)),
    ⟨hK.isSphericalOrder.comp_injective Multiplicative.ofAdd.injective,
      fun x y hx ↦ hK.mul_right _ (Multiplicative.ofAdd y) hx,
      fun x y hx ↦ hK.mul_left _ (Multiplicative.ofAdd y) hx⟩⟩⟩

/-- A group `G` is **spherically orderable** if `sphericalSpectrum G` is nonempty. -/
@[to_additive IsAddSphericallyOrderable
  /-- An additive group `G` is **spherically orderable** if `addSphericalSpectrum G` is
  nonempty. -/]
def IsSphericallyOrderable (G : Type*) [Group G] : Prop :=
  (sphericalSpectrum G).Nonempty

/-- Definitional unfolding of `IsSphericallyOrderable`. -/
@[to_additive isAddSphericallyOrderable_def
  /-- Definitional unfolding of `IsAddSphericallyOrderable`. -/]
theorem isSphericallyOrderable_def (G : Type*) [Group G] :
    IsSphericallyOrderable G = (sphericalSpectrum G).Nonempty := rfl

/-- Characterization of `IsSphericallyOrderable`. -/
@[to_additive (attr := simp, grind =) isAddSphericallyOrderable_iff
  /-- Characterization of `IsAddSphericallyOrderable`. -/]
theorem isSphericallyOrderable_iff {G : Type*} [Group G] :
    IsSphericallyOrderable G ↔ (sphericalSpectrum G).Nonempty := Iff.rfl

/-- A group `G` is **totally spherically orderable** if `sphericalSpectrum G = {n | 2 ≤ n}`. -/
@[to_additive IsAddTotallySphericallyOrderable
  /-- An additive group `G` is **totally spherically orderable** if
  `addSphericalSpectrum G = {n | 2 ≤ n}`. -/]
def IsTotallySphericallyOrderable (G : Type*) [Group G] : Prop :=
  sphericalSpectrum G = {n : ℕ | 2 ≤ n}

/-- Definitional unfolding of `IsTotallySphericallyOrderable`. -/
@[to_additive isAddTotallySphericallyOrderable_def
  /-- Definitional unfolding of `IsAddTotallySphericallyOrderable`. -/]
theorem isTotallySphericallyOrderable_def (G : Type*) [Group G] :
    IsTotallySphericallyOrderable G = (sphericalSpectrum G = {n : ℕ | 2 ≤ n}) := rfl

/-- Characterization of `IsTotallySphericallyOrderable`. -/
@[to_additive (attr := simp, grind =) isAddTotallySphericallyOrderable_iff
  /-- Characterization of `IsAddTotallySphericallyOrderable`. -/]
theorem isTotallySphericallyOrderable_iff {G : Type*} [Group G] :
    IsTotallySphericallyOrderable G ↔ sphericalSpectrum G = {n : ℕ | 2 ≤ n} := Iff.rfl

/-- A group `G` is **almost totally spherically orderable** if `(sphericalSpectrum G)ᶜ` is
finite (i.e. `sphericalSpectrum G` is cofinite in `ℕ`). -/
@[to_additive IsAddAlmostTotallySphericallyOrderable
  /-- An additive group `G` is **almost totally spherically orderable** if
  `(addSphericalSpectrum G)ᶜ` is finite. -/]
def IsAlmostTotallySphericallyOrderable (G : Type*) [Group G] : Prop :=
  (sphericalSpectrum G)ᶜ.Finite

/-- Definitional unfolding of `IsAlmostTotallySphericallyOrderable`. -/
@[to_additive isAddAlmostTotallySphericallyOrderable_def
  /-- Definitional unfolding of `IsAddAlmostTotallySphericallyOrderable`. -/]
theorem isAlmostTotallySphericallyOrderable_def (G : Type*) [Group G] :
    IsAlmostTotallySphericallyOrderable G = (sphericalSpectrum G)ᶜ.Finite := rfl

/-- Characterization of `IsAlmostTotallySphericallyOrderable`. -/
@[to_additive (attr := simp, grind =) isAddAlmostTotallySphericallyOrderable_iff
  /-- Characterization of `IsAddAlmostTotallySphericallyOrderable`. -/]
theorem isAlmostTotallySphericallyOrderable_iff {G : Type*} [Group G] :
    IsAlmostTotallySphericallyOrderable G ↔ (sphericalSpectrum G)ᶜ.Finite := Iff.rfl

/-- Every totally spherically orderable group is almost totally spherically orderable. -/
@[to_additive IsAddTotallySphericallyOrderable.isAddAlmostTotallySphericallyOrderable
  /-- Every totally spherically orderable additive group is almost totally spherically
  orderable. -/]
theorem IsTotallySphericallyOrderable.isAlmostTotallySphericallyOrderable {G : Type*} [Group G]
    (h : IsTotallySphericallyOrderable G) : IsAlmostTotallySphericallyOrderable G := by
  rw [isAlmostTotallySphericallyOrderable_iff, h]
  have hsub : ({n : ℕ | 2 ≤ n} : Set ℕ)ᶜ ⊆ {0, 1} := by
    intro n hn
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  exact ((Set.finite_singleton 1).insert 0).subset hsub

/-- A group `G` is **not spherically orderable in any way** if `sphericalSpectrum G = ∅`. -/
@[to_additive IsAddNotSphericallyOrderable
  /-- An additive group `G` is **not spherically orderable in any way** if
  `addSphericalSpectrum G = ∅`. -/]
def IsNotSphericallyOrderable (G : Type*) [Group G] : Prop :=
  sphericalSpectrum G = ∅

/-- Definitional unfolding of `IsNotSphericallyOrderable`. -/
@[to_additive isAddNotSphericallyOrderable_def
  /-- Definitional unfolding of `IsAddNotSphericallyOrderable`. -/]
theorem isNotSphericallyOrderable_def (G : Type*) [Group G] :
    IsNotSphericallyOrderable G = (sphericalSpectrum G = ∅) := rfl

/-- Characterization of `IsNotSphericallyOrderable`. -/
@[to_additive (attr := simp, grind =) isAddNotSphericallyOrderable_iff
  /-- Characterization of `IsAddNotSphericallyOrderable`. -/]
theorem isNotSphericallyOrderable_iff {G : Type*} [Group G] :
    IsNotSphericallyOrderable G ↔ sphericalSpectrum G = ∅ := Iff.rfl

/-- A group `G` is **almost not spherically orderable in any way** if `sphericalSpectrum G`
is finite. -/
@[to_additive IsAddAlmostNotSphericallyOrderable
  /-- An additive group `G` is **almost not spherically orderable in any way** if
  `addSphericalSpectrum G` is finite. -/]
def IsAlmostNotSphericallyOrderable (G : Type*) [Group G] : Prop :=
  (sphericalSpectrum G).Finite

/-- Definitional unfolding of `IsAlmostNotSphericallyOrderable`. -/
@[to_additive isAddAlmostNotSphericallyOrderable_def
  /-- Definitional unfolding of `IsAddAlmostNotSphericallyOrderable`. -/]
theorem isAlmostNotSphericallyOrderable_def (G : Type*) [Group G] :
    IsAlmostNotSphericallyOrderable G = (sphericalSpectrum G).Finite := rfl

/-- Characterization of `IsAlmostNotSphericallyOrderable`. -/
@[to_additive (attr := simp, grind =) isAddAlmostNotSphericallyOrderable_iff
  /-- Characterization of `IsAddAlmostNotSphericallyOrderable`. -/]
theorem isAlmostNotSphericallyOrderable_iff {G : Type*} [Group G] :
    IsAlmostNotSphericallyOrderable G ↔ (sphericalSpectrum G).Finite := Iff.rfl

/-- Every non-spherically-orderable group is almost not spherically orderable. -/
@[to_additive IsAddNotSphericallyOrderable.isAddAlmostNotSphericallyOrderable
  /-- Every non-spherically-orderable additive group is almost not spherically orderable. -/]
theorem IsNotSphericallyOrderable.isAlmostNotSphericallyOrderable {G : Type*} [Group G]
    (h : IsNotSphericallyOrderable G) : IsAlmostNotSphericallyOrderable G := by
  rw [isAlmostNotSphericallyOrderable_iff, h]
  exact Set.finite_empty

end Papers.arxiv_2407_13600

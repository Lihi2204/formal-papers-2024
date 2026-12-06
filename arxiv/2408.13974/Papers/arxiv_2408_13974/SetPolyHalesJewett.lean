module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Restricted van der Waerden
   Theorem for Nilprogressions", arXiv:2408.13974, https://arxiv.org/abs/2408.13974, DOI:
   https://doi.org/10.37236/13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.SetPolynomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Set-Polynomial Hales--Jewett Theorem for Additive Groups and Finite-Alphabet Words

This module proves a synchronized set-polynomial and Hales--Jewett Ramsey theorem on
`G × (Fin N → Λ)` for arbitrary additive commutative groups `G`, finite alphabets `Λ`, and finite
color palettes `κ`, under standard Lean axioms.

Given a finite family of additive set-polynomials `p i : Finset (Fin N) → G` of bounded degree with
`p i ∅ = 0`, paired with letters `ℓ i : Λ` and a base letter `a₀ : Λ`, any finite coloring of
`G × (Fin N → Λ)` yields a basepoint `g₀ : G`, a nonempty wildcard set `α : Finset (Fin N)`, and
a base word `w : Fin N → Λ` such that `(g₀, replaceWord w α a₀)` and all
`(p i α + g₀, replaceWord w α (ℓ i))` are monochromatic (`exists_mono_addSetPolynomial_word`).

## Main declarations

- `Papers.«arxiv-2408.13974».replaceWord`: replaces a word `w : Fin N → Λ` by a constant letter
  `a : Λ` on a subset `α : Finset (Fin N)`.
- `Papers.«arxiv-2408.13974».exists_mono_addSetPolynomial_word`: uniform synchronized
  set-polynomial and Hales--Jewett Ramsey theorem on `G × (Fin N → Λ)`.
- `Papers.«arxiv-2408.13974».isAddSetPolynomialOfDegLe_sum_pow_smul`: degree-bound verification for
  `(∑ i ∈ α, f i) ^ m • c` as an additive set-polynomial.
-/

public section

namespace Papers.arxiv_2408_13974

section WordReplacement

/-- Replace the entries of a word `w : Fin N → Λ` on a wildcard set `α : Finset (Fin N)` by the
letter `a : Λ`. -/
@[expose] def replaceWord {N : ℕ} {Λ : Type*} (w : Fin N → Λ) (α : Finset (Fin N))
    (a : Λ) : Fin N → Λ :=
  fun j ↦ if j ∈ α then a else w j

/-- Definitional equality for `replaceWord`. -/
theorem replaceWord_def {N : ℕ} {Λ : Type*} (w : Fin N → Λ) (α : Finset (Fin N)) (a : Λ) :
    replaceWord w α a = fun j ↦ if j ∈ α then a else w j := rfl

/-- Pointwise evaluation of `replaceWord`. -/
@[simp, grind =]
theorem replaceWord_apply {N : ℕ} {Λ : Type*} (w : Fin N → Λ) (α : Finset (Fin N)) (a : Λ)
    (j : Fin N) :
    replaceWord w α a j = if j ∈ α then a else w j := rfl

/-- Replacing on the empty set leaves a word unchanged. -/
@[simp, grind =]
theorem replaceWord_empty {N : ℕ} {Λ : Type*} (w : Fin N → Λ) (a : Λ) :
    replaceWord w ∅ a = w := by
  funext j; simp

private lemma replaceWord_of_forall_eq {N : ℕ} {Λ : Type*} {w : Fin N → Λ} {α : Finset (Fin N)}
    {a : Λ} (h : ∀ j ∈ α, w j = a) : replaceWord w α a = w := by
  funext j
  by_cases hj : j ∈ α
  · simp [hj, h j hj]
  · simp [hj]

private lemma replaceWord_idem {N : ℕ} {Λ : Type*} (w : Fin N → Λ) (α : Finset (Fin N))
    (a b : Λ) : replaceWord (replaceWord w α a) α b = replaceWord w α b := by
  funext j; by_cases hj : j ∈ α <;> simp [hj]

private lemma replaceWord_addCases_union {N₁ N₂ : ℕ} {Λ : Type*} (wL : Fin N₁ → Λ)
    (wR : Fin N₂ → Λ) (β : Finset (Fin N₁)) (γ : Finset (Fin N₂)) (a : Λ) :
    replaceWord (Fin.addCases wL wR)
        (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) a =
      Fin.addCases (replaceWord wL β a) (replaceWord wR γ a) := by
  funext j
  induction j using Fin.addCases with
  | left jL =>
    have h1 : Fin.castAdd N₂ jL ∉ γ.map (Fin.natAddEmb N₁) := by
      simp only [Finset.mem_map, Fin.natAddEmb_apply]
      rintro ⟨jR, _, h⟩
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    have h2 : Fin.castAdd N₂ jL ∈ β.map (Fin.castAddEmb N₂) ↔ jL ∈ β := by
      simp only [Finset.mem_map, Fin.castAddEmb_apply]
      constructor
      · rintro ⟨x, hx, h⟩
        have hv : x.1 = jL.1 := by simpa [Fin.val_castAdd] using congrArg Fin.val h
        rwa [Fin.ext hv] at hx
      · intro hj; exact ⟨jL, hj, rfl⟩
    simp [replaceWord, Fin.addCases_left, Finset.mem_union, h1, h2]
  | right jR =>
    have h1 : Fin.natAdd N₁ jR ∈ γ.map (Fin.natAddEmb N₁) ↔ jR ∈ γ := by
      simp only [Finset.mem_map, Fin.natAddEmb_apply]
      constructor
      · rintro ⟨x, hx, h⟩
        have hv : x.1 = jR.1 := by simpa [Fin.val_natAdd] using congrArg Fin.val h
        rwa [Fin.ext hv] at hx
      · intro hj; exact ⟨jR, hj, rfl⟩
    have h2 : Fin.natAdd N₁ jR ∉ β.map (Fin.castAddEmb N₂) := by
      simp only [Finset.mem_map, Fin.castAddEmb_apply]
      rintro ⟨jL, _, h⟩
      have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    simp [replaceWord, Fin.addCases_right, Finset.mem_union, h1, h2]

private lemma replaceWord_addCases_union_left {N₁ N₂ : ℕ} {Λ : Type*} (wL : Fin N₁ → Λ)
    (wR : Fin N₂ → Λ) (β : Finset (Fin N₁)) (γ : Finset (Fin N₂)) (a : Λ) :
    replaceWord (Fin.addCases wL wR)
        (β.map (Fin.castAddEmb N₂) ∪ γ.map (Fin.natAddEmb N₁)) a =
      Fin.addCases (replaceWord wL β a) (replaceWord wR γ a) := by
  rw [Finset.union_comm]; exact replaceWord_addCases_union wL wR β γ a

private lemma replaceWord_addCases_right {N₁ N₂ : ℕ} {Λ : Type*} (wL : Fin N₁ → Λ)
    (wR : Fin N₂ → Λ) (γ : Finset (Fin N₂)) (a : Λ) :
    replaceWord (Fin.addCases wL wR) (γ.map (Fin.natAddEmb N₁)) a =
      Fin.addCases wL (replaceWord wR γ a) := by
  simpa using replaceWord_addCases_union wL wR ∅ γ a

private lemma replaceWord_addCases_left {N₁ N₂ : ℕ} {Λ : Type*} (wL : Fin N₁ → Λ)
    (wR : Fin N₂ → Λ) (β : Finset (Fin N₁)) (a : Λ) :
    replaceWord (Fin.addCases wL wR) (β.map (Fin.castAddEmb N₂)) a =
      Fin.addCases (replaceWord wL β a) wR := by
  simpa using replaceWord_addCases_union wL wR β ∅ a

end WordReplacement

section ColorFocusingWord

open Combinatorics

private lemma isAddSetPolynomialOfDegLe_union_sub_local {N₁ N₂ d : ℕ} {G : Type*} [AddCommGroup G]
    {p : Finset (Fin (N₁ + N₂)) → G} (hp : IsAddSetPolynomialOfDegLe d p) (hp0 : p ∅ = 0)
    (β : Finset (Fin N₁)) :
    IsAddSetPolynomialOfDegLe d
      (fun α : Finset (Fin N₂) ↦
        p (α.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
          p (β.map (Fin.castAddEmb N₂))) := by
  cases d with
  | zero =>
    rcases isAddSetPolynomialOfDegLe_zero_iff.mp hp with ⟨g, hg⟩
    simpa [hg, sub_self] using isAddSetPolynomialOfDegLe_zero (S := Fin N₂) (G := G) 0
  | succ e =>
    simpa only [sub_add_cancel] using
      ((isAddSetPolynomialOfDegLe_union_sub_sub hp hp0 β).1.mono (Nat.le_succ e)).add
        (hp.comp_finsetMap (Fin.natAddEmb N₁))

private lemma isDershowitzMannaLT_of_count_lt {M N : Multiset ℕ} {k₀ : ℕ}
    (hk₀ : M.count k₀ < N.count k₀) (hgt : ∀ k, k₀ < k → M.count k ≤ N.count k) :
    Multiset.IsDershowitzMannaLT M N := by
  refine ⟨M ∩ N, M - N, N - M, ?_, ?_, ?_, ?_⟩
  · intro hZ
    have hmem : k₀ ∈ N - M := Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega)
    rw [hZ] at hmem; exact Multiset.notMem_zero k₀ hmem
  · ext k; rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
  · ext k; rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
  · intro y hy
    have hpos : 0 < (M - N).count y := Multiset.count_pos.mpr hy
    rw [Multiset.count_sub] at hpos
    have hlt : y < k₀ := by
      by_contra hge
      rcases lt_or_eq_of_le (not_lt.mp hge) with h | rfl
      · exact absurd (hgt y h) (by omega)
      · omega
    exact ⟨k₀, Multiset.count_pos.mp (by rw [Multiset.count_sub]; omega), hlt⟩

private lemma finset_map_count_eq_card {α : Type*} (s : Finset α) (f : α → ℕ) (k : ℕ) :
    (s.val.map f).count k = (s.filter (fun x ↦ f x = k)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.count_cons,
      Finset.filter_insert]
    by_cases h : f a = k
    · have ha' : a ∉ s.filter (fun x ↦ f x = k) := fun hx ↦ ha (Finset.mem_filter.mp hx).1
      simp [h, Finset.card_insert_of_notMem ha', ih]
    · simp [h, Ne.symm h, ih]

private lemma finite_intBox {ι : Type} [Finite ι] (R : ℕ) :
    Finite {z : ι → ℤ // ∀ x, |z x| ≤ (R : ℤ)} := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Finite.of_injective
    (fun (z : {z : ι → ℤ // ∀ x, |z x| ≤ (R : ℤ)}) x ↦
      (⟨z.1 x, Finset.mem_Icc.mpr (abs_le.mp (z.2 x))⟩ : Finset.Icc (-(R : ℤ)) (R : ℤ))) ?_
  intro z₁ z₂ h; ext x; exact congrArg Subtype.val (congrFun h x)

private lemma fin_snoc_injective {α : Type*} {t : ℕ} {f : Fin t → α} {x : α}
    (hf : Function.Injective f) (hx : ∀ i, f i ≠ x) : Function.Injective (Fin.snoc f x) := by
  intro k₁ k₂; refine Fin.lastCases ?_ ?_ k₁ <;> refine Fin.lastCases ?_ ?_ k₂
  · intro _; rfl
  · intro i h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h.symm (hx i)
  · intro i h; simp only [Fin.snoc_last, Fin.snoc_castSucc] at h; exact absurd h (hx i)
  · intro i₁ i₂ h; simp only [Fin.snoc_castSucc] at h; exact congrArg Fin.castSucc (hf h)

private def unitVec {α : Type*} [DecidableEq α] (p q : α) : ℤ :=
  if q = p then 1 else 0

private lemma abs_unitVec_le {α : Type*} [DecidableEq α] (p q : α) : |unitVec p q| ≤ 1 := by
  simp only [unitVec]; split_ifs <;> norm_num

private lemma unitVec_ne_zero {α : Type*} [DecidableEq α] (p : α) : unitVec p ≠ 0 := fun h ↦ by
  have := congrFun h p; simp [unitVec] at this

private abbrev SymbTerm (d M : ℕ) : Type := Fin d × {v : Fin M → ℤ // v ≠ 0}

private noncomputable def sigTermSet {d M r : ℕ} {Λ : Type*} [DecidableEq Λ]
    (sig : Fin r → SymbTerm d M) (ℓ : Fin r → Λ) : Finset (SymbTerm d M × Λ) :=
  Finset.univ.image (fun i ↦ (sig i, ℓ i))

private noncomputable def sigWeight {d M r : ℕ} {Λ : Type*} [DecidableEq Λ]
    (sig : Fin r → SymbTerm d M) (ℓ : Fin r → Λ) : Multiset ℕ :=
  (sigTermSet sig ℓ).val.map (fun x ↦ x.1.1.1)

private lemma sigWeight_count_eq {d M r : ℕ} {Λ : Type*} [DecidableEq Λ]
    (sig : Fin r → SymbTerm d M) (ℓ : Fin r → Λ) (k : ℕ) :
    (sigWeight sig ℓ).count k =
      ((sigTermSet sig ℓ).filter (fun x ↦ x.1.1.1 = k)).card := by
  classical
  exact finset_map_count_eq_card (sigTermSet sig ℓ) (fun x ↦ x.1.1.1) k

private def extendVec {M : ℕ} (R : ℕ) (v : Fin M → ℤ) : Fin (M + R) → ℤ :=
  Fin.addCases (motive := fun _ ↦ ℤ) v (fun _ ↦ 0)

private lemma extendVec_ne_zero {M R : ℕ} {v : Fin M → ℤ} (hv : v ≠ 0) : extendVec R v ≠ 0 := by
  intro h; apply hv; ext j; simpa [extendVec] using congrFun h (Fin.castAdd R j)

private structure SymbInst {d M r : ℕ} (sig : Fin r → SymbTerm d M) (N : ℕ)
    (G : Type*) [AddCommGroup G] where
  basis : Fin d → Fin M → Finset (Fin N) → G
  basis_deg : ∀ e j, IsAddSetPolynomialOfDegLe (e.1 + 1) (basis e j)
  basis_empty : ∀ e j, basis e j ∅ = 0
  tail : Fin r → Finset (Fin N) → G
  tail_deg : ∀ i, IsAddSetPolynomialOfDegLe (sig i).1.1 (tail i)
  tail_empty : ∀ i, tail i ∅ = 0

private def SymbInst.eval {d M r N : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*} [AddCommGroup G]
    (inst : SymbInst sig N G) (i : Fin r) (α : Finset (Fin N)) : G :=
  (∑ j : Fin M, (sig i).2.1 j • inst.basis (sig i).1 j α) + inst.tail i α

private lemma SymbInst.eval_empty {d M r N : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig N G) (i : Fin r) : inst.eval i ∅ = 0 := by
  simp [SymbInst.eval, inst.basis_empty, inst.tail_empty]

private lemma SymbInst.eval_deg {d M r N : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig N G) (i : Fin r) :
    IsAddSetPolynomialOfDegLe ((sig i).1.1 + 1) (inst.eval i) :=
  (isAddSetPolynomialOfDegLe_finset_sum Finset.univ fun j _ ↦
    (inst.basis_deg (sig i).1 j).zsmul _).add ((inst.tail_deg i).mono (Nat.le_succ _))

private def SymbInst.linComb {d M r N : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig N G) : (Fin r × Finset (Fin N) → ℤ) →+ G where
  toFun z := ∑ p : Fin r × Finset (Fin N), z p • inst.eval p.1 p.2
  map_zero' := by simp
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]

private lemma SymbInst.linComb_unitVec {d M r N : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig N G) (p : Fin r × Finset (Fin N)) :
    inst.linComb (unitVec p) = inst.eval p.1 p.2 := by
  simp [SymbInst.linComb, unitVec]

private lemma abs_sum_smul_le {ι κ : Type} [Fintype ι] {c : ι → ℤ} {f : ι → κ → ℤ} {A B : ℕ}
    (hc : ∀ x, |c x| ≤ (A : ℤ)) (hf : ∀ x y, |f x y| ≤ (B : ℤ)) (y : κ) :
    |(∑ x : ι, c x • f x) y| ≤ ((Fintype.card ι * (A * B) : ℕ) : ℤ) := by
  classical
  have hsum : (∑ x : ι, c x • f x) y = ∑ x : ι, c x • f x y :=
    Finset.sum_apply y Finset.univ (fun x ↦ c x • f x)
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ x : ι, |c x • f x y|
      = ∑ x : ι, |c x| * |f x y| := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [smul_eq_mul, abs_mul]
    _ ≤ ∑ _x : ι, (A : ℤ) * (B : ℤ) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        exact mul_le_mul (hc x) (hf x y) (abs_nonneg _) (Int.natCast_nonneg A)
    _ = ((Fintype.card ι * (A * B) : ℕ) : ℤ) := by
        simp [Finset.sum_const]

private def SymbInst.pullbackLeft {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) : SymbInst sig N₁ G where
  basis e j α := inst.basis e j (α.map (Fin.castAddEmb N₂))
  basis_deg e j := (inst.basis_deg e j).comp_finsetMap _
  basis_empty e j := by simp [inst.basis_empty]
  tail i α := inst.tail i (α.map (Fin.castAddEmb N₂))
  tail_deg i := (inst.tail_deg i).comp_finsetMap _
  tail_empty i := by simp [inst.tail_empty]

private lemma SymbInst.pullbackLeft_eval {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i : Fin r)
    (α : Finset (Fin N₁)) :
    inst.pullbackLeft.eval i α = inst.eval i (α.map (Fin.castAddEmb N₂)) := rfl

private def activePairs {d M r : ℕ} (sig : Fin r → SymbTerm d M) (i₀ : Fin r)
    (N₁ : ℕ) : Finset (Fin r × Finset (Fin N₁)) :=
  Finset.univ.filter (fun p ↦ ¬ ((sig i₀).1.1 = 0 ∧ sig p.1 = sig i₀))

private noncomputable def shiftSig {d M r : ℕ} (sig : Fin r → SymbTerm d M) (i₀ : Fin r)
    (N₁ : ℕ) (idx : Fin (activePairs sig i₀ N₁).card) :
    SymbTerm d (M + (activePairs sig i₀ N₁).card) :=
  let A := activePairs sig i₀ N₁
  let p := (A.equivFin.symm idx).1
  if hsig : sig p.1 = sig i₀ then
    ⟨⟨(sig i₀).1.1 - 1, by have := (sig i₀).1.isLt; omega⟩,
      ⟨unitVec (Fin.natAdd M idx), unitVec_ne_zero _⟩⟩
  else if he : (sig p.1).1 = (sig i₀).1 then
    ⟨(sig i₀).1, ⟨extendVec A.card ((sig p.1).2.1 - (sig i₀).2.1),
      extendVec_ne_zero fun hsub ↦
        hsig (Prod.ext he (Subtype.ext (sub_eq_zero.mp hsub)))⟩⟩
  else
    ⟨(sig p.1).1, ⟨extendVec A.card (sig p.1).2.1, extendVec_ne_zero (sig p.1).2.2⟩⟩

private noncomputable def shiftLet {d M r : ℕ} {Λ : Type*} (sig : Fin r → SymbTerm d M)
    (ℓ : Fin r → Λ) (i₀ : Fin r) (N₁ : ℕ) (idx : Fin (activePairs sig i₀ N₁).card) : Λ :=
  ℓ ((activePairs sig i₀ N₁).equivFin.symm idx).1.1

private lemma sigWeight_shiftSig_lt {d M r : ℕ} {Λ : Type*} [DecidableEq Λ]
    (sig : Fin r → SymbTerm d M) (ℓ : Fin r → Λ) (i₀ : Fin r) (N₁ : ℕ) :
    Multiset.IsDershowitzMannaLT
      (sigWeight (shiftSig sig i₀ N₁) (shiftLet sig ℓ i₀ N₁)) (sigWeight sig ℓ) := by
  classical
  let A := activePairs sig i₀ N₁
  let e₀ := (sig i₀).1
  refine isDershowitzMannaLT_of_count_lt (k₀ := e₀.1) ?_ ?_
  · rw [sigWeight_count_eq, sigWeight_count_eq]
    let S₀ := (sigTermSet sig ℓ).filter (fun x ↦ x.1.1.1 = e₀.1)
    have hi₀_mem : (sig i₀, ℓ i₀) ∈ S₀ := by
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      unfold sigTermSet
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i₀)
    let S₀' := S₀.filter (fun x ↦ x.1 ≠ sig i₀)
    let lift0 : {x // x ∈ S₀'} → SymbTerm d (M + A.card) × Λ := fun x ↦
      have hx_lvl : x.1.1.1 = e₀ := Fin.ext (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2
      have hx_ne : x.1.1 ≠ sig i₀ := (Finset.mem_filter.mp x.2).2
      (⟨e₀, ⟨extendVec A.card (x.1.1.2.1 - (sig i₀).2.1),
        extendVec_ne_zero fun hsub ↦ hx_ne (Prod.ext hx_lvl (Subtype.ext (sub_eq_zero.mp hsub)))⟩⟩,
        x.1.2)
    have hsub : (sigTermSet (shiftSig sig i₀ N₁) (shiftLet sig ℓ i₀ N₁)).filter
          (fun x ↦ x.1.1.1 = e₀.1) ⊆ S₀'.attach.image lift0 := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx_img, hx_lvl⟩
      unfold sigTermSet at hx_img
      rcases Finset.mem_image.mp hx_img with ⟨idx, _, rfl⟩
      let p := (A.equivFin.symm idx).1
      have hp_eq : ((activePairs sig i₀ N₁).equivFin.symm idx).1 = p := rfl
      simp only [shiftSig, shiftLet, hp_eq] at hx_lvl ⊢
      split_ifs at hx_lvl with hsig he
      · have hpos : 0 < e₀.1 :=
          Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_filter.mp (A.equivFin.symm idx).2).2 ⟨h0, hsig⟩
        dsimp only [e₀] at hx_lvl hpos; omega
      · simp only [hsig, he, ↓reduceDIte]
        have hx_mem : (sig p.1, ℓ p.1) ∈ S₀' := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, congrArg Fin.val he⟩, hsig⟩
          unfold sigTermSet
          exact Finset.mem_image_of_mem _ (Finset.mem_univ p.1)
        exact Finset.mem_image.mpr ⟨⟨(sig p.1, ℓ p.1), hx_mem⟩, Finset.mem_attach _ _, rfl⟩
      · exact absurd (Fin.ext hx_lvl) he
    have hlt_card : S₀'.card < S₀.card :=
      Finset.card_lt_card ⟨Finset.filter_subset _ _, fun h ↦
        (Finset.mem_filter.mp (h hi₀_mem)).2 rfl⟩
    calc ((sigTermSet (shiftSig sig i₀ N₁) (shiftLet sig ℓ i₀ N₁)).filter
            (fun x ↦ x.1.1.1 = e₀.1)).card
        ≤ (S₀'.attach.image lift0).card := Finset.card_le_card hsub
      _ ≤ S₀'.attach.card := Finset.card_image_le
      _ = S₀'.card := Finset.card_attach
      _ < S₀.card := hlt_card
  · intro k hk
    rw [sigWeight_count_eq, sigWeight_count_eq]
    let liftk : SymbTerm d M × Λ → SymbTerm d (M + A.card) × Λ := fun x ↦
      (⟨x.1.1, ⟨extendVec A.card x.1.2.1, extendVec_ne_zero x.1.2.2⟩⟩, x.2)
    have hsub : (sigTermSet (shiftSig sig i₀ N₁) (shiftLet sig ℓ i₀ N₁)).filter
          (fun x ↦ x.1.1.1 = k) ⊆
        ((sigTermSet sig ℓ).filter (fun x ↦ x.1.1.1 = k)).image liftk := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx_img, hx_lvl⟩
      unfold sigTermSet at hx_img
      rcases Finset.mem_image.mp hx_img with ⟨idx, _, rfl⟩
      let p := (A.equivFin.symm idx).1
      have hp_eq : ((activePairs sig i₀ N₁).equivFin.symm idx).1 = p := rfl
      simp only [shiftSig, shiftLet, hp_eq] at hx_lvl ⊢
      split_ifs at hx_lvl with hsig he
      · dsimp only [e₀] at hx_lvl hk; omega
      · dsimp only [e₀] at hx_lvl hk; omega
      · simp only [hsig, he, ↓reduceDIte]
        refine Finset.mem_image.mpr ⟨(sig p.1, ℓ p.1), Finset.mem_filter.mpr ⟨?_, hx_lvl⟩, rfl⟩
        unfold sigTermSet
        exact Finset.mem_image_of_mem _ (Finset.mem_univ p.1)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

private def shiftDelta {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i₀ i : Fin r)
    (β : Finset (Fin N₁)) (γ : Finset (Fin N₂)) : G :=
  inst.eval i (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
    inst.eval i (β.map (Fin.castAddEmb N₂)) - inst.eval i₀ (γ.map (Fin.natAddEmb N₁))

private def shiftRem {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i : Fin r)
    (β : Finset (Fin N₁)) (γ : Finset (Fin N₂)) : G :=
  (∑ j : Fin M, (sig i).2.1 j •
    (inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
      inst.basis (sig i).1 j (β.map (Fin.castAddEmb N₂)) -
      inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁)))) +
    (inst.tail i (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
      inst.tail i (β.map (Fin.castAddEmb N₂)))

private lemma shiftRem_deg_and_empty {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M} {G : Type*}
    [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i : Fin r) (β : Finset (Fin N₁)) :
    IsAddSetPolynomialOfDegLe (sig i).1.1 (shiftRem inst i β) ∧ shiftRem inst i β ∅ = 0 := by
  have hsum : IsAddSetPolynomialOfDegLe (sig i).1.1
      (fun γ ↦ ∑ j : Fin M, (sig i).2.1 j •
        (inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
          inst.basis (sig i).1 j (β.map (Fin.castAddEmb N₂)) -
          inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁)))) :=
    isAddSetPolynomialOfDegLe_finset_sum Finset.univ fun j _ ↦
      (isAddSetPolynomialOfDegLe_union_sub_sub
        (inst.basis_deg (sig i).1 j) (inst.basis_empty (sig i).1 j) β).1.zsmul _
  exact ⟨hsum.add (isAddSetPolynomialOfDegLe_union_sub_local
    (inst.tail_deg i) (inst.tail_empty i) β), by simp [shiftRem, inst.basis_empty]⟩

private lemma shiftDelta_eq_lead_add_rem {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i₀ i : Fin r)
    (β : Finset (Fin N₁)) (γ : Finset (Fin N₂)) :
    shiftDelta inst i₀ i β γ =
      (∑ j : Fin M, (sig i).2.1 j • inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁))) +
        shiftRem inst i β γ - inst.eval i₀ (γ.map (Fin.natAddEmb N₁)) := by
  simp only [shiftDelta, shiftRem, SymbInst.eval]
  have hdist : (∑ j : Fin M, (sig i).2.1 j •
      inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂))) -
    (∑ j : Fin M, (sig i).2.1 j • inst.basis (sig i).1 j (β.map (Fin.castAddEmb N₂))) =
    (∑ j : Fin M, (sig i).2.1 j • inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁))) +
    ∑ j : Fin M, (sig i).2.1 j •
      (inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
        inst.basis (sig i).1 j (β.map (Fin.castAddEmb N₂)) -
        inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_sub]; abel
  calc _ = ((∑ j : Fin M, (sig i).2.1 j •
          inst.basis (sig i).1 j (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂))) -
        (∑ j : Fin M, (sig i).2.1 j • inst.basis (sig i).1 j (β.map (Fin.castAddEmb N₂)))) +
        (inst.tail i (γ.map (Fin.natAddEmb N₁) ∪ β.map (Fin.castAddEmb N₂)) -
          inst.tail i (β.map (Fin.castAddEmb N₂))) -
        ((∑ j : Fin M, (sig i₀).2.1 j • inst.basis (sig i₀).1 j (γ.map (Fin.natAddEmb N₁))) +
          inst.tail i₀ (γ.map (Fin.natAddEmb N₁))) := by abel
    _ = _ := by rw [hdist]; abel

private lemma shiftDelta_eq_rem_sub_tail_of_sig_eq {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) {i₀ i : Fin r}
    (hsig : sig i = sig i₀) (β : Finset (Fin N₁)) (γ : Finset (Fin N₂)) :
    shiftDelta inst i₀ i β γ = shiftRem inst i β γ - inst.tail i₀ (γ.map (Fin.natAddEmb N₁)) := by
  rw [shiftDelta_eq_lead_add_rem, SymbInst.eval, hsig]; abel

private lemma shiftDelta_eq_zero_of_notMem_activePairs {d M r N₁ N₂ : ℕ}
    {sig : Fin r → SymbTerm d M} {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G)
    {i₀ : Fin r} {p : Fin r × Finset (Fin N₁)} (hp : p ∉ activePairs sig i₀ N₁)
    (γ : Finset (Fin N₂)) : shiftDelta inst i₀ p.1 p.2 γ = 0 := by
  have hcond : (sig i₀).1.1 = 0 ∧ sig p.1 = sig i₀ := by simpa [activePairs] using hp
  have hr := (shiftRem_deg_and_empty inst p.1 p.2).1; rw [hcond.2, hcond.1] at hr
  have ht := (inst.tail_deg i₀).comp_finsetMap (Fin.natAddEmb N₁); rw [hcond.1] at ht
  rcases isAddSetPolynomialOfDegLe_zero_iff.mp (hr.sub ht) with ⟨g, hg⟩
  have hg0 : g = 0 := by
    simpa [(shiftRem_deg_and_empty inst p.1 p.2).2, inst.tail_empty] using (hg ∅).symm
  rw [shiftDelta_eq_rem_sub_tail_of_sig_eq inst hcond.2, hg γ, hg0]

private noncomputable def SymbInst.shiftRight {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i₀ : Fin r)
    (hi₀_min : ∀ i : Fin r, (sig i₀).1 ≤ (sig i).1) :
    SymbInst (shiftSig sig i₀ N₁) N₂ G :=
  let A := activePairs sig i₀ N₁
  let bFun : Fin d → Fin (M + A.card) → Finset (Fin N₂) → G := fun e ↦
    Fin.addCases (motive := fun _ ↦ Finset (Fin N₂) → G)
      (fun j γ ↦ inst.basis e j (γ.map (Fin.natAddEmb N₁)))
      (fun idx γ ↦
        if e.1 + 1 = (sig i₀).1.1 ∧ sig (A.equivFin.symm idx).1.1 = sig i₀ then
          shiftDelta inst i₀ (A.equivFin.symm idx).1.1 (A.equivFin.symm idx).1.2 γ
        else 0)
  { basis := bFun
    basis_deg := fun e k ↦ Fin.addCases (motive := fun k ↦ IsAddSetPolynomialOfDegLe _ (bFun e k))
      (fun j ↦ by simp only [bFun, Fin.addCases_left]; exact (inst.basis_deg e j).comp_finsetMap _)
      (fun idx ↦ by
        simp only [bFun, Fin.addCases_right]
        let p := (A.equivFin.symm idx).1
        have hp_eq : (A.equivFin.symm idx).1 = p := rfl
        by_cases hc : e.1 + 1 = (sig i₀).1.1 ∧ sig p.1 = sig i₀
        · have hfn : (fun γ ↦ if e.1 + 1 = (sig i₀).1.1 ∧ sig (A.equivFin.symm idx).1.1 = sig i₀
              then shiftDelta inst i₀ (A.equivFin.symm idx).1.1 (A.equivFin.symm idx).1.2 γ
              else 0) =
              fun γ ↦ shiftRem inst p.1 p.2 γ - inst.tail i₀ (γ.map (Fin.natAddEmb N₁)) := by
            funext γ; simp only [hp_eq, hc, and_self, ↓reduceIte]
            exact shiftDelta_eq_rem_sub_tail_of_sig_eq inst hc.2 p.2 γ
          rw [hfn]
          have hr := (shiftRem_deg_and_empty inst p.1 p.2).1; rw [hc.2, ← hc.1] at hr
          have ht := (inst.tail_deg i₀).comp_finsetMap (Fin.natAddEmb N₁); rw [← hc.1] at ht
          exact hr.sub ht
        · have hfn : (fun γ ↦ if e.1 + 1 = (sig i₀).1.1 ∧ sig (A.equivFin.symm idx).1.1 = sig i₀
              then shiftDelta inst i₀ (A.equivFin.symm idx).1.1 (A.equivFin.symm idx).1.2 γ
              else (0 : G)) = fun _ ↦ 0 := by
            funext γ; simp only [hp_eq, hc, ↓reduceIte]
          rw [hfn]; exact isAddSetPolynomialOfDegLe_zero _) k
    basis_empty := fun e k ↦ Fin.addCases (motive := fun k ↦ bFun e k ∅ = 0)
      (fun j ↦ by simp [bFun, Fin.addCases_left, inst.basis_empty])
      (fun idx ↦ by simp [bFun, Fin.addCases_right, shiftDelta, inst.eval_empty]) k
    tail := fun idx γ ↦
      if sig (A.equivFin.symm idx).1.1 = sig i₀ then 0
      else if (sig (A.equivFin.symm idx).1.1).1 = (sig i₀).1 then
        shiftRem inst (A.equivFin.symm idx).1.1 (A.equivFin.symm idx).1.2 γ -
          inst.tail i₀ (γ.map (Fin.natAddEmb N₁))
      else
        shiftRem inst (A.equivFin.symm idx).1.1 (A.equivFin.symm idx).1.2 γ -
          inst.eval i₀ (γ.map (Fin.natAddEmb N₁))
    tail_deg := fun idx ↦ by
      let p := (A.equivFin.symm idx).1
      have hp_eq : ((activePairs sig i₀ N₁).equivFin.symm idx).1 = p := rfl
      have hp_eq' : (A.equivFin.symm idx).1 = p := rfl
      by_cases hsig : sig p.1 = sig i₀
      · have hfn : (fun γ ↦ if sig (A.equivFin.symm idx).1.1 = sig i₀ then (0 : G)
            else if (sig (A.equivFin.symm idx).1.1).1 = (sig i₀).1 then
              shiftRem inst (A.equivFin.symm idx).1.1 (A.equivFin.symm idx).1.2 γ -
                inst.tail i₀ (γ.map (Fin.natAddEmb N₁))
            else shiftRem inst (A.equivFin.symm idx).1.1 (A.equivFin.symm idx).1.2 γ -
                inst.eval i₀ (γ.map (Fin.natAddEmb N₁))) = fun _ ↦ 0 := by
          funext γ; simp only [hp_eq', hsig, ↓reduceIte]
        rw [hfn]; exact isAddSetPolynomialOfDegLe_zero _
      · by_cases he : (sig p.1).1 = (sig i₀).1
        · simp only [shiftSig, hp_eq, hp_eq', hsig, he, ↓reduceDIte, ↓reduceIte]
          have hr := (shiftRem_deg_and_empty inst p.1 p.2).1; rw [he] at hr
          exact hr.sub ((inst.tail_deg i₀).comp_finsetMap _)
        · simp only [shiftSig, hp_eq, hp_eq', hsig, he, ↓reduceDIte, ↓reduceIte]
          have hne_val : (sig i₀).1.1 ≠ (sig p.1).1.1 := fun hv ↦ he (Fin.ext hv.symm)
          exact (shiftRem_deg_and_empty inst p.1 p.2).1.sub
            (((inst.eval_deg i₀).comp_finsetMap _).mono
              (Nat.succ_le_of_lt (lt_of_le_of_ne (hi₀_min p.1) hne_val)))
    tail_empty := fun idx ↦ by
      simp [(shiftRem_deg_and_empty inst _ _).2, inst.tail_empty, inst.eval_empty] }

private lemma SymbInst.shiftRight_eval {d M r N₁ N₂ : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig (N₁ + N₂) G) (i₀ : Fin r)
    (hi₀_min : ∀ i : Fin r, (sig i₀).1 ≤ (sig i).1)
    (idx : Fin (activePairs sig i₀ N₁).card) (γ : Finset (Fin N₂)) :
    (inst.shiftRight i₀ hi₀_min).eval idx γ =
      shiftDelta inst i₀ ((activePairs sig i₀ N₁).equivFin.symm idx).1.1
        ((activePairs sig i₀ N₁).equivFin.symm idx).1.2 γ := by
  let A := activePairs sig i₀ N₁
  let p := (A.equivFin.symm idx).1
  have hp_eq' : ((activePairs sig i₀ N₁).equivFin.symm idx).1 = p := rfl
  dsimp only [SymbInst.eval, SymbInst.shiftRight]
  by_cases hsig : sig p.1 = sig i₀
  · have hpos : 0 < (sig i₀).1.1 :=
      Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_filter.mp (A.equivFin.symm idx).2).2 ⟨h0, hsig⟩
    have hlt_sub : (sig i₀).1.1 - 1 + 1 = (sig i₀).1.1 := by omega
    have hlt_d : (sig i₀).1.1 - 1 < d := by have := (sig i₀).1.isLt; omega
    simp only [shiftSig, hp_eq', hsig, ↓reduceDIte, ↓reduceIte, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, unitVec]
    have hL : (∑ x : Fin M, (if Fin.castAdd A.card x = Fin.natAdd M idx then (1 : ℤ) else 0) •
        inst.basis ⟨(sig i₀).1.1 - 1, hlt_d⟩ x (γ.map (Fin.natAddEmb N₁))) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        have hne : Fin.castAdd A.card x ≠ Fin.natAdd M idx := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv; omega
        simp [hne]
    have hR : (∑ x : Fin A.card,
        (if Fin.natAdd M x = Fin.natAdd M idx then (1 : ℤ) else 0) •
          if (sig i₀).1.1 - 1 + 1 = (sig i₀).1.1 ∧
              sig (A.equivFin.symm x).1.1 = sig i₀ then
            shiftDelta inst i₀ (A.equivFin.symm x).1.1
              (A.equivFin.symm x).1.2 γ else 0) =
        shiftDelta inst i₀ p.1 p.2 γ := by
      rw [Finset.sum_eq_single idx]
      · dsimp only [A]; rw [hp_eq']; simp [hlt_sub, hsig]
      · intro b _ hb
        have hne : Fin.natAdd M b ≠ Fin.natAdd M idx := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv; exact hb (Fin.ext (by omega))
        simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ idx) hnot
    dsimp only [A] at hL hR
    rw [hL, hR]; abel
  · by_cases he : (sig p.1).1 = (sig i₀).1
    · simp only [shiftSig, hp_eq', hsig, he, ↓reduceDIte, ↓reduceIte, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right, extendVec, zero_smul, Finset.sum_const_zero,
        add_zero]
      have hsub : (∑ x : Fin M, ((sig p.1).2.1 x - (sig i₀).2.1 x) •
            inst.basis (sig i₀).1 x (γ.map (Fin.natAddEmb N₁))) =
          (∑ x : Fin M, (sig p.1).2.1 x • inst.basis (sig p.1).1 x (γ.map (Fin.natAddEmb N₁))) -
          (∑ x : Fin M, (sig i₀).2.1 x • inst.basis (sig i₀).1 x (γ.map (Fin.natAddEmb N₁))) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [he, sub_smul]
      simp only [Pi.sub_apply]
      rw [hsub, shiftDelta_eq_lead_add_rem, SymbInst.eval]; abel
    · simp only [shiftSig, hp_eq', hsig, he, ↓reduceDIte, ↓reduceIte, Fin.sum_univ_add,
        Fin.addCases_left, Fin.addCases_right, extendVec, zero_smul, Finset.sum_const_zero,
        add_zero]
      rw [shiftDelta_eq_lead_add_rem, SymbInst.eval]; abel

private lemma case1_focusing.{v} {d M r : ℕ} {Λ : Type} [Finite Λ] [DecidableEq Λ]
    (sig : Fin r → SymbTerm d M) (ℓ : Fin r → Λ) (a₀ : Λ)
    (i₀ : Fin r) (hi₀_min : ∀ i : Fin r, (sig i₀).1 ≤ (sig i).1)
    (hcase1 : 0 < (sig i₀).1.1 ∨ ∀ i : Fin r, sig i = sig i₀ → ℓ i = a₀)
    {κ : Type} [Finite κ]
    (hIH : ∀ {M' r' : ℕ} (sig' : Fin r' → SymbTerm d M') (ℓ' : Fin r' → Λ),
      Multiset.IsDershowitzMannaLT (sigWeight sig' ℓ') (sigWeight sig ℓ) →
      ∀ (κ' : Type) [Finite κ'],
        ∃ B N : ℕ, 1 ≤ N ∧ ∀ {G : Type v} [AddCommGroup G] (inst : SymbInst sig' N G)
          (C : G × (Fin N → Λ) → κ'),
          ∃ (z : Fin r' × Finset (Fin N) → ℤ) (α : Finset (Fin N)) (w : Fin N → Λ) (col : κ'),
            (∀ x, |z x| ≤ (B : ℤ)) ∧ α.Nonempty ∧
            C (inst.linComb z, replaceWord w α a₀) = col ∧
            ∀ idx, C (inst.eval idx α + inst.linComb z, replaceWord w α (ℓ' idx)) = col)
    (t : ℕ) :
    ∃ B N : ℕ, 1 ≤ N ∧ ∀ {G : Type v} [AddCommGroup G] (inst : SymbInst sig N G)
      (c : G × (Fin N → Λ) → κ),
      (∃ (z : Fin r × Finset (Fin N) → ℤ) (α : Finset (Fin N)) (w : Fin N → Λ) (col : κ),
        (∀ x, |z x| ≤ (B : ℤ)) ∧ α.Nonempty ∧
        c (inst.linComb z, replaceWord w α a₀) = col ∧
        ∀ i, c (inst.eval i α + inst.linComb z, replaceWord w α (ℓ i)) = col) ∨
      (∃ (z : Fin r × Finset (Fin N) → ℤ) (β : Fin t → Finset (Fin N)) (w : Fin N → Λ)
        (cols : Fin t → κ),
        (∀ x, |z x| ≤ (B : ℤ)) ∧ (∀ m, (β m).Nonempty) ∧ (∀ m, ∀ j ∈ β m, w j = a₀) ∧
        Function.Injective cols ∧
        ∀ m i, c (inst.eval i (β m) + inst.linComb z, replaceWord w (β m) (ℓ i)) = cols m) := by
  classical
  induction t with
  | zero =>
    exact ⟨0, 1, le_rfl, fun _ _ ↦ Or.inr ⟨0, Fin.elim0, fun _ ↦ a₀, Fin.elim0,
      fun _ ↦ by simp, fun m ↦ m.elim0, fun m ↦ m.elim0, fun i ↦ i.elim0, fun m _ ↦ m.elim0⟩⟩
  | succ t ih =>
    obtain ⟨B_t, N_t, hN_t, hFocus_t⟩ := ih
    let A := activePairs sig i₀ N_t
    let Box := {z : Fin r × Finset (Fin N_t) → ℤ // ∀ x, |z x| ≤ ((B_t + 1 : ℕ) : ℤ)} ×
      (Fin N_t → Λ)
    have _ : Finite {z : Fin r × Finset (Fin N_t) → ℤ // ∀ x, |z x| ≤ ((B_t + 1 : ℕ) : ℤ)} :=
      finite_intBox (B_t + 1)
    have _ : Finite Box := inferInstance
    have _ : Finite (Box → κ) := Pi.finite
    obtain ⟨B_G, M_t, hM_t, hRamsey_R⟩ :=
      hIH (shiftSig sig i₀ N_t) (shiftLet sig ℓ i₀ N_t)
        (sigWeight_shiftSig_lt sig ℓ i₀ N_t) (Box → κ)
    let B_L := Fintype.card (Fin r × Finset (Fin N_t)) * ((B_t + 1) * 1)
    let B_R := Fintype.card (Fin A.card × Finset (Fin M_t)) * (B_G * 3)
    refine ⟨B_R + B_L + 1, N_t + M_t, by omega, fun {G} _ inst c ↦ ?_⟩
    let fL : Fin N_t ↪ Fin (N_t + M_t) := Fin.castAddEmb M_t
    let fR : Fin M_t ↪ Fin (N_t + M_t) := Fin.natAddEmb N_t
    let instL := inst.pullbackLeft
    let instR := inst.shiftRight i₀ hi₀_min
    let liftL : (Fin r × Finset (Fin N_t) → ℤ) → (Fin r × Finset (Fin (N_t + M_t)) → ℤ) :=
      fun zL ↦ ∑ p : Fin r × Finset (Fin N_t), zL p • unitVec (p.1, p.2.map fL)
    have hliftL_eval : ∀ zL, inst.linComb (liftL zL) = instL.linComb zL := fun zL ↦ by
      rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_zsmul, inst.linComb_unitVec]; rfl
    have hliftL_bdd : ∀ zL : Fin r × Finset (Fin N_t) → ℤ,
        (∀ x, |zL x| ≤ (B_t : ℤ)) → ∀ y, |liftL zL y| ≤ (B_L : ℤ) :=
      fun zL hzL y ↦ abs_sum_smul_le (fun x ↦ by have := hzL x; omega)
        (fun p q ↦ abs_unitVec_le _ q) y
    let vecDelta : Fin A.card × Finset (Fin M_t) → (Fin r × Finset (Fin (N_t + M_t)) → ℤ) :=
      fun x ↦
        unitVec ((A.equivFin.symm x.1).1.1, x.2.map fR ∪ (A.equivFin.symm x.1).1.2.map fL) -
          unitVec ((A.equivFin.symm x.1).1.1, (A.equivFin.symm x.1).1.2.map fL) -
          unitVec (i₀, x.2.map fR)
    have hvecDelta_bdd : ∀ x y, |vecDelta x y| ≤ (3 : ℤ) := fun x y ↦ by
      have hc1 := abs_unitVec_le
        ((A.equivFin.symm x.1).1.1, x.2.map fR ∪ (A.equivFin.symm x.1).1.2.map fL) y
      have hc2 := abs_unitVec_le ((A.equivFin.symm x.1).1.1, (A.equivFin.symm x.1).1.2.map fL) y
      have hc3 := abs_unitVec_le (i₀, x.2.map fR) y
      have ha := abs_sub
        (unitVec ((A.equivFin.symm x.1).1.1, x.2.map fR ∪ (A.equivFin.symm x.1).1.2.map fL) y -
          unitVec ((A.equivFin.symm x.1).1.1, (A.equivFin.symm x.1).1.2.map fL) y)
        (unitVec (i₀, x.2.map fR) y)
      have hb := abs_sub
        (unitVec ((A.equivFin.symm x.1).1.1, x.2.map fR ∪ (A.equivFin.symm x.1).1.2.map fL) y)
        (unitVec ((A.equivFin.symm x.1).1.1, (A.equivFin.symm x.1).1.2.map fL) y)
      dsimp only [vecDelta, Pi.sub_apply]; omega
    let liftR : (Fin A.card × Finset (Fin M_t) → ℤ) → (Fin r × Finset (Fin (N_t + M_t)) → ℤ) :=
      fun zR ↦ ∑ x : Fin A.card × Finset (Fin M_t), zR x • vecDelta x
    have hliftR_eval : ∀ zR, inst.linComb (liftR zR) = instR.linComb zR := fun zR ↦ by
      rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_zsmul]; refine congrArg (zR x • ·) ?_
      dsimp only [vecDelta]
      rw [map_sub, map_sub, inst.linComb_unitVec, inst.linComb_unitVec, inst.linComb_unitVec,
        ← shiftDelta, ← inst.shiftRight_eval i₀ hi₀_min x.1 x.2]
    obtain ⟨z_b, α_y, w_R, colC, hzb_bdd, hα_y, hCb, hCg⟩ :=
      hRamsey_R instR (fun p (u : Box) ↦ c (p.1 + instL.linComb u.1.1, Fin.addCases u.2 p.2))
    let b := instR.linComb z_b
    let w_R_base := replaceWord w_R α_y a₀
    have hShiftEq : ∀ (i : Fin r) (β : Finset (Fin N_t)) (u : Box),
        c (shiftDelta inst i₀ i β α_y + b + instL.linComb u.1.1,
          Fin.addCases u.2 (replaceWord w_R α_y (ℓ i))) =
        c (b + instL.linComb u.1.1, Fin.addCases u.2 w_R_base) := by
      intro i β u
      by_cases hmem : (i, β) ∈ A
      · let idx := A.equivFin ⟨(i, β), hmem⟩
        have hidx : (A.equivFin.symm idx).1 = (i, β) := by simp [idx]
        have hidx1 : ((activePairs sig i₀ N_t).equivFin.symm idx).1.1 = i := congrArg Prod.fst hidx
        have hidx2 : ((activePairs sig i₀ N_t).equivFin.symm idx).1.2 = β := congrArg Prod.snd hidx
        have hev : instR.eval idx α_y = shiftDelta inst i₀ i β α_y := by
          rw [show instR = inst.shiftRight i₀ hi₀_min from rfl,
            inst.shiftRight_eval i₀ hi₀_min idx α_y, hidx1, hidx2]
        have hlet : shiftLet sig ℓ i₀ N_t idx = ℓ i := by
          dsimp only [shiftLet]
          rw [hidx1]
        have hEq := congrFun ((hCg idx).trans hCb.symm) u
        simpa [hev, hlet, b, w_R_base] using hEq
      · have hcond : (sig i₀).1.1 = 0 ∧ sig i = sig i₀ := by simpa [A, activePairs] using hmem
        have hℓ : ℓ i = a₀ := by
          rcases hcase1 with hpos | hconst
          · omega
          · exact hconst i hcond.2
        rw [shiftDelta_eq_zero_of_notMem_activePairs inst hmem α_y, zero_add, hℓ]
    rcases hFocus_t instL (fun p ↦ c (b + p.1, Fin.addCases p.2 w_R_base)) with
      ⟨z', α', wL, col, hz', hα', hca', hcp⟩ |
      ⟨z', β, wL, cols, hz', hβ, hwL_a0, hcols_inj, hcs⟩
    · refine Or.inl ⟨liftR z_b + liftL z', α'.map fL, Fin.addCases wL w_R_base, col, fun y ↦ ?_,
        Finset.map_nonempty.mpr hα', ?_, fun i ↦ ?_⟩
      · have h1 := abs_sum_smul_le hzb_bdd hvecDelta_bdd y
        have h2 := hliftL_bdd z' hz' y
        have h3 := abs_add_le (liftR z_b y) (liftL z' y)
        dsimp only [liftR, B_R, B_L, A, Pi.add_apply] at h1 h3 ⊢; omega
      · rw [map_add, hliftR_eval, hliftL_eval, replaceWord_addCases_left]
        simpa [b] using hca'
      · have hi := hcp i
        rw [SymbInst.pullbackLeft_eval] at hi
        rw [map_add, hliftR_eval, hliftL_eval, replaceWord_addCases_left]
        simpa [fL, b, add_left_comm, add_assoc] using hi
    · by_cases hhit : ∃ m : Fin t, cols m = c (b + instL.linComb z', Fin.addCases wL w_R_base)
      · obtain ⟨m, hm⟩ := hhit
        refine Or.inl ⟨liftR z_b + liftL z', (β m).map fL, Fin.addCases wL w_R_base,
          c (b + instL.linComb z', Fin.addCases wL w_R_base), fun y ↦ ?_,
          Finset.map_nonempty.mpr (hβ m), ?_, fun i ↦ ?_⟩
        · have h1 := abs_sum_smul_le hzb_bdd hvecDelta_bdd y
          have h2 := hliftL_bdd z' hz' y
          have h3 := abs_add_le (liftR z_b y) (liftL z' y)
          dsimp only [liftR, B_R, B_L, A, Pi.add_apply] at h1 h3 ⊢; omega
        · rw [map_add, hliftR_eval, hliftL_eval, replaceWord_addCases_left,
            replaceWord_of_forall_eq (hwL_a0 m)]
        · have hi := hcs m i
          rw [SymbInst.pullbackLeft_eval] at hi
          rw [map_add, hliftR_eval, hliftL_eval, replaceWord_addCases_left]
          simpa [hm, fL, b, add_left_comm, add_assoc] using hi
      · push Not at hhit
        let z_new := liftR z_b + liftL z' - unitVec (i₀, α_y.map fR)
        have hz_new_eval : inst.linComb z_new =
            b + instL.linComb z' - inst.eval i₀ (α_y.map fR) := by
          simp [z_new, map_sub, map_add, hliftR_eval, hliftL_eval, inst.linComb_unitVec, b]
        let w_new : Fin (N_t + M_t) → Λ := Fin.addCases wL w_R_base
        refine Or.inr ⟨z_new,
          (Fin.snoc (fun m ↦ α_y.map fR ∪ (β m).map fL) (α_y.map fR) :
            Fin (t + 1) → Finset (Fin (N_t + M_t))),
          w_new,
          (Fin.snoc cols (c (b + instL.linComb z', w_new)) : Fin (t + 1) → κ),
          fun y ↦ ?_, ?_, ?_, fin_snoc_injective hcols_inj hhit, ?_⟩
        · have h1 := abs_sum_smul_le hzb_bdd hvecDelta_bdd y
          have h2 := hliftL_bdd z' hz' y
          have h3 := abs_unitVec_le (i₀, α_y.map fR) y
          have ha := abs_sub (liftR z_b y + liftL z' y) (unitVec (i₀, α_y.map fR) y)
          have hb := abs_add_le (liftR z_b y) (liftL z' y)
          dsimp only [z_new, liftR, B_R, B_L, A, Pi.sub_apply, Pi.add_apply] at h1 ha hb ⊢; omega
        · intro k; refine Fin.lastCases (by simp [hα_y])
            (fun m ↦ by simp [Finset.Nonempty.inl (Finset.map_nonempty.mpr hα_y)]) k
        · intro k
          refine Fin.lastCases (fun j hj ↦ ?_) (fun m j hj ↦ ?_) k
          · simp only [Fin.snoc_last] at hj
            rcases Finset.mem_map.mp hj with ⟨jR, hjR, rfl⟩
            simp [w_new, fR, Fin.addCases_right, w_R_base, hjR]
          · simp only [Fin.snoc_castSucc] at hj
            rcases Finset.mem_union.mp hj with hjR | hjL
            · rcases Finset.mem_map.mp hjR with ⟨jR, hjR', rfl⟩
              simp [w_new, fR, Fin.addCases_right, w_R_base, hjR']
            · rcases Finset.mem_map.mp hjL with ⟨jL, hjL', rfl⟩
              simp [w_new, fL, Fin.addCases_left, hwL_a0 m jL hjL']
        · intro k i; refine Fin.lastCases ?_ ?_ k
          · simp only [Fin.snoc_last, hz_new_eval, w_new]
            rw [replaceWord_addCases_right, replaceWord_idem]
            have hpt : inst.eval i (α_y.map fR) +
                (b + instL.linComb z' - inst.eval i₀ (α_y.map fR)) =
                shiftDelta inst i₀ i ∅ α_y + b + instL.linComb z' := by
              simp only [shiftDelta, Finset.map_empty, Finset.union_empty, inst.eval_empty]; abel
            rw [hpt]
            exact hShiftEq i ∅ ⟨⟨z', fun x ↦ by have := hz' x; omega⟩, wL⟩
          · intro m; simp only [Fin.snoc_castSucc, hz_new_eval, w_new]
            rw [replaceWord_addCases_union, replaceWord_idem]
            let u_vec := z' + unitVec (i, β m)
            have hu_bdd : ∀ x, |u_vec x| ≤ ((B_t + 1 : ℕ) : ℤ) := fun x ↦ by
              have h1 := hz' x; have h2 := abs_unitVec_le (i, β m) x
              have h3 := abs_add_le (z' x) (unitVec (i, β m) x)
              dsimp only [u_vec, Pi.add_apply]; omega
            have hu_eval : instL.linComb u_vec =
                inst.eval i ((β m).map fL) + instL.linComb z' := by
              rw [map_add, instL.linComb_unitVec, add_comm]; rfl
            have hpt : inst.eval i (α_y.map fR ∪ (β m).map fL) +
                (b + instL.linComb z' - inst.eval i₀ (α_y.map fR)) =
                shiftDelta inst i₀ i (β m) α_y + b + instL.linComb u_vec := by
              rw [hu_eval]; simp only [shiftDelta]; abel
            rw [hpt, hShiftEq i (β m) ⟨⟨u_vec, hu_bdd⟩, replaceWord wL (β m) (ℓ i)⟩, hu_eval]
            dsimp only [fL]; rw [← SymbInst.pullbackLeft_eval]; exact hcs m i

private lemma sigWeight_drop_lt {d M r : ℕ} {Λ : Type*} [DecidableEq Λ]
    (sig : Fin r → SymbTerm d M) (ℓ : Fin r → Λ) (i₁ : Fin r) (N₁ : ℕ) :
    let remIdx :=
      (Finset.univ : Finset (Fin r)).filter (fun i ↦ ¬ (sig i = sig i₁ ∧ ℓ i = ℓ i₁))
    let P := remIdx ×ˢ (Finset.univ : Finset (Finset (Fin N₁)))
    let sig' := fun idx : Fin P.card ↦ sig (P.equivFin.symm idx).1.1
    let ℓ' := fun idx : Fin P.card ↦ ℓ (P.equivFin.symm idx).1.1
    Multiset.IsDershowitzMannaLT (sigWeight sig' ℓ') (sigWeight sig ℓ) := by
  classical
  intro remIdx P sig' ℓ'
  let k₀ := (sig i₁).1.1
  refine isDershowitzMannaLT_of_count_lt (k₀ := k₀) ?_ ?_
  · rw [sigWeight_count_eq, sigWeight_count_eq]
    have hsub : (sigTermSet sig' ℓ').filter (fun x ↦ x.1.1.1 = k₀) ⊆
        ((sigTermSet sig ℓ).filter (fun x ↦ x.1.1.1 = k₀)).erase (sig i₁, ℓ i₁) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hx_img, hx_lvl⟩
      unfold sigTermSet at hx_img
      rcases Finset.mem_image.mp hx_img with ⟨idx, _, rfl⟩
      let i := (P.equivFin.symm idx).1.1
      have hi_mem : (P.equivFin.symm idx).1 ∈ P := (P.equivFin.symm idx).2
      have hne : ¬ (sig i = sig i₁ ∧ ℓ i = ℓ i₁) :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hi_mem).1).2
      refine Finset.mem_erase.mpr ⟨fun hpair ↦ hne (Prod.ext_iff.mp hpair), ?_⟩
      refine Finset.mem_filter.mpr ⟨?_, hx_lvl⟩
      unfold sigTermSet
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hmem : (sig i₁, ℓ i₁) ∈ (sigTermSet sig ℓ).filter (fun x ↦ x.1.1.1 = k₀) := by
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      unfold sigTermSet
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i₁)
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hmem)
  · intro k hk
    rw [sigWeight_count_eq, sigWeight_count_eq]
    refine Finset.card_le_card fun x hx ↦ ?_
    rcases Finset.mem_filter.mp hx with ⟨hx_img, hx_lvl⟩
    unfold sigTermSet at hx_img
    rcases Finset.mem_image.mp hx_img with ⟨idx, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, hx_lvl⟩
    unfold sigTermSet
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (P.equivFin.symm idx).1.1)

private lemma eval_eq_of_eq_degZero {d M r N : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig N G) {i i₁ : Fin r}
    (hsig : sig i = sig i₁) (hdeg0 : (sig i₁).1.1 = 0) (α : Finset (Fin N)) :
    inst.eval i α = inst.eval i₁ α := by
  have ht_i : inst.tail i α = 0 := by
    have ht := inst.tail_deg i; rw [hsig, hdeg0] at ht
    rcases isAddSetPolynomialOfDegLe_zero_iff.mp ht with ⟨g, hg⟩
    have hg0 : g = 0 := by simpa [inst.tail_empty i] using (hg ∅).symm
    rw [hg α, hg0]
  have ht_i₁ : inst.tail i₁ α = 0 := by
    have ht := inst.tail_deg i₁; rw [hdeg0] at ht
    rcases isAddSetPolynomialOfDegLe_zero_iff.mp ht with ⟨g, hg⟩
    have hg0 : g = 0 := by simpa [inst.tail_empty i₁] using (hg ∅).symm
    rw [hg α, hg0]
  simp [SymbInst.eval, hsig, ht_i, ht_i₁]

private lemma filter_card_eq_one_eq_image_singleton {N : ℕ} (s : Finset (Fin N)) :
    s.powerset.filter (fun B ↦ 1 ≤ B.card ∧ B.card ≤ 1) =
      s.image (fun x ↦ ({x} : Finset (Fin N))) := by
  ext B
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨hBsub, h1, h2⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Nat.le_antisymm h2 h1)
    exact ⟨x, hBsub (Finset.mem_singleton_self x), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Finset.singleton_subset_iff.mpr hx, by simp, by simp⟩

private lemma eval_disjoint_union_of_degZero {d M r N : ℕ} {sig : Fin r → SymbTerm d M}
    {G : Type*} [AddCommGroup G] (inst : SymbInst sig N G) {i₁ : Fin r}
    (hdeg0 : (sig i₁).1.1 = 0) {α β : Finset (Fin N)} (hdj : Disjoint α β) :
    inst.eval i₁ (α ∪ β) = inst.eval i₁ α + inst.eval i₁ β := by
  have hdeg1 : IsAddSetPolynomialOfDegLe 1 (inst.eval i₁) := by
    have h := inst.eval_deg i₁; rwa [hdeg0] at h
  rcases isAddSetPolynomialOfDegLe_and_empty_iff_subset_sum.mp ⟨hdeg1, inst.eval_empty i₁⟩ with
    ⟨coeff, hcoeff⟩
  rw [hcoeff (α ∪ β), hcoeff α, hcoeff β,
    filter_card_eq_one_eq_image_singleton (α ∪ β),
    filter_card_eq_one_eq_image_singleton α,
    filter_card_eq_one_eq_image_singleton β,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_inj.mp h),
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_inj.mp h),
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_inj.mp h),
    Finset.sum_union hdj]

private lemma case2_focusing.{v} {d M r : ℕ} {Λ : Type} [Finite Λ] [DecidableEq Λ]
    (sig : Fin r → SymbTerm d M) (ℓ : Fin r → Λ) (a₀ : Λ)
    (i₁ : Fin r) (hdeg0 : (sig i₁).1.1 = 0) (_hne : ℓ i₁ ≠ a₀)
    {κ : Type} [Finite κ]
    (hIH : ∀ {M' r' : ℕ} (sig' : Fin r' → SymbTerm d M') (ℓ' : Fin r' → Λ),
      Multiset.IsDershowitzMannaLT (sigWeight sig' ℓ') (sigWeight sig ℓ) →
      ∀ (κ' : Type) [Finite κ'],
        ∃ B N : ℕ, 1 ≤ N ∧ ∀ {G : Type v} [AddCommGroup G] (inst : SymbInst sig' N G)
          (C : G × (Fin N → Λ) → κ'),
          ∃ (z : Fin r' × Finset (Fin N) → ℤ) (α : Finset (Fin N)) (w : Fin N → Λ) (col : κ'),
            (∀ x, |z x| ≤ (B : ℤ)) ∧ α.Nonempty ∧
            C (inst.linComb z, replaceWord w α a₀) = col ∧
            ∀ idx, C (inst.eval idx α + inst.linComb z, replaceWord w α (ℓ' idx)) = col)
    (t : ℕ) (ht : 1 ≤ t) :
    ∃ B N : ℕ, 1 ≤ N ∧ ∀ {G : Type v} [AddCommGroup G] (inst : SymbInst sig N G)
      (c : G × (Fin N → Λ) → κ),
      (∃ (z : Fin r × Finset (Fin N) → ℤ) (α : Finset (Fin N)) (w : Fin N → Λ) (col : κ),
        (∀ x, |z x| ≤ (B : ℤ)) ∧ α.Nonempty ∧
        c (inst.linComb z, replaceWord w α a₀) = col ∧
        ∀ i, c (inst.eval i α + inst.linComb z, replaceWord w α (ℓ i)) = col) ∨
      (∃ (z : Fin t → (Fin r × Finset (Fin N) → ℤ)) (β : Fin t → Finset (Fin N))
        (w : Fin t → (Fin N → Λ)) (cols : Fin t → κ),
        (∀ m x, |z m x| ≤ (B : ℤ)) ∧
        (∀ m : Fin t, m.1 + 1 < t → (β m).Nonempty) ∧
        (∀ m, ∀ j ∈ β m, w m j = a₀) ∧
        (∀ m, replaceWord (w m) (β m) (ℓ i₁) = w ⟨t - 1, by omega⟩) ∧
        (∀ m, inst.linComb (z m) + inst.eval i₁ (β m) = inst.linComb (z ⟨t - 1, by omega⟩)) ∧
        (∀ m, c (inst.linComb (z m), w m) = cols m) ∧
        Function.Injective cols ∧
        ∀ m i, ¬ (sig i = sig i₁ ∧ ℓ i = ℓ i₁) →
          c (inst.eval i (β m) + inst.linComb (z m), replaceWord (w m) (β m) (ℓ i)) = cols m) := by
  classical
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · refine ⟨0, 1, le_rfl, fun inst c ↦ Or.inr ⟨fun _ ↦ 0, fun _ ↦ ∅, fun _ _ ↦ a₀,
        fun _ ↦ c (0, fun _ ↦ a₀), fun _ _ ↦ by simp, fun m hm ↦ by omega,
        fun _ _ h ↦ absurd h (Finset.notMem_empty _), fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_,
        fun m₁ m₂ _ ↦ by rw [Fin.eq_zero m₁, Fin.eq_zero m₂], fun m i _ ↦ ?_⟩⟩
      · rw [Fin.eq_zero m]; rfl
      · rw [Fin.eq_zero m]; simp [inst.eval_empty]
      · simp
      · simp [inst.eval_empty]
    · obtain ⟨B_t, N_t, hN_t, hFocus_t⟩ := ih ht_pos
      let remIdx : Finset (Fin r) :=
        Finset.univ.filter (fun i ↦ ¬ (sig i = sig i₁ ∧ ℓ i = ℓ i₁))
      let P := remIdx ×ˢ (Finset.univ : Finset (Finset (Fin N_t)))
      let sig' : Fin P.card → SymbTerm d M := fun idx ↦ sig (P.equivFin.symm idx).1.1
      let ℓ' : Fin P.card → Λ := fun idx ↦ ℓ (P.equivFin.symm idx).1.1
      let Box := {z : Fin r × Finset (Fin N_t) → ℤ // ∀ x, |z x| ≤ ((B_t + 1 : ℕ) : ℤ)} ×
        (Fin N_t → Λ)
      have _ : Finite {z : Fin r × Finset (Fin N_t) → ℤ // ∀ x, |z x| ≤ ((B_t + 1 : ℕ) : ℤ)} :=
        finite_intBox (B_t + 1)
      have _ : Finite Box := inferInstance
      have _ : Finite (Box → κ) := Pi.finite
      obtain ⟨B_G, M_t, hM_t, hRamsey_R⟩ :=
        hIH sig' ℓ' (sigWeight_drop_lt sig ℓ i₁ N_t) (Box → κ)
      let B_L := Fintype.card (Fin r × Finset (Fin N_t)) * ((B_t + 1) * 1)
      let B_R := Fintype.card (Fin P.card × Finset (Fin M_t)) * (B_G * 2)
      refine ⟨B_R + B_L + 1, N_t + M_t, by omega, fun {G} _ inst c ↦ ?_⟩
      let fL : Fin N_t ↪ Fin (N_t + M_t) := Fin.castAddEmb M_t
      let fR : Fin M_t ↪ Fin (N_t + M_t) := Fin.natAddEmb N_t
      let instL := inst.pullbackLeft
      let instR : SymbInst sig' M_t G :=
        { basis := fun e j γ ↦ inst.basis e j (γ.map fR)
          basis_deg := fun e j ↦ (inst.basis_deg e j).comp_finsetMap fR
          basis_empty := fun e j ↦ by simp [inst.basis_empty]
          tail := fun idx γ ↦ shiftRem inst (P.equivFin.symm idx).1.1 (P.equivFin.symm idx).1.2 γ
          tail_deg := fun idx ↦ (shiftRem_deg_and_empty inst _ _).1
          tail_empty := fun idx ↦ (shiftRem_deg_and_empty inst _ _).2 }
      have hinstR_eval : ∀ idx γ, instR.eval idx γ =
          inst.eval (P.equivFin.symm idx).1.1
            (γ.map fR ∪ (P.equivFin.symm idx).1.2.map fL) -
          inst.eval (P.equivFin.symm idx).1.1 ((P.equivFin.symm idx).1.2.map fL) := by
        intro idx γ
        let p := (P.equivFin.symm idx).1
        have hsd := shiftDelta_eq_lead_add_rem inst i₁ p.1 p.2 γ
        simp only [shiftDelta] at hsd
        have heq : instR.eval idx γ =
            (∑ j : Fin M, (sig p.1).2.1 j • inst.basis (sig p.1).1 j (γ.map fR)) +
              shiftRem inst p.1 p.2 γ := rfl
        dsimp only [fR, fL]
        rw [heq]; exact (sub_left_inj.mp hsd).symm
      let liftL : (Fin r × Finset (Fin N_t) → ℤ) → (Fin r × Finset (Fin (N_t + M_t)) → ℤ) :=
        fun zL ↦ ∑ p : Fin r × Finset (Fin N_t), zL p • unitVec (p.1, p.2.map fL)
      have hliftL_eval : ∀ zL, inst.linComb (liftL zL) = instL.linComb zL := fun zL ↦ by
        rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_zsmul, inst.linComb_unitVec]; rfl
      have hliftL_bdd : ∀ zL : Fin r × Finset (Fin N_t) → ℤ,
          (∀ x, |zL x| ≤ (B_t : ℤ)) → ∀ y, |liftL zL y| ≤ (B_L : ℤ) :=
        fun zL hzL y ↦ abs_sum_smul_le (fun x ↦ by have := hzL x; omega)
          (fun p q ↦ abs_unitVec_le _ q) y
      let vecDiff : Fin P.card × Finset (Fin M_t) → (Fin r × Finset (Fin (N_t + M_t)) → ℤ) :=
        fun x ↦
          unitVec ((P.equivFin.symm x.1).1.1, x.2.map fR ∪ (P.equivFin.symm x.1).1.2.map fL) -
            unitVec ((P.equivFin.symm x.1).1.1, (P.equivFin.symm x.1).1.2.map fL)
      have hvecDiff_bdd : ∀ x y, |vecDiff x y| ≤ (2 : ℤ) := fun x y ↦ by
        have hc1 := abs_unitVec_le
          ((P.equivFin.symm x.1).1.1, x.2.map fR ∪ (P.equivFin.symm x.1).1.2.map fL) y
        have hc2 := abs_unitVec_le ((P.equivFin.symm x.1).1.1, (P.equivFin.symm x.1).1.2.map fL) y
        have ha := abs_sub
          (unitVec ((P.equivFin.symm x.1).1.1, x.2.map fR ∪ (P.equivFin.symm x.1).1.2.map fL) y)
          (unitVec ((P.equivFin.symm x.1).1.1, (P.equivFin.symm x.1).1.2.map fL) y)
        dsimp only [vecDiff, Pi.sub_apply]; omega
      let liftR : (Fin P.card × Finset (Fin M_t) → ℤ) → (Fin r × Finset (Fin (N_t + M_t)) → ℤ) :=
        fun zR ↦ ∑ x : Fin P.card × Finset (Fin M_t), zR x • vecDiff x
      have hliftR_eval : ∀ zR, inst.linComb (liftR zR) = instR.linComb zR := fun zR ↦ by
        rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_zsmul]; refine congrArg (zR x • ·) ?_
        dsimp only [vecDiff]
        rw [map_sub, inst.linComb_unitVec, inst.linComb_unitVec, ← hinstR_eval]
      obtain ⟨z_b, α_y, w_R, colC, hzb_bdd, hα_y, hCb, hCg⟩ :=
        hRamsey_R instR (fun p (u : Box) ↦ c (p.1 + instL.linComb u.1.1, Fin.addCases u.2 p.2))
      let b := instR.linComb z_b
      let w_R_base := replaceWord w_R α_y a₀
      have hShiftEq : ∀ (i : Fin r) (β : Finset (Fin N_t)) (u : Box),
          ¬ (sig i = sig i₁ ∧ ℓ i = ℓ i₁) →
          c (inst.eval i (α_y.map fR ∪ β.map fL) - inst.eval i (β.map fL) + b + instL.linComb u.1.1,
            Fin.addCases u.2 (replaceWord w_R α_y (ℓ i))) =
          c (b + instL.linComb u.1.1, Fin.addCases u.2 w_R_base) := by
        intro i β u hnot
        have hmem : (i, β) ∈ P := Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩, Finset.mem_univ β⟩
        let idx := P.equivFin ⟨(i, β), hmem⟩
        have hidx : (P.equivFin.symm idx).1 = (i, β) := by simp [idx]
        have hev : instR.eval idx α_y =
            inst.eval i (α_y.map fR ∪ β.map fL) - inst.eval i (β.map fL) := by
          rw [hinstR_eval, hidx]
        have hlet : ℓ' idx = ℓ i := by simp [ℓ', hidx]
        have hEq := congrFun ((hCg idx).trans hCb.symm) u
        simpa [hev, hlet, b, w_R_base] using hEq
      rcases hFocus_t instL (fun p ↦ c (b + p.1, Fin.addCases p.2 w_R_base)) with
        ⟨z', α', wL, col, hz', hα', hca', hcp⟩ |
        ⟨z, β, w, cols, hz_bdd, _hβ_ne, hw_a0, hw_rep, hz_sum, hcm, hcols_inj, hcs⟩
      · refine Or.inl ⟨liftR z_b + liftL z', α'.map fL, Fin.addCases wL w_R_base, col, fun y ↦ ?_,
          Finset.map_nonempty.mpr hα', ?_, fun i ↦ ?_⟩
        · have h1 := abs_sum_smul_le hzb_bdd hvecDiff_bdd y
          have h2 := hliftL_bdd z' hz' y
          have h3 := abs_add_le (liftR z_b y) (liftL z' y)
          dsimp only [liftR, B_R, B_L, Pi.add_apply] at h1 h3 ⊢; omega
        · rw [map_add, hliftR_eval, hliftL_eval, replaceWord_addCases_left]
          simpa [b] using hca'
        · have hi := hcp i
          rw [SymbInst.pullbackLeft_eval] at hi
          rw [map_add, hliftR_eval, hliftL_eval, replaceWord_addCases_left]
          have heq : inst.eval i (α'.map fL) + (b + instL.linComb z') =
              b + (inst.eval i (α'.map fL) + instL.linComb z') := by abel
          rw [heq]; exact hi
      · let last_idx : Fin t := ⟨t - 1, by omega⟩
        let z_last_new := liftR z_b + liftL (z last_idx) + unitVec (i₁, α_y.map fR)
        let w_last_new : Fin (N_t + M_t) → Λ :=
          Fin.addCases (w last_idx) (replaceWord w_R α_y (ℓ i₁))
        let z_new : Fin (t + 1) → (Fin r × Finset (Fin (N_t + M_t)) → ℤ) :=
          Fin.snoc (fun m ↦ liftR z_b + liftL (z m)) z_last_new
        let β_new : Fin (t + 1) → Finset (Fin (N_t + M_t)) :=
          Fin.snoc (fun m ↦ (β m).map fL ∪ α_y.map fR) ∅
        let w_new : Fin (t + 1) → (Fin (N_t + M_t) → Λ) :=
          Fin.snoc (fun m ↦ Fin.addCases (w m) w_R_base) w_last_new
        have hzn_bdd : ∀ m y, |z_new m y| ≤ ((B_R + B_L + 1 : ℕ) : ℤ) := fun m y ↦ by
          refine Fin.lastCases ?_ ?_ m
          · simp only [z_new, Fin.snoc_last, z_last_new]
            have h1 := abs_sum_smul_le hzb_bdd hvecDiff_bdd y
            have h2 := hliftL_bdd (z last_idx) (hz_bdd last_idx) y
            have h3 := abs_unitVec_le (i₁, α_y.map fR) y
            have ha := abs_add_le (liftR z_b y + liftL (z last_idx) y) (unitVec (i₁, α_y.map fR) y)
            have hb := abs_add_le (liftR z_b y) (liftL (z last_idx) y)
            dsimp only [liftR, B_R, B_L, Pi.add_apply] at h1 ha hb ⊢; omega
          · intro k
            simp only [z_new, Fin.snoc_castSucc]
            have h1 := abs_sum_smul_le hzb_bdd hvecDiff_bdd y
            have h2 := hliftL_bdd (z k) (hz_bdd k) y
            have hb := abs_add_le (liftR z_b y) (liftL (z k) y)
            dsimp only [liftR, B_R, B_L, Pi.add_apply] at h1 hb ⊢; omega
        have hzn_eval_lt : ∀ m : Fin t,
            inst.linComb (z_new m.castSucc) = b + instL.linComb (z m) := fun m ↦ by
          simp [z_new, Fin.snoc_castSucc, map_add, hliftR_eval, hliftL_eval, b]
        have hzn_eval_last : inst.linComb z_last_new =
            b + instL.linComb (z last_idx) + inst.eval i₁ (α_y.map fR) := by
          simp [z_last_new, map_add, hliftR_eval, hliftL_eval, inst.linComb_unitVec, b]
        have hw_new_a0 : ∀ m, ∀ j ∈ β_new m, w_new m j = a₀ := fun m ↦
          Fin.lastCases (fun j hj ↦ by simp [β_new] at hj)
            (fun m j hj ↦ by
              simp only [β_new, w_new, Fin.snoc_castSucc] at hj ⊢
              rcases Finset.mem_union.mp hj with hjL | hjR
              · rcases Finset.mem_map.mp hjL with ⟨jL, hjL', rfl⟩
                simp [fL, Fin.addCases_left, hw_a0 m jL hjL']
              · rcases Finset.mem_map.mp hjR with ⟨jR, hjR', rfl⟩
                simp [fR, Fin.addCases_right, w_R_base, hjR']) m
        have hw_new_rep : ∀ m, replaceWord (w_new m) (β_new m) (ℓ i₁) = w_last_new := fun m ↦
          Fin.lastCases (by simp [w_new, β_new, w_last_new])
            (fun m ↦ by
              simp only [w_new, β_new, Fin.snoc_castSucc, w_last_new]
              rw [replaceWord_addCases_union_left, hw_rep m, replaceWord_idem]) m
        have hz_new_sum : ∀ m,
            inst.linComb (z_new m) + inst.eval i₁ (β_new m) = inst.linComb z_last_new := fun m ↦
          Fin.lastCases (by simp [z_new, β_new, inst.eval_empty])
            (fun m ↦ by
              have hdj : Disjoint ((β m).map fL) (α_y.map fR) := by
                rw [Finset.disjoint_left]
                intro x hx1 hx2
                rcases Finset.mem_map.mp hx1 with ⟨x1, _, rfl⟩
                rcases Finset.mem_map.mp hx2 with ⟨x2, _, h⟩
                have hv := congrArg Fin.val h; simp [fL, fR] at hv; omega
              simp only [z_new, β_new, Fin.snoc_castSucc]
              rw [map_add, hliftR_eval, hliftL_eval, hzn_eval_last,
                eval_disjoint_union_of_degZero inst hdeg0 hdj]
              have hz_m := hz_sum m
              rw [show instL.eval i₁ (β m) = inst.eval i₁ ((β m).map fL) from rfl] at hz_m
              calc (instR.linComb z_b + instL.linComb (z m)) +
                    (inst.eval i₁ ((β m).map fL) + inst.eval i₁ (α_y.map fR))
                  = b + (instL.linComb (z m) + inst.eval i₁ ((β m).map fL)) +
                      inst.eval i₁ (α_y.map fR) := by dsimp only [b]; abel
                _ = b + instL.linComb (z last_idx) + inst.eval i₁ (α_y.map fR) := by rw [hz_m]) m
        have hcol_lt : ∀ m : Fin t,
            c (inst.linComb (z_new m.castSucc), w_new m.castSucc) = cols m := fun m ↦ by
          simp only [w_new, Fin.snoc_castSucc]
          rw [hzn_eval_lt m]
          exact hcm m
        have hstep_lt : ∀ (m : Fin t) (i : Fin r), ¬ (sig i = sig i₁ ∧ ℓ i = ℓ i₁) →
            c (inst.eval i (β_new m.castSucc) + inst.linComb (z_new m.castSucc),
              replaceWord (w_new m.castSucc) (β_new m.castSucc) (ℓ i)) = cols m := by
          intro m i hnot
          simp only [β_new, w_new, Fin.snoc_castSucc]
          rw [hzn_eval_lt m, replaceWord_addCases_union_left, replaceWord_idem, Finset.union_comm]
          let u_vec := z m + unitVec (i, β m)
          have hu_bdd : ∀ x, |u_vec x| ≤ ((B_t + 1 : ℕ) : ℤ) := fun x ↦ by
            have h1 := hz_bdd m x; have h2 := abs_unitVec_le (i, β m) x
            have h3 := abs_add_le (z m x) (unitVec (i, β m) x)
            dsimp only [u_vec, Pi.add_apply]; omega
          have hu_eval :
              instL.linComb u_vec = inst.eval i ((β m).map fL) + instL.linComb (z m) := by
            rw [map_add, instL.linComb_unitVec, add_comm]; rfl
          have hpt : inst.eval i (α_y.map fR ∪ (β m).map fL) + (b + instL.linComb (z m)) =
              (inst.eval i (α_y.map fR ∪ (β m).map fL) - inst.eval i ((β m).map fL)) + b +
                instL.linComb u_vec := by
            rw [hu_eval]; abel
          rw [hpt, hShiftEq i (β m) ⟨⟨u_vec, hu_bdd⟩, replaceWord (w m) (β m) (ℓ i)⟩ hnot, hu_eval]
          dsimp only [fL]; rw [← SymbInst.pullbackLeft_eval]; exact hcs m i hnot
        let col_last := c (inst.linComb z_last_new, w_last_new)
        by_cases hhit : ∃ m : Fin t, cols m = col_last
        · obtain ⟨m, hm⟩ := hhit
          refine Or.inl ⟨z_new m.castSucc, β_new m.castSucc, w_new m.castSucc, cols m,
            hzn_bdd m.castSucc, ?_, ?_, fun i ↦ ?_⟩
          · simp only [β_new, Fin.snoc_castSucc]
            exact Finset.Nonempty.inr (Finset.map_nonempty.mpr hα_y)
          · rw [replaceWord_of_forall_eq (hw_new_a0 m.castSucc), hcol_lt m]
          · by_cases hS : sig i = sig i₁ ∧ ℓ i = ℓ i₁
            · have hev : inst.eval i (β_new m.castSucc) = inst.eval i₁ (β_new m.castSucc) :=
                eval_eq_of_eq_degZero inst hS.1 hdeg0 _
              rw [hev, add_comm (inst.eval i₁ _), hz_new_sum m.castSucc, hS.2,
                hw_new_rep m.castSucc]
              exact hm.symm
            · exact hstep_lt m i hS
        · push Not at hhit
          refine Or.inr ⟨z_new, β_new, w_new, Fin.snoc cols col_last, hzn_bdd, ?_, hw_new_a0,
            fun m ↦ by
              rw [show (⟨t + 1 - 1, by omega⟩ : Fin (t + 1)) = Fin.last t from Fin.ext (by simp)]
              simp only [w_new, Fin.snoc_last]; exact hw_new_rep m,
            fun m ↦ by
              rw [show (⟨t + 1 - 1, by omega⟩ : Fin (t + 1)) = Fin.last t from Fin.ext (by simp)]
              simp only [z_new, Fin.snoc_last]; exact hz_new_sum m,
            ?_, fin_snoc_injective hcols_inj hhit, ?_⟩
          · intro m hm
            refine Fin.lastCases (fun hm' ↦ by simp at hm') (fun m' _ ↦ by
              simp only [β_new, Fin.snoc_castSucc]
              exact Finset.Nonempty.inr (Finset.map_nonempty.mpr hα_y)) m hm
          · intro m; refine Fin.lastCases (by simp [z_new, w_new, col_last])
              (fun k ↦ by simpa using hcol_lt k) m
          · intro m i hnot
            refine Fin.lastCases ?_ (fun k ↦ by simpa using hstep_lt k i hnot) m
            simp [β_new, w_new, z_new, inst.eval_empty, col_last]

private lemma exists_mono_symbInst_word.{v} {d M r : ℕ} {Λ : Type} [Finite Λ]
    (sig : Fin r → SymbTerm d M) (ℓ : Fin r → Λ) (a₀ : Λ) (κ : Type) [Finite κ] :
    ∃ B N : ℕ, 1 ≤ N ∧ ∀ {G : Type v} [AddCommGroup G] (inst : SymbInst sig N G)
      (c : G × (Fin N → Λ) → κ),
      ∃ (z : Fin r × Finset (Fin N) → ℤ) (α : Finset (Fin N)) (w : Fin N → Λ) (col : κ),
        (∀ x, |z x| ≤ (B : ℤ)) ∧ α.Nonempty ∧
        c (inst.linComb z, replaceWord w α a₀) = col ∧
        ∀ i, c (inst.eval i α + inst.linComb z, replaceWord w α (ℓ i)) = col := by
  classical
  let P : Multiset ℕ → Prop := fun wt ↦
    ∀ {M' r' : ℕ} (sig' : Fin r' → SymbTerm d M') (ℓ' : Fin r' → Λ), sigWeight sig' ℓ' = wt →
      ∀ (κ' : Type) [Finite κ'],
        ∃ B N : ℕ, 1 ≤ N ∧ ∀ {G : Type v} [AddCommGroup G] (inst : SymbInst sig' N G)
          (C : G × (Fin N → Λ) → κ'),
          ∃ (z : Fin r' × Finset (Fin N) → ℤ) (α : Finset (Fin N)) (w : Fin N → Λ) (col : κ'),
            (∀ x, |z x| ≤ (B : ℤ)) ∧ α.Nonempty ∧
            C (inst.linComb z, replaceWord w α a₀) = col ∧
            ∀ idx, C (inst.eval idx α + inst.linComb z, replaceWord w α (ℓ' idx)) = col
  have hmain : ∀ wt, P wt := fun wt ↦
    Multiset.wellFounded_isDershowitzMannaLT.induction (C := P) wt
      fun wt ih {M' r'} sig' ℓ' hwt κ' _ ↦ by
        rcases Nat.eq_zero_or_pos r' with rfl | hr_pos
        · refine ⟨0, 1, le_rfl, fun _ c ↦ ⟨0, {0}, fun _ ↦ a₀, c (0, fun _ ↦ a₀),
            fun _ ↦ by simp, Finset.singleton_nonempty 0, ?_, fun i ↦ i.elim0⟩⟩
          rw [replaceWord_of_forall_eq (fun _ _ ↦ rfl)]
          simp
        · have hne : (Finset.univ : Finset (Fin r')).Nonempty :=
            Finset.univ_nonempty_iff.mpr ⟨⟨0, hr_pos⟩⟩
          obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i ↦ (sig' i).1) hne
          let _ : Fintype κ' := Fintype.ofFinite κ'
          by_cases hcase1 : 0 < (sig' i₀).1.1 ∨ ∀ i : Fin r', sig' i = sig' i₀ → ℓ' i = a₀
          · obtain ⟨B, N, hN, hFocus⟩ :=
              case1_focusing (κ := κ') sig' ℓ' a₀ i₀
                (fun i ↦ hi₀_min i (Finset.mem_univ i)) hcase1
                (fun {M'' r''} sig'' ℓ'' hlt κ'' hfin ↦
                  @ih (sigWeight sig'' ℓ'') (hwt ▸ hlt) M'' r'' sig'' ℓ'' rfl κ'' hfin)
                (Fintype.card κ' + 1)
            refine ⟨B, N, hN, fun inst c ↦ ?_⟩
            rcases hFocus inst c with hWin | ⟨_, _, _, cols, _, _, _, hcols_inj, _⟩
            · exact hWin
            · have hle := Fintype.card_le_of_injective cols hcols_inj
              rw [Fintype.card_fin] at hle; omega
          · push Not at hcase1
            obtain ⟨hdeg0_le, ⟨i₁, hsig1, hne1⟩⟩ := hcase1
            have hdeg0 : (sig' i₁).1.1 = 0 := by rw [hsig1]; omega
            obtain ⟨B, N, hN, hFocus⟩ :=
              case2_focusing (κ := κ') sig' ℓ' a₀ i₁ hdeg0 hne1
                (fun {M'' r''} sig'' ℓ'' hlt κ'' hfin ↦
                  @ih (sigWeight sig'' ℓ'') (hwt ▸ hlt) M'' r'' sig'' ℓ'' rfl κ'' hfin)
                (Fintype.card κ' + 1) (by omega)
            refine ⟨B, N, hN, fun inst c ↦ ?_⟩
            rcases hFocus inst c with hWin | ⟨_, _, _, cols, _, _, _, _, _, _, hcols_inj, _⟩
            · exact hWin
            · have hle := Fintype.card_le_of_injective cols hcols_inj
              rw [Fintype.card_fin] at hle; omega
  exact hmain (sigWeight sig ℓ) sig ℓ rfl κ

/-- **Uniform Synchronized Set-Polynomial and Hales--Jewett Theorem**: for every finite palette
`κ`, finite alphabet `Λ`, base letter `a₀ : Λ`, degree bound `d : ℕ`, and letter assignment
`ℓ : Fin r → Λ`, there exists `N ≥ 1` such that for any additive commutative group `G`, any
`d`-bounded additive set-polynomials `p i : Finset (Fin N) → G` with `p i ∅ = 0`, and any
coloring `c : G × (Fin N → Λ) → κ`, there exist `g₀ : G`, a nonempty `α : Finset (Fin N)`, and
`w : Fin N → Λ` making `(g₀, replaceWord w α a₀)` and all `(p i α + g₀, replaceWord w α (ℓ i))`
monochromatic. -/
theorem exists_mono_addSetPolynomial_word {κ Λ : Type*} [Finite κ] [Finite Λ] (a₀ : Λ)
    {r : ℕ} (d : ℕ) (ℓ : Fin r → Λ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ {G : Type*} [AddCommGroup G] (c : G × (Fin N → Λ) → κ)
      (p : Fin r → Finset (Fin N) → G),
      (∀ i : Fin r, IsAddSetPolynomialOfDegLe d (p i) ∧ p i ∅ = 0) →
      ∃ (g₀ : G) (α : Finset (Fin N)) (w : Fin N → Λ) (col : κ),
        α.Nonempty ∧
        c (g₀, replaceWord w α a₀) = col ∧
        ∀ i : Fin r, c (p i α + g₀, replaceWord w α (ℓ i)) = col := by
  classical
  obtain ⟨n_col, ⟨e_col⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨n_alp, ⟨e_alp⟩⟩ := Finite.exists_equiv_fin Λ
  let a₀' : Fin n_alp := e_alp a₀
  let ℓ' : Fin r → Fin n_alp := fun i ↦ e_alp (ℓ i)
  let d' := max d 1
  have hd'_pos : 0 < d' := lt_of_lt_of_le Nat.one_pos (Nat.le_max_right d 1)
  let e_top : Fin d' := ⟨d' - 1, by omega⟩
  let sig : Fin r → SymbTerm d' r := fun i ↦ ⟨e_top, ⟨unitVec i, unitVec_ne_zero i⟩⟩
  obtain ⟨_, N, hN, hSymb⟩ := exists_mono_symbInst_word sig ℓ' a₀' (Fin n_col)
  refine ⟨N, hN, fun {G} _ c p hp ↦ ?_⟩
  let inst : SymbInst sig N G :=
    { basis := fun e j α ↦ if e = e_top then p j α else 0
      basis_deg := fun e j ↦ by
        by_cases he : e = e_top
        · subst he
          have hd_eq : e_top.1 + 1 = d' := by simp [e_top]; omega
          simp only [↓reduceIte]
          rw [hd_eq]; exact (hp j).1.mono (Nat.le_max_left d 1)
        · simp only [he, ↓reduceIte]; exact isAddSetPolynomialOfDegLe_zero _
      basis_empty := fun e j ↦ by by_cases he : e = e_top <;> simp [he, (hp j).2]
      tail := fun _ _ ↦ 0
      tail_deg := fun _ ↦ isAddSetPolynomialOfDegLe_zero _
      tail_empty := fun _ ↦ rfl }
  let c' : G × (Fin N → Fin n_alp) → Fin n_col :=
    fun q ↦ e_col (c (q.1, fun j ↦ e_alp.symm (q.2 j)))
  obtain ⟨z, α, w', col', _, hα, hc₀, hmono⟩ := hSymb inst c'
  let w : Fin N → Λ := fun j ↦ e_alp.symm (w' j)
  have hrep : ∀ a : Λ, (fun j ↦ e_alp.symm (replaceWord w' α (e_alp a) j)) = replaceWord w α a :=
    fun a ↦ by funext j; by_cases hj : j ∈ α <;> simp [w, hj]
  refine ⟨inst.linComb z, α, w, e_col.symm col', hα, ?_, fun i ↦ ?_⟩
  · refine e_col.injective ?_
    rw [← hrep a₀]
    simpa [c', a₀'] using hc₀
  · refine e_col.injective ?_
    have hev : inst.eval i α = p i α := by simp [SymbInst.eval, inst, sig, unitVec]
    rw [← hrep (ℓ i)]
    simpa [c', hev, ℓ'] using hmono i

end ColorFocusingWord

section StepPoly

/-- For any function `f : S → ℤ`, constant `c : G`, and exponents `1 ≤ m ≤ D`, the map
`α ↦ (∑ i ∈ α, f i) ^ m • c` is an additive set-polynomial of degree at most `D` vanishing at
`∅`. -/
theorem isAddSetPolynomialOfDegLe_sum_pow_smul {S G : Type*} [AddCommGroup G]
    (f : S → ℤ) (c : G) {m D : ℕ} (hm1 : 1 ≤ m) (hmD : m ≤ D) :
    Combinatorics.IsAddSetPolynomialOfDegLe D
      (fun α : Finset S ↦ (∑ i ∈ α, f i) ^ m • c) ∧
      ((∑ i ∈ (∅ : Finset S), f i) ^ m • c = 0) := by
  have hform : (fun α : Finset S ↦ (∑ i ∈ α, f i) ^ m • c) =
      Combinatorics.addSetMonomialMap (fun s : Fin m → S ↦ (∏ j : Fin m, f (s j)) • c) := by
    funext α
    simp only [Combinatorics.addSetMonomialMap_apply, Finset.sum_pow', Finset.sum_smul]
  rw [hform]
  refine ⟨Combinatorics.isAddSetPolynomialOfDegLe_addSetMonomialMap hmD _, ?_⟩
  simp [zero_pow (by omega : m ≠ 0)]

end StepPoly

end Papers.arxiv_2408_13974

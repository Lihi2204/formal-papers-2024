module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Weber, "Link patterns and elliptic
   Hecke algebra", arXiv:2404.08911, https://arxiv.org/abs/2404.08911, DOI:
   https://doi.org/10.1112/jlms.70648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08911.EllipticClasses
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# General Flip Relation, Presentation Independence, and Main Theorem

Formalizes Sections 15 and 17 of Andrzej Weber, *Link patterns and elliptic Hecke algebra*
(`arXiv:2404.08911`): the generic non-degeneracy locus `EllClassNondeg`, the general `(m, r)`
flip relation `flip_general_bar`, stabilizer invariance `stabilizer_invariance_bar`, Theorem
`niezalezy` (`ellClassBarPerm_eq_of_smul_eq`, Section 15), Theorem `main`
(`ellClassPerm_eq_of_isMinLengthRep`, Section 17), canonical link-pattern elliptic classes
`ellLinkClass`, Example `przyklad42e`, and concrete non-vacuity witnesses on
`normTheta UpperHalfPlane.I`. All theorems are proved under standard Lean axioms.
-/

public section

open Complex EllipticDynamicalRMatrix TauCeti TauCeti.BraidGroup
open scoped Real BigOperators Matrix

namespace Papers.arxiv_2404_08911

/-! ### 4. General Flip, Theorem `niezalezy`, Theorem `main`, `ellLinkClass`, and Example `4, 2` -/

section MainTheorems

variable {K : Type*} [Field K]

/-- Generic non-vanishing / pole-free condition for elliptic Demazure classes of size `m`, rank `r`.
-/
def EllClassNondeg (θ : K → K) (m r : ℕ) (h u : K) (μ : Fin r → K) (x : Fin m → K) : Prop :=
  (∀ a b : Fin m, a ≠ b → θ (x a - x b) ≠ 0) ∧
  (∀ a b : Fin m, a ≠ b → θ (u + x a - x b) ≠ 0) ∧
  θ h ≠ 0 ∧
  (∀ k : Fin r, θ (μ k) ≠ 0) ∧
  (∀ a b : Fin m, a ≠ b → ¬ (r ≤ a.1 ∧ a.1 < m - r ∧ r ≤ b.1 ∧ b.1 < m - r) →
    θ (minNodeWeight m r h μ a - minNodeWeight m r h μ b) ≠ 0 ∧
    θ (minNodeWeight m r h μ a - minNodeWeight m r h μ b + h) ≠ 0)

theorem ellClassNondeg_def (θ : K → K) (m r : ℕ) (h u : K) (μ : Fin r → K) (x : Fin m → K) :
    EllClassNondeg θ m r h u μ x ↔
      (∀ a b : Fin m, a ≠ b → θ (x a - x b) ≠ 0) ∧
      (∀ a b : Fin m, a ≠ b → θ (u + x a - x b) ≠ 0) ∧
      θ h ≠ 0 ∧
      (∀ k : Fin r, θ (μ k) ≠ 0) ∧
      (∀ a b : Fin m, a ≠ b → ¬ (r ≤ a.1 ∧ a.1 < m - r ∧ r ≤ b.1 ∧ b.1 < m - r) →
        θ (minNodeWeight m r h μ a - minNodeWeight m r h μ b) ≠ 0 ∧
        θ (minNodeWeight m r h μ a - minNodeWeight m r h μ b + h) ≠ 0) := Iff.rfl

/-- Relabelling `μ ↦ μ ∘ σ` acts on `minNodeWeight` by `pairedPerm m r hrm σ`. -/
theorem minNodeWeight_comp_perm {R : Type*} [Ring R] (m r : ℕ) (hrm : 2 * r ≤ m) (h : R)
    (μ : Fin r → R) (σ : Equiv.Perm (Fin r)) (a : Fin m) :
    minNodeWeight m r h (μ ∘ σ) a = minNodeWeight m r h μ (pairedPerm m r hrm σ a) := by
  by_cases ha1 : a.1 < r
  · let k : Fin r := ⟨a.1, ha1⟩
    have harg : a = ⟨k.1, by omega⟩ := Fin.ext rfl
    rw [minNodeWeight_of_lt m r h _ a ha1]
    conv_rhs => rw [harg, pairedPerm_apply_target m r hrm σ k]
    rw [minNodeWeight_of_lt m r h μ _ (σ k).2]; rfl
  · by_cases ha2 : a.1 < m - r
    · rw [pairedPerm_apply_loose m r hrm σ a (by omega) ha2,
        minNodeWeight_of_loose m r h _ a (by omega) ha2,
        minNodeWeight_of_loose m r h _ a (by omega) ha2]
    · let l : Fin r := ⟨a.1 - (m - r), by omega⟩
      have harg : a = ⟨m - r + l.1, by omega⟩ := Fin.ext (by dsimp [l]; omega)
      rw [minNodeWeight_of_ge m r h _ hrm a (by omega)]
      conv_rhs => rw [harg, pairedPerm_apply_source m r hrm σ l]
      rw [minNodeWeight_of_ge m r h μ hrm _ (by dsimp; omega)]
      simp only [Function.comp_apply]
      congr 1; exact congrArg μ (Fin.ext (by dsimp [l]; omega))

/-- `EllClassNondeg` is preserved under relabelling `μ ↦ μ ∘ σ`. -/
theorem EllClassNondeg.comp_perm_mu {θ : K → K} {m r : ℕ} (hrm : 2 * r ≤ m)
    {h u : K} {μ : Fin r → K} {x : Fin m → K} (hnd : EllClassNondeg θ m r h u μ x)
    (σ : Equiv.Perm (Fin r)) : EllClassNondeg θ m r h u (μ ∘ σ) x := by
  rw [ellClassNondeg_def] at hnd ⊢
  refine ⟨hnd.1, hnd.2.1, hnd.2.2.1, fun k ↦ hnd.2.2.2.1 (σ k), fun a b hab hnl ↦ ?_⟩
  rw [minNodeWeight_comp_perm m r hrm h μ σ a, minNodeWeight_comp_perm m r hrm h μ σ b]
  refine hnd.2.2.2.2 _ _ (fun h' ↦ hab ((pairedPerm m r hrm σ).injective h')) fun hL ↦ hnl ?_
  have hfix : ∀ c : Fin m, r ≤ (pairedPerm m r hrm σ c).1 → (pairedPerm m r hrm σ c).1 < m - r →
      r ≤ c.1 ∧ c.1 < m - r := fun c h1 h2 ↦ by
    have heq : pairedPerm m r hrm σ c = pairedPerm m r hrm σ (pairedPerm m r hrm σ c) :=
      (pairedPerm_apply_loose m r hrm σ _ h1 h2).symm
    have hc : c = pairedPerm m r hrm σ c := (pairedPerm m r hrm σ).injective heq
    rw [hc]; exact ⟨h1, h2⟩
  exact ⟨(hfix a hL.1 hL.2.1).1, (hfix a hL.1 hL.2.1).2,
    (hfix b hL.2.2.1 hL.2.2.2).1, (hfix b hL.2.2.1 hL.2.2.2).2⟩

/-- `EllClassNondeg` is preserved under permuting coordinates `x ↦ x ∘ w`. -/
theorem EllClassNondeg.comp_perm_x {θ : K → K} {m r : ℕ} {h u : K} {μ : Fin r → K}
    {x : Fin m → K} (hnd : EllClassNondeg θ m r h u μ x) (w : Equiv.Perm (Fin m)) :
    EllClassNondeg θ m r h u μ (x ∘ w) := by
  rw [ellClassNondeg_def] at hnd ⊢
  exact ⟨fun a b hab ↦ hnd.1 (w a) (w b) (fun h' ↦ hab (w.injective h')),
    fun a b hab ↦ hnd.2.1 (w a) (w b) (fun h' ↦ hab (w.injective h')),
    hnd.2.2.1, hnd.2.2.2.1, hnd.2.2.2.2⟩

/-- Under `PreservesLooseOrder m r w`, every inversion weight difference of `w` avoids the poles
`θ ν = 0` and `θ (ν + h) = 0` on the generic locus `EllClassNondeg` (Section 14). -/
theorem EllClassNondeg.invWeight_ne_zero {θ : K → K} {m r : ℕ} {h u : K} {μ : Fin r → K}
    {x : Fin m → K} (hnd : EllClassNondeg θ m r h u μ x) {w : Equiv.Perm (Fin m)}
    (hloose : PreservesLooseOrder m r w) :
    ∀ ν ∈ invWeightMultiset m r h μ 1 w, θ ν ≠ 0 ∧ θ (ν + h) ≠ 0 := by
  intro ν hν
  rw [invWeightMultiset_def, Multiset.mem_map] at hν
  rcases hν with ⟨p, hp, rfl⟩
  rw [Finset.mem_val, Finset.mem_filter] at hp
  rw [preservesLooseOrder_def] at hloose
  exact ((ellClassNondeg_def ..).mp hnd).2.2.2.2 p.1 p.2 (ne_of_lt hp.2.1) fun hL ↦
    lt_asymm hp.2.2 (hloose p.1 p.2 hL.1 hp.2.1 hL.2.2.2)

private theorem ellDemazureBarWord_append' (θ : K → K) {m : ℕ} (h : K) (α : Fin m → K)
    (ω₁ ω₂ : List (Fin (m - 1))) (f : (Fin m → K) → K) :
    ellDemazureBarWord θ h α (ω₁ ++ ω₂) f =
      ellDemazureBarWord θ h (fun k ↦ α (((TauCeti.permCoxeterSystem m).wordProd ω₂)⁻¹ k)) ω₁
        (ellDemazureBarWord θ h α ω₂ f) := by
  induction ω₁ with
  | nil => simp
  | cons i ω₁ ih =>
      simp only [List.cons_append, ellDemazureBarWord_cons, CoxeterSystem.wordProd_append,
        mul_inv_rev, Equiv.Perm.mul_apply, ih]

private theorem ellDemazureBarWord_congr_perm' (θ : K → K) {m : ℕ} (h : K) (α : Fin m → K)
    (ω : List (Fin (m - 1))) {g₁ g₂ : (Fin m → K) → K} {x : Fin m → K}
    (hg : ∀ w : Equiv.Perm (Fin m), g₁ (x ∘ w) = g₂ (x ∘ w)) (w : Equiv.Perm (Fin m)) :
    ellDemazureBarWord θ h α ω g₁ (x ∘ w) = ellDemazureBarWord θ h α ω g₂ (x ∘ w) := by
  induction ω generalizing w with
  | nil => simpa using hg w
  | cons i ω ih =>
      simp only [ellDemazureBarWord_cons, ellDemazureBar_def, ellDemazure_def]
      rw [ih w, show (x ∘ w) ∘ transposition i = x ∘ (w * transposition i) from rfl, ih _]

/-- Along any reduced word `ω` whose product preserves loose-node order, every admissible parameter
avoids `θ ν = 0` and `θ (ν + h) = 0` on `EllClassNondeg` (Section 14). -/
theorem wordParams_reduced_ne_zero {θ : K → K} {m r : ℕ} {h u : K} {μ : Fin r → K}
    {x : Fin m → K} (hnd : EllClassNondeg θ m r h u μ x) {ω : List (Fin (m - 1))}
    (hred : (TauCeti.permCoxeterSystem m).IsReduced ω)
    (hloose : PreservesLooseOrder m r ((TauCeti.permCoxeterSystem m).wordProd ω)) :
    ∀ ν ∈ wordParams (minNodeWeight m r h μ) ω, θ ν ≠ 0 ∧ θ (ν + h) ≠ 0 := by
  intro ν hν
  have hmem : ν ∈ (wordParams (minNodeWeight m r h μ) ω : Multiset K) := Multiset.mem_coe.mpr hν
  have hms := wordParams_multiset_eq_invWeightMultiset r h μ 1 hred
  exact hnd.invWeight_ne_zero hloose ν (hms ▸ hmem)

/-- **Corollary 14.2 (Section 14, `main.tex:1190–1194`)**: if `w` preserves the order of loose
nodes, then on the generic locus `EllClassNondeg`, every reduced word `ω` representing `w` avoids
all vanishing normalization denominators (`θ ν ≠ 0` and `θ (ν + h) ≠ 0`) and evaluates to the
canonical normalized permutation class `ellClassBarPerm`. -/
theorem ellClassBarPerm_eq_word_of_preservesLooseOrder {θ : K → K} [IsOddRiemannTheta θ]
    {m r : ℕ} (hrm : 2 * r ≤ m) {h u : K} {μ : Fin r → K} {w : Equiv.Perm (Fin m)}
    {ω : List (Fin (m - 1))} (hred : (TauCeti.permCoxeterSystem m).IsReduced ω)
    (hprod : (TauCeti.permCoxeterSystem m).wordProd ω = w)
    (hloose : PreservesLooseOrder m r w) {x : Fin m → K}
    (hnd : EllClassNondeg θ m r h u μ x) :
    (∀ ν ∈ wordParams (minNodeWeight m r h μ) ω, θ ν ≠ 0 ∧ θ (ν + h) ≠ 0) ∧
      ellClassBarPerm θ m r hrm h u μ w x =
        ellDemazureBarWord θ h (minNodeWeight m r h μ) ω (ellMinClass θ m r hrm h u μ) x := by
  have hpar := wordParams_reduced_ne_zero hnd hred (hprod.symm ▸ hloose)
  have hnd' := (ellClassNondeg_def ..).mp hnd
  exact ⟨hpar, ellClassBarPerm_eq_word hrm hprod hnd'.1 hnd'.2.2.1 hpar
    (hnd.invWeight_ne_zero hloose)⟩

/-- **General `m, r` flip relation** (Section 15): for any adjacent arc transposition
`k : Fin (r - 1)`, applying `overline{C}_{k} overline{C}_{m - r + k}` to
`ellMinClass ... (μ ∘ s_k)` recovers `ellMinClass ... μ`. -/
theorem flip_general_bar {θ : K → K} [IsOddRiemannTheta θ] {m r : ℕ} (hrm : 2 * r ≤ m)
    {h u : K} {μ : Fin r → K} (k : Fin (r - 1)) {x : Fin m → K}
    (hnd : EllClassNondeg θ m r h u μ x) :
    let k_lo : Fin (m - 1) := ⟨k.1, by omega⟩
    let k_hi : Fin (m - 1) := ⟨m - r + k.1, by omega⟩
    ellDemazureBarWord θ h (minNodeWeight m r h (μ ∘ transposition k)) [k_lo, k_hi]
      (ellMinClass θ m r hrm h u (μ ∘ transposition k)) x =
      ellMinClass θ m r hrm h u μ x := by
  intro k_lo k_hi
  let k0 : Fin r := ⟨k.1, by omega⟩
  let k1 : Fin r := ⟨k.1 + 1, by omega⟩
  have hk01 : k0 ≠ k1 := fun h' ↦ by have := congrArg Fin.val h'; dsimp [k0, k1] at this; omega
  have hstk : strand k = k0 := Fin.ext (val_strand k)
  have hstsk : strandSucc k = k1 := Fin.ext (val_strandSucc k)
  have htk_eq : transposition k = Equiv.swap k0 k1 := by rw [transposition_eq_swap, hstk, hstsk]
  have htk0 : transposition k k0 = k1 := by rw [htk_eq, Equiv.swap_apply_left]
  have htk1 : transposition k k1 = k0 := by rw [htk_eq, Equiv.swap_apply_right]
  have hsl : strand k_lo = ⟨k.1, by omega⟩ := Fin.ext (val_strand k_lo)
  have hsl' : strandSucc k_lo = ⟨k.1 + 1, by omega⟩ := Fin.ext (val_strandSucc k_lo)
  have hsh : strand k_hi = ⟨m - r + k.1, by omega⟩ := Fin.ext (val_strand k_hi)
  have hsh' : strandSucc k_hi = ⟨m - r + k.1 + 1, by omega⟩ := Fin.ext (val_strandSucc k_hi)
  let M : (Fin m → K) → K := fun y ↦
    (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i ≠ k0 ∧ i ≠ k1),
      (ellDelta θ (u + y ⟨i.1, by omega⟩ - y ⟨m - r + i.1, by omega⟩) (μ i) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - r + i.1 < j.1),
          ellDelta θ (u + y ⟨i.1, by omega⟩ - y j) h)) *
    (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - r + k.1 + 1 < j.1),
      (ellDelta θ (u + y ⟨k.1, by omega⟩ - y j) h *
        ellDelta θ (u + y ⟨k.1 + 1, by omega⟩ - y j) h))
  have hfac : ∀ (μ' : Fin r → K), (∀ i : Fin r, i ≠ k0 → i ≠ k1 → μ' i = μ i) →
      ∀ y : Fin m → K,
        ellMinClass θ m r hrm h u μ' y =
          M y * ellMinClass θ 4 2 (by omega) h u ![μ' k0, μ' k1]
            ![y ⟨k.1, by omega⟩, y ⟨k.1 + 1, by omega⟩,
              y ⟨m - r + k.1, by omega⟩, y ⟨m - r + k.1 + 1, by omega⟩] := by
    intro μ' hμ' y
    rw [ellMinClass_def, ellMinClass_42]
    have hsplit_r : (Finset.univ : Finset (Fin r)) =
        insert k0 (insert k1 (Finset.univ.filter fun i : Fin r ↦ i ≠ k0 ∧ i ≠ k1)) := by
      ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases h1 : i = k0
      · exact Or.inl h1
      · by_cases h2 : i = k1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
    rw [hsplit_r, Finset.prod_insert (by simp [hk01]), Finset.prod_insert (by simp)]
    have hrest :
        (∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i ≠ k0 ∧ i ≠ k1),
          (ellDelta θ (u + y ⟨i.1, by omega⟩ - y ⟨m - r + i.1, by omega⟩) (μ' i) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - r + i.1 < j.1),
              ellDelta θ (u + y ⟨i.1, by omega⟩ - y j) h)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i ≠ k0 ∧ i ≠ k1),
          (ellDelta θ (u + y ⟨i.1, by omega⟩ - y ⟨m - r + i.1, by omega⟩) (μ i) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ m - r + i.1 < j.1),
              ellDelta θ (u + y ⟨i.1, by omega⟩ - y j) h) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩; rw [hμ' i h1 h2]
    have hsplit_j : Finset.univ.filter (fun j : Fin m ↦ m - r + k0.1 < j.1) =
        insert ⟨m - r + k.1 + 1, by omega⟩
          (Finset.univ.filter fun j : Fin m ↦ m - r + k.1 + 1 < j.1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, k0]; omega
    rw [hrest, hsplit_j, Finset.prod_insert (by simp)]
    have heq_filt : Finset.univ.filter (fun j : Fin m ↦ m - r + k1.1 < j.1) =
        Finset.univ.filter (fun j : Fin m ↦ m - r + k.1 + 1 < j.1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, k1]; omega
    rw [heq_filt]
    dsimp only [M, k0, k1]
    simp only [Finset.prod_mul_distrib, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hidx : (⟨m - r + (k.1 + 1), by omega⟩ : Fin m) = ⟨m - r + k.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]; ring
  have hM_lo : ∀ y : Fin m → K, M (y ∘ transposition k_lo) = M y := fun y ↦ by
    have hfix_lo : ∀ a : Fin m, a.1 ≠ k.1 → a.1 ≠ k.1 + 1 → transposition k_lo a = a :=
      fun a h1 h2 ↦ by
        rw [transposition_eq_swap, hsl, hsl']
        exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (congrArg Fin.val h))
          (fun h ↦ h2 (congrArg Fin.val h))
    dsimp only [M]; congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
      have hi1 : i.1 ≠ k.1 := fun h' ↦ h1 (Fin.ext h')
      have hi2 : i.1 ≠ k.1 + 1 := fun h' ↦ h2 (Fin.ext h')
      simp only [Function.comp_apply, hfix_lo ⟨i.1, by omega⟩ hi1 hi2,
        hfix_lo ⟨m - r + i.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjlt : m - r + i.1 < j.1 := (Finset.mem_filter.mp hj).2
      rw [hfix_lo j (by omega) (by omega)]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjlt : m - r + k.1 + 1 < j.1 := (Finset.mem_filter.mp hj).2
      simp only [Function.comp_apply, hfix_lo j (by omega) (by omega),
        ← hsl, ← hsl', transposition_apply_strand, transposition_apply_strandSucc, mul_comm]
  have hM_hi : ∀ y : Fin m → K, M (y ∘ transposition k_hi) = M y := fun y ↦ by
    have hfix_hi : ∀ a : Fin m, a.1 ≠ m - r + k.1 → a.1 ≠ m - r + k.1 + 1 →
        transposition k_hi a = a := fun a h1 h2 ↦ by
      rw [transposition_eq_swap, hsh, hsh']
      exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (congrArg Fin.val h))
        (fun h ↦ h2 (congrArg Fin.val h))
    dsimp only [M]; congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
      have hi1 : i.1 ≠ k.1 := fun h' ↦ h1 (Fin.ext h')
      have hi2 : i.1 ≠ k.1 + 1 := fun h' ↦ h2 (Fin.ext h')
      simp only [Function.comp_apply,
        hfix_hi ⟨i.1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        hfix_hi ⟨m - r + i.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      congr 1
      refine Finset.prod_bij (fun j _ ↦ transposition k_hi j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h' ↦ (transposition k_hi).injective h') (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · have hjlt : m - r + i.1 < j.1 := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [val_transposition_apply]; dsimp [k_hi]; split_ifs <;> omega
      · refine ⟨transposition k_hi j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by
            change (transposition k_hi * transposition k_hi) j = j
            rw [transposition_mul_self]; rfl⟩
        have hjlt : m - r + i.1 < j.1 := (Finset.mem_filter.mp hj).2
        rw [val_transposition_apply]; dsimp [k_hi]; split_ifs <;> omega
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjlt : m - r + k.1 + 1 < j.1 := (Finset.mem_filter.mp hj).2
      simp only [Function.comp_apply,
        hfix_hi ⟨k.1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        hfix_hi ⟨k.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega),
        hfix_hi j (by omega) (by omega)]
  have hflip_step : ∀ y : Fin m → K, EllClassNondeg θ m r h u μ y →
      ellDemazureBar θ h k_hi (μ k0 - μ k1) (ellMinClass θ m r hrm h u (μ ∘ transposition k)) y =
        ellDemazureBar θ h k_lo (μ k0 - μ k1) (ellMinClass θ m r hrm h u μ) y := by
    intro y hy
    have hy' := (ellClassNondeg_def ..).mp hy
    have hμk_rest : ∀ i : Fin r, i ≠ k0 → i ≠ k1 → (μ ∘ transposition k) i = μ i := fun i h1 h2 ↦ by
      simp only [Function.comp_apply, htk_eq, Equiv.swap_apply_of_ne_of_ne h1 h2]
    let x4 : Fin 4 → K := ![y ⟨k.1, by omega⟩, y ⟨k.1 + 1, by omega⟩,
      y ⟨m - r + k.1, by omega⟩, y ⟨m - r + k.1 + 1, by omega⟩]
    let μ2 : Fin 2 → K := ![μ k0, μ k1]
    have hμ2_sw : ![(μ ∘ transposition k) k0, (μ ∘ transposition k) k1] = μ2 ∘ Equiv.swap 0 1 := by
      funext a; fin_cases a <;> simp [μ2, htk0, htk1]
    have hx4_lo : ![y (transposition k_lo ⟨k.1, by omega⟩),
        y (transposition k_lo ⟨k.1 + 1, by omega⟩),
        y (transposition k_lo ⟨m - r + k.1, by omega⟩),
        y (transposition k_lo ⟨m - r + k.1 + 1, by omega⟩)] =
        x4 ∘ transposition (n := 4) ⟨0, by omega⟩ := by
      have ht0 : transposition (n := 4) ⟨0, by omega⟩ = Equiv.swap (0 : Fin 4) 1 := by
        rw [transposition_eq_swap,
          show strand (n := 4) ⟨0, by omega⟩ = 0 from Fin.ext (val_strand _),
          show strandSucc (n := 4) ⟨0, by omega⟩ = 1 from Fin.ext (val_strandSucc _)]
      have hf3 : transposition k_lo ⟨m - r + k.1, by omega⟩ = ⟨m - r + k.1, by omega⟩ := by
        rw [transposition_eq_swap, hsl, hsl']
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega)
          (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega)
      have hf4 : transposition k_lo ⟨m - r + k.1 + 1, by omega⟩ = ⟨m - r + k.1 + 1, by omega⟩ := by
        rw [transposition_eq_swap, hsl, hsl']
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega)
          (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega)
      funext a; fin_cases a
      · change y (transposition k_lo ⟨k.1, by omega⟩) = x4 (transposition (n := 4) ⟨0, by omega⟩ 0)
        rw [ht0, ← hsl, transposition_apply_strand, hsl']; rfl
      · change y (transposition k_lo ⟨k.1 + 1, by omega⟩) =
          x4 (transposition (n := 4) ⟨0, by omega⟩ 1)
        rw [ht0, ← hsl', transposition_apply_strandSucc, hsl]; rfl
      · change y (transposition k_lo ⟨m - r + k.1, by omega⟩) =
          x4 (transposition (n := 4) ⟨0, by omega⟩ 2)
        rw [ht0, hf3, show Equiv.swap (0 : Fin 4) 1 2 = 2 by decide]; rfl
      · change y (transposition k_lo ⟨m - r + k.1 + 1, by omega⟩) =
          x4 (transposition (n := 4) ⟨0, by omega⟩ 3)
        rw [ht0, hf4, show Equiv.swap (0 : Fin 4) 1 3 = 3 by decide]; rfl
    have hx4_hi : ![y (transposition k_hi ⟨k.1, by omega⟩),
        y (transposition k_hi ⟨k.1 + 1, by omega⟩),
        y (transposition k_hi ⟨m - r + k.1, by omega⟩),
        y (transposition k_hi ⟨m - r + k.1 + 1, by omega⟩)] =
        x4 ∘ transposition (n := 4) ⟨2, by omega⟩ := by
      have ht2 : transposition (n := 4) ⟨2, by omega⟩ = Equiv.swap (2 : Fin 4) 3 := by
        rw [transposition_eq_swap,
          show strand (n := 4) ⟨2, by omega⟩ = 2 from Fin.ext (val_strand _),
          show strandSucc (n := 4) ⟨2, by omega⟩ = 3 from Fin.ext (val_strandSucc _)]
      have hf1 : transposition k_hi ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := by
        rw [transposition_eq_swap, hsh, hsh']
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega)
          (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega)
      have hf2 : transposition k_hi ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 1, by omega⟩ := by
        rw [transposition_eq_swap, hsh, hsh']
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega)
          (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega)
      funext a; fin_cases a
      · change y (transposition k_hi ⟨k.1, by omega⟩) = x4 (transposition (n := 4) ⟨2, by omega⟩ 0)
        rw [ht2, hf1, show Equiv.swap (2 : Fin 4) 3 0 = 0 by decide]; rfl
      · change y (transposition k_hi ⟨k.1 + 1, by omega⟩) =
          x4 (transposition (n := 4) ⟨2, by omega⟩ 1)
        rw [ht2, hf2, show Equiv.swap (2 : Fin 4) 3 1 = 1 by decide]; rfl
      · change y (transposition k_hi ⟨m - r + k.1, by omega⟩) =
          x4 (transposition (n := 4) ⟨2, by omega⟩ 2)
        rw [ht2, ← hsh, transposition_apply_strand, hsh']; rfl
      · change y (transposition k_hi ⟨m - r + k.1 + 1, by omega⟩) =
          x4 (transposition (n := 4) ⟨2, by omega⟩ 3)
        rw [ht2, ← hsh', transposition_apply_strandSucc, hsh]; rfl
    have h4bar : ellDemazureBar θ h ⟨0, by omega⟩ (μ2 0 - μ2 1)
        (ellMinClass θ 4 2 (by omega) h u μ2) x4 =
        ellDemazureBar θ h ⟨2, by omega⟩ (μ2 0 - μ2 1)
          (ellMinClass θ 4 2 (by omega) h u (μ2 ∘ Equiv.swap 0 1)) x4 := by
      have hμ01 : θ (μ2 0 - μ2 1) ≠ 0 := by
        have hv := (hy'.2.2.2.2 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
          (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega) (by omega)).1
        rw [minNodeWeight_of_lt m r h μ _ k0.2, minNodeWeight_of_lt m r h μ _ k1.2] at hv
        simpa [μ2, k0, k1] using hv
      refine flip_42_bar
        (hy'.1 _ _ (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega))
        (hy'.1 _ _ (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega))
        (hy'.2.1 _ _ (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega))
        (hy'.2.1 _ _ (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega))
        (hy'.2.1 _ _ (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega))
        (hy'.2.1 _ _ (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega))
        hy'.2.2.1 (hy'.2.2.2.1 k0) (hy'.2.2.2.1 k1) hμ01
    have hlhs : ellDemazureBar θ h k_hi (μ k0 - μ k1)
        (ellMinClass θ m r hrm h u (μ ∘ transposition k)) y =
        M y * ellDemazureBar θ h ⟨2, by omega⟩ (μ2 0 - μ2 1)
          (ellMinClass θ 4 2 (by omega) h u (μ2 ∘ Equiv.swap 0 1)) x4 := by
      simp only [ellDemazureBar_def, ellDemazure_def, hfac (μ ∘ transposition k) hμk_rest,
        hM_hi y, Function.comp_apply, hx4_hi, hsh, hsh',
        show strand (n := 4) ⟨2, by omega⟩ = 2 from Fin.ext (val_strand _),
        show strandSucc (n := 4) ⟨2, by omega⟩ = 3 from Fin.ext (val_strandSucc _)]
      have hμ2_sw' : ![μ (transposition k k0), μ (transposition k k1)] = μ2 ∘ Equiv.swap 0 1 :=
        hμ2_sw
      have hx2 : x4 2 = y ⟨m - r + k.1, by omega⟩ := rfl
      have hx3 : x4 3 = y ⟨m - r + k.1 + 1, by omega⟩ := rfl
      have hm0 : μ2 0 = μ k0 := rfl
      have hm1 : μ2 1 = μ k1 := rfl
      have hx4_eq : ![y ⟨k.1, by omega⟩, y ⟨k.1 + 1, by omega⟩,
          y ⟨m - r + k.1, by omega⟩, y ⟨m - r + k.1 + 1, by omega⟩] = x4 := rfl
      rw [hμ2_sw', hx2, hx3, hm0, hm1, hx4_eq]; ring
    have hrhs : ellDemazureBar θ h k_lo (μ k0 - μ k1) (ellMinClass θ m r hrm h u μ) y =
        M y * ellDemazureBar θ h ⟨0, by omega⟩ (μ2 0 - μ2 1)
          (ellMinClass θ 4 2 (by omega) h u μ2) x4 := by
      simp only [ellDemazureBar_def, ellDemazure_def, hfac μ (fun _ _ _ ↦ rfl), hM_lo y,
        Function.comp_apply, hx4_lo, hsl, hsl',
        show strand (n := 4) ⟨0, by omega⟩ = 0 from Fin.ext (val_strand _),
        show strandSucc (n := 4) ⟨0, by omega⟩ = 1 from Fin.ext (val_strandSucc _)]
      have hx0 : x4 0 = y ⟨k.1, by omega⟩ := rfl
      have hx1 : x4 1 = y ⟨k.1 + 1, by omega⟩ := rfl
      have hm0 : μ2 0 = μ k0 := rfl
      have hm1 : μ2 1 = μ k1 := rfl
      rw [hx0, hx1, hm0, hm1]; ring
    rw [hlhs, hrhs, h4bar]
  have hdisj_lo : (transposition k_hi)⁻¹ (strand k_lo) = strand k_lo ∧
      (transposition k_hi)⁻¹ (strandSucc k_lo) = strandSucc k_lo := by
    have hinv : (transposition k_hi)⁻¹ = transposition k_hi :=
      inv_eq_of_mul_eq_one_right (transposition_mul_self k_hi)
    rw [hinv, hsl, hsl', transposition_eq_swap, hsh, hsh']
    exact ⟨Equiv.swap_apply_of_ne_of_ne
        (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega)
        (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega),
      Equiv.swap_apply_of_ne_of_ne
        (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega)
        (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega)⟩
  have hν_hi : minNodeWeight m r h (μ ∘ transposition k) (strand k_hi) -
      minNodeWeight m r h (μ ∘ transposition k) (strandSucc k_hi) = μ k0 - μ k1 := by
    rw [hsh, hsh', minNodeWeight_of_ge m r h _ hrm _ (by dsimp; omega),
      minNodeWeight_of_ge m r h _ hrm _ (by dsimp; omega)]
    have h1 : (⟨m - r + k.1 - (m - r), by omega⟩ : Fin r) = k0 := Fin.ext (by dsimp [k0]; omega)
    have h2 : (⟨m - r + k.1 + 1 - (m - r), by omega⟩ : Fin r) = k1 := Fin.ext (by dsimp [k1]; omega)
    simp only [h1, h2, Function.comp_apply, htk0, htk1]; ring
  have hν_lo : minNodeWeight m r h (μ ∘ transposition k) (strand k_lo) -
      minNodeWeight m r h (μ ∘ transposition k) (strandSucc k_lo) = -(μ k0 - μ k1) := by
    rw [hsl, hsl', minNodeWeight_of_lt m r h _ _ (by dsimp; omega),
      minNodeWeight_of_lt m r h _ _ (by dsimp; omega)]
    have h1 : (⟨k.1, by omega⟩ : Fin r) = k0 := Fin.ext rfl
    have h2 : (⟨k.1 + 1, by omega⟩ : Fin r) = k1 := Fin.ext rfl
    simp only [h1, h2, Function.comp_apply, htk0, htk1]; ring
  simp only [ellDemazureBarWord_cons, ellDemazureBarWord_nil, CoxeterSystem.wordProd_cons,
    CoxeterSystem.wordProd_nil, TauCeti.permCoxeterSystem_simple, mul_one, inv_one,
    Equiv.Perm.one_apply, hdisj_lo.1, hdisj_lo.2, hν_hi, hν_lo]
  have hcongr : ellDemazureBar θ h k_lo (-(μ k0 - μ k1))
      (ellDemazureBar θ h k_hi (μ k0 - μ k1) (ellMinClass θ m r hrm h u (μ ∘ transposition k))) x =
      ellDemazureBar θ h k_lo (-(μ k0 - μ k1))
        (ellDemazureBar θ h k_lo (μ k0 - μ k1) (ellMinClass θ m r hrm h u μ)) x := by
    conv_lhs => rw [ellDemazureBar_def, ellDemazure_def]
    conv_rhs => rw [ellDemazureBar_def, ellDemazure_def]
    rw [hflip_step x hnd, hflip_step (x ∘ transposition k_lo) (hnd.comp_perm_x _)]
  rw [hcongr]
  have hnd' := (ellClassNondeg_def ..).mp hnd
  have hv1 := hnd'.2.2.2.2 ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
    (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega) (by omega)
  have hv2 := hnd'.2.2.2.2 ⟨k.1 + 1, by omega⟩ ⟨k.1, by omega⟩
    (fun h' ↦ by have := congrArg Fin.val h'; dsimp at this; omega) (by omega)
  rw [minNodeWeight_of_lt m r h μ ⟨k.1, by omega⟩ k0.2,
    minNodeWeight_of_lt m r h μ ⟨k.1 + 1, by omega⟩ k1.2] at hv1 hv2
  have hq := ellDemazureBar_quad (θ := θ) (h := h) k_lo (μ := -(μ k0 - μ k1))
    (ellMinClass θ m r hrm h u μ) x
    (hnd'.1 _ _ (Ne.symm (strand_ne_strandSucc k_lo))) hnd'.2.2.1
    (by simpa [k0, k1, show -(μ k0 - μ k1) = μ k1 - μ k0 by ring] using hv2.1)
    (by simpa [k0, k1, show -(μ k0 - μ k1) + h = μ k1 - μ k0 + h by ring] using hv2.2)
    (by simpa [k0, k1] using hv1.2)
  simpa [neg_neg] using hq

/-- **Stabilizer invariance** (Section 15): for every `σ : Equiv.Perm (Fin r)`,
$\sigma^\mu \overline{\mathcal{C}}_{\mathrm{paired}(\sigma)}(\mathcal{E}(\pi^{\min}_{m,r})) =
\mathcal{E}(\pi^{\min}_{m,r})$. -/
theorem stabilizer_invariance_bar {θ : K → K} [IsOddRiemannTheta θ] {m r : ℕ} (hrm : 2 * r ≤ m)
    {h u : K} {μ : Fin r → K} (σ : Equiv.Perm (Fin r)) {x : Fin m → K}
    (hnd : EllClassNondeg θ m r h u μ x) :
    ellClassBarPerm θ m r hrm h u (μ ∘ σ) (pairedPerm m r hrm σ) x =
      ellMinClass θ m r hrm h u μ x := by
  obtain ⟨ωr, _, hωr⟩ := exists_reduced_word σ
  subst hωr
  clear ‹(TauCeti.permCoxeterSystem r).IsReduced ωr›
  induction ωr generalizing μ x with
  | nil =>
      rw [CoxeterSystem.wordProd_nil, map_one]
      have hnd1 := hnd.comp_perm_mu hrm (1 : Equiv.Perm (Fin r))
      have hloose1 : PreservesLooseOrder m r (1 : Equiv.Perm (Fin m)) :=
        (preservesLooseOrder_def ..).mpr fun _ _ _ hij _ ↦ hij
      rw [ellClassBarPerm_eq_word hrm (ω := []) (CoxeterSystem.wordProd_nil _)
        ((ellClassNondeg_def ..).mp hnd1).1 ((ellClassNondeg_def ..).mp hnd1).2.2.1
        (by simp) (hnd1.invWeight_ne_zero hloose1), ellDemazureBarWord_nil]
      rfl
  | cons k ωr ih =>
      let σ' := (TauCeti.permCoxeterSystem r).wordProd ωr
      let k_lo : Fin (m - 1) := ⟨k.1, by omega⟩
      let k_hi : Fin (m - 1) := ⟨m - r + k.1, by omega⟩
      obtain ⟨ω', hred', hprod'⟩ := exists_reduced_word (pairedPerm m r hrm σ')
      have hprod_all : (TauCeti.permCoxeterSystem m).wordProd ([k_lo, k_hi] ++ ω') =
          pairedPerm m r hrm ((TauCeti.permCoxeterSystem r).wordProd (k :: ωr)) := by
        rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_cons,
          CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_nil, mul_one,
          TauCeti.permCoxeterSystem_simple, TauCeti.permCoxeterSystem_simple, hprod',
          CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple, map_mul,
          pairedPerm_transposition m r hrm k]
      have hcomp_μ : μ ∘ ((TauCeti.permCoxeterSystem r).wordProd (k :: ωr)) =
          (μ ∘ transposition k) ∘ σ' := by
        rw [CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple]; rfl
      have hshift : (fun j ↦ minNodeWeight m r h (μ ∘ ((TauCeti.permCoxeterSystem r).wordProd
            (k :: ωr))) (((TauCeti.permCoxeterSystem m).wordProd ω')⁻¹ j)) =
          minNodeWeight m r h (μ ∘ transposition k) := by
        funext j
        rw [hcomp_μ, hprod', minNodeWeight_comp_perm m r hrm h (μ ∘ transposition k) σ' _,
          show pairedPerm m r hrm σ' ((pairedPerm m r hrm σ')⁻¹ j) = j from
            Equiv.apply_symm_apply _ j]
      have hnd_all := hnd.comp_perm_mu hrm ((TauCeti.permCoxeterSystem r).wordProd (k :: ωr))
      have hnd_k := hnd.comp_perm_mu hrm (transposition k)
      have hpar_all : ∀ ν ∈ wordParams (minNodeWeight m r h
          (μ ∘ ((TauCeti.permCoxeterSystem r).wordProd (k :: ωr)))) ([k_lo, k_hi] ++ ω'),
          θ ν ≠ 0 ∧ θ (ν + h) ≠ 0 := by
        intro ν hν
        rw [wordParams_append, hshift, List.mem_append] at hν
        rcases hν with h1 | h2
        · have hdisj : (transposition k_hi)⁻¹ (strand k_lo) = strand k_lo ∧
              (transposition k_hi)⁻¹ (strandSucc k_lo) = strandSucc k_lo := by
            have hinv : (transposition k_hi)⁻¹ = transposition k_hi :=
              inv_eq_of_mul_eq_one_right (transposition_mul_self k_hi)
            rw [hinv, transposition_eq_swap]
            exact ⟨Equiv.swap_apply_of_ne_of_ne
                (fun h' ↦ by
                  have := congrArg Fin.val h'
                  rw [val_strand, val_strand] at this; dsimp [k_lo, k_hi] at this; omega)
                (fun h' ↦ by
                  have := congrArg Fin.val h'
                  rw [val_strand, val_strandSucc] at this; dsimp [k_lo, k_hi] at this; omega),
              Equiv.swap_apply_of_ne_of_ne
                (fun h' ↦ by
                  have := congrArg Fin.val h'
                  rw [val_strandSucc, val_strand] at this; dsimp [k_lo, k_hi] at this; omega)
                (fun h' ↦ by
                  have := congrArg Fin.val h'
                  rw [val_strandSucc, val_strandSucc] at this; dsimp [k_lo, k_hi] at this; omega)⟩
          simp only [wordParams_cons, wordParams_nil, CoxeterSystem.wordProd_cons,
            CoxeterSystem.wordProd_nil, TauCeti.permCoxeterSystem_simple, mul_one, inv_one,
            Equiv.Perm.one_apply, hdisj.1, hdisj.2, List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl
          · exact ((ellClassNondeg_def ..).mp hnd_k).2.2.2.2 _ _ (strand_ne_strandSucc k_lo)
              (by rw [val_strand]; dsimp [k_lo]; omega)
          · exact ((ellClassNondeg_def ..).mp hnd_k).2.2.2.2 _ _ (strand_ne_strandSucc k_hi)
              (by rw [val_strand]; dsimp [k_hi]; omega)
        · exact wordParams_reduced_ne_zero hnd_all hred'
            (hprod'.symm ▸ (pairedPerm_fixesLooseNodes m r hrm σ').preservesLooseOrder) ν h2
      rw [ellClassBarPerm_eq_word hrm hprod_all ((ellClassNondeg_def ..).mp hnd_all).1
        ((ellClassNondeg_def ..).mp hnd_all).2.2.1 hpar_all
        (hnd_all.invWeight_ne_zero (pairedPerm_fixesLooseNodes m r hrm _).preservesLooseOrder),
        ellDemazureBarWord_append', hshift]
      have hinner : ∀ w : Equiv.Perm (Fin m),
          ellDemazureBarWord θ h (minNodeWeight m r h
            (μ ∘ ((TauCeti.permCoxeterSystem r).wordProd (k :: ωr)))) ω'
            (ellMinClass θ m r hrm h u (μ ∘ ((TauCeti.permCoxeterSystem r).wordProd (k :: ωr))))
            (x ∘ w) = ellMinClass θ m r hrm h u (μ ∘ transposition k) (x ∘ w) := fun w ↦ by
        rw [hcomp_μ]
        have hndw := (hnd_k.comp_perm_x w).comp_perm_mu hrm σ'
        rw [← ellClassBarPerm_eq_word hrm hprod' ((ellClassNondeg_def ..).mp hndw).1
          ((ellClassNondeg_def ..).mp hndw).2.2.1
          (wordParams_reduced_ne_zero hndw hred'
            (hprod'.symm ▸ (pairedPerm_fixesLooseNodes m r hrm σ').preservesLooseOrder))
          (hndw.invWeight_ne_zero (pairedPerm_fixesLooseNodes m r hrm σ').preservesLooseOrder)]
        exact ih (hnd_k.comp_perm_x w)
      have hcongr := ellDemazureBarWord_congr_perm' θ h (minNodeWeight m r h (μ ∘ transposition k))
        [k_lo, k_hi] hinner 1
      change ellDemazureBarWord θ h _ [k_lo, k_hi] _ (x ∘ (1 : Equiv.Perm (Fin m))) = _
      rw [hcongr]
      exact flip_general_bar hrm k hnd

/-- **Theorem `niezalezy` (Section 15)**: the normalized elliptic class
$\sigma^\mu \overline{\mathcal{C}}_w(\mathcal{E}(\pi^{\min}_{m,r}))$ depends only on the
labelled link pattern $\sigma \cdot w \cdot \pi^{\min}_{m,r}$ among loose-order-preserving
presentations. -/
theorem ellClassBarPerm_eq_of_smul_eq {θ : K → K} [IsOddRiemannTheta θ] {m r : ℕ}
    (hrm : 2 * r ≤ m) {h u : K} {μ : Fin r → K} {σ₁ σ₂ : Equiv.Perm (Fin r)}
    {w₁ w₂ : Equiv.Perm (Fin m)}
    (heq : σ₁ • (w₁ • minLinkPattern m r hrm) = σ₂ • (w₂ • minLinkPattern m r hrm))
    (h1 : PreservesLooseOrder m r w₁) (h2 : PreservesLooseOrder m r w₂) {x : Fin m → K}
    (hnd : EllClassNondeg θ m r h u μ x) :
    ellClassBarPerm θ m r hrm h u (μ ∘ σ₁) w₁ x =
      ellClassBarPerm θ m r hrm h u (μ ∘ σ₂) w₂ x := by
  let τ : Equiv.Perm (Fin r) := σ₁⁻¹ * σ₂
  have hpair := (inv_mul_eq_pairedPerm_of_smul_eq heq h1 h2).2.2
  have hw2 : w₂ = w₁ * pairedPerm m r hrm τ := by rw [← hpair, mul_inv_cancel_left]
  have hσ2 : μ ∘ σ₂ = (μ ∘ σ₁) ∘ τ := by funext k; simp [τ]
  obtain ⟨ω₁, hred₁, hprod₁⟩ := exists_reduced_word w₁
  obtain ⟨ωτ, hredτ, hprodτ⟩ := exists_reduced_word (pairedPerm m r hrm τ)
  have hprod_all : (TauCeti.permCoxeterSystem m).wordProd (ω₁ ++ ωτ) = w₂ := by
    rw [CoxeterSystem.wordProd_append, hprod₁, hprodτ, hw2]
  have hshift : (fun j ↦ minNodeWeight m r h (μ ∘ σ₂)
      (((TauCeti.permCoxeterSystem m).wordProd ωτ)⁻¹ j)) = minNodeWeight m r h (μ ∘ σ₁) := by
    funext j
    rw [hσ2, hprodτ, minNodeWeight_comp_perm m r hrm h (μ ∘ σ₁) τ _,
      show pairedPerm m r hrm τ ((pairedPerm m r hrm τ)⁻¹ j) = j from Equiv.apply_symm_apply _ j]
  have hnd₁ := hnd.comp_perm_mu hrm σ₁
  have hnd₂ := hnd.comp_perm_mu hrm σ₂
  have hpar_all : ∀ ν ∈ wordParams (minNodeWeight m r h (μ ∘ σ₂)) (ω₁ ++ ωτ),
      θ ν ≠ 0 ∧ θ (ν + h) ≠ 0 := by
    intro ν hν
    rw [wordParams_append, hshift, List.mem_append] at hν
    rcases hν with ha | hb
    · exact wordParams_reduced_ne_zero hnd₁ hred₁ (hprod₁.symm ▸ h1) ν ha
    · exact wordParams_reduced_ne_zero hnd₂ hredτ
        (hprodτ.symm ▸ (pairedPerm_fixesLooseNodes m r hrm τ).preservesLooseOrder) ν hb
  rw [ellClassBarPerm_eq_word hrm hprod_all ((ellClassNondeg_def ..).mp hnd₂).1
    ((ellClassNondeg_def ..).mp hnd₂).2.2.1 hpar_all (hnd₂.invWeight_ne_zero h2),
    ellDemazureBarWord_append', hshift]
  have hinner : ∀ w : Equiv.Perm (Fin m),
      ellDemazureBarWord θ h (minNodeWeight m r h (μ ∘ σ₂)) ωτ
        (ellMinClass θ m r hrm h u (μ ∘ σ₂)) (x ∘ w) =
        ellMinClass θ m r hrm h u (μ ∘ σ₁) (x ∘ w) := fun w ↦ by
    have hndw := hnd₂.comp_perm_x w
    rw [← ellClassBarPerm_eq_word hrm hprodτ ((ellClassNondeg_def ..).mp hndw).1
      ((ellClassNondeg_def ..).mp hndw).2.2.1
      (wordParams_reduced_ne_zero hndw hredτ
        (hprodτ.symm ▸ (pairedPerm_fixesLooseNodes m r hrm τ).preservesLooseOrder))
      (hndw.invWeight_ne_zero (pairedPerm_fixesLooseNodes m r hrm τ).preservesLooseOrder), hσ2]
    exact stabilizer_invariance_bar hrm τ (hnd₁.comp_perm_x w)
  have hcongr := ellDemazureBarWord_congr_perm' θ h (minNodeWeight m r h (μ ∘ σ₁)) ω₁ hinner 1
  change _ = ellDemazureBarWord θ h _ ω₁ _ (x ∘ (1 : Equiv.Perm (Fin m)))
  rw [hcongr]
  exact ellClassBarPerm_eq_word hrm hprod₁ ((ellClassNondeg_def ..).mp hnd₁).1
    ((ellClassNondeg_def ..).mp hnd₁).2.2.1
    (wordParams_reduced_ne_zero hnd₁ hred₁ (hprod₁.symm ▸ h1)) (hnd₁.invWeight_ne_zero h1)

/-- **Theorem `main` (Section 17)**: the unnormalized elliptic class
$\sigma^\mu \mathcal{C}_w(\mathcal{E}(\pi^{\min}_{m,r}))$ does not depend on the choice of
minimal-length representative $(\sigma, w)$ of a labelled link pattern `P`. -/
theorem ellClassPerm_eq_of_isMinLengthRep {θ : K → K} [IsOddRiemannTheta θ] {m r : ℕ}
    (hrm : 2 * r ≤ m) {P : LabelledLinkPattern m r} {h u : K} {μ : Fin r → K}
    {σ₁ σ₂ : Equiv.Perm (Fin r)} {w₁ w₂ : Equiv.Perm (Fin m)}
    (h1 : IsMinLengthRep m r hrm P σ₁ w₁) (h2 : IsMinLengthRep m r hrm P σ₂ w₂)
    {x : Fin m → K} (hnd : EllClassNondeg θ m r h u μ x) :
    ellClassPerm θ m r hrm h u (μ ∘ σ₁) w₁ x =
      ellClassPerm θ m r hrm h u (μ ∘ σ₂) w₂ x := by
  have hnd₁ := hnd.comp_perm_mu hrm σ₁
  have hnd₂ := hnd.comp_perm_mu hrm σ₂
  have hh := ((ellClassNondeg_def ..).mp hnd).2.2.1
  have h1' := (isMinLengthRep_def ..).mp h1
  have h2' := (isMinLengthRep_def ..).mp h2
  rw [ellClassPerm_eq_prod_mul_barPerm hrm w₁ x hh (hnd₁.invWeight_ne_zero h1.preservesLooseOrder),
    ellClassPerm_eq_prod_mul_barPerm hrm w₂ x hh (hnd₂.invWeight_ne_zero h2.preservesLooseOrder),
    ellClassBarPerm_eq_of_smul_eq hrm (h1'.1.trans h2'.1.symm)
      h1.preservesLooseOrder h2.preservesLooseOrder hnd]
  have hms1 : invWeightMultiset m r h (μ ∘ σ₁) 1 w₁ = invWeightMultiset m r h μ σ₁ w₁ := by
    simp [invWeightMultiset_def]
  have hms2 : invWeightMultiset m r h (μ ∘ σ₂) 1 w₂ = invWeightMultiset m r h μ σ₂ w₂ := by
    simp [invWeightMultiset_def]
  rw [hms1, hms2, inversionWeightMultiset_eq_of_isMinLengthRep h1 h2]

/-- Canonical unnormalized elliptic class $\mathcal{E}(P)$ of a labelled link pattern `P`, defined
via any minimal-length representative (Sections 10 and 17). -/
noncomputable def ellLinkClass (θ : K → K) {m r : ℕ} (P : LabelledLinkPattern m r) (h u : K)
    (μ : Fin r → K) (x : Fin m → K) : K :=
  let rep := exists_isMinLengthRep P
  ellClassPerm θ m r P.two_mul_le h u (μ ∘ rep.choose) rep.choose_spec.choose x

/-- `ellLinkClass` agrees with `ellClassPerm` on any minimal-length representative `(σ, w)`. -/
theorem ellLinkClass_eq_of_isMinLengthRep {θ : K → K} [IsOddRiemannTheta θ] {m r : ℕ}
    {P : LabelledLinkPattern m r} {h u : K} {μ : Fin r → K} {σ : Equiv.Perm (Fin r)}
    {w : Equiv.Perm (Fin m)} (hmin : IsMinLengthRep m r P.two_mul_le P σ w) {x : Fin m → K}
    (hnd : EllClassNondeg θ m r h u μ x) :
    ellLinkClass θ P h u μ x = ellClassPerm θ m r P.two_mul_le h u (μ ∘ σ) w x :=
  ellClassPerm_eq_of_isMinLengthRep P.two_mul_le
    (exists_isMinLengthRep P).choose_spec.choose_spec hmin hnd

/-- Base case: `ellLinkClass` on `minLinkPattern m r hrm` equals `ellMinClass`. -/
theorem ellLinkClass_minLinkPattern {θ : K → K} [IsOddRiemannTheta θ] (m r : ℕ) (hrm : 2 * r ≤ m)
    {h u : K} {μ : Fin r → K} {x : Fin m → K} (hnd : EllClassNondeg θ m r h u μ x) :
    ellLinkClass θ (minLinkPattern m r hrm) h u μ x = ellMinClass θ m r hrm h u μ x := by
  have hmin : IsMinLengthRep m r hrm (minLinkPattern m r hrm) 1 1 :=
    (isMinLengthRep_def ..).mpr
      ⟨by simp, fun _ _ _ ↦ by rw [CoxeterSystem.length_one]; exact Nat.zero_le _⟩
  rw [ellLinkClass_eq_of_isMinLengthRep hmin hnd]
  have hnd1 := hnd.comp_perm_mu hrm 1
  have hred0 : (TauCeti.permCoxeterSystem m).IsReduced ([] : List (Fin (m - 1))) := by
    simp [CoxeterSystem.IsReduced, CoxeterSystem.length_one]
  have hloose1 : PreservesLooseOrder m r (1 : Equiv.Perm (Fin m)) :=
    (preservesLooseOrder_def ..).mpr fun _ _ _ hij _ ↦ hij
  rw [ellClassPerm_eq_word hrm hred0 (CoxeterSystem.wordProd_nil _)
    ((ellClassNondeg_def ..).mp hnd1).1 ((ellClassNondeg_def ..).mp hnd1).2.2.1
    (fun ν hν ↦ (hnd1.invWeight_ne_zero hloose1 ν hν).1), ellDemazureWord_nil]
  rfl

/-- Inductive step: applying a length-increasing adjacent transposition `s_i` to `P` applies the
corresponding elliptic Demazure operator `ellDemazure θ h i ν` to `ellLinkClass θ P`. -/
theorem ellLinkClass_step {θ : K → K} [IsOddRiemannTheta θ] {m r : ℕ}
    {P : LabelledLinkPattern m r} {h u : K} {μ : Fin r → K} {σ : Equiv.Perm (Fin r)}
    {w : Equiv.Perm (Fin m)} (i : Fin (m - 1))
    (hP : IsMinLengthRep m r P.two_mul_le P σ w)
    (hStep : IsMinLengthRep m r P.two_mul_le (transposition i • P) σ (transposition i * w))
    (hd : ¬ (TauCeti.permCoxeterSystem m).IsLeftDescent w i) {x : Fin m → K}
    (hnd : EllClassNondeg θ m r h u μ x) :
    ellLinkClass θ (transposition i • P) h u μ x =
      ellDemazure θ h i
        (minNodeWeight m r h (μ ∘ σ) (w⁻¹ (strand i)) -
          minNodeWeight m r h (μ ∘ σ) (w⁻¹ (strandSucc i)))
        (ellLinkClass θ P h u μ) x := by
  obtain ⟨ω, hred, hprod⟩ := exists_reduced_word w
  have hred' : (TauCeti.permCoxeterSystem m).IsReduced (i :: ω) :=
    (TauCeti.permCoxeterSystem m).isReduced_cons_of_not_isLeftDescent hd hred hprod
  have hprod' : (TauCeti.permCoxeterSystem m).wordProd (i :: ω) = transposition i * w := by
    rw [CoxeterSystem.wordProd_cons, TauCeti.permCoxeterSystem_simple, hprod]
  have hndσ := hnd.comp_perm_mu P.two_mul_le σ
  have hndσ' := hndσ.comp_perm_x (transposition i)
  rw [ellLinkClass_eq_of_isMinLengthRep hStep hnd,
    ellClassPerm_eq_word P.two_mul_le hred' hprod' ((ellClassNondeg_def ..).mp hndσ).1
      ((ellClassNondeg_def ..).mp hndσ).2.2.1
      (fun ν hν ↦ (hndσ.invWeight_ne_zero hStep.preservesLooseOrder ν hν).1),
    ellDemazureWord_cons, hprod, ellDemazure_def, ellDemazure_def]
  rw [← ellClassPerm_eq_word P.two_mul_le hred hprod ((ellClassNondeg_def ..).mp hndσ).1
      ((ellClassNondeg_def ..).mp hndσ).2.2.1
      (fun ν hν ↦ (hndσ.invWeight_ne_zero hP.preservesLooseOrder ν hν).1),
    ← ellLinkClass_eq_of_isMinLengthRep hP hnd,
    ← ellClassPerm_eq_word P.two_mul_le hred hprod ((ellClassNondeg_def ..).mp hndσ').1
      ((ellClassNondeg_def ..).mp hndσ').2.2.1
      (fun ν hν ↦ (hndσ'.invWeight_ne_zero hP.preservesLooseOrder ν hν).1),
    ← ellLinkClass_eq_of_isMinLengthRep hP (hnd.comp_perm_x _)]

/-- Equivariance of `ellLinkClass` under arc-label permutations `τ : Equiv.Perm (Fin r)`. -/
theorem ellLinkClass_label_smul {θ : K → K} [IsOddRiemannTheta θ] {m r : ℕ}
    (τ : Equiv.Perm (Fin r)) (P : LabelledLinkPattern m r) {h u : K} {μ : Fin r → K}
    {x : Fin m → K} (hnd : EllClassNondeg θ m r h u μ x) :
    ellLinkClass θ (τ • P) h u μ x = ellLinkClass θ P h u (μ ∘ τ) x := by
  obtain ⟨σ, w, hmin⟩ := exists_isMinLengthRep P
  have hmin' := (isMinLengthRep_def ..).mp hmin
  have hminτ : IsMinLengthRep m r (τ • P).two_mul_le (τ • P) (τ * σ) w :=
    (isMinLengthRep_def ..).mpr ⟨by rw [mul_smul, hmin'.1], fun σ' w' hrep' ↦
      hmin'.2 (τ⁻¹ * σ') w' (by rw [mul_smul, hrep', inv_smul_smul])⟩
  rw [ellLinkClass_eq_of_isMinLengthRep hminτ hnd,
    ellLinkClass_eq_of_isMinLengthRep hmin (hnd.comp_perm_mu P.two_mul_le τ)]
  rfl

end MainTheorems

/-! ### 5. Example `przyklad42e` (Section 17) and Non-Vacuity Elliptic Witness -/

section Example42AndWitness

/-- First boxed dual presentation in Example `przyklad42e` (`m = 4, r = 2`): `(1, s_3)` and
`(s_1, s_1)` both minimally represent `P₁ = s_3 • P_{4,2}^{min}` with inversion weight multiset
`{μ 1 - μ 0}`. -/
theorem example_42_step1 {K : Type*} [CommRing K] (h : K) (μ : Fin 2 → K) :
    let s₁ : Equiv.Perm (Fin 4) := transposition (n := 4) ⟨0, by omega⟩
    let s₃ : Equiv.Perm (Fin 4) := transposition (n := 4) ⟨2, by omega⟩
    let t₁ : Equiv.Perm (Fin 2) := transposition (n := 2) ⟨0, by omega⟩
    let P₁ : LabelledLinkPattern 4 2 := s₃ • minLinkPattern 4 2 (by omega)
    IsMinLengthRep 4 2 (by omega) P₁ 1 s₃ ∧
    IsMinLengthRep 4 2 (by omega) P₁ t₁ s₁ ∧
    invWeightMultiset 4 2 h μ 1 s₃ = {μ 1 - μ 0} ∧
    invWeightMultiset 4 2 h μ t₁ s₁ = {μ 1 - μ 0} := by
  intro s₁ s₃ t₁ P₁
  have hs1_eq : s₁ = Equiv.swap (0 : Fin 4) 1 := by
    dsimp only [s₁]
    rw [transposition_eq_swap, show strand (n := 4) ⟨0, by omega⟩ = 0 from Fin.ext (val_strand _),
      show strandSucc (n := 4) ⟨0, by omega⟩ = 1 from Fin.ext (val_strandSucc _)]
  have hs3_eq : s₃ = Equiv.swap (2 : Fin 4) 3 := by
    dsimp only [s₃]
    rw [transposition_eq_swap, show strand (n := 4) ⟨2, by omega⟩ = 2 from Fin.ext (val_strand _),
      show strandSucc (n := 4) ⟨2, by omega⟩ = 3 from Fin.ext (val_strandSucc _)]
  have ht1_eq : t₁ = Equiv.swap (0 : Fin 2) 1 := by
    dsimp only [t₁]
    rw [transposition_eq_swap, show strand (n := 2) ⟨0, by omega⟩ = 0 from Fin.ext (val_strand _),
      show strandSucc (n := 2) ⟨0, by omega⟩ = 1 from Fin.ext (val_strandSucc _)]
  have hrep2 : t₁ • (s₁ • minLinkPattern 4 2 (by omega)) = P₁ := by
    apply LabelledLinkPattern.ext <;> funext k <;> fin_cases k <;>
      simp only [P₁, label_smul_source, label_smul_target, perm_smul_source, perm_smul_target,
        minLinkPattern_source, minLinkPattern_target, hs1_eq, hs3_eq, ht1_eq] <;> decide
  have hlen1 : (TauCeti.permCoxeterSystem 4).length s₁ = 1 := by
    dsimp only [s₁]; rw [← TauCeti.permCoxeterSystem_simple]; exact CoxeterSystem.length_simple _ _
  have hlen3 : (TauCeti.permCoxeterSystem 4).length s₃ = 1 := by
    dsimp only [s₃]; rw [← TauCeti.permCoxeterSystem_simple]; exact CoxeterSystem.length_simple _ _
  have hge1 : ∀ (σ' : Equiv.Perm (Fin 2)) (w' : Equiv.Perm (Fin 4)),
      σ' • (w' • minLinkPattern 4 2 (by omega)) = P₁ →
      1 ≤ (TauCeti.permCoxeterSystem 4).length w' := fun σ' w' hrep' ↦ by
    by_contra hlt
    have hw1 : w' = 1 := ((TauCeti.permCoxeterSystem 4).length_eq_zero_iff).mp (by omega)
    subst hw1; rw [one_smul] at hrep'
    have h0 := congrArg (fun P ↦ P.target 0) hrep'
    have h1 := congrArg (fun P ↦ P.source 0) hrep'
    simp only [P₁, label_smul_target, label_smul_source, perm_smul_target, perm_smul_source,
      minLinkPattern_target, minLinkPattern_source, hs3_eq] at h0 h1
    have hcases : σ'⁻¹ 0 = 0 ∨ σ'⁻¹ 0 = 1 := by
      have := (σ'⁻¹ 0).2; rcases Nat.lt_succ_iff_lt_or_eq.mp this with h' | h'
      · exact Or.inl (Fin.ext (by omega))
      · exact Or.inr (Fin.ext h')
    rcases hcases with h' | h'
    · rw [h'] at h1; exact absurd h1 (by decide)
    · rw [h'] at h0; exact absurd h0 (by decide)
  have hinv3 : Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 ∧ s₃ p.2 < s₃ p.1) =
      {(2, 3)} := by rw [hs3_eq]; decide
  have hinv1 : Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 ∧ s₁ p.2 < s₁ p.1) =
      {(0, 1)} := by rw [hs1_eq]; decide
  refine ⟨(isMinLengthRep_def ..).mpr ⟨one_smul _ _, fun σ' w' hrep' ↦ by
      rw [hlen3]; exact hge1 σ' w' hrep'⟩,
    (isMinLengthRep_def ..).mpr ⟨hrep2, fun σ' w' hrep' ↦ by
      rw [hlen1]; exact hge1 σ' w' hrep'⟩, ?_, ?_⟩
  · rw [invWeightMultiset_def, hinv3]; simp [minNodeWeight_def]
  · rw [invWeightMultiset_def, hinv1]; simp [minNodeWeight_def, ht1_eq]

/-- Top boxed dual presentation in Example `przyklad42e` (`m = 4, r = 2`): `(1, w_top)` and
`(s_1, w_top')` (both length `5`) minimally represent the top pattern `(α^s, β^s, β^t, α^t)` with
inversion weight multiset `{μ 0 - μ 1, 2 μ 0 - h, μ 0 + μ 1 - h, μ 0 + μ 1 - h, 2 μ 1 - h}`. -/
theorem example_42_top {K : Type*} [CommRing K] (h : K) (μ : Fin 2 → K) :
    let t₁ : Equiv.Perm (Fin 2) := transposition (n := 2) ⟨0, by omega⟩
    let w_top : Equiv.Perm (Fin 4) :=
      Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2 * Equiv.swap 2 3
    let w_top' : Equiv.Perm (Fin 4) :=
      Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 * Equiv.swap 2 3
    let P_top : LabelledLinkPattern 4 2 := w_top • minLinkPattern 4 2 (by omega)
    (TauCeti.permCoxeterSystem 4).length w_top = 5 ∧
    (TauCeti.permCoxeterSystem 4).length w_top' = 5 ∧
    IsMinLengthRep 4 2 (by omega) P_top 1 w_top ∧
    IsMinLengthRep 4 2 (by omega) P_top t₁ w_top' ∧
    invWeightMultiset 4 2 h μ 1 w_top =
      {μ 0 - μ 1, 2 * μ 0 - h, μ 0 + μ 1 - h, μ 0 + μ 1 - h, 2 * μ 1 - h} ∧
    invWeightMultiset 4 2 h μ t₁ w_top' =
      {μ 0 - μ 1, 2 * μ 0 - h, μ 0 + μ 1 - h, μ 0 + μ 1 - h, 2 * μ 1 - h} := by
  intro t₁ w_top w_top' P_top
  have ht1_eq : t₁ = Equiv.swap (0 : Fin 2) 1 := by
    dsimp only [t₁]
    rw [transposition_eq_swap, show strand (n := 2) ⟨0, by omega⟩ = 0 from Fin.ext (val_strand _),
      show strandSucc (n := 2) ⟨0, by omega⟩ = 1 from Fin.ext (val_strandSucc _)]
  have hrep2 : t₁ • (w_top' • minLinkPattern 4 2 (by omega)) = P_top := by
    apply LabelledLinkPattern.ext <;> funext k <;> fin_cases k <;>
      simp only [P_top, label_smul_source, label_smul_target, perm_smul_source, perm_smul_target,
        minLinkPattern_source, minLinkPattern_target, w_top, w_top', ht1_eq] <;> decide
  have hinv_top : Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 ∧ w_top p.2 < w_top p.1) =
      {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)} := by decide
  have hinv_top' : Finset.univ.filter
      (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 ∧ w_top' p.2 < w_top' p.1) =
      {(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
  have hlen : (TauCeti.permCoxeterSystem 4).length w_top = 5 := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, hinv_top]; decide
  have hlen' : (TauCeti.permCoxeterSystem 4).length w_top' = 5 := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, hinv_top']; decide
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a ↦ by
    rcases Nat.lt_succ_iff_lt_or_eq.mp a.2 with h' | h'
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Fin.ext h')
  have hmin_ge : ∀ (σ' : Equiv.Perm (Fin 2)) (w' : Equiv.Perm (Fin 4)),
      σ' • (w' • minLinkPattern 4 2 (by omega)) = P_top →
      5 ≤ (TauCeti.permCoxeterSystem 4).length w' := fun σ' w' hrep' ↦ by
    have hσ_cases : σ' = 1 ∨ σ' = t₁ := by
      rcases hfin2 (σ' 0) with h0 | h0
      · left; ext k; fin_cases k
        · exact congrArg Fin.val h0
        · have hne : σ' 1 ≠ 0 := fun h1 ↦ by
            have := σ'.injective (h1.trans h0.symm); exact absurd this (by decide)
          rcases hfin2 (σ' 1) with h1 | h1
          · exact absurd h1 hne
          · exact congrArg Fin.val h1
      · right; rw [ht1_eq]; ext k; fin_cases k
        · exact congrArg Fin.val h0
        · have hne : σ' 1 ≠ 1 := fun h1 ↦ by
            have := σ'.injective (h1.trans h0.symm); exact absurd this (by decide)
          rcases hfin2 (σ' 1) with h1 | h1
          · exact congrArg Fin.val h1
          · exact absurd h1 hne
    have heq_w : ∀ {σ₀ : Equiv.Perm (Fin 2)} {w₀ : Equiv.Perm (Fin 4)},
        σ₀ • (w' • minLinkPattern 4 2 (by omega)) = σ₀ • (w₀ • minLinkPattern 4 2 (by omega)) →
        w' = w₀ := fun {σ₀} {w₀} hsame ↦ by
      have hw : w' • minLinkPattern 4 2 (by omega) = w₀ • minLinkPattern 4 2 (by omega) :=
        smul_left_cancel σ₀ hsame
      ext i; fin_cases i
      · simpa using congrArg (fun P ↦ (P.target 0).1) hw
      · simpa using congrArg (fun P ↦ (P.target 1).1) hw
      · simpa using congrArg (fun P ↦ (P.source 0).1) hw
      · simpa using congrArg (fun P ↦ (P.source 1).1) hw
    rcases hσ_cases with rfl | rfl
    · rw [heq_w (σ₀ := 1) (by simpa [P_top] using hrep'), hlen]
    · rw [heq_w (σ₀ := t₁) (hrep'.trans hrep2.symm), hlen']
  have hmin1 : IsMinLengthRep 4 2 (by omega) P_top 1 w_top :=
    (isMinLengthRep_def ..).mpr ⟨one_smul _ _, fun σ' w' hrep' ↦ by
      rw [hlen]; exact hmin_ge σ' w' hrep'⟩
  have hmin2 : IsMinLengthRep 4 2 (by omega) P_top t₁ w_top' :=
    (isMinLengthRep_def ..).mpr ⟨hrep2, fun σ' w' hrep' ↦ by
      rw [hlen']; exact hmin_ge σ' w' hrep'⟩
  have hms1 : invWeightMultiset 4 2 h μ 1 w_top =
      {μ 0 - μ 1, 2 * μ 0 - h, μ 0 + μ 1 - h, μ 0 + μ 1 - h, 2 * μ 1 - h} := by
    rw [invWeightMultiset_def, hinv_top]
    have hval : ({(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)).val =
        ((0, 1) ::ₘ (0, 2) ::ₘ (0, 3) ::ₘ (1, 2) ::ₘ {(1, 3)}) := by decide
    rw [hval]
    simp only [Multiset.map_cons, Multiset.map_singleton, minNodeWeight_def]
    simp only [Multiset.insert_eq_cons]
    refine congrArg₂ (· ::ₘ ·) (by simp) (congrArg₂ (· ::ₘ ·) (by simp; ring)
      (congrArg₂ (· ::ₘ ·) (by simp; ring) (congrArg₂ (· ::ₘ ·) (by simp; ring)
        (congrArg (· ::ₘ 0) (by simp; ring)))))
  have hms2 : invWeightMultiset 4 2 h μ t₁ w_top' =
      {μ 0 - μ 1, 2 * μ 0 - h, μ 0 + μ 1 - h, μ 0 + μ 1 - h, 2 * μ 1 - h} := by
    rw [← inversionWeightMultiset_eq_of_isMinLengthRep hmin1 hmin2, hms1]
  exact ⟨hlen, hlen', hmin1, hmin2, hms1, hms2⟩

/-- Concrete non-vacuity elliptic witness for `EllClassNondeg` on `normTheta UpperHalfPlane.I`
for `m = 4, r = 2`, instantiating both Theorem `niezalezy` and Theorem `main`. -/
theorem ellClassNondeg_normTheta_I_42 :
    let θ := normTheta UpperHalfPlane.I
    let h : ℂ := 1 / 17
    let u : ℂ := 1 / 23
    let μ : Fin 2 → ℂ := ![(1 / 7 : ℂ), 2 / 7]
    let x : Fin 4 → ℂ := ![(0 : ℂ), 1 / 11, 2 / 11, 3 / 11]
    EllClassNondeg θ 4 2 h u μ x := by
  intro θ h u μ x
  rw [ellClassNondeg_def]
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_,
    normTheta_real_ne_zero _ (by simp [h]) (by norm_num [h]) (by norm_num [h]),
    fun k ↦ by fin_cases k <;>
      exact normTheta_real_ne_zero _ (by simp [μ]) (by norm_num [μ]) (by norm_num [μ]),
    fun a b hab _ ↦ ?_⟩
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
      exact normTheta_real_ne_zero _ (by simp [x]) (by norm_num [x]) (by norm_num [x])
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
      exact normTheta_real_ne_zero _ (by simp [x, u]) (by norm_num [x, u]) (by norm_num [x, u])
  · fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
      exact ⟨normTheta_real_ne_zero _ (by simp [h, μ])
          (by norm_num [minNodeWeight_def, h, μ]) (by norm_num [minNodeWeight_def, h, μ]),
        normTheta_real_ne_zero _ (by simp [h, μ])
          (by norm_num [minNodeWeight_def, h, μ]) (by norm_num [minNodeWeight_def, h, μ])⟩

/-- Non-vacuity instantiation of Theorem `niezalezy` and Theorem `main` on the concrete elliptic
witness `ellClassNondeg_normTheta_I_42` for the `m = 4, r = 2` dual presentations. -/
theorem example_42_normTheta_I_instantiation :
    let θ := normTheta UpperHalfPlane.I
    let h : ℂ := 1 / 17
    let u : ℂ := 1 / 23
    let μ : Fin 2 → ℂ := ![(1 / 7 : ℂ), 2 / 7]
    let x : Fin 4 → ℂ := ![(0 : ℂ), 1 / 11, 2 / 11, 3 / 11]
    let s₁ : Equiv.Perm (Fin 4) := transposition (n := 4) ⟨0, by omega⟩
    let s₃ : Equiv.Perm (Fin 4) := transposition (n := 4) ⟨2, by omega⟩
    let t₁ : Equiv.Perm (Fin 2) := transposition (n := 2) ⟨0, by omega⟩
    ellClassBarPerm θ 4 2 (by omega) h u (μ ∘ (1 : Equiv.Perm (Fin 2))) s₃ x =
      ellClassBarPerm θ 4 2 (by omega) h u (μ ∘ t₁) s₁ x ∧
    ellClassPerm θ 4 2 (by omega) h u (μ ∘ (1 : Equiv.Perm (Fin 2))) s₃ x =
      ellClassPerm θ 4 2 (by omega) h u (μ ∘ t₁) s₁ x := by
  intro θ h u μ x s₁ s₃ t₁
  have : IsOddRiemannTheta θ := isOddRiemannTheta_normTheta UpperHalfPlane.I
  obtain ⟨hmin1, hmin2, _, _⟩ := example_42_step1 h μ
  have h1' := (isMinLengthRep_def ..).mp hmin1
  have h2' := (isMinLengthRep_def ..).mp hmin2
  exact ⟨ellClassBarPerm_eq_of_smul_eq (by omega) (h1'.1.trans h2'.1.symm)
      hmin1.preservesLooseOrder hmin2.preservesLooseOrder ellClassNondeg_normTheta_I_42,
    ellClassPerm_eq_of_isMinLengthRep (by omega) hmin1 hmin2 ellClassNondeg_normTheta_I_42⟩

end Example42AndWitness

end Papers.arxiv_2404_08911
